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

public import Papers.arxiv_2101_09494.Generalization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Security Analysis, Complexity Bounds, and Concrete Witnesses (Sections 3.3–3.5)

Formalizes Sections 3.4 (Attacks 1–5) and 3.5 (Complexity, eqs. (3)–(4)) of Leila Zahhafi and
Omar Khadir, *"A DSA-like digital signature protocol"* (`arXiv:2101.09494`, `main.tex:258-404`),
together with intended-domain non-vacuity witnesses and compiled-example verification under
standard Lean axioms:

* **Attack 1 (`main.tex:308-314`)**: `attack1_secret_key_dlog_eq` (exact discrete-logarithm
  reformulation modulo `p`) and `witness_attack1_mod_q_counterexample`.
* **Attack 2 (`main.tex:315-329`)**: `attack2_fix_rs_dlog_eq`, `attack2_fix_rs_verifies_of_eq`,
  `attack2_fix_rt_eq`, and `attack2_fix_st_eq`.
* **Attack 3 (`main.tex:330-334`)**: `attack3_nonce_reuse_recovers_l` (nonce `l` recovery under
  repeated `(k, l)`) and `attack3UnderdeterminedEquiv` / `attack3_underdetermined_card`
  (exact cardinality `q` of the remaining linear equation in `(x, k)`).
* **Attack 4 (`main.tex:335-353`)**: `attack4SystemSolutionEquiv`,
  `attack4_system_solution_card` (exact cardinality `q^(n+1)` of system `(S)`), and
  `attack4_unique_secret_key` (uniqueness of `x` from `y = α^x mod p`).
* **Attack 5 (`main.tex:354-370`)**: `attack5Signature`, `attack5Message`,
  `attack5_existential_forgery` (complete existential forgery without the hash function `h`).
* **Complexity (`main.tex:384-404`)**: `totalTime` (eq. (3)), `complexity_isBigO_log_cubed`,
  and `complexity_isBigO_log_sq_add_cubed` (eq. (4)).
* **Intended-domain witnesses & Section 3.3 Example check**: `keyPairModTwentyThreeEleven`
  (`p = 23, q = 11, g = 5, α = 2, x = 3, y = 8`), `witness_dsa_verifies`,
  `witness_theorem_one_verifies`, `witness_theorem_two_n3_verifies`, `witness_attack5_forgery`,
  and `example_section3_hash_discrepancy`.
-/

public section

namespace Papers.arxiv_2101_09494

/-! ### Section 3.4: Attack 1 — Discrete-Logarithm Reformulation for the Secret Key -/

/-- Attack 1 algebraic reformulation modulo `p` (`main.tex:308-314`): letting
`z = α^{u₁} * y^{u₂} * r^{u₃}` in `ZMod p`, Alice's secret key `x` satisfies the discrete
logarithm relation `(α^{u₂})^x = z * (α^{u₁})⁻¹ * (r^{u₃})⁻¹` in `ZMod p`. -/
theorem attack1_secret_key_dlog_eq (kp : KeyPair) (hm : ℕ) (sig : Signature)
    (hr_pos : 0 < sig.r) (hr_lt : sig.r < kp.p) :
    let pk := kp.toPublicKey
    let u1 := verifyU1 pk hm sig
    let u2 := verifyU2 pk sig
    let u3 := verifyU3 pk sig
    let z : ZMod kp.p :=
      (kp.alpha : ZMod kp.p) ^ u1 * (kp.y : ZMod kp.p) ^ u2 * (sig.r : ZMod kp.p) ^ u3
    ((kp.alpha : ZMod kp.p) ^ u2) ^ kp.x =
      z * ((kp.alpha : ZMod kp.p) ^ u1)⁻¹ * ((sig.r : ZMod kp.p) ^ u3)⁻¹ := by
  have : Fact kp.p.Prime := ⟨kp.prime_p⟩
  dsimp only
  set u1 := verifyU1 kp.toPublicKey hm sig
  set u2 := verifyU2 kp.toPublicKey sig
  set u3 := verifyU3 kp.toPublicKey sig
  have hr_ne : (sig.r : ZMod kp.p) ≠ 0 := natCast_ne_zero_of_pos_of_lt hr_pos hr_lt
  have ha_ne : (kp.alpha : ZMod kp.p) ^ u1 ≠ 0 :=
    pow_ne_zero u1 kp.toPublicKey.alpha_cast_ne_zero
  have hru3_ne : (sig.r : ZMod kp.p) ^ u3 ≠ 0 := pow_ne_zero u3 hr_ne
  calc
    ((kp.alpha : ZMod kp.p) ^ u2) ^ kp.x
        = (kp.y : ZMod kp.p) ^ u2 := by
            rw [kp.y_cast, ← pow_mul, mul_comm, pow_mul]
    _ = (kp.y : ZMod kp.p) ^ u2 *
          ((kp.alpha : ZMod kp.p) ^ u1 * ((kp.alpha : ZMod kp.p) ^ u1)⁻¹) *
          ((sig.r : ZMod kp.p) ^ u3 * ((sig.r : ZMod kp.p) ^ u3)⁻¹) := by
            rw [mul_inv_cancel₀ ha_ne, mul_inv_cancel₀ hru3_ne, mul_one, mul_one]
    _ = (kp.alpha : ZMod kp.p) ^ u1 * (kp.y : ZMod kp.p) ^ u2 * (sig.r : ZMod kp.p) ^ u3 *
          ((kp.alpha : ZMod kp.p) ^ u1)⁻¹ * ((sig.r : ZMod kp.p) ^ u3)⁻¹ := by ring

/-! ### Section 3.4: Attack 2 — Fixing Two Parameters and Solving for the Third -/

/-- Attack 2(i) (`main.tex:317-319`): when `r` belongs to the order-`q` subgroup
(`(r : ZMod p)^q = 1`), setting `a = α^{h(m)} * y^r * r^s` in `ZMod p` and `t' = 1 / t mod q`
gives `a^{t'} = α^{u₁} * y^{u₂} * r^{u₃}` in `ZMod p`. -/
theorem attack2_fix_rs_dlog_eq (kp : KeyPair) (hm : ℕ) (sig : Signature)
    (hr_q : (sig.r : ZMod kp.p) ^ kp.q = 1) :
    let pk := kp.toPublicKey
    let a : ZMod kp.p :=
      (kp.alpha : ZMod kp.p) ^ hm * (kp.y : ZMod kp.p) ^ sig.r * (sig.r : ZMod kp.p) ^ sig.s
    let tInv := modDiv kp.q 1 sig.t
    a ^ tInv =
      ((kp.alpha ^ verifyU1 pk hm sig * kp.y ^ verifyU2 pk sig *
        sig.r ^ verifyU3 pk sig : ℕ) : ZMod kp.p) := by
  dsimp only
  set tInv := modDiv kp.q 1 sig.t
  have htInv_cast : (tInv : ZMod kp.q) = (sig.t : ZMod kp.q)⁻¹ := by
    dsimp only [tInv]
    rw [natCast_modDiv kp.q_pos 1 sig.t, Nat.cast_one, one_mul]
  have he1 : ((hm * tInv : ℕ) : ZMod kp.q) = (verifyU1 kp.toPublicKey hm sig : ZMod kp.q) := by
    rw [Nat.cast_mul, htInv_cast, verifyU1_eq_modDiv, natCast_modDiv kp.q_pos]
  have he2 : ((sig.r * tInv : ℕ) : ZMod kp.q) = (verifyU2 kp.toPublicKey sig : ZMod kp.q) := by
    rw [Nat.cast_mul, htInv_cast, verifyU2_eq_modDiv, natCast_modDiv kp.q_pos]
  have he3 : ((sig.s * tInv : ℕ) : ZMod kp.q) = (verifyU3 kp.toPublicKey sig : ZMod kp.q) := by
    rw [Nat.cast_mul, htInv_cast, verifyU3_eq_modDiv, natCast_modDiv kp.q_pos]
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    pow_eq_pow_of_zmod_eq kp.toPublicKey.alpha_pow_q he1,
    pow_eq_pow_of_zmod_eq kp.y_pow_q he2,
    pow_eq_pow_of_zmod_eq hr_q he3,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]

/-- Attack 2(i) sufficiency (`main.tex:317-319`): if `(r, s, t)` is in range, `(r : ZMod p)^q = 1`,
and `a^{t'} = s` in `ZMod p`, then `(r, s, t)` verifies eq. (1). -/
theorem attack2_fix_rs_verifies_of_eq (kp : KeyPair) (hm : ℕ) (sig : Signature)
    (hrange : sig.InRange kp.toPublicKey)
    (hr_q : (sig.r : ZMod kp.p) ^ kp.q = 1)
    (heq :
      ((kp.alpha : ZMod kp.p) ^ hm * (kp.y : ZMod kp.p) ^ sig.r * (sig.r : ZMod kp.p) ^ sig.s) ^
        modDiv kp.q 1 sig.t = (sig.s : ZMod kp.p)) :
    Verifies kp.toPublicKey hm sig := by
  have : NeZero kp.p := ⟨kp.prime_p.ne_zero⟩
  refine ⟨hrange, ?_⟩
  have hcast := (attack2_fix_rs_dlog_eq kp hm sig hr_q).symm.trans heq
  have hqp : kp.q < kp.p := by
    have := Nat.le_of_dvd (by have := kp.prime_p.one_lt; omega) kp.q_dvd_pred_p
    have := kp.prime_p.one_lt
    omega
  have hs_lt_p : sig.s < kp.p := lt_trans hrange.2.2.2.1 hqp
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hs_lt_p] at hval
  change ((kp.alpha ^ verifyU1 kp.toPublicKey hm sig * kp.y ^ verifyU2 kp.toPublicKey sig *
    sig.r ^ verifyU3 kp.toPublicKey sig) % kp.p) % kp.q = sig.s
  rw [hval, Nat.mod_eq_of_lt hrange.2.2.2.1]

/-- Attack 2(ii) (`main.tex:320-324`): when `(r : ZMod p)^q = 1`, fixing `r` and `t` rewrites the
verification check value as `(a * b^s).val mod q` with `a = α^{u₁} * y^{u₂}` and `b = r^{1/t}` in
`ZMod p`. -/
theorem attack2_fix_rt_eq (pk : PublicKey) (hm : ℕ) (sig : Signature)
    (hr_q : (sig.r : ZMod pk.p) ^ pk.q = 1) :
    let a : ZMod pk.p :=
      (pk.alpha : ZMod pk.p) ^ verifyU1 pk hm sig * (pk.y : ZMod pk.p) ^ verifyU2 pk sig
    let b : ZMod pk.p := (sig.r : ZMod pk.p) ^ modDiv pk.q 1 sig.t
    verifyValue pk hm sig = (a * b ^ sig.s).val % pk.q := by
  have : NeZero pk.p := ⟨pk.prime_p.ne_zero⟩
  dsimp only
  set tInv := modDiv pk.q 1 sig.t
  have he3 : ((tInv * sig.s : ℕ) : ZMod pk.q) = (verifyU3 pk sig : ZMod pk.q) := by
    dsimp only [tInv]
    rw [Nat.cast_mul, natCast_modDiv pk.q_pos 1 sig.t, Nat.cast_one, one_mul, mul_comm,
      verifyU3_eq_modDiv, natCast_modDiv pk.q_pos]
  have hcast :
      ((pk.alpha : ZMod pk.p) ^ verifyU1 pk hm sig * (pk.y : ZMod pk.p) ^ verifyU2 pk sig) *
        ((sig.r : ZMod pk.p) ^ tInv) ^ sig.s =
      ((pk.alpha ^ verifyU1 pk hm sig * pk.y ^ verifyU2 pk sig *
        sig.r ^ verifyU3 pk sig : ℕ) : ZMod pk.p) := by
    rw [← pow_mul, pow_eq_pow_of_zmod_eq hr_q he3,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  rw [hcast, ZMod.val_natCast]
  rfl

/-- Attack 2(iii) (`main.tex:325-329`): fixing `s` and `t`, letting `a = y^{1/t}` in `ZMod p` and
`b = s / t mod q`, the quantity `a^r * r^b` equals `(α^{u₁})⁻¹ * (α^{u₁} * y^{u₂} * r^{u₃})`
in `ZMod p`. -/
theorem attack2_fix_st_eq (kp : KeyPair) (hm : ℕ) (sig : Signature) :
    let pk := kp.toPublicKey
    let a : ZMod kp.p := (kp.y : ZMod kp.p) ^ modDiv kp.q 1 sig.t
    let b := verifyU3 pk sig
    a ^ sig.r * (sig.r : ZMod kp.p) ^ b =
      ((kp.alpha : ZMod kp.p) ^ verifyU1 pk hm sig)⁻¹ *
        ((kp.alpha ^ verifyU1 pk hm sig * kp.y ^ verifyU2 pk sig *
          sig.r ^ verifyU3 pk sig : ℕ) : ZMod kp.p) := by
  have : Fact kp.p.Prime := ⟨kp.prime_p⟩
  dsimp only
  set u1 := verifyU1 kp.toPublicKey hm sig
  set u2 := verifyU2 kp.toPublicKey sig
  set u3 := verifyU3 kp.toPublicKey sig
  set tInv := modDiv kp.q 1 sig.t
  have he2 : ((tInv * sig.r : ℕ) : ZMod kp.q) = (u2 : ZMod kp.q) := by
    dsimp only [tInv]
    rw [Nat.cast_mul, natCast_modDiv kp.q_pos 1 sig.t, Nat.cast_one, one_mul, mul_comm,
      show u2 = modDiv kp.q sig.r sig.t from verifyU2_eq_modDiv kp.toPublicKey sig,
      natCast_modDiv kp.q_pos]
  have ha_ne : (kp.alpha : ZMod kp.p) ^ u1 ≠ 0 :=
    pow_ne_zero u1 kp.toPublicKey.alpha_cast_ne_zero
  rw [← pow_mul, pow_eq_pow_of_zmod_eq kp.y_pow_q he2,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
  calc
    (kp.y : ZMod kp.p) ^ u2 * (sig.r : ZMod kp.p) ^ u3
        = (((kp.alpha : ZMod kp.p) ^ u1)⁻¹ * (kp.alpha : ZMod kp.p) ^ u1) *
            ((kp.y : ZMod kp.p) ^ u2 * (sig.r : ZMod kp.p) ^ u3) := by
              rw [inv_mul_cancel₀ ha_ne, one_mul]
    _ = ((kp.alpha : ZMod kp.p) ^ u1)⁻¹ *
          ((kp.alpha : ZMod kp.p) ^ u1 * (kp.y : ZMod kp.p) ^ u2 *
            (sig.r : ZMod kp.p) ^ u3) := by ring

/-! ### Section 3.4: Attack 3 — Reusing the Same Nonce Pair `(k, l)` -/

/-- Attack 3 (`main.tex:330-334`, Part 1): if Alice reuses the same nonce pair `(k, l)`
(`0 < l < q`) on two messages `hm₁, hm₂` yielding distinct `t₁ ≠ t₂ mod q`, then `r₁ = r₂`,
`s₁ = s₂`, and Oscar recovers `l = (h(m₁) - h(m₂)) * (t₁ - t₂)⁻¹` in `ZMod q`. -/
theorem attack3_nonce_reuse_recovers_l (kp : KeyPair) (hm₁ hm₂ k l : ℕ)
    (hl_pos : 0 < l) (hl_lt : l < kp.q)
    (ht_diff : ((signTriple kp hm₁ k l).t : ZMod kp.q) ≠
      ((signTriple kp hm₂ k l).t : ZMod kp.q)) :
    (signTriple kp hm₁ k l).r = (signTriple kp hm₂ k l).r ∧
      (signTriple kp hm₁ k l).s = (signTriple kp hm₂ k l).s ∧
      (l : ZMod kp.q) = ((hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q)) *
        (((signTriple kp hm₁ k l).t : ZMod kp.q) -
          ((signTriple kp hm₂ k l).t : ZMod kp.q))⁻¹ := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  set sig₁ := signTriple kp hm₁ k l
  set sig₂ := signTriple kp hm₂ k l
  have hr_eq : sig₁.r = sig₂.r := rfl
  have hs_eq : sig₁.s = sig₂.s := rfl
  have hl_ne : (l : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hl_pos hl_lt
  have heq₁ : (sig₁.t : ZMod kp.q) * (l : ZMod kp.q) =
      (hm₁ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) +
        (k : ZMod kp.q) * (sig₁.s : ZMod kp.q) := by
    have h := natCast_modDiv_mul kp.prime_q (hm₁ + kp.x * sig₁.r + k * sig₁.s) hl_ne
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h
    exact h
  have heq₂ : (sig₂.t : ZMod kp.q) * (l : ZMod kp.q) =
      (hm₂ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) +
        (k : ZMod kp.q) * (sig₁.s : ZMod kp.q) := by
    have h := natCast_modDiv_mul kp.prime_q (hm₂ + kp.x * sig₂.r + k * sig₂.s) hl_ne
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ← hr_eq, ← hs_eq] at h
    exact h
  have hsub : (l : ZMod kp.q) * ((sig₁.t : ZMod kp.q) - (sig₂.t : ZMod kp.q)) =
      (hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q) := by
    calc
      (l : ZMod kp.q) * ((sig₁.t : ZMod kp.q) - (sig₂.t : ZMod kp.q))
          = (sig₁.t : ZMod kp.q) * (l : ZMod kp.q) -
            (sig₂.t : ZMod kp.q) * (l : ZMod kp.q) := by ring
      _ = ((hm₁ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) +
            (k : ZMod kp.q) * (sig₁.s : ZMod kp.q)) -
          ((hm₂ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) +
            (k : ZMod kp.q) * (sig₁.s : ZMod kp.q)) := by rw [heq₁, heq₂]
      _ = (hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q) := by ring
  have hl_rec : (l : ZMod kp.q) = ((hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q)) *
      ((sig₁.t : ZMod kp.q) - (sig₂.t : ZMod kp.q))⁻¹ := by
    rw [← hsub, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ht_diff), mul_one]
  exact ⟨hr_eq, hs_eq, hl_rec⟩

/-- Attack 3 (`main.tex:332-334`, Part 2): once `l` is known, the remaining modular congruence
`l * t = hm + x * r + k * s` in `(x, k) ∈ (ZMod q)²` (with `s ≠ 0`) is in bijection with `ZMod q`
via projection onto `x`, so every candidate secret key `x` yields a valid `k`. -/
def attack3UnderdeterminedEquiv (q : ℕ) (hq : q.Prime) (hm r s t l : ZMod q)
    (hs : s ≠ 0) :
    { p : ZMod q × ZMod q // l * t = hm + p.1 * r + p.2 * s } ≃ ZMod q where
  toFun p := p.1.1
  invFun x :=
    ⟨(x, (l * t - hm - x * r) * s⁻¹), by
      have : Fact q.Prime := ⟨hq⟩
      rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
      ring⟩
  left_inv p := by
    have : Fact q.Prime := ⟨hq⟩
    rcases p with ⟨⟨x, k⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · change (l * t - hm - x * r) * s⁻¹ = k
      rw [hp]
      calc
        (hm + x * r + k * s - hm - x * r) * s⁻¹
            = k * (s * s⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ hs, mul_one]
  right_inv _ := rfl

/-- Exact solution count for Attack 3 (`main.tex:332-334`): after recovering `l`, the linear
congruence `l * t = hm + x * r + k * s` has exactly `q` solutions `(x, k) ∈ (ZMod q)²`. -/
theorem attack3_underdetermined_card (q : ℕ) [NeZero q] (hq : q.Prime)
    (hm r s t l : ZMod q) (hs : s ≠ 0) :
    Fintype.card { p : ZMod q × ZMod q // l * t = hm + p.1 * r + p.2 * s } = q := by
  rw [Fintype.card_congr (attack3UnderdeterminedEquiv q hq hm r s t l hs), ZMod.card]

/-! ### Section 3.4: Attack 4 — System `(S)` of `n` Collected Signatures -/

/-- Attack 4 (`main.tex:335-353`): the linear modular system `(S)` of `n` equations
`lᵢ * tᵢ = hᵢ + x * rᵢ + kᵢ * sᵢ` in `2n + 1` unknowns `(x, k, l)` (with every `tᵢ ≠ 0`) is in
explicit bijection with `ZMod q × (Fin n → ZMod q)`. -/
def attack4SystemSolutionEquiv (q : ℕ) (hq : q.Prime) (n : ℕ)
    (hm r s t : Fin n → ZMod q) (ht : ∀ i, t i ≠ 0) :
    { sol : ZMod q × (Fin n → ZMod q) × (Fin n → ZMod q) //
        ∀ i : Fin n, sol.2.2 i * t i = hm i + sol.1 * r i + sol.2.1 i * s i } ≃
      ZMod q × (Fin n → ZMod q) where
  toFun sol := (sol.1.1, sol.1.2.1)
  invFun p :=
    ⟨(p.1, p.2, fun i ↦ (hm i + p.1 * r i + p.2 i * s i) * (t i)⁻¹), fun i ↦ by
      have : Fact q.Prime := ⟨hq⟩
      rw [mul_assoc, inv_mul_cancel₀ (ht i), mul_one]⟩
  left_inv sol := by
    have : Fact q.Prime := ⟨hq⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext i
        change (hm i + sol.1.1 * r i + sol.1.2.1 i * s i) * (t i)⁻¹ = sol.1.2.2 i
        rw [← sol.2 i, mul_assoc, mul_inv_cancel₀ (ht i), mul_one]
  right_inv _ := rfl

/-- Exact solution count for Attack 4 (`main.tex:349-353`): system `(S)` has `q^(n + 1)` solutions
over `ZMod q`, with every candidate secret key `x ∈ ZMod q` extending to `q^n` solutions. -/
theorem attack4_system_solution_card (q : ℕ) [NeZero q] (hq : q.Prime) (n : ℕ)
    (hm r s t : Fin n → ZMod q) (ht : ∀ i, t i ≠ 0) :
    Fintype.card
      { sol : ZMod q × (Fin n → ZMod q) × (Fin n → ZMod q) //
          ∀ i : Fin n, sol.2.2 i * t i = hm i + sol.1 * r i + sol.2.1 i * s i } =
      q ^ (n + 1) := by
  rw [Fintype.card_congr (attack4SystemSolutionEquiv q hq n hm r s t ht),
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_succ']

/-- Uniqueness of Alice's secret key (`main.tex:351-352`): among `1 ≤ x < q`, the public key
relation `y = α^x mod p` uniquely determines `x`. -/
theorem attack4_unique_secret_key (pk : PublicKey) {x₁ x₂ : ℕ}
    (hx₁_lt : x₁ < pk.q) (hx₂_lt : x₂ < pk.q)
    (hy : pk.alpha ^ x₁ % pk.p = pk.alpha ^ x₂ % pk.p) : x₁ = x₂ := by
  have hcast : (pk.alpha : ZMod pk.p) ^ x₁ = (pk.alpha : ZMod pk.p) ^ x₂ := by
    have h := congrArg (fun n : ℕ ↦ (n : ZMod pk.p)) hy
    simpa only [ZMod.natCast_mod, Nat.cast_pow] using h
  exact pk.alpha_pow_injective hx₁_lt hx₂_lt hcast

/-! ### Section 3.4: Attack 5 — Existential Forgery Without the Hash Function -/

/-- Forged triple `(r, s, t)` constructed using only the public key `(p, q, α, y)` in Attack 5
(Section 3.4, `main.tex:354-370`): `r = (α^k * y^{k'}) mod p`,
`s = ((α^l * y^{l'}) mod p) mod q`, and `t = (r + k' * s) / l' mod q`. -/
@[expose] def attack5Signature (pk : PublicKey) (k k' l l' : ℕ) : Signature :=
  let r := (pk.alpha ^ k * pk.y ^ k') % pk.p
  let s := ((pk.alpha ^ l * pk.y ^ l') % pk.p) % pk.q
  let t := modDiv pk.q (r + k' * s) l'
  ⟨r, s, t⟩

/-- Forged message `m = (t * l - k * s) mod q` paired with `attack5Signature` in Attack 5
(`main.tex:366`). -/
@[expose] def attack5Message (pk : PublicKey) (k k' l l' : ℕ) : ℕ :=
  let sig := attack5Signature pk k k' l l'
  ((sig.t : ZMod pk.q) * (l : ZMod pk.q) - (k : ZMod pk.q) * (sig.s : ZMod pk.q)).val

/-- **Attack 5 (existential forgery without hash function, `main.tex:354-370`)**: using only the
public key `(p, q, α, y)` (assuming `y^q ≡ 1 [MOD p]`, which holds for every `KeyPair`), for any
`k, k', l, l'` with `l' ≢ 0 [MOD q]`, whenever the resulting `s` and `t` are nonzero,
`attack5Signature pk k k' l l'` is a valid signature on the forged message
`attack5Message pk k k' l l'`. -/
theorem attack5_existential_forgery (pk : PublicKey)
    (hy_q : (pk.y : ZMod pk.p) ^ pk.q = 1) (k k' l l' : ℕ)
    (hl'_ne : (l' : ZMod pk.q) ≠ 0)
    (hs_ne : (attack5Signature pk k k' l l').s ≠ 0)
    (ht_ne : (attack5Signature pk k k' l l').t ≠ 0) :
    Verifies pk (attack5Message pk k k' l l') (attack5Signature pk k k' l l') := by
  have : Fact pk.p.Prime := ⟨pk.prime_p⟩
  have : Fact pk.q.Prime := ⟨pk.prime_q⟩
  have : NeZero pk.p := ⟨pk.prime_p.ne_zero⟩
  have : NeZero pk.q := ⟨pk.prime_q.ne_zero⟩
  set sig := attack5Signature pk k k' l l'
  set m := attack5Message pk k k' l l'
  have hr_pos : 0 < sig.r := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hcast : ((pk.alpha ^ k * pk.y ^ k' % pk.p : ℕ) : ZMod pk.p) = 0 := by
      change (sig.r : ZMod pk.p) = 0
      rw [h0, Nat.cast_zero]
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hcast
    exact mul_ne_zero (pow_ne_zero k pk.alpha_cast_ne_zero)
      (pow_ne_zero k' pk.y_cast_ne_zero) hcast
  have hr_lt : sig.r < pk.p := Nat.mod_lt _ pk.p_pos
  have hs_pos : 0 < sig.s := Nat.pos_of_ne_zero hs_ne
  have hs_lt : sig.s < pk.q := Nat.mod_lt _ pk.q_pos
  have ht_pos : 0 < sig.t := Nat.pos_of_ne_zero ht_ne
  have ht_lt : sig.t < pk.q := modDiv_lt pk.q_pos _ _
  refine ⟨⟨hr_pos, hr_lt, hs_pos, hs_lt, ht_pos, ht_lt⟩, ?_⟩
  set u1 := verifyU1 pk m sig
  set u2 := verifyU2 pk sig
  set u3 := verifyU3 pk sig
  have ht_ne_z : (sig.t : ZMod pk.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt ht_pos ht_lt
  have hm_cast : (m : ZMod pk.q) =
      (sig.t : ZMod pk.q) * (l : ZMod pk.q) - (k : ZMod pk.q) * (sig.s : ZMod pk.q) :=
    ZMod.natCast_zmod_val _
  have hu1 : (u1 : ZMod pk.q) * (sig.t : ZMod pk.q) = (m : ZMod pk.q) :=
    natCast_modDiv_mul pk.prime_q m ht_ne_z
  have hu2 : (u2 : ZMod pk.q) * (sig.t : ZMod pk.q) = (sig.r : ZMod pk.q) := by
    have h2 : u2 = modDiv pk.q sig.r sig.t := verifyU2_eq_modDiv pk sig
    rw [h2]
    exact natCast_modDiv_mul pk.prime_q sig.r ht_ne_z
  have hu3 : (u3 : ZMod pk.q) * (sig.t : ZMod pk.q) = (sig.s : ZMod pk.q) :=
    natCast_modDiv_mul pk.prime_q sig.s ht_ne_z
  have ht_mul_l' : (sig.t : ZMod pk.q) * (l' : ZMod pk.q) =
      (sig.r : ZMod pk.q) + (k' : ZMod pk.q) * (sig.s : ZMod pk.q) := by
    have h := natCast_modDiv_mul pk.prime_q (sig.r + k' * sig.s) hl'_ne
    rw [Nat.cast_add, Nat.cast_mul] at h
    exact h
  have hexp₁ : ((u1 + k * u3 : ℕ) : ZMod pk.q) = (l : ZMod pk.q) := by
    refine mul_right_cancel₀ ht_ne_z ?_
    calc
      ((u1 + k * u3 : ℕ) : ZMod pk.q) * (sig.t : ZMod pk.q)
          = (u1 : ZMod pk.q) * (sig.t : ZMod pk.q) +
            (k : ZMod pk.q) * ((u3 : ZMod pk.q) * (sig.t : ZMod pk.q)) := by
              rw [Nat.cast_add, Nat.cast_mul]
              ring
      _ = (m : ZMod pk.q) + (k : ZMod pk.q) * (sig.s : ZMod pk.q) := by rw [hu1, hu3]
      _ = (l : ZMod pk.q) * (sig.t : ZMod pk.q) := by rw [hm_cast]; ring
  have hexp₂ : ((u2 + k' * u3 : ℕ) : ZMod pk.q) = (l' : ZMod pk.q) := by
    refine mul_right_cancel₀ ht_ne_z ?_
    calc
      ((u2 + k' * u3 : ℕ) : ZMod pk.q) * (sig.t : ZMod pk.q)
          = (u2 : ZMod pk.q) * (sig.t : ZMod pk.q) +
            (k' : ZMod pk.q) * ((u3 : ZMod pk.q) * (sig.t : ZMod pk.q)) := by
              rw [Nat.cast_add, Nat.cast_mul]
              ring
      _ = (sig.r : ZMod pk.q) + (k' : ZMod pk.q) * (sig.s : ZMod pk.q) := by rw [hu2, hu3]
      _ = (l' : ZMod pk.q) * (sig.t : ZMod pk.q) := by rw [← ht_mul_l', mul_comm]
  have hr_cast : (sig.r : ZMod pk.p) =
      (pk.alpha : ZMod pk.p) ^ k * (pk.y : ZMod pk.p) ^ k' := by
    change ((pk.alpha ^ k * pk.y ^ k' % pk.p : ℕ) : ZMod pk.p) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hmod_p_cast : ((pk.alpha ^ u1 * pk.y ^ u2 * sig.r ^ u3 : ℕ) : ZMod pk.p) =
      ((pk.alpha ^ l * pk.y ^ l' : ℕ) : ZMod pk.p) := by
    calc
      ((pk.alpha ^ u1 * pk.y ^ u2 * sig.r ^ u3 : ℕ) : ZMod pk.p)
          = (pk.alpha : ZMod pk.p) ^ u1 * (pk.y : ZMod pk.p) ^ u2 *
            ((pk.alpha : ZMod pk.p) ^ k * (pk.y : ZMod pk.p) ^ k') ^ u3 := by
              rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, hr_cast]
      _ = (pk.alpha : ZMod pk.p) ^ (u1 + k * u3) * (pk.y : ZMod pk.p) ^ (u2 + k' * u3) := by
            rw [mul_pow, ← pow_mul, ← pow_mul, pow_add, pow_add]
            ring
      _ = (pk.alpha : ZMod pk.p) ^ l * (pk.y : ZMod pk.p) ^ l' := by
            rw [pow_eq_pow_of_zmod_eq pk.alpha_pow_q hexp₁,
              pow_eq_pow_of_zmod_eq hy_q hexp₂]
      _ = ((pk.alpha ^ l * pk.y ^ l' : ℕ) : ZMod pk.p) := by
            rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hmod_p :
      (pk.alpha ^ u1 * pk.y ^ u2 * sig.r ^ u3) % pk.p = (pk.alpha ^ l * pk.y ^ l') % pk.p := by
    have hval := congrArg ZMod.val hmod_p_cast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  change ((pk.alpha ^ u1 * pk.y ^ u2 * sig.r ^ u3) % pk.p) % pk.q = sig.s
  rw [hmod_p]
  rfl

/-! ### Section 3.5: Complexity Analysis (Equations (3) and (4)) -/

/-- Total execution time `T_tot = 7 * T_exp + 8 * T_mult` of the proposed protocol
(Section 3.5, eq. (3), `main.tex:395-397`). -/
@[expose] def totalTime (tExp tMult : ℕ → ℝ) (n : ℕ) : ℝ :=
  7 * tExp n + 8 * tMult n

/-- Asymptotic complexity bound `T_tot = O((log n)^3)` (Section 3.5, eq. (4), `main.tex:398-404`):
if `T_exp = O((log n)^3)` and `T_mult = O((log n)^2)`, then
`7 * T_exp + 8 * T_mult = O((log n)^3)`. -/
theorem complexity_isBigO_log_cubed {tExp tMult : ℕ → ℝ}
    (hExp : tExp =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3))
    (hMult : tMult =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)) :
    totalTime tExp tMult =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3) := by
  rw [Asymptotics.isBigO_iff] at hExp hMult ⊢
  rcases hExp with ⟨c₁, hc₁⟩
  rcases hMult with ⟨c₂, hc₂⟩
  rw [Filter.eventually_atTop] at hc₁ hc₂
  rcases hc₁ with ⟨N₁, hN₁⟩
  rcases hc₂ with ⟨N₂, hN₂⟩
  refine ⟨7 * max c₁ 0 + 8 * max c₂ 0, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 3 (max N₁ N₂), fun n hn ↦ ?_⟩
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left 3 (max N₁ N₂)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3)) hn3
  have hlog1 : (1 : ℝ) < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hn_pos).mpr hexp
  have : 0 < Real.log (n : ℝ) := by linarith [hlog1]
  have hsq_le_cube : (Real.log (n : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 3 := by
    nlinarith [hlog1, sq_nonneg (Real.log (n : ℝ))]
  have h1 := hN₁ n (le_trans (le_trans (le_max_left N₁ N₂) (le_max_right 3 _)) hn)
  have h2 := hN₂ n (le_trans (le_trans (le_max_right N₁ N₂) (le_max_right 3 _)) hn)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 3)] at h1 ⊢
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2)] at h2
  have hc1 : c₁ ≤ max c₁ 0 := le_max_left c₁ 0
  have hc2 : c₂ ≤ max c₂ 0 := le_max_left c₂ 0
  have hc2_nn : 0 ≤ max c₂ 0 := le_max_right c₂ 0
  calc
    ‖totalTime tExp tMult n‖
        = ‖7 * tExp n + 8 * tMult n‖ := rfl
    _ ≤ ‖7 * tExp n‖ + ‖8 * tMult n‖ := norm_add_le _ _
    _ = 7 * ‖tExp n‖ + 8 * ‖tMult n‖ := by
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 7),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
    _ ≤ 7 * (c₁ * (Real.log (n : ℝ)) ^ 3) + 8 * (c₂ * (Real.log (n : ℝ)) ^ 2) := by
          linarith [h1, h2]
    _ ≤ 7 * (max c₁ 0 * (Real.log (n : ℝ)) ^ 3) +
          8 * (max c₂ 0 * (Real.log (n : ℝ)) ^ 3) := by
          have hterm1 : c₁ * (Real.log (n : ℝ)) ^ 3 ≤ max c₁ 0 * (Real.log (n : ℝ)) ^ 3 :=
            mul_le_mul_of_nonneg_right hc1 (by positivity)
          have hterm2 : c₂ * (Real.log (n : ℝ)) ^ 2 ≤ max c₂ 0 * (Real.log (n : ℝ)) ^ 3 :=
            calc
              c₂ * (Real.log (n : ℝ)) ^ 2 ≤ max c₂ 0 * (Real.log (n : ℝ)) ^ 2 :=
                mul_le_mul_of_nonneg_right hc2 (by positivity)
              _ ≤ max c₂ 0 * (Real.log (n : ℝ)) ^ 3 :=
                mul_le_mul_of_nonneg_left hsq_le_cube hc2_nn
          linarith [hterm1, hterm2]
    _ = (7 * max c₁ 0 + 8 * max c₂ 0) * (Real.log (n : ℝ)) ^ 3 := by ring

/-- Intermediate form of eq. (4) (`main.tex:402`): `T_tot = O((log n)^2 + (log n)^3)`. -/
theorem complexity_isBigO_log_sq_add_cubed {tExp tMult : ℕ → ℝ}
    (hExp : tExp =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 3))
    (hMult : tMult =O[Filter.atTop] (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2)) :
    totalTime tExp tMult =O[Filter.atTop]
      (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 3) := by
  have hcube := complexity_isBigO_log_cubed hExp hMult
  rw [Asymptotics.isBigO_iff] at hcube ⊢
  rcases hcube with ⟨c, hc⟩
  rw [Filter.eventually_atTop] at hc
  rcases hc with ⟨N, hN⟩
  refine ⟨max c 0, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max 1 N, fun n hn ↦ ?_⟩
  have h1 := hN n (le_trans (le_max_right 1 N) hn)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast le_trans (le_max_left 1 N) hn
  have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 3)] at h1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 3)]
  have hle1 : c * (Real.log (n : ℝ)) ^ 3 ≤ max c 0 * (Real.log (n : ℝ)) ^ 3 :=
    mul_le_mul_of_nonneg_right (le_max_left c 0) (by positivity)
  have hle2 : max c 0 * (Real.log (n : ℝ)) ^ 3 ≤
      max c 0 * ((Real.log (n : ℝ)) ^ 2 + (Real.log (n : ℝ)) ^ 3) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (le_max_right c 0)
  linarith [h1, hle1, hle2]

/-! ### Non-Degenerate Intended-Domain Witnesses and Section 3.3 Example Check -/

/-- Non-degenerate intended-domain `KeyPair` built via `KeyPair.ofPrimitiveRoot` with primes
`p = 23`, `q = 11` (`11 ∣ 22`), primitive root `g = 5 mod 23`, generator `α = 5^2 mod 23 = 2` of
order `11`, secret key `x = 3`, and public key `y = 2^3 mod 23 = 8`. -/
def keyPairModTwentyThreeEleven : KeyPair :=
  KeyPair.ofPrimitiveRoot
    (p := 23) (q := 11) (g := 5) (x := 3)
    (by decide) (by decide) (by decide)
    (by
      refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm₁ hm₂ ↦ ?_⟩
      interval_cases m <;> decide)
    (by decide) (by decide)

/-- Modulus `p = 23` of `keyPairModTwentyThreeEleven`. -/
@[simp] theorem keyPairModTwentyThreeEleven_p : keyPairModTwentyThreeEleven.p = 23 := by
  dsimp only [keyPairModTwentyThreeEleven]
  rw [KeyPair.ofPrimitiveRoot_p]

/-- Subgroup order `q = 11` of `keyPairModTwentyThreeEleven`. -/
@[simp] theorem keyPairModTwentyThreeEleven_q : keyPairModTwentyThreeEleven.q = 11 := by
  dsimp only [keyPairModTwentyThreeEleven]
  rw [KeyPair.ofPrimitiveRoot_q]

/-- Generator `α = 2` of `keyPairModTwentyThreeEleven`. -/
@[simp] theorem keyPairModTwentyThreeEleven_alpha : keyPairModTwentyThreeEleven.alpha = 2 := by
  dsimp only [keyPairModTwentyThreeEleven]
  rw [KeyPair.ofPrimitiveRoot_alpha]
  decide

/-- Public key `y = 8` of `keyPairModTwentyThreeEleven`. -/
@[simp] theorem keyPairModTwentyThreeEleven_y : keyPairModTwentyThreeEleven.y = 8 := by
  dsimp only [keyPairModTwentyThreeEleven]
  rw [KeyPair.ofPrimitiveRoot_y]
  decide

/-- Secret key `x = 3` of `keyPairModTwentyThreeEleven`. -/
@[simp] theorem keyPairModTwentyThreeEleven_x : keyPairModTwentyThreeEleven.x = 3 := by
  dsimp only [keyPairModTwentyThreeEleven]
  rw [KeyPair.ofPrimitiveRoot_x]

/-- Concrete intended-domain witness for standard DSA (`dsaSign_verifies`) on `(p, q) = (23, 11)`
with `h(m) = 7` and `k = 5`. -/
theorem witness_dsa_verifies :
    DSAVerifies keyPairModTwentyThreeEleven.toPublicKey 7
      (dsaSign keyPairModTwentyThreeEleven 7 5) := by
  refine dsaSign_verifies keyPairModTwentyThreeEleven 7 5 (by decide)
    (by rw [keyPairModTwentyThreeEleven_q]; decide) ?_ ?_
  · rw [dsaSign_r, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha]
    decide
  · rw [dsaSign_s, dsaSign_r, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha, keyPairModTwentyThreeEleven_x,
      modDiv_eq_of_mul_eq_one (by decide) _ 5 9 (by decide)]
    decide

/-- Concrete intended-domain witness for Theorem 1 (`signTriple_verifies`) on `(p, q) = (23, 11)`
with `h(m) = 7`, `k = 4`, `l = 5`, yielding `(r, s, t) = (16, 9, 5)`. -/
theorem witness_theorem_one_verifies :
    Verifies keyPairModTwentyThreeEleven.toPublicKey 7
      (signTriple keyPairModTwentyThreeEleven 7 4 5) := by
  refine signTriple_verifies keyPairModTwentyThreeEleven 7 4 5 (by decide)
    (by rw [keyPairModTwentyThreeEleven_q]; decide) ?_ ?_
  · rw [signTriple_s, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha]
    decide
  · rw [signTriple_t, signTriple_r, signTriple_s, keyPairModTwentyThreeEleven_p,
      keyPairModTwentyThreeEleven_q, keyPairModTwentyThreeEleven_alpha,
      keyPairModTwentyThreeEleven_x, modDiv_eq_of_mul_eq_one (by decide) _ 5 9 (by decide)]
    decide

/-- Concrete intended-domain witness for Theorem 2 (`signGenTuple_verifies`) at `n = 3` on
`(p, q) = (23, 11)` with `h(m) = 7` and nonces `k = (4, 2, 5)`, yielding `(16, 4, 9, 9)`. -/
theorem witness_theorem_two_n3_verifies :
    GenVerifies keyPairModTwentyThreeEleven.toPublicKey 7
      (signGenTuple keyPairModTwentyThreeEleven (by decide : 2 ≤ 3) 7
        (fun j : Fin 3 ↦ if j.val = 0 then 4 else if j.val = 1 then 2 else 5)) := by
  let k : Fin 3 → ℕ := fun j ↦ if j.val = 0 then 4 else if j.val = 1 then 2 else 5
  refine signGenTuple_verifies keyPairModTwentyThreeEleven (by decide : 2 ≤ 3) 7 k
    (by decide) (by rw [keyPairModTwentyThreeEleven_q]; decide) ?_ ?_
  · rw [signGenTuple_r_penult]
    simp only [k, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha]
    decide
  · rw [signGenTuple_r_last, genSignLast_eq, Fin.sum_univ_two]
    change modDiv keyPairModTwentyThreeEleven.q
      (7 + keyPairModTwentyThreeEleven.x *
          genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨0, by decide⟩ +
        (k ⟨0, by decide⟩ *
            genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨1, by decide⟩ +
          k ⟨1, by decide⟩ *
            genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨2, by decide⟩))
      (k ⟨2, by decide⟩) ≠ 0
    have hk2 : k ⟨2, by decide⟩ = 5 := rfl
    have hr0 : genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨0, by decide⟩ =
        2 ^ 4 % 23 := by
      rw [genSignPrefix_lt _ _ _ (by decide), keyPairModTwentyThreeEleven_p,
        keyPairModTwentyThreeEleven_alpha]
      rfl
    have hr1 : genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨1, by decide⟩ =
        2 ^ 2 % 23 := by
      rw [genSignPrefix_lt _ _ _ (by decide), keyPairModTwentyThreeEleven_p,
        keyPairModTwentyThreeEleven_alpha]
      rfl
    have hr2 : genSignPrefix keyPairModTwentyThreeEleven.toPublicKey 3 k ⟨2, by decide⟩ =
        (2 ^ 5 % 23) % 11 := by
      rw [genSignPrefix_last _ _ _ (by decide), keyPairModTwentyThreeEleven_p,
        keyPairModTwentyThreeEleven_q, keyPairModTwentyThreeEleven_alpha]
      rfl
    rw [hk2, hr0, hr1, hr2, keyPairModTwentyThreeEleven_q, keyPairModTwentyThreeEleven_x,
      modDiv_eq_of_mul_eq_one (by decide) _ 5 9 (by decide)]
    decide

/-- Concrete intended-domain witness for Attack 5 (`attack5_existential_forgery`) on
`(p, q) = (23, 11)` with `(k, k', l, l') = (2, 1, 3, 2)`, forging `(r, s, t) = (9, 6, 2)` for
message `m = 5`. -/
theorem witness_attack5_forgery :
    Verifies keyPairModTwentyThreeEleven.toPublicKey
      (attack5Message keyPairModTwentyThreeEleven.toPublicKey 2 1 3 2)
      (attack5Signature keyPairModTwentyThreeEleven.toPublicKey 2 1 3 2) := by
  refine attack5_existential_forgery keyPairModTwentyThreeEleven.toPublicKey
    keyPairModTwentyThreeEleven.y_pow_q 2 1 3 2
    (by rw [keyPairModTwentyThreeEleven_q]; decide) ?_ ?_
  · simp only [attack5Signature, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha, keyPairModTwentyThreeEleven_y]
    decide
  · simp only [attack5Signature, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha, keyPairModTwentyThreeEleven_y]
    rw [modDiv_eq_of_mul_eq_one (by decide) _ 2 6 (by decide)]
    decide

/-- Concrete counterexample showing that Attack 1's literal congruence `a^x ≡ b [MOD q]`
(`main.tex:311-313`, where `a = α^{u₂} mod p` and `b = s * α^{-u₁} * r^{-u₃} mod p`) fails on the
valid signature `signTriple keyPairModTwentyThreeEleven 7 4 4` (`r = 16, s = 5, t = 5`): here
`a = 2`, `b = 14`, `a^x % 11 = 8 ≠ 3 = b % 11` (and `a^x % 23 = 8 ≠ 14`), because
`α^4 mod 23 = 16 ≥ 11` differs from `s = 5` modulo `23`. -/
theorem witness_attack1_mod_q_counterexample :
    Verifies keyPairModTwentyThreeEleven.toPublicKey 7
      (signTriple keyPairModTwentyThreeEleven 7 4 4) ∧
    let sig := signTriple keyPairModTwentyThreeEleven 7 4 4
    let pk := keyPairModTwentyThreeEleven.toPublicKey
    let u1 := verifyU1 pk 7 sig
    let u2 := verifyU2 pk sig
    let u3 := verifyU3 pk sig
    let a := pk.alpha ^ u2 % pk.p
    let b := (sig.s * (pk.alpha ^ (pk.q - u1)) * (sig.r ^ (pk.q - u3))) % pk.p
    a ^ keyPairModTwentyThreeEleven.x % pk.q ≠ b % pk.q := by
  have hr_eq : (signTriple keyPairModTwentyThreeEleven 7 4 4).r = 16 := by
    rw [signTriple_r, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_alpha]
    decide
  have hs_eq : (signTriple keyPairModTwentyThreeEleven 7 4 4).s = 5 := by
    rw [signTriple_s, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
      keyPairModTwentyThreeEleven_alpha]
    decide
  have ht_eq : (signTriple keyPairModTwentyThreeEleven 7 4 4).t = 5 := by
    rw [signTriple_t, hr_eq, hs_eq, keyPairModTwentyThreeEleven_q, keyPairModTwentyThreeEleven_x,
      modDiv_eq_of_mul_eq_one (by decide) _ 4 3 (by decide)]
  refine ⟨signTriple_verifies keyPairModTwentyThreeEleven 7 4 4 (by decide)
    (by rw [keyPairModTwentyThreeEleven_q]; decide) (by omega) (by omega), ?_⟩
  dsimp only
  have hu1 : verifyU1 keyPairModTwentyThreeEleven.toPublicKey 7
      (signTriple keyPairModTwentyThreeEleven 7 4 4) = 8 := by
    rw [verifyU1_eq_modDiv, ht_eq, keyPairModTwentyThreeEleven_q,
      modDiv_eq_of_mul_eq_one (by decide) 7 5 9 (by decide)]
  have hu2 : verifyU2 keyPairModTwentyThreeEleven.toPublicKey
      (signTriple keyPairModTwentyThreeEleven 7 4 4) = 1 := by
    rw [verifyU2_eq_modDiv, hr_eq, ht_eq, keyPairModTwentyThreeEleven_q,
      modDiv_eq_of_mul_eq_one (by decide) 16 5 9 (by decide)]
  have hu3 : verifyU3 keyPairModTwentyThreeEleven.toPublicKey
      (signTriple keyPairModTwentyThreeEleven 7 4 4) = 1 := by
    rw [verifyU3_eq_modDiv, hs_eq, ht_eq, keyPairModTwentyThreeEleven_q,
      modDiv_eq_of_mul_eq_one (by decide) 5 5 9 (by decide)]
  rw [hu1, hu2, hu3, hr_eq, hs_eq, keyPairModTwentyThreeEleven_p, keyPairModTwentyThreeEleven_q,
    keyPairModTwentyThreeEleven_alpha, keyPairModTwentyThreeEleven_x]
  decide

/-- Verification of the hash-value discrepancy in the numerical Example of Section 3.3
(`main.tex:265, 286, 294, 296`): the printed `u₁` and `t` satisfy
`(u₁ * t) % q = 123456789123456789123456789 ≠ 123456789`, showing that the Example was computed
with `h(m) = 123456789123456789123456789` rather than the printed `123456789`. -/
theorem example_section3_hash_discrepancy :
    let q : ℕ := 875964080856129786106302881659054003458244253873
    let t : ℕ := 556119013460694353294511753174948468444082504155
    let u1 : ℕ := 141694501602616348876138369891969021089672807186
    (u1 * t) % q = 123456789123456789123456789 ∧ (u1 * t) % q ≠ 123456789 := by
  dsimp only
  norm_num

end Papers.arxiv_2101_09494
