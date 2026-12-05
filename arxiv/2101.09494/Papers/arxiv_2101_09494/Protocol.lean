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

public import Papers.arxiv_2101_09494.Defs
public import Mathlib.Data.Nat.ModEq

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Standard DSA and the Zahhafi–Khadir 3-Parameter Signature Protocol (Theorem 1)

Formalizes Sections 2 and 3.1–3.3 of Leila Zahhafi and Omar Khadir,
*"A DSA-like digital signature protocol"* (`arXiv:2101.09494`), proved under standard Lean axioms:

* **Standard DSA (Section 2)**: soundness of DSA verification (`dsaSign_verifies`) and secret-key
  recovery under nonce reuse (`dsa_nonce_reuse_recovers_secret`, `main.tex:183-184`).
* **3-parameter protocol and Theorem 1 (Sections 3.2–3.3)**:
  * Equivalence between Bob's check `v = s` and signature congruence (1) (`verifies_iff_modEq`).
  * Constructive soundness of Alice's signing formula (2) (`signTriple_verifies`,
    `main.tex:217-232`).
  * Subgroup-sum non-divisibility (`PublicKey.sum_alpha_pow_mod_p_not_dvd_q`) and unconditional
    existence of non-degenerate nonces (`exists_k_signTriple_t_ne_zero`,
    `PublicKey.exists_l_alpha_pow_mod_q_ne_zero_of_le_cubic`).
  * Sharp existential forms of Theorem 1 (`theorem_one_exists_of_nondegenerate`,
    `theorem_one_exists_of_le_cubic`).
* **Sharpness counterexamples** (`keyPairModThreeTwo`, `no_signature_mod_three_two`,
  `keyPairModThirteenThree`, `all_nontrivial_alpha_pow_dvd_three_mod_thirteen`,
  `signTriple_mod_thirteen_three_not_verifies`) documenting boundary cases in
  `Papers/arxiv-2101.09494/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09494

/-! ### Section 2: Standard DSA Soundness and Nonce-Reuse Key Recovery -/

/-- Soundness of the standard DSA protocol (Sections 2.2–2.3, `main.tex:158-173`): if Alice signs
message hash `hm` with nonce `0 < k < q` and obtains nonzero `(r, s)`, then Bob accepts
`(r, s)`. -/
theorem dsaSign_verifies (kp : KeyPair) (hm k : ℕ)
    (hk_pos : 0 < k) (hk_lt : k < kp.q)
    (hr_ne : (dsaSign kp hm k).r ≠ 0) (hs_ne : (dsaSign kp hm k).s ≠ 0) :
    DSAVerifies kp.toPublicKey hm (dsaSign kp hm k) := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  have : NeZero kp.p := ⟨kp.prime_p.ne_zero⟩
  set sig := dsaSign kp hm k
  have hr_pos : 0 < sig.r := Nat.pos_of_ne_zero hr_ne
  have hr_lt : sig.r < kp.q := Nat.mod_lt _ kp.q_pos
  have hs_pos : 0 < sig.s := Nat.pos_of_ne_zero hs_ne
  have hs_lt : sig.s < kp.q := modDiv_lt kp.q_pos _ _
  refine ⟨⟨hr_pos, hr_lt, hs_pos, hs_lt⟩, ?_⟩
  set u1 := modDiv kp.q hm sig.s
  set u2 := modDiv kp.q sig.r sig.s
  have hk_ne : (k : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hk_pos hk_lt
  have hs_ne_z : (sig.s : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hs_pos hs_lt
  have hu1 : (u1 : ZMod kp.q) * (sig.s : ZMod kp.q) = (hm : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q hm hs_ne_z
  have hu2 : (u2 : ZMod kp.q) * (sig.s : ZMod kp.q) = (sig.r : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q sig.r hs_ne_z
  have hs_mul_k : (sig.s : ZMod kp.q) * (k : ZMod kp.q) =
      ((hm + kp.x * sig.r : ℕ) : ZMod kp.q) := by
    have hs_eq : sig.s = modDiv kp.q (hm + kp.x * sig.r) k := rfl
    rw [hs_eq]
    exact natCast_modDiv_mul kp.prime_q (hm + kp.x * sig.r) hk_ne
  have hexp : ((u1 + kp.x * u2 : ℕ) : ZMod kp.q) = (k : ZMod kp.q) := by
    refine mul_right_cancel₀ hs_ne_z ?_
    calc
      ((u1 + kp.x * u2 : ℕ) : ZMod kp.q) * (sig.s : ZMod kp.q)
          = (u1 : ZMod kp.q) * (sig.s : ZMod kp.q) +
            (kp.x : ZMod kp.q) * ((u2 : ZMod kp.q) * (sig.s : ZMod kp.q)) := by
              rw [Nat.cast_add, Nat.cast_mul]
              ring
      _ = (hm : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig.r : ZMod kp.q) := by
            rw [hu1, hu2]
      _ = ((hm + kp.x * sig.r : ℕ) : ZMod kp.q) := by
            rw [Nat.cast_add, Nat.cast_mul]
      _ = (sig.s : ZMod kp.q) * (k : ZMod kp.q) := hs_mul_k.symm
      _ = (k : ZMod kp.q) * (sig.s : ZMod kp.q) := mul_comm _ _
  have hmod_p_cast : ((kp.alpha ^ u1 * kp.y ^ u2 : ℕ) : ZMod kp.p) =
      ((kp.alpha ^ k : ℕ) : ZMod kp.p) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, kp.y_cast, ← pow_mul, ← pow_add,
      kp.toPublicKey.alpha_pow_eq_of_zmod_eq hexp, Nat.cast_pow]
  have hmod_p : (kp.alpha ^ u1 * kp.y ^ u2) % kp.p = kp.alpha ^ k % kp.p := by
    have hval := congrArg ZMod.val hmod_p_cast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  change ((kp.alpha ^ u1 * kp.y ^ u2) % kp.p) % kp.q = sig.r
  rw [hmod_p]
  rfl

/-- Nonce-reuse secret-key recovery in standard DSA (Section 2.4, `main.tex:183-184`): signing two
messages with the same nonce `0 < k < q` yielding nonzero `r` and distinct `s₁, s₂ mod q` reveals
both `k mod q` and Alice's secret key `x mod q`. -/
theorem dsa_nonce_reuse_recovers_secret (kp : KeyPair) (hm₁ hm₂ k : ℕ)
    (hk_pos : 0 < k) (hk_lt : k < kp.q)
    (hr_ne : (dsaSign kp hm₁ k).r ≠ 0)
    (hs_diff : ((dsaSign kp hm₁ k).s : ZMod kp.q) ≠ ((dsaSign kp hm₂ k).s : ZMod kp.q)) :
    (dsaSign kp hm₁ k).r = (dsaSign kp hm₂ k).r ∧
      (k : ZMod kp.q) = ((hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q)) *
        (((dsaSign kp hm₁ k).s : ZMod kp.q) - ((dsaSign kp hm₂ k).s : ZMod kp.q))⁻¹ ∧
      (kp.x : ZMod kp.q) =
        ((k : ZMod kp.q) * ((dsaSign kp hm₁ k).s : ZMod kp.q) - (hm₁ : ZMod kp.q)) *
          ((dsaSign kp hm₁ k).r : ZMod kp.q)⁻¹ := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  set sig₁ := dsaSign kp hm₁ k
  set sig₂ := dsaSign kp hm₂ k
  have hr_eq : sig₁.r = sig₂.r := rfl
  have hk_ne : (k : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hk_pos hk_lt
  have hr_lt : sig₁.r < kp.q := Nat.mod_lt _ kp.q_pos
  have hr_ne_z : (sig₁.r : ZMod kp.q) ≠ 0 :=
    natCast_ne_zero_of_pos_of_lt (Nat.pos_of_ne_zero hr_ne) hr_lt
  have heq₁ : (sig₁.s : ZMod kp.q) * (k : ZMod kp.q) =
      (hm₁ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) := by
    have h := natCast_modDiv_mul kp.prime_q (hm₁ + kp.x * sig₁.r) hk_ne
    rw [Nat.cast_add, Nat.cast_mul] at h
    exact h
  have heq₂ : (sig₂.s : ZMod kp.q) * (k : ZMod kp.q) =
      (hm₂ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) := by
    have h := natCast_modDiv_mul kp.prime_q (hm₂ + kp.x * sig₂.r) hk_ne
    rw [← hr_eq, Nat.cast_add, Nat.cast_mul] at h
    exact h
  have hsub : (k : ZMod kp.q) * ((sig₁.s : ZMod kp.q) - (sig₂.s : ZMod kp.q)) =
      (hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q) := by
    calc
      (k : ZMod kp.q) * ((sig₁.s : ZMod kp.q) - (sig₂.s : ZMod kp.q))
          = (sig₁.s : ZMod kp.q) * (k : ZMod kp.q) -
            (sig₂.s : ZMod kp.q) * (k : ZMod kp.q) := by ring
      _ = ((hm₁ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q)) -
          ((hm₂ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q)) := by
            rw [heq₁, heq₂]
      _ = (hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q) := by ring
  have hk_rec : (k : ZMod kp.q) = ((hm₁ : ZMod kp.q) - (hm₂ : ZMod kp.q)) *
      ((sig₁.s : ZMod kp.q) - (sig₂.s : ZMod kp.q))⁻¹ := by
    rw [← hsub, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs_diff), mul_one]
  have hx_mul : (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) =
      (k : ZMod kp.q) * (sig₁.s : ZMod kp.q) - (hm₁ : ZMod kp.q) := by
    calc
      (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q)
          = (hm₁ : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig₁.r : ZMod kp.q) -
            (hm₁ : ZMod kp.q) := by ring
      _ = (sig₁.s : ZMod kp.q) * (k : ZMod kp.q) - (hm₁ : ZMod kp.q) := by rw [← heq₁]
      _ = (k : ZMod kp.q) * (sig₁.s : ZMod kp.q) - (hm₁ : ZMod kp.q) := by ring
  have hx_rec : (kp.x : ZMod kp.q) =
      ((k : ZMod kp.q) * (sig₁.s : ZMod kp.q) - (hm₁ : ZMod kp.q)) *
        (sig₁.r : ZMod kp.q)⁻¹ := by
    rw [← hx_mul, mul_assoc, mul_inv_cancel₀ hr_ne_z, mul_one]
  exact ⟨hr_eq, hk_rec, hx_rec⟩

/-! ### Section 3.2–3.3: Verification Equation and Theorem 1 (Constructive Soundness) -/

/-- Bob's verification check `v = s` (Section 3.3, Step 5) is equivalent to signature congruence (1)
(`main.tex:212-216`) together with the range conditions `0 < r < p` and `0 < s, t < q`. -/
theorem verifies_iff_modEq (pk : PublicKey) (hm : ℕ) (sig : Signature) :
    Verifies pk hm sig ↔
      sig.InRange pk ∧
        (pk.alpha ^ verifyU1 pk hm sig * pk.y ^ verifyU2 pk sig *
          sig.r ^ verifyU3 pk sig) % pk.p ≡ sig.s [MOD pk.q] := by
  constructor
  · rintro ⟨hrange, hval⟩
    refine ⟨hrange, ?_⟩
    change ((pk.alpha ^ verifyU1 pk hm sig * pk.y ^ verifyU2 pk sig *
      sig.r ^ verifyU3 pk sig) % pk.p) % pk.q = sig.s % pk.q
    rw [Nat.mod_eq_of_lt hrange.2.2.2.1]
    exact hval
  · rintro ⟨hrange, hmod⟩
    refine ⟨hrange, ?_⟩
    change ((pk.alpha ^ verifyU1 pk hm sig * pk.y ^ verifyU2 pk sig *
      sig.r ^ verifyU3 pk sig) % pk.p) % pk.q = sig.s
    rw [← Nat.mod_eq_of_lt hrange.2.2.2.1]
    exact hmod

/-- **Theorem 1 (constructive soundness, Section 3.2, `main.tex:217-232`)**: for any nonces `k, l`
with `0 < l < q`, whenever Alice's triple `(r, s, t) = signTriple kp hm k l` constructed via
eq. (2) satisfies `s ≠ 0` and `t ≠ 0`, it lies in the valid range `0 < r < p`, `0 < s, t < q` and
verifies signature equation (1) (and Bob's verification procedure in Section 3.3). -/
theorem signTriple_verifies (kp : KeyPair) (hm k l : ℕ)
    (hl_pos : 0 < l) (hl_lt : l < kp.q)
    (hs_ne : (signTriple kp hm k l).s ≠ 0) (ht_ne : (signTriple kp hm k l).t ≠ 0) :
    Verifies kp.toPublicKey hm (signTriple kp hm k l) := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  have : NeZero kp.p := ⟨kp.prime_p.ne_zero⟩
  set sig := signTriple kp hm k l
  have hr_pos : 0 < sig.r := kp.toPublicKey.alpha_pow_mod_p_pos k
  have hr_lt : sig.r < kp.p := kp.toPublicKey.alpha_pow_mod_p_lt k
  have hs_pos : 0 < sig.s := Nat.pos_of_ne_zero hs_ne
  have hs_lt : sig.s < kp.q := Nat.mod_lt _ kp.q_pos
  have ht_pos : 0 < sig.t := Nat.pos_of_ne_zero ht_ne
  have ht_lt : sig.t < kp.q := modDiv_lt kp.q_pos _ _
  refine ⟨⟨hr_pos, hr_lt, hs_pos, hs_lt, ht_pos, ht_lt⟩, ?_⟩
  set u1 := verifyU1 kp.toPublicKey hm sig
  set u2 := verifyU2 kp.toPublicKey sig
  set u3 := verifyU3 kp.toPublicKey sig
  have hl_ne : (l : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hl_pos hl_lt
  have ht_ne_z : (sig.t : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt ht_pos ht_lt
  have hu1 : (u1 : ZMod kp.q) * (sig.t : ZMod kp.q) = (hm : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q hm ht_ne_z
  have hu2 : (u2 : ZMod kp.q) * (sig.t : ZMod kp.q) = (sig.r : ZMod kp.q) := by
    have h2 : u2 = modDiv kp.q sig.r sig.t := verifyU2_eq_modDiv kp.toPublicKey sig
    rw [h2]
    exact natCast_modDiv_mul kp.prime_q sig.r ht_ne_z
  have hu3 : (u3 : ZMod kp.q) * (sig.t : ZMod kp.q) = (sig.s : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q sig.s ht_ne_z
  have ht_mul_l : (sig.t : ZMod kp.q) * (l : ZMod kp.q) =
      ((hm + kp.x * sig.r + k * sig.s : ℕ) : ZMod kp.q) := by
    have ht_eq : sig.t = modDiv kp.q (hm + kp.x * sig.r + k * sig.s) l := rfl
    rw [ht_eq]
    exact natCast_modDiv_mul kp.prime_q (hm + kp.x * sig.r + k * sig.s) hl_ne
  have hexp : ((u1 + kp.x * u2 + k * u3 : ℕ) : ZMod kp.q) = (l : ZMod kp.q) := by
    refine mul_right_cancel₀ ht_ne_z ?_
    calc
      ((u1 + kp.x * u2 + k * u3 : ℕ) : ZMod kp.q) * (sig.t : ZMod kp.q)
          = (u1 : ZMod kp.q) * (sig.t : ZMod kp.q) +
            (kp.x : ZMod kp.q) * ((u2 : ZMod kp.q) * (sig.t : ZMod kp.q)) +
            (k : ZMod kp.q) * ((u3 : ZMod kp.q) * (sig.t : ZMod kp.q)) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
              ring
      _ = (hm : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig.r : ZMod kp.q) +
            (k : ZMod kp.q) * (sig.s : ZMod kp.q) := by
              rw [hu1, hu2, hu3]
      _ = ((hm + kp.x * sig.r + k * sig.s : ℕ) : ZMod kp.q) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      _ = (sig.t : ZMod kp.q) * (l : ZMod kp.q) := ht_mul_l.symm
      _ = (l : ZMod kp.q) * (sig.t : ZMod kp.q) := mul_comm _ _
  have hr_cast : (sig.r : ZMod kp.p) = (kp.alpha : ZMod kp.p) ^ k := by
    change ((kp.alpha ^ k % kp.p : ℕ) : ZMod kp.p) = (kp.alpha : ZMod kp.p) ^ k
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have hmod_p_cast : ((kp.alpha ^ u1 * kp.y ^ u2 * sig.r ^ u3 : ℕ) : ZMod kp.p) =
      ((kp.alpha ^ l : ℕ) : ZMod kp.p) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
      kp.y_cast, hr_cast, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      kp.toPublicKey.alpha_pow_eq_of_zmod_eq hexp, Nat.cast_pow]
  have hmod_p : (kp.alpha ^ u1 * kp.y ^ u2 * sig.r ^ u3) % kp.p = kp.alpha ^ l % kp.p := by
    have hval := congrArg ZMod.val hmod_p_cast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  change ((kp.alpha ^ u1 * kp.y ^ u2 * sig.r ^ u3) % kp.p) % kp.q = sig.s
  rw [hmod_p]
  rfl

/-! ### Subgroup-Sum Existence Theory and Sharp Existential Form of Theorem 1 -/

private lemma card_mul_succ_le_two_mul_sum (n : ℕ) :
    ∀ T : Finset ℕ, T.card = n → 0 ∉ T → n * (n + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction n with
  | zero =>
    intro T _ _
    omega
  | succ n ih =>
    intro T hcard h0
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set m := T.max' hne
    have hm_mem : m ∈ T := Finset.max'_mem T hne
    have hsub : T ⊆ Finset.Icc 1 m := by
      intro x hx
      refine Finset.mem_Icc.mpr ⟨?_, Finset.le_max' T x hx⟩
      exact Nat.pos_of_ne_zero fun hx0 ↦ h0 (hx0 ▸ hx)
    have : n + 1 ≤ m := by
      have hc := Finset.card_le_card hsub
      rw [hcard, Nat.card_Icc] at hc
      omega
    have hcard' : (T.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm_mem, hcard]
      rfl
    have h0' : 0 ∉ T.erase m := fun h ↦ h0 (Finset.mem_of_mem_erase h)
    have := ih (T.erase m) hcard' h0'
    have hsum : m + ∑ x ∈ T.erase m, x = ∑ x ∈ T, x :=
      Finset.add_sum_erase T (fun x ↦ x) hm_mem
    calc
      (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      _ ≤ 2 * (∑ x ∈ T.erase m, x) + 2 * m := by omega
      _ = 2 * ∑ x ∈ T, x := by rw [← hsum]; ring

/-- The integer sum `S = ∑_{k=0}^{q-1} (α^k mod p)` of canonical representatives of the order-`q`
subgroup `⟨α⟩ ⊂ (ℤ/pℤ)ˣ` satisfies `p ∣ S` and `0 < S < q * p`. -/
theorem PublicKey.sum_alpha_pow_mod_p_dvd_and_lt (pk : PublicKey) :
    pk.p ∣ ∑ k ∈ Finset.range pk.q, pk.alpha ^ k % pk.p ∧
      0 < ∑ k ∈ Finset.range pk.q, pk.alpha ^ k % pk.p ∧
      ∑ k ∈ Finset.range pk.q, pk.alpha ^ k % pk.p < pk.q * pk.p := by
  have : Fact pk.p.Prime := ⟨pk.prime_p⟩
  set S := ∑ k ∈ Finset.range pk.q, pk.alpha ^ k % pk.p
  have hS_cast : (S : ZMod pk.p) = ∑ k ∈ Finset.range pk.q, (pk.alpha : ZMod pk.p) ^ k := by
    dsimp only [S]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ZMod.natCast_mod, Nat.cast_pow]
  have hgeom : (S : ZMod pk.p) * ((pk.alpha : ZMod pk.p) - 1) = 0 := by
    rw [hS_cast, geom_sum_mul, pk.alpha_pow_q, sub_self]
  have hS_zero : (S : ZMod pk.p) = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr pk.alpha_cast_ne_one)
  have hp_dvd : pk.p ∣ S := (ZMod.natCast_eq_zero_iff S pk.p).mp hS_zero
  have hS_pos : 0 < S := by
    have h0_mem : 0 ∈ Finset.range pk.q := Finset.mem_range.mpr pk.q_pos
    have : pk.alpha ^ 0 % pk.p ≤ S :=
      Finset.single_le_sum (f := fun k ↦ pk.alpha ^ k % pk.p) (fun _ _ ↦ Nat.zero_le _) h0_mem
    have : pk.alpha ^ 0 % pk.p = 1 := by
      rw [pow_zero, Nat.mod_eq_of_lt pk.prime_p.one_lt]
    omega
  have hS_lt : S < pk.q * pk.p := by
    have hle : S ≤ ∑ _ ∈ Finset.range pk.q, (pk.p - 1) := by
      dsimp only [S]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have := pk.alpha_pow_mod_p_lt k
      omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    have := Nat.mul_lt_mul_of_pos_left (by have := pk.p_pos; omega : pk.p - 1 < pk.p) pk.q_pos
    omega
  exact ⟨hp_dvd, hS_pos, hS_lt⟩

/-- Because `S = ∑_{k=0}^{q-1} (α^k mod p) = c * p` with `1 ≤ c < q` and `p ≡ 1 [MOD q]`, the
subgroup sum is never divisible by `q`: `(S : ZMod q) ≠ 0`. -/
theorem PublicKey.sum_alpha_pow_mod_p_not_dvd_q (pk : PublicKey) :
    ((∑ k ∈ Finset.range pk.q, pk.alpha ^ k % pk.p : ℕ) : ZMod pk.q) ≠ 0 := by
  obtain ⟨⟨c, hc⟩, hpos, hlt⟩ := pk.sum_alpha_pow_mod_p_dvd_and_lt
  have hc_pos : 0 < c := by
    refine Nat.pos_of_ne_zero fun hc0 ↦ ?_
    rw [hc0, mul_zero] at hc
    omega
  have hc_lt : c < pk.q := by
    by_contra hge
    have hle : pk.q ≤ c := Nat.le_of_not_lt hge
    have : pk.q * pk.p ≤ pk.p * c := by
      rw [mul_comm pk.p c]
      exact Nat.mul_le_mul_right pk.p hle
    omega
  have hp_cast : (pk.p : ZMod pk.q) = 1 := by
    obtain ⟨m, hm⟩ := pk.q_dvd_pred_p
    have hp_eq : pk.p = pk.q * m + 1 := by
      have := pk.prime_p.one_lt
      omega
    rw [hp_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  rw [hc, Nat.cast_mul, hp_cast, one_mul]
  exact natCast_ne_zero_of_pos_of_lt hc_pos hc_lt

/-- For any odd prime `q` (`3 ≤ q`), any message hash `hm`, and any `0 < l < q`, there exists a
nonce `k < q` such that Alice's third parameter `t = (signTriple kp hm k l).t` is nonzero. -/
theorem exists_k_signTriple_t_ne_zero (kp : KeyPair) (hq3 : 3 ≤ kp.q) (hm l : ℕ)
    (hl_pos : 0 < l) (hl_lt : l < kp.q) :
    ∃ k < kp.q, (signTriple kp hm k l).t ≠ 0 := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  by_contra hall
  push Not at hall
  have hl_ne : (l : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hl_pos hl_lt
  set s := (kp.alpha ^ l % kp.p) % kp.q
  have hterm : ∀ k ∈ Finset.range kp.q,
      (hm : ZMod kp.q) + (kp.x : ZMod kp.q) * ((kp.alpha ^ k % kp.p : ℕ) : ZMod kp.q) +
        (k : ZMod kp.q) * (s : ZMod kp.q) = 0 := by
    intro k hk
    have ht0 : modDiv kp.q (hm + kp.x * (kp.alpha ^ k % kp.p) + k * s) l = 0 :=
      hall k (Finset.mem_range.mp hk)
    have hnum0 := (modDiv_eq_zero_iff kp.prime_q _ hl_ne).mp ht0
    simpa only [Nat.cast_add, Nat.cast_mul] using hnum0
  have hsum0 : ∑ k ∈ Finset.range kp.q,
      ((hm : ZMod kp.q) + (kp.x : ZMod kp.q) * ((kp.alpha ^ k % kp.p : ℕ) : ZMod kp.q) +
        (k : ZMod kp.q) * (s : ZMod kp.q)) = 0 :=
    Finset.sum_eq_zero hterm
  have hq_odd : Odd kp.q := kp.prime_q.odd_of_ne_two (by omega)
  have hsum_k : (∑ k ∈ Finset.range kp.q, (k : ZMod kp.q)) = 0 := by
    rw [← Nat.cast_sum, Finset.sum_range_id]
    obtain ⟨d, hd⟩ := hq_odd
    have hdiv : kp.q * (kp.q - 1) / 2 = kp.q * d := by
      have hmul : kp.q * (kp.q - 1) = 2 * (kp.q * d) := by
        have hsub : kp.q - 1 = 2 * d := by omega
        rw [hsub]
        ring
      rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
    rw [hdiv, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hsum_hm : (∑ _ ∈ Finset.range kp.q, (hm : ZMod kp.q)) = 0 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_hm, zero_add,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum_k, zero_mul, add_zero, ← Nat.cast_sum] at hsum0
  have hS_zero : ((∑ k ∈ Finset.range kp.q, kp.alpha ^ k % kp.p : ℕ) : ZMod kp.q) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left kp.x_cast_ne_zero
  exact kp.toPublicKey.sum_alpha_pow_mod_p_not_dvd_q hS_zero

/-- Sufficient cubic size condition guaranteeing a non-degenerate `l ∈ {1, ..., q - 1}` with
`q ∤ (α^l mod p)`: whenever `2 * p ≤ q ^ 2 * (q - 1)`, at least one nontrivial element of
`⟨α⟩ ⊂ (ℤ/pℤ)ˣ` is not divisible by `q`. -/
theorem PublicKey.exists_l_alpha_pow_mod_q_ne_zero_of_le_cubic (pk : PublicKey)
    (hbound : 2 * pk.p ≤ pk.q ^ 2 * (pk.q - 1)) :
    ∃ l, 0 < l ∧ l < pk.q ∧ (pk.alpha ^ l % pk.p) % pk.q ≠ 0 := by
  have : NeZero pk.q := ⟨pk.prime_q.ne_zero⟩
  by_contra hall
  push Not at hall
  set a : ℕ → ℕ := fun k ↦ pk.alpha ^ k % pk.p
  set S := ∑ k ∈ Finset.range pk.q, a k
  have hdvd_a : ∀ j ∈ Finset.range (pk.q - 1), pk.q ∣ a (j + 1) := by
    intro j hj
    have := Finset.mem_range.mp hj
    exact Nat.dvd_of_mod_eq_zero (hall (j + 1) (by omega) (by omega))
  have hS_split : S = (∑ j ∈ Finset.range (pk.q - 1), a (j + 1)) + 1 := by
    have hq_eq : pk.q = (pk.q - 1) + 1 := by
      have := pk.prime_q.one_lt
      omega
    have ha0 : a 0 = 1 := by
      dsimp only [a]
      rw [pow_zero, Nat.mod_eq_of_lt pk.prime_p.one_lt]
    change ∑ k ∈ Finset.range pk.q, a k = _
    conv_lhs => rw [hq_eq, Finset.sum_range_succ', ha0]
  -- Step 1: Deduce `S = p` from `S = c * p`, `1 ≤ c < q`, and `S ≡ 1 [MOD q]`.
  obtain ⟨⟨c, hc⟩, _, hS_lt⟩ := pk.sum_alpha_pow_mod_p_dvd_and_lt
  have hc_lt : c < pk.q := by
    by_contra hge
    have hle : pk.q ≤ c := Nat.le_of_not_lt hge
    have : pk.q * pk.p ≤ pk.p * c := by
      rw [mul_comm pk.p c]
      exact Nat.mul_le_mul_right pk.p hle
    omega
  have hp_cast : (pk.p : ZMod pk.q) = 1 := by
    obtain ⟨m, hm⟩ := pk.q_dvd_pred_p
    have hp_eq : pk.p = pk.q * m + 1 := by
      have := pk.prime_p.one_lt
      omega
    rw [hp_eq, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
  have hS_mod_q : (S : ZMod pk.q) = 1 := by
    rw [hS_split, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
    have hsum0 : (∑ j ∈ Finset.range (pk.q - 1), (a (j + 1) : ZMod pk.q)) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact (ZMod.natCast_eq_zero_iff (a (j + 1)) pk.q).mpr (hdvd_a j hj)
    rw [hsum0, zero_add]
  have hc_cast : (c : ZMod pk.q) = (1 : ℕ) := by
    have hSc : (S : ZMod pk.q) = (c : ZMod pk.q) := by
      change ((∑ k ∈ Finset.range pk.q, a k : ℕ) : ZMod pk.q) = _
      rw [hc, Nat.cast_mul, hp_cast, one_mul]
    rw [← hSc, hS_mod_q, Nat.cast_one]
  have hc_one : c = 1 := by
    have hval := congrArg ZMod.val hc_cast
    rwa [ZMod.val_natCast_of_lt hc_lt, ZMod.val_natCast_of_lt pk.prime_q.one_lt] at hval
  have : S = pk.p := by
    change ∑ k ∈ Finset.range pk.q, a k = pk.p
    rw [hc, hc_one, mul_one]
  -- Step 2: Lower-bound `∑_{j=0}^{q-2} a(j+1)` using `q - 1` distinct positive multiples of `q`.
  set b : ℕ → ℕ := fun j ↦ a (j + 1) / pk.q
  have hb_mul : ∀ j ∈ Finset.range (pk.q - 1), pk.q * b j = a (j + 1) := fun j hj ↦
    Nat.mul_div_cancel' (hdvd_a j hj)
  have hb_inj : Set.InjOn b (Finset.range (pk.q - 1)) := by
    intro j₁ hj₁ j₂ hj₂ hbj
    have := Finset.mem_range.mp hj₁
    have := Finset.mem_range.mp hj₂
    have ha_eq : a (j₁ + 1) = a (j₂ + 1) := by
      rw [← hb_mul j₁ hj₁, ← hb_mul j₂ hj₂, hbj]
    have hpow_eq : (pk.alpha : ZMod pk.p) ^ (j₁ + 1) = (pk.alpha : ZMod pk.p) ^ (j₂ + 1) := by
      have hcast : (a (j₁ + 1) : ZMod pk.p) = (a (j₂ + 1) : ZMod pk.p) :=
        congrArg (fun n : ℕ ↦ (n : ZMod pk.p)) ha_eq
      simpa only [a, ZMod.natCast_mod, Nat.cast_pow] using hcast
    have := pk.alpha_pow_injective (by omega) (by omega) hpow_eq
    omega
  set T := (Finset.range (pk.q - 1)).image b
  have hT_card : T.card = pk.q - 1 := by
    dsimp only [T]
    rw [Finset.card_image_of_injOn hb_inj, Finset.card_range]
  have h0_not_mem : 0 ∉ T := by
    intro hmem
    dsimp only [T] at hmem
    rcases Finset.mem_image.mp hmem with ⟨j, hj, hbj0⟩
    have ha0 : a (j + 1) = 0 := by
      rw [← hb_mul j hj, hbj0, mul_zero]
    exact (pk.alpha_pow_mod_p_pos (j + 1)).ne' ha0
  have hT_bound : (pk.q - 1) * pk.q ≤ 2 * ∑ x ∈ T, x := by
    have h := card_mul_succ_le_two_mul_sum (pk.q - 1) T hT_card h0_not_mem
    have hq1 : pk.q - 1 + 1 = pk.q := by
      have := pk.prime_q.one_lt
      omega
    rwa [hq1] at h
  have hT_sum : ∑ x ∈ T, x = ∑ j ∈ Finset.range (pk.q - 1), b j := by
    dsimp only [T]
    exact Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ hb_inj hj₁ hj₂ h
  have hsum_a : ∑ j ∈ Finset.range (pk.q - 1), a (j + 1) =
      pk.q * ∑ j ∈ Finset.range (pk.q - 1), b j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ (hb_mul j hj).symm
  have : pk.q ^ 2 * (pk.q - 1) ≤ 2 * (pk.p - 1) := by
    have hsum_eq : ∑ j ∈ Finset.range (pk.q - 1), a (j + 1) = pk.p - 1 := by omega
    calc
      pk.q ^ 2 * (pk.q - 1) = pk.q * ((pk.q - 1) * pk.q) := by ring
      _ ≤ pk.q * (2 * ∑ x ∈ T, x) := Nat.mul_le_mul_left pk.q hT_bound
      _ = 2 * (pk.q * ∑ j ∈ Finset.range (pk.q - 1), b j) := by rw [hT_sum]; ring
      _ = 2 * (pk.p - 1) := by rw [← hsum_a, hsum_eq]
  have := pk.prime_p.one_lt
  omega

/-- **Theorem 1 (sharp existential form, Section 3.2, `main.tex:217-220`)**: for any odd prime `q`
(`3 ≤ q`) admitting a non-degenerate exponent `0 < l < q` with `(α^l mod p) mod q ≠ 0`, Alice
can produce a valid signature triple `(r, s, t)` verifying eq. (1) for every message hash `hm`. -/
theorem theorem_one_exists_of_nondegenerate (kp : KeyPair) (hq3 : 3 ≤ kp.q)
    (hnd : ∃ l, 0 < l ∧ l < kp.q ∧ (kp.alpha ^ l % kp.p) % kp.q ≠ 0) (hm : ℕ) :
    ∃ sig : Signature, Verifies kp.toPublicKey hm sig := by
  obtain ⟨l, hl_pos, hl_lt, hs_ne⟩ := hnd
  obtain ⟨k, _, ht_ne⟩ := exists_k_signTriple_t_ne_zero kp hq3 hm l hl_pos hl_lt
  exact ⟨signTriple kp hm k l, signTriple_verifies kp hm k l hl_pos hl_lt hs_ne ht_ne⟩

/-- Unconditional existential corollary of Theorem 1 under the cubic parameter bound
`2 * p ≤ q ^ 2 * (q - 1)` (automatically satisfied for `384`- and `512`-bit `q` with `1024`-bit
`p`). -/
theorem theorem_one_exists_of_le_cubic (kp : KeyPair) (hq3 : 3 ≤ kp.q)
    (hbound : 2 * kp.p ≤ kp.q ^ 2 * (kp.q - 1)) (hm : ℕ) :
    ∃ sig : Signature, Verifies kp.toPublicKey hm sig :=
  theorem_one_exists_of_nondegenerate kp hq3
    (kp.toPublicKey.exists_l_alpha_pow_mod_q_ne_zero_of_le_cubic hbound) hm

/-! ### Sharpness Counterexamples for `## Formalization Notes` -/

/-- Valid `KeyPair` with `p = 3`, `q = 2`, `α = 2`, `x = 1`, `y = 2`, satisfying all algebraic key
hypotheses of Sections 2.1, 3.1 (omitting bit-length bounds), and 3.6. -/
def keyPairModThreeTwo : KeyPair where
  p := 3
  q := 2
  alpha := 2
  y := 2
  prime_p := by decide
  prime_q := by decide
  q_dvd_pred_p := by decide
  alpha_pos := by decide
  alpha_lt := by decide
  orderOf_alpha := by
    refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm₁ hm₂ ↦ ?_⟩
    interval_cases m
    decide
  y_pos := by decide
  y_lt := by decide
  x := 1
  x_pos := by decide
  x_lt := by decide
  y_eq := by decide

/-- Modulus `p = 3` of `keyPairModThreeTwo`. -/
@[simp] theorem keyPairModThreeTwo_p : keyPairModThreeTwo.p = 3 := by
  unfold keyPairModThreeTwo
  rfl

/-- Subgroup order `q = 2` of `keyPairModThreeTwo`. -/
@[simp] theorem keyPairModThreeTwo_q : keyPairModThreeTwo.q = 2 := by
  unfold keyPairModThreeTwo
  rfl

/-- Generator `α = 2` of `keyPairModThreeTwo`. -/
@[simp] theorem keyPairModThreeTwo_alpha : keyPairModThreeTwo.alpha = 2 := by
  unfold keyPairModThreeTwo
  rfl

/-- Public key `y = 2` of `keyPairModThreeTwo`. -/
@[simp] theorem keyPairModThreeTwo_y : keyPairModThreeTwo.y = 2 := by
  unfold keyPairModThreeTwo
  rfl

/-- Secret key `x = 1` of `keyPairModThreeTwo`. -/
@[simp] theorem keyPairModThreeTwo_x : keyPairModThreeTwo.x = 1 := by
  unfold keyPairModThreeTwo
  rfl

/-- Counterexample showing that the hypothesis `3 ≤ q` cannot be dropped in Theorem 1 (nor in
Section 3.6, Theorem 2 at `n = 2`): at `(p, q, α, x, y) = (3, 2, 2, 1, 2)` and `h(m) = 2 ∈ {1, 2}`,
no triple `(r, s, t)` with `0 < r < 3` and `0 < s, t < 2` satisfies signature equation (1). -/
theorem no_signature_mod_three_two :
    ¬ ∃ sig : Signature, Verifies keyPairModThreeTwo.toPublicKey 2 sig := by
  rintro ⟨⟨r, s, t⟩, ⟨hr0, hrp, hs0, hsq, ht0, htq⟩, hval⟩
  dsimp only at hr0 hrp hs0 hsq ht0 htq
  change r < 3 at hrp
  change s < 2 at hsq
  change t < 2 at htq
  have hs1 : s = 1 := by omega
  have ht1 : t = 1 := by omega
  subst hs1
  subst ht1
  interval_cases r
  · have h1 : verifyValue keyPairModThreeTwo.toPublicKey 2 ⟨1, 1, 1⟩ = 0 := by
      change ((2 ^ modDiv 2 2 1 * 2 ^ modDiv 2 (1 % 2) 1 * 1 ^ modDiv 2 1 1) % 3) % 2 = 0
      rw [modDiv_eq_of_mul_eq_one (by decide) 2 1 1 (by decide),
        modDiv_eq_of_mul_eq_one (by decide) (1 % 2) 1 1 (by decide)]
      decide
    exact absurd (h1.symm.trans hval) (by decide)
  · have h2 : verifyValue keyPairModThreeTwo.toPublicKey 2 ⟨2, 1, 1⟩ = 0 := by
      change ((2 ^ modDiv 2 2 1 * 2 ^ modDiv 2 (2 % 2) 1 * 2 ^ modDiv 2 1 1) % 3) % 2 = 0
      rw [modDiv_eq_of_mul_eq_one (by decide) 2 1 1 (by decide),
        modDiv_eq_of_mul_eq_one (by decide) (2 % 2) 1 1 (by decide),
        modDiv_eq_of_mul_eq_one (by decide) 1 1 1 (by decide)]
      decide
    exact absurd (h2.symm.trans hval) (by decide)

/-- Valid `KeyPair` with odd prime `q = 3`, `p = 13`, `α = 3`, `x = 1`, `y = 3`, where every
nontrivial power of `α` modulo `13` (`3^1 = 3`, `3^2 = 9`) is divisible by `3`. -/
def keyPairModThirteenThree : KeyPair where
  p := 13
  q := 3
  alpha := 3
  y := 3
  prime_p := by decide
  prime_q := by decide
  q_dvd_pred_p := by decide
  alpha_pos := by decide
  alpha_lt := by decide
  orderOf_alpha := by
    refine (orderOf_eq_iff (by decide)).mpr ⟨by decide, fun m hm₁ hm₂ ↦ ?_⟩
    interval_cases m <;> decide
  y_pos := by decide
  y_lt := by decide
  x := 1
  x_pos := by decide
  x_lt := by decide
  y_eq := by decide

/-- Modulus `p = 13` of `keyPairModThirteenThree`. -/
@[simp] theorem keyPairModThirteenThree_p : keyPairModThirteenThree.p = 13 := by
  unfold keyPairModThirteenThree
  rfl

/-- Subgroup order `q = 3` of `keyPairModThirteenThree`. -/
@[simp] theorem keyPairModThirteenThree_q : keyPairModThirteenThree.q = 3 := by
  unfold keyPairModThirteenThree
  rfl

/-- Generator `α = 3` of `keyPairModThirteenThree`. -/
@[simp] theorem keyPairModThirteenThree_alpha : keyPairModThirteenThree.alpha = 3 := by
  unfold keyPairModThirteenThree
  rfl

/-- Public key `y = 3` of `keyPairModThirteenThree`. -/
@[simp] theorem keyPairModThirteenThree_y : keyPairModThirteenThree.y = 3 := by
  unfold keyPairModThirteenThree
  rfl

/-- Secret key `x = 1` of `keyPairModThirteenThree`. -/
@[simp] theorem keyPairModThirteenThree_x : keyPairModThirteenThree.x = 1 := by
  unfold keyPairModThirteenThree
  rfl

/-- At `(p, q, α) = (13, 3, 3)`, every nontrivial exponent `l ∈ {1, 2}` produces
`(α^l mod 13) mod 3 = 0`, witnessing the necessity of the non-degeneracy hypothesis in Alice's
eq. (2) construction even for odd `q`. -/
theorem all_nontrivial_alpha_pow_dvd_three_mod_thirteen :
    ∀ l, 0 < l → l < keyPairModThirteenThree.q →
      (keyPairModThirteenThree.alpha ^ l % keyPairModThirteenThree.p) %
        keyPairModThirteenThree.q = 0 := by
  intro l hl0 hlq
  change l < 3 at hlq
  interval_cases l <;> decide

/-- Consequently, Alice's signing construction `signTriple` fails the range condition `0 < s < q`
for every message hash `hm` and every `0 < l < 3` at `(p, q, α) = (13, 3, 3)`. -/
theorem signTriple_mod_thirteen_three_not_verifies (hm k l : ℕ)
    (hl0 : 0 < l) (hlq : l < keyPairModThirteenThree.q) :
    ¬ Verifies keyPairModThirteenThree.toPublicKey hm
      (signTriple keyPairModThirteenThree hm k l) := by
  intro h
  have : (signTriple keyPairModThirteenThree hm k l).s = 0 :=
    all_nontrivial_alpha_pow_dvd_three_mod_thirteen l hl0 hlq
  have : 0 < (signTriple keyPairModThirteenThree hm k l).s := h.1.2.2.1
  omega

end Papers.arxiv_2101_09494
