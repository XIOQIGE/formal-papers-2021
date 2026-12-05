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

public import Papers.arxiv_2101_09494.Protocol
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generalized `(n + 1)`-Tuple Signature Protocol (Section 3.6, Theorem 2 & Remark 2)

Formalizes Section 3.6 of Leila Zahhafi and Omar Khadir, *"A DSA-like digital signature protocol"*
(`arXiv:2101.09494`, `main.tex:406-466`), proved under standard Lean axioms:

* **Generalized verification and Theorem 2 (constructive soundness)**: `genVerifies_iff_modEq`,
  `signGenTuple_verifies` (`main.tex:417-453`).
* **Specialization to `n = 2`**: `Signature.toGenTwo`, `genVerifyValue_two_eq`,
  `genVerifies_two_iff`, `signGenTuple_two_eq`, recovering Section 3.2–3.3 1-to-1.
* **Sharp existential form of Theorem 2 for all `n ≥ 2`**:
  `theorem_two_exists_of_nondegenerate`, `theorem_two_exists_of_le_cubic`, together with the
  sharpness counterexamples `no_genSignature_two_mod_three_two` and
  `signGenTuple_mod_thirteen_three_not_verifies` (`## Formalization Notes`).
* **Remark 2 (inner-product form of eq. (7), `main.tex:459-466`)**: `remark2VecU`, `remark2VecV`,
  `remark2_dotProduct_eq`, `remark2_genSignLast_eq_dotProduct` using Mathlib's `dotProduct`.
-/

public section

namespace Papers.arxiv_2101_09494

/-! ### Congruence Characterization -/

/-- Generalized verification `GenVerifies` is equivalent to the range conditions (6) together with
modular congruence (5) (`main.tex:417-426`). -/
theorem genVerifies_iff_modEq (pk : PublicKey) {n : ℕ} (hm : ℕ)
    (sig : GenSignature n) :
    GenVerifies pk hm sig ↔
      sig.InRange pk ∧
        ((pk.alpha ^ modDiv pk.q hm (sig.r ⟨n, by omega⟩) *
          pk.y ^ modDiv pk.q (sig.r ⟨0, by omega⟩) (sig.r ⟨n, by omega⟩) *
          ∏ i : Fin (n - 1),
            (sig.r ⟨i.val, by omega⟩) ^
              modDiv pk.q (sig.r ⟨i.val + 1, by omega⟩) (sig.r ⟨n, by omega⟩)) % pk.p) ≡
          sig.r ⟨n - 1, by omega⟩ [MOD pk.q] := by
  constructor
  · rintro ⟨hrange, hval⟩
    refine ⟨hrange, ?_⟩
    change genVerifyValue pk hm sig = sig.r ⟨n - 1, by omega⟩ % pk.q
    rw [Nat.mod_eq_of_lt hrange.2.2.1]
    exact hval
  · rintro ⟨hrange, hmod⟩
    refine ⟨hrange, ?_⟩
    change genVerifyValue pk hm sig = sig.r ⟨n - 1, by omega⟩
    rw [← Nat.mod_eq_of_lt hrange.2.2.1]
    exact hmod

/-! ### Theorem 2: Constructive Soundness of the Generalized Protocol -/

/-- **Theorem 2 (constructive soundness, Section 3.6, `main.tex:428-453`)**: for any `n ≥ 2`,
message hash `hm`, and nonces `k : Fin n → ℕ` with `0 < k_n < q`, whenever `r_n ≠ 0` and
`r_{n+1} ≠ 0`, Alice's `(n + 1)`-tuple `signGenTuple kp hn hm k` satisfies the bounds (6) and
verifies congruence (5). -/
theorem signGenTuple_verifies (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) (k : Fin n → ℕ)
    (hkn_pos : 0 < k ⟨n - 1, by omega⟩) (hkn_lt : k ⟨n - 1, by omega⟩ < kp.q)
    (hrn_ne : (signGenTuple kp hn hm k).r ⟨n - 1, by omega⟩ ≠ 0)
    (hrlast_ne : (signGenTuple kp hn hm k).r ⟨n, by omega⟩ ≠ 0) :
    GenVerifies kp.toPublicKey hm (signGenTuple kp hn hm k) := by
  have : Fact kp.q.Prime := ⟨kp.prime_q⟩
  have : NeZero kp.p := ⟨kp.prime_p.ne_zero⟩
  set sig := signGenTuple kp hn hm k with hsig
  set rLast := sig.r ⟨n, by omega⟩
  have hrn_pos : 0 < sig.r ⟨n - 1, by omega⟩ := Nat.pos_of_ne_zero hrn_ne
  have hrn_lt : sig.r ⟨n - 1, by omega⟩ < kp.q := by
    rw [hsig, signGenTuple_r_penult]
    exact Nat.mod_lt _ kp.q_pos
  have hrlast_pos : 0 < rLast := Nat.pos_of_ne_zero hrlast_ne
  have hrlast_lt : rLast < kp.q := by
    dsimp only [rLast]
    rw [hsig, signGenTuple_r_last]
    exact modDiv_lt kp.q_pos _ _
  have hrange : sig.InRange kp.toPublicKey := by
    refine ⟨fun i ↦ ?_, hrn_pos, hrn_lt, hrlast_pos, hrlast_lt⟩
    rw [hsig, signGenTuple_r_lt]
    exact ⟨kp.toPublicKey.alpha_pow_mod_p_pos _, kp.toPublicKey.alpha_pow_mod_p_lt _⟩
  refine ⟨hrange, ?_⟩
  set u0 := modDiv kp.q hm rLast
  set u1 := modDiv kp.q (sig.r ⟨0, by omega⟩) rLast
  set u : Fin (n - 1) → ℕ := fun i ↦ modDiv kp.q (sig.r ⟨i.val + 1, by omega⟩) rLast
  have hkn_ne : (k ⟨n - 1, by omega⟩ : ZMod kp.q) ≠ 0 :=
    natCast_ne_zero_of_pos_of_lt hkn_pos hkn_lt
  have hrlast_ne_z : (rLast : ZMod kp.q) ≠ 0 :=
    natCast_ne_zero_of_pos_of_lt hrlast_pos hrlast_lt
  have hu0 : (u0 : ZMod kp.q) * (rLast : ZMod kp.q) = (hm : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q hm hrlast_ne_z
  have hu1 : (u1 : ZMod kp.q) * (rLast : ZMod kp.q) = (sig.r ⟨0, by omega⟩ : ZMod kp.q) :=
    natCast_modDiv_mul kp.prime_q (sig.r ⟨0, by omega⟩) hrlast_ne_z
  have hui : ∀ i : Fin (n - 1),
      (u i : ZMod kp.q) * (rLast : ZMod kp.q) = (sig.r ⟨i.val + 1, by omega⟩ : ZMod kp.q) :=
    fun i ↦ natCast_modDiv_mul kp.prime_q (sig.r ⟨i.val + 1, by omega⟩) hrlast_ne_z
  have hrlast_mul : (rLast : ZMod kp.q) * (k ⟨n - 1, by omega⟩ : ZMod kp.q) =
      ((hm + kp.x * genSignPrefix kp.toPublicKey n k ⟨0, by omega⟩ +
        ∑ i : Fin (n - 1),
          k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩ : ℕ) :
        ZMod kp.q) := by
    have hlast_eq : rLast = genSignLast kp hn hm k := signGenTuple_r_last kp hn hm k
    rw [hlast_eq]
    exact natCast_modDiv_mul kp.prime_q _ hkn_ne
  have hexp : ((u0 + kp.x * u1 + ∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * u i : ℕ) : ZMod kp.q) =
      (k ⟨n - 1, by omega⟩ : ZMod kp.q) := by
    refine mul_right_cancel₀ hrlast_ne_z ?_
    have hsum_mul : ((∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * u i : ℕ) : ZMod kp.q) *
        (rLast : ZMod kp.q) =
        ((∑ i : Fin (n - 1),
          k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩ : ℕ) :
          ZMod kp.q) := by
      rw [Nat.cast_sum, Finset.sum_mul, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_mul, mul_assoc, hui i, ← Nat.cast_mul, hsig,
        signGenTuple_r_prefix kp hn hm k ⟨i.val + 1, by omega⟩]
    calc
      ((u0 + kp.x * u1 + ∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * u i : ℕ) : ZMod kp.q) *
          (rLast : ZMod kp.q)
          = (u0 : ZMod kp.q) * (rLast : ZMod kp.q) +
            (kp.x : ZMod kp.q) * ((u1 : ZMod kp.q) * (rLast : ZMod kp.q)) +
            ((∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * u i : ℕ) : ZMod kp.q) *
              (rLast : ZMod kp.q) := by
              rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul]
              ring
      _ = (hm : ZMod kp.q) + (kp.x : ZMod kp.q) * (sig.r ⟨0, by omega⟩ : ZMod kp.q) +
            ((∑ i : Fin (n - 1),
              k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩ : ℕ) :
              ZMod kp.q) := by
              rw [hu0, hu1, hsum_mul]
      _ = ((hm + kp.x * genSignPrefix kp.toPublicKey n k ⟨0, by omega⟩ +
            ∑ i : Fin (n - 1),
              k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩ : ℕ) :
            ZMod kp.q) := by
              rw [hsig, signGenTuple_r_prefix kp hn hm k ⟨0, by omega⟩, Nat.cast_add, Nat.cast_add,
                Nat.cast_mul]
      _ = (rLast : ZMod kp.q) * (k ⟨n - 1, by omega⟩ : ZMod kp.q) := hrlast_mul.symm
      _ = (k ⟨n - 1, by omega⟩ : ZMod kp.q) * (rLast : ZMod kp.q) := mul_comm _ _
  have hprod_cast : ((∏ i : Fin (n - 1), (sig.r ⟨i.val, by omega⟩) ^ u i : ℕ) : ZMod kp.p) =
      (kp.alpha : ZMod kp.p) ^ (∑ i : Fin (n - 1), k ⟨i.val, by omega⟩ * u i) := by
    rw [Nat.cast_prod]
    have hterm : ∀ i : Fin (n - 1),
        (((sig.r ⟨i.val, by omega⟩) ^ u i : ℕ) : ZMod kp.p) =
          (kp.alpha : ZMod kp.p) ^ (k ⟨i.val, by omega⟩ * u i) := by
      intro i
      rw [Nat.cast_pow, hsig, signGenTuple_r_lt kp hn hm k i, ZMod.natCast_mod, Nat.cast_pow,
        ← pow_mul]
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_pow_eq_pow_sum]
  have hmod_p_cast :
      ((kp.alpha ^ u0 * kp.y ^ u1 *
        ∏ i : Fin (n - 1), (sig.r ⟨i.val, by omega⟩) ^ u i : ℕ) : ZMod kp.p) =
      ((kp.alpha ^ (k ⟨n - 1, by omega⟩) : ℕ) : ZMod kp.p) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, kp.y_cast, hprod_cast,
      ← pow_mul, ← pow_add, ← pow_add, kp.toPublicKey.alpha_pow_eq_of_zmod_eq hexp, Nat.cast_pow]
  have hmod_p :
      (kp.alpha ^ u0 * kp.y ^ u1 *
        ∏ i : Fin (n - 1), (sig.r ⟨i.val, by omega⟩) ^ u i) % kp.p =
      kp.alpha ^ (k ⟨n - 1, by omega⟩) % kp.p := by
    have hval := congrArg ZMod.val hmod_p_cast
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hval
  change ((kp.alpha ^ u0 * kp.y ^ u1 *
    ∏ i : Fin (n - 1), (sig.r ⟨i.val, by omega⟩) ^ u i) % kp.p) % kp.q = sig.r ⟨n - 1, by omega⟩
  rw [hmod_p, hsig, signGenTuple_r_penult]

/-! ### Exact Specialization at `n = 2` -/

/-- Embeds a 3-parameter signature `(r, s, t)` as a generalized signature at `n = 2`. -/
@[expose] def Signature.toGenTwo (sig : Signature) : GenSignature 2 where
  r j := if j.val = 0 then sig.r else if j.val = 1 then sig.s else sig.t

/-- At `n = 2`, `genVerifyValue` coincides with `verifyValue`. -/
theorem genVerifyValue_two_eq (pk : PublicKey) (hm : ℕ) (sig : Signature) :
    genVerifyValue pk hm sig.toGenTwo = verifyValue pk hm sig := by
  rw [genVerifyValue_eq, verifyValue_eq, verifyU1_eq_modDiv, verifyU2_eq_modDiv,
    verifyU3_eq_modDiv, Fin.prod_univ_one]
  rfl

/-- At `n = 2`, generalized verification `GenVerifies` coincides with `Verifies`. -/
theorem genVerifies_two_iff (pk : PublicKey) (hm : ℕ) (sig : Signature) :
    GenVerifies pk hm sig.toGenTwo ↔ Verifies pk hm sig := by
  constructor
  · rintro ⟨⟨hfor, hrn0, hrnq, hlast0, hlastq⟩, hval⟩
    have hr := hfor ⟨0, by decide⟩
    rw [genVerifyValue_two_eq] at hval
    exact ⟨⟨hr.1, hr.2, hrn0, hrnq, hlast0, hlastq⟩, hval⟩
  · rintro ⟨⟨hr0, hrp, hs0, hsq, ht0, htq⟩, hval⟩
    refine ⟨⟨fun i ↦ ?_, hs0, hsq, ht0, htq⟩, ?_⟩
    · fin_cases i
      exact ⟨hr0, hrp⟩
    · rw [genVerifyValue_two_eq]
      exact hval

/-- At `n = 2`, Alice's generalized tuple `signGenTuple` coincides with `signTriple`. -/
theorem signGenTuple_two_eq (kp : KeyPair) (hm k l : ℕ) :
    signGenTuple kp (le_refl 2) hm (fun j ↦ if j.val = 0 then k else l) =
      (signTriple kp hm k l).toGenTwo := by
  ext j
  fin_cases j
  · rfl
  · rfl
  · change genSignLast kp (le_refl 2) hm (fun j ↦ if j.val = 0 then k else l) =
      (signTriple kp hm k l).t
    rw [genSignLast_eq, signTriple_t, signTriple_r, signTriple_s, Fin.sum_univ_one,
      genSignPrefix_lt _ _ _ (by decide), genSignPrefix_last _ _ _ (by decide)]
    rfl

/-! ### Sharp Existential Form of Theorem 2 and Counterexamples -/

/-- **Theorem 2 (sharp existential form, Section 3.6, `main.tex:428-432`)**: for any odd prime `q`
(`3 ≤ q`) admitting an exponent `0 < l < q` with `(α^l mod p) mod q ≠ 0`, any `n ≥ 2`, and any
message hash `hm`, Alice can determine an `(n + 1)`-tuple verifying eq. (5) and bounds (6). -/
theorem theorem_two_exists_of_nondegenerate (kp : KeyPair) (hq3 : 3 ≤ kp.q)
    (hnd : ∃ l, 0 < l ∧ l < kp.q ∧ (kp.alpha ^ l % kp.p) % kp.q ≠ 0)
    {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) :
    ∃ sig : GenSignature n, GenVerifies kp.toPublicKey hm sig := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨sig, hsig⟩ := theorem_one_exists_of_nondegenerate kp hq3 hnd hm
    exact ⟨sig.toGenTwo, (genVerifies_two_iff kp.toPublicKey hm sig).mpr hsig⟩
  · have : Fact kp.q.Prime := ⟨kp.prime_q⟩
    obtain ⟨l, hl_pos, hl_lt, hrn_ne⟩ := hnd
    have hl_ne : (l : ZMod kp.q) ≠ 0 := natCast_ne_zero_of_pos_of_lt hl_pos hl_lt
    set rn := (kp.alpha ^ l % kp.p) % kp.q
    have hrn_lt : rn < kp.q := Nat.mod_lt _ kp.q_pos
    have hrn_ne_z : (rn : ZMod kp.q) ≠ 0 :=
      natCast_ne_zero_of_pos_of_lt (Nat.pos_of_ne_zero hrn_ne) hrn_lt
    let kc : ℕ → Fin n → ℕ := fun c j ↦
      if j.val = n - 1 then l else if j.val = n - 2 then c else 0
    have hnum_eq : ∀ c : ℕ,
        hm + kp.x * genSignPrefix kp.toPublicKey n (kc c) ⟨0, by omega⟩ +
          ∑ i : Fin (n - 1),
            kc c ⟨i.val, by omega⟩ *
              genSignPrefix kp.toPublicKey n (kc c) ⟨i.val + 1, by omega⟩ =
          hm + kp.x + c * rn := by
      intro c
      have hr0 : genSignPrefix kp.toPublicKey n (kc c) ⟨0, by omega⟩ = 1 := by
        rw [genSignPrefix_lt _ _ _ (by dsimp only; omega)]
        dsimp only [kc]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_zero,
          Nat.mod_eq_of_lt kp.prime_p.one_lt]
      have hsum : ∑ i : Fin (n - 1),
          kc c ⟨i.val, by omega⟩ *
            genSignPrefix kp.toPublicKey n (kc c) ⟨i.val + 1, by omega⟩ = c * rn := by
        rw [Finset.sum_eq_single (⟨n - 2, by omega⟩ : Fin (n - 1))]
        · have hkc : kc c ⟨n - 2, by omega⟩ = c := by
            dsimp only [kc]
            rw [ite_eq_right (by omega), ite_eq_left rfl]
          have hr_last : genSignPrefix kp.toPublicKey n (kc c) ⟨n - 2 + 1, by omega⟩ = rn := by
            rw [genSignPrefix_last _ _ _ (by dsimp only; omega)]
            dsimp only [kc, rn]
            rw [ite_eq_left (by omega)]
          rw [hkc, hr_last]
        · intro i _ hi
          have hne : i.val ≠ n - 2 := fun h ↦ hi (Fin.ext h)
          have hkc0 : kc c ⟨i.val, by omega⟩ = 0 := by
            dsimp only [kc]
            rw [ite_eq_right (by omega), ite_eq_right hne]
          rw [hkc0, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ _) h
      rw [hr0, mul_one, hsum]
    have hexists_c : ∃ c : ℕ, ((hm + kp.x + c * rn : ℕ) : ZMod kp.q) ≠ 0 := by
      by_cases h0 : ((hm + kp.x : ℕ) : ZMod kp.q) = 0
      · refine ⟨1, ?_⟩
        rw [one_mul, Nat.cast_add, h0, zero_add]
        exact hrn_ne_z
      · exact ⟨0, by simpa only [zero_mul, add_zero] using h0⟩
    obtain ⟨c, hc_ne⟩ := hexists_c
    refine ⟨signGenTuple kp hn hm (kc c), signGenTuple_verifies kp hn hm (kc c) ?_ ?_ ?_ ?_⟩
    · dsimp only [kc]
      rw [ite_eq_left rfl]
      exact hl_pos
    · dsimp only [kc]
      rw [ite_eq_left rfl]
      exact hl_lt
    · rw [signGenTuple_r_penult]
      dsimp only [kc]
      rw [ite_eq_left rfl]
      exact hrn_ne
    · rw [signGenTuple_r_last, genSignLast_eq]
      have hkc_last : kc c ⟨n - 1, by omega⟩ = l := by
        dsimp only [kc]
        rw [ite_eq_left rfl]
      rw [hnum_eq c, hkc_last, ne_eq, modDiv_eq_zero_iff kp.prime_q _ hl_ne]
      exact hc_ne

/-- Unconditional existential corollary of Theorem 2 for all `n ≥ 2` under the cubic parameter
bound `2 * p ≤ q ^ 2 * (q - 1)`. -/
theorem theorem_two_exists_of_le_cubic (kp : KeyPair) (hq3 : 3 ≤ kp.q)
    (hbound : 2 * kp.p ≤ kp.q ^ 2 * (kp.q - 1)) {n : ℕ} (hn : 2 ≤ n) (hm : ℕ) :
    ∃ sig : GenSignature n, GenVerifies kp.toPublicKey hm sig :=
  theorem_two_exists_of_nondegenerate kp hq3
    (kp.toPublicKey.exists_l_alpha_pow_mod_q_ne_zero_of_le_cubic hbound) hn hm

/-- Counterexample showing that the literal unrestricted statement of Section 3.6, Theorem 2
(`main.tex:410-432`) fails at `n = 2`, `(p, q, α, x, y) = (3, 2, 2, 1, 2)`, and `h(m) = 2`:
no valid `3`-tuple satisfies eqs. (5)–(6). -/
theorem no_genSignature_two_mod_three_two :
    ¬ ∃ sig : GenSignature 2,
      GenVerifies keyPairModThreeTwo.toPublicKey 2 sig := by
  rintro ⟨sig, hsig⟩
  let s3 : Signature :=
    ⟨sig.r ⟨0, by decide⟩, sig.r ⟨1, by decide⟩, sig.r ⟨2, by decide⟩⟩
  have hEq : s3.toGenTwo = sig := by
    ext j
    fin_cases j <;> rfl
  rw [← hEq, genVerifies_two_iff] at hsig
  exact no_signature_mod_three_two ⟨s3, hsig⟩

/-- Counterexample for odd prime `q = 3` (`p = 13, α = 3`): for every `n ≥ 2`, message hash `hm`,
and nonce vector `k` with `0 < k_n < 3`, Alice's generalized construction `signGenTuple` fails
range condition (6) (`0 < r_n < q`). -/
theorem signGenTuple_mod_thirteen_three_not_verifies {n : ℕ} (hn : 2 ≤ n) (hm : ℕ)
    (k : Fin n → ℕ) (hkn0 : 0 < k ⟨n - 1, by omega⟩)
    (hknq : k ⟨n - 1, by omega⟩ < keyPairModThirteenThree.q) :
    ¬ GenVerifies keyPairModThirteenThree.toPublicKey hm
      (signGenTuple keyPairModThirteenThree hn hm k) := by
  intro h
  have : (signGenTuple keyPairModThirteenThree hn hm k).r ⟨n - 1, by omega⟩ = 0 := by
    rw [signGenTuple_r_penult]
    exact all_nontrivial_alpha_pow_dvd_three_mod_thirteen _ hkn0 hknq
  have : 0 < (signGenTuple keyPairModThirteenThree hn hm k).r ⟨n - 1, by omega⟩ :=
    h.1.2.1
  omega

/-! ### Remark 2: Inner-Product Form of Eq. (7) (`main.tex:459-466`) -/

/-- The vector `u = (k₀, k₁, ..., k_{n-1})` with `k₀ = x` from Remark 2 (`main.tex:459-461`). -/
@[expose] def remark2VecU (kp : KeyPair) {n : ℕ} (k : Fin n → ℕ) : Fin n → ℕ :=
  fun j ↦ if j.val = 0 then kp.x else k ⟨j.val - 1, by omega⟩

/-- The vector `v = (r₁, r₂, ..., r_n)` from Remark 2 (`main.tex:460-461`). -/
@[expose] def remark2VecV (pk : PublicKey) (n : ℕ) (k : Fin n → ℕ) : Fin n → ℕ :=
  genSignPrefix pk n k

/-- Inner-product identity of Remark 2 (`main.tex:462-466`):
`x * r₁ + ∑_{i=1}^{n-1} kᵢ * r_{i+1} = dotProduct u v`. -/
theorem remark2_dotProduct_eq (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℕ) :
    kp.x * genSignPrefix kp.toPublicKey n k ⟨0, by omega⟩ +
      ∑ i : Fin (n - 1),
        k ⟨i.val, by omega⟩ * genSignPrefix kp.toPublicKey n k ⟨i.val + 1, by omega⟩ =
      dotProduct (remark2VecU kp k) (remark2VecV kp.toPublicKey n k) := by
  change _ = ∑ j : Fin n, remark2VecU kp k j * remark2VecV kp.toPublicKey n k j
  let j0 : Fin n := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun j ↦ remark2VecU kp k j * remark2VecV kp.toPublicKey n k j) (Finset.mem_univ j0)]
  have h0 : remark2VecU kp k j0 * remark2VecV kp.toPublicKey n k j0 =
      kp.x * genSignPrefix kp.toPublicKey n k ⟨0, by omega⟩ := by
    dsimp only [remark2VecU, remark2VecV, j0]
    rw [ite_eq_left rfl]
  rw [h0]
  congr 1
  refine Finset.sum_bij (fun (i : Fin (n - 1)) _ ↦ (⟨i.val + 1, by omega⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro i _
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only [j0] at hval
    omega
  · intro i₁ _ i₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    exact Fin.ext (by omega)
  · intro j hj
    have : j.val ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    exact ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
  · intro i _
    dsimp only [remark2VecU, remark2VecV]
    rw [ite_eq_right (by omega)]
    have hidx : (⟨i.val, by omega⟩ : Fin n) = ⟨i.val + 1 - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx]

/-- Remark 2 formula (`main.tex:462-466`): `r_{n+1} = (h(m) + u · v) / k_n mod q`. -/
theorem remark2_genSignLast_eq_dotProduct (kp : KeyPair) {n : ℕ} (hn : 2 ≤ n)
    (hm : ℕ) (k : Fin n → ℕ) :
    genSignLast kp hn hm k =
      modDiv kp.q (hm + dotProduct (remark2VecU kp k) (remark2VecV kp.toPublicKey n k))
        (k ⟨n - 1, by omega⟩) := by
  rw [genSignLast_eq, add_assoc, remark2_dotProduct_eq kp hn k]

end Papers.arxiv_2101_09494
