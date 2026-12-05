module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan Thoi Minh Nguyen, "0",
   arXiv:2104.12255, https://arxiv.org/abs/2104.12255. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Signature.Aggregate
public import Papers.arxiv_2104_12255.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Sections 4–5: Splitting-Zero Attacks, FastAggregateVerify Dilemma, and Protocol Equivocation

Formalization of Sections 4, 4.1, and 5 (`main.tex:146–208`) of Quan Thoi Minh Nguyen, *"0"*
(`arXiv:2104.12255`), including direct connection to Boneh–Shoup's strong-binding aggregate
signature winning condition `Cslib.Crypto.AggregateSignature.sbAsigWin` from `CslibFrontier`.

## Main results

* **Core 2+1 splitting-zero attack (`main.tex:148–163`)**:
  `splitting_zero_keyValidate_and_pop`, `splitting_zero_sigs_cancel`,
  `splitting_zero_aggregateVerifyPoP`: two non-zero keys `X₁ = x₁ • P₁`, `X₂ = (-x₁) • P₁` pass
  both `KeyValidate` and `PopVerify`, yet an honest third user's signature `σ₃ = x₃ • H(m₃)`
  passes `AggregateVerifyPoP([X₁, X₂, X₃], [m, m, m₃], σ₃)` for every message `m` without signing
  `m`.
* **Equivocation / strong-binding failure (`main.tex:164`)**:
  `splitting_zero_equivocation` and `splitting_zero_wins_sbAsigWin` (proving
  `Cslib.Crypto.AggregateSignature.sbAsigWin = true` on distinct message vectors).
* **Reordering bypass of intermediate-zero and zero-signature checks (`main.tex:166`)**:
  `splitting_zero_reordered_aggregateVerifyPoP`,
  `splitting_zero_reordered_nonzero_prefixes`, and
  `exists_splitting_zero_reordered_nonzero_prefixes` (for every odd prime `r ≥ 3`).
* **Generalized subset & delayed `k`-party splitting-zero attacks (`main.tex:168, 175`)**:
  `subset_splitting_zero_pairing_eq`, `five_key_splitting_zero_attack`,
  `four_key_splitting_zero_attack`, and `delayed_collusion_splitting_zero`.
* **Section 4.1 `FastAggregateVerify` dilemma (`main.tex:177–186`)**:
  `fastAggregateVerify_consensus_discrepancy` (`py_ecc`/`blst` RFC v4 consensus bug),
  `fastAggregateVerifyUnchecked_universal_verify` (`herumi`/`milagro_bls` message-binding bug),
  `fastAggregateVerify_dilemma`, `fastAggregateVerify_key_binding_attack` &
  `fastAggregateVerify_key_binding_wins_sbAsigWin` (key-binding failure even in RFC v4), and
  `fastAggregateVerify_message_binding_of_sum_ne_zero` (message-binding preservation when
  `∑ Xᵢ ≠ 0`).
* **Section 5 protocol-layer equivocation (`main.tex:187–208`)**:
  `protocol_equivocation_attack`: one signature per key produces one aggregate signature accepted
  by arbitrary neighbors on pairwise distinct blocks.
-/

public section

namespace Papers.arxiv_2104_12255

universe u₁ u₂ uT uM

variable {r : ℕ} {G₁ : Type u₁} {G₂ : Type u₂} {GT : Type uT} {M : Type uM}
  [Fact r.Prime] [AddCommGroup G₁] [AddCommGroup G₂] [CommGroup GT]
  [Module (ZMod r) G₁] [Module (ZMod r) G₂]

/-! ### Section 4: Core Splitting-Zero Attack against `AggregateVerify` -/

/-- Non-zero splitting-zero keys `X₁ = x₁ • P₁` and `X₂ = (-x₁) • P₁` satisfy `KeyValidate`,
pass `PopVerify`, and sum to zero (`main.tex:151–160`). -/
theorem splitting_zero_keyValidate_and_pop (e : BilinearPairing r G₁ G₂ GT)
    (H' : G₁ → G₂) {x₁ : ZMod r} (hx₁ : x₁ ≠ 0) :
    keyValidate (e.publicKey x₁) ∧
      keyValidate (e.publicKey (-x₁)) ∧
      e.popVerify H' (e.publicKey x₁) (e.popProve H' x₁) ∧
      e.popVerify H' (e.publicKey (-x₁)) (e.popProve H' (-x₁)) ∧
      e.publicKey x₁ + e.publicKey (-x₁) = 0 := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  refine ⟨by rwa [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff],
    by rwa [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff],
    e.popVerify_popProve H' hx₁, e.popVerify_popProve H' hneg, ?_⟩
  rw [← e.publicKey_add, add_neg_cancel, e.publicKey_zero]

/-- For any message `m`, the individual signatures of `x₁` and `-x₁` cancel to `0`, so
`σ₁ + σ₂ + σ₃ = σ₃` (`main.tex:159–162`). -/
theorem splitting_zero_sigs_cancel (H : M → G₂) (x₁ : ZMod r) (m : M) (σ₃ : G₂) :
    blsSign H x₁ m + blsSign H (-x₁) m = 0 ∧
      blsAggregate [blsSign H x₁ m, blsSign H (-x₁) m, σ₃] = σ₃ := by
  have hc : blsSign H x₁ m + blsSign H (-x₁) m = 0 := by
    rw [← blsSign_add, add_neg_cancel, blsSign_zero]
  refine ⟨hc, ?_⟩
  simp only [blsAggregate_cons, blsAggregate_nil, add_zero, ← add_assoc, hc, zero_add]

/-- **Core 2+1 splitting-zero attack against PoP `AggregateVerify`** (`main.tex:148–163`):
for any non-zero attacker key `x₁` (with partner `x₂ = -x₁`) and any honest user `(x₃, m₃, σ₃)`
with `x₃ ≠ 0` and `σ₃ = x₃ • H(m₃)`, the honest signature `σ₃` alone passes
`aggregateVerifyPoP [X₁, X₂, X₃] [m, m, m₃] σ₃` for **every** message `m`. -/
theorem splitting_zero_aggregateVerifyPoP (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₃ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (m₃ m : M) :
    e.aggregateVerifyPoP H
      [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃]
      [m, m, m₃]
      (blsSign H x₃ m₃) := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  rw [e.aggregateVerifyPoP_iff, e.aggregateVerifyRaw_iff]
  refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;>
      simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
    · exact hx₁
    · exact hneg
    · exact hx₃
  · simp only [BilinearPairing.aggregatePairingProd_cons_cons,
      BilinearPairing.aggregatePairingProd_nil_left, mul_one, ← mul_assoc,
      ← BilinearPairing.pair_add_left, ← e.publicKey_add, add_neg_cancel, e.publicKey_zero,
      BilinearPairing.pair_zero_left, one_mul]
    exact (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₃ m₃)

/-- **Second attack scenario: message equivocation** (`main.tex:164`): for any two distinct
messages `m₁ ≠ m₂`, the single honest signature `σ₃` verifies for both `([X₁, X₂, X₃],
[m₁, m₁, m₃])` and `([X₁, X₂, X₃], [m₂, m₂, m₃])`, with valid `KeyValidate` and `PopVerify` for
all three keys. -/
theorem splitting_zero_equivocation (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (H' : G₁ → G₂) {x₁ x₃ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (m₃ m₁ m₂ : M) (hm : m₁ ≠ m₂) :
    ([m₁, m₁, m₃] ≠ [m₂, m₂, m₃]) ∧
      e.popVerify H' (e.publicKey x₁) (e.popProve H' x₁) ∧
      e.popVerify H' (e.publicKey (-x₁)) (e.popProve H' (-x₁)) ∧
      e.popVerify H' (e.publicKey x₃) (e.popProve H' x₃) ∧
      e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃]
        [m₁, m₁, m₃] (blsSign H x₃ m₃) ∧
      e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃]
        [m₂, m₂, m₃] (blsSign H x₃ m₃) := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  refine ⟨fun h ↦ hm (List.cons.inj h).1, e.popVerify_popProve H' hx₁,
    e.popVerify_popProve H' hneg, e.popVerify_popProve H' hx₃,
    splitting_zero_aggregateVerifyPoP e H hx₁ hx₃ m₃ m₁,
    splitting_zero_aggregateVerifyPoP e H hx₁ hx₃ m₃ m₂⟩

/-- **Failure of Boneh–Shoup Strong Binding (`Cslib.Crypto.AggregateSignature.sbAsigWin`)**
(`main.tex:164`): the splitting-zero equivocation pair directly satisfies `sbAsigWin = true`
(Boneh–Shoup Attack Game 15.3 from `CslibFrontier`). -/
theorem splitting_zero_wins_sbAsigWin {G₁' G₂' GT' M' : Type}
    [AddCommGroup G₁'] [AddCommGroup G₂'] [CommGroup GT']
    [Module (ZMod r) G₁'] [Module (ZMod r) G₂']
    [DecidableEq G₁'] [DecidableEq M']
    (e : BilinearPairing r G₁' G₂' GT') (H : M' → G₂')
    {x₁ x₃ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    (m₃ m₁ m₂ : M') (hm : m₁ ≠ m₂) :
    e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃]
        [m₁, m₁, m₃] (blsSign H x₃ m₃) ∧
      e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃]
        [m₂, m₂, m₃] (blsSign H x₃ m₃) ∧
      Cslib.Crypto.AggregateSignature.sbAsigWin true true
        [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃] [m₁, m₁, m₃]
        [e.publicKey x₁, e.publicKey (-x₁), e.publicKey x₃] [m₂, m₂, m₃] = true := by
  refine ⟨splitting_zero_aggregateVerifyPoP e H hx₁ hx₃ m₃ m₁,
    splitting_zero_aggregateVerifyPoP e H hx₁ hx₃ m₃ m₂, ?_⟩
  rw [Cslib.Crypto.AggregateSignature.sbAsigWin_eq_true_iff]
  refine ⟨fun h ↦ hm (List.cons.inj (Prod.mk.inj h).2).1, rfl, rfl, rfl, rfl⟩

/-! ### Section 4: Reordering Bypass of Intermediate-Zero and Zero-Signature Checks -/

/-- **Reordered splitting-zero attack** (`main.tex:166`, Appendix `blst` PoC `main.tex:271–272`):
placing `X₃` between `X₁` and `X₂` still passes `aggregateVerifyPoP [X₁, X₃, X₂] [m, m₃, m] σ₃`
for every message `m`, with non-zero aggregate signature `σ₃ ≠ 0` whenever `H(m₃) ≠ 0`. -/
theorem splitting_zero_reordered_aggregateVerifyPoP (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₃ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0) (m₃ m : M) :
    e.aggregateVerifyPoP H
      [e.publicKey x₁, e.publicKey x₃, e.publicKey (-x₁)]
      [m, m₃, m]
      (blsSign H x₃ m₃) := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  rw [e.aggregateVerifyPoP_iff, e.aggregateVerifyRaw_iff]
  refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl <;>
      simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
    · exact hx₁
    · exact hx₃
    · exact hneg
  · simp only [BilinearPairing.aggregatePairingProd_cons_cons,
      BilinearPairing.aggregatePairingProd_nil_left, mul_one]
    rw [mul_left_comm, ← BilinearPairing.pair_add_left, ← e.publicKey_add, add_neg_cancel,
      e.publicKey_zero, BilinearPairing.pair_zero_left, mul_one]
    exact (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₃ m₃)

/-- All non-empty prefix sums of the reordered signature list `[σ₁, σ₃, σ₂]` and reordered public
key list `[X₁, X₃, X₂]` are non-zero (`main.tex:166`) under the exact non-cancellation conditions,
defeating naive intermediate-zero checks as well as final zero-signature checks. -/
theorem splitting_zero_reordered_nonzero_prefixes (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₃ : ZMod r} (hx₁ : x₁ ≠ 0) (hx₃ : x₃ ≠ 0)
    {m₃ m : M} (hm : H m ≠ 0) (hm₃ : H m₃ ≠ 0)
    (hpk13 : x₁ + x₃ ≠ 0) (hsig13 : blsSign H x₁ m + blsSign H x₃ m₃ ≠ 0) :
    blsSign H x₁ m ≠ 0 ∧
      blsSign H x₁ m + blsSign H x₃ m₃ ≠ 0 ∧
      blsSign H x₁ m + blsSign H x₃ m₃ + blsSign H (-x₁) m ≠ 0 ∧
      e.publicKey x₁ ≠ 0 ∧
      e.publicKey x₁ + e.publicKey x₃ ≠ 0 ∧
      e.publicKey x₁ + e.publicKey x₃ + e.publicKey (-x₁) ≠ 0 := by
  have hσ₁ : blsSign H x₁ m ≠ 0 := blsSign_ne_zero H hx₁ hm
  have hσ₃ : blsSign H x₃ m₃ ≠ 0 := blsSign_ne_zero H hx₃ hm₃
  have hsum_sig : blsSign H x₁ m + blsSign H x₃ m₃ + blsSign H (-x₁) m = blsSign H x₃ m₃ := by
    rw [add_right_comm, ← blsSign_add, add_neg_cancel, blsSign_zero, zero_add]
  have hsum_pk : e.publicKey x₁ + e.publicKey x₃ + e.publicKey (-x₁) = e.publicKey x₃ := by
    rw [add_right_comm, ← e.publicKey_add, add_neg_cancel, e.publicKey_zero, zero_add]
  refine ⟨hσ₁, hsig13, by rw [hsum_sig]; exact hσ₃,
    by rwa [ne_eq, e.publicKey_eq_zero_iff],
    by rw [← e.publicKey_add, ne_eq, e.publicKey_eq_zero_iff]; exact hpk13,
    by rw [hsum_pk, ne_eq, e.publicKey_eq_zero_iff]; exact hx₃⟩

/-- For any odd prime order `r > 2` (such as BLS12-381's 255-bit prime order), given any honest
`x₃ ≠ 0`, `H(m) ≠ 0`, `H(m₃) ≠ 0`, there always exists a non-zero attacker key `x₁` making both
reordered intermediate signature sums non-zero while passing `aggregateVerifyPoP` (`main.tex:166`).
-/
theorem exists_splitting_zero_reordered_nonzero_prefixes (e : BilinearPairing r G₁ G₂ GT)
    (hr : 2 < r) (H : M → G₂) {x₃ : ZMod r} (hx₃ : x₃ ≠ 0)
    {m₃ m : M} (hm : H m ≠ 0) (hm₃ : H m₃ ≠ 0) :
    ∃ x₁ : ZMod r, x₁ ≠ 0 ∧
      e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey x₃, e.publicKey (-x₁)]
        [m, m₃, m] (blsSign H x₃ m₃) ∧
      blsSign H x₁ m ≠ 0 ∧
      blsSign H x₁ m + blsSign H x₃ m₃ ≠ 0 ∧
      blsSign H x₁ m + blsSign H x₃ m₃ + blsSign H (-x₁) m ≠ 0 := by
  obtain ⟨a, ha⟩ := e.gen₂_surjective (H m)
  obtain ⟨b, hb⟩ := e.gen₂_surjective (H m₃)
  dsimp only at ha hb
  have ha0 : a ≠ 0 := by
    intro h; apply hm; rw [← ha, h, zero_smul]
  have hcard : 2 < Fintype.card (ZMod r) := by simpa only [ZMod.card] using hr
  have hex : ∃ x₁ : ZMod r, x₁ ∉ ({0, -(x₃ * b * a⁻¹)} : Finset (ZMod r)) := by
    by_contra h
    push Not at h
    have hle : Fintype.card (ZMod r) ≤ ({0, -(x₃ * b * a⁻¹)} : Finset (ZMod r)).card := by
      calc
        Fintype.card (ZMod r) = (Finset.univ : Finset (ZMod r)).card := rfl
        _ ≤ ({0, -(x₃ * b * a⁻¹)} : Finset (ZMod r)).card :=
          Finset.card_le_card fun z _ ↦ h z
    have h2 : ({0, -(x₃ * b * a⁻¹)} : Finset (ZMod r)).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨x₁, hx₁mem⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁mem
  rcases hx₁mem with ⟨hx₁, hx₁bad⟩
  have hsig13 : blsSign H x₁ m + blsSign H x₃ m₃ ≠ 0 := by
    intro hzero
    have hs₁ : blsSign H x₁ m = (x₁ * a) • e.gen₂ := blsSign_of_hash_smul H x₁ a m e.gen₂ ha.symm
    have hs₃ : blsSign H x₃ m₃ = (x₃ * b) • e.gen₂ :=
      blsSign_of_hash_smul H x₃ b m₃ e.gen₂ hb.symm
    have hEq : (x₁ * a + x₃ * b) • e.gen₂ = 0 := by
      rwa [hs₁, hs₃, ← add_smul] at hzero
    have hcoef : x₁ * a + x₃ * b = 0 := (e.smul_gen₂_eq_zero_iff _).mp hEq
    apply hx₁bad
    have hmul : x₁ * a = -(x₃ * b) := eq_neg_of_add_eq_zero_left hcoef
    calc
      x₁ = x₁ * a * a⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      _ = -(x₃ * b) * a⁻¹ := by rw [hmul]
      _ = -(x₃ * b * a⁻¹) := neg_mul (x₃ * b) a⁻¹
  have hsum_sig : blsSign H x₁ m + blsSign H x₃ m₃ + blsSign H (-x₁) m = blsSign H x₃ m₃ := by
    rw [add_right_comm, ← blsSign_add, add_neg_cancel, blsSign_zero, zero_add]
  exact ⟨x₁, hx₁, splitting_zero_reordered_aggregateVerifyPoP e H hx₁ hx₃ m₃ m,
    blsSign_ne_zero H hx₁ hm, hsig13, by rw [hsum_sig]; exact blsSign_ne_zero H hx₃ hm₃⟩

/-! ### Section 4: Generalized Subset and Delayed `k`-Party Collusion Attacks -/

/-- **Generalized subset splitting-zero invariance** (`main.tex:168, 175`): for any finite family of
public keys `X : Fin n → G₁`, messages `ms : Fin n → M`, and colluding subset `S : Finset (Fin n)`
whose public keys satisfy `∑ i ∈ S, X i = 0`, replacing the messages on `S` with any common
message `m` leaves the aggregate pairing product invariant (with `S` contributing `1`). -/
theorem subset_splitting_zero_pairing_eq {n : ℕ} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (X : Fin n → G₁) (ms : Fin n → M) (S : Finset (Fin n))
    (hS : ∑ i ∈ S, X i = 0) (m : M) :
    ∏ i : Fin n, e.pair (X i) (H (if i ∈ S then m else ms i)) =
      ∏ i ∈ Sᶜ, e.pair (X i) (H (ms i)) := by
  classical
  have hpart :
      (∏ i : Fin n, e.pair (X i) (H (if i ∈ S then m else ms i))) =
        (∏ i ∈ S, e.pair (X i) (H (if i ∈ S then m else ms i))) *
          (∏ i ∈ Sᶜ, e.pair (X i) (H (if i ∈ S then m else ms i))) := by
    rw [← Finset.prod_mul_prod_compl S]
  rw [hpart]
  have hSprod : ∏ i ∈ S, e.pair (X i) (H (if i ∈ S then m else ms i)) = 1 := by
    calc
      ∏ i ∈ S, e.pair (X i) (H (if i ∈ S then m else ms i))
          = ∏ i ∈ S, e.pair (X i) (H m) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            simp only [hi, ↓reduceIte]
      _ = e.pair (∑ i ∈ S, X i) (H m) := (e.pair_finset_sum_left S X (H m)).symm
      _ = 1 := by rw [hS, e.pair_zero_left]
  have hCprod :
      ∏ i ∈ Sᶜ, e.pair (X i) (H (if i ∈ S then m else ms i)) =
        ∏ i ∈ Sᶜ, e.pair (X i) (H (ms i)) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hnot : i ∉ S := Finset.mem_compl.mp hi
    simp only [hnot, ↓reduceIte]
  rw [hSprod, one_mul, hCprod]

/-- **5-key non-contiguous splitting-zero attack (`X₁ + X₂ + X₅ = 0`, skipping `X₃, X₄`)**
(`main.tex:168, 175`): for non-zero keys `x₁, x₂, x₃, x₄, x₅` with `x₁ + x₂ + x₅ = 0`, the honest
aggregate signature `σ₃ + σ₄` of `(x₃, m₃)` and `(x₄, m₄)` verifies `[X₁, X₂, X₃, X₄, X₅]` on
`[m, m, m₃, m₄, m]` for every message `m`. -/
theorem five_key_splitting_zero_attack (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₂ x₃ x₄ x₅ : ZMod r}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0) (hx₅ : x₅ ≠ 0)
    (hsum : x₁ + x₂ + x₅ = 0) (m₃ m₄ m : M) :
    e.aggregateVerifyPoP H
      [e.publicKey x₁, e.publicKey x₂, e.publicKey x₃, e.publicKey x₄, e.publicKey x₅]
      [m, m, m₃, m₄, m]
      (blsAggregate [blsSign H x₃ m₃, blsSign H x₄ m₄]) := by
  rw [e.aggregateVerifyPoP_iff, e.aggregateVerifyRaw_iff]
  refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl <;>
      simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
    · exact hx₅
  · have hcancel : e.pair (e.publicKey x₁) (H m) * e.pair (e.publicKey x₂) (H m) *
        e.pair (e.publicKey x₅) (H m) = 1 := by
      rw [← BilinearPairing.pair_add_left, ← BilinearPairing.pair_add_left,
        ← e.publicKey_add, ← e.publicKey_add, hsum, e.publicKey_zero, e.pair_zero_left]
    simp only [blsAggregate_cons, blsAggregate_nil, add_zero, BilinearPairing.pair_add_right,
      BilinearPairing.aggregatePairingProd_cons_cons,
      BilinearPairing.aggregatePairingProd_nil_left, mul_one]
    have hrearr :
        e.pair (e.publicKey x₁) (H m) *
          (e.pair (e.publicKey x₂) (H m) *
            (e.pair (e.publicKey x₃) (H m₃) *
              (e.pair (e.publicKey x₄) (H m₄) * e.pair (e.publicKey x₅) (H m)))) =
        (e.pair (e.publicKey x₁) (H m) * e.pair (e.publicKey x₂) (H m) *
          e.pair (e.publicKey x₅) (H m)) *
          (e.pair (e.publicKey x₃) (H m₃) * e.pair (e.publicKey x₄) (H m₄)) := by
      ac_rfl
    have hv₃ := (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₃ m₃)
    have hv₄ := (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₄ m₄)
    rw [hrearr, hcancel, one_mul, hv₃, hv₄]

/-- **4-key non-contiguous splitting-zero attack (`X₂ + X₄ = 0`)** (`main.tex:168`): for non-zero
keys `x₁, x₂, x₃, x₄` with `x₂ + x₄ = 0`, the honest aggregate signature `σ₁ + σ₃` verifies
`[X₁, X₂, X₃, X₄]` on `[m₁, m, m₃, m]` for every message `m`. -/
theorem four_key_splitting_zero_attack (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x₂ x₃ x₄ : ZMod r}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0)
    (hsum : x₂ + x₄ = 0) (m₁ m₃ m : M) :
    e.aggregateVerifyPoP H
      [e.publicKey x₁, e.publicKey x₂, e.publicKey x₃, e.publicKey x₄]
      [m₁, m, m₃, m]
      (blsAggregate [blsSign H x₁ m₁, blsSign H x₃ m₃]) := by
  rw [e.aggregateVerifyPoP_iff, e.aggregateVerifyRaw_iff]
  refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_⟩
  · intro X hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl <;>
      simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
    · exact hx₁
    · exact hx₂
    · exact hx₃
    · exact hx₄
  · have hcancel : e.pair (e.publicKey x₂) (H m) * e.pair (e.publicKey x₄) (H m) = 1 := by
      rw [← BilinearPairing.pair_add_left, ← e.publicKey_add, hsum, e.publicKey_zero,
        e.pair_zero_left]
    simp only [blsAggregate_cons, blsAggregate_nil, add_zero, BilinearPairing.pair_add_right,
      BilinearPairing.aggregatePairingProd_cons_cons,
      BilinearPairing.aggregatePairingProd_nil_left, mul_one]
    have hrearr :
        e.pair (e.publicKey x₁) (H m₁) *
          (e.pair (e.publicKey x₂) (H m) *
            (e.pair (e.publicKey x₃) (H m₃) * e.pair (e.publicKey x₄) (H m))) =
        (e.pair (e.publicKey x₂) (H m) * e.pair (e.publicKey x₄) (H m)) *
          (e.pair (e.publicKey x₁) (H m₁) * e.pair (e.publicKey x₃) (H m₃)) := by
      ac_rfl
    have hv₁ := (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₁ m₁)
    have hv₃ := (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x₃ m₃)
    rw [hrearr, hcancel, one_mul, hv₁, hv₃]

/-- **Delayed / adaptive `k`-party collusion** (`main.tex:168`): given any existing list `xs` of
non-zero keys with `xs.sum ≠ 0`, generating a single closing key `-xs.sum` later yields a non-zero
key with valid `KeyValidate` and `PopVerify` whose public key cancels the sum of `xs`. -/
theorem delayed_collusion_splitting_zero (e : BilinearPairing r G₁ G₂ GT)
    (H' : G₁ → G₂) (xs : List (ZMod r)) (hxs : ∀ x ∈ xs, x ≠ 0) (hsum : xs.sum ≠ 0) :
    (-xs.sum ≠ 0) ∧
      (∀ x ∈ xs ++ [-xs.sum], keyValidate (e.publicKey x) ∧
        e.popVerify H' (e.publicKey x) (e.popProve H' x)) ∧
      ((xs ++ [-xs.sum]).map e.publicKey).sum = 0 := by
  have hlast : -xs.sum ≠ 0 := neg_ne_zero.mpr hsum
  refine ⟨hlast, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    have hne : x ≠ 0 := hx.elim (hxs x) (fun h ↦ h ▸ hlast)
    exact ⟨by rwa [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff],
      e.popVerify_popProve H' hne⟩
  · rw [e.publicKey_list_sum, List.sum_append, List.sum_singleton, add_neg_cancel,
      BilinearPairing.publicKey_zero]

/-! ### Section 4.1: Splitting-Zero Attack against `FastAggregateVerify` -/

/-- **Consensus bug for RFC v4 `FastAggregateVerify`** (`main.tex:181`, Appendix `TestConsensus`
`main.tex:281–307`, `py_ecc` & `blst`): for any splitting-zero pair `X₁ = x₁ • P₁`,
`X₂ = (-x₁) • P₁` (`x₁ ≠ 0`), aggregating honest signatures `σ₁ = x₁ • H(m)` and
`σ₂ = (-x₁) • H(m)` yields `σ = 0`, on which `fastAggregateVerifyRFC [X₁, X₂] m 0` is `False`
whereas `aggregateVerifyPoP [X₁, X₂] [m, m] 0` is `True`. -/
theorem fastAggregateVerify_consensus_discrepancy (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ : ZMod r} (hx₁ : x₁ ≠ 0) (m : M) :
    blsAggregate [blsSign H x₁ m, blsSign H (-x₁) m] = 0 ∧
      ¬ e.fastAggregateVerifyRFC H [e.publicKey x₁, e.publicKey (-x₁)] m 0 ∧
      e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁)] [m, m] 0 := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  have hagg : blsAggregate [blsSign H x₁ m, blsSign H (-x₁) m] = 0 := by
    simp only [blsAggregate_cons, blsAggregate_nil, add_zero, ← blsSign_add, add_neg_cancel,
      blsSign_zero]
  have hsum : ([e.publicKey x₁, e.publicKey (-x₁)] : List G₁).sum = 0 := by
    simp only [List.sum_cons, List.sum_nil, add_zero, ← e.publicKey_add, add_neg_cancel,
      e.publicKey_zero]
  refine ⟨hagg, ?_, ?_⟩
  · intro hrfc
    rw [e.fastAggregateVerifyRFC_iff] at hrfc
    exact keyValidate_iff.mp hrfc.2.2.1 hsum
  · rw [e.aggregateVerifyPoP_iff, e.aggregateVerifyRaw_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, rfl, ?_⟩
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl <;>
        simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
      · exact hx₁
      · exact hneg
    · simp only [BilinearPairing.aggregatePairingProd_cons_cons,
        BilinearPairing.aggregatePairingProd_nil_left, mul_one,
        ← BilinearPairing.pair_add_left, ← e.publicKey_add, add_neg_cancel, e.publicKey_zero,
        BilinearPairing.pair_zero_left, BilinearPairing.pair_zero_right]

/-- **Message-binding bug for unchecked `FastAggregateVerify`** (`main.tex:182`, `herumi` &
`milagro_bls`, Appendix `main.tex:312–372`): for any splitting-zero pair `X₁, X₂` (`x₁ ≠ 0`),
`fastAggregateVerifyUnchecked [X₁, X₂] m 0` holds for **every** message `m`. -/
theorem fastAggregateVerifyUnchecked_universal_verify (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ : ZMod r} (hx₁ : x₁ ≠ 0) (m : M) :
    e.fastAggregateVerifyUnchecked H [e.publicKey x₁, e.publicKey (-x₁)] m 0 := by
  have hpop := (fastAggregateVerify_consensus_discrepancy e H hx₁ m).2.2
  exact (e.aggregateVerifyPoP_replicate_iff_unchecked H
    [e.publicKey x₁, e.publicKey (-x₁)] m 0).mp hpop

/-- **Combined `FastAggregateVerify` dilemma** (`main.tex:180–183`): on a splitting-zero pair
`(X₁, X₂)` and `σ = 0`, RFC v4 `FastAggregateVerify` disagrees with `AggregateVerifyPoP`, while
unchecked `FastAggregateVerify` accepts `σ = 0` for every message `m` (breaking message binding). -/
theorem fastAggregateVerify_dilemma (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ : ZMod r} (hx₁ : x₁ ≠ 0) (m₁ m₂ : M) :
    (¬ e.fastAggregateVerifyRFC H [e.publicKey x₁, e.publicKey (-x₁)] m₁ 0 ∧
        e.aggregateVerifyPoP H [e.publicKey x₁, e.publicKey (-x₁)] [m₁, m₁] 0) ∧
      (e.fastAggregateVerifyUnchecked H [e.publicKey x₁, e.publicKey (-x₁)] m₁ 0 ∧
        e.fastAggregateVerifyUnchecked H [e.publicKey x₁, e.publicKey (-x₁)] m₂ 0) :=
  ⟨⟨(fastAggregateVerify_consensus_discrepancy e H hx₁ m₁).2.1,
      (fastAggregateVerify_consensus_discrepancy e H hx₁ m₁).2.2⟩,
    ⟨fastAggregateVerifyUnchecked_universal_verify e H hx₁ m₁,
      fastAggregateVerifyUnchecked_universal_verify e H hx₁ m₂⟩⟩

/-- **Key-binding attack against `FastAggregateVerify` (both RFC v4 and unchecked)**
(`main.tex:185`): for honest `x ≠ 0`, `σ' = x • H(m')`, and any splitting-zero pair `X₁, X₂`
(`x₁ ≠ 0`), `X₁ + X + X₂ = X ≠ 0`, so `σ'` passes BOTH `fastAggregateVerifyRFC [X₁, X, X₂] m' σ'`
and `fastAggregateVerifyRFC [X] m' σ'` (and likewise `fastAggregateVerifyUnchecked`), breaking key
binding even under RFC v4. -/
theorem fastAggregateVerify_key_binding_attack (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x : ZMod r} (hx₁ : x₁ ≠ 0) (hx : x ≠ 0) (m' : M) :
    ([e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] ≠ [e.publicKey x]) ∧
      e.fastAggregateVerifyRFC H [e.publicKey x] m' (blsSign H x m') ∧
      e.fastAggregateVerifyRFC H
        [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m' (blsSign H x m') ∧
      e.fastAggregateVerifyUnchecked H
        [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m' (blsSign H x m') := by
  have hneg : -x₁ ≠ 0 := neg_ne_zero.mpr hx₁
  have hsum :
      ([e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] : List G₁).sum = e.publicKey x := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [← add_assoc, add_right_comm, ← e.publicKey_add, add_neg_cancel, e.publicKey_zero,
      zero_add]
  have hvx := (e.verifyRaw_iff H _ _ _).mp (e.verifyRaw_sign H x m')
  have hsingle : e.fastAggregateVerifyRFC H [e.publicKey x] m' (blsSign H x m') := by
    rw [e.fastAggregateVerifyRFC_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_singleton] at hX
      rw [hX, keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
      exact hx
    · simp only [List.sum_cons, List.sum_nil, add_zero, keyValidate_iff, ne_eq,
        e.publicKey_eq_zero_iff]
      exact hx
    · simp only [List.sum_cons, List.sum_nil, add_zero]
      exact hvx
  have hrfc3 : e.fastAggregateVerifyRFC H
      [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m' (blsSign H x m') := by
    rw [e.fastAggregateVerifyRFC_iff]
    refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl <;>
        simp only [keyValidate_iff, ne_eq, e.publicKey_eq_zero_iff]
      · exact hx₁
      · exact hx
      · exact hneg
    · rw [keyValidate_iff, hsum, ne_eq, e.publicKey_eq_zero_iff]
      exact hx
    · rw [hsum]
      exact hvx
  exact ⟨fun h ↦ by injection h with _ htail; exact List.cons_ne_nil _ _ htail,
    hsingle, hrfc3, e.fastAggregateVerifyRFC_to_unchecked H hrfc3⟩

/-- **Key-binding attack wins `Cslib.Crypto.AggregateSignature.sbAsigWin`** (`main.tex:185`):
both `[X]` (message `[m']`) and `[X₁, X, X₂]` (messages `[m', m', m']`) verify the same `σ'`,
yielding `sbAsigWin = true`. -/
theorem fastAggregateVerify_key_binding_wins_sbAsigWin {G₁' G₂' GT' M' : Type}
    [AddCommGroup G₁'] [AddCommGroup G₂'] [CommGroup GT']
    [Module (ZMod r) G₁'] [Module (ZMod r) G₂']
    [DecidableEq G₁'] [DecidableEq M']
    (e : BilinearPairing r G₁' G₂' GT') (H : M' → G₂')
    {x₁ x : ZMod r} (hx₁ : x₁ ≠ 0) (hx : x ≠ 0) (m' : M') :
    e.fastAggregateVerifyRFC H [e.publicKey x] m' (blsSign H x m') ∧
      e.fastAggregateVerifyRFC H
        [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m' (blsSign H x m') ∧
      Cslib.Crypto.AggregateSignature.sbAsigWin true true
        [e.publicKey x] [m']
        [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] [m', m', m'] = true := by
  have hkb := fastAggregateVerify_key_binding_attack e H hx₁ hx m'
  refine ⟨hkb.2.1, hkb.2.2.1, ?_⟩
  rw [Cslib.Crypto.AggregateSignature.sbAsigWin_eq_true_iff]
  refine ⟨fun h ↦ ?_, rfl, rfl, rfl, rfl⟩
  have hlen := congrArg List.length (Prod.mk.inj h).1
  simp only [List.length_cons, List.length_nil] at hlen
  omega

/-- **Message-binding preservation in `FastAggregateVerify` when `pks.sum ≠ 0`** (`main.tex:185`):
if `fastAggregateVerifyRFC` accepts both `m₁` and `m₂` under the same `pks` and `σ`, then
`H m₁ = H m₂`. In particular, for `[X₁, X, X₂]` (`X₁ + X + X₂ = X ≠ 0`), the attacker cannot
change the message without changing `σ` (modulo collisions of `H`). -/
theorem fastAggregateVerify_message_binding_of_sum_ne_zero (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {pks : List G₁} {m₁ m₂ : M} {σ : G₂}
    (h₁ : e.fastAggregateVerifyRFC H pks m₁ σ) (h₂ : e.fastAggregateVerifyRFC H pks m₂ σ) :
    H m₁ = H m₂ := by
  rw [e.fastAggregateVerifyRFC_iff] at h₁ h₂
  exact e.pair_left_injective_of_ne_zero (keyValidate_iff.mp h₁.2.2.1)
    (h₁.2.2.2.symm.trans h₂.2.2.2)

/-- Specialization of message-binding preservation to `[X₁, X, X₂]` (`main.tex:185`). -/
theorem fastAggregateVerify_three_key_message_binding (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) {x₁ x : ZMod r} (hx : x ≠ 0) {m' m'' : M} {σ : G₂}
    (h₁ : e.fastAggregateVerifyUnchecked H
      [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m' σ)
    (h₂ : e.fastAggregateVerifyUnchecked H
      [e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] m'' σ) :
    H m' = H m'' := by
  rw [e.fastAggregateVerifyUnchecked_iff] at h₁ h₂
  have hsum :
      ([e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] : List G₁).sum = e.publicKey x := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [← add_assoc, add_right_comm, ← e.publicKey_add, add_neg_cancel, e.publicKey_zero,
      zero_add]
  have hne : ([e.publicKey x₁, e.publicKey x, e.publicKey (-x₁)] : List G₁).sum ≠ 0 := by
    rw [hsum, ne_eq, e.publicKey_eq_zero_iff]
    exact hx
  exact e.pair_left_injective_of_ne_zero hne (h₁.2.2.symm.trans h₂.2.2)

/-! ### Section 5: Protocol-Layer Equivocation Attack -/

/-- **Protocol-layer equivocation attack** (`main.tex:187–208`, Appendix `main.tex:374–411`):
two colluding block proposers `(x₀, -x₀)` (`x₀ ≠ 0`) and an honest proposer `x₂ ≠ 0` each send
**one** signature on `blk₀` to the aggregator (`σᵢ = xᵢ • H(blk₀)`), yielding a single aggregate
signature `aggSig = σ₀ + σ₁ + σ₂ = σ₂`. When the colluding proposers send arbitrary blocks
`neighborBlock j` to each neighbor `j : J`, every neighbor verifies
`aggregateVerifyPoP [X₀, X₁, X₂] [neighborBlock j, neighborBlock j, blk₀] aggSig` using the same
single `aggSig`. -/
theorem protocol_equivocation_attack {J : Type*} (e : BilinearPairing r G₁ G₂ GT)
    (H : M → G₂) (H' : G₁ → G₂) {x₀ x₂ : ZMod r} (hx₀ : x₀ ≠ 0) (hx₂ : x₂ ≠ 0)
    (blk₀ : M) (neighborBlock : J → M) :
    blsAggregate [blsSign H x₀ blk₀, blsSign H (-x₀) blk₀, blsSign H x₂ blk₀] =
        blsSign H x₂ blk₀ ∧
      e.popVerify H' (e.publicKey x₀) (e.popProve H' x₀) ∧
      e.popVerify H' (e.publicKey (-x₀)) (e.popProve H' (-x₀)) ∧
      e.popVerify H' (e.publicKey x₂) (e.popProve H' x₂) ∧
      ∀ j : J, e.aggregateVerifyPoP H
        [e.publicKey x₀, e.publicKey (-x₀), e.publicKey x₂]
        [neighborBlock j, neighborBlock j, blk₀]
        (blsAggregate [blsSign H x₀ blk₀, blsSign H (-x₀) blk₀, blsSign H x₂ blk₀]) := by
  have hneg : -x₀ ≠ 0 := neg_ne_zero.mpr hx₀
  have hagg : blsAggregate [blsSign H x₀ blk₀, blsSign H (-x₀) blk₀, blsSign H x₂ blk₀] =
      blsSign H x₂ blk₀ := (splitting_zero_sigs_cancel H x₀ blk₀ _).2
  refine ⟨hagg, e.popVerify_popProve H' hx₀, e.popVerify_popProve H' hneg,
    e.popVerify_popProve H' hx₂, fun j ↦ ?_⟩
  rw [hagg]
  exact splitting_zero_aggregateVerifyPoP e H hx₀ hx₂ blk₀ (neighborBlock j)

end Papers.arxiv_2104_12255
