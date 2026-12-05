module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Roman'kov, "Multiparty secret
   sharing based on hidden multipliers", arXiv:2108.06967, https://arxiv.org/abs/2108.06967.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2108_06967.HiddenMultiplier
public import Papers.arxiv_2108_06967.MultipartySchemes
public import Papers.arxiv_2108_06967.Primality

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Numerical Examples 2, 4, and 5 (Sections 3 & 4)

Formal verification of compiled Examples 2, 4, and 5 (`exa:1`, `exa:2`, `exa:3` at
`main.tex:193-200`, `237-243`, and `272-297`) of Vitaly Roman'kov,
*Multiparty secret sharing based on hidden multipliers* (`arXiv:2108.06967v1`), including
explicit compiled-source arithmetic discrepancy witnesses and repaired instantiations.

## Main results

* `Papers.arxiv_2108_06967.example1_prime`,
  `Papers.arxiv_2108_06967.example1_generators_eval`,
  `Papers.arxiv_2108_06967.example1_decrypt`,
  `Papers.arxiv_2108_06967.example1_order_discrepancies`, and
  `Papers.arxiv_2108_06967.example1_repaired`: Example 2 (`exa:1`, `p = 8317`), showing both
  that decryption works for `f = 3^77 = 3113`, `h = 3^108 = 4610` and that `3` has order `594`
  rather than `8316` (giving `orderOf 3113 = 54`, `orderOf 4610 = 11`), together with the repaired
  primitive root `g = 6` achieving exact orders `108` and `77`.
* `Papers.arxiv_2108_06967.example2_prime`,
  `Papers.arxiv_2108_06967.example2_discrepancies`, and
  `Papers.arxiv_2108_06967.example2_repaired`: Example 4 (`exa:2`, `p = 6091`), documenting the
  compiled arithmetic discrepancies (`orderOf 2 = 2030 ≠ 6090`, `2^3045 = 6090 ≠ 3045`,
  `2^2030 = 1 ≠ 4247`, `2^1218 = 3015 ≠ 5842`, `2^210 = 3904 ≠ 2901`, `2901^3 = 133 ≠ 5948`,
  `808^30 = 751 ≠ 5948`) and verifying the repaired Version 1 instantiation using the smallest
  primitive root `g = 7` modulo `6091`.
* `Papers.arxiv_2108_06967.example3_crt_and_orders`,
  `Papers.arxiv_2108_06967.example3_order_discrepancies`,
  `Papers.arxiv_2108_06967.example3_decrypt_and_security`, and
  `Papers.arxiv_2108_06967.example3_repaired`: Example 5 (`exa:3`, `n = 8317 * 31 = 257827`),
  verifying the CRT parameters, decryption steps, single-party non-recovery, inherited Example 2
  order discrepancies (`54` and `11` vs. `108` and `77`), and the repaired CRT instantiation with
  exact orders `108`, `77`, and `5`.
-/

public section

namespace Papers.arxiv_2108_06967

private lemma zmod_unit_pow_eq {n : ℕ} {a b : (ZMod n)ˣ} {k : ℕ}
    (h : (a : ZMod n) ^ k = (b : ZMod n)) : a ^ k = b := by
  ext
  simpa only [Units.val_pow_eq_pow_val] using h

private lemma zmod_unit_pow_ne_one {n : ℕ} {a : (ZMod n)ˣ} {k : ℕ}
    (h : (a : ZMod n) ^ k ≠ 1) : a ^ k ≠ 1 := by
  intro heq
  apply h
  have := congrArg Units.val heq
  simpa only [Units.val_pow_eq_pow_val, Units.val_one] using this

/-! ### Example 2 (`exa:1`, `main.tex:193-200`) -/

/-- Primality and factorization `8317 - 1 = 8316 = 2^2 * 3^3 * 7 * 11 = 108 * 77`
(`exa:1`, `main.tex:195`). -/
theorem example1_prime :
    Nat.Prime 8317 ∧ 8317 - 1 = 2 ^ 2 * 3 ^ 3 * 7 * 11 ∧ 8317 - 1 = 108 * 77 := by
  exact ⟨by norm_num, by decide, by decide⟩

private lemma zmod8317_3_pow_9 : (3 : ZMod 8317) ^ 9 = 3049 := by decide
private lemma zmod8317_3_pow_11 : (3 : ZMod 8317) ^ 11 = 2490 := by decide

private lemma zmod8317_3_pow_54 : (3 : ZMod 8317) ^ 54 = 4281 := by
  rw [show (54 : ℕ) = 9 * 6 by decide, pow_mul, zmod8317_3_pow_9]; decide

private lemma zmod8317_3_pow_77 : (3 : ZMod 8317) ^ 77 = 3113 := by
  rw [show (77 : ℕ) = 11 * 7 by decide, pow_mul, zmod8317_3_pow_11]; decide

private lemma zmod8317_3_pow_108 : (3 : ZMod 8317) ^ 108 = 4610 := by
  rw [show (108 : ℕ) = 54 * 2 by decide, pow_mul, zmod8317_3_pow_54]; decide

private lemma zmod8317_3_pow_198 : (3 : ZMod 8317) ^ 198 = 7030 := by
  have h99 : (3 : ZMod 8317) ^ 99 = (3049 : ZMod 8317) ^ 11 := by
    rw [show (99 : ℕ) = 9 * 11 by decide, pow_mul, zmod8317_3_pow_9]
  rw [show (198 : ℕ) = 99 * 2 by decide, pow_mul, h99]; decide

private lemma zmod8317_3_pow_297 : (3 : ZMod 8317) ^ 297 = 8316 := by
  have h99 : (3 : ZMod 8317) ^ 99 = (3049 : ZMod 8317) ^ 11 := by
    rw [show (99 : ℕ) = 9 * 11 by decide, pow_mul, zmod8317_3_pow_9]
  rw [show (297 : ℕ) = 99 * 3 by decide, pow_mul, h99]; decide

private lemma zmod8317_3_pow_594 : (3 : ZMod 8317) ^ 594 = 1 := by
  rw [show (594 : ℕ) = 297 * 2 by decide, pow_mul, zmod8317_3_pow_297]; decide

/-- Evaluation of `f = 3 ^ 77 = 3113`, `h = 3 ^ 108 = 4610`, and `77 * 101 = 7777 = 1 + 108 * 72`
in `ZMod 8317` (`exa:1`, `main.tex:195-196`). -/
theorem example1_generators_eval :
    (3 : ZMod 8317) ^ 77 = 3113 ∧
    (3 : ZMod 8317) ^ 108 = 4610 ∧
    77 * 101 = 7777 ∧
    7777 = 1 + 108 * 72 :=
  ⟨zmod8317_3_pow_77, zmod8317_3_pow_108, by decide, by decide⟩

/-- Order discrepancies in Example 2 (`exa:1`, `main.tex:195`):
in `(ZMod 8317)ˣ`, `3` has order `594 ≠ 8316` (so `3` does not generate `(ZMod 8317)ˣ`),
`f = 3113` has order `54 ≠ 108`, and `h = 4610` has order `11 ≠ 77`. -/
theorem example1_order_discrepancies :
    orderOf (ZMod.unitOfCoprime 3 (by decide) : (ZMod 8317)ˣ) = 594 ∧
    orderOf (ZMod.unitOfCoprime 3113 (by decide) : (ZMod 8317)ˣ) = 54 ∧
    orderOf (ZMod.unitOfCoprime 4610 (by decide) : (ZMod 8317)ˣ) = 11 := by
  set u3 : (ZMod 8317)ˣ := ZMod.unitOfCoprime 3 (by decide)
  set uf : (ZMod 8317)ˣ := ZMod.unitOfCoprime 3113 (by decide)
  set uh : (ZMod 8317)ˣ := ZMod.unitOfCoprime 4610 (by decide)
  have hu3_val : (u3 : ZMod 8317) = 3 := ZMod.coe_unitOfCoprime 3 (by decide)
  have huf_eq : u3 ^ 77 = uf :=
    zmod_unit_pow_eq (by rw [hu3_val, ZMod.coe_unitOfCoprime]; exact zmod8317_3_pow_77)
  have huh_eq : u3 ^ 108 = uh :=
    zmod_unit_pow_eq (by rw [hu3_val, ZMod.coe_unitOfCoprime]; exact zmod8317_3_pow_108)
  have hord3 : orderOf u3 = 594 := by
    refine orderOf_eq_of_pow_and_pow_div_prime
      (zmod_unit_pow_eq (by rw [hu3_val, Units.val_one]; exact zmod8317_3_pow_594)) ?_
    intro p hp hdvd
    have hcases : p = 2 ∨ p = 3 ∨ p = 11 := by
      have hfac : 594 = 2 * (3 ^ 3 * 11) := by decide
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases hp.dvd_mul.mp hrest with h3 | h11
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (hp.dvd_of_dvd_pow h3)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11))
    rcases hcases with rfl | rfl | rfl
    · exact zmod_unit_pow_ne_one (by rw [hu3_val, zmod8317_3_pow_297]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hu3_val, zmod8317_3_pow_198]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hu3_val, zmod8317_3_pow_54]; decide)
  have hord_f : orderOf uf = 54 := by
    rw [← huf_eq, orderOf_pow, hord3]; decide
  have hord_h : orderOf uh = 11 := by
    rw [← huh_eq, orderOf_pow, hord3]; decide
  exact ⟨hord3, hord_f, hord_h⟩

/-- Decryption correctness in Example 2 (`exa:1`, `main.tex:196-197`):
even though `orderOf 3113 = 54 ∣ 108` and `orderOf 4610 = 11 ∣ 77`, every `m = 3113 ^ i` and
`u = 4610 ^ j` satisfy `m ^ 108 = 1`, `u ^ 77 = 1`, and `(u * m) ^ 7777 = m`. -/
theorem example1_decrypt (i j : ℤ) :
    let f : (ZMod 8317)ˣ := ZMod.unitOfCoprime 3113 (by decide)
    let h : (ZMod 8317)ˣ := ZMod.unitOfCoprime 4610 (by decide)
    (f ^ i) ^ 108 = 1 ∧ (h ^ j) ^ 77 = 1 ∧ (h ^ j * f ^ i) ^ 7777 = f ^ i := by
  intro f h
  have hord := example1_order_discrepancies
  have hf108 : f ^ 108 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [hord.2.1]; decide)
  have hh77 : h ^ 77 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (by rw [hord.2.2]; decide)
  have hfi : (f ^ i) ^ 108 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hf108, one_zpow]
  have hhj : (h ^ j) ^ 77 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hh77, one_zpow]
  refine ⟨hfi, hhj, ?_⟩
  exact hiddenMultiplier_decrypt_of_pow (k := 108) (l := 77) (l' := 101) hfi hhj (by decide)

private lemma zmod8317_6_pow_7 : (6 : ZMod 8317) ^ 7 = 5475 := by decide
private lemma zmod8317_6_pow_9 : (6 : ZMod 8317) ^ 9 = 5809 := by decide

private lemma zmod8317_6_pow_77 : (6 : ZMod 8317) ^ 77 = 7015 := by
  rw [show (77 : ℕ) = 7 * 11 by decide, pow_mul, zmod8317_6_pow_7]; decide

private lemma zmod8317_6_pow_108 : (6 : ZMod 8317) ^ 108 = 7293 := by
  have h36 : (6 : ZMod 8317) ^ 36 = (5809 : ZMod 8317) ^ 4 := by
    rw [show (36 : ℕ) = 9 * 4 by decide, pow_mul, zmod8317_6_pow_9]
  rw [show (108 : ℕ) = 36 * 3 by decide, pow_mul, h36]; decide

private lemma zmod8317_6_pow_756 : (6 : ZMod 8317) ^ 756 = 4754 := by
  rw [show (756 : ℕ) = 108 * 7 by decide, pow_mul, zmod8317_6_pow_108]; decide

private lemma zmod8317_6_pow_1188 : (6 : ZMod 8317) ^ 1188 = 1538 := by
  rw [show (1188 : ℕ) = 108 * 11 by decide, pow_mul, zmod8317_6_pow_108]; decide

private lemma zmod8317_6_pow_2772 : (6 : ZMod 8317) ^ 2772 = 1286 := by
  have h462 : (6 : ZMod 8317) ^ 462 = (7015 : ZMod 8317) ^ 6 := by
    rw [show (462 : ℕ) = 77 * 6 by decide, pow_mul, zmod8317_6_pow_77]
  rw [show (2772 : ℕ) = 462 * 6 by decide, pow_mul, h462]; decide

private lemma zmod8317_6_pow_4158 : (6 : ZMod 8317) ^ 4158 = 8316 := by
  have h462 : (6 : ZMod 8317) ^ 462 = (7015 : ZMod 8317) ^ 6 := by
    rw [show (462 : ℕ) = 77 * 6 by decide, pow_mul, zmod8317_6_pow_77]
  rw [show (4158 : ℕ) = 462 * 9 by decide, pow_mul, h462]; decide

private lemma zmod8317_6_pow_8316 : (6 : ZMod 8317) ^ 8316 = 1 := by
  rw [show (8316 : ℕ) = 4158 * 2 by decide, pow_mul, zmod8317_6_pow_4158]; decide

/-- Repaired Example 2 (`exa:1`) with the smallest primitive root `g = 6` modulo `8317`:
`orderOf 6 = 8316`, `f' = 6 ^ 77 = 7015` has exact order `108`, `h' = 6 ^ 108 = 7293` has exact
order `77`, and decryption `(h' ^ j * f' ^ i) ^ 7777 = f' ^ i` holds for all `i, j : ℤ`. -/
theorem example1_repaired :
    let g : (ZMod 8317)ˣ := ZMod.unitOfCoprime 6 (by decide)
    let f' : (ZMod 8317)ˣ := g ^ 77
    let h' : (ZMod 8317)ˣ := g ^ 108
    orderOf g = 8316 ∧
    (f' : ZMod 8317) = 7015 ∧
    (h' : ZMod 8317) = 7293 ∧
    orderOf f' = 108 ∧
    orderOf h' = 77 ∧
    ∀ i j : ℤ, (h' ^ j * f' ^ i) ^ 7777 = f' ^ i := by
  intro g f' h'
  have hg_val : (g : ZMod 8317) = 6 := ZMod.coe_unitOfCoprime 6 (by decide)
  have hord_g : orderOf g = 8316 := by
    refine orderOf_eq_of_pow_and_pow_div_prime
      (zmod_unit_pow_eq (by rw [hg_val, Units.val_one]; exact zmod8317_6_pow_8316)) ?_
    intro p hp hdvd
    have hcases : p = 2 ∨ p = 3 ∨ p = 7 ∨ p = 11 := by
      have hfac : 8316 = 2 ^ 2 * (3 ^ 3 * (7 * 11)) := by decide
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2))
      · rcases hp.dvd_mul.mp hrest with h3 | hrest2
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
            (hp.dvd_of_dvd_pow h3)))
        · rcases hp.dvd_mul.mp hrest2 with h7 | h11
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)))
          · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h11)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod8317_6_pow_4158]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod8317_6_pow_2772]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod8317_6_pow_1188]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod8317_6_pow_756]; decide)
  have hord_f' : orderOf f' = 108 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 108 ∣ 8316)).1
  have hord_h' : orderOf h' = 77 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 77 ∣ 8316)).1
  refine ⟨hord_g, ?_, ?_, hord_f', hord_h', ?_⟩
  · simpa only [f', Units.val_pow_eq_pow_val, hg_val] using zmod8317_6_pow_77
  · simpa only [h', Units.val_pow_eq_pow_val, hg_val] using zmod8317_6_pow_108
  · intro i j
    have hf108 : (f' ^ i) ^ 108 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hord_f', pow_orderOf_eq_one, one_zpow]
    have hh77 : (h' ^ j) ^ 77 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hord_h', pow_orderOf_eq_one, one_zpow]
    exact hiddenMultiplier_decrypt_of_pow (k := 108) (l := 77) (l' := 101) hf108 hh77 (by decide)

/-! ### Example 4 (`exa:2`, `main.tex:237-243`) -/

/-- Primality and factorization `6091 - 1 = 6090 = 2 * 3 * 5 * 29 * 7` (`exa:2`, `main.tex:239`). -/
theorem example2_prime : Nat.Prime 6091 ∧ 6091 - 1 = 2 * 3 * 5 * 29 * 7 :=
  ⟨by norm_num, by decide⟩

private lemma zmod6091_2_pow_29 : (2 : ZMod 6091) ^ 29 = 4081 := by
  have h10 : (2 : ZMod 6091) ^ 10 = 1024 := by decide
  have h20 : (2 : ZMod 6091) ^ 20 = 1024 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by decide, pow_mul, h10]
  rw [show (29 : ℕ) = 20 + 9 by decide, pow_add, h20]; decide

private lemma zmod6091_2_pow_70 : (2 : ZMod 6091) ^ 70 = 1524 := by
  have h10 : (2 : ZMod 6091) ^ 10 = 1024 := by decide
  rw [show (70 : ℕ) = 10 * 7 by decide, pow_mul, h10]; decide

private lemma zmod6091_2_pow_203 : (2 : ZMod 6091) ^ 203 = 3076 := by
  rw [show (203 : ℕ) = 29 * 7 by decide, pow_mul, zmod6091_2_pow_29]; decide

private lemma zmod6091_2_pow_210 : (2 : ZMod 6091) ^ 210 = 3904 := by
  rw [show (210 : ℕ) = 70 * 3 by decide, pow_mul, zmod6091_2_pow_70]; decide

private lemma zmod6091_2_pow_290 : (2 : ZMod 6091) ^ 290 = 2500 := by
  rw [show (290 : ℕ) = 29 * 10 by decide, pow_mul, zmod6091_2_pow_29]; decide

private lemma zmod6091_2_pow_406 : (2 : ZMod 6091) ^ 406 = 2453 := by
  rw [show (406 : ℕ) = 203 * 2 by decide, pow_mul, zmod6091_2_pow_203]; decide

private lemma zmod6091_2_pow_1015 : (2 : ZMod 6091) ^ 1015 = 6090 := by
  rw [show (1015 : ℕ) = 203 * 5 by decide, pow_mul, zmod6091_2_pow_203]; decide

private lemma zmod6091_2_pow_1218 : (2 : ZMod 6091) ^ 1218 = 3015 := by
  rw [show (1218 : ℕ) = 406 * 3 by decide, pow_mul, zmod6091_2_pow_406]; decide

private lemma zmod6091_2_pow_2030 : (2 : ZMod 6091) ^ 2030 = 1 := by
  rw [show (2030 : ℕ) = 1015 * 2 by decide, pow_mul, zmod6091_2_pow_1015]; decide

private lemma zmod6091_2_pow_3045 : (2 : ZMod 6091) ^ 3045 = 6090 := by
  rw [show (3045 : ℕ) = 1015 * 3 by decide, pow_mul, zmod6091_2_pow_1015]; decide

/-- Arithmetic discrepancies in Example 4 (`exa:2`, `main.tex:239-242`):
`2` has order `2030 ≠ 6090` in `(ZMod 6091)ˣ`, and the published power and decryption values
disagree with arithmetic modulo `6091` (`2^3045 = 6090 ≠ 3045`, `2^2030 = 1 ≠ 4247`,
`2^1218 = 3015 ≠ 5842`, `2^210 = 3904 ≠ 2901`, `2901^3 = 133 ≠ 5948`, `808^30 = 751 ≠ 5948`). -/
theorem example2_discrepancies :
    orderOf (ZMod.unitOfCoprime 2 (by decide) : (ZMod 6091)ˣ) = 2030 ∧
    (2 : ZMod 6091) ^ 3045 = 6090 ∧ (6090 : ZMod 6091) ≠ 3045 ∧
    (2 : ZMod 6091) ^ 2030 = 1 ∧ (1 : ZMod 6091) ≠ 4247 ∧
    (2 : ZMod 6091) ^ 1218 = 3015 ∧ (3015 : ZMod 6091) ≠ 5842 ∧
    (2 : ZMod 6091) ^ 210 = 3904 ∧ (3904 : ZMod 6091) ≠ 2901 ∧
    (2901 : ZMod 6091) ^ 3 = 133 ∧ (133 : ZMod 6091) ≠ 5948 ∧
    (808 : ZMod 6091) ^ 30 = 751 ∧ (751 : ZMod 6091) ≠ 5948 := by
  set u2 : (ZMod 6091)ˣ := ZMod.unitOfCoprime 2 (by decide)
  have hu2_val : (u2 : ZMod 6091) = 2 := ZMod.coe_unitOfCoprime 2 (by decide)
  have hord2 : orderOf u2 = 2030 := by
    refine orderOf_eq_of_pow_and_pow_div_prime
      (zmod_unit_pow_eq (by rw [hu2_val, Units.val_one]; exact zmod6091_2_pow_2030)) ?_
    intro p hp hdvd
    have hcases : p = 2 ∨ p = 5 ∨ p = 7 ∨ p = 29 := by
      have hfac : 2030 = 2 * (5 * (7 * 29)) := by decide
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases hp.dvd_mul.mp hrest with h5 | hrest2
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5))
        · rcases hp.dvd_mul.mp hrest2 with h7 | h29
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7)))
          · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h29)))
    rcases hcases with rfl | rfl | rfl | rfl
    · exact zmod_unit_pow_ne_one (by rw [hu2_val, zmod6091_2_pow_1015]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hu2_val, zmod6091_2_pow_406]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hu2_val, zmod6091_2_pow_290]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hu2_val, zmod6091_2_pow_70]; decide)
  have h808 : (808 : ZMod 6091) ^ 30 = 751 := by
    rw [show (30 : ℕ) = 5 * 6 by decide, pow_mul]
    have h5 : (808 : ZMod 6091) ^ 5 = 3824 := by decide
    rw [h5]; decide
  exact ⟨hord2, zmod6091_2_pow_3045, by decide, zmod6091_2_pow_2030, by decide,
    zmod6091_2_pow_1218, by decide, zmod6091_2_pow_210, by decide,
    by decide, by decide, h808, by decide⟩

private lemma zmod6091_7_pow_29 : (7 : ZMod 6091) ^ 29 = 2932 := by
  have h10 : (7 : ZMod 6091) ^ 10 = 5124 := by decide
  have h20 : (7 : ZMod 6091) ^ 20 = 5124 ^ 2 := by
    rw [show (20 : ℕ) = 10 * 2 by decide, pow_mul, h10]
  rw [show (29 : ℕ) = 20 + 9 by decide, pow_add, h20]; decide

private lemma zmod6091_7_pow_203 : (7 : ZMod 6091) ^ 203 = 3071 := by
  rw [show (203 : ℕ) = 29 * 7 by decide, pow_mul, zmod6091_7_pow_29]; decide

private lemma zmod6091_7_pow_210 : (7 : ZMod 6091) ^ 210 = 1624 := by
  have h7 : (7 : ZMod 6091) ^ 7 = 1258 := by decide
  have h42 : (7 : ZMod 6091) ^ 42 = 1258 ^ 6 := by
    rw [show (42 : ℕ) = 7 * 6 by decide, pow_mul, h7]
  rw [show (210 : ℕ) = 42 * 5 by decide, pow_mul, h42]; decide

private lemma zmod6091_7_pow_870 : (7 : ZMod 6091) ^ 870 = 2500 := by
  have h174 : (7 : ZMod 6091) ^ 174 = (2932 : ZMod 6091) ^ 6 := by
    rw [show (174 : ℕ) = 29 * 6 by decide, pow_mul, zmod6091_7_pow_29]
  rw [show (870 : ℕ) = 174 * 5 by decide, pow_mul, h174]; decide

private lemma zmod6091_7_pow_1218 : (7 : ZMod 6091) ^ 1218 = 5392 := by
  rw [show (1218 : ℕ) = 203 * 6 by decide, pow_mul, zmod6091_7_pow_203]; decide

private lemma zmod6091_7_pow_2030 : (7 : ZMod 6091) ^ 2030 = 5346 := by
  rw [show (2030 : ℕ) = 203 * 10 by decide, pow_mul, zmod6091_7_pow_203]; decide

private lemma zmod6091_7_pow_3045 : (7 : ZMod 6091) ^ 3045 = 6090 := by
  have h1015 : (7 : ZMod 6091) ^ 1015 = (3071 : ZMod 6091) ^ 5 := by
    rw [show (1015 : ℕ) = 203 * 5 by decide, pow_mul, zmod6091_7_pow_203]
  rw [show (3045 : ℕ) = 1015 * 3 by decide, pow_mul, h1015]; decide

private lemma zmod6091_7_pow_6090 : (7 : ZMod 6091) ^ 6090 = 1 := by
  rw [show (6090 : ℕ) = 3045 * 2 by decide, pow_mul, zmod6091_7_pow_3045]; decide

/-- Repaired Example 4 (`exa:2`) using the smallest primitive root `g = 7` modulo `6091`:
`orderOf 7 = 6090`, `u₁ = 7^3045 = 6090` (order `2`), `u₂ = 7^2030 = 5346` (order `3`),
`u₃ = 7^1218 = 5392` (order `5`), `f = 7^210 = 1624` (order `29`), and the Version 1 ciphertext
`c = u₁ * u₂^2 * u₃^2 * f^3 = 191` recovers `m = f^3 = 4880` via `c ^ 30 = m` for `{0, 1, 2}`
while every proper sub-coalition fails. -/
theorem example2_repaired :
    let g : (ZMod 6091)ˣ := ZMod.unitOfCoprime 7 (by decide)
    let u₁ : (ZMod 6091)ˣ := g ^ 3045
    let u₂ : (ZMod 6091)ˣ := g ^ 2030
    let u₃ : (ZMod 6091)ˣ := g ^ 1218
    let f : (ZMod 6091)ˣ := g ^ 210
    let t : Fin 3 → ℕ := ![2, 3, 5]
    let v : Fin 3 → (ZMod 6091)ˣ := ![u₁, u₂ ^ 2, u₃ ^ 2]
    let m : (ZMod 6091)ˣ := f ^ 3
    let c : (ZMod 6091)ˣ := version1Ciphertext t Finset.univ v m
    orderOf g = 6090 ∧
    orderOf u₁ = 2 ∧ orderOf u₂ = 3 ∧ orderOf u₃ = 5 ∧ orderOf f = 29 ∧
    (u₁ : ZMod 6091) = 6090 ∧ (u₂ : ZMod 6091) = 5346 ∧
    (u₃ : ZMod 6091) = 5392 ∧ (f : ZMod 6091) = 1624 ∧
    (m : ZMod 6091) = 4880 ∧ (c : ZMod 6091) = 191 ∧
    version1Eval t Finset.univ c = m ∧
    ∀ C : Finset (Fin 3), C ⊂ Finset.univ → version1Eval t C c ≠ m := by
  intro g u₁ u₂ u₃ f t v m c
  have hg_val : (g : ZMod 6091) = 7 := ZMod.coe_unitOfCoprime 7 (by decide)
  have hord_g : orderOf g = 6090 := by
    refine orderOf_eq_of_pow_and_pow_div_prime
      (zmod_unit_pow_eq (by rw [hg_val, Units.val_one]; exact zmod6091_7_pow_6090)) ?_
    intro p hp hdvd
    have hcases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 29 := by
      have hfac : 6090 = 2 * (3 * (5 * (7 * 29))) := by decide
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h2 | hrest
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
      · rcases hp.dvd_mul.mp hrest with h3 | hrest2
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3))
        · rcases hp.dvd_mul.mp hrest2 with h5 | hrest3
          · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h5)))
          · rcases hp.dvd_mul.mp hrest3 with h7 | h29
            · exact Or.inr (Or.inr (Or.inr (Or.inl
                ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr
                ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h29))))
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod6091_7_pow_3045]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod6091_7_pow_2030]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod6091_7_pow_1218]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod6091_7_pow_870]; decide)
    · exact zmod_unit_pow_ne_one (by rw [hg_val, zmod6091_7_pow_210]; decide)
  have hord_u₁ : orderOf u₁ = 2 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 2 ∣ 6090)).1
  have hord_u₂ : orderOf u₂ = 3 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 3 ∣ 6090)).1
  have hord_u₃ : orderOf u₃ = 5 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 5 ∣ 6090)).1
  have hord_f : orderOf f = 29 :=
    (orderOf_generator_pow_div hord_g (by decide) (by decide : 29 ∣ 6090)).1
  have hu₁_val : (u₁ : ZMod 6091) = 6090 := by
    simpa only [u₁, Units.val_pow_eq_pow_val, hg_val] using zmod6091_7_pow_3045
  have hu₂_val : (u₂ : ZMod 6091) = 5346 := by
    simpa only [u₂, Units.val_pow_eq_pow_val, hg_val] using zmod6091_7_pow_2030
  have hu₃_val : (u₃ : ZMod 6091) = 5392 := by
    simpa only [u₃, Units.val_pow_eq_pow_val, hg_val] using zmod6091_7_pow_1218
  have hf_val : (f : ZMod 6091) = 1624 := by
    simpa only [f, Units.val_pow_eq_pow_val, hg_val] using zmod6091_7_pow_210
  have hm_val : (m : ZMod 6091) = 4880 := by
    simp only [m, Units.val_pow_eq_pow_val, hf_val]; decide
  have hc_val : (c : ZMod 6091) = 191 := by
    have hprod : c = u₁ * u₂ ^ 2 * u₃ ^ 2 * m := by
      change version1Ciphertext t Finset.univ v m = _
      rw [version1Ciphertext_univ, Fin.prod_univ_three]
      rfl
    rw [hprod]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hu₁_val, hu₂_val, hu₃_val, hm_val]
    decide
  have hv_pow : ∀ i ∈ (Finset.univ : Finset (Fin 3)), v i ^ t i = 1 := by
    intro i _
    fin_cases i
    · change u₁ ^ 2 = 1
      exact hord_u₁ ▸ pow_orderOf_eq_one u₁
    · change (u₂ ^ 2) ^ 3 = 1
      rw [← pow_mul, mul_comm, pow_mul, ← hord_u₂, pow_orderOf_eq_one, one_pow]
    · change (u₃ ^ 2) ^ 5 = 1
      rw [← pow_mul, mul_comm, pow_mul, ← hord_u₃, pow_orderOf_eq_one, one_pow]
  have hm_pow : m ^ 29 = 1 := by
    simp only [m]
    rw [← pow_mul, mul_comm, pow_mul, ← hord_f, pow_orderOf_eq_one, one_pow]
  have hrec : version1Eval t Finset.univ c = m :=
    version1_recover_sub_one (d := 29) (by decide) hv_pow hm_pow
  refine ⟨hord_g, hord_u₁, hord_u₂, hord_u₃, hord_f, hu₁_val, hu₂_val, hu₃_val, hf_val,
    hm_val, hc_val, hrec, ?_⟩
  intro C hC
  obtain ⟨i₀, hi₀U, hi₀C⟩ := Finset.exists_of_ssubset hC
  have hF_pow : ∀ x ∈ Subgroup.zpowers f, x ^ 29 = 1 := by
    rintro x ⟨k, rfl⟩
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hord_f, pow_orderOf_eq_one, one_zpow]
  have hvi₀_ne : v i₀ ≠ 1 := by
    fin_cases i₀
    · change u₁ ≠ 1
      intro h1; have := congrArg Units.val h1; rw [hu₁_val, Units.val_one] at this
      revert this; decide
    · change u₂ ^ 2 ≠ 1
      intro h1; have := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, hu₂_val, Units.val_one] at this
      revert this; decide
    · change u₃ ^ 2 ≠ 1
      intro h1; have := congrArg Units.val h1
      rw [Units.val_pow_eq_pow_val, hu₃_val, Units.val_one] at this
      revert this; decide
  have ht_cop : Pairwise (fun i j : Fin 3 ↦ Nat.Coprime (t i) (t j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hnotmem := version1_unqualified_not_mem (d := 29) (F := Subgroup.zpowers f)
    ht_cop (by intro i; fin_cases i <;> decide)
    hv_pow hF_pow (Subgroup.pow_mem _ (Subgroup.mem_zpowers f) 3) hi₀U hi₀C hvi₀_ne
  intro heq
  exact hnotmem (heq ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers f) 3)

/-! ### Example 5 (`exa:3`, `main.tex:272-297`) -/

/-- Helper computing the order of a CRT unit in `(ZMod (8317 * 31))ˣ` from its residues modulo
`8317` and `31`. -/
private lemma orderOf_zmod257827_eq {x : (ZMod 257827)ˣ}
    {xp : (ZMod 8317)ˣ} {xq : (ZMod 31)ˣ}
    (hp : ((x : ZMod 257827).val : ZMod 8317) = (xp : ZMod 8317))
    (hq : ((x : ZMod 257827).val : ZMod 31) = (xq : ZMod 31)) :
    orderOf x = Nat.lcm (orderOf xp) (orderOf xq) := by
  have hcop : Nat.Coprime 8317 31 := by decide
  have hmul : (257827 : ℕ) = 8317 * 31 := by decide
  let e0 : (ZMod 257827)ˣ ≃* (ZMod (8317 * 31))ˣ :=
    Units.mapEquiv (ZMod.ringEquivCongr hmul).toMulEquiv
  let e : (ZMod 257827)ˣ ≃* (ZMod 8317)ˣ × (ZMod 31)ˣ :=
    e0.trans (zmodUnitsMulEquivProd hcop)
  have he0_val : ((e0 x : (ZMod (8317 * 31))ˣ) : ZMod (8317 * 31)) =
      ((x : ZMod 257827).val : ZMod (8317 * 31)) := by
    change (ZMod.ringEquivCongr hmul) (x : ZMod 257827) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (x : ZMod 257827)]
    rw [map_natCast]
  have h1 : (e x).1 = xp := by
    ext
    change ((zmodUnitsMulEquivProd hcop (e0 x)).1 : ZMod 8317) = (xp : ZMod 8317)
    rw [zmodUnitsMulEquivProd_fst_val, he0_val, map_natCast]
    exact hp
  have h2 : (e x).2 = xq := by
    ext
    change ((zmodUnitsMulEquivProd hcop (e0 x)).2 : ZMod 31) = (xq : ZMod 31)
    rw [zmodUnitsMulEquivProd_snd_val, he0_val, map_natCast]
    exact hq
  rw [← e.orderOf_eq x, Prod.orderOf, h1, h2]

/-- CRT congruences and element orders for `16 ∈ (ZMod 31)ˣ` and `h₂ = 99805 ∈ (ZMod 257827)ˣ`
(`exa:3`, `main.tex:274-289`). -/
theorem example3_crt_and_orders :
    Nat.Prime 31 ∧ 8317 * 31 = 257827 ∧
    77966 ≡ 3113 [MOD 8317] ∧ 77966 ≡ 1 [MOD 31] ∧
    71146 ≡ 4610 [MOD 8317] ∧ 71146 ≡ 1 [MOD 31] ∧
    99805 ≡ 1 [MOD 8317] ∧ 99805 ≡ 16 [MOD 31] ∧
    5 * 65 = 325 ∧ 325 ≡ 1 [MOD 108] ∧
    orderOf (ZMod.unitOfCoprime 16 (by decide) : (ZMod 31)ˣ) = 5 ∧
    orderOf (ZMod.unitOfCoprime 99805 (by decide) : (ZMod 257827)ˣ) = 5 := by
  have hord16 : orderOf (ZMod.unitOfCoprime 16 (by decide) : (ZMod 31)ˣ) = 5 := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by decide) ?_
    intro p hp hdvd
    have hp5 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd
    subst hp5
    decide
  have hord_h2 : orderOf (ZMod.unitOfCoprime 99805 (by decide) : (ZMod 257827)ˣ) = 5 := by
    have h := orderOf_zmod257827_eq
      (x := ZMod.unitOfCoprime 99805 (by decide))
      (xp := 1)
      (xq := ZMod.unitOfCoprime 16 (by decide))
      (by decide) (by decide)
    rw [h, orderOf_one, hord16]; decide
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, hord16, hord_h2⟩

/-- Order discrepancies in Example 5 (`exa:3`, `main.tex:281, 284`) inherited from Example 2:
in `(ZMod 257827)ˣ`, `f₁ = 77966` has order `54 ≠ 108` and `h₁ = 71146` has order `11 ≠ 77`. -/
theorem example3_order_discrepancies :
    orderOf (ZMod.unitOfCoprime 77966 (by decide) : (ZMod 257827)ˣ) = 54 ∧
    orderOf (ZMod.unitOfCoprime 71146 (by decide) : (ZMod 257827)ˣ) = 11 := by
  have h1 := example1_order_discrepancies
  have hord_f1 : orderOf (ZMod.unitOfCoprime 77966 (by decide) : (ZMod 257827)ˣ) = 54 := by
    have h := orderOf_zmod257827_eq
      (x := ZMod.unitOfCoprime 77966 (by decide))
      (xp := ZMod.unitOfCoprime 3113 (by decide))
      (xq := 1)
      (by decide) (by decide)
    rw [h, h1.2.1, orderOf_one]; decide
  have hord_h1 : orderOf (ZMod.unitOfCoprime 71146 (by decide) : (ZMod 257827)ˣ) = 11 := by
    have h := orderOf_zmod257827_eq
      (x := ZMod.unitOfCoprime 71146 (by decide))
      (xp := ZMod.unitOfCoprime 4610 (by decide))
      (xq := 1)
      (by decide) (by decide)
    rw [h, h1.2.2, orderOf_one]; decide
  exact ⟨hord_f1, hord_h1⟩

/-- Version 2 decryption steps and single-party non-recovery in Example 5 (`exa:3`,
`main.tex:284-294`): for shares `t₁ = 7777` and `t₂ = 325` and any `m = f₁ ^ i`, `u₁ = h₁ ^ s₁`,
`u₂ = h₂ ^ s₂`, the ciphertext `c = u₁ * u₂ * m` satisfies `c ^ 7777 = u₂ ^ 7777 * m` and
`(u₂ ^ 7777 * m) ^ 325 = m`, while neither party alone recovers `m` when the other party's
multiplier is nontrivial. -/
theorem example3_decrypt_and_security (i s₁ s₂ : ℤ) :
    let f₁ : (ZMod 257827)ˣ := ZMod.unitOfCoprime 77966 (by decide)
    let h₁ : (ZMod 257827)ˣ := ZMod.unitOfCoprime 71146 (by decide)
    let h₂ : (ZMod 257827)ˣ := ZMod.unitOfCoprime 99805 (by decide)
    let m : (ZMod 257827)ˣ := f₁ ^ i
    let u₁ : (ZMod 257827)ˣ := h₁ ^ s₁
    let u₂ : (ZMod 257827)ˣ := h₂ ^ s₂
    let c : (ZMod 257827)ˣ := u₁ * u₂ * m
    c ^ 7777 = u₂ ^ 7777 * m ∧
    (u₂ ^ 7777 * m) ^ 325 = m ∧
    (u₂ ≠ 1 → c ^ 7777 ≠ m) ∧
    (u₁ ≠ 1 → c ^ 325 ≠ m) := by
  intro f₁ h₁ h₂ m u₁ u₂ c
  have hord := example3_order_discrepancies
  have hord2 := example3_crt_and_orders.2.2.2.2.2.2.2.2.2.2.2
  have hf108 : f₁ ^ 108 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hord.1]; decide)
  have hh1_77 : h₁ ^ 77 = 1 := orderOf_dvd_iff_pow_eq_one.mp (by rw [hord.2]; decide)
  have hh2_5 : h₂ ^ 5 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hord2 ▸ dvd_rfl)
  have hm108 : m ^ 108 = 1 := by
    simp only [m]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hf108, one_zpow]
  have hu1_77 : u₁ ^ 77 = 1 := by
    simp only [u₁]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hh1_77, one_zpow]
  have hu2_5 : u₂ ^ 5 = 1 := by
    simp only [u₂]
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hh2_5, one_zpow]
  have hu1_kill : u₁ ^ 7777 = 1 := by
    rw [show (7777 : ℕ) = 77 * 101 by decide, pow_mul, hu1_77, one_pow]
  have hu2_kill : u₂ ^ 325 = 1 := by
    rw [show (325 : ℕ) = 5 * 65 by decide, pow_mul, hu2_5, one_pow]
  have hm_7777 : m ^ 7777 = m := pow_eq_self_of_modEq_one hm108 (by decide)
  have hm_325 : m ^ 325 = m := pow_eq_self_of_modEq_one hm108 (by decide)
  have hstep1 : c ^ 7777 = u₂ ^ 7777 * m := by
    simp only [c, mul_pow, hu1_kill, one_mul, hm_7777]
  have hstep2 : (u₂ ^ 7777 * m) ^ 325 = m := by
    rw [mul_pow, ← pow_mul, mul_comm 7777 325, pow_mul, hu2_kill, one_pow, one_mul, hm_325]
  refine ⟨hstep1, hstep2, ?_, ?_⟩
  · intro hu2_ne heq
    rw [hstep1] at heq
    have hu2_pow1 : u₂ ^ 7777 = 1 := by
      have : u₂ ^ 7777 * m = 1 * m := by rw [heq, one_mul]
      exact mul_right_cancel this
    have hdvd : orderOf u₂ ∣ Nat.gcd 5 7777 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu2_5) (orderOf_dvd_of_pow_eq_one hu2_pow1)
    have hgcd : Nat.gcd 5 7777 = 1 := by decide
    rw [hgcd, Nat.dvd_one] at hdvd
    exact hu2_ne (orderOf_eq_one_iff.mp hdvd)
  · intro hu1_ne heq
    have hc325 : c ^ 325 = u₁ ^ 325 * m := by
      simp only [c, mul_pow, hu2_kill, mul_one, hm_325]
    rw [hc325] at heq
    have hu1_pow1 : u₁ ^ 325 = 1 := by
      have : u₁ ^ 325 * m = 1 * m := by rw [heq, one_mul]
      exact mul_right_cancel this
    have hdvd : orderOf u₁ ∣ Nat.gcd 77 325 :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1_77) (orderOf_dvd_of_pow_eq_one hu1_pow1)
    have hgcd : Nat.gcd 77 325 = 1 := by decide
    rw [hgcd, Nat.dvd_one] at hdvd
    exact hu1_ne (orderOf_eq_one_iff.mp hdvd)

/-- Repaired Example 5 (`exa:3`) lifting the repaired Example 2 generators `7015` (order `108`)
and `7293` (order `77`) modulo `8317` to `f₁' = 56917` and `h₁' = 115414` in `(ZMod 257827)ˣ`:
all three generators achieve their exact intended orders `108`, `77`, and `5`, and Version 2
two-party coalition recovery holds for `{0, 1}`. -/
theorem example3_repaired :
    let f₁' : (ZMod 257827)ˣ := ZMod.unitOfCoprime 56917 (by decide)
    let h₁' : (ZMod 257827)ˣ := ZMod.unitOfCoprime 115414 (by decide)
    let h₂ : (ZMod 257827)ˣ := ZMod.unitOfCoprime 99805 (by decide)
    orderOf f₁' = 108 ∧ orderOf h₁' = 77 ∧ orderOf h₂ = 5 ∧
    ∀ i s₁ s₂ : ℤ,
      ((h₁' ^ s₁ * h₂ ^ s₂ * f₁' ^ i) ^ 7777) ^ 325 = f₁' ^ i := by
  intro f₁' h₁' h₂
  obtain ⟨_, _, _, hord_f_rep, hord_h_rep, _⟩ := example1_repaired
  have hf_val : ((ZMod.unitOfCoprime 6 (by decide) : (ZMod 8317)ˣ) ^ 77 : (ZMod 8317)ˣ) =
      ZMod.unitOfCoprime 7015 (by decide) :=
    zmod_unit_pow_eq
      (by rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]; exact zmod8317_6_pow_77)
  have hh_val : ((ZMod.unitOfCoprime 6 (by decide) : (ZMod 8317)ˣ) ^ 108 : (ZMod 8317)ˣ) =
      ZMod.unitOfCoprime 7293 (by decide) :=
    zmod_unit_pow_eq
      (by rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]; exact zmod8317_6_pow_108)
  have hord7015 : orderOf (ZMod.unitOfCoprime 7015 (by decide) : (ZMod 8317)ˣ) = 108 := by
    rw [← hf_val]; exact hord_f_rep
  have hord7293 : orderOf (ZMod.unitOfCoprime 7293 (by decide) : (ZMod 8317)ˣ) = 77 := by
    rw [← hh_val]; exact hord_h_rep
  have hord_f1' : orderOf f₁' = 108 := by
    have h := orderOf_zmod257827_eq (x := f₁')
      (xp := ZMod.unitOfCoprime 7015 (by decide)) (xq := 1) (by decide) (by decide)
    rw [h, hord7015, orderOf_one]; decide
  have hord_h1' : orderOf h₁' = 77 := by
    have h := orderOf_zmod257827_eq (x := h₁')
      (xp := ZMod.unitOfCoprime 7293 (by decide)) (xq := 1) (by decide) (by decide)
    rw [h, hord7293, orderOf_one]; decide
  have hord_h2 : orderOf h₂ = 5 := example3_crt_and_orders.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hord_f1', hord_h1', hord_h2, ?_⟩
  intro i s₁ s₂
  have hm108 : (f₁' ^ i) ^ 108 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hord_f1', pow_orderOf_eq_one, one_zpow]
  have hu1_77 : (h₁' ^ s₁) ^ 77 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hord_h1', pow_orderOf_eq_one, one_zpow]
  have hu2_5 : (h₂ ^ s₂) ^ 5 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hord_h2, pow_orderOf_eq_one, one_zpow]
  rw [← pow_mul]
  have h1 : (h₁' ^ s₁) ^ (7777 * 325) = 1 := by
    rw [show (7777 * 325 : ℕ) = 77 * (101 * 325) by decide, pow_mul, hu1_77, one_pow]
  have h2 : (h₂ ^ s₂) ^ (7777 * 325) = 1 := by
    rw [show (7777 * 325 : ℕ) = 5 * (65 * 7777) by decide, pow_mul, hu2_5, one_pow]
  rw [mul_pow, mul_pow, h1, h2, one_mul, one_mul,
    pow_eq_self_of_modEq_one hm108 (by decide)]

end Papers.arxiv_2108_06967
