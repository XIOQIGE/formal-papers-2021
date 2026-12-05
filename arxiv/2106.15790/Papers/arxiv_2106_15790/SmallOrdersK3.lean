module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Bunder, Joseph Tonien, "Generalized
   Fibonacci sequences and their properties", arXiv:2106.15790,
   https://arxiv.org/abs/2106.15790. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15790.BasisValuationBoundary
public import Papers.arxiv_2106_15790.BasisValuationCases

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The 2-Adic Valuation of Order-3 Basis Fibonacci Sequences $B_n(3, j)$

This module formalizes Section 5 (Theorems 10, 11, and 12; labels `Bkj:theoremk3j0`,
`Bkj:theoremk3j1`, and `Bkj:theoremk3j2`) of Martin Bunder and Joseph Tonien,
*Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

Combining the general criteria from `BasisValuation`, `BasisValuationCases`, and
`BasisValuationBoundary`, we evaluate $v_2(B_n(3, j))$ for $j \in \{0, 1, 2\}$ across all residue
classes modulo `4`, `8`, and `16` covered by Section 5.

## Main declarations

* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_three_zero`: complete piecewise evaluation of
  $v_2(B_n(3, 0))$ (with individual branch theorems `twoAdicValInt_basisSeq_three_zero_mod4_zero`,
  `_mod8_five`, `_mod16_nine`, `_mod4_two`, `_mod4_three`).
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_three_one`: complete piecewise evaluation of
  $v_2(B_n(3, 1))$ (with individual branch theorems `twoAdicValInt_basisSeq_three_one_mod4_zero`,
  `_odd`, `_mod4_two`).
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_three_two`: complete piecewise evaluation of
  $v_2(B_n(3, 2))$ (with individual branch theorems `twoAdicValInt_basisSeq_three_two_mod8_four`,
  `_mod16_eight`, `_mod4_one`, `_mod4_two`, `_mod4_three`).

## Source correspondence

* Section 5.1 (``): `twoAdicValInt_basisSeq_three_zero` and its five
  branch theorems.
* Section 5.2 (``): `twoAdicValInt_basisSeq_three_one` and its three
  branch theorems.
* Section 5.3 (``): `twoAdicValInt_basisSeq_three_two` and its five
  branch theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private binomial-ratio helpers for $k = 3$ -/

private theorem padicValNat_two_mul_k3 {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y := by
  have hcast : ((padicValNat 2 (x * y) : ℕ) : ℕ∞) =
      ((padicValNat 2 x + padicValNat 2 y : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero (mul_ne_zero hx hy), Nat.cast_mul, twoAdicValInt_mul,
      twoAdicValInt_natCast_of_ne_zero hx, twoAdicValInt_natCast_of_ne_zero hy]
    norm_cast
  exact_mod_cast hcast

private theorem padicValNat_two_of_odd_k3 {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  obtain ⟨q, rfl⟩ := hm
  have hcast : ((padicValNat 2 (2 * q + 1) : ℕ) : ℕ∞) = 0 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by lia), twoAdicValInt_eq_zero_iff]
    intro ⟨d, hd⟩
    lia
  exact_mod_cast hcast

private theorem padicValNat_two_choose_succ_pred_k3 {a : ℕ} (ha : 1 ≤ a) :
    padicValNat 2 ((a + 1).choose (a - 1)) + 1 = padicValNat 2 a + padicValNat 2 (a + 1) := by
  have hsymm : (a + 1).choose (a - 1) = (a + 1).choose 2 := by
    have h := Nat.choose_symm (by lia : 2 ≤ a + 1)
    rw [show a + 1 - 2 = a - 1 from by lia] at h
    exact h
  have hmul : (a + 1).choose 2 * 2 = (a + 1) * a := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + 1)).two_dvd
  have h2 : padicValNat 2 2 = 1 := by
    have : ((padicValNat 2 2 : ℕ) : ℕ∞) = 1 := by
      rw [← twoAdicValInt_natCast_of_ne_zero (by decide)]; exact twoAdicValInt_two
    exact_mod_cast this
  have h := padicValNat_two_mul_k3 (Nat.choose_pos (by lia : 2 ≤ a + 1)).ne' (by decide : 2 ≠ 0)
  rw [hmul, h2, padicValNat_two_mul_k3 (by lia) (by lia)] at h
  rw [hsymm]; lia

private theorem padicValNat_two_choose_add_two_eq {a : ℕ} (ha : 1 ≤ a) :
    padicValNat 2 ((a + 2).choose (a - 1)) =
      padicValNat 2 ((a + 1).choose (a - 1)) + padicValNat 2 (a + 2) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + 2 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + 1 by lia)
  rw [show a + 2 - (a - 1) = 3 from by lia] at h1
  rw [show a + 1 - (a - 1) = 2 from by lia] at h2
  have hmul : (a + 2).choose (a - 1) * 3 = (a + 1).choose (a - 1) * (a + 2) := by
    have hpos : 0 < (a - 1).factorial * 2 := mul_pos (Nat.factorial_pos _) (by decide)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf3 : (3 : ℕ).factorial = 3 * 2 := by decide
    have hf2 : (2 : ℕ).factorial = 2 := by decide
    have hfa : (a + 2).factorial = (a + 2) * (a + 1).factorial := Nat.factorial_succ (a + 1)
    calc
      (a + 2).choose (a - 1) * 3 * ((a - 1).factorial * 2)
        = (a + 2).choose (a - 1) * (a - 1).factorial * (3 : ℕ).factorial := by rw [hf3]; ring
      _ = (a + 2).factorial := h1
      _ = (a + 2) * ((a + 1).choose (a - 1) * (a - 1).factorial * (2 : ℕ).factorial) := by
          rw [hfa, h2]
      _ = (a + 1).choose (a - 1) * (a + 2) * ((a - 1).factorial * 2) := by rw [hf2]; ring
  have hnz1 : (a + 2).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hnz2 : (a + 1).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have h3 : padicValNat 2 3 = 0 := padicValNat_two_of_odd_k3 (by decide)
  have hlhs := padicValNat_two_mul_k3 hnz1 (by decide : 3 ≠ 0)
  rw [hmul, padicValNat_two_mul_k3 hnz2 (by lia), h3, add_zero] at hlhs
  exact hlhs.symm

/-! ### Case $k = 3, j = 0$ -/

/-- Evaluation of $v_2(B_n(3, 0))$ for $n \equiv 0 \pmod 4$: $v_2(B_n(3, 0)) = 0$. -/
theorem twoAdicValInt_basisSeq_three_zero_mod4_zero {n : ℕ} (hmod : n % 4 = 0) :
    twoAdicValInt (basisSeq 3 0 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (a := n / 4) (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(3, 0))$ for $n \equiv 5 \pmod 8$: $v_2(B_n(3, 0)) = 1$. -/
theorem twoAdicValInt_basisSeq_three_zero_mod8_five {n : ℕ} (hmod : n % 8 = 5) :
    twoAdicValInt (basisSeq 3 0 n) = 1 :=
  twoAdicValInt_basisSeq_of_one_zero_odd (a := 2 * (n / 8) + 1) (by decide) ⟨n / 8, rfl⟩ (by lia)

/-- Evaluation of $v_2(B_n(3, 0))$ for $n \equiv 9 \pmod{16}$: $v_2(B_n(3, 0)) = 3$. -/
theorem twoAdicValInt_basisSeq_three_zero_mod16_nine {n : ℕ} (hmod : n % 16 = 9) :
    twoAdicValInt (basisSeq 3 0 n) = 3 := by
  let a : ℕ := 4 * (n / 16) + 2
  have hev : Even a := ⟨2 * (n / 16) + 1, by dsimp only [a]; ring⟩
  have hva : twoAdicValInt (a : ℤ) = 1 := by
    have hrew : (a : ℤ) = (2 : ℤ) ^ 1 * (2 * ((n / 16 : ℕ) : ℤ) + 1) := by
      dsimp only [a]; push_cast; ring
    have hodd : twoAdicValInt (2 * ((n / 16 : ℕ) : ℤ) + 1) = 0 :=
      twoAdicValInt_eq_zero_iff.mpr fun ⟨q, hq⟩ ↦ by lia
    rw [hrew, twoAdicValInt_two_pow_mul, hodd, add_zero]; rfl
  have hle : 2 * twoAdicValInt (a : ℤ) ≤ (3 : ℕ) := by rw [hva]; decide
  have hres := twoAdicValInt_basisSeq_of_one_zero_even (k := 3) (n := n) (a := a)
    (by decide) hev hle (by dsimp only [a]; lia)
  rw [hres, hva]; decide

/-- Evaluation of $v_2(B_n(3, 0))$ for $n = 4a + 2$ with $v_2(a(a + 1)) \le 4$:
$v_2(B_n(3, 0)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_three_zero_mod4_two {n a : ℕ}
    (hn : n = 4 * a + 2) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 4) :
    twoAdicValInt (basisSeq 3 0 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hv_prod : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) =
      ((padicValNat 2 a + padicValNat 2 (a + 1) : ℕ) : ℕ∞) := by
    rw [twoAdicValInt_mul, twoAdicValInt_natCast_of_ne_zero ha0,
      show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
      twoAdicValInt_natCast_of_ne_zero (by lia)]
    norm_cast
  have hv_le : padicValNat 2 a + padicValNat 2 (a + 1) ≤ 4 := by
    rw [hv_prod] at hva; exact_mod_cast hva
  have hch := padicValNat_two_choose_succ_pred_k3 ha1
  have hch2 := padicValNat_two_choose_add_two_eq ha1
  have hd3 : 0 < delta3 3 0 a 2 := by
    rw [delta3_eq (by decide) ha1, show a + 2 - 0 - 1 = a + 1 from by lia]; lia
  have hd4 : 0 < delta4 0 a 2 := by
    rw [delta4_eq (by decide) ha1, show a + 2 - 0 - 1 = a + 1 from by lia, hch2]; lia
  have hval := twoAdicValInt_basisSeq_of_gt (k := 3) (j := 0) (n := n) (a := a) (r := 2)
    (by decide) (by decide) (by decide) ha1 (by lia) hd3 hd4
  rw [hval, show a + 2 - 0 - 1 = a + 1 from by lia, hv_prod]
  have heq : 2 - 0 + padicValNat 2 ((a + 1).choose (a - 1)) =
      1 + (padicValNat 2 a + padicValNat 2 (a + 1)) := by lia
  rw [heq]; norm_cast

/-- Evaluation of $v_2(B_n(3, 0))$ for $n \equiv 3 \pmod 4$: $v_2(B_n(3, 0)) = 0$. -/
theorem twoAdicValInt_basisSeq_three_zero_mod4_three {n : ℕ} (hmod : n % 4 = 3) :
    twoAdicValInt (basisSeq 3 0 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (a := n / 4 + 1) (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(3, 0))$ across residue classes modulo `4`, `8`,
and `16`. -/
theorem twoAdicValInt_basisSeq_three_zero (n : ℕ) :
    (n % 4 = 0 → twoAdicValInt (basisSeq 3 0 n) = 0) ∧
    (n % 8 = 5 → twoAdicValInt (basisSeq 3 0 n) = 1) ∧
    (n % 16 = 9 → twoAdicValInt (basisSeq 3 0 n) = 3) ∧
    (∀ a : ℕ, n = 4 * a + 2 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 4 →
      twoAdicValInt (basisSeq 3 0 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (n % 4 = 3 → twoAdicValInt (basisSeq 3 0 n) = 0) :=
  ⟨twoAdicValInt_basisSeq_three_zero_mod4_zero,
   twoAdicValInt_basisSeq_three_zero_mod8_five,
   twoAdicValInt_basisSeq_three_zero_mod16_nine,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_three_zero_mod4_two hn hva,
   twoAdicValInt_basisSeq_three_zero_mod4_three⟩

/-! ### Case $k = 3, j = 1$ -/

/-- Evaluation of $v_2(B_n(3, 1))$ for $n = 4a$ with $v_2(a) \le 4$:
$v_2(B_n(3, 1)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_three_one_mod4_zero {n a : ℕ}
    (hn : n = 4 * a) (hva : twoAdicValInt (a : ℤ) ≤ 4) :
    twoAdicValInt (basisSeq 3 1 n) = 1 + twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
      twoAdicValInt_natCast_of_ne_zero ha0
    have hva_le : padicValNat 2 a ≤ 4 := by rw [hva_eq] at hva; exact_mod_cast hva
    rcases lt_or_eq_of_le hva_le with hlt | heq4
    · exact twoAdicValInt_basisSeq_of_zero_even (k := 3) (j := 1) (n := n) (a := a)
        le_rfl (by decide) hev (by rw [hva_eq]; exact_mod_cast (by lia : padicValNat 2 a ≤ 3))
        (by lia)
    · have hva4 : twoAdicValInt (a : ℤ) = ((3 + 1 : ℕ) : ℕ∞) := by rw [hva_eq, heq4]
      rw [twoAdicValInt_basisSeq_of_zero_eq_add_one (k := 3) (j := 1) (n := n) (a := a)
        le_rfl (by decide) (by lia) hva4, hva4]
      decide
  · have hva0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k3 hodd]; rfl
    rw [twoAdicValInt_basisSeq_of_zero_odd (k := 3) (j := 1) (n := n) (a := a)
      (by decide) le_rfl (by decide) hodd (by lia), hva0, add_zero]

/-- Evaluation of $v_2(B_n(3, 1))$ for $n \equiv 1 \pmod 2$: $v_2(B_n(3, 1)) = 0$. -/
theorem twoAdicValInt_basisSeq_three_one_odd {n : ℕ} (hmod : n % 2 = 1) :
    twoAdicValInt (basisSeq 3 1 n) = 0 := by
  have hcases : n % 4 = 1 ∨ n % 4 = 3 := by lia
  rcases hcases with h1 | h3
  · exact twoAdicValInt_basisSeq_eq_zero_of_eq (k := 3) (j := 1) (a := n / 4)
      (by decide) (by decide) (by lia)
  · exact twoAdicValInt_basisSeq_eq_zero_of_pred (k := 3) (j := 1) (a := n / 4 + 1)
      (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(3, 1))$ for $n = 4a + 2$ with $v_2(a) \le 3$:
$v_2(B_n(3, 1)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_three_one_mod4_two {n a : ℕ}
    (hn : n = 4 * a + 2) (hva : twoAdicValInt (a : ℤ) ≤ 3) :
    twoAdicValInt (basisSeq 3 1 n) = 1 + twoAdicValInt (a : ℤ) :=
  twoAdicValInt_basisSeq_of_succ_j (k := 3) (j := 1) (n := n) (a := a)
    le_rfl (by decide) hva (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(3, 1))$ across parity and modulo-`4` cases. -/
theorem twoAdicValInt_basisSeq_three_one (n : ℕ) :
    (∀ a : ℕ, n = 4 * a → twoAdicValInt (a : ℤ) ≤ 4 →
      twoAdicValInt (basisSeq 3 1 n) = 1 + twoAdicValInt (a : ℤ)) ∧
    (n % 2 = 1 → twoAdicValInt (basisSeq 3 1 n) = 0) ∧
    (∀ a : ℕ, n = 4 * a + 2 → twoAdicValInt (a : ℤ) ≤ 3 →
      twoAdicValInt (basisSeq 3 1 n) = 1 + twoAdicValInt (a : ℤ)) :=
  ⟨fun _ hn hva ↦ twoAdicValInt_basisSeq_three_one_mod4_zero hn hva,
   twoAdicValInt_basisSeq_three_one_odd,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_three_one_mod4_two hn hva⟩

/-! ### Case $k = 3, j = 2$ -/

/-- Evaluation of $v_2(B_n(3, 2))$ for $n \equiv 4 \pmod 8$: $v_2(B_n(3, 2)) = 1$. -/
theorem twoAdicValInt_basisSeq_three_two_mod8_four {n : ℕ} (hmod : n % 8 = 4) :
    twoAdicValInt (basisSeq 3 2 n) = 1 :=
  twoAdicValInt_basisSeq_of_zero_odd (k := 3) (j := 2) (a := 2 * (n / 8) + 1)
    (by decide) (by decide) (by decide) ⟨n / 8, rfl⟩ (by lia)

/-- Evaluation of $v_2(B_n(3, 2))$ for $n \equiv 8 \pmod{16}$: $v_2(B_n(3, 2)) = 3$. -/
theorem twoAdicValInt_basisSeq_three_two_mod16_eight {n : ℕ} (hmod : n % 16 = 8) :
    twoAdicValInt (basisSeq 3 2 n) = 3 := by
  let a : ℕ := 4 * (n / 16) + 2
  have hev : Even a := ⟨2 * (n / 16) + 1, by dsimp only [a]; ring⟩
  have hva : twoAdicValInt (a : ℤ) = 1 := by
    have hrew : (a : ℤ) = (2 : ℤ) ^ 1 * (2 * ((n / 16 : ℕ) : ℤ) + 1) := by
      dsimp only [a]; push_cast; ring
    have hodd : twoAdicValInt (2 * ((n / 16 : ℕ) : ℤ) + 1) = 0 :=
      twoAdicValInt_eq_zero_iff.mpr fun ⟨q, hq⟩ ↦ by lia
    rw [hrew, twoAdicValInt_two_pow_mul, hodd, add_zero]; rfl
  have hle : 2 * twoAdicValInt (a : ℤ) ≤ (3 : ℕ) := by rw [hva]; decide
  have hres := twoAdicValInt_basisSeq_of_zero_top (k := 3) (n := n) (a := a)
    (by decide) hev hle (by dsimp only [a]; lia)
  rw [hres, hva]; decide

/-- Evaluation of $v_2(B_n(3, 2))$ for $n = 4a + 1$ with $v_2(a(a + 1)) \le 4$:
$v_2(B_n(3, 2)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_three_two_mod4_one {n a : ℕ}
    (hn : n = 4 * a + 1) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 4) :
    twoAdicValInt (basisSeq 3 2 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hodd1 : twoAdicValInt ((a : ℤ) + 1) = 0 := by
      rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
        twoAdicValInt_natCast_of_ne_zero (by lia), padicValNat_two_of_odd_k3 hev.add_one]
      rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt (a : ℤ) := by
      rw [twoAdicValInt_mul, hodd1, add_zero]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_even (k := 3) (j := 2) (n := n) (a := a)
      le_rfl (by decide) hev hva (by lia)
  · have hodd0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k3 hodd]; rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt ((a : ℤ) + 1) := by
      rw [twoAdicValInt_mul, hodd0, zero_add]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_odd (k := 3) (j := 2) (n := n) (a := a)
      le_rfl (by decide) hodd hva (by lia)

/-- Evaluation of $v_2(B_n(3, 2))$ for $n \equiv 2 \pmod 4$: $v_2(B_n(3, 2)) = 0$. -/
theorem twoAdicValInt_basisSeq_three_two_mod4_two {n : ℕ} (hmod : n % 4 = 2) :
    twoAdicValInt (basisSeq 3 2 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (k := 3) (j := 2) (a := n / 4)
    (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(3, 2))$ for $n \equiv 3 \pmod 4$: $v_2(B_n(3, 2)) = 0$. -/
theorem twoAdicValInt_basisSeq_three_two_mod4_three {n : ℕ} (hmod : n % 4 = 3) :
    twoAdicValInt (basisSeq 3 2 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (k := 3) (j := 2) (a := n / 4 + 1)
    (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(3, 2))$ across residue classes modulo `4`, `8`,
and `16`. -/
theorem twoAdicValInt_basisSeq_three_two (n : ℕ) :
    (n % 8 = 4 → twoAdicValInt (basisSeq 3 2 n) = 1) ∧
    (n % 16 = 8 → twoAdicValInt (basisSeq 3 2 n) = 3) ∧
    (∀ a : ℕ, n = 4 * a + 1 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 4 →
      twoAdicValInt (basisSeq 3 2 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (n % 4 = 2 → twoAdicValInt (basisSeq 3 2 n) = 0) ∧
    (n % 4 = 3 → twoAdicValInt (basisSeq 3 2 n) = 0) :=
  ⟨twoAdicValInt_basisSeq_three_two_mod8_four,
   twoAdicValInt_basisSeq_three_two_mod16_eight,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_three_two_mod4_one hn hva,
   twoAdicValInt_basisSeq_three_two_mod4_two,
   twoAdicValInt_basisSeq_three_two_mod4_three⟩

end Papers.arxiv_2106_15790

end
