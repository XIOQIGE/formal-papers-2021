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
# The 2-Adic Valuation of Order-4 Basis Fibonacci Sequences $B_n(4, j)$

This module formalizes Section 6 (Theorems 13, 14, 15, and 16; labels `Bkj:theoremk4j0`,
`Bkj:theoremk4j1`, `Bkj:theoremk4j2`, and `Bkj:theoremk4j3`) of Martin Bunder and Joseph Tonien,
*Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

Combining the general criteria from `BasisValuation`, `BasisValuationCases`, and
`BasisValuationBoundary`, we evaluate $v_2(B_n(4, j))$ for $j \in \{0, 1, 2, 3\}$ across all
residue classes modulo `5` covered by Section 6.

## Main declarations

* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_four_zero`: complete piecewise evaluation of
  $v_2(B_n(4, 0))$ with its five branch theorems.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_four_one`: complete piecewise evaluation of
  $v_2(B_n(4, 1))$ with its five branch theorems.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_four_two`: complete piecewise evaluation of
  $v_2(B_n(4, 2))$ with its five branch theorems.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_four_three`: complete piecewise evaluation of
  $v_2(B_n(4, 3))$ with its five branch theorems.

## Source correspondence

* Section 6.1 (``): `twoAdicValInt_basisSeq_four_zero` and its five
  branch theorems.
* Section 6.2 (``): `twoAdicValInt_basisSeq_four_one` and its five
  branch theorems.
* Section 6.3 (``): `twoAdicValInt_basisSeq_four_two` and its five
  branch theorems.
* Section 6.4 (``): `twoAdicValInt_basisSeq_four_three` and its five
  branch theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private binomial-ratio helpers for $k = 4$ -/

private theorem padicValNat_two_mul_k4 {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y := by
  have hcast : ((padicValNat 2 (x * y) : ℕ) : ℕ∞) =
      ((padicValNat 2 x + padicValNat 2 y : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero (mul_ne_zero hx hy), Nat.cast_mul, twoAdicValInt_mul,
      twoAdicValInt_natCast_of_ne_zero hx, twoAdicValInt_natCast_of_ne_zero hy]
    norm_cast
  exact_mod_cast hcast

private theorem padicValNat_two_of_odd_k4 {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  obtain ⟨q, rfl⟩ := hm
  have hcast : ((padicValNat 2 (2 * q + 1) : ℕ) : ℕ∞) = 0 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by lia), twoAdicValInt_eq_zero_iff]
    intro ⟨d, hd⟩
    lia
  exact_mod_cast hcast

private theorem padicValNat_two_two_k4 : padicValNat 2 2 = 1 := by
  have : ((padicValNat 2 2 : ℕ) : ℕ∞) = 1 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by decide)]; exact twoAdicValInt_two
  exact_mod_cast this

private theorem padicValNat_two_four_k4 : padicValNat 2 4 = 2 := by
  have : ((padicValNat 2 4 : ℕ) : ℕ∞) = 2 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by decide),
      show ((4 : ℕ) : ℤ) = (2 : ℤ) ^ 2 by norm_num, twoAdicValInt_two_pow]
    rfl
  exact_mod_cast this

private theorem padicValNat_two_choose_succ_pred_k4 {a : ℕ} (ha : 1 ≤ a) :
    padicValNat 2 ((a + 1).choose (a - 1)) + 1 = padicValNat 2 a + padicValNat 2 (a + 1) := by
  have hsymm : (a + 1).choose (a - 1) = (a + 1).choose 2 := by
    have h := Nat.choose_symm (by lia : 2 ≤ a + 1)
    rw [show a + 1 - 2 = a - 1 from by lia] at h
    exact h
  have hmul : (a + 1).choose 2 * 2 = (a + 1) * a := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + 1)).two_dvd
  have h := padicValNat_two_mul_k4 (Nat.choose_pos (by lia : 2 ≤ a + 1)).ne' (by decide : 2 ≠ 0)
  rw [hmul, padicValNat_two_two_k4, padicValNat_two_mul_k4 (by lia) (by lia)] at h
  rw [hsymm]; lia

private theorem padicValNat_two_choose_add_two_eq_k4 {a : ℕ} (ha : 1 ≤ a) :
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
  have h3 : padicValNat 2 3 = 0 := padicValNat_two_of_odd_k4 (by decide)
  have hlhs := padicValNat_two_mul_k4 hnz1 (by decide : 3 ≠ 0)
  rw [hmul, padicValNat_two_mul_k4 hnz2 (by lia), h3, add_zero] at hlhs
  exact hlhs.symm

private theorem padicValNat_two_choose_add_three_eq_k4 {a : ℕ} (ha : 1 ≤ a) :
    padicValNat 2 ((a + 3).choose (a - 1)) + 2 =
      padicValNat 2 ((a + 2).choose (a - 1)) + padicValNat 2 (a + 3) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + 3 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + 2 by lia)
  rw [show a + 3 - (a - 1) = 4 from by lia] at h1
  rw [show a + 2 - (a - 1) = 3 from by lia] at h2
  have hmul : (a + 3).choose (a - 1) * 4 = (a + 2).choose (a - 1) * (a + 3) := by
    have hpos : 0 < (a - 1).factorial * 6 := mul_pos (Nat.factorial_pos _) (by decide)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf4 : (4 : ℕ).factorial = 4 * 6 := by decide
    have hf3 : (3 : ℕ).factorial = 6 := by decide
    have hfa : (a + 3).factorial = (a + 3) * (a + 2).factorial := Nat.factorial_succ (a + 2)
    calc
      (a + 3).choose (a - 1) * 4 * ((a - 1).factorial * 6)
        = (a + 3).choose (a - 1) * (a - 1).factorial * (4 : ℕ).factorial := by rw [hf4]; ring
      _ = (a + 3).factorial := h1
      _ = (a + 3) * ((a + 2).choose (a - 1) * (a - 1).factorial * (3 : ℕ).factorial) := by
          rw [hfa, h2]
      _ = (a + 2).choose (a - 1) * (a + 3) * ((a - 1).factorial * 6) := by rw [hf3]; ring
  have hnz1 : (a + 3).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hnz2 : (a + 2).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have h := padicValNat_two_mul_k4 hnz1 (by decide : 4 ≠ 0)
  rw [hmul, padicValNat_two_four_k4, padicValNat_two_mul_k4 hnz2 (by lia)] at h
  exact h.symm

private theorem padicValNat_two_choose_add_two_sub_two_eq_k4 {a : ℕ} (ha : 2 ≤ a) :
    padicValNat 2 ((a + 2).choose (a - 2)) + 2 =
      padicValNat 2 ((a + 2).choose (a - 1)) + padicValNat 2 (a - 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 2 ≤ a + 2 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + 2 by lia)
  rw [show a + 2 - (a - 2) = 4 from by lia] at h1
  rw [show a + 2 - (a - 1) = 3 from by lia] at h2
  have hmul : (a + 2).choose (a - 2) * 4 = (a + 2).choose (a - 1) * (a - 1) := by
    have hpos : 0 < (a - 2).factorial * 6 := mul_pos (Nat.factorial_pos _) (by decide)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hf4 : (4 : ℕ).factorial = 4 * 6 := by decide
    have hf3 : (3 : ℕ).factorial = 6 := by decide
    have hfa : (a - 1).factorial = (a - 1) * (a - 2).factorial := by
      conv_lhs => rw [show a - 1 = (a - 2) + 1 from by lia, Nat.factorial_succ]
      simp [show a - 2 + 1 = a - 1 from by lia]
    calc
      (a + 2).choose (a - 2) * 4 * ((a - 2).factorial * 6)
        = (a + 2).choose (a - 2) * (a - 2).factorial * (4 : ℕ).factorial := by rw [hf4]; ring
      _ = (a + 2).factorial := h1
      _ = (a + 2).choose (a - 1) * ((a - 1) * (a - 2).factorial) * (3 : ℕ).factorial := by
          rw [← hfa, h2]
      _ = (a + 2).choose (a - 1) * (a - 1) * ((a - 2).factorial * 6) := by rw [hf3]; ring
  have hnz1 : (a + 2).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have hnz2 : (a + 2).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
  have h := padicValNat_two_mul_k4 hnz1 (by decide : 4 ≠ 0)
  rw [hmul, padicValNat_two_four_k4, padicValNat_two_mul_k4 hnz2 (by lia)] at h
  exact h.symm

/-! ### Case $k = 4, j = 0$ (`Bkj:theoremk4j0`) -/

/-- Evaluation of $v_2(B_n(4, 0))$ for $n \equiv 0 \pmod 5$: $v_2(B_n(4, 0)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_zero_mod5_zero {n : ℕ} (hmod : n % 5 = 0) :
    twoAdicValInt (basisSeq 4 0 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (k := 4) (j := 0) (a := n / 5)
    (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(4, 0))$ for $n = 5a + 1$ with $v_2(a) \le 2$:
$v_2(B_n(4, 0)) = 1 + 2 v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_zero_mod5_one {n a : ℕ}
    (hn : n = 5 * a + 1) (hva : twoAdicValInt (a : ℤ) ≤ 2) :
    twoAdicValInt (basisSeq 4 0 n) = 1 + 2 * twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hva_le : 2 * twoAdicValInt (a : ℤ) ≤ (4 : ℕ) := by
      have hnat : padicValNat 2 a ≤ 2 := by
        rw [twoAdicValInt_natCast_of_ne_zero ha0] at hva; exact_mod_cast hva
      rw [twoAdicValInt_natCast_of_ne_zero ha0]
      exact_mod_cast (by lia : 2 * padicValNat 2 a ≤ 4)
    exact twoAdicValInt_basisSeq_of_one_zero_even (k := 4) (n := n) (a := a)
      (by decide) hev hva_le (by lia)
  · have hva0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    rw [twoAdicValInt_basisSeq_of_one_zero_odd (k := 4) (n := n) (a := a)
      (by decide) hodd (by lia), hva0]
    simp

/-- Evaluation of $v_2(B_n(4, 0))$ for $n = 5a + 2$ with $v_2(a(a + 1)) \le 5$:
$v_2(B_n(4, 0)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_four_zero_mod5_two {n a : ℕ}
    (hn : n = 5 * a + 2) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5) :
    twoAdicValInt (basisSeq 4 0 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hv_prod : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) =
      ((padicValNat 2 a + padicValNat 2 (a + 1) : ℕ) : ℕ∞) := by
    rw [twoAdicValInt_mul, twoAdicValInt_natCast_of_ne_zero ha0,
      show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
      twoAdicValInt_natCast_of_ne_zero (by lia)]
    norm_cast
  have hv_le : padicValNat 2 a + padicValNat 2 (a + 1) ≤ 5 := by
    rw [hv_prod] at hva; exact_mod_cast hva
  have hch := padicValNat_two_choose_succ_pred_k4 ha1
  have hch2 := padicValNat_two_choose_add_two_eq_k4 ha1
  have hd3 : 0 < delta3 4 0 a 2 := by
    rw [delta3_eq (by decide) ha1, show a + 2 - 0 - 1 = a + 1 from by lia]; lia
  have hd4 : 0 < delta4 0 a 2 := by
    rw [delta4_eq (by decide) ha1, show a + 2 - 0 - 1 = a + 1 from by lia, hch2]; lia
  have hval := twoAdicValInt_basisSeq_of_gt (k := 4) (j := 0) (n := n) (a := a) (r := 2)
    (by decide) (by decide) (by decide) ha1 (by lia) hd3 hd4
  rw [hval, show a + 2 - 0 - 1 = a + 1 from by lia, hv_prod]
  have heq : 2 - 0 + padicValNat 2 ((a + 1).choose (a - 1)) =
      1 + (padicValNat 2 a + padicValNat 2 (a + 1)) := by lia
  rw [heq]; norm_cast

/-- Evaluation of $v_2(B_n(4, 0))$ for $n = 5a + 3$ with $v_2(a + 3) \ge 2$:
$v_2(B_n(4, 0)) = 3$. -/
theorem twoAdicValInt_basisSeq_four_zero_mod5_three {n a : ℕ}
    (hn : n = 5 * a + 3) (hva : (2 : ℕ∞) ≤ twoAdicValInt ((a : ℤ) + 3)) :
    twoAdicValInt (basisSeq 4 0 n) = 3 := by
  have hdvd4 : (2 : ℤ) ^ 2 ∣ ((a : ℤ) + 3) := le_twoAdicValInt_iff_dvd.mp hva
  obtain ⟨q, hq⟩ := hdvd4
  have hq_pos : 1 ≤ q := by lia
  set m : ℕ := (q - 1).toNat
  have ha_eq : a = 4 * m + 1 := by lia
  have ha1 : 1 ≤ a := by lia
  have hv_a : padicValNat 2 a = 0 := padicValNat_two_of_odd_k4 ⟨2 * m, by lia⟩
  have hv_a2 : padicValNat 2 (a + 2) = 0 := padicValNat_two_of_odd_k4 ⟨2 * m + 1, by lia⟩
  have hv_a1 : padicValNat 2 (a + 1) = 1 := by
    rw [show a + 1 = 2 * (2 * m + 1) from by lia, padicValNat_two_mul_k4 (by decide) (by lia),
      padicValNat_two_two_k4, padicValNat_two_of_odd_k4 ⟨m, rfl⟩, add_zero]
  have hv_a3 : 2 ≤ padicValNat 2 (a + 3) := by
    rw [show (a : ℤ) + 3 = ((a + 3 : ℕ) : ℤ) by push_cast; ring,
      twoAdicValInt_natCast_of_ne_zero (by lia)] at hva
    exact_mod_cast hva
  have hch1 := padicValNat_two_choose_succ_pred_k4 ha1
  have hch2 := padicValNat_two_choose_add_two_eq_k4 ha1
  have hch3 := padicValNat_two_choose_add_three_eq_k4 ha1
  have hch2_zero : padicValNat 2 ((a + 2).choose (a - 1)) = 0 := by lia
  have hd3 : 0 < delta3 4 0 a 3 := by
    rw [delta3_eq (by decide) ha1, show a + 3 - 0 - 1 = a + 2 from by lia, hch2_zero]; lia
  have hd4 : 0 < delta4 0 a 3 := by
    rw [delta4_eq (by decide) ha1, show a + 3 - 0 - 1 = a + 2 from by lia]; lia
  have hval := twoAdicValInt_basisSeq_of_gt (k := 4) (j := 0) (n := n) (a := a) (r := 3)
    (by decide) (by decide) (by decide) ha1 (by lia) hd3 hd4
  rw [hval, show a + 3 - 0 - 1 = a + 2 from by lia, hch2_zero]; decide

/-- Evaluation of $v_2(B_n(4, 0))$ for $n \equiv 4 \pmod 5$: $v_2(B_n(4, 0)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_zero_mod5_four {n : ℕ} (hmod : n % 5 = 4) :
    twoAdicValInt (basisSeq 4 0 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (k := 4) (j := 0) (a := n / 5 + 1)
    (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(4, 0))$ across residue classes modulo `5`. -/
theorem twoAdicValInt_basisSeq_four_zero (n : ℕ) :
    (n % 5 = 0 → twoAdicValInt (basisSeq 4 0 n) = 0) ∧
    (∀ a : ℕ, n = 5 * a + 1 → twoAdicValInt (a : ℤ) ≤ 2 →
      twoAdicValInt (basisSeq 4 0 n) = 1 + 2 * twoAdicValInt (a : ℤ)) ∧
    (∀ a : ℕ, n = 5 * a + 2 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5 →
      twoAdicValInt (basisSeq 4 0 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (∀ a : ℕ, n = 5 * a + 3 → (2 : ℕ∞) ≤ twoAdicValInt ((a : ℤ) + 3) →
      twoAdicValInt (basisSeq 4 0 n) = 3) ∧
    (n % 5 = 4 → twoAdicValInt (basisSeq 4 0 n) = 0) :=
  ⟨twoAdicValInt_basisSeq_four_zero_mod5_zero,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_zero_mod5_one hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_zero_mod5_two hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_zero_mod5_three hn hva,
   twoAdicValInt_basisSeq_four_zero_mod5_four⟩

/-! ### Case $k = 4, j = 1$ -/

/-- Evaluation of $v_2(B_n(4, 1))$ for $n = 5a$ with $v_2(a) \le 5$:
$v_2(B_n(4, 1)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_one_mod5_zero {n a : ℕ}
    (hn : n = 5 * a) (hva : twoAdicValInt (a : ℤ) ≤ 5) :
    twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
      twoAdicValInt_natCast_of_ne_zero ha0
    have hva_le : padicValNat 2 a ≤ 5 := by rw [hva_eq] at hva; exact_mod_cast hva
    rcases lt_or_eq_of_le hva_le with hlt | heq5
    · exact twoAdicValInt_basisSeq_of_zero_even (k := 4) (j := 1) (n := n) (a := a)
        le_rfl (by decide) hev (by rw [hva_eq]; exact_mod_cast (by lia : padicValNat 2 a ≤ 4))
        (by lia)
    · have hva5 : twoAdicValInt (a : ℤ) = ((4 + 1 : ℕ) : ℕ∞) := by rw [hva_eq, heq5]
      rw [twoAdicValInt_basisSeq_of_zero_eq_add_one (k := 4) (j := 1) (n := n) (a := a)
        le_rfl (by decide) (by lia) hva5, hva5]
      decide
  · have hva0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    rw [twoAdicValInt_basisSeq_of_zero_odd (k := 4) (j := 1) (n := n) (a := a)
      (by decide) le_rfl (by decide) hodd (by lia), hva0, add_zero]

/-- Evaluation of $v_2(B_n(4, 1))$ for $n \equiv 1 \pmod 5$: $v_2(B_n(4, 1)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_one_mod5_one {n : ℕ} (hmod : n % 5 = 1) :
    twoAdicValInt (basisSeq 4 1 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (k := 4) (j := 1) (a := n / 5)
    (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(4, 1))$ for $n = 5a + 2$ with $v_2(a) \le 4$:
$v_2(B_n(4, 1)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_one_mod5_two {n a : ℕ}
    (hn : n = 5 * a + 2) (hva : twoAdicValInt (a : ℤ) ≤ 4) :
    twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt (a : ℤ) :=
  twoAdicValInt_basisSeq_of_succ_j (k := 4) (j := 1) (n := n) (a := a)
    le_rfl (by decide) hva (by lia)

/-- Evaluation of $v_2(B_n(4, 1))$ for $n = 5a + 3$ with $v_2(a(a + 1)) \le 5$:
$v_2(B_n(4, 1)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_four_one_mod5_three {n a : ℕ}
    (hn : n = 5 * a + 3) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5) :
    twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hv_prod : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) =
      ((padicValNat 2 a + padicValNat 2 (a + 1) : ℕ) : ℕ∞) := by
    rw [twoAdicValInt_mul, twoAdicValInt_natCast_of_ne_zero ha0,
      show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
      twoAdicValInt_natCast_of_ne_zero (by lia)]
    norm_cast
  have hv_le : padicValNat 2 a + padicValNat 2 (a + 1) ≤ 5 := by
    rw [hv_prod] at hva; exact_mod_cast hva
  have hch := padicValNat_two_choose_succ_pred_k4 ha1
  have hch2 := padicValNat_two_choose_add_two_eq_k4 ha1
  have hch3 := padicValNat_two_choose_add_three_eq_k4 ha1
  have hv23_pos : 1 ≤ padicValNat 2 (a + 2) + padicValNat 2 (a + 3) := by
    rcases Nat.even_or_odd (a + 2) with ⟨m, hm⟩ | hodd
    · have hle : (1 : ℕ∞) ≤ ((padicValNat 2 (a + 2) : ℕ) : ℕ∞) := by
        rw [← twoAdicValInt_natCast_of_ne_zero (by lia),
          show ((a + 2 : ℕ) : ℤ) = (2 : ℤ) ^ 1 * m from by rw [hm]; push_cast; ring,
          twoAdicValInt_two_pow_mul]
        exact le_self_add
      have : 1 ≤ padicValNat 2 (a + 2) := by exact_mod_cast hle
      lia
    · obtain ⟨m, hm⟩ := hodd.add_one
      have hle : (1 : ℕ∞) ≤ ((padicValNat 2 (a + 3) : ℕ) : ℕ∞) := by
        rw [← twoAdicValInt_natCast_of_ne_zero (by lia),
          show ((a + 3 : ℕ) : ℤ) = (2 : ℤ) ^ 1 * m from by lia,
          twoAdicValInt_two_pow_mul]
        exact le_self_add
      have : 1 ≤ padicValNat 2 (a + 3) := by exact_mod_cast hle
      lia
  have hd3 : 0 < delta3 4 1 a 3 := by
    rw [delta3_eq (by decide) ha1, show a + 3 - 1 - 1 = a + 1 from by lia]; lia
  have hd4 : 0 < delta4 1 a 3 := by
    rw [delta4_eq (by decide) ha1, show a + 3 - 1 - 1 = a + 1 from by lia]; lia
  have hval := twoAdicValInt_basisSeq_of_gt (k := 4) (j := 1) (n := n) (a := a) (r := 3)
    (by decide) (by decide) (by decide) ha1 (by lia) hd3 hd4
  rw [hval, show a + 3 - 1 - 1 = a + 1 from by lia, hv_prod]
  have heq : 3 - 1 + padicValNat 2 ((a + 1).choose (a - 1)) =
      1 + (padicValNat 2 a + padicValNat 2 (a + 1)) := by lia
  rw [heq]; norm_cast

/-- Evaluation of $v_2(B_n(4, 1))$ for $n \equiv 4 \pmod 5$: $v_2(B_n(4, 1)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_one_mod5_four {n : ℕ} (hmod : n % 5 = 4) :
    twoAdicValInt (basisSeq 4 1 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (k := 4) (j := 1) (a := n / 5 + 1)
    (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(4, 1))$ across residue classes modulo `5`. -/
theorem twoAdicValInt_basisSeq_four_one (n : ℕ) :
    (∀ a : ℕ, n = 5 * a → twoAdicValInt (a : ℤ) ≤ 5 →
      twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt (a : ℤ)) ∧
    (n % 5 = 1 → twoAdicValInt (basisSeq 4 1 n) = 0) ∧
    (∀ a : ℕ, n = 5 * a + 2 → twoAdicValInt (a : ℤ) ≤ 4 →
      twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt (a : ℤ)) ∧
    (∀ a : ℕ, n = 5 * a + 3 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5 →
      twoAdicValInt (basisSeq 4 1 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (n % 5 = 4 → twoAdicValInt (basisSeq 4 1 n) = 0) :=
  ⟨fun _ hn hva ↦ twoAdicValInt_basisSeq_four_one_mod5_zero hn hva,
   twoAdicValInt_basisSeq_four_one_mod5_one,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_one_mod5_two hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_one_mod5_three hn hva,
   twoAdicValInt_basisSeq_four_one_mod5_four⟩

/-! ### Case $k = 4, j = 2$ -/

/-- Evaluation of $v_2(B_n(4, 2))$ for $n = 5a$ with $v_2(a) \le 5$:
$v_2(B_n(4, 2)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_two_mod5_zero {n a : ℕ}
    (hn : n = 5 * a) (hva : twoAdicValInt (a : ℤ) ≤ 5) :
    twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
      twoAdicValInt_natCast_of_ne_zero ha0
    have hva_le : padicValNat 2 a ≤ 5 := by rw [hva_eq] at hva; exact_mod_cast hva
    rcases lt_or_eq_of_le hva_le with hlt | heq5
    · exact twoAdicValInt_basisSeq_of_zero_even (k := 4) (j := 2) (n := n) (a := a)
        (by decide) (by decide) hev
        (by rw [hva_eq]; exact_mod_cast (by lia : padicValNat 2 a ≤ 4)) (by lia)
    · have hva5 : twoAdicValInt (a : ℤ) = ((4 + 1 : ℕ) : ℕ∞) := by rw [hva_eq, heq5]
      rw [twoAdicValInt_basisSeq_of_zero_eq_add_one (k := 4) (j := 2) (n := n) (a := a)
        (by decide) (by decide) (by lia) hva5, hva5]
      decide
  · have hva0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    rw [twoAdicValInt_basisSeq_of_zero_odd (k := 4) (j := 2) (n := n) (a := a)
      (by decide) (by decide) (by decide) hodd (by lia), hva0, add_zero]

/-- Evaluation of $v_2(B_n(4, 2))$ for $n = 5a + 1$ with $v_2(a(a + 1)) \le 5$:
$v_2(B_n(4, 2)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_four_two_mod5_one {n a : ℕ}
    (hn : n = 5 * a + 1) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5) :
    twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hodd1 : twoAdicValInt ((a : ℤ) + 1) = 0 := by
      rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
        twoAdicValInt_natCast_of_ne_zero (by lia), padicValNat_two_of_odd_k4 hev.add_one]
      rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt (a : ℤ) := by
      rw [twoAdicValInt_mul, hodd1, add_zero]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_even (k := 4) (j := 2) (n := n) (a := a)
      le_rfl (by decide) hev hva (by lia)
  · have hodd0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt ((a : ℤ) + 1) := by
      rw [twoAdicValInt_mul, hodd0, zero_add]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_odd (k := 4) (j := 2) (n := n) (a := a)
      le_rfl (by decide) hodd hva (by lia)

/-- Evaluation of $v_2(B_n(4, 2))$ for $n \equiv 2 \pmod 5$: $v_2(B_n(4, 2)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_two_mod5_two {n : ℕ} (hmod : n % 5 = 2) :
    twoAdicValInt (basisSeq 4 2 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (k := 4) (j := 2) (a := n / 5)
    (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(4, 2))$ for $n = 5a + 3$ with $v_2(a) \le 4$:
$v_2(B_n(4, 2)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_two_mod5_three {n a : ℕ}
    (hn : n = 5 * a + 3) (hva : twoAdicValInt (a : ℤ) ≤ 4) :
    twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt (a : ℤ) :=
  twoAdicValInt_basisSeq_of_succ_j (k := 4) (j := 2) (n := n) (a := a)
    (by decide) (by decide) hva (by lia)

/-- Evaluation of $v_2(B_n(4, 2))$ for $n \equiv 4 \pmod 5$: $v_2(B_n(4, 2)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_two_mod5_four {n : ℕ} (hmod : n % 5 = 4) :
    twoAdicValInt (basisSeq 4 2 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (k := 4) (j := 2) (a := n / 5 + 1)
    (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(4, 2))$ across residue classes modulo `5`. -/
theorem twoAdicValInt_basisSeq_four_two (n : ℕ) :
    (∀ a : ℕ, n = 5 * a → twoAdicValInt (a : ℤ) ≤ 5 →
      twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt (a : ℤ)) ∧
    (∀ a : ℕ, n = 5 * a + 1 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5 →
      twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (n % 5 = 2 → twoAdicValInt (basisSeq 4 2 n) = 0) ∧
    (∀ a : ℕ, n = 5 * a + 3 → twoAdicValInt (a : ℤ) ≤ 4 →
      twoAdicValInt (basisSeq 4 2 n) = 1 + twoAdicValInt (a : ℤ)) ∧
    (n % 5 = 4 → twoAdicValInt (basisSeq 4 2 n) = 0) :=
  ⟨fun _ hn hva ↦ twoAdicValInt_basisSeq_four_two_mod5_zero hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_two_mod5_one hn hva,
   twoAdicValInt_basisSeq_four_two_mod5_two,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_two_mod5_three hn hva,
   twoAdicValInt_basisSeq_four_two_mod5_four⟩

/-! ### Case $k = 4, j = 3$ -/

/-- Evaluation of $v_2(B_n(4, 3))$ for $n = 5a$ with $v_2(a) \le 2$:
$v_2(B_n(4, 3)) = 1 + 2 v_2(a)$. -/
theorem twoAdicValInt_basisSeq_four_three_mod5_zero {n a : ℕ}
    (hn : n = 5 * a) (hva : twoAdicValInt (a : ℤ) ≤ 2) :
    twoAdicValInt (basisSeq 4 3 n) = 1 + 2 * twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hva_le : 2 * twoAdicValInt (a : ℤ) ≤ (4 : ℕ) := by
      have hnat : padicValNat 2 a ≤ 2 := by
        rw [twoAdicValInt_natCast_of_ne_zero ha0] at hva; exact_mod_cast hva
      rw [twoAdicValInt_natCast_of_ne_zero ha0]
      exact_mod_cast (by lia : 2 * padicValNat 2 a ≤ 4)
    exact twoAdicValInt_basisSeq_of_zero_top (k := 4) (n := n) (a := a)
      (by decide) hev hva_le (by lia)
  · have hva0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    rw [twoAdicValInt_basisSeq_of_zero_odd (k := 4) (j := 3) (n := n) (a := a)
      (by decide) (by decide) (by decide) hodd (by lia), hva0]
    simp

/-- Evaluation of $v_2(B_n(4, 3))$ for $n = 5a + 1$ with $v_2(a(a + 1)) \le 5$:
$v_2(B_n(4, 3)) = 1 + v_2(a(a + 1))$. -/
theorem twoAdicValInt_basisSeq_four_three_mod5_one {n a : ℕ}
    (hn : n = 5 * a + 1) (hva : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5) :
    twoAdicValInt (basisSeq 4 3 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) := by
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  rcases Nat.even_or_odd a with hev | hodd
  · have hodd1 : twoAdicValInt ((a : ℤ) + 1) = 0 := by
      rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
        twoAdicValInt_natCast_of_ne_zero (by lia), padicValNat_two_of_odd_k4 hev.add_one]
      rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt (a : ℤ) := by
      rw [twoAdicValInt_mul, hodd1, add_zero]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_even (k := 4) (j := 3) (n := n) (a := a)
      (by decide) (by decide) hev hva (by lia)
  · have hodd0 : twoAdicValInt (a : ℤ) = 0 := by
      rw [twoAdicValInt_natCast_of_ne_zero ha0, padicValNat_two_of_odd_k4 hodd]; rfl
    have hv_eq : twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) = twoAdicValInt ((a : ℤ) + 1) := by
      rw [twoAdicValInt_mul, hodd0, zero_add]
    rw [hv_eq] at hva ⊢
    exact twoAdicValInt_basisSeq_of_one_odd (k := 4) (j := 3) (n := n) (a := a)
      (by decide) (by decide) hodd hva (by lia)

/-- Evaluation of $v_2(B_n(4, 3))$ for $n = 5a + 2$ with $v_2(a - 1) \ge 2$:
$v_2(B_n(4, 3)) = 3$. -/
theorem twoAdicValInt_basisSeq_four_three_mod5_two {n a : ℕ}
    (hn : n = 5 * a + 2) (hva : (2 : ℕ∞) ≤ twoAdicValInt ((a : ℤ) - 1)) :
    twoAdicValInt (basisSeq 4 3 n) = 3 := by
  have hdvd4 : (2 : ℤ) ^ 2 ∣ ((a : ℤ) - 1) := le_twoAdicValInt_iff_dvd.mp hva
  obtain ⟨q, hq⟩ := hdvd4
  have hq_nonneg : 0 ≤ q := by lia
  set m : ℕ := q.toNat
  have ha_eq : a = 4 * m + 1 := by lia
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · have hn7 : n = 7 := by lia
    rw [hn7, basisSeq_eq_two_pow (by decide) (by decide) (by decide) (by decide),
      show 7 - 4 = 3 from rfl, twoAdicValInt_two_pow]
    rfl
  · have ha2 : 2 ≤ a := by lia
    have ha1 : 1 ≤ a := by lia
    have hv_a : padicValNat 2 a = 0 := padicValNat_two_of_odd_k4 ⟨2 * m, by lia⟩
    have hv_a2 : padicValNat 2 (a + 2) = 0 := padicValNat_two_of_odd_k4 ⟨2 * m + 1, by lia⟩
    have hv_a1 : padicValNat 2 (a + 1) = 1 := by
      rw [show a + 1 = 2 * (2 * m + 1) from by lia, padicValNat_two_mul_k4 (by decide) (by lia),
        padicValNat_two_two_k4, padicValNat_two_of_odd_k4 ⟨m, rfl⟩, add_zero]
    have hv_am1 : 2 ≤ padicValNat 2 (a - 1) := by
      have hcast : (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) := by rw [Nat.cast_sub ha1, Nat.cast_one]
      rw [hcast, twoAdicValInt_natCast_of_ne_zero (by lia)] at hva
      exact_mod_cast hva
    have hch1 := padicValNat_two_choose_succ_pred_k4 ha1
    have hch2 := padicValNat_two_choose_add_two_eq_k4 ha1
    have hch_sub := padicValNat_two_choose_add_two_sub_two_eq_k4 ha2
    have hch2_zero : padicValNat 2 ((a + 2).choose (a - 1)) = 0 := by lia
    have hd1 : 0 < delta1 4 a ((2 : ℕ) : ℤ) := by
      rw [delta1_natCast ha2, hch2_zero]; lia
    have hd2 : 0 < delta2 4 3 a ((2 : ℕ) : ℤ) := by
      rw [delta2_natCast (by decide) ha2, show a + 2 + 4 - 3 - 1 = a + 2 from by lia]; lia
    have hval := twoAdicValInt_basisSeq_of_lt (k := 4) (j := 3) (n := n) (a := a) (r := 2)
      (by decide) (by decide) (by decide) ha2 (by lia) hd1 hd2
    rw [hval, hch2_zero]; decide

/-- Evaluation of $v_2(B_n(4, 3))$ for $n \equiv 3 \pmod 5$: $v_2(B_n(4, 3)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_three_mod5_three {n : ℕ} (hmod : n % 5 = 3) :
    twoAdicValInt (basisSeq 4 3 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_eq (k := 4) (j := 3) (a := n / 5)
    (by decide) (by decide) (by lia)

/-- Evaluation of $v_2(B_n(4, 3))$ for $n \equiv 4 \pmod 5$: $v_2(B_n(4, 3)) = 0$. -/
theorem twoAdicValInt_basisSeq_four_three_mod5_four {n : ℕ} (hmod : n % 5 = 4) :
    twoAdicValInt (basisSeq 4 3 n) = 0 :=
  twoAdicValInt_basisSeq_eq_zero_of_pred (k := 4) (j := 3) (a := n / 5 + 1)
    (by decide) (by decide) (by lia)

/-- Combined piecewise evaluation of $v_2(B_n(4, 3))$ across residue classes modulo `5`. -/
theorem twoAdicValInt_basisSeq_four_three (n : ℕ) :
    (∀ a : ℕ, n = 5 * a → twoAdicValInt (a : ℤ) ≤ 2 →
      twoAdicValInt (basisSeq 4 3 n) = 1 + 2 * twoAdicValInt (a : ℤ)) ∧
    (∀ a : ℕ, n = 5 * a + 1 → twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1)) ≤ 5 →
      twoAdicValInt (basisSeq 4 3 n) = 1 + twoAdicValInt ((a : ℤ) * ((a : ℤ) + 1))) ∧
    (∀ a : ℕ, n = 5 * a + 2 → (2 : ℕ∞) ≤ twoAdicValInt ((a : ℤ) - 1) →
      twoAdicValInt (basisSeq 4 3 n) = 3) ∧
    (n % 5 = 3 → twoAdicValInt (basisSeq 4 3 n) = 0) ∧
    (n % 5 = 4 → twoAdicValInt (basisSeq 4 3 n) = 0) :=
  ⟨fun _ hn hva ↦ twoAdicValInt_basisSeq_four_three_mod5_zero hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_three_mod5_one hn hva,
   fun _ hn hva ↦ twoAdicValInt_basisSeq_four_three_mod5_two hn hva,
   twoAdicValInt_basisSeq_four_three_mod5_three,
   twoAdicValInt_basisSeq_four_three_mod5_four⟩

end Papers.arxiv_2106_15790

end
