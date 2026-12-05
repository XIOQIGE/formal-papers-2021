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

public import Papers.arxiv_2106_15790.BasisValuation

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit 2-Adic Valuation Formulas for $B_n(k, j)$ in Principal Residue Classes

This module formalizes Theorem 7 (``) in Section 3 of Martin Bunder and
Joseph Tonien, *Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

Applying the valuation-gap criterion from `BasisValuation` together with initial-range formulas
from `RecurrenceFormulas`, we evaluate $v_2(B_n(k, j))$ for $n = a(k + 1) + r$ in the principal
residue classes $r = 0$, $r = 1$, and $r = j + 1$.

## Main declarations

* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_zero_odd`:
  $r = 0$, $j \ge 1$, $a$ odd $\implies v_2(B_n(k, j)) = 1$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_zero_even`:
  $r = 0$, $1 \le j \le k - 2$, $a$ even, $v_2(a) \le k \implies v_2(B_n(k, j)) = 1 + v_2(a)$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_one_odd`:
  $r = 1$, $j \ge 2$, $a$ odd, $v_2(a + 1) \le k + 1 \implies v_2(B_n(k, j)) = 1 + v_2(a + 1)$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_one_even`:
  $r = 1$, $j \ge 2$, $a$ even, $v_2(a) \le k + 1 \implies v_2(B_n(k, j)) = 1 + v_2(a)$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_one_zero_odd`:
  $r = 1$, $j = 0$, $a$ odd $\implies v_2(B_n(k, 0)) = 1$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_succ_j`:
  $r = j + 1 \le k - 1$, $j \ge 1$, $v_2(a) \le k \implies v_2(B_n(k, j)) = 1 + v_2(a)$.

## Source correspondence

* Section 3, Theorem 7 (``):
  * (i) `twoAdicValInt_basisSeq_of_zero_odd`;
  * (ii) `twoAdicValInt_basisSeq_of_zero_even`;
  * (iii) `twoAdicValInt_basisSeq_of_one_odd`;
  * (iv) `twoAdicValInt_basisSeq_of_one_even`;
  * (v) `twoAdicValInt_basisSeq_of_one_zero_odd`;
  * (vi) `twoAdicValInt_basisSeq_of_succ_j`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private 2-adic valuation and binomial-ratio helpers -/

private theorem padicValNat_two_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y := by
  have hcast : ((padicValNat 2 (x * y) : ℕ) : ℕ∞) =
      ((padicValNat 2 x + padicValNat 2 y : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero (mul_ne_zero hx hy), Nat.cast_mul, twoAdicValInt_mul,
      twoAdicValInt_natCast_of_ne_zero hx, twoAdicValInt_natCast_of_ne_zero hy]
    norm_cast
  exact_mod_cast hcast

private theorem padicValNat_two_of_odd {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  obtain ⟨q, rfl⟩ := hm
  have hcast : ((padicValNat 2 (2 * q + 1) : ℕ) : ℕ∞) = 0 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by lia), twoAdicValInt_eq_zero_iff]
    intro ⟨d, hd⟩
    lia
  exact_mod_cast hcast

private theorem padicValNat_two_pos_of_even {m : ℕ} (hm0 : m ≠ 0) (hm : Even m) :
    1 ≤ padicValNat 2 m := by
  obtain ⟨q, rfl⟩ := hm
  have hcast : (1 : ℕ∞) ≤ ((padicValNat 2 (q + q) : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero hm0, show ((q + q : ℕ) : ℤ) = (2 : ℤ) ^ 1 * q from by
      push_cast; ring, twoAdicValInt_two_pow_mul]
    exact le_self_add
  exact_mod_cast hcast

private theorem padicValNat_two_lt_of_lt_two_pow {m e : ℕ} (hm : m ≠ 0) (h : m < 2 ^ e) :
    padicValNat 2 m < e := by
  have hmul : m.divMaxPow 2 * 2 ^ padicValNat 2 m = m := Nat.divMaxPow_mul_pow_padicValNat 2 m
  have hpos : 0 < m.divMaxPow 2 := by
    by_contra h0
    have heq : m.divMaxPow 2 = 0 := by lia
    rw [heq, zero_mul] at hmul
    exact hm hmul.symm
  have hle : 2 ^ padicValNat 2 m ≤ m := by
    calc
      2 ^ padicValNat 2 m = 1 * 2 ^ padicValNat 2 m := by ring
      _ ≤ m.divMaxPow 2 * 2 ^ padicValNat 2 m := Nat.mul_le_mul_right _ hpos
      _ = m := hmul
  have hlt : 2 ^ padicValNat 2 m < 2 ^ e := lt_of_le_of_lt hle h
  by_contra hge
  have hpow : 2 ^ e ≤ 2 ^ padicValNat 2 m := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)
  lia

private theorem two_pow_gt_add_one {d : ℕ} (hd : 2 ≤ d) : d + 1 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [Nat.pow_succ]; lia

private theorem two_pow_gt_add_two {d : ℕ} (hd : 2 ≤ d) : d + 2 < 2 ^ (d + 1) := by
  have := two_pow_gt_add_one hd
  rw [Nat.pow_succ]; lia

private theorem padicValNat_two_add_succ_lt {d : ℕ} (hd : 2 ≤ d) :
    padicValNat 2 d + padicValNat 2 (d + 1) < d := by
  rcases Nat.even_or_odd d with hev | hodd
  · rw [padicValNat_two_of_odd hev.add_one, add_zero]
    exact padicValNat_two_lt_of_lt_two_pow (by lia) (lt_trans (Nat.lt_succ_self d)
      (two_pow_gt_add_one hd))
  · rw [padicValNat_two_of_odd hodd, zero_add]
    exact padicValNat_two_lt_of_lt_two_pow (by lia) (two_pow_gt_add_one hd)

private theorem padicValNat_two_succ_add_two_lt {d : ℕ} (hd : 1 ≤ d) :
    padicValNat 2 (d + 1) + padicValNat 2 (d + 2) < d + 1 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · have h2 : padicValNat 2 2 = 1 := by
      have : ((padicValNat 2 2 : ℕ) : ℕ∞) = 1 := by
        rw [← twoAdicValInt_natCast_of_ne_zero (by decide)]; exact twoAdicValInt_two
      exact_mod_cast this
    have h3 : padicValNat 2 3 = 0 := padicValNat_two_of_odd (by decide)
    lia
  · rcases Nat.even_or_odd (d + 1) with hev | hodd
    · have hodd2 : Odd (d + 2) := by obtain ⟨m, hm⟩ := hev; exact ⟨m, by lia⟩
      rw [padicValNat_two_of_odd hodd2, add_zero]
      exact padicValNat_two_lt_of_lt_two_pow (by lia) (lt_trans (Nat.lt_succ_self _)
        (two_pow_gt_add_two hd2))
    · rw [padicValNat_two_of_odd hodd, zero_add]
      exact padicValNat_two_lt_of_lt_two_pow (by lia) (two_pow_gt_add_two hd2)

private theorem padicValNat_two_add_succ_add_two_lt {d : ℕ} (hd : 1 ≤ d) :
    padicValNat 2 d + padicValNat 2 (d + 1) + padicValNat 2 (d + 2) < d + 2 := by
  rcases Nat.even_or_odd d with hev | hodd
  · rw [padicValNat_two_of_odd hev.add_one, add_zero]
    obtain ⟨m, rfl⟩ := hev
    have hm1 : 1 ≤ m := by lia
    have h2 : padicValNat 2 2 = 1 := by
      have : ((padicValNat 2 2 : ℕ) : ℕ∞) = 1 := by
        rw [← twoAdicValInt_natCast_of_ne_zero (by decide)]; exact twoAdicValInt_two
      exact_mod_cast this
    have hv1 : padicValNat 2 (m + m) = 1 + padicValNat 2 m := by
      rw [show m + m = 2 * m from by ring, padicValNat_two_mul (by decide) (by lia), h2]
    have hv2 : padicValNat 2 (m + m + 2) = 1 + padicValNat 2 (m + 1) := by
      rw [show m + m + 2 = 2 * (m + 1) from by ring, padicValNat_two_mul (by decide) (by lia), h2]
    rw [hv1, hv2]
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · have h1 : padicValNat 2 1 = 0 := padicValNat_two_of_odd (by decide)
      lia
    · have hlt := padicValNat_two_add_succ_lt hm2
      lia
  · have hodd2 : Odd (d + 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m + 1, by ring⟩
    rw [padicValNat_two_of_odd hodd, padicValNat_two_of_odd hodd2, zero_add, add_zero]
    have hlt := padicValNat_two_succ_add_two_lt hd
    lia

private theorem choose_self_pred_eq {a : ℕ} (ha : 1 ≤ a) : a.choose (a - 1) = a := by
  have hsymm : a.choose (a - 1) = a.choose 1 := by
    have h := Nat.choose_symm (by lia : 1 ≤ a)
    exact h
  rw [hsymm, Nat.choose_one_right]

private theorem factorial_eq_mul_pred_mul_sub_two {a : ℕ} (ha : 2 ≤ a) :
    a.factorial = a * (a - 1) * (a - 2).factorial := by
  have hfa1 : a.factorial = a * (a - 1).factorial := by
    conv_lhs => rw [show a = (a - 1) + 1 from by lia, Nat.factorial_succ]
    simp [show a - 1 + 1 = a from by lia]
  have hfa2 : (a - 1).factorial = (a - 1) * (a - 2).factorial := by
    conv_lhs => rw [show a - 1 = (a - 2) + 1 from by lia, Nat.factorial_succ]
    simp [show a - 2 + 1 = a - 1 from by lia]
  rw [hfa1, hfa2]; ring

private theorem choose_sub_two_mul_eq {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (a + d - 1).choose (a - 2) * (d * (d + 1)) = (a + d - 1).choose a * (a * (a - 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 2 ≤ a + d - 1 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + d - 1 by lia)
  rw [show a + d - 1 - (a - 2) = d + 1 from by lia] at h1
  rw [show a + d - 1 - a = d - 1 from by lia] at h2
  have hfa := factorial_eq_mul_pred_mul_sub_two ha
  have hfd : (d + 1).factorial = (d + 1) * d * (d - 1).factorial := by
    simpa [show d + 1 - 1 = d from rfl, show d + 1 - 2 = d - 1 from rfl] using
      factorial_eq_mul_pred_mul_sub_two (a := d + 1) (by lia)
  have hpos : 0 < (a - 2).factorial * (d - 1).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (a + d - 1).choose (a - 2) * (d * (d + 1)) * ((a - 2).factorial * (d - 1).factorial)
      = (a + d - 1).choose (a - 2) * (a - 2).factorial * ((d + 1) * d * (d - 1).factorial) := by
        ring
    _ = (a + d - 1).factorial := by rw [← hfd, h1]
    _ = (a + d - 1).choose a * (a * (a - 1) * (a - 2).factorial) * (d - 1).factorial := by
        rw [← hfa, h2]
    _ = (a + d - 1).choose a * (a * (a - 1)) * ((a - 2).factorial * (d - 1).factorial) := by ring

private theorem choose_sub_two_mul_three_eq {a d : ℕ} (ha : 2 ≤ a) (hd : 1 ≤ d) :
    (a + d).choose (a - 2) * (d * (d + 1) * (d + 2)) =
      (a + d).choose (a + 1) * ((a + 1) * a * (a - 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 2 ≤ a + d by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a + 1 ≤ a + d by lia)
  rw [show a + d - (a - 2) = d + 2 from by lia] at h1
  rw [show a + d - (a + 1) = d - 1 from by lia] at h2
  have hfa : (a + 1).factorial = (a + 1) * a * (a - 1) * (a - 2).factorial := by
    rw [Nat.factorial_succ a, factorial_eq_mul_pred_mul_sub_two ha]; ring
  have hfd : (d + 2).factorial = (d + 2) * (d + 1) * d * (d - 1).factorial := by
    rw [Nat.factorial_succ (d + 1)]
    have hfd' : (d + 1).factorial = (d + 1) * d * (d - 1).factorial := by
      simpa [show d + 1 - 1 = d from rfl, show d + 1 - 2 = d - 1 from rfl] using
        factorial_eq_mul_pred_mul_sub_two (a := d + 1) (by lia)
    rw [hfd']; ring
  have hpos : 0 < (a - 2).factorial * (d - 1).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (a + d).choose (a - 2) * (d * (d + 1) * (d + 2)) * ((a - 2).factorial * (d - 1).factorial)
      = (a + d).choose (a - 2) * (a - 2).factorial *
          ((d + 2) * (d + 1) * d * (d - 1).factorial) := by ring
    _ = (a + d).factorial := by rw [← hfd, h1]
    _ = (a + d).choose (a + 1) * ((a + 1) * a * (a - 1) * (a - 2).factorial) *
          (d - 1).factorial := by rw [← hfa, h2]
    _ = (a + d).choose (a + 1) * ((a + 1) * a * (a - 1)) *
          ((a - 2).factorial * (d - 1).factorial) := by ring

private theorem choose_sub_two_mul_two_eq {a d : ℕ} (ha : 2 ≤ a) :
    (a + d).choose (a - 2) * ((d + 1) * (d + 2)) = (a + d).choose a * (a * (a - 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 2 ≤ a + d by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + d by lia)
  rw [show a + d - (a - 2) = d + 2 from by lia] at h1
  rw [show a + d - a = d from by lia] at h2
  have hfa := factorial_eq_mul_pred_mul_sub_two ha
  have hfd : (d + 2).factorial = (d + 2) * (d + 1) * d.factorial := by
    rw [Nat.factorial_succ (d + 1), Nat.factorial_succ d]; ring
  have hpos : 0 < (a - 2).factorial * d.factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (a + d).choose (a - 2) * ((d + 1) * (d + 2)) * ((a - 2).factorial * d.factorial)
      = (a + d).choose (a - 2) * (a - 2).factorial * ((d + 2) * (d + 1) * d.factorial) := by ring
    _ = (a + d).factorial := by rw [← hfd, h1]
    _ = (a + d).choose a * (a * (a - 1) * (a - 2).factorial) * d.factorial := by rw [← hfa, h2]
    _ = (a + d).choose a * (a * (a - 1)) * ((a - 2).factorial * d.factorial) := by ring

private theorem choose_sub_one_mul_eq {a j : ℕ} (ha : 1 ≤ a) :
    (a + j + 1).choose (a - 1) * (j + 2) = (a + j + 1).choose a * a := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 1 ≤ a + j + 1 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + j + 1 by lia)
  rw [show a + j + 1 - (a - 1) = j + 2 from by lia] at h1
  rw [show a + j + 1 - a = j + 1 from by lia] at h2
  have hfa : a.factorial = a * (a - 1).factorial := by
    conv_lhs => rw [show a = (a - 1) + 1 from by lia, Nat.factorial_succ]
    simp [show a - 1 + 1 = a from by lia]
  have hfj : (j + 2).factorial = (j + 2) * (j + 1).factorial := Nat.factorial_succ (j + 1)
  have hpos : 0 < (a - 1).factorial * (j + 1).factorial :=
    mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc
    (a + j + 1).choose (a - 1) * (j + 2) * ((a - 1).factorial * (j + 1).factorial)
      = (a + j + 1).choose (a - 1) * (a - 1).factorial * ((j + 2) * (j + 1).factorial) := by ring
    _ = (a + j + 1).factorial := by rw [← hfj, h1]
    _ = (a + j + 1).choose a * (a * (a - 1).factorial) * (j + 1).factorial := by rw [← hfa, h2]
    _ = (a + j + 1).choose a * a * ((a - 1).factorial * (j + 1).factorial) := by ring

private theorem padicValNat_two_choose_succ_pred {a : ℕ} (ha : 1 ≤ a) :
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
  have h := padicValNat_two_mul (Nat.choose_pos (by lia : 2 ≤ a + 1)).ne' (by decide : 2 ≠ 0)
  rw [hmul, h2, padicValNat_two_mul (by lia) (by lia)] at h
  rw [hsymm]; lia

/-! ### Principal residue-class evaluations for $v_2(B_n(k, j))$ -/

/-- If $2 \le k$, $1 \le j < k$, $a$ is odd, and $n = a(k + 1)$, then $v_2(B_n(k, j)) = 1$. -/
theorem twoAdicValInt_basisSeq_of_zero_odd {k j n a : ℕ}
    (hk : 2 ≤ k) (hj1 : 1 ≤ j) (hj : j < k) (hodd : Odd a) (hn : n = a * (k + 1)) :
    twoAdicValInt (basisSeq k j n) = 1 := by
  have ha1 : 1 ≤ a := by obtain ⟨m, rfl⟩ := hodd; lia
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · rw [hn, one_mul, basisSeq_eq_two_pow hk hj (by lia) (by lia),
      show k + 1 - k = 1 from by lia, pow_one, twoAdicValInt_two]
  · have hva : padicValNat 2 a = 0 := padicValNat_two_of_odd hodd
    have hch : (a + 0).choose (a - 1) = a := by rw [Nat.add_zero]; exact choose_self_pred_eq ha1
    have hd1 : 0 < delta1 k a ((0 : ℕ) : ℤ) := by
      rw [delta1_natCast ha2, hch, hva]; lia
    have hd2 : 0 < delta2 k j a ((0 : ℕ) : ℤ) := by
      rw [delta2_natCast hj ha2, hch, hva]; lia
    have hval := twoAdicValInt_basisSeq_of_lt (n := n) (r := 0) hk hj (by lia : 0 < j) ha2
      (by lia) hd1 hd2
    rw [hval, hch, hva]; simp

/-- If $1 \le j \le k - 2$ (written $j + 2 \le k$), $a$ is even, $v_2(a) \le k$, and
$n = a(k + 1)$, then $v_2(B_n(k, j)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_of_zero_even {k j n a : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 2 ≤ k) (heven : Even a) (hva : twoAdicValInt (a : ℤ) ≤ k)
    (hn : n = a * (k + 1)) :
    twoAdicValInt (basisSeq k j n) = 1 + twoAdicValInt (a : ℤ) := by
  have hk : 2 ≤ k := by lia
  have hjk : j < k := by lia
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha2 : 2 ≤ a := by obtain ⟨m, rfl⟩ := heven; lia
  have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
    twoAdicValInt_natCast_of_ne_zero ha0
  have hva_le : padicValNat 2 a ≤ k := by rw [hva_eq] at hva; exact_mod_cast hva
  have hch : (a + 0).choose (a - 1) = a := by
    rw [Nat.add_zero]; exact choose_self_pred_eq (by lia)
  have hd1 : 0 < delta1 k a ((0 : ℕ) : ℤ) := by
    rw [delta1_natCast ha2, hch]; lia
  have hd2 : 0 < delta2 k j a ((0 : ℕ) : ℤ) := by
    rw [delta2_natCast hjk ha2, hch, Nat.add_zero]
    set d := k - j
    have hd_ge : 2 ≤ d := by lia
    have harg : a + k - j - 1 = a + d - 1 := by lia
    rw [harg]
    have hrat := choose_sub_two_mul_eq ha2 hd_ge
    have hnz1 : (a + d - 1).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hnz2 : (a + d - 1).choose a ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hv_eq : padicValNat 2 ((a + d - 1).choose (a - 2)) + padicValNat 2 d +
        padicValNat 2 (d + 1) =
        padicValNat 2 ((a + d - 1).choose a) + padicValNat 2 a := by
      have hlhs := padicValNat_two_mul hnz1 (mul_ne_zero (by lia : d ≠ 0) (by lia : d + 1 ≠ 0))
      have hrhs := padicValNat_two_mul hnz2 (mul_ne_zero ha0 (by lia : a - 1 ≠ 0))
      rw [hrat] at hlhs
      rw [padicValNat_two_mul (by lia : d ≠ 0) (by lia : d + 1 ≠ 0)] at hlhs
      rw [padicValNat_two_mul ha0 (by lia : a - 1 ≠ 0)] at hrhs
      have hodd_a1 : Odd (a - 1) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by lia⟩
      rw [padicValNat_two_of_odd hodd_a1, add_zero] at hrhs
      lia
    have hlt := padicValNat_two_add_succ_lt hd_ge
    lia
  have hval := twoAdicValInt_basisSeq_of_lt (n := n) (r := 0) hk hjk (by lia : 0 < j) ha2
    (by lia) hd1 hd2
  rw [hval, hch, hva_eq]; norm_cast

/-- If $2 \le j < k$, $a$ is odd, $v_2(a + 1) \le k + 1$, and $n = a(k + 1) + 1$, then
$v_2(B_n(k, j)) = 1 + v_2(a + 1)$. -/
theorem twoAdicValInt_basisSeq_of_one_odd {k j n a : ℕ}
    (hj2 : 2 ≤ j) (hj : j < k) (hodd : Odd a)
    (hva : twoAdicValInt ((a : ℤ) + 1) ≤ ((k + 1 : ℕ) : ℕ∞)) (hn : n = a * (k + 1) + 1) :
    twoAdicValInt (basisSeq k j n) = 1 + twoAdicValInt ((a : ℤ) + 1) := by
  have hk : 2 ≤ k := by lia
  have hva_eq : twoAdicValInt ((a : ℤ) + 1) = (padicValNat 2 (a + 1) : ℕ∞) := by
    rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring]
    exact twoAdicValInt_natCast_of_ne_zero (by lia)
  have hva_le : padicValNat 2 (a + 1) ≤ k + 1 := by rw [hva_eq] at hva; exact_mod_cast hva
  have ha1 : 1 ≤ a := by obtain ⟨m, rfl⟩ := hodd; lia
  rcases eq_or_lt_of_le ha1 with rfl | ha2
  · rw [hn, one_mul, basisSeq_eq_two_pow hk hj (by lia) (by lia),
      show k + 1 + 1 - k = 2 from by lia, twoAdicValInt_two_pow,
      show ((1 : ℕ) : ℤ) + 1 = 2 from by norm_num, twoAdicValInt_two]
    rfl
  · have hch_v : padicValNat 2 ((a + 1).choose (a - 1)) + 1 = padicValNat 2 (a + 1) := by
      have h := padicValNat_two_choose_succ_pred ha1
      rw [padicValNat_two_of_odd hodd, zero_add] at h
      exact h
    have hd1 : 0 < delta1 k a ((1 : ℕ) : ℤ) := by
      rw [delta1_natCast ha2]; lia
    have hd2 : 0 < delta2 k j a ((1 : ℕ) : ℤ) := by
      rw [delta2_natCast hj ha2]
      set d := k - j
      have hd_ge : 1 ≤ d := by lia
      have harg : a + 1 + k - j - 1 = a + d := by lia
      rw [harg]
      have hrat := choose_sub_two_mul_three_eq ha2 hd_ge
      have hnz1 : (a + d).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
      have hnz2 : (a + d).choose (a + 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
      have hv_eq : padicValNat 2 ((a + d).choose (a - 2)) + padicValNat 2 d +
          padicValNat 2 (d + 1) + padicValNat 2 (d + 2) =
          padicValNat 2 ((a + d).choose (a + 1)) + padicValNat 2 (a + 1) +
            padicValNat 2 (a - 1) := by
        have hlhs := padicValNat_two_mul hnz1
          (mul_ne_zero (mul_ne_zero (by lia : d ≠ 0) (by lia : d + 1 ≠ 0)) (by lia : d + 2 ≠ 0))
        have hrhs := padicValNat_two_mul hnz2
          (mul_ne_zero (mul_ne_zero (by lia : a + 1 ≠ 0) (by lia : a ≠ 0)) (by lia : a - 1 ≠ 0))
        rw [hrat] at hlhs
        rw [padicValNat_two_mul (mul_ne_zero (by lia : d ≠ 0) (by lia : d + 1 ≠ 0))
          (by lia : d + 2 ≠ 0), padicValNat_two_mul (by lia : d ≠ 0) (by lia : d + 1 ≠ 0)] at hlhs
        rw [padicValNat_two_mul (mul_ne_zero (by lia : a + 1 ≠ 0) (by lia : a ≠ 0))
          (by lia : a - 1 ≠ 0), padicValNat_two_mul (by lia : a + 1 ≠ 0) (by lia : a ≠ 0),
          padicValNat_two_of_odd hodd, add_zero] at hrhs
        lia
      have hev_a1 : Even (a - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by lia⟩
      have hva1_pos : 1 ≤ padicValNat 2 (a - 1) := padicValNat_two_pos_of_even (by lia) hev_a1
      have hlt := padicValNat_two_add_succ_add_two_lt hd_ge
      lia
    have hval := twoAdicValInt_basisSeq_of_lt (n := n) (r := 1) hk hj (by lia : 1 < j) ha2
      hn hd1 hd2
    rw [hval, hva_eq]
    have heq : 1 + 1 + padicValNat 2 ((a + 1).choose (a - 1)) = 1 + padicValNat 2 (a + 1) := by lia
    rw [heq]; norm_cast

/-- If $2 \le j < k$, $a$ is even, $v_2(a) \le k + 1$, and $n = a(k + 1) + 1$, then
$v_2(B_n(k, j)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_of_one_even {k j n a : ℕ}
    (hj2 : 2 ≤ j) (hj : j < k) (heven : Even a)
    (hva : twoAdicValInt (a : ℤ) ≤ ((k + 1 : ℕ) : ℕ∞)) (hn : n = a * (k + 1) + 1) :
    twoAdicValInt (basisSeq k j n) = 1 + twoAdicValInt (a : ℤ) := by
  have hk : 2 ≤ k := by lia
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha2 : 2 ≤ a := by obtain ⟨m, rfl⟩ := heven; lia
  have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
    twoAdicValInt_natCast_of_ne_zero ha0
  have hva_le : padicValNat 2 a ≤ k + 1 := by rw [hva_eq] at hva; exact_mod_cast hva
  have hch_v : padicValNat 2 ((a + 1).choose (a - 1)) + 1 = padicValNat 2 a := by
    have h := padicValNat_two_choose_succ_pred (by lia : 1 ≤ a)
    rw [padicValNat_two_of_odd heven.add_one, add_zero] at h
    exact h
  have hd1 : 0 < delta1 k a ((1 : ℕ) : ℤ) := by rw [delta1_natCast ha2]; lia
  have hd2 : 0 < delta2 k j a ((1 : ℕ) : ℤ) := by
    rw [delta2_natCast hj ha2]
    set d := k - j
    have hd_ge : 1 ≤ d := by lia
    have harg : a + 1 + k - j - 1 = a + d := by lia
    rw [harg]
    have hrat := choose_sub_two_mul_two_eq (d := d) ha2
    have hnz1 : (a + d).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hnz2 : (a + d).choose a ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hv_eq : padicValNat 2 ((a + d).choose (a - 2)) + padicValNat 2 (d + 1) +
        padicValNat 2 (d + 2) = padicValNat 2 ((a + d).choose a) + padicValNat 2 a := by
      have hlhs := padicValNat_two_mul hnz1
        (mul_ne_zero (by lia : d + 1 ≠ 0) (by lia : d + 2 ≠ 0))
      have hrhs := padicValNat_two_mul hnz2 (mul_ne_zero ha0 (by lia : a - 1 ≠ 0))
      rw [hrat] at hlhs
      rw [padicValNat_two_mul (by lia : d + 1 ≠ 0) (by lia : d + 2 ≠ 0)] at hlhs
      rw [padicValNat_two_mul ha0 (by lia : a - 1 ≠ 0)] at hrhs
      have hodd_a1 : Odd (a - 1) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by lia⟩
      rw [padicValNat_two_of_odd hodd_a1, add_zero] at hrhs
      lia
    have hlt := padicValNat_two_succ_add_two_lt hd_ge
    lia
  have hval := twoAdicValInt_basisSeq_of_lt (n := n) (r := 1) hk hj (by lia : 1 < j) ha2
    hn hd1 hd2
  rw [hval, hva_eq]
  have heq : 1 + 1 + padicValNat 2 ((a + 1).choose (a - 1)) = 1 + padicValNat 2 a := by lia
  rw [heq]; norm_cast

/-- If $2 \le k$, $a$ is odd, and $n = a(k + 1) + 1$, then $v_2(B_n(k, 0)) = 1$. -/
theorem twoAdicValInt_basisSeq_of_one_zero_odd {k n a : ℕ}
    (hk : 2 ≤ k) (hodd : Odd a) (hn : n = a * (k + 1) + 1) :
    twoAdicValInt (basisSeq k 0 n) = 1 := by
  have ha1 : 1 ≤ a := by obtain ⟨m, rfl⟩ := hodd; lia
  rcases eq_or_lt_of_le ha1 with rfl | _
  · rw [hn, one_mul, basisSeq_eq_two_pow_sub hk (by lia) (by lia) (by lia),
      show k + 1 + 1 - k = 2 from by lia]
    norm_num
  · have hch0 : (a + 1 - 0 - 1).choose (a - 1) = a := by
      rw [show a + 1 - 0 - 1 = a from by lia]; exact choose_self_pred_eq ha1
    have hch1 : padicValNat 2 ((a + 1).choose (a - 1)) + 1 = padicValNat 2 (a + 1) := by
      have h := padicValNat_two_choose_succ_pred ha1
      rw [padicValNat_two_of_odd hodd, zero_add] at h
      exact h
    have hva : padicValNat 2 a = 0 := padicValNat_two_of_odd hodd
    have hva1_pos : 1 ≤ padicValNat 2 (a + 1) :=
      padicValNat_two_pos_of_even (by lia) hodd.add_one
    have hd3 : 0 < delta3 k 0 a 1 := by rw [delta3_eq (by lia) ha1, hch0, hva]; lia
    have hd4 : 0 < delta4 0 a 1 := by rw [delta4_eq (by lia) ha1, hch0, hva]; lia
    have hval := twoAdicValInt_basisSeq_of_gt hk (le_rfl : 0 + 1 ≤ 1) (by lia) ha1 hn hd3 hd4
    rw [hval, hch0, hva]; simp

/-- If $1 \le j$, $j + 1 < k$, $v_2(a) \le k$, and $n = a(k + 1) + (j + 1)$, then
$v_2(B_n(k, j)) = 1 + v_2(a)$. -/
theorem twoAdicValInt_basisSeq_of_succ_j {k j n a : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 1 < k) (hva : twoAdicValInt (a : ℤ) ≤ k)
    (hn : n = a * (k + 1) + (j + 1)) :
    twoAdicValInt (basisSeq k j n) = 1 + twoAdicValInt (a : ℤ) := by
  have hk : 2 ≤ k := by lia
  have ha0 : a ≠ 0 := by intro h0; subst h0; simp at hva
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hva_eq : twoAdicValInt (a : ℤ) = (padicValNat 2 a : ℕ∞) :=
    twoAdicValInt_natCast_of_ne_zero ha0
  have hva_le : padicValNat 2 a ≤ k := by rw [hva_eq] at hva; exact_mod_cast hva
  have hch0 : (a + (j + 1) - j - 1).choose (a - 1) = a := by
    rw [show a + (j + 1) - j - 1 = a from by lia]; exact choose_self_pred_eq ha1
  have hd3 : 0 < delta3 k j a (j + 1) := by
    rw [delta3_eq (by lia) ha1, hch0]; lia
  have hd4 : 0 < delta4 j a (j + 1) := by
    rw [delta4_eq (by lia) ha1, hch0]
    have hrat := choose_sub_one_mul_eq (j := j) ha1
    have hnz1 : (a + j + 1).choose (a - 1) ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hnz2 : (a + j + 1).choose a ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hv_eq : padicValNat 2 ((a + j + 1).choose (a - 1)) + padicValNat 2 (j + 2) =
        padicValNat 2 ((a + j + 1).choose a) + padicValNat 2 a := by
      have hlhs := padicValNat_two_mul hnz1 (by lia : j + 2 ≠ 0)
      have hrhs := padicValNat_two_mul hnz2 ha0
      rw [hrat] at hlhs
      lia
    have harg : a + (j + 1) = a + j + 1 := by lia
    rw [harg]
    have hlt := padicValNat_two_succ_add_two_lt hj1
    lia
  have hval := twoAdicValInt_basisSeq_of_gt hk le_rfl hj ha1 hn hd3 hd4
  rw [hval, hch0, hva_eq, show j + 1 - j = 1 from by lia]
  norm_cast

end Papers.arxiv_2106_15790

end
