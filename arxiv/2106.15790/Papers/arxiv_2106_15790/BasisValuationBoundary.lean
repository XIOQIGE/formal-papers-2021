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
# Supplementary Boundary Valuation Lemmas for $B_n(k, j)$

This module formalizes Lemmas 5, 6, and 7 (``, ``,
``) in Section 3 of Martin Bunder and Joseph Tonien,
*Generalized Fibonacci sequences and their properties* (`arXiv:2106.15790v1`),
under standard Lean axioms.

These three lemmas supplement Theorem 7 (``) at boundary parameters where the
leading terms in the two alternating sums interact: $v_2(a) = k + 1$ for $1 \le j < k - 1$ at
$r = 0$, $j = k - 1$ with $a$ even and $v_2(a) \le k / 2$ at $r = 0$, and $j = 0$ with $a$ even
and $v_2(a) \le k / 2$ at $r = 1$.

## Main declarations

* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_zero_eq_add_one`:
  $1 \le j < k - 1$, $n = a(k + 1)$, $v_2(a) = k + 1 \implies v_2(B_n(k, j)) = k + 2$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_zero_top`:
  $j = k - 1$, $n = a(k + 1)$, $a$ even, $2 v_2(a) \le k \implies
  v_2(B_n(k, k - 1)) = 1 + 2 v_2(a)$.
* `Papers.arxiv_2106_15790.twoAdicValInt_basisSeq_of_one_zero_even`:
  $j = 0$, $n = a(k + 1) + 1$, $a$ even, $2 v_2(a) \le k \implies v_2(B_n(k, 0)) = 1 + 2 v_2(a)$.

## Source correspondence

* Section 3, Lemma 5 (``): `twoAdicValInt_basisSeq_of_zero_eq_add_one`.
* Section 3, Lemma 6 (``): `twoAdicValInt_basisSeq_of_zero_top`.
* Section 3, Lemma 7 (``): `twoAdicValInt_basisSeq_of_one_zero_even`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_15790

/-! ### Private arithmetic, binomial, and binary-digit-sum helpers -/

private theorem padicValNat_two_mul_b {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValNat 2 (x * y) = padicValNat 2 x + padicValNat 2 y := by
  have hcast : ((padicValNat 2 (x * y) : ℕ) : ℕ∞) =
      ((padicValNat 2 x + padicValNat 2 y : ℕ) : ℕ∞) := by
    rw [← twoAdicValInt_natCast_of_ne_zero (mul_ne_zero hx hy), Nat.cast_mul, twoAdicValInt_mul,
      twoAdicValInt_natCast_of_ne_zero hx, twoAdicValInt_natCast_of_ne_zero hy]
    norm_cast
  exact_mod_cast hcast

private theorem padicValNat_two_of_odd_b {m : ℕ} (hm : Odd m) : padicValNat 2 m = 0 := by
  obtain ⟨q, rfl⟩ := hm
  have hcast : ((padicValNat 2 (2 * q + 1) : ℕ) : ℕ∞) = 0 := by
    rw [← twoAdicValInt_natCast_of_ne_zero (by lia), twoAdicValInt_eq_zero_iff]
    intro ⟨d, hd⟩
    lia
  exact_mod_cast hcast

private theorem padicValNat_two_lt_of_lt_two_pow_b {m e : ℕ} (hm : m ≠ 0) (h : m < 2 ^ e) :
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

private theorem two_pow_gt_add_one_b {d : ℕ} (hd : 2 ≤ d) : d + 1 < 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [Nat.pow_succ]; lia

private theorem padicValNat_two_add_succ_lt_b {d : ℕ} (hd : 2 ≤ d) :
    padicValNat 2 d + padicValNat 2 (d + 1) < d := by
  rcases Nat.even_or_odd d with hev | hodd
  · rw [padicValNat_two_of_odd_b hev.add_one, add_zero]
    exact padicValNat_two_lt_of_lt_two_pow_b (by lia) (lt_trans (Nat.lt_succ_self d)
      (two_pow_gt_add_one_b hd))
  · rw [padicValNat_two_of_odd_b hodd, zero_add]
    exact padicValNat_two_lt_of_lt_two_pow_b (by lia) (two_pow_gt_add_one_b hd)

private theorem choose_self_pred_eq_b {a : ℕ} (ha : 1 ≤ a) : a.choose (a - 1) = a := by
  rw [Nat.choose_symm ha, Nat.choose_one_right]

private theorem choose_sub_two_mul_eq_b {a d : ℕ} (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (a + d - 1).choose (a - 2) * (d * (d + 1)) = (a + d - 1).choose a * (a * (a - 1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a - 2 ≤ a + d - 1 by lia)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show a ≤ a + d - 1 by lia)
  rw [show a + d - 1 - (a - 2) = d + 1 from by lia] at h1
  rw [show a + d - 1 - a = d - 1 from by lia] at h2
  have hfa : a.factorial = a * (a - 1) * (a - 2).factorial := by
    have hfa1 : a.factorial = a * (a - 1).factorial := by
      conv_lhs => rw [show a = (a - 1) + 1 from by lia, Nat.factorial_succ]
      simp [show a - 1 + 1 = a from by lia]
    have hfa2 : (a - 1).factorial = (a - 1) * (a - 2).factorial := by
      conv_lhs => rw [show a - 1 = (a - 2) + 1 from by lia, Nat.factorial_succ]
      simp [show a - 2 + 1 = a - 1 from by lia]
    rw [hfa1, hfa2]; ring
  have hfd : (d + 1).factorial = (d + 1) * d * (d - 1).factorial := by
    have hfd1 : (d + 1).factorial = (d + 1) * d.factorial := Nat.factorial_succ d
    have hfd2 : d.factorial = d * (d - 1).factorial := by
      conv_lhs => rw [show d = (d - 1) + 1 from by lia, Nat.factorial_succ]
      simp [show d - 1 + 1 = d from by lia]
    rw [hfd1, hfd2]; ring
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

private theorem exists_sum_eq_two_pow_mul_b {ι : Type*} (s : Finset ι) (c : ι → ℤ) (e : ι → ℕ)
    (m : ℕ) (hm : ∀ x ∈ s, m ≤ e x) :
    ∃ C : ℤ, ∑ x ∈ s, c x * (2 : ℤ) ^ e x = (2 : ℤ) ^ m * C := by
  refine ⟨∑ x ∈ s, c x * (2 : ℤ) ^ (e x - m), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hexp : e x = m + (e x - m) := by
    have := hm x hx
    lia
  conv_lhs => rw [hexp, pow_add]
  ring

private theorem binaryDigitSum_two_pow_mul_add_b {k q m : ℕ} (hm : m < 2 ^ k) :
    binaryDigitSum (2 ^ k * q + m) = binaryDigitSum q + binaryDigitSum m := by
  induction k generalizing m with
  | zero =>
    have hm0 : m = 0 := by simp only [Nat.pow_zero] at hm; lia
    subst hm0; simp
  | succ k ih =>
    obtain ⟨d, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hlt : d < 2 ^ k := by rw [Nat.pow_succ] at hm; lia
      have hexp : 2 ^ (k + 1) * q + 2 * d = 2 * (2 ^ k * q + d) := by rw [Nat.pow_succ]; ring
      rw [hexp, binaryDigitSum_two_mul, ih hlt, binaryDigitSum_two_mul]
    · have hlt : d < 2 ^ k := by rw [Nat.pow_succ] at hm; lia
      have hexp : 2 ^ (k + 1) * q + (2 * d + 1) = 2 * (2 ^ k * q + d) + 1 := by
        rw [Nat.pow_succ]; ring
      rw [hexp, binaryDigitSum_two_mul_add_one, ih hlt, binaryDigitSum_two_mul_add_one,
        Nat.add_assoc]

private theorem binaryDigitSum_le_pred_b {k : ℕ} (hk : 2 ≤ k) : binaryDigitSum k ≤ k - 1 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have hm : 1 ≤ m := by lia
    rw [binaryDigitSum_two_mul]
    have := binaryDigitSum_le m
    lia
  · have hm : 1 ≤ m := by lia
    rw [binaryDigitSum_two_mul_add_one]
    have := binaryDigitSum_le m
    lia

private theorem binaryDigitSum_pos_b {k : ℕ} (hk : 0 < k) : 1 ≤ binaryDigitSum k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hm : 0 < m := by lia
      rw [binaryDigitSum_two_mul]
      exact ih m (by lia) hm
    · rw [binaryDigitSum_two_mul_add_one]; lia

private theorem choose_sub_two_self_eq_b {a : ℕ} (ha : 2 ≤ a) :
    (a.choose (a - 2) : ℤ) * 2 = (a : ℤ) * ((a : ℤ) - 1) := by
  have hsymm : a.choose (a - 2) = a.choose 2 := Nat.choose_symm ha
  have hmul : a.choose 2 * 2 = a * (a - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self a).two_dvd
  have hcast : ((a.choose (a - 2) : ℤ) * 2) = (a : ℤ) * ((a - 1 : ℕ) : ℤ) := by
    rw [hsymm]; exact_mod_cast hmul
  rw [hcast, Nat.cast_sub (by lia : 1 ≤ a), Nat.cast_one]

private theorem choose_succ_sub_one_eq_b {a : ℕ} (ha : 1 ≤ a) :
    ((a + 1).choose (a - 1) : ℤ) * 2 = (a : ℤ) * ((a : ℤ) + 1) := by
  have hsymm : (a + 1).choose (a - 1) = (a + 1).choose 2 := by
    have h := Nat.choose_symm (by lia : 2 ≤ a + 1)
    rw [show a + 1 - 2 = a - 1 from by lia] at h
    exact h
  have hmul : (a + 1).choose 2 * 2 = (a + 1) * a := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self (a + 1)).two_dvd
  have hcast : (((a + 1).choose (a - 1) : ℤ) * 2) = ((a + 1 : ℕ) : ℤ) * (a : ℤ) := by
    rw [hsymm]; exact_mod_cast hmul
  rw [hcast]; push_cast; ring

/-! ### Supplementary boundary valuation lemmas -/

/-- If $1 \le j < k - 1$, $n = a(k + 1)$, and $v_2(a) = k + 1$, then
$v_2(B_n(k, j)) = k + 2$. -/
theorem twoAdicValInt_basisSeq_of_zero_eq_add_one {k j n a : ℕ}
    (hj1 : 1 ≤ j) (hj : j + 1 < k) (hn : n = a * (k + 1))
    (hva : twoAdicValInt (a : ℤ) = ((k + 1 : ℕ) : ℕ∞)) :
    twoAdicValInt (basisSeq k j n) = ((k + 2 : ℕ) : ℕ∞) := by
  have hk : 3 ≤ k := by lia
  have hk2 : 2 ≤ k := by lia
  have hjk : j < k := by lia
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    rw [Nat.cast_zero, twoAdicValInt_zero] at hva
    exact ENat.natCast_ne_top (k + 1) hva.symm
  have hva_nat : padicValNat 2 a = k + 1 := by
    rw [twoAdicValInt_natCast_of_ne_zero ha0] at hva; exact_mod_cast hva
  have hpow_dvd : 2 ^ (k + 1) ∣ a := by
    rw [← hva_nat]; exact ⟨a.divMaxPow 2, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  obtain ⟨a', ha'⟩ := hpow_dvd
  have ha'_odd : Odd a' := by
    by_contra hnot
    have hev : Even a' := Nat.not_odd_iff_even.mp hnot
    obtain ⟨b, rfl⟩ := hev
    have hdvd : (2 : ℤ) ^ (k + 2) ∣ (a : ℤ) :=
      ⟨b, by rw [ha']; push_cast; rw [pow_succ]; ring⟩
    have hle : ((k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt (a : ℤ) := le_twoAdicValInt_iff_dvd.mpr hdvd
    rw [hva] at hle
    have : k + 2 ≤ k + 1 := by exact_mod_cast hle
    lia
  have ha'_pos : 1 ≤ a' := by obtain ⟨m, rfl⟩ := ha'_odd; lia
  have ha_ge : 4 ≤ a := by
    have : 2 ^ 4 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia)
    have : 2 ^ (k + 1) ≤ a := by rw [ha']; exact Nat.le_mul_of_pos_right _ ha'_pos
    lia
  have ha_even : Even a := by
    refine ⟨2 ^ k * a', ?_⟩
    rw [ha', Nat.pow_succ]; ring
  have hneg_a : (-1 : ℤ) ^ a = 1 := Even.neg_one_pow ha_even
  have hneg_a1 : (-1 : ℤ) ^ (a - 1) = -1 := by
    have hodd1 : Odd (a - 1) := by obtain ⟨m, rfl⟩ := ha_even; exact ⟨m - 1, by lia⟩
    exact Odd.neg_one_pow hodd1
  have hnj : j + 1 ≤ n := by
    have hmul : 4 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha_ge
    lia
  rw [basisSeq_eq_alternating_sum hk2 hjk hnj]
  have ha_succ : a = (a - 1) + 1 := by lia
  have ha1_succ : a - 1 = (a - 2) + 1 := by lia
  have hdiv1 : (n + 1) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hdiv2 : (n - j) / (k + 1) = a - 1 := by
    have hmul_a : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
      rw [← Nat.add_one_mul, ← ha_succ]
    exact Nat.div_eq_of_lt_le (by lia) (by rw [← ha_succ]; lia)
  have hsum1 :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) -
        ((k + a).choose (a - 2) : ℤ) * 2 ^ (k + 2) + 2 * (a : ℤ) := by
    rw [hdiv1]
    conv_lhs =>
      rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ,
        ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg1 : n - a * k = a := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hch1 : a.choose (a - 1) = a := choose_self_pred_eq_b (by lia)
    have hexp1 : n + 1 - a * (k + 1) = 1 := by lia
    have harg2 : n - (a - 1) * k = k + a := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp2 : n + 1 - (a - 1) * (k + 1) = k + 2 := by
      have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
        rw [← Nat.add_one_mul, ← ha_succ]
      lia
    rw [harg1, hch1, hexp1, hneg_a, harg2, show a - 1 - 1 = a - 2 from by lia, hexp2, hneg_a1]
    ring
  have hsum2 :
      ∑ i ∈ Finset.Icc 1 ((n - j) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - j - i * (k + 1))) -
        ((a + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 - j) := by
    rw [hdiv2]
    conv_lhs => rw [ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg : n - j - 1 - (a - 1) * k = a + k - j - 1 := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp : n - j - (a - 1) * (k + 1) = k + 1 - j := by
      have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
        rw [← Nat.add_one_mul, ← ha_succ]
      lia
    rw [harg, show a - 1 - 1 = a - 2 from by lia, hexp, hneg_a1]; ring
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 2))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (2 * k + 3) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
      lia)
  obtain ⟨C₂, hC₂⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 2))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - j - 1 - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n - j - i * (k + 1)) (2 * k + 2 - j) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
      lia)
  rw [hsum1, hsum2, hC₁, hC₂]
  have hB : -(2 ^ (2 * k + 3) * C₁ - ((k + a).choose (a - 2) : ℤ) * 2 ^ (k + 2) + 2 * (a : ℤ)) +
      (2 ^ (2 * k + 2 - j) * C₂ - ((a + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 - j)) =
      (-2 * (a : ℤ)) +
        (((k + a).choose (a - 2) : ℤ) * 2 ^ (k + 2) +
          (-((a + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 - j) +
            (-2 ^ (2 * k + 3) * C₁ + 2 ^ (2 * k + 2 - j) * C₂))) := by ring
  rw [hB]
  have hv_main : twoAdicValInt (-2 * (a : ℤ)) = ((k + 2 : ℕ) : ℕ∞) := by
    rw [show -2 * (a : ℤ) = -((2 : ℤ) ^ 1 * (a : ℤ)) by ring, twoAdicValInt_neg,
      twoAdicValInt_two_pow_mul, hva]
    norm_cast; lia
  have hv_t1 : ((k + 2 : ℕ) : ℕ∞) <
      twoAdicValInt (((k + a).choose (a - 2) : ℤ) * 2 ^ (k + 2)) := by
    have hnz : (k + a).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
    rw [mul_comm, twoAdicValInt_two_pow_mul, twoAdicValInt_natCast_of_ne_zero hnz]
    have hkum := padicValNat_two_choose_int (show a - 2 ≤ k + a by lia)
    rw [show k + a - (a - 2) = k + 2 from by lia] at hkum
    have hs_a2 : binaryDigitSum (a - 2) = binaryDigitSum a' + k - 1 := by
      have ha2_eq : a - 2 = 2 * (2 ^ k * a' - 1) := by
        have hpos : 1 ≤ 2 ^ k * a' := mul_pos (Nat.two_pow_pos k) ha'_pos
        rw [ha', Nat.pow_succ]; lia
      rw [ha2_eq, binaryDigitSum_two_mul]
      have hsub := binaryDigitSum_sub_one (mul_pos (Nat.two_pow_pos k) ha'_pos)
      have hv_ka' : padicValNat 2 (2 ^ k * a') = k := by
        have hcast : ((padicValNat 2 (2 ^ k * a') : ℕ) : ℕ∞) = (k : ℕ∞) := by
          rw [← twoAdicValInt_natCast_of_ne_zero (mul_ne_zero (pow_ne_zero k (by decide)) (by lia)),
            Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, twoAdicValInt_two_pow_mul,
            twoAdicValInt_natCast_of_ne_zero (by lia), padicValNat_two_of_odd_b ha'_odd,
            Nat.cast_zero, add_zero]
        exact_mod_cast hcast
      rw [binaryDigitSum_two_pow_mul, hv_ka'] at hsub
      have hpos_a' : 1 ≤ binaryDigitSum a' := binaryDigitSum_pos_b ha'_pos
      lia
    have hs_ka : binaryDigitSum (k + a) = binaryDigitSum a' + binaryDigitSum k := by
      have hlt_k : k < 2 ^ (k + 1) :=
        lt_trans (Nat.lt_succ_self k) (lt_trans (two_pow_gt_add_one_b hk2)
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self k)))
      rw [show k + a = 2 ^ (k + 1) * a' + k from by rw [ha']; ring,
        binaryDigitSum_two_pow_mul_add_b hlt_k]
    have hsk_le : binaryDigitSum k ≤ k - 1 := binaryDigitSum_le_pred_b hk2
    have hsk2_pos : 1 ≤ binaryDigitSum (k + 2) := binaryDigitSum_pos_b (by lia)
    have hv_pos : 1 ≤ padicValNat 2 ((k + a).choose (a - 2)) := by
      have hpos_a' : 1 ≤ binaryDigitSum a' := binaryDigitSum_pos_b ha'_pos
      have hs1_z : (binaryDigitSum (a - 2) : ℤ) = (binaryDigitSum a' : ℤ) + k - 1 := by
        rw [hs_a2]; lia
      have hs2_z : (binaryDigitSum (k + a) : ℤ) = (binaryDigitSum a' : ℤ) + binaryDigitSum k := by
        rw [hs_ka]; push_cast; rfl
      lia
    exact_mod_cast (by lia : k + 2 < (k + 2) + padicValNat 2 ((k + a).choose (a - 2)))
  have hv_t2 : ((k + 2 : ℕ) : ℕ∞) <
      twoAdicValInt (-((a + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 - j)) := by
    set d := k - j
    have hd_ge : 2 ≤ d := by lia
    have harg : a + k - j - 1 = a + d - 1 := by lia
    have hnz1 : (a + d - 1).choose (a - 2) ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hnz2 : (a + d - 1).choose a ≠ 0 := (Nat.choose_pos (by lia)).ne'
    have hrat := choose_sub_two_mul_eq_b (by lia : 2 ≤ a) hd_ge
    have hv_eq : padicValNat 2 ((a + d - 1).choose (a - 2)) + padicValNat 2 d +
        padicValNat 2 (d + 1) =
        padicValNat 2 ((a + d - 1).choose a) + padicValNat 2 a := by
      have hlhs := padicValNat_two_mul_b hnz1 (mul_ne_zero (by lia : d ≠ 0) (by lia : d + 1 ≠ 0))
      have hrhs := padicValNat_two_mul_b hnz2 (mul_ne_zero ha0 (by lia : a - 1 ≠ 0))
      rw [padicValNat_two_mul_b (by lia : d ≠ 0) (by lia : d + 1 ≠ 0)] at hlhs
      rw [hrat] at hlhs
      rw [padicValNat_two_mul_b ha0 (by lia : a - 1 ≠ 0)] at hrhs
      have hodd_a1 : Odd (a - 1) := by obtain ⟨m, rfl⟩ := ha_even; exact ⟨m - 1, by lia⟩
      rw [padicValNat_two_of_odd_b hodd_a1, add_zero] at hrhs
      lia
    have hlt := padicValNat_two_add_succ_lt_b hd_ge
    rw [harg, neg_mul, twoAdicValInt_neg, mul_comm, twoAdicValInt_two_pow_mul,
      twoAdicValInt_natCast_of_ne_zero hnz1]
    exact_mod_cast (by lia : k + 2 < (k + 1 - j) + padicValNat 2 ((a + d - 1).choose (a - 2)))
  have hv_rem : ((k + 2 : ℕ) : ℕ∞) <
      twoAdicValInt (-2 ^ (2 * k + 3) * C₁ + 2 ^ (2 * k + 2 - j) * C₂) := by
    have h1 : ((k + 2 : ℕ) : ℕ∞) < twoAdicValInt (-2 ^ (2 * k + 3) * C₁) := by
      rw [neg_mul, twoAdicValInt_neg, twoAdicValInt_two_pow_mul]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by lia : k + 2 < 2 * k + 3)) le_self_add
    have h2 : ((k + 2 : ℕ) : ℕ∞) < twoAdicValInt (2 ^ (2 * k + 2 - j) * C₂) := by
      rw [twoAdicValInt_two_pow_mul]
      exact lt_of_lt_of_le (Nat.cast_lt.mpr (by lia : k + 2 < 2 * k + 2 - j)) le_self_add
    exact lt_of_lt_of_le (lt_min h1 h2) (min_le_twoAdicValInt_add _ _)
  have hv_tail : twoAdicValInt (-2 * (a : ℤ)) <
      twoAdicValInt (((k + a).choose (a - 2) : ℤ) * 2 ^ (k + 2) +
        (-((a + k - j - 1).choose (a - 2) : ℤ) * 2 ^ (k + 1 - j) +
          (-2 ^ (2 * k + 3) * C₁ + 2 ^ (2 * k + 2 - j) * C₂))) := by
    rw [hv_main]
    refine lt_of_lt_of_le (lt_min hv_t1 ?_) (min_le_twoAdicValInt_add _ _)
    exact lt_of_lt_of_le (lt_min hv_t2 hv_rem) (min_le_twoAdicValInt_add _ _)
  rw [twoAdicValInt_add_eq_left_of_lt hv_tail, hv_main]

/-- If $k \ge 2$, $j = k - 1$, $n = a(k + 1)$, $a$ is even, and $2 v_2(a) \le k$
(equivalently $v_2(a) \le k / 2$), then $v_2(B_n(k, k - 1)) = 1 + 2 v_2(a)$. -/
theorem twoAdicValInt_basisSeq_of_zero_top {k n a : ℕ}
    (hk : 2 ≤ k) (heven : Even a) (hva : 2 * twoAdicValInt (a : ℤ) ≤ k)
    (hn : n = a * (k + 1)) :
    twoAdicValInt (basisSeq k (k - 1) n) = 1 + 2 * twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    rw [Nat.cast_zero, twoAdicValInt_zero] at hva
    have : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
    rw [this] at hva
    exact ENat.natCast_ne_top k (top_le_iff.mp hva)
  have ha2 : 2 ≤ a := by obtain ⟨m, rfl⟩ := heven; lia
  have hneg_a : (-1 : ℤ) ^ a = 1 := Even.neg_one_pow heven
  have hneg_a1 : (-1 : ℤ) ^ (a - 1) = -1 := by
    have hodd1 : Odd (a - 1) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by lia⟩
    exact Odd.neg_one_pow hodd1
  have hnj : k - 1 + 1 ≤ n := by
    have hmul : 2 * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) ha2
    lia
  rw [basisSeq_eq_alternating_sum hk (by lia : k - 1 < k) hnj]
  have ha_succ : a = (a - 1) + 1 := by lia
  have ha1_succ : a - 1 = (a - 2) + 1 := by lia
  have hdiv1 : (n + 1) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hdiv2 : (n - (k - 1)) / (k + 1) = a - 1 := by
    have hmul_a : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
      rw [← Nat.add_one_mul, ← ha_succ]
    exact Nat.div_eq_of_lt_le (by lia) (by rw [← ha_succ]; lia)
  have hsum1 :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
        2 * (a : ℤ) := by
    rw [hdiv1]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - a * k = a := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hch : a.choose (a - 1) = a := choose_self_pred_eq_b (by lia)
    rw [harg, hch, show n + 1 - a * (k + 1) = 1 from by lia, hneg_a]; ring
  have hsum2 :
      ∑ i ∈ Finset.Icc 1 ((n - (k - 1)) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - (k - 1) - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - (k - 1) - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 2),
        (-1 : ℤ) ^ i * ((n - (k - 1) - 1 - i * k).choose (i - 1) : ℤ) *
          2 ^ (n - (k - 1) - i * (k + 1))) -
        2 * (a : ℤ) * ((a : ℤ) - 1) := by
    rw [hdiv2]
    conv_lhs => rw [ha1_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 2) + 1), ← ha1_succ]
    have harg : n - (k - 1) - 1 - (a - 1) * k = a := by
      have : a * (k + 1) = (a - 1) * k + k + a := by
        calc
          a * (k + 1) = ((a - 1) + 1) * (k + 1) := by rw [← ha_succ]
          _ = (a - 1) * k + k + ((a - 1) + 1) := by ring
          _ = (a - 1) * k + k + a := by rw [← ha_succ]
      lia
    have hexp : n - (k - 1) - (a - 1) * (k + 1) = 2 := by
      have : (a - 1) * (k + 1) + (k + 1) = a * (k + 1) := by
        rw [← Nat.add_one_mul, ← ha_succ]
      lia
    rw [harg, show a - 1 - 1 = a - 2 from by lia, hexp, hneg_a1]
    have hch2 := choose_sub_two_self_eq_b ha2
    linarith
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (k + 2) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  obtain ⟨C₂, hC₂⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 2))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - (k - 1) - 1 - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n - (k - 1) - i * (k + 1)) (k + 3) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 2) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 2) * (k + 1) = i * (k + 1) + 2 * k + 2 := by ring
      lia)
  rw [hsum1, hsum2, hC₁, hC₂]
  have hrew : -(2 ^ (k + 2) * C₁ + 2 * (a : ℤ)) +
      (2 ^ (k + 3) * C₂ - 2 * (a : ℤ) * ((a : ℤ) - 1)) =
      -((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2)) + 2 ^ (k + 2) * (-C₁ + 2 * C₂) := by
    rw [show (2 : ℤ) ^ (k + 3) = 2 ^ (k + 2) * 2 from by rw [pow_succ]]
    ring
  rw [hrew]
  have hv_main :
      twoAdicValInt (-((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2))) = 1 + 2 * twoAdicValInt (a : ℤ) := by
    rw [twoAdicValInt_neg, twoAdicValInt_two_pow_mul, twoAdicValInt_pow]
    norm_cast
  have hv_rem : ((k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (k + 2) * (-C₁ + 2 * C₂)) := by
    rw [twoAdicValInt_two_pow_mul]; exact le_self_add
  have hv_lt : twoAdicValInt (-((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2))) <
      twoAdicValInt (2 ^ (k + 2) * (-C₁ + 2 * C₂)) := by
    rw [hv_main]
    have hlt_k : (1 : ℕ∞) + 2 * twoAdicValInt (a : ℤ) < ((k + 2 : ℕ) : ℕ∞) := by
      have hva_nat : 2 * padicValNat 2 a ≤ k := by
        rw [twoAdicValInt_natCast_of_ne_zero ha0] at hva; exact_mod_cast hva
      rw [twoAdicValInt_natCast_of_ne_zero ha0]
      exact_mod_cast (by lia : 1 + 2 * padicValNat 2 a < k + 2)
    exact lt_of_lt_of_le hlt_k hv_rem
  rw [twoAdicValInt_add_eq_left_of_lt hv_lt, hv_main]

/-- If $k \ge 2$, $j = 0$, $n = a(k + 1) + 1$, $a$ is even, and $2 v_2(a) \le k$
(equivalently $v_2(a) \le k / 2$), then $v_2(B_n(k, 0)) = 1 + 2 v_2(a)$. -/
theorem twoAdicValInt_basisSeq_of_one_zero_even {k n a : ℕ}
    (hk : 2 ≤ k) (heven : Even a) (hva : 2 * twoAdicValInt (a : ℤ) ≤ k)
    (hn : n = a * (k + 1) + 1) :
    twoAdicValInt (basisSeq k 0 n) = 1 + 2 * twoAdicValInt (a : ℤ) := by
  have ha0 : a ≠ 0 := by
    intro h0; subst h0
    rw [Nat.cast_zero, twoAdicValInt_zero] at hva
    have : (2 : ℕ∞) * ⊤ = ⊤ := ENat.mul_top (by decide)
    rw [this] at hva
    exact ENat.natCast_ne_top k (top_le_iff.mp hva)
  have ha2 : 2 ≤ a := by obtain ⟨m, rfl⟩ := heven; lia
  have hneg_a : (-1 : ℤ) ^ a = 1 := Even.neg_one_pow heven
  rw [basisSeq_eq_alternating_sum hk (by lia : 0 < k) (by lia : 0 + 1 ≤ n)]
  have ha_succ : a = (a - 1) + 1 := by lia
  have hdiv1 : (n + 1) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hdiv2 : (n - 0) / (k + 1) = a := by
    refine Nat.div_eq_of_lt_le (by lia) ?_
    have : (a + 1) * (k + 1) = a * (k + 1) + (k + 1) := by ring
    lia
  have hsum1 :
      ∑ i ∈ Finset.Icc 1 ((n + 1) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ) * 2 ^ (n + 1 - i * (k + 1))) +
        2 * (a : ℤ) * ((a : ℤ) + 1) := by
    rw [hdiv1]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - a * k = a + 1 := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    rw [harg, show n + 1 - a * (k + 1) = 2 from by lia, hneg_a]
    have hch := choose_succ_sub_one_eq_b (by lia : 1 ≤ a)
    linarith
  have hsum2 :
      ∑ i ∈ Finset.Icc 1 ((n - 0) / (k + 1)),
        (-1 : ℤ) ^ i * ((n - 0 - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - 0 - i * (k + 1)) =
      (∑ i ∈ Finset.Icc 1 (a - 1),
        (-1 : ℤ) ^ i * ((n - 0 - 1 - i * k).choose (i - 1) : ℤ) * 2 ^ (n - 0 - i * (k + 1))) +
        2 * (a : ℤ) := by
    rw [hdiv2]
    conv_lhs => rw [ha_succ, Finset.sum_Icc_succ_top (by lia : 1 ≤ (a - 1) + 1), ← ha_succ]
    have harg : n - 0 - 1 - a * k = a := by
      have : a * (k + 1) = a * k + a := by ring
      lia
    have hch : a.choose (a - 1) = a := choose_self_pred_eq_b (by lia)
    rw [harg, hch, show n - 0 - a * (k + 1) = 1 from by lia, hneg_a]; ring
  obtain ⟨C₁, hC₁⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n + 1 - i * (k + 1)) (k + 3) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  obtain ⟨C₂, hC₂⟩ := exists_sum_eq_two_pow_mul_b (Finset.Icc 1 (a - 1))
    (fun i ↦ (-1 : ℤ) ^ i * ((n - 0 - 1 - i * k).choose (i - 1) : ℤ))
    (fun i ↦ n - 0 - i * (k + 1)) (k + 2) (by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hle : (i + 1) * (k + 1) ≤ a * (k + 1) := Nat.mul_le_mul_right (k + 1) (by lia)
      have : (i + 1) * (k + 1) = i * (k + 1) + (k + 1) := by ring
      lia)
  rw [hsum1, hsum2, hC₁, hC₂]
  have hrew : -(2 ^ (k + 3) * C₁ + 2 * (a : ℤ) * ((a : ℤ) + 1)) +
      (2 ^ (k + 2) * C₂ + 2 * (a : ℤ)) =
      -((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2)) + 2 ^ (k + 2) * (-2 * C₁ + C₂) := by
    rw [show (2 : ℤ) ^ (k + 3) = 2 ^ (k + 2) * 2 from by rw [pow_succ]]
    ring
  rw [hrew]
  have hv_main :
      twoAdicValInt (-((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2))) = 1 + 2 * twoAdicValInt (a : ℤ) := by
    rw [twoAdicValInt_neg, twoAdicValInt_two_pow_mul, twoAdicValInt_pow]
    norm_cast
  have hv_rem : ((k + 2 : ℕ) : ℕ∞) ≤ twoAdicValInt (2 ^ (k + 2) * (-2 * C₁ + C₂)) := by
    rw [twoAdicValInt_two_pow_mul]; exact le_self_add
  have hv_lt : twoAdicValInt (-((2 : ℤ) ^ 1 * ((a : ℤ) ^ 2))) <
      twoAdicValInt (2 ^ (k + 2) * (-2 * C₁ + C₂)) := by
    rw [hv_main]
    have hlt_k : (1 : ℕ∞) + 2 * twoAdicValInt (a : ℤ) < ((k + 2 : ℕ) : ℕ∞) := by
      have hva_nat : 2 * padicValNat 2 a ≤ k := by
        rw [twoAdicValInt_natCast_of_ne_zero ha0] at hva; exact_mod_cast hva
      rw [twoAdicValInt_natCast_of_ne_zero ha0]
      exact_mod_cast (by lia : 1 + 2 * padicValNat 2 a < k + 2)
    exact lt_of_lt_of_le hlt_k hv_rem
  rw [twoAdicValInt_add_eq_left_of_lt hv_lt, hv_main]

end Papers.arxiv_2106_15790

end
