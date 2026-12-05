module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, "On $-1$-differential uniformity
   of ternary APN power functions", arXiv:2101.10543 (v1), https://arxiv.org/abs/2101.10543.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_10543.Preliminaries

/-!
# $-1$-Differential Uniformity of $x^{(3^n + 1)/4 + (3^n - 1)/2}$ over $\mathrm{GF}(3^n)$

This module formalizes Section 4 of Haode Yan,
*"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`):

1. **Main bound (`neg_one_cDiffUniformity_odd_apn_pow_le_four`)**:
   for any odd positive integer $n$ and $d = \frac{3^n + 1}{4} + \frac{3^n - 1}{2}$, the power
   function $x \mapsto x^d$ over $\mathrm{GF}(3^n)$ satisfies ${}_{-1}\Delta_{x^d} \le 4$.
2. **Concrete non-prime instantiations (`neg_one_cDiffUniformity_odd_apn_pow_three_le_four`,
   `neg_one_cDiffUniformity_odd_apn_pow_five_le_four`)**:
   explicit instantiations on $\mathrm{GF}(3^3)$ (order $27$) and $\mathrm{GF}(3^5)$ (order $243$).

## Source correspondence

* `main.tex` (`arXiv:2101.10543v1`, Section 4):
  * Theorem 5: `neg_one_cDiffUniformity_odd_apn_pow_le_four`.
  * Concrete instantiations: `neg_one_cDiffUniformity_odd_apn_pow_three_le_four`,
    `neg_one_cDiffUniformity_odd_apn_pow_five_le_four`.
-/

public section

namespace Papers.arxiv_2101_10543

open PaperLib

section OddAPNPowerHelpers

private noncomputable abbrev chi (n : ℕ) (x : GaloisField 3 n) : GaloisField 3 n :=
  x ^ ((3 ^ n - 1) / 2)

private def SharpSol (n d : ℕ) (b x : GaloisField 3 n) : Prop :=
  x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b

private lemma odd_apn_pow_params {n : ℕ} (hn : Odd n) :
    let d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
    0 < d ∧ Even d ∧ 2 * d = 3 * ((3 ^ n - 1) / 2) + 1 ∧ Nat.gcd d (3 ^ n - 1) ∣ 2 := by
  rcases hn with ⟨k, rfl⟩
  set m := 2 * k + 1
  have hmod4 : 3 ^ m % 4 = 3 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hmod2 : 3 ^ m % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have hm1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  set a := (3 ^ m + 1) / 4
  set q := (3 ^ m - 1) / 2
  have ha : 4 * a = 3 ^ m + 1 := by omega
  have hq : 2 * q = 3 ^ m - 1 := by omega
  set d := a + q
  have h3m1 : 3 ^ (m + 1) = 3 * 3 ^ m := by
    rw [pow_succ, mul_comm]
  have h4d : 4 * d = 3 ^ (m + 1) - 1 := by omega
  have hmod8 : 3 ^ (m + 1) % 8 = 1 := by
    have hexp : m + 1 = 2 * (k + 1) := by omega
    rw [hexp, pow_mul, Nat.pow_mod]
    norm_num
  have h3m1_le : 9 ≤ 3 ^ (m + 1) := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd_pos : 0 < d := by omega
  have hd_even : Even d := ⟨d / 2, by omega⟩
  have h2d : 2 * d = 3 * q + 1 := by omega
  have hgcd : Nat.gcd d (3 ^ m - 1) ∣ 2 := by
    rcases hd_even with ⟨r, hr⟩
    have hdr : d = 2 * r := by omega
    rw [hdr, ← hq, Nat.gcd_mul_left]
    have hcop : Nat.gcd r q = 1 := by
      refine Nat.eq_one_of_dvd_one ?_
      have hg1 : Nat.gcd r q ∣ 4 * r := dvd_mul_of_dvd_right (Nat.gcd_dvd_left r q) 4
      have hg2 : Nat.gcd r q ∣ 3 * q := dvd_mul_of_dvd_right (Nat.gcd_dvd_right r q) 3
      have h4r : 4 * r = 3 * q + 1 := by omega
      rw [h4r] at hg1
      exact (Nat.dvd_add_right hg2).mp hg1
    rw [hcop, mul_one]
  exact ⟨hd_pos, hd_even, h2d, hgcd⟩

private lemma pow_d_sq {n : ℕ} (hn : n ≠ 0) {d : ℕ}
    (h2d : 2 * d = 3 * ((3 ^ n - 1) / 2) + 1) (x : GaloisField 3 n) :
    (x ^ d) ^ 2 = chi n x * x := by
  rw [← pow_mul, mul_comm d 2]
  exact pow_three_mul_quadPow_add_one hn h2d x

private lemma pow_add_one_sub_sq {n : ℕ} (hn : n ≠ 0) {d : ℕ}
    (h2d : 2 * d = 3 * ((3 ^ n - 1) / 2) + 1) {b x : GaloisField 3 n}
    (heq : (x + 1) ^ d + x ^ d = b) :
    (b - x ^ d) ^ 2 = chi n (x + 1) * (x + 1) := by
  have hsub : b - x ^ d = (x + 1) ^ d := (eq_sub_of_add_eq heq).symm
  rw [hsub]
  exact pow_d_sq hn h2d (x + 1)

private lemma odd_apn_pow_b_eq_zero {n : ℕ} (hn : Odd n) :
    Nat.card {x : GaloisField 3 n //
      (x + 1) ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) +
        x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) = 0} = 0 := by
  obtain ⟨hd_pos, hd_even, -, -⟩ := odd_apn_pow_params hn
  set d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
  refine card_subtype_eq_zero fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_add, one_pow, zero_pow hd_pos.ne', add_zero] at hx
    exact one_ne_zero hx
  · have hpow_neg : (x + 1) ^ d = -(x ^ d) := eq_neg_of_add_eq_zero_left hx
    have hdiv_pow : ((x + 1) / x) ^ d = -1 := by
      rw [div_pow, hpow_neg, neg_div, div_self (pow_ne_zero d hx0)]
    rcases hd_even with ⟨m, hm⟩
    have hsq : IsSquare (-1 : GaloisField 3 n) :=
      ⟨((x + 1) / x) ^ m, by rw [← pow_add, ← hm, hdiv_pow]⟩
    exact not_isSquare_neg_one hn hsq

private lemma odd_apn_pow_b_eq_one_sharp_empty {n : ℕ} (hn : Odd n) :
    ∀ x : GaloisField 3 n,
      ¬ SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) 1 x := by
  obtain ⟨-, hd_even, h2d, -⟩ := odd_apn_pow_params hn
  set d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
  have hn0 : n ≠ 0 := hn.pos.ne'
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  rintro x ⟨hx0, hxm1, heq⟩
  have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (eq_neg_of_add_eq_zero_left h)
  set u : GaloisField 3 n := x ^ d
  have hu0 : u ≠ 0 := pow_ne_zero d hx0
  have hu_sq : u ^ 2 = chi n x * x := pow_d_sq hn0 h2d x
  have h1u_sq : (1 - u) ^ 2 = chi n (x + 1) * (x + 1) :=
    pow_add_one_sub_sq hn0 h2d heq
  have hchi1_dich : chi n (x + 1) = 1 ∨ chi n (x + 1) = -1 := quadPow_dichotomy hn0 hx1
  have hchi0_dich : chi n x = 1 ∨ chi n x = -1 := quadPow_dichotomy hn0 hx0
  rcases hchi1_dich with hchi1 | hchi1 <;> rcases hchi0_dich with hchi0 | hchi0
  · rw [hchi1, one_mul] at h1u_sq
    rw [hchi0, one_mul] at hu_sq
    have hu_zero : u = 0 := by
      calc
        u = (2 + 1) * u + ((1 - u) ^ 2 - u ^ 2 - 1) := by ring
        _ = ((-1) + 1) * u + ((x + 1) - x - 1) := by rw [h2, h1u_sq, hu_sq]
        _ = 0 := by ring
    exact hu0 hu_zero
  · rw [hchi1, one_mul] at h1u_sq
    rw [hchi0, neg_one_mul] at hu_sq
    have hprod : u * (u - 1) = 0 := by
      calc
        u * (u - 1) =
            (2 + 1) * u ^ 2 - (2 + 1) * u - ((1 - u) ^ 2 + u ^ 2 - 1) := by ring
        _ = ((-1) + 1) * u ^ 2 - ((-1) + 1) * u - ((x + 1) + (-x) - 1) := by
          rw [h2, h1u_sq, hu_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with hu_zero | hu_sub
    · exact hu0 hu_zero
    · have hu1 : u = 1 := sub_eq_zero.mp hu_sub
      have hx_eq : x = -1 := by
        calc
          x = -(u ^ 2) := by rw [hu_sq, neg_neg]
          _ = -1 := by rw [hu1, one_pow]
      exact hxm1 hx_eq
  · rw [hchi1, neg_one_mul] at h1u_sq
    rw [hchi0, one_mul] at hu_sq
    have hsq_zero : (u + 1) ^ 2 = 0 := by
      calc
        (u + 1) ^ 2 =
            (2 + 1) * (u ^ 2 + 1) - ((1 - u) ^ 2 + u ^ 2 + 1) := by ring
        _ = ((-1) + 1) * (u ^ 2 + 1) - (-(x + 1) + x + 1) := by
          rw [h2, h1u_sq, hu_sq]
        _ = 0 := by ring
    have hum1 : u = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hsq_zero)
    rcases hd_even with ⟨m, hm⟩
    have husq : IsSquare u := ⟨x ^ m, by change x ^ d = x ^ m * x ^ m; rw [hm, pow_add]⟩
    rw [hum1] at husq
    exact not_isSquare_neg_one hn husq
  · rw [hchi1, neg_one_mul] at h1u_sq
    rw [hchi0, neg_one_mul] at hu_sq
    have hu1 : u = 1 := by
      calc
        u = 1 + (2 + 1) * u + ((1 - u) ^ 2 - u ^ 2 + 1) - (2 + 1) := by ring
        _ = 1 + ((-1) + 1) * u + (-(x + 1) - (-x) + 1) - ((-1) + 1) := by
          rw [h2, h1u_sq, hu_sq]
        _ = 1 := by ring
    have hx_eq : x = -1 := by
      calc
        x = -(u ^ 2) := by rw [hu_sq, neg_neg]
        _ = -1 := by rw [hu1, one_pow]
    exact hxm1 hx_eq

private lemma sharpSol_sq_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x) :
    let u := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
    u ^ 2 = chi n x * x ∧ (b - u) ^ 2 = chi n (x + 1) * (x + 1) := by
  obtain ⟨-, -, h2d, -⟩ := odd_apn_pow_params hn
  exact ⟨pow_d_sq hn.pos.ne' h2d x, pow_add_one_sub_sq hn.pos.ne' h2d hx.2.2⟩

private lemma caseI_pow_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n} (hb : b ≠ 0)
    (hx : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x)
    (h1 : chi n (x + 1) = 1) (h0 : chi n x = 1) :
    x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) = (1 - b ^ 2) / b := by
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  set u : GaloisField 3 n := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
  obtain ⟨hu_sq, hbu_sq⟩ := sharpSol_sq_eq hn hx
  rw [h0, one_mul] at hu_sq
  rw [h1, one_mul] at hbu_sq
  have hmul : b * u = 1 - b ^ 2 := by
    calc
      b * u = (2 + 1) * b * u + ((b - u) ^ 2 - u ^ 2 - 1) + (1 - b ^ 2) := by ring
      _ = ((-1) + 1) * b * u + ((x + 1) - x - 1) + (1 - b ^ 2) := by
        rw [h2, hbu_sq, hu_sq]
      _ = 1 - b ^ 2 := by ring
  rw [← hmul, mul_div_cancel_left₀ u hb]

private lemma caseII_pow_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n} (hb : b ≠ 0)
    (hx : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x)
    (h1 : chi n (x + 1) = -1) (h0 : chi n x = -1) :
    x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) = (-1 - b ^ 2) / b := by
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  set u : GaloisField 3 n := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
  obtain ⟨hu_sq, hbu_sq⟩ := sharpSol_sq_eq hn hx
  rw [h0, neg_one_mul] at hu_sq
  rw [h1, neg_one_mul] at hbu_sq
  have hmul : b * u = -1 - b ^ 2 := by
    calc
      b * u = (2 + 1) * b * u + ((b - u) ^ 2 - u ^ 2 + 1) + (-1 - b ^ 2) := by ring
      _ = ((-1) + 1) * b * u + (-(x + 1) - (-x) + 1) + (-1 - b ^ 2) := by
        rw [h2, hbu_sq, hu_sq]
      _ = -1 - b ^ 2 := by ring
  rw [← hmul, mul_div_cancel_left₀ u hb]

private lemma caseIII_quad {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x)
    (h1 : chi n (x + 1) = 1) (h0 : chi n x = -1) :
    let u := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
    u ^ 2 + (-b) * u + (1 - b ^ 2) = 0 := by
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  set u : GaloisField 3 n := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
  obtain ⟨hu_sq, hbu_sq⟩ := sharpSol_sq_eq hn hx
  rw [h0, neg_one_mul] at hu_sq
  rw [h1, one_mul] at hbu_sq
  calc
    u ^ 2 + (-b) * u + (1 - b ^ 2) =
        (2 + 1) * u ^ 2 - (2 + 1) * b * u - ((b - u) ^ 2 + u ^ 2 - 1) := by ring
    _ = ((-1) + 1) * u ^ 2 - ((-1) + 1) * b * u - ((x + 1) + (-x) - 1) := by
      rw [h2, hbu_sq, hu_sq]
    _ = 0 := by ring

private lemma caseIV_quad {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x)
    (h1 : chi n (x + 1) = -1) (h0 : chi n x = 1) :
    let u := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
    u ^ 2 + (-b) * u + (-1 - b ^ 2) = 0 := by
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  set u : GaloisField 3 n := x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)
  obtain ⟨hu_sq, hbu_sq⟩ := sharpSol_sq_eq hn hx
  rw [h0, one_mul] at hu_sq
  rw [h1, neg_one_mul] at hbu_sq
  calc
    u ^ 2 + (-b) * u + (-1 - b ^ 2) =
        (2 + 1) * u ^ 2 - (2 + 1) * b * u - ((b - u) ^ 2 + u ^ 2 + 1) := by ring
    _ = ((-1) + 1) * u ^ 2 - ((-1) + 1) * b * u - (-(x + 1) + x + 1) := by
      rw [h2, hbu_sq, hu_sq]
    _ = 0 := by ring

private lemma not_caseIII_and_caseIV {n : ℕ} (hn : Odd n) (b : GaloisField 3 n)
    {x₁ x₃ : GaloisField 3 n}
    (hx₁ : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x₁)
    (h1₁ : chi n (x₁ + 1) = 1) (h0₁ : chi n x₁ = -1)
    (hx₃ : SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x₃)
    (h1₃ : chi n (x₃ + 1) = -1) (h0₃ : chi n x₃ = 1) : False := by
  obtain ⟨-, hd_even, h2d, -⟩ := odd_apn_pow_params hn
  set d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
  have hn0 : n ≠ 0 := hn.pos.ne'
  have h2 : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  set u₁ : GaloisField 3 n := x₁ ^ d
  set u₂ : GaloisField 3 n := (x₁ + 1) ^ d
  set u₃ : GaloisField 3 n := x₃ ^ d
  set u₄ : GaloisField 3 n := (x₃ + 1) ^ d
  have hx₁1 : x₁ + 1 ≠ 0 := fun h ↦ hx₁.2.1 (eq_neg_of_add_eq_zero_left h)
  have hx₃1 : x₃ + 1 ≠ 0 := fun h ↦ hx₃.2.1 (eq_neg_of_add_eq_zero_left h)
  have hu₄ : u₄ ≠ 0 := pow_ne_zero d hx₃1
  have hu₁₂_sum : u₁ + u₂ = b := by rw [add_comm]; exact hx₁.2.2
  have hu₃₄_sum : u₃ + u₄ = b := by rw [add_comm]; exact hx₃.2.2
  have hu₁_sq : u₁ ^ 2 = -x₁ := by simpa [u₁, h0₁] using pow_d_sq hn0 h2d x₁
  have hu₂_sq : u₂ ^ 2 = x₁ + 1 := by simpa [u₂, h1₁] using pow_d_sq hn0 h2d (x₁ + 1)
  have hu₃_sq : u₃ ^ 2 = x₃ := by simpa [u₃, h0₃] using pow_d_sq hn0 h2d x₃
  have hu₄_sq : u₄ ^ 2 = -(x₃ + 1) := by simpa [u₄, h1₃] using pow_d_sq hn0 h2d (x₃ + 1)
  have hsum_sq : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2 = 0 := by
    rw [hu₁_sq, hu₂_sq, hu₃_sq, hu₄_sq]
    ring
  set δ₁ : GaloisField 3 n := u₁ / u₄
  set δ₂ : GaloisField 3 n := u₂ / u₄
  set δ₃ : GaloisField 3 n := u₃ / u₄
  have hδ₃ : δ₃ = δ₁ + δ₂ - 1 := by
    calc
      δ₃ = (u₃ + u₄ - u₄) / u₄ := by ring
      _ = (u₁ + u₂ - u₄) / u₄ := by rw [hu₃₄_sum, hu₁₂_sum]
      _ = δ₁ + δ₂ - 1 := by dsimp [δ₁, δ₂]; field_simp [hu₄]
  have hδ_sq : δ₁ ^ 2 + δ₂ ^ 2 + δ₃ ^ 2 + 1 = 0 := by
    calc
      δ₁ ^ 2 + δ₂ ^ 2 + δ₃ ^ 2 + 1 =
          (u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 + u₄ ^ 2) / u₄ ^ 2 := by
        dsimp [δ₁, δ₂, δ₃]
        field_simp [hu₄]
      _ = 0 := by rw [hsum_sq, zero_div]
  have hneg_δ₂ : (2 * δ₁ + δ₂ - 1) ^ 2 = -δ₂ := by
    calc
      (2 * δ₁ + δ₂ - 1) ^ 2 =
          (2 + 1) * (2 * δ₁ ^ 2 + 2 * δ₁ * δ₂ - 2 * δ₁ + δ₂ ^ 2 - δ₂ + 1) -
            (δ₁ ^ 2 + δ₂ ^ 2 + (δ₁ + δ₂ - 1) ^ 2 + 1) - δ₂ := by ring
      _ = ((-1) + 1) * (2 * δ₁ ^ 2 + 2 * δ₁ * δ₂ - 2 * δ₁ + δ₂ ^ 2 - δ₂ + 1) -
            (δ₁ ^ 2 + δ₂ ^ 2 + δ₃ ^ 2 + 1) - δ₂ := by rw [← hδ₃, h2]
      _ = -δ₂ := by rw [hδ_sq]; ring
  rcases hd_even with ⟨m, hm⟩
  set s : GaloisField 3 n := (x₁ + 1) ^ m / (x₃ + 1) ^ m
  have hs0 : s ≠ 0 := div_ne_zero (pow_ne_zero m hx₁1) (pow_ne_zero m hx₃1)
  have hu₂m : u₂ = ((x₁ + 1) ^ m) ^ 2 := by
    change (x₁ + 1) ^ d = ((x₁ + 1) ^ m) ^ 2
    rw [hm, pow_add, sq]
  have hu₄m : u₄ = ((x₃ + 1) ^ m) ^ 2 := by
    change (x₃ + 1) ^ d = ((x₃ + 1) ^ m) ^ 2
    rw [hm, pow_add, sq]
  have hs_sq : s ^ 2 = δ₂ := by
    change ((x₁ + 1) ^ m / (x₃ + 1) ^ m) ^ 2 = u₂ / u₄
    rw [div_pow, ← hu₂m, ← hu₄m]
  have hneg1 : ((2 * δ₁ + δ₂ - 1) / s) ^ 2 = -1 := by
    rw [div_pow, hneg_δ₂, hs_sq, neg_div, div_self (by rw [← hs_sq]; exact pow_ne_zero 2 hs0)]
  exact not_isSquare_neg_one hn ⟨(2 * δ₁ + δ₂ - 1) / s, by rw [← sq, hneg1]⟩

private lemma card_sharpSol_le_four {n : ℕ} (hn : Odd n) {b : GaloisField 3 n} (hb0 : b ≠ 0) :
    Nat.card {x : GaloisField 3 n //
      SharpSol n ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2) b x} ≤ 4 := by
  classical
  obtain ⟨hd_pos, -, -, hgcd⟩ := odd_apn_pow_params hn
  set d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
  have hn0 : n ≠ 0 := hn.pos.ne'
  have hgcd_card : Nat.gcd d (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hn0]
    exact hgcd
  have hsplit := card_subtype_split (GaloisField 3 n) (SharpSol n d b)
    (fun x ↦ chi n (x + 1) = chi n x)
  have hsame : Nat.card {x : GaloisField 3 n //
      SharpSol n d b x ∧ chi n (x + 1) = chi n x} ≤ 2 := by
    have hsplit1 := card_subtype_split (GaloisField 3 n)
      (fun x ↦ SharpSol n d b x ∧ chi n (x + 1) = chi n x) (fun x ↦ chi n x = 1)
    have hcase1 : Nat.card {x : GaloisField 3 n //
        (SharpSol n d b x ∧ chi n (x + 1) = chi n x) ∧ chi n x = 1} ≤ 1 := by
      refine le_trans (card_fiber_le_of_pow_pred hd_pos hgcd_card b _
        (fun u ↦ u = (1 - b ^ 2) / b) (fun _ hx ↦ hx.1.1.2.2) fun x hx ↦ ?_) ?_
      · exact caseI_pow_eq hn hb0 hx.1.1 (hx.1.2.trans hx.2) hx.2
      · exact card_subtype_le_one fun _ _ hu hv ↦ hu.trans hv.symm
    have hcase2 : Nat.card {x : GaloisField 3 n //
        (SharpSol n d b x ∧ chi n (x + 1) = chi n x) ∧ ¬ (chi n x = 1)} ≤ 1 := by
      refine le_trans (card_fiber_le_of_pow_pred hd_pos hgcd_card b _
        (fun u ↦ u = (-1 - b ^ 2) / b) (fun _ hx ↦ hx.1.1.2.2) fun x hx ↦ ?_) ?_
      · have hchi0 : chi n x = -1 :=
          (quadPow_dichotomy hn0 hx.1.1.1).resolve_left hx.2
        exact caseII_pow_eq hn hb0 hx.1.1 (hx.1.2.trans hchi0) hchi0
      · exact card_subtype_le_one fun _ _ hu hv ↦ hu.trans hv.symm
    exact le_trans hsplit1 (Nat.add_le_add hcase1 hcase2)
  have hdiff : Nat.card {x : GaloisField 3 n //
      SharpSol n d b x ∧ ¬ (chi n (x + 1) = chi n x)} ≤ 2 := by
    let P3 : GaloisField 3 n → Prop :=
      fun x ↦ SharpSol n d b x ∧ chi n (x + 1) = 1 ∧ chi n x = -1
    let P4 : GaloisField 3 n → Prop :=
      fun x ↦ SharpSol n d b x ∧ chi n (x + 1) = -1 ∧ chi n x = 1
    have hdisj : ∀ x, SharpSol n d b x ∧ ¬ (chi n (x + 1) = chi n x) → P3 x ∨ P4 x := by
      rintro x ⟨hx, hne⟩
      have hx1 : x + 1 ≠ 0 := fun h ↦ hx.2.1 (eq_neg_of_add_eq_zero_left h)
      rcases quadPow_dichotomy hn0 hx1 with h1 | h1 <;>
        rcases quadPow_dichotomy hn0 hx.1 with h0 | h0
      · exact absurd (h1.trans h0.symm) hne
      · exact Or.inl ⟨hx, h1, h0⟩
      · exact Or.inr ⟨hx, h1, h0⟩
      · exact absurd (h1.trans h0.symm) hne
    by_cases h3 : ∃ x₁, P3 x₁
    · rcases h3 with ⟨x₁, hx₁, h1₁, h0₁⟩
      have hsub3 : ∀ x, SharpSol n d b x ∧ ¬ (chi n (x + 1) = chi n x) → P3 x := by
        intro x hx
        rcases hdisj x hx with hp3 | hp4
        · exact hp3
        · exact False.elim (not_caseIII_and_caseIV hn b hx₁ h1₁ h0₁ hp4.1 hp4.2.1 hp4.2.2)
      refine le_trans (card_fiber_le_of_pow_pred hd_pos hgcd_card b _
        (fun u ↦ u ^ 2 + (-b) * u + (1 - b ^ 2) = 0) (fun _ hx ↦ hx.1.2.2) fun x hx ↦ ?_) ?_
      · have hp3 := hsub3 x hx
        exact caseIII_quad hn hp3.1 hp3.2.1 hp3.2.2
      · exact card_quadratic_roots_le_two (-b) (1 - b ^ 2)
    · have hsub4 : ∀ x, SharpSol n d b x ∧ ¬ (chi n (x + 1) = chi n x) → P4 x := by
        intro x hx
        rcases hdisj x hx with hp3 | hp4
        · exact False.elim (h3 ⟨x, hp3⟩)
        · exact hp4
      refine le_trans (card_fiber_le_of_pow_pred hd_pos hgcd_card b _
        (fun u ↦ u ^ 2 + (-b) * u + (-1 - b ^ 2) = 0) (fun _ hx ↦ hx.1.2.2) fun x hx ↦ ?_) ?_
      · have hp4 := hsub4 x hx
        exact caseIV_quad hn hp4.1 hp4.2.1 hp4.2.2
      · exact card_quadratic_roots_le_two (-b) (-1 - b ^ 2)
  exact le_trans hsplit (Nat.add_le_add hsame hdiff)

end OddAPNPowerHelpers

/-- For any odd positive integer `n` and `d = (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2`, the power
function $x \mapsto x^d$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `4`. -/
theorem neg_one_cDiffUniformity_odd_apn_pow_le_four {n : ℕ} (hn : Odd n) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ n + 1) / 4 + (3 ^ n - 1) / 2)) (-1) ≤ 4 := by
  obtain ⟨hd_pos, hd_even, -, hgcd⟩ := odd_apn_pow_params hn
  set d := (3 ^ n + 1) / 4 + (3 ^ n - 1) / 2
  have hgcd4 : Nat.gcd d (3 ^ n - 1) ≤ 4 :=
    le_trans (Nat.le_of_dvd (by decide) hgcd) (by decide)
  refine cDiffUniformity_neg_one_pow_le hn.pos hgcd4 fun b ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0
    rw [odd_apn_pow_b_eq_zero hn]
    exact Nat.zero_le 4
  · by_cases hb1 : b = 1
    · subst hb1
      have hle := card_negOneDiff_le_of_even_one n d
      have hzero : Nat.card {x : GaloisField 3 n // SharpSol n d 1 x} = 0 :=
        card_subtype_eq_zero (odd_apn_pow_b_eq_one_sharp_empty hn)
      change Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = 1} ≤
        Nat.card {x : GaloisField 3 n // SharpSol n d 1 x} + 2 at hle
      omega
    · have hle : Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤
          Nat.card {x : GaloisField 3 n // SharpSol n d b x} :=
        card_negOneDiff_le_of_even_ne_one hd_pos hd_even hb1
      exact le_trans hle (card_sharpSol_le_four hn hb0)

/-- Concrete instantiation of the odd-exponent $(-1)$-differential uniformity bound on
`GaloisField 3 3` (order `27`). -/
theorem neg_one_cDiffUniformity_odd_apn_pow_three_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 3)
      (fun x ↦ x ^ ((3 ^ 3 + 1) / 4 + (3 ^ 3 - 1) / 2)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_odd_apn_pow_le_four (by decide)

/-- Concrete instantiation of the odd-exponent $(-1)$-differential uniformity bound on
`GaloisField 3 5` (order `243`). -/
theorem neg_one_cDiffUniformity_odd_apn_pow_five_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 5)
      (fun x ↦ x ^ ((3 ^ 5 + 1) / 4 + (3 ^ 5 - 1) / 2)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_odd_apn_pow_le_four (by decide)

end Papers.arxiv_2101_10543
