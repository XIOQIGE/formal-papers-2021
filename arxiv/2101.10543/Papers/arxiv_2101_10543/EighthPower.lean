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
# $-1$-Differential Uniformity of $x^{(3^{n+1} - 1)/8}$ and Related Powers

This module formalizes Section 3 of Haode Yan,
*"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`):

1. **Main bound for $n \equiv 1 \pmod 4$ (`neg_one_cDiffUniformity_eighth_pow_le_two`)**:
   for $n \equiv 1 \pmod 4$ and $d = \frac{3^{n+1} - 1}{8}$, $x \mapsto x^d$ over
   $\mathrm{GF}(3^n)$ satisfies ${}_{-1}\Delta_{x^d} \le 2$.
2. **Main bound for $n \equiv 3 \pmod 4$ (`neg_one_cDiffUniformity_eighth_pow_le_four`)**:
   for $n \equiv 3 \pmod 4$ and $d = \frac{3^{n+1} - 1}{8}$, $x \mapsto x^d$ over
   $\mathrm{GF}(3^n)$ satisfies ${}_{-1}\Delta_{x^d} \le 4$.
3. **Twisted power corollary (`neg_one_cDiffUniformity_eighth_pow_add`,
   `neg_one_cDiffUniformity_eighth_pow_add_le_two`,
   `neg_one_cDiffUniformity_eighth_pow_add_le_four`)**:
   for odd $n$ and $d' = \frac{3^{n+1} - 1}{8} + \frac{3^n - 1}{2}$, embedding
   $\mathrm{GF}(3^n)$ into $\mathrm{GF}(3^{3n})$ yields ${}_{-1}\Delta_{x^{d'}} \le 2$ when
   $n \equiv 3 \pmod 4$ and ${}_{-1}\Delta_{x^{d'}} \le 4$ when $n \equiv 1 \pmod 4$.
4. **Concrete non-prime instantiations (`neg_one_cDiffUniformity_eighth_pow_five_le_two`,
   `neg_one_cDiffUniformity_eighth_pow_seven_le_four`,
   `neg_one_cDiffUniformity_eighth_pow_add_three_le_two`,
   `neg_one_cDiffUniformity_eighth_pow_add_five_le_four`)**:
   explicit instantiations on $\mathrm{GF}(3^3)$ (order $27$), $\mathrm{GF}(3^5)$ (order $243$),
   and $\mathrm{GF}(3^7)$ (order $2187$).

## Source correspondence

* `main.tex` (`arXiv:2101.10543v1`, Section 3):
  * Theorem 3: `neg_one_cDiffUniformity_eighth_pow_le_two`.
  * Theorem 4: `neg_one_cDiffUniformity_eighth_pow_le_four`.
  * Corollary 2: `neg_one_cDiffUniformity_eighth_pow_add`,
    `neg_one_cDiffUniformity_eighth_pow_add_le_two`,
    `neg_one_cDiffUniformity_eighth_pow_add_le_four`.
  * Concrete instantiations: `neg_one_cDiffUniformity_eighth_pow_five_le_two`,
    `neg_one_cDiffUniformity_eighth_pow_seven_le_four`,
    `neg_one_cDiffUniformity_eighth_pow_add_three_le_two`,
    `neg_one_cDiffUniformity_eighth_pow_add_five_le_four`.
-/

public section

namespace Papers.arxiv_2101_10543

open PaperLib

section EighthPowerHelpers

private noncomputable abbrev chi (n : ℕ) (x : GaloisField 3 n) : GaloisField 3 n :=
  x ^ ((3 ^ n - 1) / 2)

private lemma chi_dichotomy {n : ℕ} (hn : n ≠ 0) {x : GaloisField 3 n} (hx : x ≠ 0) :
    chi n x = 1 ∨ chi n x = -1 :=
  quadPow_dichotomy hn hx

private lemma eighth_pow_pos {n : ℕ} (hn : Odd n) : 0 < (3 ^ (n + 1) - 1) / 8 := by
  rcases hn with ⟨k, rfl⟩
  have h9 : 9 ≤ 3 ^ (2 * k + 1 + 1) := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (2 * k + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  generalize 3 ^ (2 * k + 1 + 1) = m at h9 ⊢
  omega

private lemma eighth_pow_four_mul {n : ℕ} (hn : Odd n) :
    4 * ((3 ^ (n + 1) - 1) / 8) = 3 * ((3 ^ n - 1) / 2) + 1 := by
  rcases hn with ⟨k, rfl⟩
  have hmod8 : (3 * 3 ^ (2 * k + 1)) % 8 = 1 := by
    rw [show 3 * 3 ^ (2 * k + 1) = 3 ^ (2 * (k + 1)) by ring, pow_mul, Nat.pow_mod]
    norm_num
  have hmod2 : 3 ^ (2 * k + 1) % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rw [show 3 ^ (2 * k + 1 + 1) = 3 * 3 ^ (2 * k + 1) by ring]
  have hq : 1 ≤ 3 ^ (2 * k + 1) := Nat.one_le_pow _ 3 (by decide)
  generalize 3 ^ (2 * k + 1) = q at hmod8 hmod2 hq ⊢
  omega

private lemma eighth_pow_odd_of_mod_one {n : ℕ} (hn : n % 4 = 1) :
    Odd ((3 ^ (n + 1) - 1) / 8) := by
  have hexp : n + 1 = 2 + 4 * (n / 4) := by omega
  have hmod16 : 3 ^ (n + 1) % 16 = 9 := by
    rw [hexp, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (3 ^ 4)]
    norm_num
  have h9 : 9 ≤ 3 ^ (n + 1) := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  generalize 3 ^ (n + 1) = m at hmod16 h9 ⊢
  rw [Nat.odd_iff]
  omega

private lemma eighth_pow_even_of_mod_three {n : ℕ} (hn : n % 4 = 3) :
    Even ((3 ^ (n + 1) - 1) / 8) := by
  have hexp : n + 1 = 4 * ((n + 1) / 4) := by omega
  have hmod16 : 3 ^ (n + 1) % 16 = 1 := by
    rw [hexp, pow_mul, Nat.pow_mod]
    norm_num
  have h1 : 1 ≤ 3 ^ (n + 1) := Nat.one_le_pow _ 3 (by decide)
  generalize 3 ^ (n + 1) = m at hmod16 h1 ⊢
  rw [Nat.even_iff]
  omega

private lemma eighth_pow_gcd_dvd_two {n : ℕ} (hn : Odd n) :
    Nat.gcd ((3 ^ (n + 1) - 1) / 8) (3 ^ n - 1) ∣ 2 := by
  set d := (3 ^ (n + 1) - 1) / 8
  have h4d : 4 * d = 3 * ((3 ^ n - 1) / 2) + 1 := eighth_pow_four_mul hn
  have heven : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h2q : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := Nat.mul_div_cancel' heven
  have hid : 8 * d - 3 * (3 ^ n - 1) = 2 := by omega
  have h1 : Nat.gcd d (3 ^ n - 1) ∣ 8 * d :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left d (3 ^ n - 1)) 8
  have h2 : Nat.gcd d (3 ^ n - 1) ∣ 3 * (3 ^ n - 1) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right d (3 ^ n - 1)) 3
  have hsub := Nat.dvd_sub h1 h2
  rwa [hid] at hsub

private lemma gcd_four_three_pow_sub_one_dvd_two {n : ℕ} (hn : Odd n) :
    Nat.gcd 4 (3 ^ n - 1) ∣ 2 := by
  rcases hn with ⟨k, rfl⟩
  have hmod4 : 3 ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  set q := 3 ^ (2 * k + 1)
  have hq : 1 ≤ q := Nat.one_le_pow _ 3 (by decide)
  have hnot4 : ¬ (4 ∣ q - 1) := by omega
  set g := Nat.gcd 4 (q - 1)
  have hg4 : g ∣ 4 := Nat.gcd_dvd_left 4 (q - 1)
  have hgq : g ∣ q - 1 := Nat.gcd_dvd_right 4 (q - 1)
  have hle : g ≤ 4 := Nat.le_of_dvd (by decide) hg4
  interval_cases g
  · exact absurd hg4 (by decide)
  · exact one_dvd 2
  · exact dvd_refl 2
  · exact absurd hg4 (by decide)
  · exact absurd hgq hnot4

private lemma eighth_pow_fourth {n : ℕ} (hn : Odd n) (x : GaloisField 3 n) :
    (x ^ ((3 ^ (n + 1) - 1) / 8)) ^ 4 = chi n x * x := by
  rw [← pow_mul, mul_comm _ 4]
  exact pow_three_mul_quadPow_add_one hn.pos.ne' (eighth_pow_four_mul hn) x

private lemma eq_of_eighth_pow_eq_of_chi_eq {n : ℕ} (hn : Odd n)
    {x₁ x₂ : GaloisField 3 n} (hx₁ : x₁ ≠ 0) (hchi : chi n x₁ = chi n x₂)
    (hpow : x₁ ^ ((3 ^ (n + 1) - 1) / 8) = x₂ ^ ((3 ^ (n + 1) - 1) / 8)) :
    x₁ = x₂ := by
  have h4 : (x₁ ^ ((3 ^ (n + 1) - 1) / 8)) ^ 4 =
      (x₂ ^ ((3 ^ (n + 1) - 1) / 8)) ^ 4 := by
    rw [hpow]
  rw [eighth_pow_fourth hn x₁, eighth_pow_fourth hn x₂, ← hchi] at h4
  have hchi0 : chi n x₁ ≠ 0 := by
    rcases chi_dichotomy hn.pos.ne' hx₁ with h | h <;> rw [h]
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  exact mul_left_cancel₀ hchi0 h4

private lemma eighth_pow_lin_eq {n : ℕ} (hn : Odd n) (b x : GaloisField 3 n)
    (hx : (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b) :
    b * (x ^ ((3 ^ (n + 1) - 1) / 8)) ^ 3 + b ^ 3 * x ^ ((3 ^ (n + 1) - 1) / 8) =
      -chi n (x + 1) * (x + 1) + chi n x * x + b ^ 4 := by
  set d := (3 ^ (n + 1) - 1) / 8
  set u := x ^ d
  have hu : u ^ 4 = chi n x * x := eighth_pow_fourth hn x
  have hu1 : (b - u) ^ 4 = chi n (x + 1) * (x + 1) := by
    have hbu : b - u = (x + 1) ^ d := (eq_sub_of_add_eq hx).symm
    rw [hbu]
    exact eighth_pow_fourth hn (x + 1)
  have hexp : (b - u) ^ 4 = b ^ 4 - (b * u ^ 3 + b ^ 3 * u) + u ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, sub_pow_char (p := 3) b u]
    ring
  linear_combination hu - hu1 + hexp

private lemma eighth_pow_case3_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b)
    (h1 : chi n (x + 1) = 1) (h2 : chi n x = -1) :
    (x ^ ((3 ^ (n + 1) - 1) / 8) + b) ^ 4 = -b ^ 4 - 1 := by
  set d := (3 ^ (n + 1) - 1) / 8
  set u := x ^ d
  have hlin := eighth_pow_lin_eq hn b x hx
  have hu : u ^ 4 = -x := by
    rw [eighth_pow_fourth hn x, h2, neg_one_mul]
  have hadd : (u + b) ^ 4 = u ^ 4 + (b * u ^ 3 + b ^ 3 * u) + b ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, add_pow_char (p := 3) u b]
    ring
  rw [h1, h2] at hlin
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
  linear_combination hadd + hu + hlin - x * h3 + b ^ 4 * h2neg

private lemma eighth_pow_case4_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b)
    (h1 : chi n (x + 1) = -1) (h2 : chi n x = 1) :
    (x ^ ((3 ^ (n + 1) - 1) / 8) + b) ^ 4 = -b ^ 4 + 1 := by
  set d := (3 ^ (n + 1) - 1) / 8
  set u := x ^ d
  have hlin := eighth_pow_lin_eq hn b x hx
  have hu : u ^ 4 = x := by
    rw [eighth_pow_fourth hn x, h2, one_mul]
  have hadd : (u + b) ^ 4 = u ^ 4 + (b * u ^ 3 + b ^ 3 * u) + b ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, add_pow_char (p := 3) u b]
    ring
  rw [h1, h2] at hlin
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
  linear_combination hadd + hu + hlin + x * h3 + b ^ 4 * h2neg

private lemma eighth_pow_case3_four_excl {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    ¬ (∃ x₃ x₄ : GaloisField 3 n,
        (x₃ ≠ 0 ∧ x₃ ≠ -1 ∧
          (x₃ + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x₃ ^ ((3 ^ (n + 1) - 1) / 8) = b ∧
          chi n (x₃ + 1) = 1 ∧ chi n x₃ = -1) ∧
        (x₄ ≠ 0 ∧ x₄ ≠ -1 ∧
          (x₄ + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x₄ ^ ((3 ^ (n + 1) - 1) / 8) = b ∧
          chi n (x₄ + 1) = -1 ∧ chi n x₄ = 1)) := by
  rintro ⟨x₃, x₄, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩, ⟨hx4_0, hx4_m1, hdiff4, h4_1, h4_2⟩⟩
  set d := (3 ^ (n + 1) - 1) / 8
  set u₃ := x₃ ^ d
  set u₄ := x₄ ^ d
  have heq3 : (u₃ + b) ^ 4 = -b ^ 4 - 1 := eighth_pow_case3_eq hn hdiff3 h3_1 h3_2
  have heq4 : (u₄ + b) ^ 4 = -b ^ 4 + 1 := eighth_pow_case4_eq hn hdiff4 h4_1 h4_2
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
  set S := u₃ ^ 2 - b * u₃ + u₄ ^ 2 - b * u₄ + b ^ 2
  have hpoly : S ^ 2 = -u₃ * (b - u₃) * u₄ * (b - u₄) := by
    have hid : S ^ 2 + u₃ * (b - u₃) * u₄ * (b - u₄) =
        (u₃ + b) ^ 4 + (u₄ + b) ^ 4 - b ^ 4 +
          (3 : GaloisField 3 n) * (-2 * u₃ ^ 3 * b - u₃ ^ 2 * b ^ 2 - 2 * u₃ * b ^ 3 -
            2 * u₄ ^ 3 * b - u₄ ^ 2 * b ^ 2 - 2 * u₄ * b ^ 3 +
            u₃ * (b - u₃) * u₄ * (b - u₄)) := by
      dsimp only [S]
      ring
    rw [heq3, heq4, h3] at hid
    linear_combination hid - b ^ 4 * h3
  have hbu3 : b - u₃ = (x₃ + 1) ^ d := (eq_sub_of_add_eq hdiff3).symm
  have hbu4 : b - u₄ = (x₄ + 1) ^ d := (eq_sub_of_add_eq hdiff4).symm
  set P := x₃ * (x₃ + 1) * x₄ * (x₄ + 1)
  have hprod : -u₃ * (b - u₃) * u₄ * (b - u₄) = -(P ^ d) := by
    rw [hbu3, hbu4]
    dsimp only [u₃, u₄, P]
    rw [mul_pow, mul_pow, mul_pow]
    ring
  have hx3_1 : x₃ + 1 ≠ 0 := fun h ↦ hx3_m1 (add_eq_zero_iff_eq_neg.mp h)
  have hx4_1 : x₄ + 1 ≠ 0 := fun h ↦ hx4_m1 (add_eq_zero_iff_eq_neg.mp h)
  have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx3_0 hx3_1) hx4_0) hx4_1
  have hS0 : S ≠ 0 := by
    intro h0
    rw [h0, hprod] at hpoly
    exact pow_ne_zero d hP0 (by linear_combination hpoly)
  have hchi_S : chi n (S ^ 2) = 1 := by
    dsimp only [chi]
    rw [← pow_mul, mul_comm 2, pow_mul]
    exact quadPow_sq_eq_one hn.pos.ne' hS0
  have hchi_P : chi n (-(P ^ d)) = -1 := by
    dsimp only [chi]
    rw [show -(P ^ d) = (-1) * P ^ d by ring, mul_pow, quadPow_neg_one hn]
    have hPd : (P ^ d) ^ ((3 ^ n - 1) / 2) = 1 := by
      rw [← pow_mul, mul_comm d, pow_mul]
      change (chi n P) ^ d = 1
      have hP1 : chi n P = 1 := by
        dsimp only [chi, P]
        rw [mul_pow, mul_pow, mul_pow]
        change chi n x₃ * chi n (x₃ + 1) * chi n x₄ * chi n (x₄ + 1) = 1
        rw [h3_2, h3_1, h4_2, h4_1]
        norm_num
      rw [hP1, one_pow]
    rw [hPd, mul_one]
  have hcongr := congrArg (chi n) (hpoly.trans hprod)
  rw [hchi_S, hchi_P] at hcongr
  exact neg_one_ne_one hcongr.symm

private lemma eighth_pow_no_sharp_of_unit {n : ℕ} (hn : Odd n)
    {c : GaloisField 3 n} (hc1 : c = 1 ∨ c = -1)
    (hcd : c ^ ((3 ^ (n + 1) - 1) / 8) = c)
    {x : GaloisField 3 n} (hx0 : x ≠ 0) (hxm1 : x ≠ -1)
    (hx : (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = c) :
    False := by
  have hd_pos : 0 < (3 ^ (n + 1) - 1) / 8 := eighth_pow_pos hn
  have hgcd_d : Nat.gcd ((3 ^ (n + 1) - 1) / 8) (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hn.pos.ne']
    exact eighth_pow_gcd_dvd_two hn
  have hgcd_4 : Nat.gcd 4 (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hn.pos.ne']
    exact gcd_four_three_pow_sub_one_dvd_two hn
  set d := (3 ^ (n + 1) - 1) / 8
  set u := x ^ d
  have hu0 : u ≠ 0 := pow_ne_zero d hx0
  have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (add_eq_zero_iff_eq_neg.mp h)
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have hc0 : c ≠ 0 := by
    rcases hc1 with rfl | rfl
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hc4 : c ^ 4 = 1 := by
    rcases hc1 with rfl | rfl <;> norm_num
  have hxc : x ≠ c := by
    intro hxc_eq
    have hx' : (c + 1) ^ d + c ^ d = c := hxc_eq ▸ hx
    rw [hcd] at hx'
    have hpow0 : (c + 1) ^ d = 0 := by linear_combination hx'
    exact hxm1 (hxc_eq.trans (add_eq_zero_iff_eq_neg.mp (eq_zero_of_pow_eq_zero hpow0)))
  have huc : u ≠ c := by
    intro hu
    have hpow : x ^ d = c ^ d := hu.trans hcd.symm
    rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hpow with h | h
    · exact hxc h
    · rcases hc1 with rfl | rfl
      · exact hxm1 h
      · rw [neg_neg] at h
        subst h
        have hx' : ((1 : GaloisField 3 n) + 1) ^ d + (1 : GaloisField 3 n) ^ d = -1 := hx
        rw [show (1 + 1 : GaloisField 3 n) = 2 by ring, h2neg, hcd, one_pow,
          neg_add_cancel] at hx'
        exact neg_ne_zero.mpr one_ne_zero hx'.symm
  have hbij := bijective_frobenius_lin_one hn hc0
  rcases chi_dichotomy hn.pos.ne' hx1 with h1 | h1 <;>
      rcases chi_dichotomy hn.pos.ne' hx0 with h2 | h2
  · have hlin := eighth_pow_lin_eq hn c x hx
    rw [h1, h2, hc4] at hlin
    have hlin0 : c * u ^ 3 + c ^ 3 * u = c * (0 : GaloisField 3 n) ^ 3 + c ^ 3 * 0 := by
      rw [zero_pow (by decide), mul_zero, mul_zero, add_zero]
      linear_combination hlin
    exact hu0 (hbij.injective hlin0)
  · have heq := eighth_pow_case3_eq hn hx h1 h2
    rw [hc4] at heq
    have heq' : (u + c) ^ 4 = (1 : GaloisField 3 n) ^ 4 := by
      rw [one_pow]
      linear_combination heq - h2neg
    rcases pow_eq_pow_iff_of_gcd_dvd_two (by decide) hgcd_4 heq' with h | h
    · rcases hc1 with rfl | rfl
      · exact hu0 (by linear_combination h)
      · exact huc (by linear_combination h + h2neg)
    · rcases hc1 with rfl | rfl
      · exact huc (by linear_combination h - h2neg)
      · exact hu0 (by linear_combination h)
  · have heq := eighth_pow_case4_eq hn hx h1 h2
    rw [hc4, neg_add_cancel] at heq
    have hu_neg : u = -c := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero heq)
    have hx_eq : x = 1 := by
      have h4 := eighth_pow_fourth hn x
      change u ^ 4 = chi n x * x at h4
      rw [h2, one_mul, hu_neg] at h4
      have hneg4 : (-c) ^ 4 = 1 := by
        calc
          (-c) ^ 4 = c ^ 4 := by ring
          _ = 1 := hc4
      exact h4.symm.trans hneg4
    subst hx_eq
    have hu1 : u = 1 := one_pow d
    have hcm1 : c = -1 := by linear_combination hu_neg - hu1
    subst hcm1
    have hx' : ((1 : GaloisField 3 n) + 1) ^ d + (1 : GaloisField 3 n) ^ d = -1 := hx
    rw [show (1 + 1 : GaloisField 3 n) = 2 by ring, h2neg, hcd, one_pow, neg_add_cancel] at hx'
    exact neg_ne_zero.mpr one_ne_zero hx'.symm
  · have hlin := eighth_pow_lin_eq hn c x hx
    rw [h1, h2, hc4] at hlin
    have hlinc : c * u ^ 3 + c ^ 3 * u = c * c ^ 3 + c ^ 3 * c := by
      calc
        c * u ^ 3 + c ^ 3 * u = -(-1 : GaloisField 3 n) * (x + 1) + (-1) * x + 1 := hlin
        _ = 2 := by ring
        _ = -1 := h2neg
        _ = (-1) * 1 := by ring
        _ = (2 : GaloisField 3 n) * c ^ 4 := by rw [h2neg, hc4]
        _ = c * c ^ 3 + c ^ 3 * c := by ring
    exact huc (hbij.injective hlinc)

private lemma eighth_pow_opp_eq_of_same_sign {n : ℕ} (hn : n % 4 = 1) (b : GaloisField 3 n)
    {x₁ x₂ : GaloisField 3 n} (hx1_0 : x₁ ≠ 0) (hx2_m1 : x₂ ≠ -1)
    (hdiff2 : (x₂ + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x₂ ^ ((3 ^ (n + 1) - 1) / 8) = b)
    (hchi_eq : chi n x₁ = chi n x₂) (hchi_ne : chi n (x₂ + 1) ≠ chi n x₁)
    (hpow4 : (x₁ ^ ((3 ^ (n + 1) - 1) / 8) + b) ^ 4 =
      (x₂ ^ ((3 ^ (n + 1) - 1) / 8) + b) ^ 4) :
    x₁ = x₂ := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hd_pos : 0 < (3 ^ (n + 1) - 1) / 8 := eighth_pow_pos hodd_n
  have hodd_d : Odd ((3 ^ (n + 1) - 1) / 8) := eighth_pow_odd_of_mod_one hn
  have hgcd_d : Nat.gcd ((3 ^ (n + 1) - 1) / 8) (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hodd_n.pos.ne']
    exact eighth_pow_gcd_dvd_two hodd_n
  have hgcd_4 : Nat.gcd 4 (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hodd_n.pos.ne']
    exact gcd_four_three_pow_sub_one_dvd_two hodd_n
  set d := (3 ^ (n + 1) - 1) / 8
  rcases pow_eq_pow_iff_of_gcd_dvd_two (by decide) hgcd_4 hpow4 with h | h
  · have hu_eq : x₁ ^ d = x₂ ^ d := add_right_cancel h
    exact eq_of_eighth_pow_eq_of_chi_eq hodd_n hx1_0 hchi_eq hu_eq
  · exfalso
    have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
    have hu_eq : x₁ ^ d = (x₂ + 1) ^ d := by
      calc
        x₁ ^ d = -(x₂ ^ d + b) - b := eq_sub_of_add_eq h
        _ = -x₂ ^ d - (2 : GaloisField 3 n) * b := by ring
        _ = -x₂ ^ d - (-1) * b := by rw [h2neg]
        _ = b - x₂ ^ d := by ring
        _ = (x₂ + 1) ^ d := (eq_sub_of_add_eq hdiff2).symm
    rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hu_eq with hx_eq | hx_eq
    · have hchi' : chi n x₁ = chi n (x₂ + 1) := by rw [hx_eq]
      exact hchi_ne hchi'.symm
    · rw [hx_eq, hodd_d.neg_pow] at hu_eq
      have h2u : (2 : GaloisField 3 n) * (x₂ + 1) ^ d = 0 := by linear_combination -hu_eq
      rw [h2neg, neg_one_mul, neg_eq_zero] at h2u
      have hx2_1 : x₂ + 1 ≠ 0 := fun h0 ↦ hx2_m1 (add_eq_zero_iff_eq_neg.mp h0)
      exact pow_ne_zero d hx2_1 h2u

private lemma eighth_pow_same_chi_le_one {n : ℕ} (hn : n % 4 = 1) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x ≠ 0 ∧ x ≠ -1 ∧
        (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b) ∧
      chi n (x + 1) = chi n x} ≤ 1 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hd_pos : 0 < (3 ^ (n + 1) - 1) / 8 := eighth_pow_pos hodd_n
  have hodd_d : Odd ((3 ^ (n + 1) - 1) / 8) := eighth_pow_odd_of_mod_one hn
  have hgcd_d : Nat.gcd ((3 ^ (n + 1) - 1) / 8) (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hodd_n.pos.ne']
    exact eighth_pow_gcd_dvd_two hodd_n
  set d := (3 ^ (n + 1) - 1) / 8
  refine card_subtype_le_one fun x₁ x₂
      ⟨⟨hx1_0, _, hdiff1⟩, hchi1⟩ ⟨⟨hx2_0, hx2_m1, hdiff2⟩, hchi2⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0
    exfalso
    have hlin1 := eighth_pow_lin_eq hodd_n 0 x₁ hdiff1
    rw [hchi1] at hlin1
    have hchi0 : chi n x₁ = 0 := by linear_combination hlin1
    rcases chi_dichotomy hodd_n.pos.ne' hx1_0 with h | h <;> rw [h] at hchi0
    · exact one_ne_zero hchi0
    · exact neg_ne_zero.mpr one_ne_zero hchi0
  · have hbij := bijective_frobenius_lin_one hodd_n hb0
    have hlin1 := eighth_pow_lin_eq hodd_n b x₁ hdiff1
    have hlin2 := eighth_pow_lin_eq hodd_n b x₂ hdiff2
    rw [hchi1] at hlin1
    rw [hchi2] at hlin2
    by_cases hsame : chi n x₁ = chi n x₂
    · have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
        calc
          b * (x₁ ^ d) ^ 3 + b ^ 3 * x₁ ^ d =
              -chi n x₁ * (x₁ + 1) + chi n x₁ * x₁ + b ^ 4 := hlin1
          _ = -chi n x₁ + b ^ 4 := by ring
          _ = -chi n x₂ + b ^ 4 := by rw [hsame]
          _ = -chi n x₂ * (x₂ + 1) + chi n x₂ * x₂ + b ^ 4 := by ring
          _ = b * (x₂ ^ d) ^ 3 + b ^ 3 * x₂ ^ d := hlin2.symm)
      exact eq_of_eighth_pow_eq_of_chi_eq hodd_n hx1_0 hsame hu_eq
    · exfalso
      have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
      have hchi_sum : chi n x₁ + chi n x₂ = 0 := by
        rcases chi_dichotomy hodd_n.pos.ne' hx1_0 with ha1 | ha1 <;>
            rcases chi_dichotomy hodd_n.pos.ne' hx2_0 with ha2 | ha2
        · exact absurd (ha1.trans ha2.symm) hsame
        · rw [ha1, ha2, add_neg_cancel]
        · rw [ha1, ha2, neg_add_cancel]
        · exact absurd (ha1.trans ha2.symm) hsame
      have hsum_lin : b * (x₁ ^ d + x₂ ^ d) ^ 3 + b ^ 3 * (x₁ ^ d + x₂ ^ d) =
          b * b ^ 3 + b ^ 3 * b := by
        rw [add_pow_char (p := 3) (x₁ ^ d) (x₂ ^ d)]
        calc
          b * ((x₁ ^ d) ^ 3 + (x₂ ^ d) ^ 3) + b ^ 3 * (x₁ ^ d + x₂ ^ d) =
              (b * (x₁ ^ d) ^ 3 + b ^ 3 * x₁ ^ d) +
                (b * (x₂ ^ d) ^ 3 + b ^ 3 * x₂ ^ d) := by ring
          _ = (-chi n x₁ * (x₁ + 1) + chi n x₁ * x₁ + b ^ 4) +
              (-chi n x₂ * (x₂ + 1) + chi n x₂ * x₂ + b ^ 4) := by rw [hlin1, hlin2]
          _ = -(chi n x₁ + chi n x₂) + (2 : GaloisField 3 n) * b ^ 4 := by ring
          _ = -0 + (-1) * b ^ 4 := by rw [hchi_sum, h2neg]
          _ = (-1) * b ^ 4 := by ring
          _ = (2 : GaloisField 3 n) * b ^ 4 := by rw [h2neg]
          _ = b * b ^ 3 + b ^ 3 * b := by ring
      have hu_sum : x₁ ^ d + x₂ ^ d = b := hbij.injective hsum_lin
      have hu_eq : x₁ ^ d = (x₂ + 1) ^ d := by linear_combination hu_sum - hdiff2
      rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hu_eq with hx_eq | hx_eq
      · have hchi' : chi n x₁ = chi n (x₂ + 1) := by rw [hx_eq]
        rw [hchi2] at hchi'
        exact hsame hchi'
      · rw [hx_eq, hodd_d.neg_pow] at hu_eq
        have h2u : (2 : GaloisField 3 n) * (x₂ + 1) ^ d = 0 := by linear_combination -hu_eq
        rw [h2neg, neg_one_mul, neg_eq_zero] at h2u
        have hx2_1 : x₂ + 1 ≠ 0 := fun h0 ↦ hx2_m1 (add_eq_zero_iff_eq_neg.mp h0)
        exact pow_ne_zero d hx2_1 h2u

private lemma eighth_pow_diff_chi_le_one {n : ℕ} (hn : n % 4 = 1) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x ≠ 0 ∧ x ≠ -1 ∧
        (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b) ∧
      chi n (x + 1) ≠ chi n x} ≤ 1 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  refine card_subtype_le_one fun x₁ x₂
      ⟨⟨hx1_0, hx1_m1, hdiff1⟩, hchi1⟩ ⟨⟨hx2_0, hx2_m1, hdiff2⟩, hchi2⟩ ↦ ?_
  have hx1_1 : x₁ + 1 ≠ 0 := fun h ↦ hx1_m1 (add_eq_zero_iff_eq_neg.mp h)
  have hx2_1 : x₂ + 1 ≠ 0 := fun h ↦ hx2_m1 (add_eq_zero_iff_eq_neg.mp h)
  rcases chi_dichotomy hodd_n.pos.ne' hx1_1 with ha1 | ha1 <;>
      rcases chi_dichotomy hodd_n.pos.ne' hx1_0 with hb1 | hb1 <;>
      rcases chi_dichotomy hodd_n.pos.ne' hx2_1 with ha2 | ha2 <;>
      rcases chi_dichotomy hodd_n.pos.ne' hx2_0 with hb2 | hb2
  all_goals
    try exact absurd (ha1.trans hb1.symm) hchi1
    try exact absurd (ha2.trans hb2.symm) hchi2
  · have hpow4 := (eighth_pow_case3_eq hodd_n hdiff1 ha1 hb1).trans
      (eighth_pow_case3_eq hodd_n hdiff2 ha2 hb2).symm
    exact eighth_pow_opp_eq_of_same_sign hn b hx1_0 hx2_m1 hdiff2 (hb1.trans hb2.symm)
      (by rw [ha2, hb1]; exact neg_one_ne_one.symm) hpow4
  · exact absurd ⟨x₁, x₂, ⟨hx1_0, hx1_m1, hdiff1, ha1, hb1⟩,
      ⟨hx2_0, hx2_m1, hdiff2, ha2, hb2⟩⟩ (eighth_pow_case3_four_excl hodd_n b)
  · exact absurd ⟨x₂, x₁, ⟨hx2_0, hx2_m1, hdiff2, ha2, hb2⟩,
      ⟨hx1_0, hx1_m1, hdiff1, ha1, hb1⟩⟩ (eighth_pow_case3_four_excl hodd_n b)
  · have hpow4 := (eighth_pow_case4_eq hodd_n hdiff1 ha1 hb1).trans
      (eighth_pow_case4_eq hodd_n hdiff2 ha2 hb2).symm
    exact eighth_pow_opp_eq_of_same_sign hn b hx1_0 hx2_m1 hdiff2 (hb1.trans hb2.symm)
      (by rw [ha2, hb1]; exact neg_one_ne_one) hpow4

private lemma eighth_pow_same_chi_le_two {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x ≠ 0 ∧ x ≠ -1 ∧
        (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b) ∧
      chi n (x + 1) = chi n x} ≤ 2 := by
  set d := (3 ^ (n + 1) - 1) / 8
  have hsplit := card_subtype_split (GaloisField 3 n)
    (fun x ↦ (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) = chi n x)
    (fun x ↦ chi n x = 1)
  have hcase1 : Nat.card {x : GaloisField 3 n //
      ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) = chi n x) ∧
      chi n x = 1} ≤ 1 := by
    refine card_subtype_le_one fun x₁ x₂
        ⟨⟨⟨hx1_0, _, hdiff1⟩, hchi1⟩, hc1⟩ ⟨⟨⟨_, _, hdiff2⟩, hchi2⟩, hc2⟩ ↦ ?_
    by_cases hb0 : b = 0
    · subst hb0
      exfalso
      have hlin1 := eighth_pow_lin_eq hn 0 x₁ hdiff1
      rw [hchi1, hc1] at hlin1
      have h10 : (1 : GaloisField 3 n) = 0 := by linear_combination hlin1
      exact one_ne_zero h10
    · have hbij := bijective_frobenius_lin_one hn hb0
      have hlin1 := eighth_pow_lin_eq hn b x₁ hdiff1
      have hlin2 := eighth_pow_lin_eq hn b x₂ hdiff2
      rw [hchi1, hc1] at hlin1
      rw [hchi2, hc2] at hlin2
      have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
        calc
          b * (x₁ ^ d) ^ 3 + b ^ 3 * x₁ ^ d = -1 * (x₁ + 1) + 1 * x₁ + b ^ 4 := hlin1
          _ = -1 * (x₂ + 1) + 1 * x₂ + b ^ 4 := by ring
          _ = b * (x₂ ^ d) ^ 3 + b ^ 3 * x₂ ^ d := hlin2.symm)
      exact eq_of_eighth_pow_eq_of_chi_eq hn hx1_0 (hc1.trans hc2.symm) hu_eq
  have hcase2 : Nat.card {x : GaloisField 3 n //
      ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) = chi n x) ∧
      chi n x ≠ 1} ≤ 1 := by
    refine card_subtype_le_one fun x₁ x₂
        ⟨⟨⟨hx1_0, _, hdiff1⟩, hchi1⟩, hc1⟩ ⟨⟨⟨hx2_0, _, hdiff2⟩, hchi2⟩, hc2⟩ ↦ ?_
    have hcm1 : chi n x₁ = -1 := (chi_dichotomy hn.pos.ne' hx1_0).resolve_left hc1
    have hcm2 : chi n x₂ = -1 := (chi_dichotomy hn.pos.ne' hx2_0).resolve_left hc2
    by_cases hb0 : b = 0
    · subst hb0
      exfalso
      have hlin1 := eighth_pow_lin_eq hn 0 x₁ hdiff1
      rw [hchi1, hcm1] at hlin1
      have h10 : (1 : GaloisField 3 n) = 0 := by linear_combination -hlin1
      exact one_ne_zero h10
    · have hbij := bijective_frobenius_lin_one hn hb0
      have hlin1 := eighth_pow_lin_eq hn b x₁ hdiff1
      have hlin2 := eighth_pow_lin_eq hn b x₂ hdiff2
      rw [hchi1, hcm1] at hlin1
      rw [hchi2, hcm2] at hlin2
      have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
        calc
          b * (x₁ ^ d) ^ 3 + b ^ 3 * x₁ ^ d = -(-1) * (x₁ + 1) + (-1) * x₁ + b ^ 4 := hlin1
          _ = -(-1) * (x₂ + 1) + (-1) * x₂ + b ^ 4 := by ring
          _ = b * (x₂ ^ d) ^ 3 + b ^ 3 * x₂ ^ d := hlin2.symm)
      exact eq_of_eighth_pow_eq_of_chi_eq hn hx1_0 (hcm1.trans hcm2.symm) hu_eq
  have hcase2' : Nat.card {x : GaloisField 3 n //
      ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) = chi n x) ∧
      ¬ (chi n x = 1)} ≤ 1 := hcase2
  omega

private lemma eighth_pow_diff_chi_le_two {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x ≠ 0 ∧ x ≠ -1 ∧
        (x + 1) ^ ((3 ^ (n + 1) - 1) / 8) + x ^ ((3 ^ (n + 1) - 1) / 8) = b) ∧
      chi n (x + 1) ≠ chi n x} ≤ 2 := by
  set d := (3 ^ (n + 1) - 1) / 8
  have hgcd_4 : Nat.gcd 4 (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hn.pos.ne']
    exact gcd_four_three_pow_sub_one_dvd_two hn
  have hpair : ∀ x : GaloisField 3 n, x ≠ 0 → x ≠ -1 → chi n (x + 1) ≠ chi n x →
      (chi n (x + 1) = 1 ∧ chi n x = -1) ∨ (chi n (x + 1) = -1 ∧ chi n x = 1) := by
    intro x hx0 hxm1 hne
    have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (add_eq_zero_iff_eq_neg.mp h)
    rcases chi_dichotomy hn.pos.ne' hx1 with ha | ha <;>
        rcases chi_dichotomy hn.pos.ne' hx0 with hb' | hb'
    · exact absurd (ha.trans hb'.symm) hne
    · exact Or.inl ⟨ha, hb'⟩
    · exact Or.inr ⟨ha, hb'⟩
    · exact absurd (ha.trans hb'.symm) hne
  have hshift_card : ∀ c : GaloisField 3 n,
      Nat.card {u : GaloisField 3 n // (u + b) ^ 4 = c} ≤ 2 := by
    intro c
    let e : {u : GaloisField 3 n // (u + b) ^ 4 = c} ≃
        {w : GaloisField 3 n // w ^ 4 = c} :=
      { toFun := fun u ↦ ⟨u.1 + b, u.2⟩
        invFun := fun w ↦ ⟨w.1 - b, by simpa [sub_add_cancel] using w.2⟩
        left_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 b)
        right_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 b) }
    rw [Nat.card_congr e]
    exact card_pow_eq_le_two_of_gcd_dvd_two (by decide) hgcd_4 c
  by_cases hex3 : ∃ x₃ : GaloisField 3 n,
      (x₃ ≠ 0 ∧ x₃ ≠ -1 ∧ (x₃ + 1) ^ d + x₃ ^ d = b) ∧
      chi n (x₃ + 1) = 1 ∧ chi n x₃ = -1
  · rcases hex3 with ⟨x₃, ⟨hx3_0, hx3_m1, hdiff3⟩, h3_1, h3_2⟩
    let f : {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) ≠ chi n x} →
        {u : GaloisField 3 n // (u + b) ^ 4 = -b ^ 4 - 1} :=
      fun x ↦ ⟨x.1 ^ d, by
        rcases hpair x.1 x.2.1.1 x.2.1.2.1 x.2.2 with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact eighth_pow_case3_eq hn x.2.1.2.2 ha hb'
        · exact absurd ⟨x₃, x.1, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩,
            ⟨x.2.1.1, x.2.1.2.1, x.2.1.2.2, ha, hb'⟩⟩ (eighth_pow_case3_four_excl hn b)⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ h
      have hchi1 : chi n x₁.1 = -1 := by
        rcases hpair x₁.1 x₁.2.1.1 x₁.2.1.2.1 x₁.2.2 with ⟨_, hb'⟩ | ⟨ha, hb'⟩
        · exact hb'
        · exact absurd ⟨x₃, x₁.1, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩,
            ⟨x₁.2.1.1, x₁.2.1.2.1, x₁.2.1.2.2, ha, hb'⟩⟩ (eighth_pow_case3_four_excl hn b)
      have hchi2 : chi n x₂.1 = -1 := by
        rcases hpair x₂.1 x₂.2.1.1 x₂.2.1.2.1 x₂.2.2 with ⟨_, hb'⟩ | ⟨ha, hb'⟩
        · exact hb'
        · exact absurd ⟨x₃, x₂.1, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩,
            ⟨x₂.2.1.1, x₂.2.1.2.1, x₂.2.1.2.2, ha, hb'⟩⟩ (eighth_pow_case3_four_excl hn b)
      exact Subtype.ext (eq_of_eighth_pow_eq_of_chi_eq hn x₁.2.1.1
        (hchi1.trans hchi2.symm) (Subtype.mk.inj h))
    exact (Nat.card_le_card_of_injective f hinj).trans (hshift_card _)
  · let f : {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi n (x + 1) ≠ chi n x} →
        {u : GaloisField 3 n // (u + b) ^ 4 = -b ^ 4 + 1} :=
      fun x ↦ ⟨x.1 ^ d, by
        rcases hpair x.1 x.2.1.1 x.2.1.2.1 x.2.2 with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
        · exact absurd ⟨x.1, x.2.1, ha, hb'⟩ hex3
        · exact eighth_pow_case4_eq hn x.2.1.2.2 ha hb'⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ h
      have hchi1 : chi n x₁.1 = 1 := by
        rcases hpair x₁.1 x₁.2.1.1 x₁.2.1.2.1 x₁.2.2 with ⟨ha, hb'⟩ | ⟨_, hb'⟩
        · exact absurd ⟨x₁.1, x₁.2.1, ha, hb'⟩ hex3
        · exact hb'
      have hchi2 : chi n x₂.1 = 1 := by
        rcases hpair x₂.1 x₂.2.1.1 x₂.2.1.2.1 x₂.2.2 with ⟨ha, hb'⟩ | ⟨_, hb'⟩
        · exact absurd ⟨x₂.1, x₂.2.1, ha, hb'⟩ hex3
        · exact hb'
      exact Subtype.ext (eq_of_eighth_pow_eq_of_chi_eq hn x₁.2.1.1
        (hchi1.trans hchi2.symm) (Subtype.mk.inj h))
    exact (Nat.card_le_card_of_injective f hinj).trans (hshift_card _)

private lemma eighth_pow_add_gcd_dvd_two {n : ℕ} (hn : Odd n) :
    Nat.gcd ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) (3 ^ n - 1) ∣ 2 := by
  set d := (3 ^ (n + 1) - 1) / 8
  set q := (3 ^ n - 1) / 2
  set d' := d + q
  have h4d : 4 * d = 3 * q + 1 := eighth_pow_four_mul hn
  have heven : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h2q : 2 * q = 3 ^ n - 1 := Nat.mul_div_cancel' heven
  have hid : 8 * d' - 7 * (3 ^ n - 1) = 2 := by omega
  have h1 : Nat.gcd d' (3 ^ n - 1) ∣ 8 * d' :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_left d' (3 ^ n - 1)) 8
  have h2 : Nat.gcd d' (3 ^ n - 1) ∣ 7 * (3 ^ n - 1) :=
    dvd_mul_of_dvd_right (Nat.gcd_dvd_right d' (3 ^ n - 1)) 7
  have hsub := Nat.dvd_sub h1 h2
  rwa [hid] at hsub

private lemma eighth_pow_add_exp_eq {n : ℕ} (hn : Odd n) :
    ∃ k : ℕ, (3 ^ (3 * n + 1) - 1) / 8 =
      ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) + (3 ^ n - 1) * k := by
  rcases hn with ⟨m, rfl⟩
  set N := 2 * m + 1
  set d := (3 ^ (N + 1) - 1) / 8
  set q := (3 ^ N - 1) / 2
  set d' := d + q
  set D := (3 ^ (3 * N + 1) - 1) / 8
  have hodd_3N : Odd (3 * N) := Odd.mul (by decide) ⟨m, rfl⟩
  have hmod8_N : 3 ^ (N + 1) % 8 = 1 := by
    rw [show N + 1 = 2 * (m + 1) by omega, pow_mul, Nat.pow_mod]
    norm_num
  have hmod8_3N : 3 ^ (3 * N + 1) % 8 = 1 := by
    rw [show 3 * N + 1 = 2 * (3 * m + 2) by omega, pow_mul, Nat.pow_mod]
    norm_num
  have heven_N : 2 ∣ 3 ^ N - 1 := by
    have hmod : 3 ^ N % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h3N_ge : 1 ≤ 3 ^ N := Nat.one_le_pow N 3 (by decide)
  have h3N1_ge : 1 ≤ 3 ^ (N + 1) := Nat.one_le_pow (N + 1) 3 (by decide)
  have h33N1_ge : 1 ≤ 3 ^ (3 * N + 1) := Nat.one_le_pow (3 * N + 1) 3 (by decide)
  have h8d : 8 * d = 3 ^ (N + 1) - 1 := by omega
  have h8D : 8 * D = 3 ^ (3 * N + 1) - 1 := by omega
  have h2q : 2 * q = 3 ^ N - 1 := Nat.mul_div_cancel' heven_N
  have hmod8_prod : (3 ^ (N + 1) * (3 ^ N + 1)) % 8 = 4 := by
    have hmod8_3 : 3 ^ N % 8 = 3 := by
      rw [show N = 2 * m + 1 by rfl, pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [Nat.mul_mod, hmod8_N, Nat.add_mod, hmod8_3]
  have hprod_ge : 4 ≤ 3 ^ (N + 1) * (3 ^ N + 1) := by
    have h1 : 1 ≤ 3 ^ (N + 1) := h3N1_ge
    have h2 : 4 ≤ 3 ^ N + 1 := by
      have h3 : 3 ≤ 3 ^ N := Nat.le_self_pow (by omega) 3
      omega
    nlinarith
  set k := (3 ^ (N + 1) * (3 ^ N + 1) - 4) / 8
  have h8k : 8 * k = 3 ^ (N + 1) * (3 ^ N + 1) - 4 := by omega
  refine ⟨k, ?_⟩
  have hpow_split : 3 ^ (3 * N + 1) = 3 ^ (N + 1) * (3 ^ N * 3 ^ N) := by
    rw [← pow_add, ← pow_add, show N + 1 + (N + N) = 3 * N + 1 by omega]
  zify [h3N_ge, h3N1_ge, h33N1_ge, hprod_ge]
  have h8d_z : (8 : ℤ) * d = (3 : ℤ) ^ (N + 1) - 1 := by exact_mod_cast h8d
  have h8D_z : (8 : ℤ) * D = (3 : ℤ) ^ (3 * N + 1) - 1 := by exact_mod_cast h8D
  have h2q_z : (2 : ℤ) * q = (3 : ℤ) ^ N - 1 := by exact_mod_cast h2q
  have h8k_z : (8 : ℤ) * k = (3 : ℤ) ^ (N + 1) * ((3 : ℤ) ^ N + 1) - 4 := by exact_mod_cast h8k
  have hpow_z : (3 : ℤ) ^ (3 * N + 1) = (3 : ℤ) ^ (N + 1) * ((3 : ℤ) ^ N * (3 : ℤ) ^ N) := by
    exact_mod_cast hpow_split
  have hd'_z : (d' : ℤ) = d + q := by exact_mod_cast (rfl : d' = d + q)
  nlinarith

end EighthPowerHelpers

section MainTheorems

/-- For $n \equiv 1 \pmod 4$ and $d = \frac{3^{n+1} - 1}{8}$, the power function
$x \mapsto x^d$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `2`. -/
theorem neg_one_cDiffUniformity_eighth_pow_le_two {n : ℕ} (hn : n % 4 = 1) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ (n + 1) - 1) / 8)) (-1) ≤ 2 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hodd_d : Odd ((3 ^ (n + 1) - 1) / 8) := eighth_pow_odd_of_mod_one hn
  set d := (3 ^ (n + 1) - 1) / 8
  have hgcd_le : Nat.gcd d (3 ^ n - 1) ≤ 2 :=
    Nat.le_of_dvd (by decide) (eighth_pow_gcd_dvd_two hodd_n)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  by_cases hb : b = 1 ∨ b = -1
  · have hle := card_negOneDiff_le_of_odd_pm_one hodd_d b
    have h0 : Nat.card {x : GaloisField 3 n //
        x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} = 0 := by
      refine card_subtype_eq_zero fun x ⟨hx0, hxm1, hx⟩ ↦ ?_
      rcases hb with rfl | rfl
      · exact eighth_pow_no_sharp_of_unit hodd_n (Or.inl rfl) (one_pow d) hx0 hxm1 hx
      · exact eighth_pow_no_sharp_of_unit hodd_n (Or.inr rfl) hodd_d.neg_one_pow hx0 hxm1 hx
    omega
  · push Not at hb
    have hle := card_negOneDiff_le_of_odd_ne hodd_d hb.1 hb.2
    have hsplit := card_subtype_split (GaloisField 3 n)
      (fun x ↦ x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b)
      (fun x ↦ chi n (x + 1) = chi n x)
    exact hle.trans (hsplit.trans
      (Nat.add_le_add (eighth_pow_same_chi_le_one hn b) (eighth_pow_diff_chi_le_one hn b)))

/-- For $n \equiv 3 \pmod 4$ and $d = \frac{3^{n+1} - 1}{8}$, the power function
$x \mapsto x^d$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `4`. -/
theorem neg_one_cDiffUniformity_eighth_pow_le_four {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ (n + 1) - 1) / 8)) (-1) ≤ 4 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hd_pos : 0 < (3 ^ (n + 1) - 1) / 8 := eighth_pow_pos hodd_n
  have heven_d : Even ((3 ^ (n + 1) - 1) / 8) := eighth_pow_even_of_mod_three hn
  set d := (3 ^ (n + 1) - 1) / 8
  have hgcd_le : Nat.gcd d (3 ^ n - 1) ≤ 4 :=
    (Nat.le_of_dvd (by decide) (eighth_pow_gcd_dvd_two hodd_n)).trans (by decide)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  by_cases hb1 : b = 1
  · subst hb1
    have hle := card_negOneDiff_le_of_even_one n d
    have h0 : Nat.card {x : GaloisField 3 n //
        x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = 1} = 0 :=
      card_subtype_eq_zero fun x ⟨hx0, hxm1, hx⟩ ↦
        eighth_pow_no_sharp_of_unit hodd_n (Or.inl rfl) (one_pow d) hx0 hxm1 hx
    omega
  · have hle := card_negOneDiff_le_of_even_ne_one hd_pos heven_d hb1
    have hsplit := card_subtype_split (GaloisField 3 n)
      (fun x ↦ x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b)
      (fun x ↦ chi n (x + 1) = chi n x)
    exact hle.trans (hsplit.trans
      (Nat.add_le_add
        (eighth_pow_same_chi_le_two hodd_n b) (eighth_pow_diff_chi_le_two hodd_n b)))

private lemma eighth_pow_add_fiber_le {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x + 1) ^ ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) +
        x ^ ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) = b} ≤
    FiniteField.cDiffUniformity (GaloisField 3 (3 * n))
      (fun y ↦ y ^ ((3 ^ (3 * n + 1) - 1) / 8)) (-1) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have h3n0 : 3 * n ≠ 0 := by omega
  have hdvd_fin : Module.finrank (ZMod 3) (GaloisField 3 n) ∣
      Module.finrank (ZMod 3) (GaloisField 3 (3 * n)) := by
    rw [GaloisField.finrank 3 hn0, GaloisField.finrank 3 h3n0]
    exact ⟨3, by ring⟩
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  set d := (3 ^ (n + 1) - 1) / 8
  set q := (3 ^ n - 1) / 2
  set d' := d + q
  set D := (3 ^ (3 * n + 1) - 1) / 8
  have hodd_3n : Odd (3 * n) := Odd.mul (by decide) hn
  have hd_pos : 0 < d := eighth_pow_pos hn
  have hD_pos : 0 < D := eighth_pow_pos hodd_3n
  have hd'_pos : 0 < d' := Nat.add_pos_left hd_pos q
  obtain ⟨k, hD_eq⟩ : ∃ k : ℕ, D = d' + (3 ^ n - 1) * k := eighth_pow_add_exp_eq hn
  have hpow_eq : ∀ x : GaloisField 3 n, x ^ D = x ^ d' := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [zero_pow hD_pos.ne', zero_pow hd'_pos.ne']
    · rw [hD_eq, pow_add, pow_mul, pow_three_pow_sub_one_eq_one hn0 hx0, one_pow, mul_one]
  let f : {x : GaloisField 3 n // (x + 1) ^ d' + x ^ d' = b} →
      {y : GaloisField 3 (3 * n) // (y + 1) ^ D - (-1) * y ^ D = φ b} :=
    fun x ↦ ⟨φ x.1, by
      have hx' : (x.1 + 1) ^ D + x.1 ^ D = b := by
        rw [hpow_eq (x.1 + 1), hpow_eq x.1]
        exact x.2
      have hmap : (φ x.1 + 1) ^ D + φ x.1 ^ D = φ b := by
        simpa only [map_add, map_pow, map_one] using congrArg φ hx'
      rw [sub_eq_add_neg, neg_mul, one_mul, neg_neg]
      exact hmap⟩
  have hinj : Function.Injective f := fun x₁ x₂ h ↦
    Subtype.ext (φ.injective (Subtype.mk.inj h))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [← FiniteField.cDiffCount_def (GaloisField 3 (3 * n)) (fun y ↦ y ^ D) (-1) 1 (φ b)] at hle
  exact hle.trans (FiniteField.cDiffCount_le_cDiffUniformity fun _ ↦ one_ne_zero)

/-- For $n \equiv 3 \pmod 4$ and $d' = \frac{3^{n+1} - 1}{8} + \frac{3^n - 1}{2}$,
the power function $x \mapsto x^{d'}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential
uniformity at most `2`. -/
theorem neg_one_cDiffUniformity_eighth_pow_add_le_two {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2)) (-1) ≤ 2 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hgcd_le : Nat.gcd ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) (3 ^ n - 1) ≤ 2 :=
    Nat.le_of_dvd (by decide) (eighth_pow_add_gcd_dvd_two hodd_n)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  have h3n : (3 * n) % 4 = 1 := by omega
  exact (eighth_pow_add_fiber_le hodd_n b).trans (neg_one_cDiffUniformity_eighth_pow_le_two h3n)

/-- For $n \equiv 1 \pmod 4$ and $d' = \frac{3^{n+1} - 1}{8} + \frac{3^n - 1}{2}$,
the power function $x \mapsto x^{d'}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential
uniformity at most `4`. -/
theorem neg_one_cDiffUniformity_eighth_pow_add_le_four {n : ℕ} (hn : n % 4 = 1) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2)) (-1) ≤ 4 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hgcd_le : Nat.gcd ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2) (3 ^ n - 1) ≤ 4 :=
    (Nat.le_of_dvd (by decide) (eighth_pow_add_gcd_dvd_two hodd_n)).trans (by decide)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  have h3n : (3 * n) % 4 = 3 := by omega
  exact (eighth_pow_add_fiber_le hodd_n b).trans (neg_one_cDiffUniformity_eighth_pow_le_four h3n)

/-- For any odd positive integer `n` and
$d' = \frac{3^{n+1} - 1}{8} + \frac{3^n - 1}{2}$, the power function $x \mapsto x^{d'}$ over
$\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `2` when $n \equiv 3 \pmod 4$ and
at most `4` when $n \equiv 1 \pmod 4$. -/
theorem neg_one_cDiffUniformity_eighth_pow_add {n : ℕ} (hn : Odd n) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ (n + 1) - 1) / 8 + (3 ^ n - 1) / 2)) (-1) ≤
        if n % 4 = 3 then 2 else 4 := by
  have hmod2 : n % 2 = 1 := Nat.odd_iff.mp hn
  split_ifs with h3
  · exact neg_one_cDiffUniformity_eighth_pow_add_le_two h3
  · exact neg_one_cDiffUniformity_eighth_pow_add_le_four (by omega)

/-- Concrete instantiation of the $n \equiv 1 \pmod 4$ bound on `GaloisField 3 5`
(order `243`). -/
theorem neg_one_cDiffUniformity_eighth_pow_five_le_two :
    FiniteField.cDiffUniformity (GaloisField 3 5)
      (fun x ↦ x ^ ((3 ^ (5 + 1) - 1) / 8)) (-1) ≤ 2 :=
  neg_one_cDiffUniformity_eighth_pow_le_two (by decide)

/-- Concrete instantiation of the $n \equiv 3 \pmod 4$ bound on `GaloisField 3 7`
(order `2187`). -/
theorem neg_one_cDiffUniformity_eighth_pow_seven_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 7)
      (fun x ↦ x ^ ((3 ^ (7 + 1) - 1) / 8)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_eighth_pow_le_four (by decide)

/-- Concrete instantiation of the twisted-power $n \equiv 3 \pmod 4$ bound on `GaloisField 3 3`
(order `27`). -/
theorem neg_one_cDiffUniformity_eighth_pow_add_three_le_two :
    FiniteField.cDiffUniformity (GaloisField 3 3)
      (fun x ↦ x ^ ((3 ^ (3 + 1) - 1) / 8 + (3 ^ 3 - 1) / 2)) (-1) ≤ 2 :=
  neg_one_cDiffUniformity_eighth_pow_add_le_two (by decide)

/-- Concrete instantiation of the twisted-power $n \equiv 1 \pmod 4$ bound on `GaloisField 3 5`
(order `243`). -/
theorem neg_one_cDiffUniformity_eighth_pow_add_five_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 5)
      (fun x ↦ x ^ ((3 ^ (5 + 1) - 1) / 8 + (3 ^ 5 - 1) / 2)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_eighth_pow_add_le_four (by decide)

end MainTheorems

end Papers.arxiv_2101_10543
