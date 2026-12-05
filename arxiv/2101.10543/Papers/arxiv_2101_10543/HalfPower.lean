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
# $-1$-Differential Uniformity of $x^{(3^{(n+1)/2} - 1)/2}$ and Related Powers

This module formalizes Section 2 of Haode Yan,
*"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`):

1. **Main bound for $n \equiv 1 \pmod 4$ (`neg_one_cDiffUniformity_half_pow_le_two`)**:
   for $n \equiv 1 \pmod 4$ and $d = \frac{1}{2}(3^{(n+1)/2} - 1)$, $x \mapsto x^d$ over
   $\mathrm{GF}(3^n)$ satisfies ${}_{-1}\Delta_{x^d} \le 2$.
2. **Main bound for $n \equiv 3 \pmod 4$ (`neg_one_cDiffUniformity_half_pow_le_four`)**:
   for $n \equiv 3 \pmod 4$ and $d = \frac{1}{2}(3^{(n+1)/2} - 1)$, $x \mapsto x^d$ over
   $\mathrm{GF}(3^n)$ satisfies ${}_{-1}\Delta_{x^d} \le 4$.
3. **Twisted power corollary (`neg_one_cDiffUniformity_half_pow_add`,
   `neg_one_cDiffUniformity_half_pow_add_le_two`,
   `neg_one_cDiffUniformity_half_pow_add_le_four`)**:
   for odd $n$ and $d' = \frac{3^{(n+1)/2} - 1}{2} + \frac{3^n - 1}{2}$, embedding
   $\mathrm{GF}(3^n)$ into $\mathrm{GF}(3^{3n})$ yields ${}_{-1}\Delta_{x^{d'}} \le 2$ when
   $n \equiv 3 \pmod 4$ and ${}_{-1}\Delta_{x^{d'}} \le 4$ when $n \equiv 1 \pmod 4$.
4. **Concrete non-prime instantiations (`neg_one_cDiffUniformity_half_pow_five_le_two`,
   `neg_one_cDiffUniformity_half_pow_seven_le_four`,
   `neg_one_cDiffUniformity_half_pow_add_three_le_two`,
   `neg_one_cDiffUniformity_half_pow_add_five_le_four`)**:
   explicit instantiations on $\mathrm{GF}(3^3)$ (order $27$), $\mathrm{GF}(3^5)$
   (order $243$), and $\mathrm{GF}(3^7)$ (order $2187$).

## Source correspondence

* `main.tex` (`arXiv:2101.10543v1`, Section 2):
  * Theorem 1: `neg_one_cDiffUniformity_half_pow_le_two`,
    `neg_one_cDiffUniformity_half_pow_five_le_two`.
  * Theorem 2: `neg_one_cDiffUniformity_half_pow_le_four`,
    `neg_one_cDiffUniformity_half_pow_seven_le_four`.
  * Corollary 1: `neg_one_cDiffUniformity_half_pow_add`,
    `neg_one_cDiffUniformity_half_pow_add_le_two`,
    `neg_one_cDiffUniformity_half_pow_add_le_four`,
    `neg_one_cDiffUniformity_half_pow_add_three_le_two`,
    `neg_one_cDiffUniformity_half_pow_add_five_le_four`.
-/

public section

namespace Papers.arxiv_2101_10543

open PaperLib

section HalfPowerHelpers

private lemma half_pow_params {n : ℕ} (hn : Odd n) :
    let m := (n + 1) / 2
    let d := (3 ^ m - 1) / 2
    2 * m = n + 1 ∧ 0 < m ∧ 0 < d ∧ 2 * d = 3 ^ m - 1 ∧
      d * (3 ^ m + 1) = 3 * ((3 ^ n - 1) / 2) + 1 ∧
      Nat.gcd d (3 ^ n - 1) ∣ 2 ∧
      Nat.gcd (3 ^ m + 1) (3 ^ n - 1) ∣ 2 := by
  rcases hn with ⟨k, rfl⟩
  set n := 2 * k + 1
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  have hm_pos : 0 < m := by omega
  have h2m : 2 * m = n + 1 := by omega
  have h3m_ge : 3 ≤ 3 ^ m := Nat.le_self_pow hm_pos.ne' 3
  have heven3m : 2 ∣ 3 ^ m - 1 := by
    have hmod : 3 ^ m % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have hd_pos : 0 < d := by omega
  have h2d : 2 * d = 3 ^ m - 1 := Nat.mul_div_cancel' heven3m
  have heven3n : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h3n_ge : 3 ≤ 3 ^ n := Nat.le_self_pow (by omega) 3
  have h3m_1 : 1 ≤ 3 ^ m := by omega
  have h3n_1 : 1 ≤ 3 ^ n := by omega
  set q := (3 ^ n - 1) / 2
  have h2q : 2 * q = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
  have hpow_mm : 3 ^ m * 3 ^ m = 3 * 3 ^ n := by
    rw [← pow_add, show m + m = n + 1 by omega, pow_succ']
  have hprod : d * (3 ^ m + 1) = 3 * ((3 ^ n - 1) / 2) + 1 := by
    change d * (3 ^ m + 1) = 3 * q + 1
    zify [h3m_1, h3n_1]
    have h2d_z : (2 : ℤ) * d = (3 : ℤ) ^ m - 1 := by exact_mod_cast h2d
    have h2q_z : (2 : ℤ) * q = (3 : ℤ) ^ n - 1 := by exact_mod_cast h2q
    have hpow_z : (3 : ℤ) ^ m * (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ n := by exact_mod_cast hpow_mm
    nlinarith
  have hgcd_d : Nat.gcd d (3 ^ n - 1) ∣ 2 := by
    have hmul1 : Nat.gcd d (3 ^ n - 1) ∣ d * (2 * (3 ^ m + 1)) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hmul2 : Nat.gcd d (3 ^ n - 1) ∣ 3 * (3 ^ n - 1) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hsub := Nat.dvd_sub hmul1 hmul2
    have heq2_add : d * (2 * (3 ^ m + 1)) = 3 * (3 ^ n - 1) + 2 := by
      have hprod' : d * (3 ^ m + 1) = 3 * q + 1 := hprod
      zify [h3m_1, h3n_1]
      have h2q_z : (2 : ℤ) * q = (3 : ℤ) ^ n - 1 := by exact_mod_cast h2q
      have hprod_z : (d : ℤ) * ((3 : ℤ) ^ m + 1) = 3 * q + 1 := by exact_mod_cast hprod'
      nlinarith
    have heq2 : d * (2 * (3 ^ m + 1)) - 3 * (3 ^ n - 1) = 2 := by omega
    rwa [heq2] at hsub
  have hgcd_m1 : Nat.gcd (3 ^ m + 1) (3 ^ n - 1) ∣ 2 := by
    have hmul1 : Nat.gcd (3 ^ m + 1) (3 ^ n - 1) ∣ (3 ^ m + 1) * (3 ^ m - 1) :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
    have hmul2 : Nat.gcd (3 ^ m + 1) (3 ^ n - 1) ∣ 3 * (3 ^ n - 1) :=
      dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    have hsub := Nat.dvd_sub hmul1 hmul2
    have hid : (3 ^ m + 1) * (3 ^ m - 1) = 3 * (3 ^ n - 1) + 2 := by
      zify [h3m_1, h3n_1]
      have hpow_z : (3 : ℤ) ^ m * (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ n := by exact_mod_cast hpow_mm
      nlinarith
    have heq2 : (3 ^ m + 1) * (3 ^ m - 1) - 3 * (3 ^ n - 1) = 2 := by omega
    rwa [heq2] at hsub
  exact ⟨h2m, hm_pos, hd_pos, h2d, hprod, hgcd_d, hgcd_m1⟩

private lemma half_pow_odd_of_mod_one {n : ℕ} (hn : n % 4 = 1) :
    Odd ((3 ^ ((n + 1) / 2) - 1) / 2) := by
  have hodd_m : Odd ((n + 1) / 2) := by
    rw [Nat.odd_iff]
    omega
  exact odd_three_pow_sub_one_div_two hodd_m

private lemma half_pow_even_of_mod_three {n : ℕ} (hn : n % 4 = 3) :
    Even ((3 ^ ((n + 1) / 2) - 1) / 2) := by
  have heven_m : Even ((n + 1) / 2) := by
    rw [Nat.even_iff]
    omega
  rcases heven_m with ⟨r, hr⟩
  set m := (n + 1) / 2
  have hm_eq : m = 2 * r := by omega
  have hmod : 3 ^ m % 4 = 1 := by
    rw [hm_eq, pow_mul, Nat.pow_mod]
    norm_num
  set q := 3 ^ m
  have hq : 1 ≤ q := Nat.one_le_pow m 3 (by decide)
  rw [Nat.even_iff]
  omega

private lemma half_pow_lin_eq {n : ℕ} (hn : Odd n) (b x : GaloisField 3 n)
    (hx : (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
      x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b) :
    b * (x ^ ((3 ^ ((n + 1) / 2) - 1) / 2)) ^ (3 ^ ((n + 1) / 2)) +
      b ^ (3 ^ ((n + 1) / 2)) * x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) =
      -(x + 1) ^ ((3 ^ n - 1) / 2) * (x + 1) + x ^ ((3 ^ n - 1) / 2) * x +
        b ^ (3 ^ ((n + 1) / 2) + 1) := by
  obtain ⟨_, _, _, _, hprod, _, _⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set chi : GaloisField 3 n → GaloisField 3 n := fun z ↦ z ^ ((3 ^ n - 1) / 2)
  set u := x ^ d
  have hu : u ^ (3 ^ m + 1) = chi x * x := by
    rw [← pow_mul]
    exact pow_three_mul_quadPow_add_one hn.pos.ne' hprod x
  have hu1 : (b - u) ^ (3 ^ m + 1) = chi (x + 1) * (x + 1) := by
    have hbu : b - u = (x + 1) ^ d := (eq_sub_of_add_eq hx).symm
    rw [hbu, ← pow_mul]
    exact pow_three_mul_quadPow_add_one hn.pos.ne' hprod (x + 1)
  have hexp : (b - u) ^ (3 ^ m + 1) =
      b ^ (3 ^ m + 1) - (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) + u ^ (3 ^ m + 1) := by
    rw [pow_succ, sub_pow_char_pow (p := 3) b u m]
    ring
  rw [hu1, hu] at hexp
  calc
    b * u ^ (3 ^ m) + b ^ (3 ^ m) * u =
        b ^ (3 ^ m + 1) + chi x * x -
          (b ^ (3 ^ m + 1) - (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) + chi x * x) := by ring
    _ = b ^ (3 ^ m + 1) + chi x * x - chi (x + 1) * (x + 1) := by rw [← hexp]
    _ = -chi (x + 1) * (x + 1) + chi x * x + b ^ (3 ^ m + 1) := by ring

private lemma half_pow_case3_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
      x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b)
    (h1 : (x + 1) ^ ((3 ^ n - 1) / 2) = 1) (h2 : x ^ ((3 ^ n - 1) / 2) = -1) :
    (x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) + b) ^ (3 ^ ((n + 1) / 2) + 1) =
      -b ^ (3 ^ ((n + 1) / 2) + 1) - 1 := by
  obtain ⟨_, _, _, _, hprod, _, _⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set u := x ^ d
  have hlin : b * u ^ (3 ^ m) + b ^ (3 ^ m) * u =
      -(x + 1) ^ ((3 ^ n - 1) / 2) * (x + 1) + x ^ ((3 ^ n - 1) / 2) * x + b ^ (3 ^ m + 1) :=
    half_pow_lin_eq hn b x hx
  have hu : u ^ (3 ^ m + 1) = -x := by
    rw [← pow_mul, pow_three_mul_quadPow_add_one hn.pos.ne' hprod x, h2, neg_one_mul]
  have hadd : (u + b) ^ (3 ^ m + 1) =
      u ^ (3 ^ m + 1) + (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) + b ^ (3 ^ m + 1) := by
    rw [pow_succ, add_pow_char_pow (p := 3) u b m]
    ring
  rw [hadd, hu, hlin, h1, h2]
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
  calc
    -x + (-1 * (x + 1) + -1 * x + b ^ (3 ^ m + 1)) + b ^ (3 ^ m + 1) =
        -(3 : GaloisField 3 n) * x + (2 : GaloisField 3 n) * b ^ (3 ^ m + 1) - 1 := by ring
    _ = -0 * x + (-1) * b ^ (3 ^ m + 1) - 1 := by rw [h3, h2neg]
    _ = -b ^ (3 ^ m + 1) - 1 := by ring

private lemma half_pow_case4_eq {n : ℕ} (hn : Odd n) {b x : GaloisField 3 n}
    (hx : (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
      x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b)
    (h1 : (x + 1) ^ ((3 ^ n - 1) / 2) = -1) (h2 : x ^ ((3 ^ n - 1) / 2) = 1) :
    (x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) + b) ^ (3 ^ ((n + 1) / 2) + 1) =
      -b ^ (3 ^ ((n + 1) / 2) + 1) + 1 := by
  obtain ⟨_, _, _, _, hprod, _, _⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set u := x ^ d
  have hlin : b * u ^ (3 ^ m) + b ^ (3 ^ m) * u =
      -(x + 1) ^ ((3 ^ n - 1) / 2) * (x + 1) + x ^ ((3 ^ n - 1) / 2) * x + b ^ (3 ^ m + 1) :=
    half_pow_lin_eq hn b x hx
  have hu : u ^ (3 ^ m + 1) = x := by
    rw [← pow_mul, pow_three_mul_quadPow_add_one hn.pos.ne' hprod x, h2, one_mul]
  have hadd : (u + b) ^ (3 ^ m + 1) =
      u ^ (3 ^ m + 1) + (b * u ^ (3 ^ m) + b ^ (3 ^ m) * u) + b ^ (3 ^ m + 1) := by
    rw [pow_succ, add_pow_char_pow (p := 3) u b m]
    ring
  rw [hadd, hu, hlin, h1, h2]
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
  calc
    x + (-(-1 : GaloisField 3 n) * (x + 1) + 1 * x + b ^ (3 ^ m + 1)) + b ^ (3 ^ m + 1) =
        (3 : GaloisField 3 n) * x + (2 : GaloisField 3 n) * b ^ (3 ^ m + 1) + 1 := by ring
    _ = 0 * x + (-1) * b ^ (3 ^ m + 1) + 1 := by rw [h3, h2neg]
    _ = -b ^ (3 ^ m + 1) + 1 := by ring

private lemma pow_three_pow_eq_self {n : ℕ} (hn : n ≠ 0) (z : GaloisField 3 n) :
    z ^ (3 ^ n) = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact zero_pow (pow_ne_zero n (by decide))
  · have hge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [← Nat.sub_add_cancel hge, pow_add, pow_one, pow_three_pow_sub_one_eq_one hn hz, one_mul]

private lemma half_pow_case3_four_excl {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    ¬ (∃ x₃ x₄ : GaloisField 3 n,
        (x₃ ≠ 0 ∧ x₃ ≠ -1 ∧
          (x₃ + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
            x₃ ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b ∧
          (x₃ + 1) ^ ((3 ^ n - 1) / 2) = 1 ∧ x₃ ^ ((3 ^ n - 1) / 2) = -1) ∧
        (x₄ ≠ 0 ∧ x₄ ≠ -1 ∧
          (x₄ + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
            x₄ ^ ((3 ^ ((n + 1) / 2) - 1) / 2) = b ∧
          (x₄ + 1) ^ ((3 ^ n - 1) / 2) = -1 ∧ x₄ ^ ((3 ^ n - 1) / 2) = 1)) := by
  obtain ⟨h2m, hm_pos, _, _, _, _, _⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set chi : GaloisField 3 n → GaloisField 3 n := fun z ↦ z ^ ((3 ^ n - 1) / 2)
  rintro ⟨x₃, x₄, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩, ⟨hx4_0, hx4_m1, hdiff4, h4_1, h4_2⟩⟩
  set u₃ := x₃ ^ d
  set u₄ := x₄ ^ d
  have heq3 : (u₃ + b) ^ (3 ^ m + 1) = -b ^ (3 ^ m + 1) - 1 :=
    half_pow_case3_eq hn hdiff3 h3_1 h3_2
  have heq4 : (u₄ + b) ^ (3 ^ m + 1) = -b ^ (3 ^ m + 1) + 1 :=
    half_pow_case4_eq hn hdiff4 h4_1 h4_2
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have hsum : (u₃ + b) ^ (3 ^ m + 1) + (u₄ + b) ^ (3 ^ m + 1) = b ^ (3 ^ m + 1) := by
    rw [heq3, heq4]
    calc
      -b ^ (3 ^ m + 1) - 1 + (-b ^ (3 ^ m + 1) + 1) =
          -(2 : GaloisField 3 n) * b ^ (3 ^ m + 1) := by ring
      _ = -(-1) * b ^ (3 ^ m + 1) := by rw [h2neg]
      _ = b ^ (3 ^ m + 1) := by ring
  have hpow_step : ∀ z : GaloisField 3 n,
      (z ^ (3 ^ m + 1)) ^ (3 ^ m) = z ^ 2 * z ^ (3 ^ m + 1) := by
    intro z
    have hexp : (3 ^ m + 1) * 3 ^ m = 3 ^ n * 3 + 3 ^ m := by
      have hpow : 3 ^ m * 3 ^ m = 3 ^ (n + 1) := by
        rw [← pow_add, show m + m = n + 1 by omega]
      rw [add_mul, hpow, pow_succ]
      ring
    rw [← pow_mul, hexp, pow_add, pow_mul, pow_three_pow_eq_self hn.pos.ne' z]
    ring
  have hcube := congrArg (· ^ (3 ^ m)) hsum
  rw [add_pow_char_pow (p := 3) _ _ m] at hcube
  simp only [hpow_step] at hcube
  have hrel : -(u₃ + b) ^ (3 ^ m + 1) * u₃ * (b - u₃) =
      (u₄ + b) ^ (3 ^ m + 1) * u₄ * (b - u₄) := by
    have hsub : (u₃ + b) ^ 2 * (u₃ + b) ^ (3 ^ m + 1) +
        (u₄ + b) ^ 2 * (u₄ + b) ^ (3 ^ m + 1) -
        b ^ 2 * ((u₃ + b) ^ (3 ^ m + 1) + (u₄ + b) ^ (3 ^ m + 1)) = 0 := by
      rw [hsum, hcube, sub_self]
    have hfac : ((u₃ + b) ^ 2 - b ^ 2) * (u₃ + b) ^ (3 ^ m + 1) +
        ((u₄ + b) ^ 2 - b ^ 2) * (u₄ + b) ^ (3 ^ m + 1) = 0 := by
      linear_combination hsub
    have hsq_id : ∀ u : GaloisField 3 n, (u + b) ^ 2 - b ^ 2 = -u * (b - u) := by
      intro u
      calc
        (u + b) ^ 2 - b ^ 2 = u ^ 2 + (2 : GaloisField 3 n) * b * u := by ring
        _ = u ^ 2 + (-1) * b * u := by rw [h2neg]
        _ = -u * (b - u) := by ring
    rw [hsq_id u₃, hsq_id u₄] at hfac
    linear_combination hfac
  have hu4_ne : u₄ ≠ 0 := pow_ne_zero d hx4_0
  have hbu4 : b - u₄ = (x₄ + 1) ^ d := (eq_sub_of_add_eq hdiff4).symm
  have hbu4_ne : b - u₄ ≠ 0 := by
    rw [hbu4]
    exact pow_ne_zero d (fun h ↦ hx4_m1 (add_eq_zero_iff_eq_neg.mp h))
  have hu3b_ne : u₃ + b ≠ 0 := by
    intro h0
    have hu3b_pow : (u₃ + b) ^ (3 ^ m + 1) = 0 := by rw [h0, zero_pow (Nat.succ_ne_zero _)]
    rw [h0, zero_pow (Nat.succ_ne_zero _), neg_zero, zero_mul, zero_mul] at hrel
    rcases mul_eq_zero.mp hrel.symm with h1 | h2
    · rcases mul_eq_zero.mp h1 with hpow0 | hu40
      · rw [hu3b_pow] at heq3
        rw [hpow0] at heq4
        have h20 : (2 : GaloisField 3 n) = 0 := by linear_combination heq3 - heq4
        rw [h2neg, neg_eq_zero] at h20
        exact one_ne_zero h20
      · exact hu4_ne hu40
    · exact hbu4_ne h2
  have hbu3 : b - u₃ = (x₃ + 1) ^ d := (eq_sub_of_add_eq hdiff3).symm
  have hchi_sq : ∀ z : GaloisField 3 n, z ≠ 0 → chi (z ^ (3 ^ m + 1)) = 1 := by
    intro z hz
    have hodd3m : Odd (3 ^ m) := Odd.pow (by decide)
    have heven : 2 ∣ 3 ^ m + 1 := by
      rcases hodd3m with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩
    dsimp only [chi]
    rw [← pow_mul, show (3 ^ m + 1) * ((3 ^ n - 1) / 2) =
        ((3 ^ n - 1) / 2) * 2 * ((3 ^ m + 1) / 2) by
      rw [mul_assoc, Nat.mul_div_cancel' heven, mul_comm]]
    rw [pow_mul, pow_mul, quadPow_sq_eq_one hn.pos.ne' hz, one_pow]
  have hchi_rel := congrArg chi hrel
  have hlhs : chi (-(u₃ + b) ^ (3 ^ m + 1) * u₃ * (b - u₃)) = -((-1 : GaloisField 3 n) ^ d) := by
    have hmul : -(u₃ + b) ^ (3 ^ m + 1) * u₃ * (b - u₃) =
        (-1) * (u₃ + b) ^ (3 ^ m + 1) * (x₃ * (x₃ + 1)) ^ d := by
      rw [hbu3, mul_pow]
      ring
    rw [hmul]
    dsimp only [chi]
    rw [mul_pow, mul_pow, quadPow_neg_one hn]
    have h1 : ((u₃ + b) ^ (3 ^ m + 1)) ^ ((3 ^ n - 1) / 2) = 1 :=
      hchi_sq (u₃ + b) hu3b_ne
    have h2 : ((x₃ * (x₃ + 1)) ^ d) ^ ((3 ^ n - 1) / 2) = (-1 : GaloisField 3 n) ^ d := by
      rw [← pow_mul, mul_comm d, pow_mul, mul_pow]
      have h32' : x₃ ^ ((3 ^ n - 1) / 2) = -1 := h3_2
      have h31' : (x₃ + 1) ^ ((3 ^ n - 1) / 2) = 1 := h3_1
      rw [h32', h31', neg_one_mul]
    rw [h1, h2, mul_one, neg_one_mul]
  have hrhs : chi ((u₄ + b) ^ (3 ^ m + 1) * u₄ * (b - u₄)) = (-1 : GaloisField 3 n) ^ d := by
    have hu4b_ne : u₄ + b ≠ 0 := by
      intro h0
      rw [h0, zero_pow (Nat.succ_ne_zero _), zero_mul, zero_mul] at hrel
      rcases mul_eq_zero.mp hrel with h1 | h2
      · rcases mul_eq_zero.mp h1 with hpow0 | hu30
        · have hu3b0 : (u₃ + b) ^ (3 ^ m + 1) = 0 := by linear_combination -hpow0
          exact hu3b_ne (eq_zero_of_pow_eq_zero hu3b0)
        · exact pow_ne_zero d hx3_0 hu30
      · have hbu30 : (x₃ + 1) ^ d = 0 := by rw [← hbu3, h2]
        exact pow_ne_zero d (fun h ↦ hx3_m1 (add_eq_zero_iff_eq_neg.mp h)) hbu30
    have hmul : (u₄ + b) ^ (3 ^ m + 1) * u₄ * (b - u₄) =
        (u₄ + b) ^ (3 ^ m + 1) * (x₄ * (x₄ + 1)) ^ d := by
      rw [hbu4, mul_pow]
      ring
    rw [hmul]
    dsimp only [chi]
    rw [mul_pow]
    have h1 : ((u₄ + b) ^ (3 ^ m + 1)) ^ ((3 ^ n - 1) / 2) = 1 :=
      hchi_sq (u₄ + b) hu4b_ne
    have h2 : ((x₄ * (x₄ + 1)) ^ d) ^ ((3 ^ n - 1) / 2) = (-1 : GaloisField 3 n) ^ d := by
      rw [← pow_mul, mul_comm d, pow_mul, mul_pow]
      have h42' : x₄ ^ ((3 ^ n - 1) / 2) = 1 := h4_2
      have h41' : (x₄ + 1) ^ ((3 ^ n - 1) / 2) = -1 := h4_1
      rw [h42', h41', one_mul]
    rw [h1, h2, one_mul]
  rw [hlhs, hrhs] at hchi_rel
  rcases neg_one_pow_eq_or (GaloisField 3 n) d with h | h
  · rw [h] at hchi_rel
    exact neg_one_ne_one hchi_rel
  · rw [h, neg_neg] at hchi_rel
    exact neg_one_ne_one hchi_rel.symm

private lemma half_pow_no_sharp_at_one {n : ℕ} (hn : Odd n) :
    ∀ x : GaloisField 3 n, x ≠ 0 → x ≠ -1 →
      (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
        x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) ≠ 1 := by
  obtain ⟨h2m, hm_pos, hd_pos, _, hprod, hgcd_d, hgcd_m1⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set chi : GaloisField 3 n → GaloisField 3 n := fun z ↦ z ^ ((3 ^ n - 1) / 2)
  intro x hx0 hxm1 hx
  have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (add_eq_zero_iff_eq_neg.mp h)
  set u := x ^ d
  have hu0 : u ≠ 0 := pow_ne_zero d hx0
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have hbij := bijective_frobenius_lin_of_two_mul hm_pos h2m (one_ne_zero (α := GaloisField 3 n))
  have hu_one_contra : u = 1 → False := by
    intro hu1
    have hpow : x ^ d = (1 : GaloisField 3 n) ^ d := hu1.trans (one_pow d).symm
    rw [← GaloisField.card 3 n hn.pos.ne'] at hgcd_d
    rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hpow with rfl | rfl
    · have h0_eq : ((1 : GaloisField 3 n) + 1) ^ d + (1 : GaloisField 3 n) ^ d = 1 := hx
      rw [show (1 + 1 : GaloisField 3 n) = 2 by ring, h2neg, one_pow] at h0_eq
      have hpow_m1 : (-1 : GaloisField 3 n) ^ d = 0 := by linear_combination h0_eq
      exact neg_ne_zero.mpr one_ne_zero (eq_zero_of_pow_eq_zero hpow_m1)
    · exact hxm1 rfl
  rcases quadPow_dichotomy hn.pos.ne' hx1 with h1 | h1 <;>
      rcases quadPow_dichotomy hn.pos.ne' hx0 with h2 | h2
  · have hlin := half_pow_lin_eq hn 1 x hx
    rw [h1, h2] at hlin
    have hpow1 : (1 : GaloisField 3 n) ^ (3 ^ m + 1) = 1 := one_pow _
    have hlin0 : (1 : GaloisField 3 n) * u ^ (3 ^ m) + (1 : GaloisField 3 n) ^ (3 ^ m) * u =
        (1 : GaloisField 3 n) * (0 : GaloisField 3 n) ^ (3 ^ m) +
          (1 : GaloisField 3 n) ^ (3 ^ m) * 0 := by
      rw [zero_pow (pow_ne_zero m (by decide)), mul_zero, mul_zero, add_zero]
      calc
        (1 : GaloisField 3 n) * u ^ (3 ^ m) + (1 : GaloisField 3 n) ^ (3 ^ m) * u =
            -1 * (x + 1) + 1 * x + (1 : GaloisField 3 n) ^ (3 ^ m + 1) := hlin
        _ = 0 := by rw [hpow1]; ring
    exact hu0 (hbij.injective hlin0)
  · have heq := half_pow_case3_eq hn hx h1 h2
    rw [one_pow] at heq
    have heq' : (u + 1) ^ (3 ^ m + 1) = (1 : GaloisField 3 n) ^ (3 ^ m + 1) := by
      rw [one_pow]
      calc
        (u + 1) ^ (3 ^ m + 1) = -1 - 1 := heq
        _ = -(2 : GaloisField 3 n) := by ring
        _ = -(-1) := by rw [h2neg]
        _ = 1 := neg_neg 1
    rw [← GaloisField.card 3 n hn.pos.ne'] at hgcd_m1
    rcases pow_eq_pow_iff_of_gcd_dvd_two (by positivity) hgcd_m1 heq' with h | h
    · exact hu0 (by linear_combination h)
    · have hu1 : u = 1 := by
        calc
          u = -1 - 1 := by linear_combination h
          _ = -(2 : GaloisField 3 n) := by ring
          _ = -(-1) := by rw [h2neg]
          _ = 1 := neg_neg 1
      exact hu_one_contra hu1
  · have heq := half_pow_case4_eq hn hx h1 h2
    rw [one_pow, neg_add_cancel] at heq
    have hu_m1 : u = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero heq)
    have hodd3m : Odd (3 ^ m) := Odd.pow (by decide)
    have heven : Even (3 ^ m + 1) := by
      rcases hodd3m with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩
    have hx_eq_1 : x = 1 := by
      have hpow : u ^ (3 ^ m + 1) = x ^ ((3 ^ n - 1) / 2) * x := by
        rw [← pow_mul]
        exact pow_three_mul_quadPow_add_one hn.pos.ne' hprod x
      rw [hu_m1, heven.neg_one_pow, h2, one_mul] at hpow
      exact hpow.symm
    have h1m1 : (1 : GaloisField 3 n) = -1 := by
      calc
        (1 : GaloisField 3 n) = 1 ^ d := (one_pow d).symm
        _ = u := by dsimp only [u]; rw [hx_eq_1]
        _ = -1 := hu_m1
    exact neg_one_ne_one h1m1.symm
  · have hlin := half_pow_lin_eq hn 1 x hx
    rw [h1, h2] at hlin
    have hpow1 : (1 : GaloisField 3 n) ^ (3 ^ m + 1) = 1 := one_pow _
    have hlin1 : (1 : GaloisField 3 n) * u ^ (3 ^ m) + (1 : GaloisField 3 n) ^ (3 ^ m) * u =
        (1 : GaloisField 3 n) * (1 : GaloisField 3 n) ^ (3 ^ m) +
          (1 : GaloisField 3 n) ^ (3 ^ m) * 1 := by
      calc
        (1 : GaloisField 3 n) * u ^ (3 ^ m) + (1 : GaloisField 3 n) ^ (3 ^ m) * u =
            -(-1 : GaloisField 3 n) * (x + 1) + (-1) * x + (1 : GaloisField 3 n) ^ (3 ^ m + 1) :=
          hlin
        _ = 2 := by rw [hpow1]; ring
        _ = -1 := h2neg
        _ = 1 + 1 := by
          have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero _ 3
          linear_combination -h3
        _ = (1 : GaloisField 3 n) * (1 : GaloisField 3 n) ^ (3 ^ m) +
            (1 : GaloisField 3 n) ^ (3 ^ m) * 1 := by
          rw [one_pow, mul_one]
    exact hu_one_contra (hbij.injective hlin1)

private lemma half_pow_no_sharp_at_neg_one {n : ℕ} (hn : n % 4 = 1) :
    ∀ x : GaloisField 3 n, x ≠ 0 → x ≠ -1 →
      (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2) +
        x ^ ((3 ^ ((n + 1) / 2) - 1) / 2) ≠ -1 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨h2m, hm_pos, hd_pos, _, _, hgcd_d, hgcd_m1⟩ := half_pow_params hodd_n
  have hodd_d : Odd ((3 ^ ((n + 1) / 2) - 1) / 2) := half_pow_odd_of_mod_one hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  intro x hx0 hxm1 hx
  have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (add_eq_zero_iff_eq_neg.mp h)
  set u := x ^ d
  have hu0 : u ≠ 0 := pow_ne_zero d hx0
  have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
  have hbij := bijective_frobenius_lin_of_two_mul hm_pos h2m
    (neg_ne_zero.mpr (one_ne_zero (α := GaloisField 3 n)))
  have hodd3m : Odd (3 ^ m) := Odd.pow (by decide)
  have heven : Even (3 ^ m + 1) := by
    rcases hodd3m with ⟨r, hr⟩
    exact ⟨r + 1, by omega⟩
  have hu_m1_contra : u = -1 → False := by
    intro hum1
    have hpow : x ^ d = (-1 : GaloisField 3 n) ^ d := hum1.trans hodd_d.neg_one_pow.symm
    rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_d
    rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hpow with hx_eq | hx_eq
    · exact hxm1 hx_eq
    · dsimp only [u] at hx
      rw [hx_eq, neg_neg] at hx
      have h0_eq : ((1 : GaloisField 3 n) + 1) ^ d + (1 : GaloisField 3 n) ^ d = -1 := hx
      rw [show (1 + 1 : GaloisField 3 n) = 2 by ring,
        h2neg, hodd_d.neg_one_pow, one_pow, neg_add_cancel] at h0_eq
      exact neg_ne_zero.mpr one_ne_zero h0_eq.symm
  rcases quadPow_dichotomy hodd_n.pos.ne' hx1 with h1 | h1 <;>
      rcases quadPow_dichotomy hodd_n.pos.ne' hx0 with h2 | h2
  · have hlin := half_pow_lin_eq hodd_n (-1) x hx
    rw [h1, h2, heven.neg_one_pow] at hlin
    have hlin0 : (-1 : GaloisField 3 n) * u ^ (3 ^ m) + (-1 : GaloisField 3 n) ^ (3 ^ m) * u =
        (-1 : GaloisField 3 n) * (0 : GaloisField 3 n) ^ (3 ^ m) +
          (-1 : GaloisField 3 n) ^ (3 ^ m) * 0 := by
      rw [zero_pow (pow_ne_zero m (by decide)), mul_zero, mul_zero, add_zero]
      calc
        (-1 : GaloisField 3 n) * u ^ (3 ^ m) + (-1 : GaloisField 3 n) ^ (3 ^ m) * u =
            -(1 : GaloisField 3 n) * (x + 1) + 1 * x + 1 := hlin
        _ = 0 := by ring
    exact hu0 (hbij.injective hlin0)
  · have heq := half_pow_case3_eq hodd_n hx h1 h2
    rw [heven.neg_one_pow] at heq
    have heq' : (u - 1) ^ (3 ^ m + 1) = (1 : GaloisField 3 n) ^ (3 ^ m + 1) := by
      rw [one_pow]
      calc
        (u - 1) ^ (3 ^ m + 1) = (u + (-1)) ^ (3 ^ m + 1) := by ring
        _ = -1 - 1 := heq
        _ = -(2 : GaloisField 3 n) := by ring
        _ = -(-1) := by rw [h2neg]
        _ = 1 := neg_neg 1
    rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_m1
    rcases pow_eq_pow_iff_of_gcd_dvd_two (by positivity) hgcd_m1 heq' with h | h
    · have hum1 : u = -1 := by
        calc
          u = 2 := by linear_combination h
          _ = -1 := h2neg
      exact hu_m1_contra hum1
    · exact hu0 (by linear_combination h)
  · have heq := half_pow_case4_eq hodd_n hx h1 h2
    rw [heven.neg_one_pow, neg_add_cancel] at heq
    have hu1 : u = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (by
      simpa only [sub_eq_add_neg] using heq))
    have hpow : x ^ d = (1 : GaloisField 3 n) ^ d := hu1.trans (one_pow d).symm
    rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_d
    rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hpow with hx_eq | hx_eq
    · dsimp only [u] at hx
      rw [hx_eq] at hx
      have h0_eq : ((1 : GaloisField 3 n) + 1) ^ d + (1 : GaloisField 3 n) ^ d = -1 := hx
      rw [show (1 + 1 : GaloisField 3 n) = 2 by ring,
        h2neg, hodd_d.neg_one_pow, one_pow, neg_add_cancel] at h0_eq
      exact neg_ne_zero.mpr one_ne_zero h0_eq.symm
    · exact hxm1 hx_eq
  · have hlin := half_pow_lin_eq hodd_n (-1) x hx
    rw [h1, h2, heven.neg_one_pow] at hlin
    have hlinm1 : (-1 : GaloisField 3 n) * u ^ (3 ^ m) + (-1 : GaloisField 3 n) ^ (3 ^ m) * u =
        (-1 : GaloisField 3 n) * (-1 : GaloisField 3 n) ^ (3 ^ m) +
          (-1 : GaloisField 3 n) ^ (3 ^ m) * (-1) := by
      have hm1_pow : (-1 : GaloisField 3 n) ^ (3 ^ m) = -1 := hodd3m.neg_one_pow
      rw [hm1_pow] at hlin ⊢
      calc
        (-1 : GaloisField 3 n) * u ^ (3 ^ m) + (-1 : GaloisField 3 n) * u =
            -(-1 : GaloisField 3 n) * (x + 1) + (-1) * x + 1 := hlin
        _ = 2 := by ring
        _ = (-1) * (-1) + (-1) * (-1) := by ring
    exact hu_m1_contra (hbij.injective hlinm1)

end HalfPowerHelpers

section MainTheorems

/-- For $n \equiv 1 \pmod 4$ and $d = \frac{1}{2}(3^{(n+1)/2} - 1)$, the power function
$x \mapsto x^d$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `2`. -/
theorem neg_one_cDiffUniformity_half_pow_le_two {n : ℕ} (hn : n % 4 = 1) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 2) - 1) / 2)) (-1) ≤ 2 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨h2m, hm_pos, hd_pos, _, _, hgcd_d, hgcd_m1⟩ := half_pow_params hodd_n
  have hodd_d : Odd ((3 ^ ((n + 1) / 2) - 1) / 2) := half_pow_odd_of_mod_one hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set chi : GaloisField 3 n → GaloisField 3 n := fun z ↦ z ^ ((3 ^ n - 1) / 2)
  have hgcd_le : Nat.gcd d (3 ^ n - 1) ≤ 2 := Nat.le_of_dvd (by decide) hgcd_d
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  by_cases hb : b = 1 ∨ b = -1
  · have hle := card_negOneDiff_le_of_odd_pm_one hodd_d b
    have h0 : Nat.card {x : GaloisField 3 n //
        x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b} = 0 := by
      refine card_subtype_eq_zero fun x ⟨hx0, hxm1, hx⟩ ↦ ?_
      rcases hb with rfl | rfl
      · exact half_pow_no_sharp_at_one hodd_n x hx0 hxm1 hx
      · exact half_pow_no_sharp_at_neg_one hn x hx0 hxm1 hx
    omega
  · push Not at hb
    have hle := card_negOneDiff_le_of_odd_ne hodd_d hb.1 hb.2
    have hsplit := card_subtype_split (GaloisField 3 n)
      (fun x ↦ x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b)
      (fun x ↦ chi (x + 1) = chi x)
    have h12 : Nat.card {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x} ≤ 1 := by
      refine card_subtype_le_one fun x₁ x₂
          ⟨⟨hx1_0, _, hdiff1⟩, hchi1⟩ ⟨⟨hx2_0, hx2_m1, hdiff2⟩, hchi2⟩ ↦ ?_
      by_cases hb0 : b = 0
      · subst hb0
        exfalso
        have hlin1 : (0 : GaloisField 3 n) * (x₁ ^ d) ^ (3 ^ m) +
            (0 : GaloisField 3 n) ^ (3 ^ m) * x₁ ^ d =
            -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + (0 : GaloisField 3 n) ^ (3 ^ m + 1) :=
          half_pow_lin_eq hodd_n 0 x₁ hdiff1
        rw [zero_pow (pow_ne_zero m (by decide)), zero_pow (Nat.succ_ne_zero _)] at hlin1
        rcases quadPow_dichotomy hodd_n.pos.ne' hx1_0 with hc | hc
        · rw [hchi1] at hlin1
          dsimp only [chi] at hlin1
          rw [hc] at hlin1
          have hm10 : (-1 : GaloisField 3 n) = 0 := by linear_combination -hlin1
          exact neg_ne_zero.mpr one_ne_zero hm10
        · rw [hchi1] at hlin1
          dsimp only [chi] at hlin1
          rw [hc] at hlin1
          have h10 : (1 : GaloisField 3 n) = 0 := by linear_combination -hlin1
          exact one_ne_zero h10
      · have hbij := bijective_frobenius_lin_of_two_mul hm_pos h2m hb0
        have hlin1 : b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
            -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + b ^ (3 ^ m + 1) :=
          half_pow_lin_eq hodd_n b x₁ hdiff1
        have hlin2 : b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d =
            -chi (x₂ + 1) * (x₂ + 1) + chi x₂ * x₂ + b ^ (3 ^ m + 1) :=
          half_pow_lin_eq hodd_n b x₂ hdiff2
        rw [hchi1] at hlin1
        rw [hchi2] at hlin2
        by_cases hsame : chi x₁ = chi x₂
        · have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
            calc
              b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
                  -chi x₁ * (x₁ + 1) + chi x₁ * x₁ + b ^ (3 ^ m + 1) := hlin1
              _ = -chi x₁ + b ^ (3 ^ m + 1) := by ring
              _ = -chi x₂ + b ^ (3 ^ m + 1) := by rw [hsame]
              _ = -chi x₂ * (x₂ + 1) + chi x₂ * x₂ + b ^ (3 ^ m + 1) := by ring
              _ = b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d := hlin2.symm)
          rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_d
          exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff1.trans hdiff2.symm) hu_eq
        · exfalso
          have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
          have hsum_lin : b * (x₁ ^ d + x₂ ^ d) ^ (3 ^ m) +
              b ^ (3 ^ m) * (x₁ ^ d + x₂ ^ d) = b * b ^ (3 ^ m) + b ^ (3 ^ m) * b := by
            rw [add_pow_char_pow (p := 3) _ _ m]
            have hchi_sum : chi x₁ + chi x₂ = 0 := by
              dsimp only [chi]
              rcases quadPow_dichotomy hodd_n.pos.ne' hx1_0 with ha1 | ha1 <;>
                  rcases quadPow_dichotomy hodd_n.pos.ne' hx2_0 with ha2 | ha2
              · exact absurd (ha1.trans ha2.symm) hsame
              · rw [ha1, ha2, add_neg_cancel]
              · rw [ha1, ha2, neg_add_cancel]
              · exact absurd (ha1.trans ha2.symm) hsame
            calc
              b * ((x₁ ^ d) ^ (3 ^ m) + (x₂ ^ d) ^ (3 ^ m)) + b ^ (3 ^ m) * (x₁ ^ d + x₂ ^ d) =
                  (b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d) +
                  (b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d) := by ring
              _ = (-chi x₁ * (x₁ + 1) + chi x₁ * x₁ + b ^ (3 ^ m + 1)) +
                  (-chi x₂ * (x₂ + 1) + chi x₂ * x₂ + b ^ (3 ^ m + 1)) := by
                rw [hlin1, hlin2]
              _ = -(chi x₁ + chi x₂) + (2 : GaloisField 3 n) * b ^ (3 ^ m + 1) := by ring
              _ = -0 + (-1) * b ^ (3 ^ m + 1) := by rw [hchi_sum, h2neg]
              _ = -b ^ (3 ^ m + 1) := by ring
              _ = (-1) * b ^ (3 ^ m + 1) := by ring
              _ = (2 : GaloisField 3 n) * b ^ (3 ^ m + 1) := by rw [h2neg]
              _ = b * b ^ (3 ^ m) + b ^ (3 ^ m) * b := by rw [pow_succ']; ring
          have hu_sum : x₁ ^ d + x₂ ^ d = b := hbij.injective hsum_lin
          have hu_eq : x₁ ^ d = (x₂ + 1) ^ d := by linear_combination hu_sum - hdiff2
          rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_d
          have hx2_1 : x₂ + 1 ≠ 0 := fun h ↦ hx2_m1 (add_eq_zero_iff_eq_neg.mp h)
          rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hu_eq with hx_eq | hx_eq
          · have hchi_eq : chi x₁ = chi (x₂ + 1) := by rw [hx_eq]
            rw [hchi2] at hchi_eq
            exact hsame hchi_eq
          · rw [hx_eq, hodd_d.neg_pow] at hu_eq
            have h2u : (2 : GaloisField 3 n) * (x₂ + 1) ^ d = 0 := by linear_combination -hu_eq
            rw [h2neg, neg_one_mul, neg_eq_zero] at h2u
            exact pow_ne_zero d hx2_1 h2u
    have h34 : Nat.card {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ ¬ (chi (x + 1) = chi x)} ≤ 1 := by
      refine card_subtype_le_one fun x₁ x₂
          ⟨⟨hx1_0, hx1_m1, hdiff1⟩, hchi1⟩ ⟨⟨hx2_0, hx2_m1, hdiff2⟩, hchi2⟩ ↦ ?_
      have hx1_1 : x₁ + 1 ≠ 0 := fun h ↦ hx1_m1 (add_eq_zero_iff_eq_neg.mp h)
      have hx2_1 : x₂ + 1 ≠ 0 := fun h ↦ hx2_m1 (add_eq_zero_iff_eq_neg.mp h)
      have hpair : ∀ x : GaloisField 3 n, x ≠ 0 → x + 1 ≠ 0 → chi (x + 1) ≠ chi x →
          (chi (x + 1) = 1 ∧ chi x = -1) ∨ (chi (x + 1) = -1 ∧ chi x = 1) := by
        intro x hx0 hx1 hne
        rcases quadPow_dichotomy hodd_n.pos.ne' hx1 with ha | ha <;>
            rcases quadPow_dichotomy hodd_n.pos.ne' hx0 with hb' | hb'
        · exact absurd (ha.trans hb'.symm) hne
        · exact Or.inl ⟨ha, hb'⟩
        · exact Or.inr ⟨ha, hb'⟩
        · exact absurd (ha.trans hb'.symm) hne
      have hsame_case : (chi (x₁ + 1) = 1 ∧ chi x₁ = -1 ∧ chi (x₂ + 1) = 1 ∧ chi x₂ = -1) ∨
          (chi (x₁ + 1) = -1 ∧ chi x₁ = 1 ∧ chi (x₂ + 1) = -1 ∧ chi x₂ = 1) := by
        rcases hpair x₁ hx1_0 hx1_1 hchi1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;>
            rcases hpair x₂ hx2_0 hx2_1 hchi2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact Or.inl ⟨ha1, hb1, ha2, hb2⟩
        · exact absurd ⟨x₁, x₂, ⟨hx1_0, hx1_m1, hdiff1, ha1, hb1⟩,
            ⟨hx2_0, hx2_m1, hdiff2, ha2, hb2⟩⟩ (half_pow_case3_four_excl hodd_n b)
        · exact absurd ⟨x₂, x₁, ⟨hx2_0, hx2_m1, hdiff2, ha2, hb2⟩,
            ⟨hx1_0, hx1_m1, hdiff1, ha1, hb1⟩⟩ (half_pow_case3_four_excl hodd_n b)
        · exact Or.inr ⟨ha1, hb1, ha2, hb2⟩
      have hpow_ub : (x₁ ^ d + b) ^ (3 ^ m + 1) = (x₂ ^ d + b) ^ (3 ^ m + 1) := by
        rcases hsame_case with ⟨ha1, hb1, ha2, hb2⟩ | ⟨ha1, hb1, ha2, hb2⟩
        · exact (half_pow_case3_eq hodd_n hdiff1 ha1 hb1).trans
            (half_pow_case3_eq hodd_n hdiff2 ha2 hb2).symm
        · exact (half_pow_case4_eq hodd_n hdiff1 ha1 hb1).trans
            (half_pow_case4_eq hodd_n hdiff2 ha2 hb2).symm
      rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_m1 hgcd_d
      rcases pow_eq_pow_iff_of_gcd_dvd_two (by positivity) hgcd_m1 hpow_ub with h | h
      · have hu_eq : x₁ ^ d = x₂ ^ d := add_right_cancel h
        exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff1.trans hdiff2.symm) hu_eq
      · exfalso
        have h2neg : (2 : GaloisField 3 n) = -1 := two_eq_neg_one
        have hu_eq : x₁ ^ d = (x₂ + 1) ^ d := by
          calc
            x₁ ^ d = -(x₂ ^ d + b) - b := eq_sub_of_add_eq h
            _ = -x₂ ^ d - (2 : GaloisField 3 n) * b := by ring
            _ = -x₂ ^ d - (-1) * b := by rw [h2neg]
            _ = b - x₂ ^ d := by ring
            _ = (x₂ + 1) ^ d := by linear_combination -hdiff2
        rcases pow_eq_pow_iff_of_gcd_dvd_two hd_pos hgcd_d hu_eq with hx_eq | hx_eq
        · have hchi_eq : chi x₁ = chi (x₂ + 1) := by rw [hx_eq]
          rcases hsame_case with ⟨_, hb1, ha2, _⟩ | ⟨_, hb1, ha2, _⟩
          · rw [hb1, ha2] at hchi_eq
            exact neg_one_ne_one hchi_eq
          · rw [hb1, ha2] at hchi_eq
            exact neg_one_ne_one hchi_eq.symm
        · rw [hx_eq, hodd_d.neg_pow] at hu_eq
          have h2u : (2 : GaloisField 3 n) * (x₂ + 1) ^ d = 0 := by linear_combination -hu_eq
          rw [h2neg, neg_one_mul, neg_eq_zero] at h2u
          exact pow_ne_zero d hx2_1 h2u
    omega

/-- For $n \equiv 3 \pmod 4$ and $d = \frac{1}{2}(3^{(n+1)/2} - 1)$, the power function
$x \mapsto x^d$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity at most `4`. -/
theorem neg_one_cDiffUniformity_half_pow_le_four {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 2) - 1) / 2)) (-1) ≤ 4 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨h2m, hm_pos, hd_pos, _, _, hgcd_d, hgcd_m1⟩ := half_pow_params hodd_n
  have heven_d : Even ((3 ^ ((n + 1) / 2) - 1) / 2) := half_pow_even_of_mod_three hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set chi : GaloisField 3 n → GaloisField 3 n := fun z ↦ z ^ ((3 ^ n - 1) / 2)
  have hgcd_le : Nat.gcd d (3 ^ n - 1) ≤ 4 :=
    (Nat.le_of_dvd (by decide) hgcd_d).trans (by decide)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  by_cases hb1 : b = 1
  · subst hb1
    have hle := card_negOneDiff_le_of_even_one n d
    have h0 : Nat.card {x : GaloisField 3 n //
        x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = 1} = 0 :=
      card_subtype_eq_zero fun x ⟨hx0, hxm1, hx⟩ ↦
        half_pow_no_sharp_at_one hodd_n x hx0 hxm1 hx
    omega
  · have hle := card_negOneDiff_le_of_even_ne_one hd_pos heven_d hb1
    have hsplit := card_subtype_split (GaloisField 3 n)
      (fun x ↦ x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b)
      (fun x ↦ chi (x + 1) = chi x)
    rw [← GaloisField.card 3 n hodd_n.pos.ne'] at hgcd_d hgcd_m1
    have h12 : Nat.card {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x} ≤ 2 := by
      have hsub_split := card_subtype_split (GaloisField 3 n)
        (fun x ↦ (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x)
        (fun x ↦ chi x = 1)
      have hcase1 : Nat.card {x : GaloisField 3 n //
          ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x) ∧
          chi x = 1} ≤ 1 := by
        refine card_subtype_le_one fun x₁ x₂
            ⟨⟨⟨_, _, hdiff1⟩, hchi1⟩, hc1⟩ ⟨⟨⟨_, _, hdiff2⟩, hchi2⟩, hc2⟩ ↦ ?_
        by_cases hb0 : b = 0
        · subst hb0
          exfalso
          have hlin1 : (0 : GaloisField 3 n) * (x₁ ^ d) ^ (3 ^ m) +
              (0 : GaloisField 3 n) ^ (3 ^ m) * x₁ ^ d =
              -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + (0 : GaloisField 3 n) ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n 0 x₁ hdiff1
          rw [zero_pow (pow_ne_zero m (by decide)), zero_pow (Nat.succ_ne_zero _),
            hchi1, hc1] at hlin1
          have hm10 : (-1 : GaloisField 3 n) = 0 := by linear_combination -hlin1
          exact neg_ne_zero.mpr one_ne_zero hm10
        · have hbij := bijective_frobenius_lin_of_two_mul hm_pos h2m hb0
          have hlin1 : b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
              -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + b ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n b x₁ hdiff1
          have hlin2 : b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d =
              -chi (x₂ + 1) * (x₂ + 1) + chi x₂ * x₂ + b ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n b x₂ hdiff2
          rw [hchi1, hc1] at hlin1
          rw [hchi2, hc2] at hlin2
          have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
            calc
              b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
                  -1 * (x₁ + 1) + 1 * x₁ + b ^ (3 ^ m + 1) := hlin1
              _ = -1 * (x₂ + 1) + 1 * x₂ + b ^ (3 ^ m + 1) := by ring
              _ = b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d := hlin2.symm)
          exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff1.trans hdiff2.symm) hu_eq
      have hcase2 : Nat.card {x : GaloisField 3 n //
          ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x) ∧
          chi x ≠ 1} ≤ 1 := by
        refine card_subtype_le_one fun x₁ x₂
            ⟨⟨⟨hx1_0, _, hdiff1⟩, hchi1⟩, hc1⟩ ⟨⟨⟨hx2_0, _, hdiff2⟩, hchi2⟩, hc2⟩ ↦ ?_
        have hcm1 : chi x₁ = -1 := (quadPow_dichotomy hodd_n.pos.ne' hx1_0).resolve_left hc1
        have hcm2 : chi x₂ = -1 := (quadPow_dichotomy hodd_n.pos.ne' hx2_0).resolve_left hc2
        by_cases hb0 : b = 0
        · subst hb0
          exfalso
          have hlin1 : (0 : GaloisField 3 n) * (x₁ ^ d) ^ (3 ^ m) +
              (0 : GaloisField 3 n) ^ (3 ^ m) * x₁ ^ d =
              -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + (0 : GaloisField 3 n) ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n 0 x₁ hdiff1
          rw [zero_pow (pow_ne_zero m (by decide)), zero_pow (Nat.succ_ne_zero _),
            hchi1, hcm1] at hlin1
          have h10 : (1 : GaloisField 3 n) = 0 := by linear_combination -hlin1
          exact one_ne_zero h10
        · have hbij := bijective_frobenius_lin_of_two_mul hm_pos h2m hb0
          have hlin1 : b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
              -chi (x₁ + 1) * (x₁ + 1) + chi x₁ * x₁ + b ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n b x₁ hdiff1
          have hlin2 : b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d =
              -chi (x₂ + 1) * (x₂ + 1) + chi x₂ * x₂ + b ^ (3 ^ m + 1) :=
            half_pow_lin_eq hodd_n b x₂ hdiff2
          rw [hchi1, hcm1] at hlin1
          rw [hchi2, hcm2] at hlin2
          have hu_eq : x₁ ^ d = x₂ ^ d := hbij.injective (by
            calc
              b * (x₁ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₁ ^ d =
                  -(-1) * (x₁ + 1) + (-1) * x₁ + b ^ (3 ^ m + 1) := hlin1
              _ = -(-1) * (x₂ + 1) + (-1) * x₂ + b ^ (3 ^ m + 1) := by ring
              _ = b * (x₂ ^ d) ^ (3 ^ m) + b ^ (3 ^ m) * x₂ ^ d := hlin2.symm)
          exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff1.trans hdiff2.symm) hu_eq
      have hcase2' : Nat.card {x : GaloisField 3 n //
          ((x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ chi (x + 1) = chi x) ∧
          ¬ (chi x = 1)} ≤ 1 := hcase2
      omega
    have h34 : Nat.card {x : GaloisField 3 n //
        (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ ¬ (chi (x + 1) = chi x)} ≤ 2 := by
      have hpair : ∀ x : GaloisField 3 n, x ≠ 0 → x ≠ -1 → chi (x + 1) ≠ chi x →
          (chi (x + 1) = 1 ∧ chi x = -1) ∨ (chi (x + 1) = -1 ∧ chi x = 1) := by
        intro x hx0 hxm1 hne
        have hx1 : x + 1 ≠ 0 := fun h ↦ hxm1 (add_eq_zero_iff_eq_neg.mp h)
        rcases quadPow_dichotomy hodd_n.pos.ne' hx1 with ha | ha <;>
            rcases quadPow_dichotomy hodd_n.pos.ne' hx0 with hb' | hb'
        · exact absurd (ha.trans hb'.symm) hne
        · exact Or.inl ⟨ha, hb'⟩
        · exact Or.inr ⟨ha, hb'⟩
        · exact absurd (ha.trans hb'.symm) hne
      have hshift_card : ∀ c : GaloisField 3 n,
          Nat.card {u : GaloisField 3 n // (u + b) ^ (3 ^ m + 1) = c} ≤ 2 := by
        intro c
        let e : {u : GaloisField 3 n // (u + b) ^ (3 ^ m + 1) = c} ≃
            {w : GaloisField 3 n // w ^ (3 ^ m + 1) = c} :=
          { toFun := fun u ↦ ⟨u.1 + b, u.2⟩
            invFun := fun w ↦ ⟨w.1 - b, by simpa [sub_add_cancel] using w.2⟩
            left_inv := fun u ↦ Subtype.ext (add_sub_cancel_right u.1 b)
            right_inv := fun w ↦ Subtype.ext (sub_add_cancel w.1 b) }
        rw [Nat.card_congr e]
        exact card_pow_eq_le_two_of_gcd_dvd_two (by positivity) hgcd_m1 c
      by_cases hex3 : ∃ x₃ : GaloisField 3 n,
          (x₃ ≠ 0 ∧ x₃ ≠ -1 ∧ (x₃ + 1) ^ d + x₃ ^ d = b) ∧
          chi (x₃ + 1) = 1 ∧ chi x₃ = -1
      · rcases hex3 with ⟨x₃, ⟨hx3_0, hx3_m1, hdiff3⟩, h3_1, h3_2⟩
        have hcard_u := card_fiber_le_of_pow_pred hd_pos hgcd_d b
          (fun x ↦ (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ ¬ (chi (x + 1) = chi x))
          (fun u ↦ (u + b) ^ (3 ^ m + 1) = -b ^ (3 ^ m + 1) - 1)
          (fun _ ⟨⟨_, _, hdiff⟩, _⟩ ↦ hdiff)
          (fun x ⟨⟨hx0, hxm1, hdiff⟩, hne⟩ ↦ by
            rcases hpair x hx0 hxm1 hne with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
            · exact half_pow_case3_eq hodd_n hdiff ha hb'
            · exact absurd ⟨x₃, x, ⟨hx3_0, hx3_m1, hdiff3, h3_1, h3_2⟩,
                ⟨hx0, hxm1, hdiff, ha, hb'⟩⟩ (half_pow_case3_four_excl hodd_n b))
        exact hcard_u.trans (hshift_card _)
      · have hcard_u := card_fiber_le_of_pow_pred hd_pos hgcd_d b
          (fun x ↦ (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b) ∧ ¬ (chi (x + 1) = chi x))
          (fun u ↦ (u + b) ^ (3 ^ m + 1) = -b ^ (3 ^ m + 1) + 1)
          (fun _ ⟨⟨_, _, hdiff⟩, _⟩ ↦ hdiff)
          (fun x ⟨⟨hx0, hxm1, hdiff⟩, hne⟩ ↦ by
            rcases hpair x hx0 hxm1 hne with ⟨ha, hb'⟩ | ⟨ha, hb'⟩
            · exact absurd ⟨x, ⟨hx0, hxm1, hdiff⟩, ha, hb'⟩ hex3
            · exact half_pow_case4_eq hodd_n hdiff ha hb')
        exact hcard_u.trans (hshift_card _)
    omega

private lemma half_pow_add_gcd_dvd_two {n : ℕ} (hn : Odd n) :
    Nat.gcd ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2) (3 ^ n - 1) ∣ 2 := by
  obtain ⟨h2m, hm_pos, _, h2d, _, _, _⟩ := half_pow_params hn
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set d' := d + (3 ^ n - 1) / 2
  have heven3n : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  set q := (3 ^ n - 1) / 2
  have h2q : 2 * q = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
  have h3m_ge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h3n_ge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hid_add : d' * (2 * (3 ^ m + 1)) = (3 ^ n - 1) * (3 ^ m + 4) + 2 := by
    zify [h3m_ge, h3n_ge]
    have h2d_z : (2 : ℤ) * d = (3 : ℤ) ^ m - 1 := by exact_mod_cast h2d
    have h2q_z : (2 : ℤ) * q = (3 : ℤ) ^ n - 1 := by exact_mod_cast h2q
    have hpow_z : (3 : ℤ) ^ m * (3 : ℤ) ^ m = 3 * (3 : ℤ) ^ n := by
      exact_mod_cast (show 3 ^ m * 3 ^ m = 3 * 3 ^ n by
        rw [← pow_add, show m + m = n + 1 by omega, pow_succ'])
    have hd'_z : (d' : ℤ) = d + q := by exact_mod_cast (rfl : d' = d + q)
    nlinarith
  have hid : d' * (2 * (3 ^ m + 1)) - (3 ^ n - 1) * (3 ^ m + 4) = 2 := by omega
  have hmul1 : Nat.gcd d' (3 ^ n - 1) ∣ d' * (2 * (3 ^ m + 1)) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _
  have hmul2 : Nat.gcd d' (3 ^ n - 1) ∣ (3 ^ n - 1) * (3 ^ m + 4) :=
    dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _
  have hsub := Nat.dvd_sub hmul1 hmul2
  rwa [hid] at hsub

private lemma three_mul_add_one_div_two {n : ℕ} (hn : Odd n) :
    (3 * n + 1) / 2 = n + (n + 1) / 2 := by
  rcases hn with ⟨k, rfl⟩
  omega

private lemma half_pow_add_fiber_le {n : ℕ} (hn : Odd n) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x + 1) ^ ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2) +
        x ^ ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2) = b} ≤
    FiniteField.cDiffUniformity (GaloisField 3 (3 * n))
      (fun y ↦ y ^ ((3 ^ ((3 * n + 1) / 2) - 1) / 2)) (-1) := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have h3n0 : 3 * n ≠ 0 := by omega
  have hdvd_fin : Module.finrank (ZMod 3) (GaloisField 3 n) ∣
      Module.finrank (ZMod 3) (GaloisField 3 (3 * n)) := by
    rw [GaloisField.finrank 3 hn0, GaloisField.finrank 3 h3n0]
    exact ⟨3, by ring⟩
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd_fin
  set m := (n + 1) / 2
  set d := (3 ^ m - 1) / 2
  set q := (3 ^ n - 1) / 2
  set d' := d + q
  set D := (3 ^ ((3 * n + 1) / 2) - 1) / 2
  have hodd_3n : Odd (3 * n) := Odd.mul (by decide) hn
  obtain ⟨h2m, _, hd_pos, h2d, _, _, _⟩ := half_pow_params hn
  obtain ⟨_, _, hD_pos, _, _, _, _⟩ := half_pow_params hodd_3n
  have hd'_pos : 0 < d' := Nat.add_pos_left hd_pos q
  have hD_eq : D = d' + (3 ^ n - 1) * d := by
    have hm3 : (3 * n + 1) / 2 = n + m := three_mul_add_one_div_two hn
    have heven3n : 2 ∣ 3 ^ n - 1 := by
      have hmod : 3 ^ n % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    have h2q : 2 * q = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
    have heven3D : 2 ∣ 3 ^ (n + m) - 1 := by
      have hmod : 3 ^ (n + m) % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    have h2D : 2 * D = 3 ^ (n + m) - 1 := by
      dsimp only [D]
      rw [hm3]
      exact Nat.mul_div_cancel' heven3D
    have h3m_ge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
    have h3n_ge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    have h3nm_ge : 1 ≤ 3 ^ (n + m) := Nat.one_le_pow (n + m) 3 (by decide)
    zify [h3m_ge, h3n_ge, h3nm_ge]
    have h2d_z : (2 : ℤ) * d = (3 : ℤ) ^ m - 1 := by exact_mod_cast h2d
    have h2q_z : (2 : ℤ) * q = (3 : ℤ) ^ n - 1 := by exact_mod_cast h2q
    have h2D_z : (2 : ℤ) * D = (3 : ℤ) ^ (n + m) - 1 := by exact_mod_cast h2D
    have hpow_z : (3 : ℤ) ^ (n + m) = (3 : ℤ) ^ n * (3 : ℤ) ^ m := by
      exact_mod_cast pow_add 3 n m
    have hd'_z : (d' : ℤ) = d + q := by exact_mod_cast (rfl : d' = d + q)
    nlinarith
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
  rw [← FiniteField.cDiffCount_def (f := fun y ↦ y ^ D)] at hle
  exact hle.trans (FiniteField.cDiffCount_le_cDiffUniformity fun _ ↦ one_ne_zero)

/-- For $n \equiv 3 \pmod 4$ and $d' = \frac{3^{(n+1)/2} - 1}{2} + \frac{3^n - 1}{2}$,
the power function $x \mapsto x^{d'}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity
at most `2`. -/
theorem neg_one_cDiffUniformity_half_pow_add_le_two {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2)) (-1) ≤ 2 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hgcd_le : Nat.gcd ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2) (3 ^ n - 1) ≤ 2 :=
    Nat.le_of_dvd (by decide) (half_pow_add_gcd_dvd_two hodd_n)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  have h3n : (3 * n) % 4 = 1 := by omega
  exact (half_pow_add_fiber_le hodd_n b).trans (neg_one_cDiffUniformity_half_pow_le_two h3n)

/-- For $n \equiv 1 \pmod 4$ and $d' = \frac{3^{(n+1)/2} - 1}{2} + \frac{3^n - 1}{2}$,
the power function $x \mapsto x^{d'}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity
at most `4`. -/
theorem neg_one_cDiffUniformity_half_pow_add_le_four {n : ℕ} (hn : n % 4 = 1) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2)) (-1) ≤ 4 := by
  have hodd_n : Odd n := by
    rw [Nat.odd_iff]
    omega
  have hgcd_le : Nat.gcd ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2) (3 ^ n - 1) ≤ 4 :=
    (Nat.le_of_dvd (by decide) (half_pow_add_gcd_dvd_two hodd_n)).trans (by decide)
  refine cDiffUniformity_neg_one_pow_le hodd_n.pos hgcd_le fun b ↦ ?_
  have h3n : (3 * n) % 4 = 3 := by omega
  exact (half_pow_add_fiber_le hodd_n b).trans (neg_one_cDiffUniformity_half_pow_le_four h3n)

/-- For any odd positive integer `n` and $d' = \frac{3^{(n+1)/2} - 1}{2} + \frac{3^n - 1}{2}$,
the power function $x \mapsto x^{d'}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity
at most `2` when $n \equiv 3 \pmod 4$ and at most `4` when $n \equiv 1 \pmod 4$. -/
theorem neg_one_cDiffUniformity_half_pow_add {n : ℕ} (hn : Odd n) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 2) - 1) / 2 + (3 ^ n - 1) / 2)) (-1) ≤
        if n % 4 = 3 then 2 else 4 := by
  rcases Nat.odd_iff.mp hn with hmod2
  by_cases h3 : n % 4 = 3
  · rw [ite_eq_left (by omega)]
    exact neg_one_cDiffUniformity_half_pow_add_le_two h3
  · have h1 : n % 4 = 1 := by omega
    rw [ite_eq_right (by omega)]
    exact neg_one_cDiffUniformity_half_pow_add_le_four h1

/-- Concrete instantiation of the $n \equiv 1 \pmod 4$ bound on `GaloisField 3 5` (order `243`). -/
theorem neg_one_cDiffUniformity_half_pow_five_le_two :
    FiniteField.cDiffUniformity (GaloisField 3 5)
      (fun x ↦ x ^ ((3 ^ ((5 + 1) / 2) - 1) / 2)) (-1) ≤ 2 :=
  neg_one_cDiffUniformity_half_pow_le_two (by decide)

/-- Concrete instantiation of the $n \equiv 3 \pmod 4$ bound on `GaloisField 3 7` (order `2187`). -/
theorem neg_one_cDiffUniformity_half_pow_seven_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 7)
      (fun x ↦ x ^ ((3 ^ ((7 + 1) / 2) - 1) / 2)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_half_pow_le_four (by decide)

/-- Concrete instantiation of the twisted-power $n \equiv 3 \pmod 4$ bound on `GaloisField 3 3`
(order `27`). -/
theorem neg_one_cDiffUniformity_half_pow_add_three_le_two :
    FiniteField.cDiffUniformity (GaloisField 3 3)
      (fun x ↦ x ^ ((3 ^ ((3 + 1) / 2) - 1) / 2 + (3 ^ 3 - 1) / 2)) (-1) ≤ 2 :=
  neg_one_cDiffUniformity_half_pow_add_le_two (by decide)

/-- Concrete instantiation of the twisted-power $n \equiv 1 \pmod 4$ bound on `GaloisField 3 5`
(order `243`). -/
theorem neg_one_cDiffUniformity_half_pow_add_five_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 5)
      (fun x ↦ x ^ ((3 ^ ((5 + 1) / 2) - 1) / 2 + (3 ^ 5 - 1) / 2)) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_half_pow_add_le_four (by decide)

end MainTheorems

end Papers.arxiv_2101_10543
