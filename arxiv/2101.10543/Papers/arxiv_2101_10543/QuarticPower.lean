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
import PaperLib.FieldTheory.Finite.QuadraticSquareRoot

/-!
# $-1$-Differential Uniformity of $x^{(3^{(n+1)/4} - 1)(3^{(n+1)/2} + 1)}$ over $\mathrm{GF}(3^n)$

This module formalizes Section 5 of Haode Yan,
*"On $-1$-differential uniformity of ternary APN power functions"* (`arXiv:2101.10543v1`):

1. **Arithmetic & GCD properties (`quartic_m_spec`, `quartic_d_spec`, `quartic_kd_eq`,
   `quartic_gcd_d`, `quartic_e1_spec`, `quartic_e2_spec`)**:
   for $n \equiv 3 \pmod 4$ and $m = (n + 1)/4$, the quartic-type exponent
   $d = (3^m - 1)(3^{2m} + 1)$ is even with $\gcd(d, 3^n - 1) = 2$, and $k = (3^m + 1)/2$
   satisfies $k d = 3 \cdot \frac{3^n - 1}{2} + 1$ with $k d$ even. Splitting
   $\{(3^m - 1)/2, (3^m + 1)/2\}$ into its odd member $e_1$ and even member $e_2$ gives
   $\gcd(e_1, 3^n + 1) = 1$, $\gcd(2 e_1, 3^n + 1) \mid 2$, and $\gcd(2 e_2, 3^n + 1) \mid 4$.
2. **Quadratic-extension parametrization (`exists_xi_of_sol`)**:
   embedding $\mathrm{GF}(3^n)$ into $\mathrm{GF}(3^{2n})$, every solution
   $x \in \mathrm{GF}(3^n) \setminus \{0, -1\}$ of $(x + 1)^d + x^d = b$ ($b \ne 0$)
   parametrizes $x^d = b(\xi + \xi^{-1} - 1)$ with $\xi \in \mathrm{GF}(3^{2n}) \setminus
   \{0, \pm 1\}$, $\xi^{3^n + 1} = 1$, and $t = \xi^e$ ($e = e_1$ when $\chi(x + 1) = \chi(x)$
   and $e = e_2$ otherwise) solving $t^2 - \chi(x) b^{-k} t + 1 = 0$.
3. **Main bound (`neg_one_cDiffUniformity_quartic_pow_le_four`,
   `neg_one_cDiffUniformity_quartic_pow_le_four'`,
   `neg_one_cDiffUniformity_quartic_pow_seven_le_four`)**:
   bounds the solution count of $(x + 1)^d + x^d = b$ by $4$ for all $b \in \mathrm{GF}(3^n)$
   (showing $b = 1$ admits no solutions outside $\{0, -1\}$ and ruling out simultaneous
   $\xi$ and $\delta \xi$ solutions via a quadratic nonsquare contradiction) and establishes
   ${}_{-1}\Delta_{x^d} \le 4$, together with a concrete witness on `GaloisField 3 7`.

## Source correspondence

* `main.tex` (`arXiv:2101.10543v1`, Section 5 & Table 2 row 9):
  * Theorem 6: `neg_one_cDiffUniformity_quartic_pow_le_four`,
    `neg_one_cDiffUniformity_quartic_pow_le_four'`,
    `neg_one_cDiffUniformity_quartic_pow_seven_le_four`.
-/

public section

namespace Papers.arxiv_2101_10543

open PaperLib

section QuarticArithmetic

private def quarticE1 (m : ℕ) : ℕ :=
  if Even ((3 ^ m + 1) / 2) then (3 ^ m - 1) / 2 else (3 ^ m + 1) / 2

private def quarticE2 (m : ℕ) : ℕ :=
  if Even ((3 ^ m + 1) / 2) then (3 ^ m + 1) / 2 else (3 ^ m - 1) / 2

private noncomputable def chi3 (n : ℕ) (y : GaloisField 3 n) : GaloisField 3 n :=
  y ^ ((3 ^ n - 1) / 2)

private lemma quartic_m_spec {n : ℕ} (hn : n % 4 = 3) :
    4 * ((n + 1) / 4) = n + 1 ∧ 0 < (n + 1) / 4 ∧ Odd n ∧ n ≠ 0 := by
  refine ⟨by omega, by omega, ⟨2 * ((n + 1) / 4) - 1, by omega⟩, by omega⟩

private lemma quartic_d_spec {n : ℕ} (hn : n % 4 = 3) :
    0 < (3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1) ∧
      Even ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) := by
  have hm : 0 < (n + 1) / 4 := (quartic_m_spec hn).2.1
  set m := (n + 1) / 4
  have h3m : 3 ≤ 3 ^ m := Nat.le_self_pow hm.ne' 3
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  have heven : Even (3 ^ m - 1) := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  exact ⟨Nat.mul_pos (by omega) (Nat.succ_pos _), heven.mul_right _⟩

private lemma quartic_k_spec {n : ℕ} (hn : n % 4 = 3) :
    2 * ((3 ^ ((n + 1) / 4) + 1) / 2) = 3 ^ ((n + 1) / 4) + 1 ∧
      0 < (3 ^ ((n + 1) / 4) + 1) / 2 := by
  have hm : 0 < (n + 1) / 4 := (quartic_m_spec hn).2.1
  set m := (n + 1) / 4
  have h3m : 3 ≤ 3 ^ m := Nat.le_self_pow hm.ne' 3
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  have hdvd : 2 ∣ 3 ^ m + 1 := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t + 1, by omega⟩
  have h2k : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := Nat.mul_div_cancel' hdvd
  exact ⟨h2k, by omega⟩

private lemma quartic_kd_eq {n : ℕ} (hn : n % 4 = 3) :
    ((3 ^ ((n + 1) / 4) + 1) / 2) *
        ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) =
      3 * ((3 ^ n - 1) / 2) + 1 := by
  obtain ⟨h4m, _, _, _⟩ := quartic_m_spec hn
  set m := (n + 1) / 4
  set k := (3 ^ m + 1) / 2
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  have h2k : 2 * k = 3 ^ m + 1 := (quartic_k_spec hn).1
  have heven3n : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h2q : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have h2 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hmul2 : 2 * (k * d) = 2 * (3 * ((3 ^ n - 1) / 2) + 1) := by
    zify [h1, h2]
    have h2k_z : (2 : ℤ) * k = (3 : ℤ) ^ m + 1 := by exact_mod_cast h2k
    have h2q_z : (2 : ℤ) * ((3 ^ n - 1) / 2) = (3 : ℤ) ^ n - 1 := by exact_mod_cast h2q
    have hpow4m : (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) = (3 : ℤ) ^ (n + 1) := by
      rw [← pow_add, show 2 * m + 2 * m = n + 1 by omega]
    have hpow2m : (3 : ℤ) ^ m * (3 : ℤ) ^ m = (3 : ℤ) ^ (2 * m) := by
      rw [← pow_add, two_mul]
    have hd_z : (d : ℤ) = ((3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by
      dsimp [d]
      rw [Nat.cast_sub h1]
      push_cast
      rfl
    calc
      (2 : ℤ) * (k * d) =
          ((2 : ℤ) * k) * ((3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by
        rw [hd_z]
        ring
      _ = ((3 : ℤ) ^ m + 1) * ((3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by rw [h2k_z]
      _ = ((3 : ℤ) ^ m * (3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by ring
      _ = ((3 : ℤ) ^ (2 * m) - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by rw [hpow2m]
      _ = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) - 1 := by ring
      _ = (3 : ℤ) ^ (n + 1) - 1 := by rw [hpow4m]
      _ = 3 * ((3 : ℤ) ^ n - 1) + 2 := by rw [pow_succ']; ring
      _ = 3 * ((2 : ℤ) * ((3 ^ n - 1) / 2)) + 2 := by rw [h2q_z]
      _ = 2 * (3 * ((3 ^ n - 1) / 2) + 1) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hmul2

private lemma quartic_even_kd {n : ℕ} (hn : n % 4 = 3) :
    Even (((3 ^ ((n + 1) / 4) + 1) / 2) *
      ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))) := by
  have hkd := quartic_kd_eq hn
  have heven3n : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  have h2q : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
  have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have hmod3n : 3 ^ n % 4 = 3 := by
    rcases (quartic_m_spec hn).2.2.1 with ⟨t, rfl⟩
    rw [pow_add, pow_one, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  rw [Nat.even_iff]
  omega

private lemma quartic_gcd_d {n : ℕ} (hn : n % 4 = 3) :
    Nat.gcd ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) (3 ^ n - 1) = 2 := by
  set m := (n + 1) / 4
  set k := (3 ^ m + 1) / 2
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  have hkd : k * d = 3 * ((3 ^ n - 1) / 2) + 1 := quartic_kd_eq hn
  have hd_even : Even d := (quartic_d_spec hn).2
  rcases hd_even with ⟨d₀, hd₀⟩
  have hd_eq : d = 2 * d₀ := by omega
  have heven3n : 2 ∣ 3 ^ n - 1 := by
    have hmod : 3 ^ n % 2 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    omega
  set q := (3 ^ n - 1) / 2
  have h3n_eq : 3 ^ n - 1 = 2 * q := (Nat.mul_div_cancel' heven3n).symm
  rw [hd_eq, h3n_eq, Nat.gcd_mul_left]
  have hgcd1 : Nat.gcd d₀ q = 1 := by
    have hg1 : Nat.gcd d₀ q ∣ d₀ := Nat.gcd_dvd_left d₀ q
    have hg2 : Nat.gcd d₀ q ∣ q := Nat.gcd_dvd_right d₀ q
    rcases hg1 with ⟨a, ha⟩
    rcases hg2 with ⟨b, hb⟩
    have hsum : Nat.gcd d₀ q * (3 * b) + 1 = Nat.gcd d₀ q * (2 * k * a) := by
      calc
        Nat.gcd d₀ q * (3 * b) + 1 = 3 * (Nat.gcd d₀ q * b) + 1 := by ring
        _ = 3 * q + 1 := by rw [← hb]
        _ = k * (2 * d₀) := by rw [← hd_eq, hkd]
        _ = 2 * k * (Nat.gcd d₀ q * a) := by rw [← ha]; ring
        _ = Nat.gcd d₀ q * (2 * k * a) := by ring
    have hdvd1 : Nat.gcd d₀ q ∣ 1 :=
      (Nat.dvd_add_right ⟨3 * b, rfl⟩).mp ⟨2 * k * a, hsum⟩
    exact Nat.dvd_one.mp hdvd1
  rw [hgcd1, mul_one]

private lemma two_mul_dvd_four_mul_sub_one {n e : ℕ} (hn : n % 4 = 3)
    (he : 2 * e ∣ 3 ^ (4 * ((n + 1) / 4)) - 1) :
    Nat.gcd (2 * e) (3 ^ n + 1) ∣ 4 := by
  have h4m : 4 * ((n + 1) / 4) = n + 1 := (quartic_m_spec hn).1
  set g := Nat.gcd (2 * e) (3 ^ n + 1)
  have hg1 : g ∣ 3 ^ (4 * ((n + 1) / 4)) - 1 := dvd_trans (Nat.gcd_dvd_left _ _) he
  have hg2 : g ∣ 3 * (3 ^ n + 1) := dvd_trans (Nat.gcd_dvd_right _ _) (dvd_mul_left _ _)
  have hsum : (3 ^ (4 * ((n + 1) / 4)) - 1) + 4 = 3 * (3 ^ n + 1) := by
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
    rw [h4m, pow_succ']
    omega
  rw [← hsum] at hg2
  exact (Nat.dvd_add_right hg1).mp hg2

private lemma quartic_e1_e2_two_mul_dvd (m : ℕ) :
    2 * quarticE1 m ∣ 3 ^ (4 * m) - 1 ∧ 2 * quarticE2 m ∣ 3 ^ (4 * m) - 1 := by
  have hodd : Odd (3 ^ m) := Odd.pow (by decide)
  have hsub_dvd : 2 ∣ 3 ^ m - 1 := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  have hadd_dvd : 2 ∣ 3 ^ m + 1 := by
    rcases hodd with ⟨t, ht⟩
    exact ⟨t + 1, by omega⟩
  have h2sub : 2 * ((3 ^ m - 1) / 2) = 3 ^ m - 1 := Nat.mul_div_cancel' hsub_dvd
  have h2add : 2 * ((3 ^ m + 1) / 2) = 3 ^ m + 1 := Nat.mul_div_cancel' hadd_dvd
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by decide)
  have hsub_4m : 3 ^ m - 1 ∣ 3 ^ (4 * m) - 1 := by
    refine ⟨(3 ^ m + 1) * (3 ^ (2 * m) + 1), ?_⟩
    zify [h1, Nat.one_le_pow (4 * m) 3 (by decide)]
    have hp2 : (3 : ℤ) ^ m * (3 : ℤ) ^ m = (3 : ℤ) ^ (2 * m) := by rw [← pow_add, two_mul]
    have hp4 : (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) = (3 : ℤ) ^ (4 * m) := by
      rw [← pow_add, show 2 * m + 2 * m = 4 * m by omega]
    calc
      (3 : ℤ) ^ (4 * m) - 1 = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) - 1 := by rw [hp4]
      _ = ((3 : ℤ) ^ (2 * m) - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by ring
      _ = ((3 : ℤ) ^ m * (3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by rw [hp2]
      _ = ((3 : ℤ) ^ m - 1) * (((3 : ℤ) ^ m + 1) * ((3 : ℤ) ^ (2 * m) + 1)) := by ring
  have hadd_4m : 3 ^ m + 1 ∣ 3 ^ (4 * m) - 1 := by
    refine ⟨(3 ^ m - 1) * (3 ^ (2 * m) + 1), ?_⟩
    zify [h1, Nat.one_le_pow (4 * m) 3 (by decide)]
    have hp2 : (3 : ℤ) ^ m * (3 : ℤ) ^ m = (3 : ℤ) ^ (2 * m) := by rw [← pow_add, two_mul]
    have hp4 : (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) = (3 : ℤ) ^ (4 * m) := by
      rw [← pow_add, show 2 * m + 2 * m = 4 * m by omega]
    calc
      (3 : ℤ) ^ (4 * m) - 1 = (3 : ℤ) ^ (2 * m) * (3 : ℤ) ^ (2 * m) - 1 := by rw [hp4]
      _ = ((3 : ℤ) ^ (2 * m) - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by ring
      _ = ((3 : ℤ) ^ m * (3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1) := by rw [hp2]
      _ = ((3 : ℤ) ^ m + 1) * (((3 : ℤ) ^ m - 1) * ((3 : ℤ) ^ (2 * m) + 1)) := by ring
  have h2sub_4m : 2 * ((3 ^ m - 1) / 2) ∣ 3 ^ (4 * m) - 1 := h2sub.symm ▸ hsub_4m
  have h2add_4m : 2 * ((3 ^ m + 1) / 2) ∣ 3 ^ (4 * m) - 1 := h2add.symm ▸ hadd_4m
  by_cases hk : Even ((3 ^ m + 1) / 2)
  · simp only [quarticE1, quarticE2, ite_eq_left hk]
    exact ⟨h2sub_4m, h2add_4m⟩
  · simp only [quarticE1, quarticE2, ite_eq_right hk]
    exact ⟨h2add_4m, h2sub_4m⟩

private lemma quartic_e1_spec {n : ℕ} (hn : n % 4 = 3) :
    let m := (n + 1) / 4
    Odd (quarticE1 m) ∧ Nat.gcd (quarticE1 m) (3 ^ n + 1) ∣ 1 ∧
      Nat.gcd (2 * quarticE1 m) (3 ^ n + 1) ∣ 2 := by
  set m := (n + 1) / 4
  have hodd3m : Odd (3 ^ m) := Odd.pow (by decide)
  have hodd_e1 : Odd (quarticE1 m) := by
    by_cases hk : Even ((3 ^ m + 1) / 2)
    · rw [quarticE1, ite_eq_left hk]
      rcases hk with ⟨t, ht⟩
      rcases hodd3m with ⟨s, hs⟩
      exact ⟨s - t, by omega⟩
    · rw [quarticE1, ite_eq_right hk]
      exact Nat.not_even_iff_odd.mp hk
  have hdvd4 : Nat.gcd (2 * quarticE1 m) (3 ^ n + 1) ∣ 4 :=
    two_mul_dvd_four_mul_sub_one hn (quartic_e1_e2_two_mul_dvd m).1
  have hdvd1 : Nat.gcd (quarticE1 m) (3 ^ n + 1) ∣ 1 := by
    set g := Nat.gcd (quarticE1 m) (3 ^ n + 1)
    have hg_le : g ≤ 4 := by
      have hg4 : g ∣ 4 := dvd_trans
        (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (dvd_mul_left _ 2))
          (Nat.gcd_dvd_right _ _))
        hdvd4
      exact Nat.le_of_dvd (by decide) hg4
    have hodd_g : Odd g := hodd_e1.of_dvd_nat (Nat.gcd_dvd_left _ _)
    rcases hodd_g with ⟨t, ht⟩
    have hg_eq : g = 1 ∨ g = 3 := by omega
    rcases hg_eq with h | h
    · rw [h]
    · exfalso
      have hg_dvd : g ∣ 3 ^ n + 1 := Nat.gcd_dvd_right (quarticE1 m) (3 ^ n + 1)
      have h3_dvd : 3 ∣ 3 ^ n + 1 := by rwa [h] at hg_dvd
      have hn_pos : 0 < n := (quartic_m_spec hn).2.1.trans (by omega)
      have h3_dvd_pow : 3 ∣ 3 ^ n := dvd_pow_self 3 hn_pos.ne'
      have h3_dvd_1 : 3 ∣ 1 := (Nat.dvd_add_right h3_dvd_pow).mp h3_dvd
      omega
  have hdvd2 : Nat.gcd (2 * quarticE1 m) (3 ^ n + 1) ∣ 2 := by
    have heven3n1 : 2 ∣ 3 ^ n + 1 := by
      have hmod : 3 ^ n % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    have h3n1_eq : 3 ^ n + 1 = 2 * ((3 ^ n + 1) / 2) := (Nat.mul_div_cancel' heven3n1).symm
    rw [h3n1_eq, Nat.gcd_mul_left]
    have hg_sub : Nat.gcd (quarticE1 m) ((3 ^ n + 1) / 2) ∣ 1 :=
      dvd_trans (Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.div_dvd_of_dvd heven3n1))) hdvd1
    rw [Nat.dvd_one.mp hg_sub, mul_one]
  exact ⟨hodd_e1, hdvd1, hdvd2⟩

private lemma quartic_e2_spec {n : ℕ} (hn : n % 4 = 3) :
    Nat.gcd (2 * quarticE2 ((n + 1) / 4)) (3 ^ n + 1) ∣ 4 :=
  two_mul_dvd_four_mul_sub_one hn (quartic_e1_e2_two_mul_dvd ((n + 1) / 4)).2

end QuarticArithmetic

section CharThreeAlgebraHelpers

private lemma char3_two_ne_zero {E : Type*} [Field E] [CharP E 3] : (2 : E) ≠ 0 := by
  rw [two_eq_neg_one]
  exact neg_ne_zero.mpr one_ne_zero

private lemma char3_cube_eq_neg_one {E : Type*} [Field E] [CharP E 3] {z : E}
    (hz : z ^ 3 = -1) : z = -1 := by
  have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  have hcube : (z + 1) ^ 3 = 0 := by
    calc
      (z + 1) ^ 3 = z ^ 3 + 3 * z ^ 2 + 3 * z + 1 := by ring
      _ = -1 + 0 * z ^ 2 + 0 * z + 1 := by rw [hz, h3]
      _ = 0 := by ring
  exact eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hcube)

private lemma char3_quad_pm_one {E : Type*} [Field E] [CharP E 3] {t ε : E}
    (hε : ε = 1 ∨ ε = -1) (ht : t ^ 2 - ε * t + 1 = 0) : t ^ 2 = 1 := by
  have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  rcases hε with rfl | rfl
  · have hsq : (t + 1) ^ 2 = 0 := by
      calc
        (t + 1) ^ 2 = (t ^ 2 - 1 * t + 1) + 3 * t := by ring
        _ = 0 + 0 * t := by rw [ht, h3]
        _ = 0 := by ring
    have ht1 : t = -1 := eq_neg_of_add_eq_zero_left (eq_zero_of_pow_eq_zero hsq)
    rw [ht1, neg_one_sq]
  · have hsq : (t - 1) ^ 2 = 0 := by
      calc
        (t - 1) ^ 2 = (t ^ 2 - (-1) * t + 1) - 3 * t := by ring
        _ = 0 - 0 * t := by rw [ht, h3]
        _ = 0 := by ring
    have ht1 : t = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsq)
    rw [ht1, one_pow]

private lemma char3_sub_pow_three_pow {E : Type*} [CommRing E] [CharP E 3] (a b : E) (l : ℕ) :
    (a - b) ^ (3 ^ l) = a ^ (3 ^ l) - b ^ (3 ^ l) := by
  have hodd : Odd (3 ^ l) := Odd.pow (by decide)
  calc
    (a - b) ^ (3 ^ l) = (a + (-b)) ^ (3 ^ l) := by rw [sub_eq_add_neg]
    _ = a ^ (3 ^ l) + (-b) ^ (3 ^ l) := add_pow_char_pow a (-b) 3 l
    _ = a ^ (3 ^ l) + (-1 * b) ^ (3 ^ l) := by rw [neg_one_mul]
    _ = a ^ (3 ^ l) + (-1) ^ (3 ^ l) * b ^ (3 ^ l) := by rw [mul_pow]
    _ = a ^ (3 ^ l) - b ^ (3 ^ l) := by rw [hodd.neg_one_pow, neg_one_mul, sub_eq_add_neg]

private lemma char3_add_pow_three_pow_add_one {E : Type*} [CommRing E] [CharP E 3]
    (ξ : E) (m : ℕ) :
    (ξ + 1) ^ (3 ^ m + 1) = ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1 := by
  calc
    (ξ + 1) ^ (3 ^ m + 1) = (ξ + 1) ^ (3 ^ m) * (ξ + 1) := pow_succ (ξ + 1) (3 ^ m)
    _ = (ξ ^ (3 ^ m) + 1 ^ (3 ^ m)) * (ξ + 1) := by rw [add_pow_char_pow ξ 1 3 m]
    _ = ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1 := by rw [one_pow, pow_succ]; ring

private lemma char3_sub_pow_three_pow_add_one {E : Type*} [CommRing E] [CharP E 3]
    (ξ : E) (m : ℕ) :
    (ξ - 1) ^ (3 ^ m + 1) = ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1 := by
  calc
    (ξ - 1) ^ (3 ^ m + 1) = (ξ - 1) ^ (3 ^ m) * (ξ - 1) := pow_succ (ξ - 1) (3 ^ m)
    _ = (ξ ^ (3 ^ m) - 1 ^ (3 ^ m)) * (ξ - 1) := by rw [char3_sub_pow_three_pow ξ 1 m]
    _ = ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1 := by rw [one_pow, pow_succ]; ring

private lemma char3_case1_lhs {E : Type*} [CommRing E] [CharP E 3] (ξ : E) (m k : ℕ) :
    (-1 : E) ^ k * (ξ - 1) ^ (3 ^ m + 1) - (ξ + 1) ^ (3 ^ m + 1) =
      if Even k then ξ ^ (3 ^ m) + ξ else ξ ^ (3 ^ m + 1) + 1 := by
  have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  rw [char3_sub_pow_three_pow_add_one ξ m, char3_add_pow_three_pow_add_one ξ m]
  by_cases hk : Even k
  · rw [ite_eq_left hk, hk.neg_one_pow, one_mul]
    calc
      (ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1) - (ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1) =
          (ξ ^ (3 ^ m) + ξ) - 3 * (ξ ^ (3 ^ m) + ξ) := by ring
      _ = (ξ ^ (3 ^ m) + ξ) - 0 * (ξ ^ (3 ^ m) + ξ) := by rw [h3]
      _ = ξ ^ (3 ^ m) + ξ := by ring
  · rw [ite_eq_right hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
    calc
      (-1) * (ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1) -
          (ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1) =
          (ξ ^ (3 ^ m + 1) + 1) - 3 * (ξ ^ (3 ^ m + 1) + 1) := by ring
      _ = (ξ ^ (3 ^ m + 1) + 1) - 0 * (ξ ^ (3 ^ m + 1) + 1) := by rw [h3]
      _ = ξ ^ (3 ^ m + 1) + 1 := by ring

private lemma char3_case2_lhs {E : Type*} [CommRing E] [CharP E 3] (ξ : E) (m k : ℕ) :
    (-1 : E) ^ k * (ξ - 1) ^ (3 ^ m + 1) + (ξ + 1) ^ (3 ^ m + 1) =
      if Even k then -(ξ ^ (3 ^ m + 1) + 1) else -(ξ ^ (3 ^ m) + ξ) := by
  have h3 : (3 : E) = 0 := CharP.cast_eq_zero E 3
  rw [char3_sub_pow_three_pow_add_one ξ m, char3_add_pow_three_pow_add_one ξ m]
  by_cases hk : Even k
  · rw [ite_eq_left hk, hk.neg_one_pow, one_mul]
    calc
      (ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1) + (ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1) =
          -(ξ ^ (3 ^ m + 1) + 1) + 3 * (ξ ^ (3 ^ m + 1) + 1) := by ring
      _ = -(ξ ^ (3 ^ m + 1) + 1) + 0 * (ξ ^ (3 ^ m + 1) + 1) := by rw [h3]
      _ = -(ξ ^ (3 ^ m + 1) + 1) := by ring
  · rw [ite_eq_right hk, (Nat.not_even_iff_odd.mp hk).neg_one_pow]
    calc
      (-1) * (ξ ^ (3 ^ m + 1) - ξ ^ (3 ^ m) - ξ + 1) +
          (ξ ^ (3 ^ m + 1) + ξ ^ (3 ^ m) + ξ + 1) =
          -(ξ ^ (3 ^ m) + ξ) + 3 * (ξ ^ (3 ^ m) + ξ) := by ring
      _ = -(ξ ^ (3 ^ m) + ξ) + 0 * (ξ ^ (3 ^ m) + ξ) := by rw [h3]
      _ = -(ξ ^ (3 ^ m) + ξ) := by ring

private lemma pow_eq_one_of_dvd_gcd {E : Type*} [Field E] {a : E} (ha : a ≠ 0)
    {p q M : ℕ} (hp : a ^ p = 1) (hq : a ^ q = 1) (hM : Nat.gcd p q ∣ M) :
    a ^ M = 1 := by
  let u : Eˣ := Units.mk0 a ha
  have hup : u ^ p = 1 := Units.ext (by simp [u, hp])
  have huq : u ^ q = 1 := Units.ext (by simp [u, hq])
  have hug : u ^ Nat.gcd p q = 1 := pow_gcd_eq_one.mpr ⟨hup, huq⟩
  rcases hM with ⟨k, rfl⟩
  have huM : u ^ (Nat.gcd p q * k) = 1 := by rw [pow_mul, hug, one_pow]
  simpa [u] using Units.ext_iff.mp huM

private lemma quad_unit_roots {E : Type*} [Field E] {c t₁ t₂ : E}
    (h1 : t₁ ^ 2 - c * t₁ + 1 = 0) (h2 : t₂ ^ 2 - c * t₂ + 1 = 0) :
    t₂ = t₁ ∨ t₂ = t₁⁻¹ := by
  have ht₁ : t₁ ≠ 0 := by
    rintro rfl
    have h10 : (1 : E) = 0 := by simp at h1
    exact one_ne_zero h10
  have hprod : t₁ * (t₂ - t₁) * (t₂ - t₁⁻¹) = 0 := by
    have hinv : t₁ * t₁⁻¹ = 1 := mul_inv_cancel₀ ht₁
    calc
      t₁ * (t₂ - t₁) * (t₂ - t₁⁻¹) =
          (t₂ - t₁) * (t₁ * t₂ - t₁ * t₁⁻¹) := by ring
      _ = (t₂ - t₁) * (t₁ * t₂ - 1) := by rw [hinv]
      _ = t₁ * (t₂ ^ 2 - c * t₂ + 1) - t₂ * (t₁ ^ 2 - c * t₁ + 1) := by ring
      _ = t₁ * 0 - t₂ * 0 := by rw [h2, h1]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hprod with h | h
  · rcases mul_eq_zero.mp h with rfl | h'
    · exact False.elim (ht₁ rfl)
    · exact Or.inl (sub_eq_zero.mp h')
  · exact Or.inr (sub_eq_zero.mp h)

private lemma quad_pm_unit_roots {E : Type*} [Field E] {c ε₁ ε₂ t₁ t₂ : E}
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    (h1 : t₁ ^ 2 - ε₁ * c * t₁ + 1 = 0) (h2 : t₂ ^ 2 - ε₂ * c * t₂ + 1 = 0) :
    (t₂ / t₁) ^ 2 = 1 ∨ (t₂ * t₁) ^ 2 = 1 := by
  have hsq1 : ε₁ ^ 2 = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hsq2 : ε₂ ^ 2 = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hs1 : (ε₁ * t₁) ^ 2 - c * (ε₁ * t₁) + 1 = 0 := by
    calc
      (ε₁ * t₁) ^ 2 - c * (ε₁ * t₁) + 1 = ε₁ ^ 2 * t₁ ^ 2 - ε₁ * c * t₁ + 1 := by ring
      _ = 1 * t₁ ^ 2 - ε₁ * c * t₁ + 1 := by rw [hsq1]
      _ = t₁ ^ 2 - ε₁ * c * t₁ + 1 := by rw [one_mul]
      _ = 0 := h1
  have hs2 : (ε₂ * t₂) ^ 2 - c * (ε₂ * t₂) + 1 = 0 := by
    calc
      (ε₂ * t₂) ^ 2 - c * (ε₂ * t₂) + 1 = ε₂ ^ 2 * t₂ ^ 2 - ε₂ * c * t₂ + 1 := by ring
      _ = 1 * t₂ ^ 2 - ε₂ * c * t₂ + 1 := by rw [hsq2]
      _ = t₂ ^ 2 - ε₂ * c * t₂ + 1 := by rw [one_mul]
      _ = 0 := h2
  have ht₁ : t₁ ≠ 0 := by
    rintro rfl
    have h10 : (1 : E) = 0 := by simp at h1
    exact one_ne_zero h10
  rcases quad_unit_roots hs1 hs2 with h | h
  · left
    have hmul : t₂ ^ 2 = t₁ ^ 2 := by
      calc
        t₂ ^ 2 = 1 * t₂ ^ 2 := (one_mul _).symm
        _ = ε₂ ^ 2 * t₂ ^ 2 := by rw [hsq2]
        _ = (ε₂ * t₂) ^ 2 := by ring
        _ = (ε₁ * t₁) ^ 2 := by rw [h]
        _ = ε₁ ^ 2 * t₁ ^ 2 := by ring
        _ = 1 * t₁ ^ 2 := by rw [hsq1]
        _ = t₁ ^ 2 := one_mul _
    rw [div_pow, hmul, div_self (pow_ne_zero 2 ht₁)]
  · right
    have hinv : (ε₁ * t₁)⁻¹ = ε₁ * t₁⁻¹ := by
      rw [mul_inv, inv_eq_of_mul_eq_one_left (by rw [← sq, hsq1])]
    rw [hinv] at h
    calc
      (t₂ * t₁) ^ 2 = (ε₂ ^ 2 * t₂ ^ 2) * (ε₁ ^ 2 * t₁ ^ 2) := by rw [hsq1, hsq2]; ring
      _ = (ε₂ * t₂) ^ 2 * (ε₁ * t₁) ^ 2 := by ring
      _ = (ε₁ * t₁⁻¹) ^ 2 * (ε₁ * t₁) ^ 2 := by rw [h]
      _ = (ε₁ ^ 2) ^ 2 * (t₁⁻¹ * t₁) ^ 2 := by ring
      _ = 1 ^ 2 * 1 ^ 2 := by rw [hsq1, inv_mul_cancel₀ ht₁]
      _ = 1 := by norm_num

private lemma fourth_root_dichotomy {E : Type*} [Field E] {δ w : E}
    (hδ : δ ^ 2 = -1) (hw : w ^ 4 = 1) :
    w = 1 ∨ w = -1 ∨ w = δ ∨ w = -δ := by
  have hfac : (w - 1) * (w + 1) * ((w - δ) * (w + δ)) = 0 := by
    calc
      (w - 1) * (w + 1) * ((w - δ) * (w + δ)) = (w ^ 2 - 1) * (w ^ 2 - δ ^ 2) := by ring
      _ = (w ^ 2 - 1) * (w ^ 2 - (-1)) := by rw [hδ]
      _ = w ^ 4 - 1 := by ring
      _ = 1 - 1 := by rw [hw]
      _ = 0 := sub_self 1
  rcases mul_eq_zero.mp hfac with h | h
  · rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inl (sub_eq_zero.mp h')
    · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h'))
  · rcases mul_eq_zero.mp h with h' | h'
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h')))
    · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left h')))

end CharThreeAlgebraHelpers

section QuadraticParametrization

private lemma exists_xi_of_sol {n : ℕ} (hn : n % 4 = 3)
    (φ : GaloisField 3 n →ₐ[ZMod 3] GaloisField 3 (2 * n))
    {b x : GaloisField 3 n} (hb : b ≠ 0) (hx0 : x ≠ 0) (hxm1 : x ≠ -1)
    (hdiff : (x + 1) ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) +
      x ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) = b) :
    let m := (n + 1) / 4
    let d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
    let k := (3 ^ m + 1) / 2
    ∃ ξ : GaloisField 3 (2 * n),
      ξ ≠ 0 ∧ ξ ≠ 1 ∧ ξ ≠ -1 ∧
      φ (x ^ d) = φ b * (ξ + ξ⁻¹ - 1) ∧
      ξ ^ (3 ^ n + 1) = 1 ∧
      (chi3 n (x + 1) = chi3 n x →
        (ξ ^ quarticE1 m) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ quarticE1 m) + 1 = 0) ∧
      (chi3 n (x + 1) ≠ chi3 n x →
        (ξ ^ quarticE2 m) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ quarticE2 m) + 1 = 0) := by
  obtain ⟨_, _, _, hn_ne⟩ := quartic_m_spec hn
  obtain ⟨_, hd_even⟩ := quartic_d_spec hn
  obtain ⟨h2k, _⟩ := quartic_k_spec hn
  have hkd_eq := quartic_kd_eq hn
  have hkd_even := quartic_even_kd hn
  set m := (n + 1) / 4
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  set k := (3 ^ m + 1) / 2
  have hx1_ne : x + 1 ≠ 0 := fun h ↦ hxm1 (eq_neg_of_add_eq_zero_left h)
  let u : GaloisField 3 n := x ^ d
  let v : GaloisField 3 n := (x + 1) ^ d
  have hu0 : u ≠ 0 := pow_ne_zero d hx0
  have hv0 : v ≠ 0 := pow_ne_zero d hx1_ne
  let r : GaloisField 3 n := u / b
  have hr0 : r ≠ 0 := div_ne_zero hu0 hb
  have hr1 : r ≠ 1 := by
    intro h
    have hub : u = b := (div_eq_one_iff_eq hb).mp h
    have hvz : v = 0 := by
      calc
        v = (v + u) - u := by ring
        _ = b - b := by rw [hdiff, hub]
        _ = 0 := sub_self b
    exact hv0 hvz
  let s : GaloisField 3 (2 * n) := φ r + 1
  have hs_sq_eq : s ^ 2 - 1 = φ (r ^ 2 + 2 * r) := by
    simp only [s, map_add, map_pow, map_mul, map_ofNat]
    ring
  have hs_sq : IsSquare (s ^ 2 - 1) := by
    rw [hs_sq_eq]
    exact GaloisField.isSquare_ringHom_two_mul hn_ne.bot_lt φ.toRingHom (r ^ 2 + 2 * r)
  let w : GaloisField 3 (2 * n) := FiniteField.fieldSqrt (s ^ 2 - 1)
  have hw2 : w ^ 2 = s ^ 2 - 1 := FiniteField.fieldSqrt_sq hs_sq
  let ξ : GaloisField 3 (2 * n) := -s - w
  have h3E : (3 : GaloisField 3 (2 * n)) = 0 := CharP.cast_eq_zero (GaloisField 3 (2 * n)) 3
  have hquad_ξ : ξ ^ 2 - s * ξ + 1 = 0 := by
    calc
      ξ ^ 2 - s * ξ + 1 = 3 * s ^ 2 + 3 * s * w + (w ^ 2 - (s ^ 2 - 1)) := by
        dsimp [ξ]
        ring
      _ = 0 * s ^ 2 + 0 * s * w + 0 := by rw [h3E, hw2, sub_self]
      _ = 0 := by ring
  have hξ0 : ξ ≠ 0 := by
    intro hξ
    rw [hξ] at hquad_ξ
    have h10 : (1 : GaloisField 3 (2 * n)) = 0 := by simp at hquad_ξ
    exact one_ne_zero h10
  have hξ1 : ξ ≠ 1 := by
    intro hξ
    rw [hξ] at hquad_ξ
    have h1r : (1 : GaloisField 3 (2 * n)) - φ r = 0 := by
      calc
        (1 : GaloisField 3 (2 * n)) - φ r = 1 ^ 2 - (φ r + 1) * 1 + 1 := by ring
        _ = 0 := hquad_ξ
    have hfr : φ r = φ 1 := by rw [map_one]; exact (sub_eq_zero.mp h1r).symm
    exact hr1 (φ.injective hfr)
  have hξm1 : ξ ≠ -1 := by
    intro hξ
    rw [hξ] at hquad_ξ
    have hfr0 : φ r = φ 0 := by
      rw [map_zero]
      calc
        φ r = (-1) ^ 2 - (φ r + 1) * (-1) + 1 - 3 := by ring
        _ = 0 - 0 := by rw [hquad_ξ, h3E]
        _ = 0 := sub_zero 0
    exact hr0 (φ.injective hfr0)
  have hfr_mul : φ r * ξ = (ξ + 1) ^ 2 := by
    calc
      φ r * ξ = (ξ + 1) ^ 2 - (ξ ^ 2 - (φ r + 1) * ξ + 1) - 3 * ξ := by ring
      _ = (ξ + 1) ^ 2 - 0 - 0 * ξ := by rw [hquad_ξ, h3E]
      _ = (ξ + 1) ^ 2 := by ring
  have hfr_eq : φ r = (ξ + 1) ^ 2 / ξ := eq_div_of_mul_eq hξ0 hfr_mul
  have hfr_inv : φ r = ξ + ξ⁻¹ - 1 := by
    rw [hfr_eq]
    field_simp [hξ0]
    calc
      (ξ + 1) ^ 2 = ξ ^ 2 + 1 - ξ + 3 * ξ := by ring
      _ = ξ ^ 2 + 1 - ξ + 0 * ξ := by rw [h3E]
      _ = ξ ^ 2 + 1 - ξ := by ring
  have hfb0 : φ b ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr hb
  have hub : u = b * r := (mul_div_cancel₀ u hb).symm
  have hu_eq : φ u = φ b * (ξ + 1) ^ 2 / ξ := by
    rw [hub, map_mul, hfr_eq, mul_div_assoc]
  have hu_inv : φ u = φ b * (ξ + ξ⁻¹ - 1) := by
    rw [hub, map_mul, hfr_inv]
  have hv_eq : φ v = - φ b * (ξ - 1) ^ 2 / ξ := by
    have hvb : v = b - u := eq_sub_of_add_eq hdiff
    rw [hvb, map_sub, hu_eq]
    field_simp [hξ0]
    calc
      ξ - (ξ + 1) ^ 2 = - (ξ - 1) ^ 2 - 3 * ξ := by ring
      _ = - (ξ - 1) ^ 2 - 0 * ξ := by rw [h3E]
      _ = - (ξ - 1) ^ 2 := by ring
  have huk : u ^ k = chi3 n x * x := by
    dsimp [u, chi3]
    rw [← pow_mul, mul_comm d k]
    exact pow_three_mul_quadPow_add_one hn_ne hkd_eq x
  have hvk : v ^ k = chi3 n (x + 1) * (x + 1) := by
    dsimp [v, chi3]
    rw [← pow_mul, mul_comm d k]
    exact pow_three_mul_quadPow_add_one hn_ne hkd_eq (x + 1)
  have hord : ξ ^ (3 ^ n + 1) = 1 := by
    have hchi_x_pow : chi3 n x ^ d = 1 := by
      dsimp [chi3]
      rcases quadPow_dichotomy hn_ne hx0 with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1, hd_even.neg_one_pow]
    have hchi_x1_pow : chi3 n (x + 1) ^ d = 1 := by
      dsimp [chi3]
      rcases quadPow_dichotomy hn_ne hx1_ne with h1 | hm1
      · rw [h1, one_pow]
      · rw [hm1, hd_even.neg_one_pow]
    have hukd : u ^ (k * d) = u := by
      rw [pow_mul, huk, mul_pow, hchi_x_pow, one_mul]
    have hvkd : v ^ (k * d) = v := by
      rw [pow_mul, hvk, mul_pow, hchi_x1_pow, one_mul]
    have hfukd : φ u ^ (k * d) = φ u := by rw [← map_pow, hukd]
    have hfvkd : φ v ^ (k * d) = φ v := by rw [← map_pow, hvkd]
    let w₀ : GaloisField 3 (2 * n) := (ξ + 1) / (ξ - 1)
    have hξp1 : ξ + 1 ≠ 0 := fun h ↦ hξm1 (eq_neg_of_add_eq_zero_left h)
    have hξm1' : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ1
    have hw₀ : w₀ ≠ 0 := div_ne_zero hξp1 hξm1'
    have huv_div : φ u / φ v = - (w₀ ^ 2) := by
      rw [hu_eq, hv_eq]
      dsimp [w₀]
      field_simp [hfb0, hξ0, hξm1']
    have heven3n : 2 ∣ 3 ^ n - 1 := by
      have hmod : 3 ^ n % 2 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    have hexp : 2 * (k * d) = 3 * (3 ^ n - 1) + 2 := by
      have h2q : 2 * ((3 ^ n - 1) / 2) = 3 ^ n - 1 := Nat.mul_div_cancel' heven3n
      omega
    have hw₀_pow : w₀ ^ (3 * (3 ^ n - 1)) * w₀ ^ 2 = (-1) * w₀ ^ 2 := by
      calc
        w₀ ^ (3 * (3 ^ n - 1)) * w₀ ^ 2 = w₀ ^ (3 * (3 ^ n - 1) + 2) :=
          (pow_add w₀ _ 2).symm
        _ = (w₀ ^ 2) ^ (k * d) := by rw [← hexp, pow_mul]
        _ = (- (w₀ ^ 2)) ^ (k * d) := by
          rw [neg_eq_neg_one_mul (w₀ ^ 2), mul_pow, hkd_even.neg_one_pow, one_mul]
        _ = (φ u / φ v) ^ (k * d) := by rw [huv_div]
        _ = φ u ^ (k * d) / φ v ^ (k * d) := div_pow _ _ _
        _ = φ u / φ v := by rw [hfukd, hfvkd]
        _ = (-1) * w₀ ^ 2 := by rw [huv_div, neg_one_mul]
    have hw₀_cube : (w₀ ^ (3 ^ n - 1)) ^ 3 = -1 := by
      rw [← pow_mul, mul_comm (3 ^ n - 1) 3]
      exact mul_right_cancel₀ (pow_ne_zero 2 hw₀) hw₀_pow
    have hw₀_sub : w₀ ^ (3 ^ n - 1) = -1 := char3_cube_eq_neg_one hw₀_cube
    have hw₀_3n : w₀ ^ (3 ^ n) = - w₀ := by
      have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
      calc
        w₀ ^ (3 ^ n) = w₀ ^ (3 ^ n - 1 + 1) := by rw [Nat.sub_add_cancel h1]
        _ = w₀ ^ (3 ^ n - 1) * w₀ := pow_succ w₀ (3 ^ n - 1)
        _ = (-1) * w₀ := by rw [hw₀_sub]
        _ = - w₀ := neg_one_mul w₀
    have hξ3n_ne : ξ ^ (3 ^ n) - 1 ≠ 0 := by
      intro h
      have hpow0 : (ξ - 1) ^ (3 ^ n) = 0 := by
        rw [char3_sub_pow_three_pow ξ 1 n, one_pow, h]
      exact hξm1' (eq_zero_of_pow_eq_zero hpow0)
    have hfrob_div : (ξ ^ (3 ^ n) + 1) / (ξ ^ (3 ^ n) - 1) = (-(ξ + 1)) / (ξ - 1) := by
      rw [neg_div]
      calc
        (ξ ^ (3 ^ n) + 1) / (ξ ^ (3 ^ n) - 1) =
            (ξ + 1) ^ (3 ^ n) / (ξ - 1) ^ (3 ^ n) := by
          rw [add_pow_char_pow ξ 1 3 n, char3_sub_pow_three_pow ξ 1 n, one_pow]
        _ = w₀ ^ (3 ^ n) := (div_pow _ _ _).symm
        _ = - ((ξ + 1) / (ξ - 1)) := hw₀_3n
    have hcross : (ξ ^ (3 ^ n) + 1) * (ξ - 1) = (-(ξ + 1)) * (ξ ^ (3 ^ n) - 1) :=
      (div_eq_div_iff hξ3n_ne hξm1').mp hfrob_div
    have h2mul : (2 : GaloisField 3 (2 * n)) * ξ ^ (3 ^ n + 1) = 2 * 1 := by
      calc
        (2 : GaloisField 3 (2 * n)) * ξ ^ (3 ^ n + 1) =
            (ξ ^ (3 ^ n) + 1) * (ξ - 1) + (ξ + 1) * (ξ ^ (3 ^ n) - 1) + 2 := by
          rw [pow_succ']
          ring
        _ = 0 + 2 := by rw [hcross]; ring
        _ = 2 * 1 := by ring
    exact mul_left_cancel₀ char3_two_ne_zero h2mul
  have hfu_k : φ u ^ k = φ b ^ k * (ξ + 1) ^ (3 ^ m + 1) / ξ ^ k := by
    rw [hu_eq, div_pow, mul_pow, ← pow_mul, h2k]
  have hfv_k :
      φ v ^ k = (-1 : GaloisField 3 (2 * n)) ^ k * φ b ^ k * (ξ - 1) ^ (3 ^ m + 1) / ξ ^ k := by
    calc
      φ v ^ k = ((-1 : GaloisField 3 (2 * n)) * φ b * (ξ - 1) ^ 2) ^ k / ξ ^ k := by
        rw [hv_eq, div_pow, neg_mul (φ b) ((ξ - 1) ^ 2),
          neg_eq_neg_one_mul (φ b * (ξ - 1) ^ 2), mul_assoc]
      _ = (-1 : GaloisField 3 (2 * n)) ^ k * φ b ^ k * ((ξ - 1) ^ 2) ^ k / ξ ^ k := by
        rw [mul_pow, mul_pow]
      _ = (-1 : GaloisField 3 (2 * n)) ^ k * φ b ^ k * (ξ - 1) ^ (3 ^ m + 1) / ξ ^ k := by
        rw [← pow_mul, h2k]
  have hfbk : φ b ^ k ≠ 0 := pow_ne_zero k hfb0
  have hξk : ξ ^ k ≠ 0 := pow_ne_zero k hξ0
  refine ⟨ξ, hξ0, hξ1, hξm1, hu_inv, hord, ?_, ?_⟩
  · intro hchi
    have hdiffF : v ^ k - u ^ k = chi3 n x := by
      rw [hvk, huk, hchi]
      ring
    have hdiffE : φ v ^ k - φ u ^ k = φ (chi3 n x) := by
      rw [← map_pow, ← map_pow, ← map_sub, hdiffF]
    have hpoly : (-1 : GaloisField 3 (2 * n)) ^ k * (ξ - 1) ^ (3 ^ m + 1) - (ξ + 1) ^ (3 ^ m + 1) =
        φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k := by
      calc
        (-1 : GaloisField 3 (2 * n)) ^ k * (ξ - 1) ^ (3 ^ m + 1) - (ξ + 1) ^ (3 ^ m + 1) =
            (φ v ^ k - φ u ^ k) * ((φ b)⁻¹ ^ k * ξ ^ k) := by
          rw [hfv_k, hfu_k, inv_pow]
          field_simp [hfbk, hξk]
        _ = φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k := by rw [hdiffE]; ring
    rw [char3_case1_lhs] at hpoly
    by_cases hk : Even k
    · rw [ite_eq_left hk] at hpoly
      have he1_eq : quarticE1 m = (3 ^ m - 1) / 2 := ite_eq_left hk
      rw [he1_eq]
      set e₁ := (3 ^ m - 1) / 2
      have h2e1 : e₁ * 2 + 1 = 3 ^ m := by omega
      have he1k : e₁ + 1 = k := by omega
      have hmul_ξ : ξ * ((ξ ^ e₁) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ e₁) + 1) = 0 := by
        have hp1 : ξ * (ξ ^ e₁) ^ 2 = ξ ^ (3 ^ m) := by
          rw [← pow_mul, ← pow_succ', h2e1]
        have hp2 : ξ * (ξ ^ e₁) = ξ ^ k := by
          rw [← pow_succ', he1k]
        calc
          ξ * ((ξ ^ e₁) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ e₁) + 1) =
              ξ * (ξ ^ e₁) ^ 2 + ξ - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ * ξ ^ e₁) := by ring
          _ = (ξ ^ (3 ^ m) + ξ) - φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k := by rw [hp1, hp2]
          _ = 0 := sub_eq_zero.mpr hpoly
      exact (mul_eq_zero.mp hmul_ξ).resolve_left hξ0
    · rw [ite_eq_right hk] at hpoly
      have he1_eq : quarticE1 m = k := ite_eq_right hk
      rw [he1_eq, ← pow_mul, mul_comm k 2, h2k]
      linear_combination hpoly
  · intro hchi
    have hchi_neg : chi3 n (x + 1) = - chi3 n x := by
      dsimp [chi3] at hchi ⊢
      rcases quadPow_dichotomy hn_ne hx0 with hx | hx <;>
        rcases quadPow_dichotomy hn_ne hx1_ne with hx1 | hx1
      · exact False.elim (hchi (hx1.trans hx.symm))
      · rw [hx1, hx]
      · rw [hx1, hx, neg_neg]
      · exact False.elim (hchi (hx1.trans hx.symm))
    have hsumF : v ^ k + u ^ k = - chi3 n x := by
      rw [hvk, huk, hchi_neg]
      ring
    have hsumE : φ v ^ k + φ u ^ k = - φ (chi3 n x) := by
      rw [← map_pow, ← map_pow, ← map_add, hsumF, map_neg]
    have hpoly : (-1 : GaloisField 3 (2 * n)) ^ k * (ξ - 1) ^ (3 ^ m + 1) + (ξ + 1) ^ (3 ^ m + 1) =
        - (φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k) := by
      calc
        (-1 : GaloisField 3 (2 * n)) ^ k * (ξ - 1) ^ (3 ^ m + 1) + (ξ + 1) ^ (3 ^ m + 1) =
            (φ v ^ k + φ u ^ k) * ((φ b)⁻¹ ^ k * ξ ^ k) := by
          rw [hfv_k, hfu_k, inv_pow]
          field_simp [hfbk, hξk]
        _ = - (φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k) := by rw [hsumE]; ring
    rw [char3_case2_lhs] at hpoly
    by_cases hk : Even k
    · rw [ite_eq_left hk] at hpoly
      have he2_eq : quarticE2 m = k := ite_eq_left hk
      rw [he2_eq, ← pow_mul, mul_comm k 2, h2k]
      linear_combination -hpoly
    · rw [ite_eq_right hk] at hpoly
      have he2_eq : quarticE2 m = (3 ^ m - 1) / 2 := ite_eq_right hk
      rw [he2_eq]
      set e₂ := (3 ^ m - 1) / 2
      have h2e2 : e₂ * 2 + 1 = 3 ^ m := by omega
      have he2k : e₂ + 1 = k := by omega
      have hmul_ξ : ξ * ((ξ ^ e₂) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ e₂) + 1) = 0 := by
        have hp1 : ξ * (ξ ^ e₂) ^ 2 = ξ ^ (3 ^ m) := by
          rw [← pow_mul, ← pow_succ', h2e2]
        have hp2 : ξ * (ξ ^ e₂) = ξ ^ k := by
          rw [← pow_succ', he2k]
        calc
          ξ * ((ξ ^ e₂) ^ 2 - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ ^ e₂) + 1) =
              ξ * (ξ ^ e₂) ^ 2 + ξ - φ (chi3 n x) * (φ b)⁻¹ ^ k * (ξ * ξ ^ e₂) := by ring
          _ = (ξ ^ (3 ^ m) + ξ) - φ (chi3 n x) * (φ b)⁻¹ ^ k * ξ ^ k := by rw [hp1, hp2]
          _ = 0 := by linear_combination -hpoly
      exact (mul_eq_zero.mp hmul_ξ).resolve_left hξ0

end QuadraticParametrization

section FiberBounds

private lemma quartic_case1_sign_le_one {n : ℕ} (hn : n % 4 = 3)
    (φ : GaloisField 3 n →ₐ[ZMod 3] GaloisField 3 (2 * n))
    (b ε : GaloisField 3 n) (hb : b ≠ 0) :
    let m := (n + 1) / 4
    let d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
    Nat.card {x : GaloisField 3 n //
      x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b ∧ chi3 n (x + 1) = chi3 n x ∧ chi3 n x = ε} ≤ 1 := by
  obtain ⟨_, _, _, hn_ne⟩ := quartic_m_spec hn
  obtain ⟨hd_pos, _⟩ := quartic_d_spec hn
  have hgcd_d : Nat.gcd ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))
      (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
    rw [GaloisField.card 3 n hn_ne, quartic_gcd_d hn]
  refine card_subtype_le_one fun x₁ x₂ hx₁ hx₂ ↦ ?_
  rcases hx₁ with ⟨hx₁0, hx₁m1, hdiff₁, hchi₁, hε₁⟩
  rcases hx₂ with ⟨hx₂0, hx₂m1, hdiff₂, hchi₂, hε₂⟩
  obtain ⟨ξ₁, hξ₁0, _, _, hu₁, hord₁, hquad₁, _⟩ :=
    exists_xi_of_sol hn φ hb hx₁0 hx₁m1 hdiff₁
  obtain ⟨ξ₂, hξ₂0, _, _, hu₂, hord₂, hquad₂, _⟩ :=
    exists_xi_of_sol hn φ hb hx₂0 hx₂m1 hdiff₂
  have hq₁ := hquad₁ hchi₁
  have hq₂ := hquad₂ hchi₂
  rw [hε₁] at hq₁
  rw [hε₂] at hq₂
  set e₁ := quarticE1 ((n + 1) / 4)
  have he1_dvd : Nat.gcd e₁ (3 ^ n + 1) ∣ 1 := (quartic_e1_spec hn).2.1
  have hsum_xi : ξ₂ + ξ₂⁻¹ = ξ₁ + ξ₁⁻¹ := by
    rcases quad_unit_roots hq₁ hq₂ with ht | ht
    · have hdiv_e1 : (ξ₂ / ξ₁) ^ e₁ = 1 := by
        rw [div_pow, ht, div_self (pow_ne_zero e₁ hξ₁0)]
      have hdiv_ord : (ξ₂ / ξ₁) ^ (3 ^ n + 1) = 1 := by
        rw [div_pow, hord₂, hord₁, div_one]
      have hdiv_eq : (ξ₂ / ξ₁) ^ 1 = 1 :=
        pow_eq_one_of_dvd_gcd (div_ne_zero hξ₂0 hξ₁0) hdiv_e1 hdiv_ord he1_dvd
      rw [pow_one] at hdiv_eq
      rw [(div_eq_one_iff_eq hξ₁0).mp hdiv_eq]
    · have hmul_e1 : (ξ₂ * ξ₁) ^ e₁ = 1 := by
        rw [mul_pow, ht, inv_mul_cancel₀ (pow_ne_zero e₁ hξ₁0)]
      have hmul_ord : (ξ₂ * ξ₁) ^ (3 ^ n + 1) = 1 := by
        rw [mul_pow, hord₂, hord₁, mul_one]
      have hmul_eq : (ξ₂ * ξ₁) ^ 1 = 1 :=
        pow_eq_one_of_dvd_gcd (mul_ne_zero hξ₂0 hξ₁0) hmul_e1 hmul_ord he1_dvd
      rw [pow_one] at hmul_eq
      have hxi2 : ξ₂ = ξ₁⁻¹ := eq_inv_of_mul_eq_one_left hmul_eq
      rw [hxi2, inv_inv, add_comm]
  have hpow_eq : x₁ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) =
      x₂ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) := by
    apply φ.injective
    change φ (x₁ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))) =
      φ (x₂ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)))
    rw [hu₁, hu₂, hsum_xi]
  exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff₁.trans hdiff₂.symm) hpow_eq

private lemma quartic_case2_anti_inv_false {n : ℕ} (hn : n % 4 = 3)
    (φ : GaloisField 3 n →ₐ[ZMod 3] GaloisField 3 (2 * n))
    {δ ξ₁ ξ₂ : GaloisField 3 (2 * n)} (hδ : δ ^ 2 = -1) (hξ₁0 : ξ₁ ≠ 0)
    {b x₁ x₂ : GaloisField 3 n} (hx₁0 : x₁ ≠ 0) (hx₂0 : x₂ ≠ 0)
    (hu₁ : φ (x₁ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))) =
      φ b * (ξ₁ + ξ₁⁻¹ - 1))
    (hu₂ : φ (x₂ ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))) =
      φ b * (ξ₂ + ξ₂⁻¹ - 1))
    (hrel : ξ₂ + ξ₂⁻¹ = δ * ξ₁ + (δ * ξ₁)⁻¹ ∨
      ξ₂ + ξ₂⁻¹ = (-δ * ξ₁) + (-δ * ξ₁)⁻¹) :
    False := by
  obtain ⟨_, _, hn_odd, _⟩ := quartic_m_spec hn
  obtain ⟨_, hd_even⟩ := quartic_d_spec hn
  set d := (3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)
  have hδ0 : δ ≠ 0 := by
    intro h
    rw [h] at hδ
    have h01 : (0 : GaloisField 3 (2 * n)) = -1 := by simp at hδ
    exact neg_ne_zero.mpr one_ne_zero h01.symm
  have h3E : (3 : GaloisField 3 (2 * n)) = 0 := CharP.cast_eq_zero (GaloisField 3 (2 * n)) 3
  have hsum_sq : (ξ₂ + ξ₂⁻¹) ^ 2 + (ξ₁ + ξ₁⁻¹) ^ 2 = 1 := by
    have hsq2 : (ξ₂ + ξ₂⁻¹) ^ 2 = (δ * ξ₁ + (δ * ξ₁)⁻¹) ^ 2 := by
      rcases hrel with h | h <;> rw [h]
      rw [neg_mul, inv_neg, ← neg_add, neg_sq]
    rw [hsq2]
    field_simp [hδ0, hξ₁0]
    calc
      (δ ^ 2 * ξ₁ ^ 2 + 1) ^ 2 + δ ^ 2 * (ξ₁ ^ 2 + 1) ^ 2 =
          ((-1) * ξ₁ ^ 2 + 1) ^ 2 + (-1) * (ξ₁ ^ 2 + 1) ^ 2 := by rw [hδ]
      _ = (-1) * ξ₁ ^ 2 - 3 * ξ₁ ^ 2 := by ring
      _ = (-1) * ξ₁ ^ 2 - 0 * ξ₁ ^ 2 := by rw [h3E]
      _ = δ ^ 2 * ξ₁ ^ 2 := by rw [hδ]; ring
  let u₁ : GaloisField 3 n := x₁ ^ d
  let u₂ : GaloisField 3 n := x₂ ^ d
  have h3F : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
  have hphi_zero : φ ((u₁ + u₂ + b) ^ 2 + u₁ * u₂) = φ 0 := by
    have hidF : (u₁ + u₂ + b) ^ 2 + u₁ * u₂ = (u₁ + b) ^ 2 + (u₂ + b) ^ 2 - b ^ 2 := by
      calc
        (u₁ + u₂ + b) ^ 2 + u₁ * u₂ =
            ((u₁ + b) ^ 2 + (u₂ + b) ^ 2 - b ^ 2) + 3 * (u₁ * u₂) := by ring
        _ = ((u₁ + b) ^ 2 + (u₂ + b) ^ 2 - b ^ 2) + 0 * (u₁ * u₂) := by rw [h3F]
        _ = (u₁ + b) ^ 2 + (u₂ + b) ^ 2 - b ^ 2 := by ring
    rw [hidF, map_zero, map_sub, map_add, map_pow, map_pow, map_pow, map_add, map_add]
    change (φ (x₁ ^ d) + φ b) ^ 2 + (φ (x₂ ^ d) + φ b) ^ 2 - φ b ^ 2 = 0
    rw [hu₁, hu₂]
    calc
      (φ b * (ξ₁ + ξ₁⁻¹ - 1) + φ b) ^ 2 + (φ b * (ξ₂ + ξ₂⁻¹ - 1) + φ b) ^ 2 - φ b ^ 2 =
          φ b ^ 2 * ((ξ₂ + ξ₂⁻¹) ^ 2 + (ξ₁ + ξ₁⁻¹) ^ 2 - 1) := by ring
      _ = φ b ^ 2 * (1 - 1) := by rw [hsum_sq]
      _ = 0 := by ring
  have hzero : (u₁ + u₂ + b) ^ 2 + u₁ * u₂ = 0 := φ.injective hphi_zero
  rcases hd_even with ⟨d₀, hd₀⟩
  have hd_eq : d = 2 * d₀ := by omega
  let c : GaloisField 3 n := x₁ ^ d₀ * x₂ ^ d₀
  have hc0 : c ≠ 0 := mul_ne_zero (pow_ne_zero d₀ hx₁0) (pow_ne_zero d₀ hx₂0)
  have hu12 : u₁ * u₂ = c ^ 2 := by
    dsimp [u₁, u₂, c]
    rw [hd_eq, pow_mul, pow_mul]
    ring
  have hnum : (u₁ + u₂ + b) ^ 2 = - (c ^ 2) := by
    rw [← hu12]
    exact eq_neg_of_add_eq_zero_left hzero
  have hsq_neg1 : IsSquare (-1 : GaloisField 3 n) := by
    refine ⟨(u₁ + u₂ + b) / c, ?_⟩
    rw [← sq, div_pow, hnum, neg_div, div_self (pow_ne_zero 2 hc0)]
  exact not_isSquare_neg_one hn_odd hsq_neg1

private lemma quartic_case2_le_two {n : ℕ} (hn : n % 4 = 3)
    (φ : GaloisField 3 n →ₐ[ZMod 3] GaloisField 3 (2 * n))
    (δ : GaloisField 3 (2 * n)) (hδ : δ ^ 2 = -1)
    (b : GaloisField 3 n) (hb : b ≠ 0) :
    let m := (n + 1) / 4
    let d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
    Nat.card {x : GaloisField 3 n //
      x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b ∧ chi3 n (x + 1) ≠ chi3 n x} ≤ 2 := by
  classical
  obtain ⟨_, _, _, hn_ne⟩ := quartic_m_spec hn
  obtain ⟨hd_pos, hd_even⟩ := quartic_d_spec hn
  set m := (n + 1) / 4
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  let P : GaloisField 3 n → Prop := fun x ↦
    x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b ∧ chi3 n (x + 1) ≠ chi3 n x
  by_cases hempty : IsEmpty {x : GaloisField 3 n // P x}
  · simp
  · obtain ⟨x₁, hx₁⟩ := not_isEmpty_iff.mp hempty
    rcases hx₁ with ⟨hx₁0, hx₁m1, hdiff₁, hchi₁⟩
    obtain ⟨ξ₁, hξ₁0, _, _, hu₁, hord₁, _, hquad₁⟩ :=
      exists_xi_of_sol hn φ hb hx₁0 hx₁m1 hdiff₁
    have hq₁ := hquad₁ hchi₁
    have hgcd_d : Nat.gcd d (Nat.card (GaloisField 3 n) - 1) ∣ 2 := by
      rw [GaloisField.card 3 n hn_ne, quartic_gcd_d hn]
    let f : {x : GaloisField 3 n // P x} → Bool := fun x ↦ decide (x.1 = x₁)
    have hinj : Function.Injective f := by
      have hpair : ∀ x : GaloisField 3 n, P x → x = x₁ ∨ x = -x₁ - 1 := by
        rintro x ⟨hx0, hxm1, hdiff, hchi⟩
        obtain ⟨ξ, hξ0, _, _, hu, hord, _, hquad⟩ :=
          exists_xi_of_sol hn φ hb hx0 hxm1 hdiff
        have hq := hquad hchi
        have hε₁ : φ (chi3 n x₁) = 1 ∨ φ (chi3 n x₁) = -1 := by
          dsimp [chi3]
          rcases quadPow_dichotomy hn_ne hx₁0 with h | h <;> rw [h]
          · exact Or.inl (map_one φ)
          · exact Or.inr (by rw [map_neg, map_one])
        have hε : φ (chi3 n x) = 1 ∨ φ (chi3 n x) = -1 := by
          dsimp [chi3]
          rcases quadPow_dichotomy hn_ne hx0 with h | h <;> rw [h]
          · exact Or.inl (map_one φ)
          · exact Or.inr (by rw [map_neg, map_one])
        have hpow_root : (ξ / ξ₁) ^ 4 = 1 ∨ (ξ⁻¹ / ξ₁) ^ 4 = 1 := by
          have he2_dvd := quartic_e2_spec hn
          set e₂ := quarticE2 m
          rcases quad_pm_unit_roots hε₁ hε hq₁ hq with h | h
          · left
            have h2e2 : (ξ / ξ₁) ^ (2 * e₂) = 1 := by
              rw [pow_mul', div_pow]
              exact h
            have hord' : (ξ / ξ₁) ^ (3 ^ n + 1) = 1 := by
              rw [div_pow, hord, hord₁, div_one]
            exact pow_eq_one_of_dvd_gcd (div_ne_zero hξ0 hξ₁0) h2e2 hord' he2_dvd
          · right
            have h2e2 : (ξ⁻¹ / ξ₁) ^ (2 * e₂) = 1 := by
              have hbase : (ξ⁻¹ / ξ₁) ^ e₂ = (ξ ^ e₂ * ξ₁ ^ e₂)⁻¹ := by
                rw [div_pow, inv_pow, mul_inv_rev, mul_comm (ξ₁ ^ e₂)⁻¹, div_eq_mul_inv]
              rw [pow_mul', hbase, inv_pow, h, inv_one]
            have hord' : (ξ⁻¹ / ξ₁) ^ (3 ^ n + 1) = 1 := by
              rw [div_pow, inv_pow, hord, inv_one, hord₁, div_one]
            exact pow_eq_one_of_dvd_gcd (div_ne_zero (inv_ne_zero hξ0) hξ₁0) h2e2 hord' he2_dvd
        have hsum_cases : ξ + ξ⁻¹ = ξ₁ + ξ₁⁻¹ ∨ ξ + ξ⁻¹ = (-ξ₁) + (-ξ₁)⁻¹ := by
          rcases hpow_root with h | h
          · rcases fourth_root_dichotomy hδ h with hw | hw | hw | hw
            · left
              rw [(div_eq_one_iff_eq hξ₁0).mp hw]
            · right
              have hxi : ξ = -ξ₁ := by rw [div_eq_iff hξ₁0, neg_one_mul] at hw; exact hw
              rw [hxi]
            · exfalso
              have hxi : ξ = δ * ξ₁ := (div_eq_iff hξ₁0).mp hw
              exact quartic_case2_anti_inv_false hn φ hδ hξ₁0 hx₁0 hx0 hu₁ hu
                (Or.inl (by rw [hxi]))
            · exfalso
              have hxi : ξ = -δ * ξ₁ := (div_eq_iff hξ₁0).mp hw
              exact quartic_case2_anti_inv_false hn φ hδ hξ₁0 hx₁0 hx0 hu₁ hu
                (Or.inr (by rw [hxi]))
          · have hinv_sum : ξ + ξ⁻¹ = ξ⁻¹ + (ξ⁻¹)⁻¹ := by rw [inv_inv, add_comm]
            rw [hinv_sum]
            rcases fourth_root_dichotomy hδ h with hw | hw | hw | hw
            · left
              rw [(div_eq_one_iff_eq hξ₁0).mp hw]
            · right
              have hxi : ξ⁻¹ = -ξ₁ := by rw [div_eq_iff hξ₁0, neg_one_mul] at hw; exact hw
              rw [hxi]
            · exfalso
              have hxi : ξ⁻¹ = δ * ξ₁ := (div_eq_iff hξ₁0).mp hw
              exact quartic_case2_anti_inv_false hn φ hδ hξ₁0 hx₁0 hx0 hu₁
                (by rw [hinv_sum] at hu; exact hu) (Or.inl (by rw [hxi]))
            · exfalso
              have hxi : ξ⁻¹ = -δ * ξ₁ := (div_eq_iff hξ₁0).mp hw
              exact quartic_case2_anti_inv_false hn φ hδ hξ₁0 hx₁0 hx0 hu₁
                (by rw [hinv_sum] at hu; exact hu) (Or.inr (by rw [hxi]))
        rcases hsum_cases with h | h
        · left
          have hpow : x ^ d = x₁ ^ d := by
            apply φ.injective
            change φ (x ^ d) = φ (x₁ ^ d)
            rw [hu, hu₁, h]
          exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff.trans hdiff₁.symm) hpow
        · right
          have h3E : (3 : GaloisField 3 (2 * n)) = 0 :=
            CharP.cast_eq_zero (GaloisField 3 (2 * n)) 3
          have hneg_sum : (-ξ₁) + (-ξ₁)⁻¹ - 1 = 1 - (ξ₁ + ξ₁⁻¹ - 1) := by
            calc
              (-ξ₁) + (-ξ₁)⁻¹ - 1 = (1 - (ξ₁ + ξ₁⁻¹ - 1)) - 3 := by rw [inv_neg]; ring
              _ = (1 - (ξ₁ + ξ₁⁻¹ - 1)) - 0 := by rw [h3E]
              _ = 1 - (ξ₁ + ξ₁⁻¹ - 1) := sub_zero _
          have hpow : x ^ d = (-x₁ - 1) ^ d := by
            apply φ.injective
            change φ (x ^ d) = φ ((-x₁ - 1) ^ d)
            rw [hu, h, hneg_sum, mul_sub, mul_one, ← hu₁, ← map_sub]
            have hsub_eq : b - x₁ ^ d = (-x₁ - 1) ^ d := by
              have hneg_pow : (-x₁ - 1) ^ d = (x₁ + 1) ^ d := by
                rw [show -x₁ - 1 = -(x₁ + 1) by ring, hd_even.neg_pow]
              rw [hneg_pow]
              exact (eq_sub_of_add_eq hdiff₁).symm
            rw [hsub_eq]
          have hdiff_opp : ((-x₁ - 1) + 1) ^ d + (-x₁ - 1) ^ d = b := by
            rw [show (-x₁ - 1) + 1 = -x₁ by ring, show -x₁ - 1 = -(x₁ + 1) by ring]
            rw [hd_even.neg_pow, hd_even.neg_pow, add_comm]
            exact hdiff₁
          exact eq_of_negOneDiff_eq_of_pow_eq hd_pos hgcd_d (hdiff.trans hdiff_opp.symm) hpow
      intro a b' hab
      rcases hpair a.1 a.2 with ha | ha <;> rcases hpair b'.1 b'.2 with hb' | hb'
      · exact Subtype.ext (ha.trans hb'.symm)
      · have htrue : f a = true := decide_eq_true ha
        rw [hab] at htrue
        exact Subtype.ext (ha.trans (of_decide_eq_true htrue).symm)
      · have htrue : f b' = true := decide_eq_true hb'
        rw [← hab] at htrue
        exact Subtype.ext ((of_decide_eq_true htrue).trans hb'.symm)
      · exact Subtype.ext (ha.trans hb'.symm)
    have hle := Nat.card_le_card_of_injective f hinj
    simpa using hle

private lemma quartic_sharp_one_empty {n : ℕ} (hn : n % 4 = 3)
    (φ : GaloisField 3 n →ₐ[ZMod 3] GaloisField 3 (2 * n))
    (x : GaloisField 3 n) (hx0 : x ≠ 0) (hxm1 : x ≠ -1)
    (hdiff : (x + 1) ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) +
      x ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) = 1) :
    False := by
  obtain ⟨_, _, hn_odd, hn_ne⟩ := quartic_m_spec hn
  obtain ⟨_, hd_even⟩ := quartic_d_spec hn
  obtain ⟨ξ, hξ0, hξ1, hξm1, hu, hord, hquad1, hquad2⟩ :=
    exists_xi_of_sol hn φ one_ne_zero hx0 hxm1 hdiff
  set m := (n + 1) / 4
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  have hε : φ (chi3 n x) = 1 ∨ φ (chi3 n x) = -1 := by
    dsimp [chi3]
    rcases quadPow_dichotomy hn_ne hx0 with h | h <;> rw [h]
    · exact Or.inl (map_one φ)
    · exact Or.inr (by rw [map_neg, map_one])
  by_cases hchi : chi3 n (x + 1) = chi3 n x
  · have hq := hquad1 hchi
    rw [map_one, inv_one, one_pow, mul_one] at hq
    have ht2 : (ξ ^ quarticE1 m) ^ 2 = 1 := char3_quad_pm_one hε hq
    have h2e1 : ξ ^ (2 * quarticE1 m) = 1 := by
      rw [pow_mul']
      exact ht2
    have hxi2 : ξ ^ 2 = 1 :=
      pow_eq_one_of_dvd_gcd hξ0 h2e1 hord (quartic_e1_spec hn).2.2
    rcases sq_eq_one_iff.mp hxi2 with h | h
    · exact hξ1 h
    · exact hξm1 h
  · have hq := hquad2 hchi
    rw [map_one, inv_one, one_pow, mul_one] at hq
    have ht2 : (ξ ^ quarticE2 m) ^ 2 = 1 := char3_quad_pm_one hε hq
    have h2e2 : ξ ^ (2 * quarticE2 m) = 1 := by
      rw [pow_mul']
      exact ht2
    have hxi4 : ξ ^ 4 = 1 :=
      pow_eq_one_of_dvd_gcd hξ0 h2e2 hord (quartic_e2_spec hn)
    have hfac : (ξ ^ 2 - 1) * (ξ ^ 2 + 1) = 0 := by
      calc
        (ξ ^ 2 - 1) * (ξ ^ 2 + 1) = ξ ^ 4 - 1 := by ring
        _ = 1 - 1 := by rw [hxi4]
        _ = 0 := sub_self 1
    have hxi2_ne : ξ ^ 2 - 1 ≠ 0 := by
      intro h
      rcases sq_eq_one_iff.mp (sub_eq_zero.mp h) with h' | h'
      · exact hξ1 h'
      · exact hξm1 h'
    have hxi2 : ξ ^ 2 = -1 :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hxi2_ne)
    have hinv : ξ⁻¹ = -ξ := by
      apply inv_eq_of_mul_eq_one_left
      calc
        (-ξ) * ξ = - (ξ ^ 2) := by ring
        _ = - (-1) := by rw [hxi2]
        _ = 1 := neg_neg 1
    have hpow_neg1 : x ^ d = -1 := by
      apply φ.injective
      change φ (x ^ d) = φ (-1)
      rw [hu, hinv, add_neg_cancel, zero_sub, mul_neg_one, map_one, map_neg, map_one]
    rcases hd_even with ⟨d₀, hd₀⟩
    have hd_eq : d = 2 * d₀ := by omega
    have hsq_neg1 : IsSquare (-1 : GaloisField 3 n) := by
      refine ⟨x ^ d₀, ?_⟩
      rw [← sq, ← pow_mul, mul_comm d₀ 2, ← hd_eq, hpow_neg1]
    exact not_isSquare_neg_one hn_odd hsq_neg1

private lemma quartic_fiber_le_four {n : ℕ} (hn : n % 4 = 3) (b : GaloisField 3 n) :
    Nat.card {x : GaloisField 3 n //
      (x + 1) ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) +
        x ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1)) = b} ≤ 4 := by
  obtain ⟨_, _, hn_odd, hn_ne⟩ := quartic_m_spec hn
  obtain ⟨hd_pos, hd_even⟩ := quartic_d_spec hn
  set m := (n + 1) / 4
  set d := (3 ^ m - 1) * (3 ^ (2 * m) + 1)
  have hdvd : Module.finrank (ZMod 3) (GaloisField 3 n) ∣
      Module.finrank (ZMod 3) (GaloisField 3 (2 * n)) := by
    rw [GaloisField.finrank 3 hn_ne, GaloisField.finrank 3 (by omega)]
    exact ⟨2, mul_comm 2 n⟩
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd
  obtain ⟨δ, hδ_sq⟩ := GaloisField.isSquare_neg_natCast_two_mul 3 n hn_ne.bot_lt 1
  have hδ : δ ^ 2 = -1 := by
    rw [sq, ← hδ_sq]
    norm_num
  rcases eq_or_ne b 0 with rfl | hb0
  · have hempty : ∀ x : GaloisField 3 n, ¬ ((x + 1) ^ d + x ^ d = 0) := by
      intro x hdiff
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [zero_add, one_pow, zero_pow hd_pos.ne', add_zero] at hdiff
        exact one_ne_zero hdiff
      · rcases hd_even with ⟨d₀, hd₀⟩
        have hd_eq : d = d₀ * 2 := by omega
        have hxd0 : x ^ d₀ ≠ 0 := pow_ne_zero d₀ hx0
        have hsum0 : (x + 1) ^ (d₀ * 2) + x ^ (d₀ * 2) = 0 := by
          simpa [d, hd_eq] using hdiff
        rw [pow_mul, pow_mul] at hsum0
        have hnum : ((x + 1) ^ d₀) ^ 2 = - ((x ^ d₀) ^ 2) := eq_neg_of_add_eq_zero_left hsum0
        have hsq_neg1 : IsSquare (-1 : GaloisField 3 n) := by
          refine ⟨(x + 1) ^ d₀ / x ^ d₀, ?_⟩
          rw [← sq, div_pow, hnum, neg_div, div_self (pow_ne_zero 2 hxd0)]
        exact not_isSquare_neg_one hn_odd hsq_neg1
    rw [card_subtype_eq_zero hempty]
    exact Nat.zero_le 4
  · rcases eq_or_ne b 1 with rfl | hb1
    · have hempty : ∀ x : GaloisField 3 n, ¬ (x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = 1) := by
        rintro x ⟨hx0, hxm1, hdiff⟩
        exact quartic_sharp_one_empty hn φ x hx0 hxm1 hdiff
      have hle := card_negOneDiff_le_of_even_one n d
      rw [card_subtype_eq_zero hempty, zero_add] at hle
      omega
    · let S_sharp : GaloisField 3 n → Prop := fun x ↦ x ≠ 0 ∧ x ≠ -1 ∧ (x + 1) ^ d + x ^ d = b
      have hle_sharp : Nat.card {x : GaloisField 3 n // (x + 1) ^ d + x ^ d = b} ≤
          Nat.card {x : GaloisField 3 n // S_sharp x} :=
        card_negOneDiff_le_of_even_ne_one hd_pos hd_even hb1
      have hsplit := card_subtype_split (GaloisField 3 n) S_sharp
        (fun x ↦ chi3 n (x + 1) = chi3 n x)
      have hsplit1 := card_subtype_split (GaloisField 3 n)
        (fun x ↦ S_sharp x ∧ chi3 n (x + 1) = chi3 n x) (fun x ↦ chi3 n x = 1)
      have hc1_pos : Nat.card {x : GaloisField 3 n //
          (S_sharp x ∧ chi3 n (x + 1) = chi3 n x) ∧ chi3 n x = 1} ≤ 1 := by
        refine le_trans (card_subtype_mono ?_) (quartic_case1_sign_le_one hn φ b 1 hb0)
        rintro x ⟨⟨⟨hx0, hxm1, hdiff⟩, hchi⟩, h1⟩
        exact ⟨hx0, hxm1, hdiff, hchi, h1⟩
      have hc1_neg : Nat.card {x : GaloisField 3 n //
          (S_sharp x ∧ chi3 n (x + 1) = chi3 n x) ∧ ¬ (chi3 n x = 1)} ≤ 1 := by
        refine le_trans (card_subtype_mono ?_) (quartic_case1_sign_le_one hn φ b (-1) hb0)
        rintro x ⟨⟨⟨hx0, hxm1, hdiff⟩, hchi⟩, hne1⟩
        exact ⟨hx0, hxm1, hdiff, hchi, (quadPow_dichotomy hn_ne hx0).resolve_left hne1⟩
      have hc2 : Nat.card {x : GaloisField 3 n //
          S_sharp x ∧ ¬ (chi3 n (x + 1) = chi3 n x)} ≤ 2 := by
        refine le_trans (card_subtype_mono ?_) (quartic_case2_le_two hn φ δ hδ b hb0)
        rintro x ⟨⟨hx0, hxm1, hdiff⟩, hchi⟩
        exact ⟨hx0, hxm1, hdiff, hchi⟩
      omega

end FiberBounds

section MainTheorems

/-- For any positive integer `n` with `n % 4 = 3` and `m = (n + 1) / 4`, the power function
$x \mapsto x^{(3^m - 1)(3^{2m} + 1)}$ over $\mathrm{GF}(3^n)$ has $(-1)$-differential uniformity
at most `4`. -/
theorem neg_one_cDiffUniformity_quartic_pow_le_four {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))) (-1) ≤ 4 := by
  have hn_pos : 0 < n := by omega
  have hgcd : Nat.gcd ((3 ^ ((n + 1) / 4) - 1) * (3 ^ (2 * ((n + 1) / 4)) + 1))
      (3 ^ n - 1) ≤ 4 := by
    rw [quartic_gcd_d hn]
    decide
  exact cDiffUniformity_neg_one_pow_le hn_pos hgcd (quartic_fiber_le_four hn)

/-- Equivalent form of the quartic-type bound over $\mathrm{GF}(3^n)$ (`n % 4 = 3`) with
exponent `(3 ^ ((n + 1) / 4) - 1) * (3 ^ ((n + 1) / 2) + 1)`. -/
theorem neg_one_cDiffUniformity_quartic_pow_le_four' {n : ℕ} (hn : n % 4 = 3) :
    FiniteField.cDiffUniformity (GaloisField 3 n)
      (fun x ↦ x ^ ((3 ^ ((n + 1) / 4) - 1) * (3 ^ ((n + 1) / 2) + 1))) (-1) ≤ 4 := by
  have hexp : 2 * ((n + 1) / 4) = (n + 1) / 2 := by omega
  simpa only [← hexp] using neg_one_cDiffUniformity_quartic_pow_le_four hn

/-- Concrete instantiation of the quartic-type bound on `GaloisField 3 7` (order `2187`). -/
theorem neg_one_cDiffUniformity_quartic_pow_seven_le_four :
    FiniteField.cDiffUniformity (GaloisField 3 7)
      (fun x ↦ x ^ ((3 ^ ((7 + 1) / 4) - 1) * (3 ^ (2 * ((7 + 1) / 4)) + 1))) (-1) ≤ 4 :=
  neg_one_cDiffUniformity_quartic_pow_le_four (by decide)

end MainTheorems

end Papers.arxiv_2101_10543
