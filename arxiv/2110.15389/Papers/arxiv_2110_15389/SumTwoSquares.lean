module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pérez Maletzki, "Ley de Reciprocidad
   Cuadr\'atica y aplicaciones", arXiv:2110.15389 (v1), https://arxiv.org/abs/2110.15389.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Papers.arxiv_2110_15389.Reciprocity

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integers Representable as a Sum of Two Squares

Formalization of Section 3.1 ("Enteros que son suma de dos cuadrados") of Mario Pérez Maletzki,
*Ley de Reciprocidad Cuadrática y aplicaciones* (`arXiv:2110.15389v1`):
the Brahmagupta–Fibonacci identity, Fermat's theorem characterizing odd primes expressible as
a sum of two squares ($p \equiv 1 \pmod 4$) proved via the first supplementary law
(`\label{-1 res}`) and Thue's pigeonhole argument, the squarefree-times-square
decomposition of positive natural numbers, the characterization of positive natural numbers
expressible as a sum of two squares, and the worked numerical examples $123456789$ and
$987654321$.

## Main declarations

* `Papers.«arxiv-2110.15389».brahmagupta_fibonacci`: the identity
  $(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2$ over $\mathbb{Z}$ and the closure
  of sums of two squares in $\mathbb{N}$ under multiplication.
* `Papers.«arxiv-2110.15389».odd_prime_isSumTwoSq_iff`: Fermat's two-squares theorem for an
  odd prime $p$ (`\label{primo}`), $(\exists a b : \mathbb{N}, a^2 + b^2 = p) \leftrightarrow
  p \equiv 1 \pmod 4$.
* `Papers.«arxiv-2110.15389».exists_squarefree_mul_sq`: every positive natural number $n$
  factors as $n = n_1 n_2^2$ with $n_1$ squarefree.
* `Papers.«arxiv-2110.15389».isSumTwoSq_iff_of_squarefree_mul_sq`: a positive natural number
  $n = n_1 n_2^2$ with $n_1$ squarefree is a sum of two squares if and only if $n_1$ has no
  prime factor $p \equiv 3 \pmod 4$.
* `Papers.«arxiv-2110.15389».not_isSumTwoSq_123456789` and
  `Papers.«arxiv-2110.15389».isSumTwoSq_987654321`: worked GAP examples from Section 3.1.

## Source correspondence

* Brahmagupta–Fibonacci identity, `main.tex:415`: `brahmagupta_fibonacci`,
  `nat_isSumTwoSq_mul`
* Theorem (`\label{primo}`), `main.tex:419-434`: `odd_prime_isSumTwoSq_iff`
* Fundamental Theorem of Arithmetic decomposition, `main.tex:436-437`:
  `exists_squarefree_mul_sq`
* Theorem, `main.tex:439-455`: `isSumTwoSq_iff_of_squarefree_mul_sq`
* Examples, `main.tex:456-485`: `not_isSumTwoSq_123456789`, `isSumTwoSq_987654321`
-/

public section

namespace Papers.arxiv_2110_15389

open Finset

/-- **Brahmagupta–Fibonacci identity** (`main.tex:415`): for any integers $a, b, c, d$,
$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2$. -/
theorem brahmagupta_fibonacci (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Closure of natural numbers expressible as a sum of two squares under multiplication
(`main.tex:415`). -/
theorem nat_isSumTwoSq_mul {m n : ℕ}
    (hm : ∃ a b : ℕ, a ^ 2 + b ^ 2 = m) (hn : ∃ c d : ℕ, c ^ 2 + d ^ 2 = n) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = m * n := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  obtain ⟨x, y, hxy⟩ := Nat.sq_add_sq_mul (rfl : a ^ 2 + b ^ 2 = a ^ 2 + b ^ 2)
    (rfl : c ^ 2 + d ^ 2 = c ^ 2 + d ^ 2)
  exact ⟨x, y, hxy.symm⟩

private lemma mod_four_ne_three_of_eq_sq_add_sq {n a b : ℕ} (h : a ^ 2 + b ^ 2 = n) :
    n % 4 ≠ 3 := by
  have hsq_mod : ∀ x : ℕ, x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
    intro x
    have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases hx with h0 | h1 | h2 | h3
    · left; have : x ^ 2 = 4 * (x / 4) ^ 2 * 4 := by
        have := Nat.div_add_mod x 4; rw [h0] at this
        calc x ^ 2 = (4 * (x / 4) + 0) ^ 2 := by rw [this]
          _ = 4 * (x / 4) ^ 2 * 4 := by ring
      omega
    · right; have : x ^ 2 = (x / 4) * (4 * (x / 4) + 2) * 4 + 1 := by
        have := Nat.div_add_mod x 4; rw [h1] at this
        calc x ^ 2 = (4 * (x / 4) + 1) ^ 2 := by rw [this]
          _ = (x / 4) * (4 * (x / 4) + 2) * 4 + 1 := by ring
      omega
    · left; have : x ^ 2 = (4 * (x / 4) ^ 2 + 4 * (x / 4) + 1) * 4 := by
        have := Nat.div_add_mod x 4; rw [h2] at this
        calc x ^ 2 = (4 * (x / 4) + 2) ^ 2 := by rw [this]
          _ = (4 * (x / 4) ^ 2 + 4 * (x / 4) + 1) * 4 := by ring
      omega
    · right; have : x ^ 2 = (4 * (x / 4) ^ 2 + 6 * (x / 4) + 2) * 4 + 1 := by
        have := Nat.div_add_mod x 4; rw [h3] at this
        calc x ^ 2 = (4 * (x / 4) + 3) ^ 2 := by rw [this]
          _ = (4 * (x / 4) ^ 2 + 6 * (x / 4) + 2) * 4 + 1 := by ring
      omega
  have ha := hsq_mod a
  have hb := hsq_mod b
  omega

/-- **Fermat's theorem on sums of two squares** (`\label{primo}`, `main.tex:419-434`):
an odd prime $p$ can be written as a sum of two squares $p = a^2 + b^2$ if and only if
$p \equiv 1 \pmod 4$. -/
theorem odd_prime_isSumTwoSq_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ↔ p % 4 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  constructor
  · rintro ⟨a, b, hab⟩
    have hne3 : p % 4 ≠ 3 := mod_four_ne_three_of_eq_sq_add_sq hab
    obtain ⟨k, rfl⟩ := hp_odd
    omega
  · intro hp1
    have hleg : legendreSym p (-1) = 1 := legendreSym_neg_one_of_mod_four_eq_one hp1
    have hsq : IsSquare ((-1 : ℤ) : ZMod p) :=
      (legendreSym_eq_one_iff (by simp)).mp hleg
    obtain ⟨u_mod, hu⟩ := hsq
    let u : ℤ := (u_mod.val : ℤ)
    have hu_sq : (p : ℤ) ∣ u ^ 2 + 1 := by
      have hz : ((u ^ 2 + 1 : ℤ) : ZMod p) = 0 := by
        push_cast [u]
        rw [ZMod.natCast_zmod_val, sq, ← hu, Int.cast_neg, Int.cast_one, neg_add_cancel]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    let s : ℕ := Nat.sqrt p
    let box := Icc 0 s ×ˢ Icc 0 s
    let phi : ℕ × ℕ → ZMod p := fun xy ↦ (xy.1 : ZMod p) + (u : ZMod p) * (xy.2 : ZMod p)
    have hcard_lt : Fintype.card (ZMod p) < #box := by
      rw [ZMod.card p, card_product, Nat.card_Icc]
      dsimp only [s]
      simp only [Nat.sub_zero]
      exact Nat.lt_succ_sqrt p
    obtain ⟨xy1, hxy1, xy2, hxy2, hne, heq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt (fun _ _ ↦ Finset.mem_univ _)
    rw [mem_product, mem_Icc, mem_Icc] at hxy1 hxy2
    let a : ℤ := (xy1.1 : ℤ) - (xy2.1 : ℤ)
    let b : ℤ := (xy1.2 : ℤ) - (xy2.2 : ℤ)
    have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hne
      ext <;> omega
    have hsqrt_lt : (s : ℤ) ^ 2 < (p : ℤ) := by
      have hs_le : (s : ℤ) ^ 2 ≤ (p : ℤ) := by
        have := Nat.sqrt_le p
        dsimp only [s]
        zify at this
        linarith
      have hne_sq : (s : ℤ) ^ 2 ≠ (p : ℤ) := by
        intro hsp
        have hsp_nat : s ^ 2 = p := by exact_mod_cast hsp
        exact hp.not_isSquare ⟨s, by linarith⟩
      omega
    have ha_bound : a ^ 2 < (p : ℤ) := by
      have ha_abs : |a| ≤ (s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have ha_sq_le : a ^ 2 ≤ (s : ℤ) ^ 2 := by nlinarith [sq_abs a, abs_nonneg a]
      omega
    have hb_bound : b ^ 2 < (p : ℤ) := by
      have hb_abs : |b| ≤ (s : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
      have hb_sq_le : b ^ 2 ≤ (s : ℤ) ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
      omega
    have hab_mod : ((a + u * b : ℤ) : ZMod p) = 0 := by
      change (xy1.1 : ZMod p) + (u : ZMod p) * (xy1.2 : ZMod p) =
        (xy2.1 : ZMod p) + (u : ZMod p) * (xy2.2 : ZMod p) at heq
      push_cast [a, b]
      linear_combination heq
    have hdvd_lin : (p : ℤ) ∣ a + u * b :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hab_mod
    have hdvd_sum : (p : ℤ) ∣ a ^ 2 + b ^ 2 := by
      have hid : a ^ 2 + b ^ 2 = (a + u * b) * (a - u * b) + (u ^ 2 + 1) * b ^ 2 := by ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left hdvd_lin _) (dvd_mul_of_dvd_left hu_sq _)
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      rcases hab_ne with ha0 | hb0
      · nlinarith [sq_pos_of_ne_zero ha0, sq_nonneg b]
      · nlinarith [sq_nonneg a, sq_pos_of_ne_zero hb0]
    have hlt2p : a ^ 2 + b ^ 2 < 2 * (p : ℤ) := by linarith
    obtain ⟨k, hk⟩ := hdvd_sum
    have hk_eq : k = 1 := by nlinarith
    rw [hk_eq, mul_one] at hk
    refine ⟨a.natAbs, b.natAbs, ?_⟩
    zify
    rw [sq_abs, sq_abs]
    exact hk

/-- Decomposition of any positive natural number $n$ as $n = n_1 n_2^2$ with $n_1$
squarefree (`main.tex:436-437`). -/
theorem exists_squarefree_mul_sq {n : ℕ} (hn : 0 < n) :
    ∃ n₁ n₂ : ℕ, Squarefree n₁ ∧ n = n₁ * n₂ ^ 2 := by
  obtain ⟨n₁, n₂, _, _, hmul, hsf⟩ := Nat.sq_mul_squarefree_of_pos hn
  exact ⟨n₁, n₂, hsf, mul_comm (n₂ ^ 2) n₁ ▸ hmul.symm⟩

private lemma dvd_both_of_prime_mod_four_eq_three {p x y : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (hsum : p ∣ x ^ 2 + y ^ 2) :
    p ∣ x ∧ p ∣ y := by
  have : Fact p.Prime := ⟨hp⟩
  have hpy : p ∣ y := by
    by_contra hny
    have hy0 : (y : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hny
    have hmod0 : (((x : ℤ) ^ 2 + (y : ℤ) ^ 2 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (by exact_mod_cast hsum)
    push_cast at hmod0
    have hsq_neg1 : IsSquare ((-1 : ℤ) : ZMod p) := by
      refine ⟨(x : ZMod p) * (y : ZMod p)⁻¹, ?_⟩
      calc
        ((-1 : ℤ) : ZMod p) = -1 := by norm_num
        _ = (((x : ZMod p) ^ 2 + (y : ZMod p) ^ 2) - (y : ZMod p) ^ 2) *
              ((y : ZMod p)⁻¹) ^ 2 := by
            rw [hmod0, zero_sub, neg_mul, ← mul_pow, mul_inv_cancel₀ hy0, one_pow]
        _ = ((x : ZMod p) * (y : ZMod p)⁻¹) * ((x : ZMod p) * (y : ZMod p)⁻¹) := by ring
    have hleg1 := (legendreSym_eq_one_iff (by simp)).mpr hsq_neg1
    have hlegm1 := legendreSym_neg_one_of_mod_four_eq_three hp3
    omega
  refine ⟨?_, hpy⟩
  obtain ⟨y', rfl⟩ := hpy
  have hp_dvd_x2 : p ∣ x ^ 2 :=
    (Nat.dvd_add_left (dvd_pow (dvd_mul_right p y') two_ne_zero)).mp hsum
  exact hp.dvd_of_dvd_pow hp_dvd_x2

private lemma not_isSumTwoSq_of_exact_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    ∀ e : ℕ, ∀ m : ℕ, p ^ (2 * e + 1) ∣ m → ¬(p ^ (2 * e + 2) ∣ m) →
      ¬(∃ x y : ℕ, x ^ 2 + y ^ 2 = m) := by
  intro e
  induction e with
  | zero =>
    intro m hpm hnotpm ⟨x, y, hxy⟩
    have hsum : p ∣ x ^ 2 + y ^ 2 := hxy ▸ (by simpa using hpm)
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := dvd_both_of_prime_mod_four_eq_three hp hp3 hsum
    apply hnotpm
    refine ⟨x' ^ 2 + y' ^ 2, ?_⟩
    rw [← hxy]
    ring
  | succ e ih =>
    intro m hpm hnotpm ⟨x, y, hxy⟩
    have hpm1 : p ∣ m := dvd_trans (dvd_pow_self p (by omega)) hpm
    have hsum : p ∣ x ^ 2 + y ^ 2 := hxy ▸ hpm1
    obtain ⟨⟨x', rfl⟩, ⟨y', rfl⟩⟩ := dvd_both_of_prime_mod_four_eq_three hp hp3 hsum
    have hm_eq : m = p ^ 2 * (x' ^ 2 + y' ^ 2) := by
      rw [← hxy]; ring
    apply ih (x' ^ 2 + y' ^ 2)
    · have hpow : p ^ (2 * (e + 1) + 1) = p ^ 2 * p ^ (2 * e + 1) := by ring
      rw [hpow, hm_eq] at hpm
      exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 2) hpm
    · intro hdiv
      apply hnotpm
      have hpow : p ^ (2 * (e + 1) + 2) = p ^ 2 * p ^ (2 * e + 2) := by ring
      rw [hpow, hm_eq]
      exact mul_dvd_mul_left (p ^ 2) hdiv
    · exact ⟨x', y', rfl⟩

/-- **Characterization of positive natural numbers expressible as a sum of two squares**
(`main.tex:439-455`): if $n > 0$ and $n = n_1 n_2^2$ with $n_1$ squarefree, then $n$ is a
sum of two squares if and only if $n_1$ has no prime factor $p \equiv 3 \pmod 4$. -/
theorem isSumTwoSq_iff_of_squarefree_mul_sq {n n₁ n₂ : ℕ} (hn0 : 0 < n)
    (hsf : Squarefree n₁) (hn : n = n₁ * n₂ ^ 2) :
    (∃ a b : ℕ, a ^ 2 + b ^ 2 = n) ↔ ∀ p : ℕ, p.Prime → p ∣ n₁ → p % 4 ≠ 3 := by
  have hn1_ne : n₁ ≠ 0 := hsf.ne_zero
  have hn2_ne : n₂ ≠ 0 := by
    rintro rfl
    simp [hn] at hn0
  constructor
  · intro hsum p hp hpn₁ hp3
    have hv1 : n₁.factorization p = 1 :=
      le_antisymm (hsf.natFactorization_le_one p)
        ((hp.dvd_iff_one_le_factorization hn1_ne).mp hpn₁)
    let e := n₂.factorization p
    have hv_n : n.factorization p = 2 * e + 1 := by
      rw [hn, Nat.factorization_mul hn1_ne (pow_ne_zero 2 hn2_ne), Nat.factorization_pow]
      simp [hv1, e]
      omega
    have hpow_dvd : p ^ (2 * e + 1) ∣ n := by
      rw [← hv_n]
      exact Nat.ordProj_dvd n p
    have hpow_not_dvd : ¬(p ^ (2 * e + 2) ∣ n) := by
      rw [hp.pow_dvd_iff_le_factorization hn0.ne', hv_n]
      omega
    exact not_isSumTwoSq_of_exact_odd_prime_pow hp hp3 e n hpow_dvd hpow_not_dvd hsum
  · intro hno3
    have h_sf_sum : ∀ m : ℕ, Squarefree m → (∀ p : ℕ, p.Prime → p ∣ m → p % 4 ≠ 3) →
        ∃ a b : ℕ, a ^ 2 + b ^ 2 = m := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm_sf hm_no3
        rcases eq_or_ne m 1 with rfl | hm1
        · exact ⟨1, 0, by norm_num⟩
        · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
          obtain ⟨k, rfl⟩ := hpm
          have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hm_sf.ne_zero (by simp [hk0])
          have hp_no3 : p % 4 ≠ 3 := hm_no3 p hp (dvd_mul_right p k)
          have hp_sum : ∃ a b : ℕ, a ^ 2 + b ^ 2 = p := by
            rcases hp.eq_two_or_odd' with rfl | ⟨t, rfl⟩
            · exact ⟨1, 1, by norm_num⟩
            · rw [odd_prime_isSumTwoSq_iff hp (by omega)]
              omega
          have hk_lt : k < p * k := by nlinarith [hp.one_lt]
          have hk_sum : ∃ c d : ℕ, c ^ 2 + d ^ 2 = k :=
            ih k hk_lt hm_sf.of_mul_right fun q hq hqk ↦ hm_no3 q hq (dvd_mul_of_dvd_right hqk p)
          exact nat_isSumTwoSq_mul hp_sum hk_sum
    obtain ⟨a, b, hab⟩ := h_sf_sum n₁ hsf hno3
    refine ⟨a * n₂, b * n₂, ?_⟩
    calc
      (a * n₂) ^ 2 + (b * n₂) ^ 2 = (a ^ 2 + b ^ 2) * n₂ ^ 2 := by ring
      _ = n₁ * n₂ ^ 2 := by rw [hab]
      _ = n := hn.symm

private def noDvdRange (n lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => decide (¬(lo + len ∣ n)) && noDvdRange n lo len

private lemma noDvdRange_spec (n lo : ℕ) : ∀ len : ℕ, noDvdRange n lo len = true →
    ∀ m : ℕ, lo ≤ m → m < lo + len → ¬m ∣ n
  | 0, _, m, hlo, hhi => by omega
  | len + 1, h, m, hlo, hhi => by
    simp only [noDvdRange, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hhi) with rfl | hlt
    · exact h.1
    · exact noDvdRange_spec n lo len h.2 m hlo hlt

private lemma prime_of_noDvdRange {p s : ℕ} (hp2 : 2 ≤ p) (hs : p < (s + 1) ^ 2)
    (h : ∀ m : ℕ, 2 ≤ m → m ≤ s → ¬m ∣ p) : p.Prime := by
  rw [Nat.prime_def_minFac]
  refine ⟨hp2, ?_⟩
  by_contra hne
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) hne
  have hm_ge2 : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  obtain ⟨q, hq⟩ := hm_dvd
  have hq_gt1 : 1 < q := by
    by_contra hq1
    interval_cases q <;> omega
  have hq_dvd_p : q ∣ p := ⟨p.minFac, by linarith⟩
  have hq_min : p.minFac ≤ q := Nat.minFac_le_of_dvd (by omega) hq_dvd_p
  have hm_le_s : p.minFac ≤ s := by
    by_contra hgt
    have hmul_ge : (s + 1) ^ 2 ≤ p.minFac * q := by nlinarith
    rw [← hq] at hmul_ge
    omega
  exact h p.minFac hm_ge2 hm_le_s (Nat.minFac_dvd p)

/-- Example (`main.tex:463-471`): $123456789 = 3^2 \cdot 3607 \cdot 3803$ is not a sum of
two squares because its squarefree part $3607 \cdot 3803$ is divisible by the prime
$3607 \equiv 3 \pmod 4$. -/
theorem not_isSumTwoSq_123456789 :
    ¬∃ a b : ℕ, a ^ 2 + b ^ 2 = 123456789 := by
  have hp3607 : Nat.Prime 3607 :=
    prime_of_noDvdRange (s := 60) (by decide) (by decide)
      fun m hm1 hm2 ↦ noDvdRange_spec 3607 2 59 rfl m hm1 (by omega)
  have hp3803 : Nat.Prime 3803 :=
    prime_of_noDvdRange (s := 61) (by decide) (by decide)
      fun m hm1 hm2 ↦ noDvdRange_spec 3803 2 60 rfl m hm1 (by omega)
  have hsf : Squarefree (3607 * 3803) := by
    rw [Nat.squarefree_mul (hp3607.coprime_iff_not_dvd.mpr (by decide))]
    exact ⟨hp3607.squarefree, hp3803.squarefree⟩
  intro hsum
  have h := (isSumTwoSq_iff_of_squarefree_mul_sq (n := 123456789) (n₁ := 3607 * 3803) (n₂ := 3)
    (by norm_num) hsf (by norm_num)).mp hsum 3607 hp3607 (dvd_mul_right 3607 3803)
  norm_num at h

/-- Example (`main.tex:475-483`): $987654321 = 3^2 \cdot 17^2 \cdot 379721$ is a sum of two
squares because its squarefree part $379721$ is a prime congruent to $1$ modulo $4$. -/
theorem isSumTwoSq_987654321 :
    ∃ a b : ℕ, a ^ 2 + b ^ 2 = 987654321 := by
  have hp379721 : Nat.Prime 379721 := by
    refine prime_of_noDvdRange (s := 616) (by decide) (by decide) ?_
    have h1 := noDvdRange_spec 379721 2 100 rfl
    have h2 := noDvdRange_spec 379721 102 100 rfl
    have h3 := noDvdRange_spec 379721 202 100 rfl
    have h4 := noDvdRange_spec 379721 302 100 rfl
    have h5 := noDvdRange_spec 379721 402 100 rfl
    have h6 := noDvdRange_spec 379721 502 115 rfl
    intro m hm1 hm2
    by_cases c1 : m < 102
    · exact h1 m hm1 c1
    · by_cases c2 : m < 202
      · exact h2 m (by omega) c2
      · by_cases c3 : m < 302
        · exact h3 m (by omega) c3
        · by_cases c4 : m < 402
          · exact h4 m (by omega) c4
          · by_cases c5 : m < 502
            · exact h5 m (by omega) c5
            · exact h6 m (by omega) (by omega)
  have hsf : Squarefree 379721 := hp379721.squarefree
  refine (isSumTwoSq_iff_of_squarefree_mul_sq (n := 987654321) (n₁ := 379721) (n₂ := 3 * 17)
    (by norm_num) hsf (by norm_num)).mpr ?_
  intro p hp hpdvd
  rw [hp379721.dvd_iff_eq hp.ne_one] at hpdvd
  subst hpdvd
  norm_num

end Papers.arxiv_2110_15389
