module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Schwob, Peter Shiue, Rama
   Venkat, "Novel Theorems and Algorithms Relating to the Collatz Conjecture", arXiv:2104.10713,
   https://arxiv.org/abs/2104.10713. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10713.PeakValues

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Higher $2$-Adic Divisibility Families for Collatz Peak Values

Formalization of the remaining $2$-adic peak-value divisibility families in Subsection 2.2 of
Schwob, Shiue, and Venkat, *Novel Theorems and Algorithms Relating to the Collatz Conjecture*
(`arXiv:2104.10713`): the even-$k$ family $u = 2 \cdot 4^t (2l) + (4^{t+1} - 1)/3$, the pure
power-of-four specialization $u = (4^a - 1)/3$, and the family $u = 4^t k + (4^t - 1)/3$ for even
and odd $k$.

Every declaration in this module is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s and no custom axioms.

## Main declarations

- `theorem_2_19_even`, `theorem_2_19_even_peak`, `theorem_2_19_odd`, `theorem_2_19_odd_peak`,
  `theorem_2_19_odd_factorization`, `special_case_2_20_even`, `special_case_2_20_odd`,
  `special_case_2_21_even`, `special_case_2_21_odd`, `special_case_2_22_of_pow_four`,
  `special_case_2_22`, `example_2_23`, `example_2_24`: even-$k$ family and the pure power-of-four
  family `(4 ^ a - 1) / 3`.
- `theorem_2_25`, `theorem_2_25_peak`, `example_2_26`, `example_2_27`, `example_2_28`: family
  `u = 4 ^ t * (2 * l) + (4 ^ t - 1) / 3`.
- `theorem_2_29_odd`, `theorem_2_29_odd_peak`, `theorem_2_29_even`, `theorem_2_29_even_peak`,
  `theorem_2_29_even_factorization`, `example_2_30`, `example_2_31`, `example_2_32`,
  `example_2_33`: family `u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3`.

## Source correspondence

- `paper.tex` (`arXiv:2104.10713`, Subsection 2.2, lines 491–594;
  environments share one counter `thm` excluding `\begin{comment}` at lines 433–455):
  - Theorem 2.19, Special Cases 2.20–2.22, Examples 2.23–2.24 (lines 491–535):
    `theorem_2_19*`, `special_case_2_20*`–`special_case_2_22*`, `example_2_23`, `example_2_24`.
  - Theorem 2.25 (referred to in prose at line 559 as Theorem 2.24) and Examples 2.26–2.28
    (lines 539–557): `theorem_2_25*`, `example_2_26`–`example_2_28`.
  - Theorem 2.29 (referred to in prose at lines 581–593 as Theorem 2.28) and Examples 2.30–2.33
    (lines 561–594): `theorem_2_29*`, `example_2_30`–`example_2_33`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_10713

/-! ### 1. Private $2$-Adic Divisibility Helpers -/

private lemma four_pow_eq_two_pow (t : ℕ) : (4 : ℕ) ^ t = 2 ^ (2 * t) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private lemma two_mul_four_pow_eq_two_pow (t : ℕ) : 2 * 4 ^ t = 2 ^ (2 * t + 1) := by
  rw [four_pow_eq_two_pow, pow_succ']

private lemma collatzClassicStep_two_mul_four_pow_two_mul (t l : ℕ) :
    Nat.collatzClassicStep (2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) =
      2 ^ (2 * (t + 1)) * (3 * l + 1) := by
  rw [collatzClassicStep_two_mul_four_pow_add]
  calc
    2 * 4 ^ t * (3 * (2 * l) + 2) = 4 ^ (t + 1) * (3 * l + 1) := by rw [pow_succ']; ring
    _ = 2 ^ (2 * (t + 1)) * (3 * l + 1) := by rw [four_pow_eq_two_pow]

private lemma collatzClassicStep_four_pow_add (t k : ℕ) :
    Nat.collatzClassicStep (4 ^ (t + 1) * k + (4 ^ (t + 1) - 1) / 3) =
      4 ^ (t + 1) * (3 * k + 1) := by
  have hc := three_mul_four_pow_sub_one_div_three (t + 1)
  have h4_even : 4 ^ (t + 1) % 2 = 0 := by rw [pow_succ']; omega
  have hev : (4 ^ (t + 1) * k) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
  have hu_odd : (4 ^ (t + 1) * k + (4 ^ (t + 1) - 1) / 3) % 2 = 1 := by omega
  rw [collatzClassicStep_mod_two_eq_one hu_odd]
  calc
    3 * (4 ^ (t + 1) * k + (4 ^ (t + 1) - 1) / 3) + 1
        = 3 * 4 ^ (t + 1) * k + (3 * ((4 ^ (t + 1) - 1) / 3) + 1) := by ring
    _ = 4 ^ (t + 1) * (3 * k + 1) := by rw [hc]; ring

private lemma four_pow_odd_eq_two_mul_four_pow (t l : ℕ) :
    4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3 = 2 * 4 ^ t * l + (4 ^ (t + 1) - 1) / 3 := by
  have hc1 := three_mul_four_pow_sub_one_div_three t
  have hc2 := three_mul_four_pow_sub_one_div_three (t + 1)
  have hlin : 3 * (4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3) + 1 =
      3 * (2 * 4 ^ t * l + (4 ^ (t + 1) - 1) / 3) + 1 := by
    calc
      3 * (4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3) + 1
          = 6 * 4 ^ t * l + 3 * 4 ^ t + (3 * ((4 ^ t - 1) / 3) + 1) := by ring
      _ = 6 * 4 ^ t * l + 4 * 4 ^ t := by rw [hc1]; ring
      _ = 6 * 4 ^ t * l + (3 * ((4 ^ (t + 1) - 1) / 3) + 1) := by rw [hc2, pow_succ']
      _ = 3 * (2 * 4 ^ t * l + (4 ^ (t + 1) - 1) / 3) + 1 := by ring
  omega

private lemma odd_div_two_pow_of_exact_dvd {m e : ℕ}
    (hdiv : 2 ^ e ∣ m) (hndiv : ¬ 2 ^ (e + 1) ∣ m) :
    Odd (m / 2 ^ e) := by
  rw [Nat.odd_iff]
  by_contra hmod
  obtain ⟨q, hq⟩ : 2 ∣ m / 2 ^ e := by omega
  apply hndiv
  refine ⟨q, ?_⟩
  calc
    m = 2 ^ e * (m / 2 ^ e) := (Nat.mul_div_cancel' hdiv).symm
    _ = 2 ^ e * (2 * q) := by rw [hq]
    _ = 2 ^ (e + 1) * q := by rw [pow_succ, mul_assoc]

private lemma two_pow_dvd_and_oddPart_of_mul_exact_dvd {p a m e : ℕ}
    (hp : p = 2 ^ a * m) (hdiv : 2 ^ e ∣ m) (hndiv : ¬ 2 ^ (e + 1) ∣ m) :
    2 ^ (a + e) ∣ p ∧ oddPartAfterPeak p = m / 2 ^ e := by
  have hodd : Odd (m / 2 ^ e) := odd_div_two_pow_of_exact_dvd hdiv hndiv
  have hp_eq : p = 2 ^ (a + e) * (m / 2 ^ e) := by
    conv_lhs => rw [hp, ← Nat.mul_div_cancel' hdiv]
    rw [← mul_assoc, ← pow_add]
  exact dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd hodd hp_eq

private lemma exact_two_pow_dvd_factorization {m : ℕ} (hm : m ≠ 0) :
    2 ^ m.factorization 2 ∣ m ∧ ¬ 2 ^ (m.factorization 2 + 1) ∣ m :=
  ⟨Nat.ordProj_dvd m 2,
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).not.mpr (by omega)⟩

private lemma collatzClassicStep_iter_four_pow_sub_div_three {a : ℕ} (ha : 1 ≤ a) :
    Nat.collatzClassicStep^[2 * a + 1] ((4 ^ a - 1) / 3) = 1 := by
  have hc := three_mul_four_pow_sub_one_div_three a
  have h4even : 4 ^ a % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [pow_succ']
    omega
  have hodd : ((4 ^ a - 1) / 3) % 2 = 1 := by omega
  rw [Function.iterate_succ_apply, collatzClassicStep_mod_two_eq_one hodd, hc]
  simpa using collatzClassicStep_iter_four_pow_mul a 1

/-! ### 2. Family $u = 2 \cdot 4^t (2l) + (4^{t+1} - 1) / 3$ with $k = 2l$ Even -/

/-- Even-`l` branch for `u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3` and
`p = Nat.collatzClassicStep u`: `4 ^ (t + 1) ∣ p` and `oddPartAfterPeak p = 3 * l + 1`. -/
theorem theorem_2_19_even {t l u p : ℕ} (hl : Even l)
    (hu : u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    4 ^ (t + 1) ∣ p ∧ oddPartAfterPeak p = 3 * l + 1 := by
  have hp_eq : p = 2 ^ (2 * (t + 1)) * (3 * l + 1) := by
    rw [hp, hu, collatzClassicStep_two_mul_four_pow_two_mul]
  have hodd : Odd (3 * l + 1) := by rcases hl with ⟨j, rfl⟩; exact ⟨3 * j, by ring⟩
  obtain ⟨hdvd, hv⟩ := dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd hodd hp_eq
  exact ⟨by rwa [four_pow_eq_two_pow], hv⟩

/-- Peak-value specialization of `theorem_2_19_even` when
`Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_19_even_peak {n t l u : ℕ} (hl : Even l)
    (hu : u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    4 ^ (t + 1) ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = 3 * l + 1 :=
  theorem_2_19_even hl hu hpu.symm

/-- Odd-`l` branch for `u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3` and
`p = Nat.collatzClassicStep u`: `2 ^ (2 * t + e + 2) ∣ p` and
`oddPartAfterPeak p = (3 * l + 1) / 2 ^ e`. -/
theorem theorem_2_19_odd {t l e u p : ℕ} (hl : Odd l)
    (hdiv : 2 ^ e ∣ 3 * l + 1) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 1)
    (hu : u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    2 ^ (2 * t + e + 2) ∣ p ∧ oddPartAfterPeak p = (3 * l + 1) / 2 ^ e := by
  rcases hl with ⟨m, rfl⟩
  have hp_base : p = 2 ^ (2 * (t + 1)) * (3 * (2 * m + 1) + 1) := by
    rw [hp, hu, collatzClassicStep_two_mul_four_pow_two_mul]
  obtain ⟨hdvd, hv⟩ := two_pow_dvd_and_oddPart_of_mul_exact_dvd hp_base hdiv hndiv
  exact ⟨by rwa [show 2 * (t + 1) + e = 2 * t + e + 2 by ring] at hdvd, hv⟩

/-- Peak-value specialization of `theorem_2_19_odd` when
`Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_19_odd_peak {n t l e u : ℕ} (hl : Odd l)
    (hdiv : 2 ^ e ∣ 3 * l + 1) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 1)
    (hu : u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    2 ^ (2 * t + e + 2) ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = (3 * l + 1) / 2 ^ e :=
  theorem_2_19_odd hl hdiv hndiv hu hpu.symm

/-- Valuation form of `theorem_2_19_odd` with `e = (3 * l + 1).factorization 2`. -/
theorem theorem_2_19_odd_factorization {t l u p : ℕ} (hl : Odd l)
    (hu : u = 2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    let e := (3 * l + 1).factorization 2
    2 ^ (2 * t + e + 2) ∣ p ∧ oddPartAfterPeak p = (3 * l + 1) / 2 ^ e := by
  obtain ⟨hdiv, hndiv⟩ := exact_two_pow_dvd_factorization (by omega : 3 * l + 1 ≠ 0)
  exact theorem_2_19_odd hl hdiv hndiv hu hp

/-- Specialization `t = 1` (even `l`): `16 ∣ p` and `oddPartAfterPeak p = 3 * l + 1`. -/
theorem special_case_2_20_even {l u p : ℕ} (hl : Even l)
    (hu : u = 8 * (2 * l) + 5) (hp : p = Nat.collatzClassicStep u) :
    16 ∣ p ∧ oddPartAfterPeak p = 3 * l + 1 :=
  theorem_2_19_even (t := 1) hl (by omega) hp

/-- Specialization `t = 1` (odd `l`): `2 ^ (4 + e) ∣ p` and
`oddPartAfterPeak p = (3 * l + 1) / 2 ^ e`. -/
theorem special_case_2_20_odd {l e u p : ℕ} (hl : Odd l)
    (hdiv : 2 ^ e ∣ 3 * l + 1) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 1)
    (hu : u = 8 * (2 * l) + 5) (hp : p = Nat.collatzClassicStep u) :
    2 ^ (4 + e) ∣ p ∧ oddPartAfterPeak p = (3 * l + 1) / 2 ^ e := by
  obtain ⟨hdvd, hv⟩ := theorem_2_19_odd (t := 1) hl hdiv hndiv (by omega) hp
  exact ⟨by rwa [show 2 * 1 + e + 2 = 4 + e by ring] at hdvd, hv⟩

/-- Specialization `t = 2` (even `l`): `64 ∣ p` and `oddPartAfterPeak p = 3 * l + 1`. -/
theorem special_case_2_21_even {l u p : ℕ} (hl : Even l)
    (hu : u = 32 * (2 * l) + 21) (hp : p = Nat.collatzClassicStep u) :
    64 ∣ p ∧ oddPartAfterPeak p = 3 * l + 1 :=
  theorem_2_19_even (t := 2) hl (by omega) hp

/-- Specialization `t = 2` (odd `l`): `2 ^ (6 + e) ∣ p` and
`oddPartAfterPeak p = (3 * l + 1) / 2 ^ e`. -/
theorem special_case_2_21_odd {l e u p : ℕ} (hl : Odd l)
    (hdiv : 2 ^ e ∣ 3 * l + 1) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 1)
    (hu : u = 32 * (2 * l) + 21) (hp : p = Nat.collatzClassicStep u) :
    2 ^ (6 + e) ∣ p ∧ oddPartAfterPeak p = (3 * l + 1) / 2 ^ e := by
  obtain ⟨hdvd, hv⟩ := theorem_2_19_odd (t := 2) hl hdiv hndiv (by omega) hp
  exact ⟨by rwa [show 2 * 2 + e + 2 = 6 + e by ring] at hdvd, hv⟩

/-- Power-of-four family: for `1 ≤ a` and `u = (4 ^ a - 1) / 3`, `Odd u`,
`Nat.collatzClassicStep u = 4 ^ a`, `oddPartAfterPeak (Nat.collatzClassicStep u) = 1`, and
`Nat.collatzClassicStep^[2 * a + 1] u = 1`. -/
theorem special_case_2_22_of_pow_four {a u p : ℕ} (ha : 1 ≤ a)
    (hu : u = (4 ^ a - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    Odd u ∧ p = 4 ^ a ∧ oddPartAfterPeak p = 1 ∧ Nat.collatzClassicStep^[2 * a + 1] u = 1 := by
  have hc : 3 * u + 1 = 4 ^ a := by rw [hu]; exact three_mul_four_pow_sub_one_div_three a
  have h4_even : 4 ^ a % 2 = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ha
    rw [pow_succ']
    omega
  have hu_odd : Odd u := Nat.odd_iff.mpr (by omega)
  have hp_eq : p = 4 ^ a := by rw [hp, Nat.collatzClassicStep_of_odd hu_odd, hc]
  have hp_two : p = 2 ^ (2 * a) * 1 := by rw [hp_eq, four_pow_eq_two_pow, mul_one]
  refine ⟨hu_odd, hp_eq, oddPartAfterPeak_of_eq_two_pow_mul_odd odd_one hp_two, ?_⟩
  rw [hu]
  exact collatzClassicStep_iter_four_pow_sub_div_three ha

/-- Geometric-series specialization when `(3 * l + 1) / 2 ^ e = 1`, `e = 2 * m` (`1 ≤ m`), and
`a = t + 1 + m`: `u = (4 ^ a - 1) / 3`, `Nat.collatzClassicStep u = 4 ^ a`,
`oddPartAfterPeak p = 1`, and `Nat.collatzClassicStep^[2 * a + 1] u = 1`. -/
theorem special_case_2_22 {t l e m : ℕ} (hm : 1 ≤ m) (he : e = 2 * m)
    (hdiv : 2 ^ e ∣ 3 * l + 1) (hv1 : (3 * l + 1) / 2 ^ e = 1) :
    let a := t + 1 + m
    let u := (4 ^ a - 1) / 3
    2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3 = u ∧
      Odd u ∧ Nat.collatzClassicStep u = 4 ^ a ∧
      oddPartAfterPeak (Nat.collatzClassicStep u) = 1 ∧
      Nat.collatzClassicStep^[2 * a + 1] u = 1 := by
  dsimp only
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h3l : 3 * l + 1 = 4 ^ (m' + 1) := by
    have hmul := Nat.mul_div_cancel' hdiv
    rw [hv1, mul_one, he, ← four_pow_eq_two_pow] at hmul
    exact hmul.symm
  have hu_eq :
      2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3 = (4 ^ (t + 1 + (m' + 1)) - 1) / 3 := by
    have hc1 := three_mul_four_pow_sub_one_div_three (t + 1)
    have hc2 := three_mul_four_pow_sub_one_div_three (t + 1 + (m' + 1))
    have hpow : 4 ^ (t + 1 + (m' + 1)) = 4 ^ (t + 1) * 4 ^ (m' + 1) :=
      pow_add 4 (t + 1) (m' + 1)
    have hlin : 3 * (2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) + 1 =
        3 * ((4 ^ (t + 1 + (m' + 1)) - 1) / 3) + 1 := by
      calc
        3 * (2 * 4 ^ t * (2 * l) + (4 ^ (t + 1) - 1) / 3) + 1
            = 4 * 4 ^ t * (3 * l) + (3 * ((4 ^ (t + 1) - 1) / 3) + 1) := by ring
        _ = 4 ^ (t + 1) * (3 * l) + 4 ^ (t + 1) := by rw [hc1, pow_succ']
        _ = 4 ^ (t + 1) * (3 * l + 1) := by ring
        _ = 4 ^ (t + 1) * 4 ^ (m' + 1) := by rw [h3l]
        _ = 3 * ((4 ^ (t + 1 + (m' + 1)) - 1) / 3) + 1 := by rw [← hpow, hc2]
    omega
  obtain ⟨hu_odd, hp_eq, hv_eq, hiter⟩ :=
    special_case_2_22_of_pow_four (a := t + 1 + (m' + 1)) (Nat.le_add_left 1 (t + 1 + m')) rfl rfl
  exact ⟨hu_eq, hu_odd, hp_eq, hv_eq, hiter⟩

/-- Worked witness at `t = 1, l = 1` (`k = 2`): `u = 21`, `Nat.collatzClassicStep 21 = 64`,
`e = 2`, `2 ^ 6 ∣ 64`, and `oddPartAfterPeak 64 = 1`. -/
theorem example_2_23 :
    let u := 21
    let p := Nat.collatzClassicStep u
    u = 8 * 2 + 5 ∧ p = 64 ∧ 2 ^ 2 ∣ 3 * 1 + 1 ∧ ¬ 2 ^ 3 ∣ 3 * 1 + 1 ∧
      2 ^ (2 * 1 + 2 + 2) ∣ p ∧ oddPartAfterPeak p = 1 ∧ collatzPeak 21 = 64 := by
  dsimp only
  have hdiv : 2 ^ 2 ∣ 3 * 1 + 1 := by decide
  have hndiv : ¬ 2 ^ 3 ∣ 3 * 1 + 1 := by decide
  obtain ⟨hdvd, hv⟩ := theorem_2_19_odd (t := 1) (l := 1) (e := 2) (u := 21) odd_one hdiv hndiv
    (by decide) rfl
  exact ⟨by decide, by decide, hdiv, hndiv, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[7] 21 = 1) (by decide)⟩

/-- Worked witness at `t = 1, l = 2` (`k = 4`): `u = 37`, `Nat.collatzClassicStep 37 = 112`,
`e = 0`, `2 ^ 4 ∣ 112`, and `oddPartAfterPeak 112 = 7`. -/
theorem example_2_24 :
    let u := 37
    let p := Nat.collatzClassicStep u
    u = 8 * 4 + 5 ∧ p = 112 ∧ 2 ^ 0 ∣ 3 * 2 + 1 ∧ ¬ 2 ^ 1 ∣ 3 * 2 + 1 ∧
      2 ^ (2 * 1 + 0 + 2) ∣ p ∧ oddPartAfterPeak p = 7 ∧ collatzPeak 37 = 112 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := special_case_2_20_even (l := 2) (u := 37) (by decide) (by decide) rfl
  exact ⟨by decide, by decide, by decide, by decide, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[21] 37 = 1) (by decide)⟩

/-! ### 3. Family $u = 4^t k + (4^t - 1) / 3$ for Even and Odd $k$ -/

/-- For `1 ≤ t`, `u = 4 ^ t * (2 * l) + (4 ^ t - 1) / 3`, and `p = Nat.collatzClassicStep u`,
`4 ^ t ∣ p` and `oddPartAfterPeak p = 6 * l + 1`. -/
theorem theorem_2_25 {t l u p : ℕ} (ht : 1 ≤ t)
    (hu : u = 4 ^ t * (2 * l) + (4 ^ t - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    4 ^ t ∣ p ∧ oddPartAfterPeak p = 6 * l + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hp_eq : p = 2 ^ (2 * (m + 1)) * (6 * l + 1) := by
    rw [hp, hu, collatzClassicStep_four_pow_add, four_pow_eq_two_pow]
    ring
  have hodd : Odd (6 * l + 1) := ⟨3 * l, by ring⟩
  obtain ⟨hdvd, hv⟩ := dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd hodd hp_eq
  exact ⟨by rwa [four_pow_eq_two_pow], hv⟩

/-- Peak-value specialization of `theorem_2_25` when
`Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_25_peak {n t l u : ℕ} (ht : 1 ≤ t)
    (hu : u = 4 ^ t * (2 * l) + (4 ^ t - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    4 ^ t ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = 6 * l + 1 :=
  theorem_2_25 ht hu hpu.symm

/-- Worked witness at `t = 1, l = 8`: `u = 65 = 8 * 8 + 1`, `Nat.collatzClassicStep 65 = 196`,
`4 ∣ 196`, and `oddPartAfterPeak 196 = 49`. -/
theorem example_2_26 :
    let u := 65
    let p := Nat.collatzClassicStep u
    u = 8 * 8 + 1 ∧ p = 196 ∧ 4 ∣ p ∧ oddPartAfterPeak p = 49 ∧
      collatzPeak 65 = 196 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := theorem_2_25 (t := 1) (l := 8) (u := 65) (by decide) (by decide) rfl
  exact ⟨by decide, by decide, by simpa using hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[27] 65 = 1) (by decide)⟩

/-- Worked witness at `t = 2, l = 3`: `u = 101 = 32 * 3 + 5`, `Nat.collatzClassicStep 101 = 304`,
`4 ^ 2 ∣ 304`, and `oddPartAfterPeak 304 = 19`. -/
theorem example_2_27 :
    let u := 101
    let p := Nat.collatzClassicStep u
    u = 32 * 3 + 5 ∧ p = 304 ∧ 4 ^ 2 ∣ p ∧ oddPartAfterPeak p = 19 ∧
      collatzPeak 101 = 304 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := theorem_2_25 (t := 2) (l := 3) (u := 101) (by decide) (by decide) rfl
  exact ⟨by decide, by decide, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[25] 101 = 1) (by decide)⟩

/-- Worked witness at `t = 3, l = 1`: `u = 149 = 128 * 1 + 21`, `Nat.collatzClassicStep 149 = 448`,
`4 ^ 3 ∣ 448`, and `oddPartAfterPeak 448 = 7`. -/
theorem example_2_28 :
    let u := 149
    let p := Nat.collatzClassicStep u
    u = 128 * 1 + 21 ∧ p = 448 ∧ 4 ^ 3 ∣ p ∧ oddPartAfterPeak p = 7 ∧
      collatzPeak 149 = 448 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := theorem_2_25 (t := 3) (l := 1) (u := 149) (by decide) (by decide) rfl
  exact ⟨by decide, by decide, hdvd, hv,
    collatzPeak_of_steps (by decide : Nat.collatzClassicStep^[23] 149 = 1) (by decide)⟩

/-- Odd-`l` branch for `u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3` and
`p = Nat.collatzClassicStep u`: `2 ^ (2 * t + 1) ∣ p` and `oddPartAfterPeak p = 3 * l + 2`. -/
theorem theorem_2_29_odd {t l u p : ℕ} (hl : Odd l)
    (hu : u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    2 ^ (2 * t + 1) ∣ p ∧ oddPartAfterPeak p = 3 * l + 2 := by
  have hp_eq : p = 2 ^ (2 * t + 1) * (3 * l + 2) := by
    rw [hp, hu, four_pow_odd_eq_two_mul_four_pow, collatzClassicStep_two_mul_four_pow_add,
      two_mul_four_pow_eq_two_pow]
  have hodd : Odd (3 * l + 2) := by rcases hl with ⟨j, rfl⟩; exact ⟨3 * j + 2, by ring⟩
  exact dvd_and_oddPartAfterPeak_of_eq_two_pow_mul_odd hodd hp_eq

/-- Peak-value specialization of `theorem_2_29_odd` when
`Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_29_odd_peak {n t l u : ℕ} (hl : Odd l)
    (hu : u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    2 ^ (2 * t + 1) ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = 3 * l + 2 :=
  theorem_2_29_odd hl hu hpu.symm

/-- Even-`l` branch for `u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3` and
`p = Nat.collatzClassicStep u`: `2 ^ (2 * t + e + 1) ∣ p` and
`oddPartAfterPeak p = (3 * l + 2) / 2 ^ e`. -/
theorem theorem_2_29_even {t l e u p : ℕ} (hl : Even l)
    (hdiv : 2 ^ e ∣ 3 * l + 2) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 2)
    (hu : u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    2 ^ (2 * t + e + 1) ∣ p ∧ oddPartAfterPeak p = (3 * l + 2) / 2 ^ e := by
  rcases hl with ⟨m, rfl⟩
  rw [← two_mul] at hdiv hndiv hu ⊢
  have hp_base : p = 2 ^ (2 * t + 1) * (3 * (2 * m) + 2) := by
    rw [hp, hu, four_pow_odd_eq_two_mul_four_pow, collatzClassicStep_two_mul_four_pow_add,
      two_mul_four_pow_eq_two_pow]
  obtain ⟨hdvd, hv⟩ := two_pow_dvd_and_oddPart_of_mul_exact_dvd hp_base hdiv hndiv
  exact ⟨by rwa [show 2 * t + 1 + e = 2 * t + e + 1 by ring] at hdvd, hv⟩

/-- Peak-value specialization of `theorem_2_29_even` when
`Nat.collatzClassicStep u = collatzPeak n`. -/
theorem theorem_2_29_even_peak {n t l e u : ℕ} (hl : Even l)
    (hdiv : 2 ^ e ∣ 3 * l + 2) (hndiv : ¬ 2 ^ (e + 1) ∣ 3 * l + 2)
    (hu : u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3)
    (hpu : Nat.collatzClassicStep u = collatzPeak n) :
    2 ^ (2 * t + e + 1) ∣ collatzPeak n ∧ oddPartAfterPeak (collatzPeak n) = (3 * l + 2) / 2 ^ e :=
  theorem_2_29_even hl hdiv hndiv hu hpu.symm

/-- Valuation form of `theorem_2_29_even` with `e = (3 * l + 2).factorization 2`. -/
theorem theorem_2_29_even_factorization {t l u p : ℕ} (hl : Even l)
    (hu : u = 4 ^ t * (2 * l + 1) + (4 ^ t - 1) / 3) (hp : p = Nat.collatzClassicStep u) :
    let e := (3 * l + 2).factorization 2
    2 ^ (2 * t + e + 1) ∣ p ∧ oddPartAfterPeak p = (3 * l + 2) / 2 ^ e := by
  obtain ⟨hdiv, hndiv⟩ := exact_two_pow_dvd_factorization (by omega : 3 * l + 2 ≠ 0)
  exact theorem_2_29_even hl hdiv hndiv hu hp

/-- Worked witness at `t = 1, l = 1` (`k = 3`): `u = 13`, `Nat.collatzClassicStep 13 = 40`,
`8 ∣ 40`, and `oddPartAfterPeak 40 = 5`. -/
theorem example_2_30 :
    let u := 13
    let p := Nat.collatzClassicStep u
    u = 4 * 3 + 1 ∧ p = 40 ∧ 2 ^ (2 * 1 + 1) ∣ p ∧ oddPartAfterPeak p = 5 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := theorem_2_29_odd (t := 1) (l := 1) (u := 13) odd_one (by decide) rfl
  exact ⟨by decide, by decide, hdvd, hv⟩

/-- Worked witness at `t = 2, l = 1` (`k = 3`): `u = 53`, `Nat.collatzClassicStep 53 = 160`,
`32 ∣ 160`, and `oddPartAfterPeak 160 = 5`. -/
theorem example_2_31 :
    let u := 53
    let p := Nat.collatzClassicStep u
    u = 16 * 3 + 5 ∧ p = 160 ∧ 2 ^ (2 * 2 + 1) ∣ p ∧ oddPartAfterPeak p = 5 := by
  dsimp only
  obtain ⟨hdvd, hv⟩ := theorem_2_29_odd (t := 2) (l := 1) (u := 53) odd_one (by decide) rfl
  exact ⟨by decide, by decide, hdvd, hv⟩

/-- Worked witness at `t = 1, l = 4` (`k = 9`): `u = 37`, `Nat.collatzClassicStep 37 = 112`,
`e = 1`, `16 ∣ 112`, and `oddPartAfterPeak 112 = 7`. -/
theorem example_2_32 :
    let u := 37
    let p := Nat.collatzClassicStep u
    u = 4 * 9 + 1 ∧ p = 112 ∧ 2 ^ 1 ∣ 3 * 4 + 2 ∧ ¬ 2 ^ 2 ∣ 3 * 4 + 2 ∧
      2 ^ (2 * 1 + 1 + 1) ∣ p ∧ oddPartAfterPeak p = 7 := by
  dsimp only
  have hdiv : 2 ^ 1 ∣ 3 * 4 + 2 := by decide
  have hndiv : ¬ 2 ^ 2 ∣ 3 * 4 + 2 := by decide
  obtain ⟨hdvd, hv⟩ := theorem_2_29_even (t := 1) (l := 4) (e := 1) (u := 37) (by decide) hdiv
    hndiv (by decide) rfl
  exact ⟨by decide, by decide, hdiv, hndiv, hdvd, hv⟩

/-- Worked witness at `t = 2, l = 4` (`k = 9`): `u = 149`, `Nat.collatzClassicStep 149 = 448`,
`e = 1`, `64 ∣ 448`, and `oddPartAfterPeak 448 = 7`. -/
theorem example_2_33 :
    let u := 149
    let p := Nat.collatzClassicStep u
    u = 16 * 9 + 5 ∧ p = 448 ∧ 2 ^ 1 ∣ 3 * 4 + 2 ∧ ¬ 2 ^ 2 ∣ 3 * 4 + 2 ∧
      2 ^ (2 * 2 + 1 + 1) ∣ p ∧ oddPartAfterPeak p = 7 := by
  dsimp only
  have hdiv : 2 ^ 1 ∣ 3 * 4 + 2 := by decide
  have hndiv : ¬ 2 ^ 2 ∣ 3 * 4 + 2 := by decide
  obtain ⟨hdvd, hv⟩ := theorem_2_29_even (t := 2) (l := 4) (e := 1) (u := 149) (by decide) hdiv
    hndiv (by decide) rfl
  exact ⟨by decide, by decide, hdiv, hndiv, hdvd, hv⟩

end Papers.arxiv_2104_10713
