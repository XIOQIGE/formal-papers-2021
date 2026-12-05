module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haode Yan, Yongbo Xia, Chunlei Li, Tor
   Helleseth, Maosheng Xiong, Jinquan Luo, "The Differential Spectrum of the Power Mapping
   x^{p^n-3}", arXiv:2108.03088 (v1), https://arxiv.org/abs/2108.03088, DOI:
   https://doi.org/10.1109/tit.2022.3162334. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_03088.Frequencies
public import Papers.arxiv_2108_03088.QuarticFactorization

/-!
# Differential Spectrum of $x^{p^n - 3}$ over $\mathbb{F}_{p^n}$

This module formalizes the complete odd-characteristic differential spectrum of the power mapping
$F(x) = x^{p^n - 3}$ (`powerSubThree p n`) over $\mathbb{F}_{p^n}$ (`GaloisField p n`),
its explicit closed-form specializations for $p \in \{3, 5, 7\}$, the boundary counterexamples at
$(p, n) = (3, 1)$ and $(p, n) = (7, 1)$, and concrete intended-domain witnesses:

1. **Master differential spectrum theorem and $(p, n) = (3, 1)$ closed-form disproof**:
   combines the $3 \times 3$ moment system for $(\omega_0, \omega_1, \omega_4)$ with the closed
   evaluations of $M, \omega_2, \omega_3, \omega_5$ when $p^n > 3$, and refutes substituting the
   closed-form RHSs of $M$ and $\omega_3$ at $(3, 1)$ ($\omega_0 = 2 \neq 0$, $\omega_1 = 0 \neq
   3$).
2. **Characteristic $p = 3$ spectrum and odd-$n$ APN uniformity**: evaluates $(\omega_0, \dots,
   \omega_5)$ in $\mathbb{Q}$ and $\mathbb{N}$ for odd $n > 1$, $n \equiv 2 \pmod 4$, and positive
   $n \equiv 0 \pmod 4$, proves the `invSqMap` odd-$n$ spectrum for all odd $n \ge 1$ alongside the
   $(3, 1)$ disproof, and proves $\delta(F) = 2$ for odd $n > 1$ and $\delta(F) = 5$ for $4 \mid n$.
3. **Characteristic $p = 5$ spectrum via $\Gamma_{5,n}$**: evaluates $(\omega_0, \dots, \omega_5)$
   in $\mathbb{Q}$ in terms of `gammaSum (GaloisField 5 n)` for odd $n$, $n \equiv 2 \pmod 4$, and
   positive $n \equiv 0 \pmod 4$, plus $\delta(F) = 5$ when $n > 0$ and $n \equiv 0 \pmod 4$.
4. **Characteristic $p = 7$ spectrum, $4$-uniformity ($n > 1$), and $(7, 1)$ counterexample**:
   evaluates $(\omega_0, \dots, \omega_5)$ for all odd $n \ge 1$ and positive even $n$, proves
   $\delta(F) = 4$ (`IsDiffUniform (powerSubThree 7 n) 4`) and explicit spectrum lists for $n > 1$,
   and refutes $4$-uniformity at $(7, 1)$ ($\delta(F) = 2$, $\mathbb{S} = [2, 3, 2]$).
5. **Intended-domain joint witnesses**: evaluates $\Gamma_{p,n}$, $\lambda_{1,p^n}$, $T_1$, $M$,
   $\delta(F)$, and $\mathbb{S}(F)$ for $x^{622}$ on $\mathbb{F}_{5^4}$, $x^{3122}$ on
   $\mathbb{F}_{5^5}$, and $x^{2398}$ on $\mathbb{F}_{7^4}$.

## Main declarations

- `diffSpectrum_powerSubThree_master`,
  `diffSpectrum_powerSubThree_three_one_closed_ne`.
- `diffSpectrumFreq_powerSubThree_three_odd_rat`,
  `diffSpectrumFreq_powerSubThree_three_odd`,
  `diffSpectrumFreq_invSqMap_three_odd`,
  `diffSpectrumFreq_invSqMap_three_odd_rat`,
  `diffUniformity_powerSubThree_three_of_odd`,
  `diffSpectrumList_powerSubThree_three_of_odd`,
  `diffSpectrumFreq_powerSubThree_three_mod_four_eq_two`,
  `diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero`,
  `diffUniformity_powerSubThree_three_mod_four_eq_zero`,
  `diffSpectrumList_powerSubThree_three_mod_four_eq_zero`.
- `diffSpectrumFreq_powerSubThree_five_of_odd_rat`,
  `diffSpectrumFreq_powerSubThree_five_mod_four_eq_two_rat`,
  `diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat`,
  `diffUniformity_powerSubThree_five_mod_four_eq_zero`.
- `diffSpectrumFreq_powerSubThree_seven_of_odd`,
  `diffSpectrumFreq_powerSubThree_seven_of_even_rat`,
  `diffUniformity_powerSubThree_seven`,
  `isDiffUniform_powerSubThree_seven`,
  `diffSpectrumList_powerSubThree_seven_of_odd`,
  `diffSpectrumList_powerSubThree_seven_of_even`,
  `diffUniformity_powerSubThree_seven_one`,
  `not_isDiffUniform_powerSubThree_seven_one_four`,
  `diffSpectrumList_powerSubThree_seven_one`.
- `diffSpectrumList_powerSubThree_five_four`,
  `diffSpectrumList_powerSubThree_five_five`,
  `diffSpectrumList_powerSubThree_seven_four`.

## Source correspondence

- `main.tex` (`arXiv:2108.03088v1`):
  - Theorem 1(iii): `diffUniformity_powerSubThree_three_of_odd`,
    `diffSpectrumList_powerSubThree_three_of_odd`.
  - Theorem 15, Eq. (37): `diffSpectrum_powerSubThree_master`,
    `diffSpectrum_powerSubThree_three_one_closed_ne`.
  - Corollary 16: `diffSpectrumFreq_powerSubThree_three_odd_rat`,
    `diffSpectrumFreq_powerSubThree_three_odd`,
    `diffSpectrumFreq_invSqMap_three_odd`,
    `diffSpectrumFreq_invSqMap_three_odd_rat`,
    `diffSpectrumFreq_powerSubThree_three_one_zero_ne_cor16`,
    `diffSpectrumFreq_powerSubThree_three_mod_four_eq_two_rat`,
    `diffSpectrumFreq_powerSubThree_three_mod_four_eq_two`,
    `diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero_rat`,
    `diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero`,
    `diffUniformity_powerSubThree_three_mod_four_eq_zero`,
    `diffSpectrumList_powerSubThree_three_mod_four_eq_zero`.
  - Corollary 17: `diffSpectrumFreq_powerSubThree_five_of_odd_rat`,
    `diffSpectrumFreq_powerSubThree_five_mod_four_eq_two_rat`,
    `diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat`,
    `diffUniformity_powerSubThree_five_mod_four_eq_zero`.
  - Corollary 18: `diffSpectrumFreq_powerSubThree_seven_of_odd_rat`,
    `diffSpectrumFreq_powerSubThree_seven_of_odd`,
    `diffSpectrumFreq_powerSubThree_seven_of_even_rat`,
    `diffUniformity_powerSubThree_seven`,
    `isDiffUniform_powerSubThree_seven`,
    `diffSpectrumList_powerSubThree_seven_of_odd`,
    `diffSpectrumList_powerSubThree_seven_of_even_rat`,
    `diffSpectrumList_powerSubThree_seven_of_even`,
    `diffUniformity_powerSubThree_seven_one`,
    `not_isDiffUniform_powerSubThree_seven_one_four`,
    `diffSpectrumList_powerSubThree_seven_one`.
  - Examples 2–4 (`(5, 4), (5, 5), (7, 4)`): `gammaSum_galoisField_five_four`,
    `lambdaOneSum_galoisField_five_four`,
    `quarticAuxRootCount_one_galoisField_five_four`,
    `alternatingDiffCount_powerSubThree_five_four`,
    `diffUniformity_powerSubThree_five_four`,
    `diffSpectrumList_powerSubThree_five_four`,
    `gammaSum_galoisField_five_five`, `lambdaOneSum_galoisField_five_five`,
    `quarticAuxRootCount_one_galoisField_five_five`,
    `alternatingDiffCount_powerSubThree_five_five`,
    `diffUniformity_powerSubThree_five_five`,
    `diffSpectrumList_powerSubThree_five_five`,
    `gammaSum_galoisField_seven_four`,
    `lambdaOneSum_galoisField_seven_four`,
    `quarticAuxRootCount_one_galoisField_seven_four`,
    `alternatingDiffCount_powerSubThree_seven_four`,
    `diffUniformity_powerSubThree_seven_four`,
    `diffSpectrumList_powerSubThree_seven_four`.

## Formalization notes

- At $(p, n) = (3, 1)$, $x^{3^1 - 3} = x^0 = 1$ has $\omega_0 = 2, \omega_1 = 0, \omega_3 = 1$, so
  substituting the closed-form RHSs for $M$ and $\omega_3$ into Theorem 15 and applying
  Corollary 16(i) without $n > 1$ yield $\omega_0 = 0, \omega_1 = 3$ instead
  (`diffSpectrum_powerSubThree_three_one_closed_ne`,
  `diffSpectrumFreq_powerSubThree_three_one_zero_ne_cor16`), whereas `invSqMap` on
  $\mathbb{F}_{3^n}$ satisfies Corollary 16(i) for all odd $n \ge 1$
  (`diffSpectrumFreq_invSqMap_three_odd`).
- At $(p, n) = (7, 1)$, Corollary 18(i) holds with $\omega_4 = 0$ and $\mathbb{S} = [2, 3, 2]$,
  so $\delta(x \mapsto x^{7^1 - 3}) = 2 \neq 4$
  (`diffUniformity_powerSubThree_seven_one`,
  `not_isDiffUniform_powerSubThree_seven_one_four`); differential $4$-uniformity holds
  for all $n > 1$ (`diffUniformity_powerSubThree_seven`).
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Master Differential Spectrum Theorem and $(p, n) = (3, 1)$ Disproof -/

section Helpers

private lemma reduced_zero_one_four_eq_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    let r : ℚ := (p : ℚ) ^ n + (lambdaTwoSum (GaloisField p n) : ℚ) +
      4 * (quarticAuxRootCount (1 : GaloisField p n) : ℚ) - 5 -
      2 * (quadChar (GaloisField p n) (-1) : ℚ) -
      (quadChar (GaloisField p n) (-3) : ℚ) * (2 + (quadChar (GaloisField p n) (-3) : ℚ))
    ((diffSpectrumFreq (powerSubThree p n) 0 : ℚ) =
        r / 4 + (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) / 2 +
          (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) / 2 -
          (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) ∧
      ((diffSpectrumFreq (powerSubThree p n) 1 : ℚ) =
        (p : ℚ) ^ n - r / 3 - 4 / 3 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
          (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) +
          5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) ∧
      ((diffSpectrumFreq (powerSubThree p n) 4 : ℚ) =
        r / 12 - 1 / 6 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
          1 / 2 * (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) -
          5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) := by
  intro r
  obtain ⟨h0, h1, h4⟩ := diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat hp hn
  have hM := congrArg (Int.cast : ℤ → ℚ) (alternatingDiffCount_powerSubThree hp hn hp3)
  push_cast at hM
  have hq3 : (3 : ℚ) < (p : ℚ) ^ n := by exact_mod_cast hp3
  have hq1 : (p : ℚ) ^ n - 1 ≠ 0 := by linarith
  have hq2n : (p : ℚ) ^ (2 * n) = ((p : ℚ) ^ n) ^ 2 := by rw [mul_comm 2 n, pow_mul]
  have hnum0 : (alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * (p : ℚ) ^ (2 * n) +
      (p : ℚ) ^ n = ((p : ℚ) ^ n - 1) * r := by dsimp only [r]; rw [hM, hq2n]; ring
  have hnum1 : -(alternatingDiffCount (powerSubThree p n) : ℚ) + 5 * (p : ℚ) ^ (2 * n) -
      4 * (p : ℚ) ^ n = ((p : ℚ) ^ n - 1) * (3 * (p : ℚ) ^ n - r) := by
    dsimp only [r]; rw [hM, hq2n]; ring
  have hdiv4 : ((p : ℚ) ^ n - 1) * r / (4 * ((p : ℚ) ^ n - 1)) = r / 4 :=
    (div_eq_iff (mul_ne_zero (by norm_num) hq1)).mpr (by ring)
  have hdiv3 : ((p : ℚ) ^ n - 1) * (3 * (p : ℚ) ^ n - r) / (3 * ((p : ℚ) ^ n - 1)) =
      (p : ℚ) ^ n - r / 3 :=
    (div_eq_iff (mul_ne_zero (by norm_num) hq1)).mpr (by ring)
  have hdiv12 : ((p : ℚ) ^ n - 1) * r / (12 * ((p : ℚ) ^ n - 1)) = r / 12 :=
    (div_eq_iff (mul_ne_zero (by norm_num) hq1)).mpr (by ring)
  rw [hnum0, hdiv4] at h0; rw [hnum1, hdiv3] at h1; rw [hnum0, hdiv12] at h4
  exact ⟨h0, h1, h4⟩

private lemma eq_of_cast_rat_eq (x m : ℕ) (h : (x : ℚ) = (m : ℚ)) : x = m :=
  Nat.cast_injective h

private lemma eq_div_of_cast_rat_eq {x m d : ℕ} (hd : 0 < d) (h : (x : ℚ) = (m : ℚ) / (d : ℚ)) :
    x = m / d := by
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hm : x * d = m := by exact_mod_cast ((div_eq_iff hdq).mp h.symm).symm
  rw [← hm, Nat.mul_div_cancel _ hd]

private lemma diffUniformity_powerSubThree_eq_five_of_freq_ne_zero {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : 0 < n) (h5 : diffSpectrumFreq (powerSubThree p n) 5 ≠ 0) :
    diffUniformity (powerSubThree p n) = 5 :=
  (diffUniformity_eq_iff_of_isMulHomogeneous (isMulHomogeneous_powerSubThree p n)).mpr
    ⟨h5, fun _ hi ↦ diffSpectrumFreq_eq_zero_of_gt_diffUniformity
      ((diffUniformity_powerSubThree_le_five hp hn).trans_lt hi)⟩

private lemma diffUniformity_powerSubThree_eq_four_of_freq {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (h4 : diffSpectrumFreq (powerSubThree p n) 4 ≠ 0)
    (h5 : diffSpectrumFreq (powerSubThree p n) 5 = 0) :
    diffUniformity (powerSubThree p n) = 4 := by
  refine (diffUniformity_eq_iff_of_isMulHomogeneous (isMulHomogeneous_powerSubThree p n)).mpr
    ⟨h4, fun i hi ↦ ?_⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with rfl | hi5
  · exact h5
  · exact diffSpectrumFreq_eq_zero_of_gt_diffUniformity
      ((diffUniformity_powerSubThree_le_five hp hn).trans_lt hi5)

private lemma diffUniformity_powerSubThree_eq_two_of_freq {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (h2 : diffSpectrumFreq (powerSubThree p n) 2 ≠ 0)
    (h3 : diffSpectrumFreq (powerSubThree p n) 3 = 0)
    (h4 : diffSpectrumFreq (powerSubThree p n) 4 = 0)
    (h5 : diffSpectrumFreq (powerSubThree p n) 5 = 0) :
    diffUniformity (powerSubThree p n) = 2 := by
  refine (diffUniformity_eq_iff_of_isMulHomogeneous (isMulHomogeneous_powerSubThree p n)).mpr
    ⟨h2, fun i hi ↦ ?_⟩
  rcases (by omega : i = 3 ∨ i = 4 ∨ i = 5 ∨ 5 < i) with rfl | rfl | rfl | hi5
  · exact h3
  · exact h4
  · exact h5
  · exact diffSpectrumFreq_eq_zero_of_gt_diffUniformity
      ((diffUniformity_powerSubThree_le_five hp hn).trans_lt hi5)

private lemma diffSpectrumList_eq_of_diffUniformity_eq_two {R : Type*} [AddGroupWithOne R]
    {F : R → R} (h : diffUniformity F = 2) :
    diffSpectrumList F = [diffSpectrumFreq F 0, diffSpectrumFreq F 1, diffSpectrumFreq F 2] := by
  rw [diffSpectrumList_def, h]; rfl

private lemma diffSpectrumList_eq_of_diffUniformity_eq_four {R : Type*} [AddGroupWithOne R]
    {F : R → R} (h : diffUniformity F = 4) :
    diffSpectrumList F =
      [diffSpectrumFreq F 0, diffSpectrumFreq F 1, diffSpectrumFreq F 2,
        diffSpectrumFreq F 3, diffSpectrumFreq F 4] := by
  rw [diffSpectrumList_def, h]; rfl

private lemma diffSpectrumList_eq_of_diffUniformity_eq_five {R : Type*} [AddGroupWithOne R]
    {F : R → R} (h : diffUniformity F = 5) :
    diffSpectrumList F =
      [diffSpectrumFreq F 0, diffSpectrumFreq F 1, diffSpectrumFreq F 2,
        diffSpectrumFreq F 3, diffSpectrumFreq F 4, diffSpectrumFreq F 5] := by
  rw [diffSpectrumList_def, h]; rfl

private lemma exists_sq_eq_two_quadChar_iff_four_dvd {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (heven : Even n) (h2p : quadChar (ZMod p) 2 = -1)
    (h7p : quadChar (ZMod p) (-7) = -1) :
    (∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) ↔
      4 ∣ n := by
  have hp2 : p ≠ 2 := by omega
  have h2 : quadChar (GaloisField p n) 2 = 1 := by
    simpa only [Nat.cast_ofNat, h2p, heven.neg_one_pow] using
      quadChar_natCast_galoisField p n hp2 hn.ne' 2
  have h7 : quadChar (GaloisField p n) (-7) = 1 := by
    simpa only [Int.cast_neg, Int.cast_ofNat, h7p, heven.neg_one_pow] using
      quadChar_intCast_galoisField p n hp2 hn.ne' (-7)
  have hno2 :
      ¬ ∃ s₂ : GaloisField p 2, s₂ ^ 2 = 2 ∧ quadChar (GaloisField p 2) (-1 + 2 * s₂) = 1 := by
    rintro ⟨s₂, hs₂, hq₂⟩
    have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
    have hcharZ : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have hcharE : ringChar (GaloisField p 2) ≠ 2 := by
      rw [ringChar.eq (GaloisField p 2) p]; exact hp2
    let ι := algebraMap (ZMod p) (GaloisField p 2)
    have h2_pow_z : (2 : ZMod p) ^ (p / 2) = -1 := by
      have heul := quadChar_eq_pow_of_char_ne_two' hcharZ (2 : ZMod p)
      rw [h2p, Nat.card_zmod, Int.cast_neg, Int.cast_one] at heul; exact heul.symm
    have h2_pow : (2 : GaloisField p 2) ^ (p / 2) = -1 := by
      simpa only [ι, map_pow, map_ofNat, map_neg, map_one] using congrArg ι h2_pow_z
    have h7_pow_z : (-7 : ZMod p) ^ (p / 2) = -1 := by
      have heul := quadChar_eq_pow_of_char_ne_two' hcharZ (-7 : ZMod p)
      rw [h7p, Nat.card_zmod, Int.cast_neg, Int.cast_one] at heul; exact heul.symm
    have h7_pow : (-7 : GaloisField p 2) ^ (p / 2) = -1 := by
      simpa only [ι, map_pow, map_neg, map_ofNat, map_one] using congrArg ι h7_pow_z
    have hs₂_p : s₂ ^ p = -s₂ := by
      have hp_eq : p = 2 * (p / 2) + 1 := by rcases hodd_p with ⟨t, rfl⟩; omega
      have hpow (m : ℕ) (hm : m = 2 * (p / 2) + 1) : s₂ ^ m = (s₂ ^ 2) ^ (p / 2) * s₂ := by
        rw [hm, pow_add, pow_mul, pow_one]
      rw [hpow p hp_eq, hs₂, h2_pow, neg_one_mul]
    have h2_frob : (2 : GaloisField p 2) ^ p = 2 := by
      simpa only [ι, map_pow, map_ofNat] using congrArg ι (ZMod.pow_card (2 : ZMod p))
    have hnorm : (-1 + 2 * s₂) ^ (p + 1) = -7 := by
      have hfrob : (-1 + 2 * s₂) ^ p = -1 - 2 * s₂ := by
        rw [add_pow_char, mul_pow, hodd_p.neg_one_pow, h2_frob, hs₂_p]; ring
      rw [pow_add, pow_one, hfrob]; linear_combination -4 * hs₂
    have hexp : p ^ 2 / 2 = (p + 1) * (p / 2) := by
      rcases hodd_p with ⟨t, ht⟩
      have hdiv : p / 2 = t := by omega
      set k := (2 * t + 2) * t
      have hp2_eq : p ^ 2 = 2 * k + 1 := by dsimp only [k]; rw [ht]; ring
      rw [hp2_eq, hdiv, show p + 1 = 2 * t + 2 by omega]; omega
    have heulE := quadChar_eq_pow_of_char_ne_two' hcharE (-1 + 2 * s₂)
    rw [hq₂, Int.cast_one, GaloisField.card p 2 (by decide), hexp, pow_mul, hnorm, h7_pow] at heulE
    exact Ring.neg_one_ne_one_of_char_ne_two hcharE heulE.symm
  rw [exists_sq_eq_two_quadChar_galoisField_of_zmod_neg_one hp hn h2 h7 h2p]
  exact or_iff_right hno2

private lemma quadChar_two_zmod_three : quadChar (ZMod 3) 2 = -1 := by
  rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide

private lemma quadChar_neg_seven_zmod_three : quadChar (ZMod 3) (-7) = -1 := by
  rw [show (-7 : ZMod 3) = 2 by decide]; exact quadChar_two_zmod_three

private lemma quadChar_two_galoisField_three {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 3 n) 2 = (-1 : ℤ) ^ n := by
  simpa only [Nat.cast_ofNat, quadChar_two_zmod_three] using
    quadChar_natCast_galoisField 3 n (by decide) hn.ne' 2

private lemma quadChar_neg_one_galoisField_three {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 3 n) (-1) = (-1 : ℤ) ^ n := by
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
  rw [show (-1 : GaloisField 3 n) = 2 by linear_combination -h3]
  exact quadChar_two_galoisField_three hn

private lemma quadChar_neg_three_galoisField_three (n : ℕ) :
    quadChar (GaloisField 3 n) (-3) = 0 := by
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
  rw [show (-3 : GaloisField 3 n) = 0 by rw [neg_eq_zero]; exact h3, quadChar_zero]

end Helpers

section MasterTheorem

/-- Master odd-characteristic differential spectrum theorem for $F(x) = x^{p^n - 3}$ over
$\mathbb{F}_{p^n}$ when $p \ge 3$, $n > 0$, and $p^n > 3$: $(\omega_0, \omega_1, \omega_4)$ satisfy
the $3 \times 3$ rational moment linear system in terms of $(M, p^n, \omega_2, \omega_3, \omega_5)$
simultaneously with the closed-form character-sum evaluations of $M$, $\omega_2$, $\omega_3$, and
$\omega_5$. -/
theorem diffSpectrum_powerSubThree_master {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    ((diffSpectrumFreq (powerSubThree p n) 0 : ℚ) =
        ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * (p : ℚ) ^ (2 * n) + (p : ℚ) ^ n) /
            (4 * ((p : ℚ) ^ n - 1)) +
          (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) / 2 +
          (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) / 2 -
          (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) ∧
      ((diffSpectrumFreq (powerSubThree p n) 1 : ℚ) =
        (-(alternatingDiffCount (powerSubThree p n) : ℚ) + 5 * (p : ℚ) ^ (2 * n) -
              4 * (p : ℚ) ^ n) /
            (3 * ((p : ℚ) ^ n - 1)) -
          4 / 3 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
          (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) +
          5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) ∧
      ((diffSpectrumFreq (powerSubThree p n) 4 : ℚ) =
        ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * (p : ℚ) ^ (2 * n) + (p : ℚ) ^ n) /
            (12 * ((p : ℚ) ^ n - 1)) -
          1 / 6 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
          1 / 2 * (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) -
          5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) ∧
      ((alternatingDiffCount (powerSubThree p n) : ℤ) =
        1 + ((p : ℤ) ^ n - 1) *
          (3 * (p : ℤ) ^ n + lambdaTwoSum (GaloisField p n) +
            4 * (quarticAuxRootCount (1 : GaloisField p n) : ℤ) - 4 -
            2 * quadChar (GaloisField p n) (-1) -
            quadChar (GaloisField p n) (-3) * (2 + quadChar (GaloisField p n) (-3)))) ∧
      ((diffSpectrumFreq (powerSubThree p n) 2 : ℚ) =
        if p = 3 ∧ Even n then 0
        else if p = 3 ∧ Odd n then ((3 : ℚ) ^ n - 3) / 2
        else if p = 7 ∧ Odd n then omegaTwoBase p n + 2
        else if quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 then
          omegaTwoBase p n - 2
        else omegaTwoBase p n) ∧
      (diffSpectrumFreq (powerSubThree p n) 3 =
        if condThreeOne p n ∧ condThreeTwo p n then 4
        else if condThreeOne p n ∨ condThreeTwo p n then 2
        else 0) ∧
      ((diffSpectrumFreq (powerSubThree p n) 3 : ℚ) =
        ((quadChar (GaloisField p n) 7 : ℚ) ^ 2 * (quadChar (GaloisField p n) 3 : ℚ) ^ 2 / 2) *
          ((1 + (quadChar (GaloisField p n) 2 : ℚ)) *
              (1 - (quadChar (GaloisField p n) (-7) : ℚ)) +
            (1 + (quadChar (GaloisField p n) (-2) : ℚ)) *
              (1 + (quadChar (GaloisField p n) (-3) : ℚ)))) ∧
      (diffSpectrumFreq (powerSubThree p n) 5 =
        @ite _ (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
          ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1)
          (Classical.propDecidable _) 2 0) := by
  obtain ⟨h0, h1, h4⟩ := diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat hp hn
  exact ⟨h0, h1, h4, alternatingDiffCount_powerSubThree hp hn hp3,
    diffSpectrumFreq_powerSubThree_two_rat hp hn, diffSpectrumFreq_powerSubThree_three hp hn hp3,
    diffSpectrumFreq_powerSubThree_three_rat hp hn hp3, diffSpectrumFreq_powerSubThree_five hp hn⟩

/-- Boundary sharpness at $(p, n) = (3, 1)$: substituting the closed-form expressions for $M$ and
$\omega_3$ (together with $\omega_2 = \omega_5 = 0$) into the rational linear system produces
$\omega_0 = 0$ and $\omega_1 = 3$, whereas `powerSubThree 3 1` on $\mathbb{F}_3$ satisfies
$\omega_0 = 2$ and $\omega_1 = 0$. -/
theorem diffSpectrum_powerSubThree_three_one_closed_ne :
    let MClosed : ℚ :=
      1 + ((3 : ℚ) ^ 1 - 1) *
        (3 * (3 : ℚ) ^ 1 + (lambdaTwoSum (GaloisField 3 1) : ℚ) +
          4 * (quarticAuxRootCount (1 : GaloisField 3 1) : ℚ) - 4 -
          2 * (quadChar (GaloisField 3 1) (-1) : ℚ) -
          (quadChar (GaloisField 3 1) (-3) : ℚ) * (2 + (quadChar (GaloisField 3 1) (-3) : ℚ)))
    let ω3Closed : ℚ :=
      ((quadChar (GaloisField 3 1) 7 : ℚ) ^ 2 * (quadChar (GaloisField 3 1) 3 : ℚ) ^ 2 / 2) *
        ((1 + (quadChar (GaloisField 3 1) 2 : ℚ)) *
            (1 - (quadChar (GaloisField 3 1) (-7) : ℚ)) +
          (1 + (quadChar (GaloisField 3 1) (-2) : ℚ)) *
            (1 + (quadChar (GaloisField 3 1) (-3) : ℚ)))
    let ω0Closed : ℚ :=
      (MClosed - 2 * (3 : ℚ) ^ (2 * 1) + (3 : ℚ) ^ 1) / (4 * ((3 : ℚ) ^ 1 - 1)) +
        (diffSpectrumFreq (powerSubThree 3 1) 2 : ℚ) / 2 + ω3Closed / 2 -
        (diffSpectrumFreq (powerSubThree 3 1) 5 : ℚ)
    let ω1Closed : ℚ :=
      (-MClosed + 5 * (3 : ℚ) ^ (2 * 1) - 4 * (3 : ℚ) ^ 1) / (3 * ((3 : ℚ) ^ 1 - 1)) -
        4 / 3 * (diffSpectrumFreq (powerSubThree 3 1) 2 : ℚ) - ω3Closed +
        5 / 3 * (diffSpectrumFreq (powerSubThree 3 1) 5 : ℚ)
    ω0Closed = 0 ∧ ω1Closed = 3 ∧
      diffSpectrumFreq (powerSubThree 3 1) 0 = 2 ∧
      diffSpectrumFreq (powerSubThree 3 1) 1 = 0 ∧
      (diffSpectrumFreq (powerSubThree 3 1) 0 : ℚ) ≠ ω0Closed ∧
      (diffSpectrumFreq (powerSubThree 3 1) 1 : ℚ) ≠ ω1Closed := by
  intro MClosed ω3Closed ω0Closed ω1Closed
  have hq2 : quadChar (GaloisField 3 1) 2 = -1 := by
    simpa only [pow_one] using quadChar_two_galoisField_three (by decide : 0 < 1)
  have hqm1 : quadChar (GaloisField 3 1) (-1) = -1 := by
    simpa only [pow_one] using quadChar_neg_one_galoisField_three (by decide : 0 < 1)
  have hq3 : quadChar (GaloisField 3 1) 3 = 0 := by
    rw [show (3 : GaloisField 3 1) = 0 from CharP.cast_eq_zero (GaloisField 3 1) 3, quadChar_zero]
  have hT1 : quarticAuxRootCount (1 : GaloisField 3 1) = 0 :=
    quarticAuxRootCount_one_of_quadChar_two_neg_one hq2
  have hM : MClosed = 15 := by
    dsimp only [MClosed]
    rw [lambdaTwoSum_galoisField_three 1, hq2, hT1, hqm1, quadChar_neg_three_galoisField_three]
    norm_num
  have hω3 : ω3Closed = 0 := by dsimp only [ω3Closed]; rw [hq3]; norm_num
  have hω0c : ω0Closed = 0 := by
    dsimp only [ω0Closed]
    rw [hM, hω3, diffSpectrumFreq_powerSubThree_three_one_two,
      diffSpectrumFreq_powerSubThree_three_one_five]; norm_num
  have hω1c : ω1Closed = 3 := by
    dsimp only [ω1Closed]
    rw [hM, hω3, diffSpectrumFreq_powerSubThree_three_one_two,
      diffSpectrumFreq_powerSubThree_three_one_five]; norm_num
  refine ⟨hω0c, hω1c, diffSpectrumFreq_powerSubThree_three_one_zero,
    diffSpectrumFreq_powerSubThree_three_one_one, ?_, ?_⟩
  · rw [diffSpectrumFreq_powerSubThree_three_one_zero, hω0c]; norm_num
  · rw [diffSpectrumFreq_powerSubThree_three_one_one, hω1c]; norm_num

end MasterTheorem

/-! ### 2. Characteristic $p = 3$ Differential Spectrum and Odd-$n$ APN Uniformity -/

section CharThreeSpectrum

private lemma diffSpectrumFreq_powerSubThree_three_three_eq_zero {n : ℕ} (hn1 : 1 < n) :
    diffSpectrumFreq (powerSubThree 3 n) 3 = 0 := by
  have hp3 : 3 < 3 ^ n :=
    lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hn1)
  have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
  have hc1 : ¬ condThreeOne 3 n := by
    rw [condThreeOne_iff]; rintro ⟨h2, h7⟩
    rw [show (-7 : GaloisField 3 n) = 2 by linear_combination -3 * h3, h2] at h7; omega
  have hc2 : ¬ condThreeTwo 3 n := by
    rw [condThreeTwo_iff, quadChar_neg_three_galoisField_three]; rintro ⟨h, _⟩; omega
  rw [diffSpectrumFreq_powerSubThree_three (by decide) (by omega) hp3,
    ite_eq_right (fun h ↦ hc1 h.1), ite_eq_right (fun h ↦ h.elim hc1 hc2)]

private lemma three_even_zero_one_four_eq_rat {n : ℕ} (hn1 : 1 < n) (heven : Even n) :
    let t1 := (quarticAuxRootCount (1 : GaloisField 3 n) : ℚ)
    let ω5 := (diffSpectrumFreq (powerSubThree 3 n) 5 : ℚ)
    diffSpectrumFreq (powerSubThree 3 n) 2 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 0 : ℚ) = ((3 : ℚ) ^ n + 4 * t1 - 9) / 4 - ω5 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 1 : ℚ) =
        2 * (3 : ℚ) ^ (n - 1) + 3 - 4 / 3 * t1 + 5 / 3 * ω5 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 4 : ℚ) =
        ((3 : ℚ) ^ (n - 1) - 3) / 4 + t1 / 3 - 5 / 3 * ω5 := by
  intro t1 ω5
  have hn : 0 < n := by omega
  have hp3 : 3 < 3 ^ n :=
    lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hn1)
  have hq2 : quadChar (GaloisField 3 n) 2 = 1 := by
    rw [quadChar_two_galoisField_three hn, heven.neg_one_pow]
  have hqm1 : quadChar (GaloisField 3 n) (-1) = 1 := by
    rw [quadChar_neg_one_galoisField_three hn, heven.neg_one_pow]
  have hω2 : diffSpectrumFreq (powerSubThree 3 n) 2 = 0 := by
    rw [diffSpectrumFreq_powerSubThree_two_three hn, ite_eq_left heven]
  have hω3 := diffSpectrumFreq_powerSubThree_three_three_eq_zero hn1
  obtain ⟨h0, h1, h4⟩ := reduced_zero_one_four_eq_rat (p := 3) (by decide) hn hp3
  rw [lambdaTwoSum_galoisField_three, hq2, hqm1, quadChar_neg_three_galoisField_three,
    hω2, hω3] at h0 h1 h4
  have hpow3 : (3 : ℚ) ^ n = 3 * (3 : ℚ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  dsimp only [t1, ω5]
  refine ⟨hω2, hω3, by push_cast at h0 ⊢; linarith, ?_, ?_⟩
  · push_cast at h1 ⊢; rw [hpow3] at h1; linarith
  · push_cast at h4 ⊢; rw [hpow3] at h4; linarith

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ for odd $n > 1$. -/
theorem diffSpectrumFreq_powerSubThree_three_odd_rat {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    (diffSpectrumFreq (powerSubThree 3 n) 0 : ℚ) = ((3 : ℚ) ^ n - 3) / 2 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 3 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 2 : ℚ) = ((3 : ℚ) ^ n - 3) / 2 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 4 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 0 := by
  have hn : 0 < n := by omega
  have hp3 : 3 < 3 ^ n :=
    lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hn1)
  have hq2 : quadChar (GaloisField 3 n) 2 = -1 := by
    rw [quadChar_two_galoisField_three hn, hodd.neg_one_pow]
  have hqm1 : quadChar (GaloisField 3 n) (-1) = -1 := by
    rw [quadChar_neg_one_galoisField_three hn, hodd.neg_one_pow]
  have hT1 : quarticAuxRootCount (1 : GaloisField 3 n) = 0 :=
    quarticAuxRootCount_one_of_quadChar_two_neg_one hq2
  have hω5 : diffSpectrumFreq (powerSubThree 3 n) 5 = 0 :=
    (diffSpectrumFreq_powerSubThree_five_eq_zero_iff (by decide) hn).mpr
      fun ⟨h2, _⟩ ↦ by rw [hq2] at h2; omega
  have hω3 := diffSpectrumFreq_powerSubThree_three_three_eq_zero hn1
  have hω2 : (diffSpectrumFreq (powerSubThree 3 n) 2 : ℚ) = ((3 : ℚ) ^ n - 3) / 2 := by
    rw [diffSpectrumFreq_powerSubThree_two_rat (by decide) hn,
      ite_eq_right (fun h ↦ (Nat.not_even_iff_odd.mpr hodd) h.2), ite_eq_left ⟨rfl, hodd⟩]
  obtain ⟨h0, h1, h4⟩ := reduced_zero_one_four_eq_rat (p := 3) (by decide) hn hp3
  rw [lambdaTwoSum_galoisField_three, hq2, hT1, hqm1, quadChar_neg_three_galoisField_three,
    hω2, hω3, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, eq_of_cast_rat_eq _ _ (by push_cast at h1 ⊢; linarith),
    hω2, hω3, eq_of_cast_rat_eq _ _ (by push_cast at h4 ⊢; linarith), hω5⟩

/-- Natural-number differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ for odd $n > 1$. -/
theorem diffSpectrumFreq_powerSubThree_three_odd {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    diffSpectrumFreq (powerSubThree 3 n) 0 = (3 ^ n - 3) / 2 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 3 ∧
      diffSpectrumFreq (powerSubThree 3 n) 2 = (3 ^ n - 3) / 2 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 4 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := diffSpectrumFreq_powerSubThree_three_odd_rat hn1 hodd
  have h3_le : 3 ≤ 3 ^ n :=
    (by decide : 3 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn1)
  refine ⟨eq_div_of_cast_rat_eq (by decide : 0 < 2) ?_, h1,
    eq_div_of_cast_rat_eq (by decide : 0 < 2) ?_, h3, h4, h5⟩
  · rw [Nat.cast_sub h3_le]; push_cast; exact h0
  · rw [Nat.cast_sub h3_le]; push_cast; exact h2

private lemma diffEntry_invSqMap_galoisField_three_one (b : GaloisField 3 1) :
    diffEntry (invSqMap : GaloisField 3 1 → GaloisField 3 1) 1 b = 1 := by
  have hchar : ringChar (GaloisField 3 1) ≠ 2 := by rw [ringChar.eq (GaloisField 3 1) 3]; decide
  have hT1 : quarticAuxRootCount (1 : GaloisField 3 1) = 0 :=
    quarticAuxRootCount_one_of_quadChar_two_neg_one (by
      simpa only [pow_one] using quadChar_two_galoisField_three (by decide : 0 < 1))
  let e : GaloisField 3 1 ≃+* ZMod 3 := (GaloisField.equivZmodP 3).toRingEquiv
  have hcases : b = 0 ∨ b = 1 ∨ b = -1 := by
    rcases (by decide : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = -1) (e b) with h | h | h
    · exact Or.inl (e.injective (by rwa [map_zero]))
    · exact Or.inr (Or.inl (e.injective (by rwa [map_one])))
    · exact Or.inr (Or.inr (e.injective (by rwa [map_neg, map_one])))
  rcases hcases with rfl | rfl | rfl
  · exact diffEntry_invSqMap_one_zero hchar
  · rw [diffEntry_invSqMap_one_one hchar, hT1]
  · rw [diffEntry_invSqMap_one_neg_one hchar, quarticAuxRootCount_neg, hT1]

/-- Natural-number differential spectrum frequencies of `invSqMap` ($x \mapsto x^{-2}$) on
$\mathbb{F}_{3^n}$ for every odd $n$ (including $n = 1$). -/
theorem diffSpectrumFreq_invSqMap_three_odd {n : ℕ} (hodd : Odd n) :
    diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 0 = (3 ^ n - 3) / 2 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 1 = 3 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 2 = (3 ^ n - 3) / 2 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 3 = 0 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 4 = 0 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 5 = 0 := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
  · have hzero {i : ℕ} (hi : i ≠ 1) :
        diffSpectrumFreq (invSqMap : GaloisField 3 1 → GaloisField 3 1) i = 0 := by
      rw [diffSpectrumFreq_def]
      have hE : IsEmpty {b : GaloisField 3 1 // diffEntry invSqMap 1 b = i} :=
        ⟨fun ⟨b, hb⟩ ↦ hi (hb.symm.trans (diffEntry_invSqMap_galoisField_three_one b))⟩
      exact @Nat.card_of_isEmpty _ hE
    have hone : diffSpectrumFreq (invSqMap : GaloisField 3 1 → GaloisField 3 1) 1 = 3 := by
      rw [diffSpectrumFreq_def,
        Nat.card_congr (Equiv.subtypeUnivEquiv diffEntry_invSqMap_galoisField_three_one),
        GaloisField.card 3 1 one_ne_zero, pow_one]
    exact ⟨hzero (by decide), hone, hzero (by decide), hzero (by decide), hzero (by decide),
      hzero (by decide)⟩
  · have hp3 : 3 < 3 ^ n :=
      lt_of_lt_of_le (by decide : 3 < 3 ^ 2) (Nat.pow_le_pow_right (by decide) hn1)
    rw [← powerSubThree_eq_invSqMap hn hp3]
    exact diffSpectrumFreq_powerSubThree_three_odd hn1 hodd

/-- Rational-valued differential spectrum frequencies of `invSqMap` ($x \mapsto x^{-2}$) on
$\mathbb{F}_{3^n}$ for every odd $n$ (including $n = 1$). -/
theorem diffSpectrumFreq_invSqMap_three_odd_rat {n : ℕ} (hodd : Odd n) :
    (diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 0 : ℚ) =
        ((3 : ℚ) ^ n - 3) / 2 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 1 = 3 ∧
      (diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 2 : ℚ) =
        ((3 : ℚ) ^ n - 3) / 2 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 3 = 0 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 4 = 0 ∧
      diffSpectrumFreq (invSqMap : GaloisField 3 n → GaloisField 3 n) 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := diffSpectrumFreq_invSqMap_three_odd hodd
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have h3_le : 3 ≤ 3 ^ n := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 3) hn
  have hdiv : ((3 ^ n - 3) / 2 : ℕ) = (((3 : ℚ) ^ n - 3) / 2 : ℚ) := by
    have hmul : 2 * ((3 ^ n - 3) / 2) = 3 ^ n - 3 := by
      rcases (by decide : Odd 3).pow (n := n) with ⟨k, hk⟩; omega
    have hq := congrArg (Nat.cast : ℕ → ℚ) hmul
    rw [Nat.cast_mul, Nat.cast_sub h3_le] at hq; push_cast at hq; linarith
  exact ⟨by rw [h0, hdiv], h1, by rw [h2, hdiv], h3, h4, h5⟩

/-- Sharpness witness for $1 < n$ in `diffSpectrumFreq_powerSubThree_three_odd`: at
$(p, n) = (3, 1)$, $\omega_0(x \mapsto x^{3^1 - 3}) = 2 \neq (3^1 - 3) / 2$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_zero_ne_cor16 :
    diffSpectrumFreq (powerSubThree 3 1) 0 ≠ (3 ^ 1 - 3) / 2 := by
  rw [diffSpectrumFreq_powerSubThree_three_one_zero]; decide

/-- For odd $n > 1$, the power mapping $x \mapsto x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ is almost
perfect nonlinear: $\delta(F) = 2$. -/
theorem diffUniformity_powerSubThree_three_of_odd {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    diffUniformity (powerSubThree 3 n) = 2 := by
  obtain ⟨_, _, h2, h3, h4, h5⟩ := diffSpectrumFreq_powerSubThree_three_odd hn1 hodd
  have h9 : 9 ≤ 3 ^ n :=
    (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn1)
  refine diffUniformity_powerSubThree_eq_two_of_freq (by decide) (by omega) ?_ h3 h4 h5
  rw [h2]; omega

/-- Ordered unit-shift differential spectrum list of $x \mapsto x^{3^n - 3}$ over
$\mathbb{F}_{3^n}$ for odd $n > 1$. -/
theorem diffSpectrumList_powerSubThree_three_of_odd {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    diffSpectrumList (powerSubThree 3 n) = [(3 ^ n - 3) / 2, 3, (3 ^ n - 3) / 2] := by
  obtain ⟨h0, h1, h2, _, _, _⟩ := diffSpectrumFreq_powerSubThree_three_odd hn1 hodd
  rw [diffSpectrumList_eq_of_diffUniformity_eq_two
    (diffUniformity_powerSubThree_three_of_odd hn1 hodd), h0, h1, h2]

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ when $n \equiv 2 \pmod 4$. -/
theorem diffSpectrumFreq_powerSubThree_three_mod_four_eq_two_rat {n : ℕ} (hn4 : n % 4 = 2) :
    (diffSpectrumFreq (powerSubThree 3 n) 0 : ℚ) = ((3 : ℚ) ^ n - 9) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 2 * 3 ^ (n - 1) + 3 ∧
      diffSpectrumFreq (powerSubThree 3 n) 2 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 4 : ℚ) = ((3 : ℚ) ^ (n - 1) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 0 := by
  have hn1 : 1 < n := by omega
  have hn : 0 < n := by omega
  have heven : Even n := ⟨n / 2, by omega⟩
  have hq2 : quadChar (GaloisField 3 n) 2 = 1 := by
    rw [quadChar_two_galoisField_three hn, heven.neg_one_pow]
  have hq7 : quadChar (GaloisField 3 n) (-7) = 1 := by
    have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
    rw [show (-7 : GaloisField 3 n) = 2 by linear_combination -3 * h3]; exact hq2
  have hnosplit :
      ¬ ∃ s : GaloisField 3 n, s ^ 2 = 2 ∧ quadChar (GaloisField 3 n) (-1 + 2 * s) = 1 :=
    (exists_sq_eq_two_quadChar_iff_four_dvd (by decide) hn heven
      quadChar_two_zmod_three quadChar_neg_seven_zmod_three).not.mpr (by omega)
  have hT1 : quarticAuxRootCount (1 : GaloisField 3 n) = 0 :=
    quarticAuxRootCount_one_of_quadChar_split_neg_one hq2 hq7
      ((not_exists_sq_eq_two_quadChar_eq_one_iff hq2 hq7).mp hnosplit)
  have hω5 : diffSpectrumFreq (powerSubThree 3 n) 5 = 0 :=
    (diffSpectrumFreq_powerSubThree_five_eq_zero_iff (by decide) hn).mpr
      fun ⟨_, _, hs⟩ ↦ hnosplit hs
  obtain ⟨hω2, hω3, h0, h1, h4⟩ := three_even_zero_one_four_eq_rat hn1 heven
  rw [hT1, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, eq_of_cast_rat_eq _ _ (by push_cast at h1 ⊢; linarith),
    hω2, hω3, by push_cast at h4 ⊢; linarith, hω5⟩

/-- Natural-number differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ when $n \equiv 2 \pmod 4$. -/
theorem diffSpectrumFreq_powerSubThree_three_mod_four_eq_two {n : ℕ} (hn4 : n % 4 = 2) :
    diffSpectrumFreq (powerSubThree 3 n) 0 = (3 ^ n - 9) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 2 * 3 ^ (n - 1) + 3 ∧
      diffSpectrumFreq (powerSubThree 3 n) 2 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 4 = (3 ^ (n - 1) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := diffSpectrumFreq_powerSubThree_three_mod_four_eq_two_rat hn4
  have h9_le : 9 ≤ 3 ^ n :=
    (by decide : 9 ≤ 3 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ n))
  have h3_le : 3 ≤ 3 ^ (n - 1) :=
    (by decide : 3 ≤ 3 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ n - 1))
  refine ⟨eq_div_of_cast_rat_eq (by decide : 0 < 4) ?_, h1, h2, h3,
    eq_div_of_cast_rat_eq (by decide : 0 < 4) ?_, h5⟩
  · rw [Nat.cast_sub h9_le]; push_cast; exact h0
  · rw [Nat.cast_sub h3_le]; push_cast; exact h4

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ for positive $n \equiv 0 \pmod 4$. -/
theorem diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero_rat {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    (diffSpectrumFreq (powerSubThree 3 n) 0 : ℚ) = ((3 : ℚ) ^ n - 1) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 2 * 3 ^ (n - 1) + 1 ∧
      diffSpectrumFreq (powerSubThree 3 n) 2 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 3 n) 4 : ℚ) = ((3 : ℚ) ^ (n - 1) - 11) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 2 := by
  have hn1 : 1 < n := by omega
  have heven : Even n := ⟨n / 2, by omega⟩
  have hq2 : quadChar (GaloisField 3 n) 2 = 1 := by
    rw [quadChar_two_galoisField_three hn, heven.neg_one_pow]
  have hq7 : quadChar (GaloisField 3 n) (-7) = 1 := by
    have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
    rw [show (-7 : GaloisField 3 n) = 2 by linear_combination -3 * h3]; exact hq2
  have hsplit :
      ∃ s : GaloisField 3 n, s ^ 2 = 2 ∧ quadChar (GaloisField 3 n) (-1 + 2 * s) = 1 :=
    (exists_sq_eq_two_quadChar_iff_four_dvd (by decide) hn heven
      quadChar_two_zmod_three quadChar_neg_seven_zmod_three).mpr (Nat.dvd_of_mod_eq_zero hn4)
  have hT1 : quarticAuxRootCount (1 : GaloisField 3 n) = 4 :=
    quarticAuxRootCount_one_of_quadChar_split_one hq2 hq7 hsplit
  have hω5 : diffSpectrumFreq (powerSubThree 3 n) 5 = 2 :=
    (diffSpectrumFreq_powerSubThree_five_eq_two_iff (by decide) hn).mpr ⟨hq2, hq7, hsplit⟩
  obtain ⟨hω2, hω3, h0, h1, h4⟩ := three_even_zero_one_four_eq_rat hn1 heven
  rw [hT1, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, eq_of_cast_rat_eq _ _ (by push_cast at h1 ⊢; linarith),
    hω2, hω3, by push_cast at h4 ⊢; linarith, hω5⟩

/-- Natural-number differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ for positive $n \equiv 0 \pmod 4$. -/
theorem diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    diffSpectrumFreq (powerSubThree 3 n) 0 = (3 ^ n - 1) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 1 = 2 * 3 ^ (n - 1) + 1 ∧
      diffSpectrumFreq (powerSubThree 3 n) 2 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 3 n) 4 = (3 ^ (n - 1) - 11) / 4 ∧
      diffSpectrumFreq (powerSubThree 3 n) 5 = 2 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero_rat hn hn4
  have h1_le : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by decide)
  have h11_le : 11 ≤ 3 ^ (n - 1) :=
    (by decide : 11 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ n - 1))
  refine ⟨eq_div_of_cast_rat_eq (by decide : 0 < 4) ?_, h1, h2, h3,
    eq_div_of_cast_rat_eq (by decide : 0 < 4) ?_, h5⟩
  · rw [Nat.cast_sub h1_le]; push_cast; exact h0
  · rw [Nat.cast_sub h11_le]; push_cast; exact h4

/-- For positive $n \equiv 0 \pmod 4$, $F(x) = x^{3^n - 3}$ over $\mathbb{F}_{3^n}$ has
differential uniformity $\delta(F) = 5$. -/
theorem diffUniformity_powerSubThree_three_mod_four_eq_zero {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    diffUniformity (powerSubThree 3 n) = 5 := by
  obtain ⟨_, _, _, _, _, h5⟩ := diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero hn hn4
  exact diffUniformity_powerSubThree_eq_five_of_freq_ne_zero (by decide) hn (by rw [h5]; decide)

/-- Ordered unit-shift differential spectrum list of $x \mapsto x^{3^n - 3}$ over
$\mathbb{F}_{3^n}$ for positive $n \equiv 0 \pmod 4$. -/
theorem diffSpectrumList_powerSubThree_three_mod_four_eq_zero {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    diffSpectrumList (powerSubThree 3 n) =
      [(3 ^ n - 1) / 4, 2 * 3 ^ (n - 1) + 1, 0, 0, (3 ^ (n - 1) - 11) / 4, 2] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    diffSpectrumFreq_powerSubThree_three_mod_four_eq_zero hn hn4
  rw [diffSpectrumList_eq_of_diffUniformity_eq_five
    (diffUniformity_powerSubThree_three_mod_four_eq_zero hn hn4), h0, h1, h2, h3, h4, h5]

end CharThreeSpectrum

/-! ### 3. Characteristic $p = 5$ Differential Spectrum via $\Gamma_{5,n}$ -/

section CharFiveSpectrum

private lemma quadChar_neg_seven_zmod_five : quadChar (ZMod 5) (-7) = -1 := by
  rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide

private lemma quadChar_two_galoisField_five {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 5 n) 2 = (-1 : ℤ) ^ n := by
  simpa only [Nat.cast_ofNat, quadChar_two_zmod_five] using
    quadChar_natCast_galoisField 5 n (by decide) hn.ne' 2

private lemma quadChar_neg_seven_galoisField_five {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 5 n) (-7) = (-1 : ℤ) ^ n := by
  simpa only [Int.cast_neg, Int.cast_ofNat, quadChar_neg_seven_zmod_five] using
    quadChar_intCast_galoisField 5 n (by decide) hn.ne' (-7)

private lemma quadChar_neg_one_galoisField_five {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 5 n) (-1) = 1 := by
  have hz : quadChar (ZMod 5) (-1) = 1 := by
    rw [show (-1 : ZMod 5) = 2 ^ 2 by decide]; exact quadChar_sq_one' (by decide)
  simpa only [Int.cast_neg, Int.cast_one, hz, one_pow] using
    quadChar_intCast_galoisField 5 n (by decide) hn.ne' (-1)

private lemma quadChar_neg_three_galoisField_five {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 5 n) (-3) = (-1 : ℤ) ^ n := by
  have hz : quadChar (ZMod 5) (-3) = -1 := by
    rw [show (-3 : ZMod 5) = 2 by decide]; exact quadChar_two_zmod_five
  simpa only [Int.cast_neg, Int.cast_ofNat, hz] using
    quadChar_intCast_galoisField 5 n (by decide) hn.ne' (-3)

private lemma not_condThreeOne_five {n : ℕ} (hn : 0 < n) : ¬ condThreeOne 5 n := by
  rw [condThreeOne_iff, quadChar_two_galoisField_five hn, quadChar_neg_seven_galoisField_five hn]
  omega

private lemma diffSpectrumFreq_powerSubThree_five_two_rat {n : ℕ} (hn : 0 < n) :
    (diffSpectrumFreq (powerSubThree 5 n) 2 : ℚ) =
      ((5 : ℚ) ^ n - (gammaSum (GaloisField 5 n) : ℚ) - 3) / 4 := by
  have hnot27 : ¬ (quadChar (GaloisField 5 n) 2 = 1 ∧ quadChar (GaloisField 5 n) (-7) = -1) := by
    rw [← condThreeOne_iff]; exact not_condThreeOne_five hn
  rw [diffSpectrumFreq_powerSubThree_two_rat (by decide) hn,
    ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
    ite_eq_right (fun h ↦ by omega), ite_eq_right hnot27, omegaTwoBase_def,
    lambdaOneSum_galoisField (by decide : 5 ≠ 2) n, quadChar_neg_one_galoisField_five hn]
  push_cast; ring

private lemma diffSpectrumFreq_powerSubThree_five_three_of_even {n : ℕ} (hn : 0 < n)
    (heven : Even n) :
    diffSpectrumFreq (powerSubThree 5 n) 3 = 2 := by
  have hp3 : 3 < 5 ^ n := lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_self_pow hn.ne' 5)
  have hz6 : quadChar (ZMod 5) 6 = 1 := by rw [show (6 : ZMod 5) = 1 by decide, quadChar_one]
  have hq6 : quadChar (GaloisField 5 n) 6 = 1 := by
    simpa only [Nat.cast_ofNat, hz6, one_pow] using
      quadChar_natCast_galoisField 5 n (by decide) hn.ne' 6
  have hc1 := not_condThreeOne_five hn
  have hc2 : condThreeTwo 5 n := by
    rw [condThreeTwo_iff, quadChar_neg_three_galoisField_five hn, heven.neg_one_pow, hq6]
    exact ⟨rfl, rfl, by decide⟩
  rw [diffSpectrumFreq_powerSubThree_three (by decide) hn hp3,
    ite_eq_right (fun h ↦ hc1 h.1), ite_eq_left (Or.inr hc2)]

private lemma five_zero_one_four_eq_rat {n : ℕ} (hn : 0 < n) :
    let g := (gammaSum (GaloisField 5 n) : ℚ)
    let t1 := (quarticAuxRootCount (1 : GaloisField 5 n) : ℚ)
    let q3 := (quadChar (GaloisField 5 n) (-3) : ℚ)
    let ω3 := (diffSpectrumFreq (powerSubThree 5 n) 3 : ℚ)
    let ω5 := (diffSpectrumFreq (powerSubThree 5 n) 5 : ℚ)
    (diffSpectrumFreq (powerSubThree 5 n) 2 : ℚ) = ((5 : ℚ) ^ n - g - 3) / 4 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 0 : ℚ) =
        (3 * (5 : ℚ) ^ n + g - 19 - 2 * q3 * (2 + q3)) / 8 + t1 + ω3 / 2 - ω5 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 1 : ℚ) =
        ((5 : ℚ) ^ n + 11 + q3 * (2 + q3) - 4 * t1) / 3 - ω3 + 5 / 3 * ω5 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 4 : ℚ) =
        ((5 : ℚ) ^ n + 3 * g - 13 - 2 * q3 * (2 + q3)) / 24 + t1 / 3 - ω3 / 2 - 5 / 3 * ω5 := by
  intro g t1 q3 ω3 ω5
  have hp3 : 3 < 5 ^ n := lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_self_pow hn.ne' 5)
  have hω2 := diffSpectrumFreq_powerSubThree_five_two_rat hn
  obtain ⟨h0, h1, h4⟩ := reduced_zero_one_four_eq_rat (p := 5) (by decide) hn hp3
  rw [lambdaTwoSum_galoisField (by decide : 5 ≠ 2) n, quadChar_neg_one_galoisField_five hn, hω2]
    at h0 h1 h4
  dsimp only [g, t1, q3, ω3, ω5]
  exact ⟨hω2, by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith,
    by push_cast at h4 ⊢; linarith⟩

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{5^n - 3}$ over $\mathbb{F}_{5^n}$ for odd $n$, expressed in terms of
$\Gamma_{5,n}$ (`gammaSum (GaloisField 5 n)`). -/
theorem diffSpectrumFreq_powerSubThree_five_of_odd_rat {n : ℕ} (hodd : Odd n) :
    (diffSpectrumFreq (powerSubThree 5 n) 0 : ℚ) =
        (3 * (5 : ℚ) ^ n + (gammaSum (GaloisField 5 n) : ℚ) - 17) / 8 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 1 : ℚ) = ((5 : ℚ) ^ n + 10) / 3 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 2 : ℚ) =
        ((5 : ℚ) ^ n - (gammaSum (GaloisField 5 n) : ℚ) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 5 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 4 : ℚ) =
        ((5 : ℚ) ^ n + 3 * (gammaSum (GaloisField 5 n) : ℚ) - 11) / 24 ∧
      diffSpectrumFreq (powerSubThree 5 n) 5 = 0 := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hp3 : 3 < 5 ^ n := lt_of_lt_of_le (by decide : 3 < 5) (Nat.le_self_pow hn.ne' 5)
  have hq2 : quadChar (GaloisField 5 n) 2 = -1 := by
    rw [quadChar_two_galoisField_five hn, hodd.neg_one_pow]
  have hqm3 : quadChar (GaloisField 5 n) (-3) = -1 := by
    rw [quadChar_neg_three_galoisField_five hn, hodd.neg_one_pow]
  have hT1 : quarticAuxRootCount (1 : GaloisField 5 n) = 0 :=
    quarticAuxRootCount_one_of_quadChar_two_neg_one hq2
  have hω5 : diffSpectrumFreq (powerSubThree 5 n) 5 = 0 :=
    (diffSpectrumFreq_powerSubThree_five_eq_zero_iff (by decide) hn).mpr
      fun ⟨h2, _⟩ ↦ by rw [hq2] at h2; omega
  have hω3 : diffSpectrumFreq (powerSubThree 5 n) 3 = 0 := by
    have hc1 := not_condThreeOne_five hn
    have hc2 : ¬ condThreeTwo 5 n := by rw [condThreeTwo_iff, hqm3]; rintro ⟨h, _⟩; omega
    rw [diffSpectrumFreq_powerSubThree_three (by decide) hn hp3,
      ite_eq_right (fun h ↦ hc1 h.1), ite_eq_right (fun h ↦ h.elim hc1 hc2)]
  obtain ⟨hω2, h0, h1, h4⟩ := five_zero_one_four_eq_rat hn
  rw [hT1, hqm3, hω3, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith, hω2, hω3,
    by push_cast at h4 ⊢; linarith, hω5⟩

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{5^n - 3}$ over $\mathbb{F}_{5^n}$ when $n \equiv 2 \pmod 4$, expressed in terms of
$\Gamma_{5,n}$ (`gammaSum (GaloisField 5 n)`). -/
theorem diffSpectrumFreq_powerSubThree_five_mod_four_eq_two_rat {n : ℕ} (hn4 : n % 4 = 2) :
    (diffSpectrumFreq (powerSubThree 5 n) 0 : ℚ) =
        (3 * (5 : ℚ) ^ n + (gammaSum (GaloisField 5 n) : ℚ) - 17) / 8 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 1 : ℚ) = ((5 : ℚ) ^ n + 8) / 3 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 2 : ℚ) =
        ((5 : ℚ) ^ n - (gammaSum (GaloisField 5 n) : ℚ) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 5 n) 3 = 2 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 4 : ℚ) =
        ((5 : ℚ) ^ n + 3 * (gammaSum (GaloisField 5 n) : ℚ) - 43) / 24 ∧
      diffSpectrumFreq (powerSubThree 5 n) 5 = 0 := by
  have hn : 0 < n := by omega
  have heven : Even n := ⟨n / 2, by omega⟩
  have hq2 : quadChar (GaloisField 5 n) 2 = 1 := by
    rw [quadChar_two_galoisField_five hn, heven.neg_one_pow]
  have hq7 : quadChar (GaloisField 5 n) (-7) = 1 := by
    rw [quadChar_neg_seven_galoisField_five hn, heven.neg_one_pow]
  have hqm3 : quadChar (GaloisField 5 n) (-3) = 1 := by
    rw [quadChar_neg_three_galoisField_five hn, heven.neg_one_pow]
  have hnosplit :
      ¬ ∃ s : GaloisField 5 n, s ^ 2 = 2 ∧ quadChar (GaloisField 5 n) (-1 + 2 * s) = 1 :=
    (exists_sq_eq_two_quadChar_iff_four_dvd (by decide) hn heven
      quadChar_two_zmod_five quadChar_neg_seven_zmod_five).not.mpr (by omega)
  have hT1 : quarticAuxRootCount (1 : GaloisField 5 n) = 0 :=
    quarticAuxRootCount_one_of_quadChar_split_neg_one hq2 hq7
      ((not_exists_sq_eq_two_quadChar_eq_one_iff hq2 hq7).mp hnosplit)
  have hω5 : diffSpectrumFreq (powerSubThree 5 n) 5 = 0 :=
    (diffSpectrumFreq_powerSubThree_five_eq_zero_iff (by decide) hn).mpr
      fun ⟨_, _, hs⟩ ↦ hnosplit hs
  have hω3 := diffSpectrumFreq_powerSubThree_five_three_of_even hn heven
  obtain ⟨hω2, h0, h1, h4⟩ := five_zero_one_four_eq_rat hn
  rw [hT1, hqm3, hω3, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith, hω2, hω3,
    by push_cast at h4 ⊢; linarith, hω5⟩

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{5^n - 3}$ over $\mathbb{F}_{5^n}$ for positive $n \equiv 0 \pmod 4$, expressed in terms
of $\Gamma_{5,n}$ (`gammaSum (GaloisField 5 n)`). -/
theorem diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    (diffSpectrumFreq (powerSubThree 5 n) 0 : ℚ) =
        (3 * (5 : ℚ) ^ n + (gammaSum (GaloisField 5 n) : ℚ) - 1) / 8 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 1 : ℚ) = ((5 : ℚ) ^ n + 2) / 3 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 2 : ℚ) =
        ((5 : ℚ) ^ n - (gammaSum (GaloisField 5 n) : ℚ) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 5 n) 3 = 2 ∧
      (diffSpectrumFreq (powerSubThree 5 n) 4 : ℚ) =
        ((5 : ℚ) ^ n + 3 * (gammaSum (GaloisField 5 n) : ℚ) - 91) / 24 ∧
      diffSpectrumFreq (powerSubThree 5 n) 5 = 2 := by
  have heven : Even n := ⟨n / 2, by omega⟩
  have hq2 : quadChar (GaloisField 5 n) 2 = 1 := by
    rw [quadChar_two_galoisField_five hn, heven.neg_one_pow]
  have hq7 : quadChar (GaloisField 5 n) (-7) = 1 := by
    rw [quadChar_neg_seven_galoisField_five hn, heven.neg_one_pow]
  have hqm3 : quadChar (GaloisField 5 n) (-3) = 1 := by
    rw [quadChar_neg_three_galoisField_five hn, heven.neg_one_pow]
  have hsplit :
      ∃ s : GaloisField 5 n, s ^ 2 = 2 ∧ quadChar (GaloisField 5 n) (-1 + 2 * s) = 1 :=
    (exists_sq_eq_two_quadChar_iff_four_dvd (by decide) hn heven
      quadChar_two_zmod_five quadChar_neg_seven_zmod_five).mpr (Nat.dvd_of_mod_eq_zero hn4)
  have hT1 : quarticAuxRootCount (1 : GaloisField 5 n) = 4 :=
    quarticAuxRootCount_one_of_quadChar_split_one hq2 hq7 hsplit
  have hω5 : diffSpectrumFreq (powerSubThree 5 n) 5 = 2 :=
    (diffSpectrumFreq_powerSubThree_five_eq_two_iff (by decide) hn).mpr ⟨hq2, hq7, hsplit⟩
  have hω3 := diffSpectrumFreq_powerSubThree_five_three_of_even hn heven
  obtain ⟨hω2, h0, h1, h4⟩ := five_zero_one_four_eq_rat hn
  rw [hT1, hqm3, hω3, hω5] at h0 h1 h4
  exact ⟨by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith, hω2, hω3,
    by push_cast at h4 ⊢; linarith, hω5⟩

/-- For positive $n \equiv 0 \pmod 4$, $F(x) = x^{5^n - 3}$ over $\mathbb{F}_{5^n}$ has
differential uniformity $\delta(F) = 5$. -/
theorem diffUniformity_powerSubThree_five_mod_four_eq_zero {n : ℕ} (hn : 0 < n)
    (hn4 : n % 4 = 0) :
    diffUniformity (powerSubThree 5 n) = 5 := by
  obtain ⟨_, _, _, _, _, h5⟩ := diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat hn hn4
  exact diffUniformity_powerSubThree_eq_five_of_freq_ne_zero (by decide) hn (by rw [h5]; decide)

end CharFiveSpectrum

/-! ### 4. Characteristic $p = 7$ Spectrum, $4$-Uniformity ($n > 1$), and $(7, 1)$ Disproof -/

section CharSevenSpectrum

private lemma quadChar_neg_one_galoisField_seven {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 7 n) (-1) = (-1 : ℤ) ^ n := by
  have hz : quadChar (ZMod 7) (-1) = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
  simpa only [Int.cast_neg, Int.cast_one, hz] using
    quadChar_intCast_galoisField 7 n (by decide) hn.ne' (-1)

private lemma quadChar_neg_three_galoisField_seven {n : ℕ} (hn : 0 < n) :
    quadChar (GaloisField 7 n) (-3) = 1 := by
  have hz : quadChar (ZMod 7) (-3) = 1 := by
    rw [show (-3 : ZMod 7) = 2 ^ 2 by decide]; exact quadChar_sq_one' (by decide)
  simpa only [Int.cast_neg, Int.cast_ofNat, hz, one_pow] using
    quadChar_intCast_galoisField 7 n (by decide) hn.ne' (-3)

private lemma quadChar_neg_seven_galoisField_seven (n : ℕ) :
    quadChar (GaloisField 7 n) (-7) = 0 := by
  have h7 : (7 : GaloisField 7 n) = 0 := CharP.cast_eq_zero (GaloisField 7 n) 7
  rw [show (-7 : GaloisField 7 n) = 0 by rw [neg_eq_zero]; exact h7, quadChar_zero]

private lemma diffSpectrumFreq_powerSubThree_seven_three_five_eq_zero {n : ℕ} (hn : 0 < n) :
    diffSpectrumFreq (powerSubThree 7 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 7 n) 5 = 0 := by
  have hp3 : 3 < 7 ^ n := lt_of_lt_of_le (by decide : 3 < 7) (Nat.le_self_pow hn.ne' 7)
  have hc1 : ¬ condThreeOne 7 n := by
    rw [condThreeOne_iff, quadChar_neg_seven_galoisField_seven]; rintro ⟨_, h⟩; omega
  have hc2 : ¬ condThreeTwo 7 n := fun h ↦ (condThreeTwo_iff.mp h).2.2 rfl
  refine ⟨?_, ?_⟩
  · rw [diffSpectrumFreq_powerSubThree_three (by decide) hn hp3,
      ite_eq_right (fun h ↦ hc1 h.1), ite_eq_right (fun h ↦ h.elim hc1 hc2)]
  · exact (diffSpectrumFreq_powerSubThree_five_eq_zero_iff (by decide) hn).mpr
      fun ⟨_, h7, _⟩ ↦ by rw [quadChar_neg_seven_galoisField_seven] at h7; omega

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{7^n - 3}$ over $\mathbb{F}_{7^n}$ for every odd $n$ (including $n = 1$). -/
theorem diffSpectrumFreq_powerSubThree_seven_of_odd_rat {n : ℕ} (hodd : Odd n) :
    (diffSpectrumFreq (powerSubThree 7 n) 0 : ℚ) = (3 * (7 : ℚ) ^ n - 5) / 8 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 1 : ℚ) = ((7 : ℚ) ^ n + 2) / 3 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 2 : ℚ) = ((7 : ℚ) ^ n + 1) / 4 ∧
      diffSpectrumFreq (powerSubThree 7 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 4 : ℚ) = ((7 : ℚ) ^ n - 7) / 24 ∧
      diffSpectrumFreq (powerSubThree 7 n) 5 = 0 := by
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have hp3 : 3 < 7 ^ n := lt_of_lt_of_le (by decide : 3 < 7) (Nat.le_self_pow hn.ne' 7)
  have hqm1 : quadChar (GaloisField 7 n) (-1) = -1 := by
    rw [quadChar_neg_one_galoisField_seven hn, hodd.neg_one_pow]
  have hqm3 := quadChar_neg_three_galoisField_seven hn
  have hgam : gammaSum (GaloisField 7 n) = 0 := by
    rw [gammaSum_galoisField_seven hn, ite_eq_left hodd]
  have hT1 := quarticAuxRootCount_one_seven_of_odd hodd
  obtain ⟨hω3, hω5⟩ := diffSpectrumFreq_powerSubThree_seven_three_five_eq_zero hn
  have hω2 : (diffSpectrumFreq (powerSubThree 7 n) 2 : ℚ) = ((7 : ℚ) ^ n + 1) / 4 := by
    rw [diffSpectrumFreq_powerSubThree_two_rat (by decide) hn,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_left ⟨rfl, hodd⟩, omegaTwoBase_def, lambdaOneSum_galoisField (by decide : 7 ≠ 2) n,
      hgam, hqm3, hqm1]
    push_cast; ring
  obtain ⟨h0, h1, h4⟩ := reduced_zero_one_four_eq_rat (p := 7) (by decide) hn hp3
  rw [lambdaTwoSum_galoisField (by decide : 7 ≠ 2) n, hgam, hT1, hqm1, hqm3, hω2, hω3, hω5]
    at h0 h1 h4
  refine ⟨by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith, hω2, hω3,
    by push_cast at h4 ⊢; linarith, hω5⟩

/-- Natural-number differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{7^n - 3}$ over $\mathbb{F}_{7^n}$ for every odd $n$ (including $n = 1$). -/
theorem diffSpectrumFreq_powerSubThree_seven_of_odd {n : ℕ} (hodd : Odd n) :
    diffSpectrumFreq (powerSubThree 7 n) 0 = (3 * 7 ^ n - 5) / 8 ∧
      diffSpectrumFreq (powerSubThree 7 n) 1 = (7 ^ n + 2) / 3 ∧
      diffSpectrumFreq (powerSubThree 7 n) 2 = (7 ^ n + 1) / 4 ∧
      diffSpectrumFreq (powerSubThree 7 n) 3 = 0 ∧
      diffSpectrumFreq (powerSubThree 7 n) 4 = (7 ^ n - 7) / 24 ∧
      diffSpectrumFreq (powerSubThree 7 n) 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := diffSpectrumFreq_powerSubThree_seven_of_odd_rat hodd
  have hn : 0 < n := by rcases hodd with ⟨k, rfl⟩; omega
  have h7_le : 7 ≤ 7 ^ n := Nat.le_self_pow hn.ne' 7
  have h5_le : 5 ≤ 3 * 7 ^ n := by omega
  refine ⟨eq_div_of_cast_rat_eq (by decide : 0 < 8) ?_,
    eq_div_of_cast_rat_eq (by decide : 0 < 3) (by push_cast; exact h1),
    eq_div_of_cast_rat_eq (by decide : 0 < 4) (by push_cast; exact h2), h3,
    eq_div_of_cast_rat_eq (by decide : 0 < 24) ?_, h5⟩
  · rw [Nat.cast_sub h5_le]; push_cast; exact h0
  · rw [Nat.cast_sub h7_le]; push_cast; exact h4

/-- Rational-valued differential spectrum frequencies $(\omega_0, \dots, \omega_5)$ of
$F(x) = x^{7^n - 3}$ over $\mathbb{F}_{7^n}$ for positive even $n$. -/
theorem diffSpectrumFreq_powerSubThree_seven_of_even_rat {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (diffSpectrumFreq (powerSubThree 7 n) 0 : ℚ) =
        (3 * (7 : ℚ) ^ n - 2 * (-7 : ℚ) ^ (n / 2) - 1) / 8 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 1 : ℚ) = ((7 : ℚ) ^ n + 2) / 3 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 2 : ℚ) =
        ((7 : ℚ) ^ n + 2 * (-7 : ℚ) ^ (n / 2) - 3) / 4 ∧
      diffSpectrumFreq (powerSubThree 7 n) 3 = 0 ∧
      (diffSpectrumFreq (powerSubThree 7 n) 4 : ℚ) =
        ((7 : ℚ) ^ n - 6 * (-7 : ℚ) ^ (n / 2) + 5) / 24 ∧
      diffSpectrumFreq (powerSubThree 7 n) 5 = 0 := by
  have hp3 : 3 < 7 ^ n := lt_of_lt_of_le (by decide : 3 < 7) (Nat.le_self_pow hn.ne' 7)
  have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr heven
  have hqm1 : quadChar (GaloisField 7 n) (-1) = 1 := by
    rw [quadChar_neg_one_galoisField_seven hn, heven.neg_one_pow]
  have hqm3 := quadChar_neg_three_galoisField_seven hn
  have hgam : gammaSum (GaloisField 7 n) = -2 * (-7 : ℤ) ^ (n / 2) := by
    rw [gammaSum_galoisField_seven hn, ite_eq_right hnot_odd]
  have hT1 := quarticAuxRootCount_one_seven_of_even hn heven
  obtain ⟨hω3, hω5⟩ := diffSpectrumFreq_powerSubThree_seven_three_five_eq_zero hn
  have hnot27 : ¬ (quadChar (GaloisField 7 n) 2 = 1 ∧ quadChar (GaloisField 7 n) (-7) = -1) := by
    rw [quadChar_neg_seven_galoisField_seven]; rintro ⟨_, h⟩; omega
  have hω2 : (diffSpectrumFreq (powerSubThree 7 n) 2 : ℚ) =
      ((7 : ℚ) ^ n + 2 * (-7 : ℚ) ^ (n / 2) - 3) / 4 := by
    rw [diffSpectrumFreq_powerSubThree_two_rat (by decide) hn,
      ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega),
      ite_eq_right (fun h ↦ hnot_odd h.2), ite_eq_right hnot27, omegaTwoBase_def,
      lambdaOneSum_galoisField (by decide : 7 ≠ 2) n, hgam, hqm3, hqm1]
    push_cast; ring
  obtain ⟨h0, h1, h4⟩ := reduced_zero_one_four_eq_rat (p := 7) (by decide) hn hp3
  rw [lambdaTwoSum_galoisField (by decide : 7 ≠ 2) n, hgam, hT1, hqm1, hqm3, hω2, hω3, hω5]
    at h0 h1 h4
  refine ⟨by push_cast at h0 ⊢; linarith, by push_cast at h1 ⊢; linarith, hω2, hω3,
    by push_cast at h4 ⊢; linarith, hω5⟩

/-- For every $n > 1$, the power mapping $F(x) = x^{7^n - 3}$ over $\mathbb{F}_{7^n}$ has
differential uniformity $\delta(F) = 4$. -/
theorem diffUniformity_powerSubThree_seven {n : ℕ} (hn1 : 1 < n) :
    diffUniformity (powerSubThree 7 n) = 4 := by
  have hn : 0 < n := by omega
  obtain ⟨_, hω5⟩ := diffSpectrumFreq_powerSubThree_seven_three_five_eq_zero hn
  refine diffUniformity_powerSubThree_eq_four_of_freq (by decide) hn ?_ hω5
  by_cases hodd : Odd n
  · obtain ⟨_, _, _, _, h4, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_odd hodd
    have h49 : 49 ≤ 7 ^ n :=
      (by decide : 49 ≤ 7 ^ 2).trans (Nat.pow_le_pow_right (by decide) hn1)
    rw [h4]; omega
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    obtain ⟨_, _, _, _, h4q, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_even_rat hn heven
    rcases heven with ⟨m, hm⟩
    have hm_eq : n = 2 * m := by omega
    have hm1 : 1 ≤ m := by omega
    have hpos : (0 : ℚ) < (diffSpectrumFreq (powerSubThree 7 n) 4 : ℚ) := by
      rw [h4q, hm_eq, show 2 * m / 2 = m by omega]
      have hsq : (7 : ℚ) ^ (2 * m) = ((-7 : ℚ) ^ m) ^ 2 := by
        rw [pow_mul, show (7 : ℚ) ^ 2 = (-7 : ℚ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul]
      rw [hsq]
      by_cases hoddm : Odd m
      · have hle : (-7 : ℚ) ^ m ≤ -7 := by
          rw [hoddm.neg_pow]
          have h7m : (7 : ℚ) ≤ (7 : ℚ) ^ m := by
            exact_mod_cast (by decide : 7 ≤ 7 ^ 1).trans (Nat.pow_le_pow_right (by decide) hm1)
          linarith
        nlinarith
      · have hevenm : Even m := Nat.not_odd_iff_even.mp hoddm
        have hm2 : 2 ≤ m := by rcases hevenm with ⟨t, rfl⟩; omega
        have hge : (49 : ℚ) ≤ (-7 : ℚ) ^ m := by
          rw [hevenm.neg_pow]
          exact_mod_cast (by decide : 49 ≤ 7 ^ 2).trans (Nat.pow_le_pow_right (by decide) hm2)
        nlinarith
    exact fun h0 ↦ (ne_of_gt hpos) (by simp only [h0, Nat.cast_zero])

/-- For every $n > 1$, the power mapping $F(x) = x^{7^n - 3}$ over $\mathbb{F}_{7^n}$ is
differentially $4$-uniform. -/
theorem isDiffUniform_powerSubThree_seven {n : ℕ} (hn1 : 1 < n) :
    IsDiffUniform (powerSubThree 7 n) 4 :=
  isDiffUniform_iff.mpr (diffUniformity_powerSubThree_seven hn1)

/-- Ordered unit-shift differential spectrum list of $x \mapsto x^{7^n - 3}$ over
$\mathbb{F}_{7^n}$ for odd $n > 1$. -/
theorem diffSpectrumList_powerSubThree_seven_of_odd {n : ℕ} (hn1 : 1 < n) (hodd : Odd n) :
    diffSpectrumList (powerSubThree 7 n) =
      [(3 * 7 ^ n - 5) / 8, (7 ^ n + 2) / 3, (7 ^ n + 1) / 4, 0, (7 ^ n - 7) / 24] := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_odd hodd
  rw [diffSpectrumList_eq_of_diffUniformity_eq_four (diffUniformity_powerSubThree_seven hn1),
    h0, h1, h2, h3, h4]

/-- Rational-valued ordered unit-shift differential spectrum list of $x \mapsto x^{7^n - 3}$ over
$\mathbb{F}_{7^n}$ for positive even $n$. -/
theorem diffSpectrumList_powerSubThree_seven_of_even_rat {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (diffSpectrumList (powerSubThree 7 n)).map (Nat.cast : ℕ → ℚ) =
      [(3 * (7 : ℚ) ^ n - 2 * (-7 : ℚ) ^ (n / 2) - 1) / 8, ((7 : ℚ) ^ n + 2) / 3,
        ((7 : ℚ) ^ n + 2 * (-7 : ℚ) ^ (n / 2) - 3) / 4, 0,
        ((7 : ℚ) ^ n - 6 * (-7 : ℚ) ^ (n / 2) + 5) / 24] := by
  have hn1 : 1 < n := by rcases heven with ⟨k, rfl⟩; omega
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_even_rat hn heven
  rw [diffSpectrumList_eq_of_diffUniformity_eq_four (diffUniformity_powerSubThree_seven hn1)]
  simp only [List.map_cons, List.map_nil, h0, h1, h2, h3, Nat.cast_zero, h4]

/-- Natural-number ordered unit-shift differential spectrum list of $x \mapsto x^{7^n - 3}$ over
$\mathbb{F}_{7^n}$ for positive even $n$. -/
theorem diffSpectrumList_powerSubThree_seven_of_even {n : ℕ} (hn : 0 < n) (heven : Even n) :
    diffSpectrumList (powerSubThree 7 n) =
      if Odd (n / 2) then
        [(3 * 7 ^ n + 2 * 7 ^ (n / 2) - 1) / 8, (7 ^ n + 2) / 3,
          (7 ^ n - 2 * 7 ^ (n / 2) - 3) / 4, 0, (7 ^ n + 6 * 7 ^ (n / 2) + 5) / 24]
      else
        [(3 * 7 ^ n - 2 * 7 ^ (n / 2) - 1) / 8, (7 ^ n + 2) / 3,
          (7 ^ n + 2 * 7 ^ (n / 2) - 3) / 4, 0, (7 ^ n - 6 * 7 ^ (n / 2) + 5) / 24] := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_even_rat hn heven
  rcases heven with ⟨m, hm⟩
  have hn1 : 1 < n := by omega
  have hm_div : n / 2 = m := by omega
  have hn_mul : 7 ^ n = 7 ^ m * 7 ^ m := by rw [show n = m + m by omega, pow_add]
  have h1n : diffSpectrumFreq (powerSubThree 7 n) 1 = (7 ^ n + 2) / 3 :=
    eq_div_of_cast_rat_eq (by decide : 0 < 3) (by push_cast; exact h1)
  rw [diffSpectrumList_eq_of_diffUniformity_eq_four (diffUniformity_powerSubThree_seven hn1),
    h1n, h3]
  by_cases hoddm : Odd m
  · rw [ite_eq_left (hm_div ▸ hoddm), hm_div]
    rw [hm_div, hoddm.neg_pow] at h0 h2 h4
    have hm7 : 7 ≤ 7 ^ m := Nat.le_self_pow (by omega : m ≠ 0) 7
    have h0n : diffSpectrumFreq (powerSubThree 7 n) 0 = (3 * 7 ^ n + 2 * 7 ^ m - 1) / 8 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 8)
        (by rw [Nat.cast_sub (by nlinarith : 1 ≤ 3 * 7 ^ n + 2 * 7 ^ m)]; push_cast; linarith)
    have h2n : diffSpectrumFreq (powerSubThree 7 n) 2 = (7 ^ n - 2 * 7 ^ m - 3) / 4 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 4)
        (by rw [Nat.sub_sub, Nat.cast_sub (by nlinarith : 2 * 7 ^ m + 3 ≤ 7 ^ n)]
            push_cast; linarith)
    have h4n : diffSpectrumFreq (powerSubThree 7 n) 4 = (7 ^ n + 6 * 7 ^ m + 5) / 24 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 24) (by push_cast; linarith)
    rw [h0n, h2n, h4n]
  · rw [ite_eq_right (hm_div ▸ hoddm), hm_div]
    have hevenm : Even m := Nat.not_odd_iff_even.mp hoddm
    have hm49 : 49 ≤ 7 ^ m :=
      (by decide : 49 ≤ 7 ^ 2).trans
        (Nat.pow_le_pow_right (by decide) (by rcases hevenm with ⟨t, rfl⟩; omega))
    rw [hm_div, hevenm.neg_pow] at h0 h2 h4
    have h0n : diffSpectrumFreq (powerSubThree 7 n) 0 = (3 * 7 ^ n - 2 * 7 ^ m - 1) / 8 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 8)
        (by rw [Nat.sub_sub, Nat.cast_sub (by nlinarith : 2 * 7 ^ m + 1 ≤ 3 * 7 ^ n)]
            push_cast; linarith)
    have h2n : diffSpectrumFreq (powerSubThree 7 n) 2 = (7 ^ n + 2 * 7 ^ m - 3) / 4 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 4)
        (by rw [Nat.cast_sub (by nlinarith : 3 ≤ 7 ^ n + 2 * 7 ^ m)]; push_cast; linarith)
    have h4n : diffSpectrumFreq (powerSubThree 7 n) 4 = (7 ^ n - 6 * 7 ^ m + 5) / 24 :=
      eq_div_of_cast_rat_eq (by decide : 0 < 24)
        (by rw [Nat.cast_add, Nat.cast_sub (by nlinarith : 6 * 7 ^ m ≤ 7 ^ n)]; push_cast; linarith)
    rw [h0n, h2n, h4n]

/-- Counterexample at $(p, n) = (7, 1)$: the mapping $x \mapsto x^{7^1 - 3} = x^4$ on
$\mathbb{F}_7$ has differential uniformity $2$ rather than $4$. -/
theorem diffUniformity_powerSubThree_seven_one :
    diffUniformity (powerSubThree 7 1) = 2 := by
  obtain ⟨_, _, h2, h3, h4, h5⟩ := diffSpectrumFreq_powerSubThree_seven_of_odd odd_one
  exact diffUniformity_powerSubThree_eq_two_of_freq (by decide) (by decide)
    (by rw [h2]; decide) h3 (by rw [h4]; decide) h5

/-- Counterexample at $(p, n) = (7, 1)$: `powerSubThree 7 1` on $\mathbb{F}_7$ is not
differentially $4$-uniform. -/
theorem not_isDiffUniform_powerSubThree_seven_one_four :
    ¬ IsDiffUniform (powerSubThree 7 1) 4 := by
  rw [isDiffUniform_iff, diffUniformity_powerSubThree_seven_one]; decide

/-- Ordered unit-shift differential spectrum list of $x \mapsto x^{7^1 - 3} = x^4$ on
$\mathbb{F}_7$. -/
theorem diffSpectrumList_powerSubThree_seven_one :
    diffSpectrumList (powerSubThree 7 1) = [2, 3, 2] := by
  obtain ⟨h0, h1, h2, _, _, _⟩ := diffSpectrumFreq_powerSubThree_seven_of_odd odd_one
  rw [diffSpectrumList_eq_of_diffUniformity_eq_two diffUniformity_powerSubThree_seven_one,
    h0, h1, h2]
  rfl

end CharSevenSpectrum

/-! ### 5. Intended-Domain Joint Witnesses: $\mathbb{F}_{5^4}$, $\mathbb{F}_{5^5}$, and
$\mathbb{F}_{7^4}$ -/

section ConcreteExamples

/-- Exact evaluation $\Gamma_{5,4} = 14$ over $\mathbb{F}_{5^4}$. -/
theorem gammaSum_galoisField_five_four : gammaSum (GaloisField 5 4) = 14 := by
  have hc := gammaSum_galoisField_five_complex (by decide : 0 < 4)
  have hval : (-(-1 + 2 * Complex.I) ^ 4 - (-1 - 2 * Complex.I) ^ 4 : ℂ) = ((14 : ℤ) : ℂ) := by
    calc
      -(-1 + 2 * Complex.I) ^ 4 - (-1 - 2 * Complex.I) ^ 4
        = -2 - 48 * Complex.I ^ 2 - 32 * (Complex.I ^ 2) ^ 2 := by ring
      _ = ((14 : ℤ) : ℂ) := by rw [Complex.I_sq]; norm_num
  exact_mod_cast hc.trans hval

/-- Exact evaluation $\lambda_{1,5^4} = 13$ over $\mathbb{F}_{5^4}$. -/
theorem lambdaOneSum_galoisField_five_four : lambdaOneSum (GaloisField 5 4) = 13 := by
  rw [lambdaOneSum_galoisField (by decide : 5 ≠ 2) 4, gammaSum_galoisField_five_four,
    quadChar_neg_three_galoisField_five (by decide : 0 < 4)]
  norm_num

/-- Exact evaluation $T_1 = 4$ over $\mathbb{F}_{5^4}$. -/
theorem quarticAuxRootCount_one_galoisField_five_four :
    quarticAuxRootCount (1 : GaloisField 5 4) = 4 := by
  have hq2 : quadChar (GaloisField 5 4) 2 = 1 := by
    rw [quadChar_two_galoisField_five (by decide : 0 < 4)]; norm_num
  have hq7 : quadChar (GaloisField 5 4) (-7) = 1 := by
    rw [quadChar_neg_seven_galoisField_five (by decide : 0 < 4)]; norm_num
  have hsplit :
      ∃ s : GaloisField 5 4, s ^ 2 = 2 ∧ quadChar (GaloisField 5 4) (-1 + 2 * s) = 1 :=
    (exists_sq_eq_two_quadChar_iff_four_dvd (by decide) (by decide) (by decide)
      quadChar_two_zmod_five quadChar_neg_seven_zmod_five).mpr (by decide)
  exact quarticAuxRootCount_one_of_quadChar_split_one hq2 hq7 hsplit

/-- Exact alternating difference solution count $M = 1182481$ for $x \mapsto x^{622}$ over
$\mathbb{F}_{5^4}$. -/
theorem alternatingDiffCount_powerSubThree_five_four :
    alternatingDiffCount (powerSubThree 5 4) = 1182481 := by
  have hM := alternatingDiffCount_powerSubThree (p := 5) (n := 4) (by decide) (by decide)
    (by decide)
  rw [lambdaTwoSum_galoisField (by decide : 5 ≠ 2) 4, gammaSum_galoisField_five_four,
    quarticAuxRootCount_one_galoisField_five_four,
    quadChar_neg_one_galoisField_five (by decide : 0 < 4),
    quadChar_neg_three_galoisField_five (by decide : 0 < 4)] at hM
  omega

/-- Differential uniformity $\delta(x \mapsto x^{622}) = 5$ over $\mathbb{F}_{5^4}$. -/
theorem diffUniformity_powerSubThree_five_four :
    diffUniformity (powerSubThree 5 4) = 5 :=
  diffUniformity_powerSubThree_five_mod_four_eq_zero (by decide) (by decide)

/-- Ordered unit-shift differential spectrum $[236, 209, 152, 2, 24, 2]$ of $x \mapsto x^{622}$
over $\mathbb{F}_{5^4}$. -/
theorem diffSpectrumList_powerSubThree_five_four :
    diffSpectrumList (powerSubThree 5 4) = [236, 209, 152, 2, 24, 2] := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    diffSpectrumFreq_powerSubThree_five_mod_four_eq_zero_rat (n := 4) (by decide) (by decide)
  rw [gammaSum_galoisField_five_four] at h0 h2 h4
  rw [diffSpectrumList_eq_of_diffUniformity_eq_five diffUniformity_powerSubThree_five_four,
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 4) 0) 236 (by push_cast at h0 ⊢; linarith),
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 4) 1) 209 (by push_cast at h1 ⊢; linarith),
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 4) 2) 152 (by push_cast at h2 ⊢; linarith),
    h3,
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 4) 4) 24 (by push_cast at h4 ⊢; linarith),
    h5]

/-- Exact evaluation $\Gamma_{5,5} = 82$ over $\mathbb{F}_{5^5}$. -/
theorem gammaSum_galoisField_five_five : gammaSum (GaloisField 5 5) = 82 := by
  have hc := gammaSum_galoisField_five_complex (by decide : 0 < 5)
  have hval : (-(-1 + 2 * Complex.I) ^ 5 - (-1 - 2 * Complex.I) ^ 5 : ℂ) = ((82 : ℤ) : ℂ) := by
    calc
      -(-1 + 2 * Complex.I) ^ 5 - (-1 - 2 * Complex.I) ^ 5
        = 2 + 80 * Complex.I ^ 2 + 160 * (Complex.I ^ 2) ^ 2 := by ring
      _ = ((82 : ℤ) : ℂ) := by rw [Complex.I_sq]; norm_num
  exact_mod_cast hc.trans hval

/-- Exact evaluation $\lambda_{1,5^5} = 83$ over $\mathbb{F}_{5^5}$. -/
theorem lambdaOneSum_galoisField_five_five : lambdaOneSum (GaloisField 5 5) = 83 := by
  rw [lambdaOneSum_galoisField (by decide : 5 ≠ 2) 5, gammaSum_galoisField_five_five,
    quadChar_neg_three_galoisField_five (by decide : 0 < 5)]
  norm_num

/-- Exact evaluation $T_1 = 0$ over $\mathbb{F}_{5^5}$. -/
theorem quarticAuxRootCount_one_galoisField_five_five :
    quarticAuxRootCount (1 : GaloisField 5 5) = 0 :=
  quarticAuxRootCount_one_of_quadChar_two_neg_one (by
    rw [quadChar_two_galoisField_five (by decide : 0 < 5)]; norm_num)

/-- Exact alternating difference solution count $M = 29524925$ for $x \mapsto x^{3122}$ over
$\mathbb{F}_{5^5}$. -/
theorem alternatingDiffCount_powerSubThree_five_five :
    alternatingDiffCount (powerSubThree 5 5) = 29524925 := by
  have hM := alternatingDiffCount_powerSubThree (p := 5) (n := 5) (by decide) (by decide)
    (by decide)
  rw [lambdaTwoSum_galoisField (by decide : 5 ≠ 2) 5, gammaSum_galoisField_five_five,
    quarticAuxRootCount_one_galoisField_five_five,
    quadChar_neg_one_galoisField_five (by decide : 0 < 5),
    quadChar_neg_three_galoisField_five (by decide : 0 < 5)] at hM
  omega

/-- Differential uniformity $\delta(x \mapsto x^{3122}) = 4$ over $\mathbb{F}_{5^5}$. -/
theorem diffUniformity_powerSubThree_five_five :
    diffUniformity (powerSubThree 5 5) = 4 := by
  obtain ⟨_, _, _, _, h4, h5⟩ :=
    diffSpectrumFreq_powerSubThree_five_of_odd_rat (n := 5) (by decide)
  rw [gammaSum_galoisField_five_five] at h4
  have h4' := eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 5) 4) 140
    (by push_cast at h4 ⊢; linarith)
  exact diffUniformity_powerSubThree_eq_four_of_freq (by decide) (by decide)
    (by rw [h4']; decide) h5

/-- Ordered unit-shift differential spectrum $[1180, 1045, 760, 0, 140]$ of $x \mapsto x^{3122}$
over $\mathbb{F}_{5^5}$. -/
theorem diffSpectrumList_powerSubThree_five_five :
    diffSpectrumList (powerSubThree 5 5) = [1180, 1045, 760, 0, 140] := by
  obtain ⟨h0, h1, h2, h3, h4, _⟩ :=
    diffSpectrumFreq_powerSubThree_five_of_odd_rat (n := 5) (by decide)
  rw [gammaSum_galoisField_five_five] at h0 h2 h4
  rw [diffSpectrumList_eq_of_diffUniformity_eq_four diffUniformity_powerSubThree_five_five,
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 5) 0) 1180
      (by push_cast at h0 ⊢; linarith),
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 5) 1) 1045
      (by push_cast at h1 ⊢; linarith),
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 5) 2) 760 (by push_cast at h2 ⊢; linarith),
    h3,
    eq_of_cast_rat_eq (diffSpectrumFreq (powerSubThree 5 5) 4) 140
      (by push_cast at h4 ⊢; linarith)]

/-- Exact evaluation $\Gamma_{7,4} = -98$ over $\mathbb{F}_{7^4}$. -/
theorem gammaSum_galoisField_seven_four : gammaSum (GaloisField 7 4) = -98 := by
  rw [gammaSum_galoisField_seven (by decide : 0 < 4), ite_eq_right (by decide : ¬ Odd 4)]
  norm_num

/-- Exact evaluation $\lambda_{1,7^4} = -99$ over $\mathbb{F}_{7^4}$. -/
theorem lambdaOneSum_galoisField_seven_four : lambdaOneSum (GaloisField 7 4) = -99 := by
  rw [lambdaOneSum_galoisField (by decide : 7 ≠ 2) 4, gammaSum_galoisField_seven_four,
    quadChar_neg_three_galoisField_seven (by decide : 0 < 4)]
  norm_num

/-- Exact evaluation $T_1 = 3$ over $\mathbb{F}_{7^4}$. -/
theorem quarticAuxRootCount_one_galoisField_seven_four :
    quarticAuxRootCount (1 : GaloisField 7 4) = 3 :=
  quarticAuxRootCount_one_seven_of_even (by decide) (by decide)

/-- Exact alternating difference solution count $M = 17056801$ for $x \mapsto x^{2398}$ over
$\mathbb{F}_{7^4}$. -/
theorem alternatingDiffCount_powerSubThree_seven_four :
    alternatingDiffCount (powerSubThree 7 4) = 17056801 := by
  have hM := alternatingDiffCount_powerSubThree (p := 7) (n := 4) (by decide) (by decide)
    (by decide)
  rw [lambdaTwoSum_galoisField (by decide : 7 ≠ 2) 4, gammaSum_galoisField_seven_four,
    quarticAuxRootCount_one_galoisField_seven_four,
    quadChar_neg_one_galoisField_seven (by decide : 0 < 4),
    quadChar_neg_three_galoisField_seven (by decide : 0 < 4)] at hM
  omega

/-- Differential uniformity $\delta(x \mapsto x^{2398}) = 4$ over $\mathbb{F}_{7^4}$. -/
theorem diffUniformity_powerSubThree_seven_four :
    diffUniformity (powerSubThree 7 4) = 4 :=
  diffUniformity_powerSubThree_seven (by decide)

/-- Ordered unit-shift differential spectrum $[888, 801, 624, 0, 88]$ of $x \mapsto x^{2398}$ over
$\mathbb{F}_{7^4}$. -/
theorem diffSpectrumList_powerSubThree_seven_four :
    diffSpectrumList (powerSubThree 7 4) = [888, 801, 624, 0, 88] := by
  rw [diffSpectrumList_powerSubThree_seven_of_even (by decide) (by decide),
    ite_eq_right (by decide : ¬ Odd (4 / 2))]
  rfl

end ConcreteExamples

end Papers.arxiv_2108_03088
