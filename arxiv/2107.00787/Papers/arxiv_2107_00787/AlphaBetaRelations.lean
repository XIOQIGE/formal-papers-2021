module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Akbary, Zafer Selcuk Aygin, "Sums of
   triangular numbers and sums of squares", arXiv:2107.00787, https://arxiv.org/abs/2107.00787,
   DOI: https://doi.org/10.1016/j.jmaa.2022.126580. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00787.DivisorIdentities

/-!
# Exact Relations Between Eisenstein Coefficients `αₙ` and `βₙ`

This module proves Theorem 5.3 (`alp_rels_2`), Lemma 5.4 (`lem_b`), and Theorem 1.5 (Second
Version, `alp_rels`) of Akbary and Aygin (`arXiv:2107.00787`), expressing the Eisenstein
coefficients `α_{8n+a+3b}` in terms of `β_{8n+a+3b}`, `β_{2n+(a+3b)/4}`, and the asymptotic ratio
factors `limitRatioN`, `limitRatioNMod8`, and `limitRatioNTilde`.

## Main declarations

* `Papers.arxiv_2107_00787.alpha_eq_beta_of_not_four_dvd_add_mul_rat`,
  `Papers.arxiv_2107_00787.alpha_eq_beta_of_not_four_dvd_add_mul`,
  `Papers.arxiv_2107_00787.alpha_eq_beta_sub_of_four_dvd_add_mul_rat`,
  `Papers.arxiv_2107_00787.alpha_eq_beta_sub_of_four_dvd_add_mul`: exact rational and real
  identities relating `α` and `β` (`alp_rels_2`).
* `Papers.arxiv_2107_00787.beta_div_four_of_mod_eight_eq_four_rat`,
  `Papers.arxiv_2107_00787.beta_div_four_of_mod_eight_eq_four`,
  `Papers.arxiv_2107_00787.delta_denom_ne_zero`,
  `Papers.arxiv_2107_00787.beta_div_four_of_eight_dvd_rat`,
  `Papers.arxiv_2107_00787.beta_div_four_of_eight_dvd`: exact ratios between
  `β_{2n+(a+3b)/4}` and `β_{8n+a+3b}` (`lem_b`).
* `Papers.arxiv_2107_00787.limitRatioNTilde_denom_pos`,
  `Papers.arxiv_2107_00787.limitRatioN_denom_pos`,
  `Papers.arxiv_2107_00787.limitRatioNMod8_denom_pos`: strict positivity of the denominators of
  the limiting ratio factors.
* `Papers.arxiv_2107_00787.alpha_eq_limitRatioN_mul_beta`,
  `Papers.arxiv_2107_00787.alpha_eq_limitRatioNMod8_mul_beta`,
  `Papers.arxiv_2107_00787.alpha_eq_limitRatioNTilde_mul_beta_sub`: reformulated `α`/`β`
  identities in terms of `limitRatioN`, `limitRatioNMod8`, and `limitRatioNTilde` (`alp_rels`).

## Source correspondence

* Section 5 (`alp_rels_2`, `lem_b`) and Section 1 (`alp_rels`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2107_00787

/-! ### Theorem 5.3 (`alp_rels_2`): exact `α`/`β` identities -/

private lemma two_pow_sub_two_real {a b : ℕ} (hab4 : 4 ≤ a + b) :
    (2 : ℝ) ^ (a + b - 2) = (2 : ℝ) ^ ((a + b : ℝ) - 2) := by
  rw [show (a + b : ℝ) - 2 = ((a + b - 2 : ℕ) : ℝ) by
    rw [Nat.cast_sub (by omega : 2 ≤ a + b), Nat.cast_add, Nat.cast_ofNat],
    Real.rpow_natCast]

private lemma two_pow_half_sub_two_real {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    (2 : ℝ) ^ ((a + b - 2) / 2) = (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) := by
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
  set m := (a + b - 2) / 2
  have hm : (a + b : ℝ) - 2 = 2 * (m : ℝ) := by
    have hm_nat : a + b = 2 * m + 2 := by omega
    have hcast : ((a + b : ℕ) : ℝ) = ((2 * m + 2 : ℕ) : ℝ) := congrArg Nat.cast hm_nat
    push_cast at hcast
    linarith
  rw [hm, show 2 * (m : ℝ) / 2 = (m : ℝ) by ring, Real.rpow_natCast]

private lemma rpow_half_sub_two_eq {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) :
    (2 : ℝ) ^ (((a + b - 2 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ ((a + b - 2) / 2) := by
  rw [Nat.cast_sub (by omega : 2 ≤ a + b), Nat.cast_add, Nat.cast_ofNat,
    ← two_pow_half_sub_two_real hab4 hab]

private lemma four_dvd_cos_eq_real {m : ℕ} (h4 : 4 ∣ m) :
    Real.cos (Real.pi * (m : ℝ) / 4) = (-1 : ℝ) ^ (m / 4) := by
  obtain ⟨q, rfl⟩ := h4
  rw [Nat.mul_div_right _ (by decide), Nat.cast_mul, Nat.cast_ofNat,
    show Real.pi * (4 * (q : ℝ)) / 4 = (q : ℝ) * Real.pi by ring, Real.cos_nat_mul_pi]

/-- Rational proportionality `α_{8n+a+3b} = 2 β_{8n+a+3b} / (2^(a+b) (2^(a+b-2) + 1))` when
`4 ≤ a + b`, `Even (a + b)`, and `¬ 4 ∣ a + 3 * b`. -/
theorem alpha_eq_beta_of_not_four_dvd_add_mul_rat {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : ¬ 4 ∣ a + 3 * b) (n : ℕ) :
    alpha a b (8 * n + a + 3 * b) =
      2 * beta a b (8 * n + a + 3 * b) /
        ((2 : ℚ) ^ (a + b) * ((2 : ℚ) ^ (a + b - 2) + 1)) := by
  set m := 8 * n + a + 3 * b
  have hm0 : m ≠ 0 := eight_mul_add_ne_zero hab4 n
  have he1 : m.factorization 2 = 1 := factorization_two_eq_one_of_not_four_dvd hab4 hab h4 n
  set n₂ := m / 2 ^ (m.factorization 2)
  have hm_eq : m = 2 ^ 1 * n₂ := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    simpa only [n₂, he1] using h
  have hn₂ : ¬ 2 ∣ n₂ := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hn₂_eq : n₂ = 4 * n + (a + 3 * b) / 2 := by
    have h2 : 2 ∣ a + 3 * b := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
      rw [show a + 3 * b = a + b + 2 * b by ring, ht]; exact ⟨t + b, by ring⟩
    omega
  have hchi : chiNeg4Rat n₂ = (-1 : ℚ) ^ ((a + 3 * b - 2) / 4) := by
    have h2 : 2 ∣ a + 3 * b := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
      rw [show a + 3 * b = a + b + 2 * b by ring, ht]; exact ⟨t + b, by ring⟩
    set q := (a + 3 * b - 2) / 4
    have hq_eq : a + 3 * b = 4 * q + 2 := by omega
    have hdiv2 : (a + 3 * b) / 2 = 2 * q + 1 := by omega
    rw [hn₂_eq, hdiv2]
    rcases Nat.even_or_odd q with ⟨r, hqr⟩ | ⟨r, hqr⟩
    · rw [hqr]
      have hz : ((4 * n + (2 * (r + r) + 1) : ℕ) : ZMod 4) = 1 := by
        rw [show 4 * n + (2 * (r + r) + 1) = 4 * (n + r) + 1 by ring, Nat.cast_add,
          Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide]; simp
      rw [hz, map_one, show r + r = 2 * r by ring, pow_mul]; norm_num
    · rw [hqr]
      have hz : ((4 * n + (2 * (2 * r + 1) + 1) : ℕ) : ZMod 4) = 3 := by
        rw [show 4 * n + (2 * (2 * r + 1) + 1) = 4 * (n + r) + 3 by ring, Nat.cast_add,
          Nat.cast_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide]; simp
      rw [hz, chiNeg4Rat_three, pow_add, pow_mul, pow_one]; norm_num
  have hchi3 : 3 ∣ n₂ →
      chiNeg4Rat ((n₂ / 3 : ℕ) : ZMod 4) = -(-1 : ℚ) ^ ((a + 3 * b - 2) / 4) := by
    intro h3
    have hmul : chiNeg4Rat n₂ = chiNeg4Rat 3 * chiNeg4Rat ((n₂ / 3 : ℕ) : ZMod 4) := by
      conv_lhs => rw [← Nat.mul_div_cancel' h3, Nat.cast_mul, map_mul, Nat.cast_ofNat]
    rw [chiNeg4Rat_three, hchi] at hmul
    linarith
  have hden : (2 : ℚ) ^ (a + b) * ((2 : ℚ) ^ (a + b - 2) + 1) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  rcases Nat.even_or_odd a with ha | ha
  · have h4ab : ¬ 4 ∣ a + b := by
      intro h4'
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha
      obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab
      exact h4 (by omega : 4 ∣ a + 3 * b)
    rw [alpha_of_even_not_four_dvd hab4 hab ha h4ab hm0,
      beta_of_even_not_four_dvd hab4 hab ha h4ab hm0, hm_eq]
    set k := (a + b - 2) / 4
    have hab_eq : a + b = 4 * k + 2 := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
    have hcop1 : (2 ^ 1).Coprime n₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr hn₂).pow_left 1
    have h2a := sigmaDivRat_two_pow_one (2 * k) 1 1 2 (by decide) hn₂ chi1Rat chiNeg4Rat
    have h4a := sigmaDivRat_two_pow_one (2 * k) 1 2 4 (by decide) hn₂ chi1Rat chiNeg4Rat
    have h2b := sigmaDivRat_two_pow_one (2 * k) 1 1 2 (by decide) hn₂ chiNeg4Rat chi1Rat
    have h4b := sigmaDivRat_two_pow_one (2 * k) 1 2 4 (by decide) hn₂ chiNeg4Rat chi1Rat
    have h6a := sigmaDivRat_two_pow_three (2 * k) 1 1 6 (by decide) hn₂ chi1Rat chiNeg4Rat
    have h12a := sigmaDivRat_two_pow_three (2 * k) 1 2 12 (by decide) hn₂ chi1Rat chiNeg4Rat
    have h6b := sigmaDivRat_two_pow_three (2 * k) 1 1 6 (by decide) hn₂ chiNeg4Rat chi1Rat
    have h12b := sigmaDivRat_two_pow_three (2 * k) 1 2 12 (by decide) hn₂ chiNeg4Rat chi1Rat
    have h1a := sigmaTwistedRat_mul_of_coprime (k := 2 * k) chi1Rat chiNeg4Rat hcop1
    have h1b := sigmaTwistedRat_mul_of_coprime (k := 2 * k) chiNeg4Rat chi1Rat hcop1
    have h3a := sigmaDivRat_two_pow_three (2 * k) 1 0 3 (by decide) hn₂ chi1Rat chiNeg4Rat
    have h3b := sigmaDivRat_two_pow_three (2 * k) 1 0 3 (by decide) hn₂ chiNeg4Rat chi1Rat
    dsimp only
    rw [h2a, h4a, h2b, h4b, h6a, h12a, h6b, h12b, h1a, h1b, h3a, h3b]
    have hdiv3 : (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chiNeg4Rat chi1Rat (n₂ / 3) else 0) =
        -(-1 : ℚ) ^ ((a + 3 * b - 2) / 4) *
          (if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0) := by
      split_ifs with h3n
      · have hn3 : ¬ 2 ∣ n₂ / 3 := fun h ↦ hn₂ (h.trans (Nat.div_dvd_of_dvd h3n))
        rw [sigmaTwistedRat_chiNeg4_chi1 hn3, hchi3 h3n]
      · simp
    rw [sigmaTwistedRat_chiNeg4_chi1 hn₂, hchi, hdiv3]
    simp only [sigmaTwistedRat_chi1_chiNeg4_two_pow, sigmaTwistedRat_chiNeg4_chi1_two_pow]
    set s := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4)
    set B := chiNeg4Rat.generalizedBernoulli (2 * k + 1)
    set S1 := sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat n₂
    set S3 := if 3 ∣ n₂ then sigmaTwistedRat (2 * k) chi1Rat chiNeg4Rat (n₂ / 3) else 0
    set p : ℚ := (2 : ℚ) ^ (2 * k)
    have h4k_exp : (2 : ℚ) ^ (a + b) = 4 * p ^ 2 := by
      rw [hab_eq, pow_add, show 4 * k = (2 * k) * 2 by ring, pow_mul]
      dsimp [p]; ring
    have h4k2_exp : (2 : ℚ) ^ (a + b - 2) = p ^ 2 := by
      rw [hab_eq, show 4 * k + 2 - 2 = (2 * k) * 2 by omega, pow_mul]
    have h4k2_pow : (2 : ℚ) ^ (4 * k + 2) = 4 * p ^ 2 := by
      rw [pow_add, show 4 * k = (2 * k) * 2 by ring, pow_mul]
      dsimp [p]; ring
    have h3_pow : (3 : ℚ) ^ (2 * k + 1) = 3 * (3 : ℚ) ^ (2 * k) := by rw [pow_succ']
    have hp_ne : p ≠ 0 := by dsimp [p]; positivity
    have hden_ne : (3 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
    have hden2_ne : p ^ 2 + 1 ≠ 0 := by positivity
    have hB_ne : B ≠ 0 := chiNeg4Rat_generalizedBernoulli_ne_zero k
    simp only [le_refl, show ¬ (2 : ℕ) ≤ 1 by decide, Nat.zero_le, Nat.sub_self, Nat.sub_zero,
      ↓reduceIte, one_mul, zero_mul, add_zero, mul_zero, pow_zero, sub_self]
    rw [h4k_exp, h4k2_exp, h4k2_pow, h3_pow]
    have h3ne' : (3 : ℚ) * 3 ^ (2 * k) + 1 ≠ 0 := by positivity
    change _ * _ = 2 * (_ * (_ * (S1 + s * p * (p * (s * S1))) +
      _ * (S3 - s * p * (p * (-s * S3)))))
    rcases neg_one_pow_eq_or ℚ ((a + 3 * b - 2) / 4) with hs | hs
    · change s = 1 at hs
      rw [hs]
      field_simp
      ring
    · change s = -1 at hs
      rw [hs]
      field_simp
      ring
  · have h4ab : 4 ∣ a + b := by
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab
      have hbo : Odd b := by rw [Nat.odd_iff]; omega
      obtain ⟨t, ht⟩ := hbo
      by_contra h4'; exact h4 (by omega : 4 ∣ a + 3 * b)
    rw [alpha_of_odd_four_dvd hab4 ha h4ab hm0, beta_of_odd_four_dvd hab4 ha h4ab hm0, hm_eq]
    set k := (a + b) / 4
    have hk : 1 ≤ k := by omega
    have hab_eq : a + b = 4 * k := by omega
    have hcop1 : (2 ^ 1).Coprime n₂ := (Nat.prime_two.coprime_iff_not_dvd.mpr hn₂).pow_left 1
    have h2_1 := sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn₂ chi1Rat chi12Rat
    have h2_2 := sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn₂ chiNeg3Rat chiNeg4Rat
    have h2_3 := sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn₂ chiNeg4Rat chiNeg3Rat
    have h2_4 := sigmaDivRat_two_pow_one (2 * k - 1) 1 1 2 (by decide) hn₂ chi12Rat chi1Rat
    have h4_1 := sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn₂ chi1Rat chi12Rat
    have h4_2 := sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn₂ chiNeg3Rat chiNeg4Rat
    have h4_3 := sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn₂ chiNeg4Rat chiNeg3Rat
    have h4_4 := sigmaDivRat_two_pow_one (2 * k - 1) 1 2 4 (by decide) hn₂ chi12Rat chi1Rat
    have h0_1 := sigmaTwistedRat_mul_of_coprime (k := 2 * k - 1) chi1Rat chi12Rat hcop1
    have h0_2 := sigmaTwistedRat_mul_of_coprime (k := 2 * k - 1) chiNeg3Rat chiNeg4Rat hcop1
    have h0_3 := sigmaTwistedRat_mul_of_coprime (k := 2 * k - 1) chiNeg4Rat chiNeg3Rat hcop1
    have h0_4 := sigmaTwistedRat_mul_of_coprime (k := 2 * k - 1) chi12Rat chi1Rat hcop1
    dsimp only
    rw [h2_1, h2_2, h2_3, h2_4, h4_1, h4_2, h4_3, h4_4, h0_1, h0_2, h0_3, h0_4]
    rw [sigmaTwistedRat_chiNeg4_chiNeg3 hn₂, sigmaTwistedRat_chi12_chi1 hn₂, hchi]
    simp only [sigmaTwistedRat_chi1_chi12_two_pow, sigmaTwistedRat_chiNeg3_chiNeg4_two_pow,
      sigmaTwistedRat_chiNeg4_chiNeg3_two_pow, sigmaTwistedRat_chi12_chi1_two_pow]
    set s := (-1 : ℚ) ^ ((a + 3 * b - 2) / 4)
    set B := chi12Rat.generalizedBernoulli (2 * k)
    set S1 := sigmaTwistedRat (2 * k - 1) chi1Rat chi12Rat n₂
    set S2 := sigmaTwistedRat (2 * k - 1) chiNeg3Rat chiNeg4Rat n₂
    set p : ℚ := (2 : ℚ) ^ (2 * k - 1)
    have h4k_exp : (2 : ℚ) ^ (a + b) = 4 * p ^ 2 := by
      rw [hab_eq, show 4 * k = 2 + (2 * k - 1) * 2 by omega, pow_add, pow_mul]
      dsimp [p]; ring
    have h4k2_exp : (2 : ℚ) ^ (a + b - 2) = p ^ 2 := by
      rw [hab_eq, show 4 * k - 2 = (2 * k - 1) * 2 by omega, pow_mul]
    have h4k_pow : (2 : ℚ) ^ (4 * k) = 4 * p ^ 2 := by
      rw [show 4 * k = 2 + (2 * k - 1) * 2 by omega, pow_add, pow_mul]
      dsimp [p]; ring
    have hp_ne : p ≠ 0 := by dsimp [p]; positivity
    have hB_ne : B ≠ 0 := chi12Rat_generalizedBernoulli_ne_zero hk
    simp only [le_refl, show ¬ (2 : ℕ) ≤ 1 by decide, Nat.sub_self, ↓reduceIte, pow_zero, pow_one,
      one_mul, zero_mul, neg_mul, mul_zero, add_zero]
    rw [h4k_exp, h4k2_exp, h4k_pow]
    change _ * _ = 2 * (_ * (S1 + (-3) ^ ((a - 1) / 2) * (-S2) +
      -(s * p * (-(p * (s * S1)) + (-3) ^ ((a - 1) / 2) * (p * (s * S2))))))
    rcases neg_one_pow_eq_or ℚ ((a + 3 * b - 2) / 4) with hs | hs
    · change s = 1 at hs
      rw [hs]
      field_simp
      ring
    · change s = -1 at hs
      rw [hs]
      field_simp
      ring

/-- Real proportionality `α_{8n+a+3b} = 2 β_{8n+a+3b} / (2^(a+b) (2^(a+b-2) + 1))` when
`4 ≤ a + b`, `Even (a + b)`, and `¬ 4 ∣ a + 3 * b`. -/
theorem alpha_eq_beta_of_not_four_dvd_add_mul {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : ¬ 4 ∣ a + 3 * b) (n : ℕ) :
    (alpha a b (8 * n + a + 3 * b) : ℝ) =
      2 * (beta a b (8 * n + a + 3 * b) : ℝ) /
        ((2 : ℝ) ^ (a + b) * ((2 : ℝ) ^ (a + b - 2) + 1)) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (alpha_eq_beta_of_not_four_dvd_add_mul_rat hab4 hab h4 n)
  push_cast at hq
  exact hq

/-- Rational difference relation expressing `α_{8n+a+3b}` via `β_{8n+a+3b} - β_{2n+(a+3b)/4}`
when `4 ≤ a + b`, `Even (a + b)`, and `4 ∣ a + 3 * b`. -/
theorem alpha_eq_beta_sub_of_four_dvd_add_mul_rat {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    alpha a b (8 * n + a + 3 * b) =
      2 * (beta a b (8 * n + a + 3 * b) - beta a b (2 * n + (a + 3 * b) / 4)) /
        ((2 : ℚ) ^ (a + b) *
          ((2 : ℚ) ^ (a + b - 2) +
            (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4))) := by
  set m := 8 * n + a + 3 * b
  have hm0 : m ≠ 0 := eight_mul_add_ne_zero hab4 n
  set e := m.factorization 2
  set n₂ := m / 2 ^ e
  have hm_eq : m = 2 ^ e * n₂ := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
  have hn₂ : ¬ 2 ∣ n₂ := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have he2 : 2 ≤ e := two_le_factorization_two_of_four_dvd hab4 h4 n
  have hdiv4 : 2 * n + (a + 3 * b) / 4 = 2 ^ (e - 2) * n₂ := by
    rw [← div_four_eq_two_pow_sub_two_mul hm_eq he2]
    obtain ⟨q, hq⟩ := h4
    rw [show m = 8 * n + (a + 3 * b) by ring, hq, Nat.mul_div_right _ (by decide),
      show 8 * n + 4 * q = 4 * (2 * n + q) by ring, Nat.mul_div_right _ (by decide)]
  have hs_iff : (-1 : ℚ) ^ ((a + 3 * b) / 4) = 1 ↔ 3 ≤ e :=
    neg_one_pow_div_four_eq_one_iff hab4 h4 n
  have hs_ite : (-1 : ℚ) ^ ((a + 3 * b) / 4) = if e = 2 then -1 else 1 := by
    by_cases h3e : 3 ≤ e
    · have h1 := hs_iff.mpr h3e
      have he2ne : e ≠ 2 := by omega
      simp [h1, he2ne]
    · have heq : e = 2 := by omega
      have hne1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) ≠ 1 := fun h ↦ h3e (hs_iff.mp h)
      have hneg1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 :=
        (neg_one_pow_eq_or ℚ ((a + 3 * b) / 4)).resolve_left hne1
      simp [hneg1, heq]
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := by obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hab; exact ⟨s - r, by omega⟩
    have h4ab : 4 ∣ a + b := by
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha
      obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hb
      obtain ⟨q, hq⟩ := h4
      have : 2 ∣ r + s := by omega
      obtain ⟨t, ht⟩ := this
      exact ⟨t, by omega⟩
    set k := (a + b) / 4 with hk_def
    have hab_eq : a + b = 4 * k := by omega
    have hk : 1 ≤ k := by omega
    have hb1 : (-1 : ℚ) ^ b = 1 := hb.neg_one_pow
    have hden_ne : (2 : ℚ) ^ (a + b) * ((2 : ℚ) ^ (a + b - 2) +
        (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4)) ≠ 0 := by
      rw [hb1, one_mul, hab_eq, show (4 * k - 2) / 2 = 2 * k - 1 by omega]
      have hpow : (2 : ℚ) ^ (2 * k - 1) < (2 : ℚ) ^ (4 * k - 2) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * k - 1) := by positivity
      rcases neg_one_pow_eq_or ℚ ((a + 3 * b) / 4) with hs1 | hs1 <;> rw [hs1] <;>
        exact mul_ne_zero (by positivity) (by linarith)
    rw [eq_div_iff hden_ne, hm_eq, hdiv4]
    have ha_f := alpha_case1_factored hab4 ha h4ab he2 hn₂ hs_ite
    have hb_hi := beta_case1_factored (e := e) hab4 ha h4ab hn₂
    have hb_lo := beta_case1_factored (e := e - 2) hab4 ha h4ab hn₂
    dsimp only at ha_f hb_hi hb_lo
    set r : ℚ := (2 : ℚ) ^ (2 * k - 1) with hr_def
    rw [← hk_def] at ha_f hb_hi hb_lo
    have hr2 : (2 : ℚ) ^ (2 * k) = 2 * r := by
      rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ', ← hr_def]
    have h2_4k : (2 : ℚ) ^ (4 * k) = 4 * r ^ 2 := by
      rw [show 4 * k = (2 * k) * 2 by omega, pow_mul, hr2]; ring
    have h2_4k2 : (2 : ℚ) ^ (4 * k - 2) = r ^ 2 := by
      rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, pow_mul, ← hr_def]
    have hden1 : (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) ≠ (0 : ℚ) := by
      have h2k : (1 : ℚ) < 2 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      have h3k : (1 : ℚ) < 3 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      exact mul_ne_zero (by linarith) (by linarith)
    rw [hb1, one_mul, hab_eq, show (4 * k - 2) / 2 = 2 * k - 1 by omega, ← hr_def]
    by_cases h3e : 3 ≤ e
    · have hs1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = 1 := hs_iff.mpr h3e
      have he2ne : e ≠ 2 := by omega
      rw [ha_f, hb_hi.2.2 (by omega) hs1, hb_lo.2.2 (by omega) hs1, hs1]
      simp only [he2ne, ↓reduceIte]
      have hsplit : ∑ j ∈ Finset.range (e + 1), r ^ j -
          ∑ j ∈ Finset.range (e - 2 + 1), r ^ j = r ^ (e - 3) * (r ^ 2 + r ^ 3) := by
        rw [show e + 1 = (e - 2 + 1) + 2 by omega, Finset.sum_range_add, add_sub_cancel_left,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h1 : e - 2 + 1 + 0 = (e - 3) + 2 := by omega
        have h2 : e - 2 + 1 + 1 = (e - 3) + 3 := by omega
        rw [h2, h1, pow_add, pow_add]; ring
      have hr_ne : r ≠ 0 := by rw [hr_def]; positivity
      rw [h2_4k2, h2_4k, hr2]
      have hden1' : (2 * r - 1) * (3 ^ (2 * k) - 1) ≠ (0 : ℚ) := by rwa [← hr2]
      have hlhs : (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
          (2 * r * r ^ (e - 3) / (4 * r ^ 2 * ((2 * r - 1) * (3 ^ (2 * k) - 1))) *
            oddFactor1 k ((-3) ^ (a / 2)) n₂) * (4 * r ^ 2 * (r ^ 2 + r * 1)) =
        (-(4 * k : ℚ)) / chi1Rat.generalizedBernoulli (2 * k) *
          oddFactor1 k ((-3) ^ (a / 2)) n₂ / ((2 * r - 1) * (3 ^ (2 * k) - 1)) *
          (2 * (r ^ (e - 3) * (r ^ 2 + r ^ 3))) := by
        field_simp; ring
      rw [hlhs, ← hsplit]
      ring
    · have heq : e = 2 := by omega
      have heq2 : e - 2 = 0 := by omega
      have hns1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 := by rw [hs_ite]; simp [heq]
      rw [ha_f, hb_hi.2.1 heq hns1, hb_lo.1 heq2 hns1, hns1]
      simp only [heq, ↓reduceIte, h2_4k, h2_4k2]
      field_simp; ring
  · have hbo : Odd b := by
      obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; exact ⟨s - r - 1, by omega⟩
    have h4ab : ¬ 4 ∣ a + b := by
      intro h4'; obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hbo
      obtain ⟨q, hq⟩ := h4'; omega
    set k := (a + b - 2) / 4 with hk_def
    have hab_eq : a + b = 4 * k + 2 := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
    have hk : 1 ≤ k := by omega
    have hb1 : (-1 : ℚ) ^ b = -1 := hbo.neg_one_pow
    have hden_ne : (2 : ℚ) ^ (a + b) * ((2 : ℚ) ^ (a + b - 2) +
        (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4)) ≠ 0 := by
      rw [hb1, hab_eq, show (4 * k + 2 - 2) / 2 = 2 * k by omega,
        show 4 * k + 2 - 2 = 4 * k by omega]
      have hpow : (2 : ℚ) ^ (2 * k) < (2 : ℚ) ^ (4 * k) :=
        pow_lt_pow_right₀ (by norm_num) (by omega)
      have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * k) := by positivity
      rcases neg_one_pow_eq_or ℚ ((a + 3 * b) / 4) with hs1 | hs1 <;> rw [hs1] <;>
        exact mul_ne_zero (by positivity) (by linarith)
    rw [eq_div_iff hden_ne, hm_eq, hdiv4]
    have ha_f := alpha_case3_factored hab4 hab ha h4ab he2 hn₂ hs_ite
    have hb_hi := beta_case3_factored (e := e) hab4 hab ha h4ab hn₂
    have hb_lo := beta_case3_factored (e := e - 2) hab4 hab ha h4ab hn₂
    dsimp only at ha_f hb_hi hb_lo
    set p : ℚ := (2 : ℚ) ^ (2 * k) with hp_def
    rw [← hk_def] at ha_f hb_hi hb_lo
    have hp2 : (2 : ℚ) ^ (2 * k + 1) = 2 * p := by rw [pow_succ', ← hp_def]
    have h4k : (2 : ℚ) ^ (4 * k) = p ^ 2 := by
      rw [show 4 * k = (2 * k) * 2 by omega, pow_mul, ← hp_def]
    have h4k2 : (2 : ℚ) ^ (4 * k + 2) = 4 * p ^ 2 := by rw [pow_add, h4k]; ring
    have hden1 : (2 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
    rw [hb1, hab_eq, show (4 * k + 2 - 2) / 2 = 2 * k by omega,
      show 4 * k + 2 - 2 = 4 * k by omega, ← hp_def]
    by_cases h3e : 3 ≤ e
    · have hs1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = 1 := hs_iff.mpr h3e
      have he2ne : e ≠ 2 := by omega
      rw [ha_f, hb_hi.2.2 (by omega) hs1, hb_lo.2.2 (by omega) hs1, hs1]
      simp only [he2ne, ↓reduceIte]
      have hsign : (-1 : ℚ) ^ (e - 2) = (-1 : ℚ) ^ e := by
        conv_rhs => rw [show e = (e - 2) + 2 by omega, pow_add]
        norm_num
      have hsplit : ∑ j ∈ Finset.range (e + 1), (-p) ^ j -
          ∑ j ∈ Finset.range (e - 2 + 1), (-p) ^ j = (-p) ^ (e - 3) * (p ^ 2 - p ^ 3) := by
        rw [show e + 1 = (e - 2 + 1) + 2 by omega, Finset.sum_range_add, add_sub_cancel_left,
          Finset.sum_range_succ, Finset.sum_range_one]
        have h1 : e - 2 + 1 + 0 = (e - 3) + 2 := by omega
        have h2 : e - 2 + 1 + 1 = (e - 3) + 3 := by omega
        rw [h2, h1, pow_add, pow_add]; ring
      have hflip : (-p) ^ (e - 3) * (-1 : ℚ) ^ e = -p ^ (e - 3) := by
        calc (-p) ^ (e - 3) * (-1 : ℚ) ^ e
            = ((-1 : ℚ) ^ (e - 3) * (-1 : ℚ) ^ e) * p ^ (e - 3) := by
              rw [neg_pow p (e - 3)]; ring
          _ = -p ^ (e - 3) := by
              rw [← pow_add, show e - 3 + e = 2 * (e - 2) + 1 by omega, pow_succ', pow_mul]
              norm_num
      have hp_ne : p ≠ 0 := by rw [hp_def]; positivity
      have hden1' : 2 * p + 1 ≠ 0 := by rwa [← hp2]
      rw [hsign, hp2, h4k, h4k2]
      have hlhs : (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
          (2 * p / (4 * p ^ 2 * (2 * p + 1)) *
            ((-p) ^ (e - 3) * sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ -
              p ^ (e - 3) * ((-3) ^ ((a - 1) / 2) *
                sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂))) *
          (4 * p ^ 2 * (p ^ 2 + -1 * p * 1)) =
        (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
          (2 * ((p ^ 2 - p) * p / (2 * p + 1)) *
            ((-p) ^ (e - 3) * sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ -
              p ^ (e - 3) * ((-3) ^ ((a - 1) / 2) *
                sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂))) := by
        field_simp; ring
      have hrhs : 2 * ((-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
          (-(-2 + ∑ j ∈ Finset.range (e + 1), (-p) ^ j) / (2 * p + 1) *
            (sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ +
              (-1) ^ e * ((-3) ^ ((a - 1) / 2) *
                sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂))) -
          (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
          (-(-2 + ∑ j ∈ Finset.range (e - 2 + 1), (-p) ^ j) / (2 * p + 1) *
            (sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ +
              (-1) ^ e * ((-3) ^ ((a - 1) / 2) *
                sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂)))) =
        (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
          (2 * (-(∑ j ∈ Finset.range (e + 1), (-p) ^ j -
            ∑ j ∈ Finset.range (e - 2 + 1), (-p) ^ j) / (2 * p + 1)) *
            (sigmaTwistedRat (2 * k) chi1Rat chiNeg3Rat n₂ +
              (-1) ^ e * ((-3) ^ ((a - 1) / 2) *
                sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂))) := by ring
      rw [hlhs, hrhs, hsplit]
      linear_combination (-(4 * k + 2 : ℚ)) / chiNeg3Rat.generalizedBernoulli (2 * k + 1) *
        (-2 * (p ^ 2 - p) * p / (2 * p + 1) * ((-3) ^ ((a - 1) / 2) *
          sigmaTwistedRat (2 * k) chiNeg3Rat chi1Rat n₂)) * hflip
    · have heq : e = 2 := by omega
      have heq2 : e - 2 = 0 := by omega
      have hns1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 := by rw [hs_ite]; simp [heq]
      rw [ha_f, hb_hi.2.1 heq hns1, hb_lo.1 heq2 hns1, hns1]
      simp only [heq, ↓reduceIte, h4k, h4k2, hp2]
      field_simp; ring

/-- Real difference relation expressing `α_{8n+a+3b}` via `β_{8n+a+3b} - β_{2n+(a+3b)/4}` and
`cos(π(a+3b)/4)` when `4 ≤ a + b`, `Even (a + b)`, and `4 ∣ a + 3 * b`. -/
theorem alpha_eq_beta_sub_of_four_dvd_add_mul {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    (alpha a b (8 * n + a + 3 * b) : ℝ) =
      2 * ((beta a b (8 * n + a + 3 * b) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) /
        ((2 : ℝ) ^ (a + b) *
          ((2 : ℝ) ^ (a + b - 2) +
            (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b - 2 : ℕ) : ℝ) / 2) *
              Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4))) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (alpha_eq_beta_sub_of_four_dvd_add_mul_rat hab4 hab h4 n)
  push_cast at hq
  rw [rpow_half_sub_two_eq hab4 hab, four_dvd_cos_eq_real h4]
  exact hq

/-! ### Lemma 5.4 (`lem_b`): relations between `β_{(8n+a+3b)/4}` and `β_{8n+a+3b}` -/

/-- Rational ratio identity `β_{2n+(a+3b)/4} = β_{8n+a+3b} / (2^(a+b-2) + ... + 1)` when
`4 ≤ a + b`, `Even (a + b)`, `4 ∣ a + 3 * b`, and `¬ 8 ∣ a + 3 * b`. -/
theorem beta_div_four_of_mod_eight_eq_four_rat {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (h8 : ¬ 8 ∣ a + 3 * b) (n : ℕ) :
    beta a b (2 * n + (a + 3 * b) / 4) =
      beta a b (8 * n + a + 3 * b) /
        ((2 : ℚ) ^ (a + b - 2) +
          (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4) + 1) := by
  set m := 8 * n + a + 3 * b
  have hm0 : m ≠ 0 := eight_mul_add_ne_zero hab4 n
  have hns1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = -1 :=
    (neg_one_pow_div_four_eq_neg_one_iff h4).mpr h8
  have he2 : m.factorization 2 = 2 := by
    have hge : 2 ≤ m.factorization 2 := two_le_factorization_two_of_four_dvd hab4 h4 n
    have hnot3 : ¬ 3 ≤ m.factorization 2 := by
      intro h3
      rw [(neg_one_pow_div_four_eq_one_iff hab4 h4 n).mpr h3] at hns1
      norm_num at hns1
    omega
  set n₂ := m / 2 ^ (m.factorization 2)
  have hm_eq : m = 2 ^ 2 * n₂ := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
    simpa only [n₂, he2] using h
  have hn₂ : ¬ 2 ∣ n₂ := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hdiv4 : 2 * n + (a + 3 * b) / 4 = 2 ^ 0 * n₂ := by
    rw [← div_four_eq_two_pow_sub_two_mul hm_eq (by decide : 2 ≤ 2)]
    obtain ⟨q, hq⟩ := h4
    rw [show m = 8 * n + (a + 3 * b) by ring, hq, Nat.mul_div_right _ (by decide),
      show 8 * n + 4 * q = 4 * (2 * n + q) by ring, Nat.mul_div_right _ (by decide)]
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := by obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hab; exact ⟨s - r, by omega⟩
    have h4ab : 4 ∣ a + b := by
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha; obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hb
      obtain ⟨q, hq⟩ := h4; have : 2 ∣ r + s := by omega
      obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
    set k := (a + b) / 4 with hk_def
    have hab_eq : a + b = 4 * k := by omega
    have hk : 1 ≤ k := by omega
    have hb_hi := beta_case1_factored (e := 2) hab4 ha h4ab hn₂
    have hb_lo := beta_case1_factored (e := 0) hab4 ha h4ab hn₂
    dsimp only at hb_hi hb_lo
    set r : ℚ := (2 : ℚ) ^ (2 * k - 1) with hr_def
    rw [← hk_def] at hb_hi hb_lo
    have hr2 : (2 : ℚ) ^ (2 * k) = 2 * r := by
      rw [show 2 * k = (2 * k - 1) + 1 by omega, pow_succ', ← hr_def]
    have h2_4k2 : (2 : ℚ) ^ (4 * k - 2) = r ^ 2 := by
      rw [show 4 * k - 2 = (2 * k - 1) * 2 by omega, pow_mul, ← hr_def]
    have hden1 : (2 ^ (2 * k) - 1) * (3 ^ (2 * k) - 1) ≠ (0 : ℚ) := by
      have h2k : (1 : ℚ) < 2 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      have h3k : (1 : ℚ) < 3 ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
      exact mul_ne_zero (by linarith) (by linarith)
    have hden_ne : (2 : ℚ) ^ (a + b - 2) +
        (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4) + 1 ≠ 0 := by
      rw [hb.neg_one_pow, hns1, hab_eq, show (4 * k - 2) / 2 = 2 * k - 1 by omega, ← hr_def, h2_4k2]
      have hr1 : 2 ≤ r := by
        rw [hr_def]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 2 * k - 1 by omega)
      nlinarith
    rw [eq_div_iff hden_ne, hdiv4, hm_eq, hb_lo.1 rfl hns1, hb_hi.2.1 rfl hns1,
      hb.neg_one_pow, hns1, hab_eq, show (4 * k - 2) / 2 = 2 * k - 1 by omega, ← hr_def, h2_4k2]
    field_simp; ring
  · have hbo : Odd b := by
      obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; exact ⟨s - r - 1, by omega⟩
    have h4ab : ¬ 4 ∣ a + b := by
      intro h4'; obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hbo; obtain ⟨q, hq⟩ := h4'; omega
    set k := (a + b - 2) / 4 with hk_def
    have hab_eq : a + b = 4 * k + 2 := by obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
    have hk : 1 ≤ k := by omega
    have hb_hi := beta_case3_factored (e := 2) hab4 hab ha h4ab hn₂
    have hb_lo := beta_case3_factored (e := 0) hab4 hab ha h4ab hn₂
    dsimp only at hb_hi hb_lo
    set p : ℚ := (2 : ℚ) ^ (2 * k) with hp_def
    rw [← hk_def] at hb_hi hb_lo
    have h4k : (2 : ℚ) ^ (4 * k) = p ^ 2 := by
      rw [show 4 * k = (2 * k) * 2 by omega, pow_mul, ← hp_def]
    have hden_ne : (2 : ℚ) ^ (a + b - 2) +
        (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2) * (-1 : ℚ) ^ ((a + 3 * b) / 4) + 1 ≠ 0 := by
      rw [hbo.neg_one_pow, hns1, hab_eq, show 4 * k + 2 - 2 = 4 * k by omega,
        show 4 * k / 2 = 2 * k by omega, ← hp_def, h4k]
      have hp_pos : 0 < p := by rw [hp_def]; positivity
      nlinarith
    rw [eq_div_iff hden_ne, hdiv4, hm_eq, hb_lo.1 rfl hns1, hb_hi.2.1 rfl hns1,
      hbo.neg_one_pow, hns1, hab_eq, show 4 * k + 2 - 2 = 4 * k by omega,
      show 4 * k / 2 = 2 * k by omega, ← hp_def, h4k]
    have h2k1 : (2 : ℚ) ^ (2 * k + 1) + 1 ≠ 0 := by positivity
    field_simp

/-- Real ratio identity expressing `β_{2n+(a+3b)/4}` in terms of `β_{8n+a+3b}` when `4 ≤ a + b`,
`Even (a + b)`, `4 ∣ a + 3 * b`, and `¬ 8 ∣ a + 3 * b`. -/
theorem beta_div_four_of_mod_eight_eq_four {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (h8 : ¬ 8 ∣ a + 3 * b) (n : ℕ) :
    (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) =
      (beta a b (8 * n + a + 3 * b) : ℝ) /
        ((2 : ℝ) ^ ((a + b : ℝ) - 2) +
          (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
            Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) + 1) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (beta_div_four_of_mod_eight_eq_four_rat hab4 hab h4 h8 n)
  push_cast at hq
  rw [← two_pow_sub_two_real hab4, ← two_pow_half_sub_two_real hab4 hab, four_dvd_cos_eq_real h4]
  exact hq

private lemma delta_denom_rat_ne_zero {a b ν : ℕ} (hab4 : 4 ≤ a + b)
    (hν : 1 ≤ ν) :
    -2 + ∑ j ∈ Finset.range (ν + 1),
      (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2)) ≠ 0 := by
  set r : ℚ := (-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2)
  have hterm (j : ℕ) :
      (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2)) = r ^ j := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
  simp_rw [hterm]
  have hp2 : (2 : ℚ) ≤ (2 : ℚ) ^ ((a + b - 2) / 2) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ (a + b - 2) / 2 by omega)
  rcases Nat.even_or_odd b with hb | hb
  · have hr : 2 ≤ r := by simp [r, hb.neg_one_pow, hp2]
    have hsum : 1 + r ≤ ∑ j ∈ Finset.range (ν + 1), r ^ j := by
      rw [← Finset.sum_range_add_sum_Ico (fun j ↦ r ^ j) (show 2 ≤ ν + 1 by omega),
        Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ pow_nonneg (by linarith) j)
    linarith
  · set p : ℚ := (2 : ℚ) ^ ((a + b - 2) / 2)
    have hr : r = -p := by simp [r, hb.neg_one_pow, p]
    rw [hr]
    intro hzero
    have hgeom : (1 + p) * ∑ j ∈ Finset.range (ν + 1), (-p) ^ j = 1 - (-p) ^ (ν + 1) := by
      have hg := geom_sum_mul (-p) (ν + 1)
      linarith
    have hmul' : (1 + p) * (-2) + (1 - (-p) ^ (ν + 1)) = 0 := by
      have hz := congrArg (fun x : ℚ ↦ (1 + p) * x) hzero
      linarith
    rcases neg_one_pow_eq_or ℚ (ν + 1) with hpar | hpar
    · have hp_eq : (-p) ^ (ν + 1) = p ^ (ν + 1) := by
        rw [neg_pow, hpar, one_mul]
      have hp1 : 1 ≤ p ^ (ν + 1) := one_le_pow₀ (by linarith)
      linarith
    · have hν2 : 2 ≤ ν := by
        by_contra hlt
        have hν1 : ν = 1 := by omega
        rw [hν1] at hpar
        norm_num at hpar
      have hp_eq : (-p) ^ (ν + 1) = -p ^ (ν + 1) := by
        rw [neg_pow, hpar, neg_one_mul]
      have hcub : 2 * p + 4 ≤ p ^ 3 := by
        have hprod : 0 ≤ (p - 2) * (p ^ 2 + 2 * p + 2) :=
          mul_nonneg (by linarith) (by positivity)
        linarith
      have hp3 : p ^ 3 ≤ p ^ (ν + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      linarith

/-- Nonzeroness of the denominator in `delta a b ν` for `4 ≤ a + b`, `Even (a + b)`, `1 ≤ ν`. -/
theorem delta_denom_ne_zero {a b ν : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b)) (hν : 1 ≤ ν) :
    -2 + ∑ j ∈ Finset.range (ν + 1),
      (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) ≠ 0 := by
  have hq := delta_denom_rat_ne_zero (b := b) hab4 hν
  have hc : ((-2 + ∑ j ∈ Finset.range (ν + 1),
      (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2)) : ℚ) : ℝ) ≠ 0 := by
    exact_mod_cast hq
  push_cast at hc
  have hterm (j : ℕ) : (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) =
      (2 : ℝ) ^ (j * ((a + b - 2) / 2)) := by
    rw [mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      ← two_pow_half_sub_two_real hab4 hab, ← pow_mul, mul_comm]
  simpa only [hterm] using hc

private lemma ratio_mul_cancel (c den F A_lo A_hi : ℚ) (hA : A_hi ≠ 0) :
    c * ((A_lo / den) * F) = (A_lo / A_hi) * (c * ((A_hi / den) * F)) := by
  calc c * ((A_lo / den) * F)
      = ((A_lo / A_hi) * A_hi) * (c * F / den) := by rw [div_mul_cancel₀ A_lo hA]; ring
    _ = (A_lo / A_hi) * (c * ((A_hi / den) * F)) := by ring

private lemma ratio_neg_mul_cancel (c den F A_lo A_hi : ℚ) (hA : A_hi ≠ 0) :
    c * ((-A_lo / den) * F) = (A_lo / A_hi) * (c * ((-A_hi / den) * F)) := by
  calc c * ((-A_lo / den) * F)
      = -(((A_lo / A_hi) * A_hi) * (c * F / den)) := by rw [div_mul_cancel₀ A_lo hA]; ring
    _ = (A_lo / A_hi) * (c * ((-A_hi / den) * F)) := by ring

/-- Rational ratio identity expressing `β_{2n+(a+3b)/4}` as a dyadic geometric-sum ratio times
`β_{8n+a+3b}` when `4 ≤ a + b`, `Even (a + b)`, and `8 ∣ a + 3 * b`. -/
theorem beta_div_four_of_eight_dvd_rat {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : 8 ∣ a + 3 * b) (n : ℕ) :
    let ν := (8 * n + a + 3 * b).factorization 2
    beta a b (2 * n + (a + 3 * b) / 4) =
      ((-2 + ∑ j ∈ Finset.range (ν - 1),
          (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2))) /
        (-2 + ∑ j ∈ Finset.range (ν + 1),
          (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2)))) *
        beta a b (8 * n + a + 3 * b) := by
  dsimp only
  set m := 8 * n + a + 3 * b
  set ν := m.factorization 2
  have hm0 : m ≠ 0 := eight_mul_add_ne_zero hab4 n
  have hν3 : 3 ≤ ν := three_le_factorization_two_of_eight_dvd hab4 h8 n
  have h4 : 4 ∣ a + 3 * b := dvd_trans (by decide : 4 ∣ 8) h8
  set n₂ := m / 2 ^ ν
  have hm_eq : m = 2 ^ ν * n₂ := (Nat.ordProj_mul_ordCompl_eq_self m 2).symm
  have hn₂ : ¬ 2 ∣ n₂ := Nat.not_dvd_ordCompl Nat.prime_two hm0
  have hdiv4 : 2 * n + (a + 3 * b) / 4 = 2 ^ (ν - 2) * n₂ := by
    rw [← div_four_eq_two_pow_sub_two_mul hm_eq (by omega)]
    obtain ⟨q, hq⟩ := h4
    rw [show m = 8 * n + (a + 3 * b) by ring, hq, Nat.mul_div_right _ (by decide),
      show 8 * n + 4 * q = 4 * (2 * n + q) by ring, Nat.mul_div_right _ (by decide)]
  have hs1 : (-1 : ℚ) ^ ((a + 3 * b) / 4) = 1 :=
    (neg_one_pow_div_four_eq_one_iff hab4 h4 n).mpr hν3
  have hden_ne := delta_denom_rat_ne_zero (b := b) hab4 (show 1 ≤ ν by omega)
  have hterm (j : ℕ) : (-1 : ℚ) ^ (b * j) * (2 : ℚ) ^ (j * ((a + b - 2) / 2)) =
      ((-1 : ℚ) ^ b * (2 : ℚ) ^ ((a + b - 2) / 2)) ^ j := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
  rcases Nat.even_or_odd a with ha | ha
  · have hb : Even b := by obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hab; exact ⟨s - r, by omega⟩
    have h4ab : 4 ∣ a + b := by
      obtain ⟨r, hr⟩ := even_iff_two_dvd.mp ha; obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hb
      obtain ⟨q, hq⟩ := h4; have : 2 ∣ r + s := by omega
      obtain ⟨t, ht⟩ := this; exact ⟨t, by omega⟩
    set k := (a + b) / 4 with hk_def
    have hb_hi := beta_case1_factored (e := ν) hab4 ha h4ab hn₂
    have hb_lo := beta_case1_factored (e := ν - 2) hab4 ha h4ab hn₂
    dsimp only at hb_hi hb_lo
    rw [← hk_def] at hb_hi hb_lo
    have hhalf : (a + b - 2) / 2 = 2 * k - 1 := by omega
    have hA_hi : -2 + ∑ j ∈ Finset.range (ν + 1), ((2 : ℚ) ^ (2 * k - 1)) ^ j ≠ 0 := by
      have h := hden_ne
      simp_rw [hterm, hb.neg_one_pow, one_mul, hhalf] at h
      exact h
    rw [hdiv4, hm_eq, hb_lo.2.2 (by omega) hs1, hb_hi.2.2 (by omega) hs1]
    simp_rw [hterm, hb.neg_one_pow, one_mul, hhalf]
    rw [show ν - 1 = ν - 2 + 1 by omega]
    exact ratio_mul_cancel _ _ _ _ _ hA_hi
  · have hbo : Odd b := by
      obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := even_iff_two_dvd.mp hab; exact ⟨s - r - 1, by omega⟩
    have h4ab : ¬ 4 ∣ a + b := by
      intro h4'; obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hbo; obtain ⟨q, hq⟩ := h4'; omega
    set k := (a + b - 2) / 4 with hk_def
    have hab_eq : a + b = 4 * k + 2 := by obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab; omega
    have hb_hi := beta_case3_factored (e := ν) hab4 hab ha h4ab hn₂
    have hb_lo := beta_case3_factored (e := ν - 2) hab4 hab ha h4ab hn₂
    dsimp only at hb_hi hb_lo
    rw [← hk_def] at hb_hi hb_lo
    have hhalf : (a + b - 2) / 2 = 2 * k := by omega
    have hA_hi : -2 + ∑ j ∈ Finset.range (ν + 1), (-(2 : ℚ) ^ (2 * k)) ^ j ≠ 0 := by
      have h := hden_ne
      simp_rw [hterm, hbo.neg_one_pow, neg_one_mul, hhalf] at h
      exact h
    have hsign : (-1 : ℚ) ^ (ν - 2) = (-1 : ℚ) ^ ν := by
      conv_rhs => rw [show ν = (ν - 2) + 2 by omega, pow_add]
      norm_num
    rw [hdiv4, hm_eq, hb_lo.2.2 (by omega) hs1, hb_hi.2.2 (by omega) hs1, hsign]
    simp_rw [hterm, hbo.neg_one_pow, neg_one_mul, hhalf]
    rw [show ν - 1 = ν - 2 + 1 by omega]
    exact ratio_neg_mul_cancel _ _ _ _ _ hA_hi

/-- Real ratio identity expressing `β_{2n+(a+3b)/4}` as a dyadic geometric-sum ratio times
`β_{8n+a+3b}` when `4 ≤ a + b`, `Even (a + b)`, and `8 ∣ a + 3 * b`. -/
theorem beta_div_four_of_eight_dvd {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : 8 ∣ a + 3 * b) (n : ℕ) :
    let ν := (8 * n + a + 3 * b).factorization 2
    (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) =
      ((-2 + ∑ j ∈ Finset.range (ν - 1),
          (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) /
        (-2 + ∑ j ∈ Finset.range (ν + 1),
          (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)))) *
        (beta a b (8 * n + a + 3 * b) : ℝ) := by
  have hq := congrArg ((↑) : ℚ → ℝ) (beta_div_four_of_eight_dvd_rat hab4 hab h8 n)
  push_cast at hq
  have hterm (j : ℕ) : (2 : ℝ) ^ (j * ((a + b - 2) / 2)) =
      (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) := by
    rw [mul_comm (j : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast,
      ← two_pow_half_sub_two_real hab4 hab, ← pow_mul, mul_comm]
  simpa only [hterm] using hq

/-! ### Theorem 1.5 Second Version (`alp_rels`) and denominator positivity -/

/-- Strict positivity of the denominator in `limitRatioNTilde` for `4 ≤ a + b`. -/
theorem limitRatioNTilde_denom_pos {a b : ℕ} (hab4 : 4 ≤ a + b) :
    0 < (2 : ℝ) ^ ((a + b : ℝ) - 2) +
      (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
        Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) := by
  set x : ℝ := (a + b : ℝ) - 2
  have h4 : (4 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hab4
  push_cast at h4
  have hx : 2 ≤ x := by linarith
  have h2x : (2 : ℝ) ^ (x / 2) ≤ (2 : ℝ) ^ (x - 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hhalf : (2 : ℝ) ^ (x - 1) = (2 : ℝ) ^ x / 2 := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  have h4x : 4 ≤ (2 : ℝ) ^ x := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ x := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  have habs : |(-1 : ℝ) ^ b * (2 : ℝ) ^ (x / 2) *
      Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4)| ≤ (2 : ℝ) ^ (x / 2) := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
    exact mul_le_of_le_one_right (Real.rpow_nonneg (by norm_num) _) (Real.abs_cos_le_one _)
  linarith [(abs_le.mp habs).1]

/-- Strict positivity of the denominator in `limitRatioN` for `4 ≤ a + b`. -/
theorem limitRatioN_denom_pos {a b : ℕ} (hab4 : 4 ≤ a + b) :
    0 < (2 : ℝ) ^ ((a + b : ℝ) - 2) +
      (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
        Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) + 1 :=
  add_pos (limitRatioNTilde_denom_pos hab4) one_pos

/-- Strict positivity of the denominator in `limitRatioNMod8` for `4 ≤ a + b`. -/
theorem limitRatioNMod8_denom_pos {a b : ℕ} (hab4 : 4 ≤ a + b) :
    0 < (2 : ℝ) ^ ((a + b : ℝ) - 2) +
      (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) := by
  set x : ℝ := (a + b : ℝ) - 2
  have h4 : (4 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast hab4
  push_cast at h4
  have hx : 2 ≤ x := by linarith
  have hlt : (2 : ℝ) ^ (x / 2) < (2 : ℝ) ^ x :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hpos : 0 < (2 : ℝ) ^ (x / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rcases neg_one_pow_eq_or ℝ b with hb | hb <;> rw [hb] <;> linarith

private lemma not_four_dvd_cos_eq {m : ℕ} (h2 : 2 ∣ m) (h4 : ¬ 4 ∣ m) :
    Real.cos (Real.pi * (m : ℝ) / 4) = 0 := by
  obtain ⟨t, ht⟩ := h2
  have hodd : Odd t := by
    rw [Nat.odd_iff]; omega
  obtain ⟨q, rfl⟩ := hodd
  rw [ht, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
    show Real.pi * (2 * (2 * (q : ℝ) + 1)) / 4 = (q : ℝ) * Real.pi + Real.pi / 2 by ring,
    Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]

/-- Exact proportionality `α_{8n+a+3b} = limitRatioN a b * β_{8n+a+3b} / 2^(a+b)` when
`4 ≤ a + b`, `Even (a + b)`, and `¬ 8 ∣ a + 3 * b`. -/
theorem alpha_eq_limitRatioN_mul_beta {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : ¬ 8 ∣ a + 3 * b) (n : ℕ) :
    (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioN a b * (beta a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) := by
  rw [limitRatioN_def]
  have hpow1 := two_pow_sub_two_real hab4
  have h2ab : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  by_cases h4 : 4 ∣ a + 3 * b
  · have hD : (2 : ℝ) ^ ((a + b : ℝ) - 2) +
        (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
          Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) ≠ 0 :=
      (limitRatioNTilde_denom_pos hab4).ne'
    have hD1 : (2 : ℝ) ^ ((a + b : ℝ) - 2) +
        (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
          Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) + 1 ≠ 0 :=
      (limitRatioN_denom_pos hab4).ne'
    have hα := alpha_eq_beta_sub_of_four_dvd_add_mul hab4 hab h4 n
    have hβ := beta_div_four_of_mod_eight_eq_four hab4 hab h4 h8 n
    have hpow2 : (2 : ℝ) ^ (((a + b - 2 : ℕ) : ℝ) / 2) =
        (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) :=
      (rpow_half_sub_two_eq hab4 hab).trans (two_pow_half_sub_two_real hab4 hab)
    rw [hpow1, hpow2] at hα
    rw [hα, hβ]
    field_simp; ring
  · have h2 : 2 ∣ a + 3 * b := by
      obtain ⟨t, ht⟩ := even_iff_two_dvd.mp hab
      rw [show a + 3 * b = a + b + 2 * b by ring, ht]; exact ⟨t + b, by ring⟩
    have hcos : Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) = 0 :=
      not_four_dvd_cos_eq h2 h4
    have hden_pos : (2 : ℝ) ^ ((a + b : ℝ) - 2) + 1 ≠ 0 := by positivity
    rw [alpha_eq_beta_of_not_four_dvd_add_mul hab4 hab h4 n, hcos, mul_zero, add_zero, hpow1]
    field_simp

/-- Exact dyadic relation `α_{8n+a+3b} = limitRatioNMod8 a b ν * β_{8n+a+3b} / 2^(a+b)` when
`4 ≤ a + b`, `Even (a + b)`, and `8 ∣ a + 3 * b`, with `ν = (8 * n + a + 3 * b).factorization 2`. -/
theorem alpha_eq_limitRatioNMod8_mul_beta {a b : ℕ} (hab4 : 4 ≤ a + b) (hab : Even (a + b))
    (h8 : 8 ∣ a + 3 * b) (n : ℕ) :
    (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioNMod8 a b ((8 * n + a + 3 * b).factorization 2) *
        (beta a b (8 * n + a + 3 * b) : ℝ) / (2 : ℝ) ^ (a + b) := by
  set ν := (8 * n + a + 3 * b).factorization 2 with hν_def
  have hν3 : 3 ≤ ν := three_le_factorization_two_of_eight_dvd hab4 h8 n
  have h4 : 4 ∣ a + 3 * b := dvd_trans (by decide : 4 ∣ 8) h8
  have hcos : Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) = 1 := by
    rw [four_dvd_cos_eq_real h4]
    obtain ⟨q, hq⟩ := h8
    rw [hq, show 8 * q = 4 * (2 * q) by ring, Nat.mul_div_right _ (by decide), pow_mul]
    norm_num
  have hα := alpha_eq_beta_sub_of_four_dvd_add_mul hab4 hab h4 n
  have hβ := beta_div_four_of_eight_dvd hab4 hab h8 n
  dsimp only at hβ
  rw [← hν_def] at hβ
  have hden := delta_denom_ne_zero (b := b) hab4 hab (show 1 ≤ ν by omega)
  have hsplit : (-2 + ∑ j ∈ Finset.range (ν + 1),
        (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) -
      (-2 + ∑ j ∈ Finset.range (ν - 1),
        (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))) =
      ∑ j ∈ Finset.Icc (ν - 1) ν,
        (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2)) := by
    have h1 : ν + 1 = (ν - 1) + 2 := by omega
    have h2 : Finset.Icc (ν - 1) ν = {ν - 1, ν} := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_one, h2,
      Finset.sum_pair (by omega : ν - 1 ≠ ν), show ν - 1 + 0 = ν - 1 by omega,
      show ν - 1 + 1 = ν by omega]
    ring
  have hsub : (beta a b (8 * n + a + 3 * b) : ℝ) -
      (beta a b (2 * n + (a + 3 * b) / 4) : ℝ) =
      delta a b ν * (beta a b (8 * n + a + 3 * b) : ℝ) := by
    rw [hβ, delta_def, ← hsplit]
    set D : ℝ := -2 + ∑ j ∈ Finset.range (ν + 1),
      (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))
    set N_lo : ℝ := -2 + ∑ j ∈ Finset.range (ν - 1),
      (-1 : ℝ) ^ (b * j) * (2 : ℝ) ^ ((j : ℝ) * (((a + b : ℝ) - 2) / 2))
    have hD_ne : D ≠ 0 := hden
    field_simp
  have hpow1 := two_pow_sub_two_real hab4
  have hpow2 : (2 : ℝ) ^ (((a + b - 2 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) :=
    (rpow_half_sub_two_eq hab4 hab).trans (two_pow_half_sub_two_real hab4 hab)
  have hD8 : (2 : ℝ) ^ ((a + b : ℝ) - 2) +
      (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) ≠ 0 :=
    (limitRatioNMod8_denom_pos hab4).ne'
  have h2ab : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  rw [hα, hcos, mul_one, hpow1, hpow2, hsub, limitRatioNMod8_def]
  field_simp

/-- Exact difference relation
`α_{8n+a+3b} = limitRatioNTilde a b * (β_{8n+a+3b} - β_{2n+(a+3b)/4}) / 2^(a+b)` when
`4 ≤ a + b`, `Even (a + b)`, and `4 ∣ a + 3 * b`. -/
theorem alpha_eq_limitRatioNTilde_mul_beta_sub {a b : ℕ} (hab4 : 4 ≤ a + b)
    (hab : Even (a + b)) (h4 : 4 ∣ a + 3 * b) (n : ℕ) :
    (alpha a b (8 * n + a + 3 * b) : ℝ) =
      limitRatioNTilde a b *
        ((beta a b (8 * n + a + 3 * b) : ℝ) - (beta a b (2 * n + (a + 3 * b) / 4) : ℝ)) /
        (2 : ℝ) ^ (a + b) := by
  have hα := alpha_eq_beta_sub_of_four_dvd_add_mul hab4 hab h4 n
  have hpow1 := two_pow_sub_two_real hab4
  have hpow2 : (2 : ℝ) ^ (((a + b - 2 : ℕ) : ℝ) / 2) = (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) :=
    (rpow_half_sub_two_eq hab4 hab).trans (two_pow_half_sub_two_real hab4 hab)
  have hD : (2 : ℝ) ^ ((a + b : ℝ) - 2) +
      (-1 : ℝ) ^ b * (2 : ℝ) ^ (((a + b : ℝ) - 2) / 2) *
        Real.cos (Real.pi * ((a + 3 * b : ℕ) : ℝ) / 4) ≠ 0 :=
    (limitRatioNTilde_denom_pos hab4).ne'
  have h2ab : (2 : ℝ) ^ (a + b) ≠ 0 := by positivity
  rw [hα, hpow1, hpow2, limitRatioNTilde_def]
  field_simp

end Papers.arxiv_2107_00787
