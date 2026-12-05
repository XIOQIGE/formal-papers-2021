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

public import Papers.arxiv_2108_03088.AlternatingSystem
public import Papers.arxiv_2108_03088.QuarticRoots

/-!
# Differential Uniformity Bounds, Moment Identities, and Exact Frequencies $\omega_5, \omega_3$

This module formalizes the $T_1$-specialized alternating system counts, the odd-characteristic
differential uniformity bound $1 \le \delta(F) \le 5$, the power-mapping moment identities, the
exact evaluations of the unit-shift differential frequencies $\omega_5$ and $\omega_3$, the
$(p, n) = (3, 1)$ boundary frequency table, and the $3 \times 3$ linear system expressing
$(\omega_0, \omega_1, \omega_4)$ in terms of $(M, \omega_2, \omega_3, \omega_5)$ for
$F(x) = x^{p^n - 3}$ over $\mathbb{F}_{p^n}$ (`GaloisField p n`):

1. **Alternating system formulas via $T_1$**: substitutes $\delta_F(1, 1) = 1 + T_1$ into
   `alternatingCoordZeroSet` and `alternatingDiffCount` for $p^n > 3$, with $(3, 1)$ disproofs.
2. **Uniformity bounds, $(3, 1)$ frequencies, and moment identities**: proves $\delta(F) \le 5$ in
   odd characteristic, evaluates $(\omega_0, \dots, \omega_5) = (2, 0, 0, 1, 0, 0)$ and
   $\delta(F) = 3$ at $(3, 1)$, deduces $1 \le \delta(F) \le 5$ unconditionally for $p \ge 3,
   n > 0$, and establishes power-mapping and `Finset.range 6` moment identities.
3. **Exact value of $\omega_5$**: evaluates $\omega_5 \in \{0, 2\}$ unconditionally for $p \ge 3,
   n > 0$ (including $(3, 1)$, where both sides vanish).
4. **Exact value of $\omega_3$**: defines `condThreeOne` and `condThreeTwo`,
   proves both the piecewise and closed character formulas when $p^n > 3$, and refutes both at
   $(3, 1)$ ($\omega_3 = 1 \neq 0$).
5. **Linear system for $(\omega_0, \omega_1, \omega_4)$**: solves the $3 \times 3$ moment system
   unconditionally in $\mathbb{Q}$ for all primes $p \ge 3$ and $n > 0$.

## Main declarations

- `natCard_alternatingCoordZeroSet_powerSubThree`,
  `alternatingDiffCount_powerSubThree`,
  `natCard_alternatingCoordZeroSet_three_one_ne`,
  `alternatingDiffCount_powerSubThree_three_one_ne`: $T_1$ formulas and $(3, 1)$
  disproofs for $|\mathcal{M}_i|$ and $M$.
- `diffUniformity_invSqMap_le_five`,
  `diffUniformity_powerSubThree_three_one`,
  `one_le_and_le_five_diffUniformity_powerSubThree`,
  `sum_diffSpectrumFreq_pow`, `sum_mul_diffSpectrumFreq_pow`,
  `sum_sq_mul_diffSpectrumFreq_pow_rat`: uniformity bounds and moment identities.
- `diffSpectrumFreq_powerSubThree_five`, `condThreeOne`,
  `condThreeTwo`, `diffSpectrumFreq_powerSubThree_three`,
  `diffSpectrumFreq_powerSubThree_three_rat`: exact evaluations of $\omega_5, \omega_3$.
- `diffSpectrumFreq_powerSubThree_zero_eq_rat`,
  `diffSpectrumFreq_powerSubThree_one_eq_rat`,
  `diffSpectrumFreq_powerSubThree_four_eq_rat`,
  `diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat`: rational linear system.

## Source correspondence

- `main.tex` (`arXiv:2108.03088v1`):
  - Lemma 5: `natCard_alternatingCoordZeroSet_invSqMap_eq_quarticAuxRootCount`,
    `natCard_alternatingCoordZeroSet_powerSubThree`,
    `natCard_alternatingCoordZeroSet_three_one_ne`.
  - Theorem 7: `alternatingDiffCount_invSqMap_eq_quarticAuxRootCount`,
    `alternatingDiffCount_powerSubThree`,
    `alternatingDiffCount_powerSubThree_three_one_ne`.
  - Theorem 1(ii): `diffUniformity_invSqMap_le_five`,
    `diffUniformity_powerSubThree_three_one`,
    `diffUniformity_powerSubThree_le_five`,
    `one_le_and_le_five_diffUniformity_powerSubThree`.
  - Eqs. (21)–(22), Lemma 8: `sum_diffSpectrumFreq_pow`,
    `sum_mul_diffSpectrumFreq_pow`, `sum_sq_mul_diffSpectrumFreq_pow_rat`,
    `sum_range_six_diffSpectrumFreq_powerSubThree`,
    `sum_range_six_mul_diffSpectrumFreq_powerSubThree`,
    `sum_range_six_sq_mul_diffSpectrumFreq_powerSubThree_rat`.
  - Theorem 9: `diffSpectrumFreq_invSqMap_five`,
    `diffSpectrumFreq_invSqMap_five_eq_two_iff`,
    `diffSpectrumFreq_invSqMap_five_eq_zero_iff`,
    `diffSpectrumFreq_powerSubThree_five`,
    `diffSpectrumFreq_powerSubThree_five_eq_two_iff`,
    `diffSpectrumFreq_powerSubThree_five_eq_zero_iff`.
  - Theorem 12, Eqs. (28)–(29): `condThreeOne`,
    `condThreeOne_def`, `condThreeOne_iff`,
    `instDecidableCondThreeOne`, `condThreeTwo`,
    `condThreeTwo_def`, `condThreeTwo_iff`,
    `instDecidableCondThreeTwo`, `diffSpectrumFreq_powerSubThree_three`,
    `two_mul_diffSpectrumFreq_powerSubThree_three_int`,
    `diffSpectrumFreq_powerSubThree_three_rat`,
    `diffSpectrumFreq_powerSubThree_three_one_zero`,
    `diffSpectrumFreq_powerSubThree_three_one_one`,
    `diffSpectrumFreq_powerSubThree_three_one_two`,
    `diffSpectrumFreq_powerSubThree_three_one_three`,
    `diffSpectrumFreq_powerSubThree_three_one_four`,
    `diffSpectrumFreq_powerSubThree_three_one_five`,
    `diffSpectrumFreq_powerSubThree_three_one_three_ne_zero`,
    `diffSpectrumFreq_powerSubThree_three_one_three_ne_ite`,
    `diffSpectrumFreq_powerSubThree_three_one_three_rat_ne`.
  - Eq. (37): `diffSpectrumFreq_powerSubThree_zero_eq_rat`,
    `diffSpectrumFreq_powerSubThree_one_eq_rat`,
    `diffSpectrumFreq_powerSubThree_four_eq_rat`,
    `diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat`.

## Formalization notes

- For $(p, n) = (3, 1)$, $x^{3^1 - 3} = x^0 = 1$ identically on $\mathbb{F}_3$, so Lemma 5,
  Theorem 7, and Theorem 12 (Eqs. (28)–(29)) fail: $|\mathcal{M}_i| = 9 \neq 5$
  (`natCard_alternatingCoordZeroSet_three_one_ne`), $M = 27 \neq 15$
  (`alternatingDiffCount_powerSubThree_three_one_ne`), and $\omega_3 = 1 \neq 0$
  (`diffSpectrumFreq_powerSubThree_three_one_three_ne_ite`,
  `diffSpectrumFreq_powerSubThree_three_one_three_rat_ne`).
- By contrast, Theorem 1(ii) ($1 \le \delta(F) \le 5$), Eqs. (21)–(22) (Lemma 8), Theorem 9
  ($\omega_5 = 0$ at $(3, 1)$), and Eq. (37) hold unconditionally for all odd primes $p \ge 3$
  and $n > 0$.
-/

public section

namespace Papers.arxiv_2108_03088

open FiniteField

/-! ### 1. Alternating System Formulas in Terms of $T_1$ and $(3, 1)$ Disproofs -/

section AlternatingSystemFormulas

private lemma quadChar_two_galoisField_three_one : quadChar (GaloisField 3 1) 2 = -1 := by
  have hz : quadChar (ZMod 3) 2 = -1 := by
    rw [quadChar_neg_one_iff_not_isSquare]; rintro ⟨x, hx⟩; fin_cases x <;> revert hx <;> decide
  simpa only [Nat.cast_ofNat, hz, pow_one] using
    quadChar_natCast_galoisField 3 1 (by decide) one_ne_zero 2

private lemma quadChar_neg_one_galoisField_three_one : quadChar (GaloisField 3 1) (-1) = -1 := by
  have h3 : (3 : GaloisField 3 1) = 0 := CharP.cast_eq_zero (GaloisField 3 1) 3
  rw [show (-1 : GaloisField 3 1) = 2 by linear_combination -h3]
  exact quadChar_two_galoisField_three_one

private lemma quadChar_three_galoisField_three_one : quadChar (GaloisField 3 1) 3 = 0 := by
  rw [show (3 : GaloisField 3 1) = 0 from CharP.cast_eq_zero (GaloisField 3 1) 3, quadChar_zero]

private lemma quadChar_neg_three_galoisField_three_one : quadChar (GaloisField 3 1) (-3) = 0 := by
  rw [show (-3 : GaloisField 3 1) = 0 by
    rw [neg_eq_zero]; exact CharP.cast_eq_zero (GaloisField 3 1) 3, quadChar_zero]

private lemma quarticAuxRootCount_one_galoisField_three_one :
    quarticAuxRootCount (1 : GaloisField 3 1) = 0 :=
  quarticAuxRootCount_one_of_quadChar_two_neg_one quadChar_two_galoisField_three_one

/-- Over any finite field $K$ of characteristic different from $2$, each coordinate-zero subset
$\mathcal{M}_i$ ($i \in \{0, 1, 2, 3\}$) of `invSqMap` has cardinality
$|K| + (1 + T_1)(|K| - 1)$. -/
theorem natCard_alternatingCoordZeroSet_invSqMap_eq_quarticAuxRootCount
    {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2) (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (invSqMap : K → K) i) =
      Nat.card K + (1 + quarticAuxRootCount (1 : K)) * (Nat.card K - 1) := by
  rw [natCard_alternatingCoordZeroSet_invSqMap i, diffEntry_invSqMap_one_one hK, mul_comm]

/-- Over $\mathbb{F}_{p^n}$ with $p \ge 3$, $n > 0$, and $p^n > 3$, each coordinate-zero subset
$\mathcal{M}_i$ ($i \in \{0, 1, 2, 3\}$) of `powerSubThree p n` has cardinality
$p^n + (1 + T_1)(p^n - 1)$. -/
theorem natCard_alternatingCoordZeroSet_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (hp3 : 3 < p ^ n) (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (powerSubThree p n) i) =
      p ^ n + (1 + quarticAuxRootCount (1 : GaloisField p n)) * (p ^ n - 1) := by
  rw [natCard_alternatingCoordZeroSet_powerSubThree_eq_diffEntry hn hp3 i,
    diffEntry_powerSubThree_one_one hp hn hp3, mul_comm]

/-- Sharpness witness at $(p, n) = (3, 1)$: $|\mathcal{M}_i| = 9$, whereas
$3^1 + (1 + T_1)(3^1 - 1) = 5$. -/
theorem natCard_alternatingCoordZeroSet_three_one_ne (i : Fin 4) :
    Nat.card ↥(alternatingCoordZeroSet (powerSubThree 3 1) i) ≠
      3 ^ 1 + (1 + quarticAuxRootCount (1 : GaloisField 3 1)) * (3 ^ 1 - 1) := by
  rw [natCard_alternatingCoordZeroSet_three_one i, quarticAuxRootCount_one_galoisField_three_one]
  decide

/-- Over any finite field $K$ of characteristic different from $2$, the alternating difference
solution count $M$ of `invSqMap` satisfies
$M = 1 + (|K| - 1)(3|K| + \lambda_2(K) + 4 T_1 - 4 - 2\eta(-1) - \eta(-3)(2 + \eta(-3)))$. -/
theorem alternatingDiffCount_invSqMap_eq_quarticAuxRootCount
    {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    (alternatingDiffCount (invSqMap : K → K) : ℤ) =
      1 + ((Nat.card K : ℤ) - 1) *
        (3 * (Nat.card K : ℤ) + lambdaTwoSum K + 4 * (quarticAuxRootCount (1 : K) : ℤ) - 4 -
          2 * quadChar K (-1) - quadChar K (-3) * (2 + quadChar K (-3))) := by
  rw [alternatingDiffCount_invSqMap hK, diffEntry_invSqMap_one_one hK]; push_cast; ring

/-- Over $\mathbb{F}_{p^n}$ with $p \ge 3$, $n > 0$, and $p^n > 3$, the alternating difference
solution count $M$ of `powerSubThree p n` satisfies
$M = 1 + (p^n - 1)(3 p^n + \lambda_{2,p^n} + 4 T_1 - 4 - 2\eta(-1) - \eta(-3)(2 + \eta(-3)))$. -/
theorem alternatingDiffCount_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    (alternatingDiffCount (powerSubThree p n) : ℤ) =
      1 + ((p : ℤ) ^ n - 1) *
        (3 * (p : ℤ) ^ n + lambdaTwoSum (GaloisField p n) +
          4 * (quarticAuxRootCount (1 : GaloisField p n) : ℤ) - 4 -
          2 * quadChar (GaloisField p n) (-1) -
          quadChar (GaloisField p n) (-3) * (2 + quadChar (GaloisField p n) (-3))) := by
  rw [alternatingDiffCount_powerSubThree_eq_diffEntry hp hn hp3,
    diffEntry_powerSubThree_one_one hp hn hp3]; push_cast; ring

/-- Sharpness witness at $(p, n) = (3, 1)$: $M = 27$, whereas the formula in terms of $T_1$ and
$\lambda_{2,3^1}$ evaluates to $15$. -/
theorem alternatingDiffCount_powerSubThree_three_one_ne :
    (alternatingDiffCount (powerSubThree 3 1) : ℤ) ≠
      1 + ((3 : ℤ) ^ 1 - 1) *
        (3 * (3 : ℤ) ^ 1 + lambdaTwoSum (GaloisField 3 1) +
          4 * (quarticAuxRootCount (1 : GaloisField 3 1) : ℤ) - 4 -
          2 * quadChar (GaloisField 3 1) (-1) -
          quadChar (GaloisField 3 1) (-3) * (2 + quadChar (GaloisField 3 1) (-3))) := by
  rw [alternatingDiffCount_powerSubThree_three_one, lambdaTwoSum_galoisField_three 1,
    quadChar_two_galoisField_three_one, quarticAuxRootCount_one_galoisField_three_one,
    quadChar_neg_one_galoisField_three_one, quadChar_neg_three_galoisField_three_one]
  decide

end AlternatingSystemFormulas

/-! ### 2. Uniformity Bounds, $(3, 1)$ Frequency Table, and Power-Mapping Moment Identities -/

section UniformityAndMoments

private lemma diffEntry_powerSubThree_three_one_of_ne_zero {b : GaloisField 3 1} (hb : b ≠ 0) :
    diffEntry (powerSubThree 3 1) 1 b = 0 := by
  have hconst : powerSubThree 3 1 = fun _ ↦ (1 : GaloisField 3 1) := by
    funext x; rw [powerSubThree_def]; norm_num
  rw [diffEntry_def, hconst]
  have hEmpty : IsEmpty {x : GaloisField 3 1 //
      discreteDeriv (fun _ : GaloisField 3 1 ↦ 1) 1 x = b} :=
    ⟨fun ⟨_, hx⟩ ↦ hb (by simpa only [discreteDeriv_apply, sub_self] using hx.symm)⟩
  exact @Nat.card_of_isEmpty _ hEmpty

private lemma diffSpectrumFreq_powerSubThree_three_one_of_ne {i : ℕ} (hi0 : i ≠ 0) (hi3 : i ≠ 3) :
    diffSpectrumFreq (powerSubThree 3 1) i = 0 := by
  rw [diffSpectrumFreq_def]
  have hEmpty : IsEmpty {b : GaloisField 3 1 // diffEntry (powerSubThree 3 1) 1 b = i} := by
    refine ⟨fun ⟨b, hb⟩ ↦ ?_⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [diffEntry_powerSubThree_three_one_zero] at hb; exact hi3 hb.symm
    · rw [diffEntry_powerSubThree_three_one_of_ne_zero hb0] at hb; exact hi0 hb.symm
  exact @Nat.card_of_isEmpty _ hEmpty

private lemma eq_three_and_one_of_pow_le_three {p n : ℕ} (hp : 3 ≤ p) (hn : 0 < n)
    (hle : p ^ n ≤ 3) : p = 3 ∧ n = 1 := by
  have hn1 : n = 1 := by
    by_contra hne
    have h9 : 9 ≤ p ^ n :=
      (by norm_num : 9 = 3 ^ 2).le.trans
        ((Nat.pow_le_pow_left hp 2).trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n)))
    omega
  subst hn1; rw [pow_one] at hle; omega

/-- Over any finite field $K$ of characteristic different from $2$, the differential uniformity of
`invSqMap` ($x \mapsto x^{-2}$) is at most $5$. -/
theorem diffUniformity_invSqMap_le_five {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    diffUniformity (invSqMap : K → K) ≤ 5 := by
  rw [diffUniformity_le_iff_one isMulHomogeneous_invSqMap]; intro b
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [diffEntry_invSqMap_one_zero hK]; decide
  rcases eq_or_ne b 1 with rfl | hb1
  · have hle := quarticAuxRootCount_le_four (1 : K); rw [diffEntry_invSqMap_one_one hK]; omega
  rcases eq_or_ne b (-1) with rfl | hbm1
  · have hle := quarticAuxRootCount_le_four (-1 : K); rw [diffEntry_invSqMap_one_neg_one hK]; omega
  · exact (diffEntry_invSqMap_one_of_ne hb0 hb1 hbm1).le.trans
      ((quarticAuxRootCount_le_four b).trans (by decide))

/-- At $(p, n) = (3, 1)$, the constant mapping $x \mapsto x^{3^1 - 3} = 1$ on $\mathbb{F}_3$ has
differential uniformity $3$. -/
theorem diffUniformity_powerSubThree_three_one : diffUniformity (powerSubThree 3 1) = 3 :=
  le_antisymm
    ((diffUniformity_le_natCard (powerSubThree 3 1)).trans (GaloisField.card 3 1 one_ne_zero).le)
    (diffEntry_powerSubThree_three_one_zero.symm.le.trans
      (diffEntry_le_diffUniformity (powerSubThree 3 1) one_ne_zero 0))

/-- At $(p, n) = (3, 1)$, $\omega_0(x \mapsto x^{3^1 - 3}) = 2$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_zero :
    diffSpectrumFreq (powerSubThree 3 1) 0 = 2 := by
  classical
  let _ := Fintype.ofFinite (GaloisField 3 1)
  have hiff (b : GaloisField 3 1) : diffEntry (powerSubThree 3 1) 1 b = 0 ↔ b ≠ 0 := by
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [diffEntry_powerSubThree_three_one_zero]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd rfl h⟩
    · rw [diffEntry_powerSubThree_three_one_of_ne_zero hb0]; exact ⟨fun _ ↦ hb0, fun _ ↦ rfl⟩
  rw [diffSpectrumFreq_def, Nat.card_congr (Equiv.subtypeEquivRight hiff),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
    GaloisField.card 3 1 one_ne_zero]; norm_num

/-- At $(p, n) = (3, 1)$, $\omega_1(x \mapsto x^{3^1 - 3}) = 0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_one :
    diffSpectrumFreq (powerSubThree 3 1) 1 = 0 :=
  diffSpectrumFreq_powerSubThree_three_one_of_ne (by decide) (by decide)

/-- At $(p, n) = (3, 1)$, $\omega_2(x \mapsto x^{3^1 - 3}) = 0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_two :
    diffSpectrumFreq (powerSubThree 3 1) 2 = 0 :=
  diffSpectrumFreq_powerSubThree_three_one_of_ne (by decide) (by decide)

/-- At $(p, n) = (3, 1)$, $\omega_3(x \mapsto x^{3^1 - 3}) = 1$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_three :
    diffSpectrumFreq (powerSubThree 3 1) 3 = 1 := by
  have hiff (b : GaloisField 3 1) : diffEntry (powerSubThree 3 1) 1 b = 3 ↔ b = 0 := by
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [diffEntry_powerSubThree_three_one_zero]; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rw [diffEntry_powerSubThree_three_one_of_ne_zero hb0]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hb0⟩
  rw [diffSpectrumFreq_def, Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  exact Nat.card_unique

/-- At $(p, n) = (3, 1)$, $\omega_4(x \mapsto x^{3^1 - 3}) = 0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_four :
    diffSpectrumFreq (powerSubThree 3 1) 4 = 0 :=
  diffSpectrumFreq_powerSubThree_three_one_of_ne (by decide) (by decide)

/-- At $(p, n) = (3, 1)$, $\omega_5(x \mapsto x^{3^1 - 3}) = 0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_five :
    diffSpectrumFreq (powerSubThree 3 1) 5 = 0 :=
  diffSpectrumFreq_powerSubThree_three_one_of_ne (by decide) (by decide)

/-- Unconditional upper bound $\delta(x \mapsto x^{p^n - 3}) \le 5$ over $\mathbb{F}_{p^n}$ for
every odd prime $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$). -/
theorem diffUniformity_powerSubThree_le_five {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    diffUniformity (powerSubThree p n) ≤ 5 := by
  by_cases hp3 : 3 < p ^ n
  · rw [powerSubThree_eq_invSqMap hn hp3]
    exact diffUniformity_invSqMap_le_five (by rw [ringChar.eq (GaloisField p n) p]; omega)
  · obtain ⟨rfl, rfl⟩ := eq_three_and_one_of_pow_le_three hp hn (not_lt.mp hp3)
    rw [diffUniformity_powerSubThree_three_one]; decide

/-- Unconditional differential uniformity bounds $1 \le \delta(F) \le 5$ for
$F(x) = x^{p^n - 3}$ over $\mathbb{F}_{p^n}$ for every odd prime $p \ge 3$ and $n > 0$
(including $(p, n) = (3, 1)$). -/
theorem one_le_and_le_five_diffUniformity_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    1 ≤ diffUniformity (powerSubThree p n) ∧ diffUniformity (powerSubThree p n) ≤ 5 :=
  ⟨one_le_diffUniformity (powerSubThree p n), diffUniformity_powerSubThree_le_five hp hn⟩

/-- Zeroth-moment identity $\sum_{i=0}^{\delta} \omega_i = p^n$ for any power mapping
$x \mapsto x^d$ over $\mathbb{F}_{p^n}$ ($n > 0$). -/
theorem sum_diffSpectrumFreq_pow {p n d : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ∑ i ∈ Finset.range (diffUniformity (fun x : GaloisField p n ↦ x ^ d) + 1),
      diffSpectrumFreq (fun x : GaloisField p n ↦ x ^ d) i = p ^ n := by
  rw [sum_diffSpectrumFreq_eq_natCard, GaloisField.card p n hn.ne']

/-- First-moment identity $\sum_{i=0}^{\delta} i\,\omega_i = p^n$ for any power mapping
$x \mapsto x^d$ over $\mathbb{F}_{p^n}$ ($n > 0$). -/
theorem sum_mul_diffSpectrumFreq_pow {p n d : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ∑ i ∈ Finset.range (diffUniformity (fun x : GaloisField p n ↦ x ^ d) + 1),
      i * diffSpectrumFreq (fun x : GaloisField p n ↦ x ^ d) i = p ^ n := by
  rw [sum_mul_diffSpectrumFreq_eq_natCard, GaloisField.card p n hn.ne']

/-- Second-moment identity $\sum_{i=0}^{\delta} i^2\,\omega_i = (M - p^{2n}) / (p^n - 1)$ in
$\mathbb{Q}$ for any power mapping $x \mapsto x^d$ over $\mathbb{F}_{p^n}$ ($n > 0$). -/
theorem sum_sq_mul_diffSpectrumFreq_pow_rat {p n d : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((∑ i ∈ Finset.range (diffUniformity (fun x : GaloisField p n ↦ x ^ d) + 1),
      i ^ 2 * diffSpectrumFreq (fun x : GaloisField p n ↦ x ^ d) i : ℕ) : ℚ) =
      ((alternatingDiffCount (fun x : GaloisField p n ↦ x ^ d) : ℚ) - (p : ℚ) ^ (2 * n)) /
        ((p : ℚ) ^ n - 1) := by
  rw [sum_sq_mul_diffSpectrumFreq_rat (isMulHomogeneous_pow d), GaloisField.card p n hn.ne',
    Nat.cast_pow, ← pow_mul, mul_comm n 2]

/-- Fixed-range zeroth-moment identity $\sum_{i=0}^5 \omega_i = p^n$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$, including $(p, n) = (3, 1)$). -/
theorem sum_range_six_diffSpectrumFreq_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    ∑ i ∈ Finset.range 6, diffSpectrumFreq (powerSubThree p n) i = p ^ n := by
  have hsum := sum_range_f_diffSpectrumFreq_of_ge (fun _ ↦ 1)
    (diffUniformity_powerSubThree_le_five hp hn)
  simpa only [one_mul, sum_diffSpectrumFreq_eq_natCard, GaloisField.card p n hn.ne'] using hsum

/-- Fixed-range first-moment identity $\sum_{i=0}^5 i\,\omega_i = p^n$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$, including $(p, n) = (3, 1)$). -/
theorem sum_range_six_mul_diffSpectrumFreq_powerSubThree {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    ∑ i ∈ Finset.range 6, i * diffSpectrumFreq (powerSubThree p n) i = p ^ n := by
  have hsum := sum_range_f_diffSpectrumFreq_of_ge id (diffUniformity_powerSubThree_le_five hp hn)
  simpa only [id_eq, sum_mul_diffSpectrumFreq_eq_natCard, GaloisField.card p n hn.ne'] using hsum

/-- Fixed-range second-moment identity $\sum_{i=0}^5 i^2\,\omega_i = (M - p^{2n}) / (p^n - 1)$ in
$\mathbb{Q}$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$, including
$(p, n) = (3, 1)$). -/
theorem sum_range_six_sq_mul_diffSpectrumFreq_powerSubThree_rat {p n : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (hn : 0 < n) :
    ((∑ i ∈ Finset.range 6, i ^ 2 * diffSpectrumFreq (powerSubThree p n) i : ℕ) : ℚ) =
      ((alternatingDiffCount (powerSubThree p n) : ℚ) - (p : ℚ) ^ (2 * n)) /
        ((p : ℚ) ^ n - 1) := by
  rw [sum_range_f_diffSpectrumFreq_of_ge (· ^ 2) (diffUniformity_powerSubThree_le_five hp hn),
    sum_sq_mul_diffSpectrumFreq_rat (isMulHomogeneous_powerSubThree p n),
    GaloisField.card p n hn.ne', Nat.cast_pow, ← pow_mul, mul_comm n 2]

end UniformityAndMoments

/-! ### 3. Exact Evaluation of $\omega_5$ -/

section FrequencyFive

private lemma natCard_or_disjoint {α : Type*} [Finite α] {P Q : α → Prop}
    (hdisj : ∀ x, ¬ (P x ∧ Q x)) :
    Nat.card {x : α // P x ∨ Q x} = Nat.card {x : α // P x} + Nat.card {x : α // Q x} := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun x ↦
        if hP : P x.1 then Sum.inl ⟨x.1, hP⟩ else Sum.inr ⟨x.1, x.2.resolve_left hP⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, Or.inl x.2⟩) (fun x ↦ ⟨x.1, Or.inr x.2⟩)
      left_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      right_inv := by
        rintro (⟨x, hP⟩ | ⟨x, hQ⟩) <;> dsimp only <;> split_ifs with h
        · rfl
        · exact (h hP).elim
        · exact (hdisj x ⟨h, hQ⟩).elim
        · rfl }

private lemma natCard_pair_pred {α : Type*} [Finite α] {a b : α} (hab : a ≠ b) :
    Nat.card {x : α // x = a ∨ x = b} = 2 := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hset : (Finset.univ.filter fun x : α ↦ x = a ∨ x = b) = {a, b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
  rw [hset, Finset.card_pair hab]

private lemma natCard_cond_and_pair {α : Type*} [Finite α] (P : Prop) [Decidable P] {a b : α}
    (hab : a ≠ b) :
    Nat.card {x : α // P ∧ (x = a ∨ x = b)} = if P then 2 else 0 := by
  split_ifs with hP
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_right hP)]
    exact natCard_pair_pred hab
  · have hEmpty : IsEmpty {x : α // P ∧ (x = a ∨ x = b)} := ⟨fun ⟨_, h, _⟩ ↦ hP h⟩
    exact @Nat.card_of_isEmpty _ hEmpty

private lemma ite_two_zero_eq_two_iff (P : Prop) [Decidable P] :
    (if P then (2 : ℕ) else 0) = 2 ↔ P := by
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hc ↦ absurd hc (by decide), fun hc ↦ absurd hc h⟩

private lemma ite_two_zero_eq_zero_iff (P : Prop) [Decidable P] :
    (if P then (2 : ℕ) else 0) = 0 ↔ ¬ P := by
  split_ifs with h
  · exact ⟨fun hc ↦ absurd hc (by decide), fun hc ↦ absurd h hc⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

private lemma quarticAuxRootCount_one_le_three_of_seven_eq_zero {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) (h7 : (7 : K) = 0) :
    quarticAuxRootCount (1 : K) ≤ 3 := by
  have hfac (x : K) : (quarticAuxPoly (1 : K)).eval x = 0 ↔ x = 1 ∨ (x + 2) ^ 2 = 3 := by
    rw [eval_quarticAuxPoly, inv_one, mul_one,
      show x ^ 4 + 2 * x ^ 3 + x ^ 2 + 2 * x + 1 =
        (x - 1) ^ 2 * ((x + 2) ^ 2 - 3) + 7 * x ^ 2 by ring,
      h7, zero_mul, add_zero, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  have hdisj (x : K) : ¬ (x = 1 ∧ (x + 2) ^ 2 = 3) := by
    rintro ⟨rfl, hsq⟩; exact one_ne_zero (by linear_combination h7 - hsq)
  have hcast := natCard_sq_eq_eq_quadChar_add_one hK (3 : K)
  have hcongr : {x : K // (x + 2) ^ 2 = 3} ≃ {y : K // y ^ 2 = 3} :=
    (Equiv.addRight (2 : K)).subtypeEquiv fun _ ↦ Iff.rfl
  rw [quarticAuxRootCount_def, Nat.card_congr (Equiv.subtypeEquivRight hfac),
    natCard_or_disjoint hdisj, Nat.card_unique, Nat.card_congr hcongr]
  rcases quadChar_trichotomy (3 : K) with hq | hq | hq <;> rw [hq] at hcast <;> omega

private lemma quarticAuxRootCount_one_eq_four_iff_field {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) :
    quarticAuxRootCount (1 : K) = 4 ↔
      quadChar K 2 = 1 ∧ quadChar K (-7) = 1 ∧
        ∃ s : K, s ^ 2 = 2 ∧ quadChar K (-1 + 2 * s) = 1 := by
  refine ⟨fun hT ↦ ?_, fun ⟨h2, h7, hs⟩ ↦ quarticAuxRootCount_one_of_quadChar_split_one h2 h7 hs⟩
  have h2 : quadChar K 2 = 1 := by
    rcases quadChar_dichotomy (Ring.two_ne_zero hK) with hpos | hneg
    · exact hpos
    · rw [quarticAuxRootCount_one_of_quadChar_two_neg_one hneg] at hT; omega
  have h7 : quadChar K (-7) = 1 := by
    rcases quadChar_trichotomy (-7 : K) with h0 | hpos | hneg
    · have hle := quarticAuxRootCount_one_le_three_of_seven_eq_zero hK
        (neg_eq_zero.mp (quadChar_eq_zero_iff.mp h0))
      omega
    · exact hpos
    · rw [quarticAuxRootCount_one_of_quadChar_neg_seven_neg_one h2 hneg] at hT; omega
  refine ⟨h2, h7, ?_⟩
  by_contra hnot
  rw [quarticAuxRootCount_one_of_quadChar_split_neg_one h2 h7
    ((not_exists_sq_eq_two_quadChar_eq_one_iff h2 h7).mp hnot)] at hT; omega

/-- Over any finite field $K$ of characteristic different from $2$, the unit-shift differential
frequency $\omega_5$ of `invSqMap` equals $2$ if $\eta(2) = \eta(-7) = 1$ and
$\eta(-1 + 2 s) = 1$ for some $s \in K$ with $s^2 = 2$, and $0$ otherwise. -/
theorem diffSpectrumFreq_invSqMap_five {K : Type*} [Field K] [Finite K] (hK : ringChar K ≠ 2) :
    diffSpectrumFreq (invSqMap : K → K) 5 =
      @ite _ (quadChar K 2 = 1 ∧ quadChar K (-7) = 1 ∧
        ∃ s : K, s ^ 2 = 2 ∧ quadChar K (-1 + 2 * s) = 1)
        (Classical.propDecidable _) 2 0 := by
  have hiff_b (b : K) :
      diffEntry (invSqMap : K → K) 1 b = 5 ↔
        (quadChar K 2 = 1 ∧ quadChar K (-7) = 1 ∧
          ∃ s : K, s ^ 2 = 2 ∧ quadChar K (-1 + 2 * s) = 1) ∧ (b = 1 ∨ b = -1) := by
    rw [← quarticAuxRootCount_one_eq_four_iff_field hK]
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [diffEntry_invSqMap_one_zero hK]
      exact ⟨fun h ↦ absurd h (by decide), fun ⟨_, hor⟩ ↦ hor.elim
        (fun h ↦ absurd h zero_ne_one) (fun h ↦ absurd h (neg_ne_zero.mpr one_ne_zero).symm)⟩
    rcases eq_or_ne b 1 with rfl | hb1
    · rw [diffEntry_invSqMap_one_one hK]
      exact ⟨fun h ↦ ⟨by omega, Or.inl rfl⟩, fun ⟨hT, _⟩ ↦ by omega⟩
    rcases eq_or_ne b (-1) with rfl | hbm1
    · rw [diffEntry_invSqMap_one_neg_one hK, quarticAuxRootCount_neg]
      exact ⟨fun h ↦ ⟨by omega, Or.inr rfl⟩, fun ⟨hT, _⟩ ↦ by omega⟩
    · rw [diffEntry_invSqMap_one_of_ne hb0 hb1 hbm1]
      have hle := quarticAuxRootCount_le_four b
      exact ⟨fun h ↦ by omega,
        fun ⟨_, hor⟩ ↦ hor.elim (fun h ↦ absurd h hb1) (fun h ↦ absurd h hbm1)⟩
  rw [diffSpectrumFreq_def, Nat.card_congr (Equiv.subtypeEquivRight hiff_b)]
  exact @natCard_cond_and_pair K _ _ (Classical.propDecidable _) 1 (-1)
    (Ring.neg_one_ne_one_of_char_ne_two hK).symm

/-- Characterization of $\omega_5 = 2$ for `invSqMap` over a finite field $K$ of characteristic
different from $2$. -/
theorem diffSpectrumFreq_invSqMap_five_eq_two_iff {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) :
    diffSpectrumFreq (invSqMap : K → K) 5 = 2 ↔
      quadChar K 2 = 1 ∧ quadChar K (-7) = 1 ∧
        ∃ s : K, s ^ 2 = 2 ∧ quadChar K (-1 + 2 * s) = 1 := by
  rw [diffSpectrumFreq_invSqMap_five hK]
  exact @ite_two_zero_eq_two_iff _ (Classical.propDecidable _)

/-- Characterization of $\omega_5 = 0$ for `invSqMap` over a finite field $K$ of characteristic
different from $2$. -/
theorem diffSpectrumFreq_invSqMap_five_eq_zero_iff {K : Type*} [Field K] [Finite K]
    (hK : ringChar K ≠ 2) :
    diffSpectrumFreq (invSqMap : K → K) 5 = 0 ↔
      ¬ (quadChar K 2 = 1 ∧ quadChar K (-7) = 1 ∧
        ∃ s : K, s ^ 2 = 2 ∧ quadChar K (-1 + 2 * s) = 1) := by
  rw [diffSpectrumFreq_invSqMap_five hK]
  exact @ite_two_zero_eq_zero_iff _ (Classical.propDecidable _)

/-- Unconditional exact evaluation of $\omega_5$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$
for every odd prime $p \ge 3$ and $n > 0$ (including $(p, n) = (3, 1)$, where both sides equal
$0$). -/
theorem diffSpectrumFreq_powerSubThree_five {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    diffSpectrumFreq (powerSubThree p n) 5 =
      @ite _ (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1)
        (Classical.propDecidable _) 2 0 := by
  by_cases hp3 : 3 < p ^ n
  · rw [powerSubThree_eq_invSqMap hn hp3]
    exact diffSpectrumFreq_invSqMap_five (by rw [ringChar.eq (GaloisField p n) p]; omega)
  · obtain ⟨rfl, rfl⟩ := eq_three_and_one_of_pow_le_three hp hn (not_lt.mp hp3)
    rw [diffSpectrumFreq_powerSubThree_three_one_five]
    split_ifs with hcond
    · have h2 := hcond.1; rw [quadChar_two_galoisField_three_one] at h2; omega
    · rfl

/-- Unconditional characterization of $\omega_5 = 2$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem diffSpectrumFreq_powerSubThree_five_eq_two_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    diffSpectrumFreq (powerSubThree p n) 5 = 2 ↔
      quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1 := by
  rw [diffSpectrumFreq_powerSubThree_five hp hn]
  exact @ite_two_zero_eq_two_iff _ (Classical.propDecidable _)

/-- Unconditional characterization of $\omega_5 = 0$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem diffSpectrumFreq_powerSubThree_five_eq_zero_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    diffSpectrumFreq (powerSubThree p n) 5 = 0 ↔
      ¬ (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = 1 ∧
        ∃ s : GaloisField p n, s ^ 2 = 2 ∧ quadChar (GaloisField p n) (-1 + 2 * s) = 1) := by
  rw [diffSpectrumFreq_powerSubThree_five hp hn]
  exact @ite_two_zero_eq_zero_iff _ (Classical.propDecidable _)

end FrequencyFive

/-! ### 4. Exact Evaluation of $\omega_3$ and $(p, n) = (3, 1)$ Disproofs -/

section FrequencyThree

/-- First arithmetic condition $\mathrm{C}_1$ for $\omega_3$: $\eta(2) = 1$ and $\eta(-7) = -1$
in $\mathbb{F}_{p^n}$, characterizing when $b = \pm 1$ satisfy $\delta_F(1, b) = 3$ for
$p^n > 3$. -/
def condThreeOne (p n : ℕ) [Fact p.Prime] : Prop :=
  quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1

/-- Definitional unfolding of `condThreeOne`. -/
theorem condThreeOne_def (p n : ℕ) [Fact p.Prime] :
    condThreeOne p n =
      (quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1) := by rfl

/-- Equivalence characterization of `condThreeOne`. -/
@[simp, grind =]
theorem condThreeOne_iff {p n : ℕ} [Fact p.Prime] :
    condThreeOne p n ↔
      quadChar (GaloisField p n) 2 = 1 ∧ quadChar (GaloisField p n) (-7) = -1 := by rfl

/-- Decidability instance for `condThreeOne`. -/
noncomputable instance instDecidableCondThreeOne (p n : ℕ) [Fact p.Prime] :
    Decidable (condThreeOne p n) :=
  decidable_of_iff _ condThreeOne_iff.symm

/-- Second arithmetic condition $\mathrm{C}_2$ for $\omega_3$: $\eta(-3) = 1$, $\eta(6) = 1$, and
$p \neq 7$ in $\mathbb{F}_{p^n}$, characterizing when $b = \pm 3\sqrt{-3} \notin \{0, \pm 1\}$
satisfy $\delta_F(1, b) = 3$ for $p^n > 3$. -/
def condThreeTwo (p n : ℕ) [Fact p.Prime] : Prop :=
  quadChar (GaloisField p n) (-3) = 1 ∧ quadChar (GaloisField p n) 6 = 1 ∧ p ≠ 7

/-- Definitional unfolding of `condThreeTwo`. -/
theorem condThreeTwo_def (p n : ℕ) [Fact p.Prime] :
    condThreeTwo p n =
      (quadChar (GaloisField p n) (-3) = 1 ∧ quadChar (GaloisField p n) 6 = 1 ∧ p ≠ 7) := by rfl

/-- Equivalence characterization of `condThreeTwo`. -/
@[simp, grind =]
theorem condThreeTwo_iff {p n : ℕ} [Fact p.Prime] :
    condThreeTwo p n ↔
      quadChar (GaloisField p n) (-3) = 1 ∧ quadChar (GaloisField p n) 6 = 1 ∧ p ≠ 7 := by rfl

/-- Decidability instance for `condThreeTwo`. -/
noncomputable instance instDecidableCondThreeTwo (p n : ℕ) [Fact p.Prime] :
    Decidable (condThreeTwo p n) :=
  decidable_of_iff _ condThreeTwo_iff.symm

private lemma condThreeTwo_iff_neg_two {p n : ℕ} [Fact p.Prime] :
    condThreeTwo p n ↔
      p ≠ 7 ∧ quadChar (GaloisField p n) (-3) = 1 ∧ quadChar (GaloisField p n) (-2) = 1 := by
  rw [condThreeTwo_iff]
  have h6 : (6 : GaloisField p n) = (-3) * (-2) := by norm_num
  refine ⟨fun ⟨hq3, hq6, hp7⟩ ↦ ?_, fun ⟨hp7, hq3, hq2⟩ ↦ ⟨hq3, ?_, hp7⟩⟩
  · rw [h6, map_mul, hq3, one_mul] at hq6; exact ⟨hp7, hq3, hq6⟩
  · rw [h6, map_mul, hq3, hq2, one_mul]

private lemma ite_two_add_ite_two (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then 2 else 0) + (if Q then 2 else 0) =
      if P ∧ Q then 4 else if P ∨ Q then 2 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp only [hP, hQ, and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte]

private lemma two_mul_ite_four_two (P Q : Prop) [Decidable P] [Decidable Q] :
    2 * (Nat.cast (if P ∧ Q then 4 else if P ∨ Q then 2 else 0) : ℤ) =
      (if P then 4 else 0) + (if Q then 4 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;>
    simp only [hP, hQ, and_self, and_false, false_and, or_self, or_false, false_or, ↓reduceIte] <;>
    norm_num

private lemma cast_prime_ne_zero {p q : ℕ} [Fact p.Prime] {F : Type*} [Field F] [CharP F p]
    (hq : q.Prime) (hpq : p ≠ q) : (q : F) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff F p q]; intro hdvd
  exact (hq.eq_one_or_self_of_dvd p hdvd).elim (Fact.out : p.Prime).ne_one hpq

private lemma nonunit_branch_three_iff {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) (b : GaloisField p n) :
    (b ≠ 1 ∧ b ≠ -1 ∧ diffEntry (powerSubThree p n) 1 b = 3) ↔
      condThreeTwo p n ∧
        ∃ s : GaloisField p n, s ^ 2 = -3 ∧ (b = 3 * s ∨ b = -3 * s) := by
  constructor
  · rintro ⟨hb1, hbm1, hd⟩
    have hb0 : b ≠ 0 := by
      rintro rfl; rw [diffEntry_powerSubThree_one_zero hp hn hp3] at hd; omega
    rw [diffEntry_powerSubThree_one_of_ne hn hp3 hb0 hb1 hbm1,
      quarticAuxRootCount_eq_three_iff hp hb0 hb1 hbm1] at hd
    exact ⟨condThreeTwo_iff_neg_two.mpr ⟨hd.1, hd.2.1, hd.2.2.1⟩, hd.2.2.2⟩
  · rintro ⟨hc2, s, hs, hb_or⟩
    obtain ⟨hp7, hq3, hq2⟩ := condThreeTwo_iff_neg_two.mp hc2
    have h3_ne : (-3 : GaloisField p n) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [hq3]; decide)
    have hs0 : s ≠ 0 := fun h ↦ h3_ne (by rw [← hs, h, sq, mul_zero])
    have hb0 : b ≠ 0 := hb_or.elim
      (fun h ↦ h ▸ mul_ne_zero (neg_ne_zero.mp h3_ne) hs0) (fun h ↦ h ▸ mul_ne_zero h3_ne hs0)
    have hbsq : b ^ 2 = -27 := by rcases hb_or with rfl | rfl <;> linear_combination 9 * hs
    have hbsq_ne : b ^ 2 ≠ 1 := by
      intro h1
      have hdvd : p ∣ 28 := (CharP.cast_eq_zero_iff (GaloisField p n) p 28).mp
        (by linear_combination hbsq - h1)
      have hp_prime : p.Prime := Fact.out
      rcases hp_prime.dvd_mul.mp (show p ∣ 4 * 7 by omega) with hd4 | hd7
      · have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (hp_prime.dvd_of_dvd_pow (n := 2) hd4); omega
      · exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd p hd7).elim (by omega) hp7
    have hb1 : b ≠ 1 := fun h ↦ hbsq_ne (by rw [h, one_pow])
    have hbm1 : b ≠ -1 := fun h ↦ hbsq_ne (by rw [h, neg_one_sq])
    refine ⟨hb1, hbm1, ?_⟩
    rw [diffEntry_powerSubThree_one_of_ne hn hp3 hb0 hb1 hbm1,
      quarticAuxRootCount_eq_three_iff hp hb0 hb1 hbm1]
    exact ⟨hp7, hq3, hq2, s, hs, hb_or⟩

/-- Exact piecewise evaluation of $\omega_3$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$ when
$p \ge 3$, $n > 0$, and $p^n > 3$: $\omega_3 = 4$ when both `condThreeOne p n` and
`condThreeTwo p n` hold, $\omega_3 = 2$ when exactly one holds, and $\omega_3 = 0$ otherwise. -/
theorem diffSpectrumFreq_powerSubThree_three {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n)
    (hp3 : 3 < p ^ n) :
    diffSpectrumFreq (powerSubThree p n) 3 =
      if condThreeOne p n ∧ condThreeTwo p n then 4
      else if condThreeOne p n ∨ condThreeTwo p n then 2
      else 0 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  have hsplit (b : GaloisField p n) :
      diffEntry (powerSubThree p n) 1 b = 3 ↔
        ((b = 1 ∨ b = -1) ∧ diffEntry (powerSubThree p n) 1 b = 3) ∨
          (b ≠ 1 ∧ b ≠ -1 ∧ diffEntry (powerSubThree p n) 1 b = 3) := by tauto
  have hdisj (b : GaloisField p n) :
      ¬ (((b = 1 ∨ b = -1) ∧ diffEntry (powerSubThree p n) 1 b = 3) ∧
          (b ≠ 1 ∧ b ≠ -1 ∧ diffEntry (powerSubThree p n) 1 b = 3)) :=
    fun ⟨⟨hor, _⟩, ⟨hb1, hbm1, _⟩⟩ ↦ hor.elim hb1 hbm1
  rw [diffSpectrumFreq_def, Nat.card_congr (Equiv.subtypeEquivRight hsplit),
    natCard_or_disjoint hdisj]
  have hunit_iff (b : GaloisField p n) :
      ((b = 1 ∨ b = -1) ∧ diffEntry (powerSubThree p n) 1 b = 3) ↔
        condThreeOne p n ∧ (b = 1 ∨ b = -1) := by
    rcases eq_or_ne b 1 with rfl | hb1
    · rw [diffEntry_powerSubThree_one_one hp hn hp3,
        show 1 + quarticAuxRootCount (1 : GaloisField p n) = 3 ↔
          quarticAuxRootCount (1 : GaloisField p n) = 2 by omega,
        quarticAuxRootCount_one_eq_two_iff hp hn, ← condThreeOne_iff]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h, Or.inl rfl⟩, fun ⟨h, _⟩ ↦ ⟨Or.inl rfl, h⟩⟩
    rcases eq_or_ne b (-1) with rfl | hbm1
    · rw [diffEntry_powerSubThree_one_neg_one hp hn hp3, quarticAuxRootCount_neg,
        show 1 + quarticAuxRootCount (1 : GaloisField p n) = 3 ↔
          quarticAuxRootCount (1 : GaloisField p n) = 2 by omega,
        quarticAuxRootCount_one_eq_two_iff hp hn, ← condThreeOne_iff]
      exact ⟨fun ⟨_, h⟩ ↦ ⟨h, Or.inr rfl⟩, fun ⟨h, _⟩ ↦ ⟨Or.inr rfl, h⟩⟩
    · tauto
  have hcard1 :
      Nat.card {b : GaloisField p n //
          (b = 1 ∨ b = -1) ∧ diffEntry (powerSubThree p n) 1 b = 3} =
        if condThreeOne p n then 2 else 0 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hunit_iff)]
    exact natCard_cond_and_pair (condThreeOne p n) (Ring.neg_one_ne_one_of_char_ne_two hF2).symm
  have hcard2 :
      Nat.card {b : GaloisField p n //
          b ≠ 1 ∧ b ≠ -1 ∧ diffEntry (powerSubThree p n) 1 b = 3} =
        if condThreeTwo p n then 2 else 0 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (nonunit_branch_three_iff hp hn hp3))]
    split_ifs with hc2
    · rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_right hc2)]
      have hq3 : quadChar (GaloisField p n) (-3) = 1 := (condThreeTwo_iff.mp hc2).1
      have h3_ne : (-3 : GaloisField p n) ≠ 0 := quadChar_eq_zero_iff.not.mp (by rw [hq3]; decide)
      obtain ⟨s₀, hs₀⟩ := (quadChar_one_iff_isSquare h3_ne).mp hq3
      have hs₀_sq : s₀ ^ 2 = -3 := by rw [sq, ← hs₀]
      have hs₀_ne : s₀ ≠ 0 := fun h ↦ h3_ne (by rw [← hs₀_sq, h, sq, mul_zero])
      have hpair_iff (b : GaloisField p n) :
          (∃ s : GaloisField p n, s ^ 2 = -3 ∧ (b = 3 * s ∨ b = -3 * s)) ↔
            b = 3 * s₀ ∨ b = -3 * s₀ := by
        refine ⟨fun ⟨s, hs, hb_or⟩ ↦ ?_, fun h ↦ ⟨s₀, hs₀_sq, h⟩⟩
        rcases mul_eq_zero.mp (by linear_combination hs - hs₀_sq : (s - s₀) * (s + s₀) = 0) with
          hsub | hadd
        · rwa [sub_eq_zero.mp hsub] at hb_or
        · rw [eq_neg_of_add_eq_zero_left hadd] at hb_or
          exact hb_or.elim (fun h ↦ Or.inr (by linear_combination h))
            (fun h ↦ Or.inl (by linear_combination h))
      rw [Nat.card_congr (Equiv.subtypeEquivRight hpair_iff)]
      exact natCard_pair_pred fun h ↦
        mul_ne_zero (Ring.two_ne_zero hF2) (mul_ne_zero (neg_ne_zero.mp h3_ne) hs₀_ne)
          (by linear_combination h)
    · have hEmpty : IsEmpty {b : GaloisField p n //
          condThreeTwo p n ∧ ∃ s : GaloisField p n, s ^ 2 = -3 ∧ (b = 3 * s ∨ b = -3 * s)} :=
        ⟨fun ⟨_, h, _⟩ ↦ hc2 h⟩
      exact @Nat.card_of_isEmpty _ hEmpty
  rw [hcard1, hcard2, ite_two_add_ite_two]

private lemma quadChar_term_condThreeOne {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    quadChar (GaloisField p n) 7 ^ 2 * quadChar (GaloisField p n) 3 ^ 2 *
        ((1 + quadChar (GaloisField p n) 2) * (1 - quadChar (GaloisField p n) (-7))) =
      if condThreeOne p n then 4 else 0 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rcases eq_or_ne p 3 with rfl | hp3
  · have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
    have hnot : ¬ condThreeOne 3 n := by
      rw [condThreeOne_iff]; rintro ⟨h2, h7⟩
      rw [show (-7 : GaloisField 3 n) = 2 by linear_combination -3 * h3, h2] at h7; omega
    rw [ite_eq_right hnot, show (3 : GaloisField 3 n) = 0 from h3, quadChar_zero]; norm_num
  rcases eq_or_ne p 7 with rfl | hp7
  · have h7 : (7 : GaloisField 7 n) = 0 := CharP.cast_eq_zero (GaloisField 7 n) 7
    have hnot : ¬ condThreeOne 7 n := by
      rw [condThreeOne_iff]; rintro ⟨_, hm7⟩
      rw [show (-7 : GaloisField 7 n) = 0 by rw [neg_eq_zero]; exact h7, quadChar_zero] at hm7
      omega
    rw [ite_eq_right hnot, show (7 : GaloisField 7 n) = 0 from h7, quadChar_zero]; norm_num
  · have h7_ne : (7 : GaloisField p n) ≠ 0 :=
      by simpa only [Nat.cast_ofNat] using cast_prime_ne_zero (F := GaloisField p n) (by decide) hp7
    have h3_ne : (3 : GaloisField p n) ≠ 0 :=
      by simpa only [Nat.cast_ofNat] using cast_prime_ne_zero (F := GaloisField p n) (by decide) hp3
    rw [quadChar_sq_one h7_ne, quadChar_sq_one h3_ne, one_mul, one_mul]
    rcases quadChar_dichotomy (Ring.two_ne_zero hF2) with h2 | h2 <;>
      rcases quadChar_dichotomy (neg_ne_zero.mpr h7_ne) with hm7 | hm7
    · rw [ite_eq_right (by rw [condThreeOne_iff]; omega), h2, hm7]; norm_num
    · rw [ite_eq_left (condThreeOne_iff.mpr ⟨h2, hm7⟩), h2, hm7]; norm_num
    · rw [ite_eq_right (by rw [condThreeOne_iff]; omega), h2, hm7]; norm_num
    · rw [ite_eq_right (by rw [condThreeOne_iff]; omega), h2, hm7]; norm_num

private lemma quadChar_term_condThreeTwo {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) :
    quadChar (GaloisField p n) 7 ^ 2 * quadChar (GaloisField p n) 3 ^ 2 *
        ((1 + quadChar (GaloisField p n) (-2)) * (1 + quadChar (GaloisField p n) (-3))) =
      if condThreeTwo p n then 4 else 0 := by
  have hF2 : ringChar (GaloisField p n) ≠ 2 := by rw [ringChar.eq (GaloisField p n) p]; omega
  rcases eq_or_ne p 3 with rfl | hp3
  · have h3 : (3 : GaloisField 3 n) = 0 := CharP.cast_eq_zero (GaloisField 3 n) 3
    have hnot : ¬ condThreeTwo 3 n := by
      rw [condThreeTwo_iff]; rintro ⟨hm3, _, _⟩
      rw [show (-3 : GaloisField 3 n) = 0 by rw [neg_eq_zero]; exact h3, quadChar_zero] at hm3
      omega
    rw [ite_eq_right hnot, show (3 : GaloisField 3 n) = 0 from h3, quadChar_zero]; norm_num
  rcases eq_or_ne p 7 with rfl | hp7
  · have h7 : (7 : GaloisField 7 n) = 0 := CharP.cast_eq_zero (GaloisField 7 n) 7
    have hnot : ¬ condThreeTwo 7 n := fun h ↦ (condThreeTwo_iff.mp h).2.2 rfl
    rw [ite_eq_right hnot, show (7 : GaloisField 7 n) = 0 from h7, quadChar_zero]; norm_num
  · have h7_ne : (7 : GaloisField p n) ≠ 0 :=
      by simpa only [Nat.cast_ofNat] using cast_prime_ne_zero (F := GaloisField p n) (by decide) hp7
    have h3_ne : (3 : GaloisField p n) ≠ 0 :=
      by simpa only [Nat.cast_ofNat] using cast_prime_ne_zero (F := GaloisField p n) (by decide) hp3
    rw [quadChar_sq_one h7_ne, quadChar_sq_one h3_ne, one_mul, one_mul]
    rcases quadChar_dichotomy (neg_ne_zero.mpr (Ring.two_ne_zero hF2)) with hm2 | hm2 <;>
      rcases quadChar_dichotomy (neg_ne_zero.mpr h3_ne) with hm3 | hm3
    · rw [ite_eq_left (condThreeTwo_iff_neg_two.mpr ⟨hp7, hm3, hm2⟩), hm2, hm3]; norm_num
    · rw [ite_eq_right (by rw [condThreeTwo_iff_neg_two]; omega), hm2, hm3]; norm_num
    · rw [ite_eq_right (by rw [condThreeTwo_iff_neg_two]; omega), hm2, hm3]; norm_num
    · rw [ite_eq_right (by rw [condThreeTwo_iff_neg_two]; omega), hm2, hm3]; norm_num

/-- Integer quadratic-character identity for $2 \omega_3$ of `powerSubThree p n` over
$\mathbb{F}_{p^n}$ when $p \ge 3$, $n > 0$, and $p^n > 3$. -/
theorem two_mul_diffSpectrumFreq_powerSubThree_three_int {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (hp3 : 3 < p ^ n) :
    2 * (diffSpectrumFreq (powerSubThree p n) 3 : ℤ) =
      quadChar (GaloisField p n) 7 ^ 2 * quadChar (GaloisField p n) 3 ^ 2 *
        ((1 + quadChar (GaloisField p n) 2) * (1 - quadChar (GaloisField p n) (-7)) +
          (1 + quadChar (GaloisField p n) (-2)) * (1 + quadChar (GaloisField p n) (-3))) := by
  rw [mul_add, quadChar_term_condThreeOne hp, quadChar_term_condThreeTwo hp,
    diffSpectrumFreq_powerSubThree_three hp hn hp3]
  exact two_mul_ite_four_two (condThreeOne p n) (condThreeTwo p n)

/-- Closed quadratic-character formula in $\mathbb{Q}$ for $\omega_3$ of `powerSubThree p n` over
$\mathbb{F}_{p^n}$ when $p \ge 3$, $n > 0$, and $p^n > 3$. -/
theorem diffSpectrumFreq_powerSubThree_three_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) (hp3 : 3 < p ^ n) :
    (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) =
      ((quadChar (GaloisField p n) 7 : ℚ) ^ 2 * (quadChar (GaloisField p n) 3 : ℚ) ^ 2 / 2) *
        ((1 + (quadChar (GaloisField p n) 2 : ℚ)) *
            (1 - (quadChar (GaloisField p n) (-7) : ℚ)) +
          (1 + (quadChar (GaloisField p n) (-2) : ℚ)) *
            (1 + (quadChar (GaloisField p n) (-3) : ℚ))) := by
  have hint := congrArg (Int.cast : ℤ → ℚ)
    (two_mul_diffSpectrumFreq_powerSubThree_three_int hp hn hp3)
  push_cast at hint; linarith

/-- Nonvanishing of $\omega_3$ at $(p, n) = (3, 1)$: $\omega_3(x \mapsto x^{3^1 - 3}) \neq 0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_three_ne_zero :
    diffSpectrumFreq (powerSubThree 3 1) 3 ≠ 0 := by
  rw [diffSpectrumFreq_powerSubThree_three_one_three]; decide

/-- Sharpness witness at $(p, n) = (3, 1)$ for the piecewise $\omega_3$ formula:
$\omega_3 = 1$, whereas neither `condThreeOne 3 1` nor `condThreeTwo 3 1` holds so the piecewise
expression evaluates to $0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_three_ne_ite :
    diffSpectrumFreq (powerSubThree 3 1) 3 ≠
      if condThreeOne 3 1 ∧ condThreeTwo 3 1 then 4
      else if condThreeOne 3 1 ∨ condThreeTwo 3 1 then 2
      else 0 := by
  have hc1 : ¬ condThreeOne 3 1 := by
    rw [condThreeOne_iff, quadChar_two_galoisField_three_one]; decide
  have hc2 : ¬ condThreeTwo 3 1 := by
    rw [condThreeTwo_iff, quadChar_neg_three_galoisField_three_one]; decide
  rw [diffSpectrumFreq_powerSubThree_three_one_three, ite_eq_right (fun h ↦ hc1 h.1),
    ite_eq_right (fun h ↦ h.elim hc1 hc2)]
  decide

/-- Sharpness witness at $(p, n) = (3, 1)$ for the rational $\omega_3$ formula:
$\omega_3 = 1$, whereas $\eta_{\mathbb{F}_3}(3) = 0$ forces the rational character formula to
evaluate to $0$. -/
theorem diffSpectrumFreq_powerSubThree_three_one_three_rat_ne :
    (diffSpectrumFreq (powerSubThree 3 1) 3 : ℚ) ≠
      ((quadChar (GaloisField 3 1) 7 : ℚ) ^ 2 * (quadChar (GaloisField 3 1) 3 : ℚ) ^ 2 / 2) *
        ((1 + (quadChar (GaloisField 3 1) 2 : ℚ)) *
            (1 - (quadChar (GaloisField 3 1) (-7) : ℚ)) +
          (1 + (quadChar (GaloisField 3 1) (-2) : ℚ)) *
            (1 + (quadChar (GaloisField 3 1) (-3) : ℚ))) := by
  rw [diffSpectrumFreq_powerSubThree_three_one_three, quadChar_three_galoisField_three_one]
  norm_num

end FrequencyThree

/-! ### 5. Unconditional $3 \times 3$ Linear System for $(\omega_0, \omega_1, \omega_4)$ -/

section LinearSystem

private lemma moment_system_expanded_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p) (hn : 0 < n) :
    let ω : ℕ → ℚ := fun i ↦ (diffSpectrumFreq (powerSubThree p n) i : ℚ)
    let q : ℚ := (p : ℚ) ^ n
    (q - 1 ≠ 0) ∧ ((p : ℚ) ^ (2 * n) = q ^ 2) ∧ (ω 0 + ω 1 + ω 2 + ω 3 + ω 4 + ω 5 = q) ∧
      (ω 1 + 2 * ω 2 + 3 * ω 3 + 4 * ω 4 + 5 * ω 5 = q) ∧
      ((q - 1) * (ω 1 + 4 * ω 2 + 9 * ω 3 + 16 * ω 4 + 25 * ω 5) =
        (alternatingDiffCount (powerSubThree p n) : ℚ) - q ^ 2) := by
  intro ω q
  have hq3 : (3 : ℚ) ≤ q := by dsimp only [q]; exact_mod_cast hp.trans (Nat.le_self_pow hn.ne' p)
  have hq1 : q - 1 ≠ 0 := by linarith
  have hq2n : (p : ℚ) ^ (2 * n) = q ^ 2 := by dsimp only [q]; rw [mul_comm 2 n, pow_mul]
  have hs0 := congrArg (Nat.cast : ℕ → ℚ) (sum_range_six_diffSpectrumFreq_powerSubThree hp hn)
  have hs1 := congrArg (Nat.cast : ℕ → ℚ) (sum_range_six_mul_diffSpectrumFreq_powerSubThree hp hn)
  have hs2 := sum_range_six_sq_mul_diffSpectrumFreq_powerSubThree_rat hp hn
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at hs0 hs1 hs2
  rw [hq2n] at hs2
  have hmul := (eq_div_iff hq1).mp hs2
  dsimp only [ω, q] at hmul ⊢
  exact ⟨hq1, hq2n, by linarith, by linarith, by linarith⟩

/-- Unconditional rational formula expressing $\omega_0$ in terms of $M$, $p^n$, $\omega_2$,
$\omega_3$, and $\omega_5$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem diffSpectrumFreq_powerSubThree_zero_eq_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    (diffSpectrumFreq (powerSubThree p n) 0 : ℚ) =
      ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * (p : ℚ) ^ (2 * n) + (p : ℚ) ^ n) /
          (4 * ((p : ℚ) ^ n - 1)) +
        (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) / 2 +
        (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) / 2 -
        (diffSpectrumFreq (powerSubThree p n) 5 : ℚ) := by
  obtain ⟨hq1, hq2n, h0, h1, h2⟩ := moment_system_expanded_rat hp hn
  rw [hq2n]
  have hden : (4 : ℚ) * ((p : ℚ) ^ n - 1) ≠ 0 := mul_ne_zero (by norm_num) hq1
  have hdiv := mul_div_cancel₀
    ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * ((p : ℚ) ^ n) ^ 2 + (p : ℚ) ^ n) hden
  apply mul_left_cancel₀ hden
  linear_combination -hdiv + 4 * ((p : ℚ) ^ n - 1) * h0 - 5 * ((p : ℚ) ^ n - 1) * h1 + h2

/-- Unconditional rational formula expressing $\omega_1$ in terms of $M$, $p^n$, $\omega_2$,
$\omega_3$, and $\omega_5$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem diffSpectrumFreq_powerSubThree_one_eq_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    (diffSpectrumFreq (powerSubThree p n) 1 : ℚ) =
      (-(alternatingDiffCount (powerSubThree p n) : ℚ) + 5 * (p : ℚ) ^ (2 * n) -
            4 * (p : ℚ) ^ n) /
          (3 * ((p : ℚ) ^ n - 1)) -
        4 / 3 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
        (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) +
        5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ) := by
  obtain ⟨hq1, hq2n, _, h1, h2⟩ := moment_system_expanded_rat hp hn
  rw [hq2n]
  have hden : (3 : ℚ) * ((p : ℚ) ^ n - 1) ≠ 0 := mul_ne_zero (by norm_num) hq1
  have hdiv := mul_div_cancel₀
    (-(alternatingDiffCount (powerSubThree p n) : ℚ) + 5 * ((p : ℚ) ^ n) ^ 2 - 4 * (p : ℚ) ^ n)
    hden
  apply mul_left_cancel₀ hden
  linear_combination -hdiv + 4 * ((p : ℚ) ^ n - 1) * h1 - h2

/-- Unconditional rational formula expressing $\omega_4$ in terms of $M$, $p^n$, $\omega_2$,
$\omega_3$, and $\omega_5$ for `powerSubThree p n` over $\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$). -/
theorem diffSpectrumFreq_powerSubThree_four_eq_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
    (diffSpectrumFreq (powerSubThree p n) 4 : ℚ) =
      ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * (p : ℚ) ^ (2 * n) + (p : ℚ) ^ n) /
          (12 * ((p : ℚ) ^ n - 1)) -
        1 / 6 * (diffSpectrumFreq (powerSubThree p n) 2 : ℚ) -
        1 / 2 * (diffSpectrumFreq (powerSubThree p n) 3 : ℚ) -
        5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ) := by
  obtain ⟨hq1, hq2n, _, h1, h2⟩ := moment_system_expanded_rat hp hn
  rw [hq2n]
  have hden : (12 : ℚ) * ((p : ℚ) ^ n - 1) ≠ 0 := mul_ne_zero (by norm_num) hq1
  have hdiv := mul_div_cancel₀
    ((alternatingDiffCount (powerSubThree p n) : ℚ) - 2 * ((p : ℚ) ^ n) ^ 2 + (p : ℚ) ^ n) hden
  apply mul_left_cancel₀ hden
  linear_combination -hdiv + h2 - ((p : ℚ) ^ n - 1) * h1

/-- Bundled unconditional $3 \times 3$ rational linear system expressing $(\omega_0, \omega_1,
\omega_4)$ in terms of $(M, p^n, \omega_2, \omega_3, \omega_5)$ for `powerSubThree p n` over
$\mathbb{F}_{p^n}$ ($p \ge 3$, $n > 0$, including $(p, n) = (3, 1)$). -/
theorem diffSpectrumFreq_powerSubThree_zero_one_four_eq_rat {p n : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (hn : 0 < n) :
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
          5 / 3 * (diffSpectrumFreq (powerSubThree p n) 5 : ℚ)) :=
  ⟨diffSpectrumFreq_powerSubThree_zero_eq_rat hp hn,
    diffSpectrumFreq_powerSubThree_one_eq_rat hp hn,
    diffSpectrumFreq_powerSubThree_four_eq_rat hp hn⟩

end LinearSystem

end Papers.arxiv_2108_03088
