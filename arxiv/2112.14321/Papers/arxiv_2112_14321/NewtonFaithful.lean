module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos F. Borges,
   "A Correctly Rounded Newton Step for the Reciprocal Square Root",
   arXiv:2112.14321v1, https://arxiv.org/abs/2112.14321. Original paper copyright (c) 2021
   Carlos F. Borges, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FloatingPoint.Faithful
public import PaperLib.NumericalAnalysis.FloatingPoint.Binary64
public import Papers.arxiv_2112_14321.NewtonStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Faithful Rounding and Overcorrection Analysis for `rsqrtNewton` (`arXiv:2112.14321v1`)

Formalization of the faithful rounding guarantee (Subsection 2.1, `line 176`) and the sign,
overcorrection, and failure-of-correct-rounding analysis (Subsection 2.2, `lines 202–209`) of
Carlos F. Borges, *A Correctly Rounded Newton Step for the Reciprocal Square Root*
(`arXiv:2112.14321v1`):

- **Faithful rounding of Algorithm 2** (`isFaithfulRound_rsqrtNewton`,
  `binary64_rsqrtNewton_isFaithfulRound`): for every precision $p \ge 1$ and every positive
  $x \in \mathbb{F}_p$, `rsqrtNewton p x` is a faithful rounding of $\sqrt{1/x}$, proved via
  $4^k$ binade reduction, pre-rounding half-ULP proximity for $p \ge 4$, and exact rational
  case-analysis for $p \in \{1, 2, 3\}$.
- **Same-sign and strict inequality `(2.9)` (`\ref{overcorrect}`)**
  (`newtonCorrection_mul_invSqrtRelErr_pos`,
  `newtonCorrection_lt_invSqrtRelErr`, `rsqrtNewtonApprox_lt_sqrt_inv`): whenever $0 < x$, $y > 0$,
  and $\nu \neq 0$, $\bar{\nu} = (1 - x y^2)/2$ has the same strict sign as $\nu$ and satisfies
  $\bar{\nu} < \nu$, hence $y + y\bar{\nu} < \sqrt{1/x}$.
- **Failure of correct rounding for `rsqrtNewton` (`lines 202–209`)**
  (`rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq`,
  `rsqrtNewton_not_correctly_rounded`, `binary64_rsqrtNewton_not_correctly_rounded`): for every
  $p \ge 3$ and $k \in \mathbb{Z}$, at $x = (1 - 2\mathbf{u}_p) 4^k$, Algorithm 2 outputs
  $2^{-k}$ whereas the correctly rounded reciprocal square root is $(1 + 2\mathbf{u}_p) 2^{-k}$,
  including the double-precision witness `Binary64.ofBits 0x3feffffffffffffe`.

## Main declarations

- `Papers.arxiv_2112_14321.isFaithfulRound_rsqrtNewton`,
  `Papers.arxiv_2112_14321.binary64_rsqrtNewton_isFaithfulRound`.
- `Papers.arxiv_2112_14321.newtonCorrection_mul_invSqrtRelErr_pos`,
  `Papers.arxiv_2112_14321.newtonCorrection_lt_invSqrtRelErr`,
  `Papers.arxiv_2112_14321.rsqrtNewtonApprox_lt_sqrt_inv`.
- `Papers.arxiv_2112_14321.rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq`,
  `Papers.arxiv_2112_14321.rsqrtNewton_not_correctly_rounded`,
  `Papers.arxiv_2112_14321.binary64_rsqrtNewton_not_correctly_rounded`.

## Source correspondence

- `main.tex` (`arXiv:2112.14321v1`):
  - Subsection 2.1 (`line 176`): `isFaithfulRound_rsqrtNewton`,
    `binary64_rsqrtNewton_isFaithfulRound`.
  - Subsection 2.2 (`lines 202–209`,  Eq. `(2.9)`):
    `newtonCorrection_mul_invSqrtRelErr_pos`, `newtonCorrection_lt_invSqrtRelErr`,
    `rsqrtNewtonApprox_lt_sqrt_inv`,
    `rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq`,
    `rsqrtNewton_not_correctly_rounded`, `binary64_rsqrtNewton_not_correctly_rounded`.

## Formalization notes

- Section 2 (`line 151`): Eq. `(2.8)` (`\ref{goodbound}`) alone does not imply faithfulness;
  `isFaithfulRound_rsqrtNewton` establishes faithfulness directly via pre-rounding half-ULP
  proximity (`Errata.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2112_14321

open FloatingPoint

/-! ### Faithfulness of Algorithm 2 (`rsqrtNewton`) for all precisions `p ≥ 1` -/

section RsqrtNewtonFaithful

private lemma isFaithfulRound_mul_zpow_two {p : ℕ} (hp : 1 ≤ p) {z y : ℝ} (k : ℤ)
    (h : IsFaithfulRound p z y) :
    IsFaithfulRound p (z * (2 : ℝ) ^ k) (y * (2 : ℝ) ^ k) := by
  have hkpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hkneg : (2 : ℝ) ^ k * (2 : ℝ) ^ (-k) = 1 := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  rw [isFaithfulRound_iff] at h ⊢
  refine ⟨h.1.mul_zpow_two hp k, ?_⟩
  rintro ⟨u, hu, hbet⟩
  refine h.2 ⟨u * (2 : ℝ) ^ (-k), hu.mul_zpow_two hp (-k), ?_⟩
  rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine Or.inl ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (2 : ℝ) ^ (-k))
      rwa [mul_assoc, hkneg, mul_one] at this
    · have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < (2 : ℝ) ^ (-k))
      rwa [mul_assoc, hkneg, mul_one] at this
  · refine Or.inr ⟨?_, ?_⟩
    · have := mul_lt_mul_of_pos_right h1 (by positivity : 0 < (2 : ℝ) ^ (-k))
      rwa [mul_assoc, hkneg, mul_one] at this
    · have := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2 : ℝ) ^ (-k))
      rwa [mul_assoc, hkneg, mul_one] at this

private lemma rsqrtNewton_eq_self_of_four_zpow {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    rsqrtNewton p ((4 : ℝ) ^ k) = Real.sqrt (1 / (4 : ℝ) ^ k) := by
  have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul, mul_comm,
      zpow_mul, zpow_natCast]
  have hsqrt : Real.sqrt (1 / (4 : ℝ) ^ k) = (2 : ℝ) ^ (-k) := by
    rw [h4eq, one_div, ← inv_pow, Real.sqrt_sq (by positivity), zpow_neg]
  have h1 : rsqrtNewton p 1 = 1 := by
    have hnubar := rsqrtNewton_nubar_eq hp (isBinaryFloat_one hp) one_pos
    dsimp only at hnubar
    have hr : rnDiv p 1 1 = 1 := by rw [rnDiv_def, div_one]; exact rnBinade_one hp
    have hy : rnSqrt p 1 = 1 := by rw [rnSqrt_def, Real.sqrt_one]; exact rnBinade_one hp
    rw [rsqrtNewton_def]; dsimp only
    rw [hnubar, rsqrtNaive_def, hr, hy, newtonCorrection_def]
    norm_num [fma_def, rnBinade_zero, rnBinade_one hp]
  have heq := rsqrtNewton_mul_four_zpow p one_pos k
  rw [one_mul, h1, one_mul] at heq
  rw [heq, hsqrt]

private lemma abs_rnBinade_sub_le_sq_of_abs_lt {p : ℕ} {t : ℝ}
    (ht : |t| < (2 : ℝ) ^ (1 - (p : ℤ))) :
    |rnBinade p t - t| ≤ (unitRoundoff p) ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0; simp only [rnBinade_zero, sub_self, abs_zero]; positivity
  · have hle := zpow_binadeExponent_le_abs ht0
    have hexp_lt : binadeExponent t < 1 - (p : ℤ) :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp (lt_of_le_of_lt hle ht)
    have hexp_le : binadeExponent t ≤ -(p : ℤ) := by omega
    have h1 : |rnBinade p t - t| ≤ binadeUlp p t / 2 := abs_rnBinade_sub_le_half_ulp p t
    have h2 : binadeUlp p t / 2 = (2 : ℝ) ^ (binadeExponent t - (p : ℤ)) := by
      rw [binadeUlp_of_ne_zero p ht0,
        show binadeExponent t + 1 - (p : ℤ) = (binadeExponent t - (p : ℤ)) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
    have h3 : (2 : ℝ) ^ (binadeExponent t - (p : ℤ)) ≤ (2 : ℝ) ^ (-2 * (p : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have h4 : (2 : ℝ) ^ (-2 * (p : ℤ)) = (unitRoundoff p) ^ 2 := by
      rw [unitRoundoff_def, ← zpow_natCast, ← zpow_mul]; congr 1; ring
    linarith only [h1, h2, h3, h4]

private lemma rsqrtNewton_unit_setup {p : ℕ} (hp : 4 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    let u := unitRoundoff p
    let z := Real.sqrt (1 / x)
    let y := rsqrtNaive p x
    let ν := invSqrtRelErr x y
    let nuBar := newtonCorrection x y
    let nubar := rnBinade p nuBar
    let w := y * nubar + y
    0 < u ∧ u ≤ 1 / 16 ∧ rsqrtNewton p x = rnBinade p w ∧
      w - z = y * (nubar - nuBar - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) ∧
      |ν| ≤ 25 / 16 * u ∧ 29 / 32 < 1 + ν ∧
      (3 + 2 * ν) / (2 * (1 + ν) ^ 2) ≤ 2 ∧ 0 ≤ (3 + 2 * ν) / (2 * (1 + ν) ^ 2) ∧
      |nuBar| ≤ 125 / 64 * u := by
  intro u z y ν nuBar nubar w
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 16 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-4 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 16 := by norm_num
  have hy0 : 0 < y := rsqrtNaive_pos (by omega) hx0
  have hrel : z = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy0.ne'
  have hν_b := invSqrtRelErr_rsqrtNaive_bounds (by omega : 1 ≤ p) hx0
  have hν_hi : ν < 25 / 16 * u := by
    have : u ^ 2 ≤ 1 / 16 * u := by nlinarith only [hu_pos, hu_le]
    linarith only [hν_b.2, this]
  have hν_abs : |ν| ≤ 25 / 16 * u := by rw [abs_le]; constructor <;> linarith only [hν_b.1, hν_hi]
  have h1ν_lo : 29 / 32 < 1 + ν := by linarith only [hν_b.1, hu_le]
  have h1ν_ne : 1 + ν ≠ 0 := by linarith only [h1ν_lo]
  have hnubar_eq := rsqrtNewton_nubar_eq (by omega : 1 ≤ p) hx hx0
  have hrn_w : rsqrtNewton p x = rnBinade p w := by
    rw [rsqrtNewton_def]; dsimp only; dsimp only at hnubar_eq
    rw [hnubar_eq, fma_def, ← rsqrtNaive_def]
  have hnu_ex := nu_eq_newtonCorrection_add hx0 h1ν_ne hrel
  have hdiff_w : w - z = y * (nubar - nuBar - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))) := by
    dsimp only [w]; rw [hrel]; linear_combination y * (-hnu_ex)
  have hfrac2 : (2 + ν) / (2 * (1 + ν) ^ 2) ≤ 5 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have hlin : 0 ≤ 10 * ν ^ 2 + 16 * ν + 2 := by nlinarith only [sq_nonneg ν, h1ν_lo]
    linarith only [hlin]
  have hfrac3 : (3 + 2 * ν) / (2 * (1 + ν) ^ 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hlin : 0 ≤ 4 * ν ^ 2 + 6 * ν + 1 := by nlinarith only [sq_nonneg ν, h1ν_lo]
    linarith only [hlin]
  have hrem_nn : 0 ≤ (3 + 2 * ν) / (2 * (1 + ν) ^ 2) :=
    div_nonneg (by linarith only [h1ν_lo]) (by positivity)
  have hnuBar_le : |nuBar| ≤ 125 / 64 * u := by
    have hnc_eq : nuBar = ν * ((2 + ν) / (2 * (1 + ν) ^ 2)) := by
      have hxy2 := mul_sq_eq_inv_one_add_sq hx0 h1ν_ne hrel
      dsimp only [nuBar]; rw [newtonCorrection_def, hxy2]; field_simp [h1ν_ne]; ring
    have h2ν_nn : 0 ≤ 2 + ν := by linarith only [h1ν_lo]
    rw [hnc_eq, abs_mul, abs_div, abs_of_nonneg h2ν_nn,
      abs_of_nonneg (show 0 ≤ 2 * (1 + ν) ^ 2 by positivity)]
    calc |ν| * ((2 + ν) / (2 * (1 + ν) ^ 2)) ≤ |ν| * (5 / 4) :=
          mul_le_mul_of_nonneg_left hfrac2 (abs_nonneg _)
      _ ≤ (25 / 16 * u) * (5 / 4) := by linarith only [hν_abs]
      _ = 125 / 64 * u := by ring
  exact ⟨hu_pos, hu_le, hrn_w, hdiff_w, hν_abs, h1ν_lo, hfrac3, hrem_nn, hnuBar_le⟩

private lemma abs_rnBinade_sub_le_of_one_le_two {p : ℕ} (hp : 1 ≤ p) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : |rnBinade p t - t| ≤ unitRoundoff p := by
  rcases ht2.eq_or_lt with rfl | hlt
  · rw [rnBinade_eq_self_of_isBinaryFloat hp (by simpa using isBinaryFloat_zpow_two hp 1),
      sub_self, abs_zero]
    exact (unitRoundoff_pos p).le
  · have ht0 : 0 < t := by linarith only [ht1]
    have hexp : binadeExponent t = 0 := by
      rw [binadeExponent_eq_iff ht0.ne', abs_of_pos ht0, zpow_zero, zero_add, zpow_one]
      exact ⟨ht1, hlt⟩
    have hhalf := abs_rnBinade_sub_le_half_ulp p t
    rw [binadeUlp_of_ne_zero p ht0.ne', hexp, zero_add,
      show (1 : ℤ) - (p : ℤ) = -(p : ℤ) + 1 by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← unitRoundoff_def] at hhalf
    linarith only [hhalf]

private lemma isFaithfulRound_rsqrtNewton_of_four_le_left {p : ℕ} (hp : 4 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx_lo : 1 / 2 ≤ x) (hx_lt1 : x < 1) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  have hx0 : 0 < x := by linarith only [hx_lo]
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  have hz0 : 0 < z := Real.sqrt_pos.mpr (one_div_pos.mpr hx0)
  set r := rnDiv p 1 x
  set y := rsqrtNaive p x
  have hy0 : 0 < y := rsqrtNaive_pos (by omega) hx0
  set ν := invSqrtRelErr x y
  have hrel : z = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy0.ne'
  set nuBar := newtonCorrection x y
  set nubar := rnBinade p nuBar
  set w := y * nubar + y
  obtain ⟨hu_pos, hu_le, hrn_w, hdiff_w, _, _, hfrac3, hrem_nn, hnuBar_le⟩ :=
    rsqrtNewton_unit_setup hp hx hx0
  obtain ⟨m, _, hm_hi, hm_pos, hx_repr⟩ := isBinaryFloat_pos_repr (by omega : 1 ≤ p) hx hx0
  have hexp1 : binadeExponent x = -1 := by
    rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_neg_one, ← one_div, neg_add_cancel,
      zpow_zero]
    exact ⟨hx_lo, hx_lt1⟩
  rw [hexp1, neg_add_cancel, zero_sub] at hx_repr
  have hm_le : m ≤ (2 ^ p : ℤ) - 1 := by
    have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    have : (m.natAbs : ℤ) < (2 ^ p : ℤ) := by exact_mod_cast hm_hi
    omega
  have hx_le_u : x ≤ 1 - u := by
    have hpow : (2 : ℝ) ^ p * u = 1 := by
      rw [show u = unitRoundoff p by rfl, unitRoundoff_def, ← zpow_natCast,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hm_le : (m : ℝ) ≤ (2 : ℝ) ^ p - 1)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(p : ℤ)))
    rw [← hx_repr, sub_mul, ← unitRoundoff_def] at hmul
    linarith only [hmul, hpow]
  have hz_lo : 1 + u / 2 < z := by
    have hsq : (1 + u / 2) ^ 2 < z ^ 2 := by
      rw [show z = Real.sqrt (1 / x) by rfl, Real.sq_sqrt (one_div_nonneg.mpr hx0.le),
        lt_div_iff₀ hx0]
      have h1 : (1 + u / 2) ^ 2 * x ≤ (1 + u / 2) ^ 2 * (1 - u) :=
        mul_le_mul_of_nonneg_left hx_le_u (sq_nonneg _)
      have h2 : (1 + u / 2) ^ 2 * (1 - u) = 1 - 3 / 4 * u ^ 2 - 1 / 4 * u ^ 3 := by ring
      have h3 : 0 < 3 / 4 * u ^ 2 + 1 / 4 * u ^ 3 := by positivity
      linarith only [h1, h2, h3]
    exact lt_of_pow_lt_pow_left₀ 2 hz0.le hsq
  have hz_le : z ≤ 3 / 2 := by
    rw [show z = Real.sqrt (1 / x) by rfl, Real.sqrt_le_iff]
    exact ⟨by norm_num, by rw [one_div_le hx0 (by norm_num)]; linarith only [hx_lo]⟩
  have hr_err : |r - 1 / x| ≤ u := by
    have h1x : 1 ≤ 1 / x := one_le_one_div hx0 hx_lt1.le
    have hle2 : 1 / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith only [hx_lo]
    dsimp only [r]; rw [rnDiv_def]; exact abs_rnBinade_sub_le_of_one_le_two (by omega) h1x hle2
  have hr_ge1 : 1 ≤ r := by
    have h1 : rnBinade p 1 ≤ rnBinade p (1 / x) :=
      rnBinade_mono (by omega) (by rw [le_div_iff₀ hx0]; linarith only [hx_lt1])
    rw [rnBinade_one (by omega)] at h1; dsimp only [r]; rw [rnDiv_def]; exact h1
  have hr_le2 : r ≤ 2 := by
    have h1 : rnBinade p (1 / x) ≤ rnBinade p 2 :=
      rnBinade_mono (by omega) (by rw [div_le_iff₀ hx0]; linarith only [hx_lo])
    have h2 : rnBinade p 2 = 2 := rnBinade_eq_self_of_isBinaryFloat (by omega)
      (by simpa using isBinaryFloat_zpow_two (by omega) 1)
    dsimp only [r]; rw [rnDiv_def]; linarith only [h1, h2]
  have hsr_ge1 : 1 ≤ Real.sqrt r := Real.one_le_sqrt.mpr hr_ge1
  have hsr_lt : Real.sqrt r < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; linarith only [hr_le2]
  have hy_ge1 : 1 ≤ y := by
    have h1 : rnBinade p 1 ≤ rnBinade p (Real.sqrt r) := rnBinade_mono (by omega) hsr_ge1
    rw [rnBinade_one (by omega)] at h1; dsimp only [y]; rw [rsqrtNaive_def, rnSqrt_def]; exact h1
  have hy_le : y ≤ 3 / 2 := by
    have h1 : rnBinade p (Real.sqrt r) ≤ rnBinade p (3 / 2) := rnBinade_mono (by omega) hsr_lt.le
    have h32 : rnBinade p (3 / 2) = 3 / 2 :=
      rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_three_halves (by omega))
    dsimp only [y]; rw [rsqrtNaive_def, rnSqrt_def]; linarith only [h1, h32]
  have hy_sr_err : |y - Real.sqrt r| ≤ u := by
    dsimp only [y]; rw [rsqrtNaive_def, rnSqrt_def]
    exact abs_rnBinade_sub_le_of_one_le_two (by omega) hsr_ge1 (by linarith only [hsr_lt])
  have hsr_z_err : |Real.sqrt r - z| ≤ u / 2 := by
    have hsum : 2 ≤ Real.sqrt r + z := by linarith only [hsr_ge1, hz_lo, hu_pos]
    have hfac : Real.sqrt r - z = (r - 1 / x) / (Real.sqrt r + z) := by
      have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by linarith only [hr_ge1])
      have h2 : z ^ 2 = 1 / x := Real.sq_sqrt (one_div_nonneg.mpr hx0.le)
      exact eq_div_of_mul_eq (by linarith only [hsum]) (by linear_combination h1 - h2)
    rw [hfac, abs_div, abs_of_pos (show 0 < Real.sqrt r + z by linarith only [hsum])]
    exact div_le_div₀ hu_pos.le hr_err (by norm_num) hsum
  have hyz_err : |y - z| ≤ 3 / 2 * u := by
    calc |y - z| = |(y - Real.sqrt r) + (Real.sqrt r - z)| := by ring_nf
      _ ≤ |y - Real.sqrt r| + |Real.sqrt r - z| := abs_add_le _ _
      _ ≤ u + u / 2 := add_le_add hy_sr_err hsr_z_err
      _ = 3 / 2 * u := by ring
  have hnuBar_lt : |nuBar| < (2 : ℝ) ^ (1 - (p : ℤ)) := by
    have hpow : (2 : ℝ) ^ (1 - (p : ℤ)) = 2 * u := by
      rw [show (1 : ℤ) - (p : ℤ) = -(p : ℤ) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← unitRoundoff_def]; ring
    linarith only [hnuBar_le, hpow, hu_pos]
  have hnubar_sq : |nubar - nuBar| ≤ u ^ 2 := abs_rnBinade_sub_le_sq_of_abs_lt hnuBar_lt
  have hynusq : y * ν ^ 2 ≤ 9 / 4 * u ^ 2 := by
    have heq : y * ν ^ 2 = (z - y) ^ 2 / y := by
      calc y * ν ^ 2 = (y * ν) ^ 2 / y := by field_simp [hy0.ne']
        _ = (z - y) ^ 2 / y := by rw [show y * ν = z - y by linarith only [hrel]]
    have hzy_abs : |z - y| ≤ 3 / 2 * u := by rw [abs_sub_comm]; exact hyz_err
    have hzy_sq : (z - y) ^ 2 ≤ (3 / 2 * u) ^ 2 :=
      sq_le_sq' (abs_le.mp hzy_abs).1 (abs_le.mp hzy_abs).2
    rw [heq]
    calc (z - y) ^ 2 / y ≤ (3 / 2 * u) ^ 2 / 1 :=
          div_le_div₀ (by positivity) hzy_sq (by norm_num) hy_ge1
      _ = 9 / 4 * u ^ 2 := by ring
  have hw_dist : |w - z| < u / 2 := by
    have hw_eq : w - z =
        y * (nubar - nuBar) - (y * ν ^ 2) * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
      rw [hdiff_w]; ring
    have hu_sq : u ^ 2 ≤ 1 / 16 * u := by nlinarith only [hu_pos, hu_le]
    calc |w - z|
        ≤ |y * (nubar - nuBar)| + |(y * ν ^ 2) * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| := by
          rw [hw_eq]; exact abs_sub _ _
      _ = y * |nubar - nuBar| + (y * ν ^ 2) * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
          rw [abs_mul, abs_of_pos hy0, abs_mul,
            abs_of_nonneg (mul_nonneg hy0.le (sq_nonneg ν)), abs_of_nonneg hrem_nn]
      _ ≤ (3 / 2) * u ^ 2 + (9 / 4 * u ^ 2) * 2 :=
          add_le_add (mul_le_mul hy_le hnubar_sq (abs_nonneg _) (by norm_num))
            (mul_le_mul hynusq hfrac3 hrem_nn (by positivity))
      _ = 6 * u ^ 2 := by ring
      _ ≤ 6 * (1 / 16 * u) := by linarith only [hu_sq]
      _ < u / 2 := by linarith only [hu_pos]
  have hw_abs := abs_lt.mp hw_dist
  rw [hrn_w]
  exact isFaithfulRound_rnBinade_of_dist_lt_half_ulp (by omega) 0
    (by rw [zpow_zero]; linarith only [hz_lo, hu_pos])
    (by rw [zero_add, zpow_one]; linarith only [hz_le])
    (by rw [zpow_zero]; linarith only [hz_lo, hw_abs.1])
    (by rw [zero_add, zpow_one]; linarith only [hz_le, hw_abs.2, hu_le])
    (by rw [zero_sub, ← unitRoundoff_def]; linarith only [hw_dist, hu_pos])

private lemma isFaithfulRound_rsqrtNewton_of_four_le_right {p : ℕ} (hp : 4 ≤ p) {x : ℝ}
    (hx : IsBinaryFloat p x) (hx_gt1 : 1 < x) (hx_hi : x < 2) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  have hx0 : 0 < x := by linarith only [hx_gt1]
  set u := unitRoundoff p
  set z := Real.sqrt (1 / x)
  set y := rsqrtNaive p x
  have hy0 : 0 < y := rsqrtNaive_pos (by omega) hx0
  set ν := invSqrtRelErr x y
  have hrel : z = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy0.ne'
  set nuBar := newtonCorrection x y
  set nubar := rnBinade p nuBar
  set w := y * nubar + y
  obtain ⟨hu_pos, hu_le, hrn_w, hdiff_w, hν_abs, h1ν_lo, hfrac3, hrem_nn, hnuBar_le⟩ :=
    rsqrtNewton_unit_setup hp hx hx0
  obtain ⟨m, hm_lo, _, hm_pos, hx_repr⟩ := isBinaryFloat_pos_repr (by omega : 1 ≤ p) hx hx0
  have hexp0 : binadeExponent x = 0 := by
    rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_zero, zero_add, zpow_one]
    exact ⟨hx_gt1.le, hx_hi⟩
  rw [hexp0, zero_add] at hx_repr
  have hm_ge : (2 ^ (p - 1) : ℤ) + 1 ≤ m := by
    have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
    have h1 : ((2 ^ (p - 1) : ℕ) : ℤ) ≤ (m.natAbs : ℤ) := Int.ofNat_le.mpr hm_lo
    rw [Nat.cast_pow, Nat.cast_ofNat, hma] at h1
    rcases h1.eq_or_lt with heq | hlt
    · exfalso
      have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      have hx1 : x = 1 := by
        rw [hx_repr, ← heq]; push_cast
        rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
      linarith only [hx_gt1, hx1]
    · omega
  have hx_ge_u : 1 + 2 * u ≤ x := by
    have hpow : ((2 ^ (p - 1) : ℤ) : ℝ) * (2 : ℝ) ^ (1 - (p : ℤ)) = 1 := by
      push_cast; have hp1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← zpow_natCast, hp1, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have hpow_u : (2 : ℝ) ^ (1 - (p : ℤ)) = 2 * u := by
      rw [show (1 - (p : ℤ)) = -(p : ℤ) + 1 by ring,
        zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, ← unitRoundoff_def]; ring
    have hmul := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hm_ge : ((2 ^ (p - 1) : ℤ) : ℝ) + 1 ≤ (m : ℝ))
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (1 - (p : ℤ)))
    rw [← hx_repr, add_mul, one_mul, hpow, hpow_u] at hmul; exact hmul
  have hz_lo : 2 / 3 < z := by
    rw [show z = Real.sqrt (1 / x) by rfl, Real.lt_sqrt (by norm_num),
      show (2 / 3 : ℝ) ^ 2 = 4 / 9 by norm_num, lt_div_iff₀ hx0]
    linarith only [hx_hi]
  have hz_hi : z < 1 - u / 2 := by
    have h1u_nn : 0 ≤ 1 - u / 2 := by linarith only [hu_le]
    have hsq : z ^ 2 < (1 - u / 2) ^ 2 := by
      rw [show z = Real.sqrt (1 / x) by rfl, Real.sq_sqrt (one_div_nonneg.mpr hx0.le),
        div_lt_iff₀ hx0]
      have h1 : (1 - u / 2) ^ 2 * (1 + 2 * u) ≤ (1 - u / 2) ^ 2 * x :=
        mul_le_mul_of_nonneg_left hx_ge_u (sq_nonneg _)
      have h2 : (1 - u / 2) ^ 2 * (1 + 2 * u) = 1 + u - 7 / 4 * u ^ 2 + 1 / 2 * u ^ 3 := by ring
      have hu_sq : 7 / 4 * u ^ 2 ≤ 7 / 64 * u := by nlinarith only [hu_pos, hu_le]
      have h3 : 0 < u - 7 / 4 * u ^ 2 + 1 / 2 * u ^ 3 := by
        nlinarith only [hu_pos, hu_sq, mul_pos (sq_pos_of_pos hu_pos) hu_pos]
      linarith only [h1, h2, h3]
    exact lt_of_pow_lt_pow_left₀ 2 h1u_nn hsq
  have hround_err : |nubar - nuBar| ≤ u * |nuBar| := (isFloatRound_rnBinade p nuBar).abs_sub_le
  have hsq_ν : ν ^ 2 ≤ (25 / 16 * u) ^ 2 := by nlinarith only [hν_abs, sq_abs ν, abs_nonneg ν]
  have hterm1 : |nubar - nuBar| ≤ u * (125 / 64 * u) :=
    le_trans hround_err (mul_le_mul_of_nonneg_left hnuBar_le hu_pos.le)
  have hterm2 : ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) ≤ (25 / 16 * u) ^ 2 * 2 :=
    mul_le_mul hsq_ν hfrac3 hrem_nn (by positivity)
  have herr_in : |nubar - nuBar - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| ≤
      875 / 128 * u ^ 2 := by
    have htri : |nubar - nuBar - ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| ≤
        |nubar - nuBar| + ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2)) := by
      calc _ ≤ |nubar - nuBar| + |ν ^ 2 * ((3 + 2 * ν) / (2 * (1 + ν) ^ 2))| := abs_sub _ _
        _ = _ := by rw [abs_of_nonneg (mul_nonneg (sq_nonneg ν) hrem_nn)]
    linarith only [htri, hterm1, hterm2]
  have hw_bound : |w - z| ≤ (32 / 29) * z * (875 / 128 * u ^ 2) := by
    have hy_lt : y < (32 / 29) * z := by nlinarith only [hrel, mul_lt_mul_of_pos_left h1ν_lo hy0]
    rw [hdiff_w, abs_mul, abs_of_pos hy0]
    exact mul_le_mul hy_lt.le herr_in (abs_nonneg _) (by positivity)
  have hw_dist : |w - z| < u / 2 := by
    have hz1 : z < 1 := by linarith only [hz_hi, hu_pos]
    have hu_sq : u ^ 2 ≤ 1 / 16 * u := by nlinarith only [hu_pos, hu_le]
    calc |w - z| ≤ (32 / 29) * z * (875 / 128 * u ^ 2) := hw_bound
      _ ≤ (32 / 29) * 1 * (875 / 128 * (1 / 16 * u)) :=
          mul_le_mul (by linarith only [hz1]) (by linarith only [hu_sq])
            (by positivity) (by positivity)
      _ = 875 / 1856 * u := by ring
      _ < u / 2 := by linarith only [hu_pos]
  have hw_abs := abs_lt.mp hw_dist
  rw [hrn_w]
  refine isFaithfulRound_rnBinade_of_dist_lt_half_ulp (by omega) (-1)
    (by rw [zpow_neg_one, ← one_div]; linarith only [hz_lo])
    (by rw [neg_add_cancel, zpow_zero]; linarith only [hz_hi, hu_pos])
    (by change (2 : ℝ) ^ (-1 : ℤ) < w; rw [zpow_neg_one, ← one_div]
        linarith only [hz_lo, hw_abs.1, hu_le])
    (by change w < (2 : ℝ) ^ (-1 + 1 : ℤ); rw [neg_add_cancel, zpow_zero]
        linarith only [hz_hi, hw_abs.2])
    (by change |w - z| < (2 : ℝ) ^ ((-1 : ℤ) - (p : ℤ))
        rw [show (-1 : ℤ) - (p : ℤ) = -(p : ℤ) + (-1 : ℤ) by ring,
          zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, ← unitRoundoff_def]
        linarith only [hw_dist])

private lemma rnBinade_eq_rat_of_bounds {p : ℕ} {q r : ℝ} (e m : ℤ)
    (h : (2 : ℝ) ^ e ≤ q ∧ q < (2 : ℝ) ^ (e + 1) ∧
      |q / (2 : ℝ) ^ (e + 1 - (p : ℤ)) - (m : ℝ)| < 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = r) :
    rnBinade p q = r := by
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) h.1
  have hexp : binadeExponent q = e := by
    rw [binadeExponent_eq_iff hq_pos.ne', abs_of_pos hq_pos]; exact ⟨h.1, h.2.1⟩
  rw [rnBinade_of_ne_zero p hq_pos.ne', binadeUlp_of_ne_zero p hq_pos.ne', hexp,
    roundEven_eq_of_abs_sub_lt_half h.2.2.1, h.2.2.2]

private lemma rnBinade_tie_eq_of_bounds {p : ℕ} {q r : ℝ} (e m res : ℤ)
    (h : (2 : ℝ) ^ e ≤ q ∧ q < (2 : ℝ) ^ (e + 1) ∧
      q / (2 : ℝ) ^ (e + 1 - (p : ℤ)) = (m : ℝ) + 1 / 2 ∧
      (if m % 2 = 0 then m else m + 1) = res ∧
      (res : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = r) :
    rnBinade p q = r := by
  rcases h with ⟨hq_lo, hq_hi, hm_eq, hres, hr⟩
  have hq_pos : 0 < q := lt_of_lt_of_le (by positivity) hq_lo
  have hexp : binadeExponent q = e := by
    rw [binadeExponent_eq_iff hq_pos.ne', abs_of_pos hq_pos]; exact ⟨hq_lo, hq_hi⟩
  set t : ℝ := q / (2 : ℝ) ^ (e + 1 - (p : ℤ))
  have hfl : ⌊t⌋ = m := by rw [hm_eq, Int.floor_eq_iff]; constructor <;> linarith
  have hfr : Int.fract t = 1 / 2 := by rw [Int.fract, hfl, hm_eq]; ring
  have hrnd : roundEven t = res := by
    rw [roundEven_def, hfr, hfl]; simp only [lt_self_iff_false, ↓reduceIte, hres]
  rw [rnBinade_of_ne_zero p hq_pos.ne', binadeUlp_of_ne_zero p hq_pos.ne', hexp, hrnd, hr]

private lemma rnSqrt_eq_of_bracket (p : ℕ) (r y lo hi : ℝ) (e m : ℤ)
    (h : 0 < hi ∧ lo ^ 2 < r ∧ r < hi ^ 2 ∧ (2 : ℝ) ^ e ≤ lo ∧ hi ≤ (2 : ℝ) ^ (e + 1) ∧
      (m : ℝ) - 1 / 2 < lo / (2 : ℝ) ^ (e + 1 - (p : ℤ)) ∧
      hi / (2 : ℝ) ^ (e + 1 - (p : ℤ)) < (m : ℝ) + 1 / 2 ∧
      (m : ℝ) * (2 : ℝ) ^ (e + 1 - (p : ℤ)) = y) :
    rnSqrt p r = y := by
  rcases h with ⟨hhi0, hlo_sq, hhi_sq, he_lo, he_hi, hd_lo, hd_hi, hy⟩
  have hlo : lo < Real.sqrt r := Real.lt_sqrt_of_sq_lt hlo_sq
  have hhi : Real.sqrt r < hi := (Real.sqrt_lt' hhi0).mpr hhi_sq
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (e + 1 - (p : ℤ)) := by positivity
  have hm_dist : |Real.sqrt r / (2 : ℝ) ^ (e + 1 - (p : ℤ)) - (m : ℝ)| < 1 / 2 := by
    have h1 := div_lt_div_of_pos_right hlo hpow_pos
    have h2 := div_lt_div_of_pos_right hhi hpow_pos
    rw [abs_lt]; constructor <;> linarith
  rw [rnSqrt_def]
  exact rnBinade_eq_rat_of_bounds e m ⟨le_trans he_lo hlo.le, lt_of_lt_of_le hhi he_hi, hm_dist, hy⟩

private lemma rsqrtNewton_small_p_case (p : ℕ) (hp : 1 ≤ p) (e : ℤ) (x r y nubar a b : ℝ)
    (hx_pos : 0 < x) (hx_bin : IsBinaryFloat p x)
    (hr : rnDiv p 1 x = r) (hy : rnSqrt p r = y)
    (hnu : rnBinade p (newtonCorrection x y) = nubar)
    (hcond : 0 < b ∧ a ^ 2 < 1 / x ∧ 1 / x < b ^ 2 ∧
      (2 : ℝ) ^ e ≤ a ∧ b ≤ (2 : ℝ) ^ (e + 1) ∧
      (2 : ℝ) ^ e < y * nubar + y ∧ y * nubar + y < (2 : ℝ) ^ (e + 1) ∧
      -(2 : ℝ) ^ (e - (p : ℤ)) < (y * nubar + y) - b ∧
      (y * nubar + y) - a < (2 : ℝ) ^ (e - (p : ℤ))) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  rcases hcond with ⟨hb_pos, ha_sq, hb_sq, ha_lo, hb_hi, hw_lo, hw_hi, hdist_lo, hdist_hi⟩
  have heq : rsqrtNewton p x = rnBinade p (y * nubar + y) := by
    have hnubar := rsqrtNewton_nubar_eq hp hx_bin hx_pos
    dsimp only at hnubar; rw [rsqrtNewton_def]; dsimp only
    rw [hnubar, rsqrtNaive_def, hr, hy, hnu, fma_def]
  have ha_lt : a < Real.sqrt (1 / x) := Real.lt_sqrt_of_sq_lt ha_sq
  have hb_lt : Real.sqrt (1 / x) < b := (Real.sqrt_lt' hb_pos).mpr hb_sq
  have hlo : (2 : ℝ) ^ e < Real.sqrt (1 / x) := lt_of_le_of_lt ha_lo ha_lt
  have hhi : Real.sqrt (1 / x) < (2 : ℝ) ^ (e + 1) := lt_of_lt_of_le hb_lt hb_hi
  rw [heq]
  exact isFaithfulRound_rnBinade_of_dist_lt_half_ulp hp e hlo hhi hw_lo hw_hi
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

private lemma rsqrtNewton_small_p_std (p : ℕ) (hp : 1 ≤ p) (x r y nubar : ℝ)
    (e_r m_r e_y m_y : ℤ) (lo_y hi_y : ℝ) (e_nu m_nu e_z : ℤ) (a b : ℝ)
    (hx_pos : 0 < x) (hx_bin : IsBinaryFloat p x)
    (h :
      ((2 : ℝ) ^ e_r ≤ 1 / x ∧ 1 / x < (2 : ℝ) ^ (e_r + 1) ∧
        |(1 / x) / (2 : ℝ) ^ (e_r + 1 - (p : ℤ)) - (m_r : ℝ)| < 1 / 2 ∧
        (m_r : ℝ) * (2 : ℝ) ^ (e_r + 1 - (p : ℤ)) = r) ∧
      (0 < hi_y ∧ lo_y ^ 2 < r ∧ r < hi_y ^ 2 ∧ (2 : ℝ) ^ e_y ≤ lo_y ∧ hi_y ≤ (2 : ℝ) ^ (e_y + 1) ∧
        (m_y : ℝ) - 1 / 2 < lo_y / (2 : ℝ) ^ (e_y + 1 - (p : ℤ)) ∧
        hi_y / (2 : ℝ) ^ (e_y + 1 - (p : ℤ)) < (m_y : ℝ) + 1 / 2 ∧
        (m_y : ℝ) * (2 : ℝ) ^ (e_y + 1 - (p : ℤ)) = y) ∧
      ((2 : ℝ) ^ e_nu ≤ (1 - x * y ^ 2) / 2 ∧ (1 - x * y ^ 2) / 2 < (2 : ℝ) ^ (e_nu + 1) ∧
        |((1 - x * y ^ 2) / 2) / (2 : ℝ) ^ (e_nu + 1 - (p : ℤ)) - (m_nu : ℝ)| < 1 / 2 ∧
        (m_nu : ℝ) * (2 : ℝ) ^ (e_nu + 1 - (p : ℤ)) = nubar) ∧
      (0 < b ∧ a ^ 2 < 1 / x ∧ 1 / x < b ^ 2 ∧ (2 : ℝ) ^ e_z ≤ a ∧ b ≤ (2 : ℝ) ^ (e_z + 1) ∧
        (2 : ℝ) ^ e_z < y * nubar + y ∧ y * nubar + y < (2 : ℝ) ^ (e_z + 1) ∧
        -(2 : ℝ) ^ (e_z - (p : ℤ)) < (y * nubar + y) - b ∧
        (y * nubar + y) - a < (2 : ℝ) ^ (e_z - (p : ℤ)))) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) :=
  rsqrtNewton_small_p_case p hp e_z x r y nubar a b hx_pos hx_bin
    (by rw [rnDiv_def]; exact rnBinade_eq_rat_of_bounds e_r m_r h.1)
    (rnSqrt_eq_of_bracket p r y lo_y hi_y e_y m_y h.2.1)
    (by rw [newtonCorrection_def]; exact rnBinade_eq_rat_of_bounds e_nu m_nu h.2.2.1)
    h.2.2.2

private lemma rnNewtonCorr_neg16_eq {p : ℕ} (hp : 1 ≤ p) :
    rnBinade p (newtonCorrection (1 / 2) (3 / 2)) = -1 / 16 := by
  rw [newtonCorrection_def, show (1 - 1 / 2 * (3 / 2) ^ 2) / 2 = -((2 : ℝ) ^ (-4 : ℤ)) by
    norm_num, rnBinade_neg, rnBinade_zpow_two hp]
  norm_num

private lemma isFaithfulRound_rsqrtNewton_small_p_unit {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3)
    {x : ℝ} (hx : IsBinaryFloat p x) (hx_lo : 1 / 2 ≤ x) (hx_hi : x < 2) (hx_ne1 : x ≠ 1) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  have hx0 : 0 < x := by linarith
  have hexp_cases : binadeExponent x = -1 ∨ binadeExponent x = 0 := by
    rcases lt_or_gt_of_ne hx_ne1 with hx1 | hx1
    · left; rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_neg_one, ← one_div,
        neg_add_cancel, zpow_zero]; exact ⟨hx_lo, hx1⟩
    · right; rw [binadeExponent_eq_iff hx0.ne', abs_of_pos hx0, zpow_zero, zero_add,
        zpow_one]; exact ⟨hx1.le, hx_hi⟩
  obtain ⟨m, hm_lo, hm_hi, hm_pos, hx_repr⟩ := isBinaryFloat_pos_repr hp1 hx hx0
  have hma : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg hm_pos.le
  have hm_lo_z : (2 ^ (p - 1) : ℤ) ≤ m := by
    have h1 : ((2 ^ (p - 1) : ℕ) : ℤ) ≤ (m.natAbs : ℤ) := Int.ofNat_le.mpr hm_lo
    rwa [Nat.cast_pow, Nat.cast_ofNat, hma] at h1
  have hm_hi_z : m < (2 ^ p : ℤ) := by
    have h1 : (m.natAbs : ℤ) < ((2 ^ p : ℕ) : ℤ) := Int.ofNat_lt.mpr hm_hi
    rwa [Nat.cast_pow, Nat.cast_ofNat, hma] at h1
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl
  · rcases hexp_cases with he | he
    · have hm1 : m = 1 := by omega
      have hx_val : x = 1 / 2 := by rw [hx_repr, he, hm1]; norm_num
      rw [hx_val]; exact rsqrtNewton_small_p_std 1 le_rfl (1 / 2) 2 1 (1 / 4) 1 1 0 1 (181 / 128)
        (363 / 256) (-2) 1 0 (181 / 128) (363 / 256) (by norm_num) (hx_val ▸ hx)
        (by repeat constructor <;> norm_num)
    · exfalso; have hm1 : m = 1 := by omega
      apply hx_ne1; rw [hx_repr, he, hm1]; norm_num
  · rcases hexp_cases with he | he
    · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
      · have hx_val : x = 1 / 2 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_case 2 (by omega) 0 (1 / 2) 2 (3 / 2) (-1 / 16)
          (181 / 128) (363 / 256) (by norm_num) (hx_val ▸ hx)
          (by rw [rnDiv_def]; refine rnBinade_eq_rat_of_bounds 1 2 ?_
              repeat constructor <;> norm_num)
          (rnSqrt_eq_of_bracket 2 2 (3 / 2) (181 / 128) (363 / 256) 0 3
            (by repeat constructor <;> norm_num))
          (rnNewtonCorr_neg16_eq (by omega)) (by repeat constructor <;> norm_num)
      · have hx_val : x = 3 / 4 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 2 (by omega) (3 / 4) (3 / 2) 1 (1 / 8) 0 3 0 2
          (6 / 5) (319 / 256) (-3) 2 0 (295 / 256) (37 / 32) (by norm_num) (hx_val ▸ hx)
          (by repeat constructor <;> norm_num)
    · rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
      · exfalso; apply hx_ne1; rw [hx_repr, he]; norm_num
      · have hx_val : x = 3 / 2 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_case 2 (by omega) (-1) (3 / 2) (3 / 4) (3 / 4)
          (1 / 16) (209 / 256) (105 / 128) (by norm_num) (hx_val ▸ hx)
          (by rw [rnDiv_def]; refine rnBinade_eq_rat_of_bounds (-1) 3 ?_
              repeat constructor <;> norm_num)
          (rnSqrt_eq_of_bracket 2 (3 / 4) (3 / 4) (55 / 64) (111 / 128) (-1) 3
            (by repeat constructor <;> norm_num))
          (by rw [newtonCorrection_def]; refine rnBinade_tie_eq_of_bounds (-4) 2 2 ?_
              repeat constructor <;> norm_num)
          (by repeat constructor <;> norm_num)
  · rcases hexp_cases with he | he
    · rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl
      · have hx_val : x = 1 / 2 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_case 3 (by omega) 0 (1 / 2) 2 (3 / 2) (-1 / 16)
          (181 / 128) (363 / 256) (by norm_num) (hx_val ▸ hx)
          (by rw [rnDiv_def]; refine rnBinade_eq_rat_of_bounds 1 4 ?_
              repeat constructor <;> norm_num)
          (rnSqrt_eq_of_bracket 3 2 (3 / 2) (181 / 128) (363 / 256) 0 6
            (by repeat constructor <;> norm_num))
          (rnNewtonCorr_neg16_eq (by omega)) (by repeat constructor <;> norm_num)
      · have hx_val : x = 5 / 8 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 3 (by omega) (5 / 8) (3 / 2) (5 / 4) (3 / 256)
          0 6 0 5 (6 / 5) (319 / 256) (-7) 6 0 (323 / 256) (81 / 64) (by norm_num) (hx_val ▸ hx)
          (by repeat constructor <;> norm_num)
      · have hx_val : x = 3 / 4 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 3 (by omega) (3 / 4) (5 / 4) 1 (1 / 8)
          0 5 0 4 1 (287 / 256) (-3) 4 0 (295 / 256) (37 / 32) (by norm_num) (hx_val ▸ hx)
          (by repeat constructor <;> norm_num)
      · have hx_val : x = 7 / 8 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 3 (by omega) (7 / 8) (5 / 4) 1 (1 / 16)
          0 5 0 4 1 (287 / 256) (-4) 4 0 (273 / 256) (137 / 128) (by norm_num) (hx_val ▸ hx)
          (by repeat constructor <;> norm_num)
    · rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl | rfl
      · exfalso; apply hx_ne1; rw [hx_repr, he]; norm_num
      · have hx_val : x = 5 / 4 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_case 3 (by omega) (-1) (5 / 4) (3 / 4) (7 / 8)
          (3 / 128) (57 / 64) (229 / 256) (by norm_num) (hx_val ▸ hx)
          (by rw [rnDiv_def]; refine rnBinade_eq_rat_of_bounds (-1) 6 ?_
              repeat constructor <;> norm_num)
          (rnSqrt_eq_of_bracket 3 (3 / 4) (7 / 8) (55 / 64) (111 / 128) (-1) 7
            (by repeat constructor <;> norm_num))
          (by rw [newtonCorrection_def]; refine rnBinade_tie_eq_of_bounds (-6) 5 6 ?_
              repeat constructor <;> norm_num)
          (by repeat constructor <;> norm_num)
      · have hx_val : x = 3 / 2 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 3 (by omega) (3 / 2) (5 / 8) (3 / 4) (5 / 64)
          (-1) 5 (-1) 6 (3 / 4) (4 / 5) (-4) 5 (-1) (209 / 256) (105 / 128)
          (by norm_num) (hx_val ▸ hx) (by repeat constructor <;> norm_num)
      · have hx_val : x = 7 / 4 := by rw [hx_repr, he]; norm_num
        rw [hx_val]; exact rsqrtNewton_small_p_std 3 (by omega) (7 / 4) (5 / 8) (3 / 4) (1 / 128)
          (-1) 5 (-1) 6 (3 / 4) (4 / 5) (-7) 4 (-1) (193 / 256) (97 / 128)
          (by norm_num) (hx_val ▸ hx) (by repeat constructor <;> norm_num)

private lemma isFaithfulRound_rsqrtNewton_of_unit_binade {p : ℕ} (hp : 1 ≤ p)
    (hunit : ∀ {x' : ℝ}, IsBinaryFloat p x' → 1 / 2 ≤ x' → x' < 2 → x' ≠ 1 →
      IsFaithfulRound p (Real.sqrt (1 / x')) (rsqrtNewton p x'))
    {x : ℝ} (hx : IsBinaryFloat p x) (hx0 : 0 < x) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  by_cases hpow4 : ∃ k : ℤ, x = (4 : ℝ) ^ k
  · obtain ⟨k, rfl⟩ := hpow4
    rw [rsqrtNewton_eq_self_of_four_zpow hp k]
    have h4eq : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← zpow_natCast, ← zpow_mul, mul_comm,
        zpow_mul, zpow_natCast]
    have hsqrt : Real.sqrt (1 / (4 : ℝ) ^ k) = (2 : ℝ) ^ (-k) := by
      rw [h4eq, one_div, ← inv_pow, Real.sqrt_sq (by positivity), zpow_neg]
    have hz_bin : IsBinaryFloat p (Real.sqrt (1 / (4 : ℝ) ^ k)) := by
      rw [hsqrt]; exact isBinaryFloat_zpow_two hp (-k)
    have hfix := rnBinade_eq_self_of_isBinaryFloat hp hz_bin
    conv_rhs => rw [← hfix]
    exact isFaithfulRound_rnBinade hp _
  · set ex : ℤ := binadeExponent x
    set k : ℤ := (ex + 1) / 2
    set x' : ℝ := x * (4 : ℝ) ^ (-k)
    have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
    have hx'0 : 0 < x' := mul_pos hx0 (by positivity)
    have hx'_bin : IsBinaryFloat p x' := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, h4neg]; exact hx.mul_zpow_two (by omega) (-2 * k)
    have hrem : -1 ≤ ex - 2 * k ∧ ex - 2 * k ≤ 0 := by
      have h1 := int_ediv_two_rem (ex + 1); omega
    have hexp_x' : binadeExponent x' = ex - 2 * k := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, h4neg, binadeExponent_mul_zpow_two hx0.ne']; ring
    have hx'_lo : 1 / 2 ≤ x' := by
      have hle := zpow_binadeExponent_le_abs hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x'] at hle
      have h1 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (ex - 2 * k) := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hrem.1
      linarith
    have hx'_hi : x' < 2 := by
      have hlt := abs_lt_zpow_binadeExponent_add_one hx'0.ne'
      rw [abs_of_pos hx'0, hexp_x'] at hlt
      have h1 : (2 : ℝ) ^ (ex - 2 * k + 1) ≤ 2 := by
        simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : ex - 2 * k + 1 ≤ 1)
      linarith
    have hx_eq_mul : x = x' * (4 : ℝ) ^ k := by
      rw [show x' = x * (4 : ℝ) ^ (-k) by rfl, mul_assoc,
        ← zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0), neg_add_cancel, zpow_zero, mul_one]
    have hx'_ne1 : x' ≠ 1 := fun heq ↦ hpow4 ⟨k, by rw [hx_eq_mul, heq, one_mul]⟩
    have hfaith' := hunit hx'_bin hx'_lo hx'_hi hx'_ne1
    have hsqrt_scale : Real.sqrt (1 / x) = Real.sqrt (1 / x') * (2 : ℝ) ^ (-k) := by
      have h4posk : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      have hinv : 1 / x = (1 / x') * (4 : ℝ) ^ (-k) := by
        rw [hx_eq_mul, zpow_neg]; field_simp [hx'0.ne', h4posk.ne']
      have h2sq : (2 : ℝ) ^ (-2 * k) = ((2 : ℝ) ^ (-k)) ^ 2 := by
        rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
      rw [hinv, h4neg, h2sq, Real.sqrt_mul (one_div_nonneg.mpr hx'0.le),
        Real.sqrt_sq (by positivity)]
    have hrn_scale : rsqrtNewton p x = rsqrtNewton p x' * (2 : ℝ) ^ (-k) := by
      calc rsqrtNewton p x = rsqrtNewton p (x' * (4 : ℝ) ^ k) := by rw [← hx_eq_mul]
        _ = rsqrtNewton p x' * (2 : ℝ) ^ (-k) := rsqrtNewton_mul_four_zpow p hx'0 k
    rw [hsqrt_scale, hrn_scale]
    exact isFaithfulRound_mul_zpow_two hp (-k) hfaith'

/-- **Faithfulness theorem for `rsqrtNewton`**: for every precision `p ≥ 1` and every positive
floating-point number `x ∈ IsBinaryFloat p`, `rsqrtNewton p x` is a faithful rounding of
`√(1 / x)`. -/
theorem isFaithfulRound_rsqrtNewton {p : ℕ} (hp : 1 ≤ p) {x : ℝ} (hx : IsBinaryFloat p x)
    (hx0 : 0 < x) :
    IsFaithfulRound p (Real.sqrt (1 / x)) (rsqrtNewton p x) := by
  by_cases hp4 : 4 ≤ p
  · exact isFaithfulRound_rsqrtNewton_of_unit_binade hp
      (fun hbin hlo hhi hne ↦ by
        rcases lt_or_gt_of_ne hne with hlt1 | hgt1
        · exact isFaithfulRound_rsqrtNewton_of_four_le_left hp4 hbin hlo hlt1
        · exact isFaithfulRound_rsqrtNewton_of_four_le_right hp4 hbin hgt1 hhi)
      hx hx0
  · exact isFaithfulRound_rsqrtNewton_of_unit_binade hp
      (fun hbin hlo hhi hne ↦
        isFaithfulRound_rsqrtNewton_small_p_unit hp (by omega) hbin hlo hhi hne)
      hx hx0

/-- Concrete IEEE-754 `Binary64` ($p = 53$) faithfulness and relative-error theorem for
`rsqrtNewton` on every positive normal `Binary64` input `x`. -/
theorem binary64_rsqrtNewton_isFaithfulRound {x : Binary64} (hx : x.isPosNormal) :
    IsFaithfulRound 53 (Real.sqrt (1 / x.toReal)) (rsqrtNewton 53 x.toReal) ∧
      |rsqrtNewton 53 x.toReal - Real.sqrt (1 / x.toReal)| / Real.sqrt (1 / x.toReal) ≤
        binary64UnitRoundoff + 55 * binary64UnitRoundoff ^ 2 := by
  have hx_bin := Binary64.isBinaryFloat_toReal_of_isNormal ((Binary64.isPosNormal_iff x).mp hx).2
  have hx_pos : 0 < x.toReal :=
    lt_of_lt_of_le (by positivity) (Binary64.toReal_bounds_of_isPosNormal hx).1
  refine ⟨isFaithfulRound_rsqrtNewton (by omega) hx_bin hx_pos, ?_⟩
  rw [binary64UnitRoundoff_def]
  exact abs_rsqrtNewton_sub_sqrt_inv_rel_le (by omega) hx_bin hx_pos

end RsqrtNewtonFaithful

/-! ### Newton step sign preservation, Equation (2.9), and `1 - 2u` counterexample -/

section Overcorrection

/-- Same-sign property: whenever `0 < x`, `0 < y`, and `ν = invSqrtRelErr x y ≠ 0`,
`newtonCorrection x y` and `ν` have the same strict sign, i.e., `0 < newtonCorrection x y * ν`. -/
theorem newtonCorrection_mul_invSqrtRelErr_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hν : invSqrtRelErr x y ≠ 0) :
    0 < newtonCorrection x y * invSqrtRelErr x y := by
  set ν : ℝ := invSqrtRelErr x y
  have hs_pos : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have hrel : Real.sqrt (1 / x) = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy.ne'
  have h1ν_pos : 0 < 1 + ν := pos_of_mul_pos_right (hrel ▸ hs_pos) hy.le
  have hxy2 : x * y ^ 2 = 1 / (1 + ν) ^ 2 := mul_sq_eq_inv_one_add_sq hx h1ν_pos.ne' hrel
  have hprod : newtonCorrection x y * ν = ν ^ 2 * ((2 + ν) / (2 * (1 + ν) ^ 2)) := by
    rw [newtonCorrection_def, hxy2]; field_simp [h1ν_pos.ne']; ring
  have h2ν : 0 < 2 + ν := by linarith
  rw [hprod]
  exact mul_pos (sq_pos_of_ne_zero hν) (div_pos h2ν (by positivity))

/-- Strict overcorrection inequality: whenever `0 < x`, `0 < y`, and
`ν = invSqrtRelErr x y ≠ 0`, `newtonCorrection x y < invSqrtRelErr x y` strictly. -/
theorem newtonCorrection_lt_invSqrtRelErr {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hν : invSqrtRelErr x y ≠ 0) :
    newtonCorrection x y < invSqrtRelErr x y := by
  set ν : ℝ := invSqrtRelErr x y
  have hs_pos : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr (one_div_pos.mpr hx)
  have hrel : Real.sqrt (1 / x) = y * (1 + ν) := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy.ne'
  have h1ν_pos : 0 < 1 + ν := pos_of_mul_pos_right (hrel ▸ hs_pos) hy.le
  have hex := nu_eq_newtonCorrection_add hx h1ν_pos.ne' hrel
  have h32ν : 0 < 3 + 2 * ν := by linarith
  have hrem_pos : 0 < ν ^ 2 * (3 + 2 * ν) / (2 * (1 + ν) ^ 2) :=
    div_pos (mul_pos (sq_pos_of_ne_zero hν) h32ν) (by positivity)
  linarith

/-- Unrounded Newton underestimation: whenever `0 < x`, `0 < y`, and `invSqrtRelErr x y ≠ 0`,
the unrounded Newton approximation strictly underestimates the exact reciprocal square root:
`rsqrtNewtonApprox x y < √(1 / x)`. -/
theorem rsqrtNewtonApprox_lt_sqrt_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hν : invSqrtRelErr x y ≠ 0) :
    rsqrtNewtonApprox x y < Real.sqrt (1 / x) := by
  have hlt := newtonCorrection_lt_invSqrtRelErr hx hy hν
  have hrel : Real.sqrt (1 / x) = y + y * invSqrtRelErr x y := by
    have h1 := sqrt_inv_eq_mul_one_add_invSqrtRelErr x hy.ne'
    linarith
  rw [rsqrtNewtonApprox_def, hrel]
  linarith [mul_lt_mul_of_pos_left hlt hy]

private lemma one_sub_two_unitRoundoff_isBinaryFloat {p : ℕ} (hp : 3 ≤ p) :
    IsBinaryFloat p (1 - 2 * unitRoundoff p) := by
  have hpow : (2 : ℝ) ^ p * unitRoundoff p = 1 := by
    rw [unitRoundoff_def, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero]
  have hval : ((2 ^ p - 2 : ℤ) : ℝ) * (2 : ℝ) ^ (-(p : ℤ)) = 1 - 2 * unitRoundoff p := by
    rw [← unitRoundoff_def]; push_cast; linear_combination hpow
  have h8 : 8 ≤ 2 ^ p := le_trans (by norm_num : 8 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) hp)
  have hnonneg : (0 : ℤ) ≤ (2 ^ p : ℤ) - 2 := by
    have h8z : (8 : ℤ) ≤ (2 ^ p : ℤ) := by exact_mod_cast h8
    omega
  have hnat : ((2 ^ p : ℤ) - 2).natAbs < 2 ^ p := by
    have hlt_z : (2 ^ p : ℤ) - 2 < (2 ^ p : ℤ) := by omega
    exact_mod_cast (by rwa [Int.natAbs_of_nonneg hnonneg] : (((2 ^ p : ℤ) - 2).natAbs : ℤ) < 2 ^ p)
  rw [← hval]
  exact isBinaryFloat_int_mul_zpow (by omega) (M := (2 ^ p : ℤ) - 2) (-(p : ℤ)) hnat

/-- Exact step-by-step evaluation of `rsqrtNaive` and `rsqrtNewton` at `x = 1 - 2 * u` for
all `p ≥ 3`. -/
theorem trace_one_sub_two_u_unit {p : ℕ} (hp : 3 ≤ p) :
    let u := unitRoundoff p
    let x := 1 - 2 * u
    IsBinaryFloat p x ∧ 0 < x ∧ rnDiv p 1 x = 1 + 2 * u ∧ rsqrtNaive p x = 1 ∧
      rnBinade p (-0.5 * x) = -0.5 * x ∧
      fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 = 2 * u ^ 2 ∧
      fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x) = -(2 * u) ∧
      fma p (rnBinade p (-0.5 * x))
        (fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x))
        (fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5) = u ∧
      rnSqrt p (1 / x) = 1 + 2 * u := by
  intro u x
  have hu_pos : 0 < u := unitRoundoff_pos p
  have hu_le : u ≤ 1 / 8 := by
    rw [show u = unitRoundoff p by rfl, unitRoundoff_def]
    calc (2 : ℝ) ^ (-(p : ℤ)) ≤ (2 : ℝ) ^ (-3 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      _ = 1 / 8 := by norm_num
  have hx_bin : IsBinaryFloat p x := one_sub_two_unitRoundoff_isBinaryFloat hp
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have heps : machineEps p = 2 * u := machineEps_eq_two_mul_unitRoundoff p
  have h2u_bin : IsBinaryFloat p (1 + 2 * u) := by
    simpa [heps] using isBinaryFloat_one_add_machineEps (by omega : 1 ≤ p)
  have hr_eq : rnDiv p 1 x = 1 + 2 * u := by
    have h1x_lo : 1 + 2 * u ≤ 1 / x := by
      rw [le_div_iff₀ hx_pos]; dsimp [x]; nlinarith [sq_nonneg u]
    have h1x_lt2 : 1 / x < 2 := by rw [div_lt_iff₀ hx_pos]; dsimp [x]; linarith
    have hexp : binadeExponent (1 / x) = 0 := by
      rw [binadeExponent_eq_iff (one_div_pos.mpr hx_pos).ne', abs_of_pos (one_div_pos.mpr hx_pos),
        zpow_zero, zero_add, zpow_one]
      exact ⟨by linarith [h1x_lo], h1x_lt2⟩
    have hulp : binadeUlp p (1 / x) = 2 * u := by
      rw [binadeUlp_of_ne_zero p (one_div_pos.mpr hx_pos).ne', hexp, zero_add, ← machineEps_def,
        heps]
    have hpow_u : (2 : ℝ) ^ (p - 1) * (2 * u) = 1 := by
      rw [← heps, ← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega, machineEps_def,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp [show (p : ℤ) - 1 + (1 - (p : ℤ)) = 0 by ring]
    set n : ℤ := (2 ^ (p - 1) : ℤ) + 1
    have hn_mul : (n : ℝ) * (2 * u) = 1 + 2 * u := by
      push_cast [n]; rw [add_mul, one_mul, hpow_u]
    have hdiff_lt : |(1 / x) / (2 * u) - (n : ℝ)| < 1 / 2 := by
      have hdiv_diff : (1 / x) / (2 * u) - (n : ℝ) = (1 / x - (1 + 2 * u)) / (2 * u) := by
        calc (1 / x) / (2 * u) - (n : ℝ) = (1 / x - (n : ℝ) * (2 * u)) / (2 * u) := by
              field_simp [hu_pos.ne']
          _ = (1 / x - (1 + 2 * u)) / (2 * u) := by rw [hn_mul]
      have hgap : 1 / x - (1 + 2 * u) < u := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hx_pos]
        dsimp [x]
        have hpoly : (u + (1 + 2 * u)) * (1 - 2 * u) - 1 = u * (1 - 6 * u) := by ring
        have hpos : 0 < u * (1 - 6 * u) := mul_pos hu_pos (by linarith)
        linarith
      rw [hdiv_diff, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
        div_lt_iff₀ (by positivity)]
      linarith
    rw [rnDiv_def, rnBinade_of_ne_zero p (one_div_pos.mpr hx_pos).ne', hulp,
      roundEven_eq_of_abs_sub_lt_half hdiff_lt, hn_mul]
  have hy_eq : rsqrtNaive p x = 1 := by
    rw [rsqrtNaive_def, hr_eq, rnSqrt_def]
    have hs_lo : 1 ≤ Real.sqrt (1 + 2 * u) := Real.one_le_sqrt.mpr (by linarith)
    have hs_hi : Real.sqrt (1 + 2 * u) < 1 + u := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith [sq_pos_of_pos hu_pos]
    have h1 := rnBinade_one_add_eq_one_of_le (p := p) (by omega)
      (sub_nonneg.mpr hs_lo) (by linarith only [hs_hi])
    simpa only [add_sub_cancel] using h1
  have hm_eq : rnBinade p (-0.5 * x) = -0.5 * x :=
    rnBinade_eq_self_of_isBinaryFloat (by omega) (isBinaryFloat_neg_half_mul (by omega) hx_bin)
  have hsig_eq : fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5 = 2 * u ^ 2 := by
    rw [(rsqrtNewton_sigma_eq (by omega) hx_bin hx_pos.ne').1, hr_eq]
    dsimp [x]; ring
  have htau_eq : fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x) = -(2 * u) := by
    rw [(rsqrtNewton_tau_eq (by omega) hx_pos).1, hy_eq, hr_eq]; ring
  have hnubar_eq : fma p (rnBinade p (-0.5 * x))
      (fma p (rsqrtNaive p x) (rsqrtNaive p x) (-rnDiv p 1 x))
      (fma p (rnBinade p (-0.5 * x)) (rnDiv p 1 x) 0.5) = u := by
    rw [hsig_eq, htau_eq, hm_eq, fma_def]
    have hcalc : (-0.5 * x) * -(2 * u) + 2 * u ^ 2 = u := by dsimp [x]; ring
    rw [hcalc]
    dsimp only [u]; rw [unitRoundoff_def]
    exact rnBinade_zpow_two (by omega : 1 ≤ p) (-(p : ℤ))
  have hcr_eq : rnSqrt p (1 / x) = 1 + 2 * u := by
    have hz_lo : 1 + u < Real.sqrt (1 / x) := by
      rw [Real.lt_sqrt (by positivity), lt_div_iff₀ hx_pos]
      dsimp [x]
      have hdiff : 1 - (1 + u) ^ 2 * (1 - 2 * u) = u ^ 2 * (3 + 2 * u) := by ring
      have hpos : 0 < u ^ 2 * (3 + 2 * u) := by positivity
      linarith
    have hz_hi : Real.sqrt (1 / x) < 1 + 3 * u := by
      rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ hx_pos]
      dsimp [x]
      have hdiff : (1 + 3 * u) ^ 2 * (1 - 2 * u) - 1 = u * (4 - 3 * u - 18 * u ^ 2) := by ring
      have hpos : 0 < u * (4 - 3 * u - 18 * u ^ 2) :=
        mul_pos hu_pos (by nlinarith [sq_nonneg u])
      linarith
    have hz_pos : 0 < Real.sqrt (1 / x) := Real.sqrt_pos.mpr (one_div_pos.mpr hx_pos)
    have hexp : binadeExponent (Real.sqrt (1 / x)) = 0 := by
      rw [binadeExponent_eq_iff hz_pos.ne', abs_of_pos hz_pos, zpow_zero, zero_add, zpow_one]
      exact ⟨by linarith, by linarith⟩
    have hulp : binadeUlp p (Real.sqrt (1 / x)) = 2 * u := by
      rw [binadeUlp_of_ne_zero p hz_pos.ne', hexp, zero_add, ← machineEps_def, heps]
    have hpow_u : (2 : ℝ) ^ (p - 1) * (2 * u) = 1 := by
      rw [← heps, ← zpow_natCast, show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega, machineEps_def,
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      simp [show (p : ℤ) - 1 + (1 - (p : ℤ)) = 0 by ring]
    set n : ℤ := (2 ^ (p - 1) : ℤ) + 1
    have hn_mul : (n : ℝ) * (2 * u) = 1 + 2 * u := by
      push_cast [n]; rw [add_mul, one_mul, hpow_u]
    have hdiff_lt : |Real.sqrt (1 / x) / (2 * u) - (n : ℝ)| < 1 / 2 := by
      have hdiv_diff : Real.sqrt (1 / x) / (2 * u) - (n : ℝ) =
          (Real.sqrt (1 / x) - (1 + 2 * u)) / (2 * u) := by
        calc Real.sqrt (1 / x) / (2 * u) - (n : ℝ) =
              (Real.sqrt (1 / x) - (n : ℝ) * (2 * u)) / (2 * u) := by
              field_simp [hu_pos.ne']
          _ = (Real.sqrt (1 / x) - (1 + 2 * u)) / (2 * u) := by rw [hn_mul]
      rw [hdiv_diff, abs_div, abs_of_pos (by positivity : 0 < 2 * u),
        div_lt_iff₀ (by positivity : 0 < 2 * u), abs_lt]
      constructor <;> linarith
    rw [rnSqrt_def, rnBinade_of_ne_zero p hz_pos.ne', hulp,
      roundEven_eq_of_abs_sub_lt_half hdiff_lt, hn_mul]
  exact ⟨hx_bin, hx_pos, hr_eq, hy_eq, hm_eq, hsig_eq, htau_eq, hnubar_eq, hcr_eq⟩

/-- Exact counterexample trace: for every precision `p ≥ 3`, scaling `k : ℤ`, and
`x = (1 - 2 * unitRoundoff p) * 4 ^ k`, `rsqrtNewton p x` produces `(2 : ℝ) ^ (-k)` while the
correctly rounded reciprocal square root `rnSqrt p (1 / x)` is
`(1 + 2 * unitRoundoff p) * (2 : ℝ) ^ (-k)`. -/
theorem rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq {p : ℕ} (hp : 3 ≤ p) (k : ℤ) :
    let x : ℝ := (1 - 2 * unitRoundoff p) * (4 : ℝ) ^ k
    IsBinaryFloat p x ∧ 0 < x ∧
      rsqrtNewton p x = (2 : ℝ) ^ (-k) ∧
      rnSqrt p (1 / x) = (1 + 2 * unitRoundoff p) * (2 : ℝ) ^ (-k) ∧
      rsqrtNewton p x ≠ rnSqrt p (1 / x) := by
  set u := unitRoundoff p
  set x₀ := 1 - 2 * u
  obtain ⟨hx₀_bin, hx₀_pos, _, hy_eq, _, _, _, hnubar_eq, hcr_eq⟩ := trace_one_sub_two_u_unit hp
  have h4eq : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul]
  have h4neg : (4 : ℝ) ^ (-k) = (2 : ℝ) ^ (-2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ) by norm_num, ← zpow_mul, mul_neg, neg_mul]
  have hx_bin : IsBinaryFloat p (x₀ * (4 : ℝ) ^ k) := by
    rw [h4eq]; exact hx₀_bin.mul_zpow_two (by omega) (2 * k)
  have hx_pos : 0 < x₀ * (4 : ℝ) ^ k := mul_pos hx₀_pos (by positivity)
  have hrn_1 : rsqrtNewton p x₀ = 1 := by
    rw [rsqrtNewton_def]; dsimp only
    rw [← rsqrtNaive_def, hnubar_eq, hy_eq, fma_def, one_mul, add_comm]
    exact rnBinade_one_add_eq_one_of_le (by omega) (unitRoundoff_pos p).le le_rfl
  have hrn_eq : rsqrtNewton p (x₀ * (4 : ℝ) ^ k) = (2 : ℝ) ^ (-k) := by
    rw [rsqrtNewton_mul_four_zpow p hx₀_pos k, hrn_1, one_mul]
  have hcr_eq' : rnSqrt p (1 / (x₀ * (4 : ℝ) ^ k)) = (1 + 2 * u) * (2 : ℝ) ^ (-k) := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
    have hinv : 1 / (x₀ * (4 : ℝ) ^ k) = (1 / x₀) * (4 : ℝ) ^ (-k) := by
      rw [zpow_neg]; field_simp [hx₀_pos.ne', h4pos.ne']
    rw [hinv, rnSqrt_mul_four_zpow p (one_div_pos.mpr hx₀_pos).le (-k), hcr_eq]
  have hne : (2 : ℝ) ^ (-k) ≠ (1 + 2 * u) * (2 : ℝ) ^ (-k) := by
    have hu : 0 < u := unitRoundoff_pos p
    have hk : (0 : ℝ) < (2 : ℝ) ^ (-k) := by positivity
    intro heq
    have h1 : (1 : ℝ) * (2 : ℝ) ^ (-k) = (1 + 2 * u) * (2 : ℝ) ^ (-k) := by
      linarith [one_mul ((2 : ℝ) ^ (-k))]
    have h2 := mul_right_cancel₀ hk.ne' h1
    linarith
  refine ⟨hx_bin, hx_pos, hrn_eq, hcr_eq', ?_⟩
  rw [hrn_eq, hcr_eq']; exact hne

/-- `rsqrtNewton p` is not universally correctly rounded at any precision `p ≥ 3`. -/
theorem rsqrtNewton_not_correctly_rounded {p : ℕ} (hp : 3 ≤ p) :
    ∃ x : ℝ, IsBinaryFloat p x ∧ 0 < x ∧ rsqrtNewton p x ≠ rnSqrt p (1 / x) :=
  ⟨1 - 2 * unitRoundoff p, by
    simpa using (rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq hp 0).1,
   by simpa using (rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq hp 0).2.1,
   by simpa using (rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq hp 0).2.2.2.2⟩

/-- Concrete IEEE-754 `Binary64` witness showing `rsqrtNewton 53` fails correct rounding at
`x = Binary64.ofBits 0x3feffffffffffffe` (`1 - 2 * 2 ^ (-53)`). -/
theorem binary64_rsqrtNewton_not_correctly_rounded :
    let x : Binary64 := Binary64.ofBits 0x3feffffffffffffe
    x.isPosNormal ∧ x.toReal = 1 - 2 * binary64UnitRoundoff ∧
      rsqrtNewton 53 x.toReal ≠ rnSqrt 53 (1 / x.toReal) := by
  intro x
  have hnat : x.bits.toNat = 0x3feffffffffffffe := by
    dsimp only [x]; rw [Binary64.bits_ofBits]; decide
  have h63 : x.bits.toNat < 2 ^ 63 := by omega
  have hlo : 1 ≤ x.bits.toNat / 2 ^ 52 := by omega
  have hhi : x.bits.toNat / 2 ^ 52 < 2047 := by omega
  have hpn : x.isPosNormal := by simpa [x] using Binary64.isPosNormal_ofBits_ofNat_lt h63 hlo hhi
  have hx_val : x.toReal = 1 - 2 * binary64UnitRoundoff := by
    have heq := Binary64.toReal_ofBits_ofNat_lt h63 hlo hhi
    have hx_bits : Binary64.ofBits x.bits = x := Binary64.ofBits_bits x
    have hm_val : x.bits.toNat % 2 ^ 52 = 2 ^ 52 - 2 := by rw [hnat]; decide
    have he_val : x.bits.toNat / 2 ^ 52 = 1022 := by rw [hnat]; decide
    rw [hx_bits] at heq
    rw [heq, hm_val, he_val, binary64UnitRoundoff_eq]
    push_cast; norm_num
  have hne := (rsqrtNewton_one_sub_two_unitRoundoff_mul_four_zpow_eq (p := 53) (by omega) 0).2.2.2.2
  rw [zpow_zero, mul_one, ← binary64UnitRoundoff_def] at hne
  exact ⟨hpn, hx_val, by rw [hx_val]; exact hne⟩

end Overcorrection

end Papers.arxiv_2112_14321
