module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prapanpong Pongsriiam,
   "Sums of divisors on arithmetic progressions", arXiv:2110.00237v1 (main.tex, 2021-10-01),
   https://arxiv.org/abs/2110.00237v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original author
   or copyright holders is implied. See README.md. -/

public import PaperLib.NumberTheory.ArithmeticFunction.SigmaReal

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Papers.arxiv_2110_00237.LargeExponentIE2

/-!
# Single-Sign-Change (IE2) Numerical Examples and Switching Indices

This module formalizes Example 2.18 (`main.tex` lines 478–494) of Prapanpong Pongsriiam,
*"Sums of divisors on arithmetic progressions"*, `arXiv:2110.00237v1` (`main.tex`, 2021-10-01):
* Uniform (IE2) switching at $s_0 = 2$ for $(5n + 1, 2n + 6224673)$ with $M = 999999$.
* Exact-switch analysis of $\sigma_s(5n + 1)$ vs. $\sigma_s(2n + 29999)$ for $s \ge 16$ and
  sharply down to $s \ge 13$ (`h(s) = 10000`), exact switching `h(s) = 9999` for
  $s \in \{10, 11, 12\}$, and the exact value `h(6) = 9955` refuting the printed `h(6) = 9995`.

## Main declarations

* `Papers.arxiv_2110_00237.sigmaReal_examA4_part1`: uniform switching at $s_0 = 2$ for
  $(5n + 1, 2n + 6224673)$.
* `Papers.arxiv_2110_00237.ie2SwitchSet`, `Papers.arxiv_2110_00237.ie2SwitchSet_def`,
  `Papers.arxiv_2110_00237.mem_ie2SwitchSet_iff`: set of positive integers $n \ge 1$ where
  $\sigma_s(5n + 1) > \sigma_s(2n + 29999)$.
* `Papers.arxiv_2110_00237.sigmaReal_examA4_part2_ge_16`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_of_thirteen_le`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_twelve`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_eleven`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_ten`: exact switching indices for $s \ge 13$
  and $s \in \{10, 11, 12\}$.
* `Papers.arxiv_2110_00237.sigmaReal_six_examA4_9955_gt`,
  `Papers.arxiv_2110_00237.not_isLeast_ie2SwitchSet_six_9995`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_six_9955`:
  exact repair `h(6) = 9955` refuting the printed `h(6) = 9995`.

## Source correspondence

`main.tex` (`arXiv:2110.00237v1`, 2021-10-01):
* Example 2.18 (lines 478–494):
  `Papers.arxiv_2110_00237.sigmaReal_examA4_part1`,
  `Papers.arxiv_2110_00237.ie2SwitchSet`,
  `Papers.arxiv_2110_00237.ie2SwitchSet_def`,
  `Papers.arxiv_2110_00237.mem_ie2SwitchSet_iff`,
  `Papers.arxiv_2110_00237.sigmaReal_examA4_part2_ge_16`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_of_thirteen_le`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_twelve`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_eleven`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_ten`,
  `Papers.arxiv_2110_00237.sigmaReal_six_examA4_9955_gt`,
  `Papers.arxiv_2110_00237.not_isLeast_ie2SwitchSet_six_9995`,
  `Papers.arxiv_2110_00237.isLeast_ie2SwitchSet_six_9955`.

## Formalization notes

In Example 2.18 (`main.tex`, line 491), the printed value
$h(6) = 9995$ is not the least positive integer $n$ with $\sigma_6(5n + 1) > \sigma_6(2n + 29999)$;
the actual least such positive integer is $h(6) = 9955$.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

/-! ### Primality and Zeta-Ratio Helpers -/

section Helpers

private lemma prime_of_not_dvd_Icc {p M : ℕ} (hp2 : 2 ≤ p) (hM : p < (M + 1) ^ 2)
    (hdvd : ∀ d ∈ Finset.Icc 2 M, ¬ d ∣ p) : p.Prime := by
  by_contra hnp
  have hmin_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hmin_ge : 2 ≤ p.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_le : p.minFac ≤ M := by
    have hsq : p.minFac ^ 2 ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    by_contra! hgt
    have hge_sq : (M + 1) ^ 2 ≤ p.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
    omega
  exact hdvd p.minFac (Finset.mem_Icc.mpr ⟨hmin_ge, hmin_le⟩) hmin_dvd

private lemma not_dvd_Icc_of_two_chunks {n a b c : ℕ}
    (h1 : ∀ d ∈ Finset.Icc a b, ¬ d ∣ n)
    (h2 : ∀ d ∈ Finset.Icc (b + 1) c, ¬ d ∣ n) :
    ∀ d ∈ Finset.Icc a c, ¬ d ∣ n := by
  intro d hd
  rw [Finset.mem_Icc] at hd
  rcases le_or_gt d b with hdb | hdb
  · exact h1 d (Finset.mem_Icc.mpr ⟨hd.1, hdb⟩)
  · exact h2 d (Finset.mem_Icc.mpr ⟨hdb, hd.2⟩)

private lemma prime_7129 : (7129 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 84) (by decide) (by decide) (by decide)

private lemma prime_1109 : (1109 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 33) (by decide) (by decide) (by decide)

private lemma prime_701 : (701 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 26) (by decide) (by decide) (by decide)

private lemma prime_349 : (349 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 18) (by decide) (by decide) (by decide)

private lemma prime_431 : (431 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 20) (by decide) (by decide) (by decide)

private lemma prime_173 : (173 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 13) (by decide) (by decide) (by decide)

private lemma prime_149 : (149 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 12) (by decide) (by decide) (by decide)

private lemma prime_167 : (167 : ℕ).Prime :=
  prime_of_not_dvd_Icc (M := 12) (by decide) (by decide) (by decide)

private lemma prime_49991 : (49991 : ℕ).Prime := by
  refine prime_of_not_dvd_Icc (M := 223) (by decide) (by decide) ?_
  exact not_dvd_Icc_of_two_chunks (b := 112) (by decide) (by decide)

private lemma sigmaReal_lt_of_cross_le_of_bound {s : ℝ} (hs : 1 < s)
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : 0 < x₁) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hcross : x₁ * y₂ ≤ x₂ * y₁) {B : ℝ} (hz : (riemannZeta (s : ℂ)).re ≤ B)
    (hB : B * ((x₂ : ℝ) / (y₂ : ℝ)) ^ s < 1) :
    sigmaReal s x₁ < sigmaReal s y₁ := by
  have hx₁_pos : (0 : ℝ) < (x₁ : ℝ) := Nat.cast_pos.mpr hx₁
  have hy₁_pos : (0 : ℝ) < (y₁ : ℝ) := Nat.cast_pos.mpr hy₁
  have hy₂_pos : (0 : ℝ) < (y₂ : ℝ) := Nat.cast_pos.mpr hy₂
  have hratio_le : (x₁ : ℝ) / (y₁ : ℝ) ≤ (x₂ : ℝ) / (y₂ : ℝ) := by
    rw [div_le_div_iff₀ hy₁_pos hy₂_pos]
    exact_mod_cast hcross
  have hrpow_le : ((x₁ : ℝ) / (y₁ : ℝ)) ^ s ≤ ((x₂ : ℝ) / (y₂ : ℝ)) ^ s :=
    Real.rpow_le_rpow (div_nonneg hx₁_pos.le hy₁_pos.le) hratio_le (zero_lt_one.trans hs).le
  have hζ_pos : 0 < (riemannZeta (s : ℂ)).re := zero_lt_one.trans (Real.one_lt_re_riemannZeta hs)
  have hprod_lt : (riemannZeta (s : ℂ)).re * ((x₁ : ℝ) / (y₁ : ℝ)) ^ s < 1 := by
    calc (riemannZeta (s : ℂ)).re * ((x₁ : ℝ) / (y₁ : ℝ)) ^ s
        ≤ B * ((x₁ : ℝ) / (y₁ : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (div_nonneg hx₁_pos.le hy₁_pos.le) s)
      _ ≤ B * ((x₂ : ℝ) / (y₂ : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left hrpow_le (hζ_pos.le.trans hz)
      _ < 1 := hB
  have hσx : sigmaReal s x₁ ≤ (riemannZeta (s : ℂ)).re * (x₁ : ℝ) ^ s :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hx₁_pos s)).mp
      (sigmaReal_div_rpow_le_re_riemannZeta hs hx₁.ne')
  have hσy : (y₁ : ℝ) ^ s ≤ sigmaReal s y₁ := by
    have h := one_le_sigmaReal_div_rpow s hy₁.ne'
    rwa [le_div_iff₀ (Real.rpow_pos_of_pos hy₁_pos s), one_mul] at h
  have hy₁_rpow_pos : 0 < (y₁ : ℝ) ^ s := Real.rpow_pos_of_pos hy₁_pos s
  calc sigmaReal s x₁
      ≤ (riemannZeta (s : ℂ)).re * (x₁ : ℝ) ^ s := hσx
    _ = ((riemannZeta (s : ℂ)).re * ((x₁ : ℝ) / (y₁ : ℝ)) ^ s) * (y₁ : ℝ) ^ s := by
        rw [Real.div_rpow hx₁_pos.le hy₁_pos.le]
        field_simp
    _ < 1 * (y₁ : ℝ) ^ s := mul_lt_mul_of_pos_right hprod_lt hy₁_rpow_pos
    _ = (y₁ : ℝ) ^ s := one_mul _
    _ ≤ sigmaReal s y₁ := hσy

private lemma re_riemannZeta_le_explicit {k : ℕ} (hk : 2 ≤ k) :
    (riemannZeta ((k : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ k)⁻¹ + ((2 : ℝ) ^ (k - 1))⁻¹ / ((k : ℝ) - 1) := by
  have hk1 : (1 : ℝ) < (k : ℝ) := by
    exact_mod_cast (by omega : 1 < k)
  have h := Real.re_riemannZeta_le_one_add_two_rpow_add hk1
  have h1 : (2 : ℝ) ^ (-(k : ℝ)) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ (1 - (k : ℝ)) = ((2 : ℝ) ^ (k - 1))⁻¹ := by
    rw [show (1 - (k : ℝ)) = -((k - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega)]; ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast]
  rwa [h1, h2] at h

private lemma sigmaReal_nat_49996_eq (k : ℕ) :
    sigmaReal (k : ℝ) (5 * 9999 + 1) =
      (1 + (2 : ℝ) ^ k + (4 : ℝ) ^ k) * (1 + (29 : ℝ) ^ k) * (1 + (431 : ℝ) ^ k) := by
  have hA_eq : 5 * 9999 + 1 = 2 ^ 2 * 29 * 431 := by decide
  rw [hA_eq,
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_prime_pow_eq_geom_sum _ (by decide) 2,
    sigmaReal_prime _ (by decide),
    sigmaReal_prime _ prime_431]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Real.rpow_natCast, Nat.cast_ofNat]
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4]

private lemma sigmaReal_nat_49997_eq (k : ℕ) :
    sigmaReal (k : ℝ) (2 * 9999 + 29999) =
      (1 + (17 : ℝ) ^ k + (289 : ℝ) ^ k) * (1 + (173 : ℝ) ^ k) := by
  have hB_eq : 2 * 9999 + 29999 = 17 ^ 2 * 173 := by decide
  rw [hB_eq,
    sigmaReal_mul_of_coprime _ (by decide),
    sigmaReal_prime_pow_eq_geom_sum _ (by decide) 2,
    sigmaReal_prime _ prime_173]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Real.rpow_natCast, Nat.cast_ofNat]
  have h289 : ((17 : ℝ) ^ k) ^ 2 = (289 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h289]

end Helpers

/-! ### Uniform Switching at `s₀ = 2` and Switching Set `ie2SwitchSet` -/

section UniformAndHighS

/-- For all `s ≥ 2`, `sigmaReal s (5 * n + 1) < sigmaReal s (2 * n + 6224673)` for
`1 ≤ n ≤ 999999`, and there exists `N ≥ 1` such that for all `s ≥ 2` and `n ≥ N`,
`sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 6224673)`. -/
theorem sigmaReal_examA4_part1 :
    (∀ s : ℝ, 2 ≤ s → ∀ n : ℕ, 1 ≤ n → n ≤ 999999 →
      sigmaReal s (5 * n + 1) < sigmaReal s (2 * n + 6224673)) ∧
    (∃ N : ℕ, 1 ≤ N ∧ ∀ s : ℝ, 2 ≤ s → ∀ n : ℕ, N ≤ n →
      sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 6224673)) := by
  have hζ2_eq : (riemannZeta ((2 : ℝ) : ℂ)).re = Real.pi ^ 2 / 6 := by
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, riemannZeta_two]
    norm_cast
  have hπ_pos : 0 < Real.pi := Real.pi_pos
  have hπ_lt : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have hζ2_lt : (riemannZeta ((2 : ℝ) : ℂ)).re < 3.14159265358979323847 ^ 2 / 6 := by
    rw [hζ2_eq]
    gcongr
  have ha_gt : ((2 : ℕ) : ℝ) * (riemannZeta ((2 : ℝ) : ℂ)).re < (5 : ℕ) := by
    norm_num at hζ2_lt ⊢
    linarith
  have hd_ge : (riemannZeta ((2 : ℝ) : ℂ)).re * (1 : ℕ) +
      ((999999 : ℝ) + 1) * ((5 : ℝ) * (riemannZeta ((2 : ℝ) : ℂ)).re - (2 : ℕ)) ≤
      (6224673 : ℕ) := by
    norm_num at hζ2_lt ⊢
    linarith
  obtain ⟨_, _, _, hsmall, hlarge⟩ :=
    sigmaReal_ie2_uniform_s0 (s₀ := 2) (by norm_num) (M := 999999) (by decide)
      (a := 5) (b := 1) (c := 2) (d := 6224673) (by decide) ha_gt hd_ge
  exact ⟨hsmall, hlarge⟩

/-- Switching set for the progressions `5 * n + 1` and `2 * n + 29999`: positive integers `n ≥ 1`
at which `sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999)`. -/
def ie2SwitchSet (s : ℝ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999)}

/-- Definitional unfolding of `ie2SwitchSet`. -/
lemma ie2SwitchSet_def (s : ℝ) :
    ie2SwitchSet s = {n : ℕ | 1 ≤ n ∧ sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999)} := by
  rfl

/-- Membership characterization for `ie2SwitchSet`. -/
@[simp, grind =]
lemma mem_ie2SwitchSet_iff (s : ℝ) (n : ℕ) :
    n ∈ ie2SwitchSet s ↔ 1 ≤ n ∧ sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999) := by
  rfl

/-- Exact switching at `n = 10000` for all `s ≥ 16`:
`sigmaReal s (5 * n + 1) < sigmaReal s (2 * n + 29999)` for `1 ≤ n ≤ 9999` and
`sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999)` for `n ≥ 10000`. -/
theorem sigmaReal_examA4_part2_ge_16 :
    ∀ s : ℝ, 16 ≤ s →
      (∀ n : ℕ, 1 ≤ n → n ≤ 9999 →
        sigmaReal s (5 * n + 1) < sigmaReal s (2 * n + 29999)) ∧
      (∀ n : ℕ, 10000 ≤ n →
        sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999)) := by
  have hζ16 : (riemannZeta ((16 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 16)⁻¹ + ((2 : ℝ) ^ 15)⁻¹ / ((16 : ℝ) - 1) := by
    simpa using re_riemannZeta_le_explicit (k := 16) (by decide)
  have hleft :
      (riemannZeta ((16 : ℝ) : ℂ)).re * ((5 : ℕ) * (9999 : ℕ) + (1 : ℕ)) <
        (2 : ℕ) * (9999 : ℕ) + (29999 : ℕ) := by
    norm_num at hζ16 ⊢
    linarith
  have hright :
      (riemannZeta ((16 : ℝ) : ℂ)).re * ((2 : ℕ) * ((9999 : ℕ) + 1) + (29999 : ℕ)) <
        (5 : ℕ) * ((9999 : ℕ) + 1) + (1 : ℕ) := by
    norm_num at hζ16 ⊢
    linarith
  exact sigmaReal_ie2_exact_switch_of_zeta_bounds (s₀ := 16) (by norm_num) (M := 9999)
    (a := 5) (b := 1) (c := 2) (d := 29999) (by decide) hleft hright

private lemma examA4_below_9999_of_thirteen_le {s : ℝ} (hs : 13 ≤ s) {n : ℕ}
    (hn1 : 1 ≤ n) (hn2 : n ≤ 9999) :
    sigmaReal s (5 * n + 1) < sigmaReal s (2 * n + 29999) := by
  have hs1 : 1 < s := by linarith
  have hcross : (5 * n + 1) * (2 * 9999 + 29999) ≤ (5 * 9999 + 1) * (2 * n + 29999) := by
    nlinarith only [hn2]
  have hζ13 : (riemannZeta ((13 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 13)⁻¹ + ((2 : ℝ) ^ 12)⁻¹ / ((13 : ℝ) - 1) := by
    simpa using re_riemannZeta_le_explicit (k := 13) (by decide)
  have hζ_le : (riemannZeta (s : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 13)⁻¹ + ((2 : ℝ) ^ 12)⁻¹ / ((13 : ℝ) - 1) := by
    have hanti : (riemannZeta (s : ℂ)).re ≤ (riemannZeta ((13 : ℝ) : ℂ)).re := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · exact (Real.strictAntiOn_re_riemannZeta (by norm_num) hs1 hlt).le
    exact hanti.trans hζ13
  have hpow : ((49996 : ℝ) / 49997) ^ s ≤ ((49996 : ℝ) / 49997) ^ (13 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
  have hnum : (1 + ((2 : ℝ) ^ 13)⁻¹ + ((2 : ℝ) ^ 12)⁻¹ / ((13 : ℝ) - 1)) *
      ((49996 : ℝ) / 49997) ^ (13 : ℝ) < 1 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hB : (1 + ((2 : ℝ) ^ 13)⁻¹ + ((2 : ℝ) ^ 12)⁻¹ / ((13 : ℝ) - 1)) *
      (((5 * 9999 + 1 : ℕ) : ℝ) / ((2 * 9999 + 29999 : ℕ) : ℝ)) ^ s < 1 := by
    have heq : ((5 * 9999 + 1 : ℕ) : ℝ) / ((2 * 9999 + 29999 : ℕ) : ℝ) = (49996 : ℝ) / 49997 := by
      norm_num
    rw [heq]
    have hpos_B : 0 ≤ (1 : ℝ) + ((2 : ℝ) ^ 13)⁻¹ + ((2 : ℝ) ^ 12)⁻¹ / ((13 : ℝ) - 1) := by
      norm_num
    exact (mul_le_mul_of_nonneg_left hpow hpos_B).trans_lt hnum
  exact sigmaReal_lt_of_cross_le_of_bound hs1 (by omega) (by omega) (by decide) hcross hζ_le hB

private lemma examA4_above_10000_of_twelve_le {s : ℝ} (hs : 12 ≤ s) {n : ℕ} (hn : 10000 ≤ n) :
    sigmaReal s (5 * n + 1) > sigmaReal s (2 * n + 29999) := by
  have hs1 : 1 < s := by linarith
  have hcross : (2 * n + 29999) * (5 * 10000 + 1) ≤ (2 * 10000 + 29999) * (5 * n + 1) := by
    nlinarith only [hn]
  have hζ12 : (riemannZeta ((12 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1) := by
    simpa using re_riemannZeta_le_explicit (k := 12) (by decide)
  have hζ_le : (riemannZeta (s : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1) := by
    have hanti : (riemannZeta (s : ℂ)).re ≤ (riemannZeta ((12 : ℝ) : ℂ)).re := by
      rcases eq_or_lt_of_le hs with rfl | hlt
      · exact le_rfl
      · exact (Real.strictAntiOn_re_riemannZeta (by norm_num) hs1 hlt).le
    exact hanti.trans hζ12
  have hpow : ((49999 : ℝ) / 50001) ^ s ≤ ((49999 : ℝ) / 50001) ^ (12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hs
  have hnum : (1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1)) *
      ((49999 : ℝ) / 50001) ^ (12 : ℝ) < 1 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hB : (1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1)) *
      (((2 * 10000 + 29999 : ℕ) : ℝ) / ((5 * 10000 + 1 : ℕ) : ℝ)) ^ s < 1 := by
    have heq :
        ((2 * 10000 + 29999 : ℕ) : ℝ) / ((5 * 10000 + 1 : ℕ) : ℝ) = (49999 : ℝ) / 50001 := by
      norm_num
    rw [heq]
    have hpos_B : 0 ≤ (1 : ℝ) + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1) := by
      norm_num
    exact (mul_le_mul_of_nonneg_left hpow hpos_B).trans_lt hnum
  exact sigmaReal_lt_of_cross_le_of_bound hs1 (by omega) (by omega) (by decide) hcross hζ_le hB

/-- For every `s ≥ 13`, the least element of `ie2SwitchSet s` is `10000`. -/
theorem isLeast_ie2SwitchSet_of_thirteen_le :
    ∀ s : ℝ, 13 ≤ s → IsLeast (ie2SwitchSet s) 10000 := by
  intro s hs
  refine ⟨⟨by decide, examA4_above_10000_of_twelve_le (by linarith) le_rfl⟩, ?_⟩
  intro n hn
  rw [mem_ie2SwitchSet_iff] at hn
  by_contra! hlt
  exact absurd hn.2 (examA4_below_9999_of_thirteen_le hs hn.1 (by omega)).not_gt

/-- At `s = 12`, the least element of `ie2SwitchSet 12` is `9999`. -/
theorem isLeast_ie2SwitchSet_twelve : IsLeast (ie2SwitchSet 12) 9999 := by
  have h9999 : sigmaReal 12 (5 * 9999 + 1) > sigmaReal 12 (2 * 9999 + 29999) := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, sigmaReal_nat_49996_eq 12,
      sigmaReal_nat_49997_eq 12]
    norm_num
  refine ⟨⟨by decide, h9999⟩, ?_⟩
  intro n hn
  rw [mem_ie2SwitchSet_iff] at hn
  by_contra! hlt
  have hcross : (5 * n + 1) * (2 * 9998 + 29999) ≤ (5 * 9998 + 1) * (2 * n + 29999) := by
    nlinarith only [hlt]
  have hζ12 : (riemannZeta ((12 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1) := by
    simpa using re_riemannZeta_le_explicit (k := 12) (by decide)
  have hB : (1 + ((2 : ℝ) ^ 12)⁻¹ + ((2 : ℝ) ^ 11)⁻¹ / ((12 : ℝ) - 1)) *
      (((5 * 9998 + 1 : ℕ) : ℝ) / ((2 * 9998 + 29999 : ℕ) : ℝ)) ^ (12 : ℝ) < 1 := by
    rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlt_n := sigmaReal_lt_of_cross_le_of_bound (s := 12) (by norm_num)
    (by omega) (by omega) (by decide) hcross hζ12 hB
  exact absurd hn.2 hlt_n.not_gt

/-- At `s = 11`, the least element of `ie2SwitchSet 11` is `9999`. -/
theorem isLeast_ie2SwitchSet_eleven : IsLeast (ie2SwitchSet 11) 9999 := by
  have h9999 : sigmaReal 11 (5 * 9999 + 1) > sigmaReal 11 (2 * 9999 + 29999) := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, sigmaReal_nat_49996_eq 11,
      sigmaReal_nat_49997_eq 11]
    norm_num
  refine ⟨⟨by decide, h9999⟩, ?_⟩
  intro n hn
  rw [mem_ie2SwitchSet_iff] at hn
  by_contra! hlt
  have hcross : (5 * n + 1) * (2 * 9998 + 29999) ≤ (5 * 9998 + 1) * (2 * n + 29999) := by
    nlinarith only [hlt]
  have hζ11 : (riemannZeta ((11 : ℝ) : ℂ)).re ≤
      1 + ((2 : ℝ) ^ 11)⁻¹ + ((2 : ℝ) ^ 10)⁻¹ / ((11 : ℝ) - 1) := by
    simpa using re_riemannZeta_le_explicit (k := 11) (by decide)
  have hB : (1 + ((2 : ℝ) ^ 11)⁻¹ + ((2 : ℝ) ^ 10)⁻¹ / ((11 : ℝ) - 1)) *
      (((5 * 9998 + 1 : ℕ) : ℝ) / ((2 * 9998 + 29999 : ℕ) : ℝ)) ^ (11 : ℝ) < 1 := by
    rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hlt_n := sigmaReal_lt_of_cross_le_of_bound (s := 11) (by norm_num)
    (by omega) (by omega) (by decide) hcross hζ11 hB
  exact absurd hn.2 hlt_n.not_gt

private lemma sigmaReal_ten_9998_lt :
    sigmaReal 10 (5 * 9998 + 1) < sigmaReal 10 (2 * 9998 + 29999) := by
  have hA_eq : 5 * 9998 + 1 = 49991 := by decide
  have hB_eq : 2 * 9998 + 29999 = 3 ^ 2 * 5 * 11 * 101 := by decide
  have hA : sigmaReal (10 : ℝ) (5 * 9998 + 1) = 1 + (49991 : ℝ) ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, hA_eq,
      sigmaReal_prime _ prime_49991, Real.rpow_natCast]
    norm_num
  have hB : sigmaReal (10 : ℝ) (2 * 9998 + 29999) =
      (1 + (3 : ℝ) ^ 10 + (9 : ℝ) ^ 10) * (1 + (5 : ℝ) ^ 10) *
        (1 + (11 : ℝ) ^ 10) * (1 + (101 : ℝ) ^ 10) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, hB_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime_pow_eq_geom_sum _ (by decide) 2,
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Real.rpow_natCast]
    norm_num
  rw [hA, hB]
  norm_num

/-- At `s = 10`, the least element of `ie2SwitchSet 10` is `9999`. -/
theorem isLeast_ie2SwitchSet_ten : IsLeast (ie2SwitchSet 10) 9999 := by
  have h9999 : sigmaReal 10 (5 * 9999 + 1) > sigmaReal 10 (2 * 9999 + 29999) := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, sigmaReal_nat_49996_eq 10,
      sigmaReal_nat_49997_eq 10]
    norm_num
  refine ⟨⟨by decide, h9999⟩, ?_⟩
  intro n hn
  rw [mem_ie2SwitchSet_iff] at hn
  by_contra! hlt
  rcases le_or_gt n 9997 with hn_le | hn_gt
  · have hcross : (5 * n + 1) * (2 * 9997 + 29999) ≤ (5 * 9997 + 1) * (2 * n + 29999) := by
      nlinarith only [hn_le]
    have hζ10 : (riemannZeta ((10 : ℝ) : ℂ)).re ≤
        1 + ((2 : ℝ) ^ 10)⁻¹ + ((2 : ℝ) ^ 9)⁻¹ / ((10 : ℝ) - 1) := by
      simpa using re_riemannZeta_le_explicit (k := 10) (by decide)
    have hB : (1 + ((2 : ℝ) ^ 10)⁻¹ + ((2 : ℝ) ^ 9)⁻¹ / ((10 : ℝ) - 1)) *
        (((5 * 9997 + 1 : ℕ) : ℝ) / ((2 * 9997 + 29999 : ℕ) : ℝ)) ^ (10 : ℝ) < 1 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt_n := sigmaReal_lt_of_cross_le_of_bound (s := 10) (by norm_num)
      (by omega) (by omega) (by decide) hcross hζ10 hB
    exact absurd hn.2 hlt_n.not_gt
  · have hn_eq : n = 9998 := by omega
    subst hn_eq
    exact absurd hn.2 sigmaReal_ten_9998_lt.not_gt

end UniformAndHighS

/-! ### Exact Repair at `s = 6` (`h(6) = 9955`) -/

section RepairAtSix

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have hsum := sum_bernoulli 7
  simp only [Nat.reduceEqDiff, ↓reduceIte] at hsum
  have hb0 : bernoulli 0 = 1 := bernoulli_zero
  have hb1 : bernoulli 1 = -1 / 2 := bernoulli_one
  have hb2 : bernoulli 2 = 6⁻¹ := bernoulli_two
  have hb3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hb4 : bernoulli 4 = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]
  have hb5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by decide)
  have hchoose : (Nat.choose 7 0 : ℚ) = 1 ∧ (Nat.choose 7 1 : ℚ) = 7 ∧
      (Nat.choose 7 2 : ℚ) = 21 ∧ (Nat.choose 7 3 : ℚ) = 35 ∧
      (Nat.choose 7 4 : ℚ) = 35 ∧ (Nat.choose 7 5 : ℚ) = 21 ∧
      (Nat.choose 7 6 : ℚ) = 7 := by
    norm_num [Nat.choose]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hchoose.1, hchoose.2.1, hchoose.2.2.1, hchoose.2.2.2.1,
    hchoose.2.2.2.2.1, hchoose.2.2.2.2.2.1, hchoose.2.2.2.2.2.2] at hsum
  linarith

private lemma re_riemannZeta_six_lt : (riemannZeta ((6 : ℝ) : ℂ)).re < 1017344 / 1000000 := by
  have hζ6_eq : riemannZeta ((6 : ℝ) : ℂ) = (Real.pi : ℂ) ^ 6 / 945 := by
    have h := riemannZeta_two_mul_nat (k := 3) (by decide)
    have hcast : (2 * ((3 : ℕ) : ℂ)) = ((6 : ℝ) : ℂ) := by norm_num
    rw [hcast] at h
    rw [h, show 2 * 3 = 6 by decide, bernoulli_six_eq]
    norm_num [Nat.factorial]
    ring
  have hre : (riemannZeta ((6 : ℝ) : ℂ)).re = Real.pi ^ 6 / 945 := by
    rw [hζ6_eq]
    norm_cast
  have hπ_pos : 0 ≤ Real.pi := Real.pi_pos.le
  have hπ_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpow_lt : Real.pi ^ 6 < (3.141593 : ℝ) ^ 6 := pow_lt_pow_left₀ hπ_lt hπ_pos (by decide)
  rw [hre]
  norm_num at hpow_lt ⊢
  linarith

/-- Witness at `s = 6` and `n = 9955`:
`sigmaReal 6 (5 * 9955 + 1) = 15472294974844589979165312200`,
`sigmaReal 6 (2 * 9955 + 29999) = 15455149488374945929383721684`, and
`sigmaReal 6 (2 * 9955 + 29999) < sigmaReal 6 (5 * 9955 + 1)`. -/
theorem sigmaReal_six_examA4_9955_gt :
    sigmaReal 6 (5 * 9955 + 1) = 15472294974844589979165312200 ∧
      sigmaReal 6 (2 * 9955 + 29999) = 15455149488374945929383721684 ∧
      sigmaReal 6 (2 * 9955 + 29999) < sigmaReal 6 (5 * 9955 + 1) := by
  have hA_eq : 5 * 9955 + 1 = 2 ^ 4 * 3 * 17 * 61 := by decide
  have hB_eq : 2 * 9955 + 29999 = 29 * 1721 := by decide
  have hp1721 : (1721 : ℕ).Prime :=
    prime_of_not_dvd_Icc (M := 41) (by decide) (by decide) (by decide)
  have hA : sigmaReal (6 : ℝ) (5 * 9955 + 1) = 15472294974844589979165312200 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hA_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime_pow_eq_geom_sum _ (by decide) 4,
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Real.rpow_natCast]
    norm_num
  have hB : sigmaReal (6 : ℝ) (2 * 9955 + 29999) = 15455149488374945929383721684 := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hB_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ hp1721]
    simp only [Real.rpow_natCast]
    norm_num
  exact ⟨hA, hB, by rw [hA, hB]; norm_num⟩

/-- Disproof of `IsLeast (ie2SwitchSet 6) 9995` via the strictly smaller witness `9955`. -/
theorem not_isLeast_ie2SwitchSet_six_9995 : ¬ IsLeast (ie2SwitchSet 6) 9995 := by
  intro h
  have hle := h.2 ⟨by decide, sigmaReal_six_examA4_9955_gt.2.2⟩
  omega

private lemma sigmaReal_six_9952_lt :
    sigmaReal 6 (5 * 9952 + 1) < sigmaReal 6 (2 * 9952 + 29999) := by
  have hA_eq : 5 * 9952 + 1 = 3 ^ 3 * 19 * 97 := by decide
  have hB_eq : 2 * 9952 + 29999 = 7 * 7129 := by decide
  have hA : sigmaReal (6 : ℝ) (5 * 9952 + 1) =
      (1 + (3 : ℝ) ^ 6 + (9 : ℝ) ^ 6 + (27 : ℝ) ^ 6) *
        (1 + (19 : ℝ) ^ 6) * (1 + (97 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hA_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime_pow_eq_geom_sum _ (by decide) 3,
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Real.rpow_natCast]
    norm_num
  have hB : sigmaReal (6 : ℝ) (2 * 9952 + 29999) =
      (1 + (7 : ℝ) ^ 6) * (1 + (7129 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hB_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ prime_7129]
    simp only [Real.rpow_natCast]
    norm_num
  rw [hA, hB]
  norm_num

private lemma sigmaReal_six_9953_lt :
    sigmaReal 6 (5 * 9953 + 1) < sigmaReal 6 (2 * 9953 + 29999) := by
  have hA_eq : 5 * 9953 + 1 = 2 * 149 * 167 := by decide
  have hB_eq : 2 * 9953 + 29999 = 3 ^ 2 * 5 * 1109 := by decide
  have hA : sigmaReal (6 : ℝ) (5 * 9953 + 1) =
      (1 + (2 : ℝ) ^ 6) * (1 + (149 : ℝ) ^ 6) * (1 + (167 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hA_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ prime_149,
      sigmaReal_prime _ prime_167]
    simp only [Real.rpow_natCast]
    norm_num
  have hB : sigmaReal (6 : ℝ) (2 * 9953 + 29999) =
      (1 + (3 : ℝ) ^ 6 + (9 : ℝ) ^ 6) * (1 + (5 : ℝ) ^ 6) * (1 + (1109 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hB_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime_pow_eq_geom_sum _ (by decide) 2,
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ prime_1109]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Real.rpow_natCast]
    norm_num
  rw [hA, hB]
  norm_num

private lemma sigmaReal_six_9954_lt :
    sigmaReal 6 (5 * 9954 + 1) < sigmaReal 6 (2 * 9954 + 29999) := by
  have hA_eq : 5 * 9954 + 1 = 71 * 701 := by decide
  have hB_eq : 2 * 9954 + 29999 = 11 * 13 * 349 := by decide
  have hA : sigmaReal (6 : ℝ) (5 * 9954 + 1) =
      (1 + (71 : ℝ) ^ 6) * (1 + (701 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hA_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ prime_701]
    simp only [Real.rpow_natCast]
    norm_num
  have hB : sigmaReal (6 : ℝ) (2 * 9954 + 29999) =
      (1 + (11 : ℝ) ^ 6) * (1 + (13 : ℝ) ^ 6) * (1 + (349 : ℝ) ^ 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, hB_eq,
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_mul_of_coprime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ (by decide),
      sigmaReal_prime _ prime_349]
    simp only [Real.rpow_natCast]
    norm_num
  rw [hA, hB]
  norm_num

/-- Exact repair at `s = 6`: the least positive integer `n` satisfying
`sigmaReal 6 (5 * n + 1) > sigmaReal 6 (2 * n + 29999)` is `9955`. -/
theorem isLeast_ie2SwitchSet_six_9955 : IsLeast (ie2SwitchSet 6) 9955 := by
  refine ⟨⟨by decide, sigmaReal_six_examA4_9955_gt.2.2⟩, ?_⟩
  intro n hn
  rw [mem_ie2SwitchSet_iff] at hn
  by_contra! hlt
  rcases le_or_gt n 9951 with hn_le | hn_gt
  · have hcross : (5 * n + 1) * (2 * 9951 + 29999) ≤ (5 * 9951 + 1) * (2 * n + 29999) := by
      nlinarith only [hn_le]
    have hB : (1017344 / 1000000 : ℝ) *
        (((5 * 9951 + 1 : ℕ) : ℝ) / ((2 * 9951 + 29999 : ℕ) : ℝ)) ^ (6 : ℝ) < 1 := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    have hlt_n := sigmaReal_lt_of_cross_le_of_bound (s := 6) (by norm_num)
      (by omega) (by omega) (by decide) hcross re_riemannZeta_six_lt.le hB
    exact absurd hn.2 hlt_n.not_gt
  · have hcases : n = 9952 ∨ n = 9953 ∨ n = 9954 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact absurd hn.2 sigmaReal_six_9952_lt.not_gt
    · exact absurd hn.2 sigmaReal_six_9953_lt.not_gt
    · exact absurd hn.2 sigmaReal_six_9954_lt.not_gt

end RepairAtSix

end Papers.arxiv_2110_00237
