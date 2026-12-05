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

/-!
# Large-Exponent Divisor Comparisons on Arithmetic Progressions: Case (IE1)

Formalizes Section 2.3 (`|s| > 1`, first case / (IE1)) of Prapanpong Pongsriiam,
*"Sums of divisors on arithmetic progressions"*, `arXiv:2110.00237v1` (`main.tex`, 2021-10-01),
lines 247–359.

## Main declarations

* `Papers.arxiv_2110_00237.exists_bounds_sigmaReal_div_of_one_lt_abs`: uniform positive
  constants $R, M > 0$ bounding $\sigma_s(an+b)/\sigma_s(cn+d)$ away from $0$ and $\infty$ when
  $|s| > 1$ and $a, c > 0$.
* `Papers.arxiv_2110_00237.exists_threshold_sigmaReal_gt_of_lt`,
  `Papers.arxiv_2110_00237.exists_threshold_sigmaReal_lt_of_lt`: eventual strict inequalities
  between $\sigma_s(an+b)$ and $\sigma_s(cn+d)$ for all $n \ge N$ and $s \ge s_0$ when
  $a > c > 0$ or $0 < a < c$.
* `Papers.arxiv_2110_00237.exists_s0_forall_ge_one_sigmaReal_gt`,
  `Papers.arxiv_2110_00237.exists_s0_forall_ge_one_sigmaReal_lt`: uniform $n \ge 1$ strict
  inequalities for $s \ge s_0$ under the additional monotonicity hypotheses $b \ge d$ (when
  $a > c > 0$) or $b \le d$ (when $0 < a < c$).
* `Papers.arxiv_2110_00237.forall_sigmaReal_lt_of_ad_gt_bc`,
  `Papers.arxiv_2110_00237.infinite_quadruples_sigmaReal_lt_of_ad_gt_bc`: explicit $s_0 > 1$
  criterion for $\sigma_s(an+b) < \sigma_s(cn+d)$ for all $n \ge 1$, $s \ge s_0$ when $ad > bc$,
  together with infinitely many quadruples $(a, b, c, d)$ for every $s_0 > 1$.
* `Papers.arxiv_2110_00237.forall_sigmaReal_lt_of_ad_lt_bc`,
  `Papers.arxiv_2110_00237.infinite_quadruples_sigmaReal_lt_of_ad_lt_bc`: explicit $s_0 > 1$
  criterion for $\sigma_s(an+b) < \sigma_s(cn+d)$ for all $n \ge 1$, $s \ge s_0$ when $ad < bc$
  and $a + b < c + d$, together with infinitely many quadruples $(a, b, c, d)$ for every
  $s_0 > 1$.

## Source correspondence

Formalizes `main.tex` (lines 247–359):
* Theorem 2.9: `Papers.arxiv_2110_00237.exists_bounds_sigmaReal_div_of_one_lt_abs`.
* Theorem 2.10: `Papers.arxiv_2110_00237.exists_threshold_sigmaReal_gt_of_lt`,
  `Papers.arxiv_2110_00237.exists_threshold_sigmaReal_lt_of_lt`.
* Theorem 2.11: `Papers.arxiv_2110_00237.exists_s0_forall_ge_one_sigmaReal_gt`,
  `Papers.arxiv_2110_00237.exists_s0_forall_ge_one_sigmaReal_lt`.
* Theorem 2.12: `Papers.arxiv_2110_00237.forall_sigmaReal_lt_of_ad_gt_bc`,
  `Papers.arxiv_2110_00237.infinite_quadruples_sigmaReal_lt_of_ad_gt_bc`.
* Theorem 2.13: `Papers.arxiv_2110_00237.forall_sigmaReal_lt_of_ad_lt_bc`,
  `Papers.arxiv_2110_00237.infinite_quadruples_sigmaReal_lt_of_ad_lt_bc`.
-/

public section

namespace Papers.arxiv_2110_00237

open ArithmeticFunction

/-! ### Uniform Ratio Bounds for |s| > 1 -/

/-- For every real `s` with `1 < |s|` and integers `a, b, c, d : ℕ` with `0 < a` and `0 < c`,
there exist positive real numbers `R` and `M` such that for all `n ≥ 1`,
`R ^ |s| / (riemannZeta ((|s| : ℝ) : ℂ)).re ≤ sigmaReal s (a * n + b) / sigmaReal s (c * n + d)`
and
`sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤ (riemannZeta ((|s| : ℝ) : ℂ)).re * M ^ |s|`. -/
theorem exists_bounds_sigmaReal_div_of_one_lt_abs {s : ℝ} (hs : 1 < |s|)
    (a b c d : ℕ) (ha : 0 < a) (hc : 0 < c) :
    ∃ R > (0 : ℝ), ∃ M > (0 : ℝ), ∀ n : ℕ, 1 ≤ n →
      R ^ |s| / (riemannZeta ((|s| : ℝ) : ℂ)).re ≤
          sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ∧
        sigmaReal s (a * n + b) / sigmaReal s (c * n + d) ≤
          (riemannZeta ((|s| : ℝ) : ℂ)).re * M ^ |s| := by
  let R : ℝ := min 1 ((a : ℝ) / ((c : ℝ) + d))
  let M : ℝ := max 1 (((a : ℝ) + b) / (c : ℝ))
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hcd_pos : (0 : ℝ) < (c : ℝ) + d := by positivity
  have hR_pos : 0 < R := lt_min zero_lt_one (div_pos ha_pos hcd_pos)
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hR_le_one : R ≤ 1 := min_le_left _ _
  have hone_le_M : 1 ≤ M := le_max_left _ _
  have hζ_gt : 1 < (riemannZeta ((|s| : ℝ) : ℂ)).re := Real.one_lt_re_riemannZeta hs
  have hζ_pos : 0 < (riemannZeta ((|s| : ℝ) : ℂ)).re := zero_lt_one.trans hζ_gt
  refine ⟨R, hR_pos, M, hM_pos, fun n hn ↦ ?_⟩
  have hanb_ne : a * n + b ≠ 0 := (Nat.add_pos_left (Nat.mul_pos ha hn) b).ne'
  have hcnd_ne : c * n + d ≠ 0 := (Nat.add_pos_left (Nat.mul_pos hc hn) d).ne'
  have hA_pos : (0 : ℝ) < ((a * n + b : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hanb_ne)
  have hC_pos : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
  have hσC_pos : 0 < sigmaReal s (c * n + d) := sigmaReal_pos s hcnd_ne
  have hR_le_ratio : R ≤ ((a * n + b : ℕ) : ℝ) / ((c * n + d : ℕ) : ℝ) := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ hcd_pos hC_pos]
    have hnat : a * (c * n + d) ≤ (a * n + b) * (c + d) := by
      calc a * (c * n + d) = a * c * n + a * d := by ring
        _ ≤ a * c * n + a * (d * n) := by gcongr; exact Nat.le_mul_of_pos_right d hn
        _ = a * n * (c + d) := by ring
        _ ≤ (a * n + b) * (c + d) := by gcongr; omega
    exact_mod_cast hnat
  have hratio_le_M : ((a * n + b : ℕ) : ℝ) / ((c * n + d : ℕ) : ℝ) ≤ M := by
    refine le_trans ?_ (le_max_right _ _)
    rw [div_le_div_iff₀ hC_pos hc_pos]
    have hnat : (a * n + b) * c ≤ (a + b) * (c * n + d) := by
      calc (a * n + b) * c = a * c * n + b * c := by ring
        _ ≤ a * c * n + (b * n) * c := by gcongr; exact Nat.le_mul_of_pos_right b hn
        _ = (a + b) * (c * n) := by ring
        _ ≤ (a + b) * (c * n + d) := by gcongr; omega
    exact_mod_cast hnat
  rcases le_or_gt 0 s with hs0 | hs0
  · have h_abs : |s| = s := abs_of_nonneg hs0
    have hs1 : 1 < s := h_abs ▸ hs
    rw [h_abs]
    have hA_rpow_pos : 0 < ((a * n + b : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hA_pos s
    have hC_rpow_pos : 0 < ((c * n + d : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hC_pos s
    have hσA_ge : ((a * n + b : ℕ) : ℝ) ^ s ≤ sigmaReal s (a * n + b) := by
      have h := one_le_sigmaReal_div_rpow s hanb_ne
      rw [le_div_iff₀ hA_rpow_pos, one_mul] at h
      exact h
    have hσA_le : sigmaReal s (a * n + b) ≤
        (riemannZeta (s : ℂ)).re * ((a * n + b : ℕ) : ℝ) ^ s :=
      (div_le_iff₀ hA_rpow_pos).mp (sigmaReal_div_rpow_le_re_riemannZeta hs1 hanb_ne)
    have hσC_ge : ((c * n + d : ℕ) : ℝ) ^ s ≤ sigmaReal s (c * n + d) := by
      have h := one_le_sigmaReal_div_rpow s hcnd_ne
      rw [le_div_iff₀ hC_rpow_pos, one_mul] at h
      exact h
    have hσC_le : sigmaReal s (c * n + d) ≤
        (riemannZeta (s : ℂ)).re * ((c * n + d : ℕ) : ℝ) ^ s :=
      (div_le_iff₀ hC_rpow_pos).mp (sigmaReal_div_rpow_le_re_riemannZeta hs1 hcnd_ne)
    have hR_rpow : R ^ s * ((c * n + d : ℕ) : ℝ) ^ s ≤ ((a * n + b : ℕ) : ℝ) ^ s := by
      have hpow := Real.rpow_le_rpow hR_pos.le hR_le_ratio hs0
      rw [Real.div_rpow hA_pos.le hC_pos.le] at hpow
      exact (le_div_iff₀ hC_rpow_pos).mp hpow
    have hM_rpow : ((a * n + b : ℕ) : ℝ) ^ s ≤ M ^ s * ((c * n + d : ℕ) : ℝ) ^ s := by
      have hpow := Real.rpow_le_rpow (div_nonneg hA_pos.le hC_pos.le) hratio_le_M hs0
      rw [Real.div_rpow hA_pos.le hC_pos.le] at hpow
      exact (div_le_iff₀ hC_rpow_pos).mp hpow
    have hζ_s_pos : 0 < (riemannZeta (s : ℂ)).re := h_abs ▸ hζ_pos
    constructor
    · rw [div_le_div_iff₀ hζ_s_pos hσC_pos]
      calc R ^ s * sigmaReal s (c * n + d)
          ≤ R ^ s * ((riemannZeta (s : ℂ)).re * ((c * n + d : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hσC_le (Real.rpow_nonneg hR_pos.le s)
        _ = (riemannZeta (s : ℂ)).re * (R ^ s * ((c * n + d : ℕ) : ℝ) ^ s) := by ring
        _ ≤ (riemannZeta (s : ℂ)).re * ((a * n + b : ℕ) : ℝ) ^ s :=
            mul_le_mul_of_nonneg_left hR_rpow hζ_s_pos.le
        _ ≤ (riemannZeta (s : ℂ)).re * sigmaReal s (a * n + b) :=
            mul_le_mul_of_nonneg_left hσA_ge hζ_s_pos.le
        _ = sigmaReal s (a * n + b) * (riemannZeta (s : ℂ)).re := mul_comm _ _
    · rw [div_le_iff₀ hσC_pos]
      calc sigmaReal s (a * n + b)
          ≤ (riemannZeta (s : ℂ)).re * ((a * n + b : ℕ) : ℝ) ^ s := hσA_le
        _ ≤ (riemannZeta (s : ℂ)).re * (M ^ s * ((c * n + d : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left hM_rpow hζ_s_pos.le
        _ = (riemannZeta (s : ℂ)).re * M ^ s * ((c * n + d : ℕ) : ℝ) ^ s := by ring
        _ ≤ (riemannZeta (s : ℂ)).re * M ^ s * sigmaReal s (c * n + d) :=
            mul_le_mul_of_nonneg_left hσC_ge
              (mul_nonneg hζ_s_pos.le (Real.rpow_nonneg hM_pos.le s))
  · have h_abs : |s| = -s := abs_of_neg hs0
    have hr1 : 1 < |s| := hs
    have hs_neg : s = -|s| := by linarith
    have hσA_ge : 1 ≤ sigmaReal s (a * n + b) := one_le_sigmaReal s hanb_ne
    have hσC_ge : 1 ≤ sigmaReal s (c * n + d) := one_le_sigmaReal s hcnd_ne
    have hσA_le : sigmaReal s (a * n + b) ≤ (riemannZeta ((|s| : ℝ) : ℂ)).re := by
      conv_lhs => rw [hs_neg]
      exact sigmaReal_neg_le_re_riemannZeta hr1 (a * n + b)
    have hσC_le : sigmaReal s (c * n + d) ≤ (riemannZeta ((|s| : ℝ) : ℂ)).re := by
      conv_lhs => rw [hs_neg]
      exact sigmaReal_neg_le_re_riemannZeta hr1 (c * n + d)
    have hR_pow_le : R ^ |s| ≤ 1 :=
      (Real.rpow_le_rpow hR_pos.le hR_le_one (abs_nonneg s)).trans_eq (Real.one_rpow |s|)
    have hone_le_M_pow : 1 ≤ M ^ |s| :=
      (Real.one_rpow |s|).symm.trans_le (Real.rpow_le_rpow zero_le_one hone_le_M (abs_nonneg s))
    constructor
    · rw [div_le_div_iff₀ hζ_pos hσC_pos]
      calc R ^ |s| * sigmaReal s (c * n + d)
          ≤ 1 * (riemannZeta ((|s| : ℝ) : ℂ)).re :=
            mul_le_mul hR_pow_le hσC_le hσC_pos.le zero_le_one
        _ ≤ sigmaReal s (a * n + b) * (riemannZeta ((|s| : ℝ) : ℂ)).re := by
            rw [one_mul]
            exact le_mul_of_one_le_left hζ_pos.le hσA_ge
    · rw [div_le_iff₀ hσC_pos]
      calc sigmaReal s (a * n + b)
          ≤ (riemannZeta ((|s| : ℝ) : ℂ)).re := hσA_le
        _ = (riemannZeta ((|s| : ℝ) : ℂ)).re * 1 * 1 := by ring
        _ ≤ (riemannZeta ((|s| : ℝ) : ℂ)).re * M ^ |s| * sigmaReal s (c * n + d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hone_le_M_pow hζ_pos.le)
              hσC_ge zero_le_one (mul_nonneg hζ_pos.le (Real.rpow_nonneg hM_pos.le |s|))

/-! ### Threshold Comparisons for Large Exponents -/

private lemma exists_s0_sigmaReal_gt_of_eventually_gt {a b c d : ℕ} (hc : 0 < c)
    {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε)
    (hgt : ∀ n : ℕ, N ≤ n →
      (1 + ε) * ((c * n + d : ℕ) : ℝ) < ((a * n + b : ℕ) : ℝ)) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ n, N ≤ n →
      sigmaReal s (a * n + b) > sigmaReal s (c * n + d) := by
  have htend := Real.tendsto_re_riemannZeta_atTop.eventually
    (eventually_lt_nhds (by linarith : (1 : ℝ) < 1 + ε))
  obtain ⟨s₁, hs₁⟩ := Filter.eventually_atTop.mp htend
  refine ⟨max 2 s₁, by linarith [le_max_left (2 : ℝ) s₁], fun s hs n hn ↦ ?_⟩
  have hs1 : 1 < s := by linarith [le_max_left (2 : ℝ) s₁]
  have hζ_lt : (riemannZeta (s : ℂ)).re < 1 + ε := hs₁ s ((le_max_right (2 : ℝ) s₁).trans hs)
  have h1ε_le : 1 + ε ≤ (1 + ε) ^ s := by
    calc 1 + ε = (1 + ε) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 + ε) ^ s := Real.rpow_le_rpow_of_exponent_le (by linarith) hs1.le
  have hζ_pow : (riemannZeta (s : ℂ)).re < (1 + ε) ^ s := hζ_lt.trans_le h1ε_le
  have hcnd_ne : c * n + d ≠ 0 := (Nat.add_pos_left (Nat.mul_pos hc (hN.trans hn)) d).ne'
  have hcnd_pos : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
  have hlt_main := hgt n hn
  have hanb_pos : (0 : ℝ) < ((a * n + b : ℕ) : ℝ) :=
    lt_trans (mul_pos (by linarith) hcnd_pos) hlt_main
  have hanb_ne : a * n + b ≠ 0 := (Nat.cast_pos.mp hanb_pos).ne'
  have hpow_lt : (1 + ε) ^ s * ((c * n + d : ℕ) : ℝ) ^ s < ((a * n + b : ℕ) : ℝ) ^ s := by
    rw [← Real.mul_rpow (by linarith) hcnd_pos.le]
    exact Real.rpow_lt_rpow (mul_nonneg (by linarith) hcnd_pos.le) hlt_main (by linarith)
  have hσ_upper : sigmaReal s (c * n + d) ≤
      (riemannZeta (s : ℂ)).re * ((c * n + d : ℕ) : ℝ) ^ s :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hcnd_pos s)).mp
      (sigmaReal_div_rpow_le_re_riemannZeta hs1 hcnd_ne)
  have hσ_lower : ((a * n + b : ℕ) : ℝ) ^ s ≤ sigmaReal s (a * n + b) := by
    have h := one_le_sigmaReal_div_rpow s hanb_ne
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hanb_pos s), one_mul] at h
    exact h
  have hCpow_pos : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) ^ s := Real.rpow_pos_of_pos hcnd_pos s
  calc sigmaReal s (c * n + d)
      ≤ (riemannZeta (s : ℂ)).re * ((c * n + d : ℕ) : ℝ) ^ s := hσ_upper
    _ < (1 + ε) ^ s * ((c * n + d : ℕ) : ℝ) ^ s := mul_lt_mul_of_pos_right hζ_pow hCpow_pos
    _ < ((a * n + b : ℕ) : ℝ) ^ s := hpow_lt
    _ ≤ sigmaReal s (a * n + b) := hσ_lower

/-- If `0 < c < a`, then there exist `N ≥ 1` and `s₀ > 1` such that
`sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ N`. -/
theorem exists_threshold_sigmaReal_gt_of_lt (a b c d : ℕ) (hc : 0 < c) (hca : c < a) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ n, N ≤ n →
      sigmaReal s (a * n + b) > sigmaReal s (c * n + d) := by
  let ε : ℝ := ((a : ℝ) / (c : ℝ) - 1) / 2
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hca_real : (c : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hca
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine div_pos (sub_pos.mpr ?_) zero_lt_two
    rw [one_lt_div hc_pos]
    linarith
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ((1 + ε) * (d : ℝ)))
  refine ⟨max 1 N₀, le_max_left _ _, exists_s0_sigmaReal_gt_of_eventually_gt hc
    (le_max_left 1 N₀) hε_pos fun n hn ↦ ?_⟩
  have hn_gt : 2 * ((1 + ε) * (d : ℝ)) < (n : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr ((le_max_right 1 N₀).trans hn))
  have hslope : (1 + ε) * (c : ℝ) = ((a : ℝ) + (c : ℝ)) / 2 := by
    dsimp [ε]
    field_simp
    ring
  have hcoeff : (1 : ℝ) / 2 ≤ (a : ℝ) - (1 + ε) * (c : ℝ) := by
    rw [hslope]
    linarith
  have hmul : (1 + ε) * (d : ℝ) < ((a : ℝ) - (1 + ε) * (c : ℝ)) * (n : ℝ) := by
    have h1 : (1 + ε) * (d : ℝ) < (1 / 2) * (n : ℝ) := by linarith
    have h2 : (1 / 2) * (n : ℝ) ≤ ((a : ℝ) - (1 + ε) * (c : ℝ)) * (n : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    exact h1.trans_le h2
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) b]

/-- If `0 < a < c`, then there exist `N ≥ 1` and `s₀ > 1` such that
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ N`. -/
theorem exists_threshold_sigmaReal_lt_of_lt (a b c d : ℕ) (ha : 0 < a) (hac : a < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ n, N ≤ n →
      sigmaReal s (a * n + b) < sigmaReal s (c * n + d) :=
  exists_threshold_sigmaReal_gt_of_lt c d a b ha hac

/-- If `0 < c < a` and `d ≤ b`, then there exists `s₀ > 1` such that
`sigmaReal s (a * n + b) > sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ 1`. -/
theorem exists_s0_forall_ge_one_sigmaReal_gt (a b c d : ℕ) (hc : 0 < c) (hca : c < a)
    (hdb : d ≤ b) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ n, 1 ≤ n →
      sigmaReal s (a * n + b) > sigmaReal s (c * n + d) := by
  let ε : ℝ := 1 / (2 * ((c : ℝ) + (d : ℝ)))
  have hcd_pos : (0 : ℝ) < (c : ℝ) + (d : ℝ) := by
    have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hε_pos : 0 < ε := by positivity
  refine exists_s0_sigmaReal_gt_of_eventually_gt hc le_rfl hε_pos fun n hn ↦ ?_
  have hca_real : (c : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hca
  have hdb_real : (d : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hdb
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hε_cd : ε * ((c : ℝ) + (d : ℝ)) = 1 / 2 := by
    dsimp [ε]
    field_simp
  have hε_c : ε * (c : ℝ) ≤ 1 / 2 := by
    calc ε * (c : ℝ) ≤ ε * ((c : ℝ) + (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg d)) hε_pos.le
      _ = 1 / 2 := hε_cd
  have hεc_pos : 0 < ε * (c : ℝ) := mul_pos hε_pos (Nat.cast_pos.mpr hc)
  have hεd_lt : ε * (d : ℝ) < 1 / 2 := by linarith
  have hslope : 1 / 2 ≤ (a : ℝ) - (c : ℝ) - ε * (c : ℝ) := by linarith
  have hterm : 1 / 2 ≤ ((a : ℝ) - (c : ℝ) - ε * (c : ℝ)) * (n : ℝ) := by
    calc (1 : ℝ) / 2 ≤ (a : ℝ) - (c : ℝ) - ε * (c : ℝ) := hslope
      _ = ((a : ℝ) - (c : ℝ) - ε * (c : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((a : ℝ) - (c : ℝ) - ε * (c : ℝ)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_left hn_real (by linarith)
  have hmul_sub :
      (1 + ε) * ((c : ℝ) * (n : ℝ) + (d : ℝ)) < (a : ℝ) * (n : ℝ) + (b : ℝ) := by
    have hsplit : (a : ℝ) * (n : ℝ) + (b : ℝ) - (1 + ε) * ((c : ℝ) * (n : ℝ) + (d : ℝ)) =
        ((a : ℝ) - (c : ℝ) - ε * (c : ℝ)) * (n : ℝ) + ((b : ℝ) - (d : ℝ)) - ε * (d : ℝ) := by
      ring
    linarith
  exact_mod_cast hmul_sub

/-- If `0 < a < c` and `b ≤ d`, then there exists `s₀ > 1` such that
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ 1`. -/
theorem exists_s0_forall_ge_one_sigmaReal_lt (a b c d : ℕ) (ha : 0 < a) (hac : a < c)
    (hbd : b ≤ d) :
    ∃ s₀ : ℝ, 1 < s₀ ∧ ∀ s, s₀ ≤ s → ∀ n, 1 ≤ n →
      sigmaReal s (a * n + b) < sigmaReal s (c * n + d) :=
  exists_s0_forall_ge_one_sigmaReal_gt c d a b ha hac hbd

/-! ### Explicit `s₀ > 1` Criteria and Infinite Families for (IE1) -/

private lemma re_riemannZeta_mul_rpow_lt_one {s₀ x : ℝ} (hs₀ : 1 < s₀) (hx0 : 0 < x)
    (hx1 : x < 1) (hcrit : x ^ s₀ * (riemannZeta (s₀ : ℂ)).re < 1 ∨ x < 1 - 1 / s₀) :
    (riemannZeta (s₀ : ℂ)).re * x ^ s₀ < 1 := by
  rcases hcrit with h | h
  · linarith
  · have hζ : (riemannZeta (s₀ : ℂ)).re ≤ s₀ / (s₀ - 1) :=
      Real.re_riemannZeta_le_div_sub_one hs₀
    have hx_pow : x ^ s₀ ≤ x := by
      calc x ^ s₀ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hs₀.le
        _ = x := Real.rpow_one x
    have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀
    have hs₀_sub : 0 < s₀ - 1 := sub_pos.mpr hs₀
    have hmul_lt : s₀ / (s₀ - 1) * x < 1 := by
      have h1 : x < (s₀ - 1) / s₀ := by
        calc x < 1 - 1 / s₀ := h
          _ = (s₀ - 1) / s₀ := by field_simp
      have heq : s₀ / (s₀ - 1) * ((s₀ - 1) / s₀) = 1 := by field_simp
      calc s₀ / (s₀ - 1) * x < s₀ / (s₀ - 1) * ((s₀ - 1) / s₀) :=
            mul_lt_mul_of_pos_left h1 (div_pos hs₀_pos hs₀_sub)
        _ = 1 := heq
    calc (riemannZeta (s₀ : ℂ)).re * x ^ s₀
        ≤ s₀ / (s₀ - 1) * x :=
          mul_le_mul hζ hx_pow (Real.rpow_nonneg hx0.le s₀) (div_pos hs₀_pos hs₀_sub).le
      _ < 1 := hmul_lt

private lemma sigmaReal_lt_of_div_le_of_zeta_mul_rpow_lt_one {s₀ s : ℝ} {m k : ℕ}
    (hs₀ : 1 < s₀) (hs : s₀ ≤ s) (hm : m ≠ 0) (hk : k ≠ 0) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) (hrx : (m : ℝ) / (k : ℝ) ≤ x)
    (hzeta : (riemannZeta (s₀ : ℂ)).re * x ^ s₀ < 1) :
    sigmaReal s m < sigmaReal s k := by
  have hs1 : 1 < s := hs₀.trans_le hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hζ_anti : (riemannZeta (s : ℂ)).re ≤ (riemannZeta (s₀ : ℂ)).re := by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact le_rfl
    · exact (Real.strictAntiOn_re_riemannZeta hs₀ hs1 hlt).le
  have hx_pow_anti : x ^ s ≤ x ^ s₀ := Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hs
  have hmk_pow : ((m : ℝ) / (k : ℝ)) ^ s ≤ x ^ s :=
    Real.rpow_le_rpow (div_nonneg hm_pos.le hk_pos.le) hrx (zero_lt_one.trans hs1).le
  have hσm : sigmaReal s m ≤ (riemannZeta (s : ℂ)).re * (m : ℝ) ^ s :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hm_pos s)).mp
      (sigmaReal_div_rpow_le_re_riemannZeta hs1 hm)
  have hσk : (k : ℝ) ^ s ≤ sigmaReal s k := by
    have h := one_le_sigmaReal_div_rpow s hk
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hk_pos s), one_mul] at h
    exact h
  have hmk_rpow : (m : ℝ) ^ s ≤ x ^ s * (k : ℝ) ^ s := by
    rw [Real.div_rpow hm_pos.le hk_pos.le] at hmk_pow
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hk_pos s)).mp hmk_pow
  have hζ_pos : 0 < (riemannZeta (s : ℂ)).re := zero_lt_one.trans (Real.one_lt_re_riemannZeta hs1)
  have hk_rpow_pos : 0 < (k : ℝ) ^ s := Real.rpow_pos_of_pos hk_pos s
  have hprod_lt : (riemannZeta (s : ℂ)).re * x ^ s < 1 := by
    calc (riemannZeta (s : ℂ)).re * x ^ s
        ≤ (riemannZeta (s₀ : ℂ)).re * x ^ s₀ :=
          mul_le_mul hζ_anti hx_pow_anti (Real.rpow_nonneg hx0.le s)
            (zero_lt_one.trans (Real.one_lt_re_riemannZeta hs₀)).le
      _ < 1 := hzeta
  calc sigmaReal s m
      ≤ (riemannZeta (s : ℂ)).re * (m : ℝ) ^ s := hσm
    _ ≤ (riemannZeta (s : ℂ)).re * (x ^ s * (k : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_left hmk_rpow hζ_pos.le
    _ = (riemannZeta (s : ℂ)).re * x ^ s * (k : ℝ) ^ s := by ring
    _ < 1 * (k : ℝ) ^ s := mul_lt_mul_of_pos_right hprod_lt hk_rpow_pos
    _ = (k : ℝ) ^ s := one_mul _
    _ ≤ sigmaReal s k := hσk

/-- Under `1 < s₀`, `0 < a`, `0 < c`, `a * d ≠ b * c`, and `b * c < a * d`, if either
`a ^ s₀ * (riemannZeta (s₀ : ℂ)).re < c ^ s₀` or `1 ≤ a ∧ a < c * (1 - 1 / s₀)`, then
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `n ≥ 1` and `s ≥ s₀`. -/
theorem forall_sigmaReal_lt_of_ad_gt_bc {s₀ : ℝ} (hs₀ : 1 < s₀) {a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) (hdet : b * c < a * d)
    (hcrit : (a : ℝ) ^ s₀ * (riemannZeta (s₀ : ℂ)).re < (c : ℝ) ^ s₀ ∨
      (1 ≤ a ∧ (a : ℝ) < (c : ℝ) * (1 - 1 / s₀))) :
    ∀ n, 1 ≤ n → ∀ s, s₀ ≤ s → sigmaReal s (a * n + b) < sigmaReal s (c * n + d) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hx_pos : (0 : ℝ) < (a : ℝ) / (c : ℝ) := div_pos ha_pos hc_pos
  have hac_lt : (a : ℝ) < (c : ℝ) := by
    rcases hcrit with h | ⟨_, h⟩
    · have hζ_gt : 1 < (riemannZeta (s₀ : ℂ)).re := Real.one_lt_re_riemannZeta hs₀
      have hpow_lt : (a : ℝ) ^ s₀ < (c : ℝ) ^ s₀ := by
        calc (a : ℝ) ^ s₀
            < (a : ℝ) ^ s₀ * (riemannZeta (s₀ : ℂ)).re :=
              lt_mul_of_one_lt_right (Real.rpow_pos_of_pos ha_pos s₀) hζ_gt
          _ < (c : ℝ) ^ s₀ := h
      exact (Real.rpow_lt_rpow_iff ha_pos.le hc_pos.le (zero_lt_one.trans hs₀)).mp hpow_lt
    · have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀
      have hsub_lt : 1 - 1 / s₀ < 1 := by linarith [div_pos zero_lt_one hs₀_pos]
      exact h.trans (mul_lt_of_lt_one_right hc_pos hsub_lt)
  have hx_lt_one : (a : ℝ) / (c : ℝ) < 1 := (div_lt_one hc_pos).mpr hac_lt
  have hcrit_x : ((a : ℝ) / (c : ℝ)) ^ s₀ * (riemannZeta (s₀ : ℂ)).re < 1 ∨
      (a : ℝ) / (c : ℝ) < 1 - 1 / s₀ := by
    rcases hcrit with h | ⟨_, h⟩
    · left
      rw [Real.div_rpow ha_pos.le hc_pos.le, div_mul_eq_mul_div, div_lt_one
        (Real.rpow_pos_of_pos hc_pos s₀)]
      exact h
    · right
      exact (div_lt_iff₀ hc_pos).mpr (by linarith)
  have hzeta : (riemannZeta (s₀ : ℂ)).re * ((a : ℝ) / (c : ℝ)) ^ s₀ < 1 :=
    re_riemannZeta_mul_rpow_lt_one hs₀ hx_pos hx_lt_one hcrit_x
  have hdet_lt : b * c < a * d := lt_of_le_of_ne hdet.le hne.symm
  intro n hn s hs
  have hanb_ne : a * n + b ≠ 0 := (Nat.add_pos_left (Nat.mul_pos ha hn) b).ne'
  have hcnd_ne : c * n + d ≠ 0 := (Nat.add_pos_left (Nat.mul_pos hc hn) d).ne'
  have hcnd_pos : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
  have hratio_le : ((a * n + b : ℕ) : ℝ) / ((c * n + d : ℕ) : ℝ) ≤ (a : ℝ) / (c : ℝ) := by
    rw [div_le_div_iff₀ hcnd_pos hc_pos]
    have hdet_real : (b : ℝ) * (c : ℝ) ≤ (a : ℝ) * (d : ℝ) := by exact_mod_cast hdet_lt.le
    push_cast
    linarith
  exact sigmaReal_lt_of_div_le_of_zeta_mul_rpow_lt_one hs₀ hs hanb_ne hcnd_ne
    hx_pos hx_lt_one.le hratio_le hzeta

/-- For every `s₀ > 1`, there are infinitely many quadruples `(a, b, c, d)` with `0 < a < c`,
`b * c < a * d`, and `sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `s ≥ s₀` and
`n ≥ 1`. -/
theorem infinite_quadruples_sigmaReal_lt_of_ad_gt_bc (s₀ : ℝ) (hs₀ : 1 < s₀) :
    Set.Infinite {q : ℕ × ℕ × ℕ × ℕ |
      0 < q.1 ∧ q.1 < q.2.2.1 ∧ q.2.1 * q.2.2.1 < q.1 * q.2.2.2 ∧
        ∀ s, s₀ ≤ s → ∀ n, 1 ≤ n →
          sigmaReal s (q.1 * n + q.2.1) < sigmaReal s (q.2.2.1 * n + q.2.2.2)} := by
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀
  have h1s_pos : 0 < 1 - 1 / s₀ := by
    rw [sub_pos, div_lt_one hs₀_pos]
    exact hs₀
  obtain ⟨c₀, hc₀⟩ := exists_nat_gt (1 / (1 - 1 / s₀))
  have hc₀_gt_one : 1 < c₀ := by
    have h1 : 1 - 1 / s₀ < 1 := by linarith [div_pos zero_lt_one hs₀_pos]
    have h2 : 1 < 1 / (1 - 1 / s₀) := (one_lt_div h1s_pos).mpr h1
    exact_mod_cast h2.trans hc₀
  have hc₀_crit : (1 : ℝ) < (c₀ : ℝ) * (1 - 1 / s₀) := (div_lt_iff₀ h1s_pos).mp hc₀
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun k ↦ (1, 1, c₀, c₀ + k + 1)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hd := congrArg (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.2) h
    dsimp [f] at hd
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  dsimp only [f]
  have hdet : 1 * c₀ < 1 * (c₀ + k + 1) := by omega
  have hne : 1 * (c₀ + k + 1) ≠ 1 * c₀ := by omega
  refine ⟨zero_lt_one, hc₀_gt_one, hdet, fun s hs n hn ↦ ?_⟩
  exact forall_sigmaReal_lt_of_ad_gt_bc hs₀ zero_lt_one (by omega) hne hdet
    (Or.inr ⟨le_rfl, by exact_mod_cast hc₀_crit⟩) n hn s hs

/-- Under `1 < s₀`, `0 < a`, `0 < c`, `a * d ≠ b * c`, `a * d < b * c`, and `a + b < c + d`, if
either `(a + b) ^ s₀ * (riemannZeta (s₀ : ℂ)).re < (c + d) ^ s₀` or
`a + b < (c + d) * (1 - 1 / s₀)`, then `sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for
all `n ≥ 1` and `s ≥ s₀`. -/
theorem forall_sigmaReal_lt_of_ad_lt_bc {s₀ : ℝ} (hs₀ : 1 < s₀) {a b c d : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hne : a * d ≠ b * c) (hdet : a * d < b * c)
    (hsum : a + b < c + d)
    (hcrit : ((a + b : ℕ) : ℝ) ^ s₀ * (riemannZeta (s₀ : ℂ)).re < ((c + d : ℕ) : ℝ) ^ s₀ ∨
      ((a + b : ℕ) : ℝ) < ((c + d : ℕ) : ℝ) * (1 - 1 / s₀)) :
    ∀ n, 1 ≤ n → ∀ s, s₀ ≤ s → sigmaReal s (a * n + b) < sigmaReal s (c * n + d) := by
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_left ha b)
  have hcd_pos : (0 : ℝ) < ((c + d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_left hc d)
  have hx_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ) := div_pos hab_pos hcd_pos
  have hx_lt_one : ((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ) < 1 :=
    (div_lt_one hcd_pos).mpr (Nat.cast_lt.mpr hsum)
  have hcrit_x : (((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ)) ^ s₀ * (riemannZeta (s₀ : ℂ)).re < 1 ∨
      ((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ) < 1 - 1 / s₀ := by
    rcases hcrit with h | h
    · left
      rw [Real.div_rpow hab_pos.le hcd_pos.le, div_mul_eq_mul_div,
        div_lt_one (Real.rpow_pos_of_pos hcd_pos s₀)]
      exact h
    · right
      exact (div_lt_iff₀ hcd_pos).mpr (by linarith)
  have hzeta : (riemannZeta (s₀ : ℂ)).re *
      (((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ)) ^ s₀ < 1 :=
    re_riemannZeta_mul_rpow_lt_one hs₀ hx_pos hx_lt_one hcrit_x
  have hdet_lt : a * d < b * c := lt_of_le_of_ne hdet.le hne
  intro n hn s hs
  have hanb_ne : a * n + b ≠ 0 := (Nat.add_pos_left (Nat.mul_pos ha hn) b).ne'
  have hcnd_ne : c * n + d ≠ 0 := (Nat.add_pos_left (Nat.mul_pos hc hn) d).ne'
  have hcnd_pos : (0 : ℝ) < ((c * n + d : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcnd_ne)
  have hratio_le : ((a * n + b : ℕ) : ℝ) / ((c * n + d : ℕ) : ℝ) ≤
      ((a + b : ℕ) : ℝ) / ((c + d : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hcnd_pos hcd_pos]
    have hdet_real : (a : ℝ) * (d : ℝ) < (b : ℝ) * (c : ℝ) := by exact_mod_cast hdet_lt
    have hn_real : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hprod : 0 ≤ ((b : ℝ) * (c : ℝ) - (a : ℝ) * (d : ℝ)) * ((n : ℝ) - 1) :=
      mul_nonneg (sub_nonneg.mpr hdet_real.le) (sub_nonneg.mpr hn_real)
    push_cast
    linarith
  exact sigmaReal_lt_of_div_le_of_zeta_mul_rpow_lt_one hs₀ hs hanb_ne hcnd_ne
    hx_pos hx_lt_one.le hratio_le hzeta

/-- For every `s₀ > 1`, there are infinitely many quadruples `(a, b, c, d)` with `0 < a`, `0 < c`,
`a * d ≠ b * c`, `a * d < b * c`, `a + b < c + d`, and
`sigmaReal s (a * n + b) < sigmaReal s (c * n + d)` for all `s ≥ s₀` and `n ≥ 1`. -/
theorem infinite_quadruples_sigmaReal_lt_of_ad_lt_bc (s₀ : ℝ) (hs₀ : 1 < s₀) :
    Set.Infinite {q : ℕ × ℕ × ℕ × ℕ |
      0 < q.1 ∧ 0 < q.2.2.1 ∧ q.1 * q.2.2.2 ≠ q.2.1 * q.2.2.1 ∧
        q.1 * q.2.2.2 < q.2.1 * q.2.2.1 ∧ q.1 + q.2.1 < q.2.2.1 + q.2.2.2 ∧
        ∀ s, s₀ ≤ s → ∀ n, 1 ≤ n →
          sigmaReal s (q.1 * n + q.2.1) < sigmaReal s (q.2.2.1 * n + q.2.2.2)} := by
  have hs₀_pos : 0 < s₀ := zero_lt_one.trans hs₀
  have h1s_pos : 0 < 1 - 1 / s₀ := by
    rw [sub_pos, div_lt_one hs₀_pos]
    exact hs₀
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / (1 - 1 / s₀))
  have hM_ge : 4 ≤ M := by
    have h1 : 1 - 1 / s₀ < 1 := by linarith [div_pos zero_lt_one hs₀_pos]
    have h3 : (3 : ℝ) < 3 / (1 - 1 / s₀) := (lt_div_iff₀ h1s_pos).mpr (by linarith)
    have hM_gt3 : (3 : ℝ) < (M : ℝ) := h3.trans hM
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hM_gt3 : 3 < M)
  let f : ℕ → ℕ × ℕ × ℕ × ℕ := fun k ↦ (1, 2, M + k, 1)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hc := congrArg (fun q : ℕ × ℕ × ℕ × ℕ ↦ q.2.2.1) h
    dsimp [f] at hc
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  have hc_pos : 0 < M + k := by omega
  have hne : 1 * 1 ≠ 2 * (M + k) := by omega
  have hdet : 1 * 1 < 2 * (M + k) := by omega
  have hsum : 1 + 2 < (M + k) + 1 := by omega
  have hcrit : (((1 + 2 : ℕ) : ℝ)) < (((M + k) + 1 : ℕ) : ℝ) * (1 - 1 / s₀) := by
    have hM_crit : (3 : ℝ) < (M : ℝ) * (1 - 1 / s₀) := (div_lt_iff₀ h1s_pos).mp hM
    have hM_le : (M : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : M ≤ M + k + 1)
    calc (((1 + 2 : ℕ) : ℝ)) = 3 := by norm_num
      _ < (M : ℝ) * (1 - 1 / s₀) := hM_crit
      _ ≤ ((M + k + 1 : ℕ) : ℝ) * (1 - 1 / s₀) := mul_le_mul_of_nonneg_right hM_le h1s_pos.le
  refine ⟨zero_lt_one, hc_pos, hne, hdet, hsum, fun s hs n hn ↦ ?_⟩
  exact forall_sigmaReal_lt_of_ad_lt_bc hs₀ zero_lt_one hc_pos hne hdet hsum
    (Or.inr hcrit) n hn s hs

end Papers.arxiv_2110_00237
