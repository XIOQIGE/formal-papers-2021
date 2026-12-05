module
/- Source paper attribution (adapted work): "A simplified proof of the Johansson-Molloy
   Theorem using the Rosenfeld counting method" by Anders Martinsson (2021),
   https://arxiv.org/abs/2111.06214.
   Copyright (c) 2021 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2111_06214.RosenfeldCounting

/-!
# The Johansson-Molloy Theorem and Quantitative Refinements

This module instantiates the master Rosenfeld counting framework from `RosenfeldCounting.lean`
with explicit closed-form parameter choices to establish every main result and remark of
Anders Martinsson (`arXiv:2111.06214`):

* `Papers.arxiv_2111_06214.deltaZero`: explicit degree threshold `Δ₀(ε)` for `ε > 0`.
* `Papers.arxiv_2111_06214.claim_counting_growth`: Claim 1.2 (`main.tex:139, 142`) with
  `ℓ(Δ) = (ln Δ)²`, proving `|𝒞(G)| / |𝒞(G - v)| ≥ (ln Δ)²` and `|𝒞(G)| ≥ ((ln Δ)²)^{|V(G)|}`.
* `Papers.arxiv_2111_06214.johansson_molloy_colorable` &
  `Papers.arxiv_2111_06214.johansson_molloy_exists_deltaZero`: Theorem 1.1 (`main.tex:132`)
  and chromatic-number bound (`main.tex:124, 130`).
* `Papers.arxiv_2111_06214.johansson_molloy_isChoosable` &
  `Papers.arxiv_2111_06214.johansson_molloy_listChromaticNumber_le`: list-coloring /
  choosability strengthening (`main.tex:130`).
* `Papers.arxiv_2111_06214.johansson_molloy_whp_availableColors`: quantitative high-probability
  concentration `ℙ(|L_𝐜(v)| ≤ (ln Δ)³) ≤ (4 / ε + 2) / √(ln Δ)` (`main.tex:150, 162, 172`).
* `Papers.arxiv_2111_06214.johansson_molloy_loglog_error`: Remark 1 (`main.tex:172`), proving
  the variable-`ε` refinement `ε(Δ) = 12 * ln(ln Δ) / ln Δ`.
* `Papers.arxiv_2111_06214.johansson_molloy_explicit_all_delta`: uniform all-`Δ ≥ 2` explicit
  `O(Δ / ln Δ)` list-chromatic and chromatic bound combining Rosenfeld counting with greedy
  `(Δ + 1)`-choosability (`isChoosable_maxDegree_succ`).
-/

public section

namespace Papers.arxiv_2111_06214

open Finset SimpleGraph
open scoped BigOperators

universe u

/-! ### Elementary exponential and logarithm growth bounds -/

private lemma pow_five_div_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 5 / 3125 ≤ Real.exp x := by
  have hx5 : 0 ≤ x / 5 := by positivity
  have h1 : x / 5 ≤ Real.exp (x / 5) := by
    linarith [Real.add_one_le_exp (x / 5)]
  have hp := pow_le_pow_left₀ hx5 h1 5
  have hexp : (Real.exp (x / 5)) ^ 5 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hexp] at hp
  linarith [show (x / 5) ^ 5 = x ^ 5 / 3125 by ring]

/-! ### Explicit parameters and threshold `Δ₀(ε)` for Claim 1.2 & Theorem 1.1 -/

/-- Exponent gap `α(ε) = ε / (2 + ε) > 0` arising in `main.tex:169`. -/
noncomputable def jmAlpha (ε : ℝ) : ℝ :=
  ε / (2 + ε)

/-- Logarithmic threshold `U(ε)` above which `u = ln Δ ≥ U(ε)` satisfies all Rosenfeld counting
and concentration inequalities with `ℓ = (ln Δ)²` and `t = √(ln Δ)`. -/
noncomputable def jmLogThreshold (ε : ℝ) : ℝ :=
  max 3125 (max ((8 / ε) ^ 2) (max (((4 + 3 * ε) / ε) ^ 2) (6250 / (jmAlpha ε) ^ 5)))

/-- Explicit degree threshold `Δ₀(ε)` for Theorem 1.1 (`main.tex:132`) and Claim 1.2
(`main.tex:139`). -/
noncomputable def deltaZero (ε : ℝ) : ℕ :=
  max 3 ⌈Real.exp (jmLogThreshold ε)⌉₊

lemma three_le_deltaZero (ε : ℝ) : 3 ≤ deltaZero ε :=
  le_max_left 3 _

lemma exp_jmLogThreshold_le_deltaZero (ε : ℝ) :
    Real.exp (jmLogThreshold ε) ≤ (deltaZero ε : ℝ) := by
  unfold deltaZero
  calc
    Real.exp (jmLogThreshold ε)
        ≤ (⌈Real.exp (jmLogThreshold ε)⌉₊ : ℝ) := Nat.le_ceil _
    _ ≤ ((max 3 ⌈Real.exp (jmLogThreshold ε)⌉₊ : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_right 3 _)

/-- Core parameter verification lemma: for any `ε > 0` and `Δ ≥ deltaZero ε`, setting
`k = numColors ε Δ`, `ℓ = defaultGrowthFactor Δ = (ln Δ)²`, `t = √(ln Δ)`, and
`b = (ε / (4 * (1 + ε))) * k` satisfies all hypotheses of the Rosenfeld counting and WHP
theorems, with `(k - b) * exp(-(t / (t - 1)) * Δ / (k - b)) ≥ 2 * (ln Δ)³`. -/
theorem rosenfeld_params_of_ge_deltaZero {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaZero ε ≤ Δ) :
    let k := numColors ε Δ
    let ℓ := defaultGrowthFactor Δ
    let t := Real.sqrt (Real.log (Δ : ℝ))
    let b := ε / (4 * (1 + ε)) * (k : ℝ)
    let M := ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))
    0 < ℓ ∧
      ℓ ≤ (k : ℝ) ∧
      1 < t ∧
      0 < b ∧
      b < (k : ℝ) ∧
      t * (Δ : ℝ) / (ℓ * b) ≤ 4 / (ε * Real.sqrt (Real.log (Δ : ℝ))) ∧
      t * (Δ : ℝ) < ℓ * b ∧
      2 * (Real.log (Δ : ℝ)) ^ 3 ≤ M ∧
      ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
        Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
  intro k ℓ t b M
  have hΔ3 : 3 ≤ Δ := (three_le_deltaZero ε).trans hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by positivity
  have hexp_le : Real.exp (jmLogThreshold ε) ≤ (Δ : ℝ) :=
    (exp_jmLogThreshold_le_deltaZero ε).trans (by exact_mod_cast hΔ)
  have hu_ge : jmLogThreshold ε ≤ Real.log (Δ : ℝ) := by
    rw [← Real.log_exp (jmLogThreshold ε)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  set u := Real.log (Δ : ℝ)
  have hu_3125 : 3125 ≤ u := (le_max_left _ _).trans hu_ge
  have hu_pos : 0 < u := by linarith
  have hu_max2 : max ((8 / ε) ^ 2) (max (((4 + 3 * ε) / ε) ^ 2) (6250 / (jmAlpha ε) ^ 5)) ≤ u :=
    (le_max_right _ _).trans hu_ge
  have hu_8ε : (8 / ε) ^ 2 ≤ u := (le_max_left _ _).trans hu_max2
  have hu_max3 : max (((4 + 3 * ε) / ε) ^ 2) (6250 / (jmAlpha ε) ^ 5) ≤ u :=
    (le_max_right _ _).trans hu_max2
  have hu_t : ((4 + 3 * ε) / ε) ^ 2 ≤ u := (le_max_left _ _).trans hu_max3
  have hu_alpha : 6250 / (jmAlpha ε) ^ 5 ≤ u := (le_max_right _ _).trans hu_max3
  -- 1. 0 < ℓ
  have hℓ_eq : ℓ = u ^ 2 := rfl
  have hℓ_pos : 0 < ℓ := by
    rw [hℓ_eq]
    positivity
  -- 2. ℓ ≤ k
  have hk_ge_formula : (1 + ε) * (Δ : ℝ) / u ≤ (k : ℝ) := le_cast_numColors ε Δ
  have hΔ_eq_exp : (Δ : ℝ) = Real.exp u := (Real.exp_log hΔ_pos).symm
  have hΔ_ge_u5 : u ^ 5 / 3125 ≤ (Δ : ℝ) := by
    rw [hΔ_eq_exp]
    exact pow_five_div_le_exp hu_pos.le
  have hk_ge_Δu : (Δ : ℝ) / u ≤ (k : ℝ) := by
    have h1 : (Δ : ℝ) / u ≤ (1 + ε) * (Δ : ℝ) / u := by
      apply div_le_div_of_nonneg_right _ hu_pos.le
      nlinarith
    exact le_trans h1 hk_ge_formula
  have hkℓ : ℓ ≤ (k : ℝ) := by
    rw [hℓ_eq]
    have hu4 : u ^ 4 / 3125 ≤ (Δ : ℝ) / u := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      calc
        u ^ 4 * u = (u ^ 5 / 3125) * 3125 := by ring
        _ ≤ (Δ : ℝ) * 3125 := mul_le_mul_of_nonneg_right hΔ_ge_u5 (by norm_num)
    have hu2_le : u ^ 2 ≤ u ^ 4 / 3125 := by
      rw [le_div_iff₀ (by norm_num)]
      calc
        u ^ 2 * 3125 ≤ u ^ 2 * u ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg u)
          have hu1 : 1 ≤ u := by linarith
          exact le_trans hu_3125 (le_self_pow₀ hu1 (by norm_num))
        _ = u ^ 4 := by ring
    exact le_trans hu2_le (le_trans hu4 hk_ge_Δu)
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hℓ_pos hkℓ
  -- 3. 1 < t and t / (t - 1) bound
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hu_pos
  have ht_ge_frac : (4 + 3 * ε) / ε ≤ t := by
    dsimp only [t]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 + 3 * ε) / ε)]
    exact Real.sqrt_le_sqrt hu_t
  have ht_gt_one : 1 < t := by
    have hgt : 1 < (4 + 3 * ε) / ε := by
      rw [lt_div_iff₀ hε]
      linarith
    exact lt_of_lt_of_le hgt ht_ge_frac
  have ht1_pos : 0 < t - 1 := by linarith
  have ht_ratio_le : t / (t - 1) ≤ (4 + 3 * ε) / (4 + 2 * ε) := by
    have ht1_ge : (4 + 2 * ε) / ε ≤ t - 1 := by
      have hsub : (4 + 3 * ε) / ε - 1 = (4 + 2 * ε) / ε := by
        field_simp
        ring
      linarith
    have h42_pos : 0 < 4 + 2 * ε := by positivity
    rw [div_le_div_iff₀ ht1_pos h42_pos]
    have hm := mul_le_mul_of_nonneg_left ht1_ge hε.le
    have hsimp : ε * ((4 + 2 * ε) / ε) = 4 + 2 * ε := by field_simp
    rw [hsimp] at hm
    nlinarith
  -- 4. 0 < b < k and k - b bound
  have hb_pos : 0 < b := by
    dsimp only [b]
    positivity
  have hbk : b < (k : ℝ) := by
    dsimp only [b]
    have hfrac_lt : ε / (4 * (1 + ε)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith
  have hkb_eq : (k : ℝ) - b = (4 + 3 * ε) / (4 * (1 + ε)) * (k : ℝ) := by
    dsimp only [b]
    field_simp
    ring
  have hkb_ge : (4 + 3 * ε) / 4 * ((Δ : ℝ) / u) ≤ (k : ℝ) - b := by
    rw [hkb_eq]
    calc
      (4 + 3 * ε) / 4 * ((Δ : ℝ) / u)
          = (4 + 3 * ε) / (4 * (1 + ε)) * ((1 + ε) * (Δ : ℝ) / u) := by
            field_simp
      _ ≤ (4 + 3 * ε) / (4 * (1 + ε)) * (k : ℝ) := by
            apply mul_le_mul_of_nonneg_left hk_ge_formula
            positivity
  have hkb_ge_Δu : (Δ : ℝ) / u ≤ (k : ℝ) - b := by
    have h1 : (Δ : ℝ) / u ≤ (4 + 3 * ε) / 4 * ((Δ : ℝ) / u) := by
      have hdu_pos : 0 ≤ (Δ : ℝ) / u := by positivity
      nlinarith
    exact le_trans h1 hkb_ge
  have hkb_pos : 0 < (k : ℝ) - b := by linarith
  -- 5. Markov ratio bound: t * Δ / (ℓ * b) ≤ 4 / (ε * √u) ≤ 1 / 2
  have hb_ge : ε * (Δ : ℝ) / (4 * u) ≤ b := by
    dsimp only [b]
    calc
      ε * (Δ : ℝ) / (4 * u)
          = ε / (4 * (1 + ε)) * ((1 + ε) * (Δ : ℝ) / u) := by
            field_simp
      _ ≤ ε / (4 * (1 + ε)) * (k : ℝ) := by
            apply mul_le_mul_of_nonneg_left hk_ge_formula
            positivity
  have hmarkov_ratio : t * (Δ : ℝ) / (ℓ * b) ≤ 4 / (ε * t) := by
    have hℓb_pos : 0 < ℓ * b := mul_pos hℓ_pos hb_pos
    have hεt_pos : 0 < ε * t := mul_pos hε ht_pos
    rw [div_le_div_iff₀ hℓb_pos hεt_pos]
    have ht_sq : t ^ 2 = u := Real.sq_sqrt hu_pos.le
    have hℓb_ge : u ^ 2 * (ε * (Δ : ℝ) / (4 * u)) ≤ ℓ * b := by
      rw [hℓ_eq]
      exact mul_le_mul_of_nonneg_left hb_ge (sq_nonneg u)
    have hident : u ^ 2 * (ε * (Δ : ℝ) / (4 * u)) = ε * u * (Δ : ℝ) / 4 := by
      field_simp
    rw [hident, ← ht_sq] at hℓb_ge
    calc
      t * (Δ : ℝ) * (ε * t) = 4 * (ε * t ^ 2 * (Δ : ℝ) / 4) := by ring
      _ ≤ 4 * (ℓ * b) := mul_le_mul_of_nonneg_left hℓb_ge (by norm_num)
  have ht_ge_8ε : 8 / ε ≤ t := by
    dsimp only [t]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / ε)]
    exact Real.sqrt_le_sqrt hu_8ε
  have hmarkov_half : t * (Δ : ℝ) / (ℓ * b) ≤ 1 / 2 := by
    have h4_half : 4 / (ε * t) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (mul_pos hε ht_pos) (by norm_num)]
      have hm := mul_le_mul_of_nonneg_left ht_ge_8ε hε.le
      have hs : ε * (8 / ε) = 8 := by field_simp
      linarith
    exact le_trans hmarkov_ratio h4_half
  have hmarkov_lt : t * (Δ : ℝ) < ℓ * b := by
    have hℓb_pos : 0 < ℓ * b := mul_pos hℓ_pos hb_pos
    have hlt1 : t * (Δ : ℝ) / (ℓ * b) < 1 := by linarith
    exact (div_lt_one hℓb_pos).mp hlt1
  -- 6. Lower bound on M = (k - b) * exp(-(t / (t - 1)) * Δ / (k - b))
  have hexponent_le :
      (t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) ≤ (1 - jmAlpha ε) * u := by
    have hdiv_kb : (Δ : ℝ) / ((k : ℝ) - b) ≤ 4 / (4 + 3 * ε) * u := by
      have hpos43 : 0 < (4 + 3 * ε) / 4 := by positivity
      rw [div_le_iff₀ hkb_pos]
      have hm := mul_le_mul_of_nonneg_left hkb_ge (by positivity : 0 ≤ 4 / (4 + 3 * ε) * u)
      have hlhs : (4 / (4 + 3 * ε) * u) * ((4 + 3 * ε) / 4 * ((Δ : ℝ) / u)) = (Δ : ℝ) := by
        field_simp
      rw [hlhs] at hm
      linarith [show 4 / (4 + 3 * ε) * u * ((k : ℝ) - b) =
        ((k : ℝ) - b) * (4 / (4 + 3 * ε) * u) by ring]
    calc
      (t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)
          = (t / (t - 1)) * ((Δ : ℝ) / ((k : ℝ) - b)) := by ring
      _ ≤ ((4 + 3 * ε) / (4 + 2 * ε)) * (4 / (4 + 3 * ε) * u) := by
            apply mul_le_mul ht_ratio_le hdiv_kb (by positivity) (by positivity)
      _ = (1 - jmAlpha ε) * u := by
            unfold jmAlpha
            field_simp
            ring
  have halpha_pos : 0 < jmAlpha ε := by
    unfold jmAlpha
    positivity
  have hexp_ge : Real.exp (jmAlpha ε * u) / (Δ : ℝ) ≤
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
    have hneg_ge : -(1 - jmAlpha ε) * u ≤ -(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) := by
      have h1 : -(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) =
          -((t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by ring
      rw [h1]
      linarith
    calc
      Real.exp (jmAlpha ε * u) / (Δ : ℝ)
          = Real.exp (jmAlpha ε * u) / Real.exp u := by rw [hΔ_eq_exp]
      _ = Real.exp (jmAlpha ε * u - u) := (Real.exp_sub _ _).symm
      _ = Real.exp (-(1 - jmAlpha ε) * u) := by ring_nf
      _ ≤ Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := Real.exp_le_exp.mpr hneg_ge
  have hM_ge_exp : Real.exp (jmAlpha ε * u) / u ≤ M := by
    dsimp only [M]
    calc
      Real.exp (jmAlpha ε * u) / u
          = ((Δ : ℝ) / u) * (Real.exp (jmAlpha ε * u) / (Δ : ℝ)) := by
            field_simp
      _ ≤ ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
            apply mul_le_mul hkb_ge_Δu hexp_ge (by positivity) hkb_pos.le
  have hM_ge_2u3 : 2 * u ^ 3 ≤ M := by
    have hexp_poly : (jmAlpha ε * u) ^ 5 / 3125 ≤ Real.exp (jmAlpha ε * u) :=
      pow_five_div_le_exp (by positivity)
    have hdiv_u : (jmAlpha ε) ^ 5 * u ^ 4 / 3125 ≤ Real.exp (jmAlpha ε * u) / u := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      calc
        (jmAlpha ε) ^ 5 * u ^ 4 * u
            = ((jmAlpha ε * u) ^ 5 / 3125) * 3125 := by ring
        _ ≤ Real.exp (jmAlpha ε * u) * 3125 :=
            mul_le_mul_of_nonneg_right hexp_poly (by norm_num)
    have h6250 : 6250 ≤ (jmAlpha ε) ^ 5 * u := by
      have hm := mul_le_mul_of_nonneg_left hu_alpha (pow_pos halpha_pos 5).le
      have hs : (jmAlpha ε) ^ 5 * (6250 / (jmAlpha ε) ^ 5) = 6250 := by field_simp
      linarith
    have h2u3 : 2 * u ^ 3 ≤ (jmAlpha ε) ^ 5 * u ^ 4 / 3125 := by
      rw [le_div_iff₀ (by norm_num)]
      calc
        2 * u ^ 3 * 3125 = 6250 * u ^ 3 := by ring
        _ ≤ ((jmAlpha ε) ^ 5 * u) * u ^ 3 :=
            mul_le_mul_of_nonneg_right h6250 (by positivity)
        _ = (jmAlpha ε) ^ 5 * u ^ 4 := by ring
    exact le_trans h2u3 (le_trans hdiv_u hM_ge_exp)
  have hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
    have hassoc : (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
        Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) =
      (1 - t * (Δ : ℝ) / (ℓ * b)) * M := by
      dsimp only [M]
      ring
    rw [hassoc, hℓ_eq]
    have hM_nonneg : 0 ≤ M := le_trans (by positivity) hM_ge_2u3
    have hhalf_M : (1 / 2 : ℝ) * M ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM_nonneg
    have hu2_u3 : u ^ 2 ≤ u ^ 3 := by
      have hu1 : 1 ≤ u := by linarith
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have h1 : u ^ 2 ≤ (1 / 2 : ℝ) * M := by linarith
    exact le_trans h1 hhalf_M
  exact ⟨hℓ_pos, hkℓ, ht_gt_one, hb_pos, hbk, hmarkov_ratio, hmarkov_lt, hM_ge_2u3, hstep⟩

/-! ### Main Paper Results: Claim 1.2, Theorem 1.1, List Coloring, and Concentration -/

/-- **Claim 1.2 (`main.tex:139, 142`)**: for every `ε > 0` and `Δ ≥ deltaZero ε`, any finite
triangle-free graph `G` of maximum degree `≤ Δ` satisfies
`|𝒞(G)| / |𝒞(G - v)| ≥ (ln Δ)²` for every vertex `v`, and `|𝒞(G)| ≥ ((ln Δ)²)^{|V(G)|} > 0`
where `𝒞(G)` is the set of proper `⌈(1 + ε) * Δ / ln Δ⌉₊`-colorings of `G`. -/
theorem claim_counting_growth {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    (defaultGrowthFactor Δ) ^ Fintype.card V ≤
        (#(properColorings G (numColors ε Δ)) : ℝ) ∧
      ∀ v : V,
        defaultGrowthFactor Δ ≤
          (#(properColorings G (numColors ε Δ)) : ℝ) /
            (#(properColorings (deleteVertex G v) (numColors ε Δ)) : ℝ) := by
  obtain ⟨hℓ_pos, hkℓ, ht, hb_pos, hbk, _, _, _, hstep⟩ :=
    rosenfeld_params_of_ge_deltaZero hε hΔ_lo
  exact rosenfeld_counting_claim hcf hΔ hℓ_pos hkℓ ht hb_pos hbk hstep

/-- **List-Chromatic Johansson-Molloy Theorem (`main.tex:130, 132`)**: for every `ε > 0` and
`Δ ≥ deltaZero ε`, every finite triangle-free graph `G` with `G.maxDegree ≤ Δ` is
`⌈(1 + ε) * Δ / ln Δ⌉₊`-choosable. -/
theorem johansson_molloy_isChoosable {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    IsChoosable G ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ := by
  change IsChoosable G (numColors ε Δ)
  obtain ⟨hℓ_pos, hkℓ, ht, hb_pos, hbk, _, _, _, hstep⟩ :=
    rosenfeld_params_of_ge_deltaZero hε hΔ_lo
  exact isChoosable_of_rosenfeld_bounds hcf hΔ hℓ_pos hkℓ ht hb_pos hbk hstep

/-- List chromatic number bound `χ_ℓ(G) ≤ ⌈(1 + ε) * Δ / ln Δ⌉₊` for `Δ ≥ deltaZero ε`. -/
theorem johansson_molloy_listChromaticNumber_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    listChromaticNumber G ≤ ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ :=
  (johansson_molloy_isChoosable hcf hε hΔ_lo hΔ).listChromaticNumber_le

/-- **Theorem 1.1 (`thm:JM`, `main.tex:132`)** with explicit threshold `deltaZero ε`:
for any `ε > 0` and `Δ ≥ deltaZero ε`, any finite triangle-free graph with maximum degree at most
`Δ` is `⌈(1 + ε) * Δ / ln Δ⌉₊`-colorable. -/
theorem johansson_molloy_colorable {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    G.Colorable ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ :=
  (johansson_molloy_isChoosable hcf hε hΔ_lo hΔ).colorable

/-- Chromatic number formulation (`main.tex:124, 130`):
`χ(G) ≤ ⌈(1 + ε) * Δ / ln Δ⌉₊` for any finite triangle-free graph of maximum degree `≤ Δ`
with `Δ ≥ deltaZero ε`. -/
theorem johansson_molloy_chromaticNumber_le {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    G.chromaticNumber ≤ ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ :=
  (johansson_molloy_colorable hcf hε hΔ_lo hΔ).chromaticNumber_le

/-- Verbatim existential statement of **Theorem 1.1 (`thm:JM`, `main.tex:132`)**:
for any `ε > 0` there exists a constant `Δ₀ = Δ₀(ε)` such that any finite triangle-free graph
with maximum degree at most `Δ ≥ Δ₀` is `⌈(1 + ε) * Δ / ln Δ⌉₊`-colorable. -/
theorem johansson_molloy_exists_deltaZero (ε : ℝ) (hε : 0 < ε) :
    ∃ Δ₀ : ℕ, ∀ ⦃Δ : ℕ⦄, Δ₀ ≤ Δ →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.CliqueFree 3 → G.maxDegree ≤ Δ →
          G.Colorable ⌈(1 + ε) * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ :=
  ⟨deltaZero ε, fun _ hΔ_lo _ _ _ _ hcf hΔ ↦ johansson_molloy_colorable hcf hε hΔ_lo hΔ⟩

/-- Quantitative high-probability concentration of available colors (`main.tex:150, 162, 172`):
for uniformly chosen `𝐜 ∈ 𝒞(G - v)` with `k = ⌈(1 + ε) * Δ / ln Δ⌉₊` and `Δ ≥ deltaZero ε`,
`|L_𝐜(v)| > (ln Δ)³ ≫ (ln Δ)² = ℓ(Δ)` holds with failure probability at most
`(4 / ε + 2) / √(ln Δ) → 0` as `Δ → ∞`. -/
theorem johansson_molloy_whp_availableColors {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v : V)
    {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ_lo : deltaZero ε ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    uniformProb (properColorings (deleteVertex G v) (numColors ε Δ))
        (fun c ↦ (#(availableColors G c v) : ℝ) ≤ (Real.log (Δ : ℝ)) ^ 3) ≤
      (4 / ε + 2) / Real.sqrt (Real.log (Δ : ℝ)) := by
  obtain ⟨hℓ_pos, hkℓ, ht, hb_pos, hbk, hmarkov_ratio, _, hM_ge_2u3, hstep⟩ :=
    rosenfeld_params_of_ge_deltaZero hε hΔ_lo
  set k := numColors ε Δ
  set ℓ := defaultGrowthFactor Δ
  set t := Real.sqrt (Real.log (Δ : ℝ))
  set b := ε / (4 * (1 + ε)) * (k : ℝ)
  set M := ((k : ℝ) - b) * Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b))
  have hΔ3 : 3 ≤ Δ := (three_le_deltaZero ε).trans hΔ_lo
  have hu_pos : 0 < Real.log (Δ : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < Δ)
  have ht_ge_one : 1 ≤ t := by linarith
  have hmono :
      uniformProb (properColorings (deleteVertex G v) k)
          (fun c ↦ (#(availableColors G c v) : ℝ) ≤ (Real.log (Δ : ℝ)) ^ 3) ≤
        uniformProb (properColorings (deleteVertex G v) k)
          (fun c ↦ (#(availableColors G c v) : ℝ) ≤ M / 2) := by
    apply uniformProb_mono
    intro c _ hc
    linarith
  have hbound := prob_availableColors_le_half_bound hcf v hΔ hℓ_pos hkℓ ht hb_pos hbk hstep
  dsimp only at hbound
  have h4M : 4 / M ≤ 2 / t := by
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) hM_ge_2u3
    have ht_pos : 0 < t := by linarith
    have ht2 : t ^ 2 = Real.log (Δ : ℝ) := Real.sq_sqrt hu_pos.le
    have h2t_le : 2 * t ≤ M := by
      have ht_le_u3 : t ≤ (Real.log (Δ : ℝ)) ^ 3 := by
        rw [← ht2]
        have ht5 : t ≤ t ^ 6 := le_self_pow₀ ht_ge_one (by norm_num)
        linarith [show (t ^ 2) ^ 3 = t ^ 6 by ring]
      linarith
    calc
      4 / M ≤ 4 / (2 * t) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h2t_le
      _ = 2 / t := by
        field_simp
        ring
  calc
    uniformProb (properColorings (deleteVertex G v) k)
        (fun c ↦ (#(availableColors G c v) : ℝ) ≤ (Real.log (Δ : ℝ)) ^ 3)
        ≤ uniformProb (properColorings (deleteVertex G v) k)
            (fun c ↦ (#(availableColors G c v) : ℝ) ≤ M / 2) := hmono
    _ ≤ t * (Δ : ℝ) / (ℓ * b) + 4 / M := hbound
    _ ≤ 4 / (ε * t) + 2 / t := add_le_add hmarkov_ratio h4M
    _ = (4 / ε + 2) / t := by
        field_simp

/-! ### First Remark (`main.tex:172`): Quantitative `ε(Δ) = Ω(ln ln Δ / ln Δ)` Refinement -/

/-- Explicit degree threshold `Δ₁ = ⌈exp(exp 20)⌉₊` for Remark 1 (`main.tex:172`). -/
@[expose] noncomputable def deltaZeroLogLog : ℕ :=
  ⌈Real.exp (Real.exp 20)⌉₊

/-- Variable error schedule `ε(Δ) = 12 * ln(ln Δ) / ln Δ` realizing
`ε = Ω(log log Δ / log Δ)` in Remark 1 (`main.tex:172`). -/
noncomputable def logLogEpsilon (Δ : ℕ) : ℝ :=
  12 * Real.log (Real.log (Δ : ℝ)) / Real.log (Δ : ℝ)

/-- **Remark 1 (`main.tex:172`)**: by choosing `ℓ = (ln Δ)³`, `b = Δ / (ln Δ)²`, and
`t = (ln Δ) / 2`, the Rosenfeld counting argument yields `k`-choosability (and `k`-colorability)
with `ε(Δ) = 12 * ln(ln Δ) / ln Δ = Ω(log log Δ / log Δ)` for all `Δ ≥ deltaZeroLogLog`. -/
theorem johansson_molloy_loglog_error {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {Δ : ℕ} (hΔ_lo : deltaZeroLogLog ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    IsChoosable G (numColors (logLogEpsilon Δ) Δ) ∧
      G.Colorable (numColors (logLogEpsilon Δ) Δ) := by
  have hexp20_ge : 3125 ≤ Real.exp 20 := by
    have h5 : (5 : ℝ) ≤ Real.exp 4 := by
      linarith [Real.add_one_le_exp (4 : ℝ)]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h5 5
    have he : (Real.exp 4) ^ 5 = Real.exp 20 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he] at hp
    norm_num at hp
    exact hp
  have hΔ_cast_ge : Real.exp (Real.exp 20) ≤ (Δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hΔ_lo)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hΔ_cast_ge
  set u := Real.log (Δ : ℝ)
  have hu_ge_exp20 : Real.exp 20 ≤ u := by
    rw [← Real.log_exp (Real.exp 20)]
    exact Real.log_le_log (Real.exp_pos _) hΔ_cast_ge
  have hu_ge_3125 : 3125 ≤ u := le_trans hexp20_ge hu_ge_exp20
  have hu_pos : 0 < u := by linarith
  have hlnu_ge_20 : 20 ≤ Real.log u := by
    rw [← Real.log_exp 20]
    exact Real.log_le_log (Real.exp_pos 20) hu_ge_exp20
  let k := numColors (logLogEpsilon Δ) Δ
  let ℓ : ℝ := u ^ 3
  let b : ℝ := (Δ : ℝ) / u ^ 2
  let t : ℝ := u / 2
  have hℓ_pos : 0 < ℓ := by
    dsimp only [ℓ]
    positivity
  have hΔ_eq_exp : (Δ : ℝ) = Real.exp u := (Real.exp_log hΔ_pos).symm
  have hΔ_ge_u5 : u ^ 5 / 3125 ≤ (Δ : ℝ) := by
    rw [hΔ_eq_exp]
    exact pow_five_div_le_exp hu_pos.le
  have hε_pos : 0 < logLogEpsilon Δ := by
    unfold logLogEpsilon
    change 0 < 12 * Real.log u / u
    positivity
  have hk_ge_formula : (1 + logLogEpsilon Δ) * (Δ : ℝ) / u ≤ (k : ℝ) :=
    le_cast_numColors (logLogEpsilon Δ) Δ
  have hk_ge_Δu : (Δ : ℝ) / u ≤ (k : ℝ) := by
    have h1 : (Δ : ℝ) / u ≤ (1 + logLogEpsilon Δ) * (Δ : ℝ) / u := by
      apply div_le_div_of_nonneg_right _ hu_pos.le
      nlinarith
    exact le_trans h1 hk_ge_formula
  have hkℓ : ℓ ≤ (k : ℝ) := by
    dsimp only [ℓ]
    have hu4 : u ^ 4 / 3125 ≤ (Δ : ℝ) / u := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      calc
        u ^ 4 * u = (u ^ 5 / 3125) * 3125 := by ring
        _ ≤ (Δ : ℝ) * 3125 := mul_le_mul_of_nonneg_right hΔ_ge_u5 (by norm_num)
    have hu3_le : u ^ 3 ≤ u ^ 4 / 3125 := by
      rw [le_div_iff₀ (by norm_num)]
      calc
        u ^ 3 * 3125 ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left hu_ge_3125 (by positivity)
        _ = u ^ 4 := by ring
    exact le_trans hu3_le (le_trans hu4 hk_ge_Δu)
  have ht_gt_one : 1 < t := by
    dsimp only [t]
    linarith
  have hb_pos : 0 < b := by
    dsimp only [b]
    positivity
  have hbk : b < (k : ℝ) := by
    have hb_lt_Δu : b < (Δ : ℝ) / u := by
      dsimp only [b]
      rw [div_lt_div_iff₀ (sq_pos_of_pos hu_pos) hu_pos]
      have hu_lt_u2 : u < u ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_left hu_lt_u2 hΔ_pos
    exact lt_of_lt_of_le hb_lt_Δu hk_ge_Δu
  have hkb_ge : (1 + 11 * Real.log u / u) * ((Δ : ℝ) / u) ≤ (k : ℝ) - b := by
    have h1 : (1 + 12 * Real.log u / u) * ((Δ : ℝ) / u) - (Δ : ℝ) / u ^ 2 ≤ (k : ℝ) - b := by
      have heq : (1 + logLogEpsilon Δ) * (Δ : ℝ) / u =
          (1 + 12 * Real.log u / u) * ((Δ : ℝ) / u) := by
        unfold logLogEpsilon
        change (1 + 12 * Real.log u / u) * (Δ : ℝ) / u = _
        ring
      dsimp only [b]
      linarith
    have h2 : (1 + 11 * Real.log u / u) * ((Δ : ℝ) / u) ≤
        (1 + 12 * Real.log u / u) * ((Δ : ℝ) / u) - (Δ : ℝ) / u ^ 2 := by
      have hdiff :
          ((1 + 12 * Real.log u / u) * ((Δ : ℝ) / u) - (Δ : ℝ) / u ^ 2) -
            (1 + 11 * Real.log u / u) * ((Δ : ℝ) / u) =
          (Real.log u - 1) * (Δ : ℝ) / u ^ 2 := by
        field_simp
        ring
      have hnonneg : 0 ≤ (Real.log u - 1) * (Δ : ℝ) / u ^ 2 := by
        apply div_nonneg _ (sq_nonneg u)
        exact mul_nonneg (by linarith) hΔ_pos.le
      linarith
    exact le_trans h2 h1
  have hkb_ge_Δu : (Δ : ℝ) / u ≤ (k : ℝ) - b := by
    have hpos_du : 0 ≤ (Δ : ℝ) / u := by positivity
    have hpos_ln : 0 ≤ 11 * Real.log u / u := by positivity
    nlinarith
  have hkb_pos : 0 < (k : ℝ) - b := lt_of_lt_of_le (by positivity) hkb_ge_Δu
  have ht_ratio : t / (t - 1) ≤ 1 + 4 / u := by
    dsimp only [t]
    have ht1 : 0 < u / 2 - 1 := by linarith
    rw [div_le_iff₀ ht1]
    have hExpand : (1 + 4 / u) * (u / 2 - 1) = u / 2 + (u - 4) / u := by
      field_simp
      ring
    rw [hExpand]
    have hpos_rem : 0 ≤ (u - 4) / u := div_nonneg (by linarith) hu_pos.le
    linarith
  have hlog_quarter : (Real.log u) ^ 2 ≤ 16 * Real.sqrt u := by
    have hrt1 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hrt2_pos : 0 < Real.sqrt (Real.sqrt u) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hu_pos)
    have h1 := Real.log_le_self hrt2_pos.le
    rw [Real.log_sqrt hrt1, Real.log_sqrt hu_pos.le] at h1
    have h2 : Real.log u ≤ 4 * Real.sqrt (Real.sqrt u) := by linarith
    have hlog_nn : 0 ≤ Real.log u := by linarith
    calc
      (Real.log u) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt u)) ^ 2 := pow_le_pow_left₀ hlog_nn h2 2
      _ = 4 ^ 2 * (Real.sqrt (Real.sqrt u)) ^ 2 := mul_pow _ _ _
      _ = 16 * Real.sqrt u := by
            rw [Real.sq_sqrt hrt1]
            ring
  have hsqrt_ge_55 : 55 ≤ Real.sqrt u := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 55)]
    apply Real.sqrt_le_sqrt
    linarith
  have hexp_arg_le : (t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) ≤ u - 5 * Real.log u := by
    have hdiv_kb : (Δ : ℝ) / ((k : ℝ) - b) ≤ u / (1 + 11 * Real.log u / u) := by
      have hden_pos : 0 < 1 + 11 * Real.log u / u := by positivity
      rw [div_le_div_iff₀ hkb_pos hden_pos]
      have hm := mul_le_mul_of_nonneg_left hkb_ge hu_pos.le
      have hl : u * ((1 + 11 * Real.log u / u) * ((Δ : ℝ) / u)) =
          (Δ : ℝ) * (1 + 11 * Real.log u / u) := by
        field_simp
      linarith
    have hprod_le :
        (t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) ≤
          (u + 4) / (1 + 11 * Real.log u / u) := by
      calc
        (t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)
            = (t / (t - 1)) * ((Δ : ℝ) / ((k : ℝ) - b)) := by ring
        _ ≤ (1 + 4 / u) * (u / (1 + 11 * Real.log u / u)) := by
              apply mul_le_mul ht_ratio hdiv_kb (by positivity) (by positivity)
        _ = (u + 4) / (1 + 11 * Real.log u / u) := by
              field_simp
    have hcross : (u + 4) / (1 + 11 * Real.log u / u) ≤ u - 5 * Real.log u := by
      have hden_pos : 0 < 1 + 11 * Real.log u / u := by positivity
      rw [div_le_iff₀ hden_pos]
      have hexpand : (u - 5 * Real.log u) * (1 + 11 * Real.log u / u) =
          u + 6 * Real.log u - 55 * (Real.log u) ^ 2 / u := by
        field_simp
        ring
      rw [hexpand]
      have h55_le : 55 * (Real.log u) ^ 2 / u ≤ 16 := by
        have h1 : 55 * (Real.log u) ^ 2 ≤ 880 * Real.sqrt u := by linarith
        rw [div_le_iff₀ hu_pos]
        have h880 : 880 * Real.sqrt u ≤ 16 * u := by
          calc
            880 * Real.sqrt u = 16 * (55 * Real.sqrt u) := by ring
            _ ≤ 16 * (Real.sqrt u * Real.sqrt u) := by
                  apply mul_le_mul_of_nonneg_left _ (by norm_num)
                  exact mul_le_mul_of_nonneg_right hsqrt_ge_55 (Real.sqrt_nonneg u)
            _ = 16 * u := by rw [Real.mul_self_sqrt hu_pos.le]
        linarith
      linarith
    exact le_trans hprod_le hcross
  have hexp_ge : u ^ 5 / (Δ : ℝ) ≤
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
    have hneg : -(u - 5 * Real.log u) ≤ -(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) := by
      have h1 : -(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b) =
          -((t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by ring
      rw [h1]
      linarith
    calc
      u ^ 5 / (Δ : ℝ)
          = (Real.exp (Real.log u)) ^ 5 / Real.exp u := by
            rw [Real.exp_log hu_pos, hΔ_eq_exp]
      _ = Real.exp (5 * Real.log u - u) := by
            rw [← Real.exp_nat_mul, ← Real.exp_sub]
            norm_num
      _ = Real.exp (-(u - 5 * Real.log u)) := by ring_nf
      _ ≤ Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := Real.exp_le_exp.mpr hneg
  have hstep : ℓ ≤ (1 - t * (Δ : ℝ) / (ℓ * b)) * ((k : ℝ) - b) *
      Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
    have hmarkov_eq : t * (Δ : ℝ) / (ℓ * b) = 1 / 2 := by
      dsimp only [t, ℓ, b]
      field_simp
    rw [hmarkov_eq]
    have hprod_ge : (1 / 2 : ℝ) * ((Δ : ℝ) / u) * (u ^ 5 / (Δ : ℝ)) ≤
        (1 - 1 / 2) * ((k : ℝ) - b) *
          Real.exp (-(t / (t - 1)) * (Δ : ℝ) / ((k : ℝ) - b)) := by
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h12, mul_assoc, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul hkb_ge_Δu hexp_ge (by positivity) hkb_pos.le
    have hsimp_lhs : (1 / 2 : ℝ) * ((Δ : ℝ) / u) * (u ^ 5 / (Δ : ℝ)) = u ^ 4 / 2 := by
      field_simp
    rw [hsimp_lhs] at hprod_ge
    have hℓ_le_u4 : ℓ ≤ u ^ 4 / 2 := by
      dsimp only [ℓ]
      rw [le_div_iff₀ (by norm_num)]
      calc
        u ^ 3 * 2 ≤ u ^ 3 * u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = u ^ 4 := by ring
    exact le_trans hℓ_le_u4 hprod_ge
  have hchoos : IsChoosable G k :=
    isChoosable_of_rosenfeld_bounds hcf hΔ hℓ_pos hkℓ ht_gt_one hb_pos hbk hstep
  exact ⟨hchoos, hchoos.colorable⟩

/-! ### Greedy `(Δ + 1)`-Choosability and Uniform All-`Δ` Explicit Bound -/

/-- Every finite graph of maximum degree at most `Δ` is greedily `(Δ + 1)`-choosable. -/
theorem isChoosable_maxDegree_succ {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) :
    IsChoosable G (Δ + 1) := by
  classical
  intro α _ L hL
  have hind : ∀ n : ℕ, ∀ S : Finset V, #S = n →
      (∀ w ∈ S, #((S.erase w).filter (G.Adj w)) ≤ Δ) →
      (properListColoringsOn G L S).Nonempty := by
    intro n
    induction n with
    | zero =>
      intro S hScard _
      rw [Finset.card_eq_zero.mp hScard]
      apply Finset.card_pos.mp
      rw [card_properListColoringsOn_empty]
      norm_num
    | succ m ih =>
      intro S hScard hSdeg
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hSne
      have hcard_er : #(S.erase v) = m := by
        have h1 := Finset.card_erase_add_one hv
        omega
      have hdeg_er : ∀ w ∈ S.erase v,
          #(((S.erase v).erase w).filter (G.Adj w)) ≤ Δ := by
        intro w hw
        have hwS : w ∈ S := Finset.erase_subset v S hw
        have hsub : ((S.erase v).erase w).filter (G.Adj w) ⊆
            (S.erase w).filter (G.Adj w) := by
          intro z hz
          obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
          obtain ⟨hzw, hzv⟩ := Finset.mem_erase.mp hz1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hzw, Finset.erase_subset v S hzv⟩, hz2⟩
        exact (Finset.card_le_card hsub).trans (hSdeg w hwS)
      obtain ⟨c', hc'⟩ := ih (S.erase v) hcard_er hdeg_er
      let N := (S.erase v).filter (G.Adj v)
      let used : Finset α :=
        N.attach.image (fun x ↦ c' ⟨x.1, (Finset.mem_filter.mp x.2).1⟩)
      have hused_le : #used ≤ Δ := by
        calc
          #used ≤ #(N.attach) := Finset.card_image_le
          _ = #N := Finset.card_attach
          _ ≤ Δ := hSdeg v hv
      have hsub_avail : L v \ used ⊆ availableListColorsOn G L (S.erase v) c' v := by
        intro col hcol
        obtain ⟨hcolL, hcol_not⟩ := Finset.mem_sdiff.mp hcol
        rw [mem_availableListColorsOn]
        refine ⟨hcolL, ?_⟩
        intro x hvx hEq
        apply hcol_not
        exact Finset.mem_image.mpr
          ⟨⟨x.1, Finset.mem_filter.mpr ⟨x.2, hvx⟩⟩, Finset.mem_attach _ _, hEq⟩
      have havail_pos : 0 < #(availableListColorsOn G L (S.erase v) c' v) := by
        have hsdiff_pos : 0 < #(L v \ used) := by
          have hLv := hL v
          have hle := Finset.le_card_sdiff used (L v)
          omega
        exact lt_of_lt_of_le hsdiff_pos (Finset.card_le_card hsub_avail)
      apply Finset.card_pos.mp
      rw [card_properListColoringsOn_eq_sum_erase G L hv]
      exact lt_of_lt_of_le havail_pos
        (Finset.single_le_sum
          (f := fun d ↦ #(availableListColorsOn G L (S.erase v) d v))
          (fun _ _ ↦ Nat.zero_le _) hc')
  have hdeg_univ : ∀ w ∈ (Finset.univ : Finset V),
      #(((Finset.univ : Finset V).erase w).filter (G.Adj w)) ≤ Δ := by
    intro w _
    have hsub : ((Finset.univ : Finset V).erase w).filter (G.Adj w) ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset]
      exact (Finset.mem_filter.mp hz).2
    exact (Finset.card_le_card hsub).trans
      ((card_neighborFinset_eq_degree G w).le.trans ((G.degree_le_maxDegree w).trans hΔ))
  obtain ⟨c, hc⟩ := hind #(Finset.univ : Finset V) Finset.univ rfl hdeg_univ
  rw [mem_properListColoringsOn] at hc
  exact ⟨fun x ↦ c ⟨x, Finset.mem_univ x⟩, fun x ↦ hc.1 ⟨x, Finset.mem_univ x⟩,
    fun x y hxy ↦ hc.2 ⟨x, Finset.mem_univ x⟩ ⟨y, Finset.mem_univ y⟩ hxy⟩

/-- Explicit global constant `C = 2 * ln(Δ₀(1))` for the uniform all-`Δ ≥ 2` Johansson-Molloy
list-chromatic bound `χ_ℓ(G) ≤ ⌈C * Δ / ln Δ⌉₊`. -/
noncomputable def explicitJMConstant : ℝ :=
  2 * Real.log (deltaZero 1 : ℝ)

lemma two_lt_explicitJMConstant : 2 < explicitJMConstant := by
  unfold explicitJMConstant
  have hexp_le := exp_jmLogThreshold_le_deltaZero 1
  have hlog_ge : jmLogThreshold 1 ≤ Real.log (deltaZero 1 : ℝ) := by
    rw [← Real.log_exp (jmLogThreshold 1)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have h3125 : 3125 ≤ jmLogThreshold 1 := le_max_left 3125 _
  linarith

/-- **Uniform All-`Δ` Johansson-Molloy Bound**: for *every* `Δ ≥ 2` and *every* finite
triangle-free graph `G` with `G.maxDegree ≤ Δ`, `G` is `⌈explicitJMConstant * Δ / ln Δ⌉₊`-choosable
(so `listChromaticNumber G ≤ ⌈explicitJMConstant * Δ / ln Δ⌉₊` and
`G.chromaticNumber ≤ ⌈explicitJMConstant * Δ / ln Δ⌉₊`). -/
theorem johansson_molloy_explicit_all_delta {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    {Δ : ℕ} (hΔ2 : 2 ≤ Δ) (hΔ : G.maxDegree ≤ Δ) :
    IsChoosable G ⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      listChromaticNumber G ≤ ⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      G.Colorable ⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ ∧
      G.chromaticNumber ≤ ⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ := by
  have hlog_pos : 0 < Real.log (Δ : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (by omega : 1 < Δ)
  have hchoos : IsChoosable G ⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ := by
    by_cases hlarge : deltaZero 1 ≤ Δ
    · have h1 := johansson_molloy_isChoosable hcf zero_lt_one hlarge hΔ
      apply h1.mono
      apply Nat.ceil_mono
      apply div_le_div_of_nonneg_right _ hlog_pos.le
      have hC := two_lt_explicitJMConstant
      have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
      nlinarith
    · have hlt : Δ < deltaZero 1 := lt_of_not_ge hlarge
      have hgreedy := isChoosable_maxDegree_succ hΔ
      apply hgreedy.mono
      have hlog_le : Real.log (Δ : ℝ) ≤ Real.log (deltaZero 1 : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hlt.le
      have h2Δ : (2 * (Δ : ℝ)) ≤ explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ) := by
        unfold explicitJMConstant
        rw [le_div_iff₀ hlog_pos]
        have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
        nlinarith
      have hsucc_le : (Δ + 1 : ℝ) ≤ 2 * (Δ : ℝ) := by
        have hΔ2r : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ2
        linarith
      have hceil :
          (Δ + 1 : ℝ) ≤ (⌈explicitJMConstant * (Δ : ℝ) / Real.log (Δ : ℝ)⌉₊ : ℝ) :=
        le_trans hsucc_le (le_trans h2Δ (Nat.le_ceil _))
      exact_mod_cast hceil
  exact ⟨hchoos, hchoos.listChromaticNumber_le, hchoos.colorable,
    hchoos.colorable.chromaticNumber_le⟩

end Papers.arxiv_2111_06214
