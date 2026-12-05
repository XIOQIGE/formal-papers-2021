module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jurgen Aliaj, Michael Molloy, "Adaptable
   and conflict colouring multigraphs with no cycles of length three or four", arXiv:2107.04253
   (v1), https://arxiv.org/abs/2107.04253, DOI: https://doi.org/10.1002/jgt.22956. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04253.Parameters

/-!
# Asymptotic Analysis of the Wasteful Colouring Sequences (`arXiv:2107.04253v1`)

Proves concentration-tail inequalities above `thresh ε Δ`, strict monotonicity of $T_i / L_i$,
two-sided bounds on $\mathrm{Keep}_i$, sublinear proximity between $(L_i, T_i)$ and $(L'_i, T'_i)$,
and existence of the stopping step $i^\ast$ satisfying $T_{i^\ast} < L_{i^\ast} / 8$ and
$1 \le L_{i^\ast}$ for Aliaj and Molloy (`arXiv:2107.04253v1`).

## Main declarations

- **Concentration & tail bounds**: `thresh_concentration_bounds`, `thresh_downstream_bounds`.
- **Ratio monotonicity**: `LSeq_pos_of_deltaThreshold`, `TSeq_pos_of_deltaThreshold`,
  `ratio_le_ratio_zero_of_deltaThreshold`, `ratio_strict_decreasing_of_deltaThreshold`,
  `ratio_strict_decreasing`.
- **Keep-probability & proximity**: `keepSeq_bounds_of_deltaThreshold`, `keepSeq_bounds`,
  `LSeq_sub_LPrimeSeq_le_of_deltaThreshold`, `LSeq_sub_LPrimeSeq_le`,
  `TSeq_sub_TPrimeSeq_le_of_deltaThreshold`, `TSeq_sub_TPrimeSeq_le`.
- **Stopping step existence**: `exists_stopping_step_of_deltaThreshold`, `exists_stopping_step`.

## Source correspondence

`arXiv:2107.04253v1`: `` (`thresh_concentration_bounds`,
`thresh_downstream_bounds`); `` (`LSeq_pos_of_deltaThreshold`,
`TSeq_pos_of_deltaThreshold`, `ratio_le_ratio_zero_of_deltaThreshold`,
`ratio_strict_decreasing_of_deltaThreshold`, `ratio_strict_decreasing`); ``,
`` (`keepSeq_bounds_of_deltaThreshold`, `keepSeq_bounds`);
`` (`LSeq_sub_LPrimeSeq_le`, `TSeq_sub_TPrimeSeq_le`);
`` (`exists_stopping_step_of_deltaThreshold`, `exists_stopping_step`).

## Source notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2107_04253

private lemma log_nat_pos {Δ : ℕ} (hΔ : 2 ≤ Δ) : 0 < Real.log (Δ : ℝ) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
private lemma mul_exp_neg_le_one (ε : ℝ) : ε * Real.exp (-ε) ≤ 1 := by
  have h : ε ≤ Real.exp ε := by linarith [Real.add_one_le_exp ε]
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
private lemma rpow_one_sub_split {x q : ℝ} (hx : 0 < x) : x ^ (1 - q) = x * x ^ (-q) := by
  rw [show 1 - q = 1 + (-q) by ring, Real.rpow_add hx, Real.rpow_one]

/-! ### 1. Power and Exponential Tail Bounds Above `thresh` -/

private lemma exp_neg_two_log_sq_four_lt {Δ : ℕ} (hΔp : (0 : ℝ) < (Δ : ℝ)) {c y : ℝ}
    (hc0 : 0 < c) (hc4 : c ≤ 4) (hy : 2 * Real.log (Δ : ℝ) ^ 2 + 4 ≤ y) :
    c * Real.exp (-y) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  have : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp4 : (16 : ℝ) < Real.exp 4 := by
    have : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
    linarith [show (Real.exp 1) ^ 4 = Real.exp 4 by rw [← Real.exp_nat_mul]; norm_num]
  have hinv : c * Real.exp (-4) < 1 / 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; nlinarith
  calc _ ≤ c * Real.exp (-4 + -2 * Real.log (Δ : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hc0.le
    _ = c * Real.exp (-4) * Real.exp (-2 * Real.log (Δ : ℝ) ^ 2) := by rw [Real.exp_add]; ring
    _ < (1 / 4 : ℝ) * Real.exp (-2 * Real.log (Δ : ℝ) ^ 2) :=
        mul_lt_mul_of_pos_right hinv (Real.exp_pos _)
    _ ≤ _ := by
        rw [Real.rpow_def_of_pos hΔp, mul_comm (Real.log (Δ : ℝ)),
          show -Real.log (Δ : ℝ) * Real.log (Δ : ℝ) = -Real.log (Δ : ℝ) ^ 2 by ring]
        gcongr; nlinarith

/-- Sharp `1 / 16` Talagrand and `1 / 12` Chernoff slack bounds for `x ≥ thresh ε Δ`. -/
theorem thresh_concentration_bounds {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {x : ℝ} (hx : thresh ε Δ ≤ x) :
    50 * x ^ (1 - beta ε) + 384 * x ^ (1 - 2 * beta ε) ≤ (1 / 16 : ℝ) * x ^ (1 - beta ε / 2) ∧
      4 * Real.exp (-x ^ beta ε / 24576) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) ∧
      x ^ (1 / 2 : ℝ) ≤
        (1 / 12 : ℝ) * x ^ (1 / 2 + beta ε / 2) - constK ε * x ^ (1 / 2 - beta ε) ∧
      constK ε * x ^ (1 / 2 - beta ε) ≤ (1 / 24 : ℝ) * x ^ (1 - beta ε / 2) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have h1 : 1 ≤ x := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
  have hxpos : 0 < x := by linarith
  have hβ := beta_pos hε; have hβ2 := beta_lt_half hε
  have hb4 : 50 * x ^ (1 - beta ε) + 384 * x ^ (1 - 2 * beta ε) ≤
      (1 / 16 : ℝ) * x ^ (1 - beta ε / 2) := by
    have hpow8 := ((deltaThreshold_aux_bounds hε hΔ).2.1.trans (Real.rpow_le_rpow
      (thresh_pos ε h2).le hx (by linarith))).trans (Real.rpow_le_rpow_of_exponent_le h1
      (by linarith : beta ε / 8 ≤ beta ε / 2))
    have hneg1 : x ^ (-beta ε / 2) ≤ 1 / 6944 := by
      rw [show (-beta ε / 2 : ℝ) = -(beta ε / 2) by ring, Real.rpow_neg hxpos.le, one_div]
      exact (inv_le_inv₀ (by positivity) (by positivity)).2 hpow8
    have hneg2 := Real.rpow_le_rpow_of_exponent_le h1
      (by linarith : -3 * beta ε / 2 ≤ -beta ε / 2)
    rw [show x ^ (1 - beta ε) = x ^ (-beta ε / 2) * x ^ (1 - beta ε / 2) by
        rw [← Real.rpow_add hxpos]; congr 1; ring,
      show x ^ (1 - 2 * beta ε) = x ^ (-3 * beta ε / 2) * x ^ (1 - beta ε / 2) by
        rw [← Real.rpow_add hxpos]; congr 1; ring]
    nlinarith [Real.rpow_pos_of_pos hxpos (1 - beta ε / 2)]
  have hxβ_tal := Real.rpow_le_rpow (thresh_pos ε h2).le hx hβ.le
  have hxβ24 := (deltaThreshold_aux_bounds hε hΔ).2.2.2.2.2.1.trans hxβ_tal
  have hK24 : 24 * constK ε ≤ x ^ beta ε := by
    nlinarith [le_max_right (1 : ℝ) (constK ε), (constK_pos hε).le]
  have hb8 : x ^ (1 / 2 : ℝ) ≤
      (1 / 12 : ℝ) * x ^ (1 / 2 + beta ε / 2) - constK ε * x ^ (1 / 2 - beta ε) := by
    have h24 : (24 : ℝ) ≤ thresh ε Δ ^ (beta ε / 8) := by
      linarith [(deltaThreshold_aux_bounds hε hΔ).2.1]
    have hx24 := (h24.trans (Real.rpow_le_rpow (thresh_pos ε h2).le hx (by linarith))).trans
      (Real.rpow_le_rpow_of_exponent_le h1 (by linarith : beta ε / 8 ≤ beta ε / 2))
    have hKneg : constK ε * x ^ (-beta ε) ≤ 1 := by
      rw [Real.rpow_neg hxpos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
      linarith [(constK_pos hε).le]
    rw [show x ^ (1 / 2 + beta ε / 2) = x ^ (beta ε / 2) * x ^ (1 / 2 : ℝ) by
        rw [Real.rpow_add hxpos, mul_comm], show x ^ (1 / 2 - beta ε) =
        x ^ (-beta ε) * x ^ (1 / 2 : ℝ) by rw [sub_eq_add_neg, Real.rpow_add hxpos, mul_comm]]
    nlinarith [Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ)]
  have hb24 : constK ε * x ^ (1 / 2 - beta ε) ≤ (1 / 24 : ℝ) * x ^ (1 - beta ε / 2) := by
    have hpow := hK24.trans (Real.rpow_le_rpow_of_exponent_le h1
      (by linarith : beta ε ≤ 1 / 2 + beta ε / 2))
    have hneg : constK ε * x ^ (-(1 / 2 + beta ε / 2)) ≤ 1 / 24 := by
      rw [Real.rpow_neg hxpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)]
      linarith
    rw [show x ^ (1 / 2 - beta ε) = x ^ (-(1 / 2 + beta ε / 2)) * x ^ (1 - beta ε / 2) by
        rw [← Real.rpow_add hxpos]; congr 1; ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hneg (Real.rpow_nonneg hxpos.le _)
  have htal := (deltaThreshold_aux_bounds hε hΔ).2.2.1
  have hb_exp : 4 * Real.exp (-x ^ beta ε / 24576) <
      (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
    simpa [neg_div] using (exp_neg_two_log_sq_four_lt hΔp (by norm_num) le_rfl
      (by nlinarith : 2 * Real.log (Δ : ℝ) ^ 2 + 4 ≤ x ^ beta ε / 24576))
  exact ⟨hb4, hb_exp, hb8, hb24⟩
/-- Combined real-power and concentration-tail bounds for `x ≥ thresh ε Δ`. -/
theorem thresh_downstream_bounds {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {x : ℝ} (hx : thresh ε Δ ≤ x) :
    3 * x ^ (-1 / 2 : ℝ) ≤ x ^ (-1 / 3 : ℝ) ∧
      x ^ (2 / 3 : ℝ) * Real.log (Δ : ℝ) ^ (1 / 3 : ℝ) ≤ x ^ (3 / 4 : ℝ) ∧
      x ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * x ^ (1 - beta ε / 2) ∧
      40 * x ^ (1 - beta ε) + 256 * x ^ (1 - 2 * beta ε) ≤ (1 / 8 : ℝ) * x ^ (1 - beta ε / 2) ∧
      4 * Real.exp (-x ^ beta ε / 4096) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) ∧
      x ^ (1 / 2 : ℝ) ≤ (1 / 4 : ℝ) * x ^ (1 / 2 + beta ε / 2) - constK ε * x ^ (1 / 2 - beta ε) ∧
      max 1 (constK ε) * Real.exp 2 ≤ x ^ beta ε ∧
      2 * Real.exp (-x ^ (1 / 2 : ℝ)) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := ten_le_log_of_deltaThreshold_lt hε hΔ
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hxpos : 0 < x := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
  have hβ := beta_pos hε; have hβ2 := beta_lt_half hε
  have hb1 : 3 * x ^ (-1 / 2 : ℝ) ≤ x ^ (-1 / 3 : ℝ) :=
    (mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ x ^ (1 / 6 : ℝ) by
      rw [show (3 : ℝ) = ((3 : ℝ) ^ 6) ^ (1 / 6 : ℝ) by
        rw [← Real.rpow_natCast (3 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_le_rpow (by positivity)
        (by norm_num; linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]) (by norm_num))
      (by positivity)).trans_eq (by rw [← Real.rpow_add hxpos]; congr 1; norm_num)
  have hb2 : x ^ (2 / 3 : ℝ) * Real.log (Δ : ℝ) ^ (1 / 3 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
    (mul_le_mul_of_nonneg_left (show Real.log (Δ : ℝ) ^ (1 / 3 : ℝ) ≤ x ^ (1 / 12 : ℝ) by
      rw [show Real.log (Δ : ℝ) ^ (1 / 3 : ℝ) = (Real.log (Δ : ℝ) ^ 4) ^ (1 / 12 : ℝ) by
        rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (log_nat_pos h2).le]; norm_num]
      exact Real.rpow_le_rpow (by positivity)
        ((log_pow_four_le_thresh_of_deltaThreshold_lt hε hΔ).trans hx) (by norm_num))
      (Real.rpow_nonneg hxpos.le _)).trans_eq (by rw [← Real.rpow_add hxpos]; congr 1; norm_num)
  have hb3 : x ^ (3 / 4 : ℝ) ≤ (1 / 2 : ℝ) * x ^ (1 - beta ε / 2) := by
    have hp := (deltaThreshold_aux_bounds hε hΔ).2.2.2.2.2.2.2.trans
      (Real.rpow_le_rpow (thresh_pos ε h2).le hx (by linarith))
    calc _ = (1 / 2 : ℝ) * (2 * x ^ (3 / 4 : ℝ)) := by ring
      _ ≤ (1 / 2 : ℝ) * (x ^ (1 / 4 - beta ε / 2) * x ^ (3 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by norm_num)
      _ = _ := by rw [← Real.rpow_add hxpos]; congr 2; ring
  have hb4 : 40 * x ^ (1 - beta ε) + 256 * x ^ (1 - 2 * beta ε) ≤
      (1 / 8 : ℝ) * x ^ (1 - beta ε / 2) := by
    linarith [(thresh_concentration_bounds hε hΔ hx).1, Real.rpow_nonneg hxpos.le (1 - beta ε),
      Real.rpow_nonneg hxpos.le (1 - 2 * beta ε), Real.rpow_nonneg hxpos.le (1 - beta ε / 2)]
  have hb6 : x ^ (1 / 2 : ℝ) ≤
      (1 / 4 : ℝ) * x ^ (1 / 2 + beta ε / 2) - constK ε * x ^ (1 / 2 - beta ε) := by
    linarith [(thresh_concentration_bounds hε hΔ hx).2.2.1,
      Real.rpow_nonneg hxpos.le (1 / 2 + beta ε / 2)]
  have hxβ_tal := Real.rpow_le_rpow (thresh_pos ε h2).le hx hβ.le
  have hb5 : 4 * Real.exp (-x ^ beta ε / 4096) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
    have htal := (deltaThreshold_aux_bounds hε hΔ).2.2.1
    simpa [neg_div] using exp_neg_two_log_sq_four_lt hΔp (by norm_num) le_rfl
      (by nlinarith : 2 * Real.log (Δ : ℝ) ^ 2 + 4 ≤ x ^ beta ε / 4096)
  have hxβ : max 1 (constK ε) * Real.exp 2 ≤ x ^ beta ε := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.one_sub_le_exp_neg (1 / 2 : ℝ)]
    have hhalf_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hhalf (Real.exp_pos (1 / 2 : ℝ)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    have hexp2_lt : Real.exp 2 < 24 := by
      have : Real.exp 2 = (Real.exp (1 / 2 : ℝ)) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hhalf_sq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 4 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hxβ24 := (deltaThreshold_aux_bounds hε hΔ).2.2.2.2.2.1.trans hxβ_tal
    nlinarith [show (0 : ℝ) ≤ max 1 (constK ε) by positivity]
  have hb8 : 2 * Real.exp (-x ^ (1 / 2 : ℝ)) < (1 / 4 : ℝ) * (Δ : ℝ) ^ (-Real.log (Δ : ℝ)) := by
    have h18 := (deltaThreshold_aux_bounds hε hΔ).2.2.2.2.2.2.1.trans
      (Real.rpow_le_rpow (thresh_pos ε h2).le hx (by norm_num))
    exact exp_neg_two_log_sq_four_lt hΔp (by norm_num) (by norm_num)
      (by nlinarith : 2 * Real.log (Δ : ℝ) ^ 2 + 4 ≤ x ^ (1 / 2 : ℝ))
  exact ⟨hb1, hb2, hb3, hb4, hb5, hb6, hxβ, hb8⟩

/-! ### 2. Strict Monotonicity of $T_i / L_i$ -/

private lemma rpow_neg_le_of_le {x a p : ℝ} (ha : 0 < a) (hx : a ≤ x) (hp : 0 ≤ p) :
    x ^ (-p) ≤ a ^ (-p) := by
  rw [Real.rpow_neg (ha.trans_le hx).le, Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha p) (Real.rpow_le_rpow ha.le hx hp)

private lemma keepSeq_ge_exp_div {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (hLi : thresh ε Δ ≤ LSeq ε Δ i) (hTi : 0 ≤ TSeq ε Δ i) {B : ℝ}
    (hr : TSeq ε Δ i / LSeq ε Δ i ≤ Real.log (Δ : ℝ) * B) :
    Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) * B) ≤ keepSeq ε Δ i := by
  have hlog := log_nat_pos (two_le_of_deltaThreshold_lt hε hΔ)
  have hcK : 0 ≤ constK ε * (1 + ε * Real.exp (-ε) / 20) := by
    have := (constK_pos hε).le; have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; positivity
  have hmul : constK ε * (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ i /
      (LSeq ε Δ i * Real.log (Δ : ℝ)) ≤ constK ε * (1 + ε * Real.exp (-ε) / 20) * B := calc
    _ = (constK ε * (1 + ε * Real.exp (-ε) / 20) / Real.log (Δ : ℝ)) *
          (TSeq ε Δ i / LSeq ε Δ i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (div_nonneg hcK hlog.le)
    _ = _ := by field_simp [hlog.ne']
  exact (Real.exp_le_exp.2 (by linarith [show -constK ε * (1 + ε * Real.exp (-ε) / 20) * B =
      -(constK ε * (1 + ε * Real.exp (-ε) / 20) * B) by ring, show -constK ε *
      (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ i / (LSeq ε Δ i * Real.log (Δ : ℝ)) = -(constK ε *
      (1 + ε * Real.exp (-ε) / 20) * TSeq ε Δ i / (LSeq ε Δ i * Real.log (Δ : ℝ))) by ring])).trans
    (keepStep_ge_exp_of_thresh_le hε hΔ hLi hTi)
private lemma keepSeq_ge_half_of_ratio {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (hLi : thresh ε Δ ≤ LSeq ε Δ i) (hTi : 0 ≤ TSeq ε Δ i)
    (hr : TSeq ε Δ i / LSeq ε Δ i ≤ T₀ ε Δ / L₀ ε Δ) :
    Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ≤
      keepSeq ε Δ i := by
  have hk := keepSeq_ge_exp_div hε hΔ hLi hTi (B := 1 / (Real.sqrt 2 + ε / 2) ^ 2)
    (hr.trans_eq (by rw [T₀_div_L₀ hε (two_le_of_deltaThreshold_lt hε hΔ),
      div_eq_mul_one_div (Real.log (Δ : ℝ))]))
  rwa [show -constK ε * (1 + ε * Real.exp (-ε) / 20) * (1 / (Real.sqrt 2 + ε / 2) ^ 2) =
    -constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2 by ring] at hk
private lemma keepSeq_le_one_of_thresh {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hLi : thresh ε Δ ≤ LSeq ε Δ i) (hTi : 0 ≤ TSeq ε Δ i) :
    keepSeq ε Δ i ≤ 1 := by
  have hv := keepStep_valid_of_thresh_le hε hΔ hLi
  rw [keepSeq_eq_of_nonneg ε Δ i (by linarith [hv.2])]
  have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; have := (constK_pos hε).le
  have := log_nat_pos (two_le_of_deltaThreshold_lt hε hΔ)
  have : 0 < LSeq ε Δ i := by linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
  exact Real.rpow_le_one (by linarith [hv.2]) (by linarith [show 0 ≤ constK ε *
    (1 + ε * Real.exp (-ε) / 30) / (LSeq ε Δ i * Real.log (Δ : ℝ)) by positivity]) hTi
private lemma ratio_induction_aux {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    ∀ i : ℕ, (∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
        (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
      0 < LSeq ε Δ i ∧ 0 < TSeq ε Δ i ∧ TSeq ε Δ i / LSeq ε Δ i ≤ T₀ ε Δ / L₀ ε Δ ∧
        (1 ≤ i → TSeq ε Δ i / LSeq ε Δ i < TSeq ε Δ (i - 1) / LSeq ε Δ (i - 1))
  | 0, _ => by have h2 := two_le_of_deltaThreshold_lt hε hΔ
               exact ⟨L₀_pos hε h2, T₀_pos hε h2, le_rfl, fun h0 ↦ by omega⟩
  | m + 1, h => by
    obtain ⟨hLm_pos, hTm_pos, hrm_le, _⟩ :=
      ratio_induction_aux hε hΔ m fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    obtain ⟨hLm_th, hTm_th, _⟩ := h m (Nat.lt_succ_self m)
    have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
    have hβ0 := beta_pos hε; have hcK := constK_pos hε
    have hth := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
    have hL1 : 1 ≤ LSeq ε Δ m := by linarith
    have hT1 : 1 ≤ TSeq ε Δ m := by linarith
    have hkeep_lb : (1 / 2 : ℝ) ≤ keepSeq ε Δ m :=
      (half_le_exp_constK_bound hε).trans (keepSeq_ge_half_of_ratio hε hΔ hLm_th hTm_pos.le hrm_le)
    have hLm_β2 : LSeq ε Δ m ^ (-beta ε / 2) ≤ 1 / 4 := by
      have hp1 := (deltaThreshold_aux_bounds hε hΔ).2.1.trans
        (Real.rpow_le_rpow (thresh_pos ε h2).le hLm_th (by linarith))
      have hp2 : 4 ≤ LSeq ε Δ m ^ (beta ε / 2) :=
        le_trans (by linarith) (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      rw [show (-beta ε / 2 : ℝ) = -(beta ε / 2) by ring, Real.rpow_neg hLm_pos.le, one_div]
      exact (inv_le_inv₀ (Real.rpow_pos_of_pos hLm_pos _) (by norm_num)).2 hp2
    have hfac_pos : 0 < keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2) := by linarith
    have hL_eq : LSeq ε Δ (m + 1) = LSeq ε Δ m * (keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2)) := by
      rw [LSeq_succ_eq_of_nonneg hLm_pos.le, rpow_one_sub_split hLm_pos,
        show -(beta ε / 2) = -beta ε / 2 by ring, mul_sub]
    have hkeep_le1 := keepSeq_le_one_of_thresh hε hΔ hLm_th hTm_pos.le
    have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
    have hTsucc_pos : 0 < TSeq ε Δ (m + 1) := by
      rw [TSeq_succ_eq_of_nonneg hTm_pos.le]
      have : 0 < 1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ m := by nlinarith
      positivity [Real.rpow_pos_of_pos hTm_pos (1 - beta ε / 2)]
    have hstep_a : keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (1 - beta ε / 8) ≤
        TSeq ε Δ m * (constK ε / Real.log (Δ : ℝ)) * keepSeq ε Δ m ^ 2 := by
      have hTm8 : Real.log (Δ : ℝ) / constK ε ≤ TSeq ε Δ m ^ (beta ε / 8) := (div_le_iff₀ hcK).2
        ((deltaThreshold_aux_bounds hε hΔ).1.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
          (thresh_pos ε h2).le hTm_th (by positivity)) hcK.le).trans_eq (mul_comm _ _)))
      have hmul : TSeq ε Δ m ^ (1 - beta ε / 8) ≤ TSeq ε Δ m * (constK ε / Real.log (Δ : ℝ)) := by
        rw [rpow_one_sub_split hTm_pos]; refine mul_le_mul_of_nonneg_left ?_ hTm_pos.le
        rw [Real.rpow_neg hTm_pos.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hTm_pos _)]
        have : 1 ≤ TSeq ε Δ m ^ (beta ε / 8) * (constK ε / Real.log (Δ : ℝ)) := by
          rwa [← div_le_iff₀ (div_pos hcK hlog), one_div, inv_div]
        linarith
      exact (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)).trans_eq (by ring)
    have hstep_b : TSeq ε Δ m ^ (1 - beta ε / 4) ≤
        keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (1 - beta ε / 8) - TSeq ε Δ m ^ (1 - beta ε / 2) := by
      have hTm8 := (deltaThreshold_aux_bounds hε hΔ).2.1.trans
        (Real.rpow_le_rpow (thresh_pos ε h2).le hTm_th (by positivity))
      have hTneg := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith : -beta ε / 4 ≤ 0)
      have hk2 : 1 / 4 ≤ keepSeq ε Δ m ^ 2 := by nlinarith
      have hmul2 : 2 ≤ keepSeq ε Δ m ^ 2 * TSeq ε Δ m ^ (beta ε / 8) := by
        nlinarith [Real.rpow_nonneg hTm_pos.le (beta ε / 8)]
      have hres := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ keepSeq ε Δ m ^ 2 *
        TSeq ε Δ m ^ (beta ε / 8) - TSeq ε Δ m ^ (-beta ε / 4))
        (Real.rpow_nonneg hTm_pos.le (1 - beta ε / 4))
      rw [one_mul, sub_mul, mul_assoc] at hres
      rwa [show 1 - beta ε / 8 = beta ε / 8 + (1 - beta ε / 4) by ring, Real.rpow_add hTm_pos,
        show 1 - beta ε / 2 = -beta ε / 4 + (1 - beta ε / 4) by ring, Real.rpow_add hTm_pos]
    have hstep_c : (TSeq ε Δ m / LSeq ε Δ m) ^ (beta ε / 2) < TSeq ε Δ m ^ (beta ε / 4) := by
      have hlt1 := Real.rpow_lt_rpow (div_nonneg hTm_pos.le hLm_pos.le)
        (lt_of_le_of_lt hrm_le (T₀_div_L₀_lt_log hε h2)) (by linarith : 0 < beta ε / 2)
      have hlog1 : 1 ≤ Real.log (Δ : ℝ) := by linarith [ten_le_log_of_deltaThreshold_lt hε hΔ]
      have hlog2 : Real.log (Δ : ℝ) ^ 2 ≤ TSeq ε Δ m :=
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hlog1 (n := 2))).trans
          ((show _ = Real.log (Δ : ℝ) ^ 4 by ring).trans_le
            ((log_pow_four_le_thresh_of_deltaThreshold_lt hε hΔ).trans hTm_th))
      have hpow_eq : Real.log (Δ : ℝ) ^ (beta ε / 2) = (Real.log (Δ : ℝ) ^ 2) ^ (beta ε / 4) := by
        rw [← Real.rpow_natCast (Real.log (Δ : ℝ)) 2, ← Real.rpow_mul (by linarith)]; congr 1; ring
      exact lt_of_lt_of_le hlt1 (hpow_eq ▸ Real.rpow_le_rpow (by positivity) hlog2 (by linarith))
    have hstep_d : TSeq ε Δ m * LSeq ε Δ m ^ (-beta ε / 2) < TSeq ε Δ m ^ (1 - beta ε / 4) := by
      have hmul := mul_lt_mul_of_pos_left hstep_c (Real.rpow_pos_of_pos hTm_pos (1 - beta ε / 2))
      rwa [Real.div_rpow hTm_pos.le hLm_pos.le, mul_div_assoc', ← Real.rpow_add hTm_pos,
        show 1 - beta ε / 2 + beta ε / 2 = 1 by ring, Real.rpow_one, div_eq_mul_inv,
        ← Real.rpow_neg hLm_pos.le, show -(beta ε / 2) = -beta ε / 2 by ring,
        ← Real.rpow_add hTm_pos, show 1 - beta ε / 2 + beta ε / 4 = 1 - beta ε / 4 by ring] at hmul
    have hT_lt : TSeq ε Δ (m + 1) < TSeq ε Δ m * (keepSeq ε Δ m - LSeq ε Δ m ^ (-beta ε / 2)) := by
      rw [TSeq_succ_eq_of_nonneg hTm_pos.le]; linarith
    have hratio_lt : TSeq ε Δ (m + 1) / LSeq ε Δ (m + 1) < TSeq ε Δ m / LSeq ε Δ m :=
      (div_lt_iff₀ (by rw [hL_eq]; exact mul_pos hLm_pos hfac_pos)).2
        (hT_lt.trans_eq (by rw [hL_eq]; field_simp [hLm_pos.ne']))
    exact ⟨by rw [hL_eq]; exact mul_pos hLm_pos hfac_pos, hTsucc_pos, hratio_lt.le.trans hrm_le,
      fun _ ↦ by simpa using hratio_lt⟩
/-- Positivity of `LSeq ε Δ i` when preceding steps exceed `thresh ε Δ` with `LSeq / 8 ≤ TSeq`. -/
theorem LSeq_pos_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
      (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) : 0 < LSeq ε Δ i := (ratio_induction_aux hε hΔ i h).1
/-- Positivity of `TSeq ε Δ i` when preceding steps exceed `thresh ε Δ` with `LSeq / 8 ≤ TSeq`. -/
theorem TSeq_pos_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ} (hΔ : deltaThreshold ε < Δ)
    (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
      (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) : 0 < TSeq ε Δ i := (ratio_induction_aux hε hΔ i h).2.1
/-- Ratio bound `TSeq ε Δ i / LSeq ε Δ i ≤ T₀ ε Δ / L₀ ε Δ` above `deltaThreshold ε`. -/
theorem ratio_le_ratio_zero_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    TSeq ε Δ i / LSeq ε Δ i ≤ T₀ ε Δ / L₀ ε Δ := (ratio_induction_aux hε hΔ i h).2.2.1
/-- Strict decrease of `TSeq ε Δ i / LSeq ε Δ i` for `1 ≤ i` above `deltaThreshold ε`. -/
theorem ratio_strict_decreasing_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hi : 1 ≤ i) (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    TSeq ε Δ i / LSeq ε Δ i < TSeq ε Δ (i - 1) / LSeq ε Δ (i - 1) :=
  (ratio_induction_aux hε hΔ i h).2.2.2 hi
/-- Existential degree-threshold form of strict monotonicity of `TSeq / LSeq` for `1 ≤ i`. -/
theorem ratio_strict_decreasing : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ Δ > Δ₀, ∀ i, 1 ≤ i →
      (∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
        (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
      TSeq ε Δ i / LSeq ε Δ i < TSeq ε Δ (i - 1) / LSeq ε Δ (i - 1) :=
  fun _ hε ↦ ⟨deltaThreshold _, fun _ hΔ _ hi h ↦
    ratio_strict_decreasing_of_deltaThreshold hε hΔ hi h⟩

/-! ### 3. Upper and Lower Bounds on `keepSeq` -/

/-- Two-sided bounds on `keepSeq ε Δ i` above `deltaThreshold ε`. -/
theorem keepSeq_bounds_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (h : ∀ j ≤ i, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    (1 / 2 : ℝ) ≤ Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ∧
      Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ≤
        keepSeq ε Δ i ∧ keepSeq ε Δ i ≤ 1 - constK ε / (10 * Real.log (Δ : ℝ)) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2; have hi := h i le_rfl
  have hr_le := ratio_le_ratio_zero_of_deltaThreshold hε hΔ fun j hj ↦ h j hj.le
  have hLi_pos := lt_of_lt_of_le (thresh_pos ε h2) hi.1
  have hTi_pos := lt_of_lt_of_le (thresh_pos ε h2) hi.2.1
  have hub : keepSeq ε Δ i ≤ 1 - constK ε / (10 * Real.log (Δ : ℝ)) := by
    have hv := keepStep_valid_of_thresh_le hε hΔ hi.1
    rw [keepSeq_eq_of_nonneg ε Δ i (by linarith [hv.2])]
    set a := constK ε * (1 + ε * Real.exp (-ε) / 30) / (LSeq ε Δ i * Real.log (Δ : ℝ))
    have hexp_a : (1 - a) ^ TSeq ε Δ i ≤ Real.exp (-a * TSeq ε Δ i) :=
      (Real.rpow_le_rpow (by linarith [hv.2]) (Real.one_sub_le_exp_neg a) hTi_pos.le).trans_eq
        (by rw [← Real.exp_mul])
    have haT : constK ε / (8 * Real.log (Δ : ℝ)) ≤ a * TSeq ε Δ i := by
      have hratio : (1 / 8 : ℝ) ≤ TSeq ε Δ i / LSeq ε Δ i :=
        (le_div_iff₀ hLi_pos).2 (by linarith [hi.2.2])
      have := mul_nonneg hε.le (Real.exp_pos (-ε)).le; have := (constK_pos hε).le
      calc _ = (constK ε / Real.log (Δ : ℝ)) * 1 * (1 / 8) := by ring
        _ ≤ (constK ε / Real.log (Δ : ℝ)) * (1 + ε * Real.exp (-ε) / 30) *
            (TSeq ε Δ i / LSeq ε Δ i) := by gcongr; linarith
        _ = a * TSeq ε Δ i := by dsimp [a]; ring
    set x := constK ε / (8 * Real.log (Δ : ℝ))
    have hx0 : 0 ≤ x := div_nonneg (constK_pos hε).le (by positivity)
    have hx_le : x ≤ 2 / 5 := by
      linarith [constK_div_log_le_of_deltaThreshold_lt hε hΔ,
        show x = (1 / 8 : ℝ) * (constK ε / Real.log (Δ : ℝ)) by dsimp [x]; ring]
    have hquad : x ^ 2 / 2 ≤ (1 / 5 : ℝ) * x := by nlinarith
    have h45 : constK ε / (10 * Real.log (Δ : ℝ)) = (4 / 5 : ℝ) * x := by dsimp [x]; ring
    exact (hexp_a.trans (Real.exp_le_exp.2 (by linarith))).trans
      ((exp_neg_le_one_sub_add_sq_div_two hx0).trans (by linarith))
  exact ⟨half_le_exp_constK_bound hε, keepSeq_ge_half_of_ratio hε hΔ hi.1 hTi_pos.le hr_le, hub⟩
/-- Existential degree-threshold form of the two-sided bounds on `keepSeq ε Δ i`. -/
theorem keepSeq_bounds : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ Δ > Δ₀, ∀ i,
    (∀ j ≤ i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
      (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
    (1 / 2 : ℝ) ≤ Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ∧
      Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2) ≤
        keepSeq ε Δ i ∧ keepSeq ε Δ i ≤ 1 - constK ε / (10 * Real.log (Δ : ℝ)) :=
  fun _ hε ↦ ⟨deltaThreshold _, fun _ hΔ _ h ↦ keepSeq_bounds_of_deltaThreshold hε hΔ h⟩

/-! ### 4. Proximity of $(L_i, T_i)$ and $(L'_i, T'_i)$ -/

private lemma thresh_half_le_TPrimeSeq {ε : ℝ} {Δ j : ℕ} (hε : 0 < ε)
    (hΔ : deltaThreshold ε < Δ) (hTj_th : thresh ε Δ ≤ TSeq ε Δ j) (hTp_pos : 0 < TPrimeSeq ε Δ j)
    (hdiff : TSeq ε Δ j - TPrimeSeq ε Δ j ≤ TPrimeSeq ε Δ j ^ (1 - beta ε / 4)) :
    thresh ε Δ / 2 ≤ TPrimeSeq ε Δ j := by
  by_contra hlt; push Not at hlt
  have hTp1 : 1 ≤ TPrimeSeq ε Δ j := by
    by_contra hlt1; push Not at hlt1
    linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ,
      Real.rpow_le_one hTp_pos.le hlt1.le (by linarith [beta_lt_half hε] : 0 ≤ 1 - beta ε / 4)]
  linarith [Real.rpow_le_self_of_one_le hTp1 (by linarith [beta_pos hε] : 1 - beta ε / 4 ≤ 1)]
private lemma thresh_half_rpow_quarter_ge {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) {A B : ℝ} {k : ℕ}
    (hbd : A * (2 : ℝ) ^ (beta ε / 4) * Real.log (Δ : ℝ) ^ k ≤ B * thresh ε Δ ^ (beta ε / 4)) :
    A * Real.log (Δ : ℝ) ^ k ≤ B * (thresh ε Δ / 2) ^ (beta ε / 4) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ
  have h2pos : 0 < (2 : ℝ) ^ (beta ε / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have h' : A * Real.log (Δ : ℝ) ^ k * (2 : ℝ) ^ (beta ε / 4) ≤ B * thresh ε Δ ^ (beta ε / 4) :=
    (show _ = A * (2 : ℝ) ^ (beta ε / 4) * Real.log (Δ : ℝ) ^ k by ring).trans_le hbd
  rw [div_eq_mul_inv, Real.mul_rpow (thresh_pos ε h2).le (by norm_num), Real.inv_rpow (by norm_num),
    ← mul_assoc]
  exact le_mul_inv_iff₀ h2pos |>.2 (by linarith)
private lemma rpow_beta_quarter_gap {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ)
    {z : ℝ} (hz1 : 9 / 20 ≤ z) (hz2 : z ≤ 1 - constK ε / (10 * Real.log (Δ : ℝ))) :
    beta ε * constK ε / (80 * Real.log (Δ : ℝ)) ≤ z ^ (1 - beta ε / 4) - z := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
  have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε; have hcK := (constK_pos hε).le
  have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
  have hnn : 0 ≤ constK ε / (10 * Real.log (Δ : ℝ)) := by positivity
  have hx10_ub : 1 - constK ε / (10 * Real.log (Δ : ℝ)) ≤ 1 := by linarith
  have hexp_neg1 : Real.exp (-1) ≤ 4 / 9 := by
    have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have he1 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
      have := mul_self_le_mul_self (by norm_num) h12
      rwa [← Real.exp_add, add_halves, (by norm_num : (3 / 2 : ℝ) * (3 / 2) = 9 / 4)] at this
    rw [Real.exp_neg]; exact (inv_anti₀ (by norm_num) he1).trans_eq (by norm_num)
  have hanti := rpow_one_sub_sub_self_antitone (by linarith : 0 ≤ beta ε / 4) (by linarith)
  have hk10_le : constK ε / (10 * Real.log (Δ : ℝ)) ≤ 1 / 3 := by
    linarith [show constK ε / (10 * Real.log (Δ : ℝ)) =
      (1 / 10 : ℝ) * (constK ε / Real.log (Δ : ℝ)) by ring]
  have hs := one_sub_rpow_one_sub_sub_ge (q := beta ε / 4) (by linarith) (by linarith)
    (by positivity) hk10_le
  have hslope : beta ε * constK ε / (80 * Real.log (Δ : ℝ)) ≤
      (1 - constK ε / (10 * Real.log (Δ : ℝ))) ^ (1 - beta ε / 4) -
        (1 - constK ε / (10 * Real.log (Δ : ℝ))) := by
    linarith [show (1 - beta ε / 4 / 2) * (constK ε / (10 * Real.log (Δ : ℝ))) =
      constK ε / (10 * Real.log (Δ : ℝ)) - beta ε * constK ε / (80 * Real.log (Δ : ℝ)) by ring]
  exact hslope.trans (hanti ⟨by linarith, hz2.trans hx10_ub⟩ ⟨by linarith, hx10_ub⟩ hz2)
private lemma close_equations_aux {ε : ℝ} (hε : 0 < ε) {Δ : ℕ} (hΔ : deltaThreshold ε < Δ) :
    ∀ i : ℕ, (∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
        (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
      0 < LSeq ε Δ i ∧ LSeq ε Δ i ≤ LPrimeSeq ε Δ i ∧
        LPrimeSeq ε Δ i - LSeq ε Δ i ≤ LPrimeSeq ε Δ i ^ (1 - beta ε / 4) ∧
        0 < TPrimeSeq ε Δ i ∧ TPrimeSeq ε Δ i ≤ TSeq ε Δ i ∧
        TSeq ε Δ i - TPrimeSeq ε Δ i ≤ TPrimeSeq ε Δ i ^ (1 - beta ε / 4)
  | 0, _ => by have h2 := two_le_of_deltaThreshold_lt hε hΔ; exact ⟨L₀_pos hε h2, le_rfl,
      by simpa using Real.rpow_nonneg (L₀_pos hε h2).le _, T₀_pos hε h2, le_rfl,
      by simpa using Real.rpow_nonneg (T₀_pos hε h2).le _⟩
  | m + 1, h => by
    obtain ⟨hLm_pos, hLm_le, hL_diff, hTpm_pos, hTm_ge, hT_diff⟩ :=
      close_equations_aux hε hΔ m fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
    have hβ0 := beta_pos hε; have hβ2 := beta_lt_half hε; have hcK := (constK_pos hε).le
    have hkb := keepSeq_bounds_of_deltaThreshold hε hΔ fun j hj ↦ h j (Nat.lt_succ_of_le hj)
    set k := keepSeq ε Δ m; have hk_half : 1 / 2 ≤ k := hkb.1.trans hkb.2.1
    have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ; have hk_ub := hkb.2.2
    have hk_gap := rpow_beta_quarter_gap hε hΔ (by linarith) hk_ub
    set x := k * (1 - constK ε / Real.log (Δ : ℝ) * k)
    have h10nn : 0 ≤ constK ε / (10 * Real.log (Δ : ℝ)) := by positivity
    have hk_le1 : k ≤ 1 := by linarith
    have h1xk_lb : 9 / 10 ≤ 1 - constK ε / Real.log (Δ : ℝ) * k := by nlinarith
    have hx_lb : 9 / 20 ≤ x := by dsimp [x]; nlinarith
    have hx_ub : x ≤ 1 - constK ε / (10 * Real.log (Δ : ℝ)) := by
      have : 0 ≤ constK ε / Real.log (Δ : ℝ) * k := by positivity
      exact (mul_le_of_le_one_right (by linarith) (by linarith)).trans hk_ub
    have hx_gap := rpow_beta_quarter_gap hε hΔ hx_lb hx_ub; have hm_th := h m (Nat.lt_succ_self m)
    have hth2 : 0 < thresh ε Δ / 2 := by linarith [thresh_pos ε h2]
    have hthresh_pow : 2 * (thresh ε Δ / 2) ^ (-beta ε / 4) ≤
        beta ε * constK ε / (80 * Real.log (Δ : ℝ)) := by
      have hdiv := thresh_half_rpow_quarter_ge hε hΔ (k := 1)
        (by simpa [pow_one] using (deltaThreshold_aux_bounds hε hΔ).2.2.2.1)
      rw [pow_one] at hdiv; rw [show (-beta ε / 4 : ℝ) = -(beta ε / 4) by ring,
        Real.rpow_neg hth2.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos hth2 _)
        (by positivity)]; linarith
    have hLsucc_pos := LSeq_pos_of_deltaThreshold hε hΔ h
    have hLsucc_le : LSeq ε Δ (m + 1) ≤ LPrimeSeq ε Δ (m + 1) := by
      rw [LSeq_succ_eq_of_nonneg hLm_pos.le, LPrimeSeq_succ]
      linarith [Real.rpow_nonneg hLm_pos.le (1 - beta ε / 2),
        mul_le_mul_of_nonneg_right hLm_le (by linarith : 0 ≤ k)]
    have hL_diff_succ :
        LPrimeSeq ε Δ (m + 1) - LSeq ε Δ (m + 1) ≤ LPrimeSeq ε Δ (m + 1) ^ (1 - beta ε / 4) := by
      rw [LPrimeSeq_succ, LSeq_succ_eq_of_nonneg hLm_pos.le]
      have hLerr : LSeq ε Δ m ^ (1 - beta ε / 2) ≤
          (k ^ (1 - beta ε / 4) - k) * LPrimeSeq ε Δ m ^ (1 - beta ε / 4) := by
        rw [show 1 - beta ε / 2 = -beta ε / 4 + (1 - beta ε / 4) by ring, Real.rpow_add hLm_pos]
        have hneg : LSeq ε Δ m ^ (-beta ε / 4) ≤ (thresh ε Δ / 2) ^ (-beta ε / 4) := by
          rw [show (-beta ε / 4 : ℝ) = -(beta ε / 4) by ring]
          exact rpow_neg_le_of_le hth2 (by linarith [hm_th.1, thresh_pos ε h2]) (by linarith)
        have hpow := Real.rpow_le_rpow hLm_pos.le hLm_le (by linarith : 0 ≤ 1 - beta ε / 4)
        exact (mul_le_mul hneg hpow (Real.rpow_nonneg hLm_pos.le _)
          (Real.rpow_nonneg hth2.le _)).trans (mul_le_mul_of_nonneg_right
          (by linarith [Real.rpow_nonneg hth2.le (-beta ε / 4)])
          (Real.rpow_nonneg (hLm_pos.le.trans hLm_le) _))
      rw [Real.mul_rpow (hLm_pos.le.trans hLm_le) (by linarith), mul_comm (LPrimeSeq ε Δ m ^ _)]
      linarith [mul_le_mul_of_nonneg_right hL_diff (by linarith : 0 ≤ k)]
    have hTpsucc_pos : 0 < TPrimeSeq ε Δ (m + 1) := by
      rw [TPrimeSeq_succ, mul_assoc]; exact mul_pos hTpm_pos (by linarith)
    have hTm_pos := lt_of_lt_of_le (thresh_pos ε h2) hm_th.2.1
    have hTsucc_ge : TPrimeSeq ε Δ (m + 1) ≤ TSeq ε Δ (m + 1) := by
      rw [TPrimeSeq_succ, TSeq_succ_eq_of_nonneg hTm_pos.le]
      have hmul := mul_le_mul_of_nonneg_right hTm_ge (by linarith : 0 ≤ x)
      dsimp [x] at hmul; linarith [Real.rpow_nonneg hTm_pos.le (1 - beta ε / 2)]
    have hT_diff_succ :
        TSeq ε Δ (m + 1) - TPrimeSeq ε Δ (m + 1) ≤ TPrimeSeq ε Δ (m + 1) ^ (1 - beta ε / 4) := by
      have hTp_half := thresh_half_le_TPrimeSeq hε hΔ hm_th.2.1 hTpm_pos hT_diff
      have hTm_le_2Tp : TSeq ε Δ m ≤ 2 * TPrimeSeq ε Δ m := by
        have hTp1 : 1 ≤ TPrimeSeq ε Δ m := by
          linarith [one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ]
        linarith [Real.rpow_le_self_of_one_le hTp1 (by linarith : 1 - beta ε / 4 ≤ 1)]
      have hTp_neg := rpow_neg_le_of_le hth2 hTp_half (by linarith : 0 ≤ beta ε / 4)
      rw [show -(beta ε / 4) = -beta ε / 4 by ring] at hTp_neg
      have hTerr : TSeq ε Δ m ^ (1 - beta ε / 2) ≤
          (x ^ (1 - beta ε / 4) - x) * TPrimeSeq ε Δ m ^ (1 - beta ε / 4) := calc
        _ ≤ (2 * TPrimeSeq ε Δ m) ^ (1 - beta ε / 2) :=
            Real.rpow_le_rpow hTm_pos.le hTm_le_2Tp (by linarith)
        _ = (2 : ℝ) ^ (1 - beta ε / 2) * TPrimeSeq ε Δ m ^ (1 - beta ε / 2) :=
            Real.mul_rpow (by norm_num) hTpm_pos.le
        _ ≤ 2 * TPrimeSeq ε Δ m ^ (1 - beta ε / 2) := by
            gcongr; exact Real.rpow_le_self_of_one_le (by norm_num) (by linarith)
        _ = 2 * TPrimeSeq ε Δ m ^ (-beta ε / 4) * TPrimeSeq ε Δ m ^ (1 - beta ε / 4) := by
            rw [mul_assoc, show 1 - beta ε / 2 = -beta ε / 4 + (1 - beta ε / 4) by ring,
              Real.rpow_add hTpm_pos]
        _ ≤ 2 * (thresh ε Δ / 2) ^ (-beta ε / 4) * TPrimeSeq ε Δ m ^ (1 - beta ε / 4) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (hthresh_pow.trans hx_gap)
            (Real.rpow_nonneg hTpm_pos.le _)
      rw [TSeq_succ_eq_of_nonneg hTm_pos.le, TPrimeSeq_succ, mul_assoc (TPrimeSeq ε Δ m),
        mul_assoc (TSeq ε Δ m),
        show (1 - constK ε / Real.log (Δ : ℝ) * k) * k = x by dsimp [x]; ring,
        Real.mul_rpow hTpm_pos.le (by linarith), mul_comm (TPrimeSeq ε Δ m ^ _)]
      linarith [mul_le_mul_of_nonneg_right hT_diff (by linarith : 0 ≤ x)]
    exact ⟨hLsucc_pos, hLsucc_le, hL_diff_succ, hTpsucc_pos, hTsucc_ge, hT_diff_succ⟩

/-- Proximity bound `|LSeq ε Δ i - LPrimeSeq ε Δ i| ≤ LPrimeSeq ε Δ i ^ (1 - beta ε / 4)`. -/
theorem LSeq_sub_LPrimeSeq_le_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    |LSeq ε Δ i - LPrimeSeq ε Δ i| ≤ LPrimeSeq ε Δ i ^ (1 - beta ε / 4) := by
  have hm := close_equations_aux hε hΔ i h
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hm.2.1)]; exact hm.2.2.1
/-- Proximity bound `|TSeq ε Δ i - TPrimeSeq ε Δ i| ≤ TPrimeSeq ε Δ i ^ (1 - beta ε / 4)`. -/
theorem TSeq_sub_TPrimeSeq_le_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ i : ℕ}
    (hΔ : deltaThreshold ε < Δ) (h : ∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    |TSeq ε Δ i - TPrimeSeq ε Δ i| ≤ TPrimeSeq ε Δ i ^ (1 - beta ε / 4) := by
  have hm := close_equations_aux hε hΔ i h
  rw [abs_of_nonneg (sub_nonneg.2 hm.2.2.2.2.1)]; exact hm.2.2.2.2.2
/-- Existential degree-threshold form of `|LSeq - LPrimeSeq| ≤ LPrimeSeq ^ (1 - beta ε / 4)`. -/
theorem LSeq_sub_LPrimeSeq_le : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ Δ > Δ₀, ∀ i,
      (∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
        (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
      |LSeq ε Δ i - LPrimeSeq ε Δ i| ≤ LPrimeSeq ε Δ i ^ (1 - beta ε / 4) :=
  fun _ hε ↦ ⟨deltaThreshold _, fun _ hΔ _ h ↦ LSeq_sub_LPrimeSeq_le_of_deltaThreshold hε hΔ h⟩
/-- Existential degree-threshold form of `|TSeq - TPrimeSeq| ≤ TPrimeSeq ^ (1 - beta ε / 4)`. -/
theorem TSeq_sub_TPrimeSeq_le : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ Δ > Δ₀, ∀ i,
      (∀ j < i, thresh ε Δ ≤ LSeq ε Δ j ∧ thresh ε Δ ≤ TSeq ε Δ j ∧
        (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) →
      |TSeq ε Δ i - TPrimeSeq ε Δ i| ≤ TPrimeSeq ε Δ i ^ (1 - beta ε / 4) :=
  fun _ hε ↦ ⟨deltaThreshold _, fun _ hΔ _ h ↦ TSeq_sub_TPrimeSeq_le_of_deltaThreshold hε hΔ h⟩

/-! ### 5. Stopping Step Existence -/

private lemma stopping_step_ratio_bound {ε : ℝ} (hε : 0 < ε) {Δ m : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hm : ∀ j ≤ m, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    let cK := Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2)
    let q := 1 - (constK ε / Real.log (Δ : ℝ)) * cK
    (∀ j ≤ m, TSeq ε Δ j / LSeq ε Δ j ≤
        (1 + ε * Real.exp (-ε) / 30) * (T₀ ε Δ / L₀ ε Δ) * q ^ j) ∧ 0 ≤ q ∧ q < 1 := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
  have hcK := constK_pos hε; have hKlog := constK_div_log_le_of_deltaThreshold_lt hε hΔ
  set cK := Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2)
  set q := 1 - (constK ε / Real.log (Δ : ℝ)) * cK
  have hcK_lb : 1 / 2 ≤ cK := half_le_exp_constK_bound hε
  have hcK_ub : cK ≤ 1 := by
    rw [show cK = (1 + ε * Real.exp (-ε) / 10)⁻¹ from exp_constK_bound_eq hε, inv_le_one_iff₀]
    right; linarith [mul_nonneg hε.le (Real.exp_pos (-ε)).le]
  have hq0 : 0 ≤ q := by dsimp [q]; nlinarith
  have hq1 : q < 1 := sub_lt_self 1 (by positivity)
  have hprime : ∀ j ≤ m, TPrimeSeq ε Δ j / LPrimeSeq ε Δ j ≤ (T₀ ε Δ / L₀ ε Δ) * q ^ j := by
    intro j hj; induction j with
    | zero => simp [LPrimeSeq_zero, TPrimeSeq_zero]
    | succ k ih =>
      have hk := Nat.le_of_succ_le hj
      have hkb := keepSeq_bounds_of_deltaThreshold hε hΔ fun l hl ↦ hm l (hl.trans hk)
      have hce := close_equations_aux hε hΔ k fun l hl ↦ hm l (hl.le.trans hk)
      have hk_pos : 0 < keepSeq ε Δ k := lt_of_lt_of_le (by norm_num) (hkb.1.trans hkb.2.1)
      have hLp_pos : 0 < LPrimeSeq ε Δ k := lt_of_lt_of_le hce.1 hce.2.1
      rw [TPrimeSeq_succ, LPrimeSeq_succ, show (TPrimeSeq ε Δ k * (1 - constK ε / Real.log (Δ : ℝ) *
          keepSeq ε Δ k) * keepSeq ε Δ k) / (LPrimeSeq ε Δ k * keepSeq ε Δ k) =
          (TPrimeSeq ε Δ k / LPrimeSeq ε Δ k) * (1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ k) by
        field_simp [hk_pos.ne', hLp_pos.ne'], pow_succ]
      have : 0 ≤ constK ε / (10 * Real.log (Δ : ℝ)) := by positivity
      have hfac_le : 1 - constK ε / Real.log (Δ : ℝ) * keepSeq ε Δ k ≤ q := by
        dsimp [q, cK]; nlinarith [hkb.2.1]
      exact (mul_le_mul (ih hk) hfac_le (by nlinarith [hkb.2.2]) (mul_nonneg (div_nonneg
        (T₀_pos hε h2).le (L₀_pos hε h2).le) (pow_nonneg hq0 k))).trans_eq (by ring)
  refine ⟨fun j hj ↦ ?_, hq0, hq1⟩
  have hce := close_equations_aux hε hΔ j fun l hl ↦ hm l (hl.le.trans hj)
  have hLp_pos := lt_of_lt_of_le hce.1 hce.2.1; have hTp_pos := hce.2.2.2.1
  have hth2 : 0 < thresh ε Δ / 2 := by linarith [thresh_pos ε h2]
  set δx := (thresh ε Δ / 2) ^ (-beta ε / 4)
  have hL_mul : LPrimeSeq ε Δ j * (1 - δx) ≤ LSeq ε Δ j := by
    have hneg : LPrimeSeq ε Δ j ^ (-(beta ε / 4)) ≤ δx := by
      simpa [δx, show -(beta ε / 4) = -beta ε / 4 by ring] using rpow_neg_le_of_le (p := beta ε / 4)
        hth2 (by linarith [(hm j hj).1, hce.2.1, thresh_pos ε h2]) (by linarith [beta_pos hε])
    linarith [hce.2.2.1, rpow_one_sub_split hLp_pos (q := beta ε / 4),
      mul_le_mul_of_nonneg_left hneg hLp_pos.le]
  have hT_mul : TSeq ε Δ j ≤ TPrimeSeq ε Δ j * (1 + δx) := by
    have hneg : TPrimeSeq ε Δ j ^ (-(beta ε / 4)) ≤ δx := by
      simpa [δx, show -(beta ε / 4) = -beta ε / 4 by ring] using rpow_neg_le_of_le (p := beta ε / 4)
        hth2 (thresh_half_le_TPrimeSeq hε hΔ (hm j hj).2.1 hTp_pos hce.2.2.2.2.2)
        (by linarith [beta_pos hε])
    linarith [hce.2.2.2.2.2, rpow_one_sub_split hTp_pos (q := beta ε / 4),
      mul_le_mul_of_nonneg_left hneg hTp_pos.le]
  set u := ε * Real.exp (-ε); have hu0 : 0 ≤ u := mul_nonneg hε.le (Real.exp_pos _).le
  have hδx_le : (2 + u / 30) * δx ≤ u / 30 := by
    have hbd2 := thresh_half_rpow_quarter_ge hε hΔ (k := 0)
      (by simpa [pow_zero, mul_one] using (deltaThreshold_aux_bounds hε hΔ).2.2.2.2.1)
    rw [pow_zero, mul_one] at hbd2; dsimp [δx]
    rwa [show (-beta ε / 4 : ℝ) = -(beta ε / 4) by ring, Real.rpow_neg hth2.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hth2 _)]
  have hδx_pos : 0 < δx := Real.rpow_pos_of_pos hth2 _; have h1δ_pos : 0 < 1 - δx := by nlinarith
  calc _ ≤ (TPrimeSeq ε Δ j * (1 + δx)) / (LPrimeSeq ε Δ j * (1 - δx)) :=
        div_le_div₀ (mul_nonneg hTp_pos.le (by linarith)) hT_mul (mul_pos hLp_pos h1δ_pos) hL_mul
    _ = ((1 + δx) / (1 - δx)) * (TPrimeSeq ε Δ j / LPrimeSeq ε Δ j) := by
        field_simp [hLp_pos.ne', h1δ_pos.ne']
    _ ≤ (1 + u / 30) * ((T₀ ε Δ / L₀ ε Δ) * q ^ j) := by
        gcongr; exacts [(div_le_iff₀ h1δ_pos).2 (by linarith), hprime j hj]
    _ = _ := by ring

private lemma stopping_step_lower_bound {ε : ℝ} (hε : 0 < ε) {Δ m : ℕ}
    (hΔ : deltaThreshold ε < Δ) (hm : ∀ j ≤ m, thresh ε Δ ≤ LSeq ε Δ j ∧
      thresh ε Δ ≤ TSeq ε Δ j ∧ (1 / 8 : ℝ) * LSeq ε Δ j ≤ TSeq ε Δ j) :
    8 * thresh ε Δ < LSeq ε Δ (m + 1) ∧ 0 < TSeq ε Δ (m + 1) := by
  have h2 := two_le_of_deltaThreshold_lt hε hΔ; have hlog := log_nat_pos h2
  have hΔp : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hrb := stopping_step_ratio_bound hε hΔ hm
  set cK := Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2)
  set q := 1 - (constK ε / Real.log (Δ : ℝ)) * cK; set u := ε * Real.exp (-ε)
  have hu0 : 0 ≤ u := mul_nonneg hε.le (Real.exp_pos _).le
  have hmul_u : (1 + u / 20) * (1 + u / 30) ≤ 1 + u / 10 := by nlinarith [mul_exp_neg_le_one ε]
  have hkeep_lb : ∀ j ∈ Finset.range (m + 1),
      Real.exp (-(constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2) * q ^ j) ≤
        keepSeq ε Δ j := by
    intro j hj; have hj_le := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hT_pos := lt_of_lt_of_le (thresh_pos ε h2) (hm j hj_le).2.1
    have hrj := hrb.1 j hj_le; rw [T₀_div_L₀ hε h2] at hrj
    have hdiv : TSeq ε Δ j / LSeq ε Δ j ≤
        Real.log (Δ : ℝ) * ((1 + u / 30) / (Real.sqrt 2 + ε / 2) ^ 2 * q ^ j) :=
      hrj.trans_eq (by dsimp [u]; ring)
    have hc0 : 0 ≤ constK ε := (constK_pos hε).le; have hq_pow : 0 ≤ q ^ j := pow_nonneg hrb.2.1 j
    have harg : constK ε * (1 + u / 20) * ((1 + u / 30) / (Real.sqrt 2 + ε / 2) ^ 2 * q ^ j) ≤
        (constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2) * q ^ j :=
      (show _ = (constK ε * ((1 + u / 20) * (1 + u / 30)) / (Real.sqrt 2 + ε / 2) ^ 2) *
        q ^ j by ring).trans_le (by gcongr)
    exact (Real.exp_le_exp.2 (by linarith [show -(constK ε * (1 + u / 10) /
        (Real.sqrt 2 + ε / 2) ^ 2) * q ^ j = -((constK ε * (1 + u / 10) /
        (Real.sqrt 2 + ε / 2) ^ 2) * q ^ j) by ring, show -constK ε * (1 + u / 20) *
        ((1 + u / 30) / (Real.sqrt 2 + ε / 2) ^ 2 * q ^ j) = -(constK ε * (1 + u / 20) *
        ((1 + u / 30) / (Real.sqrt 2 + ε / 2) ^ 2 * q ^ j)) by ring])).trans
      (keepSeq_ge_exp_div hε hΔ (hm j hj_le).1 hT_pos.le hdiv)
  have hprod_eq : ∀ n : ℕ, LPrimeSeq ε Δ (n + 1) =
      L₀ ε Δ * ∏ j ∈ Finset.range (n + 1), keepSeq ε Δ j := fun n ↦ by
    induction n with
    | zero => simp [LPrimeSeq_succ, LPrimeSeq_zero]
    | succ k ih => rw [Finset.prod_range_succ, ← mul_assoc, ← ih, LPrimeSeq_succ]
  have hgeom : ∑ j ∈ Finset.range (m + 1), q ^ j ≤ Real.log (Δ : ℝ) / (constK ε * cK) := by
    have h1q : (1 - q)⁻¹ = Real.log (Δ : ℝ) / (constK ε * cK) := by
      dsimp [q]; rw [sub_sub_cancel]; field_simp [(constK_pos hε).ne', (Real.exp_pos _).ne']
    rw [← h1q, geom_sum_eq hrb.2.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hrb.2.1 (m + 1)])
      (sub_pos.2 hrb.2.2).le
  have harg_le : -((1 + u / 10) / (Real.sqrt 2 + ε / 2)) ^ 2 * Real.log (Δ : ℝ) ≤
      -(constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2) *
        ∑ j ∈ Finset.range (m + 1), q ^ j := by
    have hc0 := (constK_pos hε).le
    have hcK_inv : cK⁻¹ = 1 + u / 10 := by dsimp [cK, u]; rw [exp_constK_bound_eq hε, inv_inv]
    have hmul : constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2 *
          ∑ j ∈ Finset.range (m + 1), q ^ j ≤
        ((1 + u / 10) / (Real.sqrt 2 + ε / 2)) ^ 2 * Real.log (Δ : ℝ) := calc
      _ ≤ constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2 *
          (Real.log (Δ : ℝ) / (constK ε * cK)) := by gcongr
      _ = ((1 + u / 10) * cK⁻¹ / (Real.sqrt 2 + ε / 2) ^ 2) * Real.log (Δ : ℝ) := by
          field_simp [(constK_pos hε).ne', (Real.exp_pos _).ne']
      _ = _ := by rw [hcK_inv, div_pow]; ring
    linarith
  have hprod_lb : (Δ : ℝ) ^ (-((1 + u / 10) / (Real.sqrt 2 + ε / 2)) ^ 2) ≤
      ∏ j ∈ Finset.range (m + 1), keepSeq ε Δ j := by
    rw [Real.rpow_def_of_pos hΔp, mul_comm (Real.log (Δ : ℝ))]
    exact (Real.exp_le_exp.2 harg_le).trans ((by rw [← Real.exp_sum, Finset.mul_sum] :
      _ = ∏ j ∈ Finset.range (m + 1),
        Real.exp (-(constK ε * (1 + u / 10) / (Real.sqrt 2 + ε / 2) ^ 2) * q ^ j)).trans_le
      (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hkeep_lb))
  have hLp_lb : 17 * thresh ε Δ ≤ LPrimeSeq ε Δ (m + 1) := by
    rw [hprod_eq m]; exact (L₀_mul_exp_gap_ge_seventeen_thresh hε hΔ).trans
      (mul_le_mul_of_nonneg_left hprod_lb (L₀_pos hε h2).le)
  have hce := close_equations_aux hε hΔ (m + 1) fun j hj ↦ hm j (Nat.lt_succ_iff.1 hj)
  have hLp_ge : (2 : ℝ) ^ (4 / beta ε) ≤ LPrimeSeq ε Δ (m + 1) := by
    linarith [two_rpow_four_div_beta_le_thresh hε hΔ, thresh_pos ε h2]
  have hLp_neg : LPrimeSeq ε Δ (m + 1) ^ (-(beta ε / 4)) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = ((2 : ℝ) ^ (4 / beta ε)) ^ (-(beta ε / 4)) by
      rw [← Real.rpow_mul (by norm_num), show (4 / beta ε) * (-(beta ε / 4)) = -1 by
        have := (beta_pos hε).ne'; field_simp, Real.rpow_neg (by norm_num), Real.rpow_one]
      norm_num]
    exact rpow_neg_le_of_le (by positivity) hLp_ge (by linarith [beta_pos hε])
  have hL_ge_half : (1 / 2 : ℝ) * LPrimeSeq ε Δ (m + 1) ≤ LSeq ε Δ (m + 1) := by
    have hLp_pos := lt_of_lt_of_le hce.1 hce.2.1; rw [rpow_one_sub_split hLp_pos] at hce
    nlinarith [mul_le_mul_of_nonneg_left hLp_neg hLp_pos.le]
  have := thresh_pos ε h2
  exact ⟨by linarith, TSeq_pos_of_deltaThreshold hε hΔ fun j hj ↦ hm j (Nat.lt_succ_iff.1 hj)⟩

/-- Existence of a positive stopping step `iAst` above `deltaThreshold ε` with
`TSeq ε Δ iAst < LSeq ε Δ iAst / 8` and preceding steps exceeding `thresh ε Δ`. -/
theorem exists_stopping_step_of_deltaThreshold {ε : ℝ} (hε : 0 < ε) {Δ : ℕ}
    (hΔ : deltaThreshold ε < Δ) :
    ∃ iAst : ℕ, 0 < iAst ∧
      (∀ i < iAst, thresh ε Δ < LSeq ε Δ i ∧ thresh ε Δ < TSeq ε Δ i ∧
        (1 / 8 : ℝ) * LSeq ε Δ i ≤ TSeq ε Δ i) ∧
      TSeq ε Δ iAst < (1 / 8 : ℝ) * LSeq ε Δ iAst ∧ 1 ≤ LSeq ε Δ iAst ∧ 0 < TSeq ε Δ iAst := by
  classical
  have h01 := thresh_lt_L₀_and_T₀_of_deltaThreshold_lt hε hΔ
  have hgood_zero : thresh ε Δ < LSeq ε Δ 0 ∧ thresh ε Δ < TSeq ε Δ 0 ∧
      (1 / 8 : ℝ) * LSeq ε Δ 0 ≤ TSeq ε Δ 0 := by
    rw [LSeq_zero, TSeq_zero]; exact ⟨h01.1, h01.2, one_eighth_L₀_le_T₀_of_deltaThreshold_lt hε hΔ⟩
  have hgood_of_le : ∀ n : ℕ, (∀ i ≤ n, (1 / 8 : ℝ) * LSeq ε Δ i ≤ TSeq ε Δ i) →
      ∀ i ≤ n, thresh ε Δ < LSeq ε Δ i ∧ thresh ε Δ < TSeq ε Δ i ∧
        (1 / 8 : ℝ) * LSeq ε Δ i ≤ TSeq ε Δ i := by
    intro n hn; induction n with
    | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.1 hi; exact hgood_zero
    | succ m ih =>
      have ihm := ih fun i hi ↦ hn i (Nat.le_succ_of_le hi)
      have hstep := stopping_step_lower_bound hε hΔ fun j hj ↦
        ⟨(ihm j hj).1.le, (ihm j hj).2.1.le, (ihm j hj).2.2⟩
      intro i hi; rcases Nat.le_succ_iff_eq_or_le.1 hi with rfl | hle
      · have := thresh_pos ε (two_le_of_deltaThreshold_lt hε hΔ)
        exact ⟨by linarith, by linarith [hn (m + 1) le_rfl], hn (m + 1) le_rfl⟩
      · exact ihm i hle
  have hex : ∃ i : ℕ, TSeq ε Δ i < (1 / 8 : ℝ) * LSeq ε Δ i := by
    by_contra hnone; push Not at hnone
    have hall : ∀ i : ℕ, thresh ε Δ ≤ LSeq ε Δ i ∧ thresh ε Δ ≤ TSeq ε Δ i ∧
        (1 / 8 : ℝ) * LSeq ε Δ i ≤ TSeq ε Δ i := fun i ↦ by
      have hg := hgood_of_le i (fun j _ ↦ hnone j) i le_rfl; exact ⟨hg.1.le, hg.2.1.le, hg.2.2⟩
    have h2 := two_le_of_deltaThreshold_lt hε hΔ
    let cK := Real.exp (-constK ε * (1 + ε * Real.exp (-ε) / 20) / (Real.sqrt 2 + ε / 2) ^ 2)
    let q := 1 - (constK ε / Real.log (Δ : ℝ)) * cK
    have hrb0 := stopping_step_ratio_bound hε hΔ (m := 0) fun j _ ↦ hall j
    have htend : Filter.Tendsto (fun n : ℕ ↦
        (1 + ε * Real.exp (-ε) / 30) * (T₀ ε Δ / L₀ ε Δ) * q ^ n) Filter.atTop (nhds 0) := by
      simpa [cK, q] using (tendsto_pow_atTop_nhds_zero_of_lt_one hrb0.2.1 hrb0.2.2).const_mul
        ((1 + ε * Real.exp (-ε) / 30) * (T₀ ε Δ / L₀ ε Δ))
    obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).exists
    have hrbN := (stopping_step_ratio_bound hε hΔ (m := N) fun j _ ↦ hall j).1 N le_rfl
    linarith [(div_lt_iff₀ (lt_of_lt_of_le (thresh_pos ε h2) (hall N).1)).1 (hrbN.trans_lt hN),
      hnone N]
  let iAst := Nat.find hex; have hiAst_spec := Nat.find_spec hex
  have hiAst_pos : 0 < iAst := Nat.pos_of_ne_zero fun h0 ↦ by
    have : TSeq ε Δ 0 < (1 / 8 : ℝ) * LSeq ε Δ 0 := h0 ▸ hiAst_spec; linarith [hgood_zero.2.2]
  have hgood_prev := hgood_of_le (iAst - 1) fun i hi ↦
    le_of_not_gt (Nat.find_min hex (Nat.lt_of_le_pred hiAst_pos hi))
  have hstep := stopping_step_lower_bound hε hΔ fun j hj ↦
    ⟨(hgood_prev j hj).1.le, (hgood_prev j hj).2.1.le, (hgood_prev j hj).2.2⟩
  rw [Nat.sub_add_cancel hiAst_pos] at hstep
  have := one_thousand_le_thresh_of_deltaThreshold_lt hε hΔ
  exact ⟨iAst, hiAst_pos, fun i hi ↦ hgood_prev i (Nat.le_pred_of_lt hi), hiAst_spec,
    by linarith [hstep.1], hstep.2⟩
/-- Existential degree-threshold form of the stopping-step theorem. -/
theorem exists_stopping_step : ∀ ε > 0, ∃ Δ₀ : ℕ, ∀ Δ > Δ₀, ∃ iAst : ℕ, 0 < iAst ∧
      (∀ i < iAst, thresh ε Δ < LSeq ε Δ i ∧ thresh ε Δ < TSeq ε Δ i ∧
        (1 / 8 : ℝ) * LSeq ε Δ i ≤ TSeq ε Δ i) ∧
      TSeq ε Δ iAst < (1 / 8 : ℝ) * LSeq ε Δ iAst ∧ 1 ≤ LSeq ε Δ iAst ∧ 0 < TSeq ε Δ iAst :=
  fun _ hε ↦ ⟨deltaThreshold _, fun _ hΔ ↦ exists_stopping_step_of_deltaThreshold hε hΔ⟩

end Papers.arxiv_2107_04253
