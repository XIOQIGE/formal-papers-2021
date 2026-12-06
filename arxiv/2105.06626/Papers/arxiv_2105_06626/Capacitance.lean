module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhih-Hong Lyu, Chiun-Chang Lee, Tai-Chia
   Lin, "Near- and far-field expansions for stationary solutions of Poisson--Nernst--Planck
   equations", arXiv:2105.06626, https://arxiv.org/abs/2105.06626, DOI:
   https://doi.org/10.1002/mma.7453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06626.CapacitanceIdentities

import Mathlib.Analysis.Convex.Deriv

/-!
# Double-Layer Capacitance Critical, Sub-Critical, Fixed-Interval, and `g(p)` Asymptotics

This module proves the critical-exponent (`α = 1`) second-order expansion (`` (b)),
the sub-critical (`0 < α < 1`) logarithmic expansion (`` (c)), the leading-order
summary asymptotics `(5.05)` and fixed-interval scaling on `[r, 1]`, and the sharp monotonicity,
endpoint limits, and erratum refutations for `Papers.arxiv_2105_06626.capacitanceCritLimit`.

## Main declarations

* `Papers.arxiv_2105_06626.theorem_5_1_b`: critical-exponent (`α = 1`) second-order expansion.
* `Papers.arxiv_2105_06626.theorem_5_1_c`: sub-critical (`0 < α < 1`) logarithmic expansion.
* `Papers.arxiv_2105_06626.capacitance_leading_gt_one`,
  `Papers.arxiv_2105_06626.capacitance_leading_eq_one`,
  `Papers.arxiv_2105_06626.capacitance_leading_lt_one`,
  `Papers.arxiv_2105_06626.doubleLayerCapacitance_fixed_Icc`: leading-order asymptotics
  `(5.05)` and fixed-interval scaling on `[r, 1]`.
* `Papers.arxiv_2105_06626.capacitanceCritLimit_strictAntiOn`,
  `Papers.arxiv_2105_06626.tendsto_capacitanceCritLimit_zero_right`,
  `Papers.arxiv_2105_06626.tendsto_capacitanceCritLimit_atTop`,
  `Papers.arxiv_2105_06626.capacitanceCritLimit_not_strictMonoOn`,
  `Papers.arxiv_2105_06626.capacitanceCritLimit_not_tendsto_half`: strict anti-monotonicity and
  endpoint limits of `g(p)` together with refutations of the opposite monotonicity and `p → ∞`
  limit assertions.

## Source correspondence

* Section 5 (`(5.05)`, `` (b)–(c), fixed-interval scaling, and `g(p)`
  properties) in
  `Near_and_far_field_expansions_for_stationary_solutions_of_Poisson_Nernst_Planck_equations.tex`
  (`arXiv:2105.06626`).

## Formalization Notes

* After `(5.05)`, `g(p) = p / (2 (p + 2) log (1 + p / 2))` is described as strictly increasing on
  `(0, ∞)` with `lim_{p → ∞} g(p) = 1 / 2`. In fact, `g` is strictly decreasing on `(0, ∞)`
  (`capacitanceCritLimit_strictAntiOn`) with `lim_{p → 0⁺} g(p) = 1 / 2`
  (`tendsto_capacitanceCritLimit_zero_right`) and `lim_{p → ∞} g(p) = 0`
  (`tendsto_capacitanceCritLimit_atTop`), refuted by `capacitanceCritLimit_not_strictMonoOn`
  and `capacitanceCritLimit_not_tendsto_half`.
-/

@[expose] public section

open Asymptotics MeasureTheory Set Filter Topology

namespace Papers.arxiv_2105_06626

/-! ### Critical regime `α = 1` (`` (b)) -/

private lemma tendsto_lam_sq_sinc_sub_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (Real.sin ε / ε - 1)) atTop (𝓝 (-p ^ 2 * Real.pi ^ 2 / 24)) := by
  have hε_lim : Tendsto (fun lam : ℝ ↦ singleIonTheta lam * (p / lam)) atTop (𝓝 0) := by
    simpa using tendsto_singleIonTheta_atTop.mul (tendsto_const_nhds.div_atTop tendsto_id)
  have h_bd : ∀ᶠ lam in atTop,
      let ε := singleIonTheta lam * (p / lam)
      |lam ^ 2 * (Real.sin ε / ε - (1 - ε ^ 2 / 6))| ≤
        (Real.pi * p) ^ 4 / (100 * lam ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hε_lim.eventually (Iio_mem_nhds one_pos)] with lam hlam hε1
    have hθ := singleIonTheta_mem_Ioo hlam
    set ε := singleIonTheta lam * (p / lam)
    have hε_pos : 0 < ε := mul_pos hθ.1 (div_pos hp hlam)
    have hsin := abs_sin_div_sub_one_add_sq_div_six_le hε_pos hε1.le
    have hε_le : ε ≤ Real.pi * p / lam := by
      have hhalf : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
      calc
        ε ≤ (Real.pi / 2) * (p / lam) := mul_le_mul_of_nonneg_right hθ.2.le (by positivity)
        _ ≤ Real.pi * (p / lam) := mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = Real.pi * p / lam := by ring
    have hrew : |lam ^ 2 * (Real.sin ε / ε - (1 - ε ^ 2 / 6))| =
        lam ^ 2 * |Real.sin ε / ε - (1 - ε ^ 2 / 6)| := by
      rw [abs_mul, abs_of_pos (pow_pos hlam 2)]
    dsimp only
    rw [hrew]
    calc
      lam ^ 2 * |Real.sin ε / ε - (1 - ε ^ 2 / 6)|
          ≤ lam ^ 2 * (ε ^ 4 / 100) := mul_le_mul_of_nonneg_left hsin (by positivity)
      _ ≤ lam ^ 2 * ((Real.pi * p / lam) ^ 4 / 100) := by gcongr
      _ = (Real.pi * p) ^ 4 / (100 * lam ^ 2) := by field_simp [hlam.ne']
  have h_rem0 : Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (Real.sin ε / ε - (1 - ε ^ 2 / 6))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (Real.pi * p) ^ 4 / (100 * lam ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h_bd] with lam hle
    simpa [Real.norm_eq_abs] using hle
  have h_main : Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (-ε ^ 2 / 6)) atTop (𝓝 (-p ^ 2 * Real.pi ^ 2 / 24)) := by
    have hlim : Tendsto (fun lam : ℝ ↦ -((singleIonTheta lam) ^ 2 * p ^ 2 / 6))
        atTop (𝓝 (-((Real.pi / 2) ^ 2 * p ^ 2 / 6))) :=
      (((tendsto_singleIonTheta_atTop.pow 2).mul_const (p ^ 2)).div_const 6).neg
    rw [show -((Real.pi / 2) ^ 2 * p ^ 2 / 6) = -p ^ 2 * Real.pi ^ 2 / 24 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [hlam.ne']
  have hsum := h_rem0.add h_main
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with lam
  dsimp only
  ring

private lemma tendsto_lam_sq_cos_sub_one {p : ℝ} (hp : 0 < p) :
    Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (Real.cos ε - 1)) atTop (𝓝 (-p ^ 2 * Real.pi ^ 2 / 8)) := by
  have hε_lim : Tendsto (fun lam : ℝ ↦ singleIonTheta lam * (p / lam)) atTop (𝓝 0) := by
    simpa using tendsto_singleIonTheta_atTop.mul (tendsto_const_nhds.div_atTop tendsto_id)
  have h_bd : ∀ᶠ lam in atTop,
      let ε := singleIonTheta lam * (p / lam)
      |lam ^ 2 * (Real.cos ε - (1 - ε ^ 2 / 2))| ≤
        (Real.pi * p) ^ 4 * (5 / 96) / lam ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hε_lim.eventually (Iio_mem_nhds one_pos)] with lam hlam hε1
    have hθ := singleIonTheta_mem_Ioo hlam
    set ε := singleIonTheta lam * (p / lam)
    have hε_pos : 0 < ε := mul_pos hθ.1 (div_pos hp hlam)
    have hcos : |Real.cos ε - (1 - ε ^ 2 / 2)| ≤ ε ^ 4 * (5 / 96) := by
      simpa [abs_of_pos hε_pos] using
        Real.cos_bound (show |ε| ≤ 1 by rw [abs_of_pos hε_pos]; exact hε1.le)
    have hε_le : ε ≤ Real.pi * p / lam := by
      have hhalf : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
      calc
        ε ≤ (Real.pi / 2) * (p / lam) := mul_le_mul_of_nonneg_right hθ.2.le (by positivity)
        _ ≤ Real.pi * (p / lam) := mul_le_mul_of_nonneg_right hhalf (by positivity)
        _ = Real.pi * p / lam := by ring
    have hrew : |lam ^ 2 * (Real.cos ε - (1 - ε ^ 2 / 2))| =
        lam ^ 2 * |Real.cos ε - (1 - ε ^ 2 / 2)| := by
      rw [abs_mul, abs_of_pos (pow_pos hlam 2)]
    dsimp only
    rw [hrew]
    calc
      lam ^ 2 * |Real.cos ε - (1 - ε ^ 2 / 2)|
          ≤ lam ^ 2 * (ε ^ 4 * (5 / 96)) := mul_le_mul_of_nonneg_left hcos (by positivity)
      _ ≤ lam ^ 2 * ((Real.pi * p / lam) ^ 4 * (5 / 96)) := by gcongr
      _ = (Real.pi * p) ^ 4 * (5 / 96) / lam ^ 2 := by field_simp [hlam.ne']
  have h_rem0 : Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (Real.cos ε - (1 - ε ^ 2 / 2))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (Real.pi * p) ^ 4 * (5 / 96) / lam ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h_bd] with lam hle
    simpa [Real.norm_eq_abs] using hle
  have h_main : Tendsto (fun lam : ℝ ↦
      let ε := singleIonTheta lam * (p / lam)
      lam ^ 2 * (-ε ^ 2 / 2)) atTop (𝓝 (-p ^ 2 * Real.pi ^ 2 / 8)) := by
    have hlim : Tendsto (fun lam : ℝ ↦ -((singleIonTheta lam) ^ 2 * p ^ 2 / 2))
        atTop (𝓝 (-((Real.pi / 2) ^ 2 * p ^ 2 / 2))) :=
      (((tendsto_singleIonTheta_atTop.pow 2).mul_const (p ^ 2)).div_const 2).neg
    rw [show -((Real.pi / 2) ^ 2 * p ^ 2 / 2) = -p ^ 2 * Real.pi ^ 2 / 8 by ring] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [hlam.ne']
  have hsum := h_rem0.add h_main
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards with lam
  dsimp only
  ring

/-- Critical-exponent capacitance expansion: for `α = 1` and `p > 0`,
`C^+(u_λ; [r_{p, 1}^λ, 1]) = g(p) (1 + (H(p) / λ²) (1 + o_λ))` as `λ → ∞`. -/
theorem theorem_5_1_b {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam)) {p : ℝ} (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1) =
          capacitanceCritLimit p *
            (1 + (capacitanceSecondOrderCoeff p / lam ^ 2) * (1 + o lam)) := by
  let g := capacitanceCritLimit p
  let H := capacitanceSecondOrderCoeff p
  have hg_pos : 0 < g := capacitanceCritLimit_pos hp
  have hH_pos : 0 < H := capacitanceSecondOrderCoeff_pos hp
  let q : ℝ := p / 2
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  let L : ℝ := Real.log (1 + q)
  have hL_pos : 0 < L := Real.log_pos (by dsimp only [q]; linarith)
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have h_1q_pos : 0 < 1 + q := by linarith
  have h_1q_ne : 1 + q ≠ 0 := h_1q_pos.ne'
  have h_pt := nearFieldPt_mem_Ioo hp one_pos
  have hev_eq := eventuallyEq_capacitance_singleIonSol hu
    (h_pt.mono fun _ h ↦ Ioo_subset_Ico_self h)
  have h_sinc := tendsto_lam_sq_sinc_sub_one hp
  have h_cos := tendsto_lam_sq_cos_sub_one hp
  let B_fn : ℝ → ℝ := fun lam ↦
    let ε := singleIonTheta lam * (p / lam)
    Real.cos ε + q * (Real.sin ε / ε)
  let C_B : ℝ := -p ^ 2 * Real.pi ^ 2 / 8 + q * (-p ^ 2 * Real.pi ^ 2 / 24)
  have h_B_lim : Tendsto (fun lam ↦ lam ^ 2 * (B_fn lam - (1 + q))) atTop (𝓝 C_B) := by
    refine (h_cos.add (h_sinc.const_mul q)).congr' (Eventually.of_forall fun lam ↦ ?_)
    dsimp only [B_fn]; ring
  have h_B_tendsto : Tendsto B_fn atTop (𝓝 (1 + q)) := by
    have h0 : Tendsto (fun lam : ℝ ↦ (lam ^ 2)⁻¹ * (lam ^ 2 * (B_fn lam - (1 + q))))
        atTop (𝓝 0) := by
      simpa using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).mul h_B_lim
    have h1 : Tendsto (fun lam : ℝ ↦ B_fn lam - (1 + q)) atTop (𝓝 0) := by
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [(pow_pos hlam 2).ne']
    simpa using h1.add_const (1 + q)
  have h_Blog_tend : Tendsto (fun lam ↦ B_fn lam * Real.log (B_fn lam))
      atTop (𝓝 ((1 + q) * L)) := by
    simpa [L] using h_B_tendsto.mul ((Real.continuousAt_log h_1q_ne).tendsto.comp h_B_tendsto)
  have h_Blog_lim : Tendsto (fun lam ↦ lam ^ 2 * (B_fn lam * Real.log (B_fn lam) - (1 + q) * L))
      atTop (𝓝 ((L + 1) * C_B)) := by
    have h_diff_eq : ∀ᶠ lam in atTop,
        B_fn lam * Real.log (B_fn lam) - (1 + q) * L =
          (B_fn lam - (1 + q)) * L +
            B_fn lam * Real.log (1 + (B_fn lam - (1 + q)) / (1 + q)) := by
      filter_upwards [h_B_tendsto.eventually (Ioi_mem_nhds h_1q_pos)] with lam hBpos
      have harg : B_fn lam = (1 + q) * (1 + (B_fn lam - (1 + q)) / (1 + q)) := by
        rw [mul_add, mul_one, mul_div_cancel₀ _ h_1q_ne]; ring
      have hpos2 : 0 < 1 + (B_fn lam - (1 + q)) / (1 + q) :=
        pos_of_mul_pos_right (harg ▸ hBpos) h_1q_pos.le
      have hlog_b : Real.log (B_fn lam) =
          L + Real.log (1 + (B_fn lam - (1 + q)) / (1 + q)) := by
        nth_rw 1 [harg]
        rw [Real.log_mul h_1q_ne hpos2.ne']
      rw [hlog_b]
      ring
    have h_ratio_lim : Tendsto (fun lam ↦ (B_fn lam - (1 + q)) / (1 + q)) atTop (𝓝 0) := by
      simpa using (h_B_tendsto.sub_const (1 + q)).div_const (1 + q)
    have h_log_rem : Tendsto (fun lam ↦
        lam ^ 2 * (Real.log (1 + (B_fn lam - (1 + q)) / (1 + q)) -
          (B_fn lam - (1 + q)) / (1 + q))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun lam : ℝ ↦
          (2 / (1 + q) ^ 2) * ((lam ^ 2 * (B_fn lam - (1 + q))) * (B_fn lam - (1 + q))))
          atTop (𝓝 0) := by
        have hprod := h_B_lim.mul (h_B_tendsto.sub_const (1 + q))
        have h0' := hprod.const_mul (2 / (1 + q) ^ 2)
        simpa [sub_self, mul_zero] using h0'
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [h_ratio_lim.eventually (Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
        (by norm_num : (0 : ℝ) < 1 / 2)), eventually_gt_atTop (0 : ℝ)] with lam hy hlam
      have hy_abs : |(B_fn lam - (1 + q)) / (1 + q)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      have hlog := abs_log_one_add_sub_le hy_abs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hlam 2)]
      calc
        lam ^ 2 * |Real.log (1 + (B_fn lam - (1 + q)) / (1 + q)) -
            (B_fn lam - (1 + q)) / (1 + q)|
            ≤ lam ^ 2 * (2 * ((B_fn lam - (1 + q)) / (1 + q)) ^ 2) :=
              mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = (2 / (1 + q) ^ 2) * ((lam ^ 2 * (B_fn lam - (1 + q))) * (B_fn lam - (1 + q))) := by
              have hne1q : (1 + q) ^ 2 ≠ 0 := (pow_pos h_1q_pos 2).ne'
              field_simp [hne1q]
    have h_main_part : Tendsto (fun lam ↦
        lam ^ 2 * ((B_fn lam - (1 + q)) * L + B_fn lam * ((B_fn lam - (1 + q)) / (1 + q))))
        atTop (𝓝 ((L + 1) * C_B)) := by
      have hsum := (h_B_lim.mul_const L).add ((h_B_tendsto.div_const (1 + q)).mul h_B_lim)
      rw [show C_B * L + (1 + q) / (1 + q) * C_B = (L + 1) * C_B by
        rw [div_self h_1q_ne]; ring] at hsum
      exact hsum.congr' (Eventually.of_forall fun lam ↦ by ring)
    have h_all := h_main_part.add (h_B_tendsto.mul h_log_rem)
    rw [mul_zero, add_zero] at h_all
    refine h_all.congr' ?_
    filter_upwards [h_diff_eq] with lam hd
    rw [hd]; ring
  have h_lam2_lim : Tendsto (fun lam : ℝ ↦
      lam ^ 2 * (doubleLayerCapacitance lam (singleIonSol lam)
        (Icc (nearFieldPt p 1 lam) 1) / g - 1))
      atTop (𝓝 H) := by
    have hg_eq : g = q / (2 * (1 + q) * L) := by
      dsimp only [g, q, L]; rw [capacitanceCritLimit_def]; field_simp; ring
    have h_J_lim : Tendsto (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam))
        atTop (𝓝 (Real.pi ^ 2 / 2)) :=
      tendsto_singleIonChargeRatio_atTop
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
    have h_F1 : Tendsto (fun lam ↦
        lam ^ 2 * ((1 + 2 * singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2) - 1))
        atTop (𝓝 (Real.pi ^ 2)) := by
      have hlim := h_J_lim.const_mul 2
      rw [show 2 * (Real.pi ^ 2 / 2) = Real.pi ^ 2 by ring] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      field_simp [(pow_pos hlam 2).ne']; ring
    have h_F3 : Tendsto (fun lam ↦
        lam ^ 2 * (((1 + q) * L) / (B_fn lam * Real.log (B_fn lam)) - 1))
        atTop (𝓝 (-((L + 1) / ((1 + q) * L) * C_B))) := by
      have hprod := (h_Blog_lim.div h_Blog_tend (mul_pos h_1q_pos hL_pos).ne').neg
      rw [show -((L + 1) * C_B / ((1 + q) * L)) = -((L + 1) / ((1 + q) * L) * C_B) by ring]
        at hprod
      refine hprod.congr' ?_
      filter_upwards [h_Blog_tend.eventually (Ioi_mem_nhds (mul_pos h_1q_pos hL_pos))]
        with lam hpos
      have hB_ne : B_fn lam * Real.log (B_fn lam) ≠ 0 := hpos.ne'
      change -(lam ^ 2 * (B_fn lam * Real.log (B_fn lam) - (1 + q) * L) /
        (B_fn lam * Real.log (B_fn lam))) =
        lam ^ 2 * (((1 + q) * L) / (B_fn lam * Real.log (B_fn lam)) - 1)
      rw [div_sub_one hB_ne]
      ring
    have h_F2_tend : Tendsto (fun lam : ℝ ↦
        let ε := singleIonTheta lam * (p / lam)
        Real.sin ε / ε) atTop (𝓝 1) := by
      have h0 : Tendsto (fun lam : ℝ ↦
          let ε := singleIonTheta lam * (p / lam)
          (lam ^ 2)⁻¹ * (lam ^ 2 * (Real.sin ε / ε - 1))) atTop (𝓝 0) := by
        simpa using
          (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))).mul h_sinc
      have h1 : Tendsto (fun lam : ℝ ↦
          let ε := singleIonTheta lam * (p / lam)
          Real.sin ε / ε - 1) atTop (𝓝 0) := by
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        field_simp [(pow_pos hlam 2).ne']
      simpa using h1.add_const 1
    have h_F3_tend : Tendsto (fun lam ↦ ((1 + q) * L) / (B_fn lam * Real.log (B_fn lam)))
        atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := (1 + q) * L)).div h_Blog_tend
        (mul_pos h_1q_pos hL_pos).ne'
      rw [div_self (mul_pos h_1q_pos hL_pos).ne'] at hdiv
      exact hdiv.congr' (Eventually.of_forall fun lam ↦ rfl)
    have h_comb := ((h_F1.mul h_F2_tend).mul h_F3_tend).add ((h_sinc.mul h_F3_tend).add h_F3)
    have h_val : Real.pi ^ 2 * 1 * 1 + ((-p ^ 2 * Real.pi ^ 2 / 24) * 1 +
        (-((L + 1) / ((1 + q) * L) * C_B))) = H := by
      dsimp only [H, C_B, q, L]
      rw [capacitanceSecondOrderCoeff_def]
      have h1 : Real.log ((p + 2) / 2) ≠ 0 := by
        rw [show (p + 2) / 2 = 1 + p / 2 by ring]; exact hL_ne
      have h2 : p + 2 ≠ 0 := by linarith
      rw [show (1 + p / 2) = (p + 2) / 2 by ring]
      field_simp [h1, h2]
      ring
    rw [h_val] at h_comb
    refine h_comb.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_pt,
      h_Blog_tend.eventually (Ioi_mem_nhds (mul_pos h_1q_pos hL_pos))] with lam hlam hpt hBlog_pos
    have hprod := capacitance_product_eq (alpha := 1) hlam hp (Ioo_subset_Ico_self hpt)
    dsimp only at hprod
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one] at hprod
    have hB_ne : B_fn lam * Real.log (B_fn lam) ≠ 0 := hBlog_pos.ne'
    have h_cap_div :
        doubleLayerCapacitance lam (singleIonSol lam) (Icc (nearFieldPt p 1 lam) 1) / g =
          (1 + 2 * singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2) *
            (Real.sin (singleIonTheta lam * (p / lam)) / (singleIonTheta lam * (p / lam))) *
            (((1 + q) * L) / (B_fn lam * Real.log (B_fn lam))) := by
      rw [hprod, hg_eq]
      dsimp only [B_fn, q] at hB_ne ⊢
      field_simp [hg_pos.ne', hL_ne, h_1q_ne, hp.ne', hB_ne]
    rw [h_cap_div]
    ring
  let o : ℝ → ℝ := fun lam ↦
    lam ^ 2 * (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1) / g - 1) / H - 1
  have ho : Tendsto o atTop (𝓝 0) := by
    have ht : Tendsto (fun lam ↦
        lam ^ 2 * (doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1) / g - 1))
        atTop (𝓝 H) := by
      refine h_lam2_lim.congr' ?_
      filter_upwards [hev_eq] with lam h_eq
      rw [h_eq]
    have hdiv := (ht.div_const H).sub_const 1
    rwa [div_self hH_pos.ne', sub_self] at hdiv
  refine ⟨o, ho, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  have hlam2_ne : lam ^ 2 ≠ 0 := (pow_pos hlam 2).ne'
  dsimp only [o]
  have h_re : doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1) =
      g * (1 + (H / lam ^ 2) *
        (1 + (lam ^ 2 * (doubleLayerCapacitance lam (u lam)
          (Icc (nearFieldPt p 1 lam) 1) / g - 1) / H - 1))) := by
    have hg_ne : g ≠ 0 := hg_pos.ne'
    have hH_ne : H ≠ 0 := hH_pos.ne'
    calc
      doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1)
          = g * (doubleLayerCapacitance lam (u lam)
              (Icc (nearFieldPt p 1 lam) 1) / g) := (mul_div_cancel₀ _ hg_ne).symm
      _ = g * (1 + (doubleLayerCapacitance lam (u lam)
              (Icc (nearFieldPt p 1 lam) 1) / g - 1)) := by ring
      _ = g * (1 + (H / lam ^ 2) *
            (lam ^ 2 * (doubleLayerCapacitance lam (u lam)
              (Icc (nearFieldPt p 1 lam) 1) / g - 1) / H)) := by
            field_simp [hH_ne, hlam2_ne]
      _ = g * (1 + (H / lam ^ 2) *
            (1 + (lam ^ 2 * (doubleLayerCapacitance lam (u lam)
              (Icc (nearFieldPt p 1 lam) 1) / g - 1) / H - 1))) := by
            ring
  exact h_re

/-! ### Sub-critical regime `0 < α < 1` (`` (c)) -/

/-- Sub-critical capacitance expansion: for `0 < α < 1` and `p > 0`,
`C^+(u_λ; [r_{p, α}^λ, 1]) = (1 / log (λ ^ (2 - 2 α))) (1 + o_λ)` as `λ → ∞`. -/
theorem theorem_5_1_c {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) =
          (1 / Real.log (lam ^ (2 - 2 * alpha))) * (1 + o lam) := by
  have h_pt := nearFieldPt_mem_Ioo hp ha0
  have hev_eq := eventuallyEq_capacitance_singleIonSol hu
    (h_pt.mono fun _ h ↦ Ioo_subset_Ico_self h)
  have hε_lim : Tendsto (fun lam : ℝ ↦ singleIonTheta lam * (p / lam ^ alpha)) atTop (𝓝 0) := by
    simpa using tendsto_singleIonTheta_atTop.mul
      (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop ha0))
  have h_1m_pos : 0 < 1 - alpha := sub_pos.mpr ha1
  have h_2m_pos : 0 < 2 - 2 * alpha := by linarith
  have h_q_atTop : Tendsto (fun lam : ℝ ↦ p / (2 * lam ^ (alpha - 1))) atTop atTop := by
    have h_eq : (fun lam : ℝ ↦ p / (2 * lam ^ (alpha - 1))) =ᶠ[atTop]
        fun lam : ℝ ↦ (p / 2) * lam ^ (1 - alpha) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [show alpha - 1 = -(1 - alpha) by ring, Real.rpow_neg hlam.le, div_eq_mul_inv,
        mul_inv, inv_inv]
      ring
    exact ((tendsto_rpow_atTop h_1m_pos).const_mul_atTop (by positivity)).congr' h_eq.symm
  have h_lim : Tendsto (fun lam : ℝ ↦
      Real.log (lam ^ (2 - 2 * alpha)) *
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1)) atTop (𝓝 1) := by
    have h_J_lim : Tendsto (fun lam ↦ singleIonChargeRatio lam (singleIonSol lam))
        atTop (𝓝 (Real.pi ^ 2 / 2)) :=
      tendsto_singleIonChargeRatio_atTop
        ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
    have h_F1 :
        Tendsto (fun lam : ℝ ↦ 1 + 2 * singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2)
          atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((h_J_lim.const_mul 2).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    have h_F2 : Tendsto (fun lam : ℝ ↦
        let ε := singleIonTheta lam * (p / lam ^ alpha)
        Real.sin ε / ε) atTop (𝓝 1) := by
      have h_bd : ∀ᶠ lam in atTop,
          let ε := singleIonTheta lam * (p / lam ^ alpha)
          |Real.sin ε / ε - 1| ≤ ε ^ 2 / 5 := by
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          hε_lim.eventually (Iio_mem_nhds one_pos)] with lam hlam hε1
        have hθ := singleIonTheta_mem_Ioo hlam
        exact abs_sin_div_sub_one_le
          (mul_pos hθ.1 (div_pos hp (Real.rpow_pos_of_pos hlam alpha))) hε1.le
      have h0 : Tendsto (fun lam : ℝ ↦
          let ε := singleIonTheta lam * (p / lam ^ alpha)
          Real.sin ε / ε - 1) atTop (𝓝 0) :=
        squeeze_zero_norm' (h_bd.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
          (by simpa using (hε_lim.pow 2).div_const 5)
      simpa using h0.add_const 1
    let B_fn : ℝ → ℝ := fun lam ↦
      let ε := singleIonTheta lam * (p / lam ^ alpha)
      let q := p / (2 * lam ^ (alpha - 1))
      Real.cos ε + q * (Real.sin ε / ε)
    have h_B_div_q : Tendsto (fun lam : ℝ ↦
        B_fn lam / (p / (2 * lam ^ (alpha - 1)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun lam : ℝ ↦
          Real.cos (singleIonTheta lam * (p / lam ^ alpha)) / (p / (2 * lam ^ (alpha - 1))))
          atTop (𝓝 0) := by
        have hcos : Tendsto (fun lam : ℝ ↦
            Real.cos (singleIonTheta lam * (p / lam ^ alpha))) atTop (𝓝 1) := by
          simpa [Function.comp_def] using Real.continuous_cos.continuousAt.tendsto.comp hε_lim
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa [Real.norm_eq_abs] using (hcos.div_atTop h_q_atTop).norm)
      have hsum := h0.add h_F2
      rw [zero_add] at hsum
      refine hsum.congr' ?_
      filter_upwards [h_q_atTop.eventually_gt_atTop 0] with lam hq_pos
      dsimp only [B_fn]
      rw [add_div, mul_div_cancel_left₀ _ hq_pos.ne']
    have h_logB : Tendsto (fun lam : ℝ ↦
        Real.log (B_fn lam) / Real.log (lam ^ (1 - alpha))) atTop (𝓝 1) := by
      have h_split : ∀ᶠ lam in atTop,
          Real.log (B_fn lam) / Real.log (lam ^ (1 - alpha)) =
            Real.log (B_fn lam / (p / (2 * lam ^ (alpha - 1)))) / Real.log (lam ^ (1 - alpha)) +
              Real.log (p / 2) / Real.log (lam ^ (1 - alpha)) + 1 := by
        filter_upwards [eventually_gt_atTop (1 : ℝ),
          h_B_div_q.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
          with lam hlam1 hbq
        have hlam : 0 < lam := zero_lt_one.trans hlam1
        have hq_pos : 0 < p / (2 * lam ^ (alpha - 1)) :=
          div_pos hp (mul_pos two_pos (Real.rpow_pos_of_pos hlam (alpha - 1)))
        have hlog_ne : Real.log (lam ^ (1 - alpha)) ≠ 0 :=
          (Real.log_pos (Real.one_lt_rpow hlam1 h_1m_pos)).ne'
        have hq_eq : p / (2 * lam ^ (alpha - 1)) = (p / 2) * lam ^ (1 - alpha) := by
          rw [show alpha - 1 = -(1 - alpha) by ring, Real.rpow_neg hlam.le, div_eq_mul_inv,
            mul_inv, inv_inv]
          ring
        have hB_eq : B_fn lam =
            (B_fn lam / (p / (2 * lam ^ (alpha - 1)))) * ((p / 2) * lam ^ (1 - alpha)) := by
          rw [← hq_eq, div_mul_cancel₀ _ hq_pos.ne']
        have hprod_pos : 0 < (p / 2) * lam ^ (1 - alpha) :=
          mul_pos (by positivity) (Real.rpow_pos_of_pos hlam (1 - alpha))
        rw [hB_eq, Real.log_mul (by linarith) hprod_pos.ne',
          Real.log_mul (by positivity) (Real.rpow_pos_of_pos hlam (1 - alpha)).ne', ← hq_eq]
        field_simp [hlog_ne]
        ring
      have h_log_1m : Tendsto (fun lam : ℝ ↦ Real.log (lam ^ (1 - alpha))) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_rpow_atTop h_1m_pos)
      have h1 : Tendsto (fun lam : ℝ ↦
          Real.log (B_fn lam / (p / (2 * lam ^ (alpha - 1)))) / Real.log (lam ^ (1 - alpha)))
          atTop (𝓝 0) := by
        have hnum : Tendsto (fun lam : ℝ ↦
            Real.log (B_fn lam / (p / (2 * lam ^ (alpha - 1))))) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h_B_div_q
        exact hnum.div_atTop h_log_1m
      have h2 : Tendsto (fun lam : ℝ ↦ Real.log (p / 2) / Real.log (lam ^ (1 - alpha)))
          atTop (𝓝 0) := tendsto_const_nhds.div_atTop h_log_1m
      have hsum := (h1.add h2).add_const 1
      rw [zero_add, zero_add] at hsum
      exact hsum.congr' (h_split.mono fun _ h ↦ h.symm)
    have h_ratio_all : Tendsto (fun lam : ℝ ↦
        (1 + 2 * singleIonChargeRatio lam (singleIonSol lam) / lam ^ 2) *
          (Real.sin (singleIonTheta lam * (p / lam ^ alpha)) /
            (singleIonTheta lam * (p / lam ^ alpha))) *
          ((p / (2 * lam ^ (alpha - 1))) / B_fn lam) *
          (Real.log (lam ^ (1 - alpha)) / Real.log (B_fn lam))) atTop (𝓝 1) := by
      have hinv := (h_F1.mul h_F2).mul (h_B_div_q.inv₀ one_ne_zero) |>.mul
        (h_logB.inv₀ one_ne_zero)
      simpa only [mul_one, inv_one] using hinv.congr' (Eventually.of_forall fun lam ↦ by
        rw [inv_div, inv_div])
    have h_prod_all : Tendsto (fun lam : ℝ ↦
        Real.log (lam ^ (2 - 2 * alpha)) *
          doubleLayerCapacitance lam (singleIonSol lam) (Icc (nearFieldPt p alpha lam) 1))
        atTop (𝓝 1) := by
      refine h_ratio_all.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ), h_pt,
        h_B_div_q.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
        h_logB.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
        with lam hlam1 hpt hbq hlb
      have hlam : 0 < lam := zero_lt_one.trans hlam1
      have hprod := capacitance_product_eq hlam hp (Ioo_subset_Ico_self hpt)
      dsimp only at hprod
      have hlog1m_pos : 0 < Real.log (lam ^ (1 - alpha)) :=
        Real.log_pos (Real.one_lt_rpow hlam1 h_1m_pos)
      have hlog2m : Real.log (lam ^ (2 - 2 * alpha)) = 2 * Real.log (lam ^ (1 - alpha)) := by
        rw [show (2 - 2 * alpha : ℝ) = (1 - alpha) * 2 by ring, Real.rpow_mul hlam.le,
          show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.log_pow, Nat.cast_ofNat]
      have hlogB_pos : 0 < Real.log (B_fn lam) := by
        by_contra hle
        rw [not_lt] at hle
        have : Real.log (B_fn lam) / Real.log (lam ^ (1 - alpha)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle hlog1m_pos.le
        linarith
      have hq_pos : 0 < p / (2 * lam ^ (alpha - 1)) :=
        div_pos hp (mul_pos two_pos (Real.rpow_pos_of_pos hlam (alpha - 1)))
      have hB_pos : 0 < B_fn lam := by
        by_contra hle
        rw [not_lt] at hle
        have : B_fn lam / (p / (2 * lam ^ (alpha - 1))) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hle hq_pos.le
        linarith
      rw [hprod, hlog2m]
      dsimp only [B_fn]
      field_simp [hB_pos.ne', hlogB_pos.ne']
    refine h_prod_all.congr' ?_
    filter_upwards [hev_eq] with lam h_eq
    rw [h_eq]
  let o : ℝ → ℝ := fun lam ↦
    Real.log (lam ^ (2 - 2 * alpha)) *
      doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1
  refine ⟨o, by simpa [o] using h_lim.sub_const 1, ?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam1
  have hlog_ne : Real.log (lam ^ (2 - 2 * alpha)) ≠ 0 :=
    (Real.log_pos (Real.one_lt_rpow hlam1 h_2m_pos)).ne'
  dsimp only [o]
  rw [add_sub_cancel, one_div, inv_mul_cancel_left₀ hlog_ne]

/-! ### Summary asymptotics `(5.05)`, fixed intervals, and `capacitanceCritLimit` -/

/-- First branch of `(5.05)`: for `α > 1` and `p > 0`,
`C^+(u_λ; [r_{p, α}^λ, 1]) = (1 / 2) (1 + o_λ)` as `λ → ∞`. -/
theorem capacitance_leading_gt_one {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha : 1 < alpha) (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) =
          (1 / 2 : ℝ) * (1 + o lam) := by
  obtain ⟨o_add, ho_add, hev⟩ := theorem_5_1_a_additive hu ha hp
  have hs_pos : 0 < min (alpha - 1) 2 := lt_min (sub_pos.mpr ha) zero_lt_two
  have hlim : Tendsto (fun lam ↦
      doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1)) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun lam : ℝ ↦ p / (8 * lam ^ (alpha - 1)) * capacitanceChi1 alpha)
        atTop (𝓝 0) := by
      have ht := tendsto_const_nhds (x := p).div_atTop
        ((tendsto_rpow_atTop (sub_pos.mpr ha)).const_mul_atTop (by norm_num : (0 : ℝ) < 8))
      simpa using ht.mul_const (capacitanceChi1 alpha)
    have h2 : Tendsto (fun lam : ℝ ↦ Real.pi ^ 2 / (2 * lam ^ 2) * capacitanceChi2 alpha)
        atTop (𝓝 0) := by
      have ht := tendsto_const_nhds (x := Real.pi ^ 2).div_atTop
        ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop two_pos)
      simpa using ht.mul_const (capacitanceChi2 alpha)
    have h3 : Tendsto (fun lam : ℝ ↦ o_add lam / lam ^ (min (alpha - 1) 2)) atTop (𝓝 0) :=
      ho_add.div_atTop (tendsto_rpow_atTop hs_pos)
    have h_all := ((tendsto_const_nhds (x := (1 / 2 : ℝ)).sub h1).add h2).add h3
    rw [sub_zero, add_zero, add_zero] at h_all
    exact h_all.congr' (hev.mono fun _ h ↦ h.symm)
  let o : ℝ → ℝ := fun lam ↦
    2 * doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) - 1
  refine ⟨o, by simpa [o] using (hlim.const_mul 2).sub_const 1, ?_⟩
  filter_upwards with lam
  dsimp only [o]
  ring

/-- Second branch of `(5.05)`: for `α = 1` and `p > 0`,
`C^+(u_λ; [r_{p, 1}^λ, 1]) = g(p) (1 + o_λ)` as `λ → ∞`. -/
theorem capacitance_leading_eq_one {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {p : ℝ} (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p 1 lam) 1) =
          capacitanceCritLimit p * (1 + o lam) := by
  obtain ⟨o_b, ho_b, hev⟩ := theorem_5_1_b hu hp
  let o : ℝ → ℝ := fun lam ↦ (capacitanceSecondOrderCoeff p / lam ^ 2) * (1 + o_b lam)
  have ho : Tendsto o atTop (𝓝 0) := by
    have h0 : Tendsto (fun lam : ℝ ↦ capacitanceSecondOrderCoeff p / lam ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    simpa [o] using h0.mul (tendsto_const_nhds.add ho_b)
  exact ⟨o, ho, hev⟩

/-- Third branch of `(5.05)`: for `0 < α < 1` and `p > 0`,
`C^+(u_λ; [r_{p, α}^λ, 1]) = (1 / log (λ ^ (2 - 2 α))) (1 + o_λ)` as `λ → ∞`. -/
theorem capacitance_leading_lt_one {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {alpha p : ℝ} (ha0 : 0 < alpha) (ha1 : alpha < 1) (hp : 0 < p) :
    ∃ o : ℝ → ℝ, Tendsto o atTop (𝓝 0) ∧
      ∀ᶠ lam in atTop,
        doubleLayerCapacitance lam (u lam) (Icc (nearFieldPt p alpha lam) 1) =
          (1 / Real.log (lam ^ (2 - 2 * alpha))) * (1 + o lam) :=
  theorem_5_1_c hu ha0 ha1 hp

/-- Fixed-interval capacitance scaling: for fixed `r ∈ [0, 1)` independent of `λ`,
`log (λ ^ 2) * C^+(u_λ; [r, 1]) → 1` (and equivalently
`C^+(u_λ; [r, 1]) = (1 / log (λ ^ 2)) (1 + o_λ)`) as `λ → ∞`. -/
theorem doubleLayerCapacitance_fixed_Icc {u : ℝ → ℝ → ℝ}
    (hu : ∀ᶠ lam in atTop, IsSingleIonSol lam (u lam))
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun lam : ℝ ↦ Real.log (lam ^ 2) * doubleLayerCapacitance lam (u lam) (Icc r 1))
      atTop (𝓝 1) := by
  have hev_eq := eventuallyEq_capacitance_singleIonSol hu (Eventually.of_forall fun _ ↦ hr)
  have hcos_pos : 0 < Real.cos (Real.pi / 2 * r) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, hr.1], by nlinarith [Real.pi_pos, hr.2]⟩
  have h_u_r : Tendsto (fun lam ↦ singleIonSol lam r) atTop (𝓝 (limitOuterSol r)) := by
    have h_fn : Tendsto (fun lam ↦ 2 * Real.log (Real.cos (singleIonTheta lam * r)))
        atTop (𝓝 (2 * Real.log (Real.cos (Real.pi / 2 * r)))) :=
      ((Real.continuousAt_log hcos_pos.ne').tendsto.comp
        (Real.continuous_cos.continuousAt.tendsto.comp
          (tendsto_singleIonTheta_atTop.mul_const r))).const_mul 2
    simpa [singleIonSol_def, limitOuterSol_def] using h_fn
  have h_du_r : Tendsto (fun lam ↦ derivWithin (singleIonSol lam) (Icc 0 1) r)
      atTop (𝓝 (-Real.pi * Real.tan (Real.pi / 2 * r))) := by
    have h_th := tendsto_singleIonTheta_atTop
    have h_tan : Tendsto (fun lam ↦ Real.tan (singleIonTheta lam * r))
        atTop (𝓝 (Real.tan (Real.pi / 2 * r))) := by
      have h_th_r := h_th.mul_const r
      have h_div := (Real.continuous_sin.continuousAt.tendsto.comp h_th_r).div
        (Real.continuous_cos.continuousAt.tendsto.comp h_th_r) hcos_pos.ne'
      rw [← Real.tan_eq_sin_div_cos] at h_div
      refine h_div.congr' (Eventually.of_forall fun lam ↦ ?_)
      change Real.sin (singleIonTheta lam * r) / Real.cos (singleIonTheta lam * r) =
        Real.tan (singleIonTheta lam * r)
      rw [Real.tan_eq_sin_div_cos]
    have h_prod := (h_th.const_mul (-2)).mul h_tan
    rw [show (-2 * (Real.pi / 2)) * Real.tan (Real.pi / 2 * r) =
      -Real.pi * Real.tan (Real.pi / 2 * r) by ring] at h_prod
    exact h_prod.congr' (Eventually.of_forall fun lam ↦
      (singleIonSol_derivWithin lam (Ico_subset_Icc_self hr)).symm)
  have h_num : Tendsto (fun lam ↦
      1 + derivWithin (singleIonSol lam) (Icc 0 1) r / lam) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h_du_r.div_atTop tendsto_id)
  have h_u1_eq : ∀ᶠ lam in atTop,
      singleIonSol lam 1 = -Real.log (1 + lam / 2 * singleIonIntegral (singleIonSol lam)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    exact (singleIonSol_isSingleIonSol hlam).val_one_eq_neg_log hlam
  have h_I_div : Tendsto (fun lam ↦ singleIonIntegral (singleIonSol lam) / lam)
      atTop (𝓝 (2 / Real.pi ^ 2)) := by
    obtain ⟨oI, hoI, hI_exp⟩ := singleIonIntegral_expansion
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ h ↦ singleIonSol_isSingleIonSol h)
    have hlim : Tendsto
        (fun lam ↦ (2 / Real.pi ^ 2) * (1 + 4 / lam + 4 / lam ^ 2 * (1 + oI lam)))
        atTop (𝓝 (2 / Real.pi ^ 2)) := by
      have h1 : Tendsto (fun lam : ℝ ↦ 4 / lam) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun lam : ℝ ↦ 4 / lam ^ 2 * (1 + oI lam)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))).mul
          (tendsto_const_nhds.add hoI)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ)).add h1).add h2).const_mul (2 / Real.pi ^ 2)
    refine hlim.congr' ?_
    filter_upwards [hI_exp, eventually_gt_atTop (0 : ℝ)] with lam hI hlam
    rw [hI]; field_simp [hlam.ne']
  have h_den_ratio : Tendsto (fun lam ↦
      Real.log (lam ^ 2) / (singleIonSol lam r - singleIonSol lam 1)) atTop (𝓝 1) := by
    have h_u1_div : Tendsto (fun lam ↦ (-singleIonSol lam 1) / Real.log (lam ^ 2)) atTop (𝓝 1) := by
      have h_inner : Tendsto (fun lam ↦
          Real.log ((1 + lam / 2 * singleIonIntegral (singleIonSol lam)) / lam ^ 2))
          atTop (𝓝 (Real.log (1 / Real.pi ^ 2))) := by
        have hlim : Tendsto (fun lam ↦
            (1 / lam ^ 2 + (1 / 2) * (singleIonIntegral (singleIonSol lam) / lam)))
            atTop (𝓝 (1 / Real.pi ^ 2)) := by
          have h1 : Tendsto (fun lam : ℝ ↦ 1 / lam ^ 2) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
          have hadd := h1.add (h_I_div.const_mul (1 / 2))
          rwa [show (0 : ℝ) + 1 / 2 * (2 / Real.pi ^ 2) = 1 / Real.pi ^ 2 by ring] at hadd
        refine (Real.continuousAt_log (by positivity : (1 / Real.pi ^ 2 : ℝ) ≠ 0)).tendsto.comp
          (hlim.congr' ?_)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        field_simp [hlam.ne']
      have h_log2 : Tendsto (fun lam : ℝ ↦ Real.log (lam ^ 2)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
      have h1 := (h_inner.div_atTop h_log2).add_const 1
      rw [zero_add] at h1
      refine h1.congr' ?_
      filter_upwards [h_u1_eq, eventually_gt_atTop (1 : ℝ)] with lam hu1 hlam1
      have hlam : 0 < lam := zero_lt_one.trans hlam1
      have hlog_ne : Real.log (lam ^ 2) ≠ 0 := (Real.log_pos (by nlinarith : 1 < lam ^ 2)).ne'
      have hI_pos := (singleIonSol_isSingleIonSol hlam).singleIonIntegral_pos
      have harg_pos : 0 < 1 + lam / 2 * singleIonIntegral (singleIonSol lam) := by positivity
      rw [hu1, neg_neg, Real.log_div harg_pos.ne' (pow_pos hlam 2).ne']
      field_simp [hlog_ne]; ring
    have h_ur_div : Tendsto (fun lam ↦ singleIonSol lam r / Real.log (lam ^ 2)) atTop (𝓝 0) :=
      h_u_r.div_atTop (Real.tendsto_log_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0)))
    have h_inv := (h_ur_div.add h_u1_div).inv₀ (by norm_num : (0 + 1 : ℝ) ≠ 0)
    rw [zero_add, inv_one] at h_inv
    refine h_inv.congr' ?_
    filter_upwards with lam
    rw [show singleIonSol lam r / Real.log (lam ^ 2) + -singleIonSol lam 1 / Real.log (lam ^ 2) =
      (singleIonSol lam r - singleIonSol lam 1) / Real.log (lam ^ 2) by ring, inv_div]
  have h_all := h_num.mul h_den_ratio
  rw [one_mul] at h_all
  refine h_all.congr' ?_
  filter_upwards [hev_eq, eventually_gt_atTop (0 : ℝ)] with lam h_eq hlam
  rw [h_eq, doubleLayerCapacitance_Icc_eq hlam (singleIonSol_isSingleIonSol hlam) hr]
  ring

/-! ### Monotonicity, endpoint limits, and Section 5 erratum refutations for `g(p)` -/

/-- For `t > 0`, `Real.log (1 + t) < t`. -/
private lemma log_one_add_lt {t : ℝ} (ht : 0 < t) : Real.log (1 + t) < t := by
  have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + t)
  have hlt : Real.log (1 + t) ≠ t := by
    intro heq
    have hexp := congrArg Real.exp heq
    rw [Real.exp_log (by linarith)] at hexp
    have h_strict := Real.add_one_lt_exp (by linarith : t ≠ 0)
    linarith
  exact lt_of_le_of_ne (by linarith) hlt

/-- `capacitanceCritLimit` is strictly decreasing on `(0, ∞)`. -/
theorem capacitanceCritLimit_strictAntiOn :
    StrictAntiOn capacitanceCritLimit (Ioi 0) := by
  have h_cont : ContinuousOn capacitanceCritLimit (Ioi 0) := by
    have hfn : capacitanceCritLimit = fun p ↦ p / (2 * (p + 2) * Real.log (1 + p / 2)) :=
      funext capacitanceCritLimit_def
    rw [hfn]
    refine continuousOn_id.div ?_ fun p hp ↦ ?_
    · exact (continuousOn_const.mul (continuousOn_id.add continuousOn_const)).mul
        (Real.continuousOn_log.comp (continuousOn_const.add (continuousOn_id.div_const 2))
          fun p hp ↦ by
            have h1p : 0 < 1 + p / 2 := by linarith [mem_Ioi.mp hp]
            exact h1p.ne')
    · have hlog : 0 < Real.log (1 + p / 2) := Real.log_pos (by linarith [mem_Ioi.mp hp])
      have hp_pos : 0 < p := mem_Ioi.mp hp
      positivity
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) h_cont fun p hp ↦ ?_
  rw [interior_Ioi] at hp
  have hp_pos : 0 < p := mem_Ioi.mp hp
  have hp2_pos : 0 < p + 2 := by linarith
  have h_1p_pos : 0 < 1 + p / 2 := by linarith
  have hlog_pos : 0 < Real.log (1 + p / 2) := Real.log_pos (by linarith)
  have hfn : capacitanceCritLimit = fun x ↦ x / (2 * (x + 2) * Real.log (1 + x / 2)) :=
    funext capacitanceCritLimit_def
  have h_deriv : HasDerivAt capacitanceCritLimit
      ((2 * (p + 2) * Real.log (1 + p / 2) -
          p * (2 * Real.log (1 + p / 2) + 2)) /
        (2 * (p + 2) * Real.log (1 + p / 2)) ^ 2) p := by
    rw [hfn]
    have hinner : HasDerivAt (fun x ↦ 1 + x / 2) (1 / 2) p :=
      (hasDerivAt_id p).div_const 2 |>.const_add 1
    have hlog_d : HasDerivAt (fun x ↦ Real.log (1 + x / 2)) ((1 / 2) / (1 + p / 2)) p :=
      hinner.log h_1p_pos.ne'
    have hden_d : HasDerivAt (fun x ↦ 2 * (x + 2) * Real.log (1 + x / 2))
        (2 * Real.log (1 + p / 2) + 2) p := by
      have hmul := (((hasDerivAt_id p).add_const 2).const_mul 2).mul hlog_d
      have h_eq_d : 2 * 1 * Real.log (1 + p / 2) + 2 * (id p + 2) * (1 / 2 / (1 + p / 2)) =
          2 * Real.log (1 + p / 2) + 2 := by
        change 2 * 1 * Real.log (1 + p / 2) + 2 * (p + 2) * (1 / 2 / (1 + p / 2)) = _
        field_simp [h_1p_pos.ne']; ring
      rw [h_eq_d] at hmul
      exact hmul
    have hquot := (hasDerivAt_id p).div hden_d (by positivity)
    have h_eq_d2 : (1 * (2 * (p + 2) * Real.log (1 + p / 2)) -
          id p * (2 * Real.log (1 + p / 2) + 2)) /
        (2 * (p + 2) * Real.log (1 + p / 2)) ^ 2 =
        (2 * (p + 2) * Real.log (1 + p / 2) - p * (2 * Real.log (1 + p / 2) + 2)) /
          (2 * (p + 2) * Real.log (1 + p / 2)) ^ 2 := by
      change (1 * (2 * (p + 2) * Real.log (1 + p / 2)) -
        p * (2 * Real.log (1 + p / 2) + 2)) / _ = _
      ring
    rw [h_eq_d2] at hquot
    exact hquot
  rw [h_deriv.deriv]
  have hnum_neg : 2 * (p + 2) * Real.log (1 + p / 2) - p * (2 * Real.log (1 + p / 2) + 2) < 0 := by
    have hlt := log_one_add_lt (by positivity : 0 < p / 2)
    have hmul := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 4)
    linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_ne_zero (by positivity))

/-- Right-hand limit at `0⁺`: `capacitanceCritLimit p → 1 / 2` as `p → 0⁺`. -/
theorem tendsto_capacitanceCritLimit_zero_right :
    Tendsto capacitanceCritLimit (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h_log_lim : Tendsto (fun p : ℝ ↦ Real.log (1 + p / 2) / (p / 2)) (𝓝[>] 0) (𝓝 1) := by
    have h_deriv : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num)
    have hslope := hasDerivAt_iff_tendsto_slope.mp h_deriv
    have hp2 : Tendsto (fun p : ℝ ↦ p / 2) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun p : ℝ ↦ p / 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
          (continuous_id.div_const (2 : ℝ)).continuousAt.tendsto
        rw [zero_div] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with p hp
        exact (div_pos (mem_Ioi.mp hp) two_pos).ne'
    have hcomp := hslope.comp hp2
    refine hcomp.congr' (Eventually.of_forall fun p ↦ ?_)
    simp [slope_def_field]
  have h_2p_lim : Tendsto (fun p : ℝ ↦ (1 : ℝ) / (p + 2)) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hcont : ContinuousAt (fun p : ℝ ↦ (1 : ℝ) / (p + 2)) 0 :=
      continuousAt_const.div (continuousAt_id.add continuousAt_const) (by norm_num)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_prod := h_2p_lim.mul (h_log_lim.inv₀ one_ne_zero)
  rw [inv_one, mul_one] at h_prod
  refine h_prod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [capacitanceCritLimit_def]
  field_simp [(mem_Ioi.mp hp).ne']

/-- Limit as `p → ∞`: `capacitanceCritLimit p → 0` (rather than `1 / 2`). -/
theorem tendsto_capacitanceCritLimit_atTop :
    Tendsto capacitanceCritLimit atTop (𝓝 0) := by
  have h_div_lim : Tendsto (fun p : ℝ ↦ p / (2 * (p + 2))) atTop (𝓝 (1 / 2)) := by
    have h0 : Tendsto (fun p : ℝ ↦ 2 / p) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hlim : Tendsto (fun p : ℝ ↦ (1 : ℝ) / (2 * (1 + 2 / p))) atTop (𝓝 (1 / 2)) := by
      have hc := (tendsto_const_nhds (x := (1 : ℝ)).add h0).const_mul (2 : ℝ)
      have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hc (by norm_num)
      rw [show (1 : ℝ) / (2 * (1 + 0)) = 1 / 2 by norm_num] at hdiv
      exact hdiv
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    field_simp [hp.ne']
  have h_log_top : Tendsto (fun p : ℝ ↦ Real.log (1 + p / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop (tendsto_id.atTop_div_const two_pos))
  refine (h_div_lim.div_atTop h_log_top).congr' (Eventually.of_forall fun p ↦ ?_)
  rw [capacitanceCritLimit_def, div_div, mul_comm (2 * (p + 2)) (Real.log (1 + p / 2))]

/-- `capacitanceCritLimit` is not strictly increasing on `(0, ∞)`. -/
theorem capacitanceCritLimit_not_strictMonoOn :
    ¬ StrictMonoOn capacitanceCritLimit (Ioi 0) := by
  intro hmono
  have h1 : (2 : ℝ) ∈ Ioi 0 := by norm_num
  have h2 : (4 : ℝ) ∈ Ioi 0 := by norm_num
  have hlt := hmono h1 h2 (by norm_num)
  have hanti := capacitanceCritLimit_strictAntiOn h1 h2 (by norm_num)
  linarith

/-- `capacitanceCritLimit p` does not converge to `1 / 2` as `p → ∞`. -/
theorem capacitanceCritLimit_not_tendsto_half :
    ¬ Tendsto capacitanceCritLimit atTop (𝓝 (1 / 2)) := by
  intro hhalf
  have heq := tendsto_nhds_unique tendsto_capacitanceCritLimit_atTop hhalf
  norm_num at heq

end Papers.arxiv_2105_06626
