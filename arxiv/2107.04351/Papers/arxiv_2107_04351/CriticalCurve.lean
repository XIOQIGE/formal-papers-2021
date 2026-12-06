module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2107_04351.PhaseCurve

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Analytic.Inverse

/-!
# Critical Curve, Boundary Asymptotics, and 1D Taylor Expansions

Boundary limits of the coexistence curves `tOne` and `tTwo` as `k ↓ kZero` and `k → ∞`,
construction and properties of the critical curve `kCrit` (Theorem 1.6 of `arXiv:2107.04351`),
and the 1D specific relative entropy and spectral-gap formulas together with their Taylor
expansions at the coexistence boundary, all proved under standard Lean axioms.

## Main declarations

- `tendsto_tOne_nhdsGT_kZero`, `tendsto_tTwo_nhdsGT_kZero`, `tendsto_thetaHat_atTop`
- `tendsto_tOne_div_half_rpow`, `tendsto_tOne_atTop`, `tendsto_one_sub_tTwo_div`,
  `tendsto_tTwo_atTop`
- `kCrit`, `kCrit_tZero`, `kCrit_ge_kZero`, `kCrit_gt_kZero_of_ne`, `kCrit_tOne`, `kCrit_tTwo`,
  `tOne_kCrit`, `tTwo_kCrit`, `strictAntiOn_kCrit_left`, `strictMonoOn_kCrit_right`,
  `log_two_inv_le_kCrit`, `thm_phase_a_1d`, `kCrit_unique_min`, `analyticAt_kCrit`,
  `tendsto_kCrit_nhdsGT_zero`, `tendsto_kCrit_nhdsLT_one`, `tendsto_half_rpow_kCrit_div`,
  `tendsto_kCrit_mul_half_rpow_div`
- `paperEntropyTaylorCoeff`, `entropyTaylorCoeff`, `entropyTaylorCoeff_eq_half_paper`,
  `sInftyFormula`, `sInftyFormula_eq_tTwo`, `sInftyFormula_pos`, `sInftyFormula_taylor_right`,
  `sInftyFormula_taylor_left`, `spectralTaylorCoeff`, `spectralGapFormula`,
  `spectralGapFormula_neg`, `spectralGapFormula_taylor_right`, `spectralGapFormula_taylor_left`
-/

public section

namespace Papers.arxiv_2107_04351

open Set Filter
open scoped Topology Asymptotics

/-! ### Common Helpers -/

private theorem hk_gt1 {k : ℝ} (hk : kZero < k) : 1 < k := lt_trans kZero_spec.1 hk
private theorem hk_pos {k : ℝ} (hk : kZero < k) : 0 < k := lt_trans zero_lt_one (hk_gt1 hk)

private theorem qOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qOne k ∈ Ioo (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1], by linarith [hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
    hc.2.2.2.2.2]⟩

private theorem qTwo_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qTwo k ∈ Ioo (0 : ℝ) 1 := by
  have hc := qOne_qTwo_chain hk
  exact ⟨by linarith [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1], hc.2.2.2.2.2⟩

private theorem tOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : tOne k ∈ Ioo (0 : ℝ) 1 := by
  have ht := tOne_tTwo_chain hk
  exact ⟨lt_trans (Real.rpow_pos_of_pos (by norm_num) k) ht.1, ht.2.1.trans ht.2.2⟩

private theorem tTwo_mem_Ioo01 {k : ℝ} (hk : kZero < k) : tTwo k ∈ Ioo (0 : ℝ) 1 := by
  have ht := tOne_tTwo_chain hk
  exact ⟨(tOne_mem_Ioo01 hk).1.trans ht.2.1, ht.2.2⟩

private theorem phiFun_qOne {k : ℝ} (hk : kZero < k) : phiFun k (qOne k) = thetaHat k := by
  rw [qOne_def]
  exact phiFun_uOneBranch hk ⟨(thetaHat_pos hk).le, (thetaHat_mem_Ioo hk).2.le⟩

private theorem phiFun_qTwo {k : ℝ} (hk : kZero < k) : phiFun k (qTwo k) = thetaHat k := by
  rw [qTwo_def]; exact phiFun_uTwoBranch hk (thetaHat_mem_Ioo hk).1.le

private theorem continuousAt_phiFun_prod {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun p : ℝ × ℝ ↦ phiFun p.1 p.2) (k, u) := by
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [show (fun p : ℝ × ℝ ↦ phiFun p.1 p.2) = fun p ↦
    Real.log (p.2 / (1 - p.2)) / (2 * p.1 * p.2 ^ (p.1 - 1)) by
      funext p; exact phiFun_def p.1 p.2]
  exact ((continuousAt_snd.div (continuousAt_const.sub continuousAt_snd) h1u).log
    (div_ne_zero hu.1.ne' h1u)).div
      ((continuousAt_const.mul continuousAt_fst).mul
        (continuousAt_snd.rpow (continuousAt_fst.sub continuousAt_const) (Or.inl hu.1.ne')))
      (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos hu.1 _)).ne'

private theorem tendsto_pow_mul_rpow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (m : ℕ) :
    Tendsto (fun k : ℝ ↦ k ^ m * r ^ k) atTop (𝓝 0) := by
  have hlog : 0 < -Real.log r := neg_pos.mpr (Real.log_neg hr0 hr1)
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have hcomp := (h.comp (tendsto_id.const_mul_atTop hlog)).div_const ((-Real.log r) ^ m)
  rw [zero_div] at hcomp
  refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, id_eq]
  rw [Real.rpow_def_of_pos hr0, show Real.log r * k = -(-Real.log r * k) by ring,
    mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero m hlog.ne')]

private theorem tendsto_rpow_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun k : ℝ ↦ r ^ k) atTop (𝓝 0) := by
  simpa using tendsto_pow_mul_rpow_zero hr0 hr1 0

private theorem log_one_sub_ge {ε : ℝ} (hε1 : ε < 1) :
    -(ε / (1 - ε)) ≤ Real.log (1 - ε) := by
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1ε)
  rw [Real.log_inv] at h
  have : (1 - ε)⁻¹ - 1 = ε / (1 - ε) := by field_simp [h1ε.ne']; ring
  linarith

private theorem exists_tendsto_nhdsGT_of_monotoneOn {f : ℝ → ℝ} {a : ℝ}
    (hf : MonotoneOn f (Ioi a)) (hbdd : BddBelow (f '' Ioi a)) :
    ∃ L, Tendsto f (𝓝[>] a) (𝓝 L) := by
  refine ⟨sInf (f '' Ioi a), tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact hy.trans_le (csInf_le hbdd ⟨x, hx, rfl⟩)
  · have hne : (f '' Ioi a).Nonempty := ⟨f (a + 1), a + 1, lt_add_one a, rfl⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hfx₀⟩ := exists_lt_of_csInf_lt hne hy
    filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
    exact (hf hx.1 hx₀ hx.2.le).trans_lt hfx₀

private theorem exists_tendsto_nhdsGT_of_antitoneOn {f : ℝ → ℝ} {a : ℝ}
    (hf : AntitoneOn f (Ioi a)) (hbdd : BddAbove (f '' Ioi a)) :
    ∃ L, Tendsto f (𝓝[>] a) (𝓝 L) := by
  refine ⟨sSup (f '' Ioi a), tendsto_order.mpr ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have hne : (f '' Ioi a).Nonempty := ⟨f (a + 1), a + 1, lt_add_one a, rfl⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hfx₀⟩ := exists_lt_of_lt_csSup hne hy
    filter_upwards [Ioo_mem_nhdsGT hx₀] with x hx
    exact hfx₀.trans_le (hf hx.1 hx₀ hx.2.le)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (le_csSup hbdd ⟨x, hx, rfl⟩).trans_lt hy

/-! ### Section 1: Boundary Limits as `k ↓ kZero` and `k → ∞` -/

private theorem tendsto_qOne_qTwo_nhdsGT_kZero :
    Tendsto qOne (𝓝[>] kZero) (𝓝 ((kZero - 1) / kZero)) ∧
      Tendsto qTwo (𝓝[>] kZero) (𝓝 ((kZero - 1) / kZero)) := by
  have hk0 : 0 < kZero := lt_trans zero_lt_one kZero_spec.1
  have hq1_bdd : BddAbove (qOne '' Ioi kZero) := ⟨1, by
    rintro _ ⟨k, hk, rfl⟩; exact (qOne_mem_Ioo01 hk).2.le⟩
  have hq2_bdd : BddBelow (qTwo '' Ioi kZero) := ⟨0, by
    rintro _ ⟨k, hk, rfl⟩; exact (qTwo_mem_Ioo01 hk).1.le⟩
  obtain ⟨L₁, hL₁⟩ := exists_tendsto_nhdsGT_of_antitoneOn strictAntiOn_qOne.antitoneOn hq1_bdd
  obtain ⟨L₂, hL₂⟩ := exists_tendsto_nhdsGT_of_monotoneOn strictMonoOn_qTwo.monotoneOn hq2_bdd
  have hcrit : Tendsto (fun k : ℝ ↦ (k - 1) / k) (𝓝[>] kZero) (𝓝 ((kZero - 1) / kZero)) :=
    ((continuousAt_id.sub continuousAt_const).div continuousAt_id hk0.ne').continuousWithinAt
  have hL₁_le : L₁ ≤ (kZero - 1) / kZero :=
    le_of_tendsto_of_tendsto hL₁ hcrit (by
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact ((qOne_qTwo_chain hk).2.1.trans (qOne_qTwo_chain hk).2.2.1).le)
  have hL₂_ge : (kZero - 1) / kZero ≤ L₂ :=
    le_of_tendsto_of_tendsto hcrit hL₂ (by
      filter_upwards [self_mem_nhdsWithin] with k hk
      exact ((qOne_qTwo_chain hk).2.2.2.1.trans (qOne_qTwo_chain hk).2.2.2.2.1).le)
  have hL₁_gt : 1 / 2 < L₁ := by
    have hge : qOne (kZero + 1) ≤ L₁ := ge_of_tendsto hL₁ (by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one kZero)] with k hk
      exact (strictAntiOn_qOne hk.1 (lt_add_one kZero) hk.2).le)
    exact (qOne_qTwo_chain (lt_add_one kZero)).1.trans_le hge
  have hL₂_lt : L₂ < 1 := by
    have hle : L₂ ≤ qTwo (kZero + 1) := le_of_tendsto hL₂ (by
      filter_upwards [Ioo_mem_nhdsGT (lt_add_one kZero)] with k hk
      exact (strictMonoOn_qTwo hk.1 (lt_add_one kZero) hk.2).le)
    exact hle.trans_lt (qOne_qTwo_chain (lt_add_one kZero)).2.2.2.2.2
  have hL₁_mem : L₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,
    hL₁_le.trans_lt (by rw [div_lt_one hk0]; linarith)⟩
  have hL₂_mem : L₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by
    rw [div_pos_iff_of_pos_right hk0]; linarith [kZero_spec.1]) hL₂_ge, hL₂_lt⟩
  have hθ₁ : Tendsto thetaHat (𝓝[>] kZero) (𝓝 (phiFun kZero L₁)) := by
    have hcomp := (continuousAt_phiFun_prod hk0 hL₁_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hL₁)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact phiFun_qOne hk
  have hθ₂ : Tendsto thetaHat (𝓝[>] kZero) (𝓝 (phiFun kZero L₂)) := by
    have hcomp := (continuousAt_phiFun_prod hk0 hL₂_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hL₂)
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k hk
    exact phiFun_qTwo hk
  have hphieq : phiFun kZero L₁ = phiFun kZero L₂ := tendsto_nhds_unique hθ₁ hθ₂
  have hL_eq : L₁ = L₂ :=
    (strictMonoOn_phiFun_Ioo_of_le_kZero kZero_spec.1.le le_rfl).injOn hL₁_mem hL₂_mem hphieq
  have h1 : L₁ = (kZero - 1) / kZero := le_antisymm hL₁_le (hL_eq ▸ hL₂_ge)
  have h2 : L₂ = (kZero - 1) / kZero := hL_eq.symm.trans h1
  exact ⟨h1 ▸ hL₁, h2 ▸ hL₂⟩

/-- As `k ↓ kZero`, the lower coexistence density `tOne k` converges to `tZero`. -/
theorem tendsto_tOne_nhdsGT_kZero : Tendsto tOne (𝓝[>] kZero) (𝓝 tZero) := by
  have hk0 : 0 < kZero := lt_trans zero_lt_one kZero_spec.1
  have hpos : 0 < (kZero - 1) / kZero := div_pos (sub_pos.mpr kZero_spec.1) hk0
  rw [tZero_def, funext tOne_def]
  exact tendsto_qOne_qTwo_nhdsGT_kZero.1.rpow
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Or.inl hpos.ne')

/-- As `k ↓ kZero`, the upper coexistence density `tTwo k` converges to `tZero`. -/
theorem tendsto_tTwo_nhdsGT_kZero : Tendsto tTwo (𝓝[>] kZero) (𝓝 tZero) := by
  have hk0 : 0 < kZero := lt_trans zero_lt_one kZero_spec.1
  have hpos : 0 < (kZero - 1) / kZero := div_pos (sub_pos.mpr kZero_spec.1) hk0
  rw [tZero_def, funext tTwo_def]
  exact tendsto_qOne_qTwo_nhdsGT_kZero.2.rpow
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (Or.inl hpos.ne')

private theorem qOne_lt_three_fifths_of_ge_eight {k : ℝ} (hk8 : 8 ≤ k) : qOne k < 3 / 5 := by
  have hk : kZero < k := lt_of_lt_of_le (lt_trans kZero_bounds.2 (by norm_num)) hk8
  have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2) := by
    have hexp : Real.exp 2 < (3 / 2 : ℝ) ^ (5 : ℕ) := by
      rw [show Real.exp 2 = (Real.exp 1) ^ (2 : ℕ) by rw [← Real.exp_nat_mul]; norm_num]
      calc (Real.exp 1) ^ (2 : ℕ) < (2.72 : ℝ) ^ (2 : ℕ) :=
            pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
        _ < (3 / 2 : ℝ) ^ (5 : ℕ) := by norm_num
    have h := Real.log_lt_log (Real.exp_pos 2) hexp
    rw [Real.log_exp, Real.log_pow] at h; push_cast at h; linarith
  have hw35 : wFun k (3 / 5) < 0 := by
    rw [wFun_def, show (1 : ℝ) - 3 / 5 = 2 / 5 by norm_num,
      show (3 / 5 : ℝ) / (2 / 5) = 3 / 2 by norm_num, show (1 : ℝ) / (2 / 5) = 5 / 2 by norm_num]
    nlinarith
  have ha1 : aOne k < 3 / 5 := by
    by_contra hle; push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq, wFun_aOne hk] at hw35; linarith
    · linarith [wFun_pos_of_lt_aOne hk ⟨by norm_num, hlt⟩]
  exact (qOne_qTwo_chain hk).2.1.trans ha1

private theorem thetaHat_upper_bound {k : ℝ} (hk8 : 8 ≤ k) :
    thetaHat k < (Real.log 2 / 2) / (1 - (3 / 5 : ℝ) ^ k) := by
  have hk : kZero < k := lt_of_lt_of_le (lt_trans kZero_bounds.2 (by norm_num)) hk8
  have hk0 := hk_pos hk
  have hmax := ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hk).mpr (Or.inl (qOne_def k)))).2
    1 (by norm_num)
  rw [lFun_one, lFun_def, ← tOne_def] at hmax
  have hI : -(Real.log 2 / 2) < bernoulliEntropy (qOne k) :=
    bernoulliEntropy_half ▸ strictMonoOn_bernoulliEntropy (by norm_num)
      ⟨(qOne_qTwo_chain hk).1.le, (qOne_mem_Ioo01 hk).2.le⟩ (qOne_qTwo_chain hk).1
  have ht1 : tOne k < (3 / 5 : ℝ) ^ k :=
    tOne_def k ▸ Real.rpow_lt_rpow (qOne_mem_Ioo01 hk).1.le
      (qOne_lt_three_fifths_of_ge_eight hk8) hk0
  have hden : 0 < 1 - (3 / 5 : ℝ) ^ k :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hk0)
  rw [lt_div_iff₀ hden]
  have hmul : thetaHat k * (1 - (3 / 5 : ℝ) ^ k) < thetaHat k * (1 - tOne k) :=
    mul_lt_mul_of_pos_left (by linarith) (thetaHat_pos hk)
  linarith

private theorem thetaHat_lower_bound {k : ℝ} (hk : kZero < k) :
    Real.log 2 / 2 + bernoulliEntropy (qTwo k) < thetaHat k := by
  have hk0 := hk_pos hk
  have hmax := ((isLMax_def _ _ _).mp ((isLMax_iff_of_eq_thetaHat hk).mpr (Or.inr (qTwo_def k)))).2
    (1 / 2) (by norm_num)
  rw [lFun_half, lFun_def] at hmax
  have hq2k : qTwo k ^ k < 1 := Real.rpow_lt_one (qTwo_mem_Ioo01 hk).1.le (qTwo_mem_Ioo01 hk).2 hk0
  have h1 : thetaHat k * qTwo k ^ k < thetaHat k := by
    nlinarith [thetaHat_pos hk]
  have h2 : 0 < thetaHat k * (1 / 2 : ℝ) ^ k :=
    mul_pos (thetaHat_pos hk) (Real.rpow_pos_of_pos (by norm_num) k)
  linarith

/-- As `k → ∞`, the critical tilt `thetaHat k` converges to `(1 / 2) log 2`. -/
theorem tendsto_thetaHat_atTop : Tendsto thetaHat atTop (𝓝 (Real.log 2 / 2)) := by
  have hlo : Tendsto (fun k : ℝ ↦ Real.log 2 / 2 + bernoulliEntropy ((k - 1) / k)) atTop
      (𝓝 (Real.log 2 / 2)) := by
    have hcrit : Tendsto (fun k : ℝ ↦ (k - 1) / k) atTop (𝓝 1) := by
      have h : Tendsto (fun k : ℝ ↦ 1 - 1 / k) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
      rw [sub_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      field_simp [hk.ne']
    have hb := (continuous_bernoulliEntropy.tendsto 1).comp hcrit
    rw [bernoulliEntropy_one] at hb
    simpa using (tendsto_const_nhds (x := Real.log 2 / 2)).add hb
  have hhi : Tendsto (fun k : ℝ ↦ (Real.log 2 / 2) / (1 - (3 / 5 : ℝ) ^ k)) atTop
      (𝓝 (Real.log 2 / 2)) := by
    have h := (tendsto_const_nhds (x := Real.log 2 / 2)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_rpow_zero (r := 3 / 5)
        (by norm_num) (by norm_num))) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [sub_zero, div_one] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop kZero] with k hk
    have hk1 : 1 < k := hk_gt1 hk
    have hcrit_ge : 1 / 2 ≤ (k - 1) / k := by
      rw [le_div_iff₀ (hk_pos hk)]; linarith [kZero_gt_four]
    have hcrit_lt : (k - 1) / k < qTwo k :=
      (qOne_qTwo_chain hk).2.2.2.1.trans (qOne_qTwo_chain hk).2.2.2.2.1
    have hb := strictMonoOn_bernoulliEntropy ⟨hcrit_ge, by
      rw [div_le_one (hk_pos hk)]; linarith⟩
      ⟨hcrit_ge.trans hcrit_lt.le, (qTwo_mem_Ioo01 hk).2.le⟩ hcrit_lt
    linarith [thetaHat_lower_bound hk]
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with k hk8
    exact (thetaHat_upper_bound hk8).le

private theorem qOne_lt_of_thetaHat_lt_phiFun {k u : ℝ} (hk : kZero < k)
    (hu : u ∈ Ioo (1 / 2 : ℝ) 1) (hphi : thetaHat k < phiFun k u) : qOne k < u := by
  by_contra hle; push Not at hle
  have hq1_mem : qOne k ∈ Ioc (0 : ℝ) (aOne k) :=
    ⟨(qOne_mem_Ioo01 hk).1, (qOne_qTwo_chain hk).2.1.le⟩
  have hu_mem : u ∈ Ioc (0 : ℝ) (aOne k) :=
    ⟨by linarith [hu.1], hle.trans (qOne_qTwo_chain hk).2.1.le⟩
  have hmono := (strictMonoOn_phiFun_left hk).monotoneOn hu_mem hq1_mem hle
  rw [phiFun_qOne hk] at hmono; linarith

private theorem lt_qTwo_of_phiFun_lt_thetaHat {k u : ℝ} (hk : kZero < k)
    (hu : u ∈ Ioo (0 : ℝ) 1) (hphi : phiFun k u < thetaHat k) : u < qTwo k := by
  by_contra hle; push Not at hle
  have hq2_mem : qTwo k ∈ Ico (aTwo k) 1 :=
    ⟨(qOne_qTwo_chain hk).2.2.2.2.1.le, (qOne_qTwo_chain hk).2.2.2.2.2⟩
  have hu_mem : u ∈ Ico (aTwo k) 1 := ⟨(qOne_qTwo_chain hk).2.2.2.2.1.le.trans hle, hu.2⟩
  have hmono := (strictMonoOn_phiFun_right hk).monotoneOn hq2_mem hu_mem hle
  rw [phiFun_qTwo hk] at hmono; linarith

private theorem eventually_qOne_lt_half_add_three_quarters :
    ∀ᶠ k : ℝ in atTop, qOne k < 1 / 2 + (3 / 4 : ℝ) ^ k := by
  have h34_zero : Tendsto (fun k : ℝ ↦ (3 / 4 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_rpow_zero (by norm_num) (by norm_num)
  have h65_top : Tendsto (fun k : ℝ ↦ (5 / 8 : ℝ) * ((6 / 5 : ℝ) ^ k / k)) atTop atTop := by
    have h56 : Tendsto (fun k : ℝ ↦ k * (5 / 6 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 5 / 6) (by norm_num) (by norm_num) 1
    have hpos : ∀ᶠ k : ℝ in atTop, 0 < k * (5 / 6 : ℝ) ^ k := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
      exact mul_pos hk (Real.rpow_pos_of_pos (by norm_num) k)
    have hinv : Tendsto (fun k : ℝ ↦ (k * (5 / 6 : ℝ) ^ k)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h56
        hpos)
    have hmul := hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 8)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have hpow : ((5 / 6 : ℝ) ^ k)⁻¹ = (6 / 5 : ℝ) ^ k := by
      rw [← Real.inv_rpow (by norm_num)]; norm_num
    rw [mul_inv, hpow]; ring
  filter_upwards [eventually_gt_atTop kZero, h34_zero.eventually (Iio_mem_nhds (by norm_num :
    (0 : ℝ) < 1 / 8)), tendsto_thetaHat_atTop.eventually (Iio_mem_nhds (by
      have : Real.log 2 < 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      linarith : Real.log 2 / 2 < 1)), h65_top.eventually_gt_atTop (1 : ℝ)]
    with k hk hδ hθ hbig
  set δ := (3 / 4 : ℝ) ^ k
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos (by norm_num) k
  set u := 1 / 2 + δ
  have hu_def : u = 1 / 2 + δ := rfl
  have hu_mem : u ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu_pos : 0 < u := by linarith
  have hu_le : u ≤ 5 / 8 := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu_mem.2
  have hlog : 2 * δ ≤ Real.log (u / (1 - u)) := by
    have hz : 0 < u / (1 - u) := div_pos hu_pos h1u
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
    rw [Real.log_inv] at h
    have h1 : 1 - (u / (1 - u))⁻¹ = 2 * δ / u := by
      rw [hu_def]; field_simp [h1u.ne', (show (0 : ℝ) < 1 / 2 + δ by linarith).ne']; ring
    have h2 : 2 * δ ≤ 2 * δ / u := by
      rw [le_div_iff₀ hu_pos]; nlinarith
    linarith
  have hk0 := hk_pos hk
  have hk1 := hk_gt1 hk
  have hupow : u ^ (k - 1) ≤ (8 / 5 : ℝ) * (5 / 8 : ℝ) ^ k := by
    have h1 : u ^ (k - 1) ≤ (5 / 8 : ℝ) ^ (k - 1) :=
      Real.rpow_le_rpow hu_pos.le hu_le (by linarith)
    have h2 : (5 / 8 : ℝ) ^ (k - 1) = (8 / 5 : ℝ) * (5 / 8 : ℝ) ^ k := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]; ring
    linarith
  have hphi_ge : (5 / 8 : ℝ) * ((6 / 5 : ℝ) ^ k / k) ≤ phiFun k u := by
    rw [phiFun_def]
    have hden_pos : 0 < 2 * k * u ^ (k - 1) :=
      mul_pos (mul_pos two_pos hk0) (Real.rpow_pos_of_pos hu_pos _)
    have hden_le : 2 * k * u ^ (k - 1) ≤ 2 * k * ((8 / 5 : ℝ) * (5 / 8 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hupow (by positivity)
    calc (5 / 8 : ℝ) * ((6 / 5 : ℝ) ^ k / k)
        = (2 * δ) / (2 * k * ((8 / 5 : ℝ) * (5 / 8 : ℝ) ^ k)) := by
          dsimp only [δ]
          rw [show (6 / 5 : ℝ) = (3 / 4 : ℝ) / (5 / 8 : ℝ) by norm_num,
            Real.div_rpow (by norm_num) (by norm_num)]
          field_simp [hk0.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5 / 8) k).ne']
      _ ≤ (2 * δ) / (2 * k * u ^ (k - 1)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ Real.log (u / (1 - u)) / (2 * k * u ^ (k - 1)) :=
          div_le_div_of_nonneg_right hlog hden_pos.le
  exact qOne_lt_of_thetaHat_lt_phiFun hk hu_mem (lt_of_lt_of_le (hθ.trans hbig) hphi_ge)

/-- As `k → ∞`, `tOne k / (1 / 2) ^ k → 1`. -/
theorem tendsto_tOne_div_half_rpow :
    Tendsto (fun k : ℝ ↦ tOne k / (1 / 2 : ℝ) ^ k) atTop (𝓝 1) := by
  have hexp : Tendsto (fun k : ℝ ↦ Real.exp (2 * k * (3 / 4 : ℝ) ^ k)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℝ ↦ k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 1
    have h2 : Tendsto (fun k : ℝ ↦ 2 * k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      have h := h1.const_mul 2
      rw [mul_zero] at h
      exact h.congr fun k ↦ (mul_assoc 2 k _).symm
    have h3 := Real.continuous_exp.continuousAt.tendsto.comp h2
    rw [Real.exp_zero] at h3
    exact h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [eventually_gt_atTop kZero] with k hk
    exact (one_lt_div (Real.rpow_pos_of_pos (by norm_num) k)).mpr (tOne_tTwo_chain hk).1 |>.le
  · filter_upwards [eventually_gt_atTop kZero, eventually_qOne_lt_half_add_three_quarters]
      with k hk hq1
    have hk0 := hk_pos hk
    rw [tOne_def, ← Real.div_rpow (qOne_mem_Ioo01 hk).1.le (by norm_num)]
    calc (qOne k / (1 / 2 : ℝ)) ^ k
        ≤ ((1 / 2 + (3 / 4 : ℝ) ^ k) / (1 / 2 : ℝ)) ^ k :=
          Real.rpow_le_rpow (div_nonneg (qOne_mem_Ioo01 hk).1.le (by norm_num))
            (div_le_div_of_nonneg_right hq1.le (by norm_num)) hk0.le
      _ = (1 + 2 * (3 / 4 : ℝ) ^ k) ^ k := by congr 1; ring
      _ ≤ (Real.exp (2 * (3 / 4 : ℝ) ^ k)) ^ k :=
          Real.rpow_le_rpow (by positivity)
            (by linarith [Real.add_one_le_exp (2 * (3 / 4 : ℝ) ^ k)]) hk0.le
      _ = Real.exp (2 * k * (3 / 4 : ℝ) ^ k) := by rw [← Real.exp_mul]; congr 1; ring

/-- As `k → ∞`, the lower coexistence density `tOne k` converges to `0`. -/
theorem tendsto_tOne_atTop : Tendsto tOne atTop (𝓝 0) := by
  have h := tendsto_tOne_div_half_rpow.mul (tendsto_rpow_zero (r := 1 / 2) (by norm_num)
    (by norm_num))
  rw [mul_zero] at h
  refine h.congr' (Eventually.of_forall fun k ↦ ?_)
  exact div_mul_cancel₀ (tOne k) (Real.rpow_pos_of_pos (by norm_num) k).ne'

private theorem tendsto_one_sub_three_quarters_rpow :
    Tendsto (fun k : ℝ ↦ (1 - (3 / 4 : ℝ) ^ k) ^ (k - 1)) atTop (𝓝 1) := by
  have h34 := tendsto_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num)
  have hlo : Tendsto (fun k : ℝ ↦ 1 - (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) atTop
      (𝓝 1) := by
    have hnum : Tendsto (fun k : ℝ ↦ (k - 1) * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℝ ↦ k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [pow_one] using
          tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 1
      have h := h1.sub h34
      rw [sub_self] at h
      exact h.congr fun k ↦ by ring
    have hdiv : Tendsto (fun k : ℝ ↦ (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) atTop
        (𝓝 0) := by
      have h := hnum.div ((tendsto_const_nhds (x := (1 : ℝ))).sub h34)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [zero_div] at h
      exact h
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
    rw [sub_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ), h34.eventually (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1))] with k hk1 hlt
    have h1ε : 0 < 1 - (3 / 4 : ℝ) ^ k := sub_pos.mpr hlt
    have hlog := log_one_sub_ge hlt
    calc 1 - (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)
        ≤ Real.exp (-((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k))) := by
          linarith [Real.add_one_le_exp (-((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)))]
      _ ≤ Real.exp (Real.log (1 - (3 / 4 : ℝ) ^ k) * (k - 1)) := by
          apply Real.exp_le_exp.mpr
          rw [show -((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) =
            -((3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) * (k - 1) by ring]
          exact mul_le_mul_of_nonneg_right hlog (by linarith)
      _ = (1 - (3 / 4 : ℝ) ^ k) ^ (k - 1) := (Real.rpow_def_of_pos h1ε _).symm
  · filter_upwards [eventually_gt_atTop (1 : ℝ), h34.eventually (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1))] with k hk1 hlt
    exact Real.rpow_le_one (sub_nonneg.mpr hlt.le) (by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) k]) (by linarith)

private theorem eventually_one_sub_three_quarters_lt_qTwo :
    ∀ᶠ k : ℝ in atTop, 1 - (3 / 4 : ℝ) ^ k < qTwo k := by
  have h34 := tendsto_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num)
  have hphi_lim : Tendsto (fun k : ℝ ↦ phiFun k (1 - (3 / 4 : ℝ) ^ k)) atTop
      (𝓝 (-Real.log (3 / 4) / 2)) := by
    have hlog1 : Tendsto (fun k : ℝ ↦ Real.log (1 - (3 / 4 : ℝ) ^ k) / (2 * k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℝ ↦ 1 - (3 / 4 : ℝ) ^ k) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h34
        rw [sub_zero] at h; exact h
      have hnum : Tendsto (fun k : ℝ ↦ Real.log (1 - (3 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
        rw [Real.log_one] at h; exact h
      exact hnum.div_atTop (tendsto_id.const_mul_atTop two_pos)
    have hquot : Tendsto (fun k : ℝ ↦ (Real.log (1 - (3 / 4 : ℝ) ^ k) / (2 * k) -
        Real.log (3 / 4) / 2) / (1 - (3 / 4 : ℝ) ^ k) ^ (k - 1)) atTop
        (𝓝 (-Real.log (3 / 4) / 2)) := by
      have h := (hlog1.sub (tendsto_const_nhds (x := Real.log (3 / 4) / 2))).div
        tendsto_one_sub_three_quarters_rpow one_ne_zero
      rw [zero_sub, div_one, ← neg_div] at h
      exact h
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), h34.eventually (Iio_mem_nhds (by norm_num :
      (0 : ℝ) < 1))] with k hk hlt
    have hε0 : 0 < (3 / 4 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) k
    have h1ε : 0 < 1 - (3 / 4 : ℝ) ^ k := sub_pos.mpr hlt
    rw [phiFun_def, sub_sub_cancel, Real.log_div h1ε.ne' hε0.ne', Real.log_rpow (by norm_num)]
    field_simp [hk.ne', (Real.rpow_pos_of_pos h1ε _).ne']
  have hlt_log : -Real.log (3 / 4) / 2 < Real.log 2 / 2 := by
    have h : Real.log (4 / 3) < Real.log 2 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [show (4 / 3 : ℝ) = (3 / 4)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  have hdiff : Tendsto (fun k : ℝ ↦ thetaHat k - phiFun k (1 - (3 / 4 : ℝ) ^ k)) atTop
      (𝓝 (Real.log 2 / 2 - -Real.log (3 / 4) / 2)) :=
    tendsto_thetaHat_atTop.sub hphi_lim
  filter_upwards [eventually_gt_atTop kZero, h34.eventually (Iio_mem_nhds (by norm_num :
    (0 : ℝ) < 1)), hdiff.eventually (Ioi_mem_nhds (sub_pos.mpr hlt_log))] with k hk hlt hpos
  exact lt_qTwo_of_phiFun_lt_thetaHat hk
    ⟨sub_pos.mpr hlt, sub_lt_self _ (Real.rpow_pos_of_pos (by norm_num) k)⟩ (sub_pos.mp hpos)

private theorem tendsto_k_mul_thetaHat_sub :
    Tendsto (fun k : ℝ ↦ k * (thetaHat k - Real.log 2 / 2)) atTop (𝓝 0) := by
  have h34 := tendsto_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num)
  have h35 := tendsto_rpow_zero (r := 3 / 5) (by norm_num) (by norm_num)
  have hlo : Tendsto (fun k : ℝ ↦
      -(1 / 2 : ℝ) * (k * (3 / 4 : ℝ) ^ k - Real.log (3 / 4) * (k ^ 2 * (3 / 4 : ℝ) ^ k)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 1
    have h2 := tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 2
    have h := (h1.sub (h2.const_mul (Real.log (3 / 4)))).const_mul (-(1 / 2 : ℝ))
    rw [mul_zero, sub_self, mul_zero] at h
    exact h
  have hhi : Tendsto (fun k : ℝ ↦
      (Real.log 2 / 2) * (k * (3 / 5 : ℝ) ^ k) / (1 - (3 / 5 : ℝ) ^ k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ ↦ k * (3 / 5 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 3 / 5) (by norm_num) (by norm_num) 1
    have h := (h1.const_mul (Real.log 2 / 2)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub h35) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    rw [mul_zero, zero_div] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_gt_atTop kZero, eventually_one_sub_three_quarters_lt_qTwo,
      h34.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with k hk hq2 hlt
    have hk0 := hk_pos hk
    set ε := (3 / 4 : ℝ) ^ k
    have hε0 : 0 < ε := Real.rpow_pos_of_pos (by norm_num) k
    have h1ε : 0 < 1 - ε := by linarith
    have hb_mono : bernoulliEntropy (1 - ε) ≤ bernoulliEntropy (qTwo k) :=
      (strictMonoOn_bernoulliEntropy ⟨by linarith, by linarith⟩
        ⟨by linarith, (qTwo_mem_Ioo01 hk).2.le⟩ hq2).le
    have hb_ge : -(1 / 2 : ℝ) * (ε - ε * Real.log ε) ≤ bernoulliEntropy (1 - ε) := by
      rw [bernoulliEntropy_def, show 1 - (1 - ε) = ε by ring]
      have hlog := log_one_sub_ge (by linarith : ε < 1)
      have hmul : -ε ≤ (1 - ε) * Real.log (1 - ε) := by
        have := mul_le_mul_of_nonneg_left hlog h1ε.le
        rw [show (1 - ε) * -(ε / (1 - ε)) = -ε by field_simp [h1ε.ne']] at this
        exact this
      linarith
    have hlogε : Real.log ε = k * Real.log (3 / 4) :=
      Real.log_rpow (by norm_num : (0 : ℝ) < 3 / 4) k
    have hθ := thetaHat_lower_bound hk
    have hstep : -(1 / 2 : ℝ) * (ε - ε * Real.log ε) ≤ thetaHat k - Real.log 2 / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hk0.le
    rw [hlogε] at hmul
    convert hmul using 1; dsimp only [ε]; ring
  · filter_upwards [eventually_ge_atTop (8 : ℝ)] with k hk8
    have hk0 : 0 < k := by linarith
    have hθ := thetaHat_upper_bound hk8
    have hden : 0 < 1 - (3 / 5 : ℝ) ^ k :=
      sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hk0)
    have hsub : thetaHat k - Real.log 2 / 2 ≤
        (Real.log 2 / 2) * (3 / 5 : ℝ) ^ k / (1 - (3 / 5 : ℝ) ^ k) := by
      have : (Real.log 2 / 2) / (1 - (3 / 5 : ℝ) ^ k) - Real.log 2 / 2 =
          (Real.log 2 / 2) * (3 / 5 : ℝ) ^ k / (1 - (3 / 5 : ℝ) ^ k) := by
        field_simp [hden.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsub hk0.le
    convert hmul using 1; ring

private theorem tendsto_one_sub_qTwo_div_half_rpow :
    Tendsto (fun k : ℝ ↦ (1 - qTwo k) / (1 / 2 : ℝ) ^ k) atTop (𝓝 1) := by
  have h34 := tendsto_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num)
  have hε_zero : Tendsto (fun k : ℝ ↦ 1 - qTwo k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h34
      (by filter_upwards [eventually_gt_atTop kZero] with k hk
          exact (sub_pos.mpr (qTwo_mem_Ioo01 hk).2).le)
      (by filter_upwards [eventually_one_sub_three_quarters_lt_qTwo] with k hk; linarith)
  have hq2_pow : Tendsto (fun k : ℝ ↦ qTwo k ^ (k - 1)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_one_sub_three_quarters_rpow
      tendsto_const_nhds
      (by filter_upwards [eventually_gt_atTop kZero, eventually_one_sub_three_quarters_lt_qTwo,
            h34.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk hq2 hlt
          exact Real.rpow_le_rpow (sub_nonneg.mpr hlt.le) hq2.le (by linarith [hk_gt1 hk]))
      (by filter_upwards [eventually_gt_atTop kZero] with k hk
          exact Real.rpow_le_one (qTwo_mem_Ioo01 hk).1.le (qTwo_mem_Ioo01 hk).2.le
            (by linarith [hk_gt1 hk]))
  have hk_pow_diff : Tendsto (fun k : ℝ ↦ k * (1 - qTwo k ^ (k - 1))) atTop (𝓝 0) := by
    have hhi : Tendsto (fun k : ℝ ↦
        (k ^ 2 * (3 / 4 : ℝ) ^ k - k * (3 / 4 : ℝ) ^ k) / (1 - (3 / 4 : ℝ) ^ k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℝ ↦ k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
        simpa only [pow_one] using
          tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 1
      have h2 := tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 2
      have h := (h2.sub h1).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h34)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [sub_self, zero_div] at h
      exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop kZero] with k hk
      have hle : qTwo k ^ (k - 1) ≤ 1 :=
        Real.rpow_le_one (qTwo_mem_Ioo01 hk).1.le (qTwo_mem_Ioo01 hk).2.le (by linarith [hk_gt1 hk])
      exact mul_nonneg (hk_pos hk).le (sub_nonneg.mpr hle)
    · filter_upwards [eventually_gt_atTop kZero, eventually_one_sub_three_quarters_lt_qTwo,
        h34.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk hq2 hlt
      have hk0 := hk_pos hk; have hk1 := hk_gt1 hk
      have h1ε : 0 < 1 - (3 / 4 : ℝ) ^ k := sub_pos.mpr hlt
      have hpow_ge : 1 - (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k) ≤ qTwo k ^ (k - 1) :=
        calc 1 - (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)
            ≤ Real.exp (-((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k))) := by
              linarith [Real.add_one_le_exp (-((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)))]
          _ ≤ Real.exp (Real.log (1 - (3 / 4 : ℝ) ^ k) * (k - 1)) := by
              apply Real.exp_le_exp.mpr
              rw [show -((k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) =
                -((3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k)) * (k - 1) by ring]
              exact mul_le_mul_of_nonneg_right (log_one_sub_ge hlt) (by linarith)
          _ = (1 - (3 / 4 : ℝ) ^ k) ^ (k - 1) := (Real.rpow_def_of_pos h1ε _).symm
          _ ≤ qTwo k ^ (k - 1) := Real.rpow_le_rpow h1ε.le hq2.le (by linarith)
      have hmul := mul_le_mul_of_nonneg_left (show 1 - qTwo k ^ (k - 1) ≤
        (k - 1) * (3 / 4 : ℝ) ^ k / (1 - (3 / 4 : ℝ) ^ k) by linarith) hk0.le
      convert hmul using 1; ring
  have hlog_diff : Tendsto (fun k : ℝ ↦
      Real.log (qTwo k / (1 - qTwo k)) - k * Real.log 2) atTop (𝓝 0) := by
    have hcomb : Tendsto (fun k : ℝ ↦
        2 * (k * (thetaHat k - Real.log 2 / 2)) * qTwo k ^ (k - 1) -
          Real.log 2 * (k * (1 - qTwo k ^ (k - 1)))) atTop (𝓝 0) := by
      have h := ((tendsto_k_mul_thetaHat_sub.const_mul 2).mul hq2_pow).sub
        (hk_pow_diff.const_mul (Real.log 2))
      rw [mul_zero, zero_mul, mul_zero, sub_self] at h
      exact h
    refine hcomb.congr' ?_
    filter_upwards [eventually_gt_atTop kZero] with k hk
    have hqp : Real.log (qTwo k / (1 - qTwo k)) = 2 * k * thetaHat k * qTwo k ^ (k - 1) := by
      rw [← phiFun_qTwo hk, phiFun_def]
      field_simp [(hk_pos hk).ne', (Real.rpow_pos_of_pos (qTwo_mem_Ioo01 hk).1 _).ne']
    rw [hqp]; ring
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog_diff
  rw [Real.exp_zero] at hexp
  have hprod : Tendsto (fun k : ℝ ↦ qTwo k / (1 - qTwo k) * (1 / 2 : ℝ) ^ k) atTop (𝓝 1) := by
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop kZero] with k hk
    have hq2 := qTwo_mem_Ioo01 hk
    simp only [Function.comp_apply]
    rw [Real.exp_sub, Real.exp_log (div_pos hq2.1 (sub_pos.mpr hq2.2)),
      div_eq_mul_inv, ← Real.exp_neg, show -(k * Real.log 2) = Real.log (1 / 2) * k by
        rw [one_div, Real.log_inv]; ring, ← Real.rpow_def_of_pos (by norm_num)]
  have hq2_one : Tendsto qTwo atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero
    rw [sub_zero] at h
    exact h.congr fun k ↦ sub_sub_cancel 1 (qTwo k)
  have hinv := (hprod.div hq2_one one_ne_zero).inv₀ (by norm_num : (1 : ℝ) / 1 ≠ 0)
  rw [div_one, inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop kZero] with k hk
  have hq2 := qTwo_mem_Ioo01 hk
  simp only [Pi.div_apply]
  field_simp [hq2.1.ne', (sub_pos.mpr hq2.2).ne',
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne']

/-- As `k → ∞`, `(1 - tTwo k) / (k * (1 / 2) ^ k) → 1`. -/
theorem tendsto_one_sub_tTwo_div :
    Tendsto (fun k : ℝ ↦ (1 - tTwo k) / (k * (1 / 2 : ℝ) ^ k)) atTop (𝓝 1) := by
  have h34 := tendsto_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num)
  have hε_zero : Tendsto (fun k : ℝ ↦ 1 - qTwo k) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h34
      (by filter_upwards [eventually_gt_atTop kZero] with k hk
          exact (sub_pos.mpr (qTwo_mem_Ioo01 hk).2).le)
      (by filter_upwards [eventually_one_sub_three_quarters_lt_qTwo] with k hk; linarith)
  have hkε_zero : Tendsto (fun k : ℝ ↦ k * (1 - qTwo k)) atTop (𝓝 0) := by
    have hhi : Tendsto (fun k : ℝ ↦ k * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 3 / 4) (by norm_num) (by norm_num) 1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
      (by filter_upwards [eventually_gt_atTop kZero] with k hk
          exact mul_nonneg (hk_pos hk).le (sub_pos.mpr (qTwo_mem_Ioo01 hk).2).le)
      (by filter_upwards [eventually_gt_atTop kZero, eventually_one_sub_three_quarters_lt_qTwo]
            with k hk hq2
          exact mul_le_mul_of_nonneg_left (show 1 - qTwo k ≤ (3 / 4 : ℝ) ^ k by linarith)
            (hk_pos hk).le)
  have hratio : Tendsto (fun k : ℝ ↦ (1 - tTwo k) / (k * (1 - qTwo k))) atTop (𝓝 1) := by
    have hlo : Tendsto (fun k : ℝ ↦ 1 / (1 + k * (1 - qTwo k))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hkε_zero) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [add_zero, div_one] at h; exact h
    have hhi : Tendsto (fun k : ℝ ↦ 1 / (1 - (1 - qTwo k))) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hε_zero) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      rw [sub_zero, div_one] at h; exact h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop kZero] with k hk
      have hk0 := hk_pos hk; have hq2 := qTwo_mem_Ioo01 hk
      set ε := 1 - qTwo k
      have hε_def : ε = 1 - qTwo k := rfl
      have hε0 : 0 < ε := sub_pos.mpr hq2.2
      have h1ε : 0 < 1 - ε := by linarith [hq2.1]
      have hkε_pos : 0 < k * ε := mul_pos hk0 hε0
      have hpow_le : tTwo k ≤ 1 / (1 + k * ε) := by
        rw [tTwo_def, show qTwo k = 1 - ε by linarith]
        calc (1 - ε) ^ k ≤ (Real.exp (-ε)) ^ k :=
              Real.rpow_le_rpow h1ε.le (by linarith [Real.add_one_le_exp (-ε)]) hk0.le
          _ = Real.exp (-(k * ε)) := by rw [← Real.exp_mul]; congr 1; ring
          _ = (Real.exp (k * ε))⁻¹ := Real.exp_neg _
          _ ≤ (1 + k * ε)⁻¹ := inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (k * ε)])
          _ = 1 / (1 + k * ε) := (one_div _).symm
      rw [div_le_div_iff₀ (by linarith) hkε_pos]
      have h1 : 1 - 1 / (1 + k * ε) = k * ε / (1 + k * ε) := by
        field_simp [(show 0 < 1 + k * ε by linarith).ne']; ring
      have h2 : k * ε / (1 + k * ε) ≤ 1 - tTwo k := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + k * ε by linarith)
      rw [div_mul_cancel₀ _ (show 0 < 1 + k * ε by linarith).ne'] at h3
      linarith
    · filter_upwards [eventually_gt_atTop kZero] with k hk
      have hk0 := hk_pos hk; have hq2 := qTwo_mem_Ioo01 hk
      set ε := 1 - qTwo k
      have hε_def : ε = 1 - qTwo k := rfl
      have hε0 : 0 < ε := sub_pos.mpr hq2.2
      have h1ε : 0 < 1 - ε := by linarith [hq2.1]
      have hpow_ge : 1 - k * ε / (1 - ε) ≤ tTwo k := by
        rw [tTwo_def, show qTwo k = 1 - ε by linarith]
        calc 1 - k * ε / (1 - ε)
            ≤ Real.exp (-(k * ε / (1 - ε))) := by
              linarith [Real.add_one_le_exp (-(k * ε / (1 - ε)))]
          _ ≤ Real.exp (Real.log (1 - ε) * k) := by
              apply Real.exp_le_exp.mpr
              rw [show -(k * ε / (1 - ε)) = -(ε / (1 - ε)) * k by ring]
              exact mul_le_mul_of_nonneg_right (log_one_sub_ge (by linarith)) hk0.le
          _ = (1 - ε) ^ k := (Real.rpow_def_of_pos h1ε k).symm
      rw [div_le_div_iff₀ (mul_pos hk0 hε0) h1ε]
      have h1 : 1 - tTwo k ≤ k * ε / (1 - ε) := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 h1ε.le
      rw [div_mul_cancel₀ _ h1ε.ne'] at h2
      linarith
  have hmul := hratio.mul tendsto_one_sub_qTwo_div_half_rpow
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop kZero] with k hk
  have hk0 := hk_pos hk; have h1q : 1 - qTwo k ≠ 0 := (sub_pos.mpr (qTwo_mem_Ioo01 hk).2).ne'
  field_simp [hk0.ne', h1q, (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) k).ne']

/-- As `k → ∞`, the upper coexistence density `tTwo k` converges to `1`. -/
theorem tendsto_tTwo_atTop : Tendsto tTwo atTop (𝓝 1) := by
  have h0 : Tendsto (fun k : ℝ ↦ 1 - tTwo k) atTop (𝓝 0) := by
    have hk2 : Tendsto (fun k : ℝ ↦ k * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
      simpa only [pow_one] using
        tendsto_pow_mul_rpow_zero (r := 1 / 2) (by norm_num) (by norm_num) 1
    have h := tendsto_one_sub_tTwo_div.mul hk2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    exact div_mul_cancel₀ (1 - tTwo k)
      (mul_pos hk (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2) k)).ne'
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at h
  exact h.congr fun k ↦ sub_sub_cancel 1 (tTwo k)

/-! ### Section 2: Critical Curve `kCrit` and Theorem 1.6 -/

private theorem tOne_mem_Ioo_tZero {k : ℝ} (hk : kZero < k) : tOne k ∈ Ioo 0 tZero := by
  refine ⟨(tOne_mem_Ioo01 hk).1, ?_⟩
  set k' := (kZero + k) / 2
  have hk'1 : kZero < k' := by dsimp only [k']; linarith
  have hk'2 : k' < k := by dsimp only [k']; linarith
  have hle : tOne k' ≤ tZero := ge_of_tendsto tendsto_tOne_nhdsGT_kZero (by
    filter_upwards [Ioo_mem_nhdsGT hk'1] with s hs
    exact (strictAntiOn_tOne hs.1 hk'1 hs.2).le)
  exact (strictAntiOn_tOne hk'1 hk hk'2).trans_le hle

private theorem tTwo_mem_Ioo_tZero {k : ℝ} (hk : kZero < k) : tTwo k ∈ Ioo tZero 1 := by
  refine ⟨?_, (tTwo_mem_Ioo01 hk).2⟩
  set k' := (kZero + k) / 2
  have hk'1 : kZero < k' := by dsimp only [k']; linarith
  have hk'2 : k' < k := by dsimp only [k']; linarith
  have hge : tZero ≤ tTwo k' := le_of_tendsto tendsto_tTwo_nhdsGT_kZero (by
    filter_upwards [Ioo_mem_nhdsGT hk'1] with s hs
    exact (strictMonoOn_tTwo hs.1 hk'1 hs.2).le)
  exact hge.trans_lt (strictMonoOn_tTwo hk'1 hk hk'2)

private theorem exists_tOne_eq {T : ℝ} (hT : T ∈ Ioo 0 tZero) : ∃ k > kZero, tOne k = T := by
  obtain ⟨a, ha_gt, ha_T⟩ : ∃ a > kZero, T < tOne a :=
    (tendsto_tOne_nhdsGT_kZero.eventually (Ioi_mem_nhds hT.2) |>.and self_mem_nhdsWithin).exists.imp
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨b, hb_gt, hb_T⟩ : ∃ b > a, tOne b < T :=
    (tendsto_tOne_atTop.eventually (Iio_mem_nhds hT.1) |>.and (eventually_gt_atTop a)).exists.imp
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hcont : ContinuousOn tOne (Icc a b) := fun s hs ↦
    (analyticAt_tOne (ha_gt.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨k, hk, hkeq⟩ := intermediate_value_Icc' hb_gt.le hcont ⟨hb_T.le, ha_T.le⟩
  exact ⟨k, ha_gt.trans_le hk.1, hkeq⟩

private theorem exists_tTwo_eq {T : ℝ} (hT : T ∈ Ioo tZero 1) : ∃ k > kZero, tTwo k = T := by
  obtain ⟨a, ha_gt, ha_T⟩ : ∃ a > kZero, tTwo a < T :=
    (tendsto_tTwo_nhdsGT_kZero.eventually (Iio_mem_nhds hT.1) |>.and self_mem_nhdsWithin).exists.imp
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  obtain ⟨b, hb_gt, hb_T⟩ : ∃ b > a, T < tTwo b :=
    (tendsto_tTwo_atTop.eventually (Ioi_mem_nhds hT.2) |>.and (eventually_gt_atTop a)).exists.imp
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  have hcont : ContinuousOn tTwo (Icc a b) := fun s hs ↦
    (analyticAt_tTwo (ha_gt.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨k, hk, hkeq⟩ := intermediate_value_Icc hb_gt.le hcont ⟨ha_T.le, hb_T.le⟩
  exact ⟨k, ha_gt.trans_le hk.1, hkeq⟩

/-- Critical phase-transition curve `kCrit(T)` for `T ∈ (0, 1)`, obtained by inverting `tOne` on
`(0, tZero)` and `tTwo` on `(tZero, 1)`, with `kCrit(tZero) = kZero`. -/
noncomputable def kCrit (T : ℝ) : ℝ := by
  classical
  exact if h1 : T ∈ Ioo 0 tZero then Classical.choose (exists_tOne_eq h1)
    else if h2 : T ∈ Ioo tZero 1 then Classical.choose (exists_tTwo_eq h2)
    else kZero

/-- At `T = tZero`, the critical curve attains `kZero`. -/
theorem kCrit_tZero : kCrit tZero = kZero := by
  classical
  rw [kCrit]; split_ifs with h1 h2
  · exact (lt_irrefl _ h1.2).elim
  · exact (lt_irrefl _ h2.1).elim
  · rfl

/-- For `T ∈ (0, tZero)`, `tOne (kCrit T) = T`. -/
theorem tOne_kCrit {T : ℝ} (hT : T ∈ Ioo 0 tZero) : tOne (kCrit T) = T := by
  classical
  rw [kCrit]; split_ifs
  exact (Classical.choose_spec (exists_tOne_eq hT)).2

/-- For `T ∈ (tZero, 1)`, `tTwo (kCrit T) = T`. -/
theorem tTwo_kCrit {T : ℝ} (hT : T ∈ Ioo tZero 1) : tTwo (kCrit T) = T := by
  classical
  rw [kCrit]; split_ifs with h1
  · exact (lt_asymm h1.2 hT.1).elim
  · exact (Classical.choose_spec (exists_tTwo_eq hT)).2

/-- For `T ∈ (0, 1)` with `T ≠ tZero`, `kZero < kCrit T`. -/
theorem kCrit_gt_kZero_of_ne {T : ℝ} (hT : T ∈ Ioo 0 1) (hne : T ≠ tZero) : kZero < kCrit T := by
  classical
  rw [kCrit]; split_ifs with h1 h2
  · exact (Classical.choose_spec (exists_tOne_eq h1)).1
  · exact (Classical.choose_spec (exists_tTwo_eq h2)).1
  · rcases hne.lt_or_gt with hlt | hgt
    · exact (h1 ⟨hT.1, hlt⟩).elim
    · exact (h2 ⟨hgt, hT.2⟩).elim

/-- For every `T ∈ (0, 1)`, `kZero ≤ kCrit T`. -/
theorem kCrit_ge_kZero {T : ℝ} (hT : T ∈ Ioo 0 1) : kZero ≤ kCrit T := by
  by_cases h : T = tZero
  · rw [h, kCrit_tZero]
  · exact (kCrit_gt_kZero_of_ne hT h).le

/-- Left inverse relation: `kCrit (tOne k) = k` for `k > kZero`. -/
theorem kCrit_tOne {k : ℝ} (hk : kZero < k) : kCrit (tOne k) = k := by
  have hT := tOne_mem_Ioo_tZero hk
  have hgt : kZero < kCrit (tOne k) :=
    kCrit_gt_kZero_of_ne ⟨hT.1, hT.2.trans tZero_mem_Ioo.2⟩ hT.2.ne
  exact strictAntiOn_tOne.injOn hgt hk (tOne_kCrit hT)

/-- Left inverse relation: `kCrit (tTwo k) = k` for `k > kZero`. -/
theorem kCrit_tTwo {k : ℝ} (hk : kZero < k) : kCrit (tTwo k) = k := by
  have hT := tTwo_mem_Ioo_tZero hk
  have hgt : kZero < kCrit (tTwo k) :=
    kCrit_gt_kZero_of_ne ⟨tZero_mem_Ioo.1.trans hT.1, hT.2⟩ hT.1.ne'
  exact strictMonoOn_tTwo.injOn hgt hk (tTwo_kCrit hT)

/-- `kCrit` is strictly decreasing on `(0, tZero]`. -/
theorem strictAntiOn_kCrit_left : StrictAntiOn kCrit (Ioc 0 tZero) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h1 : T₁ ∈ Ioo 0 tZero := ⟨hT₁.1, hlt.trans_le hT₂.2⟩
  rcases hT₂.2.eq_or_lt with rfl | h2lt
  · rw [kCrit_tZero]
    exact kCrit_gt_kZero_of_ne ⟨h1.1, h1.2.trans tZero_mem_Ioo.2⟩ h1.2.ne
  · have h2 : T₂ ∈ Ioo 0 tZero := ⟨hT₂.1, h2lt⟩
    have hk1 := kCrit_gt_kZero_of_ne ⟨h1.1, h1.2.trans tZero_mem_Ioo.2⟩ h1.2.ne
    have hk2 := kCrit_gt_kZero_of_ne ⟨h2.1, h2.2.trans tZero_mem_Ioo.2⟩ h2.2.ne
    by_contra hle; push Not at hle
    have := strictAntiOn_tOne.antitoneOn hk1 hk2 hle
    rw [tOne_kCrit h1, tOne_kCrit h2] at this; linarith

/-- `kCrit` is strictly increasing on `[tZero, 1)`. -/
theorem strictMonoOn_kCrit_right : StrictMonoOn kCrit (Ico tZero 1) := by
  intro T₁ hT₁ T₂ hT₂ hlt
  have h2 : T₂ ∈ Ioo tZero 1 := ⟨hT₁.1.trans_lt hlt, hT₂.2⟩
  rcases hT₁.1.eq_or_lt with rfl | h1gt
  · rw [kCrit_tZero]
    exact kCrit_gt_kZero_of_ne ⟨tZero_mem_Ioo.1.trans h2.1, h2.2⟩ h2.1.ne'
  · have h1 : T₁ ∈ Ioo tZero 1 := ⟨h1gt, hT₁.2⟩
    have hk1 := kCrit_gt_kZero_of_ne ⟨tZero_mem_Ioo.1.trans h1.1, h1.2⟩ h1.1.ne'
    have hk2 := kCrit_gt_kZero_of_ne ⟨tZero_mem_Ioo.1.trans h2.1, h2.2⟩ h2.1.ne'
    by_contra hle; push Not at hle
    have := strictMonoOn_tTwo.monotoneOn hk2 hk1 hle
    rw [tTwo_kCrit h1, tTwo_kCrit h2] at this; linarith

/-- Every point on the critical curve lies strictly above the lower boundary `log₂(1 / T)`. -/
theorem log_two_inv_le_kCrit {T : ℝ} (hT : T ∈ Ioo 0 1) : Real.logb 2 (1 / T) ≤ kCrit T := by
  have hhalf : (1 / 2 : ℝ) ^ kCrit T < T := by
    rcases lt_trichotomy T tZero with hlt | rfl | hgt
    · have hk := kCrit_gt_kZero_of_ne hT hlt.ne
      conv_rhs => rw [← tOne_kCrit ⟨hT.1, hlt⟩]
      exact (tOne_tTwo_chain hk).1
    · rw [kCrit_tZero]; exact half_pow_kZero_lt_tZero
    · have hk := kCrit_gt_kZero_of_ne hT hgt.ne'
      conv_rhs => rw [← tTwo_kCrit ⟨hgt, hT.2⟩]
      exact (tOne_tTwo_chain hk).1.trans (tOne_tTwo_chain hk).2.1
  have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) _) hhalf
  rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at hlog
  rw [Real.logb, one_div, Real.log_inv, div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith

/-- One-dimensional phase characterization (Theorem 1.6(a) of `arXiv:2107.04351`):
the convex minorant agrees with `jFun k` at `T` if and only if `k ≤ kCrit T`. -/
theorem thm_phase_a_1d {T k : ℝ} (hT : T ∈ Ioo 0 1) :
    (jConvexEnvelope k T = jFun k T ↔ k ≤ kCrit T) ∧
      (jConvexEnvelope k T ≠ jFun k T ↔ kCrit T < k) := by
  have hiff : jConvexEnvelope k T = jFun k T ↔ k ≤ kCrit T := by
    by_cases hk0 : k ≤ kZero
    · exact iff_of_true (jConvexEnvelope_eq_jFun_of_le_kZero hk0 T (Ioo_subset_Icc_self hT))
        (hk0.trans (kCrit_ge_kZero hT))
    · push Not at hk0
      rw [jConvexEnvelope_eq_jFun_iff hk0 (Ioo_subset_Icc_self hT)]
      rcases lt_trichotomy T tZero with hlt | rfl | hgt
      · have h1 : T ∈ Ioo 0 tZero := ⟨hT.1, hlt⟩
        have hkT := kCrit_gt_kZero_of_ne hT hlt.ne
        have hnot_hi : T < tTwo k := hlt.trans (tTwo_mem_Ioo_tZero hk0).1
        rw [show (T ∉ Ioo (tOne k) (tTwo k) ↔ T ≤ tOne k) from
          ⟨fun h ↦ by by_contra hgt; push Not at hgt; exact h ⟨hgt, hnot_hi⟩,
           fun hle hmem ↦ not_lt.mpr hle hmem.1⟩]
        conv_lhs => rw [← tOne_kCrit h1]
        exact ⟨fun hle ↦ by
            by_contra hlt'; push Not at hlt'
            exact not_lt.mpr hle (strictAntiOn_tOne hkT hk0 hlt'),
          fun hle ↦ strictAntiOn_tOne.antitoneOn hk0 hkT hle⟩
      · rw [kCrit_tZero]
        exact iff_of_false (fun h ↦ h ⟨(tOne_mem_Ioo_tZero hk0).2, (tTwo_mem_Ioo_tZero hk0).1⟩)
          (not_le.mpr hk0)
      · have h2 : T ∈ Ioo tZero 1 := ⟨hgt, hT.2⟩
        have hkT := kCrit_gt_kZero_of_ne hT hgt.ne'
        have hnot_lo : tOne k < T := (tOne_mem_Ioo_tZero hk0).2.trans hgt
        rw [show (T ∉ Ioo (tOne k) (tTwo k) ↔ tTwo k ≤ T) from
          ⟨fun h ↦ by by_contra hlt'; push Not at hlt'; exact h ⟨hnot_lo, hlt'⟩,
           fun hle hmem ↦ not_lt.mpr hle hmem.2⟩]
        conv_lhs => rw [← tTwo_kCrit h2]
        exact ⟨fun hle ↦ by
            by_contra hlt'; push Not at hlt'
            exact not_lt.mpr hle (strictMonoOn_tTwo hkT hk0 hlt'),
          fun hle ↦ strictMonoOn_tTwo.monotoneOn hk0 hkT hle⟩
  exact ⟨hiff, by rw [ne_eq, hiff, not_le]⟩

/-- `tZero` is the unique global minimizer of `kCrit` on `(0, 1)`. -/
theorem kCrit_unique_min : ∀ T ∈ Ioo (0 : ℝ) 1, T ≠ tZero → kCrit tZero < kCrit T :=
  fun _ hT hne ↦ kCrit_tZero.symm ▸ kCrit_gt_kZero_of_ne hT hne

/-- `kCrit` is real analytic at every `T ∈ (0, 1) \ {tZero}`. -/
theorem analyticAt_kCrit {T : ℝ} (hT : T ∈ Ioo 0 1) (hne : T ≠ tZero) : AnalyticAt ℝ kCrit T := by
  have hk := kCrit_gt_kZero_of_ne hT hne
  rcases hne.lt_or_gt with hlt | hgt
  · have h1 : T ∈ Ioo 0 tZero := ⟨hT.1, hlt⟩
    have hF : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tOne p.2 - p.1) (T, kCrit T) :=
      ((analyticAt_tOne hk).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_fst
    have hF0 : tOne (kCrit T) - T = 0 := sub_eq_zero.mpr (tOne_kCrit h1)
    have hd : deriv (fun z : ℝ ↦ tOne z - T) (kCrit T) ≠ 0 := by
      rw [deriv_sub_const]; exact (deriv_tOne_neg hk).ne
    obtain ⟨g, hg_an, hg0, hg_eq, _⟩ := hF.exists_analyticAt_eventually_eq_zero_iff hF0 hd
    dsimp only at hg0
    refine hg_an.congr ?_
    filter_upwards [hg_eq, hg_an.continuousAt.eventually (Ioi_mem_nhds (hg0.symm ▸ hk))]
      with S hS hgt'
    have ht1 : tOne (g S) = S := sub_eq_zero.mp hS
    conv_rhs => rw [← ht1]
    rw [kCrit_tOne hgt']
  · have h2 : T ∈ Ioo tZero 1 := ⟨hgt, hT.2⟩
    have hF : AnalyticAt ℝ (fun p : ℝ × ℝ ↦ tTwo p.2 - p.1) (T, kCrit T) :=
      ((analyticAt_tTwo hk).comp (f := Prod.snd) analyticAt_snd).sub analyticAt_fst
    have hF0 : tTwo (kCrit T) - T = 0 := sub_eq_zero.mpr (tTwo_kCrit h2)
    have hd : deriv (fun z : ℝ ↦ tTwo z - T) (kCrit T) ≠ 0 := by
      rw [deriv_sub_const]; exact (deriv_tTwo_pos hk).ne'
    obtain ⟨g, hg_an, hg0, hg_eq, _⟩ := hF.exists_analyticAt_eventually_eq_zero_iff hF0 hd
    dsimp only at hg0
    refine hg_an.congr ?_
    filter_upwards [hg_eq, hg_an.continuousAt.eventually (Ioi_mem_nhds (hg0.symm ▸ hk))]
      with S hS hgt'
    have ht2 : tTwo (g S) = S := sub_eq_zero.mp hS
    conv_rhs => rw [← ht2]
    rw [kCrit_tTwo hgt']

/-- As `T ↓ 0`, `kCrit T → +∞`. -/
theorem tendsto_kCrit_nhdsGT_zero : Tendsto kCrit (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  set k := max (kZero + 1) M
  have hk : kZero < k := lt_of_lt_of_le (lt_add_one kZero) (le_max_left _ _)
  have ht1 := tOne_mem_Ioo_tZero hk
  filter_upwards [Ioo_mem_nhdsGT ht1.1] with T hT
  have hanti := strictAntiOn_kCrit_left ⟨hT.1, (hT.2.trans ht1.2).le⟩ ⟨ht1.1, ht1.2.le⟩ hT.2
  rw [kCrit_tOne hk] at hanti
  exact (le_max_right _ _).trans hanti.le

/-- As `T ↑ 1`, `kCrit T → +∞`. -/
theorem tendsto_kCrit_nhdsLT_one : Tendsto kCrit (𝓝[<] 1) atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  set k := max (kZero + 1) M
  have hk : kZero < k := lt_of_lt_of_le (lt_add_one kZero) (le_max_left _ _)
  have ht2 := tTwo_mem_Ioo_tZero hk
  filter_upwards [Ioo_mem_nhdsLT ht2.2] with T hT
  have hmono := strictMonoOn_kCrit_right ⟨ht2.1.le, ht2.2⟩ ⟨(ht2.1.trans hT.1).le, hT.2⟩ hT.1
  rw [kCrit_tTwo hk] at hmono
  exact (le_max_right _ _).trans hmono.le

/-- Theorem 1.6(d) left asymptotic: `(1 / 2) ^ kCrit T / T → 1` as `T ↓ 0`. -/
theorem tendsto_half_rpow_kCrit_div :
    Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) ^ kCrit T / T) (𝓝[>] 0) (𝓝 1) := by
  have h := (tendsto_tOne_div_half_rpow.inv₀ one_ne_zero).comp tendsto_kCrit_nhdsGT_zero
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT tZero_mem_Ioo.1] with T hT
  simp only [Function.comp_apply, inv_div, tOne_kCrit hT]

/-- Theorem 1.6(d) right asymptotic: `kCrit T * (1 / 2) ^ kCrit T / (1 - T) → 1` as `T ↑ 1`. -/
theorem tendsto_kCrit_mul_half_rpow_div :
    Tendsto (fun T : ℝ ↦ kCrit T * (1 / 2 : ℝ) ^ kCrit T / (1 - T)) (𝓝[<] 1) (𝓝 1) := by
  have h := (tendsto_one_sub_tTwo_div.inv₀ one_ne_zero).comp tendsto_kCrit_nhdsLT_one
  rw [inv_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT tZero_mem_Ioo.2] with T hT
  simp only [Function.comp_apply, inv_div, tTwo_kCrit hT]

/-! ### Section 3: Specific Relative Entropy & Spectral Gap 1D Formulas and Taylor Expansions -/

/-- Exact formula from equation (1.28) of `arXiv:2107.04351` (which equals `jFunDeriv2 k T`,
twice the true second-order Taylor coefficient `entropyTaylorCoeff T k`). -/
noncomputable def paperEntropyTaylorCoeff (T k : ℝ) : ℝ :=
  T ^ ((1 - 2 * k) / k) / (2 * k) *
    ((1 / k) * (1 + T ^ (1 / k) / (1 - T ^ (1 / k))) +
      (1 / k - 1) * Real.log (T ^ (1 / k) / (1 - T ^ (1 / k))))

/-- Definitional unfolding of `paperEntropyTaylorCoeff`. -/
theorem paperEntropyTaylorCoeff_def (T k : ℝ) :
    paperEntropyTaylorCoeff T k =
      T ^ ((1 - 2 * k) / k) / (2 * k) *
        ((1 / k) * (1 + T ^ (1 / k) / (1 - T ^ (1 / k))) +
          (1 / k - 1) * Real.log (T ^ (1 / k) / (1 - T ^ (1 / k)))) := by rfl

/-- True second-order Taylor coefficient `J_k''(T) / 2` of the 1D specific relative entropy. -/
noncomputable def entropyTaylorCoeff (T k : ℝ) : ℝ := jFunDeriv2 k T / 2

/-- Definitional unfolding of `entropyTaylorCoeff`. -/
theorem entropyTaylorCoeff_def (T k : ℝ) : entropyTaylorCoeff T k = jFunDeriv2 k T / 2 := by rfl

/-- For `k > 0` and `T ∈ (0, 1)`, `entropyTaylorCoeff T k = paperEntropyTaylorCoeff T k / 2`. -/
theorem entropyTaylorCoeff_eq_half_paper {k T : ℝ} (hk : 0 < k) (hT : T ∈ Ioo (0 : ℝ) 1) :
    entropyTaylorCoeff T k = paperEntropyTaylorCoeff T k / 2 := by
  rw [entropyTaylorCoeff_def, paperEntropyTaylorCoeff_def, jFunDeriv2_eq_paper_formula hk hT]

/-- One-dimensional specific relative entropy formula
`s_∞(k, T) = θ̂(k)(T₁(k) - T) + J_k(T) - J_k(T₁(k))`. -/
noncomputable def sInftyFormula (k T : ℝ) : ℝ :=
  thetaHat k * (tOne k - T) + (jFun k T - jFun k (tOne k))

/-- Definitional unfolding of `sInftyFormula`. -/
theorem sInftyFormula_def (k T : ℝ) :
    sInftyFormula k T = thetaHat k * (tOne k - T) + (jFun k T - jFun k (tOne k)) := by rfl

/-- Equivalent expression of `sInftyFormula k T` anchored at `tTwo k`. -/
theorem sInftyFormula_eq_tTwo {k : ℝ} (hk : kZero < k) (T : ℝ) :
    sInftyFormula k T = thetaHat k * (tTwo k - T) + (jFun k T - jFun k (tTwo k)) := by
  rw [sInftyFormula_def]; linarith [jFun_common_tangent hk]

/-- In the coexistence interval `(tOne k, tTwo k)`, `sInftyFormula k T` is strictly positive. -/
theorem sInftyFormula_pos {k T : ℝ} (hk : kZero < k) (hT : T ∈ Ioo (tOne k) (tTwo k)) :
    0 < sInftyFormula k T := by
  have hT01 : T ∈ Icc (0 : ℝ) 1 :=
    ⟨(tOne_mem_Ioo01 hk).1.le.trans hT.1.le, hT.2.le.trans (tTwo_mem_Ioo01 hk).2.le⟩
  have ⟨hle, hiff⟩ := jFun_common_tangent_le_and_eq_iff hk hT01
  have hne : jFun k (tOne k) + thetaHat k * (T - tOne k) ≠ jFun k T := fun heq ↦
    (hiff.mp heq).elim (fun h ↦ lt_irrefl _ (h ▸ hT.1)) (fun h ↦ lt_irrefl _ (h ▸ hT.2))
  have hlt := lt_of_le_of_ne hle hne
  rw [sInftyFormula_def]; linarith

private theorem mvt_bound_of_eventually_hasDerivAt {g g' : ℝ → ℝ} {x₀ : ℝ} {p : ℕ}
    (hg0 : g x₀ = 0) (hd : ∀ᶠ y in 𝓝 x₀, HasDerivAt g (g' y) y)
    (hO : g' =O[𝓝 x₀] fun x ↦ (x - x₀) ^ p) :
    g =O[𝓝 x₀] fun x ↦ (x - x₀) ^ (p + 1) := by
  rw [Asymptotics.isBigO_iff] at hO ⊢
  obtain ⟨C, hC⟩ := hO
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max C 0, ?_⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hd.and hC)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hmem : ∀ y ∈ Icc x x₀, dist y x₀ < δ := fun y hy ↦ by
      rw [Real.dist_eq] at hx ⊢
      rw [abs_of_nonpos (sub_nonpos.mpr hy.2)]
      rw [abs_of_neg (sub_neg.mpr hlt)] at hx
      linarith [hy.1]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun y hy ↦ (hball (hmem y hy)).1.continuousAt.continuousWithinAt)
      (fun y hy ↦ (hball (hmem y (Ioo_subset_Icc_self hy))).1)
    have hgc : ‖g' c‖ ≤ max C 0 * ‖(c - x₀) ^ p‖ :=
      (hball (hmem c (Ioo_subset_Icc_self hc))).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hgx : g x = g' c * (x - x₀) := by
      have hne : x₀ - x ≠ 0 := (sub_pos.mpr hlt).ne'
      rw [eq_div_iff hne, hg0] at hslope; linarith
    have hc_le : |c - x₀| ≤ |x - x₀| := by
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hlt)]; linarith [hc.1]
    rw [hgx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g' c| * |x - x₀|
        ≤ (max C 0 * |(c - x₀) ^ p|) * |x - x₀| :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hgc) (abs_nonneg _)
      _ = max C 0 * (|c - x₀| ^ p * |x - x₀|) := by rw [abs_pow]; ring
      _ ≤ max C 0 * (|x - x₀| ^ p * |x - x₀|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hc_le p) (abs_nonneg _)) hC0
      _ = max C 0 * ‖(x - x₀) ^ (p + 1)‖ := by
          rw [Real.norm_eq_abs, abs_pow, pow_succ]
  · simp [hg0]
  · have hmem : ∀ y ∈ Icc x₀ x, dist y x₀ < δ := fun y hy ↦ by
      rw [Real.dist_eq] at hx ⊢
      rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]
      rw [abs_of_pos (sub_pos.mpr hgt)] at hx
      linarith [hy.2]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (fun y hy ↦ (hball (hmem y hy)).1.continuousAt.continuousWithinAt)
      (fun y hy ↦ (hball (hmem y (Ioo_subset_Icc_self hy))).1)
    have hgc : ‖g' c‖ ≤ max C 0 * ‖(c - x₀) ^ p‖ :=
      (hball (hmem c (Ioo_subset_Icc_self hc))).2.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hgx : g x = g' c * (x - x₀) := by
      have hne : x - x₀ ≠ 0 := (sub_pos.mpr hgt).ne'
      rw [eq_div_iff hne, hg0] at hslope; linarith
    have hc_le : |c - x₀| ≤ |x - x₀| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hgt)]; linarith [hc.2]
    rw [hgx, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |g' c| * |x - x₀|
        ≤ (max C 0 * |(c - x₀) ^ p|) * |x - x₀| :=
          mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hgc) (abs_nonneg _)
      _ = max C 0 * (|c - x₀| ^ p * |x - x₀|) := by rw [abs_pow]; ring
      _ ≤ max C 0 * (|x - x₀| ^ p * |x - x₀|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hc_le p) (abs_nonneg _)) hC0
      _ = max C 0 * ‖(x - x₀) ^ (p + 1)‖ := by
          rw [Real.norm_eq_abs, abs_pow, pow_succ]

private theorem differentiableAt_jFunDeriv2 {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (jFunDeriv2 k) x := by
  have hu : x ^ (1 / k) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 (one_div_pos.mpr hk)⟩
  have hdu : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (1 / k)) x :=
    (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl hx.1.ne')).differentiableAt
  rw [show jFunDeriv2 k = fun y ↦
      wFun k (y ^ (1 / k)) / (2 * k ^ 2 * (y ^ (1 / k)) ^ (2 * k - 1)) by
    funext y; exact jFunDeriv2_def k y]
  have hnum : DifferentiableAt ℝ (fun y ↦ wFun k (y ^ (1 / k))) x :=
    (hasDerivAt_wFun hu).differentiableAt.comp x hdu
  have hden : DifferentiableAt ℝ (fun y ↦ 2 * k ^ 2 * (y ^ (1 / k)) ^ (2 * k - 1)) x :=
    ((Real.hasDerivAt_rpow_const (p := 2 * k - 1) (Or.inl hu.1.ne')).differentiableAt.comp x
      hdu).const_mul (2 * k ^ 2)
  exact hnum.div hden (mul_pos (mul_pos two_pos (sq_pos_of_pos hk))
    (Real.rpow_pos_of_pos hu.1 _)).ne'

private theorem sInftyFormula_taylor_nhds {k x₀ : ℝ} (hk : kZero < k) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1)
    (hs0 : sInftyFormula k x₀ = 0) (hphi0 : phiFun k (x₀ ^ (1 / k)) = thetaHat k) :
    (fun T ↦ sInftyFormula k T - entropyTaylorCoeff x₀ k * (T - x₀) ^ 2) =O[𝓝 x₀]
      (fun T ↦ (T - x₀) ^ 3) := by
  have hk0 := hk_pos hk
  set g : ℝ → ℝ := fun T ↦ sInftyFormula k T - entropyTaylorCoeff x₀ k * (T - x₀) ^ 2
  set g' : ℝ → ℝ := fun T ↦ phiFun k (T ^ (1 / k)) - thetaHat k - jFunDeriv2 k x₀ * (T - x₀)
  set g'' : ℝ → ℝ := fun T ↦ jFunDeriv2 k T - jFunDeriv2 k x₀
  have hg0 : g x₀ = 0 := by simp [g, hs0]
  have hg'0 : g' x₀ = 0 := by
    dsimp only [g']; rw [hphi0, sub_self, sub_self, mul_zero, sub_zero]
  have hg''_O : g'' =O[𝓝 x₀] fun T ↦ (T - x₀) ^ 1 := by
    have hdiff : DifferentiableAt ℝ g'' x₀ :=
      (differentiableAt_jFunDeriv2 hk0 hx₀).sub (differentiableAt_const _)
    simpa [g'', pow_one] using hdiff.isBigO_sub
  have hg'_O : g' =O[𝓝 x₀] fun T ↦ (T - x₀) ^ 2 := by
    refine mvt_bound_of_eventually_hasDerivAt hg'0 ?_ hg''_O
    filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
    have hd1 := (hasDerivAt_jFun_deriv hk0 hy).sub_const (thetaHat k)
    have hd2 := ((hasDerivAt_id' y).sub_const x₀).const_mul (jFunDeriv2 k x₀)
    convert hd1.sub hd2 using 1; dsimp only [g'']; ring
  refine mvt_bound_of_eventually_hasDerivAt hg0 ?_ hg'_O
  filter_upwards [Ioo_mem_nhds hx₀.1 hx₀.2] with y hy
  have hsf : HasDerivAt (sInftyFormula k) (phiFun k (y ^ (1 / k)) - thetaHat k) y := by
    rw [funext (sInftyFormula_def k)]
    have h1 := ((hasDerivAt_const y (tOne k)).sub (hasDerivAt_id' y)).const_mul (thetaHat k)
    have h2 := (hasDerivAt_jFun hk0 hy).sub_const (jFun k (tOne k))
    convert h1.add h2 using 1; ring
  have hsq : HasDerivAt (fun T ↦ entropyTaylorCoeff x₀ k * (T - x₀) ^ 2)
      (jFunDeriv2 k x₀ * (y - x₀)) y := by
    have h := (((hasDerivAt_id' y).sub_const x₀).pow 2).const_mul (entropyTaylorCoeff x₀ k)
    convert h using 1; rw [entropyTaylorCoeff_def]; ring
  exact hsf.sub hsq

/-- Third-order right Taylor expansion of `sInftyFormula k` at `tOne k`. -/
theorem sInftyFormula_taylor_right {k : ℝ} (hk : kZero < k) :
    (fun T ↦ sInftyFormula k T - entropyTaylorCoeff (tOne k) k * (T - tOne k) ^ 2)
      =O[𝓝[>] (tOne k)] (fun T ↦ (T - tOne k) ^ 3) :=
  (sInftyFormula_taylor_nhds hk (tOne_mem_Ioo01 hk)
    (by simp [sInftyFormula_def])
    (by rw [tOne_rpow_inv hk, phiFun_qOne hk])).mono nhdsWithin_le_nhds

/-- Third-order left Taylor expansion of `sInftyFormula k` at `tTwo k`. -/
theorem sInftyFormula_taylor_left {k : ℝ} (hk : kZero < k) :
    (fun T ↦ sInftyFormula k T - entropyTaylorCoeff (tTwo k) k * (T - tTwo k) ^ 2)
      =O[𝓝[<] (tTwo k)] (fun T ↦ (T - tTwo k) ^ 3) :=
  (sInftyFormula_taylor_nhds hk (tTwo_mem_Ioo01 hk)
    (by simp [sInftyFormula_eq_tTwo hk])
    (by rw [tTwo_rpow_inv hk, phiFun_qTwo hk])).mono nhdsWithin_le_nhds

/-- First-order Taylor coefficient of the 1D spectral gap (equation (1.32) of
`arXiv:2107.04351`). -/
noncomputable def spectralTaylorCoeff (T k : ℝ) : ℝ :=
  (tTwo k ^ (1 / k) - tOne k ^ (1 / k)) / (tTwo k - tOne k) - (1 / k) * T ^ ((1 - k) / k)

/-- Definitional unfolding of `spectralTaylorCoeff`. -/
theorem spectralTaylorCoeff_def (T k : ℝ) :
    spectralTaylorCoeff T k =
      (tTwo k ^ (1 / k) - tOne k ^ (1 / k)) / (tTwo k - tOne k) -
        (1 / k) * T ^ ((1 - k) / k) := by rfl

/-- One-dimensional spectral-gap difference formula (equation (1.30) of `arXiv:2107.04351`). -/
noncomputable def spectralGapFormula (k T : ℝ) : ℝ :=
  (tOne k ^ (1 / k) * (tTwo k - T) + tTwo k ^ (1 / k) * (T - tOne k)) / (tTwo k - tOne k) -
    T ^ (1 / k)

/-- Definitional unfolding of `spectralGapFormula`. -/
theorem spectralGapFormula_def (k T : ℝ) :
    spectralGapFormula k T =
      (tOne k ^ (1 / k) * (tTwo k - T) + tTwo k ^ (1 / k) * (T - tOne k)) / (tTwo k - tOne k) -
        T ^ (1 / k) := by rfl

/-- On `(tOne k, tTwo k)`, the spectral gap difference `spectralGapFormula k T` is strictly
negative by strict concavity of `x ↦ x ^ (1 / k)`. -/
theorem spectralGapFormula_neg {k T : ℝ} (hk : kZero < k) (hT : T ∈ Ioo (tOne k) (tTwo k)) :
    spectralGapFormula k T < 0 := by
  have hk0 := hk_pos hk; have hk1 := hk_gt1 hk
  have hd : 0 < tTwo k - tOne k := sub_pos.mpr (tOne_tTwo_chain hk).2.1
  set a := (tTwo k - T) / (tTwo k - tOne k)
  set b := (T - tOne k) / (tTwo k - tOne k)
  have ha : 0 < a := div_pos (sub_pos.mpr hT.2) hd
  have hb : 0 < b := div_pos (sub_pos.mpr hT.1) hd
  have hab : a + b = 1 := by dsimp only [a, b]; field_simp [hd.ne']; ring
  have hcomb : a * tOne k + b * tTwo k = T := by
    dsimp only [a, b]; field_simp [hd.ne']; ring
  have hconc := Real.strictConcaveOn_rpow (one_div_pos.mpr hk0) (by rw [div_lt_one hk0]; exact hk1)
  have hlt := hconc.2 (tOne_mem_Ioo01 hk).1.le (tTwo_mem_Ioo01 hk).1.le
    (tOne_tTwo_chain hk).2.1.ne ha hb hab
  simp only [smul_eq_mul, hcomb] at hlt
  rw [spectralGapFormula_def, show (tOne k ^ (1 / k) * (tTwo k - T) +
      tTwo k ^ (1 / k) * (T - tOne k)) / (tTwo k - tOne k) =
      a * tOne k ^ (1 / k) + b * tTwo k ^ (1 / k) by
    dsimp only [a, b]; field_simp [hd.ne']]
  linarith

private theorem spectralGapFormula_taylor_nhds {k x₀ : ℝ} (hk : kZero < k) (hx₀ : 0 < x₀)
    (hf0 : spectralGapFormula k x₀ = 0) :
    (fun T ↦ spectralGapFormula k T - spectralTaylorCoeff x₀ k * (T - x₀)) =O[𝓝 x₀]
      (fun T ↦ (T - x₀) ^ 2) := by
  have hk0 := hk_pos hk
  have hexp : 1 / k - 1 = (1 - k) / k := by field_simp [hk0.ne']
  set g : ℝ → ℝ := fun T ↦ spectralGapFormula k T - spectralTaylorCoeff x₀ k * (T - x₀)
  set g' : ℝ → ℝ := fun T ↦ spectralTaylorCoeff T k - spectralTaylorCoeff x₀ k
  have hg0 : g x₀ = 0 := by simp [g, hf0]
  have hg'_O : g' =O[𝓝 x₀] fun T ↦ (T - x₀) ^ 1 := by
    have hdiff : DifferentiableAt ℝ g' x₀ := by
      rw [show g' = fun T ↦ (tTwo k ^ (1 / k) - tOne k ^ (1 / k)) / (tTwo k - tOne k) -
          (1 / k) * T ^ ((1 - k) / k) - spectralTaylorCoeff x₀ k by
        funext T; simp only [g', spectralTaylorCoeff_def]]
      exact ((differentiableAt_const _).sub
        ((Real.hasDerivAt_rpow_const (p := (1 - k) / k) (Or.inl hx₀.ne')).differentiableAt.const_mul
          (1 / k))).sub (differentiableAt_const _)
    simpa [g', pow_one] using hdiff.isBigO_sub
  refine mvt_bound_of_eventually_hasDerivAt hg0 ?_ hg'_O
  filter_upwards [Ioi_mem_nhds hx₀] with y hy
  have hlin : HasDerivAt
      (fun T ↦ (tOne k ^ (1 / k) * (tTwo k - T) + tTwo k ^ (1 / k) * (T - tOne k)) /
        (tTwo k - tOne k))
      ((tTwo k ^ (1 / k) - tOne k ^ (1 / k)) / (tTwo k - tOne k)) y := by
    have h1 := ((hasDerivAt_const y (tTwo k)).sub (hasDerivAt_id' y)).const_mul (tOne k ^ (1 / k))
    have h2 := ((hasDerivAt_id' y).sub_const (tOne k)).const_mul (tTwo k ^ (1 / k))
    convert (h1.add h2).div_const (tTwo k - tOne k) using 1; ring
  have hsf : HasDerivAt (spectralGapFormula k) (spectralTaylorCoeff y k) y := by
    rw [funext (spectralGapFormula_def k)]
    convert hlin.sub (Real.hasDerivAt_rpow_const (p := 1 / k) (Or.inl hy.ne')) using 1
    rw [spectralTaylorCoeff_def, hexp]
  have hsub := ((hasDerivAt_id' y).sub_const x₀).const_mul (spectralTaylorCoeff x₀ k)
  convert hsf.sub hsub using 1; dsimp only [g']; ring

/-- Second-order right Taylor expansion of `spectralGapFormula k` at `tOne k`. -/
theorem spectralGapFormula_taylor_right {k : ℝ} (hk : kZero < k) :
    (fun T ↦ spectralGapFormula k T - spectralTaylorCoeff (tOne k) k * (T - tOne k))
      =O[𝓝[>] (tOne k)] (fun T ↦ (T - tOne k) ^ 2) :=
  (spectralGapFormula_taylor_nhds hk (tOne_mem_Ioo01 hk).1 (by
    have hd : tTwo k - tOne k ≠ 0 := (sub_pos.mpr (tOne_tTwo_chain hk).2.1).ne'
    rw [spectralGapFormula_def]; field_simp [hd]; ring)).mono nhdsWithin_le_nhds

/-- Second-order left Taylor expansion of `spectralGapFormula k` at `tTwo k`. -/
theorem spectralGapFormula_taylor_left {k : ℝ} (hk : kZero < k) :
    (fun T ↦ spectralGapFormula k T - spectralTaylorCoeff (tTwo k) k * (T - tTwo k))
      =O[𝓝[<] (tTwo k)] (fun T ↦ (T - tTwo k) ^ 2) :=
  (spectralGapFormula_taylor_nhds hk (tTwo_mem_Ioo01 hk).1 (by
    have hd : tTwo k - tOne k ≠ 0 := (sub_pos.mpr (tOne_tTwo_chain hk).2.1).ne'
    rw [spectralGapFormula_def]; field_simp [hd]; ring)).mono nhdsWithin_le_nhds

end Papers.arxiv_2107_04351
