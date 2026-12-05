module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Nirupam Ghosh, "Bohr type
   inequality for {C}es\'{a}ro and {B}ernardi integral operator on simply connected domain",
   arXiv:2106.10735, https://arxiv.org/abs/2106.10735. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10735.CesaroRadius

import Mathlib.Analysis.Complex.AbsMax

/-!
# Sharp Cesàro--Bohr Inequality on Shifted Discs

Formalization of the sharp Bohr-type inequality for the analytic Cesàro operator $\mathcal{C}$ on
the shifted-disc domains
$\Omega_{\gamma} = \{z \in \mathbb{C} : |z + \gamma / (1 - \gamma)| < 1 / (1 - \gamma)\}$
($0 \le \gamma < 1$), its sharpness along shifted-disc Möbius extremals, and the $\gamma = 0$
unit-disc specialization from Vasudevarao Allu and Nirupam Ghosh, *Bohr type inequality for Cesáro
and Bernardi integral operator on simply connected domain* (`arXiv:2106.10735`), proved under
standard Lean axioms.

## Main declarations

- `IsBoundedAnalyticOn.cesaroMajorant_le_tsum_of_shiftedDisc`,
  `IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc`,
  `cesaroMajorant_hasSum_le_inv_mul_log_of_shiftedDisc`,
  `IsBoundedAnalyticOn.cesaroMajorant_le_of_shiftedDisc_of_norm_eq`,
  `IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit_of_shiftedDisc`:
  sharp Cesàro--Bohr inequality on $\mathcal{B}(\Omega_{\gamma})$ and equality characterization.
- `norm_taylorCoeffZero_shiftedDiscMoebius_eq_div`,
  `sum_norm_taylorCoeffZero_shiftedDiscMoebius`, `cesaroMajorant_shiftedDiscMoebius`,
  `tendsto_cesaroMajorant_shiftedDiscMoebius_sub_div`,
  `exists_isBoundedAnalyticOn_shiftedDisc_inv_mul_log_lt_cesaroMajorant`,
  `sSup_cesaroMajorant_shiftedDisc_eq`:
  extremal Cesàro majorant, boundary slope at $a \to 1^-$, sharpness beyond $R_{\gamma}$, and
  supremum characterization of $R_{\gamma}$.
- `cesaroMajorant_le_inv_mul_log_unitDisc_of_gamma_zero`,
  `sSup_cesaroMajorant_unitDisc_eq`, `cesaroMajorant_unitDisc_le_inv_mul_log_and_sSup`:
  recovery of the unit-disc Cesàro--Bohr theorem at $\gamma = 0$.
- `exists_nonconst_witness_cesaroShifted`: non-constant witness on $\Omega_{1/2}$.

## Source correspondence

In `main.tex`:
- `` (Theorem B): `cesaroMajorant_unitDisc_le_inv_mul_log_and_sSup`,
  `sSup_cesaroMajorant_unitDisc_eq`.
- `` & `` (Theorem 2.1, eq. (2.1)):
  `IsBoundedAnalyticOn.cesaroMajorant_le_tsum_of_shiftedDisc`,
  `IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc`,
  `cesaroMajorant_hasSum_le_inv_mul_log_of_shiftedDisc`,
  `IsBoundedAnalyticOn.cesaroMajorant_le_of_shiftedDisc_of_norm_eq`,
  `IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit_of_shiftedDisc`,
  `exists_isBoundedAnalyticOn_shiftedDisc_inv_mul_log_lt_cesaroMajorant`,
  `sSup_cesaroMajorant_shiftedDisc_eq`.
- `` (eq. (2.6)): `norm_taylorCoeffZero_shiftedDiscMoebius_eq_div`,
  `sum_norm_taylorCoeffZero_shiftedDiscMoebius`, `cesaroMajorant_shiftedDiscMoebius`,
  `tendsto_cesaroMajorant_shiftedDiscMoebius_sub_div`.
- Remark 2.1 ($\gamma = 0$): `cesaroMajorant_le_inv_mul_log_unitDisc_of_gamma_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_10735

open Complex PaperLib.Complex Filter MeasureTheory Metric Set Topology

/-! ### Sharp Cesàro--Bohr inequality on `shiftedDisc γ` -/

private lemma cesaroMajorant_le_bound_of_shiftedDisc {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    cesaroMajorant f r - r⁻¹ * Real.log (1 / (1 - r)) ≤
      (1 - ‖f 0‖) / (1 + γ) *
        ((1 + ‖f 0‖) / (1 - r) - (2 + γ + ‖f 0‖) / r * Real.log (1 / (1 - r))) := by
  set a : ℝ := ‖f 0‖
  have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
  have hf_ball : IsBoundedAnalyticOn (Metric.ball 0 1) f := hf.mono (ball_subset_shiftedDisc hγ)
  have hsum_cm := (summable_cesaroMajorant hf_ball.differentiableOn ⟨hr₀.le, hr₁⟩).hasSum
  have hsum_log := hasSum_pow_div_nat_add_one_real hr₀ hr₁
  have hsum_geom := hasSum_geometric_of_lt_one hr₀.le hr₁
  have hdiff := hsum_cm.sub hsum_log
  have hrhs_sum := (hsum_geom.mul_left ((1 - a) / (1 + γ) * (1 + a))).sub
    (hsum_log.mul_left ((1 - a) / (1 + γ) * (2 + γ + a)))
  have hterm_le : ∀ n : ℕ,
      ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n -
        r ^ n / ((n + 1 : ℕ) : ℝ) ≤
      (1 - a) / (1 + γ) * (1 + a) * r ^ n -
        (1 - a) / (1 + γ) * (2 + γ + a) * (r ^ n / ((n + 1 : ℕ) : ℝ)) := by
    intro n
    have hpart_le : ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ ≤
        a + n * ((1 - a ^ 2) / (1 + γ)) := by
      rw [Finset.sum_range_succ', taylorCoeffZero_zero]
      have hrest : ∑ k ∈ Finset.range n, ‖taylorCoeffZero f (k + 1)‖ ≤
          n * ((1 - a ^ 2) / (1 + γ)) := by
        simpa [nsmul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range n)
          (fun k ↦ ‖taylorCoeffZero f (k + 1)‖) ((1 - a ^ 2) / (1 + γ)) fun k _ ↦
            hf.norm_taylorCoeffZero_le_div_one_add hγ (Nat.succ_pos k)
      linarith
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hcoeff : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) -
        ((n + 1 : ℕ) : ℝ)⁻¹ ≤
        (1 - a) / (1 + γ) * (1 + a) -
          (1 - a) / (1 + γ) * (2 + γ + a) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ * (a + n * ((1 - a ^ 2) / (1 + γ))) := by gcongr
      have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * (a + n * ((1 - a ^ 2) / (1 + γ))) - ((n + 1 : ℕ) : ℝ)⁻¹ =
          (1 - a) / (1 + γ) * (1 + a) -
            (1 - a) / (1 + γ) * (2 + γ + a) * ((n + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp [hn_pos.ne', h1pγ.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hr₀.le n)
    calc ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) * r ^ n -
          r ^ n / ((n + 1 : ℕ) : ℝ)
        = (((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖) -
            ((n + 1 : ℕ) : ℝ)⁻¹) * r ^ n := by ring
      _ ≤ ((1 - a) / (1 + γ) * (1 + a) -
            (1 - a) / (1 + γ) * (2 + γ + a) * ((n + 1 : ℕ) : ℝ)⁻¹) * r ^ n := hmul
      _ = (1 - a) / (1 + γ) * (1 + a) * r ^ n -
            (1 - a) / (1 + γ) * (2 + γ + a) * (r ^ n / ((n + 1 : ℕ) : ℝ)) := by ring
  have hle := hasSum_le hterm_le hdiff hrhs_sum
  rw [← cesaroMajorant_def] at hle
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr₁).ne'
  exact hle.trans_eq (by field_simp [hr₀.ne', h1mr, h1pγ.ne'])

private lemma inv_sub_inv_mul_log_pos {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < (1 - r)⁻¹ - r⁻¹ * Real.log (1 / (1 - r)) := by
  have hgeom := hasSum_geometric_of_lt_one hr₀.le hr₁
  have hlog := hasSum_pow_div_nat_add_one_real hr₀ hr₁
  have hlt : ∑' n : ℕ, r ^ n / ((n + 1 : ℕ) : ℝ) < ∑' n : ℕ, r ^ n := by
    refine hlog.summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ hgeom.summable
    · exact div_le_self (pow_nonneg hr₀.le n) (by exact_mod_cast Nat.succ_pos n)
    · rw [pow_one]; push_cast; linarith
  rw [hlog.tsum_eq, hgeom.tsum_eq] at hlt; linarith

private lemma cesaroShiftedLambda_le_zero {γ a r : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (hr : r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius γ)) (ha : a ≤ 1) :
    (2 : ℝ) / (1 - r) - (3 + γ) / r * Real.log (1 / (1 - r)) ≤ 0 ∧
      ((1 + a) / (1 - r) - (2 + γ + a) / r * Real.log (1 / (1 - r))) =
        (2 / (1 - r) - (3 + γ) / r * Real.log (1 / (1 - r))) -
          (1 - a) * ((1 - r)⁻¹ - r⁻¹ * Real.log (1 / (1 - r))) ∧
      (1 + a) / (1 - r) - (2 + γ + a) / r * Real.log (1 / (1 - r)) ≤ 0 := by
  have hr₁ : r < 1 := hr.2.trans_lt (cesaroShiftedBohrRadius_mem_Ioo hγ).2
  have h1mr : 0 < 1 - r := sub_pos.mpr hr₁
  have hphi_nonneg : 0 ≤ cesaroShiftedBohrFn γ r := by
    rcases eq_or_lt_of_le hr.2 with rfl | hlt
    · exact (cesaroShiftedBohrFn_cesaroShiftedBohrRadius hγ).ge
    · exact (cesaroShiftedBohrFn_pos_of_mem_Ioo hγ ⟨hr.1, hlt⟩).le
  have hrel : (2 : ℝ) / (1 - r) - (3 + γ) / r * Real.log (1 / (1 - r)) =
      -cesaroShiftedBohrFn γ r / (r * (1 - r)) := by
    rw [cesaroShiftedBohrFn_apply]; field_simp [hr.1.ne', h1mr.ne']; ring
  have hlam1 : (2 : ℝ) / (1 - r) - (3 + γ) / r * Real.log (1 / (1 - r)) ≤ 0 :=
    hrel ▸ div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hphi_nonneg) (mul_pos hr.1 h1mr).le
  have hident : (1 + a) / (1 - r) - (2 + γ + a) / r * Real.log (1 / (1 - r)) =
      (2 / (1 - r) - (3 + γ) / r * Real.log (1 / (1 - r))) -
        (1 - a) * ((1 - r)⁻¹ - r⁻¹ * Real.log (1 / (1 - r))) := by
    field_simp [hr.1.ne', h1mr.ne']; ring
  refine ⟨hlam1, hident, ?_⟩
  rw [hident]; linarith [mul_nonneg (sub_nonneg.mpr ha) (inv_sub_inv_mul_log_pos hr.1 hr₁).le]

/-- Sharp Cesàro--Bohr inequality on `shiftedDisc γ` in power-series form: for `γ ∈ [0, 1)`,
`f ∈ ℬ(shiftedDisc γ)`, and `r ∈ [0, cesaroShiftedBohrRadius γ]`,
`cesaroMajorant f r ≤ ∑' n, r ^ n / (n + 1)`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_le_tsum_of_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (cesaroShiftedBohrRadius γ)) :
    cesaroMajorant f r ≤ ∑' n : ℕ, r ^ n / ((n + 1 : ℕ) : ℝ) := by
  rcases eq_or_lt_of_le hr.1 with rfl | hr₀
  · have hzero : ∑' n : ℕ, (0 : ℝ) ^ n / ((n + 1 : ℕ) : ℝ) = 1 :=
      tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn]) |>.trans (by norm_num)
    rw [cesaroMajorant_zero, hzero]; exact hf.norm_le_one (zero_mem_shiftedDisc hγ)
  · have hr₁ : r < 1 := hr.2.trans_lt (cesaroShiftedBohrRadius_mem_Ioo hγ).2
    rw [(hasSum_pow_div_nat_add_one_real hr₀ hr₁).tsum_eq]
    have hbound := cesaroMajorant_le_bound_of_shiftedDisc hγ hf hr₀ hr₁
    have ha_le : ‖f 0‖ ≤ 1 := hf.norm_le_one (zero_mem_shiftedDisc hγ)
    have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
    have hlam := (cesaroShiftedLambda_le_zero hγ ⟨hr₀, hr.2⟩ ha_le).2.2
    have hpref : 0 ≤ (1 - ‖f 0‖) / (1 + γ) := div_nonneg (sub_nonneg.mpr ha_le) h1pγ.le
    linarith [mul_nonpos_of_nonneg_of_nonpos hpref hlam]

/-- Sharp Cesàro--Bohr inequality on `shiftedDisc γ` in logarithmic form: for `γ ∈ [0, 1)`,
`f ∈ ℬ(shiftedDisc γ)`, and `r ∈ (0, cesaroShiftedBohrRadius γ]`,
`cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius γ)) :
    cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  have h := cesaroMajorant_le_tsum_of_shiftedDisc hγ hf ⟨hr.1.le, hr.2⟩
  have hr₁ : r < 1 := hr.2.trans_lt (cesaroShiftedBohrRadius_mem_Ioo hγ).2
  rwa [(hasSum_pow_div_nat_add_one_real hr.1 hr₁).tsum_eq] at h

/-- Explicit power-series formulation of the shifted-disc Cesàro--Bohr inequality: if
`γ ∈ [0, 1)`, `f ∈ ℬ(shiftedDisc γ)`, `f z = ∑' n, a n * z ^ n` on `Metric.ball (0 : ℂ) 1`,
and `r ∈ (0, cesaroShiftedBohrRadius γ]`, then
`∑' n, ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n ≤
  r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem cesaroMajorant_hasSum_le_inv_mul_log_of_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius γ)) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), ‖a k‖) * r ^ n) ≤
      r⁻¹ * Real.log (1 / (1 - r)) := by
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have h := IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc hγ hf hr
  rw [cesaroMajorant_def] at h
  simpa only [hcoeff] using h

/-- Pointwise radial formulation of the shifted-disc Cesàro--Bohr inequality: for `γ ∈ [0, 1)`,
`f ∈ ℬ(shiftedDisc γ)`, and any nonzero `z ∈ Metric.ball (0 : ℂ) 1` with `‖z‖ = r` and
`r ≤ cesaroShiftedBohrRadius γ`, `cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_le_of_shiftedDisc_of_norm_eq {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) {r : ℝ} (hrz : ‖z‖ = r)
    (hr : r ≤ cesaroShiftedBohrRadius γ) :
    cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  have hr₀ : 0 < r := hrz ▸ norm_pos_iff.mpr hz0
  rw [← (hasSum_pow_div_nat_add_one_real hr₀ (hrz ▸ mem_ball_zero_iff.mp hz)).tsum_eq]
  exact cesaroMajorant_le_tsum_of_shiftedDisc hγ hf ⟨hr₀.le, hr⟩

private lemma taylorCoeffZero_eq_of_eqOn_const_ball {f : ℂ → ℂ} {c : ℂ}
    (hconst : Set.EqOn f (Function.const ℂ c) (Metric.ball 0 1)) (k : ℕ) :
    taylorCoeffZero f k = if k = 0 then c else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball (a := fun n ↦ if n = 0 then c else 0)
    (fun w hw ↦ ?_) k
  rw [hconst hw, Function.const_apply]
  simpa using hasSum_single (f := fun n : ℕ ↦ (if n = 0 then c else 0) * w ^ n) 0
    fun n hn ↦ by simp [hn]

/-- Equality characterization in the shifted-disc Cesàro--Bohr inequality: for `γ ∈ [0, 1)`,
`f ∈ ℬ(shiftedDisc γ)`, and `r ∈ (0, cesaroShiftedBohrRadius γ]`,
`cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r))` holds if and only if `f` is a unimodular
constant on `shiftedDisc γ`. -/
theorem IsBoundedAnalyticOn.cesaroMajorant_eq_iff_const_unit_of_shiftedDisc {γ : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) {f : ℂ → ℂ} (hf : IsBoundedAnalyticOn (shiftedDisc γ) f)
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius γ)) :
    cesaroMajorant f r = r⁻¹ * Real.log (1 / (1 - r)) ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ Set.EqOn f (Function.const ℂ c) (shiftedDisc γ) := by
  have hr₁ : r < 1 := hr.2.trans_lt (cesaroShiftedBohrRadius_mem_Ioo hγ).2
  constructor
  · intro heq
    have ha_eq : ‖f 0‖ = 1 := by
      by_contra hne
      have ha_lt : ‖f 0‖ < 1 := lt_of_le_of_ne (hf.norm_le_one (zero_mem_shiftedDisc hγ)) hne
      have hbound := cesaroMajorant_le_bound_of_shiftedDisc hγ hf hr.1 hr₁
      obtain ⟨hlam1, hident, -⟩ := cesaroShiftedLambda_le_zero hγ hr ha_lt.le
      have hslope := inv_sub_inv_mul_log_pos hr.1 hr₁
      have hlam_lt : (1 + ‖f 0‖) / (1 - r) - (2 + γ + ‖f 0‖) / r * Real.log (1 / (1 - r)) < 0 := by
        rw [hident]; linarith [mul_pos (sub_pos.mpr ha_lt) hslope]
      have h1pγ : 0 < 1 + γ := by linarith [hγ.1]
      have hpref_pos : 0 < (1 - ‖f 0‖) / (1 + γ) := div_pos (sub_pos.mpr ha_lt) h1pγ
      linarith [mul_neg_of_pos_of_neg hpref_pos hlam_lt]
    have hmax : IsMaxOn (norm ∘ f) (shiftedDisc γ) 0 :=
      fun z hz ↦ (hf.norm_le_one hz).trans_eq ha_eq.symm
    exact ⟨f 0, ha_eq, Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_shiftedDisc γ).isPreconnected (isOpen_shiftedDisc γ) hf.differentiableOn
      (zero_mem_shiftedDisc hγ) hmax⟩
  · rintro ⟨c, hc, hconst⟩
    have hcoeff := taylorCoeffZero_eq_of_eqOn_const_ball
      (hconst.mono (ball_subset_shiftedDisc hγ))
    rw [cesaroMajorant_def, ← (hasSum_pow_div_nat_add_one_real hr.1 hr₁).tsum_eq]
    congr 1 with n
    have hsum_one : ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero f k‖ = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [hcoeff 0]; simp [hc]
      · intro k _ hk0; rw [hcoeff k]; simp [hk0]
      · simp
    rw [hsum_one, mul_one, inv_mul_eq_div]

/-! ### Sharpness of $R_{\gamma}$ via shifted-disc Möbius extremals -/

private lemma one_sub_mul_pos_of_mem_Ioo {γ a : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1)
    (ha : a ∈ Set.Ioo (0 : ℝ) 1) : 0 < 1 - a * γ := by nlinarith [hγ.1, hγ.2, ha.1, ha.2]

/-- Norm of the `n`-th Taylor coefficient (`n ≥ 1`) of `Complex.shiftedDiscMoebius γ a` for
`γ ∈ [0, 1)` and `a ∈ (0, 1)` in geometric-power form:
`‖taylorCoeffZero (shiftedDiscMoebius γ a) n‖ =
(1 - a ^ 2) / (a * (1 - a * γ)) * (a * (1 - γ) / (1 - a * γ)) ^ n`. -/
theorem norm_taylorCoeffZero_shiftedDiscMoebius_eq_div {γ a : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖taylorCoeffZero (shiftedDiscMoebius γ a) n‖ =
      (1 - a ^ 2) / (a * (1 - a * γ)) * (a * (1 - γ) / (1 - a * γ)) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  have habs : |a| < 1 := by rw [abs_of_pos ha.1]; exact ha.2
  have hden : 0 < 1 - a * γ := one_sub_mul_pos_of_mem_Ioo hγ ha
  rw [norm_taylorCoeffZero_shiftedDiscMoebius_succ hγ habs m, abs_of_pos ha.1,
    pow_succ (a * (1 - γ) / (1 - a * γ)) m]
  set p : ℝ := (a * (1 - γ) / (1 - a * γ)) ^ m
  field_simp [ha.1.ne', hden.ne']

/-- Partial sum of Taylor coefficient norms of `Complex.shiftedDiscMoebius γ a` for `γ ∈ [0, 1)`
and `a ∈ (γ, 1)`:
$$\sum_{k=0}^n |a_k(f_{\gamma, a})| = \frac{1 + 2a - 2\gamma - a\gamma}{1 - a\gamma} -
  \frac{(1 + a)(1 - \gamma)}{1 - a\gamma} \left(\frac{a(1 - \gamma)}{1 - a\gamma}\right)^n.$$ -/
theorem sum_norm_taylorCoeffZero_shiftedDiscMoebius {γ a : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Ioo γ 1) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero (shiftedDiscMoebius γ a) k‖ =
      (1 + 2 * a - 2 * γ - a * γ) / (1 - a * γ) -
        (1 + a) * (1 - γ) / (1 - a * γ) * (a * (1 - γ) / (1 - a * γ)) ^ n := by
  have ha0 : 0 < a := hγ.1.trans_lt ha.1
  have habs : |a| < 1 := by rw [abs_of_pos ha0]; exact ha.2
  have hden : 0 < 1 - a * γ := one_sub_mul_pos_of_mem_Ioo hγ ⟨ha0, ha.2⟩
  induction n with
  | zero =>
    have h0_nonneg : 0 ≤ (a - γ) / (1 - a * γ) := div_nonneg (sub_pos.mpr ha.1).le hden.le
    rw [Finset.sum_range_one, taylorCoeffZero_shiftedDiscMoebius_zero, norm_real,
      Real.norm_of_nonneg h0_nonneg, pow_zero]
    field_simp [hden.ne']; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, norm_taylorCoeffZero_shiftedDiscMoebius_succ hγ habs n,
      abs_of_pos ha0, pow_succ (a * (1 - γ) / (1 - a * γ)) n]
    set p : ℝ := (a * (1 - γ) / (1 - a * γ)) ^ n
    field_simp [hden.ne']; ring

/-- Closed-form Cesàro majorant of `Complex.shiftedDiscMoebius γ a` for `γ ∈ [0, 1)`,
`a ∈ (γ, 1)`, and `r ∈ (0, 1)`:
$$\mathcal{C}_{f_{\gamma, a}}(r) =
  \frac{1 + 2a - 2\gamma - a\gamma}{(1 - a\gamma) r} \ln \frac{1}{1 - r} -
  \frac{1 + a}{a r} \ln \frac{1}{1 - \frac{a(1 - \gamma)}{1 - a\gamma} r}.$$ -/
theorem cesaroMajorant_shiftedDiscMoebius {γ a r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (ha : a ∈ Set.Ioo γ 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    cesaroMajorant (shiftedDiscMoebius γ a) r =
      (1 + 2 * a - 2 * γ - a * γ) / ((1 - a * γ) * r) * Real.log (1 / (1 - r)) -
        (1 + a) / (a * r) * Real.log (1 / (1 - a * (1 - γ) / (1 - a * γ) * r)) := by
  have ha0 : 0 < a := hγ.1.trans_lt ha.1
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hden : 0 < 1 - a * γ := one_sub_mul_pos_of_mem_Ioo hγ ⟨ha0, ha.2⟩
  let c : ℝ := a * (1 - γ) / (1 - a * γ)
  have hc_pos : 0 < c := div_pos (mul_pos ha0 h1mγ) hden
  have hc_lt : c < 1 := by
    dsimp only [c]; rw [div_lt_one hden]; nlinarith [hγ.1, ha.2]
  have hcr0 : 0 < c * r := mul_pos hc_pos hr.1
  have hcr1 : c * r < 1 := (mul_lt_of_lt_one_left hr.1 hc_lt).trans hr.2
  have hsum1 := (hasSum_pow_div_nat_add_one_real hr.1 hr.2).mul_left
    ((1 + 2 * a - 2 * γ - a * γ) / (1 - a * γ))
  have hsum2 := (hasSum_pow_div_nat_add_one_real hcr0 hcr1).mul_left
    ((1 + a) * (1 - γ) / (1 - a * γ))
  have hsub := hsum1.sub hsum2
  have hterm : (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        (∑ k ∈ Finset.range (n + 1), ‖taylorCoeffZero (shiftedDiscMoebius γ a) k‖) * r ^ n) =
      fun n : ℕ ↦
        (1 + 2 * a - 2 * γ - a * γ) / (1 - a * γ) * (r ^ n / ((n + 1 : ℕ) : ℝ)) -
          (1 + a) * (1 - γ) / (1 - a * γ) * ((c * r) ^ n / ((n + 1 : ℕ) : ℝ)) := by
    ext n
    rw [sum_norm_taylorCoeffZero_shiftedDiscMoebius hγ ha n, mul_pow]; dsimp only [c]; ring
  rw [cesaroMajorant_def, hterm, hsub.tsum_eq]
  dsimp only [c]; field_simp [ha0.ne', hr.1.ne', h1mγ.ne', hden.ne']

/-- Boundary slope as `a → 1⁻` of the Cesàro majorant excess for `Complex.shiftedDiscMoebius γ a`:
$$\lim_{a \to 1^-} \frac{\mathcal{C}_{f_{\gamma, a}}(r) - r^{-1}\ln(1 / (1 - r))}{1 - a} =
  -\frac{\Phi_{\mathcal{C}, \gamma}(r)}{(1 - \gamma) r (1 - r)}.$$ -/
theorem tendsto_cesaroMajorant_shiftedDiscMoebius_sub_div {γ r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto
      (fun a : ℝ ↦
        (cesaroMajorant (shiftedDiscMoebius γ a) r - r⁻¹ * Real.log (1 / (1 - r))) / (1 - a))
      (𝓝[<] 1) (𝓝 (-cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r)))) := by
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1mr : 1 - r ≠ 0 := (sub_pos.mpr hr.2).ne'
  have h1mγ : 1 - γ ≠ 0 := (sub_pos.mpr hγ.2).ne'
  let c : ℝ → ℝ := fun t ↦ t * (1 - γ) / (1 - t * γ)
  let g : ℝ → ℝ := fun t ↦
    (2 * (t - γ)) / ((1 - t * γ) * r) * Real.log (1 / (1 - r)) -
      (1 + t) / (t * r) * Real.log (1 / (1 - c t * r))
  have hc1 : c 1 = 1 := by dsimp only [c]; field_simp [h1mγ]
  have hg1 : g 1 = 0 := by
    dsimp only [g]; rw [hc1]; simp only [one_mul]; field_simp [h1mγ, hr0]; ring
  have hderiv : HasDerivAt g (cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r))) 1 := by
    have hc_den : HasDerivAt (fun t : ℝ ↦ 1 - t * γ) (-γ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).mul_const γ).const_sub (1 : ℝ)
    have hc_deriv : HasDerivAt c (1 / (1 - γ)) 1 := by
      have hc_num : HasDerivAt (fun t : ℝ ↦ t * (1 - γ)) (1 - γ) 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const (1 - γ)
      exact (hc_num.div hc_den (by simpa using h1mγ)).congr_deriv (by field_simp [h1mγ]; ring)
    have ht1 : HasDerivAt (fun t : ℝ ↦ (2 * (t - γ)) / ((1 - t * γ) * r) * Real.log (1 / (1 - r)))
        (2 * (1 + γ) / ((1 - γ) * r) * Real.log (1 / (1 - r))) 1 := by
      have ht1_num : HasDerivAt (fun t : ℝ ↦ 2 * (t - γ)) 2 1 := by
        simpa using ((hasDerivAt_id (1 : ℝ)).sub_const γ).const_mul 2
      have ht1_den : HasDerivAt (fun t : ℝ ↦ (1 - t * γ) * r) (-γ * r) 1 := hc_den.mul_const r
      exact ((ht1_num.div ht1_den (by simp [h1mγ, hr0])).mul_const
        (Real.log (1 / (1 - r)))).congr_deriv (by simp only [one_mul]; field_simp [h1mγ, hr0]; ring)
    have hcoeff : HasDerivAt (fun t : ℝ ↦ (1 + t) / (t * r)) (-1 / r) 1 := by
      have hnum : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 1 := (hasDerivAt_id (1 : ℝ)).const_add 1
      have hden : HasDerivAt (fun t : ℝ ↦ t * r) r 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).mul_const r
      exact (hnum.div hden (by simp [hr0])).congr_deriv (by field_simp [hr0]; ring)
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - c t * r) (-(r / (1 - γ))) 1 :=
      ((hc_deriv.mul_const r).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 / (1 - c t * r)))
        (r / ((1 - γ) * (1 - r))) 1 := by
      have h1mc1r : 1 - c 1 * r ≠ 0 := by rw [hc1, one_mul]; exact h1mr
      have hinv : HasDerivAt (fun t : ℝ ↦ -Real.log (1 - c t * r))
          (r / ((1 - γ) * (1 - r))) 1 :=
        ((hlin.log h1mc1r).neg).congr_deriv (by rw [hc1, one_mul]; field_simp [h1mγ, h1mr])
      exact hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
        dsimp only; rw [one_div, Real.log_inv])
    refine (ht1.sub (hcoeff.mul hlog)).congr_deriv ?_
    rw [hc1, one_mul, cesaroShiftedBohrFn_apply]; field_simp [hr0, h1mr, h1mγ]; ring
  have hneg : Tendsto (fun a : ℝ ↦ g a / (1 - a)) (𝓝[<] 1)
      (𝓝 (-cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r)))) := by
    have hsub : Set.Iio (1 : ℝ) ⊆ ({(1 : ℝ)} : Set ℝ)ᶜ := fun x hx ↦ ne_of_lt hx
    have hneg' := ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsWithin_mono 1 hsub)).neg
    rw [show -(cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r))) =
      -cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r)) by ring] at hneg'
    refine hneg'.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : a < 1)
    rw [slope_def_field, hg1, sub_zero]
    field_simp [(sub_pos.mpr ha).ne', sub_ne_zero.mpr ha.ne]; ring
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hγ.2] with a ha
  have ha0 : 0 < a := hγ.1.trans_lt ha.1
  have hden : 1 - a * γ ≠ 0 := (one_sub_mul_pos_of_mem_Ioo hγ ⟨ha0, ha.2⟩).ne'
  rw [cesaroMajorant_shiftedDiscMoebius hγ ha hr]; dsimp only [g, c]
  congr 1; field_simp [hr0, ha0.ne', hden]; ring

/-- Sharpness of `cesaroShiftedBohrRadius γ`: for every `γ ∈ [0, 1)` and every radius
`r ∈ (cesaroShiftedBohrRadius γ, 1)`, there exists `a ∈ (γ, 1)` such that
`Complex.shiftedDiscMoebius γ a` belongs to `ℬ(shiftedDisc γ)` and
`r⁻¹ * Real.log (1 / (1 - r)) < cesaroMajorant (shiftedDiscMoebius γ a) r`. -/
theorem exists_isBoundedAnalyticOn_shiftedDisc_inv_mul_log_lt_cesaroMajorant {γ r : ℝ}
    (hγ : γ ∈ Set.Ico (0 : ℝ) 1) (hr : r ∈ Set.Ioo (cesaroShiftedBohrRadius γ) 1) :
    ∃ a ∈ Set.Ioo γ 1,
      IsBoundedAnalyticOn (shiftedDisc γ) (shiftedDiscMoebius γ a) ∧
        r⁻¹ * Real.log (1 / (1 - r)) < cesaroMajorant (shiftedDiscMoebius γ a) r := by
  have hr0 : 0 < r := (cesaroShiftedBohrRadius_mem_Ioo hγ).1.trans hr.1
  have hlim_pos : 0 < -cesaroShiftedBohrFn γ r / ((1 - γ) * r * (1 - r)) :=
    div_pos (neg_pos.mpr (cesaroShiftedBohrFn_neg_of_mem_Ioo hγ hr))
      (mul_pos (mul_pos (sub_pos.mpr hγ.2) hr0) (sub_pos.mpr hr.2))
  have htend := tendsto_cesaroMajorant_shiftedDiscMoebius_sub_div hγ ⟨hr0, hr.2⟩
  have hcomb : ∀ᶠ a : ℝ in 𝓝[<] 1, a ∈ Set.Ioo γ 1 ∧
      0 < (cesaroMajorant (shiftedDiscMoebius γ a) r - r⁻¹ * Real.log (1 / (1 - r))) / (1 - a) := by
    filter_upwards [Ioo_mem_nhdsLT hγ.2, htend.eventually (Ioi_mem_nhds hlim_pos)] with a ha hp
    exact ⟨ha, hp⟩
  obtain ⟨a, ha_mem, hpos⟩ := hcomb.exists
  have hnum_pos : 0 < cesaroMajorant (shiftedDiscMoebius γ a) r - r⁻¹ * Real.log (1 / (1 - r)) :=
    (div_pos_iff_of_pos_right (sub_pos.mpr ha_mem.2)).mp hpos
  have habs : |a| < 1 := by rw [abs_of_pos (hγ.1.trans_lt ha_mem.1)]; exact ha_mem.2
  exact ⟨a, ha_mem, isBoundedAnalyticOn_shiftedDiscMoebius hγ habs, sub_pos.mp hnum_pos⟩

/-- Supremum characterization of `cesaroShiftedBohrRadius γ`: for every `γ ∈ [0, 1)`,
`cesaroShiftedBohrRadius γ` is the supremum of radii `r ∈ (0, 1)` for which
`cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))` holds across all `f ∈ ℬ(shiftedDisc γ)`. -/
theorem sSup_cesaroMajorant_shiftedDisc_eq {γ : ℝ} (hγ : γ ∈ Set.Ico (0 : ℝ) 1) :
    sSup {r ∈ Set.Ioo (0 : ℝ) 1 |
      ∀ f, IsBoundedAnalyticOn (shiftedDisc γ) f →
        cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))} = cesaroShiftedBohrRadius γ := by
  let R : ℝ := cesaroShiftedBohrRadius γ
  have hR : R ∈ Set.Ioo (0 : ℝ) 1 := cesaroShiftedBohrRadius_mem_Ioo hγ
  let S : Set ℝ := {r ∈ Set.Ioo (0 : ℝ) 1 |
    ∀ f, IsBoundedAnalyticOn (shiftedDisc γ) f → cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))}
  have hmem : R ∈ S :=
    ⟨hR, fun _ hf ↦
      IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc hγ hf ⟨hR.1, le_rfl⟩⟩
  have hle : ∀ r ∈ S, r ≤ R := fun r hr ↦ by
    by_contra! hgt
    obtain ⟨a, -, hf, hlt⟩ :=
      exists_isBoundedAnalyticOn_shiftedDisc_inv_mul_log_lt_cesaroMajorant hγ ⟨hgt, hr.1.2⟩
    linarith [hr.2 (shiftedDiscMoebius γ a) hf]
  exact le_antisymm (csSup_le ⟨R, hmem⟩ hle) (le_csSup ⟨R, hle⟩ hmem)

/-! ### Specialization to the open unit disc at $\gamma = 0$ -/

/-- Specializing the shifted-disc Cesàro--Bohr inequality at `γ = 0` via `shiftedDisc_zero` and
`cesaroShiftedBohrRadius_zero` directly recovers the unit-disc Cesàro--Bohr inequality on
`Metric.ball (0 : ℂ) 1`. -/
theorem cesaroMajorant_le_inv_mul_log_unitDisc_of_gamma_zero {f : ℂ → ℂ}
    (hf : IsBoundedAnalyticOn (Metric.ball 0 1) f) {r : ℝ}
    (hr : r ∈ Set.Ioc (0 : ℝ) cesaroBohrRadius) :
    cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  have hf0 : IsBoundedAnalyticOn (shiftedDisc 0) f := by rwa [shiftedDisc_zero]
  have hr0 : r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius 0) := by
    rwa [cesaroShiftedBohrRadius_zero]
  exact IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc
    ⟨le_rfl, zero_lt_one⟩ hf0 hr0

/-- Supremum formulation of the sharp Cesàro--Bohr radius on `Metric.ball (0 : ℂ) 1`, deduced by
specializing `sSup_cesaroMajorant_shiftedDisc_eq` at `γ = 0`. -/
theorem sSup_cesaroMajorant_unitDisc_eq :
    sSup {r ∈ Set.Ioo (0 : ℝ) 1 | ∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
      cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))} = cesaroBohrRadius := by
  simpa only [shiftedDisc_zero, cesaroShiftedBohrRadius_zero] using
    sSup_cesaroMajorant_shiftedDisc_eq (γ := 0) ⟨le_rfl, zero_lt_one⟩

/-- Kayumov--Khammatova--Ponnusamy Cesàro--Bohr theorem on `Metric.ball (0 : ℂ) 1`: for every
`f ∈ ℬ(Metric.ball 0 1)` and `z ∈ Metric.ball (0 : ℂ) 1 \ {0}` with `‖z‖ = r ≤ cesaroBohrRadius`,
`cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))`, where `cesaroBohrRadius ∈ (0.5335, 0.5336)`
solves `2 * R = 3 * (1 - R) * Real.log (1 / (1 - R))` and is the supremum of admissible radii. -/
theorem cesaroMajorant_unitDisc_le_inv_mul_log_and_sSup :
    2 * cesaroBohrRadius =
        3 * (1 - cesaroBohrRadius) * Real.log (1 / (1 - cesaroBohrRadius)) ∧
      cesaroBohrRadius ∈ Set.Ioo (0.5335 : ℝ) 0.5336 ∧
      (∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
        ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → ∀ r : ℝ, ‖z‖ = r → r ≤ cesaroBohrRadius →
          cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))) ∧
      sSup {r ∈ Set.Ioo (0 : ℝ) 1 |
        ∀ f, IsBoundedAnalyticOn (Metric.ball 0 1) f →
          cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r))} = cesaroBohrRadius := by
  refine ⟨cesaroBohrRadius_spec, ⟨cesaroBohrRadius_gt_5335, cesaroBohrRadius_lt_5336⟩, ?_,
    sSup_cesaroMajorant_unitDisc_eq⟩
  intro f hf z hz hz0 r hrz hr
  have hf0 : IsBoundedAnalyticOn (shiftedDisc 0) f := by rwa [shiftedDisc_zero]
  have hr0 : r ≤ cesaroShiftedBohrRadius 0 := by rwa [cesaroShiftedBohrRadius_zero]
  exact IsBoundedAnalyticOn.cesaroMajorant_le_of_shiftedDisc_of_norm_eq
    ⟨le_rfl, zero_lt_one⟩ hf0 hz hz0 hrz hr0

/-! ### Non-degenerate intended-domain witness -/

/-- Unconditional non-constant witness inhabiting all hypotheses of the shifted-disc Cesàro--Bohr
inequality with `γ = 1 / 2`, `r = 1 / 2`, and the Möbius map `shiftedDiscMoebius (1 / 2) (3 / 4)`.
-/
theorem exists_nonconst_witness_cesaroShifted :
    ∃ (γ r : ℝ) (f : ℂ → ℂ) (a : ℕ → ℂ),
      γ ∈ Set.Ico (0 : ℝ) 1 ∧ γ ≠ 0 ∧ IsBoundedAnalyticOn (shiftedDisc γ) f ∧
      f 0 ≠ f (1 / 2 : ℂ) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) ∧
      r ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius γ) ∧
      cesaroMajorant f r ≤ r⁻¹ * Real.log (1 / (1 - r)) := by
  have hγ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf : IsBoundedAnalyticOn (shiftedDisc (1 / 2)) (shiftedDiscMoebius (1 / 2) (3 / 4)) :=
    isBoundedAnalyticOn_shiftedDiscMoebius hγ (by norm_num)
  have hne : shiftedDiscMoebius (1 / 2) (3 / 4) 0 ≠
      shiftedDiscMoebius (1 / 2) (3 / 4) (1 / 2 : ℂ) := by
    rw [shiftedDiscMoebius_eq, shiftedDiscMoebius_eq]; norm_num
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ taylorCoeffZero (shiftedDiscMoebius (1 / 2) (3 / 4)) n * z ^ n)
        (shiftedDiscMoebius (1 / 2) (3 / 4) z) :=
    fun _ hz ↦ hasSum_taylorCoeffZero_mul_pow
      (hf.mono (ball_subset_shiftedDisc hγ)).differentiableOn hz
  have hr_lt : (1 / 2 : ℝ) < cesaroShiftedBohrRadius (1 / 2) :=
    calc (1 / 2 : ℝ) < cesaroBohrRadius := one_half_lt_cesaroBohrRadius
      _ = cesaroShiftedBohrRadius 0 := cesaroShiftedBohrRadius_zero.symm
      _ < cesaroShiftedBohrRadius (1 / 2) :=
        cesaroShiftedBohrRadius_strictMonoOn ⟨le_rfl, zero_lt_one⟩ hγ (by norm_num)
  have hr : (1 / 2 : ℝ) ∈ Set.Ioc (0 : ℝ) (cesaroShiftedBohrRadius (1 / 2)) :=
    ⟨by norm_num, hr_lt.le⟩
  exact ⟨1 / 2, 1 / 2, shiftedDiscMoebius (1 / 2) (3 / 4),
    taylorCoeffZero (shiftedDiscMoebius (1 / 2) (3 / 4)), hγ, by norm_num, hf, hne, hsum, hr,
    IsBoundedAnalyticOn.cesaroMajorant_le_inv_mul_log_of_shiftedDisc hγ hf hr⟩

end Papers.arxiv_2106_10735
