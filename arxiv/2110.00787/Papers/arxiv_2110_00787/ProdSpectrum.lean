module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Lei Shang, Min Wu, "On upper and
   lower fast Knintchine spectra of continued fractions", arXiv:2110.00787,
   https://arxiv.org/abs/2110.00787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00787.Defs

import PaperLib.Algebra.ContinuedFractions.Evaluation
import PaperLib.Algebra.ContinuedFractions.FastKhintchine
import PaperLib.Algebra.ContinuedFractions.RankinCover
import PaperLib.Algebra.ContinuedFractions.TwoScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Partial Quotient Product Spectra, Two-Scale Dimension, and Asymptotic Helpers

Formalizes the auxiliary product-growth Hausdorff dimension results and reusable asymptotic and
continued-fraction construction lemmas for Lulu Fang, Lei Shang, and Min Wu's paper on upper and
lower fast Khintchine spectra of continued fractions:

* **Łuczak dimension formulas**: `dimH_luczakForallSet`, `dimH_luczakLimsupSet`.
* **Product-growth Łuczak spectra**: `upperLimsupProdSet_pow_subset_luczakLimsupSet`,
  `dimH_lowerLimsupProdSet_pow`, `dimH_upperLimsupProdSet_pow`.
* **Infinite geometric-mean product set**: `dimH_partialQuotProdInfSet`.
* **Two-scale continued-fraction set**: `dimH_twoScaleSet`.
* **Asymptotic and continued-fraction construction helpers**:
  `tendsto_atTop_of_div_nat_tendsto_atTop`, `log_cfPartialQuotProd_eq_sum_log`,
  `cf_log_sum_div_tendsto_one`, `lowerGrowthRate_const_mul`, `upperGrowthRate_const_mul`,
  `one_le_lowerGrowthRate`, `lowerGrowthRate_le_upperGrowthRate`,
  `limsup_ereal_eq_one_of_tendsto_one_mul`, `liminf_ereal_eq_one_of_tendsto_one_mul`.
-/

public section

open Filter Function GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

section AsymptoticAndCFHelpers

/-- If `ψ n / n → ∞`, then `ψ n → ∞`. -/
theorem tendsto_atTop_of_div_nat_tendsto_atTop {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    Tendsto ψ atTop atTop := by
  have hmul : Tendsto (fun n : ℕ ↦ (ψ n / n) * n) atTop atTop :=
    hdiv.atTop_mul_atTop₀ tendsto_natCast_atTop_atTop
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

private lemma tendsto_pow_div_nat_atTop {c : ℝ} (hc : 1 < c) :
    Tendsto (fun n : ℕ ↦ c ^ n / (n : ℝ)) atTop atTop := by
  have h := (tendsto_exp_mul_div_rpow_atTop 1 (Real.log c) (Real.log_pos hc)).comp
    tendsto_natCast_atTop_atTop
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < c := by linarith
  simp only [Function.comp_def, Real.rpow_one]
  rw [mul_comm, Real.exp_nat_mul, Real.exp_log hpos]

/-- Logarithm of a partial quotient product equals the sum of logarithms of the digits when all
digits up to `n` are at least `1`. -/
theorem log_cfPartialQuotProd_eq_sum_log {x : ℝ} {n : ℕ}
    (ha : ∀ k : ℕ, 1 ≤ k → k ≤ n → 1 ≤ cfDigit x k) :
    Real.log (cfPartialQuotProd x n : ℝ) = ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) := by
  rw [cfPartialQuotProd_def, Nat.cast_prod, Real.log_prod]
  intro k hk
  have hk' := Finset.mem_Icc.mp hk
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (ha k hk'.1 hk'.2))

/-- Given a non-decreasing sequence `φ : ℕ → ℝ` with `φ 0 = 0`, `0 < φ n` (`n ≥ 1`), and
`φ n / n → ∞`, the continued fraction with digits `⌊exp (φ n - φ (n - 1))⌋₊` lies in `(0, 1)`,
recovers those digits, and satisfies `(∑ k ∈ Icc 1 n, log (cfDigit x k)) / φ n → 1`. -/
theorem cf_log_sum_div_tendsto_one {φ : ℕ → ℝ} (hφ0 : φ 0 = 0)
    (hφpos : ∀ n : ℕ, 1 ≤ n → 0 < φ n)
    (hφmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n)
    (hφdiv : Tendsto (fun n : ℕ ↦ φ n / n) atTop atTop) :
    let a : ℕ → ℕ := fun n ↦ if n = 0 then 1 else ⌊Real.exp (φ n - φ (n - 1))⌋₊;
    let x := GenContFract.infEvalInt 0 a;
    x ∈ Ioo (0 : ℝ) 1 ∧ (∀ n : ℕ, 1 ≤ n → cfDigit x n = a n) ∧
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / φ n)
        atTop (𝓝 1) := by
  intro a x
  have hdiff_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ φ n - φ (n - 1) := by
    intro n hn
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Nat.sub_self, hφ0, sub_zero]
      exact (hφpos 1 le_rfl).le
    · exact sub_nonneg.mpr (hφmono (n - 1) n (by omega) (by omega))
  have ha1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ a n := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    dsimp only [a]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn0]
    exact Nat.le_floor (by simpa using Real.one_le_exp (hdiff_nonneg n hn))
  have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨GenContFract.infEvalInt_zero_pos ha1, GenContFract.infEvalInt_zero_lt_one ha1⟩
  have hdigits : ∀ n : ℕ, 1 ≤ n → cfDigit x n = a n :=
    fun n hn ↦ GenContFract.cfDigit_infEvalInt_zero ha1 hn
  have hsum_tele : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (φ k - φ (k - 1))) = φ n := by
    intro n
    induction n with
    | zero => simp [hφ0]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      simp only [Nat.add_sub_cancel]
      ring
  have hlog_bounds : ∀ k : ℕ, 1 ≤ k →
      (φ k - φ (k - 1)) - Real.log 2 ≤ Real.log (cfDigit x k) ∧
        Real.log (cfDigit x k) ≤ φ k - φ (k - 1) := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [hdigits k hk]
    dsimp only [a]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    set y : ℝ := Real.exp (φ k - φ (k - 1))
    have hy1 : 1 ≤ y := Real.one_le_exp (hdiff_nonneg k hk)
    have hfl1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by simpa using hy1)
    have hfl1_r : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := Nat.one_le_cast.mpr hfl1
    have hfl_pos : (0 : ℝ) < (⌊y⌋₊ : ℝ) := by linarith
    have hupper : Real.log (⌊y⌋₊ : ℝ) ≤ φ k - φ (k - 1) := by
      have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (by linarith)
      exact (Real.log_le_log hfl_pos hle).trans_eq (Real.log_exp _)
    have hlower : (φ k - φ (k - 1)) - Real.log 2 ≤ Real.log (⌊y⌋₊ : ℝ) := by
      have hlt : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have hle2 : y ≤ 2 * (⌊y⌋₊ : ℝ) := by linarith
      have hy2 : y / 2 ≤ (⌊y⌋₊ : ℝ) := by linarith
      have hlog := Real.log_le_log (by linarith : 0 < y / 2) hy2
      rwa [Real.log_div (by linarith) (by norm_num), Real.log_exp] at hlog
    exact ⟨hlower, hupper⟩
  have hlow : ∀ᶠ n : ℕ in atTop,
      1 - Real.log 2 / (φ n / n) ≤
        (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / φ n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hφn : 0 < φ n := hφpos n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_ge : φ n - n * Real.log 2 ≤ ∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k) := by
      have hsub_eq : ∑ k ∈ Finset.Icc 1 n, ((φ k - φ (k - 1)) - Real.log 2) =
          φ n - n * Real.log 2 := by
        rw [Finset.sum_sub_distrib, hsum_tele, Finset.sum_const, Nat.card_Icc,
          show n + 1 - 1 = n by omega, nsmul_eq_mul]
      rw [← hsub_eq]
      exact Finset.sum_le_sum fun k hk ↦ (hlog_bounds k (Finset.mem_Icc.mp hk).1).1
    have hdiv_eq : 1 - Real.log 2 / (φ n / n) = (φ n - n * Real.log 2) / φ n := by
      field_simp [hφn.ne', hn_pos.ne']
    rw [hdiv_eq]
    exact div_le_div_of_nonneg_right hsum_ge hφn.le
  have hhigh : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / φ n ≤ 1 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hφn : 0 < φ n := hφpos n hn
    have hsum_le : (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) ≤ φ n := by
      calc (∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k))
          ≤ ∑ k ∈ Finset.Icc 1 n, (φ k - φ (k - 1)) :=
            Finset.sum_le_sum fun k hk ↦ (hlog_bounds k (Finset.mem_Icc.mp hk).1).2
        _ = φ n := hsum_tele n
    exact (div_le_one hφn).mpr hsum_le
  have htend_low : Tendsto (fun n : ℕ ↦ 1 - Real.log 2 / (φ n / n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop hφdiv)
  exact ⟨hx01, hdigits, tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds
    hlow hhigh⟩

private lemma limsup_ereal_add_le_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    limsup (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop ≤
      limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe r =>
    obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hb
    have hr_s : 0 < r - s := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs2)
    have hfg : ∀ᶠ n : ℕ in atTop, ((f n + g n : ℝ) : EReal) ≤ (r : EReal) := by
      have hg_ev : ∀ᶠ n : ℕ in atTop, ((g n : ℝ) : EReal) < (s : EReal) :=
        eventually_lt_of_limsup_lt hs1
      have hf_ev : ∀ᶠ n : ℕ in atTop, f n < r - s := hf.eventually (gt_mem_nhds hr_s)
      filter_upwards [hg_ev, hf_ev] with n hgn hfn
      have hgn' : g n < s := EReal.coe_lt_coe_iff.mp hgn
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact limsup_le_of_le (by isBoundedDefault) hfg

private lemma limsup_ereal_add_eq_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    limsup (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop =
      limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
  refine le_antisymm (limsup_ereal_add_le_of_tendsto_zero hf) ?_
  have hneg : Tendsto (fun n ↦ -f n) atTop (𝓝 0) := by simpa using hf.neg
  have h := limsup_ereal_add_le_of_tendsto_zero hneg (g := fun n ↦ f n + g n)
  simpa only [neg_add_cancel_left] using h

private lemma liminf_ereal_le_add_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    liminf (fun n ↦ ((g n : ℝ) : EReal)) atTop ≤
      liminf (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop := by
  refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
  induction b with
  | bot => exact bot_le
  | top => exact absurd hb not_top_lt
  | coe r =>
    obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hb
    have hs_r : 0 < s - r := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hs1)
    have hfg : ∀ᶠ n : ℕ in atTop, (r : EReal) ≤ ((f n + g n : ℝ) : EReal) := by
      have hg_ev : ∀ᶠ n : ℕ in atTop, (s : EReal) < ((g n : ℝ) : EReal) :=
        eventually_lt_of_lt_liminf hs2
      have hf_ev : ∀ᶠ n : ℕ in atTop, -(s - r) < f n :=
        hf.eventually (lt_mem_nhds (by linarith))
      filter_upwards [hg_ev, hf_ev] with n hgn hfn
      have hgn' : s < g n := EReal.coe_lt_coe_iff.mp hgn
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    exact le_liminf_of_le (by isBoundedDefault) hfg

private lemma liminf_ereal_add_eq_of_tendsto_zero {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) :
    liminf (fun n ↦ ((f n + g n : ℝ) : EReal)) atTop =
      liminf (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
  refine le_antisymm ?_ (liminf_ereal_le_add_of_tendsto_zero hf)
  have hneg : Tendsto (fun n ↦ -f n) atTop (𝓝 0) := by simpa using hf.neg
  have h := liminf_ereal_le_add_of_tendsto_zero hneg (g := fun n ↦ f n + g n)
  simpa only [neg_add_cancel_left] using h

/-- Multiplying a positive sequence by a positive constant does not change its lower growth
rate `b`. -/
theorem lowerGrowthRate_const_mul {c : ℝ} (hc : 0 < c) {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) :
    lowerGrowthRate (fun n ↦ c * ψ n) = lowerGrowthRate ψ := by
  rw [lowerGrowthRate_def, lowerGrowthRate_def]
  congr 1
  have hcongr : (fun n : ℕ ↦ ((Real.log (c * ψ n) / n : ℝ) : EReal)) =ᶠ[atTop]
      fun n : ℕ ↦ ((Real.log c / n + Real.log (ψ n) / n : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.log_mul hc.ne' (hpos n hn).ne', add_div]
  rw [liminf_congr hcongr]
  have hf : Tendsto (fun n : ℕ ↦ Real.log c / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop
  exact liminf_ereal_add_eq_of_tendsto_zero hf

/-- Multiplying a positive sequence by a positive constant does not change its upper growth
rate `B`. -/
theorem upperGrowthRate_const_mul {c : ℝ} (hc : 0 < c) {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) :
    upperGrowthRate (fun n ↦ c * ψ n) = upperGrowthRate ψ := by
  rw [upperGrowthRate_def, upperGrowthRate_def]
  congr 1
  have hcongr : (fun n : ℕ ↦ ((Real.log (c * ψ n) / n : ℝ) : EReal)) =ᶠ[atTop]
      fun n : ℕ ↦ ((Real.log c / n + Real.log (ψ n) / n : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.log_mul hc.ne' (hpos n hn).ne', add_div]
  rw [limsup_congr hcongr]
  have hf : Tendsto (fun n : ℕ ↦ Real.log c / (n : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log c)).div_atTop tendsto_natCast_atTop_atTop
  exact limsup_ereal_add_eq_of_tendsto_zero hf

/-- When `ψ n / n → ∞`, the lower growth rate satisfies `1 ≤ b`. -/
theorem one_le_lowerGrowthRate {ψ : ℕ → ℝ}
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    1 ≤ lowerGrowthRate ψ := by
  rw [lowerGrowthRate_def, EReal.one_le_exp_iff]
  have hψ : Tendsto ψ atTop atTop := tendsto_atTop_of_div_nat_tendsto_atTop hdiv
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hψ.eventually_ge_atTop 1, eventually_ge_atTop 1] with n h1 _
  exact EReal.coe_nonneg.mpr (div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n))

/-- For any sequence `ψ : ℕ → ℝ`, the lower growth rate is at most the upper growth rate. -/
theorem lowerGrowthRate_le_upperGrowthRate (ψ : ℕ → ℝ) :
    lowerGrowthRate ψ ≤ upperGrowthRate ψ := by
  rw [lowerGrowthRate_def, upperGrowthRate_def, EReal.exp_le_exp_iff]
  exact liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)

/-- If `f n → 1` and `limsup (g n : EReal) = 1`, then `limsup ((f n * g n : ℝ) : EReal) = 1`. -/
theorem limsup_ereal_eq_one_of_tendsto_one_mul {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hg : limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop = 1) :
    limsup (fun n ↦ ((f n * g n : ℝ) : EReal)) atTop = 1 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe r =>
      have hr1 : 1 < r := EReal.coe_lt_coe_iff.mp (by simpa using hb)
      let δ : ℝ := Real.sqrt r - 1
      have hδ : 0 < δ := by
        have h1 : 1 < Real.sqrt r := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr1)
        linarith
      have hsq : (1 + δ) ^ 2 = r := by
        dsimp only [δ]
        ring_nf
        exact Real.sq_sqrt (by positivity)
      have hf_ev : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ f n < 1 + δ :=
        (hf.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
          (hf.eventually (gt_mem_nhds (by linarith : 1 < 1 + δ)))
      have hg_ev : ∀ᶠ n : ℕ in atTop, ((g n : ℝ) : EReal) < ((1 + δ : ℝ) : EReal) :=
        eventually_lt_of_limsup_lt (by
          rw [hg]
          exact EReal.coe_lt_coe_iff.mpr (by linarith) :
          limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop < ((1 + δ : ℝ) : EReal))
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hf_ev, hg_ev] with n ⟨hf0, hf1⟩ hgn
      have hgn' : g n < 1 + δ := EReal.coe_lt_coe_iff.mp hgn
      refine EReal.coe_le_coe_iff.mpr ?_
      rcases le_or_gt (g n) 0 with hg0 | hg0
      · have hle0 : f n * g n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hf0.le hg0
        linarith
      · calc f n * g n ≤ (1 + δ) * (1 + δ) :=
            mul_le_mul hf1.le hgn'.le hg0.le (by linarith)
          _ = r := by rw [← sq, hsq]
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact bot_le
    | top => exact absurd hb not_top_lt
    | coe r =>
      have hr1 : r < 1 := EReal.coe_lt_coe_iff.mp (by simpa using hb)
      let s : ℝ := max (1 / 2) ((r + 1) / 2)
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
      have hrs : r < s * s := by
        rcases le_or_gt r 0 with hr0 | hr0
        · have hs_half : (1 / 2 : ℝ) ≤ s := le_max_left _ _
          nlinarith
        · have hs_mid : (r + 1) / 2 ≤ s := le_max_right _ _
          have hmid_pos : 0 < (r + 1) / 2 := by linarith
          have hsq : ((r + 1) / 2) * ((r + 1) / 2) ≤ s * s :=
            mul_le_mul hs_mid hs_mid hmid_pos.le hs0.le
          nlinarith
      have hlt_lim : ((s : ℝ) : EReal) < limsup (fun n ↦ ((g n : ℝ) : EReal)) atTop := by
        rw [hg]
        exact EReal.coe_lt_coe_iff.mpr hs1
      have hfreq_g : ∃ᶠ n in atTop, ((s : ℝ) : EReal) < ((g n : ℝ) : EReal) :=
        frequently_lt_of_lt_limsup (h := hlt_lim)
      have hf_ev : ∀ᶠ n : ℕ in atTop, s < f n := hf.eventually (lt_mem_nhds hs1)
      have hfreq_fg : ∃ᶠ n in atTop, (r : EReal) < ((f n * g n : ℝ) : EReal) := by
        refine (hfreq_g.and_eventually hf_ev).mono fun n ⟨hgn, hfn⟩ ↦ ?_
        have hgn' : s < g n := EReal.coe_lt_coe_iff.mp hgn
        refine EReal.coe_lt_coe_iff.mpr ?_
        exact hrs.trans (mul_lt_mul'' hfn hgn' hs0.le hs0.le)
      by_contra! hlt
      exact hfreq_fg ((eventually_lt_of_limsup_lt hlt).mono fun _ h ↦ h.not_gt)

/-- If `f n → 1` and `liminf (g n : EReal) = 1`, then `liminf ((f n * g n : ℝ) : EReal) = 1`. -/
theorem liminf_ereal_eq_one_of_tendsto_one_mul {f g : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 1))
    (hg : liminf (fun n ↦ ((g n : ℝ) : EReal)) atTop = 1) :
    liminf (fun n ↦ ((f n * g n : ℝ) : EReal)) atTop = 1 := by
  have hg_pos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < g n := by
    have h := eventually_lt_of_lt_liminf (by rw [hg]; norm_num : (0 : EReal) < liminf _ atTop)
    exact h.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact absurd hb not_lt_bot
    | top => exact le_top
    | coe r =>
      have hr1 : 1 < r := EReal.coe_lt_coe_iff.mp (by simpa using hb)
      let s : ℝ := Real.sqrt r
      have hs1 : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr1)
      have hsq : s ^ 2 = r := Real.sq_sqrt (by positivity)
      have hlim_lt : liminf (fun n ↦ ((g n : ℝ) : EReal)) atTop < (s : EReal) := by
        rw [hg]
        exact EReal.coe_lt_coe_iff.mpr hs1
      have hfreq_g : ∃ᶠ n in atTop, ((g n : ℝ) : EReal) < (s : EReal) :=
        frequently_lt_of_liminf_lt (h := hlim_lt)
      have hf_ev : ∀ᶠ n : ℕ in atTop, 0 < f n ∧ f n < s :=
        (hf.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))).and
          (hf.eventually (gt_mem_nhds hs1))
      have hfreq_fg : ∃ᶠ n in atTop, ((f n * g n : ℝ) : EReal) < (r : EReal) := by
        refine (hfreq_g.and_eventually (hg_pos.and hf_ev)).mono fun n ⟨hgn, hg0, hf0, hf1⟩ ↦ ?_
        have hgn' : g n < s := EReal.coe_lt_coe_iff.mp hgn
        refine EReal.coe_lt_coe_iff.mpr ?_
        calc f n * g n < s * s := mul_lt_mul'' hf1 hgn' hf0.le hg0.le
          _ = r := by rw [← sq, hsq]
      by_contra! hlt
      exact hfreq_fg ((eventually_lt_of_lt_liminf hlt).mono fun _ h ↦ h.not_gt)
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b with
    | bot => exact bot_le
    | top => exact absurd hb not_top_lt
    | coe r =>
      have hr1 : r < 1 := EReal.coe_lt_coe_iff.mp (by simpa using hb)
      let s : ℝ := max (1 / 2) ((r + 1) / 2)
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have hs1 : s < 1 := max_lt (by norm_num) (by linarith)
      have hrs : r < s * s := by
        rcases le_or_gt r 0 with hr0 | hr0
        · have hs_half : (1 / 2 : ℝ) ≤ s := le_max_left _ _
          nlinarith
        · have hs_mid : (r + 1) / 2 ≤ s := le_max_right _ _
          have hmid_pos : 0 < (r + 1) / 2 := by linarith
          have hsq : ((r + 1) / 2) * ((r + 1) / 2) ≤ s * s :=
            mul_le_mul hs_mid hs_mid hmid_pos.le hs0.le
          nlinarith
      have hf_ev : ∀ᶠ n : ℕ in atTop, s < f n := hf.eventually (lt_mem_nhds hs1)
      have hg_ev : ∀ᶠ n : ℕ in atTop, (s : EReal) < ((g n : ℝ) : EReal) :=
        eventually_lt_of_lt_liminf (by rw [hg]; exact EReal.coe_lt_coe_iff.mpr hs1)
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hf_ev, hg_ev] with n hfn hgn
      have hgn' : s < g n := EReal.coe_lt_coe_iff.mp hgn
      refine EReal.coe_le_coe_iff.mpr ?_
      exact (hrs.trans (mul_lt_mul'' hfn hgn' hs0.le hs0.le)).le

end AsymptoticAndCFHelpers

section ProductSpectrum

/-- Łuczak Hausdorff dimension for the `∀`-growth continued-fraction set. -/
theorem dimH_luczakForallSet {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (GenContFract.luczakForallSet a c) = ENNReal.ofReal (1 / (c + 1)) :=
  GenContFract.dimH_luczakForallSet ha hc

/-- Łuczak Hausdorff dimension for the `limsup` continued-fraction set. -/
theorem dimH_luczakLimsupSet {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (GenContFract.luczakLimsupSet a c) = ENNReal.ofReal (1 / (c + 1)) :=
  GenContFract.dimH_luczakLimsupSet ha hc

private lemma cfPartialQuotProd_eq_mul_Icc (x : ℝ) {N n : ℕ} (hNn : N ≤ n) :
    cfPartialQuotProd x n = cfPartialQuotProd x N * ∏ k ∈ Finset.Icc (N + 1) n, cfDigit x k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, cfPartialQuotProd_succ, ih (by omega), Finset.prod_Icc_succ_top (by omega),
      mul_assoc]

/-- Inclusion of the upper super-exponential product set into a Łuczak `limsup` set with
reduced exponent `c - ε`. -/
theorem upperLimsupProdSet_pow_subset_luczakLimsupSet {a c ε : ℝ} (ha : 1 < a) (hc : 1 < c)
    (hε0 : 0 < ε) (hεc : ε < c - 1) :
    upperLimsupProdSet (fun n ↦ c ^ n) a ⊆ GenContFract.luczakLimsupSet a (c - ε) := by
  intro x hx
  rw [mem_upperLimsupProdSet_iff] at hx
  obtain ⟨hx01, hfreq⟩ := hx
  rw [GenContFract.mem_luczakLimsupSet_iff]
  refine ⟨hx01, ?_⟩
  by_contra hnot
  rw [Filter.not_frequently] at hnot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnot
  let r : ℝ := c - ε
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hrc : r < c := by dsimp only [r]; linarith
  have ha_pos : 0 < a := by linarith
  have hloga : 0 < Real.log a := Real.log_pos ha
  have hev_lt : ∀ᶠ n : ℕ in atTop, (cfPartialQuotProd x n : ℝ) < a ^ c ^ n := by
    by_cases hPN0 : cfPartialQuotProd x N = 0
    · filter_upwards [eventually_ge_atTop N] with n hn
      rw [cfPartialQuotProd_eq_mul_Icc x hn, hPN0, zero_mul, Nat.cast_zero]
      exact Real.rpow_pos_of_pos ha_pos (c ^ n)
    · have hPN_pos : (0 : ℝ) < cfPartialQuotProd x N :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hPN0)
      let C : ℝ := Real.log (cfPartialQuotProd x N : ℝ) / Real.log a
      have hexp_tend : Tendsto (fun n : ℕ ↦ c ^ n - r / (r - 1) * r ^ n) atTop atTop := by
        have hrc_lt : r / c < 1 := (div_lt_one (by linarith : 0 < c)).mpr hrc
        have hpow_zero : Tendsto (fun n : ℕ ↦ (r / c) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrc_lt
        have hfac_tend : Tendsto (fun n : ℕ ↦ 1 - (r / (r - 1)) * (r / c) ^ n) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := r / (r - 1))).mul hpow_zero)
        have hhalf : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ 1 - (r / (r - 1)) * (r / c) ^ n :=
          (hfac_tend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono
            fun _ h ↦ h.le
        have hmul_tend : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * c ^ n) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt hc).const_mul_atTop (by norm_num)
        refine tendsto_atTop_mono' atTop ?_ hmul_tend
        filter_upwards [hhalf] with n hn
        have hc_ne : c ^ n ≠ 0 := (pow_pos (by linarith) n).ne'
        have hcalc : c ^ n - r / (r - 1) * r ^ n = c ^ n * (1 - (r / (r - 1)) * (r / c) ^ n) := by
          rw [div_pow]
          field_simp [hc_ne]
        rw [hcalc, mul_comm (1 / 2 : ℝ)]
        exact mul_le_mul_of_nonneg_left hn (pow_nonneg (by linarith : (0 : ℝ) ≤ c) n)
      filter_upwards [eventually_ge_atTop (N + 1), hexp_tend.eventually_gt_atTop C]
        with n hn1 hC
      have hNn : N ≤ n := by omega
      have hprod_split : (cfPartialQuotProd x n : ℝ) =
          (cfPartialQuotProd x N : ℝ) * ∏ k ∈ Finset.Icc (N + 1) n, (cfDigit x k : ℝ) := by
        have h := congrArg (Nat.cast : ℕ → ℝ) (cfPartialQuotProd_eq_mul_Icc x hNn)
        simpa [Nat.cast_mul, Nat.cast_prod] using h
      have htail_le : (∏ k ∈ Finset.Icc (N + 1) n, (cfDigit x k : ℝ)) ≤
          a ^ (r / (r - 1) * r ^ n) := by
        have hterm : ∀ k ∈ Finset.Icc (N + 1) n, (cfDigit x k : ℝ) ≤ a ^ r ^ k := by
          intro k hk
          have hk' := Finset.mem_Icc.mp hk
          exact (not_le.mp (hN k (by omega))).le
        have hprod1 : (∏ k ∈ Finset.Icc (N + 1) n, (cfDigit x k : ℝ)) ≤
            ∏ k ∈ Finset.Icc (N + 1) n, a ^ r ^ k :=
          Finset.prod_le_prod₀ (fun k _ ↦ Nat.cast_nonneg _) hterm
        have hprod2 : (∏ k ∈ Finset.Icc (N + 1) n, a ^ r ^ k) =
            a ^ (∑ k ∈ Finset.Icc (N + 1) n, r ^ k) := by
          rw [Real.rpow_sum_of_pos ha_pos]
        have hsum_le : (∑ k ∈ Finset.Icc (N + 1) n, r ^ k) ≤ r / (r - 1) * r ^ n := by
          have htele : (r - 1) * (∑ k ∈ Finset.Icc (N + 1) n, r ^ k) =
              r ^ (n + 1) - r ^ (N + 1) := by
            clear hprod_split hterm hprod1 hprod2 hC hNn
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn1
            clear hn1
            induction m with
            | zero =>
              simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
              ring
            | succ m ih =>
              rw [← add_assoc, Finset.sum_Icc_succ_top (by omega), mul_add, ih]
              ring
          have hsub : r ^ (n + 1) - r ^ (N + 1) ≤ r ^ (n + 1) :=
            sub_le_self _ (pow_nonneg hr_pos.le _)
          have hsum_div : ∑ k ∈ Finset.Icc (N + 1) n, r ^ k ≤ r ^ (n + 1) / (r - 1) :=
            (le_div_iff₀ (sub_pos.mpr hr1)).mpr (by rw [mul_comm, htele]; exact hsub)
          exact hsum_div.trans_eq (by rw [pow_succ', div_mul_eq_mul_div])
        exact hprod1.trans (hprod2 ▸ Real.rpow_le_rpow_of_exponent_le ha.le hsum_le)
      have hPN_eq : (cfPartialQuotProd x N : ℝ) = a ^ C := by
        rw [Real.rpow_def_of_pos ha_pos]
        have hC_eq : Real.log a * C = Real.log (cfPartialQuotProd x N : ℝ) := by
          dsimp only [C]
          field_simp [hloga.ne']
        rw [hC_eq, Real.exp_log hPN_pos]
      calc (cfPartialQuotProd x n : ℝ)
          ≤ (cfPartialQuotProd x N : ℝ) * a ^ (r / (r - 1) * r ^ n) := by
            rw [hprod_split]
            exact mul_le_mul_of_nonneg_left htail_le hPN_pos.le
        _ = a ^ (C + r / (r - 1) * r ^ n) := by
            rw [hPN_eq, ← Real.rpow_add ha_pos]
        _ < a ^ c ^ n := Real.rpow_lt_rpow_of_exponent_lt ha (by linarith)
  exact hfreq (hev_lt.mono fun _ h ↦ h.not_ge)

private lemma luczakForallSet_subset_lowerLimsupProdSet {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    GenContFract.luczakForallSet a c ⊆ lowerLimsupProdSet (fun n ↦ c ^ n) a := by
  intro x hx
  rw [GenContFract.mem_luczakForallSet_iff] at hx
  obtain ⟨hx01, hfor⟩ := hx
  rw [mem_lowerLimsupProdSet_iff]
  refine ⟨hx01, eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have ha1 : ∀ k, 1 ≤ k → 1 ≤ cfDigit x k := fun k hk ↦ by
    have hk_le : (1 : ℝ) ≤ a ^ c ^ k := Real.one_le_rpow ha.le (pow_nonneg (by linarith) k)
    exact_mod_cast (hk_le.trans (hfor k hk) : (1 : ℝ) ≤ (cfDigit x k : ℝ))
  have hsingle : (cfDigit x n : ℝ) ≤ (cfPartialQuotProd x n : ℝ) := by
    rw [cfPartialQuotProd_def, Nat.cast_prod]
    exact_mod_cast Finset.single_le_prod (f := fun k ↦ cfDigit x k)
      (fun k hk ↦ ha1 k (Finset.mem_Icc.mp hk).1) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  exact (hfor n hn).trans hsingle

private lemma lowerLimsupProdSet_subset_upperLimsupProdSet (ψ : ℕ → ℝ) (A : ℝ) :
    lowerLimsupProdSet ψ A ⊆ upperLimsupProdSet ψ A := by
  intro x hx
  rw [mem_lowerLimsupProdSet_iff] at hx
  rw [mem_upperLimsupProdSet_iff]
  exact ⟨hx.1, hx.2.frequently⟩

private lemma dimH_upperLimsupProdSet_pow_le {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (upperLimsupProdSet (fun n ↦ c ^ n) a) ≤ ENNReal.ofReal (1 / (c + 1)) := by
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      dimH (upperLimsupProdSet (fun n ↦ c ^ n) a) ≤ ENNReal.ofReal (1 / (c - ε + 1)) := by
    have hIoo : Set.Ioo (0 : ℝ) (c - 1) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (sub_pos.mpr hc)
    filter_upwards [hIoo] with ε ⟨hε0, hεc⟩
    have hsub := upperLimsupProdSet_pow_subset_luczakLimsupSet ha hc hε0 hεc
    exact (dimH_mono hsub).trans (dimH_luczakLimsupSet ha (by linarith)).le
  have htend : Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (1 / (c - ε + 1)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (1 / (c + 1)))) := by
    have hlin : Tendsto (fun ε : ℝ ↦ c - ε + 1) (𝓝[>] 0) (𝓝 (c - 0 + 1)) :=
      ((tendsto_const_nhds (x := c)).sub (tendsto_id.mono_left nhdsWithin_le_nhds)).add
        tendsto_const_nhds
    have hinv : Tendsto (fun ε : ℝ ↦ 1 / (c - ε + 1)) (𝓝[>] 0) (𝓝 (1 / (c + 1))) := by
      simpa only [one_div, sub_zero] using hlin.inv₀ (by linarith)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hinv
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact ge_of_tendsto htend hbound

/-- Hausdorff dimension of the eventual super-exponential product set. -/
theorem dimH_lowerLimsupProdSet_pow {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (lowerLimsupProdSet (fun n ↦ c ^ n) a) = ENNReal.ofReal (1 / (c + 1)) := by
  refine le_antisymm ?_ ?_
  · exact (dimH_mono (lowerLimsupProdSet_subset_upperLimsupProdSet (fun n ↦ c ^ n) a)).trans
      (dimH_upperLimsupProdSet_pow_le ha hc)
  · exact (dimH_luczakForallSet ha hc).symm.trans_le
      (dimH_mono (luczakForallSet_subset_lowerLimsupProdSet ha hc))

/-- Hausdorff dimension of the `limsup` super-exponential product set. -/
theorem dimH_upperLimsupProdSet_pow {a c : ℝ} (ha : 1 < a) (hc : 1 < c) :
    dimH (upperLimsupProdSet (fun n ↦ c ^ n) a) = ENNReal.ofReal (1 / (c + 1)) := by
  refine le_antisymm (dimH_upperLimsupProdSet_pow_le ha hc) ?_
  exact (dimH_lowerLimsupProdSet_pow ha hc).symm.trans_le
    (dimH_mono (lowerLimsupProdSet_subset_upperLimsupProdSet (fun n ↦ c ^ n) a))

/-- Hausdorff dimension of the set of points in `(0, 1)` whose geometric-mean partial quotient
product has `limsup` equal to `∞`. -/
theorem dimH_partialQuotProdInfSet : dimH partialQuotProdInfSet = 1 / 2 := by
  have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  refine le_antisymm ?_ ?_
  · refine GenContFract.dimH_le_half_of_forall_subset_frequently_pow_le fun K hK x hx ↦ ?_
    rw [mem_partialQuotProdInfSet_iff] at hx
    obtain ⟨hx01, hlim⟩ := hx
    refine ⟨hx01, ?_⟩
    have hK_pos : (0 : ℝ) < K := by positivity
    have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
    have hlt_lim : ((Real.log (K : ℝ) : ℝ) : EReal) <
        limsup (fun n : ℕ ↦ ((Real.log (cfPartialQuotProd x n : ℝ) / n : ℝ) : EReal)) atTop := by
      rw [hlim]
      exact EReal.coe_lt_top _
    have hfreq : ∃ᶠ n in atTop,
        ((Real.log (K : ℝ) : ℝ) : EReal) <
          ((Real.log (cfPartialQuotProd x n : ℝ) / n : ℝ) : EReal) :=
      frequently_lt_of_lt_limsup (h := hlt_lim)
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_
    have hn' : Real.log (K : ℝ) < Real.log (cfPartialQuotProd x n : ℝ) / n :=
      EReal.coe_lt_coe_iff.mp hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hmul : (n : ℝ) * Real.log (K : ℝ) < Real.log (cfPartialQuotProd x n : ℝ) := by
      rw [mul_comm]
      exact (lt_div_iff₀ hn_pos).mp hn'
    have hlog_pos : 0 < Real.log (cfPartialQuotProd x n : ℝ) :=
      lt_trans (mul_pos hn_pos hlogK) hmul
    have hprod_pos : 0 < (cfPartialQuotProd x n : ℝ) := by
      by_contra! hle
      have h0 : cfPartialQuotProd x n = 0 := by
        exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
      simp [h0] at hlog_pos
    have hpow_lt : (K : ℝ) ^ n < (cfPartialQuotProd x n : ℝ) := by
      rw [← Real.exp_log (pow_pos hK_pos n), ← Real.exp_log hprod_pos]
      exact Real.exp_lt_exp.mpr (by rwa [Real.log_pow])
    have hprod_eq : (∏ k ∈ Finset.Icc 1 n, (cfDigit x k : ℝ)) = (cfPartialQuotProd x n : ℝ) := by
      rw [cfPartialQuotProd_def, Nat.cast_prod]
    rw [hprod_eq]
    exact hpow_lt.le
  · have hlower : ∀ c : ℝ, 1 < c →
        ENNReal.ofReal (1 / (c + 1)) ≤ dimH partialQuotProdInfSet := by
      intro c hc
      have hsub : lowerLimsupProdSet (fun n ↦ c ^ n) 2 ⊆ partialQuotProdInfSet := by
        intro x hx
        rw [mem_lowerLimsupProdSet_iff] at hx
        obtain ⟨hx01, hev⟩ := hx
        rw [mem_partialQuotProdInfSet_iff]
        refine ⟨hx01, ?_⟩
        have hlow : ∀ᶠ n : ℕ in atTop,
            Real.log 2 * (c ^ n / (n : ℝ)) ≤ Real.log (cfPartialQuotProd x n : ℝ) / n := by
          filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
          have h2pos : (0 : ℝ) < (2 : ℝ) ^ c ^ n := Real.rpow_pos_of_pos (by norm_num) _
          have hlog : c ^ n * Real.log 2 ≤ Real.log (cfPartialQuotProd x n : ℝ) := by
            have h := Real.log_le_log h2pos hn
            rwa [Real.log_rpow (by norm_num)] at h
          have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
          rw [mul_div_assoc', mul_comm (Real.log 2) (c ^ n)]
          exact div_le_div_of_nonneg_right hlog hn_pos.le
        have htend : Tendsto (fun n : ℕ ↦ Real.log (cfPartialQuotProd x n : ℝ) / n)
            atTop atTop :=
          tendsto_atTop_mono' atTop hlow
            ((tendsto_pow_div_nat_atTop hc).const_mul_atTop (Real.log_pos one_lt_two))
        exact (EReal.tendsto_coe_atTop.comp htend).limsup_eq
      exact (dimH_lowerLimsupProdSet_pow (by norm_num) hc).symm.trans_le (dimH_mono hsub)
    have hbound : ∀ᶠ c : ℝ in 𝓝[>] 1, ENNReal.ofReal (1 / (c + 1)) ≤ dimH partialQuotProdInfSet :=
      eventually_mem_nhdsWithin.mono fun c hc ↦ hlower c hc
    have htend : Tendsto (fun c : ℝ ↦ ENNReal.ofReal (1 / (c + 1))) (𝓝[>] 1)
        (𝓝 (ENNReal.ofReal (1 / (1 + 1)))) := by
      have hlin : Tendsto (fun c : ℝ ↦ c + 1) (𝓝[>] 1) (𝓝 (1 + 1)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
      have hinv : Tendsto (fun c : ℝ ↦ 1 / (c + 1)) (𝓝[>] 1) (𝓝 (1 / (1 + 1))) := by
        simpa only [one_div] using hlin.inv₀ (by norm_num)
      exact (ENNReal.continuous_ofReal.tendsto _).comp hinv
    have hne : (𝓝[>] (1 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hle := le_of_tendsto htend hbound
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, ← h12] at hle
    exact hle

/-- Hausdorff dimension formula for the two-scale continued-fraction set. -/
theorem dimH_twoScaleSet {s : ℕ → ℝ} (hs1 : ∀ n : ℕ, 1 ≤ n → 1 ≤ s n)
    (hsinf : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n, Real.log (s k)) / n) atTop atTop) :
    dimH (twoScaleSet s) =
      (2 + limsup (fun n : ℕ ↦ ENNReal.ofReal
        (Real.log (s (n + 1)) / ∑ k ∈ Finset.Icc 1 n, Real.log (s k))) atTop)⁻¹ := by
  rw [twoScaleSet_def]
  exact GenContFract.dimH_twoScaleCFSet hs1 hsinf

end ProductSpectrum

end Papers.arxiv_2110_00787
