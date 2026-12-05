module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Gut, Ulrich Stadtmüller, "The
   Elephant random walk with gradually increasing memory", arXiv:2110.13497v1,
   https://arxiv.org/abs/2110.13497v1. Original paper copyright (c) 2021 Allan Gut and
   Ulrich Stadtmüller, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2110_13497.ClassicalMoments

import PaperLib.Probability.CentralLimitTheorem.MartingaleArray
import PaperLib.Probability.CentralLimitTheorem.MartingaleLindeberg
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Classical Full-Memory ERW Central Limit Theorems (Bercu 2018)

This module proves the subcritical (`0 < p < 3 / 4`) and critical (`p = 3 / 4`) central limit
theorems for the classical full-memory undelayed elephant random walk (`IsERWWithMemory p fullMem`)
via Bercu's (2018) Gamma-weighted martingale difference representation and the univariate
martingale difference array central limit theorem under `L¹` quadratic-variation convergence.

Main contents:
* Deterministic Slutsky scaling helpers `tendstoInDistribution_mul_const_of_tendsto` and
  `tendstoInDistribution_mul_const_gaussianReal_of_tendsto`.
* Cumulative squared Gamma-weight variance proxy `gammaWeightSqSum` and its subcritical and
  critical asymptotics.
* `tendstoInDistribution_erw_subcrit`, `tendstoInDistribution_erw_subcrit_id`: for `0 < p < 3 / 4`,
  `S_m / √m →_d N(0, 1 / (3 - 4p))`.
* `tendstoInDistribution_erw_crit`, `tendstoInDistribution_erw_crit_id`: for `p = 3 / 4`,
  `S_m / √(m * log m) →_d N(0, 1)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2110_13497

/-! ## Section 1: Deterministic Scaling and Congruence Helpers for Convergence in Distribution -/

section DistHelpers

/-- Congruence along a filter for convergence in distribution. -/
private lemma tendstoInDistribution_congr_eventually
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X Y : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (heq : ∀ᶠ i in l, Y i =ᵐ[P i] X i) :
    TendstoInDistribution Y l Z P P' where
  forall_aemeasurable := hY
  aemeasurable_limit := hXZ.aemeasurable_limit
  tendsto := hXZ.tendsto.congr' <| heq.mono fun _ hi ↦
    Subtype.ext (Measure.map_congr hi.symm)

/-- Deterministic scaling Slutsky lemma: if `X i → Z` in distribution along a countably generated
filter `l` and deterministic scalars `c i → c₀`, then `c i * X i → c₀ * Z` in distribution. -/
theorem tendstoInDistribution_mul_const_of_tendsto
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated] {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ}
    {c : ι → ℝ} {c₀ : ℝ}
    (hXZ : TendstoInDistribution X l Z P P') (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInDistribution (fun i ω ↦ c i * X i ω) l (fun ω' ↦ c₀ * Z ω') P P' := by
  have hWc : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω : Ω i | ε ≤ dist (c i) c₀}) l (𝓝 0) := fun ε hε ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc.eventually (Metric.ball_mem_nhds c₀ hε)] with i hi
    have hempty : {ω : Ω i | ε ≤ dist (c i) c₀} = ∅ := by
      ext ω; simp [not_le_of_gt (Metric.mem_ball.mp hi)]
    rw [hempty, measureReal_empty]
  exact hXZ.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun i _ ↦ c i) (c := c₀) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
    (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const) hWc

/-- Gaussian deterministic scaling Slutsky lemma: if `X i → Z` in distribution with
`HasLaw Z (gaussianReal 0 v) P'`, `c i → c₀`, and `HasLaw Y (gaussianReal 0 (⟨c₀^2, _⟩ * v)) P''`,
then `c i * X i → Y` in distribution. -/
theorem tendstoInDistribution_mul_const_gaussianReal_of_tendsto
    {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {Y : Ω'' → ℝ}
    {c : ι → ℝ} {c₀ : ℝ} {v : ℝ≥0}
    (hXZ : TendstoInDistribution X l Z P P') (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hc : Tendsto c l (𝓝 c₀))
    (hY : HasLaw Y (gaussianReal 0 (⟨c₀ ^ 2, sq_nonneg c₀⟩ * v)) P'') :
    TendstoInDistribution (fun i ω ↦ c i * X i ω) l Y P P'' := by
  have hmul := tendstoInDistribution_mul_const_of_tendsto hXZ hc
  have hZc : HasLaw (fun ω' ↦ c₀ * Z ω')
      (gaussianReal 0 (⟨c₀ ^ 2, sq_nonneg c₀⟩ * v)) P' := by
    have hlaw := gaussianReal_const_mul hZ c₀
    have hv : NNReal.mk (c₀ ^ 2) (sq_nonneg c₀) * v = ⟨c₀ ^ 2, sq_nonneg c₀⟩ * v := rfl
    simpa only [mul_zero, hv] using hlaw
  refine ⟨hmul.forall_aemeasurable, hY.aemeasurable, ?_⟩
  have hlim_eq : (⟨P'.map (fun ω' ↦ c₀ * Z ω'), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨P''.map Y, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hZc.map_eq.trans hY.map_eq.symm)
  exact hlim_eq ▸ hmul.tendsto

end DistHelpers

/-! ## Section 2: Cumulative Squared Gamma Weights and Asymptotics -/

section GammaWeightSqSum

/-- Cumulative squared Gamma-weight variance proxy
`v_n = ∑ j ∈ Finset.Ico 1 n, gammaWeight a (j + 1) ^ 2` in Bercu's (2018) martingale
representation of the full-memory elephant random walk. -/
noncomputable def gammaWeightSqSum (a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 n, gammaWeight a (j + 1) ^ 2

/-- Definitional unfolding of `gammaWeightSqSum`. -/
theorem gammaWeightSqSum_def (a : ℝ) (n : ℕ) :
    gammaWeightSqSum a n = ∑ j ∈ Finset.Ico 1 n, gammaWeight a (j + 1) ^ 2 := by rfl

private lemma gammaWeightSqSum_nonneg (a : ℝ) (n : ℕ) : 0 ≤ gammaWeightSqSum a n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma gammaWeightSqSum_pos {a : ℝ} (ha : -1 < a) {n : ℕ} (hn : 2 ≤ n) :
    0 < gammaWeightSqSum a n :=
  Finset.sum_pos (fun j hj ↦ sq_pos_of_pos (gammaWeight_pos ha (by
    have := (Finset.mem_Ico.mp hj).1; omega)))
    ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

/-- For `0 ≤ a` and `1 ≤ k`, `gammaWeight a k ≤ 1`. -/
private lemma gammaWeight_le_one_of_nonneg {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    gammaWeight a k ≤ 1 := by
  have ha' : -1 < a := by linarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction d with
  | zero => rw [Nat.zero_add, gammaWeight_one ha']
  | succ d ih =>
    have h1 : 1 ≤ d + 1 := Nat.succ_pos d
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
    have hfac : ((d + 1 : ℕ) : ℝ) / (((d + 1 : ℕ) : ℝ) + a) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl, gammaWeight_succ ha' h1]
    exact (mul_le_mul hfac ih (gammaWeight_pos ha' h1).le zero_le_one).trans_eq (one_mul 1)

/-- For `-1 < a < 0` and `1 ≤ k ≤ n`, `gammaWeight a k ≤ gammaWeight a n`. -/
private lemma gammaWeight_le_of_le_of_neg {a : ℝ} (ha : -1 < a) (ha0 : a < 0) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : gammaWeight a k ≤ gammaWeight a n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  clear hkn
  induction d with
  | zero => simp
  | succ d ih =>
    have hge : 1 ≤ k + d := le_trans hk (Nat.le_add_right k d)
    have hkd_pos : (0 : ℝ) < ((k + d : ℕ) : ℝ) := by positivity
    have hkda_pos : (0 : ℝ) < ((k + d : ℕ) : ℝ) + a := by
      have : (1 : ℝ) ≤ ((k + d : ℕ) : ℝ) := Nat.one_le_cast.mpr hge
      linarith
    have hfac : 1 ≤ ((k + d : ℕ) : ℝ) / (((k + d : ℕ) : ℝ) + a) :=
      (one_le_div hkda_pos).mpr (by linarith)
    rw [← add_assoc, gammaWeight_succ ha hge]
    calc gammaWeight a k ≤ gammaWeight a (k + d) := ih
      _ = 1 * gammaWeight a (k + d) := (one_mul _).symm
      _ ≤ ((k + d : ℕ) : ℝ) / (((k + d : ℕ) : ℝ) + a) * gammaWeight a (k + d) :=
          mul_le_mul_of_nonneg_right hfac (gammaWeight_pos ha hge).le

/-- Unified bound on `gammaWeight a k` for `-1 < a` and `1 ≤ k ≤ n`. -/
private lemma gammaWeight_le_max_one_self {a : ℝ} (ha : -1 < a) {k n : ℕ}
    (hk : 1 ≤ k) (hkn : k ≤ n) : gammaWeight a k ≤ max 1 (gammaWeight a n) := by
  by_cases ha0 : 0 ≤ a
  · exact (gammaWeight_le_one_of_nonneg ha0 hk).trans (le_max_left _ _)
  · exact (gammaWeight_le_of_le_of_neg ha (not_le.mp ha0) hk hkn).trans (le_max_right _ _)

/-- Asymptotic for shifted squared Gamma weights:
`gammaWeight a (j + 1) ^ 2 / j ^ (-2 * a) → Γ(1 + a) ^ 2` for `-1 < a`. -/
private lemma tendsto_gammaWeight_succ_sq_div_rpow {a : ℝ} (ha : -1 < a) :
    Tendsto (fun j : ℕ ↦ gammaWeight a (j + 1) ^ 2 / (j : ℝ) ^ (-(2 * a)))
      atTop (𝓝 (Real.Gamma (1 + a) ^ 2)) := by
  have hrat : Tendsto (fun j : ℕ ↦ (j : ℝ) / ((j : ℝ) + a)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun j : ℕ ↦ a / (j : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun j : ℕ ↦ (1 + a / (j : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).inv₀ (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    field_simp [hj_pos.ne']
  have hprod := (hrat.mul (tendsto_gammaWeight_mul_rpow ha)).pow 2
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (j : ℝ) ^ (-(2 * a)) = (((j : ℝ) ^ a) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hj_pos.le, ← Real.rpow_mul_natCast hj_pos.le]
    congr 2; push_cast; ring
  rw [gammaWeight_succ ha hj, hpow, div_inv_eq_mul]
  ring

/-- Subcritical asymptotic of `gammaWeightSqSum a m`: for `-1 < a` and `2 * a < 1`,
`gammaWeightSqSum a m / m ^ (1 - 2 * a) → Γ(1 + a) ^ 2 / (1 - 2 * a)`. -/
private lemma tendsto_gammaWeightSqSum_div_rpow_subcrit {a : ℝ} (ha : -1 < a)
    (ha2 : 2 * a < 1) :
    Tendsto (fun m : ℕ ↦ gammaWeightSqSum a m / (m : ℝ) ^ (1 - 2 * a))
      atTop (𝓝 (Real.Gamma (1 + a) ^ 2 / (1 - 2 * a))) := by
  let s : ℝ := -(2 * a)
  have hs : -1 < s := by dsimp only [s]; linarith
  have hs1 : 0 < s + 1 := by linarith
  let v : ℕ → ℝ := fun j ↦ (j : ℝ) ^ s
  have hv_pos : ∀ k, 1 ≤ k → 0 < v k := fun k hk ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) s
  have hv_div : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, v k) atTop atTop := by
    have hpow_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (s + 1) / (s + 1)) atTop atTop :=
      ((tendsto_rpow_atTop hs1).comp tendsto_natCast_atTop_atTop).atTop_div_const hs1
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_sum_Ico_rpow_div hs)
      hpow_top).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_mul_cancel₀ _ (div_ne_zero (Real.rpow_pos_of_pos hm_pos _).ne' hs1.ne')
  have h1 := ((tendsto_weighted_sum_div hv_pos hv_div
    (tendsto_gammaWeight_succ_sq_div_rpow ha)).mul (tendsto_sum_Ico_rpow_div hs)).div_const (s + 1)
  rw [mul_one, show s + 1 = 1 - 2 * a by dsimp only [s]; ring] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_v_pos : 0 < ∑ k ∈ Finset.Ico 1 m, v k :=
    Finset.sum_pos (fun k hk ↦ hv_pos k (Finset.mem_Ico.mp hk).1)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [gammaWeightSqSum_def]
  dsimp only [v] at hsum_v_pos ⊢
  field_simp [hsum_v_pos.ne', (show 1 - 2 * a ≠ 0 by linarith),
    (Real.rpow_pos_of_pos hm_pos _).ne']

/-- Critical asymptotic of `gammaWeightSqSum (1 / 2) m`:
`gammaWeightSqSum (1 / 2) m / log m → Γ(3 / 2) ^ 2`. -/
private lemma tendsto_gammaWeightSqSum_div_log_crit :
    Tendsto (fun m : ℕ ↦ gammaWeightSqSum (1 / 2) m / Real.log (m : ℝ))
      atTop (𝓝 (Real.Gamma (1 + 1 / 2) ^ 2)) := by
  let v : ℕ → ℝ := fun j ↦ ((j : ℝ))⁻¹
  have hv_pos : ∀ k, 1 ≤ k → 0 < v k := fun k hk ↦
    inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hv_div : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.Ico 1 m, v k) atTop atTop := by
    refine (Filter.Tendsto.pos_mul_atTop zero_lt_one tendsto_sum_Ico_inv_div_log
      hlog_top).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'
  have huv : Tendsto (fun j : ℕ ↦ gammaWeight (1 / 2) (j + 1) ^ 2 / v j)
      atTop (𝓝 (Real.Gamma (1 + 1 / 2) ^ 2)) := by
    refine (tendsto_gammaWeight_succ_sq_div_rpow (a := 1 / 2) (by norm_num)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only [v]
    rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h1 := (tendsto_weighted_sum_div hv_pos hv_div huv).mul tendsto_sum_Ico_inv_div_log
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hsum_v_pos : 0 < ∑ k ∈ Finset.Ico 1 m, v k :=
    Finset.sum_pos (fun k hk ↦ hv_pos k (Finset.mem_Ico.mp hk).1)
      ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  rw [gammaWeightSqSum_def, div_mul_div_cancel₀ hsum_v_pos.ne']

/-- Divergence of `Real.sqrt (f n)` whenever `f n → ∞`. -/
private lemma tendsto_sqrt_atTop_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n ↦ Real.sqrt (f n)) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp hf) ((max b 0) ^ 2)
    exact ⟨N, fun n hn ↦ (le_max_left b 0).trans
      ((Real.le_sqrt (le_max_right b 0) ((sq_nonneg _).trans (hN n hn))).mpr (hN n hn))⟩

/-- Divergence `gammaWeightSqSum a m → ∞` in the subcritical regime `-1 < a`, `2 * a < 1`. -/
private lemma tendsto_gammaWeightSqSum_atTop_subcrit {a : ℝ} (ha : -1 < a) (ha2 : 2 * a < 1) :
    Tendsto (gammaWeightSqSum a) atTop atTop := by
  have hlim_pos : 0 < Real.Gamma (1 + a) ^ 2 / (1 - 2 * a) :=
    div_pos (sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))) (by linarith)
  have hpow_top : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (1 - 2 * a)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 2 * a)).comp tendsto_natCast_atTop_atTop
  refine (Filter.Tendsto.pos_mul_atTop hlim_pos
    (tendsto_gammaWeightSqSum_div_rpow_subcrit ha ha2) hpow_top).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hm_pos _).ne'

/-- Divergence `gammaWeightSqSum (1 / 2) m → ∞` in the critical regime `a = 1 / 2`. -/
private lemma tendsto_gammaWeightSqSum_atTop_crit :
    Tendsto (gammaWeightSqSum (1 / 2)) atTop atTop := by
  have hlim_pos : 0 < Real.Gamma (1 + 1 / 2) ^ 2 :=
    sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num))
  have hlog_top : Tendsto (fun m : ℕ ↦ Real.log (m : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine (Filter.Tendsto.pos_mul_atTop hlim_pos
    tendsto_gammaWeightSqSum_div_log_crit hlog_top).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  exact div_mul_cancel₀ _ (Real.log_pos (by exact_mod_cast (by omega : 1 < m))).ne'

/-- Subcritical scaling ratio:
`√(gammaWeightSqSum a m) / (gammaWeight a m * √m) → √(1 / (1 - 2 * a))`. -/
private lemma tendsto_sqrt_gammaWeightSqSum_div_subcrit {a : ℝ} (ha : -1 < a)
    (ha2 : 2 * a < 1) :
    Tendsto (fun m : ℕ ↦ Real.sqrt (gammaWeightSqSum a m) /
        (gammaWeight a m * Real.sqrt (m : ℝ)))
      atTop (𝓝 (Real.sqrt (1 / (1 - 2 * a)))) := by
  have hG_pos : 0 < Real.Gamma (1 + a) ^ 2 := sq_pos_of_pos (Real.Gamma_pos_of_pos (by linarith))
  have hsq : Tendsto (fun m : ℕ ↦ gammaWeightSqSum a m / (gammaWeight a m ^ 2 * (m : ℝ)))
      atTop (𝓝 (1 / (1 - 2 * a))) := by
    have hdiv := (tendsto_gammaWeightSqSum_div_rpow_subcrit ha ha2).div
      ((tendsto_gammaWeight_mul_rpow ha).pow 2) hG_pos.ne'
    rw [div_div, mul_comm (1 - 2 * a), ← div_div, div_self hG_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow : (m : ℝ) ^ (1 - 2 * a) * ((m : ℝ) ^ a) ^ 2 = (m : ℝ) := by
      rw [← Real.rpow_mul_natCast hm_pos.le, ← Real.rpow_add hm_pos]
      have : 1 - 2 * a + a * ((2 : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [this, Real.rpow_one]
    have hga : gammaWeight a m ≠ 0 := (gammaWeight_pos ha hm).ne'
    have hma : (m : ℝ) ^ a ≠ 0 := (Real.rpow_pos_of_pos hm_pos a).ne'
    have hm12 : (m : ℝ) ^ (1 - 2 * a) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    calc gammaWeightSqSum a m / (m : ℝ) ^ (1 - 2 * a) / (gammaWeight a m * (m : ℝ) ^ a) ^ 2
        = gammaWeightSqSum a m / (gammaWeight a m ^ 2 * ((m : ℝ) ^ (1 - 2 * a) *
            ((m : ℝ) ^ a) ^ 2)) := by field_simp [hga, hma, hm12]
      _ = gammaWeightSqSum a m / (gammaWeight a m ^ 2 * (m : ℝ)) := by rw [hpow]
  refine (Real.continuous_sqrt.tendsto _ |>.comp hsq).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hgw_pos : 0 < gammaWeight a m := gammaWeight_pos ha hm
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (gammaWeightSqSum_nonneg a m), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hgw_pos.le]

/-- Critical scaling ratio:
`√(gammaWeightSqSum (1 / 2) m) / (gammaWeight (1 / 2) m * √(m * log m)) → 1`. -/
private lemma tendsto_sqrt_gammaWeightSqSum_div_crit :
    Tendsto (fun m : ℕ ↦ Real.sqrt (gammaWeightSqSum (1 / 2) m) /
        (gammaWeight (1 / 2) m * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))))
      atTop (𝓝 1) := by
  have hG_pos : 0 < Real.Gamma (1 + 1 / 2) ^ 2 :=
    sq_pos_of_pos (Real.Gamma_pos_of_pos (by norm_num))
  have hsq : Tendsto (fun m : ℕ ↦ gammaWeightSqSum (1 / 2) m /
      (gammaWeight (1 / 2) m ^ 2 * ((m : ℝ) * Real.log (m : ℝ)))) atTop (𝓝 1) := by
    have hdiv := tendsto_gammaWeightSqSum_div_log_crit.div
      ((tendsto_gammaWeight_mul_rpow (a := 1 / 2) (by norm_num)).pow 2) hG_pos.ne'
    rw [div_self hG_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hpow : ((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (m : ℝ) := by
      rw [← Real.rpow_mul_natCast hm_pos.le]; norm_num
    have hga : gammaWeight (1 / 2) m ≠ 0 := (gammaWeight_pos (by norm_num) (by omega)).ne'
    have hm_half : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
    calc gammaWeightSqSum (1 / 2) m / Real.log (m : ℝ) /
          (gammaWeight (1 / 2) m * (m : ℝ) ^ (1 / 2 : ℝ)) ^ 2
        = gammaWeightSqSum (1 / 2) m /
            (gammaWeight (1 / 2) m ^ 2 * (((m : ℝ) ^ (1 / 2 : ℝ)) ^ 2 * Real.log (m : ℝ))) := by
          field_simp [hga, hm_half, hlog_pos.ne']
      _ = gammaWeightSqSum (1 / 2) m /
            (gammaWeight (1 / 2) m ^ 2 * ((m : ℝ) * Real.log (m : ℝ))) := by rw [hpow]
  have h1 := (Real.continuous_sqrt.tendsto 1).comp hsq
  rw [Real.sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hgw_pos : 0 < gammaWeight (1 / 2) m := gammaWeight_pos (by norm_num) (by omega)
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (gammaWeightSqSum_nonneg (1 / 2) m), Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hgw_pos.le]

/-- Jump-bound envelope vanishes in the subcritical regime `-1 < a`, `2 * a < 1`. -/
private lemma tendsto_jump_bound_subcrit {a : ℝ} (ha : -1 < a) (ha2 : 2 * a < 1) :
    Tendsto (fun n : ℕ ↦ 2 * max 1 (gammaWeight a n) / Real.sqrt (gammaWeightSqSum a n))
      atTop (𝓝 0) := by
  by_cases ha0 : 0 ≤ a
  · have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (gammaWeightSqSum a n))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_sqrt_atTop_of_tendsto_atTop (tendsto_gammaWeightSqSum_atTop_subcrit ha ha2))
    refine hzero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [max_eq_left (gammaWeight_le_one_of_nonneg ha0 hn), mul_one]
  · push Not at ha0
    have hrat_pos : 0 < Real.sqrt (1 / (1 - 2 * a)) :=
      Real.sqrt_pos.mpr (div_pos one_pos (by linarith))
    have hinv := (tendsto_sqrt_gammaWeightSqSum_div_subcrit ha ha2).inv₀ hrat_pos.ne'
    have hsqrt_inv : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      (tendsto_sqrt_atTop_of_tendsto_atTop tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have hprod : Tendsto (fun n : ℕ ↦
        2 * ((Real.sqrt (gammaWeightSqSum a n) / (gammaWeight a n * Real.sqrt (n : ℝ)))⁻¹ *
          (Real.sqrt (n : ℝ))⁻¹)) atTop (𝓝 0) := by
      simpa using (hinv.mul hsqrt_inv).const_mul (2 : ℝ)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hge1 : 1 ≤ gammaWeight a n := by
      simpa [gammaWeight_one ha] using gammaWeight_le_of_le_of_neg ha ha0 le_rfl (by omega : 1 ≤ n)
    have hsqrt_n : Real.sqrt (n : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
    have hsqrt_v : Real.sqrt (gammaWeightSqSum a n) ≠ 0 :=
      (Real.sqrt_pos.mpr (gammaWeightSqSum_pos ha hn)).ne'
    rw [max_eq_right hge1]
    field_simp [hsqrt_n, hsqrt_v]

/-- Jump-bound envelope vanishes in the critical regime `a = 1 / 2`. -/
private lemma tendsto_jump_bound_crit :
    Tendsto (fun n : ℕ ↦ 2 * max 1 (gammaWeight (1 / 2) n) /
        Real.sqrt (gammaWeightSqSum (1 / 2) n)) atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) / Real.sqrt (gammaWeightSqSum (1 / 2) n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop_of_tendsto_atTop tendsto_gammaWeightSqSum_atTop_crit)
  refine hzero.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [max_eq_left (gammaWeight_le_one_of_nonneg (by norm_num) hn), mul_one]

end GammaWeightSqSum

/-! ## Section 3: Unified Bercu Martingale Difference Array CLT -/

section BercuMartingaleCLT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℝ}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- Algebraic telescoping identity for Bercu's martingale increments: for `-1 < a` and `1 ≤ j`,
`gammaWeight a (j + 1) * S_{j + 1} - gammaWeight a j * S_j =
 gammaWeight a (j + 1) * (X_j - a * S_j / j)`. -/
private lemma gammaWeight_mul_partialSum_sub {a : ℝ} (ha : -1 < a) {j : ℕ} (hj : 1 ≤ j) (ω : Ω) :
    gammaWeight a (j + 1) * partialSum X (j + 1) ω - gammaWeight a j * partialSum X j ω =
      gammaWeight a (j + 1) * (X j ω - a * partialSum X j ω / (j : ℝ)) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hja_pos : (0 : ℝ) < (j : ℝ) + a := by
    have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    linarith
  rw [partialSum_succ, gammaWeight_succ ha hj]
  field_simp [hj_pos.ne', hja_pos.ne']
  ring

/-- Telescoping sum of Bercu's martingale increments from `1` to `n` (`1 ≤ n`). -/
private lemma sum_Ico_bercu_increments {a : ℝ} (ha : -1 < a) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    ∑ j ∈ Finset.Ico 1 n,
        gammaWeight a (j + 1) * (X j ω - a * partialSum X j ω / (j : ℝ)) =
      gammaWeight a n * partialSum X n ω - X 0 ω := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction d with
  | zero => simp [gammaWeight_one ha]
  | succ d ih =>
    have h1 : 1 ≤ d + 1 := Nat.succ_pos d
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl, Finset.sum_Ico_succ_top h1, ih,
      ← gammaWeight_mul_partialSum_sub ha h1]
    ring

/-- Conditional variance of a centered ERW step `X j - a * S j / j` given `ℱ j`:
`P[(X j - a * S j / j)^2 | ℱ j] =ᵐ[P] 1 - (a * S j / j)^2`. -/
private lemma condExp_erw_increment_sq [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) {j : ℕ} (hj : 1 ≤ j) :
    let a : ℝ := 2 * p - 1
    P[fun ω ↦ (X j ω - a * partialSum X j ω / (j : ℝ)) ^ 2 | ℱ j] =ᵐ[P]
      fun ω ↦ 1 - (a * partialSum X j ω / (j : ℝ)) ^ 2 := by
  intro a
  let Y : Ω → ℝ := fun ω ↦ a * partialSum X j ω / (j : ℝ)
  have hY_sm : StronglyMeasurable[ℱ j] Y := by
    simpa only [Y, div_eq_mul_inv] using
      ((h.stronglyMeasurable_partialSum j).const_mul a).mul_const ((j : ℝ))⁻¹
  have hY_lp : MemLp Y 2 P := by
    simpa only [Y, div_eq_mul_inv] using
      ((h.memLp_partialSum j 2).const_mul a).mul_const ((j : ℝ))⁻¹
  have hX_lp : MemLp (X j) 2 P := h.memLp_step j 2
  have hce_X : P[X j | ℱ j] =ᵐ[P] Y := by
    filter_upwards [h.condExp_step j hj] with ω hω
    dsimp only [Y, a]
    rw [hω, fullMem_def, Finset.card_range, ← partialSum_def]
    ring
  have hce_Xsq : P[fun ω ↦ X j ω ^ 2 | ℱ j] =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    (condExp_congr_ae (h.ae_sq_eq_one j)).trans (EventuallyEq.of_eq (condExp_const (ℱ.le j) 1))
  have hce_YX : P[fun ω ↦ Y ω * X j ω | ℱ j] =ᵐ[P] fun ω ↦ Y ω ^ 2 := by
    have hpull := condExp_mul_of_stronglyMeasurable_left hY_sm
      (hY_lp.integrable_mul hX_lp) (h.integrable_step j)
    filter_upwards [hpull, hce_X] with ω h1 h2
    simp only [Pi.mul_apply] at h1
    change P[Y * X j | ℱ j] ω = Y ω ^ 2
    rw [h1, h2, sq]
  have hce_Ysq : P[fun ω ↦ Y ω ^ 2 | ℱ j] = fun ω ↦ Y ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le j) (hY_sm.pow 2) hY_lp.integrable_sq
  have hexp : (fun ω ↦ (X j ω - Y ω) ^ 2) =
      ((fun ω ↦ X j ω ^ 2) - (2 : ℝ) • fun ω ↦ Y ω * X j ω) + fun ω ↦ Y ω ^ 2 := by
    ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hX2 : Integrable (fun ω ↦ X j ω ^ 2) P := h.integrable_step_sq j
  have h2YX : Integrable ((2 : ℝ) • fun ω ↦ Y ω * X j ω) P :=
    (hY_lp.integrable_mul hX_lp).smul (2 : ℝ)
  change P[fun ω ↦ (X j ω - Y ω) ^ 2 | ℱ j] =ᵐ[P] fun ω ↦ 1 - Y ω ^ 2
  rw [hexp]
  filter_upwards [condExp_add (hX2.sub h2YX) hY_lp.integrable_sq (ℱ j),
    condExp_sub hX2 h2YX (ℱ j),
    condExp_smul (μ := P) (2 : ℝ) (fun ω ↦ Y ω * X j ω) (ℱ j),
    hce_Xsq, hce_YX] with ω hadd hsub hsm h1 h2
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hadd hsub hsm
  rw [hadd, hsub, hsm, h1, h2, hce_Ysq]
  ring

/-- Unified Bercu (2018) martingale CLT: for `0 < p ≤ 3 / 4`, under divergent `gammaWeightSqSum`,
vanishing jump envelope, and `E[S_j^2] / j^2 → 0`, the normalized Gamma-weighted martingale
`gammaWeight (2 * p - 1) m * S_m / √(gammaWeightSqSum (2 * p - 1) m)` converges in distribution
to standard normal `gaussianReal 0 1`. -/
private theorem tendstoInDistribution_bercu_martingale [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) (hp34 : p ≤ 3 / 4)
    (hv_top : Tendsto (gammaWeightSqSum (2 * p - 1)) atTop atTop)
    (hM_zero : Tendsto (fun n : ℕ ↦ 2 * max 1 (gammaWeight (2 * p - 1) n) /
        Real.sqrt (gammaWeightSqSum (2 * p - 1) n)) atTop (𝓝 0))
    (hS_sq_zero : Tendsto (fun j : ℕ ↦ (∫ ω, partialSum X j ω ^ 2 ∂P) / (j : ℝ) ^ 2)
      atTop (𝓝 0))
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ gammaWeight (2 * p - 1) m * partialSum X m ω /
        Real.sqrt (gammaWeightSqSum (2 * p - 1) m))
      atTop Z (fun _ ↦ P) P' := by
  let a : ℝ := 2 * p - 1
  have ha : -1 < a := by dsimp only [a]; linarith
  have habs_a : |a| ≤ 1 := abs_le.mpr ⟨by dsimp only [a]; linarith, by dsimp only [a]; linarith⟩
  let v : ℕ → ℝ := gammaWeightSqSum a
  let ξ : ℕ → ℕ → Ω → ℝ := fun n j ω ↦
    if j = 0 then 0
    else (gammaWeight a (j + 1) / Real.sqrt (v n)) *
      (X j ω - a * partialSum X j ω / (j : ℝ))
  let M : ℕ → ℝ := fun n ↦ 2 * max 1 (gammaWeight a n) / Real.sqrt (v n)
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      by_cases hj0 : j = 0
      · subst hj0
        have hξ0 : ξ n 0 = 0 := by ext ω; simp [ξ]
        rw [hξ0]
        refine ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, ?_⟩
        rw [condExp_zero]
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hξ_eq : ξ n j = (gammaWeight a (j + 1) / Real.sqrt (v n)) •
            (X j - fun ω ↦ a * partialSum X j ω / (j : ℝ)) := by
          ext ω; simp [ξ, hj0]
        let Y : Ω → ℝ := fun ω ↦ a * partialSum X j ω / (j : ℝ)
        have hY_sm_j : StronglyMeasurable[ℱ j] Y := by
          simpa only [Y, div_eq_mul_inv] using
            ((h.stronglyMeasurable_partialSum j).const_mul a).mul_const ((j : ℝ))⁻¹
        have hY_lp : MemLp Y 2 P := by
          simpa only [Y, div_eq_mul_inv] using
            ((h.memLp_partialSum j 2).const_mul a).mul_const ((j : ℝ))⁻¹
        have hdiff_lp : MemLp (X j - Y) 2 P := (h.memLp_step j 2).sub hY_lp
        have hξ_lp : MemLp (ξ n j) 2 P := by
          rw [hξ_eq]; exact hdiff_lp.const_smul _
        refine ⟨?_, hξ_lp, hξ_lp.integrable one_le_two, ?_⟩
        · rw [hξ_eq]
          exact ((h.adapted j).sub (hY_sm_j.mono (ℱ.mono (Nat.le_succ j)))).const_smul _
        · rw [hξ_eq]
          have hce_Y : P[Y | ℱ j] = Y :=
            condExp_of_stronglyMeasurable (ℱ.le j) hY_sm_j (hY_lp.integrable one_le_two)
          have hce_X : P[X j | ℱ j] =ᵐ[P] Y := by
            filter_upwards [h.condExp_step j hj1] with ω hω
            dsimp only [Y, a]
            rw [hω, fullMem_def, Finset.card_range, ← partialSum_def]; ring
          filter_upwards [condExp_smul (μ := P) (gammaWeight a (j + 1) / Real.sqrt (v n))
            (X j - Y) (ℱ j),
            condExp_sub (h.integrable_step j) (hY_lp.integrable one_le_two) (ℱ j),
            hce_X] with ω hsm hsub hX
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at hsm hsub ⊢
          rw [hsm, hsub, hX, hce_Y, sub_self, mul_zero]
  have hbdd : ∀ n, ∀ j < n, ∀ᵐ ω ∂P, |ξ n j ω| ≤ M n := fun n j hjn ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      refine .of_forall fun ω ↦ ?_
      simp only [ξ, ↓reduceIte, abs_zero]
      exact div_nonneg (mul_nonneg zero_le_two (le_trans zero_le_one (le_max_left _ _)))
        (Real.sqrt_nonneg _)
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range j, |X k ω| ≤ 1 :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ h.ae_abs_step_le_one k
      filter_upwards [h.ae_abs_step_le_one j, hall] with ω hXj hprev
      have hS_le : |partialSum X j ω| ≤ (j : ℝ) :=
        abs_partialSum_le X j ω fun k hk ↦ hprev k (Finset.mem_range.mpr hk)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hratio_le : |a * partialSum X j ω / (j : ℝ)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_of_pos hj_pos, div_le_one hj_pos]
        calc |a| * |partialSum X j ω| ≤ 1 * (j : ℝ) :=
              mul_le_mul habs_a hS_le (abs_nonneg _) zero_le_one
          _ = (j : ℝ) := one_mul _
      have hinc_le : |X j ω - a * partialSum X j ω / (j : ℝ)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith)
      have hgw_pos : 0 < gammaWeight a (j + 1) := gammaWeight_pos ha (by omega)
      have hgw_le : gammaWeight a (j + 1) ≤ max 1 (gammaWeight a n) :=
        gammaWeight_le_max_one_self ha (by omega) (by omega)
      have hc_nn : 0 ≤ gammaWeight a (j + 1) / Real.sqrt (v n) :=
        div_nonneg hgw_pos.le (Real.sqrt_nonneg _)
      simp only [ξ, hj0, ↓reduceIte, abs_mul, abs_of_nonneg hc_nn]
      calc (gammaWeight a (j + 1) / Real.sqrt (v n)) *
            |X j ω - a * partialSum X j ω / (j : ℝ)|
          ≤ (max 1 (gammaWeight a n) / Real.sqrt (v n)) * 2 :=
            mul_le_mul (div_le_div_of_nonneg_right hgw_le (Real.sqrt_nonneg _)) hinc_le
              (abs_nonneg _) (div_nonneg (le_trans zero_le_one (le_max_left _ _))
                (Real.sqrt_nonneg _))
        _ = M n := by dsimp only [M]; ring
  have hV_l1 : Tendsto (fun n ↦
      ∫ ω, |rowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) n ω - (1 : ℝ≥0)| ∂P)
      atTop (𝓝 0) := by
    have hces := (tendsto_weighted_cesaro (w := fun j ↦ gammaWeight a (j + 1) ^ 2)
      (fun _ ↦ sq_nonneg _) hv_top hS_sq_zero).const_mul (a ^ 2)
    rw [mul_zero] at hces
    refine hces.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hv_pos : 0 < v n := gammaWeightSqSum_pos ha hn
    have hce_term : ∀ j ∈ Finset.Ico 1 n,
        P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j] =ᵐ[P] fun ω ↦
          (gammaWeight a (j + 1) ^ 2 / v n) * (1 - (a * partialSum X j ω / (j : ℝ)) ^ 2) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hj0 : j ≠ 0 := by omega
      have hsq_eq : (fun ω' ↦ ξ n j ω' ^ 2) =
          (gammaWeight a (j + 1) ^ 2 / v n) •
            fun ω' ↦ (X j ω' - a * partialSum X j ω' / (j : ℝ)) ^ 2 := by
        ext ω'
        simp only [ξ, hj0, ↓reduceIte, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
          Real.sq_sqrt hv_pos.le]
      rw [hsq_eq]
      filter_upwards [condExp_smul (μ := P) (gammaWeight a (j + 1) ^ 2 / v n)
        (fun ω' ↦ (X j ω' - a * partialSum X j ω' / (j : ℝ)) ^ 2) (ℱ j),
        condExp_erw_increment_sq h hj1] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      rw [h1, h2]
    have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Ico 1 n,
        P[fun ω' ↦ ξ n j ω' ^ 2 | ℱ j] ω =
          (gammaWeight a (j + 1) ^ 2 / v n) * (1 - (a * partialSum X j ω / (j : ℝ)) ^ 2) :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr hce_term
    have hae_abs : (fun ω ↦ |rowPredictableQuadVar ξ (fun _ ↦ ℱ) (fun n ↦ n) (fun _ ↦ P) n ω -
        (1 : ℝ≥0)|) =ᵐ[P]
        fun ω ↦ (a ^ 2 / v n) * ∑ j ∈ Finset.Ico 1 n,
          gammaWeight a (j + 1) ^ 2 * (partialSum X j ω ^ 2 / (j : ℝ) ^ 2) := by
      filter_upwards [hall] with ω hω
      rw [rowPredictableQuadVar_def, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) (by omega : 1 ≤ n),
        Nat.Ico_succ_singleton, Finset.sum_singleton]
      have h0 : P[fun ω' ↦ ξ n 0 ω' ^ 2 | ℱ 0] ω = 0 := by
        have hzero : (fun ω' ↦ ξ n 0 ω' ^ 2) = 0 := by ext ω'; simp [ξ]
        rw [hzero, condExp_zero]; rfl
      rw [h0, zero_add, Finset.sum_congr rfl hω]
      have hsum_split : ∑ j ∈ Finset.Ico 1 n,
          (gammaWeight a (j + 1) ^ 2 / v n) * (1 - (a * partialSum X j ω / (j : ℝ)) ^ 2) =
          1 - (a ^ 2 / v n) * ∑ j ∈ Finset.Ico 1 n,
            gammaWeight a (j + 1) ^ 2 * (partialSum X j ω ^ 2 / (j : ℝ) ^ 2) := by
        have hterm : ∀ j ∈ Finset.Ico 1 n,
            (gammaWeight a (j + 1) ^ 2 / v n) * (1 - (a * partialSum X j ω / (j : ℝ)) ^ 2) =
              gammaWeight a (j + 1) ^ 2 / v n -
                (a ^ 2 / v n) *
                  (gammaWeight a (j + 1) ^ 2 * (partialSum X j ω ^ 2 / (j : ℝ) ^ 2)) := by
          intro j _; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
          ← Finset.mul_sum, show ∑ j ∈ Finset.Ico 1 n, gammaWeight a (j + 1) ^ 2 = v n from rfl,
          div_self hv_pos.ne']
      rw [hsum_split, NNReal.coe_one, sub_sub_cancel_left, abs_neg]
      exact abs_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) hv_pos.le)
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _)
          (div_nonneg (sq_nonneg _) (sq_nonneg _))))
    rw [integral_congr_ae hae_abs, integral_const_mul,
      integral_finsetSum _ fun j _ ↦
        (((h.memLp_partialSum j 2).integrable_sq.div_const ((j : ℝ) ^ 2)).const_mul _)]
    have hterm_int : ∀ j ∈ Finset.Ico 1 n,
        ∫ ω, gammaWeight a (j + 1) ^ 2 * (partialSum X j ω ^ 2 / (j : ℝ) ^ 2) ∂P =
          gammaWeight a (j + 1) ^ 2 * ((∫ ω, partialSum X j ω ^ 2 ∂P) / (j : ℝ) ^ 2) :=
      fun j _ ↦ by rw [integral_const_mul, integral_div]
    rw [Finset.sum_congr rfl hterm_int]
    change a ^ 2 * ((∑ j ∈ Finset.Ico 1 n, gammaWeight a (j + 1) ^ 2 *
        ((∫ ω, partialSum X j ω ^ 2 ∂P) / (j : ℝ) ^ 2)) / v n) = _
    ring
  have hsum_clt := hmda.tendstoInDistribution_sum_of_tendsto_l1 hM_zero hbdd hV_l1 hZ
  let W : ℕ → Ω → ℝ := fun n ω ↦ X 0 ω / Real.sqrt (v n)
  have hW_aem : ∀ n, AEMeasurable (W n) P := fun n ↦
    (h.stronglyMeasurable_step 0).aemeasurable.div_const _
  have hW_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖W n ω‖}) atTop (𝓝 0) := fun ε hε ↦ by
    have hinv_zero : Tendsto (fun n ↦ (Real.sqrt (v n))⁻¹) atTop (𝓝 0) :=
      (tendsto_sqrt_atTop_of_tendsto_atTop hv_top).inv_tendsto_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hinv_zero.eventually (gt_mem_nhds hε)] with n hn
    have hnull : P {ω | ε ≤ ‖W n ω‖} = 0 := by
      rw [show {ω | ε ≤ ‖W n ω‖} = {ω | ¬ ‖W n ω‖ < ε} by ext; simp [not_lt]]
      refine ae_iff.mp ?_
      filter_upwards [h.ae_abs_step_le_one 0] with ω hX0
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv]
      calc |X 0 ω| * (Real.sqrt (v n))⁻¹ ≤ 1 * (Real.sqrt (v n))⁻¹ :=
            mul_le_mul_of_nonneg_right hX0 (inv_nonneg.mpr (Real.sqrt_nonneg _))
        _ = (Real.sqrt (v n))⁻¹ := one_mul _
        _ < ε := hn
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  have hadd := hsum_clt.add_of_tendstoInMeasure_zero hW_aem hW_prob
  refine tendstoInDistribution_congr_eventually hadd (fun n ↦
    (((h.stronglyMeasurable_partialSum n).mono (ℱ.le n)).const_mul _).aemeasurable.div_const _) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine .of_forall fun ω ↦ ?_
  have hsum_eq : ∑ j ∈ Finset.range n, ξ n j ω =
      (gammaWeight a n * partialSum X n ω - X 0 ω) / Real.sqrt (v n) := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 1) hn,
      Nat.Ico_succ_singleton, Finset.sum_singleton]
    have h0 : ξ n 0 ω = 0 := by simp [ξ]
    rw [h0, zero_add]
    have hterm : ∀ j ∈ Finset.Ico 1 n,
        ξ n j ω = (gammaWeight a (j + 1) * (X j ω - a * partialSum X j ω / (j : ℝ))) /
          Real.sqrt (v n) := fun j hj ↦ by
      have hj0 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
      simp only [ξ, hj0, ↓reduceIte]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_Ico_bercu_increments ha hn]
  dsimp only [W]
  rw [hsum_eq, sub_div, sub_add_cancel]

end BercuMartingaleCLT

/-! ## Section 4: Subcritical and Critical Full-Memory ERW Central Limit Theorems -/

section ClassicalERWCLT

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {p : ℝ}
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {P : Measure Ω}

/-- **Subcritical classical ERW central limit theorem** (Bercu 2018, Theorem 3.3): for `0 < p < 3/4`
and any random variable `Z` with law `gaussianReal 0 ⟨1 / (3 - 4 * p), _⟩`,
`partialSum X m / √m` converges in distribution to `Z`. -/
theorem tendstoInDistribution_erw_subcrit [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) (hp34 : p < 3 / 4)
    (hZ : HasLaw Z (gaussianReal 0 ⟨1 / (3 - 4 * p), div_nonneg zero_le_one (by linarith)⟩) P') :
    TendstoInDistribution (fun m ω ↦ partialSum X m ω / Real.sqrt (m : ℝ)) atTop Z
      (fun _ ↦ P) P' := by
  let a : ℝ := 2 * p - 1
  have ha : -1 < a := by dsimp only [a]; linarith
  have ha2 : 2 * a < 1 := by dsimp only [a]; linarith
  have hS_sq_zero : Tendsto (fun j : ℕ ↦ (∫ ω, partialSum X j ω ^ 2 ∂P) / (j : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have h1 := tendsto_integral_partialSum_sq_div_rpow_subcrit h (by linarith) (by linarith)
      (by norm_num)
    have hinv : Tendsto (fun j : ℕ ↦ ((j : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hprod := h1.mul hinv
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [sub_zero, Real.rpow_one]
    field_simp [hj_pos.ne']
  have hmart := tendstoInDistribution_bercu_martingale h hp0 hp34.le
    (tendsto_gammaWeightSqSum_atTop_subcrit ha ha2) (tendsto_jump_bound_subcrit ha ha2)
    hS_sq_zero (HasLaw.id (μ := gaussianReal 0 1))
  let c : ℕ → ℝ := fun m ↦ Real.sqrt (gammaWeightSqSum a m) /
    (gammaWeight a m * Real.sqrt (m : ℝ))
  have hc : Tendsto c atTop (𝓝 (Real.sqrt (1 / (1 - 2 * a)))) :=
    tendsto_sqrt_gammaWeightSqSum_div_subcrit ha ha2
  have hvar : NNReal.mk (Real.sqrt (1 / (1 - 2 * a)) ^ 2) (sq_nonneg _) * (1 : ℝ≥0) =
      ⟨1 / (3 - 4 * p), div_nonneg zero_le_one (by linarith)⟩ := by
    apply Subtype.ext
    change Real.sqrt (1 / (1 - 2 * a)) ^ 2 * 1 = 1 / (3 - 4 * p)
    rw [mul_one, Real.sq_sqrt (div_nonneg zero_le_one (by linarith))]
    dsimp only [a]; ring_nf
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hmart
    (HasLaw.id (μ := gaussianReal 0 1)) hc (hvar.symm ▸ hZ)
  refine tendstoInDistribution_congr_eventually hscaled (fun m ↦
    ((h.stronglyMeasurable_partialSum m).mono (ℱ.le m)).aemeasurable.div_const _) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hgw : gammaWeight a m ≠ 0 := (gammaWeight_pos ha (by omega)).ne'
  have hsqrt_v : Real.sqrt (gammaWeightSqSum a m) ≠ 0 :=
    (Real.sqrt_pos.mpr (gammaWeightSqSum_pos ha hm)).ne'
  refine .of_forall fun ω ↦ ?_
  dsimp only [c, a] at hgw hsqrt_v ⊢
  field_simp [hgw, hsqrt_v]

/-- Subcritical classical ERW central limit theorem in canonical `(id, gaussianReal 0 v)` form. -/
theorem tendstoInDistribution_erw_subcrit_id [IsProbabilityMeasure P]
    (h : IsERWWithMemory p fullMem ℱ X P) (hp0 : 0 < p) (hp34 : p < 3 / 4) :
    TendstoInDistribution (fun m ω ↦ partialSum X m ω / Real.sqrt (m : ℝ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ P)
      (gaussianReal 0 (NNReal.mk (1 / (3 - 4 * p)) (div_nonneg zero_le_one (by linarith)))) :=
  tendstoInDistribution_erw_subcrit h hp0 hp34 HasLaw.id

/-- **Critical classical ERW central limit theorem** (Bercu 2018, Theorem 3.6): for `p = 3 / 4`
and any random variable `Z` with standard normal law `gaussianReal 0 1`,
`partialSum X m / √(m * log m)` converges in distribution to `Z`. -/
theorem tendstoInDistribution_erw_crit [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (h : IsERWWithMemory (3 / 4) fullMem ℱ X P) (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun m ω ↦ partialSum X m ω / Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))
      atTop Z (fun _ ↦ P) P' := by
  have ha_eq : (2 * (3 / 4 : ℝ) - 1) = 1 / 2 := by norm_num
  have hS_sq_zero : Tendsto (fun j : ℕ ↦ (∫ ω, partialSum X j ω ^ 2 ∂P) / (j : ℝ) ^ 2)
      atTop (𝓝 0) := by
    have h1 := tendsto_integral_partialSum_sq_div_crit h (by norm_num) (by norm_num)
    have hlog_div : Tendsto (fun j : ℕ ↦ Real.log (j : ℝ) / (j : ℝ)) atTop (𝓝 0) := by
      have h := (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
      exact h.congr fun j ↦ by simp only [Function.comp_apply, Real.rpow_one]
    have hprod := h1.mul hlog_div
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < j))
    simp only [sub_zero, Real.rpow_one]
    field_simp [hj_pos.ne', hlog_pos.ne']
  have hmart := tendstoInDistribution_bercu_martingale h (by norm_num) le_rfl
    (ha_eq ▸ tendsto_gammaWeightSqSum_atTop_crit) (ha_eq ▸ tendsto_jump_bound_crit)
    hS_sq_zero (HasLaw.id (μ := gaussianReal 0 1))
  let c : ℕ → ℝ := fun m ↦ Real.sqrt (gammaWeightSqSum (1 / 2) m) /
    (gammaWeight (1 / 2) m * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))
  have hc : Tendsto c atTop (𝓝 1) := tendsto_sqrt_gammaWeightSqSum_div_crit
  have hvar : NNReal.mk ((1 : ℝ) ^ 2) (sq_nonneg 1) * (1 : ℝ≥0) = (1 : ℝ≥0) := by
    apply Subtype.ext; change (1 : ℝ) ^ 2 * 1 = 1; norm_num
  have hscaled := tendstoInDistribution_mul_const_gaussianReal_of_tendsto hmart
    (HasLaw.id (μ := gaussianReal 0 1)) hc (hvar.symm ▸ hZ)
  refine tendstoInDistribution_congr_eventually hscaled (fun m ↦
    ((h.stronglyMeasurable_partialSum m).mono (ℱ.le m)).aemeasurable.div_const _) ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hgw : gammaWeight (1 / 2) m ≠ 0 := (gammaWeight_pos (by norm_num) (by omega)).ne'
  have hsqrt_v : Real.sqrt (gammaWeightSqSum (1 / 2) m) ≠ 0 :=
    (Real.sqrt_pos.mpr (gammaWeightSqSum_pos (by norm_num) hm)).ne'
  refine .of_forall fun ω ↦ ?_
  dsimp only [c]
  rw [ha_eq]
  field_simp [hgw, hsqrt_v]

/-- Critical classical ERW central limit theorem in canonical `(id, gaussianReal 0 1)` form. -/
theorem tendstoInDistribution_erw_crit_id [IsProbabilityMeasure P]
    (h : IsERWWithMemory (3 / 4) fullMem ℱ X P) :
    TendstoInDistribution
      (fun m ω ↦ partialSum X m ω / Real.sqrt ((m : ℝ) * Real.log (m : ℝ)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) :=
  tendstoInDistribution_erw_crit h HasLaw.id

end ClassicalERWCLT

end Papers.arxiv_2110_13497
