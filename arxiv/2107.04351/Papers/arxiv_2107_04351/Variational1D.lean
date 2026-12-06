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

public import PaperLib.Combinatorics.DenseGraphLimits.RateFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Variational Analysis

Complete one-dimensional variational analysis of `l_{θ, k}(u) = θ u^k - I(u)` and
`J_k(x) = I(x^{1/k})` for `k ∈ [1, ∞)` and `θ ∈ [0, ∞)`, proved under standard Lean axioms.
Includes the critical threshold `kZero` (`4.5 < kZero < 4.6`), the full Radin–Yin maximizer
classification, coexistence multiplier `thetaHat`, and critical coexistence endpoints
`qOne`, `qTwo`, `tOne`, `tTwo` on `(kZero, ∞)`.
-/

public section

namespace Papers.arxiv_2107_04351

open Set Filter
open scoped Topology

/-! ### 1. Core 1D Functions and Derivatives -/

private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_mem_Ioo {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ^ (1 / k) ∈ Ioo (0 : ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hx.1 _, Real.rpow_lt_one hx.1.le hx.2 (one_div_pos.mpr hk)⟩
private theorem rpow_inv_mem_Icc {k x : ℝ} (hk : 0 < k) (hx : x ∈ Icc (0 : ℝ) 1) :
    x ^ (1 / k) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (one_div_pos.mpr hk).le⟩
private theorem hasDerivAt_one_sub (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
  simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)
private theorem hasDerivAt_log_odds {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (u * (1 - u))) u := by
  have hu0 : u ≠ 0 := hu.1.ne'; have h1u0 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hq : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - u) ^ 2) u := by
    convert (hasDerivAt_id' u).fun_div (hasDerivAt_one_sub u) h1u0 using 1; ring
  convert hq.log (div_ne_zero hu0 h1u0) using 1; field_simp [hu0, h1u0]
private theorem tendsto_one_sub_nhdsGT_zero : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  have hc : ContinuousAt (fun u : ℝ ↦ 1 - u) 1 := continuousAt_const.sub continuousAt_id
  refine ⟨by simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with u hu; exact sub_pos.mpr hu
private theorem exists_gt_of_tendsto_nhdsLT {f : ℝ → ℝ} {a c : ℝ} (ha : a < 1)
    (hf : Tendsto f (𝓝[<] 1) atTop) : ∃ d ∈ Ioo a 1, c ≤ f d := by
  obtain ⟨b, hb1, hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (tendsto_atTop.mp hf c)
  have hm : max b a < 1 := max_lt hb1 ha
  exact ⟨(max b a + 1) / 2, ⟨by linarith [le_max_right b a], by linarith⟩,
    hb ⟨by linarith [le_max_left b a], by linarith⟩⟩

/-- Bernoulli entropy `I(u) = (1/2) (u log u + (1 - u) log (1 - u))` (with `0 * log 0 = 0`). -/
noncomputable def bernoulliEntropy (u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u))
/-- Definitional unfolding of `bernoulliEntropy`. -/
theorem bernoulliEntropy_def (u : ℝ) :
    bernoulliEntropy u = (1 / 2 : ℝ) * (u * Real.log u + (1 - u) * Real.log (1 - u)) := by rfl
/-- At `u = 0`, `bernoulliEntropy 0 = 0`. -/
@[simp] theorem bernoulliEntropy_zero : bernoulliEntropy 0 = 0 := by simp [bernoulliEntropy_def]
/-- At `u = 1`, `bernoulliEntropy 1 = 0`. -/
@[simp] theorem bernoulliEntropy_one : bernoulliEntropy 1 = 0 := by simp [bernoulliEntropy_def]
/-- At `u = 1 / 2`, `bernoulliEntropy (1 / 2) = -(Real.log 2 / 2)`. -/
theorem bernoulliEntropy_half : bernoulliEntropy (1 / 2) = -(Real.log 2 / 2) := by
  rw [bernoulliEntropy_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring
/-- `bernoulliEntropy u = bernoulliRate (1 / 2) u - Real.log 2 / 2` for every `u : ℝ`. -/
theorem bernoulliEntropy_eq_bernoulliRate_sub (u : ℝ) :
    bernoulliEntropy u = TauCeti.DenseGraphLimits.bernoulliRate (1 / 2) u - Real.log 2 / 2 := by
  rw [TauCeti.DenseGraphLimits.bernoulliRate_half,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def, bernoulliEntropy_def]
  ring
/-- `bernoulliEntropy` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_bernoulliEntropy : Continuous bernoulliEntropy :=
  (funext bernoulliEntropy_eq_bernoulliRate_sub) ▸
    (TauCeti.DenseGraphLimits.continuous_bernoulliRate (1 / 2)).sub continuous_const
/-- `bernoulliEntropy` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_bernoulliEntropy : StrictConvexOn ℝ (Icc (0 : ℝ) 1) bernoulliEntropy :=
  ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ by
    have h :=
      (TauCeti.DenseGraphLimits.strictConvexOn_bernoulliRate (1 / 2)).2 hx hy hxy ha hb hab
    simp only [bernoulliEntropy_eq_bernoulliRate_sub, smul_eq_mul] at h ⊢
    linarith [show (a + b) * (Real.log 2 / 2) = Real.log 2 / 2 by rw [hab, one_mul]]⟩
/-- On `[0, 1]`, `-(Real.log 2 / 2) ≤ bernoulliEntropy u`. -/
theorem bernoulliEntropy_ge_half {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    -(Real.log 2 / 2) ≤ bernoulliEntropy u := by
  rw [bernoulliEntropy_eq_bernoulliRate_sub]
  linarith [TauCeti.DenseGraphLimits.bernoulliRate_nonneg (p := 1 / 2) (by norm_num) hu]
/-- For `u ∈ (0, 1)`, `bernoulliEntropy` has derivative `(1 / 2) * Real.log (u / (1 - u))`. -/
theorem hasDerivAt_bernoulliEntropy {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt bernoulliEntropy ((1 / 2 : ℝ) * Real.log (u / (1 - u))) u := by
  have hu0 : u ≠ 0 := hu.1.ne'; have h1u0 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [funext bernoulliEntropy_def]
  convert (((hasDerivAt_id' u).fun_mul (Real.hasDerivAt_log hu0)).fun_add
    ((hasDerivAt_one_sub u).fun_mul ((hasDerivAt_one_sub u).log h1u0))).const_mul (1 / 2 : ℝ)
    using 1
  rw [Real.log_div hu0 h1u0]; field_simp [hu0, h1u0]; ring
/-- `bernoulliEntropy` is strictly decreasing on `[0, 1 / 2]`. -/
theorem strictAntiOn_bernoulliEntropy : StrictAntiOn bernoulliEntropy (Icc (0 : ℝ) (1 / 2)) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) continuous_bernoulliEntropy.continuousOn
    fun x hx ↦ by
      rw [interior_Icc] at hx; have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
      rw [(hasDerivAt_bernoulliEntropy hxIoo).deriv]
      linarith [Real.log_neg (div_pos hxIoo.1 (sub_pos.mpr hxIoo.2))
        ((div_lt_one (sub_pos.mpr hxIoo.2)).mpr (by linarith [hx.2]))]
/-- `bernoulliEntropy` is strictly increasing on `[1 / 2, 1]`. -/
theorem strictMonoOn_bernoulliEntropy : StrictMonoOn bernoulliEntropy (Icc (1 / 2 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) 1) continuous_bernoulliEntropy.continuousOn
    fun x hx ↦ by
      rw [interior_Icc] at hx; have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
      rw [(hasDerivAt_bernoulliEntropy hxIoo).deriv]
      linarith [Real.log_pos ((one_lt_div (sub_pos.mpr hxIoo.2)).mpr (by linarith [hx.1]))]

/-- Numerator `w_k(u) = 1 / (1 - u) - (k - 1) * log (u / (1 - u))` for `phiFun'` and `jFun''`. -/
noncomputable def wFun (k u : ℝ) : ℝ := 1 / (1 - u) - (k - 1) * Real.log (u / (1 - u))
/-- Definitional unfolding of `wFun`. -/
theorem wFun_def (k u : ℝ) : wFun k u = 1 / (1 - u) - (k - 1) * Real.log (u / (1 - u)) := by rfl
/-- At `u = 1 / 2`, `wFun k (1 / 2) = 2`. -/
theorem wFun_half (k : ℝ) : wFun k (1 / 2) = 2 := by
  rw [wFun_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one]; norm_num
/-- Value of `wFun k` at its minimum `u = (k - 1) / k` for `k > 1`. -/
theorem wFun_crit {k : ℝ} (hk : 1 < k) :
    wFun k ((k - 1) / k) = k * (1 - ((k - 1) / k) * Real.log (k - 1)) := by
  have hk0 : k ≠ 0 := by linarith
  rw [wFun_def, show 1 - (k - 1) / k = 1 / k by field_simp [hk0]; ring,
    show ((k - 1) / k) / (1 / k) = k - 1 by field_simp [hk0]]; field_simp [hk0]
/-- `wFun k` is continuous on `(0, 1)`. -/
theorem continuousOn_wFun (k : ℝ) : ContinuousOn (wFun k) (Ioo 0 1) := fun u hu ↦ by
  have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hsub : ContinuousAt (fun x : ℝ ↦ 1 - x) u := continuousAt_const.sub continuousAt_id
  rw [funext (wFun_def k)]
  exact ((continuousAt_const.div hsub h1u).sub (continuousAt_const.mul
    ((continuousAt_id.div hsub h1u).log (div_ne_zero hu.1.ne' h1u)))).continuousWithinAt
/-- For `u ∈ (0, 1)`, `wFun k` has derivative `(k * u - (k - 1)) / (u * (1 - u) ^ 2)`. -/
theorem hasDerivAt_wFun {k u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (wFun k) ((k * u - (k - 1)) / (u * (1 - u) ^ 2)) u := by
  have hu0 : u ≠ 0 := hu.1.ne'; have h1u0 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [funext (wFun_def k)]
  convert ((hasDerivAt_const u (1 : ℝ)).fun_div (hasDerivAt_one_sub u) h1u0).fun_sub
    ((hasDerivAt_log_odds hu).const_mul (k - 1)) using 1; field_simp [hu0, h1u0]; ring
/-- For `k > 1`, `wFun k` is strictly decreasing on `(0, (k - 1) / k]`. -/
theorem strictAntiOn_wFun {k : ℝ} (hk : 1 < k) : StrictAntiOn (wFun k) (Ioc 0 ((k - 1) / k)) := by
  have hlt : (k - 1) / k < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _)
    ((continuousOn_wFun k).mono fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hlt⟩) fun x hx ↦ ?_
  rw [interior_Ioc] at hx; have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hlt⟩
  rw [(hasDerivAt_wFun hxIoo).deriv]
  exact div_neg_of_neg_of_pos (by linarith [(lt_div_iff₀ (by linarith : (0 : ℝ) < k)).mp hx.2])
    (mul_pos hxIoo.1 (sq_pos_of_pos (sub_pos.mpr hxIoo.2)))
/-- For `k > 1`, `wFun k` is strictly increasing on `[(k - 1) / k, 1)`. -/
theorem strictMonoOn_wFun {k : ℝ} (hk : 1 < k) : StrictMonoOn (wFun k) (Ico ((k - 1) / k) 1) :=
  have hpos : 0 < (k - 1) / k := div_pos (by linarith) (by linarith)
  strictMonoOn_of_deriv_pos (convex_Ico _ _) ((continuousOn_wFun k).mono fun _ hx ↦
    ⟨lt_of_lt_of_le hpos hx.1, hx.2⟩) fun x hx ↦ by
      rw [interior_Ico] at hx; have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hpos hx.1, hx.2⟩
      rw [(hasDerivAt_wFun hxIoo).deriv]
      exact div_pos (by linarith [(div_lt_iff₀ (by linarith : (0 : ℝ) < k)).mp hx.1])
        (mul_pos hxIoo.1 (sq_pos_of_pos (sub_pos.mpr hxIoo.2)))
/-- For `k > 1`, `wFun k` attains its strict global minimum on `(0, 1)` at `(k - 1) / k`. -/
theorem wFun_crit_lt {k u : ℝ} (hk : 1 < k) (hu : u ∈ Ioo (0 : ℝ) 1) (hne : u ≠ (k - 1) / k) :
    wFun k ((k - 1) / k) < wFun k u :=
  (lt_or_gt_of_ne hne).elim
    (fun h ↦ strictAntiOn_wFun hk ⟨hu.1, h.le⟩ ⟨div_pos (by linarith) (by linarith), le_rfl⟩ h)
    fun h ↦ strictMonoOn_wFun hk ⟨le_rfl, (div_lt_one (by linarith)).mpr (by linarith)⟩
      ⟨h.le, hu.2⟩ h
/-- As `u ↑ 1`, `wFun k u → +∞` for every `k ≥ 1`. -/
theorem tendsto_wFun_atTop {k : ℝ} (hk : 1 ≤ k) : Tendsto (wFun k) (𝓝[<] 1) atTop := by
  have hbound : ∀ᶠ u in 𝓝[<] (1 : ℝ),
      Real.sqrt (1 / (1 - u)) * (Real.sqrt (1 / (1 - u)) - 2 * (k - 1)) ≤ wFun k u := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2; have hx : 0 < 1 / (1 - u) := one_div_pos.mpr h1u
    have hlog1 := Real.log_le_log (div_pos hu.1 h1u) (div_le_div_of_nonneg_right hu.2.le h1u.le)
    have hlog2 : Real.log (1 / (1 - u)) ≤ 2 * Real.sqrt (1 / (1 - u)) := by
      have hsq : Real.log (1 / (1 - u)) = 2 * Real.log (Real.sqrt (1 / (1 - u))) := by
        conv_lhs => rw [← Real.sq_sqrt hx.le]
        rw [Real.log_pow]; norm_num
      linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]
    have hmul := mul_le_mul_of_nonneg_left (hlog1.trans hlog2) (sub_nonneg.mpr hk)
    rw [wFun_def]; nlinarith [Real.mul_self_sqrt hx.le]
  have hsqrt : Tendsto (fun u : ℝ ↦ Real.sqrt (1 / (1 - u))) (𝓝[<] 1) atTop :=
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun x hx ↦
      (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hx)⟩).comp (by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero)
  exact tendsto_atTop_mono' _ hbound (hsqrt.atTop_mul_atTop₀ (by
    simpa [sub_eq_add_neg] using hsqrt.atTop_add tendsto_const_nhds))

/-- Stationary-multiplier curve `φ_k(u) = log (u / (1 - u)) / (2 k u^{k - 1})`. -/
noncomputable def phiFun (k u : ℝ) : ℝ := Real.log (u / (1 - u)) / (2 * k * u ^ (k - 1))
/-- Definitional unfolding of `phiFun`. -/
theorem phiFun_def (k u : ℝ) :
    phiFun k u = Real.log (u / (1 - u)) / (2 * k * u ^ (k - 1)) := by rfl
/-- At `u = 1 / 2`, `phiFun k (1 / 2) = 0`. -/
theorem phiFun_half (k : ℝ) : phiFun k (1 / 2) = 0 := by
  rw [phiFun_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, zero_div]
/-- For `k > 0` and `u ∈ (1 / 2, 1)`, `0 < phiFun k u`. -/
theorem phiFun_pos {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo (1 / 2 : ℝ) 1) : 0 < phiFun k u :=
  div_pos (Real.log_pos ((one_lt_div (sub_pos.mpr hu.2)).mpr (by linarith [hu.1])))
    (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos (by linarith [hu.1]) _))
/-- For `k > 0` and `u ∈ [1 / 2, 1)`, `0 ≤ phiFun k u`. -/
theorem phiFun_nonneg {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ico (1 / 2 : ℝ) 1) : 0 ≤ phiFun k u :=
  hu.1.eq_or_lt.elim (fun h ↦ by rw [← h, phiFun_half]) fun h ↦ (phiFun_pos hk ⟨h, hu.2⟩).le
/-- For `k > 0`, `phiFun k` is continuous on `(0, 1)`. -/
theorem continuousOn_phiFun {k : ℝ} (hk : 0 < k) : ContinuousOn (phiFun k) (Ioo 0 1) :=
  fun u hu ↦ by
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'; rw [funext (phiFun_def k)]
    exact (((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1u).log
      (div_ne_zero hu.1.ne' h1u)).div (continuousAt_const.mul
      (continuousAt_id.rpow continuousAt_const (Or.inl hu.1.ne')))
      (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos hu.1 _)).ne').continuousWithinAt
/-- For `k > 0` and `u ∈ (0, 1)`, `phiFun k` has derivative `wFun k u / (2 * k * u ^ k)`. -/
theorem hasDerivAt_phiFun {k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (phiFun k) (wFun k u / (2 * k * u ^ k)) u := by
  have hu0 : u ≠ 0 := hu.1.ne'; have h1u0 : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
  rw [funext (phiFun_def k)]
  convert (hasDerivAt_log_odds hu).fun_div ((Real.hasDerivAt_rpow_const (Or.inl hu0)).const_mul
    (2 * k)) (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos hu.1 _)).ne' using 1
  have hr1 : u ^ (k - 1) = u ^ k / u := by rw [Real.rpow_sub hu.1, Real.rpow_one]
  have hr2 : u ^ (k - 1 - 1) = u ^ k / (u * u) := by
    rw [Real.rpow_sub hu.1, Real.rpow_one, hr1, div_div]
  rw [wFun_def, hr1, hr2]; field_simp [hk.ne', hu0, h1u0, (Real.rpow_pos_of_pos hu.1 k).ne']
/-- As `u ↑ 1`, `phiFun k u → +∞` for every `k > 0`. -/
theorem tendsto_phiFun_atTop {k : ℝ} (hk : 0 < k) : Tendsto (phiFun k) (𝓝[<] 1) atTop := by
  have hc : ContinuousAt (fun u : ℝ ↦ (2 * k * u ^ (k - 1))⁻¹) 1 :=
    (continuousAt_const.fun_mul
      (continuousAt_id.rpow continuousAt_const (Or.inl one_ne_zero))).inv₀ (by simp [hk.ne'])
  rw [show phiFun k = fun u : ℝ ↦ Real.log (u / (1 - u)) * (2 * k * u ^ (k - 1))⁻¹ by
    ext u; rw [phiFun_def, div_eq_mul_inv]]
  exact (Real.tendsto_log_atTop.comp (by
    simpa only [id_eq, div_eq_mul_inv, Function.comp_def] using
      (tendsto_id.mono_left nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one
        (tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsGT_zero))).atTop_mul_pos
    (inv_pos.mpr (mul_pos two_pos hk)) (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
private theorem phiFun_strictMonoOn {k : ℝ} {s : Set ℝ} (hk : 0 < k) (hc : Convex ℝ s)
    (hs : s ⊆ Ioo 0 1) (hw : ∀ x ∈ interior s, 0 < wFun k x) : StrictMonoOn (phiFun k) s :=
  strictMonoOn_of_deriv_pos hc ((continuousOn_phiFun hk).mono hs) fun x hx ↦ by
    have hxIoo : x ∈ Ioo (0 : ℝ) 1 := hs (interior_subset hx)
    rw [(hasDerivAt_phiFun hk hxIoo).deriv]
    exact div_pos (hw x hx) (mul_pos (mul_pos two_pos hk) (Real.rpow_pos_of_pos hxIoo.1 _))

/-- The 1D variational functional `l_{θ, k}(u) = θ u^k - I(u)`. -/
noncomputable def lFun (θ k u : ℝ) : ℝ := θ * u ^ k - bernoulliEntropy u
/-- Definitional unfolding of `lFun`. -/
theorem lFun_def (θ k u : ℝ) : lFun θ k u = θ * u ^ k - bernoulliEntropy u := by rfl
/-- At `u = 0` with `k > 0`, `lFun θ k 0 = 0`. -/
@[simp] theorem lFun_zero {k : ℝ} (hk : 0 < k) (θ : ℝ) : lFun θ k 0 = 0 := by
  simp [lFun_def, Real.zero_rpow hk.ne']
/-- At `u = 1`, `lFun θ k 1 = θ`. -/
@[simp] theorem lFun_one (θ k : ℝ) : lFun θ k 1 = θ := by simp [lFun_def]
/-- At `u = 1 / 2`, `lFun θ k (1 / 2) = θ * (1 / 2) ^ k + Real.log 2 / 2`. -/
theorem lFun_half (θ k : ℝ) : lFun θ k (1 / 2) = θ * (1 / 2 : ℝ) ^ k + Real.log 2 / 2 := by
  rw [lFun_def, bernoulliEntropy_half]; ring
/-- For `k > 0`, `lFun θ k` is continuous on `[0, 1]`. -/
theorem continuousOn_lFun {k : ℝ} (hk : 0 < k) (θ : ℝ) : ContinuousOn (lFun θ k) (Icc 0 1) :=
  (funext (lFun_def θ k)) ▸
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hk.le)).sub
      continuous_bernoulliEntropy.continuousOn
/-- Derivative of `lFun θ k` on `(0, 1)`. -/
theorem hasDerivAt_lFun {θ k u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (lFun θ k) (θ * k * u ^ (k - 1) - (1 / 2 : ℝ) * Real.log (u / (1 - u))) u := by
  rw [funext (lFun_def θ k)]
  convert ((Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).const_mul θ).fun_sub
    (hasDerivAt_bernoulliEntropy hu) using 1; ring
/-- Factored derivative `l'_{θ, k}(u) = k * u ^ (k - 1) * (θ - φ_k(u))` on `(0, 1)`. -/
theorem hasDerivAt_lFun_factor {θ k u : ℝ} (hk : 0 < k) (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (lFun θ k) (k * u ^ (k - 1) * (θ - phiFun k u)) u := by
  convert hasDerivAt_lFun (θ := θ) (k := k) hu using 1
  rw [phiFun_def]; field_simp [hk.ne', (Real.rpow_pos_of_pos hu.1 _).ne']

/-- The rate profile `J_k(x) = I(x^{1/k})`. -/
noncomputable def jFun (k x : ℝ) : ℝ := bernoulliEntropy (x ^ (1 / k))
/-- Definitional unfolding of `jFun`. -/
theorem jFun_def (k x : ℝ) : jFun k x = bernoulliEntropy (x ^ (1 / k)) := by rfl
/-- At `x = 0` with `k > 0`, `jFun k 0 = 0`. -/
@[simp] theorem jFun_zero {k : ℝ} (hk : 0 < k) : jFun k 0 = 0 := by
  rw [jFun_def, Real.zero_rpow (one_div_pos.mpr hk).ne', bernoulliEntropy_zero]
/-- At `x = 1`, `jFun k 1 = 0`. -/
@[simp] theorem jFun_one (k : ℝ) : jFun k 1 = 0 := by simp [jFun_def]
/-- For `k > 0` and `0 ≤ u`, `jFun k (u ^ k) = bernoulliEntropy u`. -/
theorem jFun_rpow {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : jFun k (u ^ k) = bernoulliEntropy u := by
  rw [jFun_def, rpow_k_inv hk hu]
/-- For `k > 0`, `jFun k` is continuous on `[0, 1]`. -/
theorem continuousOn_jFun {k : ℝ} (hk : 0 < k) : ContinuousOn (jFun k) (Icc 0 1) :=
  (funext (jFun_def k)) ▸ continuous_bernoulliEntropy.comp_continuousOn
    (continuousOn_id.rpow_const fun _ _ ↦ Or.inr (one_div_pos.mpr hk).le)
/-- For `k > 0` and `x ∈ (0, 1)`, `jFun k` has derivative `phiFun k (x ^ (1 / k))`. -/
theorem hasDerivAt_jFun {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jFun k) (phiFun k (x ^ (1 / k))) x := by
  have hu := rpow_inv_mem_Ioo hk hx
  rw [show jFun k = bernoulliEntropy ∘ fun y : ℝ ↦ y ^ (1 / k) from funext (jFun_def k)]
  convert (hasDerivAt_bernoulliEntropy hu).comp x
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')) using 1
  have hpow : x ^ (1 / k - 1) = ((x ^ (1 / k)) ^ (k - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.1.le, ← Real.rpow_neg hx.1.le]; congr 1; field_simp [hk.ne']; ring
  rw [phiFun_def, hpow]; field_simp [hk.ne', (Real.rpow_pos_of_pos hu.1 _).ne']
/-- Second derivative of `jFun k` on `(0, 1)`. -/
noncomputable def jFunDeriv2 (k x : ℝ) : ℝ :=
  wFun k (x ^ (1 / k)) / (2 * k ^ 2 * (x ^ (1 / k)) ^ (2 * k - 1))
/-- Definitional unfolding of `jFunDeriv2`. -/
theorem jFunDeriv2_def (k x : ℝ) :
    jFunDeriv2 k x = wFun k (x ^ (1 / k)) / (2 * k ^ 2 * (x ^ (1 / k)) ^ (2 * k - 1)) := by rfl
/-- For `k > 0` and `x ∈ (0, 1)`, `x ↦ phiFun k (x ^ (1 / k))` has derivative `jFunDeriv2 k x`. -/
theorem hasDerivAt_jFun_deriv {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ phiFun k (y ^ (1 / k))) (jFunDeriv2 k x) x := by
  rw [show (fun y : ℝ ↦ phiFun k (y ^ (1 / k))) = phiFun k ∘ fun y : ℝ ↦ y ^ (1 / k) from rfl]
  convert (hasDerivAt_phiFun hk (rpow_inv_mem_Ioo hk hx)).comp x
    (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')) using 1
  have hpow2 : (x ^ (1 / k)) ^ (2 * k - 1) = x * (x ^ (1 / k - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.1.le, show (1 / k) * (2 * k - 1) = 1 + -(1 / k - 1) by
      field_simp [hk.ne']; ring, Real.rpow_add hx.1, Real.rpow_one, Real.rpow_neg hx.1.le]
  rw [jFunDeriv2_def, rpow_inv_k hk hx.1.le, hpow2]
  field_simp [hk.ne', hx.1.ne', (Real.rpow_pos_of_pos hx.1 _).ne']
/-- Algebraic form of `jFunDeriv2 k x` in terms of `x ^ (1 / k)` and its log-odds. -/
theorem jFunDeriv2_eq_paper_formula {k x : ℝ} (hk : 0 < k) (hx : x ∈ Ioo (0 : ℝ) 1) :
    jFunDeriv2 k x = (x ^ ((1 - 2 * k) / k) / (2 * k)) *
      ((1 / k) * (1 + x ^ (1 / k) / (1 - x ^ (1 / k))) +
        (1 / k - 1) * Real.log (x ^ (1 / k) / (1 - x ^ (1 / k)))) := by
  have hu := rpow_inv_mem_Ioo hk hx; have h1u : 1 - x ^ (1 / k) ≠ 0 := (sub_pos.mpr hu.2).ne'
  have hpow : x ^ ((1 - 2 * k) / k) = ((x ^ (1 / k)) ^ (2 * k - 1))⁻¹ := by
    rw [← Real.rpow_mul hx.1.le, ← Real.rpow_neg hx.1.le]; congr 1; field_simp [hk.ne']; ring
  rw [jFunDeriv2_def, wFun_def, hpow,
    show 1 + x ^ (1 / k) / (1 - x ^ (1 / k)) = 1 / (1 - x ^ (1 / k)) by field_simp [h1u]; ring]
  field_simp [hk.ne', h1u, (Real.rpow_pos_of_pos hu.1 _).ne']; ring

/-! ### 2. Critical Threshold `kZero` and `tZero` -/

private theorem strictMonoOn_kCritFun :
    StrictMonoOn (fun k : ℝ ↦ ((k - 1) / k) * Real.log (k - 1)) (Ici 2) := fun a ha b _ hab ↦ by
  have ha2 : 2 ≤ a := mem_Ici.mp ha
  have hfrac : (a - 1) / a < (b - 1) / b := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hlog := Real.log_lt_log (by linarith : (0 : ℝ) < a - 1) (by linarith : a - 1 < b - 1)
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hlog.le (div_nonneg (by linarith) (by linarith)))
    (mul_lt_mul_of_pos_right hfrac (lt_of_le_of_lt (Real.log_nonneg (by linarith)) hlog))
private theorem kCritFun_45_lt : ((4.5 - 1) / 4.5 : ℝ) * Real.log (4.5 - 1) < 1 := by
  have hexp : (2.7 : ℝ) ^ (9 : ℕ) < Real.exp 9 := by
    rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by norm_num)
  have hlog := Real.log_lt_log (by positivity)
    (lt_trans (show ((7 / 2 : ℝ)) ^ (7 : ℕ) < (2.7 : ℝ) ^ (9 : ℕ) by norm_num) hexp)
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; norm_num at *; linarith
private theorem kCritFun_46_gt : (1 : ℝ) < ((4.6 - 1) / 4.6 : ℝ) * Real.log (4.6 - 1) := by
  have hexp : Real.exp 23 < (2.72 : ℝ) ^ (23 : ℕ) := by
    rw [show (23 : ℝ) = (23 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 23)
    (lt_trans hexp (show (2.72 : ℝ) ^ (23 : ℕ) < ((18 / 5 : ℝ)) ^ (18 : ℕ) by norm_num))
  rw [Real.log_exp, Real.log_pow] at hlog; push_cast at hlog; norm_num at *; linarith
private theorem exists_kZero_in_Ioo :
    ∃ k ∈ Ioo (4.5 : ℝ) 4.6, ((k - 1) / k) * Real.log (k - 1) = 1 := by
  obtain ⟨k, hkIcc, hkeq⟩ := intermediate_value_Icc (f := fun k : ℝ ↦ ((k - 1) / k) *
    Real.log (k - 1)) (by norm_num : (4.5 : ℝ) ≤ 4.6) (fun k hk ↦
      (((continuousAt_id.sub continuousAt_const).div continuousAt_id
        (show k ≠ 0 by linarith [hk.1])).mul ((continuousAt_id.sub continuousAt_const).log
        (show k - 1 ≠ 0 by linarith [hk.1]))).continuousWithinAt)
    ⟨kCritFun_45_lt.le, kCritFun_46_gt.le⟩
  exact ⟨k, ⟨lt_of_le_of_ne hkIcc.1 fun h ↦ by subst h; linarith [kCritFun_45_lt],
    lt_of_le_of_ne hkIcc.2 fun h ↦ by subst h; linarith [kCritFun_46_gt]⟩, hkeq⟩
private theorem kCritFun_nonpos_of_le_two {k : ℝ} (hk1 : 1 < k) (hk2 : k ≤ 2) :
    ((k - 1) / k) * Real.log (k - 1) ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) (by linarith))
    (Real.log_nonpos (by linarith) (by linarith))

/-- Critical exponent `k₀ ≈ 4.591121`, unique in `(1, ∞)` solving `((k - 1)/k) log(k - 1) = 1`. -/
noncomputable def kZero : ℝ := Classical.choose exists_kZero_in_Ioo
/-- Tight numerical enclosure `4.5 < kZero < 4.6`. -/
theorem kZero_bounds : (4.5 : ℝ) < kZero ∧ kZero < 4.6 :=
  (Classical.choose_spec exists_kZero_in_Ioo).1
/-- `4 < kZero`. -/
theorem kZero_gt_four : (4 : ℝ) < kZero := by linarith [kZero_bounds.1]
/-- Defining specification of `kZero`. -/
theorem kZero_spec : 1 < kZero ∧ ((kZero - 1) / kZero) * Real.log (kZero - 1) = 1 :=
  ⟨by linarith [kZero_bounds.1], (Classical.choose_spec exists_kZero_in_Ioo).2⟩
/-- Uniqueness of `kZero` in `(1, ∞)`. -/
theorem kZero_unique : ∀ k > 1, ((k - 1) / k) * Real.log (k - 1) = 1 → k = kZero := fun k hk h ↦
  strictMonoOn_kCritFun.injOn (not_lt.mp fun hlt ↦ by
    linarith [kCritFun_nonpos_of_le_two hk hlt.le])
    (by linarith [kZero_bounds.1] : (2 : ℝ) ≤ kZero) (h.trans kZero_spec.2.symm)
private theorem kCritFun_lt_one {k : ℝ} (hk1 : 1 < k) (hk : k < kZero) :
    ((k - 1) / k) * Real.log (k - 1) < 1 :=
  (le_or_gt (2 : ℝ) k).elim (fun hk2 ↦ by
    linarith [strictMonoOn_kCritFun hk2 (by linarith [kZero_bounds.1] : (2 : ℝ) ≤ kZero) hk,
      kZero_spec.2]) fun hk2 ↦ by linarith [kCritFun_nonpos_of_le_two hk1 hk2.le]
private theorem one_lt_kCritFun {k : ℝ} (hk : kZero < k) :
    1 < ((k - 1) / k) * Real.log (k - 1) := by
  linarith [strictMonoOn_kCritFun (by linarith [kZero_bounds.1] : (2 : ℝ) ≤ kZero)
    (by linarith [kZero_bounds.1, hk] : (2 : ℝ) ≤ k) hk, kZero_spec.2]

/-- Critical density `T₀ = ((k₀ - 1) / k₀) ^ k₀ ≈ 0.323727`. -/
noncomputable def tZero : ℝ := ((kZero - 1) / kZero) ^ kZero
/-- Definitional unfolding of `tZero`. -/
theorem tZero_def : tZero = ((kZero - 1) / kZero) ^ kZero := by rfl
/-- `tZero ∈ (0, 1)`. -/
theorem tZero_mem_Ioo : tZero ∈ Ioo (0 : ℝ) 1 := by
  have hk := kZero_spec.1; rw [tZero_def]
  exact ⟨Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _, Real.rpow_lt_one
    (div_nonneg (by linarith) (by linarith)) ((div_lt_one (by linarith)).mpr (by linarith))
    (by linarith)⟩
/-- `(1 / 2) ^ kZero < tZero`. -/
theorem half_pow_kZero_lt_tZero : (1 / 2 : ℝ) ^ kZero < tZero := by
  have hk4 := kZero_gt_four; rw [tZero_def]
  exact Real.rpow_lt_rpow (by norm_num)
    (by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith) (by linarith)

/-! ### 3. Complete Radin–Yin Classification -/

/-- `u` is a global maximizer of `l_{θ, k}` on `[0, 1]`. -/
def IsLMax (θ k u : ℝ) : Prop := u ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (0 : ℝ) 1, lFun θ k v ≤ lFun θ k u
/-- Definitional unfolding of `IsLMax`. -/
theorem isLMax_def (θ k u : ℝ) :
    IsLMax θ k u ↔ u ∈ Icc (0 : ℝ) 1 ∧ ∀ v ∈ Icc (0 : ℝ) 1, lFun θ k v ≤ lFun θ k u := by rfl
/-- Supremum `sup_{u ∈ [0, 1]} l_{θ, k}(u)`. -/
noncomputable def lSup (θ k : ℝ) : ℝ := sSup (lFun θ k '' Icc 0 1)
/-- Definitional unfolding of `lSup`. -/
theorem lSup_def (θ k : ℝ) : lSup θ k = sSup (lFun θ k '' Icc 0 1) := by rfl
/-- Set of global maximizers of `l_{θ, k}` on `[0, 1]`. -/
def lMaximizers (θ k : ℝ) : Set ℝ := {u | IsLMax θ k u}
/-- Definitional unfolding of `lMaximizers`. -/
theorem lMaximizers_def (θ k : ℝ) : lMaximizers θ k = {u | IsLMax θ k u} := by rfl
/-- Membership characterization for `lMaximizers`. -/
@[simp] theorem mem_lMaximizers {θ k u : ℝ} : u ∈ lMaximizers θ k ↔ IsLMax θ k u := by rfl
/-- For `k > 0`, `lFun θ k` attains its global maximum on `[0, 1]`. -/
theorem exists_isLMax {k : ℝ} (hk : 0 < k) (θ : ℝ) : ∃ u, IsLMax θ k u := by
  obtain ⟨u, hu, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_lFun hk θ)
  exact ⟨u, hu, fun _ hv ↦ hm hv⟩
/-- Any global maximizer attains `lSup θ k`. -/
theorem IsLMax.lFun_eq_lSup {θ k u : ℝ} (hu : IsLMax θ k u) : lFun θ k u = lSup θ k := by
  have hub : ∀ y ∈ lFun θ k '' Icc 0 1, y ≤ lFun θ k u := fun _ ⟨_, hv, h⟩ ↦ h ▸ hu.2 _ hv
  rw [lSup_def]
  exact le_antisymm (le_csSup ⟨lFun θ k u, hub⟩ ⟨u, hu.1, rfl⟩) (csSup_le ⟨_, u, hu.1, rfl⟩ hub)
/-- For `k > 0`, `IsLMax θ k u ↔ u ∈ [0, 1] ∧ lFun θ k u = lSup θ k`. -/
theorem isLMax_iff_eq_lSup {θ k u : ℝ} (hk : 0 < k) :
    IsLMax θ k u ↔ u ∈ Icc 0 1 ∧ lFun θ k u = lSup θ k := by
  refine ⟨fun h ↦ ⟨h.1, h.lFun_eq_lSup⟩, fun ⟨hu, heq⟩ ↦ ⟨hu, fun v hv ↦ ?_⟩⟩
  obtain ⟨w, hw⟩ := exists_isLMax hk θ; rw [heq, ← hw.lFun_eq_lSup]; exact hw.2 v hv

private theorem lFun_strictMonoOn {θ k : ℝ} (a b : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo a b, phiFun k u < θ) : StrictMonoOn (lFun θ k) (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc a b) ((continuousOn_lFun hk θ).mono fun _ hx ↦
    ⟨ha.trans hx.1, hx.2.trans hb⟩) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
      rw [(hasDerivAt_lFun_factor hk hxIoo).deriv]
      exact mul_pos (mul_pos hk (Real.rpow_pos_of_pos hxIoo.1 _)) (sub_pos.mpr (h x hx))
private theorem lFun_strictAntiOn {θ k : ℝ} (a b : ℝ) (hk : 0 < k) (ha : 0 ≤ a) (hb : b ≤ 1)
    (h : ∀ u ∈ Ioo a b, θ < phiFun k u) : StrictAntiOn (lFun θ k) (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc a b) ((continuousOn_lFun hk θ).mono fun _ hx ↦
    ⟨ha.trans hx.1, hx.2.trans hb⟩) fun x hx ↦ by
      rw [interior_Icc] at hx
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩
      rw [(hasDerivAt_lFun_factor hk hxIoo).deriv]
      exact mul_neg_of_pos_of_neg (mul_pos hk (Real.rpow_pos_of_pos hxIoo.1 _))
        (sub_neg.mpr (h x hx))
private theorem lFun_lt_of_peak {θ k a c b u : ℝ} (hc : c ∈ Icc a b)
    (hinc : StrictMonoOn (lFun θ k) (Icc a c)) (hdec : StrictAntiOn (lFun θ k) (Icc c b))
    (hu : u ∈ Icc a b) (hne : u ≠ c) : lFun θ k u < lFun θ k c :=
  (lt_or_gt_of_ne hne).elim (fun h ↦ hinc ⟨hu.1, h.le⟩ ⟨hc.1, le_rfl⟩ h)
    fun h ↦ hdec ⟨le_rfl, hc.2⟩ ⟨h.le, hu.2⟩ h
private theorem isLMax_iff_of_strict {θ k u₀ u : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1)
    (hstrict : ∀ v ∈ Icc (0 : ℝ) 1, v ≠ u₀ → lFun θ k v < lFun θ k u₀) :
    IsLMax θ k u ↔ u = u₀ := by
  refine ⟨fun hu ↦ by_contra fun hne ↦ by linarith [hstrict u hu.1 hne, hu.2 u₀ hu₀], ?_⟩
  rintro rfl; exact ⟨hu₀, fun v hv ↦ if h : v = u then h ▸ le_rfl else (hstrict v hv h).le⟩

/-- For `k > 0` and `θ ≥ 0`, every maximizer of `lFun θ k` lies in `[1 / 2, 1)`. -/
theorem isLMax_mem_Ico {θ k u : ℝ} (hk : 0 < k) (hθ : 0 ≤ θ) (hu : IsLMax θ k u) :
    u ∈ Ico (1 / 2 : ℝ) 1 := by
  refine ⟨by_contra fun hlt ↦ ?_, lt_of_le_of_ne hu.1.2 fun h1 ↦ ?_⟩
  · push Not at hlt
    have hpow := Real.rpow_lt_rpow hu.1.1 hlt hk
    have hI := strictAntiOn_bernoulliEntropy ⟨hu.1.1, hlt.le⟩ (by norm_num) hlt
    have := hu.2 (1 / 2) (by norm_num); rw [lFun_def, lFun_def] at this
    nlinarith [mul_le_mul_of_nonneg_left hpow.le hθ]
  · obtain ⟨c, hc1, hc⟩ :=
      mem_nhdsLT_iff_exists_Ioo_subset.mp (tendsto_atTop.mp (tendsto_phiFun_atTop hk) (θ + 1))
    set d := max c (1 / 2); have hd_lt : d < 1 := max_lt hc1 (by norm_num)
    have hdec := lFun_strictAntiOn (θ := θ) d 1 hk (by positivity) le_rfl fun v hv ↦
      lt_of_lt_of_le (by linarith) (hc ⟨lt_of_le_of_lt (le_max_left _ _) hv.1, hv.2⟩)
    rw [h1] at hu
    linarith [hdec ⟨le_rfl, hd_lt.le⟩ ⟨hd_lt.le, le_rfl⟩ hd_lt, hu.2 d ⟨by positivity, hd_lt.le⟩]
/-- For `k > 0` and `θ ≥ 0`, every maximizer of `lFun θ k` satisfies `phiFun k u = θ`. -/
theorem isLMax_phiFun_eq {θ k u : ℝ} (hk : 0 < k) (hθ : 0 ≤ θ) (hu : IsLMax θ k u) :
    phiFun k u = θ := by
  have hIco := isLMax_mem_Ico hk hθ hu
  have huIoo : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hIco.1], hIco.2⟩
  have hloc : IsLocalMax (lFun θ k) u := by
    rw [IsLocalMax, IsMaxFilter]; filter_upwards [Ioo_mem_nhds huIoo.1 huIoo.2] with v hv
    exact hu.2 v (Ioo_subset_Icc_self hv)
  have hsub : θ - phiFun k u = 0 := (mul_eq_zero.mp (hloc.hasDerivAt_eq_zero
    (hasDerivAt_lFun_factor hk huIoo))).resolve_left
    (mul_pos hk (Real.rpow_pos_of_pos huIoo.1 _)).ne'
  linarith
/-- For `k > 0` and `θ > 0`, every maximizer of `lFun θ k` lies in `(1 / 2, 1)`. -/
theorem isLMax_mem_Ioo_of_pos {θ k u : ℝ} (hk : 0 < k) (hθ : 0 < θ) (hu : IsLMax θ k u) :
    u ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hIco := isLMax_mem_Ico hk hθ.le hu
  refine ⟨lt_of_le_of_ne hIco.1 fun h ↦ ?_, hIco.2⟩
  have hphi := isLMax_phiFun_eq hk hθ.le hu; rw [← h, phiFun_half] at hphi; linarith
/-- For `k > 0` and `θ = 0`, `1 / 2` is the unique maximizer of `lFun 0 k` on `[0, 1]`. -/
theorem isLMax_zero_iff {k u : ℝ} (hk : 0 < k) : IsLMax 0 k u ↔ u = 1 / 2 := by
  refine ⟨fun hu ↦ by_contra fun hne ↦ ?_, fun h ↦ ⟨h ▸ by norm_num, fun v hv ↦ ?_⟩⟩
  · have hIco := isLMax_mem_Ico hk le_rfl hu
    linarith [isLMax_phiFun_eq hk le_rfl hu,
      phiFun_pos hk ⟨lt_of_le_of_ne hIco.1 (Ne.symm hne), hIco.2⟩]
  · simp only [h, lFun_def, zero_mul, zero_sub, bernoulliEntropy_half]
    linarith [bernoulliEntropy_ge_half hv]

/-! #### 3a. Subcritical and Critical Regime (`1 ≤ k ≤ kZero`) -/

/-- For `1 ≤ k < kZero`, `wFun k u > 0` for all `u ∈ (0, 1)`. -/
theorem wFun_pos_of_lt_kZero {k u : ℝ} (hk1 : 1 ≤ k) (hk : k < kZero) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < wFun k u := by
  rcases hk1.eq_or_lt with rfl | hk1'
  · rw [wFun_def]; simp [hu.2]
  · have hmin : 0 < wFun k ((k - 1) / k) :=
      wFun_crit hk1' ▸ mul_pos (by linarith) (sub_pos.mpr (kCritFun_lt_one hk1' hk))
    exact if h : u = (k - 1) / k then h ▸ hmin else lt_trans hmin (wFun_crit_lt hk1' hu h)
/-- At `k = kZero`, `wFun kZero ((kZero - 1) / kZero) = 0`. -/
theorem wFun_kZero_crit : wFun kZero ((kZero - 1) / kZero) = 0 := by
  rw [wFun_crit kZero_spec.1, kZero_spec.2, sub_self, mul_zero]
/-- For `1 ≤ k ≤ kZero` and `u ∈ (0, 1)`, `0 ≤ wFun k u`. -/
theorem wFun_nonneg_of_le_kZero {k u : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero)
    (hu : u ∈ Ioo (0 : ℝ) 1) : 0 ≤ wFun k u :=
  hk.eq_or_lt.elim (fun h ↦ by
    subst h; exact if hc : u = (kZero - 1) / kZero then by rw [hc, wFun_kZero_crit]
      else (wFun_kZero_crit ▸ wFun_crit_lt kZero_spec.1 hu hc).le)
    fun hlt ↦ (wFun_pos_of_lt_kZero hk1 hlt hu).le
/-- For `1 ≤ k ≤ kZero`, `phiFun k` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_phiFun_Ioo_of_le_kZero {k : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero) :
    StrictMonoOn (phiFun k) (Ioo 0 1) := by
  have hk0 : 0 < k := by linarith
  rcases hk.eq_or_lt with rfl | hlt
  · set c := (kZero - 1) / kZero; have hspec := kZero_spec.1
    have hc : c ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hL := phiFun_strictMonoOn hk0 (convex_Ioc 0 c)
      (fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hc.2⟩) fun x hx ↦ by
        rw [interior_Ioc] at hx
        exact wFun_kZero_crit ▸ wFun_crit_lt hspec ⟨hx.1, lt_trans hx.2 hc.2⟩ hx.2.ne
    have hR := phiFun_strictMonoOn hk0 (convex_Ico c 1)
      (fun _ hx ↦ ⟨lt_of_lt_of_le hc.1 hx.1, hx.2⟩) fun x hx ↦ by
        rw [interior_Ico] at hx
        exact wFun_kZero_crit ▸ wFun_crit_lt hspec ⟨lt_trans hc.1 hx.1, hx.2⟩ hx.1.ne'
    exact fun x hx y hy hxy ↦
      (le_or_gt y c).elim (fun hyc ↦ hL ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy) fun hcy ↦
        (le_or_gt c x).elim (fun hcx ↦ hR ⟨hcx, hx.2⟩ ⟨hcx.trans hxy.le, hy.2⟩ hxy) fun hxc ↦
          lt_trans (hL ⟨hx.1, hxc.le⟩ ⟨hc.1, le_rfl⟩ hxc) (hR ⟨le_rfl, hc.2⟩ ⟨hcy.le, hy.2⟩ hcy)
  · exact phiFun_strictMonoOn hk0 (convex_Ioo 0 1) subset_rfl fun _ hx ↦
      wFun_pos_of_lt_kZero hk1 hlt (by rwa [interior_Ioo] at hx)
/-- For `1 ≤ k ≤ kZero`, `phiFun k` is strictly increasing on `[1 / 2, 1)`. -/
theorem strictMonoOn_phiFun_of_le_kZero {k : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero) :
    StrictMonoOn (phiFun k) (Ico (1 / 2) 1) :=
  (strictMonoOn_phiFun_Ioo_of_le_kZero hk1 hk).mono fun _ hu ↦ ⟨by linarith [hu.1], hu.2⟩
/-- For `1 ≤ k ≤ kZero` and `u₀ ∈ (0, 1)`, `u₀` uniquely maximizes `lFun (phiFun k u₀) k`. -/
theorem isLMax_iff_eq_of_le_kZero {k u₀ u : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero)
    (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) : IsLMax (phiFun k u₀) k u ↔ u = u₀ :=
  have hk0 : 0 < k := by linarith
  have hmono := strictMonoOn_phiFun_Ioo_of_le_kZero hk1 hk
  isLMax_iff_of_strict (Ioo_subset_Icc_self hu₀) fun v hv hne ↦ lFun_lt_of_peak
    (Ioo_subset_Icc_self hu₀) (lFun_strictMonoOn 0 u₀ hk0 le_rfl hu₀.2.le fun _ h ↦
      hmono ⟨h.1, lt_trans h.2 hu₀.2⟩ hu₀ h.2)
    (lFun_strictAntiOn u₀ 1 hk0 hu₀.1.le le_rfl fun _ h ↦ hmono hu₀ ⟨lt_trans hu₀.1 h.1, h.2⟩ h.1)
    hv hne
/-- For `1 ≤ k ≤ kZero` and `u ∈ [1 / 2, 1)`, `0 ≤ phiFun k u` and `IsLMax (phiFun k u) k u`. -/
theorem forall_exists_theta_isLMax_of_le_kZero {k u : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero)
    (hu : u ∈ Ico (1 / 2 : ℝ) 1) : 0 ≤ phiFun k u ∧ IsLMax (phiFun k u) k u :=
  ⟨phiFun_nonneg (by linarith) hu,
    (isLMax_iff_eq_of_le_kZero hk1 hk ⟨by linarith [hu.1], hu.2⟩).mpr rfl⟩
/-- For `1 ≤ k ≤ kZero` and `0 ≤ θ`, `lFun θ k` has a unique global maximizer on `[0, 1]`. -/
theorem existsUnique_isLMax_of_le_kZero {k θ : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero) (hθ : 0 ≤ θ) :
    ∃! u, IsLMax θ k u := by
  have hk0 : 0 < k := by linarith
  obtain ⟨u, hu⟩ := exists_isLMax hk0 θ; have hIco := isLMax_mem_Ico hk0 hθ hu
  exact ⟨u, hu, fun v hv ↦ (isLMax_iff_eq_of_le_kZero hk1 hk ⟨by linarith [hIco.1], hIco.2⟩).mp
    ((isLMax_phiFun_eq hk0 hθ hu).symm ▸ hv)⟩
/-- For `1 ≤ k ≤ kZero`, `jFun k` is strictly convex on `[0, 1]`. -/
theorem strictConvexOn_jFun_of_le_kZero {k : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero) :
    StrictConvexOn ℝ (Icc 0 1) (jFun k) :=
  have hk0 : 0 < k := by linarith
  StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 1) (continuousOn_jFun hk0)
    fun x hx y hy hxy ↦ by
      rw [interior_Icc] at hx hy
      rw [(hasDerivAt_jFun hk0 hx).deriv, (hasDerivAt_jFun hk0 hy).deriv]
      exact strictMonoOn_phiFun_Ioo_of_le_kZero hk1 hk (rpow_inv_mem_Ioo hk0 hx)
        (rpow_inv_mem_Ioo hk0 hy) (Real.rpow_lt_rpow hx.1.le hxy (one_div_pos.mpr hk0))
/-- For `1 ≤ k ≤ kZero`, `jFun k` is convex on `[0, 1]`. -/
theorem convexOn_jFun_of_le_kZero {k : ℝ} (hk1 : 1 ≤ k) (hk : k ≤ kZero) :
    ConvexOn ℝ (Icc 0 1) (jFun k) := (strictConvexOn_jFun_of_le_kZero hk1 hk).convexOn

/-! #### 3b. Supercritical Regime (`k > kZero`) -/

private theorem hk_gt1 {k : ℝ} (hk : kZero < k) : 1 < k := lt_trans kZero_spec.1 hk
private theorem hk_pos {k : ℝ} (hk : kZero < k) : 0 < k := lt_trans zero_lt_one (hk_gt1 hk)
private theorem crit_mem_Ioo_half_one {k : ℝ} (hk : kZero < k) :
    (k - 1) / k ∈ Ioo (1 / 2 : ℝ) 1 := by
  have hk4 : 4 < k := lt_trans kZero_gt_four hk
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith,
    (div_lt_one (by linarith)).mpr (by linarith)⟩
private theorem wFun_crit_neg {k : ℝ} (hk : kZero < k) : wFun k ((k - 1) / k) < 0 :=
  wFun_crit (hk_gt1 hk) ▸ mul_neg_of_pos_of_neg (hk_pos hk) (sub_neg.mpr (one_lt_kCritFun hk))
private theorem existsUnique_aOne {k : ℝ} (hk : kZero < k) :
    ∃! a, a ∈ Ioo (1 / 2 : ℝ) ((k - 1) / k) ∧ wFun k a = 0 := by
  have hc := crit_mem_Ioo_half_one hk
  obtain ⟨a, haIcc, ha0⟩ := intermediate_value_Icc' hc.1.le ((continuousOn_wFun k).mono fun _ hx ↦
    ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 hc.2⟩)
    (by rw [wFun_half]; exact ⟨(wFun_crit_neg hk).le, by norm_num⟩)
  exact ⟨a, ⟨⟨lt_of_le_of_ne haIcc.1 fun h ↦ by rw [← h, wFun_half] at ha0; norm_num at ha0,
      lt_of_le_of_ne haIcc.2 fun h ↦ by rw [h] at ha0; linarith [wFun_crit_neg hk]⟩, ha0⟩,
    fun b ⟨hb, hb0⟩ ↦ (strictAntiOn_wFun (hk_gt1 hk)).injOn ⟨by linarith [hb.1], hb.2.le⟩
      ⟨by linarith [haIcc.1], haIcc.2⟩ (hb0.trans ha0.symm)⟩
private theorem existsUnique_aTwo {k : ℝ} (hk : kZero < k) :
    ∃! a, a ∈ Ioo ((k - 1) / k) 1 ∧ wFun k a = 0 := by
  have hc := crit_mem_Ioo_half_one hk
  obtain ⟨d, hd, hwd⟩ := exists_gt_of_tendsto_nhdsLT (c := 1) hc.2
    (tendsto_wFun_atTop (hk_gt1 hk).le)
  obtain ⟨a, haIcc, ha0⟩ := intermediate_value_Icc hd.1.le ((continuousOn_wFun k).mono fun _ hx ↦
    ⟨by linarith [hc.1, hx.1], lt_of_le_of_lt hx.2 hd.2⟩) ⟨(wFun_crit_neg hk).le, by linarith⟩
  exact ⟨a, ⟨⟨lt_of_le_of_ne haIcc.1 fun h ↦ by rw [← h] at ha0; linarith [wFun_crit_neg hk],
      lt_of_le_of_lt haIcc.2 hd.2⟩, ha0⟩, fun y ⟨hy, hy0⟩ ↦ (strictMonoOn_wFun (hk_gt1 hk)).injOn
    ⟨hy.1.le, hy.2⟩ ⟨haIcc.1, lt_of_le_of_lt haIcc.2 hd.2⟩ (hy0.trans ha0.symm)⟩

/-- Lower root `a₁(k) ∈ (1 / 2, (k - 1) / k)` of `wFun k` for `k > kZero`. -/
noncomputable def aOne (k : ℝ) : ℝ := by
  classical exact if hk : kZero < k then (existsUnique_aOne hk).choose else 1 / 2
/-- Upper root `a₂(k) ∈ ((k - 1) / k, 1)` of `wFun k` for `k > kZero`. -/
noncomputable def aTwo (k : ℝ) : ℝ := by
  classical exact if hk : kZero < k then (existsUnique_aTwo hk).choose else 1 / 2
/-- For `k > kZero`, `aOne k ∈ (1 / 2, (k - 1) / k)`. -/
theorem aOne_mem_Ioo {k : ℝ} (hk : kZero < k) : aOne k ∈ Ioo (1 / 2 : ℝ) ((k - 1) / k) := by
  rw [aOne]; split_ifs; exact (existsUnique_aOne hk).choose_spec.1.1
/-- For `k > kZero`, `wFun k (aOne k) = 0`. -/
theorem wFun_aOne {k : ℝ} (hk : kZero < k) : wFun k (aOne k) = 0 := by
  rw [aOne]; split_ifs; exact (existsUnique_aOne hk).choose_spec.1.2
/-- For `k > kZero`, `aTwo k ∈ ((k - 1) / k, 1)`. -/
theorem aTwo_mem_Ioo {k : ℝ} (hk : kZero < k) : aTwo k ∈ Ioo ((k - 1) / k) 1 := by
  rw [aTwo]; split_ifs; exact (existsUnique_aTwo hk).choose_spec.1.1
/-- For `k > kZero`, `wFun k (aTwo k) = 0`. -/
theorem wFun_aTwo {k : ℝ} (hk : kZero < k) : wFun k (aTwo k) = 0 := by
  rw [aTwo]; split_ifs; exact (existsUnique_aTwo hk).choose_spec.1.2
/-- For `k > kZero`, `aOne k < aTwo k`. -/
theorem aOne_lt_aTwo {k : ℝ} (hk : kZero < k) : aOne k < aTwo k :=
  lt_trans (aOne_mem_Ioo hk).2 (aTwo_mem_Ioo hk).1
private theorem aOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : aOne k ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [(aOne_mem_Ioo hk).1], lt_trans (aOne_mem_Ioo hk).2 (crit_mem_Ioo_half_one hk).2⟩
private theorem aTwo_mem_Ioo01 {k : ℝ} (hk : kZero < k) : aTwo k ∈ Ioo (0 : ℝ) 1 :=
  ⟨lt_trans (aOne_mem_Ioo01 hk).1 (aOne_lt_aTwo hk), (aTwo_mem_Ioo hk).2⟩
/-- For `k > kZero` and `u ∈ (0, aOne k)`, `wFun k u > 0`. -/
theorem wFun_pos_of_lt_aOne {k u : ℝ} (hk : kZero < k) (hu : u ∈ Ioo (0 : ℝ) (aOne k)) :
    0 < wFun k u :=
  wFun_aOne hk ▸ strictAntiOn_wFun (hk_gt1 hk) ⟨hu.1, hu.2.le.trans (aOne_mem_Ioo hk).2.le⟩
    ⟨by linarith [(aOne_mem_Ioo hk).1], (aOne_mem_Ioo hk).2.le⟩ hu.2
/-- For `k > kZero` and `u ∈ (aOne k, aTwo k)`, `wFun k u < 0`. -/
theorem wFun_neg_of_mem_Ioo {k u : ℝ} (hk : kZero < k) (hu : u ∈ Ioo (aOne k) (aTwo k)) :
    wFun k u < 0 := by
  have ha1 := aOne_mem_Ioo hk; have ha2 := aTwo_mem_Ioo hk
  exact (le_or_gt u ((k - 1) / k)).elim
    (fun hle ↦ wFun_aOne hk ▸ strictAntiOn_wFun (hk_gt1 hk) ⟨by linarith [ha1.1], ha1.2.le⟩
      ⟨by linarith [ha1.1, hu.1], hle⟩ hu.1)
    fun hgt ↦ wFun_aTwo hk ▸ strictMonoOn_wFun (hk_gt1 hk) ⟨hgt.le, lt_trans hu.2 ha2.2⟩
      ⟨ha2.1.le, ha2.2⟩ hu.2
/-- For `k > kZero` and `u ∈ (aTwo k, 1)`, `wFun k u > 0`. -/
theorem wFun_pos_of_gt_aTwo {k u : ℝ} (hk : kZero < k) (hu : u ∈ Ioo (aTwo k) 1) : 0 < wFun k u :=
  wFun_aTwo hk ▸ strictMonoOn_wFun (hk_gt1 hk) ⟨(aTwo_mem_Ioo hk).1.le, (aTwo_mem_Ioo hk).2⟩
    ⟨(aTwo_mem_Ioo hk).1.le.trans hu.1.le, hu.2⟩ hu.1
/-- For `k > kZero`, `phiFun k` is strictly increasing on `(0, aOne k]`. -/
theorem strictMonoOn_phiFun_left {k : ℝ} (hk : kZero < k) :
    StrictMonoOn (phiFun k) (Ioc 0 (aOne k)) :=
  phiFun_strictMonoOn (hk_pos hk) (convex_Ioc _ _)
    (fun _ hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (aOne_mem_Ioo01 hk).2⟩) fun _ hx ↦
      wFun_pos_of_lt_aOne hk (by rwa [interior_Ioc] at hx)
/-- For `k > kZero`, `phiFun k` is strictly decreasing on `[aOne k, aTwo k]`. -/
theorem strictAntiOn_phiFun_mid {k : ℝ} (hk : kZero < k) :
    StrictAntiOn (phiFun k) (Icc (aOne k) (aTwo k)) := by
  have ha1 := aOne_mem_Ioo01 hk; have ha2 := aTwo_mem_Ioo01 hk
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ((continuousOn_phiFun (hk_pos hk)).mono
    fun _ hx ↦ ⟨lt_of_lt_of_le ha1.1 hx.1, lt_of_le_of_lt hx.2 ha2.2⟩) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha1.1 hx.1, lt_trans hx.2 ha2.2⟩
  rw [(hasDerivAt_phiFun (hk_pos hk) hxIoo).deriv]
  exact div_neg_of_neg_of_pos (wFun_neg_of_mem_Ioo hk hx)
    (mul_pos (mul_pos two_pos (hk_pos hk)) (Real.rpow_pos_of_pos hxIoo.1 _))
/-- For `k > kZero`, `phiFun k` is strictly increasing on `[aTwo k, 1)`. -/
theorem strictMonoOn_phiFun_right {k : ℝ} (hk : kZero < k) :
    StrictMonoOn (phiFun k) (Ico (aTwo k) 1) :=
  phiFun_strictMonoOn (hk_pos hk) (convex_Ico _ _)
    (fun _ hx ↦ ⟨lt_of_lt_of_le (aTwo_mem_Ioo01 hk).1 hx.1, hx.2⟩) fun _ hx ↦
      wFun_pos_of_gt_aTwo hk (by rwa [interior_Ico] at hx)

/-- Lower spinodal multiplier `θ_min(k) = phiFun k (aTwo k)`. -/
noncomputable def thetaMin (k : ℝ) : ℝ := phiFun k (aTwo k)
/-- Definitional unfolding of `thetaMin`. -/
theorem thetaMin_def (k : ℝ) : thetaMin k = phiFun k (aTwo k) := by rfl
/-- Upper spinodal multiplier `θ_max(k) = phiFun k (aOne k)`. -/
noncomputable def thetaMax (k : ℝ) : ℝ := phiFun k (aOne k)
/-- Definitional unfolding of `thetaMax`. -/
theorem thetaMax_def (k : ℝ) : thetaMax k = phiFun k (aOne k) := by rfl
/-- For `k > kZero`, `0 < thetaMin k`. -/
theorem thetaMin_pos {k : ℝ} (hk : kZero < k) : 0 < thetaMin k := phiFun_pos (hk_pos hk)
  ⟨lt_trans (crit_mem_Ioo_half_one hk).1 (aTwo_mem_Ioo hk).1, (aTwo_mem_Ioo hk).2⟩
/-- For `k > kZero`, `thetaMin k < thetaMax k`. -/
theorem thetaMin_lt_thetaMax {k : ℝ} (hk : kZero < k) : thetaMin k < thetaMax k :=
  strictAntiOn_phiFun_mid hk ⟨le_rfl, (aOne_lt_aTwo hk).le⟩
    ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ (aOne_lt_aTwo hk)

private theorem existsUnique_uOneBranch {k θ : ℝ} (hk : kZero < k)
    (hθ : θ ∈ Icc 0 (thetaMax k)) : ∃! u, u ∈ Icc (1 / 2) (aOne k) ∧ phiFun k u = θ := by
  obtain ⟨u, hu, hphi⟩ := intermediate_value_Icc (aOne_mem_Ioo hk).1.le
    ((continuousOn_phiFun (hk_pos hk)).mono fun _ hx ↦
      ⟨by linarith [hx.1], lt_of_le_of_lt hx.2 (aOne_mem_Ioo01 hk).2⟩)
    (by rw [phiFun_half, ← thetaMax_def]; exact hθ)
  exact ⟨u, ⟨hu, hphi⟩, fun v ⟨hv, hvphi⟩ ↦ (strictMonoOn_phiFun_left hk).injOn
    ⟨by linarith [hv.1], hv.2⟩ ⟨by linarith [hu.1], hu.2⟩ (hvphi.trans hphi.symm)⟩
private theorem existsUnique_uTwoBranch {k θ : ℝ} (hk : kZero < k) (hθ : thetaMin k ≤ θ) :
    ∃! u, u ∈ Ico (aTwo k) 1 ∧ phiFun k u = θ := by
  have ha2 := aTwo_mem_Ioo01 hk
  obtain ⟨d, hd, hphid⟩ := exists_gt_of_tendsto_nhdsLT (c := θ + 1) ha2.2
    (tendsto_phiFun_atTop (hk_pos hk))
  obtain ⟨u, hu, hphi⟩ := intermediate_value_Icc hd.1.le ((continuousOn_phiFun (hk_pos hk)).mono
    fun _ hx ↦ ⟨lt_of_lt_of_le ha2.1 hx.1, lt_of_le_of_lt hx.2 hd.2⟩)
    ⟨thetaMin_def k ▸ hθ, by linarith⟩
  exact ⟨u, ⟨⟨hu.1, lt_of_le_of_lt hu.2 hd.2⟩, hphi⟩, fun v ⟨hv, hvphi⟩ ↦
    (strictMonoOn_phiFun_right hk).injOn hv ⟨hu.1, lt_of_le_of_lt hu.2 hd.2⟩
      (hvphi.trans hphi.symm)⟩

/-- Lower local-maximizer branch `u₁*(θ, k) ∈ [1 / 2, aOne k]` on `θ ∈ [0, thetaMax k]`. -/
noncomputable def uOneBranch (θ k : ℝ) : ℝ := by
  classical exact if h : kZero < k ∧ θ ∈ Icc 0 (thetaMax k) then
    (existsUnique_uOneBranch h.1 h.2).choose else 1 / 2
/-- Upper local-maximizer branch `u₂*(θ, k) ∈ [aTwo k, 1)` on `θ ∈ [thetaMin k, ∞)`. -/
noncomputable def uTwoBranch (θ k : ℝ) : ℝ := by
  classical exact if h : kZero < k ∧ thetaMin k ≤ θ then
    (existsUnique_uTwoBranch h.1 h.2).choose else 1 / 2
private theorem uOneBranch_spec {k θ : ℝ} (hk : kZero < k) (hθ : θ ∈ Icc 0 (thetaMax k)) :
    (uOneBranch θ k ∈ Icc (1 / 2) (aOne k) ∧ phiFun k (uOneBranch θ k) = θ) ∧
      ∀ y, y ∈ Icc (1 / 2) (aOne k) ∧ phiFun k y = θ → y = uOneBranch θ k := by
  have : kZero < k ∧ θ ∈ Icc 0 (thetaMax k) := ⟨hk, hθ⟩; rw [uOneBranch]; split_ifs
  exact (existsUnique_uOneBranch hk hθ).choose_spec
private theorem uTwoBranch_spec {k θ : ℝ} (hk : kZero < k) (hθ : thetaMin k ≤ θ) :
    (uTwoBranch θ k ∈ Ico (aTwo k) 1 ∧ phiFun k (uTwoBranch θ k) = θ) ∧
      ∀ y, y ∈ Ico (aTwo k) 1 ∧ phiFun k y = θ → y = uTwoBranch θ k := by
  have : kZero < k ∧ thetaMin k ≤ θ := ⟨hk, hθ⟩; rw [uTwoBranch]; split_ifs
  exact (existsUnique_uTwoBranch hk hθ).choose_spec
/-- For `k > kZero` and `θ ∈ [0, thetaMax k]`, `uOneBranch θ k ∈ [1 / 2, aOne k]`. -/
theorem uOneBranch_mem_Icc {k θ : ℝ} (hk : kZero < k) (hθ : θ ∈ Icc 0 (thetaMax k)) :
    uOneBranch θ k ∈ Icc (1 / 2) (aOne k) := (uOneBranch_spec hk hθ).1.1
/-- For `k > kZero` and `θ ∈ [0, thetaMax k]`, `phiFun k (uOneBranch θ k) = θ`. -/
theorem phiFun_uOneBranch {k θ : ℝ} (hk : kZero < k) (hθ : θ ∈ Icc 0 (thetaMax k)) :
    phiFun k (uOneBranch θ k) = θ := (uOneBranch_spec hk hθ).1.2
/-- Left inverse property of `uOneBranch` on `[1 / 2, aOne k]`. -/
theorem uOneBranch_phiFun {k u : ℝ} (hk : kZero < k) (hu : u ∈ Icc (1 / 2) (aOne k)) :
    uOneBranch (phiFun k u) k = u := by
  have hθ : phiFun k u ∈ Icc 0 (thetaMax k) :=
    ⟨phiFun_nonneg (hk_pos hk) ⟨hu.1, lt_of_le_of_lt hu.2 (aOne_mem_Ioo01 hk).2⟩,
      hu.2.eq_or_lt.elim (fun h ↦ by rw [thetaMax_def, h]) fun hlt ↦
        ((strictMonoOn_phiFun_left hk) ⟨by linarith [hu.1], hu.2⟩
          ⟨(aOne_mem_Ioo01 hk).1, le_rfl⟩ hlt).le⟩
  exact ((uOneBranch_spec hk hθ).2 u ⟨hu, rfl⟩).symm
/-- At `θ = 0`, `uOneBranch 0 k = 1 / 2`. -/
theorem uOneBranch_zero {k : ℝ} (hk : kZero < k) : uOneBranch 0 k = 1 / 2 := by
  simpa only [phiFun_half] using uOneBranch_phiFun hk ⟨le_rfl, (aOne_mem_Ioo hk).1.le⟩
/-- At `θ = thetaMax k`, `uOneBranch (thetaMax k) k = aOne k`. -/
theorem uOneBranch_thetaMax {k : ℝ} (hk : kZero < k) : uOneBranch (thetaMax k) k = aOne k := by
  rw [thetaMax_def]; exact uOneBranch_phiFun hk ⟨(aOne_mem_Ioo hk).1.le, le_rfl⟩
/-- `θ ↦ uOneBranch θ k` is strictly increasing on `[0, thetaMax k]`. -/
theorem strictMonoOn_uOneBranch {k : ℝ} (hk : kZero < k) :
    StrictMonoOn (fun θ ↦ uOneBranch θ k) (Icc 0 (thetaMax k)) := fun _ h₁ _ h₂ hlt ↦ by
  have hu₁ := uOneBranch_mem_Icc hk h₁; have hu₂ := uOneBranch_mem_Icc hk h₂
  exact ((strictMonoOn_phiFun_left hk).lt_iff_lt ⟨by linarith [hu₁.1], hu₁.2⟩
    ⟨by linarith [hu₂.1], hu₂.2⟩).mp (by rwa [phiFun_uOneBranch hk h₁, phiFun_uOneBranch hk h₂])
/-- For `k > kZero` and `thetaMin k ≤ θ`, `uTwoBranch θ k ∈ [aTwo k, 1)`. -/
theorem uTwoBranch_mem_Ico {k θ : ℝ} (hk : kZero < k) (hθ : thetaMin k ≤ θ) :
    uTwoBranch θ k ∈ Ico (aTwo k) 1 := (uTwoBranch_spec hk hθ).1.1
/-- For `k > kZero` and `thetaMin k ≤ θ`, `phiFun k (uTwoBranch θ k) = θ`. -/
theorem phiFun_uTwoBranch {k θ : ℝ} (hk : kZero < k) (hθ : thetaMin k ≤ θ) :
    phiFun k (uTwoBranch θ k) = θ := (uTwoBranch_spec hk hθ).1.2
/-- Left inverse property of `uTwoBranch` on `[aTwo k, 1)`. -/
theorem uTwoBranch_phiFun {k u : ℝ} (hk : kZero < k) (hu : u ∈ Ico (aTwo k) 1) :
    uTwoBranch (phiFun k u) k = u := by
  have hθ : thetaMin k ≤ phiFun k u := hu.1.eq_or_lt.elim (fun h ↦ by rw [thetaMin_def, h])
    fun hlt ↦ ((strictMonoOn_phiFun_right hk) ⟨le_rfl, (aTwo_mem_Ioo hk).2⟩ hu hlt).le
  exact ((uTwoBranch_spec hk hθ).2 u ⟨hu, rfl⟩).symm
/-- At `θ = thetaMin k`, `uTwoBranch (thetaMin k) k = aTwo k`. -/
theorem uTwoBranch_thetaMin {k : ℝ} (hk : kZero < k) : uTwoBranch (thetaMin k) k = aTwo k := by
  rw [thetaMin_def]; exact uTwoBranch_phiFun hk ⟨le_rfl, (aTwo_mem_Ioo hk).2⟩
/-- `θ ↦ uTwoBranch θ k` is strictly increasing on `[thetaMin k, ∞)`. -/
theorem strictMonoOn_uTwoBranch {k : ℝ} (hk : kZero < k) :
    StrictMonoOn (fun θ ↦ uTwoBranch θ k) (Ici (thetaMin k)) := fun _ h₁ _ h₂ hlt ↦
  ((strictMonoOn_phiFun_right hk).lt_iff_lt (uTwoBranch_mem_Ico hk h₁)
    (uTwoBranch_mem_Ico hk h₂)).mp (by rwa [phiFun_uTwoBranch hk h₁, phiFun_uTwoBranch hk h₂])

private theorem continuousOn_inv_of_strictMonoOn {f g : ℝ → ℝ} {a b : ℝ} {s t : Set ℝ}
    (hs : s ⊆ Icc a b) (hIoo : Ioo a b ⊆ s) (hf : StrictMonoOn f s)
    (hg : ∀ y ∈ t, g y ∈ s) (hfg : ∀ y ∈ t, f (g y) = y) : ContinuousOn g t := by
  intro y₀ hy₀; rw [ContinuousWithinAt, tendsto_order]
  set x₀ := g y₀; have hx₀s := hg y₀ hy₀; have hx₀ := hs hx₀s
  refine ⟨fun u hu ↦ hx₀.1.eq_or_lt.elim
    (fun h ↦ by filter_upwards [self_mem_nhdsWithin] with y hy; linarith [(hs (hg y hy)).1])
    fun _ ↦ ?_, fun v hv ↦ hx₀.2.eq_or_lt.elim
    (fun h ↦ by filter_upwards [self_mem_nhdsWithin] with y hy; linarith [(hs (hg y hy)).2])
    fun _ ↦ ?_⟩
  · set xL := max ((a + x₀) / 2) ((u + x₀) / 2)
    have hxLs : xL ∈ s := hIoo ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      lt_of_lt_of_le (max_lt (by linarith) (by linarith)) hx₀.2⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds
      (hfg y₀ hy₀ ▸ hf hxLs hx₀s (max_lt (by linarith) (by linarith))))] with y hy hlt
    exact lt_trans (by linarith [le_max_right ((a + x₀) / 2) ((u + x₀) / 2)])
      ((hf.lt_iff_lt hxLs (hg y hy)).mp (by rwa [hfg y hy]))
  · set xR := min ((x₀ + b) / 2) ((x₀ + v) / 2)
    have hxRs : xR ∈ s := hIoo ⟨lt_of_le_of_lt hx₀.1 (lt_min (by linarith) (by linarith)),
      lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (hfg y₀ hy₀ ▸ hf hx₀s hxRs (lt_min (by linarith) (by linarith))))] with y hy hlt
    exact lt_trans ((hf.lt_iff_lt (hg y hy) hxRs).mp (by rwa [hfg y hy]))
      (by linarith [min_le_right ((x₀ + b) / 2) ((x₀ + v) / 2)])
/-- `θ ↦ uOneBranch θ k` is continuous on `[0, thetaMax k]`. -/
theorem continuousOn_uOneBranch {k : ℝ} (hk : kZero < k) :
    ContinuousOn (fun θ ↦ uOneBranch θ k) (Icc 0 (thetaMax k)) :=
  continuousOn_inv_of_strictMonoOn subset_rfl Ioo_subset_Icc_self
    ((strictMonoOn_phiFun_left hk).mono fun _ hx ↦ ⟨by linarith [hx.1], hx.2⟩)
    (fun _ hθ ↦ uOneBranch_mem_Icc hk hθ) (fun _ hθ ↦ phiFun_uOneBranch hk hθ)
/-- `θ ↦ uTwoBranch θ k` is continuous on `[thetaMin k, ∞)`. -/
theorem continuousOn_uTwoBranch {k : ℝ} (hk : kZero < k) :
    ContinuousOn (fun θ ↦ uTwoBranch θ k) (Ici (thetaMin k)) :=
  continuousOn_inv_of_strictMonoOn Ico_subset_Icc_self Ioo_subset_Ico_self
    (strictMonoOn_phiFun_right hk) (fun _ hθ ↦ uTwoBranch_mem_Ico hk hθ)
    (fun _ hθ ↦ phiFun_uTwoBranch hk hθ)

private theorem lFun_lt_uOneBranch_of_ne {k θ u : ℝ} (hk : kZero < k)
    (hθ : θ ∈ Icc 0 (thetaMax k)) (hu : u ∈ Icc 0 (aOne k)) (hne : u ≠ uOneBranch θ k) :
    lFun θ k u < lFun θ k (uOneBranch θ k) := by
  set u₁ := uOneBranch θ k; have hu₁ := uOneBranch_mem_Icc hk hθ
  exact lFun_lt_of_peak ⟨by linarith [hu₁.1], hu₁.2⟩
    (lFun_strictMonoOn 0 u₁ (hk_pos hk) le_rfl (hu₁.2.trans (aOne_mem_Ioo01 hk).2.le)
      fun _ hv ↦ phiFun_uOneBranch hk hθ ▸ strictMonoOn_phiFun_left hk
        ⟨hv.1, hv.2.le.trans hu₁.2⟩ ⟨by linarith [hu₁.1], hu₁.2⟩ hv.2)
    (lFun_strictAntiOn u₁ (aOne k) (hk_pos hk) (by linarith [hu₁.1]) (aOne_mem_Ioo01 hk).2.le
      fun _ hv ↦ phiFun_uOneBranch hk hθ ▸ strictMonoOn_phiFun_left hk
        ⟨by linarith [hu₁.1], hu₁.2⟩ ⟨by linarith [hu₁.1, hv.1], hv.2.le⟩ hv.1) hu hne
private theorem lFun_lt_uTwoBranch_of_ne {k θ u : ℝ} (hk : kZero < k) (hθ : thetaMin k ≤ θ)
    (hu : u ∈ Icc (aTwo k) 1) (hne : u ≠ uTwoBranch θ k) :
    lFun θ k u < lFun θ k (uTwoBranch θ k) := by
  set u₂ := uTwoBranch θ k; have hu₂ := uTwoBranch_mem_Ico hk hθ
  exact lFun_lt_of_peak ⟨hu₂.1, hu₂.2.le⟩
    (lFun_strictMonoOn (aTwo k) u₂ (hk_pos hk) (aTwo_mem_Ioo01 hk).1.le hu₂.2.le fun _ hv ↦
      phiFun_uTwoBranch hk hθ ▸ strictMonoOn_phiFun_right hk ⟨hv.1.le, lt_trans hv.2 hu₂.2⟩
        hu₂ hv.2)
    (lFun_strictAntiOn u₂ 1 (hk_pos hk) ((aTwo_mem_Ioo01 hk).1.le.trans hu₂.1) le_rfl
      fun _ hv ↦ phiFun_uTwoBranch hk hθ ▸
        strictMonoOn_phiFun_right hk hu₂ ⟨hu₂.1.trans hv.1.le, hv.2⟩ hv.1) hu hne
private theorem lFun_strictAntiOn_mid {k θ : ℝ} (hk : kZero < k) (hθ : θ ≤ thetaMin k) :
    StrictAntiOn (lFun θ k) (Icc (aOne k) (aTwo k)) :=
  lFun_strictAntiOn (aOne k) (aTwo k) (hk_pos hk) (aOne_mem_Ioo01 hk).1.le
    (aTwo_mem_Ioo01 hk).2.le fun _ hw ↦ lt_of_le_of_lt hθ (thetaMin_def k ▸
      strictAntiOn_phiFun_mid hk ⟨hw.1.le, hw.2.le⟩ ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ hw.2)
private theorem lFun_strictMonoOn_mid {k θ : ℝ} (hk : kZero < k) (hθ : thetaMax k ≤ θ) :
    StrictMonoOn (lFun θ k) (Icc (aOne k) (aTwo k)) :=
  lFun_strictMonoOn (aOne k) (aTwo k) (hk_pos hk) (aOne_mem_Ioo01 hk).1.le
    (aTwo_mem_Ioo01 hk).2.le fun _ hw ↦ lt_of_lt_of_le (thetaMax_def k ▸
      strictAntiOn_phiFun_mid hk ⟨le_rfl, (aOne_lt_aTwo hk).le⟩ ⟨hw.1.le, hw.2.le⟩ hw.1) hθ
private theorem deltaFun_strictMonoOn {k : ℝ} (hk : kZero < k) :
    StrictMonoOn (fun θ ↦ lFun θ k (uTwoBranch θ k) - lFun θ k (uOneBranch θ k))
      (Icc (thetaMin k) (thetaMax k)) := by
  intro θ₁ h₁ θ₂ h₂ hlt
  have h₁_lo : θ₁ ∈ Icc 0 (thetaMax k) := ⟨(thetaMin_pos hk).le.trans h₁.1, h₁.2⟩
  have h₂_lo : θ₂ ∈ Icc 0 (thetaMax k) := ⟨(thetaMin_pos hk).le.trans h₂.1, h₂.2⟩
  have hu₁' := uOneBranch_mem_Icc hk h₂_lo; have hu₂ := uTwoBranch_mem_Ico hk h₁.1
  have hM1 : lFun θ₁ k (uOneBranch θ₂ k) ≤ lFun θ₁ k (uOneBranch θ₁ k) :=
    if h : uOneBranch θ₂ k = uOneBranch θ₁ k then h ▸ le_rfl
    else (lFun_lt_uOneBranch_of_ne hk h₁_lo ⟨by linarith [hu₁'.1], hu₁'.2⟩ h).le
  have hM2 : lFun θ₂ k (uTwoBranch θ₁ k) ≤ lFun θ₂ k (uTwoBranch θ₂ k) :=
    if h : uTwoBranch θ₁ k = uTwoBranch θ₂ k then h ▸ le_rfl
    else (lFun_lt_uTwoBranch_of_ne hk h₂.1 ⟨hu₂.1, hu₂.2.le⟩ h).le
  have hpow := Real.rpow_lt_rpow (by linarith [hu₁'.1])
    (lt_of_le_of_lt hu₁'.2 (lt_of_lt_of_le (aOne_lt_aTwo hk) hu₂.1)) (hk_pos hk)
  simp only [lFun_def] at hM1 hM2 ⊢; linarith [mul_lt_mul_of_pos_left hpow (sub_pos.mpr hlt)]
private theorem deltaFun_thetaMin_neg {k : ℝ} (hk : kZero < k) :
    lFun (thetaMin k) k (uTwoBranch (thetaMin k) k) <
      lFun (thetaMin k) k (uOneBranch (thetaMin k) k) := by
  have hθ : thetaMin k ∈ Icc 0 (thetaMax k) :=
    ⟨(thetaMin_pos hk).le, (thetaMin_lt_thetaMax hk).le⟩
  rw [uTwoBranch_thetaMin hk]
  exact lt_trans (lFun_strictAntiOn_mid hk le_rfl ⟨le_rfl, (aOne_lt_aTwo hk).le⟩
    ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ (aOne_lt_aTwo hk))
    (lFun_lt_uOneBranch_of_ne hk hθ ⟨(aOne_mem_Ioo01 hk).1.le, le_rfl⟩ (uOneBranch_thetaMax hk ▸
      (strictMonoOn_uOneBranch hk hθ ⟨(thetaMin_pos hk).le.trans (thetaMin_lt_thetaMax hk).le,
        le_rfl⟩ (thetaMin_lt_thetaMax hk)).ne'))
private theorem deltaFun_thetaMax_pos {k : ℝ} (hk : kZero < k) :
    lFun (thetaMax k) k (uOneBranch (thetaMax k) k) <
      lFun (thetaMax k) k (uTwoBranch (thetaMax k) k) := by
  rw [uOneBranch_thetaMax hk]
  exact lt_trans (lFun_strictMonoOn_mid hk le_rfl ⟨le_rfl, (aOne_lt_aTwo hk).le⟩
    ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ (aOne_lt_aTwo hk)) (lFun_lt_uTwoBranch_of_ne hk
    (thetaMin_lt_thetaMax hk).le ⟨le_rfl, (aTwo_mem_Ioo01 hk).2.le⟩ (uTwoBranch_thetaMin hk ▸
      (strictMonoOn_uTwoBranch hk le_rfl (thetaMin_lt_thetaMax hk).le
        (thetaMin_lt_thetaMax hk)).ne))
private theorem existsUnique_thetaHat {k : ℝ} (hk : kZero < k) :
    ∃! θ, θ ∈ Ioo (thetaMin k) (thetaMax k) ∧
      lFun θ k (uOneBranch θ k) = lFun θ k (uTwoBranch θ k) := by
  have hcomp : ∀ u : ℝ → ℝ, ContinuousOn u (Icc (thetaMin k) (thetaMax k)) →
      ContinuousOn (fun θ ↦ lFun θ k (u θ)) (Icc (thetaMin k) (thetaMax k)) := fun u hu ↦
    (funext fun θ ↦ lFun_def θ k (u θ)) ▸ (continuousOn_id.mul (hu.rpow_const fun _ _ ↦
      Or.inr (hk_pos hk).le)).sub (continuous_bernoulliEntropy.comp_continuousOn hu)
  obtain ⟨θ, hθIcc, hΔ0⟩ := intermediate_value_Icc (thetaMin_lt_thetaMax hk).le
    ((hcomp _ ((continuousOn_uTwoBranch hk).mono fun _ h ↦ h.1)).sub (hcomp _
      ((continuousOn_uOneBranch hk).mono fun _ h ↦ ⟨(thetaMin_pos hk).le.trans h.1, h.2⟩)))
    ⟨sub_nonpos.mpr (deltaFun_thetaMin_neg hk).le, sub_nonneg.mpr (deltaFun_thetaMax_pos hk).le⟩
  have heq : lFun θ k (uOneBranch θ k) = lFun θ k (uTwoBranch θ k) := by
    simp only [Pi.sub_apply] at hΔ0; linarith
  exact ⟨θ, ⟨⟨lt_of_le_of_ne hθIcc.1 fun h ↦ by
      rw [← h] at heq; linarith [deltaFun_thetaMin_neg hk],
    lt_of_le_of_ne hθIcc.2 fun h ↦ by
      rw [h] at heq; linarith [deltaFun_thetaMax_pos hk]⟩, heq⟩,
    fun _ ⟨hθ', h'eq⟩ ↦ (deltaFun_strictMonoOn hk).injOn
      (Ioo_subset_Icc_self hθ') hθIcc (by linarith)⟩

/-- Coexistence Lagrange multiplier `θ̂(k) ∈ (thetaMin k, thetaMax k)` for `k > kZero`. -/
noncomputable def thetaHat (k : ℝ) : ℝ := by
  classical exact if hk : kZero < k then (existsUnique_thetaHat hk).choose else 0
/-- For `k > kZero`, `thetaHat k ∈ (thetaMin k, thetaMax k)`. -/
theorem thetaHat_mem_Ioo {k : ℝ} (hk : kZero < k) :
    thetaHat k ∈ Ioo (thetaMin k) (thetaMax k) := by
  rw [thetaHat]; split_ifs; exact (existsUnique_thetaHat hk).choose_spec.1.1
/-- For `k > kZero`, `0 < thetaHat k`. -/
theorem thetaHat_pos {k : ℝ} (hk : kZero < k) : 0 < thetaHat k :=
  lt_trans (thetaMin_pos hk) (thetaHat_mem_Ioo hk).1
/-- At `θ = thetaHat k`, the two local-maximizer branches achieve the same height. -/
theorem lFun_uOneBranch_thetaHat_eq {k : ℝ} (hk : kZero < k) :
    lFun (thetaHat k) k (uOneBranch (thetaHat k) k) =
      lFun (thetaHat k) k (uTwoBranch (thetaHat k) k) := by
  rw [thetaHat]; split_ifs; exact (existsUnique_thetaHat hk).choose_spec.1.2
private theorem thetaHat_mem_lo {k : ℝ} (hk : kZero < k) : thetaHat k ∈ Icc 0 (thetaMax k) :=
  ⟨(thetaHat_pos hk).le, (thetaHat_mem_Ioo hk).2.le⟩
private theorem lFun_lt_max_branches {k θ u : ℝ} (hk : kZero < k)
    (hθ : θ ∈ Ioo (thetaMin k) (thetaMax k)) (hu : u ∈ Icc (0 : ℝ) 1)
    (hne1 : u ≠ uOneBranch θ k) (hne2 : u ≠ uTwoBranch θ k) :
    lFun θ k u < max (lFun θ k (uOneBranch θ k)) (lFun θ k (uTwoBranch θ k)) := by
  have hθ_lo : θ ∈ Icc 0 (thetaMax k) := ⟨(thetaMin_pos hk).le.trans hθ.1.le, hθ.2.le⟩
  rcases le_or_gt u (aOne k) with h1 | h1
  · exact lt_of_lt_of_le (lFun_lt_uOneBranch_of_ne hk hθ_lo ⟨hu.1, h1⟩ hne1) (le_max_left _ _)
  rcases le_or_gt (aTwo k) u with h2 | h2
  · exact lt_of_lt_of_le (lFun_lt_uTwoBranch_of_ne hk hθ.1.le ⟨h2, hu.2⟩ hne2) (le_max_right _ _)
  have ha1 := aOne_mem_Ioo01 hk; have ha2 := aTwo_mem_Ioo01 hk
  obtain ⟨uₘ, huₘ, hphim⟩ := intermediate_value_Icc' (aOne_lt_aTwo hk).le
    ((continuousOn_phiFun (hk_pos hk)).mono fun _ hx ↦
      ⟨lt_of_lt_of_le ha1.1 hx.1, lt_of_le_of_lt hx.2 ha2.2⟩)
    (by rw [← thetaMin_def, ← thetaMax_def]; exact Ioo_subset_Icc_self hθ)
  rcases le_or_gt u uₘ with hum | hum
  · have hne_a1 : aOne k ≠ uOneBranch θ k := uOneBranch_thetaMax hk ▸ (strictMonoOn_uOneBranch hk
      hθ_lo ⟨(thetaMin_pos hk).le.trans (thetaMin_lt_thetaMax hk).le, le_rfl⟩ hθ.2).ne'
    have hdec := lFun_strictAntiOn (θ := θ) (aOne k) uₘ (hk_pos hk) ha1.1.le
      (huₘ.2.trans ha2.2.le) fun _ hv ↦ hphim ▸
        strictAntiOn_phiFun_mid hk ⟨hv.1.le, hv.2.le.trans huₘ.2⟩ huₘ hv.2
    exact lt_of_lt_of_le (lt_trans (hdec ⟨le_rfl, huₘ.1⟩ ⟨h1.le, hum⟩ h1)
      (lFun_lt_uOneBranch_of_ne hk hθ_lo ⟨ha1.1.le, le_rfl⟩ hne_a1)) (le_max_left _ _)
  · have hne_a2 : aTwo k ≠ uTwoBranch θ k :=
      uTwoBranch_thetaMin hk ▸ (strictMonoOn_uTwoBranch hk le_rfl hθ.1.le hθ.1).ne
    have hinc := lFun_strictMonoOn (θ := θ) uₘ (aTwo k) (hk_pos hk) (ha1.1.le.trans huₘ.1)
      ha2.2.le fun _ hv ↦ hphim ▸
        strictAntiOn_phiFun_mid hk huₘ ⟨huₘ.1.trans hv.1.le, hv.2.le⟩ hv.1
    exact lt_of_lt_of_le (lt_trans (hinc ⟨hum.le, h2.le⟩ ⟨huₘ.2, le_rfl⟩ h2)
      (lFun_lt_uTwoBranch_of_ne hk hθ.1.le ⟨le_rfl, ha2.2.le⟩ hne_a2)) (le_max_right _ _)

/-- For `k > kZero` and `0 ≤ θ < thetaHat k`, `uOneBranch θ k` is the unique global maximizer. -/
theorem isLMax_iff_of_lt_thetaHat {k θ u : ℝ} (hk : kZero < k) (hθ0 : 0 ≤ θ)
    (hθ : θ < thetaHat k) : IsLMax θ k u ↔ u = uOneBranch θ k := by
  have hθ_lo : θ ∈ Icc 0 (thetaMax k) := ⟨hθ0, (lt_trans hθ (thetaHat_mem_Ioo hk).2).le⟩
  set u₁ := uOneBranch θ k; have hu₁ := uOneBranch_mem_Icc hk hθ_lo
  have ha1 := aOne_mem_Ioo01 hk; have ha2 := aTwo_mem_Ioo01 hk
  refine isLMax_iff_of_strict ⟨by linarith [hu₁.1], hu₁.2.trans ha1.2.le⟩ fun v hv hne ↦ ?_
  rcases le_or_gt θ (thetaMin k) with hle | hgt
  · rcases le_or_gt v (aOne k) with hv1 | hv1
    · exact lFun_lt_uOneBranch_of_ne hk hθ_lo ⟨hv.1, hv1⟩ hne
    have hle_u1 : lFun θ k (aOne k) ≤ lFun θ k u₁ := if h : aOne k = u₁ then h ▸ le_rfl
      else (lFun_lt_uOneBranch_of_ne hk hθ_lo ⟨ha1.1.le, le_rfl⟩ h).le
    have hdec1 := lFun_strictAntiOn_mid hk hle
    have hdec2 := lFun_strictAntiOn (θ := θ) (aTwo k) 1 (hk_pos hk) ha2.1.le le_rfl fun _ hw ↦
      lt_of_le_of_lt hle (thetaMin_def k ▸
        strictMonoOn_phiFun_right hk ⟨le_rfl, ha2.2⟩ ⟨hw.1.le, hw.2⟩ hw.1)
    exact (le_or_gt v (aTwo k)).elim
      (fun hv2 ↦ lt_of_lt_of_le (hdec1 ⟨le_rfl, (aOne_lt_aTwo hk).le⟩ ⟨hv1.le, hv2⟩ hv1) hle_u1)
      fun hv2 ↦ lt_of_lt_of_le (lt_trans (hdec2 ⟨le_rfl, ha2.2.le⟩ ⟨hv2.le, hv.2⟩ hv2)
        (hdec1 ⟨le_rfl, (aOne_lt_aTwo hk).le⟩ ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ (aOne_lt_aTwo hk)))
        hle_u1
  · have hθIoo : θ ∈ Ioo (thetaMin k) (thetaMax k) := ⟨hgt, lt_trans hθ (thetaHat_mem_Ioo hk).2⟩
    have hΔ : lFun θ k (uTwoBranch θ k) < lFun θ k u₁ := by
      linarith [deltaFun_strictMonoOn hk (Ioo_subset_Icc_self hθIoo)
        (Ioo_subset_Icc_self (thetaHat_mem_Ioo hk)) hθ, lFun_uOneBranch_thetaHat_eq hk]
    exact if h2 : v = uTwoBranch θ k then h2 ▸ hΔ
      else max_eq_left hΔ.le ▸ lFun_lt_max_branches hk hθIoo hv hne h2
/-- For `k > kZero` and `thetaHat k < θ`, `uTwoBranch θ k` is the unique global maximizer. -/
theorem isLMax_iff_of_gt_thetaHat {k θ u : ℝ} (hk : kZero < k) (hθ : thetaHat k < θ) :
    IsLMax θ k u ↔ u = uTwoBranch θ k := by
  have hθ_ge : thetaMin k ≤ θ := (lt_trans (thetaHat_mem_Ioo hk).1 hθ).le
  set u₂ := uTwoBranch θ k; have hu₂ := uTwoBranch_mem_Ico hk hθ_ge
  have ha1 := aOne_mem_Ioo01 hk; have ha2 := aTwo_mem_Ioo01 hk
  refine isLMax_iff_of_strict ⟨ha2.1.le.trans hu₂.1, hu₂.2.le⟩ fun v hv hne ↦ ?_
  rcases le_or_gt (thetaMax k) θ with hge | hlt
  · rcases le_or_gt (aTwo k) v with hv2 | hv2
    · exact lFun_lt_uTwoBranch_of_ne hk hθ_ge ⟨hv2, hv.2⟩ hne
    have hle_u2 : lFun θ k (aTwo k) ≤ lFun θ k u₂ := if h : aTwo k = u₂ then h ▸ le_rfl
      else (lFun_lt_uTwoBranch_of_ne hk hθ_ge ⟨le_rfl, ha2.2.le⟩ h).le
    have hinc1 := lFun_strictMonoOn (θ := θ) 0 (aOne k) (hk_pos hk) le_rfl ha1.2.le fun _ hw ↦
      lt_of_lt_of_le (thetaMax_def k ▸ strictMonoOn_phiFun_left hk ⟨hw.1, hw.2.le⟩
        ⟨ha1.1, le_rfl⟩ hw.2) hge
    have hinc2 := lFun_strictMonoOn_mid hk hge
    exact (le_or_gt v (aOne k)).elim
      (fun hv1 ↦ lt_of_lt_of_le (lt_of_le_of_lt (hv1.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
        fun hvlt ↦ (hinc1 ⟨hv.1, hvlt.le⟩ ⟨ha1.1.le, le_rfl⟩ hvlt).le)
        (hinc2 ⟨le_rfl, (aOne_lt_aTwo hk).le⟩ ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ (aOne_lt_aTwo hk)))
        hle_u2)
      fun hv1 ↦ lt_of_lt_of_le (hinc2 ⟨hv1.le, hv2.le⟩ ⟨(aOne_lt_aTwo hk).le, le_rfl⟩ hv2) hle_u2
  · have hθIoo : θ ∈ Ioo (thetaMin k) (thetaMax k) := ⟨lt_trans (thetaHat_mem_Ioo hk).1 hθ, hlt⟩
    have hΔ : lFun θ k (uOneBranch θ k) < lFun θ k u₂ := by
      linarith [deltaFun_strictMonoOn hk (Ioo_subset_Icc_self (thetaHat_mem_Ioo hk))
        (Ioo_subset_Icc_self hθIoo) hθ, lFun_uOneBranch_thetaHat_eq hk]
    exact if h1 : v = uOneBranch θ k then h1 ▸ hΔ
      else max_eq_right hΔ.le ▸ lFun_lt_max_branches hk hθIoo hv h1 hne
/-- At `θ = thetaHat k`, the maximizers are `uOneBranch (thetaHat k) k` and
`uTwoBranch (thetaHat k) k`. -/
theorem isLMax_iff_of_eq_thetaHat {k u : ℝ} (hk : kZero < k) :
    IsLMax (thetaHat k) k u ↔
      u = uOneBranch (thetaHat k) k ∨ u = uTwoBranch (thetaHat k) k := by
  have hθIoo := thetaHat_mem_Ioo hk; have heq := lFun_uOneBranch_thetaHat_eq hk
  set u₁ := uOneBranch (thetaHat k) k; set u₂ := uTwoBranch (thetaHat k) k
  have hu₁ := uOneBranch_mem_Icc hk (thetaHat_mem_lo hk)
  have hu₂ := uTwoBranch_mem_Ico hk hθIoo.1.le
  have hu₁Icc : u₁ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu₁.1], hu₁.2.trans (aOne_mem_Ioo01 hk).2.le⟩
  have hu₂Icc : u₂ ∈ Icc (0 : ℝ) 1 := ⟨(aTwo_mem_Ioo01 hk).1.le.trans hu₂.1, hu₂.2.le⟩
  refine ⟨fun hu ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · push Not at hne; have hlt := lFun_lt_max_branches hk hθIoo hu.1 hne.1 hne.2
    rw [heq, max_self] at hlt; linarith [hu.2 u₂ hu₂Icc]
  · have hbound : ∀ v ∈ Icc (0 : ℝ) 1, lFun (thetaHat k) k v ≤ lFun (thetaHat k) k u₁ :=
      fun v hv ↦ if h1 : v = u₁ then h1 ▸ le_rfl else if h2 : v = u₂ then h2 ▸ heq.ge else
        le_of_lt (by have h := lFun_lt_max_branches hk hθIoo hv h1 h2; rwa [← heq, max_self] at h)
    exact h.elim (fun h1 ↦ h1 ▸ ⟨hu₁Icc, hbound⟩)
      fun h2 ↦ h2 ▸ ⟨hu₂Icc, fun v hv ↦ (hbound v hv).trans heq.le⟩

/-- Lower coexistence edge density `q₁(k) = uOneBranch (thetaHat k) k`. -/
noncomputable def qOne (k : ℝ) : ℝ := uOneBranch (thetaHat k) k
/-- Definitional unfolding of `qOne`. -/
theorem qOne_def (k : ℝ) : qOne k = uOneBranch (thetaHat k) k := by rfl
/-- Upper coexistence edge density `q₂(k) = uTwoBranch (thetaHat k) k`. -/
noncomputable def qTwo (k : ℝ) : ℝ := uTwoBranch (thetaHat k) k
/-- Definitional unfolding of `qTwo`. -/
theorem qTwo_def (k : ℝ) : qTwo k = uTwoBranch (thetaHat k) k := by rfl
/-- Lower coexistence subgraph density `T₁(k) = q₁(k)^k`. -/
noncomputable def tOne (k : ℝ) : ℝ := (qOne k) ^ k
/-- Definitional unfolding of `tOne`. -/
theorem tOne_def (k : ℝ) : tOne k = (qOne k) ^ k := by rfl
/-- Upper coexistence subgraph density `T₂(k) = q₂(k)^k`. -/
noncomputable def tTwo (k : ℝ) : ℝ := (qTwo k) ^ k
/-- Definitional unfolding of `tTwo`. -/
theorem tTwo_def (k : ℝ) : tTwo k = (qTwo k) ^ k := by rfl
/-- Strict chain `1 / 2 < qOne k < aOne k < (k - 1) / k < aTwo k < qTwo k < 1` for `k > kZero`. -/
theorem qOne_qTwo_chain {k : ℝ} (hk : kZero < k) :
    1 / 2 < qOne k ∧ qOne k < aOne k ∧ aOne k < (k - 1) / k ∧
      (k - 1) / k < aTwo k ∧ aTwo k < qTwo k ∧ qTwo k < 1 := by
  have hθ := thetaHat_mem_Ioo hk; have hθ_lo := thetaHat_mem_lo hk
  exact ⟨qOne_def k ▸ uOneBranch_zero hk ▸ strictMonoOn_uOneBranch hk
      ⟨le_rfl, (thetaHat_pos hk).le.trans hθ.2.le⟩ hθ_lo (thetaHat_pos hk),
    qOne_def k ▸ uOneBranch_thetaMax hk ▸ strictMonoOn_uOneBranch hk hθ_lo
      ⟨(thetaHat_pos hk).le.trans hθ.2.le, le_rfl⟩ hθ.2,
    (aOne_mem_Ioo hk).2, (aTwo_mem_Ioo hk).1,
    qTwo_def k ▸ uTwoBranch_thetaMin hk ▸ strictMonoOn_uTwoBranch hk le_rfl hθ.1.le hθ.1,
    (uTwoBranch_mem_Ico hk hθ.1.le).2⟩
private theorem qOne_mem_Ioo01 {k : ℝ} (hk : kZero < k) : qOne k ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [(qOne_qTwo_chain hk).1], lt_trans (qOne_qTwo_chain hk).2.1 (aOne_mem_Ioo01 hk).2⟩
private theorem qTwo_pos {k : ℝ} (hk : kZero < k) : 0 < qTwo k :=
  lt_trans (aTwo_mem_Ioo01 hk).1 (qOne_qTwo_chain hk).2.2.2.2.1
/-- For `k > kZero`, `(1 / 2) ^ k < tOne k < tTwo k < 1`. -/
theorem tOne_tTwo_chain {k : ℝ} (hk : kZero < k) :
    (1 / 2 : ℝ) ^ k < tOne k ∧ tOne k < tTwo k ∧ tTwo k < 1 := by
  obtain ⟨h1, _, _, _, h5, h6⟩ := qOne_qTwo_chain hk; rw [tOne_def, tTwo_def]
  exact ⟨Real.rpow_lt_rpow (by norm_num) h1 (hk_pos hk),
    Real.rpow_lt_rpow (by linarith) (by linarith) (hk_pos hk),
    Real.rpow_lt_one (by linarith) h6 (hk_pos hk)⟩
private theorem tOne_pos {k : ℝ} (hk : kZero < k) : 0 < tOne k :=
  lt_trans (Real.rpow_pos_of_pos (by norm_num) k) (tOne_tTwo_chain hk).1
/-- For `k > kZero`, `(tOne k) ^ (1 / k) = qOne k`. -/
theorem tOne_rpow_inv {k : ℝ} (hk : kZero < k) : (tOne k) ^ (1 / k) = qOne k :=
  rpow_k_inv (hk_pos hk) (qOne_mem_Ioo01 hk).1.le
/-- For `k > kZero`, `(tTwo k) ^ (1 / k) = qTwo k`. -/
theorem tTwo_rpow_inv {k : ℝ} (hk : kZero < k) : (tTwo k) ^ (1 / k) = qTwo k :=
  rpow_k_inv (hk_pos hk) (qTwo_pos hk).le
/-- For `k > kZero`, `jFun k` has derivative `thetaHat k` at `tOne k`. -/
theorem jFun_deriv_tOne {k : ℝ} (hk : kZero < k) : HasDerivAt (jFun k) (thetaHat k) (tOne k) := by
  have h := hasDerivAt_jFun (hk_pos hk) ⟨tOne_pos hk, (tOne_tTwo_chain hk).2.1.trans
    (tOne_tTwo_chain hk).2.2⟩
  rwa [tOne_rpow_inv hk, qOne_def, phiFun_uOneBranch hk (thetaHat_mem_lo hk)] at h
/-- For `k > kZero`, `jFun k` has derivative `thetaHat k` at `tTwo k`. -/
theorem jFun_deriv_tTwo {k : ℝ} (hk : kZero < k) : HasDerivAt (jFun k) (thetaHat k) (tTwo k) := by
  have h := hasDerivAt_jFun (hk_pos hk) ⟨(tOne_pos hk).trans (tOne_tTwo_chain hk).2.1,
    (tOne_tTwo_chain hk).2.2⟩
  rwa [tTwo_rpow_inv hk, qTwo_def, phiFun_uTwoBranch hk (thetaHat_mem_Ioo hk).1.le] at h
/-- For `k > kZero`, `0 < jFunDeriv2 k (tOne k)`. -/
theorem jFun_deriv2_tOne_pos {k : ℝ} (hk : kZero < k) : 0 < jFunDeriv2 k (tOne k) :=
  jFunDeriv2_def k (tOne k) ▸ tOne_rpow_inv hk ▸
    div_pos (wFun_pos_of_lt_aOne hk ⟨(qOne_mem_Ioo01 hk).1, (qOne_qTwo_chain hk).2.1⟩)
      (mul_pos (mul_pos two_pos (sq_pos_of_pos (hk_pos hk)))
        (Real.rpow_pos_of_pos (qOne_mem_Ioo01 hk).1 _))
/-- For `k > kZero`, `0 < jFunDeriv2 k (tTwo k)`. -/
theorem jFun_deriv2_tTwo_pos {k : ℝ} (hk : kZero < k) : 0 < jFunDeriv2 k (tTwo k) :=
  jFunDeriv2_def k (tTwo k) ▸ tTwo_rpow_inv hk ▸
    div_pos (wFun_pos_of_gt_aTwo hk ⟨(qOne_qTwo_chain hk).2.2.2.2.1,
        (qOne_qTwo_chain hk).2.2.2.2.2⟩)
      (mul_pos (mul_pos two_pos (sq_pos_of_pos (hk_pos hk)))
        (Real.rpow_pos_of_pos (qTwo_pos hk) _))
/-- Common-tangent identity at `tOne k` and `tTwo k` for `k > kZero`. -/
theorem jFun_common_tangent {k : ℝ} (hk : kZero < k) :
    thetaHat k * tOne k - jFun k (tOne k) = thetaHat k * tTwo k - jFun k (tTwo k) := by
  have heq := lFun_uOneBranch_thetaHat_eq hk
  rw [lFun_def, lFun_def, ← qOne_def, ← qTwo_def] at heq
  rwa [tOne_def, tTwo_def, jFun_rpow (hk_pos hk) (qOne_mem_Ioo01 hk).1.le,
    jFun_rpow (hk_pos hk) (qTwo_pos hk).le]

end Papers.arxiv_2107_04351
