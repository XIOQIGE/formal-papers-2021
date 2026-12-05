module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David A. Levin, Chandan Tankala, "Fast
   mixing of a randomized shift-register Markov chain", arXiv:2109.05387,
   https://arxiv.org/abs/2109.05387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MixingCutoff.Basic
public import PaperLib.Probability.MixingCutoff.ContinuousChain
public import PaperLib.Probability.MixingCutoff.ExpanderCutoff
public import Papers.arxiv_2109_05387.MiddleChain

import Papers.arxiv_2109_05387.LowerBound
import Papers.arxiv_2109_05387.UpperBound

/-!
# Cutoff, Mixing-Time Asymptotics, and Concrete Instantiation for the Shift-Register Chain

Aldous–Diaconis cut-off at scale $n$, explicit upper and pre-cut-off lower bounds on total-variation
mixing times, asymptotic equivalence $t_{\mathrm{mix}}^{(n)}(\varepsilon) / n \to 1$,
super-$\sqrt{n}$ and $O(n^{1 / 2 + \delta})$ window cut-off (centered both at $n$ and at the
standard strict mixing time $t_{\mathrm{mix}}^{(n)}$), and a concrete joint instantiation of $Q_1$
and $Q_2$ on the $1024$-state hypercube $(\mathbb{Z}/2\mathbb{Z})^{10}$.

## Main declarations

* `hasCutoff_shiftRegisterTvProfile`: Aldous–Diaconis cut-off (`HasCutoff`) for
  `shiftRegisterTvProfile` at scale `n`.
* `Papers.arxiv_2109_05387.mixingTime_shiftRegisterChain_eq_profileMixingTime`,
  `Papers.arxiv_2109_05387.strictMixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.stdStrictMixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.mixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.sub_const_mul_sqrt_le_stdStrictMixingTime_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.eventually_lt_mixingTime_shiftRegisterChain_sub_floor_rpow`,
  `eventually_lt_strictMixingTime_shiftRegisterChain_sub_floor_rpow`: bridge to
  `profileMixingTime`, explicit `n + 1` upper bounds, quantitative `n - O(√n)` lower bound on
  `stdStrictMixingTime`, and pre-cut-off `n - ⌊n ^ α⌋₊` mixing-time lower bounds.
* `Papers.arxiv_2109_05387.tendsto_mixingTime_shiftRegisterChain_div`,
  `Papers.arxiv_2109_05387.tendsto_strictMixingTime_shiftRegisterChain_div`,
  `Papers.arxiv_2109_05387.tendsto_stdStrictMixingTime_shiftRegisterChain_div`: asymptotic limits
  $t_{\mathrm{mix}}^{(n)}(\varepsilon) / n \to 1$ for every $0 < \varepsilon < 1$ and for the
  standard $1 / 4$ threshold.
* `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_of_div_sqrt_atTop`,
  `hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_of_div_sqrt_atTop`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_floor_rpow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_floor_rpow`:
  window cut-off (`HasWindowCutoff`) for general super-$\sqrt{n}$ windows and for
  `⌊n ^ (1 / 2 + δ)⌋₊` ($0 < \delta < 1 / 2$) centered at `n` and at `stdStrictMixingTime`.
* `Papers.arxiv_2109_05387.shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.shiftRegisterCutoffWindow_le_rpow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_stdStrictMixingTime_shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.shiftRegisterChain_main_cutoff`: explicit window witness bounded by
  $n^{1 / 2 + \delta}$ for all $\delta > 0$ and complete synthesis of upper bound, pre-cut-off lower
  bound, cut-off, and window cut-off.
* `shiftRegisterChain_and_middleChain_dim_ten`: concrete joint instantiation of
  `shiftRegisterChain 10` and `middleShiftRegisterChain 5` on `Fin 10 → ZMod 2`.

## Source correspondence

`hypercube_revised.tex`:
* Abstract (lines 49–58) and `\label{section:1}` (lines 67–74, 121–136):
  `Papers.arxiv_2109_05387.hasCutoff_shiftRegisterTvProfile`,
  `Papers.arxiv_2109_05387.mixingTime_shiftRegisterChain_eq_profileMixingTime`,
  `Papers.arxiv_2109_05387.tendsto_mixingTime_shiftRegisterChain_div`,
  `Papers.arxiv_2109_05387.tendsto_strictMixingTime_shiftRegisterChain_div`,
  `Papers.arxiv_2109_05387.tendsto_stdStrictMixingTime_shiftRegisterChain_div`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_of_div_sqrt_atTop`,
  `hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_of_div_sqrt_atTop`.
* `\label{thm:main}` (lines 164–178):
  `Papers.arxiv_2109_05387.strictMixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.stdStrictMixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.mixingTime_shiftRegisterChain_le_succ`,
  `Papers.arxiv_2109_05387.sub_const_mul_sqrt_le_stdStrictMixingTime_shiftRegisterChain`,
  `Papers.arxiv_2109_05387.eventually_lt_mixingTime_shiftRegisterChain_sub_floor_rpow`,
  `Papers.arxiv_2109_05387.eventually_lt_strictMixingTime_shiftRegisterChain_sub_floor_rpow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_floor_rpow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_floor_rpow`,
  `Papers.arxiv_2109_05387.shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.shiftRegisterCutoffWindow_le_rpow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_shiftRegisterTvProfile_shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.hasWindowCutoff_stdStrictMixingTime_shiftRegisterCutoffWindow`,
  `Papers.arxiv_2109_05387.shiftRegisterChain_main_cutoff`.
* `\label{t2}` (lines 1068–1071): `shiftRegisterChain_and_middleChain_dim_ten`.

## Formalization notes

All results in this module formalize the cut-off and asymptotics statements directly under standard
Lean axioms.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2109_05387

/-! ### 1. Aldous–Diaconis cut-off at scale `n` -/

section CutoffAtScaleN

private lemma tendsto_two_div_natCast : Tendsto (fun n : ℕ ↦ 2 / (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma tendsto_shiftRegisterTvProfile_of_eventually_succ_le {s : ℕ → ℕ}
    (hs : ∀ᶠ n in atTop, n + 1 ≤ s n) :
    Tendsto (fun n ↦ shiftRegisterTvProfile n (s n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_two_div_natCast
    (Eventually.of_forall fun n ↦ shiftRegisterTvProfile_nonneg n (s n)) ?_
  filter_upwards [eventually_ge_atTop 1, hs] with n hn hle
  exact (antitone_shiftRegisterTvProfile n hle).trans (shiftRegisterTvProfile_succ_le hn)

/-- The worst-case total-variation profile `shiftRegisterTvProfile` exhibits Aldous–Diaconis cut-off
at scale `n`. -/
theorem hasCutoff_shiftRegisterTvProfile :
    HasCutoff shiftRegisterTvProfile (fun n ↦ (n : ℝ)) := by
  rw [hasCutoff_iff]
  refine ⟨tendsto_natCast_atTop_atTop, fun ε hε0 _ ↦ ?_, fun ε hε0 hε1 ↦ ?_⟩
  · refine tendsto_shiftRegisterTvProfile_of_eventually_succ_le ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε)] with n hn
    refine Nat.le_floor ?_
    have hmul : 1 ≤ ε * (n : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hn hε0.le
      rwa [mul_one_div_cancel hε0.ne'] at h
    push_cast
    linarith
  · have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    refine tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop (Eventually.of_forall fun n ↦ ?_) ?_
    · exact Nat.cast_le.mp ((Nat.floor_le (mul_nonneg h1ε.le (Nat.cast_nonneg n))).trans
        (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
    · have hsqrt : Tendsto (fun n : ℕ ↦ ε * √(n : ℝ)) atTop atTop := by
        simp_rw [Real.sqrt_eq_rpow]
        exact ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          tendsto_natCast_atTop_atTop).const_mul_atTop hε0
      refine tendsto_atTop_mono' atTop ?_ hsqrt
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hsqrt0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn0
      have hfl : (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) ≤ (1 - ε) * (n : ℝ) :=
        Nat.floor_le (mul_nonneg h1ε.le hn0.le)
      rw [le_div_iff₀ hsqrt0, mul_assoc, Real.mul_self_sqrt hn0.le]
      linarith

end CutoffAtScaleN

/-! ### 2. Explicit mixing-time bounds and `t_mix(ε) / n → 1` asymptotics -/

section MixingTimeBoundsAndAsymptotics

/-- For every dimension `n` and threshold `ε`, the total-variation mixing time of
`shiftRegisterChain n` equals `profileMixingTime (shiftRegisterTvProfile n) ε`. -/
theorem mixingTime_shiftRegisterChain_eq_profileMixingTime (n : ℕ) (ε : ℝ) :
    (shiftRegisterChain n).mixingTime (uniformDist (Fin n → ZMod 2)) ε =
      profileMixingTime (shiftRegisterTvProfile n) ε := by
  rw [Matrix.mixingTime_def, profileMixingTime_def]
  simp_rw [shiftRegisterTvProfile_def]

/-- For `0 < n` and `2 / n < ε`, the strict `ε`-mixing time of `shiftRegisterChain n` with respect
to `uniformDist (Fin n → ZMod 2)` is at most `n + 1`. -/
theorem strictMixingTime_shiftRegisterChain_le_succ {n : ℕ} {ε : ℝ} (hn : 0 < n)
    (hε : 2 / (n : ℝ) < ε) :
    strictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) ε ≤ n + 1 :=
  strictMixingTime_le_of_lt <|
    ((shiftRegisterTvProfile_def n (n + 1)).symm.trans_le (shiftRegisterTvProfile_succ_le hn))
      |>.trans_lt hε

/-- For `9 ≤ n`, the standard `1 / 4`-threshold strict mixing time of `shiftRegisterChain n` is at
most `n + 1`. -/
theorem stdStrictMixingTime_shiftRegisterChain_le_succ {n : ℕ} (hn : 9 ≤ n) :
    stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) ≤ n + 1 := by
  rw [stdStrictMixingTime_def]
  refine strictMixingTime_shiftRegisterChain_le_succ (by omega) ?_
  have hn9 : (9 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- For `0 < n` and `2 / n ≤ ε`, the `ε`-mixing time of `shiftRegisterChain n` with respect to
`uniformDist (Fin n → ZMod 2)` is at most `n + 1`. -/
theorem mixingTime_shiftRegisterChain_le_succ {n : ℕ} {ε : ℝ} (hn : 0 < n)
    (hε : 2 / (n : ℝ) ≤ ε) :
    (shiftRegisterChain n).mixingTime (uniformDist (Fin n → ZMod 2)) ε ≤ n + 1 := by
  rw [mixingTime_shiftRegisterChain_eq_profileMixingTime]
  exact profileMixingTime_le_of_le ((shiftRegisterTvProfile_succ_le hn).trans hε)

/-- Quantitative `n - O(√n)` lower bound on the standard `1 / 4`-threshold strict mixing time of
`shiftRegisterChain n` for every dimension `n : ℕ`. -/
theorem sub_const_mul_sqrt_le_stdStrictMixingTime_shiftRegisterChain (n : ℕ) :
    (n : ℝ) - 12 * Real.exp 1 * √(n : ℝ) ≤
      (stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) : ℝ) := by
  set t : ℕ := stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2))
  by_contra! hlt
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hsqrt_nn : 0 ≤ √(n : ℝ) := Real.sqrt_nonneg (n : ℝ)
  have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have ht_nn : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h24 : 24 * √(n : ℝ) ≤ 12 * Real.exp 1 * √(n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hsqrt_nn
  have hn_gt : (576 : ℝ) < n := by nlinarith
  have hn9 : 9 ≤ n := by
    have : 576 < n := Nat.cast_lt.mp hn_gt
    omega
  have ht_lt_n : (t : ℝ) < n := by
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * Real.exp 1) hsqrt_nn]
  have htn : t ≤ n := Nat.cast_le.mp ht_lt_n.le
  have hat : (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) (n + 1) < 1 / 4 := by
    rw [← shiftRegisterTvProfile_def]
    refine (shiftRegisterTvProfile_succ_le (by omega)).trans_lt ?_
    have hn9r : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have ht_tv : shiftRegisterTvProfile n t < 1 / 4 := by
    rw [shiftRegisterTvProfile_def]
    simpa only [t, stdStrictMixingTime_def] using
      apply_strictMixingTime_lt ⟨n + 1, hat⟩
  set δ : ℝ := ((n : ℝ) - t) / (2 * Real.exp 1 * √(n : ℝ)) - 2
  have hden_pos : 0 < 2 * Real.exp 1 * √(n : ℝ) := by
    have hn0 : (0 : ℝ) < n := by linarith
    positivity
  have hδ4 : 4 < δ := by
    dsimp [δ]
    have hdiv : 6 < ((n : ℝ) - t) / (2 * Real.exp 1 * √(n : ℝ)) := by
      rw [lt_div_iff₀ hden_pos]
      linarith
    linarith
  have hδ_sq : 4 / δ ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hcheb := (le_tvDistVec_shiftRegisterChain_pow_zero (by omega : 2 ≤ n) htn
    (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < δ)).trans
    (tvDistVec_pow_le_shiftRegisterTvProfile t 0)
  change 1 - 1 / (4 * (2 : ℝ) ^ 2) - 4 / δ ^ 2 ≤ shiftRegisterTvProfile n t at hcheb
  norm_num at hcheb
  linarith

/-- Pre-cut-off mixing-time lower bound: for `1 / 2 < α < 1` and `0 < ε < 1`, eventually
`n - ⌊n ^ α⌋₊` is strictly smaller than the `ε`-mixing time of `shiftRegisterChain n`. -/
theorem eventually_lt_mixingTime_shiftRegisterChain_sub_floor_rpow {α ε : ℝ} (hα : 1 / 2 < α)
    (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      n - ⌊(n : ℝ) ^ α⌋₊ < (shiftRegisterChain n).mixingTime (uniformDist (Fin n → ZMod 2)) ε := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_two_div_natCast.eventually (Iio_mem_nhds hε0),
    (tendsto_shiftRegisterTvProfile_sub_floor_rpow hα hα1).eventually (Ioi_mem_nhds hε1)] with
    n hn hup hlo
  rw [mixingTime_shiftRegisterChain_eq_profileMixingTime]
  exact lt_profileMixingTime_of_lt (antitone_shiftRegisterTvProfile n)
    ⟨n + 1, (shiftRegisterTvProfile_succ_le hn).trans hup.le⟩ hlo

/-- Pre-cut-off strict mixing-time lower bound: for `1 / 2 < α < 1` and `0 < ε < 1`, eventually
`n - ⌊n ^ α⌋₊` is strictly smaller than the strict `ε`-mixing time of `shiftRegisterChain n`. -/
theorem eventually_lt_strictMixingTime_shiftRegisterChain_sub_floor_rpow {α ε : ℝ}
    (hα : 1 / 2 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n : ℕ in atTop,
      n - ⌊(n : ℝ) ^ α⌋₊ <
        strictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) ε := by
  filter_upwards [eventually_ge_atTop 1,
    tendsto_two_div_natCast.eventually (Iio_mem_nhds hε0),
    eventually_lt_mixingTime_shiftRegisterChain_sub_floor_rpow hα hα1 hε0 hε1] with n hn hup hlt
  have hat : (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) (n + 1) < ε := by
    rw [← shiftRegisterTvProfile_def]
    exact (shiftRegisterTvProfile_succ_le hn).trans_lt hup
  exact hlt.trans_le (mixingTime_le_strictMixingTime ⟨n + 1, hat⟩)

/-- For every `0 < ε < 1`, the ratio of the `ε`-mixing time of `shiftRegisterChain n` to `n`
converges to `1` as `n → ∞`. -/
theorem tendsto_mixingTime_shiftRegisterChain_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto
      (fun n ↦
        ((shiftRegisterChain n).mixingTime (uniformDist (Fin n → ZMod 2)) ε : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  simp_rw [mixingTime_shiftRegisterChain_eq_profileMixingTime]
  exact hasCutoff_shiftRegisterTvProfile.tendsto_profileMixingTime_div
    antitone_shiftRegisterTvProfile hε0 hε1

/-- For every `0 < ε < 1`, the ratio of the strict `ε`-mixing time of `shiftRegisterChain n` to `n`
converges to `1` as `n → ∞`. -/
theorem tendsto_strictMixingTime_shiftRegisterChain_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto
      (fun n ↦
        (strictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) ε : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  have hlo := tendsto_mixingTime_shiftRegisterChain_div hε0 hε1
  have hhi := tendsto_mixingTime_shiftRegisterChain_div (half_pos hε0) (by linarith : ε / 2 < 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1,
      tendsto_two_div_natCast.eventually (Iio_mem_nhds hε0)] with n hn hup
    have hat : (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) (n + 1) < ε := by
      rw [← shiftRegisterTvProfile_def]
      exact (shiftRegisterTvProfile_succ_le hn).trans_lt hup
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (mixingTime_le_strictMixingTime ⟨n + 1, hat⟩)) (Nat.cast_nonneg n)
  · filter_upwards [eventually_ge_atTop 1,
      tendsto_two_div_natCast.eventually (Iio_mem_nhds (half_pos hε0))] with n hn hup
    have hat :
        (shiftRegisterChain n).maxTvDist (uniformDist (Fin n → ZMod 2)) (n + 1) ≤ ε / 2 := by
      rw [← shiftRegisterTvProfile_def]
      exact (shiftRegisterTvProfile_succ_le hn).trans hup.le
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr
        (strictMixingTime_le_mixingTime_of_lt (half_lt_self hε0) ⟨n + 1, hat⟩))
      (Nat.cast_nonneg n)

/-- The ratio of the standard `1 / 4`-threshold strict mixing time of `shiftRegisterChain n` to `n`
converges to `1` as `n → ∞`. -/
theorem tendsto_stdStrictMixingTime_shiftRegisterChain_div :
    Tendsto
      (fun n ↦
        (stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)) : ℝ) / (n : ℝ))
      atTop (𝓝 1) := by
  simp_rw [stdStrictMixingTime_def]
  exact tendsto_strictMixingTime_shiftRegisterChain_div (by norm_num) (by norm_num)

end MixingTimeBoundsAndAsymptotics

/-! ### 3. Window cut-off of size `O(n ^ (1 / 2 + δ))` and main cut-off synthesis -/

section WindowCutoff

private lemma eventually_one_le_of_div_sqrt_atTop {w : ℕ → ℕ}
    (hwsqrt : Tendsto (fun n ↦ (w n : ℝ) / √(n : ℝ)) atTop atTop) :
    ∀ᶠ n in atTop, 1 ≤ w n := by
  filter_upwards [eventually_ge_atTop 1, hwsqrt.eventually_ge_atTop 1] with n hn hge
  have hsqrt_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hw_pos : (0 : ℝ) < w n := by
    have hmul := mul_le_mul_of_nonneg_right hge hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne', one_mul] at hmul
    exact hsqrt_pos.trans_le hmul
  exact Nat.succ_le_of_lt (Nat.cast_pos.mp hw_pos)

private lemma eventually_le_self_of_div_tendsto_zero {w : ℕ → ℕ}
    (hwn : Tendsto (fun n ↦ (w n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, w n ≤ n := by
  filter_upwards [eventually_ge_atTop 1,
    hwn.eventually (Iio_mem_nhds zero_lt_one)] with n hn hlt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact Nat.cast_le.mp ((div_lt_one hn_pos).mp hlt).le

/-- Any window sequence `w : ℕ → ℕ` satisfying `w n / n → 0` and `w n / √n → ∞` gives a window
cut-off (`HasWindowCutoff`) for `shiftRegisterTvProfile` centered at `n`. -/
theorem hasWindowCutoff_shiftRegisterTvProfile_of_div_sqrt_atTop {w : ℕ → ℕ}
    (hwn : Tendsto (fun n ↦ (w n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hwsqrt : Tendsto (fun n ↦ (w n : ℝ) / √(n : ℝ)) atTop atTop) :
    HasWindowCutoff shiftRegisterTvProfile (fun n ↦ n) w := by
  rw [hasWindowCutoff_iff_tendsto
    (fun n k ↦ ⟨shiftRegisterTvProfile_nonneg n k, shiftRegisterTvProfile_le_one n k⟩)]
  refine ⟨tendsto_natCast_atTop_atTop, hwn, ?_, ?_⟩
  · refine tendsto_shiftRegisterTvProfile_of_eventually_succ_le ?_
    filter_upwards [eventually_one_le_of_div_sqrt_atTop hwsqrt] with n hw1
    omega
  · refine tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop
      (Eventually.of_forall fun n ↦ Nat.sub_le n (w n)) ?_
    refine hwsqrt.congr' ?_
    filter_upwards [eventually_le_self_of_div_tendsto_zero hwn] with n hle
    rw [Nat.cast_sub hle, sub_sub_cancel]

/-- Any window sequence `w : ℕ → ℕ` satisfying `w n / n → 0` and `w n / √n → ∞` gives a window
cut-off (`HasWindowCutoff`) for `shiftRegisterTvProfile` centered at the standard strict mixing time
`stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2))`. -/
theorem hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_of_div_sqrt_atTop {w : ℕ → ℕ}
    (hwn : Tendsto (fun n ↦ (w n : ℝ) / (n : ℝ)) atTop (𝓝 0))
    (hwsqrt : Tendsto (fun n ↦ (w n : ℝ) / √(n : ℝ)) atTop atTop) :
    HasWindowCutoff shiftRegisterTvProfile
      (fun n ↦ stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2))) w := by
  set tmix : ℕ → ℕ :=
    fun n ↦ stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2))
  have htmix_div : Tendsto (fun n ↦ (tmix n : ℝ) / (n : ℝ)) atTop (𝓝 1) :=
    tendsto_stdStrictMixingTime_shiftRegisterChain_div
  have htmix_top : Tendsto (fun n ↦ (tmix n : ℝ)) atTop atTop := by
    refine (Tendsto.pos_mul_atTop zero_lt_one htmix_div tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_mul_cancel₀ (tmix n : ℝ) hn0
  rw [hasWindowCutoff_iff_tendsto
    (fun n k ↦ ⟨shiftRegisterTvProfile_nonneg n k, shiftRegisterTvProfile_le_one n k⟩)]
  refine ⟨htmix_top, ?_, ?_, ?_⟩
  · have hquot :
        Tendsto (fun n ↦ ((w n : ℝ) / (n : ℝ)) / ((tmix n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [Pi.div_def, zero_div] using hwn.div htmix_div one_ne_zero
    refine hquot.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact div_div_div_cancel_right₀ hn0 (w n : ℝ) (tmix n : ℝ)
  · refine tendsto_shiftRegisterTvProfile_of_eventually_succ_le ?_
    filter_upwards [eventually_ge_atTop 1,
      hwsqrt.eventually_ge_atTop (12 * Real.exp 1 + 1)] with n hn hge
    have hsqrt1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    have hsqrt_pos : 0 < √(n : ℝ) := by positivity
    have hw_ge : (12 * Real.exp 1 + 1) * √(n : ℝ) ≤ (w n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hge hsqrt_pos.le
      rwa [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    have htmix_ge := sub_const_mul_sqrt_le_stdStrictMixingTime_shiftRegisterChain n
    change (n : ℝ) - 12 * Real.exp 1 * √(n : ℝ) ≤ (tmix n : ℝ) at htmix_ge
    refine Nat.cast_le (α := ℝ).mp ?_
    push_cast
    linarith
  · refine tendsto_shiftRegisterTvProfile_of_div_sqrt_atTop ?_ ?_
    · filter_upwards [eventually_ge_atTop 9,
        eventually_one_le_of_div_sqrt_atTop hwsqrt] with n hn9 hw1
      have hle : tmix n ≤ n + 1 := stdStrictMixingTime_shiftRegisterChain_le_succ hn9
      omega
    · have hbase : Tendsto (fun n ↦ (w n : ℝ) / √(n : ℝ) - 1) atTop atTop :=
        hwsqrt.atTop_add tendsto_const_nhds
      refine tendsto_atTop_mono' atTop ?_ hbase
      filter_upwards [eventually_ge_atTop 9,
        eventually_le_self_of_div_tendsto_zero hwn] with n hn9 hwn_le
      have htmix_le : tmix n ≤ n + 1 := stdStrictMixingTime_shiftRegisterChain_le_succ hn9
      have hsub_le : tmix n - w n ≤ n + 1 - w n := Nat.sub_le_sub_right htmix_le (w n)
      have hcast_le : ((tmix n - w n : ℕ) : ℝ) ≤ (n : ℝ) + 1 - (w n : ℝ) := by
        calc ((tmix n - w n : ℕ) : ℝ)
            ≤ ((n + 1 - w n : ℕ) : ℝ) := Nat.cast_le.mpr hsub_le
          _ = (n : ℝ) + 1 - (w n : ℝ) := by
              rw [Nat.cast_sub (by omega : w n ≤ n + 1), Nat.cast_add, Nat.cast_one]
      have hsqrt1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
      have hinv_le : 1 / √(n : ℝ) ≤ 1 := div_le_one_of_le₀ hsqrt1 (by positivity)
      have hnum : (w n : ℝ) - 1 ≤ (n : ℝ) - ((tmix n - w n : ℕ) : ℝ) := by linarith
      calc (w n : ℝ) / √(n : ℝ) - 1
          ≤ (w n : ℝ) / √(n : ℝ) - 1 / √(n : ℝ) := by linarith
        _ = ((w n : ℝ) - 1) / √(n : ℝ) := (sub_div _ _ _).symm
        _ ≤ ((n : ℝ) - ((tmix n - w n : ℕ) : ℝ)) / √(n : ℝ) :=
            div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)

private lemma tendsto_floor_rpow_div_self {δ : ℝ} (hδ1 : δ < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - δ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 1 / 2 - δ)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrpow
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfl : (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) ≤ (n : ℝ) ^ (1 / 2 + δ) :=
    Nat.floor_le (Real.rpow_nonneg hn_pos.le _)
  calc (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) / (n : ℝ)
      ≤ (n : ℝ) ^ (1 / 2 + δ) / (n : ℝ) := div_le_div_of_nonneg_right hfl hn_pos.le
    _ = (n : ℝ) ^ (1 / 2 + δ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 / 2 + δ - 1) := (Real.rpow_sub hn_pos _ _).symm
    _ = (n : ℝ) ^ (-(1 / 2 - δ)) := by congr 1; ring

private lemma tendsto_floor_rpow_div_sqrt_atTop {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) / √(n : ℝ)) atTop atTop := by
  have hbase : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ δ - 1) atTop atTop :=
    ((tendsto_rpow_atTop hδ0).comp tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hfl : (n : ℝ) ^ (1 / 2 + δ) - 1 ≤ (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) :=
    (Nat.sub_one_lt_floor _).le
  have hinv_le : 1 / √(n : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr hn1) (by positivity)
  have hquot : (n : ℝ) ^ (1 / 2 + δ) / √(n : ℝ) = (n : ℝ) ^ δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hn_pos]
    congr 1
    ring
  calc (n : ℝ) ^ δ - 1
      ≤ (n : ℝ) ^ (1 / 2 + δ) / √(n : ℝ) - 1 / √(n : ℝ) := by linarith
    _ = ((n : ℝ) ^ (1 / 2 + δ) - 1) / √(n : ℝ) := (sub_div _ _ _).symm
    _ ≤ (⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊ : ℝ) / √(n : ℝ) :=
        div_le_div_of_nonneg_right hfl (Real.sqrt_nonneg _)

/-- For `0 < δ < 1 / 2`, the window sequence `n ↦ ⌊n ^ (1 / 2 + δ)⌋₊` gives a window cut-off for
`shiftRegisterTvProfile` centered at `n`. -/
theorem hasWindowCutoff_shiftRegisterTvProfile_floor_rpow {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    HasWindowCutoff shiftRegisterTvProfile (fun n ↦ n) (fun n ↦ ⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊) :=
  hasWindowCutoff_shiftRegisterTvProfile_of_div_sqrt_atTop
    (tendsto_floor_rpow_div_self hδ1) (tendsto_floor_rpow_div_sqrt_atTop hδ0)

/-- For `0 < δ < 1 / 2`, the window sequence `n ↦ ⌊n ^ (1 / 2 + δ)⌋₊` gives a window cut-off for
`shiftRegisterTvProfile` centered at `stdStrictMixingTime (shiftRegisterChain n)`. -/
theorem hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_floor_rpow {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    HasWindowCutoff shiftRegisterTvProfile
      (fun n ↦ stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)))
      (fun n ↦ ⌊(n : ℝ) ^ (1 / 2 + δ)⌋₊) :=
  hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_of_div_sqrt_atTop
    (tendsto_floor_rpow_div_self hδ1) (tendsto_floor_rpow_div_sqrt_atTop hδ0)

/-- Canonical sublinear cut-off window `⌊n ^ (1 / 2 + min (δ / 2) (1 / 4))⌋₊` bounded above by
`n ^ (1 / 2 + δ)` for every `δ > 0`, including `δ ≥ 1 / 2`. -/
noncomputable def shiftRegisterCutoffWindow (δ : ℝ) (n : ℕ) : ℕ :=
  ⌊(n : ℝ) ^ (1 / 2 + min (δ / 2) (1 / 4))⌋₊

lemma shiftRegisterCutoffWindow_def (δ : ℝ) (n : ℕ) :
    shiftRegisterCutoffWindow δ n = ⌊(n : ℝ) ^ (1 / 2 + min (δ / 2) (1 / 4))⌋₊ := rfl

@[simp, grind =] lemma shiftRegisterCutoffWindow_one_right (δ : ℝ) :
    shiftRegisterCutoffWindow δ 1 = 1 := by
  simp [shiftRegisterCutoffWindow_def]

@[simp] lemma shiftRegisterCutoffWindow_zero_right {δ : ℝ} (hδ : δ ≠ -1) :
    shiftRegisterCutoffWindow δ 0 = 0 := by
  have hexp : 1 / 2 + min (δ / 2) (1 / 4) ≠ 0 := by
    intro h0
    have hmin : min (δ / 2) (1 / 4) = -1 / 2 := by linarith
    rcases min_cases (δ / 2) (1 / 4) with ⟨h, _⟩ | ⟨h, _⟩
    · exact hδ (by linarith)
    · linarith
  rw [shiftRegisterCutoffWindow_def, Nat.cast_zero, Real.zero_rpow hexp, Nat.floor_zero]

@[simp] lemma shiftRegisterCutoffWindow_neg_one_zero :
    shiftRegisterCutoffWindow (-1) 0 = 1 := by
  rw [shiftRegisterCutoffWindow_def]
  norm_num

/-- For every `δ > 0` and `1 ≤ n`, `shiftRegisterCutoffWindow δ n` is bounded above by
`n ^ (1 / 2 + δ)`. -/
theorem shiftRegisterCutoffWindow_le_rpow {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    (shiftRegisterCutoffWindow δ n : ℝ) ≤ (n : ℝ) ^ (1 / 2 + δ) := by
  rw [shiftRegisterCutoffWindow_def]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hexp : 1 / 2 + min (δ / 2) (1 / 4) ≤ 1 / 2 + δ := by
    linarith [min_le_left (δ / 2) (1 / 4)]
  exact (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
    (Real.rpow_le_rpow_of_exponent_le hn1 hexp)

/-- For every unrestricted `δ > 0`, `shiftRegisterCutoffWindow δ` is a cut-off window for
`shiftRegisterTvProfile` centered at `n`. -/
theorem hasWindowCutoff_shiftRegisterTvProfile_shiftRegisterCutoffWindow {δ : ℝ} (hδ : 0 < δ) :
    HasWindowCutoff shiftRegisterTvProfile (fun n ↦ n) (shiftRegisterCutoffWindow δ) :=
  (funext fun n ↦ shiftRegisterCutoffWindow_def δ n).symm ▸
    hasWindowCutoff_shiftRegisterTvProfile_floor_rpow
      (lt_min (half_pos hδ) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))

/-- For every unrestricted `δ > 0`, `shiftRegisterCutoffWindow δ` is a cut-off window for
`shiftRegisterTvProfile` centered at `stdStrictMixingTime (shiftRegisterChain n)`. -/
theorem hasWindowCutoff_stdStrictMixingTime_shiftRegisterCutoffWindow {δ : ℝ} (hδ : 0 < δ) :
    HasWindowCutoff shiftRegisterTvProfile
      (fun n ↦ stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2)))
      (shiftRegisterCutoffWindow δ) :=
  (funext fun n ↦ shiftRegisterCutoffWindow_def δ n).symm ▸
    hasWindowCutoff_shiftRegisterTvProfile_stdStrictMixingTime_floor_rpow
      (lt_min (half_pos hδ) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))

/-- Complete cut-off synthesis for `shiftRegisterChain`: `(n + 1)`-step `2 / n` upper bound for
`n ≥ 5`, pre-cut-off convergence to `1` along `n - ⌊n ^ α⌋₊` for `1 / 2 < α < 1`, Aldous–Diaconis
cut-off at scale `n`, and window cut-off of size at most `n ^ (1 / 2 + δ)` for every `δ > 0`
(centered both at `n` and at `stdStrictMixingTime`). -/
theorem shiftRegisterChain_main_cutoff :
    (∀ n : ℕ, 5 ≤ n → shiftRegisterTvProfile n (n + 1) ≤ 2 / (n : ℝ)) ∧
    (∀ α : ℝ, 1 / 2 < α → α < 1 →
      (∀ n : ℕ,
        tvDistVec ((shiftRegisterChain n ^ (n - ⌊(n : ℝ) ^ α⌋₊)) 0)
            (uniformDist (Fin n → ZMod 2)) ≤
          shiftRegisterTvProfile n (n - ⌊(n : ℝ) ^ α⌋₊)) ∧
      Tendsto
        (fun n ↦ tvDistVec ((shiftRegisterChain n ^ (n - ⌊(n : ℝ) ^ α⌋₊)) 0)
          (uniformDist (Fin n → ZMod 2)))
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ shiftRegisterTvProfile n (n - ⌊(n : ℝ) ^ α⌋₊)) atTop (𝓝 1)) ∧
    HasCutoff shiftRegisterTvProfile (fun n ↦ (n : ℝ)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ w : ℕ → ℕ,
      (∀ n : ℕ, 1 ≤ n → (w n : ℝ) ≤ (n : ℝ) ^ (1 / 2 + δ)) ∧
      HasWindowCutoff shiftRegisterTvProfile (fun n ↦ n) w ∧
      HasWindowCutoff shiftRegisterTvProfile
        (fun n ↦ stdStrictMixingTime (shiftRegisterChain n) (uniformDist (Fin n → ZMod 2))) w) :=
  ⟨fun _ hn ↦ shiftRegisterTvProfile_succ_le_of_five_le hn,
    fun α hα hα1 ↦
      ⟨fun n ↦ tvDistVec_pow_le_shiftRegisterTvProfile (n - ⌊(n : ℝ) ^ α⌋₊) 0,
        tendsto_tvDistVec_shiftRegisterChain_zero_sub_floor_rpow hα hα1,
        tendsto_shiftRegisterTvProfile_sub_floor_rpow hα hα1⟩,
    hasCutoff_shiftRegisterTvProfile,
    fun δ hδ ↦ ⟨shiftRegisterCutoffWindow δ,
      fun _ hn ↦ shiftRegisterCutoffWindow_le_rpow hδ hn,
      hasWindowCutoff_shiftRegisterTvProfile_shiftRegisterCutoffWindow hδ,
      hasWindowCutoff_stdStrictMixingTime_shiftRegisterCutoffWindow hδ⟩⟩

end WindowCutoff

/-! ### 4. Concrete joint instantiation in dimension `n = 10` (`m = 5`) -/

section ConcreteInstantiation

/-- Concrete joint instantiation on the `1024`-state hypercube `Fin 10 → ZMod 2` (`10 = 2 * 5`),
verifying stochasticity, uniform stationarity, non-reversibility, and the `n + 1 = 11` mixing bound
for `shiftRegisterChain 10`, alongside exact `10`-step uniform mixing and the `9`-step `1 / 2`
lower bound for `middleShiftRegisterChain 5`. -/
theorem shiftRegisterChain_and_middleChain_dim_ten :
    IsStochasticMatrix (shiftRegisterChain 10) ∧
    IsStationaryMeasure (shiftRegisterChain 10) (uniformDist (Fin 10 → ZMod 2)) ∧
    ¬ IsReversibleMeasure (shiftRegisterChain 10) (uniformDist (Fin 10 → ZMod 2)) ∧
    shiftRegisterTvProfile 10 11 ≤ 1 / 5 ∧
    stdStrictMixingTime (shiftRegisterChain 10) (uniformDist (Fin 10 → ZMod 2)) ≤ 11 ∧
    (middleShiftRegisterChain 5).maxTvDist (uniformDist (Fin 10 → ZMod 2)) 10 = 0 ∧
    (1 / 2 : ℝ) ≤ (middleShiftRegisterChain 5).maxTvDist (uniformDist (Fin 10 → ZMod 2)) 9 ∧
    stdStrictMixingTime (middleShiftRegisterChain 5) (uniformDist (Fin 10 → ZMod 2)) = 10 := by
  refine ⟨isStochasticMatrix_shiftRegisterChain 10,
    isStationaryMeasure_shiftRegisterChain 10,
    not_isReversibleMeasure_shiftRegisterChain (by decide),
    ?_,
    stdStrictMixingTime_shiftRegisterChain_le_succ (by decide),
    maxTvDist_middleShiftRegisterChain_two_mul (m := 5) (by decide),
    half_le_maxTvDist_middleShiftRegisterChain_of_lt (m := 5) (t := 9) (by decide) (by decide),
    stdStrictMixingTime_middleShiftRegisterChain (m := 5) (by decide)⟩
  exact (shiftRegisterTvProfile_succ_le (n := 10) (by decide)).trans_eq (by norm_num)

end ConcreteInstantiation

end Papers.arxiv_2109_05387
