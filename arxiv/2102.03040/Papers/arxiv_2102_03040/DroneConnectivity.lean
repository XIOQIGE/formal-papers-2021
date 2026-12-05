module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalia Popescu, Philippe Jacquet, Bernard
   Mans, "Connecting flying backhauls of UAVs to enhance vehicular networks with fixed 5G NR
   infrastructure", arXiv:2102.03040 (v1), https://arxiv.org/abs/2102.03040. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03040.SupercriticalTheta
public import Papers.arxiv_2102_03040.TwoLegVoidBounds
public import Papers.arxiv_2102_03040.CanyonDroneChains

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical UAV Drone Connectivity, Repaired Theorem 3.3, and Tail Regimes

Asymptotic dimensioning of expected UAV relays `D_n = expectedDrones n p (n ^ θ) p'` for
`θ > d_r / 4` (`Section 3.2`, `Theorem 3.3` `\label{theodrone}`, `Remark 5`, `Remark 6`, plus exact
Eq. `\label{tight}` of `arXiv:2102.03040v1`): diameter-truncated street/two-leg bounds, repaired
`Theorem 3.3` and its Campbell formulation, exponential convergence (`θ > d_r / 2`), and
heavy-tail `d_F > 3` / `k`-drone power-law bounds.

## Main declarations

- `Papers.«arxiv-2102.03040».expectedIsolationProb_le_harmonicIsolationSum_tight`.
- `Papers.«arxiv-2102.03040».streetIsolationProb_truncated_le`,
  `Papers.«arxiv-2102.03040».twoLegIsolationProb_truncated_le`,
  `Papers.«arxiv-2102.03040».exists_const_streetTail_le_expectedIsolatedNodes`.
- `Papers.«arxiv-2102.03040».summable_canyonDroneTail`,
  `Papers.«arxiv-2102.03040».exists_const_expectedDrones_le_repaired`,
  `Papers.«arxiv-2102.03040».expectedDrones_ge_rpow`,
  `Papers.«arxiv-2102.03040».campbell_expectedDrones_repaired`.
- `Papers.«arxiv-2102.03040».expectedDrones_sub_expectedIsolatedNodes_isBigO`,
  `Papers.«arxiv-2102.03040».expectedDrones_isEquivalent_expectedIsolatedNodes`,
  `Papers.«arxiv-2102.03040».expectedDrones_div_expectedIsolatedNodes_tendsto_one`,
  `Papers.«arxiv-2102.03040».campbell_expectedDrones_isTheta_isolatedNodes`,
  `Papers.«arxiv-2102.03040».gnb_two_le_minCanyonDrones_prob_le`,
  `Papers.«arxiv-2102.03040».gnb_two_le_minCanyonDrones_cond_prob_le`.
- `Papers.«arxiv-2102.03040».summable_rpow_two_sub_mobileFractalDim`,
  `Papers.«arxiv-2102.03040».expectedDrones_isBigO_expectedIsolatedNodes_of_three_lt_dim`,
  `Papers.«arxiv-2102.03040».expectedDrones_isTheta_expectedIsolatedNodes_of_three_lt_dim`,
  `Papers.«arxiv-2102.03040».integral_gnb_minCanyonDrones_ge_powerLaw_le`,
  `Papers.«arxiv-2102.03040».integral_gnb_minCanyonDrones_ge_rpow_le`,
  `Papers.«arxiv-2102.03040».campbell_minCanyonDrones_ge_rpow_le`.

## Source correspondence

- `Section 3.1` (`line 560`, Eq. `\label{tight}`):
  `expectedIsolationProb_le_harmonicIsolationSum_tight`.
- `Section 3.2` (`lines 627–632, 713–722`, `Theorem 3.3` `\label{theodrone}`):
  `streetIsolationProb_truncated_le`, `twoLegIsolationProb_truncated_le`,
  `exists_const_streetTail_le_expectedIsolatedNodes`, `summable_canyonDroneTail`,
  `exists_const_expectedDrones_le_repaired`, `expectedDrones_ge_rpow`,
  `campbell_expectedDrones_repaired`.
- `Section 3.2` (`lines 633–634, 724–726`, `Remark 5`, `Remark 6`):
  `expectedDrones_sub_expectedIsolatedNodes_isBigO`,
  `expectedDrones_isEquivalent_expectedIsolatedNodes`,
  `expectedDrones_div_expectedIsolatedNodes_tendsto_one`,
  `campbell_expectedDrones_isTheta_isolatedNodes`, `gnb_two_le_minCanyonDrones_prob_le`,
  `gnb_two_le_minCanyonDrones_cond_prob_le`,
  `summable_rpow_two_sub_mobileFractalDim`,
  `expectedDrones_isBigO_expectedIsolatedNodes_of_three_lt_dim`,
  `expectedDrones_isTheta_expectedIsolatedNodes_of_three_lt_dim`,
  `integral_gnb_minCanyonDrones_ge_powerLaw_le`, `integral_gnb_minCanyonDrones_ge_rpow_le`,
  `campbell_minCanyonDrones_ge_rpow_le`.

## Formalization notes

- In `Section 3.2` (`Theorem 3.3`, lines 627–632, 713–722), the printed exact equality for `D_n`
  is an asymptotic upper estimate rather than a finite-`n` identity (cf. `expectedDrones_one`),
  the two-leg exponent carries `((1 - p') / 2) ^ 4` from repaired Lemma 5, and comparing the
  level-summed street tail to `n * I_n` incurs a constant `C₁ > 0` from Mellin oscillation.
-/

public section

namespace Papers.arxiv_2102_03040

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Diameter-truncated street and two-leg tail bounds -/

section TailBounds

private lemma isolationExponent_mul_half_gnbFractalDim {p p' : ℝ}
    (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' < 1) :
    isolationExponent p p' * (gnbFractalDim p' / 2) = mobileFractalDim p - 2 := by
  have hdr : 0 < gnbFractalDim p' :=
    lt_of_lt_of_le (by norm_num) (two_le_gnbFractalDim hp'0 hp'1)
  have hid := isolationExponent_mul_sub_eq hp1 hp'0 hp'1 (3 * gnbFractalDim p' / 4)
  rw [show 3 * gnbFractalDim p' / 4 - gnbFractalDim p' / 4 = gnbFractalDim p' / 2 by ring,
    show 2 * (3 * gnbFractalDim p' / 4) - gnbFractalDim p' / 2 = gnbFractalDim p' by ring] at hid
  rw [hid]; field_simp [hdr.ne']

private lemma radioRange_rpow_eq {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    (radioRange n) ^ s = (n : ℝ) ^ (-s / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [radioRange_apply, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le,
    ← Real.rpow_mul hn_pos.le]; congr 1; ring

private lemma summable_streetIsolationIntegral {ρ p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hρ : 0 ≤ ρ) (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) (R : ℝ) :
    Summable fun H : ℕ ↦ p * (1 - p) ^ H *
      ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp [summable_zero]
  have h1m : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  refine Summable.of_nonneg_of_le (fun H ↦ mul_nonneg (by positivity)
      (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (streetIsolationProb_pos ρ p' H _ R).le))
    (fun H ↦ ?_) ((summable_geometric_of_lt_one h1m (sub_lt_self 1 hp_pos)).mul_left p)
  have hint : ∫ x in Icc (0 : ℝ) 1, streetIsolationProb ρ p' H x R ≤ 1 := by
    simpa [Real.volume_Icc] using setIntegral_mono_on
      (integrableOn_streetIsolationProb hρ hp'0 hp'1 H R)
      (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc
      fun x _ ↦ streetIsolationProb_le_one hρ hp'1 H x R
  exact mul_le_of_le_one_right (by positivity) hint

private lemma expectedIsolatedNodes_nonneg (n : ℕ) {p ρ p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    0 ≤ expectedIsolatedNodes n p ρ p' := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  rw [expectedIsolatedNodes_def, expectedIsolationProb_def]
  exact mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun H ↦ mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ (streetIsolationProb_pos ρ p' H _ _).le))

private lemma expectedDrones_nonneg (n : ℕ) (p ρ p' : ℝ) : 0 ≤ expectedDrones n p ρ p' := by
  rw [expectedDrones_def]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Diameter-truncated one-leg street isolation upper bound at radius `(k + 2) * radioRange n`. -/
theorem streetIsolationProb_truncated_le {n k : ℕ} (hn : 1 ≤ n)
    {p' θ : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (H : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hk : ((k + 1 : ℕ) : ℝ) * radioRange n < 2) :
    streetIsolationProb ((n : ℝ) ^ θ) p' H x (((k + 2 : ℕ) : ℝ) * radioRange n) ≤
      Real.exp (-p' * ((1 - p') / 2) ^ H *
        ((3 : ℝ) ^ (-gnbFractalDim p' / 2) * (k + 2 : ℝ) ^ (gnbFractalDim p' / 2) *
          (n : ℝ) ^ (θ - gnbFractalDim p' / 4))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hR_pos : 0 < radioRange n := radioRange_pos hn
  have hmin : (((k + 2 : ℕ) : ℝ) * radioRange n) / 3 ≤
      min (((k + 2 : ℕ) : ℝ) * radioRange n) 1 := by
    have := radioRange_le_one hn; push_cast at *
    exact le_min (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ k + 2) hR_pos.le])
      (by linarith)
  have hrpow_ge : (3 : ℝ) ^ (-gnbFractalDim p' / 2) * (k + 2 : ℝ) ^ (gnbFractalDim p' / 2) *
      (n : ℝ) ^ (-gnbFractalDim p' / 4) ≤
      (min (((k + 2 : ℕ) : ℝ) * radioRange n) 1) ^ (gnbFractalDim p' / 2) := by
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hmin
      (by linarith [two_le_gnbFractalDim hp'0 hp'1]))
    rw [show (((k + 2 : ℕ) : ℝ) * radioRange n) / 3 = (3 : ℝ)⁻¹ * ((k + 2 : ℝ) * radioRange n)
        by push_cast; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hR_pos.le,
      Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), radioRange_rpow_eq hn, neg_div]
    ring_nf
  refine (streetIsolationProb_le_exp_min_rpow hρ hp'0 hp'1 H hx (by positivity)).trans ?_
  rw [Real.exp_le_exp, show (n : ℝ) ^ (θ - gnbFractalDim p' / 4) =
      (n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 4) by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, neg_div]]
  have hq'0 : 0 ≤ (1 - p') / 2 := by linarith
  linarith [mul_le_mul_of_nonneg_left hrpow_ge
    (by positivity : 0 ≤ (n : ℝ) ^ θ * p' * ((1 - p') / 2) ^ H)]

/-- Diameter-truncated two-leg isolation upper bound at radius `(k + 1) * radioRange n`. -/
theorem twoLegIsolationProb_truncated_le {n k : ℕ} (hn : 1 ≤ n)
    {p' θ : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) (H : ℕ) (j : Fin (2 ^ H))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hk : ((k + 1 : ℕ) : ℝ) * radioRange n < 2) :
    twoLegIsolationProb ((n : ℝ) ^ θ) p' H j x (((k + 1 : ℕ) : ℝ) * radioRange n) ≤
      Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
        ((k + 1 : ℝ) ^ gnbFractalDim p')) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hR_pos : 0 < radioRange n := radioRange_pos hn
  have hmin : (((k + 1 : ℕ) : ℝ) * radioRange n) / 2 ≤
      min (((k + 1 : ℕ) : ℝ) * radioRange n) 1 :=
    le_min (by linarith [mul_nonneg (Nat.cast_nonneg (k + 1)) hR_pos.le]) (by linarith)
  have hrpow_ge : ((1 - p') / 2) ^ 2 * (k + 1 : ℝ) ^ gnbFractalDim p' *
      (n : ℝ) ^ (-gnbFractalDim p' / 2) ≤
      (min (((k + 1 : ℕ) : ℝ) * radioRange n) 1) ^ gnbFractalDim p' := by
    refine le_of_eq_of_le ?_ (Real.rpow_le_rpow (by positivity) hmin
      (by linarith [two_le_gnbFractalDim hp'0.le hp'1]))
    rw [show (((k + 1 : ℕ) : ℝ) * radioRange n) / 2 = (1 / 2 : ℝ) * ((k + 1 : ℝ) * radioRange n)
        by push_cast; ring,
      Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) hR_pos.le,
      gnbFractalDim_rpow hp'1, radioRange_rpow_eq hn]; ring
  refine (twoLegIsolationProb_le_exp_min_rpow hρ hp'0 hp'1 H j hx (by positivity)).trans ?_
  rw [Real.exp_le_exp, show (n : ℝ) ^ (θ - gnbFractalDim p' / 2) =
      (n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 2) by
    rw [sub_eq_add_neg, Real.rpow_add hn_pos, neg_div]]
  have hq'0 : 0 ≤ (1 - p') / 2 := by linarith
  linarith [mul_le_mul_of_nonneg_left hrpow_ge
    (by positivity : 0 ≤ (n : ℝ) ^ θ * ((1 - p') / 2) ^ 2)]

/-- Uniform comparison of the truncated level-summed street isolation integral against
`C₁ * expectedIsolatedNodes n p (n ^ θ) p' * (k + 2) ^ (2 - d_F)` for `θ > d_r / 4`. -/
theorem exists_const_streetTail_le_expectedIsolatedNodes {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) * radioRange n < 2 →
        (n : ℝ) * (∑' H : ℕ, p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1,
          streetIsolationProb ((n : ℝ) ^ θ) p' H x (((k + 2 : ℕ) : ℝ) * radioRange n)) ≤
        C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) := by
  obtain ⟨c₁, c₂, hc₁_pos, hc₁₂, hdyadic⟩ :=
    exists_dyadic_bounds_harmonicIsolationSum hp0 hp1 hp'0 hp'1
  obtain ⟨C₀, hC₀_pos, hlower⟩ :=
    exists_const_harmonicIsolationSum_le_expectedIsolationProb hp0.le hp1 hp'0 hp'1
  let δ : ℝ := isolationExponent p p'
  have hrp_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop
  have hc3_pos : 0 < (3 : ℝ) ^ (-gnbFractalDim p' / 2) := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Tendsto.const_mul_atTop hc3_pos hrp_top).eventually_ge_atTop 1)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Tendsto.const_mul_atTop hC₀_pos hrp_top).eventually_ge_atTop 1)
  let N₀ : ℕ := max 17 (max N₁ N₂)
  let C₁ : ℝ := (c₂ * (3 : ℝ) ^ (mobileFractalDim p - 2)) / ((1 / 2 : ℝ) * c₁ * C₀ ^ (-δ))
  have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc₁₂
  refine ⟨C₁, by dsimp only [C₁]; positivity, N₀, by omega, fun n hn k hk ↦ ?_⟩
  have hn17 : 17 ≤ n := (le_max_left 17 _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq'0 : 0 ≤ (1 - p') / 2 := by linarith
  let y : ℝ := (3 : ℝ) ^ (-gnbFractalDim p' / 2) * (k + 2 : ℝ) ^ (gnbFractalDim p' / 2) *
    (n : ℝ) ^ (θ - gnbFractalDim p' / 4)
  have hk2_rpow : 1 ≤ (k + 2 : ℝ) ^ (gnbFractalDim p' / 2) := Real.one_le_rpow
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith [two_le_gnbFractalDim hp'0.le hp'1])
  have hy_ge1 : 1 ≤ y :=
    (hN₁ n (((le_max_left N₁ N₂).trans (le_max_right 17 _)).trans hn)).trans (le_of_le_of_eq
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk2_rpow) hc3_pos.le)
      (by dsimp only [y]; ring))
  have htsum_le : (∑' H : ℕ, p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1,
        streetIsolationProb ((n : ℝ) ^ θ) p' H x (((k + 2 : ℕ) : ℝ) * radioRange n)) ≤
      harmonicIsolationSum p p' y := by
    rw [harmonicIsolationSum_apply]
    refine (summable_streetIsolationIntegral hp0.le hp1 hρ hp'0.le hp'1.le _).tsum_le_tsum
      (fun H ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
      (summable_harmonicIsolationSum hp0.le hp1 hp'0.le hp'1.le (zero_le_one.trans hy_ge1))
    let M : ℝ := Real.exp (-p' * ((1 - p') / 2) ^ H * y)
    have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    exact (setIntegral_mono_on (integrableOn_streetIsolationProb hρ hp'0.le hp'1.le H _) hint_M
      measurableSet_Icc
      (fun x hx ↦ streetIsolationProb_truncated_le hn1 hp'0.le hp'1 H hx hk)).trans_eq (by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          ENNReal.toReal_one, one_smul])
  have hlow_prob : (1 / 2 : ℝ) * c₁ * C₀ ^ (-δ) *
      ((n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) ≤
      expectedIsolationProb n p ((n : ℝ) ^ θ) p' := by
    have h1 := (hdyadic _ (hN₂ n (((le_max_right N₁ N₂).trans (le_max_right 17 _)).trans hn))).1
    rw [Real.mul_rpow hC₀_pos.le (by positivity)] at h1; linarith [hlower n hn17 θ]
  have hy_rpow : y ^ (-δ) = (3 : ℝ) ^ (mobileFractalDim p - 2) *
      (k + 2 : ℝ) ^ (2 - mobileFractalDim p) * ((n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) := by
    dsimp only [y]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by positivity)]
    have hdim := isolationExponent_mul_half_gnbFractalDim hp1 hp'0.le hp'1
    rw [show (-gnbFractalDim p' / 2) * (-δ) = mobileFractalDim p - 2 by
        dsimp [δ] at hdim ⊢; linarith,
      show (gnbFractalDim p' / 2) * (-δ) = 2 - mobileFractalDim p by
        dsimp [δ] at hdim ⊢; linarith]
  have hprob_le : harmonicIsolationSum p p' y ≤ C₁ * expectedIsolationProb n p ((n : ℝ) ^ θ) p' *
      ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) :=
    calc harmonicIsolationSum p p' y ≤ c₂ * y ^ (-δ) := (hdyadic y hy_ge1).2
      _ = (c₂ * (3 : ℝ) ^ (mobileFractalDim p - 2)) * ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
            ((n : ℝ) ^ (θ - gnbFractalDim p' / 4)) ^ (-δ) := by rw [hy_rpow]; ring
      _ ≤ (c₂ * (3 : ℝ) ^ (mobileFractalDim p - 2)) * ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
            (expectedIsolationProb n p ((n : ℝ) ^ θ) p' / ((1 / 2 : ℝ) * c₁ * C₀ ^ (-δ))) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith))
            (by positivity)
      _ = C₁ * expectedIsolationProb n p ((n : ℝ) ^ θ) p' *
            ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) := by dsimp only [C₁]; ring
  calc (n : ℝ) * (∑' H : ℕ, p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1,
          streetIsolationProb ((n : ℝ) ^ θ) p' H x (((k + 2 : ℕ) : ℝ) * radioRange n))
      ≤ (n : ℝ) * harmonicIsolationSum p p' y := mul_le_mul_of_nonneg_left htsum_le hn_pos.le
    _ ≤ (n : ℝ) * (C₁ * expectedIsolationProb n p ((n : ℝ) ^ θ) p' *
          ((k + 2 : ℝ) ^ (2 - mobileFractalDim p))) := mul_le_mul_of_nonneg_left hprob_le hn_pos.le
    _ = C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          ((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) := by rw [expectedIsolatedNodes_def]; ring

/-- Unscaled comparison of `expectedIsolationProb n p (n ^ θ) p'` against `harmonicIsolationSum`
at `(n : ℝ) ^ (θ - gnbFractalDim p' / 4)` for `1 ≤ n`, `0 ≤ p < 1`, and `0 ≤ p' < 1`. -/
theorem expectedIsolationProb_le_harmonicIsolationSum_tight {n : ℕ} (hn : 1 ≤ n)
    {p p' : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hp'0 : 0 ≤ p') (hp'1 : p' < 1) (θ : ℝ) :
    expectedIsolationProb n p ((n : ℝ) ^ θ) p' ≤
      harmonicIsolationSum p p' ((n : ℝ) ^ (θ - gnbFractalDim p' / 4)) := by
  rw [expectedIsolationProb_def, harmonicIsolationSum_def]
  have hq0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
  have hq'0 : 0 ≤ 1 - p' := sub_nonneg.mpr hp'1.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hR0 : 0 ≤ radioRange n := (radioRange_pos hn).le
  have hR1 : radioRange n ≤ 1 := radioRange_le_one hn
  have hrpow_id : (n : ℝ) ^ θ * (radioRange n) ^ (gnbFractalDim p' / 2) =
      (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := by
    rw [radioRange_rpow_eq hn, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hterm_le : ∀ H : ℕ,
      p * (1 - p) ^ H *
          (∫ x in Icc (0 : ℝ) 1, streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n)) ≤
        p * (1 - p) ^ H *
          Real.exp (-p' * ((1 - p') / 2) ^ H * (n : ℝ) ^ (θ - gnbFractalDim p' / 4)) := by
    intro H
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    let M : ℝ := Real.exp (-p' * ((1 - p') / 2) ^ H * (n : ℝ) ^ (θ - gnbFractalDim p' / 4))
    have hint_M : IntegrableOn (fun _ : ℝ ↦ M) (Icc (0 : ℝ) 1) volume :=
      integrableOn_const (by simp [Real.volume_Icc])
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1,
        streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) ≤ M := fun x hx ↦ by
      refine (streetIsolationProb_le_exp_rpow hρ hp'0 hp'1 H hx hR0 hR1).trans_eq ?_
      dsimp only [M]; congr 1
      calc -((n : ℝ) ^ θ) * p' * ((1 - p') / 2) ^ H * (radioRange n) ^ (gnbFractalDim p' / 2)
          = -p' * ((1 - p') / 2) ^ H * ((n : ℝ) ^ θ * (radioRange n) ^ (gnbFractalDim p' / 2)) :=
            by ring
        _ = -p' * ((1 - p') / 2) ^ H * (n : ℝ) ^ (θ - gnbFractalDim p' / 4) := by rw [hrpow_id]
    exact (setIntegral_mono_on (integrableOn_streetIsolationProb hρ hp'0 hp'1.le H (radioRange n))
      hint_M measurableSet_Icc hpt).trans_eq (by
        rw [setIntegral_const, Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
          ENNReal.toReal_one, one_smul])
  exact (summable_expectedIsolationProb_term n hp0 hp1 hρ hp'0 hp'1.le).tsum_le_tsum hterm_le
    (summable_harmonicIsolationSum hp0 hp1 hp'0 hp'1.le (by positivity))

end TailBounds

/-! ### 2. Universal supercritical drone upper bound (`θ > d_r / 4`) -/

section RepairedTheorem33

private lemma tail_term_le_geom {p p' a : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) (ha : 0 ≤ a) (m : ℕ) :
    ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
        Real.exp (-a * ((m + 1 : ℝ) ^ gnbFractalDim p')) ≤
      Real.exp (-a) * (Real.exp (-a)) ^ m := by
  have hdF : 2 < mobileFractalDim p := two_lt_mobileFractalDim hp0 hp1
  have hdr : 2 < gnbFractalDim p' := two_lt_gnbFractalDim hp'0 hp'1
  have h1 : (m + 2 : ℝ) ^ (2 - mobileFractalDim p) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
  have h2 : (m + 1 : ℝ) ≤ (m + 1 : ℝ) ^ gnbFractalDim p' :=
    (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith))
  refine (mul_le_of_le_one_left (Real.exp_pos _).le h1).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h2 ha]

/-- Summability of the supercritical drone correction series for `n ≥ 1`, `c > 0`. -/
theorem summable_canyonDroneTail {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    Summable fun m : ℕ ↦ ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
      Real.exp (-c * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) * ((m + 1 : ℝ) ^ gnbFractalDim p')) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : ℝ := c * (n : ℝ) ^ (θ - gnbFractalDim p' / 2)
  have ha_pos : 0 < a := by dsimp only [a]; positivity
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
    simpa only [a, neg_mul] using tail_term_le_geom hp0 hp1 hp'0 hp'1 ha_pos.le m)
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _)

private lemma tsum_canyonDroneTail_le {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) {a : ℝ} (ha : 1 ≤ a) :
    (∑' m : ℕ, ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
        Real.exp (-a * ((m + 1 : ℝ) ^ gnbFractalDim p'))) ≤
      (1 - Real.exp (-1))⁻¹ * Real.exp (-a) := by
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hgeom : Summable fun m : ℕ ↦ Real.exp (-a) * (Real.exp (-a)) ^ m :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left _
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ tail_term_le_geom hp0 hp1 hp'0 hp'1 ha_pos.le m) hgeom
  have hle := hsum.tsum_le_tsum (fun m ↦ tail_term_le_geom hp0 hp1 hp'0 hp'1 ha_pos.le m) hgeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (by linarith))] at hle
  have hinv : (1 - Real.exp (-a))⁻¹ ≤ (1 - Real.exp (-1))⁻¹ :=
    inv_anti₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
      (by linarith [Real.exp_le_exp.mpr (by linarith : -a ≤ -1)])
  exact hle.trans ((mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le).trans_eq (mul_comm _ _))

/-- Universal supercritical upper bound on `expectedDrones n p (n ^ θ) p'` for all
`θ > gnbFractalDim p' / 4`. -/
theorem exists_const_expectedDrones_le_repaired {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      Summable (fun m : ℕ ↦ ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
        Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
          ((m + 1 : ℝ) ^ gnbFractalDim p'))) ∧
      expectedDrones n p ((n : ℝ) ^ θ) p' ≤
        expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          (1 + C₁ * ∑' m : ℕ, ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
            Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
              ((m + 1 : ℝ) ^ gnbFractalDim p'))) := by
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hstreet⟩ :=
    exists_const_streetTail_le_expectedIsolatedNodes hp0 hp1 hp'0 hp'1 hθ
  have hq'0 : 0 < (1 - p') / 2 := by linarith
  refine ⟨C₁, hC₁_pos, N₀, hN₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀.trans hn
  have hsum := summable_canyonDroneTail hp0 hp1 hp'0 hp'1 hn1 θ
    (by positivity : 0 < ((1 - p') / 2) ^ 4)
  refine ⟨hsum, ?_⟩
  let B : ℕ → ℝ := fun k ↦ Real.exp (-((1 - p') / 2) ^ 4 *
    (n : ℝ) ^ (θ - gnbFractalDim p' / 2) * ((k + 1 : ℝ) ^ gnbFractalDim p'))
  let f : ℕ → ℝ := fun k ↦ if ((k + 1 : ℕ) : ℝ) * radioRange n < 2 then
      ((n : ℝ) * ∑' H : ℕ, p * (1 - p) ^ H * ∫ x in Icc (0 : ℝ) 1,
        streetIsolationProb ((n : ℝ) ^ θ) p' H x (((k + 2 : ℕ) : ℝ) * radioRange n)) * B k
    else 0
  let g : ℕ → ℝ := fun k ↦ (C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') *
    (((k + 2 : ℝ) ^ (2 - mobileFractalDim p)) * B k)
  have hfg : ∀ k : ℕ, f k ≤ g k := fun k ↦ by
    dsimp only [f, g]; split_ifs with hk
    · exact (mul_le_mul_of_nonneg_right (hstreet n hn k hk) (Real.exp_pos _).le).trans_eq (by ring)
    · exact mul_nonneg (mul_nonneg hC₁_pos.le (expectedIsolatedNodes_nonneg n hp0.le hp1))
        (mul_nonneg (by positivity) (Real.exp_pos _).le)
  have hf0 : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by
    dsimp only [f]; split_ifs
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (tsum_nonneg fun _ ↦ mul_nonneg
        (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          (streetIsolationProb_pos _ _ _ _ _).le))) (Real.exp_pos _).le
    · exact le_rfl
  have htsum_le := (Summable.of_nonneg_of_le hf0 hfg (hsum.mul_left _)).tsum_le_tsum hfg
    (hsum.mul_left _)
  calc expectedDrones n p ((n : ℝ) ^ θ) p'
      ≤ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' + ∑' k : ℕ, f k :=
        expectedDrones_le_add_tsum hn1 hp0 hp1 (Real.rpow_nonneg (Nat.cast_nonneg n) θ)
          hp'0.le hp'1.le B fun k hk H j x hx ↦
          twoLegIsolationProb_truncated_le hn1 hp'0 hp'1 H j hx hk
    _ ≤ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' + ∑' k : ℕ, g k := by gcongr
    _ = expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          (1 + C₁ * ∑' m : ℕ, ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) * B m) := by
        dsimp only [g]; rw [tsum_mul_left]; ring

/-- Matching supercritical lower bound `n * I_n - n * exp (-n ^ θ) ≤ D_n`. -/
theorem expectedDrones_ge_rpow (n : ℕ) {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' ≤ 1) (θ : ℝ) :
    expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' - (n : ℝ) * Real.exp (-((n : ℝ) ^ θ)) ≤
      expectedDrones n p ((n : ℝ) ^ θ) p' :=
  expectedDrones_ge n hp0 hp1 (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0 hp'1

/-- Joint Poisson–Campbell two-sided bounds on the expected number of canyon UAV relays for
`gnbFractalDim p' / 4 < θ`. -/
theorem campbell_expectedDrones_repaired {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' - (n : ℝ) * Real.exp (-((n : ℝ) ^ θ)) ≤
        (∫ ω_m, (∫ ω_r,
          (∫ z, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂ω_m)
          ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) ∧
      (∫ ω_m, (∫ ω_r,
        (∫ z, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂ω_m)
        ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) ≤
        expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          (1 + C₁ * ∑' m : ℕ, ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
            Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
              ((m + 1 : ℝ) ^ gnbFractalDim p'))) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hrep⟩ := exists_const_expectedDrones_le_repaired hp0 hp1 hp'0 hp'1 hθ
  refine ⟨C₁, hC₁, N₀, hN₀, fun n hn ↦ ?_⟩
  rw [campbell_expectedDrones n hp0 hp1 (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le]
  exact ⟨expectedDrones_ge_rpow n hp0 hp1 hp'0 hp'1.le θ, (hrep n hn).2⟩

end RepairedTheorem33

/-! ### 3. Supercritical exponential (`θ > d_r / 2`) and heavy-tail (`d_F > 3`) regimes -/

section Remarks5And6

private lemma tendsto_rpow_mul_exp_neg_rpow_zero {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (β : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * Real.exp (-c * (n : ℝ) ^ θ)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (β / θ) c hc).comp
    ((tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop)).congr'
    (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
  simp only [Function.comp_apply, ← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ β hθ.ne']

private lemma eventually_expectedIsolatedNodes_ge_rpow {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) / gnbFractalDim p') *
        (2 * θ - gnbFractalDim p' / 2)) ≤ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' := by
  obtain ⟨C, hC_pos, hbound⟩ := (expectedIsolatedNodes_isTheta hp0 hp1 hp'0 hp'1 hθ).2.exists_pos
  refine ⟨C⁻¹, inv_pos.mpr hC_pos, hbound.bound.mono fun n h1 ↦ ?_⟩
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (expectedIsolatedNodes_nonneg n hp0.le hp1)] at h1
  rw [inv_mul_eq_div, div_le_iff₀ hC_pos]; linarith

private lemma eventually_n_exp_le_isolated {p p' : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp'0 : 0 < p') (hp'1 : p' < 1) {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * Real.exp (-((n : ℝ) ^ θ)) ≤
      ε * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) := by
  have hdr : 2 < gnbFractalDim p' := two_lt_gnbFractalDim hp'0 hp'1
  obtain ⟨c₀, hc₀_pos, hlow⟩ := eventually_expectedIsolatedNodes_ge_rpow hp0 hp1 hp'0 hp'1 hθ
  let γ : ℝ := ((mobileFractalDim p - 2) / gnbFractalDim p') * (2 * θ - gnbFractalDim p' / 2)
  have ht := tendsto_rpow_mul_exp_neg_rpow_zero (by linarith : 0 < θ)
    (by norm_num : (0 : ℝ) < 1 / 2) γ
  have hsmall := (ht.eventually (gt_mem_nhds (by positivity : 0 < ε * c₀))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 1, hlow, hsmall] with n hn hiso_lb hexp_small
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_eq : (n : ℝ) = (n : ℝ) ^ (1 - γ) * (n : ℝ) ^ γ := by
    rw [← Real.rpow_add hn_pos, sub_add_cancel, Real.rpow_one]
  have hexp_diff : Real.exp (-((n : ℝ) ^ θ)) =
      Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (n : ℝ) * Real.exp (-((n : ℝ) ^ θ))
      = (n : ℝ) ^ (1 - γ) * ((n : ℝ) ^ γ * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ)) *
          Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) := by nth_rw 1 [hn_eq]; rw [hexp_diff]; ring
    _ ≤ (n : ℝ) ^ (1 - γ) * (ε * c₀) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_small (by positivity))
          (Real.exp_pos _).le
    _ = ε * (c₀ * (n : ℝ) ^ (1 - γ)) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) := by ring
    _ ≤ ε * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) := by gcongr

/-- Exponential convergence rate
`D_n - n * I_n =O[atTop] (n * I_n * exp (-((1 - p') / 2) ^ 4 * n ^ (θ - d_r / 2)))`
for `θ > gnbFractalDim p' / 2`. -/
theorem expectedDrones_sub_expectedIsolatedNodes_isBigO {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 2 < θ) :
    (fun n : ℕ ↦
      expectedDrones n p ((n : ℝ) ^ θ) p' - expectedIsolatedNodes n p ((n : ℝ) ^ θ) p')
      =O[atTop]
      (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
        Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2))) := by
  have hdr : 2 < gnbFractalDim p' := two_lt_gnbFractalDim hp'0 hp'1
  have hθ4 : gnbFractalDim p' / 4 < θ := by linarith
  have hq'0 : 0 < (1 - p') / 2 := by linarith
  let c₂ : ℝ := ((1 - p') / 2) ^ 4
  have hc₂_pos : 0 < c₂ := by dsimp only [c₂]; positivity
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hrep⟩ :=
    exists_const_expectedDrones_le_repaired hp0 hp1 hp'0 hp'1 hθ4
  have ha_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ c₂ * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) :=
    (Tendsto.const_mul_atTop hc₂_pos ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
  have hhalf_ev : ∀ᶠ n : ℕ in atTop, c₂ * (n : ℝ) ^ (-gnbFractalDim p' / 2) ≤ 1 / 2 := by
    have ht0 := ((tendsto_rpow_neg_atTop (by linarith : 0 < gnbFractalDim p' / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul c₂
    rw [mul_zero] at ht0
    have ht : Tendsto (fun n : ℕ ↦ c₂ * (n : ℝ) ^ (-gnbFractalDim p' / 2)) atTop (𝓝 0) :=
      ht0.congr fun n ↦ by dsimp only [Function.comp_apply]; rw [neg_div]
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  let C : ℝ := max (C₁ * (1 - Real.exp (-1))⁻¹) 1
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop N₀, ha_ev, hhalf_ev,
    eventually_n_exp_le_isolated hp0 hp1 hp'0 hp'1 hθ4 one_pos]
    with n hn0 ha hhalf hlow_exp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀.trans hn0)
  have hiso_nonneg := expectedIsolatedNodes_nonneg n hp0.le hp1 (ρ := (n : ℝ) ^ θ) (p' := p')
  have hupper : expectedDrones n p ((n : ℝ) ^ θ) p' -
      expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' ≤
      C * (expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
        Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2))) := by
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (tsum_canyonDroneTail_le hp0 hp1 hp'0 hp'1 ha) hC₁_pos.le) hiso_nonneg
    dsimp only [c₂] at hmul; simp_rw [← neg_mul] at hmul
    have h1 : expectedDrones n p ((n : ℝ) ^ θ) p' - expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' ≤
        (C₁ * (1 - Real.exp (-1))⁻¹) * (expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2))) := by
      linarith [(hrep n hn0).2]
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg hiso_nonneg (Real.exp_pos _).le))
  have hlower : -(C * (expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
        Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2)))) ≤
      expectedDrones n p ((n : ℝ) ^ θ) p' - expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' := by
    have hhalf_n : ((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ θ := by
      rw [show θ - gnbFractalDim p' / 2 = θ + (-gnbFractalDim p' / 2) by ring, Real.rpow_add hn_pos]
      dsimp only [c₂] at hhalf
      linarith [mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hn_pos.le θ)]
    have h1 : 1 * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
        Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) ≤ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
          Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2)) := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hiso_nonneg
    have hexp_cmp := (hlow_exp.trans h1).trans (le_mul_of_one_le_left
      (mul_nonneg hiso_nonneg (Real.exp_pos _).le) (le_max_right (C₁ * (1 - Real.exp (-1))⁻¹) 1))
    linarith [expectedDrones_ge_rpow n hp0 hp1 hp'0 hp'1.le θ]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hiso_nonneg (Real.exp_pos _).le)]
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Asymptotic equivalence `D_n ~[atTop] n * I_n` when `θ > gnbFractalDim p' / 2`. -/
theorem expectedDrones_isEquivalent_expectedIsolatedNodes {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 2 < θ) :
    (fun n : ℕ ↦ expectedDrones n p ((n : ℝ) ^ θ) p') ~[atTop]
      (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') := by
  have hq'0 : 0 < (1 - p') / 2 := by linarith
  have hc₂_pos : 0 < ((1 - p') / 2) ^ 4 := by positivity
  have htend_exp : Tendsto (fun n : ℕ ↦
      Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc₂_pos)
      ((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop))
  have hlo2 : (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' *
      Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2))) =o[atTop]
      (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') := by
    simpa only [mul_one] using
      (isBigO_refl (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') atTop).mul_isLittleO
        ((isLittleO_one_iff ℝ).mpr htend_exp)
  exact (expectedDrones_sub_expectedIsolatedNodes_isBigO hp0 hp1 hp'0 hp'1 hθ).trans_isLittleO hlo2

/-- Ratio convergence `D_n / (n * I_n) → 1` as `n → ∞` when `θ > gnbFractalDim p' / 2`. -/
theorem expectedDrones_div_expectedIsolatedNodes_tendsto_one {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 2 < θ) :
    Tendsto (fun n : ℕ ↦
      expectedDrones n p ((n : ℝ) ^ θ) p' / expectedIsolatedNodes n p ((n : ℝ) ^ θ) p')
      atTop (𝓝 1) := by
  have hdr : 2 < gnbFractalDim p' := two_lt_gnbFractalDim hp'0 hp'1
  obtain ⟨c₀, hc₀_pos, hlow⟩ :=
    eventually_expectedIsolatedNodes_ge_rpow hp0 hp1 hp'0 hp'1 (θ := θ) (by linarith)
  have hne : ∀ᶠ n : ℕ in atTop, expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1, hlow] with n hn h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ((by positivity : 0 < c₀ * (n : ℝ) ^ (1 - ((mobileFractalDim p - 2) /
      gnbFractalDim p') * (2 * θ - gnbFractalDim p' / 2))).trans_le h1).ne'
  exact (((expectedDrones_isEquivalent_expectedIsolatedNodes hp0 hp1 hp'0 hp'1 hθ).div
    IsEquivalent.refl).congr_right (hne.mono fun _ hn ↦ div_self hn)).tendsto_const

/-- Joint Poisson–Campbell asymptotic rate `=Θ[atTop]` for `θ > d_r / 2`. -/
theorem campbell_expectedDrones_isTheta_isolatedNodes {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 2 < θ) :
    (fun n : ℕ ↦ ∫ ω_m, (∫ ω_r, (∫ z, (minCanyonDrones ω_r z (radioRange n) : ℝ) ∂ω_m)
        ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) =Θ[atTop]
      (fun n : ℕ ↦ ∫ ω_m, (∫ ω_r,
          (∫ z, (if gnbSupportMeasure ω_r (canyonIsolationBall z (radioRange n)) = 0
            then (1 : ℝ) else 0) ∂ω_m)
          ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) := by
  have hth := (expectedDrones_isEquivalent_expectedIsolatedNodes hp0 hp1 hp'0 hp'1 hθ).isTheta
  have hc1 := eventually_atTop.mpr ⟨0, fun n _ ↦ (campbell_expectedDrones n hp0 hp1
    (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le).symm⟩
  have hc2 := eventually_atTop.mpr ⟨0, fun n _ ↦ (campbell_expectedIsolatedNodes n hp0 hp1
    (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le).symm⟩
  exact ⟨hth.1.congr' hc1 hc2, hth.2.congr' hc2 hc1⟩

/-- Exponential upper bound on the probability that a mobile point on a street requires at least
two canyon drones. -/
theorem gnb_two_le_minCanyonDrones_prob_le {n : ℕ} (hn : 1 ≤ n)
    {p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) (θ : ℝ)
    (H : ℕ) (dir : StreetDir) (j : Fin (2 ^ H)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (gnbPoissonLaw ((n : ℝ) ^ θ) p').real
        {ω_r | 2 ≤ minCanyonDrones ω_r (streetPoint H dir j x) (radioRange n)} ≤
      Real.exp (-((1 - p') / 2) ^ 2 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hR_pos : 0 < radioRange n := radioRange_pos hn
  have hbase := gnb_minCanyonDrones_ge_prob_le hρ hp'0.le hp'1.le H dir j hx hR_pos (k := 2)
    (by omega)
  have h1 := streetIsolationProb_le_one hρ hp'1.le H x (((2 : ℕ) : ℝ) * radioRange n)
  have h2 := twoLegIsolationProb_le_exp_rpow hρ hp'0 hp'1 H j hx hR_pos.le (radioRange_le_one hn)
  rw [radioRange_rpow_eq hn, show θ - gnbFractalDim p' / 2 = θ + (-gnbFractalDim p' / 2) by ring,
    Real.rpow_add hn_pos] at *
  have h2' : twoLegIsolationProb ((n : ℝ) ^ θ) p' H j x (((2 - 1 : ℕ) : ℝ) * radioRange n) ≤
      Real.exp (-((1 - p') / 2) ^ 2 *
        ((n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 2))) := by
    rw [show (((2 - 1 : ℕ) : ℝ) * radioRange n) = radioRange n by norm_num]
    exact h2.trans_eq (by congr 1; ring)
  have htwo_nonneg : 0 ≤ twoLegIsolationProb ((n : ℝ) ^ θ) p' H j x
      (((2 - 1 : ℕ) : ℝ) * radioRange n) := by
    rw [twoLegIsolationProb_def]; exact (Real.exp_pos _).le
  exact hbase.trans ((mul_le_of_le_one_left htwo_nonneg h1).trans h2')

/-- Exponential upper bound on the ratio of `P(2 ≤ minCanyonDrones)` to the street isolation
probability `streetIsolationProb` (capturing conditional decay given isolation). -/
theorem gnb_two_le_minCanyonDrones_cond_prob_le {n : ℕ} (hn : 1 ≤ n)
    {p' : ℝ} (hp'0 : 0 < p') (hp'1 : p' < 1) (θ : ℝ)
    (H : ℕ) (dir : StreetDir) (j : Fin (2 ^ H)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (gnbPoissonLaw ((n : ℝ) ^ θ) p').real
        {ω_r | 2 ≤ minCanyonDrones ω_r (streetPoint H dir j x) (radioRange n)} /
      streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) ≤
      Real.exp (-((1 - p') / 2) ^ 2 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg hn_pos.le θ
  have hR_pos : 0 < radioRange n := radioRange_pos hn
  have hbase := gnb_minCanyonDrones_ge_prob_le hρ hp'0.le hp'1.le H dir j hx hR_pos (k := 2)
    (by omega)
  have hanti : streetIsolationProb ((n : ℝ) ^ θ) p' H x (((2 : ℕ) : ℝ) * radioRange n) ≤
      streetIsolationProb ((n : ℝ) ^ θ) p' H x (radioRange n) :=
    streetIsolationProb_antitone hρ hp'0.le hp'1.le H x
      (le_mul_of_one_le_left hR_pos.le (by norm_num))
  have h2 := twoLegIsolationProb_le_exp_rpow hρ hp'0 hp'1 H j hx hR_pos.le (radioRange_le_one hn)
  rw [radioRange_rpow_eq hn, show θ - gnbFractalDim p' / 2 = θ + (-gnbFractalDim p' / 2) by ring,
    Real.rpow_add hn_pos] at *
  have h2' : twoLegIsolationProb ((n : ℝ) ^ θ) p' H j x (((2 - 1 : ℕ) : ℝ) * radioRange n) ≤
      Real.exp (-((1 - p') / 2) ^ 2 *
        ((n : ℝ) ^ θ * (n : ℝ) ^ (-gnbFractalDim p' / 2))) := by
    rw [show (((2 - 1 : ℕ) : ℝ) * radioRange n) = radioRange n by norm_num]
    exact h2.trans_eq (by congr 1; ring)
  have htwo_nonneg : 0 ≤ twoLegIsolationProb ((n : ℝ) ^ θ) p' H j x
      (((2 - 1 : ℕ) : ℝ) * radioRange n) := by
    rw [twoLegIsolationProb_def]; exact (Real.exp_pos _).le
  have hiso_pos := streetIsolationProb_pos ((n : ℝ) ^ θ) p' H x (radioRange n)
  rw [div_le_iff₀ hiso_pos]
  exact hbase.trans (((mul_le_mul_of_nonneg_right hanti htwo_nonneg).trans
    (mul_le_mul_of_nonneg_left h2' hiso_pos.le)).trans_eq (mul_comm _ _))

/-- Summability of `∑' m : ℕ, (m + 2 : ℝ) ^ (2 - mobileFractalDim p)` for `d_F > 3`. -/
theorem summable_rpow_two_sub_mobileFractalDim {p : ℝ} (hdim : 3 < mobileFractalDim p) :
    Summable fun m : ℕ ↦ (m + 2 : ℝ) ^ (2 - mobileFractalDim p) := by
  have hs : Summable fun m : ℕ ↦ (m : ℝ) ^ (2 - mobileFractalDim p) :=
    Real.summable_nat_rpow.mpr (by linarith)
  exact ((summable_nat_add_iff 2).mpr hs).congr fun _ ↦ by push_cast; rfl

/-- Heavy-tail linear order bound `D_n =O[atTop] (n * I_n)` when `3 < mobileFractalDim p` and
`gnbFractalDim p' / 4 < θ`. -/
theorem expectedDrones_isBigO_expectedIsolatedNodes_of_three_lt_dim {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (hdim : 3 < mobileFractalDim p) {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedDrones n p ((n : ℝ) ^ θ) p') =O[atTop]
      (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') := by
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hrep⟩ :=
    exists_const_expectedDrones_le_repaired hp0 hp1 hp'0 hp'1 hθ
  have hsum_lim := summable_rpow_two_sub_mobileFractalDim hdim
  let S : ℝ := ∑' m : ℕ, (m + 2 : ℝ) ^ (2 - mobileFractalDim p)
  refine IsBigO.of_bound (1 + C₁ * S) (eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩)
  obtain ⟨hsum_n, hle_n⟩ := hrep n hn
  have htsum_le : (∑' m : ℕ, ((m + 2 : ℝ) ^ (2 - mobileFractalDim p)) *
        Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
          ((m + 1 : ℝ) ^ gnbFractalDim p'))) ≤ S := by
    refine hsum_n.tsum_le_tsum (fun m ↦ mul_le_of_le_one_right (by positivity) ?_) hsum_lim
    rw [Real.exp_le_one_iff]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀.trans hn)
    have hq'0 : 0 ≤ (1 - p') / 2 := by linarith
    nlinarith [show 0 ≤ ((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
      ((m + 1 : ℝ) ^ gnbFractalDim p') by positivity]
  have hiso_nonneg := expectedIsolatedNodes_nonneg n hp0.le hp1 (ρ := (n : ℝ) ^ θ) (p' := p')
  rw [Real.norm_of_nonneg (expectedDrones_nonneg n p _ p'), Real.norm_of_nonneg hiso_nonneg]
  exact hle_n.trans ((mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left htsum_le hC₁_pos.le)) hiso_nonneg).trans_eq
    (mul_comm _ _))

/-- Heavy-tail two-sided proportionality `D_n =Θ[atTop] (n * I_n)` when `3 < mobileFractalDim p`
and `gnbFractalDim p' / 4 < θ`. -/
theorem expectedDrones_isTheta_expectedIsolatedNodes_of_three_lt_dim {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    (hdim : 3 < mobileFractalDim p) {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    (fun n : ℕ ↦ expectedDrones n p ((n : ℝ) ^ θ) p') =Θ[atTop]
      (fun n : ℕ ↦ expectedIsolatedNodes n p ((n : ℝ) ^ θ) p') := by
  refine ⟨expectedDrones_isBigO_expectedIsolatedNodes_of_three_lt_dim
    hp0 hp1 hp'0 hp'1 hdim hθ, IsBigO.of_bound 2 ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    eventually_n_exp_le_isolated hp0 hp1 hp'0 hp'1 hθ (by norm_num : (0 : ℝ) < 1 / 2)]
    with n hn hlow_exp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hiso_nonneg := expectedIsolatedNodes_nonneg n hp0.le hp1 (ρ := (n : ℝ) ^ θ) (p' := p')
  have hexp_le1 : Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ θ) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.rpow_nonneg hn_pos.le θ]
  have hhalf := hlow_exp.trans (mul_le_of_le_one_right (by positivity) hexp_le1)
  rw [Real.norm_of_nonneg hiso_nonneg, Real.norm_of_nonneg (expectedDrones_nonneg n p _ p')]
  linarith [expectedDrones_ge_rpow n hp0 hp1 hp'0 hp'1.le θ]

/-- Joint power-law and two-leg exponential tail upper bound on the expected `k`-drone exceedance
count for `gnbFractalDim p' / 4 < θ` and `k ≥ 2`. -/
theorem integral_gnb_minCanyonDrones_ge_powerLaw_le {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ k : ℕ, 2 ≤ k →
      ∫ z, (gnbPoissonLaw ((n : ℝ) ^ θ) p').real
          {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
        ∂mobileIntensityMeasure (n : ℝ) p ≤
        C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' * (k : ℝ) ^ (2 - mobileFractalDim p) *
          Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
            ((k - 1 : ℝ) ^ gnbFractalDim p')) := by
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hstreet⟩ :=
    exists_const_streetTail_le_expectedIsolatedNodes hp0 hp1 hp'0 hp'1 hθ
  refine ⟨C₁, hC₁_pos, N₀, hN₀, fun n hn k hk2 ↦ ?_⟩
  have hn1 : 1 ≤ n := hN₀.trans hn
  have hρ : 0 ≤ (n : ℝ) ^ θ := Real.rpow_nonneg (Nat.cast_nonneg n) θ
  by_cases htrunc : ((k - 1 : ℕ) : ℝ) * radioRange n < 2
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    have hm_trunc : ((m + 1 : ℕ) : ℝ) * radioRange n < 2 := by
      simpa only [(by omega : m + 2 - 1 = m + 1)] using htrunc
    let B : ℝ := Real.exp (-((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
      ((m + 1 : ℝ) ^ gnbFractalDim p'))
    have h1 := integral_gnb_minCanyonDrones_ge_prob_le hn1 (by omega : 1 ≤ m + 2)
      hp0 hp1 hρ hp'0.le hp'1.le (B := B) fun H j x hx ↦ by
        rw [show m + 2 - 1 = m + 1 by omega]
        exact twoLegIsolationProb_truncated_le hn1 hp'0 hp'1 H j hx hm_trunc
    rw [show (((m + 2 : ℕ) : ℝ) - 1) = m + 1 by push_cast; ring,
      show ((m + 2 : ℕ) : ℝ) = (m + 2 : ℝ) by push_cast; ring]
    exact h1.trans (mul_le_mul_of_nonneg_right (hstreet n hn m hm_trunc) (Real.exp_pos _).le)
  · have hae_z : ∀ᵐ z ∂mobileIntensityMeasure (n : ℝ) p,
        (gnbPoissonLaw ((n : ℝ) ^ θ) p').real
          {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)} = 0 := by
      filter_upwards [ae_iff.mpr (mobileIntensityMeasure_compl_support_eq_zero (n : ℝ) p)]
        with z hz
      rcases mem_iUnion.mp hz with ⟨H, _, ⟨dir, rfl⟩, _, ⟨j, rfl⟩, x, hx, rfl⟩
      rw [minCanyonDrones_ge_eq_empty_of_two_le H dir j hx (radioRange_pos hn1) (by omega)
        (not_lt.mp htrunc), measureReal_empty]
    rw [integral_congr_ae hae_z, integral_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC₁_pos.le (expectedIsolatedNodes_nonneg n hp0.le hp1))
      (Real.rpow_nonneg (Nat.cast_nonneg k) _)) (Real.exp_pos _).le

/-- Power-law tail upper bound `∫ z, P(k ≤ minCanyonDrones) ≤ C₁ * (n * I_n) * k ^ (2 - d_F)`
for `gnbFractalDim p' / 4 < θ` and `k ≥ 2`. -/
theorem integral_gnb_minCanyonDrones_ge_rpow_le {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ k : ℕ, 2 ≤ k →
      ∫ z, (gnbPoissonLaw ((n : ℝ) ^ θ) p').real
          {ω_r | k ≤ minCanyonDrones ω_r z (radioRange n)}
        ∂mobileIntensityMeasure (n : ℝ) p ≤
        C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' * (k : ℝ) ^ (2 - mobileFractalDim p) := by
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hbound⟩ :=
    integral_gnb_minCanyonDrones_ge_powerLaw_le hp0 hp1 hp'0 hp'1 hθ
  refine ⟨C₁, hC₁_pos, N₀, hN₀, fun n hn k hk ↦ (hbound n hn k hk).trans ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hN₀.trans hn)
  have hk_sub : 0 ≤ (k : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ k))
  have hq'0 : 0 ≤ (1 - p') / 2 := by linarith
  have hiso_nn := expectedIsolatedNodes_nonneg n hp0.le hp1 (ρ := (n : ℝ) ^ θ) (p' := p')
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  nlinarith [show 0 ≤ ((1 - p') / 2) ^ 4 * (n : ℝ) ^ (θ - gnbFractalDim p' / 2) *
    ((k - 1 : ℝ) ^ gnbFractalDim p') by positivity]

/-- Joint Poisson–Campbell power-law tail bound for `k ≥ 2`. -/
theorem campbell_minCanyonDrones_ge_rpow_le {p p' : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp'0 : 0 < p') (hp'1 : p' < 1)
    {θ : ℝ} (hθ : gnbFractalDim p' / 4 < θ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ (n : ℕ), N₀ ≤ n → ∀ k : ℕ, 2 ≤ k →
      (∫ ω_m, (∫ ω_r,
        (∫ z, (if k ≤ minCanyonDrones ω_r z (radioRange n) then (1 : ℝ) else 0) ∂ω_m)
        ∂gnbPoissonLaw ((n : ℝ) ^ θ) p') ∂mobilePoissonLaw (n : ℝ) p) ≤
        C₁ * expectedIsolatedNodes n p ((n : ℝ) ^ θ) p' * (k : ℝ) ^ (2 - mobileFractalDim p) := by
  obtain ⟨C₁, hC₁_pos, N₀, hN₀, hbound⟩ :=
    integral_gnb_minCanyonDrones_ge_rpow_le hp0 hp1 hp'0 hp'1 hθ
  refine ⟨C₁, hC₁_pos, N₀, hN₀, fun n hn k hk ↦ ?_⟩
  rw [campbell_minCanyonDrones_ge n k hp0 hp1
    (Real.rpow_nonneg (Nat.cast_nonneg n) θ) hp'0.le hp'1.le]
  exact hbound n hn k hk

end Remarks5And6

end Papers.arxiv_2102_03040
