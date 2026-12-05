module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Compactness
public import Papers.arxiv_2106_06470.ConvexEnvelope
public import Papers.arxiv_2106_06470.DefsKInfty
public import Papers.arxiv_2106_06470.LpStepApprox

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# `W^{1,p}_0(a, b)` Relaxation for General `p`-Growth Stored Energies (`arXiv:2106.06470v2`)

Oscillatory `W^{1,p}_0(a, b)` relaxation theorems (`exists_w1p0_relaxation` and its
`L^∞`-preserving rescaled version `exists_w1p0_relaxation_rescaled`) realizing the convex
envelope `W^{**}` of a continuous `p`-growth stored energy `W : ℝ → ℝ` (`Remark 6.2`,
`rmk:W-Wrelax`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».exists_w1p0_relaxation`: `W^{1,p}_0(a, b)` recovery relaxation for
  any `ξ ∈ L^p(a, b)`.
- `Papers.«arxiv-2106.06470».exists_w1p0_relaxation_rescaled`: `L^∞`-preserving rescaled
  `W^{1,p}_0(a, b)` relaxation for `u ∈ W^{1,1}(a, b)` with `‖u‖_{L^∞} ≤ K`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec:upper-limit`, Remark `rmk:W-Wrelax` (`main.tex:1383–1390`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

/-! ### 1. `W^{1,p}_0(a, b)` relaxation lemmas (`Remark 6.2`, `rmk:W-Wrelax`) -/

private lemma exists_tail_integral_lt {a b : ℝ} {ξ f : ℝ → ℝ}
    (hξ : Measurable ξ) (hf : IntegrableOn f (Ioo a b) volume) (hf_nn : ∀ x, 0 ≤ f x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∫ x in Ioo a b, ({y : ℝ | M < |ξ y|}).indicator f x ≤ δ := by
  let μ := volume.restrict (Ioo a b)
  let tail : ℕ → ℝ → ℝ := fun m x ↦ ({y : ℝ | (m : ℝ) + 1 < |ξ y|}).indicator f x
  have hlim : Tendsto (fun m ↦ ∫ x, tail m x ∂μ) atTop (𝓝 0) := by
    have ht : Tendsto (fun m ↦ ∫ x, tail m x ∂μ) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence f
        (fun m ↦ (hf.aestronglyMeasurable.indicator
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp hξ))))
        hf (fun m ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · rw [Real.norm_eq_abs]; by_cases hx : (m : ℝ) + 1 < |ξ x|
        · simp [tail, hx, abs_of_nonneg (hf_nn x)]
        · simp [tail, hx, hf_nn x]
      · obtain ⟨N, hN⟩ := exists_nat_gt |ξ x|
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have hnot : ¬ ((m : ℝ) + 1 < |ξ x|) := not_lt.mpr <| by
          have : (N : ℝ) ≤ m := by exact_mod_cast hm
          linarith
        dsimp [tail]; rw [indicator_of_notMem hnot]
    simpa using ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
  exact ⟨(N : ℝ) + 1, by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg _], (hN N le_rfl).le⟩

private lemma setIntegral_piecewiseSawtooth_eq_convexEnvelope {a b R₀ : ℝ} (hab : a < b)
    {W : ℝ → ℝ} {N K_m : ℕ} (hN : 0 < N) (hKm : 0 < K_m)
    {d θ v₁ v₂ : Fin N → ℝ} (hθ : ∀ j, θ j ∈ Icc (0 : ℝ) 1)
    (hpair : ∀ j, |d j| ≤ R₀ → θ j * W (d j + v₁ j) + (1 - θ j) * W (d j + v₂ j) =
      convexEnvelope W (d j))
    (hs_int : IntegrableOn (fun y ↦
      W ((∑ j : Fin N, (Ico (a + (j : ℝ) * ((b - a) / N))
        (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) y) +
      piecewiseSawtooth a b N K_m θ v₁ v₂ y)) (Ioo a b) volume)
    (hWe_int : IntegrableOn (fun y ↦ convexEnvelope W (∑ j : Fin N,
      (Ico (a + (j : ℝ) * ((b - a) / N))
        (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) y)) (Ioo a b) volume) :
    let h : ℝ := (b - a) / N
    let s := fun x ↦ ∑ j : Fin N, (Ico (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)).indicator
      (fun _ ↦ d j) x
    let z := piecewiseSawtooth a b N K_m θ v₁ v₂
    ∫ x in Ioo a b, ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y)) x =
      ∫ x in Ioo a b, ({y | |s y| ≤ R₀}).indicator (fun y ↦ convexEnvelope W (s y)) x := by
  intro h s z
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)
  have hs_meas : Measurable s :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
  let M : ℕ := N * K_m
  let h' : ℝ := (b - a) / (M : ℝ)
  let P : ℕ → ℝ := fun k ↦ a + (k : ℝ) * h'
  have hh'_pos : 0 < h' := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (Nat.mul_pos hN hKm))
  have hP0 : P 0 = a := by simp [P]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hN hKm).ne'
  have hPM : P M = b := by dsimp [P, h']; field_simp [hM0]; ring
  let fL : ℝ → ℝ := ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y))
  let fR : ℝ → ℝ := ({y | |s y| ≤ R₀}).indicator (fun y ↦ convexEnvelope W (s y))
  have hfL_int : IntegrableOn fL (Ioo a b) volume :=
    hs_int.indicator (measurableSet_le (continuous_abs.measurable.comp hs_meas) measurable_const)
  have hfR_int : IntegrableOn fR (Ioo a b) volume :=
    hWe_int.indicator (measurableSet_le (continuous_abs.measurable.comp hs_meas) measurable_const)
  have hIoo_ii {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume) (k : ℕ) (hk : k < M) :
      IntervalIntegrable g volume (P k) (P (k + 1)) := by
    have hPk : P k ≤ P (k + 1) := by dsimp [P]; push_cast; linarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hPk]
    exact (hg.mono_set (Ioo_subset_Ioo (by dsimp [P]; nlinarith) (by
      have hle : (k : ℝ) + 1 ≤ M := by exact_mod_cast hk
      dsimp [P, h']; push_cast; nlinarith))).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hstep_k (k : Fin M) :
      ∫ x in P k.1..P (k.1 + 1), fL x = ∫ x in P k.1..P (k.1 + 1), fR x := by
    let j : Fin N := ⟨k.1 / K_m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.2 (mul_comm N K_m))⟩
    have hs_on (x : ℝ) (hx : x ∈ Ioo (P k.1) (P (k.1 + 1))) : s x = d j := by
      have hx' : x ∈ Ico (a + (k.1 : ℝ) * h') (a + ((k.1 : ℝ) + 1) * h') :=
        ⟨hx.1.le, by simpa [P] using hx.2⟩
      exact sum_Ico_indicator_eq hh_pos (fun i _ ↦ d i) (mem_Ico_div_of_mem_Ico_mul hab hN hKm hx')
    have hPk : P k.1 ≤ P (k.1 + 1) := by dsimp [P]; push_cast; linarith
    by_cases hdj : |d j| ≤ R₀
    · have hL_ae : EqOn fL (fun x ↦ W (d j + z x)) (Ioo (P k.1) (P (k.1 + 1))) := by
        intro x hx
        have hsx_le : |s x| ≤ R₀ := by rw [hs_on x hx]; exact hdj
        dsimp [fL]; rw [indicator_of_mem hsx_le, hs_on x hx]
      have hL_eq : ∫ x in P k.1..P (k.1 + 1), fL x =
          ∫ x in P k.1..P (k.1 + 1), W (d j + z x) := by
        rw [intervalIntegral.integral_of_le hPk, intervalIntegral.integral_of_le hPk,
          ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        exact setIntegral_congr_fun measurableSet_Ioo hL_ae
      have hR_ae : EqOn fR (fun _ ↦ convexEnvelope W (d j)) (Ioo (P k.1) (P (k.1 + 1))) := by
        intro x hx
        have hsx_le : |s x| ≤ R₀ := by rw [hs_on x hx]; exact hdj
        dsimp [fR]; rw [indicator_of_mem hsx_le, hs_on x hx]
      have hR_eq : ∫ x in P k.1..P (k.1 + 1), fR x = h' * convexEnvelope W (d j) := by
        rw [intervalIntegral.integral_of_le hPk, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
          setIntegral_congr_fun measurableSet_Ioo hR_ae,
          setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hPk]
        dsimp [P]; push_cast; ring
      have res := (intervalIntegral_comp_piecewiseSawtooth (v₁ := v₁) (v₂ := v₂)
        hab hN hKm hθ (fun y ↦ W (d j + y)) k).2
      have hP_succ : P (k.1 + 1) = a + ((k.1 : ℝ) + 1) * h' := by dsimp [P]; push_cast; rfl
      rw [hL_eq, hR_eq, show P k.1 = a + (k.1 : ℝ) * h' from rfl, hP_succ]
      change ∫ (t : ℝ) in a + (k.1 : ℝ) * h'..a + ((k.1 : ℝ) + 1) * h',
          W (d j + piecewiseSawtooth a b N K_m θ v₁ v₂ t) =
        h' * convexEnvelope W (d j)
      exact res.trans (by rw [hpair j hdj])
    · have hLR_ae : EqOn fL fR (Ioo (P k.1) (P (k.1 + 1))) := by
        intro x hx
        have hnot : ¬ |s x| ≤ R₀ := by rw [hs_on x hx]; exact hdj
        dsimp [fL, fR]; rw [indicator_of_notMem hnot, indicator_of_notMem hnot]
      rw [intervalIntegral.integral_of_le hPk, intervalIntegral.integral_of_le hPk,
        ← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact setIntegral_congr_fun measurableSet_Ioo hLR_ae
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc.symm, ← setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    ← intervalIntegral.integral_of_le hab.le, ← intervalIntegral.integral_of_le hab.le,
    ← hP0, ← hPM, ← intervalIntegral.sum_integral_adjacent_intervals (hIoo_ii hfL_int),
    ← intervalIntegral.sum_integral_adjacent_intervals (hIoo_ii hfR_int),
    ← Fin.sum_univ_eq_sum_range _ M, ← Fin.sum_univ_eq_sum_range _ M]
  exact Finset.sum_congr rfl fun k _ ↦ hstep_k k

private lemma exists_good_step_approx {a b p C : ℝ} (hab : a < b) (hp : 1 ≤ p) (hC : 0 ≤ C)
    {W : ℝ → ℝ} (hW_nn : ∀ r, 0 ≤ W r) (hW_env_bdd : ∀ r, convexEnvelope W r ≤ C * |r| ^ p + C)
    {ξ' : ℝ → ℝ} (hξ' : MemLp ξ' (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (N : ℕ) (d : Fin N → ℝ), 0 < N ∧
      (eLpNorm (fun x ↦ ξ' x - ∑ j : Fin N, (Ico (a + (j : ℝ) * ((b - a) / N))
        (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) x)
        (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal < η ∧
      ∫ x in Ioo a b, convexEnvelope W (∑ j : Fin N, (Ico (a + (j : ℝ) * ((b - a) / N))
        (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) x) ≤
        (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ / 8 := by
  let μ := volume.restrict (Ioo a b)
  let stepFun : (N : ℕ) → (Fin N → ℝ) → ℝ → ℝ := fun N d x ↦ ∑ j : Fin N,
    (Ico (a + (j : ℝ) * ((b - a) / N)) (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator
      (fun _ ↦ d j) x
  choose N_m d_m hN_m hlp_m using fun m : ℕ ↦
    exists_step_eLpNorm_sub_lt hab hp hξ' (lt_min hη (by positivity : 0 < 1 / ((m : ℝ) + 1)))
  have hs_mem (m : ℕ) : MemLp (stepFun (N_m m) (d_m m)) (ENNReal.ofReal p) μ :=
    memLp_stepFun a b p (N_m m) (d_m m)
  have hlim_lp : Tendsto (fun m ↦ eLpNorm (stepFun (N_m m) (d_m m) - ξ')
      (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
    have hinv : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
        ((tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun _ ↦ zero_le) fun m ↦ ?_
    rw [eLpNorm_sub_comm (f := stepFun (N_m m) (d_m m)) (g := ξ'),
      ← ENNReal.ofReal_toReal (hξ'.sub (hs_mem m)).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal ((hlp_m m).le.trans (min_le_right _ _))
  have hlim_env := tendsto_integral_comp_of_tendsto_eLpNorm hp hC (continuous_convexEnvelope hW_nn)
    (convexEnvelope_nonneg hW_nn) hW_env_bdd hs_mem hξ' hlim_lp
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (hlim_env.eventually (gt_mem_nhds
    (lt_add_of_pos_right (∫ x in Ioo a b, convexEnvelope W (ξ' x)) (by positivity : 0 < δ / 8))))
  exact ⟨N_m m₀, d_m m₀, hN_m m₀, (hlp_m m₀).trans_le (min_le_left _ _), (hm₀ m₀ le_rfl).le⟩

private lemma relaxation_lam_bound {a b p C δ R_half R₀ B ε₀ ε₁ A₁ A₂ A₃ A_tot M_rad lam : ℝ}
    (hab : a < b) (hp0 : 0 < p) (hC : 0 < C) (hδ : 0 < δ) (_hε₀_pos : 0 < ε₀)
    (hε₁_pos : 0 < ε₁) (hε₁_le1 : ε₁ ≤ 1) (hε₁_le2 : ε₁ ≤ ε₀ / 2)
    (hR_half_ge1 : 1 ≤ R_half) (hR₀ : R₀ = 2 * R_half) (hA₁ : A₁ = C * 2 ^ p)
    (hA₂ : A₂ = (C * 2 ^ p * (R₀ + B) ^ p + C) / ε₁ ^ p) (hA₃ : A₃ = C * R_half ^ p + C)
    (hA_tot : A_tot = A₁ + A₂ + A₃ + 1) (hM_rad : M_rad = R₀ + B + 1)
    {W : ℝ → ℝ} (hW_cont : Continuous W) (hW_nn : ∀ r, 0 ≤ W r)
    (hW_gr : ∀ r, W r ≤ C * |r| ^ p + C)
    (hW_uc : ∀ x ∈ Icc (-M_rad) M_rad, ∀ y ∈ Icc (-M_rad) M_rad,
      dist x y < ε₀ → dist (W x) (W y) < δ / (16 * (b - a)))
    {ξ' s z tailFun : ℝ → ℝ}
    (hξ' : MemLp ξ' (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hξ'_meas : Measurable ξ') (hs_meas : Measurable s)
    (hs_mem : MemLp s (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hz_mem : MemLp z (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    (hz_bdd : ∀ x, |z x| ≤ B) (hz_zero_of_large : ∀ x ∈ Ioo a b, R₀ < |s x| → z x = 0)
    (htail_eq : ∀ x, tailFun x = C * |ξ' x| ^ p + C)
    (htail_int : IntegrableOn tailFun (Ioo a b) volume)
    (htail_le : ∫ x in Ioo a b, ({y : ℝ | R_half < |ξ' y|}).indicator tailFun x ≤ δ / 16)
    (hWsz_int : IntegrableOn (fun y ↦ W (s y + z y)) (Ioo a b) volume)
    (hs_ind_le : ∫ x in Ioo a b, ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y)) x ≤
      (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ / 8)
    (hd_lp : (eLpNorm (ξ' - s) (ENNReal.ofReal p) (volume.restrict (Ioo a b))).toReal ^ p ≤
      δ / (16 * A_tot))
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hlam_close : (1 - lam) * M_rad < ε₀ / 2) :
    ∫ x in Ioo a b, W (lam * (ξ' x + z x)) ≤
      (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ := by
  let μ := volume.restrict (Ioo a b)
  have hB_nn : 0 ≤ B := (abs_nonneg (z 0)).trans (hz_bdd 0)
  have hR_half_nn : 0 ≤ R_half := zero_le_one.trans hR_half_ge1
  have hR₀_nn : 0 ≤ R₀ := by rw [hR₀]; positivity
  have hA₁_nn : 0 ≤ A₁ := by rw [hA₁]; positivity
  have hA₂_nn : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hA₃_nn : 0 ≤ A₃ := by rw [hA₃]; positivity
  have hA_tot_pos : 0 < A_tot := by rw [hA_tot]; positivity
  have hW_lam_int : IntegrableOn (fun x ↦ W (lam * (ξ' x + z x))) (Ioo a b) volume :=
    integrableOn_of_pGrowth hp0 hW_cont hW_nn hW_gr ((hξ'.add hz_mem).const_smul lam)
  have hpt_W : ∀ x ∈ Ioo a b, W (lam * (ξ' x + z x)) ≤
      ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y)) x +
        δ / (16 * (b - a)) + (A₁ + A₂ + A₃) * |ξ' x - s x| ^ p +
        ({y | R_half < |ξ' y|}).indicator tailFun x := fun x hx ↦ by
    have h1_nn : 0 ≤ ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y)) x := by
      by_cases hs : |s x| ≤ R₀ <;> simp [hs, hW_nn]
    have h2_nn : 0 ≤ δ / (16 * (b - a)) := by have := sub_pos.mpr hab; positivity
    have h3_nn : 0 ≤ (A₁ + A₂ + A₃) * |ξ' x - s x| ^ p := by positivity
    have h4_nn : 0 ≤ ({y | R_half < |ξ' y|}).indicator tailFun x := by
      by_cases hR : R_half < |ξ' x|
      · rw [indicator_of_mem hR, htail_eq]; positivity
      · rw [indicator_of_notMem hR]
    rcases le_or_gt |s x| R₀ with hsR₀ | hsR₀
    · rcases le_or_gt |ξ' x - s x| ε₁ with hdiff | hdiff
      · have hsx_mem : s x + z x ∈ Icc (-M_rad) M_rad := abs_le.mp <|
          (abs_add_le _ _).trans (by rw [hM_rad]; linarith [hz_bdd x])
        have hξz_le : |ξ' x + z x| ≤ M_rad := by
          calc |ξ' x + z x| = |(ξ' x - s x) + (s x + z x)| := by ring_nf
            _ ≤ |ξ' x - s x| + (|s x| + |z x|) :=
                (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
            _ ≤ 1 + (R₀ + B) :=
                add_le_add (hdiff.trans hε₁_le1) (add_le_add hsR₀ (hz_bdd x))
            _ = M_rad := by rw [hM_rad]; ring
        have hlam_mem : lam * (ξ' x + z x) ∈ Icc (-M_rad) M_rad := abs_le.mp <| by
          rw [abs_mul, abs_of_nonneg hlam0]
          exact (mul_le_of_le_one_left (abs_nonneg _) hlam1).trans hξz_le
        have hdist : dist (lam * (ξ' x + z x)) (s x + z x) < ε₀ := by
          rw [Real.dist_eq, show lam * (ξ' x + z x) - (s x + z x) =
              -(1 - lam) * (ξ' x + z x) + (ξ' x - s x) by ring]
          have h1 : |-(1 - lam) * (ξ' x + z x)| ≤ (1 - lam) * M_rad := by
            rw [abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hlam1)]
            exact mul_le_mul_of_nonneg_left hξz_le (sub_nonneg.mpr hlam1)
          have h2 : |ξ' x - s x| ≤ ε₀ / 2 := hdiff.trans hε₁_le2
          exact (abs_add_le _ _).trans_lt (by linarith)
        have huc := (abs_sub_le_iff.mp (hW_uc _ hlam_mem _ hsx_mem hdist).le).1
        rw [indicator_of_mem hsR₀]; linarith
      · have hrpow_ε₁ : ε₁ ^ p ≤ |ξ' x - s x| ^ p :=
          Real.rpow_le_rpow hε₁_pos.le hdiff.le hp0.le
        have hA2_bd : C * 2 ^ p * (R₀ + B) ^ p + C ≤ A₂ * |ξ' x - s x| ^ p := by
          have h1 : A₂ * ε₁ ^ p = C * 2 ^ p * (R₀ + B) ^ p + C := by
            rw [hA₂]; exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε₁_pos p).ne'
          nlinarith [mul_le_mul_of_nonneg_left hrpow_ε₁ hA₂_nn]
        have hsz : |s x + z x| ^ p ≤ (R₀ + B) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hsR₀ (hz_bdd x)))
            hp0.le
        have hlam_abs : |lam * (ξ' x + z x)| ≤ |ξ' x + z x| := by
          rw [abs_mul, abs_of_nonneg hlam0]; exact mul_le_of_le_one_left (abs_nonneg _) hlam1
        have h1 := (hW_gr (lam * (ξ' x + z x))).trans (add_le_add (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (abs_nonneg _) hlam_abs hp0.le).trans
            (abs_add_rpow_le hp0.le (ξ' x + z x) (s x + z x))) hC.le) le_rfl)
        rw [show (ξ' x + z x) - (s x + z x) = ξ' x - s x by ring] at h1
        have h2 : C * (2 ^ p * (|ξ' x - s x| ^ p + |s x + z x| ^ p)) + C ≤
            A₁ * |ξ' x - s x| ^ p + (C * 2 ^ p * (R₀ + B) ^ p + C) := by
          rw [hA₁]; nlinarith [mul_le_mul_of_nonneg_left hsz (by positivity : 0 ≤ C * 2 ^ p)]
        have h3_le : (A₁ + A₂) * |ξ' x - s x| ^ p ≤ (A₁ + A₂ + A₃) * |ξ' x - s x| ^ p :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₃_nn)
            (Real.rpow_nonneg (abs_nonneg _) _)
        linarith
    · rw [hz_zero_of_large x hx hsR₀, add_zero]
      have hlam_abs : |lam * ξ' x| ≤ |ξ' x| := by
        rw [abs_mul, abs_of_nonneg hlam0]; exact mul_le_of_le_one_left (abs_nonneg _) hlam1
      have hWlam : W (lam * ξ' x) ≤ tailFun x := (hW_gr _).trans <| by
        rw [htail_eq x]
        exact add_le_add
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hlam_abs hp0.le) hC.le)
          le_rfl
      rcases le_or_gt |ξ' x| R_half with hξR | hξR
      · have hdiff_ge : 1 ≤ |ξ' x - s x| := by
          have : |s x| - |ξ' x| ≤ |ξ' x - s x| := by
            rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          linarith
        have hdiff_pow : 1 ≤ |ξ' x - s x| ^ p := by
          simpa using Real.rpow_le_rpow zero_le_one hdiff_ge hp0.le
        have hWξ : tailFun x ≤ A₃ := by
          rw [htail_eq x, hA₃]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) hξR hp0.le) hC.le) le_rfl
        have hA3_le : A₃ ≤ (A₁ + A₂ + A₃) * |ξ' x - s x| ^ p :=
          (le_mul_of_one_le_right hA₃_nn hdiff_pow).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hA₁_nn hA₂_nn))
              (Real.rpow_nonneg (abs_nonneg _) _))
        linarith
      · rw [indicator_of_notMem (not_le.mpr hsR₀), zero_add, indicator_of_mem hξR]
        linarith
  let f₁ : ℝ → ℝ := ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y))
  let f₂ : ℝ → ℝ := fun _ ↦ δ / (16 * (b - a))
  let f₃ : ℝ → ℝ := fun x ↦ (A₁ + A₂ + A₃) * |ξ' x - s x| ^ p
  let f₄ : ℝ → ℝ := ({y | R_half < |ξ' y|}).indicator tailFun
  have hconst_int : IntegrableOn f₂ (Ioo a b) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hdiff_int : IntegrableOn f₃ (Ioo a b) volume :=
    (integral_abs_rpow_eq hp0 (hξ'.sub hs_mem)).1.const_mul _
  have hind1_int : IntegrableOn f₁ (Ioo a b) volume :=
    hWsz_int.indicator (measurableSet_le (continuous_abs.measurable.comp hs_meas) measurable_const)
  have hind2_int : IntegrableOn f₄ (Ioo a b) volume :=
    htail_int.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hξ'_meas))
  have hRHS_int : IntegrableOn (f₁ + f₂ + f₃ + f₄) (Ioo a b) volume :=
    ((hind1_int.add hconst_int).add hdiff_int).add hind2_int
  have hint_mono :=
    setIntegral_mono_on hW_lam_int hRHS_int measurableSet_Ioo (fun x hx ↦ hpt_W x hx)
  have ha1 : ∫ x in Ioo a b, (f₁ + f₂ + f₃ + f₄) x =
      (∫ x in Ioo a b, (f₁ + f₂ + f₃) x) + ∫ x in Ioo a b, f₄ x := by
    change ∫ x in Ioo a b, (f₁ + f₂ + f₃) x + f₄ x = _
    exact integral_add ((hind1_int.add hconst_int).add hdiff_int) hind2_int
  have ha2 : ∫ x in Ioo a b, (f₁ + f₂ + f₃) x =
      (∫ x in Ioo a b, (f₁ + f₂) x) + ∫ x in Ioo a b, f₃ x := by
    change ∫ x in Ioo a b, (f₁ + f₂) x + f₃ x = _
    exact integral_add (hind1_int.add hconst_int) hdiff_int
  have ha3 : ∫ x in Ioo a b, (f₁ + f₂) x =
      (∫ x in Ioo a b, f₁ x) + ∫ x in Ioo a b, f₂ x := by
    change ∫ x in Ioo a b, f₁ x + f₂ x = _
    exact integral_add hind1_int hconst_int
  have h2 : ∫ x in Ioo a b, f₂ x = δ / 16 := by
    dsimp only [f₂]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hab.le]
    have hba0 : b - a ≠ 0 := (sub_pos.mpr hab).ne'
    field_simp [hba0]
  have h3 : ∫ x in Ioo a b, f₃ x ≤ δ / 16 := by
    dsimp only [f₃]
    rw [integral_const_mul]
    change (A₁ + A₂ + A₃) * ∫ x, |(ξ' - s) x| ^ p ∂μ ≤ δ / 16
    rw [(integral_abs_rpow_eq hp0 (hξ'.sub hs_mem)).2]
    calc (A₁ + A₂ + A₃) * (eLpNorm (ξ' - s) (ENNReal.ofReal p) μ).toReal ^ p
        ≤ A_tot * (δ / (16 * A_tot)) :=
          mul_le_mul (by linarith) hd_lp (Real.rpow_nonneg ENNReal.toReal_nonneg _)
            hA_tot_pos.le
      _ = δ / 16 := by
          calc A_tot * (δ / (16 * A_tot)) = (δ / 16) * (A_tot / A_tot) := by ring
            _ = δ / 16 := by rw [div_self hA_tot_pos.ne', mul_one]
  calc ∫ x in Ioo a b, W (lam * (ξ' x + z x))
      ≤ ((∫ x in Ioo a b, f₁ x) + ∫ x in Ioo a b, f₂ x) +
          (∫ x in Ioo a b, f₃ x) + ∫ x in Ioo a b, f₄ x := by
        rwa [ha1, ha2, ha3] at hint_mono
    _ ≤ ((∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ / 8 + δ / 16) + δ / 16 + δ / 16 := by
        rw [h2]; exact add_le_add (add_le_add (add_le_add hs_ind_le le_rfl) h3) htail_le
    _ ≤ (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ := by linarith

private lemma exists_single_w1p0_relaxation_core {a b K p c C : ℝ} (hab : a < b)
    {W : ℝ → ℝ} (hW : IsPGrowthStoredEnergy W p c C) [Fact (1 ≤ ENNReal.ofReal p)]
    {ξ : ℝ → ℝ} (hξ : MemLp ξ (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : W1p0 volume (iooOpens a b) (ENNReal.ofReal p),
      eLpNorm (W1p.value (v : W1p volume (iooOpens a b) (ENNReal.ofReal p))) ⊤
        (volume.restrict (Ioo a b)) ≤ ENNReal.ofReal δ ∧
      ‖W1p.value (v : W1p volume (iooOpens a b) (ENNReal.ofReal p))‖ ≤ δ ∧
      ∫ x in Ioo a b,
        W (ξ x + (W1p.gradient (v : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x) ≤
          (∫ x in Ioo a b, convexEnvelope W (ξ x)) + δ ∧
      (0 < K →
        let δv := (eLpNorm (W1p.value (v : W1p volume (iooOpens a b) (ENNReal.ofReal p))) ⊤
          (volume.restrict (Ioo a b))).toReal
        let lam := K / (K + δv)
        ∫ x in Ioo a b, W (lam * (ξ x +
          (W1p.gradient (v : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x)) ≤
            (∫ x in Ioo a b, convexEnvelope W (ξ x)) + δ) := by
  classical
  obtain ⟨hW_cont, hp, -, hC, -, hW_nn, hW_gr⟩ := (isPGrowthStoredEnergy_iff _ _ _ _).mp hW
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let μ := volume.restrict (Ioo a b)
  let ξ' : ℝ → ℝ := hξ.aestronglyMeasurable.mk ξ
  have hξ_ae : ξ =ᵐ[μ] ξ' := hξ.aestronglyMeasurable.ae_eq_mk
  have hξ'_meas : Measurable ξ' := hξ.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hξ' : MemLp ξ' (ENNReal.ofReal p) μ := hξ.ae_eq hξ_ae
  let tailFun : ℝ → ℝ := fun x ↦ C * |ξ' x| ^ p + C
  have htail_int : IntegrableOn tailFun (Ioo a b) volume :=
    ((integral_abs_rpow_eq hp0 hξ').1.const_mul C).add
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
  obtain ⟨R_half, hR_half_ge1, htail_le⟩ := exists_tail_integral_lt hξ'_meas htail_int
    (fun _ ↦ by dsimp [tailFun]; positivity) (by positivity : 0 < δ / 16)
  let R₀ : ℝ := 2 * R_half
  obtain ⟨M_R, hMR_nn, hbdd_env⟩ := exists_two_point_convexEnvelope_bdd hW (by positivity : 0 ≤ R₀)
  let B : ℝ := M_R + R₀
  have hB_nn : 0 ≤ B := add_nonneg hMR_nn (by positivity)
  obtain ⟨ε₀, hε₀_pos, hW_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := -(R₀ + B + 1)) (b := R₀ + B + 1)).uniformContinuousOn_of_continuous
      hW_cont.continuousOn) (δ / (16 * (b - a))) (by positivity)
  let ε₁ : ℝ := min 1 (ε₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min zero_lt_one (half_pos hε₀_pos)
  let A₁ : ℝ := C * 2 ^ p
  let A₂ : ℝ := (C * 2 ^ p * (R₀ + B) ^ p + C) / ε₁ ^ p
  let A₃ : ℝ := C * R_half ^ p + C
  let A_tot : ℝ := A₁ + A₂ + A₃ + 1
  let η : ℝ := (δ / (16 * A_tot)) ^ (1 / p)
  have hη_pos : 0 < η := Real.rpow_pos_of_pos (by dsimp [A_tot, A₁, A₂, A₃]; positivity) _
  obtain ⟨N, d, hN_pos, hd_lp, hstep_env_le⟩ := exists_good_step_approx hab hp.le hC.le hW_nn
    (fun r ↦ (convexEnvelope_growth hW r).2) hξ' hη_pos hδ
  let s : ℝ → ℝ := fun x ↦ ∑ j : Fin N, (Ico (a + (j : ℝ) * ((b - a) / N))
    (a + ((j : ℝ) + 1) * ((b - a) / N))).indicator (fun _ ↦ d j) x
  have hs_meas : Measurable s :=
    Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ico
  let h : ℝ := (b - a) / N
  have hh_pos : 0 < h := div_pos hba_pos (Nat.cast_pos.mpr hN_pos)
  have hpiece : ∃ (θ v₁ v₂ : Fin N → ℝ),
      (∀ j, θ j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, θ j * v₁ j + (1 - θ j) * v₂ j = 0) ∧
      (∀ j, |v₁ j| ≤ B ∧ |v₂ j| ≤ B) ∧
      (∀ j, |d j| ≤ R₀ → θ j * W (d j + v₁ j) + (1 - θ j) * W (d j + v₂ j) =
        convexEnvelope W (d j)) ∧
      (∀ j, ¬|d j| ≤ R₀ → v₁ j = 0 ∧ v₂ j = 0) := by
    let θ₀ : Fin N → ℝ := fun j ↦
      if hj : |d j| ≤ R₀ then (hbdd_env (d j) (abs_le.mp hj)).choose else 0
    let v₁₀ : Fin N → ℝ := fun j ↦
      if hj : |d j| ≤ R₀ then (hbdd_env (d j) (abs_le.mp hj)).choose_spec.2.choose - d j else 0
    let v₂₀ : Fin N → ℝ := fun j ↦ if hj : |d j| ≤ R₀ then
      (hbdd_env (d j) (abs_le.mp hj)).choose_spec.2.choose_spec.choose - d j else 0
    refine ⟨θ₀, v₁₀, v₂₀, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · dsimp only [θ₀]; split_ifs with hj
      · exact (hbdd_env (d j) (abs_le.mp hj)).choose_spec.1
      · exact ⟨le_rfl, zero_le_one⟩
    · dsimp only [θ₀, v₁₀, v₂₀]; split_ifs with hj
      · linarith [(hbdd_env (d j) (abs_le.mp hj)).choose_spec.2.choose_spec.choose_spec.2.2.1]
      · ring
    · dsimp only [v₁₀, v₂₀]; split_ifs with hj
      · have hs := (hbdd_env (d j) (abs_le.mp hj)).choose_spec.2.choose_spec.choose_spec
        exact ⟨(abs_sub _ _).trans (add_le_add hs.1 hj), (abs_sub _ _).trans (add_le_add hs.2.1 hj)⟩
      · exact ⟨by simpa using hB_nn, by simpa using hB_nn⟩
    · simp only [θ₀, v₁₀, v₂₀, hj, ↓reduceDIte, add_sub_cancel]
      exact (hbdd_env (d j) (abs_le.mp hj)).choose_spec.2.choose_spec.choose_spec.2.2.2
    · dsimp only [v₁₀, v₂₀]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        dite_eq_right_iff.mpr (fun h ↦ absurd h hj)]; exact ⟨rfl, rfl⟩
  obtain ⟨θ, v₁, v₂, hθ_mem, hzero, hv_bd, hW_env_pair, hv_zero_large⟩ := hpiece
  let M_rad : ℝ := R₀ + B + 1
  let T : ℝ := max (B * (b - a) / (N * δ))
    (max (B * (b - a) ^ (1 + 1 / p) / (N * δ))
      (if 0 < K then (B * (b - a) * M_rad) / (N * K * (ε₀ / 2)) else 0))
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt T
  let K_m : ℕ := K₀ + 1
  have hKm_pos : 0 < K_m := Nat.succ_pos K₀
  have hKm_gt : T < K_m := hK₀.trans (by exact_mod_cast Nat.lt_succ_self K₀)
  let h' : ℝ := (b - a) / ((N * K_m : ℕ) : ℝ)
  have hh'_pos : 0 < h' := div_pos hba_pos (Nat.cast_pos.mpr (Nat.mul_pos hN_pos hKm_pos))
  have hBh'_le : B * h' ≤ δ := by
    have h1 := (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans hKm_gt.le)
    dsimp [h']; push_cast; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hBLp_le : (b - a) ^ (1 / p) * (B * h') ≤ δ := by
    have h1 := (div_le_iff₀ (by positivity)).mp
      (((le_max_left _ _).trans (le_max_right _ _)).trans hKm_gt.le)
    have hpow : (b - a) ^ (1 / p) * (b - a) = (b - a) ^ (1 + 1 / p) := by
      rw [Real.rpow_add hba_pos, Real.rpow_one]; ring
    dsimp [h']; push_cast
    calc (b - a) ^ (1 / p) * (B * ((b - a) / ((N : ℝ) * K_m)))
        = (B * (b - a) ^ (1 + 1 / p)) / ((N : ℝ) * K_m) := by rw [← hpow]; ring
      _ ≤ δ := (div_le_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨V, hV_grad, hV_top, hV_lp⟩ :=
    w1p0_of_piecewiseSawtooth hab hp.le hN_pos hKm_pos hθ_mem hzero hB_nn hv_bd
  let z := piecewiseSawtooth a b N K_m θ v₁ v₂
  have hz_meas : Measurable z := measurable_piecewiseSawtooth a b N K_m θ v₁ v₂
  have hz_bdd : ∀ x, |z x| ≤ B := abs_piecewiseSawtooth_le hab N K_m θ v₁ v₂ hB_nn hv_bd
  have hz_zero_of_large : ∀ x ∈ Ioo a b, R₀ < |s x| → z x = 0 := fun x hx hR ↦ by
    obtain ⟨hm₀_lt, hm₀_mem⟩ := nat_floor_Ico_mem hab (Nat.mul_pos hN_pos hKm_pos) hx
    let m₀ : ℕ := Nat.floor ((x - a) / h')
    let mFin : Fin (N * K_m) := ⟨m₀, hm₀_lt⟩
    change x ∈ Ico (a + (mFin.1 : ℝ) * h') (a + ((mFin.1 : ℝ) + 1) * h') at hm₀_mem
    let jFin : Fin N :=
      ⟨m₀ / K_m, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hm₀_lt (mul_comm N K_m))⟩
    have hs_eq : s x = d jFin :=
      sum_Ico_indicator_eq hh_pos (fun k _ ↦ d k)
        (mem_Ico_div_of_mem_Ico_mul hab hN_pos hKm_pos hm₀_mem)
    have hnot_dj : ¬|d jFin| ≤ R₀ := not_le.mpr (hs_eq ▸ hR)
    change piecewiseSawtooth a b N K_m θ v₁ v₂ x = 0
    rw [piecewiseSawtooth_def, sum_Ico_indicator_eq hh'_pos _ hm₀_mem]
    split_ifs
    · exact (hv_zero_large jFin hnot_dj).1
    · exact (hv_zero_large jFin hnot_dj).2
  have hs_mem : MemLp s (ENNReal.ofReal p) μ := memLp_stepFun a b p N d
  have hz_mem : MemLp z (ENNReal.ofReal p) μ :=
    MemLp.of_bound hz_meas.aestronglyMeasurable B (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact hz_bdd x)
  have hWsz_int : IntegrableOn (fun y ↦ W (s y + z y)) (Ioo a b) volume :=
    integrableOn_of_pGrowth hp0 hW_cont hW_nn (fun r ↦ (hW_gr r).2) (hs_mem.add hz_mem)
  have hs_ind_eq := setIntegral_piecewiseSawtooth_eq_convexEnvelope (R₀ := R₀) hab
    hN_pos hKm_pos hθ_mem hW_env_pair hWsz_int (integrableOn_of_pGrowth hp0
      (continuous_convexEnvelope hW_nn) (convexEnvelope_nonneg hW_nn)
      (fun r ↦ (convexEnvelope_growth hW r).2) hs_mem)
  have hs_ind_le : ∫ x in Ioo a b, ({y | |s y| ≤ R₀}).indicator (fun y ↦ W (s y + z y)) x ≤
      (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ / 8 := by
    rw [hs_ind_eq]
    have hW_s_int := integrableOn_of_pGrowth hp0 (continuous_convexEnvelope hW_nn)
      (convexEnvelope_nonneg hW_nn) (fun r ↦ (convexEnvelope_growth hW r).2) hs_mem
    refine (setIntegral_mono_on
      (hW_s_int.indicator
        (measurableSet_le (continuous_abs.measurable.comp hs_meas) measurable_const))
      hW_s_int measurableSet_Ioo fun x _ ↦ ?_).trans hstep_env_le
    by_cases hx : |s x| ≤ R₀
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]; exact convexEnvelope_nonneg hW_nn _
  have hd_lp_pow : (eLpNorm (ξ' - s) (ENNReal.ofReal p) μ).toReal ^ p ≤
      δ / (16 * A_tot) :=
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hd_lp.le hp0.le).trans_eq <| by
      dsimp [η]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp0.ne',
        Real.rpow_one]
  have hlam_core : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → (1 - lam) * M_rad < ε₀ / 2 →
      ∫ x in Ioo a b, W (lam * (ξ' x + z x)) ≤
        (∫ x in Ioo a b, convexEnvelope W (ξ' x)) + δ := fun lam hlam0 hlam1 hlam_close ↦
    relaxation_lam_bound hab hp0 hC hδ hε₀_pos hε₁_pos (min_le_left _ _) (min_le_right _ _)
      hR_half_ge1 rfl rfl rfl rfl rfl rfl hW_cont hW_nn (fun r ↦ (hW_gr r).2) hW_uc hξ'
      hξ'_meas hs_meas hs_mem hz_mem hz_bdd hz_zero_of_large (fun _ ↦ rfl) htail_int htail_le
      hWsz_int hs_ind_le hd_lp_pow hlam0 hlam1 hlam_close
  have hcongr_env : ∫ x in Ioo a b, convexEnvelope W (ξ x) =
      ∫ x in Ioo a b, convexEnvelope W (ξ' x) :=
    integral_congr_ae (hξ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hcongr_lam (lam : ℝ) : ∫ x in Ioo a b, W (lam * (ξ x +
      (W1p.gradient (V : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x)) =
      ∫ x in Ioo a b, W (lam * (ξ' x + z x)) :=
    integral_congr_ae ((hξ_ae.and hV_grad).mono fun x ⟨h1, h2⟩ ↦ by dsimp only; rw [h1, h2])
  refine ⟨V, hV_top.trans (ENNReal.ofReal_le_ofReal hBh'_le), hV_lp.trans hBLp_le, ?_, ?_⟩
  · have h1mul : ∫ x in Ioo a b, W (ξ x +
        (W1p.gradient (V : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x) =
        ∫ x in Ioo a b, W (1 * (ξ x +
          (W1p.gradient (V : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x)) := by
      simp only [one_mul]
    rw [h1mul, hcongr_lam 1, hcongr_env]
    exact hlam_core 1 zero_le_one le_rfl (by linarith)
  · intro hK_pos
    let δv := (eLpNorm (W1p.value (V : W1p volume (iooOpens a b) (ENNReal.ofReal p))) ⊤ μ).toReal
    let lam := K / (K + δv)
    have hδv_nn : 0 ≤ δv := ENNReal.toReal_nonneg
    have hδv_le : δv ≤ B * h' :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hV_top).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hB_nn hh'_pos.le))
    have hlam_close : (1 - lam) * M_rad < ε₀ / 2 := by
      have hT : (B * (b - a) * M_rad) / (N * K * (ε₀ / 2)) < K_m := by
        have hle : (if 0 < K then (B * (b - a) * M_rad) / (N * K * (ε₀ / 2)) else 0) ≤ T :=
          (le_max_right _ _).trans (le_max_right _ _)
        rw [ite_eq_left hK_pos] at hle
        exact hle.trans_lt hKm_gt
      have hdiv : B * (b - a) * M_rad < (K_m : ℝ) * ((N : ℝ) * K * (ε₀ / 2)) :=
        (div_lt_iff₀ (by positivity)).mp hT
      have hBh'_bd : B * h' * M_rad < K * (ε₀ / 2) := by
        have hNK_pos : (0 : ℝ) < ((N * K_m : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hN_pos hKm_pos)
        have h1 : (K_m : ℝ) * ((N : ℝ) * K * (ε₀ / 2)) =
            (K * (ε₀ / 2)) * ((N * K_m : ℕ) : ℝ) := by
          rw [Nat.cast_mul]; ring
        calc B * h' * M_rad
            = (B * (b - a) * M_rad) / ((N * K_m : ℕ) : ℝ) := by dsimp only [h']; ring
          _ < ((K_m : ℝ) * ((N : ℝ) * K * (ε₀ / 2))) / ((N * K_m : ℕ) : ℝ) :=
              div_lt_div_of_pos_right hdiv hNK_pos
          _ = K * (ε₀ / 2) := by rw [h1, mul_div_cancel_right₀ _ hNK_pos.ne']
      have hsub_lam : 1 - lam = δv / (K + δv) := by
        dsimp only [lam]
        rw [one_sub_div (by linarith), add_sub_cancel_left]
      rw [hsub_lam]
      calc (δv / (K + δv)) * M_rad ≤ (δv / K) * M_rad := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hδv_nn hK_pos (by linarith)) (by positivity)
        _ = (δv * M_rad) / K := by ring
        _ ≤ (B * h' * M_rad) / K := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hδv_le (by positivity)) hK_pos.le
        _ < (K * (ε₀ / 2)) / K := div_lt_div_of_pos_right hBh'_bd hK_pos
        _ = ε₀ / 2 := mul_div_cancel_left₀ _ hK_pos.ne'
    dsimp only; rw [hcongr_lam lam, hcongr_env]
    exact hlam_core lam (by positivity) ((div_le_one (by linarith)).mpr (by linarith)) hlam_close

/-- **Remark 6.2 (`rmk:W-Wrelax`, `main.tex:1383–1390`)**: every `ξ ∈ L^p(a, b)` admits a sequence
`v_n ∈ W^{1,p}_0(a, b)` converging to `0` in `L^∞(a, b)` and `L^p(a, b)` such that
`limsup_n ∫_a^b W(ξ + v_n') ≤ ∫_a^b W^{**}(ξ)`. -/
theorem exists_w1p0_relaxation {a b p c C : ℝ} (hab : a < b)
    {W : ℝ → ℝ} (hW : IsPGrowthStoredEnergy W p c C) {ξ : ℝ → ℝ}
    (hξ : MemLp ξ (ENNReal.ofReal p) (volume.restrict (Ioo a b)))
    [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ vSeq : ℕ → W1p0 volume (iooOpens a b) (ENNReal.ofReal p),
      Tendsto (fun n ↦ eLpNorm (W1p.value (vSeq n : W1p volume (iooOpens a b) (ENNReal.ofReal p)))
        ⊤ (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖W1p.value (vSeq n : W1p volume (iooOpens a b) (ENNReal.ofReal p))‖)
        atTop (𝓝 0) ∧
      limsup (fun n ↦ ∫ x in Ioo a b,
        W (ξ x + (W1p.gradient (vSeq n : W1p volume (iooOpens a b) (ENNReal.ofReal p)) : ℝ → ℝ) x))
        atTop ≤ ∫ x in Ioo a b, convexEnvelope W (ξ x) := by
  have hW_nn := ((isPGrowthStoredEnergy_iff _ _ _ _).mp hW).2.2.2.2.2.1
  choose vSeq hv_top hv_lp hv_int _ using fun n : ℕ ↦
    exists_single_w1p0_relaxation_core (K := 0) hab hW hξ (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hinv_real : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp
  refine ⟨vSeq, ?_, ?_, ?_⟩
  · have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
      ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp hinv_real
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun _ ↦ zero_le) hv_top
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv_real
      (fun _ ↦ norm_nonneg _) hv_lp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ ↦ integral_nonneg fun _ ↦ hW_nn _)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ (hv_int n).trans (add_le_add le_rfl
        ((one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le))⟩)

/-- Rescaled `W^{1,p}_0(a, b)` relaxation (`Remark rmk:W-Wrelax`, `main.tex:1387–1390`): for
`0 < K`, `u ∈ W^{1,1}(a, b)` with `|u| ≤ K` a.e., and `u' - g ∈ L^p(a, b)`, rescaling
`λ_n (u + v_n)` and `λ_n g` by `λ_n = K / (K + ‖v_n‖_{L^∞}) → 1` preserves `|u_n| ≤ K` a.e.
while relaxing `limsup_n ∫_a^b W(u_n' - g_n) ≤ ∫_a^b W^{**}(u' - g)`. -/
theorem exists_w1p0_relaxation_rescaled {a b K p c C : ℝ} (hab : a < b) (hK : 0 < K)
    {W : ℝ → ℝ} (hW : IsPGrowthStoredEnergy W p c C) [Fact (1 ≤ ENNReal.ofReal p)]
    {u g : ℝ → ℝ} (hu_w11 : MemW11Ioo a b u) (hu_K : MemLinftyLe a b K u)
    (hg_int : IntegrableOn g (Ioo a b) volume)
    (hξ : MemLp (fun x ↦ bvACDeriv a b u x - g x) (ENNReal.ofReal p)
      (volume.restrict (Ioo a b))) :
    ∃ (uSeq : ℕ → L1Ioo a b) (gSeq : ℕ → ℝ → ℝ),
      (∀ n, MemW11Ioo a b (uSeq n) ∧ MemLinftyLe a b K (uSeq n) ∧
        IntegrableOn (gSeq n) (Ioo a b) volume ∧
        MemLp (fun x ↦ bvACDeriv a b (uSeq n) x - gSeq n x) (ENNReal.ofReal p)
          (volume.restrict (Ioo a b))) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ (uSeq n : ℝ → ℝ) x - u x) 1
        (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x) 1
        (volume.restrict (Ioo a b))) atTop (𝓝 0) ∧
      limsup (fun n ↦ ∫ x in Ioo a b, W (bvACDeriv a b (uSeq n) x - gSeq n x)) atTop ≤
        ∫ x in Ioo a b, convexEnvelope W (bvACDeriv a b u x - g x) := by
  have hp_gt := ((isPGrowthStoredEnergy_iff _ _ _ _).mp hW).2.1
  have hW_nn := ((isPGrowthStoredEnergy_iff _ _ _ _).mp hW).2.2.2.2.2.1
  let μ := volume.restrict (Ioo a b)
  let P := ENNReal.ofReal p
  have : IsFiniteMeasure (volume.restrict (iooOpens a b : Set ℝ)) := by
    simpa using Real.isFiniteMeasure_restrict_Ioo a b
  obtain ⟨U, hU⟩ := (memW11Ioo_iff a b u).mp hu_w11
  choose vSeq hv_top _ _ hv_lam using fun n : ℕ ↦
    exists_single_w1p0_relaxation_core (K := K) hab hW hξ (by positivity : 0 < 1 / ((n : ℝ) + 1))
  let vW : ℕ → W1p volume (iooOpens a b) P := fun n ↦ vSeq n
  let δv : ℕ → ℝ := fun n ↦ (eLpNorm (W1p.value (vW n)) ⊤ μ).toReal
  let lam : ℕ → ℝ := fun n ↦ K / (K + δv n)
  have h1lep : (1 : ℝ≥0∞) ≤ P := ENNReal.one_le_ofReal.mpr hp_gt.le
  let USeq : ℕ → W1p volume (iooOpens a b) 1 := fun n ↦ lam n • (U + W1p.ofExponentLE h1lep (vW n))
  let uSeq : ℕ → L1Ioo a b := fun n ↦ W1p.value (USeq n)
  let gSeq : ℕ → ℝ → ℝ := fun n x ↦ lam n * g x
  have hU_val (n : ℕ) :
      (uSeq n : ℝ → ℝ) =ᵐ[μ] fun x ↦ lam n * (u x + (W1p.value (vW n) : ℝ → ℝ) x) := by
    have hsm := W1p.value_smul_ae (lam n) (U + W1p.ofExponentLE h1lep (vW n))
    have hadd := W1p.value_add_ae U (W1p.ofExponentLE h1lep (vW n))
    have h2 := EventuallyEq.of_eq (l := ae μ) (W1p.coeFn_value_ofExponentLE h1lep (vW n))
    filter_upwards [hsm, hadd, h2, hU] with x hx1 hx2 hx3 hxU
    change (W1p.value (USeq n) : ℝ → ℝ) x = _
    rw [hx1, Pi.smul_apply, hx2, Pi.add_apply, hx3, hxU]; rfl
  have hU_grad (n : ℕ) : bvACDeriv a b (uSeq n) =ᵐ[μ] fun x ↦
      lam n * (bvACDeriv a b u x + (W1p.gradient (vW n) : ℝ → ℝ) x) := by
    have hga := MemW11Ioo.gradient_ae_eq_bvACDeriv (USeq n) EventuallyEq.rfl
    have hgu := MemW11Ioo.gradient_ae_eq_bvACDeriv U hU
    have hgv := EventuallyEq.of_eq (l := ae μ) (W1p.coeFn_gradient_ofExponentLE h1lep (vW n))
    have hlin : W1p.gradient (USeq n) =
        lam n • (W1p.gradient U + W1p.gradient (W1p.ofExponentLE h1lep (vW n))) := by
      rw [← W1p.gradientL_apply, map_smul, map_add, W1p.gradientL_apply, W1p.gradientL_apply]
    have hs := Lp.coeFn_smul (lam n) (W1p.gradient U + W1p.gradient (W1p.ofExponentLE h1lep (vW n)))
    have ha := Lp.coeFn_add (W1p.gradient U) (W1p.gradient (W1p.ofExponentLE h1lep (vW n)))
    filter_upwards [hga, hs, ha, hgu, hgv] with x hx1 hx2 hx3 hx4 hx5
    change bvACDeriv a b (W1p.value (USeq n)) x = _
    rw [← hx1, hlin, hx2, Pi.smul_apply, hx3, Pi.add_apply, hx4, hx5]; rfl
  have hδv_nn (n : ℕ) : 0 ≤ δv n := ENNReal.toReal_nonneg
  have hv_ae_bd (n : ℕ) : ∀ᵐ x ∂μ, |(W1p.value (vW n) : ℝ → ℝ) x| ≤ δv n := by
    have hne : eLpNorm (W1p.value (vW n)) ⊤ μ ≠ ⊤ := ((hv_top n).trans_lt ENNReal.ofReal_lt_top).ne
    have hmem := ae_le_eLpNormEssSup (f := (W1p.value (vW n) : ℝ → ℝ)) (μ := μ)
    have htop : eLpNorm (W1p.value (vW n) : ℝ → ℝ) ⊤ μ =
        eLpNormEssSup (W1p.value (vW n) : ℝ → ℝ) μ :=
      eLpNorm_exponent_top (Lp.aestronglyMeasurable _)
    rw [← htop] at hmem
    filter_upwards [hmem] with x hx
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hne] at hx
    exact (ENNReal.ofReal_le_ofReal_iff (hδv_nn n)).mp hx
  have hδv_tend : Tendsto δv atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun _ ↦ by simp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv hδv_nn fun n ↦ ?_
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv_top n)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have hlam_tend : Tendsto lam atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ K / (K + δv n)) atTop (𝓝 (K / (K + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hδv_tend) (by linarith)
    simpa [lam, div_self hK.ne'] using h1
  have hnorm_lam : Tendsto (fun n ↦ ‖lam n - 1‖ₑ) atTop (𝓝 0) := by
    have h0 := hlam_tend.sub_const 1
    rw [sub_self] at h0
    have habs : Tendsto (fun n ↦ |lam n - 1|) atTop (𝓝 0) := by simpa using h0.abs
    simpa [Function.comp_def, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp habs
  have hu_mem1 : MemLp u 1 μ :=
    MemLp.of_bound hu_w11.memBV.integrableOn.aestronglyMeasurable K hu_K
  refine ⟨uSeq, gSeq, fun n ↦ ⟨⟨USeq n, EventuallyEq.rfl⟩, ?_, hg_int.const_mul (lam n), ?_⟩,
      ?_, ?_, ?_⟩
  · rw [memLinftyLe_iff]
    filter_upwards [hU_val n, hu_K, hv_ae_bd n] with x hx hxK hxv
    rw [hx, abs_mul, abs_of_nonneg (by dsimp [lam]; positivity)]
    calc lam n * |u x + (W1p.value (vW n) : ℝ → ℝ) x|
        ≤ lam n * (K + δv n) := mul_le_mul_of_nonneg_left
            ((abs_add_le _ _).trans (add_le_add hxK hxv)) (by dsimp [lam]; positivity)
      _ = K := by dsimp [lam]; rw [div_mul_cancel₀ _ (by linarith [hδv_nn n])]
  · refine ((hξ.add (Lp.memLp (W1p.gradient (vW n)))).const_smul (lam n)).ae_eq ?_
    filter_upwards [hU_grad n] with x hx
    dsimp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, gSeq]; rw [hx]; ring
  · have hv_l1 : Tendsto (fun n ↦ eLpNorm (W1p.value (vW n)) 1 μ) atTop (𝓝 0) := by
      have htop_lim : Tendsto (fun n ↦ eLpNorm (W1p.value (vW n)) ⊤ μ) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
          ENNReal.ofReal_zero ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
            ((tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
              fun _ ↦ by simp)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
          (fun _ ↦ zero_le) hv_top
      have hrhs : Tendsto (fun n ↦ eLpNorm (W1p.value (vW n)) ⊤ μ *
          (μ univ) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (⊤ : ℝ≥0∞).toReal)) atTop (𝓝 0) := by
        rw [ENNReal.toReal_one, ENNReal.toReal_top, div_one, div_zero, sub_zero, ENNReal.rpow_one]
        simpa using ENNReal.Tendsto.mul_const htop_lim (Or.inr (measure_ne_top μ univ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs (fun _ ↦ zero_le)
        fun n ↦ eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos le_top zero_lt_one
    have hterm1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ (lam n - 1) • u x) 1 μ) atTop (𝓝 0) := by
      have heq (n : ℕ) :
          eLpNorm (fun x ↦ (lam n - 1) • u x) 1 μ = ‖lam n - 1‖ₑ * eLpNorm u 1 μ := by
        change eLpNorm ((lam n - 1) • u) 1 μ = _; rw [eLpNorm_const_smul]
      simp_rw [heq]; simpa using ENNReal.Tendsto.mul_const hnorm_lam (Or.inr hu_mem1.eLpNorm_ne_top)
    have hterm2 : Tendsto (fun n ↦ eLpNorm (fun x ↦ lam n • (W1p.value (vW n) : ℝ → ℝ) x) 1 μ)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv_l1 (fun _ ↦ zero_le)
        fun n ↦ ?_
      change eLpNorm ((lam n) • ⇑(W1p.value (vW n))) 1 μ ≤ _; rw [eLpNorm_const_smul]
      exact mul_le_of_le_one_left zero_le <| by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [lam]; positivity),
          ENNReal.ofReal_le_one]
        exact (div_le_one (by linarith [hδv_nn n])).mpr (by linarith [hδv_nn n])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hterm1.add hterm2) (fun _ ↦ zero_le) fun n ↦ ?_
    have hae : (fun x ↦ (uSeq n : ℝ → ℝ) x - u x) =ᵐ[μ]
        (fun x ↦ (lam n - 1) • u x) + (fun x ↦ lam n • (W1p.value (vW n) : ℝ → ℝ) x) := by
      filter_upwards [hU_val n] with x hx
      rw [hx]; dsimp only [Pi.add_apply, smul_eq_mul]; ring
    rw [eLpNorm_congr_ae hae]; exact eLpNorm_add_le le_rfl
  · have hg_mem1 : MemLp g 1 μ := memLp_one_iff_integrable.mpr hg_int
    have hlim : Tendsto (fun n ↦ ‖lam n - 1‖ₑ * eLpNorm g 1 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const hnorm_lam (Or.inr hg_mem1.eLpNorm_ne_top)
    refine hlim.congr fun n ↦ ?_
    have heq : (fun x ↦ gSeq n x - g x) = (lam n - 1) • g := by
      ext x; dsimp [gSeq, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, eLpNorm_const_smul]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_le atTop fun _ ↦ integral_nonneg fun _ ↦ hW_nn _)
      (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hcongr : ∫ x in Ioo a b, W (bvACDeriv a b (uSeq n) x - gSeq n x) =
        ∫ x in Ioo a b, W (lam n * ((bvACDeriv a b u x - g x) +
          (W1p.gradient (vW n) : ℝ → ℝ) x)) :=
      integral_congr_ae ((hU_grad n).mono fun x hx ↦ by
        dsimp only [gSeq]; dsimp only at hx; rw [hx]; exact congrArg W (by ring))
    rw [hcongr]
    exact (hv_lam n hK).trans (add_le_add le_rfl ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le))

end Papers.arxiv_2106_06470
