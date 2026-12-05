module

/- Source paper attribution (adapted work):
   Title: "Nonlinear Inequalities with Double Riesz Potentials"
   Authors: Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source: arXiv:2106.03581 (v1), https://arxiv.org/abs/2106.03581
     (Potential Analysis, 2021, DOI: 10.1007/s11118-021-09962-9)
   Copyright (c) 2021 Marius Ghergu, Zeng Liu, Yasuhito Miyamoto, and Vitaly Moroz
   Source license: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Disclaimer of warranties: Provided without warranties of any kind (CC BY 4.0, Section 5).
   Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
     paper above. No endorsement by the original authors or licensor is implied. -/

public import Papers.arxiv_2106_03581.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Asymptotic Riesz Potential Upper Bounds

Formalization of Lemmas 5.2 and 5.3 (which recall `[MVS-JDE, Lemma A.1 and A.2]`) from Section 5
of Ghergu, Liu, Miyamoto, and Moroz (`arXiv:2106.03581v1`), establishing asymptotic upper bounds
as $\lVert x \rVert \to \infty$ and global $(1 + \lVert x \rVert)$ bounds for normalized Riesz
potentials $(I_\gamma * v)(x)$ of nonnegative $v \in L^1_{\mathrm{loc}}(\mathbb{R}^N)$ with
$0 < \gamma < N$:
1. **Power-law decay (`s > γ`)**: `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le`,
   `limsup_rieszPotentialOfReal_mul_scale_lt_top`, and
   `exists_rieszPotentialOfReal_le_one_add_norm_rpow`.
2. **Critical logarithmic regime (`s = N`)**:
   `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le`,
   `limsup_rieszPotentialOfReal_log_scale_lt_top`, and
   `exists_rieszPotentialOfReal_le_one_add_norm_mul_log`.

## Source correspondence

* `\label{A1}` (Lemma 5.2): `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le`,
  `limsup_rieszPotentialOfReal_mul_scale_lt_top`,
  `exists_rieszPotentialOfReal_le_one_add_norm_rpow`.
* `\label{A2}` (Lemma 5.3): `exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le`,
  `limsup_rieszPotentialOfReal_log_scale_lt_top`,
  `exists_rieszPotentialOfReal_le_one_add_norm_mul_log`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_03581

open MeasureTheory Metric Set Filter Module
open scoped ENNReal NNReal Pointwise

/-! ### 1. Elementary real, logarithm, and power estimates -/

section RealHelpers
private lemma ite_of_true {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private lemma ite_of_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private lemma nontrivial_euclideanSpace_of_pos {N : ℕ} (hN : 1 ≤ N) :
    Nontrivial (EuclideanSpace ℝ (Fin N)) :=
  Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace_fin]; exact hN)

private lemma one_add_norm_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < 1 + ‖x‖ :=
  add_pos_of_pos_of_nonneg one_pos (norm_nonneg x)

private lemma half_mul_rpow {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : (2⁻¹ * a) ^ b = 2 ^ (-b) * a ^ b := by
  rw [Real.mul_rpow (by norm_num) ha, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]

private lemma rpow_le_two_pow_mul_of_half_le {a d e : ℝ} (ha : 0 < a) (had : a / 2 ≤ d)
    (he : e ≤ 0) : d ^ e ≤ 2 ^ (-e) * a ^ e := by
  calc d ^ e ≤ (2⁻¹ * a) ^ e := Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he
    _ = 2 ^ (-e) * a ^ e := half_mul_rpow ha.le e

private lemma rpow_le_two_mul_one_add_rpow {N : ℕ} {s : ℝ} (hs : 0 < s)
    {x : EuclideanSpace ℝ (Fin N)} (hx : 1 ≤ ‖x‖) :
    ‖x‖ ^ (-s) ≤ 2 ^ s * (1 + ‖x‖) ^ (-s) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans_le hx
  calc ‖x‖ ^ (-s) = 2 ^ s * (2 * ‖x‖) ^ (-s) := by
        rw [Real.mul_rpow two_pos.le hx_pos.le, ← mul_assoc, ← Real.rpow_add two_pos,
          add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ 2 ^ s * (1 + ‖x‖) ^ (-s) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith) (neg_nonpos.mpr hs.le))
        (by positivity)

private lemma exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  rw [Real.exp_neg] at h1
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    linarith [(le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1]
  calc Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
    _ ≤ 4 := by nlinarith [Real.exp_pos (1 / 2)]

private lemma four_lt_exp_exp_one : (4 : ℝ) < Real.exp (Real.exp 1) :=
  (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [exp_one_gt_two] :
    (4 : ℝ) < Real.exp 2).trans (Real.exp_lt_exp.mpr exp_one_gt_two)

private lemma log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private lemma one_le_log_of_exp_one_le {t : ℝ} (ht : Real.exp 1 ≤ t) : 1 ≤ Real.log t := by
  have h1 := Real.log_le_log (Real.exp_pos 1) ht; rwa [Real.log_exp] at h1

private lemma log_rpow_le_two_abs_mul_log {r σ : ℝ} (hr : 4 ≤ r) {t : ℝ}
    (ht₁ : r / 2 ≤ t) (ht₂ : t ≤ 3 * r / 2) :
    Real.log t ^ σ ≤ (2 : ℝ) ^ |σ| * Real.log r ^ σ := by
  have ht_pos : 0 < t := by linarith
  have hlogr1 : 1 ≤ Real.log r := one_le_log_of_exp_one_le (exp_one_le_four.trans hr)
  have hlow : (1 / 2) * Real.log r ≤ Real.log t := by
    have h4 : 2 * Real.log 2 = Real.log 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h2log2 : 2 * Real.log 2 ≤ Real.log r := by linarith [Real.log_le_log (by norm_num) hr]
    calc (1 / 2) * Real.log r ≤ Real.log r - Real.log 2 := by linarith
      _ = Real.log (r / 2) := (Real.log_div (by linarith) two_ne_zero).symm
      _ ≤ Real.log t := Real.log_le_log (by linarith) ht₁
  have hhigh : Real.log t ≤ 2 * Real.log r := by
    have h32 : Real.log (3 / 2) ≤ 1 := by
      have h := Real.log_le_log (by norm_num)
        (by linarith [exp_one_gt_two] : (3 / 2 : ℝ) ≤ Real.exp 1)
      rwa [Real.log_exp] at h
    calc Real.log t ≤ Real.log (3 / 2 * r) := Real.log_le_log ht_pos (by linarith)
      _ = Real.log (3 / 2) + Real.log r := Real.log_mul (by norm_num) (by linarith)
      _ ≤ 2 * Real.log r := by linarith
  rcases le_or_gt 0 σ with hσ | hσ
  · rw [abs_of_nonneg hσ, ← Real.mul_rpow two_pos.le (by linarith)]
    exact Real.rpow_le_rpow (by linarith) hhigh hσ
  · rw [abs_of_neg hσ,
      show (2 : ℝ) ^ (-σ) = ((1 / 2 : ℝ)) ^ σ by
        rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le],
      ← Real.mul_rpow (by positivity) (by linarith)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hlow hσ.le

private lemma log_two_mul_le_two_mul_log {r : ℝ} (hr : 2 ≤ r) :
    Real.log (2 * r) ≤ 2 * Real.log r := by
  calc Real.log (2 * r) ≤ Real.log (r ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
    _ = 2 * Real.log r := by rw [Real.log_pow]; norm_num

private lemma log_log_two_mul_le {r : ℝ} (hr : Real.exp (Real.exp 1) ≤ r) :
    Real.log (Real.log (2 * r)) ≤ (1 + Real.log 2) * Real.log (Real.log r) := by
  have hr2 : 2 ≤ r := by linarith [four_lt_exp_exp_one]
  have hlogr_ge : Real.exp 1 ≤ Real.log r := by
    have h := Real.log_le_log (Real.exp_pos _) hr; rwa [Real.log_exp] at h
  have hlogr_pos : 0 < Real.log r := (Real.exp_pos 1).trans_le hlogr_ge
  have hloglogr_ge : 1 ≤ Real.log (Real.log r) := one_le_log_of_exp_one_le hlogr_ge
  calc Real.log (Real.log (2 * r)) ≤ Real.log (2 * Real.log r) :=
        Real.log_le_log (Real.log_pos (by linarith)) (log_two_mul_le_two_mul_log hr2)
    _ = Real.log 2 + Real.log (Real.log r) := Real.log_mul two_ne_zero hlogr_pos.ne'
    _ ≤ (1 + Real.log 2) * Real.log (Real.log r) := by nlinarith [log_two_pos]

private lemma log_le_inv_mul_rpow {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t ≤ δ⁻¹ * t ^ δ := by
  have ht_pos : 0 < t := zero_lt_one.trans_le ht
  have h1 : δ * Real.log t ≤ t ^ δ := by
    rw [← Real.log_rpow ht_pos δ]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht_pos δ)]
  calc Real.log t = δ⁻¹ * (δ * Real.log t) := (inv_mul_cancel_left₀ hδ.ne' _).symm
    _ ≤ δ⁻¹ * t ^ δ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hδ.le)

private lemma log_exp_one_add_rpow_le {σ t : ℝ} (ht : 3 ≤ t) :
    Real.log (Real.exp 1 + t) ^ σ ≤ (2 : ℝ) ^ |σ| * Real.log t ^ σ := by
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have h1 : Real.log t ≤ Real.log (Real.exp 1 + t) :=
    Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1])
  have h2 : Real.log (Real.exp 1 + t) ≤ 2 * Real.log t := by
    calc Real.log (Real.exp 1 + t) ≤ Real.log (t ^ 2) :=
          Real.log_le_log (by linarith [Real.exp_pos 1]) (by nlinarith [exp_one_le_four])
      _ = 2 * Real.log t := by rw [Real.log_pow]; norm_num
  rcases le_or_gt 0 σ with hσ0 | hσ0
  · rw [abs_of_nonneg hσ0, ← Real.mul_rpow two_pos.le hlogt_pos.le]
    exact Real.rpow_le_rpow (by linarith) h2 hσ0
  · rw [abs_of_neg hσ0]
    have := Real.rpow_le_rpow_of_nonpos hlogt_pos h1 hσ0.le
    have := Real.one_le_rpow one_le_two (by linarith : 0 ≤ -σ)
    nlinarith [Real.rpow_nonneg hlogt_pos.le σ]
end RealHelpers

/-! ### 2. Geometric, radial, and `limsup` helpers -/

section GeometricHelpers
private lemma half_le_norm_sub_of_norm_le {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)}
    (h : ‖y‖ ≤ ‖x‖ / 2) : ‖x‖ / 2 ≤ ‖x - y‖ := by
  have := norm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith

private lemma half_le_norm_sub_of_two_mul_le {N : ℕ} {x y : EuclideanSpace ℝ (Fin N)}
    (h : 2 * ‖x‖ ≤ ‖y‖) : ‖y‖ / 2 ≤ ‖x - y‖ := by
  have := norm_add_le (y - x) x; rw [sub_add_cancel, norm_sub_rev] at this; linarith

private lemma setLIntegral_enorm_sub_rpow_ball {N : ℕ} {γ : ℝ} (hγ₀ : 0 < γ)
    (hγN : γ < (N : ℝ)) (x : EuclideanSpace ℝ (Fin N)) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ y in Metric.ball x R, ‖x - y‖ₑ ^ (γ - (N : ℝ)) =
      ENNReal.ofReal ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        (R ^ γ / γ)) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E :=
    nontrivial_euclideanSpace_of_pos (Nat.succ_le_of_lt (Nat.cast_pos.mp (hγ₀.trans hγN)))
  have hd : -(Module.finrank ℝ E : ℝ) < γ - (N : ℝ) := by rw [finrank_euclideanSpace_fin]; linarith
  have heq_ae :
      (fun y : E ↦ ENNReal.ofReal (‖x - y‖ ^ (γ - (N : ℝ)))) =ᵐ[volume.restrict (Metric.ball x R)]
      fun y : E ↦ ‖x - y‖ₑ ^ (γ - (N : ℝ)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton x))] with y hy
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))]
  rw [← lintegral_congr_ae heq_ae, ← ofReal_integral_eq_lintegral_ofReal
      (TauCeti.integrableOn_norm_sub_rpow_ball hd x)
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    TauCeti.integral_norm_sub_rpow_ball hd hR x, finrank_euclideanSpace_fin,
    show (N : ℝ) + (γ - (N : ℝ)) = γ by ring]

private lemma setLIntegral_radial_le {N : ℕ} (hN : 1 ≤ N) {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_pos : S ⊆ Set.Ioi 0) {g : ℝ → ℝ} (hg_nn : ∀ t ∈ S, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ t ^ ((N : ℝ) - 1) * g t) S volume) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin N) | ‖y‖ ∈ S}, ENNReal.ofReal (g ‖y‖) ≤
      ENNReal.ofReal ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        ∫ t in S, t ^ ((N : ℝ) - 1) * g t) := by
  let E := EuclideanSpace ℝ (Fin N)
  have : Nontrivial E := nontrivial_euclideanSpace_of_pos hN
  let f : ℝ → ℝ := S.indicator g
  have heq_Ioi : Set.EqOn (fun r : ℝ ↦ r ^ (N - 1) • f r)
      (S.indicator (fun r ↦ r ^ ((N : ℝ) - 1) * g r)) (Set.Ioi 0) := by
    intro r _; simp only [f, smul_eq_mul, Set.indicator]
    split_ifs with hmem
    · rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one]
    · ring
  have hint_rad : IntegrableOn (fun y : ℝ ↦ y ^ (finrank ℝ E - 1) • f y) (Set.Ioi 0) volume := by
    rw [finrank_euclideanSpace_fin, integrableOn_congr_fun heq_Ioi measurableSet_Ioi]
    exact (integrable_indicator_iff hS_meas).mpr hg_int |>.integrableOn
  have hlint_eq : ∫⁻ y in {y : E | ‖y‖ ∈ S}, ENNReal.ofReal (g ‖y‖) =
      ∫⁻ y : E, ENNReal.ofReal (f ‖y‖) := by
    rw [show {y : E | ‖y‖ ∈ S} = norm ⁻¹' S from rfl,
      ← lintegral_indicator (hS_meas.preimage continuous_norm.measurable)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : ‖y‖ ∈ S <;> simp [f, hy, Set.indicator]
  rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_fun_norm_addHaar volume (f := f)).mpr hint_rad)
      (.of_forall fun y ↦ by by_cases hmem : ‖y‖ ∈ S <;> simp [f, hmem, hg_nn _]),
    integral_fun_norm_addHaar volume f, finrank_euclideanSpace_fin,
    setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
    setIntegral_indicator hS_meas, inter_eq_right.mpr hS_pos]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_assoc]; exact le_rfl

private lemma setLIntegral_norm_sub_rpow_Ioi_le {N : ℕ} (hN : 1 ≤ N) {γ R : ℝ}
    (hγN : γ < (N : ℝ)) (hR : 0 < R) (x : EuclideanSpace ℝ (Fin N)) (hxR : 2 * ‖x‖ ≤ R)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {g : ℝ → ℝ}
    (hv_ext : ∀ y : EuclideanSpace ℝ (Fin N), R < ‖y‖ → v y ≤ g ‖y‖)
    (hg_nn : ∀ t ∈ Set.Ioi R, 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t))
      (Set.Ioi R) volume) :
    ∫⁻ y in {y : EuclideanSpace ℝ (Fin N) | ‖y‖ ∈ Set.Ioi R},
        ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y) ≤
      ENNReal.ofReal (2 ^ ((N : ℝ) - γ) *
        ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
          ∫ t in Set.Ioi R, t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t))) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hpt : ∀ y ∈ {y : E | ‖y‖ ∈ Set.Ioi R},
      ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y) ≤
        ENNReal.ofReal (2 ^ ((N : ℝ) - γ)) * ENNReal.ofReal (‖y‖ ^ (γ - (N : ℝ)) * g ‖y‖) := by
    intro y hy
    have hy_gt : R < ‖y‖ := hy
    have hy_pos : 0 < ‖y‖ := hR.trans hy_gt
    have hxy_ge : ‖y‖ / 2 ≤ ‖x - y‖ := half_le_norm_sub_of_two_mul_le (hxR.trans hy_gt.le)
    have hrpow : ‖x - y‖ ^ (γ - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - γ) * ‖y‖ ^ (γ - (N : ℝ)) := by
      simpa [neg_sub] using rpow_le_two_pow_mul_of_half_le hy_pos hxy_ge (sub_nonpos.mpr hγN.le)
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by linarith)]
    rcases le_or_gt (v y) 0 with hvy | hvy
    · simp [ENNReal.ofReal_of_nonpos hvy]
    · rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        ((mul_le_mul hrpow (hv_ext y hy_gt) hvy.le (by positivity)).trans_eq (mul_assoc _ _ _))
  refine (setLIntegral_mono' (measurableSet_Ioi.preimage continuous_norm.measurable) hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (setLIntegral_radial_le hN measurableSet_Ioi (Set.Ioi_subset_Ioi hR.le)
    (fun t ht ↦ mul_nonneg (Real.rpow_nonneg (hR.trans ht).le _) (hg_nn t ht)) hg_int)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]

private lemma rieszPotentialOfReal_le_global_of_far_and_radial_dom {N : ℕ}
    {γ R₁ M_ball m_min : ℝ} (C_far : ℝ)
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hR₁ : 1 ≤ R₁)
    (hM_ball : 0 ≤ M_ball) (hC_far : 0 ≤ C_far) (hm_min : 0 < m_min)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_ball : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) (2 * (R₁ + 1)), v y ≤ M_ball)
    {g : ℝ → ℝ} (hg_nn : ∀ t ∈ Set.Ioi (2 * (R₁ + 1)), 0 ≤ g t)
    (hg_int : IntegrableOn (fun t ↦ t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t))
      (Set.Ioi (2 * (R₁ + 1))) volume)
    (hv_ext : ∀ y : EuclideanSpace ℝ (Fin N), 2 * (R₁ + 1) < ‖y‖ → v y ≤ g ‖y‖)
    (B : EuclideanSpace ℝ (Fin N) → ℝ) (hB_pos : ∀ x, 0 < B x)
    (hfar : ∀ x, R₁ ≤ ‖x‖ → rieszPotentialOfReal N γ v x ≤ ENNReal.ofReal (C_far * B x))
    (hm_le : ∀ x, ‖x‖ < R₁ → m_min ≤ B x) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N γ v x ≤ ENNReal.ofReal (C * B x) := by
  let E := EuclideanSpace ℝ (Fin N)
  have _ := hC_far
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp (hγ₀.trans hγN))
  have hA : 0 < TauCeti.rieszPotentialConst N γ := TauCeti.rieszPotentialConst_pos hγ₀ hγN
  set R₂ : ℝ := 2 * (R₁ + 1)
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  set ω : ℝ := (N : ℝ) * volume.real (Metric.ball (0 : E) 1)
  set I_g : ℝ := ∫ t in Set.Ioi R₂, t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t)
  have hI_g_nn : 0 ≤ I_g := setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (hR₂_pos.trans ht).le _)
      (mul_nonneg (Real.rpow_nonneg (hR₂_pos.trans ht).le _) (hg_nn t ht))
  set K_ball : ℝ := M_ball * ω * ((2 * R₂) ^ γ / γ)
  set K_ext : ℝ := 2 ^ ((N : ℝ) - γ) * ω * I_g
  set K_near : ℝ := TauCeti.rieszPotentialConst N γ * (K_ball + K_ext + 1)
  have hK_near : 0 < K_near := by dsimp only [K_near, K_ball, K_ext, ω]; positivity
  refine ⟨max (K_near / m_min) C_far + 1, by positivity, fun x ↦ ?_⟩
  by_cases hx : R₁ ≤ ‖x‖
  · refine (hfar x hx).trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [le_max_right (K_near / m_min) C_far, hB_pos x]
  · push Not at hx
    have hball_part : ∫⁻ y in Metric.closedBall (0 : E) R₂,
        ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y) ≤ ENNReal.ofReal K_ball := by
      have hsub : Metric.closedBall (0 : E) R₂ ⊆ Metric.ball x (2 * R₂) := by
        intro y hy
        rw [Metric.mem_closedBall, dist_zero_right] at hy; rw [Metric.mem_ball, dist_eq_norm]
        calc ‖y - x‖ ≤ ‖y‖ + ‖x‖ := norm_sub_le y x
          _ < 2 * R₂ := by dsimp only [R₂]; linarith
      calc ∫⁻ y in Metric.closedBall (0 : E) R₂, ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y)
          ≤ ∫⁻ y in Metric.ball x (2 * R₂), ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal M_ball :=
            (setLIntegral_mono' measurableSet_closedBall fun y hy ↦
              mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hv_ball y hy))).trans
              (lintegral_mono_set hsub)
        _ = ENNReal.ofReal M_ball * ∫⁻ y in Metric.ball x (2 * R₂), ‖x - y‖ₑ ^ (γ - (N : ℝ)) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_congr fun _ ↦ mul_comm _ _
        _ = ENNReal.ofReal K_ball := by
            rw [setLIntegral_enorm_sub_rpow_ball hγ₀ hγN x (by positivity),
              ← ENNReal.ofReal_mul hM_ball]
            dsimp only [K_ball, ω]; congr 1; ring
    have hext_part : ∫⁻ y in (Metric.closedBall (0 : E) R₂)ᶜ,
        ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y) ≤ ENNReal.ofReal K_ext := by
      have hcompl_eq : (Metric.closedBall (0 : E) R₂)ᶜ = {y : E | ‖y‖ ∈ Set.Ioi R₂} := by
        ext y; simp [Metric.mem_closedBall, dist_zero_right]
      rw [hcompl_eq]
      exact (setLIntegral_norm_sub_rpow_Ioi_le hN hγN hR₂_pos x (by dsimp only [R₂]; linarith)
        hv_ext hg_nn hg_int).trans_eq (by dsimp only [K_ext, ω, I_g]; ring_nf)
    have hnear : rieszPotentialOfReal N γ v x ≤ ENNReal.ofReal K_near := by
      have hsum : (∫⁻ y in Metric.closedBall (0 : E) R₂,
            ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y)) +
          (∫⁻ y in (Metric.closedBall (0 : E) R₂)ᶜ,
            ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y)) ≤
          ENNReal.ofReal (K_ball + K_ext + 1) := by
        refine (add_le_add hball_part hext_part).trans ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      rw [rieszPotentialOfReal_def, rieszPotentialENN_def,
        ← lintegral_add_compl _ measurableSet_closedBall]
      refine (mul_le_mul' le_rfl hsum).trans ?_
      rw [← ENNReal.ofReal_mul hA.le]
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : K_near / m_min ≤ max (K_near / m_min) C_far + 1 := by
      linarith [le_max_left (K_near / m_min) C_far]
    calc K_near = (K_near / m_min) * m_min := (div_mul_cancel₀ _ hm_min.ne').symm
      _ ≤ (max (K_near / m_min) C_far + 1) * B x :=
          mul_le_mul h1 (hm_le x hx) hm_min.le (by positivity)

private lemma eventually_norm_ge_le_of_limsup_lt_top {N : ℕ}
    {g : EuclideanSpace ℝ (Fin N) → ℝ} (R_min : ℝ)
    (hlim : Filter.limsup (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (g x))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤) :
    ∃ C₀ ≥ 0, ∃ R₀ ≥ R_min, ∀ x : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖x‖ → g x ≤ C₀ := by
  let E := EuclideanSpace ℝ (Fin N)
  rw [Filter.limsup_eq, sInf_lt_iff] at hlim
  obtain ⟨B₀, hB₀_ev, hB₀_top⟩ := hlim
  have hB₀_ev' : ∀ᶠ x in Bornology.cobounded E, ENNReal.ofReal (g x) ≤ B₀ := hB₀_ev
  obtain ⟨R_b, hR_b⟩ := (Bornology.isBounded_compl_iff.mpr hB₀_ev').subset_ball (0 : E)
  refine ⟨B₀.toReal, ENNReal.toReal_nonneg, max R_min R_b, le_max_left _ _, fun x hx ↦ ?_⟩
  have hle : ENNReal.ofReal (g x) ≤ ENNReal.ofReal B₀.toReal := by
    rw [ENNReal.ofReal_toReal hB₀_top.ne]; by_contra hnot
    have hmem := hR_b hnot
    simp only [Metric.mem_ball, dist_zero_right] at hmem; linarith [le_max_right R_min R_b]
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle

private lemma limsup_cobounded_lt_top_of_eventually_norm_ge_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → ℝ≥0∞} {C R₁ : ℝ}
    (hf : ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ → f x ≤ ENNReal.ofReal C) :
    Filter.limsup f (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤ := by
  rw [Filter.limsup_eq]
  refine (sInf_le (a := ENNReal.ofReal C) (Bornology.isBounded_compl_iff.mp
    ((Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R₁)).subset
      fun x hx ↦ ?_))).trans_lt ENNReal.ofReal_lt_top
  by_contra hnot; simp only [Metric.mem_ball, dist_zero_right, not_lt] at hnot; exact hx (hf x hnot)

private lemma rieszPotentialOfReal_le_of_four_region_bounds {N : ℕ}
    {γ R₀ K₁ K₂ K₃ K₄ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hR₀ : 0 < R₀)
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄)
    {v : EuclideanSpace ℝ (Fin N) → ℝ} (hv_loc : LocallyIntegrable v volume)
    (x : EuclideanSpace ℝ (Fin N)) (hr2R₀ : 2 * R₀ ≤ ‖x‖)
    {B : ℝ} (hB : 0 ≤ B)
    (hR₁_le : 2 ^ ((N : ℝ) - γ) * (∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R₀,
      ‖v y‖ₑ).toReal * ‖x‖ ^ (γ - (N : ℝ)) ≤ K₁ * B)
    (M₂ : ℝ) (hM₂ : 0 ≤ M₂)
    (hball : ∀ y : EuclideanSpace ℝ (Fin N), ‖x‖ / 2 ≤ ‖y‖ → ‖y‖ ≤ 3 * ‖x‖ / 2 → v y ≤ M₂)
    (hR₂_le : M₂ * (N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
      ((‖x‖ / 2) ^ γ / γ) ≤ K₂ * B)
    {g : ℝ → ℝ}
    (hv_ext : ∀ y : EuclideanSpace ℝ (Fin N), R₀ < ‖y‖ → v y ≤ g ‖y‖)
    (hg_nn : ∀ t : ℝ, R₀ < t → 0 ≤ g t)
    (hg_int3 : IntervalIntegrable (fun t : ℝ ↦ t ^ ((N : ℝ) - 1) * g t) volume R₀ (2 * ‖x‖))
    (hR₃_le : 2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ)) *
      ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        ∫ t in R₀..(2 * ‖x‖), t ^ ((N : ℝ) - 1) * g t) ≤ K₃ * B)
    (hg_int4 : IntegrableOn (fun t : ℝ ↦ t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t))
      (Set.Ioi (2 * ‖x‖)) volume)
    (hR₄_le : 2 ^ ((N : ℝ) - γ) *
      ((N : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1) *
        ∫ t in Set.Ioi (2 * ‖x‖), t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * g t)) ≤ K₄ * B) :
    rieszPotentialOfReal N γ v x ≤
      ENNReal.ofReal (TauCeti.rieszPotentialConst N γ * (K₁ + K₂ + K₃ + K₄ + 1) * B) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hN : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp (hγ₀.trans hγN))
  have hA : 0 < TauCeti.rieszPotentialConst N γ := TauCeti.rieszPotentialConst_pos hγ₀ hγN
  have hr_pos : 0 < ‖x‖ := by linarith
  have hR₀_le_2r : R₀ ≤ 2 * ‖x‖ := by linarith
  set S₁ : Set E := Metric.closedBall 0 R₀
  set S₂ : Set E := Metric.ball x (‖x‖ / 2)
  set A : Set E := {y : E | R₀ < ‖y‖ ∧ ‖y‖ ≤ 2 * ‖x‖}
  set S₃ : Set E := A \ S₂
  set S₄ : Set E := {y : E | 2 * ‖x‖ < ‖y‖}
  let f : E → ℝ≥0∞ := fun y ↦ ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal (v y)
  have hk_half : ∀ y : E, ‖x‖ / 2 ≤ ‖x - y‖ →
      ‖x - y‖ₑ ^ (γ - (N : ℝ)) ≤ ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) :=
    fun y hxy ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      simpa [neg_sub] using rpow_le_two_pow_mul_of_half_le hr_pos hxy (sub_nonpos.mpr hγN.le)
  have hI₁ : ∫⁻ y in S₁, f y ≤ ENNReal.ofReal (K₁ * B) := by
    have hv_int := hv_loc.integrableOn_isCompact (isCompact_closedBall (0 : E) R₀)
    set M₀ : ℝ := (∫⁻ y in S₁, ‖v y‖ₑ).toReal
    calc ∫⁻ y in S₁, f y
        ≤ ∫⁻ y in S₁, ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) * ‖v y‖ₑ :=
          setLIntegral_mono' measurableSet_closedBall fun y hy ↦ mul_le_mul'
            (hk_half y (half_le_norm_sub_of_norm_le (by
              have : ‖y‖ ≤ R₀ := by simpa [S₁, Metric.mem_closedBall, dist_zero_right] using hy
              linarith)))
            (Real.ofReal_le_eNorm (v y))
      _ = ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * M₀ * ‖x‖ ^ (γ - (N : ℝ))) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← ENNReal.ofReal_toReal hv_int.2.ne,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (K₁ * B) := ENNReal.ofReal_le_ofReal hR₁_le
  have hI₂ : ∫⁻ y in S₂, f y ≤ ENNReal.ofReal (K₂ * B) := by
    calc ∫⁻ y in S₂, f y
        ≤ ∫⁻ y in S₂, ‖x - y‖ₑ ^ (γ - (N : ℝ)) * ENNReal.ofReal M₂ := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
          have hxy_lt : ‖x - y‖ < ‖x‖ / 2 := by
            rw [norm_sub_rev]; simpa [S₂, Metric.mem_ball, dist_eq_norm] using hy
          have h1 := norm_add_le (x - y) y; rw [sub_add_cancel] at h1
          have h2 := norm_sub_le x (x - y); rw [sub_sub_cancel] at h2
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hball y (by linarith) (by linarith)))
      _ = ENNReal.ofReal M₂ * ∫⁻ y in S₂, ‖x - y‖ₑ ^ (γ - (N : ℝ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun _ ↦ mul_comm _ _
      _ = ENNReal.ofReal (M₂ * (N : ℝ) * volume.real (Metric.ball (0 : E) 1) *
            ((‖x‖ / 2) ^ γ / γ)) := by
          rw [setLIntegral_enorm_sub_rpow_ball hγ₀ hγN x (by positivity), ← ENNReal.ofReal_mul hM₂]
          congr 1; ring
      _ ≤ ENNReal.ofReal (K₂ * B) := ENNReal.ofReal_le_ofReal hR₂_le
  have hI₃ : ∫⁻ y in S₃, f y ≤ ENNReal.ofReal (K₃ * B) := by
    have hA_meas : MeasurableSet A :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have hstep1 : ∫⁻ y in S₃, f y ≤
        ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) *
          ∫⁻ y in {y : E | ‖y‖ ∈ Set.Ioc R₀ (2 * ‖x‖)}, ENNReal.ofReal (g ‖y‖) := by
      calc ∫⁻ y in S₃, f y
          ≤ ∫⁻ y in S₃,
              ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) * ENNReal.ofReal (v y) :=
            setLIntegral_mono' (hA_meas.diff measurableSet_ball) fun y hy ↦ mul_le_mul'
              (hk_half y (by
                rw [norm_sub_rev]; simpa [S₂, Metric.mem_ball, dist_eq_norm, not_lt] using hy.2))
              le_rfl
        _ = ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) *
              ∫⁻ y in S₃, ENNReal.ofReal (v y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 ^ ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))) *
              ∫⁻ y in {y : E | ‖y‖ ∈ Set.Ioc R₀ (2 * ‖x‖)}, ENNReal.ofReal (g ‖y‖) :=
            mul_le_mul' le_rfl ((lintegral_mono_set Set.sdiff_subset).trans
              (setLIntegral_mono' (measurableSet_Ioc.preimage continuous_norm.measurable)
                fun y hy ↦ ENNReal.ofReal_le_ofReal (hv_ext y hy.1)))
    refine hstep1.trans ?_
    have hrad3 := setLIntegral_radial_le hN measurableSet_Ioc
      (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hR₀.le))
      (fun t ht ↦ hg_nn t ht.1) hg_int3.1
    rw [← intervalIntegral.integral_of_le hR₀_le_2r] at hrad3
    refine (mul_le_mul' le_rfl hrad3).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hR₃_le
  have hI₄ : ∫⁻ y in S₄, f y ≤ ENNReal.ofReal (K₄ * B) :=
    (setLIntegral_norm_sub_rpow_Ioi_le hN hγN (by positivity) x le_rfl
      (fun y hy ↦ hv_ext y (by linarith))
      (fun t ht ↦ hg_nn t (by linarith [mem_Ioi.mp ht])) hg_int4).trans
      (ENNReal.ofReal_le_ofReal hR₄_le)
  have huniv : (Set.univ : Set E) ⊆ ((S₁ ∪ S₂) ∪ S₃) ∪ S₄ := by
    intro y _
    by_cases hy₁ : ‖y‖ ≤ R₀
    · exact Or.inl (Or.inl (Or.inl
        (by simpa [S₁, Metric.mem_closedBall, dist_zero_right] using hy₁)))
    · by_cases hy₂ : y ∈ S₂
      · exact Or.inl (Or.inl (Or.inr hy₂))
      · by_cases hy₃ : ‖y‖ ≤ 2 * ‖x‖
        · exact Or.inl (Or.inr ⟨⟨not_le.mp hy₁, hy₃⟩, hy₂⟩)
        · exact Or.inr (not_le.mp hy₃)
  have hsum : ∫⁻ y, f y ≤ ENNReal.ofReal ((K₁ + K₂ + K₃ + K₄ + 1) * B) := by
    have h4 : ∫⁻ y, f y ≤
        (∫⁻ y in S₁, f y) + (∫⁻ y in S₂, f y) + (∫⁻ y in S₃, f y) + (∫⁻ y in S₄, f y) := by
      calc ∫⁻ y, f y = ∫⁻ y in (Set.univ : Set E), f y := (setLIntegral_univ (f := f)).symm
        _ ≤ ∫⁻ y in ((S₁ ∪ S₂) ∪ S₃) ∪ S₄, f y := lintegral_mono_set huniv
        _ ≤ (∫⁻ y in (S₁ ∪ S₂) ∪ S₃, f y) + (∫⁻ y in S₄, f y) := lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in S₁ ∪ S₂, f y) + (∫⁻ y in S₃, f y) + (∫⁻ y in S₄, f y) := by
            gcongr; exact lintegral_union_le _ _ _
        _ ≤ (∫⁻ y in S₁, f y) + (∫⁻ y in S₂, f y) + (∫⁻ y in S₃, f y) + (∫⁻ y in S₄, f y) := by
            gcongr; exact lintegral_union_le _ _ _
    refine h4.trans ((add_le_add (add_le_add (add_le_add hI₁ hI₂) hI₃) hI₄).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  rw [rieszPotentialOfReal_def, rieszPotentialENN_def]
  refine (mul_le_mul' le_rfl hsum).trans ?_
  rw [← ENNReal.ofReal_mul hA.le, mul_assoc]

private lemma rpow_sub_mul_rpow_sub_eq_one {a b c : ℝ} (ha : 0 < a) :
    a ^ (b - c) * a ^ (c - b) = 1 := by
  rw [← Real.rpow_add ha, sub_add_sub_cancel, sub_self, Real.rpow_zero]

private lemma rpow_three_add_eq {t a b c : ℝ} (ht : 0 < t) :
    t ^ a * (t ^ b * t ^ c) = t ^ (a + b + c) := by
  rw [← Real.rpow_add ht, ← Real.rpow_add ht, add_assoc]
end GeometricHelpers

/-! ### 3. One-dimensional radial integrals for Lemma 5.2 and Lemma 5.3 -/

section RadialCalculus
private lemma intervalIntegral_rpow_sub_one_le {N : ℕ} {s R₀ r : ℝ}
    (hs : 0 < s) (hR₀ : 0 < R₀) (hr : 2 ≤ r) :
    ∫ t in R₀..(2 * r), t ^ ((N : ℝ) - 1 - s) ≤
      (if s < (N : ℝ) then 2 ^ ((N : ℝ) - s) / ((N : ℝ) - s) * r ^ ((N : ℝ) - s)
       else if s = (N : ℝ) then (2 + |Real.log R₀| / Real.log 2) * Real.log r
       else R₀ ^ ((N : ℝ) - s) / (s - (N : ℝ))) := by
  have _ := hs; have hr_pos : 0 < r := zero_lt_two.trans_le hr
  rcases lt_trichotomy s (N : ℝ) with hsN | rfl | hsN
  · rw [ite_of_true hsN]
    have hsub_pos : 0 < (N : ℝ) - s := sub_pos.mpr hsN
    rw [integral_rpow (Or.inl (by linarith)), show (N : ℝ) - 1 - s + 1 = (N : ℝ) - s by ring]
    have hR₀_nn : 0 ≤ R₀ ^ ((N : ℝ) - s) := Real.rpow_nonneg hR₀.le _
    calc ((2 * r) ^ ((N : ℝ) - s) - R₀ ^ ((N : ℝ) - s)) / ((N : ℝ) - s)
        ≤ (2 * r) ^ ((N : ℝ) - s) / ((N : ℝ) - s) :=
          div_le_div_of_nonneg_right (by linarith) hsub_pos.le
      _ = 2 ^ ((N : ℝ) - s) / ((N : ℝ) - s) * r ^ ((N : ℝ) - s) := by
          rw [Real.mul_rpow two_pos.le hr_pos.le]; ring
  · rw [ite_of_false (lt_irrefl _), ite_of_true rfl]
    have heq : Set.EqOn (fun t : ℝ ↦ t ^ ((N : ℝ) - 1 - (N : ℝ))) (fun t : ℝ ↦ t⁻¹)
        (Set.uIcc R₀ (2 * r)) := fun t _ ↦ by
      dsimp only; rw [show (N : ℝ) - 1 - (N : ℝ) = (-1 : ℝ) by ring, Real.rpow_neg_one]
    rw [intervalIntegral.integral_congr heq, integral_inv_of_pos hR₀ (by positivity),
      Real.log_div (by positivity) hR₀.ne']
    have h1 : 1 ≤ Real.log r / Real.log 2 :=
      (one_le_div log_two_pos).mpr (Real.log_le_log zero_lt_two hr)
    calc Real.log (2 * r) - Real.log R₀
        ≤ 2 * Real.log r + |Real.log R₀| := by
          linarith [log_two_mul_le_two_mul_log hr, neg_le_abs (Real.log R₀)]
      _ ≤ 2 * Real.log r + |Real.log R₀| * (Real.log r / Real.log 2) := by
          nlinarith [abs_nonneg (Real.log R₀)]
      _ = (2 + |Real.log R₀| / Real.log 2) * Real.log r := by ring
  · rw [ite_of_false (not_lt.mpr hsN.le), ite_of_false hsN.ne']
    have hexp : (N : ℝ) - 1 - s < -1 := by linarith
    have hsub_pos : 0 < s - (N : ℝ) := sub_pos.mpr hsN
    rw [integral_rpow (Or.inr ⟨hexp.ne, Set.notMem_uIcc_of_lt hR₀ (by positivity)⟩),
      show (N : ℝ) - 1 - s + 1 = (N : ℝ) - s by ring]
    have h2r_nn : 0 ≤ (2 * r) ^ ((N : ℝ) - s) := Real.rpow_nonneg (by positivity) _
    calc ((2 * r) ^ ((N : ℝ) - s) - R₀ ^ ((N : ℝ) - s)) / ((N : ℝ) - s)
        = (R₀ ^ ((N : ℝ) - s) - (2 * r) ^ ((N : ℝ) - s)) / (s - (N : ℝ)) := by
          have hne : s - (N : ℝ) ≠ 0 := hsub_pos.ne'
          rw [show (N : ℝ) - s = -(s - (N : ℝ)) by ring]; field_simp [hne]; ring
      _ ≤ R₀ ^ ((N : ℝ) - s) / (s - (N : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) hsub_pos.le

private lemma intervalIntegral_inv_mul_log_rpow_le {σ R₀ r : ℝ}
    (hR₀ : Real.exp 1 ≤ R₀) (hr : Real.exp (Real.exp 1) ≤ r) (hR₀r : R₀ ≤ 2 * r) :
    ∫ t in R₀..(2 * r), t⁻¹ * Real.log t ^ σ ≤
      (if σ < -1 then Real.log R₀ ^ (σ + 1) / (-(σ + 1))
       else if σ = -1 then (1 + Real.log 2) * Real.log (Real.log r)
       else 2 ^ (σ + 1) / (σ + 1) * Real.log r ^ (σ + 1)) := by
  have hR₀1 : 1 < R₀ := by linarith [exp_one_gt_two]
  have hlogR₀_ge : 1 ≤ Real.log R₀ := one_le_log_of_exp_one_le hR₀
  have hr2 : 2 ≤ r := by linarith [four_lt_exp_exp_one]
  have hlog2r_pos : 0 < Real.log (2 * r) := Real.log_pos (by linarith)
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹ * Real.log t ^ σ) (Set.uIcc R₀ (2 * r)) := by
    rw [Set.uIcc_of_le hR₀r]
    exact (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc R₀ (2 * r)) ↦
      (zero_lt_one.trans_le (hR₀1.le.trans ht.1)).ne').mul
      (ContinuousOn.rpow_const
        (Real.continuousOn_log.mono fun t (ht : t ∈ Set.Icc R₀ (2 * r)) ↦
          (zero_lt_one.trans_le (hR₀1.le.trans ht.1)).ne')
        fun t (ht : t ∈ Set.Icc R₀ (2 * r)) ↦ Or.inl (Real.log_pos (hR₀1.trans_le ht.1)).ne')
  have hderiv_ne : σ + 1 ≠ 0 → ∀ t ∈ Set.uIcc R₀ (2 * r),
      HasDerivAt (fun u : ℝ ↦ Real.log u ^ (σ + 1) / (σ + 1)) (t⁻¹ * Real.log t ^ σ) t := by
    intro hne t ht; rw [Set.uIcc_of_le hR₀r] at ht
    have ht_pos : 0 < t := zero_lt_one.trans_le (hR₀1.le.trans ht.1)
    have hlogt_pos : 0 < Real.log t := Real.log_pos (hR₀1.trans_le ht.1)
    have h1 := ((Real.hasDerivAt_log ht_pos.ne').rpow_const (p := σ + 1)
      (Or.inl hlogt_pos.ne')).div_const (σ + 1)
    convert h1 using 1; rw [show σ + 1 - 1 = σ by ring]; field_simp [hne]
  rcases lt_trichotomy σ (-1) with hσ | rfl | hσ
  · rw [ite_of_true hσ, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (hderiv_ne (by linarith)) hcont.intervalIntegrable]
    have hpos_neg : 0 < -(σ + 1) := by linarith
    have h2r_nn : 0 ≤ Real.log (2 * r) ^ (σ + 1) := Real.rpow_nonneg hlog2r_pos.le _
    calc Real.log (2 * r) ^ (σ + 1) / (σ + 1) - Real.log R₀ ^ (σ + 1) / (σ + 1)
        = (Real.log R₀ ^ (σ + 1) - Real.log (2 * r) ^ (σ + 1)) / (-(σ + 1)) := by
          have hne' : -(σ + 1) ≠ 0 := hpos_neg.ne'
          rw [show σ + 1 = -(-(σ + 1)) by ring]; field_simp [hne']; ring
      _ ≤ Real.log R₀ ^ (σ + 1) / (-(σ + 1)) := div_le_div_of_nonneg_right (by linarith) hpos_neg.le
  · rw [ite_of_false (lt_irrefl _), ite_of_true rfl]
    have hderiv : ∀ t ∈ Set.uIcc R₀ (2 * r),
        HasDerivAt (fun u : ℝ ↦ Real.log (Real.log u)) (t⁻¹ * Real.log t ^ (-1 : ℝ)) t := by
      intro t ht; rw [Set.uIcc_of_le hR₀r] at ht
      have ht_pos : 0 < t := zero_lt_one.trans_le (hR₀1.le.trans ht.1)
      have hlogt_pos : 0 < Real.log t := Real.log_pos (hR₀1.trans_le ht.1)
      refine ((Real.hasDerivAt_log hlogt_pos.ne').comp t
        (Real.hasDerivAt_log ht_pos.ne')).congr_deriv ?_
      rw [show (-1 : ℝ) = -(1 : ℝ) by norm_num, Real.rpow_neg hlogt_pos.le, Real.rpow_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hloglogR₀_nn : 0 ≤ Real.log (Real.log R₀) := Real.log_nonneg hlogR₀_ge
    linarith [log_log_two_mul_le hr]
  · rw [ite_of_false (not_lt.mpr hσ.le), ite_of_false hσ.ne',
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (hderiv_ne (by linarith)) hcont.intervalIntegrable]
    have hpos : 0 < σ + 1 := by linarith
    have hR₀_nn : 0 ≤ Real.log R₀ ^ (σ + 1) := Real.rpow_nonneg (by linarith) _
    calc Real.log (2 * r) ^ (σ + 1) / (σ + 1) - Real.log R₀ ^ (σ + 1) / (σ + 1)
        ≤ Real.log (2 * r) ^ (σ + 1) / (σ + 1) := sub_le_self _ (div_nonneg hR₀_nn hpos.le)
      _ ≤ (2 * Real.log r) ^ (σ + 1) / (σ + 1) := div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hlog2r_pos.le (log_two_mul_le_two_mul_log hr2) hpos.le) hpos.le
      _ = 2 ^ (σ + 1) / (σ + 1) * Real.log r ^ (σ + 1) := by
          rw [Real.mul_rpow two_pos.le (Real.log_nonneg (by linarith))]; ring

private lemma integrableOn_Ioi_rpow_mul_one_add_log_rpow {γ : ℝ} {N : ℕ}
    (hγN : γ < (N : ℝ)) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun u : ℝ ↦ u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ)
      (Set.Ioi 2) volume := by
  have hsub : 0 < (N : ℝ) - γ := sub_pos.mpr hγN
  set δ : ℝ := ((N : ℝ) - γ) / (2 * σ); have hδ : 0 < δ := div_pos hsub (by positivity)
  set C_u : ℝ := (1 + δ⁻¹) ^ σ
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : (γ - (N : ℝ)) / 2 - 1 < -1) zero_lt_two).const_mul
      C_u)
    (((by fun_prop : Measurable fun u : ℝ ↦ u ^ (γ - (N : ℝ) - 1)).mul
      ((measurable_const.add Real.measurable_log).pow_const σ)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu2 : 2 < u := hu
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have h1log : 1 + Real.log u ≤ (1 + δ⁻¹) * u ^ δ := by
    linarith [log_le_inv_mul_rpow hδ hu1, (Real.one_le_rpow hu1 hδ.le : 1 ≤ u ^ δ)]
  have hrpow_log : (1 + Real.log u) ^ σ ≤ C_u * u ^ (((N : ℝ) - γ) / 2) := by
    calc (1 + Real.log u) ^ σ ≤ ((1 + δ⁻¹) * u ^ δ) ^ σ :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hu1]) h1log hσ.le
      _ = C_u * u ^ (((N : ℝ) - γ) / 2) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le δ),
            ← Real.rpow_mul hu_pos.le]; congr 2; dsimp only [δ]; field_simp [hσ.ne']
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu_pos.le _)
    (Real.rpow_nonneg (by linarith [Real.log_nonneg hu1]) _))]
  calc u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ
      ≤ u ^ (γ - (N : ℝ) - 1) * (C_u * u ^ (((N : ℝ) - γ) / 2)) :=
        mul_le_mul_of_nonneg_left hrpow_log (Real.rpow_nonneg hu_pos.le _)
    _ = C_u * u ^ ((γ - (N : ℝ)) / 2 - 1) := by
        rw [← mul_left_comm, ← Real.rpow_add hu_pos]; congr 2; ring

private lemma integral_Ioi_rpow_mul_log_rpow_le {N : ℕ} {γ σ r : ℝ}
    (hγN : γ < (N : ℝ)) (hr : Real.exp (Real.exp 1) ≤ r) :
    IntegrableOn (fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ)
      (Set.Ioi (2 * r)) volume ∧
    ∫ t in Set.Ioi (2 * r), t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ ≤
      (if σ ≤ 0 then 2 ^ (γ - (N : ℝ)) / ((N : ℝ) - γ) * r ^ (γ - (N : ℝ))
       else (∫ u in Set.Ioi 2, u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ) *
         r ^ (γ - (N : ℝ)) * Real.log r ^ σ) := by
  have hr4 : 4 ≤ r := four_lt_exp_exp_one.le.trans hr
  have hr_pos : 0 < r := by linarith
  have hsub_pos : 0 < (N : ℝ) - γ := sub_pos.mpr hγN
  have hexp_lt : γ - (N : ℝ) - 1 < -1 := by linarith
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ)
      (volume.restrict (Set.Ioi (2 * r))) :=
    ((by fun_prop : Measurable fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1)).mul
      (Real.measurable_log.pow_const σ)).aestronglyMeasurable.restrict
  split_ifs with hσ
  · have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1)) (Set.Ioi (2 * r)) volume :=
      integrableOn_Ioi_rpow_of_lt hexp_lt (by positivity)
    have hpt : ∀ t ∈ Set.Ioi (2 * r),
        ‖t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ‖ ≤ t ^ (γ - (N : ℝ) - 1) := by
      intro t ht; have ht_gt : 2 * r < t := ht; have ht_pos : 0 < t := by linarith
      have hlogt1 : 1 ≤ Real.log t := one_le_log_of_exp_one_le (exp_one_le_four.trans (by linarith))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (Real.rpow_nonneg (by linarith) _))]
      exact mul_le_of_le_one_right (Real.rpow_nonneg ht_pos.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hlogt1 hσ)
    have hint : IntegrableOn (fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ)
        (Set.Ioi (2 * r)) volume :=
      Integrable.mono' hdom hm (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
    refine ⟨hint, ?_⟩
    calc ∫ t in Set.Ioi (2 * r), t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ
        ≤ ∫ t in Set.Ioi (2 * r), t ^ (γ - (N : ℝ) - 1) :=
          setIntegral_mono_on hint hdom measurableSet_Ioi fun t ht ↦
            (le_abs_self _).trans (hpt t ht)
      _ = -(2 * r) ^ (γ - (N : ℝ) - 1 + 1) / (γ - (N : ℝ) - 1 + 1) :=
          integral_Ioi_rpow_of_lt hexp_lt (by positivity)
      _ = 2 ^ (γ - (N : ℝ)) / ((N : ℝ) - γ) * r ^ (γ - (N : ℝ)) := by
          have hne : (N : ℝ) - γ ≠ 0 := hsub_pos.ne'
          rw [show γ - (N : ℝ) - 1 + 1 = γ - (N : ℝ) by ring, Real.mul_rpow two_pos.le hr_pos.le,
            show γ - (N : ℝ) = -((N : ℝ) - γ) by ring]; field_simp [hne]
  · push Not at hσ
    set K_u : ℝ := ∫ u in Set.Ioi 2, u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ
    have hint_u := integrableOn_Ioi_rpow_mul_one_add_log_rpow hγN hσ
    have hlogr1 : 1 ≤ Real.log r := one_le_log_of_exp_one_le (exp_one_le_four.trans hr4)
    let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ r hr_pos.ne'
    have he_map : Measure.map e volume = ENNReal.ofReal r⁻¹ • volume := by
      refine Measure.ext fun s _ ↦ ?_
      rw [Measure.map_apply e.measurable ‹_›, smul_apply, smul_eq_mul]
      have hpre : e ⁻¹' s = r⁻¹ • s := by
        ext u; simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀
          (inv_ne_zero hr_pos.ne'), inv_inv, e, MeasurableEquiv.coe_mulLeft₀, smul_eq_mul]
      rw [hpre, Measure.addHaar_smul volume r⁻¹ s, finrank_self, pow_one,
        abs_of_pos (inv_pos.mpr hr_pos)]
    have he_pre : e ⁻¹' Set.Ioi (2 * r) = Set.Ioi 2 := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioi, e, MeasurableEquiv.coe_mulLeft₀]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
    have hpt_u : ∀ u ∈ Set.Ioi (2 : ℝ),
        ‖(r * u) ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ‖ ≤
          (r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ) *
            (u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ) := by
      intro u hu
      have hu2 : 2 < u := hu; have hu1 : 1 ≤ u := by linarith
      have hu_pos : 0 < u := by linarith
      have hlog_prod : Real.log (r * u) ≤ Real.log r * (1 + Real.log u) := by
        rw [Real.log_mul hr_pos.ne' hu_pos.ne']; nlinarith [Real.log_nonneg hu1]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (Real.log_nonneg (by nlinarith)) _)),
        Real.mul_rpow hr_pos.le hu_pos.le]
      have hpow_log : Real.log (r * u) ^ σ ≤ Real.log r ^ σ * (1 + Real.log u) ^ σ := by
        rw [← Real.mul_rpow (by linarith) (by linarith [Real.log_nonneg hu1])]
        exact Real.rpow_le_rpow (Real.log_nonneg (by nlinarith)) hlog_prod hσ.le
      calc r ^ (γ - (N : ℝ) - 1) * u ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ
          ≤ r ^ (γ - (N : ℝ) - 1) * u ^ (γ - (N : ℝ) - 1) *
              (Real.log r ^ σ * (1 + Real.log u) ^ σ) :=
            mul_le_mul_of_nonneg_left hpow_log (by positivity)
        _ = (r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ) *
              (u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ) := by ring
    have hint_scaled : IntegrableOn
        (fun u : ℝ ↦ (r * u) ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ)
        (Set.Ioi 2) volume :=
      Integrable.mono' (hint_u.const_mul (r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ))
        (((by fun_prop : Measurable fun u : ℝ ↦ (r * u) ^ (γ - (N : ℝ) - 1)).mul
          ((Real.measurable_log.comp (measurable_const.mul measurable_id)).pow_const
            σ)).aestronglyMeasurable.restrict)
        (ae_restrict_of_forall_mem measurableSet_Ioi hpt_u)
    refine ⟨?_, ?_⟩
    · have h2 := e.measurableEmbedding.integrableOn_map_iff.mpr
        (by rw [he_pre]; exact hint_scaled :
          IntegrableOn ((fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ) ∘ e)
            (e ⁻¹' Set.Ioi (2 * r)) volume)
      rw [he_map, IntegrableOn, Measure.restrict_smul] at h2
      have h3 := h2.smul_measure (ENNReal.ofReal_ne_top : ENNReal.ofReal r ≠ ⊤)
      rwa [smul_smul, ← ENNReal.ofReal_mul hr_pos.le, mul_inv_cancel₀ hr_pos.ne',
        ENNReal.ofReal_one, one_smul] at h3
    · have h1 := e.measurableEmbedding.setIntegral_map (μ := volume)
        (fun t : ℝ ↦ t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ) (Set.Ioi (2 * r))
      rw [he_map, he_pre, Measure.restrict_smul, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hr_pos.le), smul_eq_mul] at h1
      dsimp only [e, MeasurableEquiv.coe_mulLeft₀] at h1
      rw [show ∫ t in Set.Ioi (2 * r), t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ =
          r * ∫ u in Set.Ioi 2, (r * u) ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ by
        rw [← h1, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]]
      have hint_le : ∫ u in Set.Ioi 2, (r * u) ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ ≤
          (r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ) * K_u := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on hint_scaled
          (hint_u.const_mul (r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ))
          measurableSet_Ioi fun u hu ↦ (le_abs_self _).trans (hpt_u u hu)
      calc r * ∫ u in Set.Ioi 2, (r * u) ^ (γ - (N : ℝ) - 1) * Real.log (r * u) ^ σ
          ≤ r * ((r ^ (γ - (N : ℝ) - 1) * Real.log r ^ σ) * K_u) :=
            mul_le_mul_of_nonneg_left hint_le hr_pos.le
        _ = K_u * (r ^ (γ - (N : ℝ) - 1) * r) * Real.log r ^ σ := by ring
        _ = K_u * r ^ (γ - (N : ℝ)) * Real.log r ^ σ := by
            rw [← Real.rpow_add_one hr_pos.ne']; congr 1; ring

private lemma integrableOn_Ioi_rpow_mul_const {a b C R : ℝ}
    (hab : a + b < -1) (hR : 0 < R) :
    IntegrableOn (fun t : ℝ ↦ t ^ a * (C * t ^ b)) (Set.Ioi R) volume := by
  refine ((integrableOn_Ioi_rpow_of_lt hab hR).const_mul C).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  dsimp only; rw [mul_left_comm, ← Real.rpow_add (hR.trans ht)]
end RadialCalculus

/-! ### 4. Lemma 5.2: Power-law decay (`s > γ`) -/

section PowerDecay

/-- Asymptotic Riesz potential upper bound (Lemma 5.2 / `[MVS-JDE, Lemma A.1]` in
`arXiv:2106.03581v1`): for `0 < γ < N`,
`s > γ`, and nonnegative `v ∈ L^1_loc(ℝ^N)` satisfying `v(x) ‖x‖^s ≤ C₀` for `‖x‖ ≥ R₀`,
`(I_γ * v)(x)` is bounded for large `‖x‖` by `C * ‖x‖^(γ - s)` if `s < N`,
`C * ‖x‖^(γ - N) * log ‖x‖` if `s = N`, and `C * ‖x‖^(γ - N)` if `s > N`. -/
theorem exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le
    {N : ℕ} {γ s C₀ R₀ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hs : γ < s)
    (hC₀ : 0 ≤ C₀) (hR₀ : 0 < R₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_bound : ∀ x : EuclideanSpace ℝ (Fin N), R₀ ≤ ‖x‖ → v x * ‖x‖ ^ s ≤ C₀) :
    ∃ C > 0, ∃ R₁ : ℝ, max 2 R₀ ≤ R₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ →
        rieszPotentialOfReal N γ v x ≤
          ENNReal.ofReal (C *
            (if s < (N : ℝ) then ‖x‖ ^ (γ - s)
             else if s = (N : ℝ) then ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖
             else ‖x‖ ^ (γ - (N : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin N)
  have _ := hv_nn
  have hs_pos : 0 < s := hγ₀.trans hs
  set R₁ : ℝ := max 2 (2 * R₀)
  have hR₁_ge : max 2 R₀ ≤ R₁ := max_le_max_left 2 (by linarith)
  set M₀ : ℝ := (∫⁻ y in Metric.closedBall (0 : E) R₀, ‖v y‖ₑ).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  set ω : ℝ := (N : ℝ) * volume.real (Metric.ball (0 : E) 1)
  set c_mid : ℝ := if s < (N : ℝ) then 2 ^ ((N : ℝ) - s) / ((N : ℝ) - s)
    else if s = (N : ℝ) then 2 + |Real.log R₀| / Real.log 2
    else R₀ ^ ((N : ℝ) - s) / (s - (N : ℝ))
  have hc_mid_nn : 0 ≤ c_mid := by
    dsimp only [c_mid]; split_ifs with h1 h2
    · exact div_nonneg (by positivity) (sub_pos.mpr h1).le
    · positivity
    · exact div_nonneg (by positivity) (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).le
  set K₁ : ℝ := 2 ^ ((N : ℝ) - γ) * M₀ * max 1 ((Real.log 2)⁻¹)
  set K₂ : ℝ := C₀ * 2 ^ s * ω * ((2 : ℝ) ^ (-γ) / γ) * max 1 ((Real.log 2)⁻¹)
  set K₃ : ℝ := 2 ^ ((N : ℝ) - γ) * ω * C₀ * c_mid
  set K₄ : ℝ := 2 ^ ((N : ℝ) - γ) * ω * C₀ * (2 ^ (γ - s) / (s - γ)) * max 1 ((Real.log 2)⁻¹)
  have hK_nn : 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [K₁, K₂, K₃, K₄, ω]; positivity)
  refine ⟨TauCeti.rieszPotentialConst N γ * (K₁ + K₂ + K₃ + K₄ + 1),
    mul_pos (TauCeti.rieszPotentialConst_pos hγ₀ hγN)
      (by linarith [hK_nn.1, hK_nn.2.1, hK_nn.2.2.1, hK_nn.2.2.2]),
    R₁, hR₁_ge, fun x hx ↦ ?_⟩
  have hr2 : 2 ≤ ‖x‖ := (le_max_left 2 (2 * R₀)).trans hx
  have hr2R₀ : 2 * R₀ ≤ ‖x‖ := (le_max_right 2 (2 * R₀)).trans hx
  have hR₀_le_2r : R₀ ≤ 2 * ‖x‖ := by linarith
  have hr_pos : 0 < ‖x‖ := zero_lt_two.trans_le hr2
  have hlogr_pos : 0 < Real.log ‖x‖ := log_two_pos.trans_le (Real.log_le_log zero_lt_two hr2)
  set B : ℝ := if s < (N : ℝ) then ‖x‖ ^ (γ - s)
    else if s = (N : ℝ) then ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖
    else ‖x‖ ^ (γ - (N : ℝ))
  have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> positivity
  have hrN_le_B : ‖x‖ ^ (γ - (N : ℝ)) ≤ max 1 ((Real.log 2)⁻¹) * B := by
    dsimp only [B]; split_ifs with h1 h2
    · exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · have h1' : 1 ≤ (Real.log 2)⁻¹ * Real.log ‖x‖ := by
        rw [← inv_mul_cancel₀ log_two_pos.ne']
        exact mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hr2)
          (inv_nonneg.mpr log_two_pos.le)
      calc ‖x‖ ^ (γ - (N : ℝ)) ≤ ((Real.log 2)⁻¹ * Real.log ‖x‖) * ‖x‖ ^ (γ - (N : ℝ)) :=
            le_mul_of_one_le_left (by positivity) h1'
        _ ≤ max 1 ((Real.log 2)⁻¹) * (‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖) := by
            nlinarith [le_max_right (1 : ℝ) ((Real.log 2)⁻¹),
              (by positivity : 0 ≤ ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖)]
    · exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  have hrs_le_B : ‖x‖ ^ (γ - s) ≤ max 1 ((Real.log 2)⁻¹) * B := by
    rcases lt_trichotomy s (N : ℝ) with hsN | rfl | hsN
    · dsimp only [B]; rw [ite_of_true hsN]
      exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
    · exact hrN_le_B
    · dsimp only [B]; rw [ite_of_false (not_lt.mpr hsN.le), ite_of_false hsN.ne']
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  have hv_rpow : ∀ y : E, R₀ ≤ ‖y‖ → v y ≤ C₀ * ‖y‖ ^ (-s) := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := hR₀.trans_le hy
    calc v y = (v y * ‖y‖ ^ s) * ‖y‖ ^ (-s) := by
          rw [mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C₀ * ‖y‖ ^ (-s) := mul_le_mul_of_nonneg_right (hv_bound y hy) (by positivity)
  have hmul_bound : ‖x‖ ^ (γ - (N : ℝ)) *
      (if s < (N : ℝ) then 2 ^ ((N : ℝ) - s) / ((N : ℝ) - s) * ‖x‖ ^ ((N : ℝ) - s)
       else if s = (N : ℝ) then (2 + |Real.log R₀| / Real.log 2) * Real.log ‖x‖
       else R₀ ^ ((N : ℝ) - s) / (s - (N : ℝ))) = c_mid * B := by
    dsimp only [c_mid, B]; split_ifs with h1 h2
    · have hpow : ‖x‖ ^ (γ - (N : ℝ)) * ‖x‖ ^ ((N : ℝ) - s) = ‖x‖ ^ (γ - s) := by
        rw [← Real.rpow_add hr_pos]; congr 1; ring
      linear_combination (2 ^ ((N : ℝ) - s) / ((N : ℝ) - s)) * hpow
    · ring
    · ring
  refine rieszPotentialOfReal_le_of_four_region_bounds hγ₀ hγN hR₀
    hK_nn.1 hK_nn.2.1 hK_nn.2.2.1 hK_nn.2.2.2 hv_loc x hr2R₀ hB_pos.le
    (by
      dsimp only [K₁, M₀]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ ((N : ℝ) - γ)) hM₀_nn])
    (C₀ * 2 ^ s * ‖x‖ ^ (-s)) (by positivity)
    (fun y hy1 _ ↦ by
      calc v y ≤ C₀ * ‖y‖ ^ (-s) := hv_rpow y (by linarith)
        _ ≤ C₀ * (2⁻¹ * ‖x‖) ^ (-s) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hr_pos)
              (by linarith) (neg_nonpos.mpr hs_pos.le)) hC₀
        _ = C₀ * 2 ^ s * ‖x‖ ^ (-s) := by rw [half_mul_rpow hr_pos.le, neg_neg]; ring)
    (by
      have hcoeff : 0 ≤ C₀ * 2 ^ s * ω * ((2 : ℝ) ^ (-γ) / γ) := by dsimp only [ω]; positivity
      have hball_eq : C₀ * 2 ^ s * ‖x‖ ^ (-s) * (N : ℝ) * volume.real (Metric.ball (0 : E) 1) *
          ((‖x‖ / 2) ^ γ / γ) = C₀ * 2 ^ s * ω * ((2 : ℝ) ^ (-γ) / γ) * ‖x‖ ^ (γ - s) := by
        rw [show ‖x‖ / 2 = 2⁻¹ * ‖x‖ by ring, half_mul_rpow hr_pos.le]; dsimp only [ω]
        have hpow : ‖x‖ ^ γ * ‖x‖ ^ (-s) = ‖x‖ ^ (γ - s) := by rw [← Real.rpow_add hr_pos]; congr 1
        linear_combination C₀ * 2 ^ s * ω * (2 ^ (-γ) / γ) * hpow
      rw [hball_eq]; dsimp only [K₂]; nlinarith)
    (fun y hy ↦ hv_rpow y hy.le)
    (fun t ht ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hR₀.trans ht).le _))
    (by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hR₀_le_2r]
      have hcont_t : ContinuousOn (fun t : ℝ ↦ t) (Set.Icc R₀ (2 * ‖x‖)) := continuousOn_id
      have hne0 : ∀ t ∈ Set.Icc R₀ (2 * ‖x‖), (t : ℝ) ≠ 0 :=
        fun t ht ↦ (hR₀.trans_le ht.1).ne'
      exact (hcont_t.rpow_const fun t ht ↦ Or.inl (hne0 t ht)).mul
        (continuousOn_const.mul (hcont_t.rpow_const fun t ht ↦ Or.inl (hne0 t ht))))
    (by
      have heq_int : ∫ t in R₀..(2 * ‖x‖), t ^ ((N : ℝ) - 1) * (C₀ * t ^ (-s)) =
          C₀ * ∫ t in R₀..(2 * ‖x‖), t ^ ((N : ℝ) - 1 - s) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hR₀_le_2r] at ht
        rw [mul_left_comm, ← Real.rpow_add (hR₀.trans_le ht.1)]; congr 2
      have hrad := intervalIntegral_rpow_sub_one_le (N := N) hs_pos hR₀ hr2
      dsimp only [ω, K₃] at *; rw [heq_int]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrad hC₀) (by positivity)) (by positivity)).trans_eq
        (by linear_combination 2 ^ ((N : ℝ) - γ) * ω * C₀ * hmul_bound))
    (by
      refine (integrableOn_Ioi_rpow_mul_const (a := (N : ℝ) - 1 + (γ - (N : ℝ)))
        (b := -s) (C := C₀) (by linarith) (by positivity)).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
      dsimp only; rw [Real.rpow_add (by linarith [mem_Ioi.mp ht])]; ring)
    (by
      have heq_int : ∫ t in Set.Ioi (2 * ‖x‖),
          t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-s))) =
          C₀ * ((2 * ‖x‖) ^ (γ - s) / (s - γ)) := by
        have heq_fun : Set.EqOn
            (fun t : ℝ ↦ t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-s))))
            (fun t : ℝ ↦ C₀ * t ^ (γ - s - 1)) (Set.Ioi (2 * ‖x‖)) := fun t ht ↦ by
          have ht_pos : 0 < t := by linarith [mem_Ioi.mp ht]
          dsimp only
          rw [show t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-s))) =
              C₀ * (t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * t ^ (-s))) by ring,
            rpow_three_add_eq ht_pos]; congr 2; ring
        have hne : s - γ ≠ 0 := (sub_pos.mpr hs).ne'
        rw [setIntegral_congr_fun measurableSet_Ioi heq_fun, integral_const_mul,
          integral_Ioi_rpow_of_lt (by linarith : γ - s - 1 < -1) (by positivity),
          show γ - s - 1 + 1 = γ - s by ring, show γ - s = -(s - γ) by ring]; field_simp [hne]
      dsimp only [ω, K₄] at *; rw [heq_int]
      have hcoeff : 0 ≤ 2 ^ ((N : ℝ) - γ) * ω * C₀ * (2 ^ (γ - s) / (s - γ)) := by
        dsimp only [ω]; positivity
      calc 2 ^ ((N : ℝ) - γ) * (ω * (C₀ * ((2 * ‖x‖) ^ (γ - s) / (s - γ))))
          = 2 ^ ((N : ℝ) - γ) * ω * C₀ * (2 ^ (γ - s) / (s - γ)) * ‖x‖ ^ (γ - s) := by
            rw [Real.mul_rpow two_pos.le hr_pos.le]; ring
        _ ≤ 2 ^ ((N : ℝ) - γ) * ω * C₀ * (2 ^ (γ - s) / (s - γ)) *
              (max 1 ((Real.log 2)⁻¹) * B) := by nlinarith
        _ = 2 ^ ((N : ℝ) - γ) * ω * C₀ * (2 ^ (γ - s) / (s - γ)) *
              max 1 ((Real.log 2)⁻¹) * B := by ring)

private lemma limsup_rieszPotentialOfReal_mul_inv_scale_lt_top {N : ℕ} {γ R₁ C : ℝ}
    {v : EuclideanSpace ℝ (Fin N) → ℝ} {B invB : EuclideanSpace ℝ (Fin N) → ℝ}
    (hC : 0 ≤ C)
    (hC_bound : ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ →
      rieszPotentialOfReal N γ v x ≤ ENNReal.ofReal (C * B x))
    (hinvB_nn : ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ → 0 ≤ invB x)
    (hprod_one : ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ → B x * invB x = 1) :
    Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialOfReal N γ v x * ENNReal.ofReal (invB x))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤ := by
  refine limsup_cobounded_lt_top_of_eventually_norm_ge_le (C := C) (R₁ := R₁) fun x hx ↦ ?_
  have hB_nn : 0 ≤ B x := by
    by_contra hlt; push Not at hlt; nlinarith [hinvB_nn x hx, hprod_one x hx]
  refine (mul_le_mul' (hC_bound x hx) le_rfl).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hC hB_nn), mul_assoc, hprod_one x hx, mul_one]

/-- `Filter.limsup` corollary of Lemma 5.2 (`[MVS-JDE, Lemma A.1]` in `arXiv:2106.03581v1`). -/
theorem limsup_rieszPotentialOfReal_mul_scale_lt_top
    {N : ℕ} {γ s : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hs : γ < s)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_lim : Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin N) ↦ ENNReal.ofReal (v x * ‖x‖ ^ s))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤) :
    Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialOfReal N γ v x *
          ENNReal.ofReal (if s < (N : ℝ) then ‖x‖ ^ (s - γ)
            else if s = (N : ℝ) then ‖x‖ ^ ((N : ℝ) - γ) / Real.log ‖x‖
            else ‖x‖ ^ ((N : ℝ) - γ)))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤ := by
  obtain ⟨C₀, hC₀, R₀, hR₀, hv_bound⟩ := eventually_norm_ge_le_of_limsup_lt_top 1 hv_lim
  obtain ⟨_, hC, R₁, hR₁, hC_bound⟩ :=
    exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le hγ₀ hγN hs hC₀
      (zero_lt_one.trans_le hR₀) hv_loc hv_nn hv_bound
  refine limsup_rieszPotentialOfReal_mul_inv_scale_lt_top hC.le hC_bound
    (fun x hx ↦ by
      have hr2 : 2 ≤ ‖x‖ := ((le_max_left 2 R₀).trans hR₁).trans hx
      have := log_two_pos.trans_le (Real.log_le_log zero_lt_two hr2); split_ifs <;> positivity)
    (fun x hx ↦ by
      have hr2 : 2 ≤ ‖x‖ := ((le_max_left 2 R₀).trans hR₁).trans hx
      have hr_pos : 0 < ‖x‖ := zero_lt_two.trans_le hr2
      have hlogr_pos : 0 < Real.log ‖x‖ := log_two_pos.trans_le (Real.log_le_log zero_lt_two hr2)
      split_ifs
      · exact rpow_sub_mul_rpow_sub_eq_one hr_pos
      · rw [mul_div_assoc', mul_comm (‖x‖ ^ (γ - (N : ℝ))) (Real.log ‖x‖), mul_assoc,
          rpow_sub_mul_rpow_sub_eq_one hr_pos, mul_one, div_self hlogr_pos.ne']
      · exact rpow_sub_mul_rpow_sub_eq_one hr_pos)

/-- Global `(1 + ‖x‖)` pointwise version of Lemma 5.2 (`[MVS-JDE, Lemma A.1]` in
`arXiv:2106.03581v1`). -/
theorem exists_rieszPotentialOfReal_le_one_add_norm_rpow
    {N : ℕ} {γ s C₀ : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hs : γ < s) (hC₀ : 0 ≤ C₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_bound : ∀ x : EuclideanSpace ℝ (Fin N), v x ≤ C₀ * (1 + ‖x‖) ^ (-s)) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N γ v x ≤
        ENNReal.ofReal (C *
          (if s < (N : ℝ) then (1 + ‖x‖) ^ (γ - s)
           else if s = (N : ℝ) then (1 + ‖x‖) ^ (γ - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖)
           else (1 + ‖x‖) ^ (γ - (N : ℝ)))) := by
  let E := EuclideanSpace ℝ (Fin N)
  have hs_pos : 0 < s := hγ₀.trans hs
  have hv_rpow : ∀ y : E, (0 : ℝ) < ‖y‖ → v y ≤ C₀ * ‖y‖ ^ (-s) := fun y hy_pos ↦
    (hv_bound y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hy_pos (by linarith) (neg_nonpos.mpr hs_pos.le)) hC₀)
  obtain ⟨C₁, hC₁_pos, R₁, hR₁_ge, hC₁_bound⟩ :=
    exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_le hγ₀ hγN hs hC₀ zero_lt_two
      hv_loc hv_nn fun x hx ↦ by
        have hx_pos : 0 < ‖x‖ := zero_lt_two.trans_le hx
        calc v x * ‖x‖ ^ s ≤ (C₀ * ‖x‖ ^ (-s)) * ‖x‖ ^ s :=
              mul_le_mul_of_nonneg_right (hv_rpow x hx_pos) (by positivity)
          _ = C₀ := by
              rw [mul_assoc, ← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hR₁_ge2 : 2 ≤ R₁ := (le_max_left 2 2).trans hR₁_ge
  set R₂ : ℝ := 2 * (R₁ + 1)
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  let B : E → ℝ := fun x ↦ if s < (N : ℝ) then (1 + ‖x‖) ^ (γ - s)
    else if s = (N : ℝ) then (1 + ‖x‖) ^ (γ - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖)
    else (1 + ‖x‖) ^ (γ - (N : ℝ))
  refine rieszPotentialOfReal_le_global_of_far_and_radial_dom (v := v)
    (g := fun t : ℝ ↦ C₀ * t ^ (-s))
    (C₁ * max (2 ^ (s - γ)) (2 ^ ((N : ℝ) - γ))) hγ₀ hγN (by linarith) hC₀ (by positivity)
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + R₁) _)
    (fun y _ ↦ (hv_bound y).trans (mul_le_of_le_one_right hC₀ (Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [norm_nonneg y]) (neg_nonpos.mpr hs_pos.le))))
    (fun t ht ↦ mul_nonneg hC₀ (Real.rpow_nonneg (hR₂_pos.trans ht).le _))
    ((integrableOn_Ioi_rpow_mul_const (a := (N : ℝ) - 1 + (γ - (N : ℝ)))
      (b := -s) (C := C₀) (by linarith) hR₂_pos).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        dsimp only; rw [Real.rpow_add (hR₂_pos.trans ht)]; ring))
    (fun y hy ↦ hv_rpow y (hR₂_pos.trans hy)) B
    (fun x ↦ by
      have := one_le_log_of_exp_one_le
        (by linarith [norm_nonneg x] : Real.exp 1 ≤ Real.exp 1 + ‖x‖)
      dsimp only [B]; split_ifs <;> positivity)
    (fun x hxR₁ ↦ by
      have hr2 : 2 ≤ ‖x‖ := hR₁_ge2.trans hxR₁
      have hr_pos : 0 < ‖x‖ := zero_lt_two.trans_le hr2
      have hpow_s : ‖x‖ ^ (γ - s) ≤ 2 ^ (s - γ) * (1 + ‖x‖) ^ (γ - s) := by
        rw [show γ - s = -(s - γ) by ring]
        exact rpow_le_two_mul_one_add_rpow (sub_pos.mpr hs) (by linarith)
      have hpow_N : ‖x‖ ^ (γ - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - γ) * (1 + ‖x‖) ^ (γ - (N : ℝ)) := by
        rw [show γ - (N : ℝ) = -((N : ℝ) - γ) by ring]
        exact rpow_le_two_mul_one_add_rpow (sub_pos.mpr hγN) (by linarith)
      have hcomp :
          (if s < (N : ℝ) then ‖x‖ ^ (γ - s)
           else if s = (N : ℝ) then ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖
           else ‖x‖ ^ (γ - (N : ℝ))) ≤
          max (2 ^ (s - γ)) (2 ^ ((N : ℝ) - γ)) * B x := by
        dsimp only [B]; rcases lt_trichotomy s (N : ℝ) with hsN | rfl | hsN
        · rw [ite_of_true hsN, ite_of_true hsN]
          exact hpow_s.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        · rw [ite_of_false (lt_irrefl _), ite_of_true rfl,
            ite_of_false (lt_irrefl _), ite_of_true rfl]
          have hlog : Real.log ‖x‖ ≤ Real.log (Real.exp 1 + ‖x‖) :=
            Real.log_le_log hr_pos (by linarith [Real.exp_pos 1])
          calc ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖
              ≤ (2 ^ ((N : ℝ) - γ) * (1 + ‖x‖) ^ (γ - (N : ℝ))) *
                  Real.log (Real.exp 1 + ‖x‖) :=
                mul_le_mul hpow_N hlog (Real.log_nonneg (by linarith)) (by positivity)
            _ = max (2 ^ ((N : ℝ) - γ)) (2 ^ ((N : ℝ) - γ)) *
                  ((1 + ‖x‖) ^ (γ - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖)) := by
                rw [max_self]; ring
        · rw [ite_of_false (not_lt.mpr hsN.le), ite_of_false hsN.ne',
            ite_of_false (not_lt.mpr hsN.le), ite_of_false hsN.ne']
          exact hpow_N.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      refine (hC₁_bound x hxR₁).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcomp hC₁_pos.le)
    (fun x hxR₁ ↦ by
      have hlog_ge1 := one_le_log_of_exp_one_le
        (by linarith [norm_nonneg x] : Real.exp 1 ≤ Real.exp 1 + ‖x‖)
      have hm1 : (1 + R₁) ^ (γ - max s (N : ℝ)) ≤ (1 + ‖x‖) ^ (γ - s) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [le_max_left s (N : ℝ)])).trans
          (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith) (sub_nonpos.mpr hs.le))
      have hm2 : (1 + R₁) ^ (γ - max s (N : ℝ)) ≤ (1 + ‖x‖) ^ (γ - (N : ℝ)) :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith)
          (by linarith [le_max_right s (N : ℝ)])).trans
          (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith) (sub_nonpos.mpr hγN.le))
      dsimp only [B]; split_ifs
      exacts [hm1, hm2.trans (le_mul_of_one_le_right (by positivity) hlog_ge1), hm2])

end PowerDecay

/-! ### 5. Lemma 5.3: Critical power `s = N` with logarithmic correction -/

section LogarithmicDecay

/-- Asymptotic Riesz potential upper bound at the critical power `s = N` with logarithmic
correction (Lemma 5.3 / `[MVS-JDE, Lemma A.2]` in `arXiv:2106.03581v1`). -/
theorem exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le
    {N : ℕ} {γ σ C₀ R₀ : ℝ}
    (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ))
    (hC₀ : 0 ≤ C₀) (hR₀ : Real.exp 1 ≤ R₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_bound : ∀ x : EuclideanSpace ℝ (Fin N),
      R₀ ≤ ‖x‖ → v x * ‖x‖ ^ (N : ℝ) / Real.log ‖x‖ ^ σ ≤ C₀) :
    ∃ C > 0, ∃ R₁ : ℝ, max (Real.exp (Real.exp 1)) R₀ ≤ R₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin N), R₁ ≤ ‖x‖ →
        rieszPotentialOfReal N γ v x ≤
          ENNReal.ofReal (C *
            (if σ < -1 then ‖x‖ ^ (γ - (N : ℝ))
             else if σ = -1 then ‖x‖ ^ (γ - (N : ℝ)) * Real.log (Real.log ‖x‖)
             else ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ (σ + 1))) := by
  let E := EuclideanSpace ℝ (Fin N); have _ := hv_nn
  have hR₀_pos : 0 < R₀ := (Real.exp_pos 1).trans_le hR₀
  have hR₀1 : 1 < R₀ := by linarith [exp_one_gt_two]
  set R₁ : ℝ := max (Real.exp (Real.exp 1)) (2 * R₀)
  have hR₁_ge : max (Real.exp (Real.exp 1)) R₀ ≤ R₁ :=
    max_le_max_left (Real.exp (Real.exp 1)) (by linarith)
  set M₀ : ℝ := (∫⁻ y in Metric.closedBall (0 : E) R₀, ‖v y‖ₑ).toReal
  have hM₀_nn : 0 ≤ M₀ := ENNReal.toReal_nonneg
  set ω : ℝ := (N : ℝ) * volume.real (Metric.ball (0 : E) 1)
  set c_mid : ℝ := if σ < -1 then Real.log R₀ ^ (σ + 1) / (-(σ + 1))
    else if σ = -1 then 1 + Real.log 2
    else 2 ^ (σ + 1) / (σ + 1)
  have hc_mid_nn : 0 ≤ c_mid := by
    have hlogR₀ : 1 ≤ Real.log R₀ := one_le_log_of_exp_one_le hR₀
    dsimp only [c_mid]; split_ifs with h1 h2
    · exact div_nonneg (by positivity) (by linarith)
    · linarith [log_two_pos]
    · have hpos : 0 < σ + 1 := by linarith [lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)]
      exact div_nonneg (by positivity) hpos.le
  set c_far : ℝ := if σ ≤ 0 then 2 ^ (γ - (N : ℝ)) / ((N : ℝ) - γ)
    else ∫ u in Set.Ioi 2, u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ
  have hc_far_nn : 0 ≤ c_far := by
    dsimp only [c_far]; split_ifs with hσ
    · exact div_nonneg (by positivity) (sub_pos.mpr hγN).le
    · refine setIntegral_nonneg measurableSet_Ioi fun u hu ↦ ?_
      have hu1 : 1 ≤ u := by linarith [mem_Ioi.mp hu]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Real.log_nonneg hu1]) _)
  set K₁ : ℝ := 2 ^ ((N : ℝ) - γ) * M₀
  set K₂ : ℝ := C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ω * ((2 : ℝ) ^ (-γ) / γ)
  set K₃ : ℝ := 2 ^ ((N : ℝ) - γ) * ω * C₀ * c_mid
  set K₄ : ℝ := 2 ^ ((N : ℝ) - γ) * ω * C₀ * c_far
  have hK_nn : 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [K₁, K₂, K₃, K₄, ω]; positivity)
  refine ⟨TauCeti.rieszPotentialConst N γ * (K₁ + K₂ + K₃ + K₄ + 1),
    mul_pos (TauCeti.rieszPotentialConst_pos hγ₀ hγN)
      (by linarith [hK_nn.1, hK_nn.2.1, hK_nn.2.2.1, hK_nn.2.2.2]),
    R₁, hR₁_ge, fun x hx ↦ ?_⟩
  have hree : Real.exp (Real.exp 1) ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hr2R₀ : 2 * R₀ ≤ ‖x‖ := (le_max_right _ _).trans hx
  have hR₀_le_2r : R₀ ≤ 2 * ‖x‖ := by linarith
  have hr4 : 4 ≤ ‖x‖ := four_lt_exp_exp_one.le.trans hree; have hr_pos : 0 < ‖x‖ := by linarith
  have hlogr_ge_e : Real.exp 1 ≤ Real.log ‖x‖ := by
    have h := Real.log_le_log (Real.exp_pos _) hree; rwa [Real.log_exp] at h
  have hlogr_ge1 : 1 ≤ Real.log ‖x‖ := by linarith [exp_one_gt_two]
  have hlogr_pos : 0 < Real.log ‖x‖ := zero_lt_one.trans_le hlogr_ge1
  have hloglogr_ge1 : 1 ≤ Real.log (Real.log ‖x‖) := one_le_log_of_exp_one_le hlogr_ge_e
  set B : ℝ := if σ < -1 then ‖x‖ ^ (γ - (N : ℝ))
    else if σ = -1 then ‖x‖ ^ (γ - (N : ℝ)) * Real.log (Real.log ‖x‖)
    else ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ (σ + 1)
  have hB_pos : 0 < B := by dsimp only [B]; split_ifs <;> positivity
  have hrN_le_B : ‖x‖ ^ (γ - (N : ℝ)) ≤ B := by
    dsimp only [B]; split_ifs
    · exact le_rfl
    · exact le_mul_of_one_le_right (by positivity) hloglogr_ge1
    · exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlogr_ge1 (by linarith))
  have hrN_log_le_B : ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ σ ≤ B := by
    dsimp only [B]; rcases lt_trichotomy σ (-1) with hσ | rfl | hσ
    · rw [ite_of_true hσ]; exact mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hlogr_ge1 (by linarith))
    · rw [ite_of_false (lt_irrefl _), ite_of_true rfl]
      have h1' : Real.log ‖x‖ ^ (-1 : ℝ) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hlogr_ge1 (by norm_num)
      exact mul_le_mul_of_nonneg_left (h1'.trans hloglogr_ge1) (by positivity)
    · rw [ite_of_false (not_lt.mpr hσ.le), ite_of_false hσ.ne']
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hlogr_ge1 (by linarith)) (by positivity)
  have hv_rpow : ∀ y : E, R₀ ≤ ‖y‖ → v y ≤ C₀ * ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ σ := fun y hy ↦ by
    have hy_pos : 0 < ‖y‖ := hR₀_pos.trans_le hy
    have h1 : v y * ‖y‖ ^ (N : ℝ) ≤ C₀ * Real.log ‖y‖ ^ σ :=
      (div_le_iff₀ (Real.rpow_pos_of_pos
        (zero_lt_one.trans_le (one_le_log_of_exp_one_le (hR₀.trans hy))) σ)).mp (hv_bound y hy)
    calc v y = (v y * ‖y‖ ^ (N : ℝ)) * ‖y‖ ^ (-(N : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hy_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (C₀ * Real.log ‖y‖ ^ σ) * ‖y‖ ^ (-(N : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = C₀ * ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ σ := by ring
  have hmul_bound : ‖x‖ ^ (γ - (N : ℝ)) *
      (if σ < -1 then Real.log R₀ ^ (σ + 1) / (-(σ + 1))
       else if σ = -1 then (1 + Real.log 2) * Real.log (Real.log ‖x‖)
       else 2 ^ (σ + 1) / (σ + 1) * Real.log ‖x‖ ^ (σ + 1)) = c_mid * B := by
    dsimp only [c_mid, B]; split_ifs <;> ring
  have hpt_far : ∀ t ∈ Set.Ioi (2 * ‖x‖),
      t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ)) =
      C₀ * (t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ) := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith [mem_Ioi.mp ht]
    rw [show t ^ ((N : ℝ) - 1) *
          (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ)) =
        C₀ * ((t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * t ^ (-(N : ℝ)))) *
          Real.log t ^ σ) by ring, rpow_three_add_eq ht_pos]; congr 3; ring
  refine rieszPotentialOfReal_le_of_four_region_bounds hγ₀ hγN hR₀_pos
    hK_nn.1 hK_nn.2.1 hK_nn.2.2.1 hK_nn.2.2.2 hv_loc x hr2R₀ hB_pos.le
    (by dsimp only [K₁, M₀]; exact mul_le_mul_of_nonneg_left hrN_le_B (by positivity))
    (C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ‖x‖ ^ (-(N : ℝ)) * Real.log ‖x‖ ^ σ) (by positivity)
    (fun y hy1 hy2 ↦ by
      have hrpow_y : ‖y‖ ^ (-(N : ℝ)) ≤ 2 ^ (N : ℝ) * ‖x‖ ^ (-(N : ℝ)) := by
        calc ‖y‖ ^ (-(N : ℝ)) ≤ (2⁻¹ * ‖x‖) ^ (-(N : ℝ)) := Real.rpow_le_rpow_of_nonpos
              (mul_pos (by norm_num) hr_pos) (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N))
          _ = 2 ^ (N : ℝ) * ‖x‖ ^ (-(N : ℝ)) := by rw [half_mul_rpow hr_pos.le, neg_neg]
      calc v y ≤ C₀ * ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ σ := hv_rpow y (by linarith)
        _ ≤ C₀ * (2 ^ (N : ℝ) * ‖x‖ ^ (-(N : ℝ))) * ((2 : ℝ) ^ |σ| * Real.log ‖x‖ ^ σ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrpow_y hC₀)
              (log_rpow_le_two_abs_mul_log hr4 hy1 hy2)
              (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _) (by positivity)
        _ = C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ‖x‖ ^ (-(N : ℝ)) * Real.log ‖x‖ ^ σ := by ring)
    (by
      have hcoeff : 0 ≤ C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ω * ((2 : ℝ) ^ (-γ) / γ) := by
        dsimp only [ω]; positivity
      have hball_eq :
          C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ‖x‖ ^ (-(N : ℝ)) * Real.log ‖x‖ ^ σ *
            (N : ℝ) * volume.real (Metric.ball (0 : E) 1) * ((‖x‖ / 2) ^ γ / γ) =
          (C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ω * ((2 : ℝ) ^ (-γ) / γ)) *
            (‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ σ) := by
        rw [show ‖x‖ / 2 = 2⁻¹ * ‖x‖ by ring, half_mul_rpow hr_pos.le]; dsimp only [ω]
        have hpow : ‖x‖ ^ γ * ‖x‖ ^ (-(N : ℝ)) = ‖x‖ ^ (γ - (N : ℝ)) := by
          rw [← Real.rpow_add hr_pos]; congr 1
        linear_combination C₀ * 2 ^ (N : ℝ) * 2 ^ |σ| * ω * (2 ^ (-γ) / γ) * Real.log ‖x‖ ^ σ * hpow
      rw [hball_eq]; dsimp only [K₂]; exact mul_le_mul_of_nonneg_left hrN_log_le_B hcoeff)
    (fun y hy ↦ hv_rpow y hy.le)
    (fun t ht ↦ mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg (hR₀_pos.trans ht).le _))
      (Real.rpow_nonneg (Real.log_pos (hR₀1.trans ht)).le _))
    (by
      have hN1 : 0 ≤ (N : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp (hγ₀.trans hγN))
        linarith
      let M_int : ℝ := C₀ * (2 * ‖x‖) ^ ((N : ℝ) - 1) * R₀ ^ (-(N : ℝ)) *
        max (Real.log R₀ ^ σ) (Real.log (2 * ‖x‖) ^ σ)
      have hmeas : Measurable fun t : ℝ ↦
          t ^ ((N : ℝ) - 1) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ) :=
        Measurable.mul (by fun_prop : Measurable fun t : ℝ ↦ t ^ ((N : ℝ) - 1))
          (Measurable.mul
            (measurable_const.mul (by fun_prop : Measurable fun t : ℝ ↦ t ^ (-(N : ℝ))))
            (Real.measurable_log.pow_const σ))
      refine (intervalIntegrable_const (c := M_int)).mono_fun hmeas.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht ↦ ?_)
      rw [Set.uIoc_of_le hR₀_le_2r] at ht; have ht_pos : 0 < t := hR₀_pos.trans ht.1; dsimp only
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht_pos.le _)
        (mul_nonneg (mul_nonneg hC₀ (Real.rpow_nonneg ht_pos.le _))
          (Real.rpow_nonneg (Real.log_pos (hR₀1.trans ht.1)).le _)))]
      have hp1 : t ^ ((N : ℝ) - 1) ≤ (2 * ‖x‖) ^ ((N : ℝ) - 1) :=
        Real.rpow_le_rpow ht_pos.le ht.2 hN1
      have hp2 : t ^ (-(N : ℝ)) ≤ R₀ ^ (-(N : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hR₀_pos ht.1.le (neg_nonpos.mpr (Nat.cast_nonneg N))
      have hp3 : Real.log t ^ σ ≤ max (Real.log R₀ ^ σ) (Real.log (2 * ‖x‖) ^ σ) := by
        rcases le_or_gt 0 σ with hσ0 | hσ0
        · exact (Real.rpow_le_rpow (Real.log_nonneg (hR₀1.trans ht.1).le)
            (Real.log_le_log ht_pos ht.2) hσ0).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (Real.log_pos hR₀1)
            (Real.log_le_log hR₀_pos ht.1.le) hσ0.le).trans (le_max_left _ _)
      have hp4 : 0 ≤ Real.log t ^ σ := Real.rpow_nonneg (Real.log_pos (hR₀1.trans ht.1)).le _
      dsimp only [M_int]
      calc t ^ ((N : ℝ) - 1) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ)
          = C₀ * t ^ ((N : ℝ) - 1) * t ^ (-(N : ℝ)) * Real.log t ^ σ := by ring
        _ ≤ C₀ * (2 * ‖x‖) ^ ((N : ℝ) - 1) * R₀ ^ (-(N : ℝ)) *
              max (Real.log R₀ ^ σ) (Real.log (2 * ‖x‖) ^ σ) := by gcongr
        _ ≤ ‖C₀ * (2 * ‖x‖) ^ ((N : ℝ) - 1) * R₀ ^ (-(N : ℝ)) *
              max (Real.log R₀ ^ σ) (Real.log (2 * ‖x‖) ^ σ)‖ := le_abs_self _)
    (by
      have heq_int : ∫ t in R₀..(2 * ‖x‖),
          t ^ ((N : ℝ) - 1) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ) =
          C₀ * ∫ t in R₀..(2 * ‖x‖), t⁻¹ * Real.log t ^ σ := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hR₀_le_2r] at ht; have ht_pos : 0 < t := hR₀_pos.trans_le ht.1
        calc t ^ ((N : ℝ) - 1) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ)
            = C₀ * ((t ^ ((N : ℝ) - 1) * t ^ (-(N : ℝ))) * Real.log t ^ σ) := by ring
          _ = C₀ * (t⁻¹ * Real.log t ^ σ) := by
              rw [← Real.rpow_add ht_pos, show (N : ℝ) - 1 + -(N : ℝ) = (-1 : ℝ) by ring,
                Real.rpow_neg_one]
      have hrad := intervalIntegral_inv_mul_log_rpow_le (σ := σ) hR₀ hree hR₀_le_2r
      dsimp only [ω, K₃] at *; rw [heq_int]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrad hC₀) (by positivity)) (by positivity)).trans_eq
        (by linear_combination 2 ^ ((N : ℝ) - γ) * ω * C₀ * hmul_bound))
    (((integral_Ioi_rpow_mul_log_rpow_le (σ := σ) hγN hree).1.const_mul C₀).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpt_far t ht).symm))
    (by
      have hrad := integral_Ioi_rpow_mul_log_rpow_le (σ := σ) hγN hree
      have heq_int : ∫ t in Set.Ioi (2 * ‖x‖),
          t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * (C₀ * t ^ (-(N : ℝ)) * Real.log t ^ σ)) =
          C₀ * ∫ t in Set.Ioi (2 * ‖x‖), t ^ (γ - (N : ℝ) - 1) * Real.log t ^ σ := by
        rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi hpt_far
      have hcase_le_B :
          (if σ ≤ 0 then ‖x‖ ^ (γ - (N : ℝ)) else ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ σ) ≤ B := by
        split_ifs; exacts [hrN_le_B, hrN_log_le_B]
      dsimp only [ω, K₄, c_far] at *; rw [heq_int]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrad.2 hC₀) (by positivity)) (by positivity)).trans ?_
      have hfac : 2 ^ ((N : ℝ) - γ) * (ω * (C₀ *
          (if σ ≤ 0 then 2 ^ (γ - (N : ℝ)) / ((N : ℝ) - γ) * ‖x‖ ^ (γ - (N : ℝ))
           else (∫ u in Set.Ioi 2, u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ) *
             ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ σ))) =
          2 ^ ((N : ℝ) - γ) * ω * C₀ *
            (if σ ≤ 0 then 2 ^ (γ - (N : ℝ)) / ((N : ℝ) - γ)
             else ∫ u in Set.Ioi 2, u ^ (γ - (N : ℝ) - 1) * (1 + Real.log u) ^ σ) *
            (if σ ≤ 0 then ‖x‖ ^ (γ - (N : ℝ))
             else ‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ σ) := by split_ifs <;> ring
      rw [hfac]; exact mul_le_mul_of_nonneg_left hcase_le_B (by positivity))

/-- `Filter.limsup` corollary of Lemma 5.3 (`[MVS-JDE, Lemma A.2]` in `arXiv:2106.03581v1`). -/
theorem limsup_rieszPotentialOfReal_log_scale_lt_top
    {N : ℕ} {γ σ : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ))
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_lim : Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        ENNReal.ofReal (v x * ‖x‖ ^ (N : ℝ) / Real.log ‖x‖ ^ σ))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤) :
    Filter.limsup
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        rieszPotentialOfReal N γ v x *
          ENNReal.ofReal (if σ < -1 then ‖x‖ ^ ((N : ℝ) - γ)
            else if σ = -1 then ‖x‖ ^ ((N : ℝ) - γ) / Real.log (Real.log ‖x‖)
            else ‖x‖ ^ ((N : ℝ) - γ) / Real.log ‖x‖ ^ (σ + 1)))
      (Bornology.cobounded (EuclideanSpace ℝ (Fin N))) < ⊤ := by
  obtain ⟨C₀, hC₀, R₀, hR₀, hv_bound⟩ := eventually_norm_ge_le_of_limsup_lt_top (Real.exp 1) hv_lim
  obtain ⟨_, hC, R₁, hR₁, hC_bound⟩ :=
    exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le (σ := σ) hγ₀ hγN hC₀ hR₀
      hv_loc hv_nn hv_bound
  refine limsup_rieszPotentialOfReal_mul_inv_scale_lt_top hC.le hC_bound
    (fun x hx ↦ by
      have hree : Real.exp (Real.exp 1) ≤ ‖x‖ := ((le_max_left _ _).trans hR₁).trans hx
      have hlogr_ge_e : Real.exp 1 ≤ Real.log ‖x‖ := by
        have h := Real.log_le_log (Real.exp_pos _) hree; rwa [Real.log_exp] at h
      have := (Real.exp_pos 1).trans_le hlogr_ge_e
      have := zero_lt_one.trans_le (one_le_log_of_exp_one_le hlogr_ge_e)
      split_ifs <;> positivity)
    (fun x hx ↦ by
      have hree : Real.exp (Real.exp 1) ≤ ‖x‖ := ((le_max_left _ _).trans hR₁).trans hx
      have hr_pos : 0 < ‖x‖ := by linarith [four_lt_exp_exp_one]
      have hlogr_ge_e : Real.exp 1 ≤ Real.log ‖x‖ := by
        have h := Real.log_le_log (Real.exp_pos _) hree; rwa [Real.log_exp] at h
      have hlogr_pos : 0 < Real.log ‖x‖ := (Real.exp_pos 1).trans_le hlogr_ge_e
      have hloglogr_pos : 0 < Real.log (Real.log ‖x‖) :=
        zero_lt_one.trans_le (one_le_log_of_exp_one_le hlogr_ge_e)
      split_ifs
      · exact rpow_sub_mul_rpow_sub_eq_one hr_pos
      · rw [mul_div_assoc', mul_comm (‖x‖ ^ (γ - (N : ℝ))) _, mul_assoc,
          rpow_sub_mul_rpow_sub_eq_one hr_pos, mul_one, div_self hloglogr_pos.ne']
      · rw [mul_div_assoc', mul_comm (‖x‖ ^ (γ - (N : ℝ))) _, mul_assoc,
          rpow_sub_mul_rpow_sub_eq_one hr_pos, mul_one,
          div_self (Real.rpow_pos_of_pos hlogr_pos _).ne'])

/-- Global `(1 + ‖x‖)` pointwise version of Lemma 5.3 for `σ > -1` (`[MVS-JDE, Lemma A.2]` in
`arXiv:2106.03581v1`). -/
theorem exists_rieszPotentialOfReal_le_one_add_norm_mul_log
    {N : ℕ} {γ σ C₀ : ℝ} (hγ₀ : 0 < γ) (hγN : γ < (N : ℝ)) (hσ : -1 < σ) (hC₀ : 0 ≤ C₀)
    {v : EuclideanSpace ℝ (Fin N) → ℝ}
    (hv_loc : LocallyIntegrable v volume) (hv_nn : 0 ≤ᵐ[volume] v)
    (hv_bound : ∀ x : EuclideanSpace ℝ (Fin N),
      v x ≤ C₀ * (1 + ‖x‖) ^ (-(N : ℝ)) * Real.log (Real.exp 1 + ‖x‖) ^ σ) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin N),
      rieszPotentialOfReal N γ v x ≤
        ENNReal.ofReal (C * (1 + ‖x‖) ^ (γ - (N : ℝ)) *
          Real.log (Real.exp 1 + ‖x‖) ^ (σ + 1)) := by
  let E := EuclideanSpace ℝ (Fin N); have hσ1_pos : 0 < σ + 1 := by linarith
  have hv_rpow : ∀ y : E, (3 : ℝ) ≤ ‖y‖ →
      v y ≤ C₀ * (2 : ℝ) ^ |σ| * ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ σ := fun y hy ↦ by
    have hrpow : (1 + ‖y‖) ^ (-(N : ℝ)) ≤ ‖y‖ ^ (-(N : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.mpr (Nat.cast_nonneg N))
    calc v y ≤ C₀ * (1 + ‖y‖) ^ (-(N : ℝ)) * Real.log (Real.exp 1 + ‖y‖) ^ σ := hv_bound y
      _ ≤ C₀ * ‖y‖ ^ (-(N : ℝ)) * ((2 : ℝ) ^ |σ| * Real.log ‖y‖ ^ σ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow hC₀) (log_exp_one_add_rpow_le hy)
            (Real.rpow_nonneg (Real.log_nonneg (by linarith [Real.exp_pos 1])) _) (by positivity)
      _ = C₀ * (2 : ℝ) ^ |σ| * ‖y‖ ^ (-(N : ℝ)) * Real.log ‖y‖ ^ σ := by ring
  obtain ⟨C₁, hC₁_pos, R₁, hR₁_ge, hC₁_bound⟩ :=
    exists_rieszPotentialOfReal_le_of_eventually_mul_rpow_div_log_le (σ := σ)
      (C₀ := C₀ * (2 : ℝ) ^ |σ|) hγ₀ hγN (by positivity) exp_one_le_four hv_loc hv_nn fun x hx ↦ by
        have hx_pos : 0 < ‖x‖ := by linarith
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) σ)]
        calc v x * ‖x‖ ^ (N : ℝ)
            ≤ (C₀ * (2 : ℝ) ^ |σ| * ‖x‖ ^ (-(N : ℝ)) * Real.log ‖x‖ ^ σ) * ‖x‖ ^ (N : ℝ) :=
              mul_le_mul_of_nonneg_right (hv_rpow x (by linarith)) (by positivity)
          _ = C₀ * (2 : ℝ) ^ |σ| * Real.log ‖x‖ ^ σ * (‖x‖ ^ (-(N : ℝ)) * ‖x‖ ^ (N : ℝ)) := by ring
          _ = C₀ * (2 : ℝ) ^ |σ| * Real.log ‖x‖ ^ σ := by
              rw [← Real.rpow_add hx_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  have hree_R₁ : Real.exp (Real.exp 1) ≤ R₁ := (le_max_left _ _).trans hR₁_ge
  have hR₁_ge4 : 4 ≤ R₁ := (le_max_right _ _).trans hR₁_ge
  set R₂ : ℝ := 2 * (R₁ + 1); have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  set M_ball : ℝ := C₀ * max 1 (Real.log (Real.exp 1 + R₂) ^ σ)
  have hM_ball_nn : 0 ≤ M_ball := by dsimp only [M_ball]; positivity
  let B : E → ℝ := fun x ↦ (1 + ‖x‖) ^ (γ - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖) ^ (σ + 1)
  obtain ⟨C, hC, hbound⟩ := rieszPotentialOfReal_le_global_of_far_and_radial_dom (v := v)
    (g := fun t : ℝ ↦ C₀ * (2 : ℝ) ^ |σ| * t ^ (-(N : ℝ)) * Real.log t ^ σ)
    (C₁ * 2 ^ ((N : ℝ) - γ)) hγ₀ hγN (by linarith) hM_ball_nn (by positivity)
    (Real.rpow_pos_of_pos (by linarith : 0 < 1 + R₁) _)
    (fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      have h1 : (1 + ‖y‖) ^ (-(N : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [norm_nonneg y]) (neg_nonpos.mpr (Nat.cast_nonneg N))
      have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) :=
        one_le_log_of_exp_one_le (by linarith [norm_nonneg y])
      have hlog_le : Real.log (Real.exp 1 + ‖y‖) ^ σ ≤ max 1 (Real.log (Real.exp 1 + R₂) ^ σ) := by
        rcases le_or_gt 0 σ with hσ0 | hσ0
        · exact (Real.rpow_le_rpow (by linarith) (Real.log_le_log
            (by linarith [Real.exp_pos 1, norm_nonneg y]) (by linarith)) hσ0).trans
            (le_max_right _ _)
        · exact (Real.rpow_le_one_of_one_le_of_nonpos hlog_ge1 hσ0.le).trans (le_max_left _ _)
      dsimp only [M_ball]
      exact (hv_bound y).trans ((mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₀) hlog_le
        (Real.rpow_nonneg (by linarith) _) (by positivity)).trans_eq (by ring)))
    (fun t ht ↦ by
      have ht_gt : R₂ < t := ht; have hlog_nn : 0 ≤ Real.log t := (Real.log_pos (by linarith)).le
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (hR₂_pos.trans ht).le _))
        (Real.rpow_nonneg hlog_nn _))
    (((integral_Ioi_rpow_mul_log_rpow_le (N := N) (γ := γ) (σ := σ) (r := R₁ + 1)
      hγN (by linarith)).1.const_mul (C₀ * (2 : ℝ) ^ |σ|)).congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht_pos : 0 < t := hR₂_pos.trans ht; dsimp only
        rw [show t ^ ((N : ℝ) - 1) *
              (t ^ (γ - (N : ℝ)) * (C₀ * (2 : ℝ) ^ |σ| * t ^ (-(N : ℝ)) * Real.log t ^ σ)) =
            (C₀ * (2 : ℝ) ^ |σ|) *
              ((t ^ ((N : ℝ) - 1) * (t ^ (γ - (N : ℝ)) * t ^ (-(N : ℝ)))) * Real.log t ^ σ) by ring,
          rpow_three_add_eq ht_pos]; congr 3; ring))
    (fun y hy ↦ hv_rpow y (by linarith)) B
    (fun x ↦ by
      have := one_le_log_of_exp_one_le
        (by linarith [norm_nonneg x] : Real.exp 1 ≤ Real.exp 1 + ‖x‖); positivity)
    (fun x hxR₁ ↦ by
      have hr4 : 4 ≤ ‖x‖ := hR₁_ge4.trans hxR₁
      have hpow_N : ‖x‖ ^ (γ - (N : ℝ)) ≤ 2 ^ ((N : ℝ) - γ) * (1 + ‖x‖) ^ (γ - (N : ℝ)) := by
        rw [show γ - (N : ℝ) = -((N : ℝ) - γ) by ring]
        exact rpow_le_two_mul_one_add_rpow (sub_pos.mpr hγN) (by linarith)
      have hlog_pow : Real.log ‖x‖ ^ (σ + 1) ≤ Real.log (Real.exp 1 + ‖x‖) ^ (σ + 1) :=
        Real.rpow_le_rpow (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1])) hσ1_pos.le
      have hfar := hC₁_bound x hxR₁
      rw [ite_of_false (not_lt.mpr hσ.le), ite_of_false hσ.ne'] at hfar
      refine hfar.trans (ENNReal.ofReal_le_ofReal ?_); dsimp only [B]
      calc C₁ * (‖x‖ ^ (γ - (N : ℝ)) * Real.log ‖x‖ ^ (σ + 1))
          ≤ C₁ * ((2 ^ ((N : ℝ) - γ) * (1 + ‖x‖) ^ (γ - (N : ℝ))) *
              Real.log (Real.exp 1 + ‖x‖) ^ (σ + 1)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hpow_N hlog_pow (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
                (mul_nonneg (by positivity) (Real.rpow_nonneg (one_add_norm_pos x).le _)))
              hC₁_pos.le
        _ = C₁ * 2 ^ ((N : ℝ) - γ) *
              ((1 + ‖x‖) ^ (γ - (N : ℝ)) * Real.log (Real.exp 1 + ‖x‖) ^ (σ + 1)) := by ring)
    (fun x hxR₁ ↦ by
      have hlog_ge1 := one_le_log_of_exp_one_le
        (by linarith [norm_nonneg x] : Real.exp 1 ≤ Real.exp 1 + ‖x‖)
      exact (Real.rpow_le_rpow_of_nonpos (one_add_norm_pos x) (by linarith)
        (sub_nonpos.mpr hγN.le)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog_ge1 hσ1_pos.le)))
  exact ⟨C, hC, fun x ↦ by have h := hbound x; dsimp only [B] at h; rwa [← mul_assoc] at h⟩

end LogarithmicDecay

end Papers.arxiv_2106_03581

end
