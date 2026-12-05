module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Z. Fino and Mohamed Ali Hamza,
   "Blow-up of solutions to semilinear wave equations with a time-dependent strong damping",
   arXiv:2111.01433 (v1), https://arxiv.org/abs/2111.01433. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01433.Defs
public import Papers.arxiv_2111_01433.WeakSolution
public import Papers.arxiv_2111_01433.LocalExistence

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Papers.arxiv_2111_01433.BlowUpEstimates
import Papers.arxiv_2111_01433.MildToWeak

/-!
# Finite-Time Blow-Up in the Generalized Kato Regime

Proof of finite-time blow-up for the strongly damped semilinear wave equation
`u_{tt} - Δu - (1 + t)^{-β} Δu_t = |u|^p` on `ℝⁿ` (`n ≥ 1`, `β ∈ ℝ`) in the generalized Kato
regime `IsBlowUpExponent n β p`:

* `not_isGlobalWeakSolution_of_isBlowUpExponent`: test-function nonexistence of global weak
  solutions whenever `(u₀, u₁) ∈ (L¹(ℝⁿ) ∩ H¹(ℝⁿ)) × (L¹(ℝⁿ) ∩ L²(ℝⁿ))` satisfies
  `∫_{ℝⁿ} u₁(x) dx > 0` and `IsBlowUpExponent n β p`, covering both subcritical and critical
  exponents for `β ≥ -1` (`d = 1`) and `β < -1` (`d = (1 - β) / 2`).
* `not_exists_globalMildSolution`: nonexistence of global mild solutions on `[0, ∞)` via the
  mild-to-weak equivalence.
* `blowUp_maximalMildSolution`: finite-time blow-up (`T_max < ∞`) and blow-up of the energy norm
  `‖u(t)‖_{H¹} + ‖u_t(t)‖_{L²} → ∞` as `t → T_max⁻`.

## Main declarations

* `Papers.arxiv_2111_01433.not_isGlobalWeakSolution_of_isBlowUpExponent`: nonexistence of global
  weak solutions in the generalized Kato regime (`arXiv:2111.01433v1`, Section 4).
* `Papers.arxiv_2111_01433.not_exists_globalMildSolution`: nonexistence of global mild
  solutions (`arXiv:2111.01433v1`, Theorem 1 `\label{Blow-up}`).
* `Papers.arxiv_2111_01433.blowUp_maximalMildSolution`: finite-time blow-up of the maximal mild
  solution (`arXiv:2111.01433v1`, Theorem 1 `\label{Blow-up}`).

## Source correspondence

* Theorem 1 (`\label{Blow-up}`) in Section 2 and its proof in Section 4 (`\label{bmain}`) of
  `arXiv:2111.01433v1`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Laplacian

namespace Papers.arxiv_2111_01433

/-! ### `ε`-Young a priori estimate and unified case reduction -/

private lemma young_a_priori_bound {n : ℕ} (hn : 1 ≤ n) {β p : ℝ} (hp : 1 < p)
    {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}
    (hu : IsGlobalWeakSolution n β p u₀ u₁ u)
    (hu₀_int : Integrable u₀ volume) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {T d : ℝ}, 1 < T →
      let ψ := blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (∫ x : Space n, u₁ x * spatialCutoff n T d x ^ cutoffSpatialExp p) ≤
        K * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
            (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) +
          T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  have hℓ2 : 2 ≤ ℓ := two_le_cutoffSpatialExp p
  have hη3 : 3 ≤ η := three_le_cutoffTemporalExp p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcp : 0 < conjExp p := conjExp_pos hp
  let cy : ℝ := (p / 8) ^ (-(conjExp p / p)) / conjExp p
  have hcy : 0 ≤ cy := by dsimp only [cy]; positivity
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_bound_deriv_cutoffProfile
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_bound_iteratedDeriv_two_cutoffProfile
  obtain ⟨Mg, hMg, hbdg⟩ := exists_bound_gradient_baseSpatialCutoff n
  obtain ⟨MΔ, hMΔ, hbdΔ⟩ := exists_bound_laplacian_baseSpatialCutoff n
  let C₁ : ℝ := (η : ℝ) * M₂ + (η : ℝ) * ((η : ℝ) - 1) * M₁ ^ 2
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  let C₃ : ℝ := (2 : ℝ) ^ |β| * ((η : ℝ) * M₁ * C₂)
  let C₄ : ℝ := |β| * C₂
  let Vn : ℝ := ballVolumeConst n
  let K : ℝ := max (max (cy * C₁ ^ conjExp p * Vn) (cy * C₂ ^ conjExp p * Vn))
    (max (max (cy * C₃ ^ conjExp p * Vn) (cy * C₄ ^ conjExp p * Vn)) C₂)
  have hη_ge : (3 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη3
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    have hη_sub : 0 ≤ (η : ℝ) * ((η : ℝ) - 1) := by nlinarith
    positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp only [C₂]
    have hℓ_sub : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
    positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  have hVn : 0 ≤ Vn := (ballVolumeConst_pos n).le
  have hK : 0 ≤ K := le_trans hC₂ (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨K, hK, fun {T d} hT ↦ ?_⟩
  dsimp only
  have hT0 : 0 < T := zero_lt_one.trans hT
  let ψ := blowUpTestFun n T d ℓ η
  have hψ_tf : IsWeakTestFun n T ψ := isWeakTestFun_blowUpTestFun hT0 d (by omega) hη3
  have hsol := hu T hT0
  have hweak := hsol.2.2.2.2.2 ψ hψ_tf
  dsimp only [ψ] at hweak
  simp only [blowUpTestFun_zero_left, weakTestDt_blowUpTestFun_zero hT0 d ℓ η, mul_zero,
    integral_zero, sub_zero] at hweak
  have hint_up :
      (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) =
        ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) := by
    rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
      ← integral_prod _ (hsol.integrable_rpow_mul_test hψ_tf), ← prodMeas_def]
  have hI1 :
      (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestDtt ψ t x) ≤
        (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (cy * C₁ ^ conjExp p * Vn) * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
    have hpt1 := weakTestDtt_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbd₁ hbd₂
    have hy1 := young_prod_bound hp (blowUpTestFun_nonneg n T d ℓ η)
      (hsol.integrable_u_mul_weakTestDtt hp hψ_tf).abs
      (hsol.integrable_rpow_mul_test hψ_tf)
      (integrable_compFun1_rpow hT0 hp hC₁) (compFun1_nonneg hT0 hC₁)
      (by
        filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
        rw [abs_mul]
        dsimp only [ψ, ℓ, η]
        refine (mul_le_mul_of_nonneg_left (hpt1 q.1 q.2 hq) (abs_nonneg (u q.1 q.2))).trans_eq ?_
        rw [compFun1_def]; dsimp only [C₁]; ring)
    rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
      ← integral_prod _ (hsol.integrable_u_mul_weakTestDtt hp hψ_tf), hint_up]
    calc
      ∫ q, u q.1 q.2 * weakTestDtt ψ q.1 q.2 ∂(prodMeas n T)
        ≤ ∫ q, |u q.1 q.2 * weakTestDtt ψ q.1 q.2| ∂(prodMeas n T) :=
          integral_mono (hsol.integrable_u_mul_weakTestDtt hp hψ_tf)
            (hsol.integrable_u_mul_weakTestDtt hp hψ_tf).abs (fun _ ↦ le_abs_self _)
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            cy * ∫ q, compFun1 n T d C₁ q ^ conjExp p ∂(prodMeas n T) := hy1
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            (cy * C₁ ^ conjExp p * Vn) * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
          refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
            (integral_compFun1_rpow_le hn hT0 hp hC₁) hcy).trans_eq ?_)
          ring
  have hI2 :
      -(∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestLap ψ t x) ≤
        (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (cy * C₂ ^ conjExp p * Vn) * T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) := by
    have hpt2 := weakTestLap_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
    have hy2 := young_prod_bound hp (blowUpTestFun_nonneg n T d ℓ η)
      (hsol.integrable_u_mul_weakTestLap hp hψ_tf).abs
      (hsol.integrable_rpow_mul_test hψ_tf)
      (integrable_compFun2_rpow hT0 hp hC₂) (compFun2_nonneg hT0 hC₂)
      (by
        filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
        rw [abs_mul]
        dsimp only [ψ, ℓ, η]
        refine (mul_le_mul_of_nonneg_left (hpt2 q.1 q.2 hq) (abs_nonneg (u q.1 q.2))).trans_eq ?_
        rw [compFun2_def]; dsimp only [C₂]; ring)
    rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
      ← integral_prod _ (hsol.integrable_u_mul_weakTestLap hp hψ_tf), hint_up]
    calc
      -(∫ q, u q.1 q.2 * weakTestLap ψ q.1 q.2 ∂(prodMeas n T))
        ≤ ∫ q, |u q.1 q.2 * weakTestLap ψ q.1 q.2| ∂(prodMeas n T) := by
          rw [← integral_neg]
          exact integral_mono (hsol.integrable_u_mul_weakTestLap hp hψ_tf).neg
            (hsol.integrable_u_mul_weakTestLap hp hψ_tf).abs (fun _ ↦ neg_le_abs _)
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            cy * ∫ q, compFun2 n T d C₂ q ^ conjExp p ∂(prodMeas n T) := hy2
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            (cy * C₂ ^ conjExp p * Vn) * T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) := by
          refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
            (integral_compFun2_rpow_le hn hT0 hp hC₂) hcy).trans_eq ?_)
          ring
  have hI3 :
      (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) ≤
        (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (cy * C₃ ^ conjExp p * Vn) *
            T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) := by
    have hpt3 :=
      damping_weakTestLapDt_blowUpTestFun_abs_le (n := n) (d := d) (β := β) hT hp hbd₁ hbdg hbdΔ
    have hy3 := young_prod_bound hp (blowUpTestFun_nonneg n T d ℓ η)
      (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf).abs
      (hsol.integrable_rpow_mul_test hψ_tf)
      (integrable_compFun3_rpow hT0 hp hC₃) (compFun3_nonneg hT0 hC₃)
      (by
        filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hq.1]) _)]
        dsimp only [ψ, ℓ, η]
        refine (mul_le_mul_of_nonneg_left (hpt3 q.1 q.2 hq) (abs_nonneg (u q.1 q.2))).trans_eq ?_
        rw [compFun3_def]; dsimp only [C₃, C₂]; ring)
    have hrew : (fun t : ℝ ↦ (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) =
        fun t : ℝ ↦ ∫ x : Space n, u t x * ((1 + t) ^ (-β) * weakTestLapDt ψ t x) := by
      ext t; rw [← integral_const_mul]; congr 1; ext x; ring
    rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc, hrew,
      ← integral_prod _ (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf), hint_up]
    calc
      ∫ q, u q.1 q.2 * ((1 + q.1) ^ (-β) * weakTestLapDt ψ q.1 q.2) ∂(prodMeas n T)
        ≤ ∫ q, |u q.1 q.2 * ((1 + q.1) ^ (-β) * weakTestLapDt ψ q.1 q.2)| ∂(prodMeas n T) :=
          integral_mono (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf)
            (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf).abs (fun _ ↦ le_abs_self _)
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            cy * ∫ q, compFun3 n T d β C₃ q ^ conjExp p ∂(prodMeas n T) := hy3
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            (cy * C₃ ^ conjExp p * Vn) *
              T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) := by
          refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
            (integral_compFun3_rpow_le hn hT0 hp hC₃) hcy).trans_eq ?_)
          ring
  have hI4 :
      -(∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x) ≤
        (1 / 8 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (cy * C₄ ^ conjExp p * Vn) * T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
            (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) := by
    have hpt2 := weakTestLap_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
    have hy4 := young_prod_bound hp (blowUpTestFun_nonneg n T d ℓ η)
      (hsol.integrable_damping_mul_weakTestLap hp hψ_tf).abs
      (hsol.integrable_rpow_mul_test hψ_tf)
      (integrable_compFun4_rpow hT0 hp hC₄) (compFun4_nonneg hT0 hC₄)
      (by
        filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
        have hq1_pos : 0 < 1 + q.1 := by linarith [hq.1]
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq1_pos.le _)]
        dsimp only [ψ, ℓ, η]
        calc
          |u q.1 q.2| * (|β| * (1 + q.1) ^ (-(β + 1)) *
              |weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p))
                q.1 q.2|)
            ≤ |u q.1 q.2| * (|β| * (1 + q.1) ^ (-(β + 1)) *
                (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) q ^ (1 / p) *
                  (C₂ * T ^ (-2 * d) * (Icc 0 T).indicator 1 q.1 *
                    (spatialAnnulus n T d).indicator 1 q.2))) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (hpt2 q.1 q.2 hq) (by positivity))
                (abs_nonneg (u q.1 q.2))
          _ = |u q.1 q.2| *
                blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) q ^ (1 / p) *
                compFun4 n T d β C₄ q := by
              rw [compFun4_def]; dsimp only [C₄]; ring)
    have hrew :
        (fun t : ℝ ↦ β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x) =
          fun t : ℝ ↦ ∫ x : Space n, u t x * (β * (1 + t) ^ (-(β + 1)) * weakTestLap ψ t x) := by
      ext t; rw [← integral_const_mul]; congr 1; ext x; ring
    rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc, hrew,
      ← integral_prod _ (hsol.integrable_damping_mul_weakTestLap hp hψ_tf), hint_up]
    calc
      -(∫ q, u q.1 q.2 * (β * (1 + q.1) ^ (-(β + 1)) * weakTestLap ψ q.1 q.2) ∂(prodMeas n T))
        ≤ ∫ q, |u q.1 q.2 * (β * (1 + q.1) ^ (-(β + 1)) * weakTestLap ψ q.1 q.2)|
            ∂(prodMeas n T) := by
          rw [← integral_neg]
          exact integral_mono (hsol.integrable_damping_mul_weakTestLap hp hψ_tf).neg
            (hsol.integrable_damping_mul_weakTestLap hp hψ_tf).abs (fun _ ↦ neg_le_abs _)
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            cy * ∫ q, compFun4 n T d β C₄ q ^ conjExp p ∂(prodMeas n T) := hy4
      _ ≤ (1 / 8 : ℝ) * ∫ q, |u q.1 q.2| ^ p * ψ q ∂(prodMeas n T) +
            (cy * C₄ ^ conjExp p * Vn) * T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
              (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) := by
          refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
            (integral_compFun4_rpow_le hn hT0 hp hC₄) hcy).trans_eq ?_)
          ring
  have hI5 :
      (∫ x : Space n, u₀ x * weakTestLap ψ 0 x) ≤
        C₂ * T ^ (-2 * d) * ∫ x : Space n, |u₀ x| := by
    have hpt0 := weakTestLap_blowUpTestFun_zero_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
    refine (integral_mono_ae (hsol.integrable_u0_mul_weakTestLap hψ_tf)
      (hu₀_int.abs.const_mul _) (Eventually.of_forall fun x ↦ ?_)).trans_eq
      (integral_const_mul _ _)
    calc
      u₀ x * weakTestLap ψ 0 x ≤ |u₀ x * weakTestLap ψ 0 x| := le_abs_self _
      _ = |u₀ x| * |weakTestLap ψ 0 x| := abs_mul _ _
      _ ≤ |u₀ x| * (C₂ * T ^ (-2 * d)) := mul_le_mul_of_nonneg_left (hpt0 x) (abs_nonneg _)
      _ = C₂ * T ^ (-2 * d) * |u₀ x| := by ring
  have hK1 : cy * C₁ ^ conjExp p * Vn ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK2 : cy * C₂ ^ conjExp p * Vn ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
  have hK3 : cy * C₃ ^ conjExp p * Vn ≤ K :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hK4 : cy * C₄ ^ conjExp p * Vn ≤ K :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hK5 : C₂ ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT1_nn : 0 ≤ T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := Real.rpow_nonneg hT0.le _
  have hT2_nn : 0 ≤ T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) := Real.rpow_nonneg hT0.le _
  have hT3_nn : 0 ≤ T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) :=
    Real.rpow_nonneg hT0.le _
  have hT4_nn : 0 ≤ T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
      (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) :=
    mul_nonneg (Real.rpow_nonneg hT0.le _)
      (intervalIntegral.integral_nonneg hT0.le fun t ht ↦ Real.rpow_nonneg (by linarith [ht.1]) _)
  have hT5_nn : 0 ≤ T ^ (-2 * d) * ∫ x : Space n, |u₀ x| :=
    mul_nonneg (Real.rpow_nonneg hT0.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hb1 := mul_le_mul_of_nonneg_right hK1 hT1_nn
  have hb2 := mul_le_mul_of_nonneg_right hK2 hT2_nn
  have hb3 := mul_le_mul_of_nonneg_right hK3 hT3_nn
  have hb4 := mul_le_mul_of_nonneg_right hK4 hT4_nn
  have hb5 := mul_le_mul_of_nonneg_right hK5 hT5_nn
  linarith [hweak, hI1, hI2, hI3, hI4, hI5]

private def blowUpScalingExp (β : ℝ) : ℝ := if -1 ≤ β then 1 else (1 - β) / 2

private lemma one_le_blowUpScalingExp (β : ℝ) : 1 ≤ blowUpScalingExp β := by
  dsimp only [blowUpScalingExp]
  split_ifs with hβ
  · exact le_rfl
  · linarith

private lemma blowUpScalingExp_pos (β : ℝ) : 0 < blowUpScalingExp β :=
  lt_of_lt_of_le zero_lt_one (one_le_blowUpScalingExp β)

private lemma blowUp_exponent_nonpos {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : IsBlowUpExponent n β p) :
    -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β ≤ 0 := by
  have hp1 : 1 < p := hp.one_lt
  have hpm1 : 0 < p - 1 := sub_pos.mpr hp1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hβ : -1 ≤ β
  · have hd : blowUpScalingExp β = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
    rw [hd, mul_one]
    by_cases hn2 : 2 ≤ n
    · have hle : p ≤ ((n : ℝ) + 1) / ((n : ℝ) - 1) := by
        have h2 := hp.2; simp only [hβ, ↓reduceIte] at h2; exact h2 hn2
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hnm1 : 0 < (n : ℝ) - 1 := by linarith
      rw [le_div_iff₀ hnm1] at hle
      have hmul : (-2 * conjExp p + 1 + (n : ℝ)) * (p - 1) =
          -2 * p + (1 + (n : ℝ)) * (p - 1) := by
        rw [conjExp_def]; field_simp; ring
      exact nonpos_of_mul_nonpos_left (hmul ▸ by nlinarith) hpm1
    · have hneq1 : n = 1 := by omega
      subst hneq1
      have hmul : (-2 * (p / (p - 1)) + 1 + ((1 : ℕ) : ℝ)) * (p - 1) = -2 := by
        push_cast; field_simp; ring
      have hle2 : (-2 * conjExp p + 1 + ((1 : ℕ) : ℝ)) * (p - 1) ≤ 0 := by
        change (-2 * (p / (p - 1)) + 1 + ((1 : ℕ) : ℝ)) * (p - 1) ≤ 0
        linarith
      exact nonpos_of_mul_nonpos_left hle2 hpm1
  · have hd : blowUpScalingExp β = (1 - β) / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
    have hβlt : β < -1 := lt_of_not_ge hβ
    obtain ⟨-, hle⟩ := (isBlowUpExponent_of_lt_neg_one_iff hn hβlt).mp hp
    have hden : 0 < (n : ℝ) * (1 - β) - 2 := by nlinarith
    rw [le_div_iff₀ hden] at hle
    rw [hd]
    have hmul : (-2 * conjExp p + 1 + (n : ℝ) * ((1 - β) / 2)) * (p - 1) =
        -2 * p + (1 + (n : ℝ) * ((1 - β) / 2)) * (p - 1) := by
      rw [conjExp_def]; field_simp; ring
    exact nonpos_of_mul_nonpos_left (hmul ▸ by nlinarith) hpm1

private lemma damping_integral_bound (n : ℕ) {β p : ℝ} (hp : 1 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {T : ℝ}, 1 < T →
      let d := blowUpScalingExp β
      T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) ≤
        D * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
  have hcp := conjExp_pos hp
  let d := blowUpScalingExp β
  by_cases hβ : -1 ≤ β
  · have hd_eq : d = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
    refine ⟨1, zero_le_one, fun {T} hT ↦ ?_⟩
    dsimp only
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hint_t : (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) ≤ T := by
      calc
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p))
          ≤ ∫ _ in (0 : ℝ)..T, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hT0.le
              (intervalIntegrable_one_add_rpow hT0 _) intervalIntegrable_const fun t ht ↦
              Real.rpow_le_one_of_one_le_of_nonpos (by linarith [ht.1]) (by nlinarith)
        _ = T := by simp
    calc
      T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p))
        ≤ T ^ (-2 * d * conjExp p + (n : ℝ) * d) * T :=
          mul_le_mul_of_nonneg_left hint_t (Real.rpow_nonneg hT0.le _)
      _ = 1 * (T ^ (-2 * d * conjExp p + (n : ℝ) * d) * T ^ (1 : ℝ)) := by
          rw [Real.rpow_one, one_mul]
      _ = 1 * T ^ (-2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β) := by
          rw [← Real.rpow_add hT0]
          change 1 * T ^ (-2 * d * conjExp p + (n : ℝ) * d + 1) =
            1 * T ^ (-2 * conjExp p + 1 + (n : ℝ) * d)
          rw [hd_eq]; ring_nf
  · have hd_eq : d = (1 - β) / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
    have hβlt : β < -1 := lt_of_not_ge hβ
    let γ : ℝ := -(β + 1) * conjExp p
    have hγ_pos : 0 < γ := by dsimp only [γ]; nlinarith
    let Cγ : ℝ := (2 : ℝ) ^ (γ + 1) / (γ + 1)
    refine ⟨Cγ, by dsimp only [Cγ]; positivity, fun {T} hT ↦ ?_⟩
    dsimp only
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hshift : (∫ t in (0 : ℝ)..T, (1 + t) ^ γ) = ∫ s in (1 : ℝ)..(T + 1), s ^ γ := by
      have hcomp := intervalIntegral.integral_comp_add_right (fun s : ℝ ↦ s ^ γ) (1 : ℝ)
        (a := 0) (b := T)
      simpa only [add_comm, zero_add] using hcomp
    have hint_t : (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) ≤ Cγ * T ^ (γ + 1) := by
      rw [show -(β + 1) * conjExp p = γ from rfl, hshift, integral_rpow (Or.inl (by linarith))]
      have hsub : ((T + 1) ^ (γ + 1) - (1 : ℝ) ^ (γ + 1)) / (γ + 1) ≤
          (T + 1) ^ (γ + 1) / (γ + 1) := by
        rw [Real.one_rpow]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
      have hT1_le : (T + 1) ^ (γ + 1) ≤ (2 * T) ^ (γ + 1) :=
        Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
      rw [Real.mul_rpow (by positivity) hT0.le] at hT1_le
      calc
        ((T + 1) ^ (γ + 1) - (1 : ℝ) ^ (γ + 1)) / (γ + 1)
          ≤ (T + 1) ^ (γ + 1) / (γ + 1) := hsub
        _ ≤ ((2 : ℝ) ^ (γ + 1) * T ^ (γ + 1)) / (γ + 1) :=
            div_le_div_of_nonneg_right hT1_le (by linarith)
        _ = Cγ * T ^ (γ + 1) := by dsimp only [Cγ]; ring
    have hexp : -2 * d * conjExp p + (n : ℝ) * d + (γ + 1) =
        -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β := by
      have : 2 * blowUpScalingExp β = 1 - β := by
        change 2 * d = 1 - β; rw [hd_eq]; ring
      dsimp only [γ, d]
      calc
        -2 * blowUpScalingExp β * conjExp p + (n : ℝ) * blowUpScalingExp β +
            (-(β + 1) * conjExp p + 1)
          = (-(2 * blowUpScalingExp β) - (β + 1)) * conjExp p + 1 +
              (n : ℝ) * blowUpScalingExp β := by ring
        _ = -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β := by rw [this]; ring
    calc
      T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p))
        ≤ T ^ (-2 * d * conjExp p + (n : ℝ) * d) * (Cγ * T ^ (γ + 1)) :=
          mul_le_mul_of_nonneg_left hint_t (Real.rpow_nonneg hT0.le _)
      _ = Cγ * (T ^ (-2 * d * conjExp p + (n : ℝ) * d) * T ^ (γ + 1)) := by ring
      _ = Cγ * T ^ (-2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β) := by
          rw [← Real.rpow_add hT0, hexp]

private lemma unified_young_bound {n : ℕ} (hn : 1 ≤ n) {β p : ℝ} (hp : 1 < p)
    {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}
    (hu : IsGlobalWeakSolution n β p u₀ u₁ u)
    (hu₀_int : Integrable u₀ volume) :
    ∃ K' : ℝ, 0 ≤ K' ∧ ∀ {T : ℝ}, 1 < T →
      let d := blowUpScalingExp β
      let ψ := blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x)) +
          (∫ x : Space n, u₁ x * spatialCutoff n T d x ^ cutoffSpatialExp p) ≤
        K' * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by
  obtain ⟨K, hK, hbound⟩ := young_a_priori_bound hn hp hu hu₀_int
  obtain ⟨D, hD, hD_bound⟩ := damping_integral_bound n (β := β) hp
  have hcp := conjExp_pos hp
  let d := blowUpScalingExp β
  have hd1 : 1 ≤ d := one_le_blowUpScalingExp β
  refine ⟨K * (3 + D), by positivity, fun {T} hT ↦ ?_⟩
  dsimp only
  have hT0 : 0 < T := zero_lt_one.trans hT
  have h1 : T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) ≤
      T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) :=
    Real.rpow_le_rpow_of_exponent_le hT.le (by nlinarith)
  have h2 : T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) ≤
      T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := by
    refine Real.rpow_le_rpow_of_exponent_le hT.le ?_
    by_cases hβ : -1 ≤ β
    · have hd_eq : d = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
      rw [hd_eq]; nlinarith
    · have hd_eq : d = (1 - β) / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
      have : 2 * d = 1 - β := by rw [hd_eq]; ring
      nlinarith
  have h3 := hD_bound hT
  dsimp only at h3
  have hT1_nn : 0 ≤ T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) := Real.rpow_nonneg hT0.le _
  have hT5_nn : 0 ≤ T ^ (-2 * d) * ∫ x : Space n, |u₀ x| :=
    mul_nonneg (Real.rpow_nonneg hT0.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hraw := hbound (d := d) hT
  dsimp only at hraw
  have hsum :
      T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
        T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) +
        T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) +
        T ^ (-2 * d * conjExp p + (n : ℝ) * d) *
          (∫ t in (0 : ℝ)..T, (1 + t) ^ (-(β + 1) * conjExp p)) +
        T ^ (-2 * d) * ∫ x : Space n, |u₀ x| ≤
      (3 + D) * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
        T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by
    nlinarith
  calc
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ∫ x : Space n,
        |u t x| ^ p * blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p) (t, x)) +
      (∫ x : Space n, u₁ x * spatialCutoff n T d x ^ cutoffSpatialExp p)
      ≤ K * _ := hraw
    _ ≤ K * ((3 + D) * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-2 * d) * ∫ x : Space n, |u₀ x|)) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = (K * (3 + D)) * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
          T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by ring

/-! ### Dominated convergence for the initial velocity integral -/

private lemma tendsto_spatialCutoff_pow_atTop {n : ℕ} {d : ℝ} (hd : 0 < d) (ℓ : ℕ) (x : Space n) :
    Tendsto (fun T : ℝ ↦ spatialCutoff n T d x ^ ℓ) atTop (𝓝 1) := by
  have hlim : Tendsto (fun T : ℝ ↦ T ^ d / 2) atTop atTop :=
    ((tendsto_rpow_atTop hd).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹))
  have hev : ∀ᶠ T : ℝ in atTop, spatialCutoff n T d x ^ ℓ = 1 := by
    filter_upwards [hlim.eventually_ge_atTop ‖x‖, eventually_gt_atTop (0 : ℝ)] with T hle hT0
    rw [spatialCutoff_eq_one_of_norm_le hT0 hle, one_pow]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

private lemma tendsto_integral_u1_mul_spatialCutoff {n : ℕ} {d : ℝ} (hd : 0 < d) (ℓ : ℕ)
    {u₁ : Space n → ℝ} (hu₁_int : Integrable u₁ volume) :
    Tendsto (fun T : ℝ ↦ ∫ x : Space n, u₁ x * spatialCutoff n T d x ^ ℓ) atTop
      (𝓝 (∫ x : Space n, u₁ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ |u₁ x|) ?_ ?_ hu₁_int.abs ?_
  · refine Eventually.of_forall fun T ↦ ?_
    exact (hu₁_int.aestronglyMeasurable.mul
      ((contDiff_spatialCutoff n T d).continuous.aestronglyMeasurable.pow ℓ))
  · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)]
    have hle : spatialCutoff n T d x ^ ℓ ≤ 1 :=
      pow_le_one₀ (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x)
    exact mul_le_of_le_one_right (abs_nonneg _) hle
  · refine Eventually.of_forall fun x ↦ ?_
    simpa only [mul_one] using (tendsto_spatialCutoff_pow_atTop hd ℓ x).const_mul (u₁ x)

/-! ### Subcritical and critical contradictions -/

private lemma not_isGlobalWeakSolution_of_exponent_lt_zero {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : 1 < p) {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}
    (hu : IsGlobalWeakSolution n β p u₀ u₁ u)
    (hu₀_int : Integrable u₀ volume)
    (hu₁_int : Integrable u₁ volume)
    (hu₁_pos : 0 < ∫ x : Space n, u₁ x)
    (he : -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β < 0) :
    False := by
  obtain ⟨K', hK', hyoung⟩ := unified_young_bound hn hp hu hu₀_int
  let d := blowUpScalingExp β
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  have hd0 : 0 < d := blowUpScalingExp_pos β
  have hle_atTop :
      ∀ᶠ T : ℝ in atTop,
        ∫ x : Space n, u₁ x * spatialCutoff n T d x ^ ℓ ≤
          K' * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
            T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    have hsol := hu T hT0
    have hψ_tf : IsWeakTestFun n T (blowUpTestFun n T d ℓ η) :=
      isWeakTestFun_blowUpTestFun hT0 d (by have := two_le_cutoffSpatialExp p; omega)
        (three_le_cutoffTemporalExp p)
    have hJ :
        0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : Space n,
          |u t x| ^ p * blowUpTestFun n T d ℓ η (t, x) := by
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_prod _ (hsol.integrable_rpow_mul_test hψ_tf)]
      exact integral_nonneg fun q ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (blowUpTestFun_nonneg n T d ℓ η q)
    have hb := hyoung hT
    dsimp only at hb
    linarith
  have hlim_rhs :
      Tendsto (fun T : ℝ ↦ K' * (T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) +
        T ^ (-2 * d) * ∫ x : Space n, |u₀ x|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ T ^ (-2 * conjExp p + 1 + (n : ℝ) * d)) atTop (𝓝 0) := by
      have : -2 * conjExp p + 1 + (n : ℝ) * d = -(-(-2 * conjExp p + 1 + (n : ℝ) * d)) := by ring
      rw [this]; exact tendsto_rpow_neg_atTop (by linarith)
    have h2 : Tendsto (fun T : ℝ ↦ T ^ (-2 * d)) atTop (𝓝 0) := by
      have : -2 * d = -(2 * d) := by ring
      rw [this]; exact tendsto_rpow_neg_atTop (by positivity)
    simpa only [add_zero, zero_mul, mul_zero] using
      (h1.add (h2.mul_const (∫ x : Space n, |u₀ x|))).const_mul K'
  have hlim_lhs := tendsto_integral_u1_mul_spatialCutoff hd0 ℓ hu₁_int
  exact absurd (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_atTop) (not_le_of_gt hu₁_pos)

private lemma integrable_global_rpow_of_exponent_eq_zero {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : 1 < p) {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}
    (hu : IsGlobalWeakSolution n β p u₀ u₁ u)
    (hu₀_int : Integrable u₀ volume)
    (hu₁_int : Integrable u₁ volume)
    (he : -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β = 0) :
    Integrable (fun q : ℝ × Space n ↦ |u q.1 q.2| ^ p) (globalProdMeas n) := by
  obtain ⟨K', hK', hyoung⟩ := unified_young_bound hn hp hu hu₀_int
  let d := blowUpScalingExp β
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  have hd0 : 0 < d := blowUpScalingExp_pos β
  let M : ℝ := 2 * (K' * (1 + ∫ x : Space n, |u₀ x|) + ∫ x : Space n, |u₁ x|)
  have hJ_unif : ∀ {T : ℝ}, 1 < T →
      (∫ t in (0 : ℝ)..T, ∫ x : Space n,
        |u t x| ^ p * blowUpTestFun n T d ℓ η (t, x)) ≤ M := by
    intro T hT
    have hb := hyoung hT
    dsimp only at hb
    have hexp0 : T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) = 1 := by
      dsimp only [d]; rw [he, Real.rpow_zero]
    have hTd_le : T ^ (-2 * d) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hT.le (by linarith)
    have hu0_nn : 0 ≤ ∫ x : Space n, |u₀ x| := integral_nonneg fun _ ↦ abs_nonneg _
    have hu1_nn : 0 ≤ ∫ x : Space n, |u₁ x| := integral_nonneg fun _ ↦ abs_nonneg _
    have hu1_prod_int : Integrable (fun x : Space n ↦ u₁ x * spatialCutoff n T d x ^ ℓ) volume :=
      hu₁_int.mul_bdd ((contDiff_spatialCutoff n T d).continuous.aestronglyMeasurable.pow ℓ)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)]
          exact pow_le_one₀ (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x))
    have hu1_abs :
        -(∫ x : Space n, u₁ x * spatialCutoff n T d x ^ ℓ) ≤ ∫ x : Space n, |u₁ x| := by
      rw [← integral_neg]
      refine integral_mono hu1_prod_int.neg hu₁_int.abs fun x ↦ ?_
      have hle : spatialCutoff n T d x ^ ℓ ≤ 1 :=
        pow_le_one₀ (spatialCutoff_nonneg n T d x) (spatialCutoff_le_one n T d x)
      calc
        -(u₁ x * spatialCutoff n T d x ^ ℓ) ≤ |u₁ x * spatialCutoff n T d x ^ ℓ| := neg_le_abs _
        _ = |u₁ x| * spatialCutoff n T d x ^ ℓ := by
            rw [abs_mul, abs_of_nonneg (pow_nonneg (spatialCutoff_nonneg n T d x) ℓ)]
        _ ≤ |u₁ x| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = |u₁ x| := mul_one _
    rw [hexp0] at hb
    have hT2 : K' * (T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) ≤ K' * (1 * ∫ x : Space n, |u₀ x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTd_le hu0_nn) hK'
    dsimp only [M, d, ℓ, η] at hb ⊢
    linarith
  let Tk : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hTk_gt : ∀ k : ℕ, 1 < Tk k := fun k ↦
    by dsimp only [Tk]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hTk_mono : Monotone Tk := fun i j hij ↦ by dsimp only [Tk]; gcongr
  let fk : ℕ → ℝ × Space n → ℝ := fun k q ↦
    (Ioo 0 (Tk k)).indicator (1 : ℝ → ℝ) q.1 * (|u q.1 q.2| ^ p * blowUpTestFun n (Tk k) d ℓ η q)
  have hfk_nonneg : ∀ k q, 0 ≤ fk k q := fun k q ↦
    mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) q.1)
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (blowUpTestFun_nonneg n (Tk k) d ℓ η q))
  have hfk_int : ∀ k, Integrable (fk k) (globalProdMeas n) := by
    intro k
    have hT0 : 0 < Tk k := zero_lt_one.trans (hTk_gt k)
    have hsol := hu (Tk k) hT0
    have hψ_tf : IsWeakTestFun n (Tk k) (blowUpTestFun n (Tk k) d ℓ η) :=
      isWeakTestFun_blowUpTestFun hT0 d (by have := two_le_cutoffSpatialExp p; omega)
        (three_le_cutoffTemporalExp p)
    have hint := hsol.integrable_rpow_mul_test hψ_tf
    have hrest : (globalProdMeas n).restrict (Ioo 0 (Tk k) ×ˢ univ) = prodMeas n (Tk k) := by
      rw [globalProdMeas_def, prodMeas_def, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self)]
    refine (integrableOn_iff_integrable_of_support_subset
      (s := Ioo 0 (Tk k) ×ˢ univ) (fun q hq ↦ ?_)).mp ?_
    · refine ⟨?_, mem_univ _⟩
      by_contra hnot
      exact hq (by simp only [fk, hnot, not_false_eq_true, indicator_of_notMem, zero_mul])
    · rw [IntegrableOn, hrest]
      refine hint.congr ?_
      filter_upwards [prodMeas_ae_fst_mem_Ioo n (Tk k)] with q hq1
      simp only [fk, hq1, indicator_of_mem, Pi.one_apply, one_mul]
  have hfk_mono : ∀ q : ℝ × Space n, Monotone (fun k ↦ fk k q) := by
    intro q i j hij
    dsimp only [fk]
    have hleT : Tk i ≤ Tk j := hTk_mono hij
    have hTi0 : 0 < Tk i := zero_lt_one.trans (hTk_gt i)
    have hTj0 : 0 < Tk j := zero_lt_one.trans (hTk_gt j)
    by_cases hq1 : q.1 ∈ Ioo 0 (Tk i)
    · have hq1' : q.1 ∈ Ioo 0 (Tk j) := ⟨hq1.1, hq1.2.trans_le hleT⟩
      rw [indicator_of_mem hq1, indicator_of_mem hq1', Pi.one_apply, one_mul, one_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (abs_nonneg _) p)
      rw [blowUpTestFun_def, blowUpTestFun_def]
      have hsp_le : spatialCutoff n (Tk i) d q.2 ≤ spatialCutoff n (Tk j) d q.2 := by
        rw [spatialCutoff_def, spatialCutoff_def, baseSpatialCutoff_def, baseSpatialCutoff_def]
        refine Real.smoothTransition.monotone ?_
        have h1 : (Tk j) ^ (-d) ≤ (Tk i) ^ (-d) :=
          Real.rpow_le_rpow_of_nonpos hTi0 hleT (by linarith)
        have h2 : (Tk j) ^ (-d) * ‖q.2‖ ≤ (Tk i) ^ (-d) * ‖q.2‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        have h3 : ‖(Tk j) ^ (-d) • q.2‖ ≤ ‖(Tk i) ^ (-d) • q.2‖ := by
          simpa only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hTi0.le _),
            Real.norm_of_nonneg (Real.rpow_nonneg hTj0.le _)] using h2
        have h4 : ‖(Tk j) ^ (-d) • q.2‖ ^ 2 ≤ ‖(Tk i) ^ (-d) • q.2‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h3 2
        linarith
      have htm_le : temporalCutoff (Tk i) q.1 ≤ temporalCutoff (Tk j) q.1 := by
        rw [temporalCutoff_def, temporalCutoff_def]
        refine antitoneOn_cutoffProfile ?_ ?_ ?_
        · exact mul_nonneg (inv_nonneg.mpr hTj0.le) hq1.1.le
        · exact mul_nonneg (inv_nonneg.mpr hTi0.le) hq1.1.le
        · exact mul_le_mul_of_nonneg_right (inv_anti₀ hTi0 hleT) hq1.1.le
      exact mul_le_mul
        (pow_le_pow_left₀ (spatialCutoff_nonneg _ _ _ _) hsp_le ℓ)
        (pow_le_pow_left₀ (temporalCutoff_nonneg _ _) htm_le η)
        (pow_nonneg (temporalCutoff_nonneg _ _) η)
        (pow_nonneg (spatialCutoff_nonneg _ _ _ _) ℓ)
    · simp only [indicator_of_notMem hq1, zero_mul]
      exact hfk_nonneg j q
  have hfk_tendsto : ∀ q : ℝ × Space n, q.1 ∈ Ioi (0 : ℝ) →
      Tendsto (fun k ↦ ENNReal.ofReal (fk k q)) atTop (𝓝 (ENNReal.ofReal (|u q.1 q.2| ^ p))) := by
    intro q hq1
    have hev : ∀ᶠ k : ℕ in atTop, fk k q = |u q.1 q.2| ^ p := by
      have hlim1 : Tendsto (fun k : ℕ ↦ Tk k / 2) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
          (by norm_num : (0 : ℝ) < 2⁻¹))
      have hlim2 : Tendsto (fun k : ℕ ↦ (Tk k) ^ d / 2) atTop atTop :=
        ((tendsto_rpow_atTop hd0).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atTop_mul_const
          (by norm_num : (0 : ℝ) < 2⁻¹)
      filter_upwards [hlim1.eventually_gt_atTop q.1, hlim2.eventually_ge_atTop ‖q.2‖] with k hk1 hk2
      have hTk0 : 0 < Tk k := zero_lt_one.trans (hTk_gt k)
      have hmem : q.1 ∈ Ioo 0 (Tk k) := ⟨hq1, by linarith⟩
      have htm1 : temporalCutoff (Tk k) q.1 = 1 :=
        temporalCutoff_eq_one_of_abs_le hTk0 (by rw [abs_of_pos hq1]; exact hk1.le)
      have hsp1 : spatialCutoff n (Tk k) d q.2 = 1 :=
        spatialCutoff_eq_one_of_norm_le hTk0 hk2
      simp [fk, hmem, blowUpTestFun_def, htm1, hsp1]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ congrArg ENNReal.ofReal h.symm)
  have hmeas_u : AEStronglyMeasurable (fun q : ℝ × Space n ↦ |u q.1 q.2| ^ p) (globalProdMeas n) :=
    by
    have hcov : (⋃ k : ℕ, Ioo 0 (Tk k) ×ˢ (univ : Set (Space n))) = Ioi 0 ×ˢ univ := by
      ext q
      simp only [mem_iUnion, mem_prod, mem_Ioo, mem_univ, and_true, mem_Ioi]
      refine ⟨fun ⟨k, hk1, _⟩ ↦ hk1, fun hq1 ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt q.1
      exact ⟨k, hq1, by dsimp only [Tk]; linarith⟩
    have hm : ∀ k : ℕ,
        AEStronglyMeasurable (fun q : ℝ × Space n ↦ |u q.1 q.2| ^ p)
          ((globalProdMeas n).restrict (Ioo 0 (Tk k) ×ˢ univ)) := by
      intro k
      have hT0 : 0 < Tk k := zero_lt_one.trans (hTk_gt k)
      have hrest :
          (globalProdMeas n).restrict (Ioo 0 (Tk k) ×ˢ univ) = prodMeas n (Tk k) := by
        rw [globalProdMeas_def, prodMeas_def, ← Measure.prod_restrict, Measure.restrict_univ,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self)]
      rw [hrest]
      exact ((hu (Tk k) hT0).2.2.2.1.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
    have h_union := aestronglyMeasurable_iUnion_iff.mpr hm
    rw [hcov, globalProdMeas_def, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.restrict_restrict measurableSet_Ioi, inter_self] at h_union
    exact h_union
  have hlint_le :
      ∫⁻ q, ENNReal.ofReal (|u q.1 q.2| ^ p) ∂(globalProdMeas n) ≤ ENNReal.ofReal M := by
    have hae_lim :
        ∀ᵐ q ∂(globalProdMeas n),
          Tendsto (fun k ↦ ENNReal.ofReal (fk k q)) atTop (𝓝 (ENNReal.ofReal (|u q.1 q.2| ^ p))) :=
            by
      filter_upwards [globalProdMeas_ae_fst_mem_Ioi n] with q hq1
      exact hfk_tendsto q hq1
    have hmon := lintegral_tendsto_of_tendsto_of_monotone
      (fun k ↦ (hfk_int k).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun q i j hij ↦ ENNReal.ofReal_le_ofReal (hfk_mono q hij))
      hae_lim
    refine le_of_tendsto hmon (Eventually.of_forall fun k ↦ ?_)
    have hT0 : 0 < Tk k := zero_lt_one.trans (hTk_gt k)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfk_int k)
      (Eventually.of_forall fun q ↦ hfk_nonneg k q)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq_int : ∫ q, fk k q ∂(globalProdMeas n) =
        ∫ t in (0 : ℝ)..(Tk k), ∫ x : Space n,
          |u t x| ^ p * blowUpTestFun n (Tk k) d ℓ η (t, x) := by
      have hsol := hu (Tk k) hT0
      have hψ_tf : IsWeakTestFun n (Tk k) (blowUpTestFun n (Tk k) d ℓ η) :=
        isWeakTestFun_blowUpTestFun hT0 d (by have := two_le_cutoffSpatialExp p; omega)
          (three_le_cutoffTemporalExp p)
      have hrest :
          (globalProdMeas n).restrict (Ioo 0 (Tk k) ×ˢ univ) = prodMeas n (Tk k) := by
        rw [globalProdMeas_def, prodMeas_def, ← Measure.prod_restrict, Measure.restrict_univ,
          Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self)]
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_prod _ (hsol.integrable_rpow_mul_test hψ_tf), ← prodMeas_def, ← hrest,
        ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
      refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      by_cases hq1 : q.1 ∈ Ioo 0 (Tk k)
      · have hq : q ∈ Ioo 0 (Tk k) ×ˢ (univ : Set (Space n)) := ⟨hq1, mem_univ _⟩
        simp only [fk, hq1, hq, indicator_of_mem, Pi.one_apply, one_mul]
      · have hq : q ∉ Ioo 0 (Tk k) ×ˢ (univ : Set (Space n)) := fun h ↦ hq1 h.1
        simp only [fk, hq1, hq, not_false_eq_true, indicator_of_notMem, zero_mul]
    rw [heq_int]
    exact hJ_unif (hTk_gt k)
  refine ⟨hmeas_u, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq :
      (fun q : ℝ × Space n ↦ (‖|u q.1 q.2| ^ p‖ₑ)) =
        fun q : ℝ × Space n ↦ ENNReal.ofReal (|u q.1 q.2| ^ p) := by
    ext q
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
  rw [hnorm_eq]
  exact hlint_le.trans_lt ENNReal.ofReal_lt_top

private lemma not_isGlobalWeakSolution_of_exponent_eq_zero {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : 1 < p) {u₀ u₁ : Space n → ℝ} {u : ℝ → Space n → ℝ}
    (hu : IsGlobalWeakSolution n β p u₀ u₁ u)
    (hu₀_int : Integrable u₀ volume)
    (hu₁_int : Integrable u₁ volume)
    (hu₁_pos : 0 < ∫ x : Space n, u₁ x)
    (he : -2 * conjExp p + 1 + (n : ℝ) * blowUpScalingExp β = 0) :
    False := by
  have hglob_int := integrable_global_rpow_of_exponent_eq_zero hn hp hu hu₀_int hu₁_int he
  obtain ⟨D, hD, hD_bound⟩ := damping_integral_bound n (β := β) hp
  let d := blowUpScalingExp β
  let ℓ := cutoffSpatialExp p
  let η := cutoffTemporalExp p
  have hd0 : 0 < d := blowUpScalingExp_pos β
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hcp : 0 < conjExp p := conjExp_pos hp
  obtain ⟨M₁, hM₁, hbd₁⟩ := exists_bound_deriv_cutoffProfile
  obtain ⟨M₂, hM₂, hbd₂⟩ := exists_bound_iteratedDeriv_two_cutoffProfile
  obtain ⟨Mg, hMg, hbdg⟩ := exists_bound_gradient_baseSpatialCutoff n
  obtain ⟨MΔ, hMΔ, hbdΔ⟩ := exists_bound_laplacian_baseSpatialCutoff n
  let C₁ : ℝ := (η : ℝ) * M₂ + (η : ℝ) * ((η : ℝ) - 1) * M₁ ^ 2
  let C₂ : ℝ := (ℓ : ℝ) * ((ℓ : ℝ) - 1) * Mg ^ 2 + (ℓ : ℝ) * MΔ
  let C₃ : ℝ := (2 : ℝ) ^ |β| * ((η : ℝ) * M₁ * C₂)
  let C₄ : ℝ := |β| * C₂
  let Vn : ℝ := ballVolumeConst n
  have hη_ge : (3 : ℝ) ≤ (η : ℝ) := by exact_mod_cast three_le_cutoffTemporalExp p
  have hℓ_ge : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast two_le_cutoffSpatialExp p
  have hC₁ : 0 ≤ C₁ := by
    dsimp only [C₁]
    have hη_sub : 0 ≤ (η : ℝ) * ((η : ℝ) - 1) := by nlinarith
    positivity
  have hC₂ : 0 ≤ C₂ := by
    dsimp only [C₂]
    have hℓ_sub : 0 ≤ (ℓ : ℝ) * ((ℓ : ℝ) - 1) := by nlinarith
    positivity
  have hC₃ : 0 ≤ C₃ := by dsimp only [C₃]; positivity
  have hC₄ : 0 ≤ C₄ := by dsimp only [C₄]; positivity
  have hVn : 0 ≤ Vn := (ballVolumeConst_pos n).le
  let KH : ℝ := max
    (max ((C₁ ^ conjExp p * Vn) ^ (1 / conjExp p) + (C₃ ^ conjExp p * Vn) ^ (1 / conjExp p))
      ((C₂ ^ conjExp p * Vn) ^ (1 / conjExp p) + (C₄ ^ conjExp p * Vn * D) ^ (1 / conjExp p)))
    C₂
  have hKH : 0 ≤ KH := le_trans hC₂ (le_max_right _ _)
  let tailTime : ℝ → ℝ := fun T ↦
    ∫ q, |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (1 : ℝ → ℝ) q.1 ∂(globalProdMeas n)
  let tailSpace : ℝ → ℝ := fun T ↦
    ∫ q, |u q.1 q.2| ^ p * {x : Space n | T ^ d / 2 ≤ ‖x‖}.indicator (1 : Space n → ℝ) q.2
      ∂(globalProdMeas n)
  have htailTime_lim : Tendsto tailTime atTop (𝓝 0) := by
    rw [← (integral_zero (ℝ × Space n) ℝ (μ := globalProdMeas n))]
    refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ |u q.1 q.2| ^ p) ?_ ?_
      hglob_int ?_
    · refine Eventually.of_forall fun T ↦ ?_
      exact hglob_int.aestronglyMeasurable.mul
        ((aemeasurable_const.indicator measurableSet_Ici).comp_fst.aestronglyMeasurable)
    · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun q ↦ ?_
      have hnn : 0 ≤ |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (1 : ℝ → ℝ) q.1 :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (indicator_nonneg (fun _ _ ↦
          zero_le_one) q.1)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) p)
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) q.1)
    · refine Eventually.of_forall fun q ↦ ?_
      have hev : ∀ᶠ T : ℝ in atTop,
          |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (1 : ℝ → ℝ) q.1 = 0 := by
        have hlim : Tendsto (fun T : ℝ ↦ T / 2) atTop atTop :=
          tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
        filter_upwards [hlim.eventually_gt_atTop q.1] with T hT
        simp [not_le_of_gt hT]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have htailSpace_lim : Tendsto tailSpace atTop (𝓝 0) := by
    rw [← (integral_zero (ℝ × Space n) ℝ (μ := globalProdMeas n))]
    refine tendsto_integral_filter_of_dominated_convergence (fun q ↦ |u q.1 q.2| ^ p) ?_ ?_
      hglob_int ?_
    · refine Eventually.of_forall fun T ↦ ?_
      exact hglob_int.aestronglyMeasurable.mul
        ((aemeasurable_const.indicator
          (measurableSet_Ici.preimage measurable_norm)).comp_snd.aestronglyMeasurable)
    · refine Eventually.of_forall fun T ↦ Eventually.of_forall fun q ↦ ?_
      have hnn : 0 ≤ |u q.1 q.2| ^ p *
          {x : Space n | T ^ d / 2 ≤ ‖x‖}.indicator (1 : Space n → ℝ) q.2 :=
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p) (indicator_nonneg (fun _ _ ↦
          zero_le_one) q.2)
      rw [Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) p)
        (indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ zero_le_one) q.2)
    · refine Eventually.of_forall fun q ↦ ?_
      have hev : ∀ᶠ T : ℝ in atTop,
          |u q.1 q.2| ^ p *
            {x : Space n | T ^ d / 2 ≤ ‖x‖}.indicator (1 : Space n → ℝ) q.2 = 0 := by
        have hlim : Tendsto (fun T : ℝ ↦ T ^ d / 2) atTop atTop :=
          (tendsto_rpow_atTop hd0).atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
        filter_upwards [hlim.eventually_gt_atTop ‖q.2‖] with T hT
        have hnot : q.2 ∉ {x : Space n | T ^ d / 2 ≤ ‖x‖} := by
          rw [mem_ofPred_eq]; exact not_le_of_gt hT
        simp [hnot]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hholder_atTop :
      ∀ᶠ T : ℝ in atTop,
        ∫ x : Space n, u₁ x * spatialCutoff n T d x ^ ℓ ≤
          KH * (tailTime T ^ (1 / p) + tailSpace T ^ (1 / p) +
            T ^ (-2 * d) * ∫ x : Space n, |u₀ x|) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    have hT0 : 0 < T := zero_lt_one.trans hT
    let ψ := blowUpTestFun n T d ℓ η
    have hψ_tf : IsWeakTestFun n T ψ :=
      isWeakTestFun_blowUpTestFun hT0 d (by have := two_le_cutoffSpatialExp p; omega)
        (three_le_cutoffTemporalExp p)
    have hsol := hu T hT0
    have hweak := hsol.2.2.2.2.2 ψ hψ_tf
    dsimp only [ψ] at hweak
    simp only [blowUpTestFun_zero_left, weakTestDt_blowUpTestFun_zero hT0 d ℓ η, mul_zero,
      integral_zero, sub_zero] at hweak
    have hint_up :
        0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : Space n, |u t x| ^ p * ψ (t, x) := by
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_prod _ (hsol.integrable_rpow_mul_test hψ_tf)]
      exact integral_nonneg fun q ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (blowUpTestFun_nonneg n T d ℓ η q)
    have hexp0 : T ^ (-2 * conjExp p + 1 + (n : ℝ) * d) = 1 := by
      dsimp only [d]; rw [he, Real.rpow_zero]
    have hexp2_le : T ^ (-2 * d * conjExp p + 1 + (n : ℝ) * d) ≤ 1 := by
      rw [← hexp0]
      refine Real.rpow_le_rpow_of_exponent_le hT.le ?_
      have := one_le_blowUpScalingExp β; dsimp only [d]; nlinarith
    have hexp3_le : T ^ (-(β + 1) * conjExp p - 2 * d * conjExp p + 1 + (n : ℝ) * d) ≤ 1 := by
      refine Real.rpow_le_one_of_one_le_of_nonpos hT.le ?_
      have he' : -2 * conjExp p + 1 + (n : ℝ) * d = 0 := he
      by_cases hβ : -1 ≤ β
      · have hd1 : d = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hβ h
        have h1 : -(β + 1) * conjExp p ≤ 0 := by nlinarith
        rw [hd1] at he' ⊢
        nlinarith
      · have hd2 : d = (1 - β) / 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hβ
        have h2d : 2 * d = 1 - β := by rw [hd2]; ring
        have h1 : -(β + 1) * conjExp p - 2 * d * conjExp p = -2 * conjExp p := by
          calc
            -(β + 1) * conjExp p - 2 * d * conjExp p
              = (-(β + 1) - 2 * d) * conjExp p := by ring
            _ = (-(β + 1) - (1 - β)) * conjExp p := by rw [h2d]
            _ = -2 * conjExp p := by ring
        linarith
    have hrest : (globalProdMeas n).restrict (Ioo 0 T ×ˢ univ) = prodMeas n T := by
      rw [globalProdMeas_def, prodMeas_def, ← Measure.prod_restrict, Measure.restrict_univ,
        Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr (Ioo_subset_Ioi_self)]
    have hfp_term :
        ∀ (S : Set (ℝ × Space n)) (q : ℝ × Space n),
          (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p =
            (|u q.1 q.2| ^ p * ψ q) * S.indicator (1 : ℝ × Space n → ℝ) q := by
      intro S q
      by_cases hq : q ∈ S
      · rw [indicator_of_mem hq, Pi.one_apply, mul_one, mul_one,
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (blowUpTestFun_nonneg n T d ℓ η q) _),
          ← Real.rpow_mul (blowUpTestFun_nonneg n T d ℓ η q), one_div_mul_cancel hp0.ne',
          Real.rpow_one]
      · simp [hq, Real.zero_rpow hp0.ne']
    have h_f_time_le :
        ∀ (S : Set (ℝ × Space n)), MeasurableSet S → (∀ q ∈ S, q.1 ∈ Ici (T / 2)) →
          (∫ q, (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p
            ∂(prodMeas n T)) ≤ tailTime T := by
      intro S hS hsub
      simp_rw [hfp_term]
      have hdom_g : Integrable
          (fun q ↦ |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1)
          (globalProdMeas n) :=
        hglob_int.mul_bdd (AEMeasurable.indicator (aemeasurable_const (b := (1 : ℝ)))
          measurableSet_Ici).comp_fst.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            by_cases hq : q.1 ∈ Ici (T / 2)
            · simp only [hq, indicator_of_mem, Real.norm_eq_abs, abs_one]
              exact le_rfl
            · simp only [hq, not_false_eq_true, indicator_of_notMem, Real.norm_eq_abs, abs_zero]
              exact zero_le_one)
      have hle1 :
          (∫ q, (|u q.1 q.2| ^ p * ψ q) * S.indicator (1 : ℝ × Space n → ℝ) q ∂(prodMeas n T)) ≤
            ∫ q, |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1
              ∂(prodMeas n T) := by
        refine integral_mono
          (((hsol.integrable_rpow_mul_test hψ_tf).indicator hS).congr
            (Eventually.of_forall fun q ↦ by by_cases hq : q ∈ S <;> simp [hq]))
          (hdom_g.mono_measure (Measure.prod_mono
            (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl)) fun q ↦ ?_
        by_cases hq : q ∈ S
        · rw [indicator_of_mem hq, indicator_of_mem (hsub q hq), Pi.one_apply, mul_one, mul_one]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) p)
            (blowUpTestFun_le_one n T d ℓ η q)
        · simp [hq, mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (indicator_nonneg (fun _ _ ↦ zero_le_one) q.1)]
      refine hle1.trans ?_
      dsimp only [tailTime]
      rw [← hrest]
      calc
        ∫ q in Ioo 0 T ×ˢ univ,
            |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1 ∂(globalProdMeas n)
          ≤ ∫ q in univ,
              |u q.1 q.2| ^ p * (Ici (T / 2)).indicator (fun _ : ℝ ↦ (1 : ℝ)) q.1
              ∂(globalProdMeas n) :=
            setIntegral_mono_set hdom_g.integrableOn
              (Eventually.of_forall fun q ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
                (indicator_nonneg (fun _ _ ↦ zero_le_one) q.1))
              (Eventually.of_forall fun _ _ ↦ mem_univ _)
        _ = ∫ q, |u q.1 q.2| ^ p * (Ici (T / 2)).indicator 1 q.1 ∂(globalProdMeas n) := by
            rw [setIntegral_univ]; rfl
    have h_f_space_le :
        ∀ (S : Set (ℝ × Space n)), MeasurableSet S → (∀ q ∈ S, T ^ d / 2 ≤ ‖q.2‖) →
          (∫ q, (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p
            ∂(prodMeas n T)) ≤ tailSpace T := by
      intro S hS hsub
      let A : Set (Space n) := {x : Space n | T ^ d / 2 ≤ ‖x‖}
      have hA : MeasurableSet A := measurableSet_Ici.preimage measurable_norm
      simp_rw [hfp_term]
      have hdom_g : Integrable
          (fun q ↦ |u q.1 q.2| ^ p * A.indicator (fun _ : Space n ↦ (1 : ℝ)) q.2)
          (globalProdMeas n) :=
        hglob_int.mul_bdd (AEMeasurable.indicator (aemeasurable_const (b := (1 : ℝ)))
          hA).comp_snd.aestronglyMeasurable
          (Eventually.of_forall fun q ↦ by
            by_cases hq : T ^ d / 2 ≤ ‖q.2‖
            · simp only [A, mem_ofPred_eq, hq, indicator_of_mem, Real.norm_eq_abs, abs_one]
              exact le_rfl
            · simp only [A, mem_ofPred_eq, hq, not_false_eq_true, indicator_of_notMem,
                Real.norm_eq_abs, abs_zero]
              exact zero_le_one)
      have hle1 :
          (∫ q, (|u q.1 q.2| ^ p * ψ q) * S.indicator (1 : ℝ × Space n → ℝ) q ∂(prodMeas n T)) ≤
            ∫ q, |u q.1 q.2| ^ p * A.indicator (fun _ : Space n ↦ (1 : ℝ)) q.2 ∂(prodMeas n T) := by
        refine integral_mono
          (((hsol.integrable_rpow_mul_test hψ_tf).indicator hS).congr
            (Eventually.of_forall fun q ↦ by by_cases hq : q ∈ S <;> simp [hq]))
          (hdom_g.mono_measure (Measure.prod_mono
            (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) le_rfl)) fun q ↦ ?_
        by_cases hq : q ∈ S
        · rw [indicator_of_mem hq, indicator_of_mem (hsub q hq), Pi.one_apply, mul_one, mul_one]
          exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg _) p)
            (blowUpTestFun_le_one n T d ℓ η q)
        · simp [hq, mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (indicator_nonneg (fun _ _ ↦ zero_le_one) q.2)]
      refine hle1.trans ?_
      dsimp only [tailSpace]
      rw [← hrest]
      calc
        ∫ q in Ioo 0 T ×ˢ univ,
            |u q.1 q.2| ^ p * A.indicator (fun _ : Space n ↦ (1 : ℝ)) q.2 ∂(globalProdMeas n)
          ≤ ∫ q in univ,
              |u q.1 q.2| ^ p * A.indicator (fun _ : Space n ↦ (1 : ℝ)) q.2 ∂(globalProdMeas n) :=
            setIntegral_mono_set hdom_g.integrableOn
              (Eventually.of_forall fun q ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
                (indicator_nonneg (fun _ _ ↦ zero_le_one) q.2))
              (Eventually.of_forall fun _ _ ↦ mem_univ _)
        _ = ∫ q, |u q.1 q.2| ^ p * {x : Space n | T ^ d / 2 ≤ ‖x‖}.indicator 1 q.2
              ∂(globalProdMeas n) := by
            rw [setIntegral_univ]; rfl
    have h_fp_int :
        ∀ (S : Set (ℝ × Space n)), MeasurableSet S →
          Integrable
            (fun q ↦ (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p)
            (prodMeas n T) := by
      intro S hS
      simp_rw [hfp_term]
      exact ((hsol.integrable_rpow_mul_test hψ_tf).indicator hS).congr
        (Eventually.of_forall fun q ↦ by by_cases hq : q ∈ S <;> simp [hq])
    have h_f_meas :
        ∀ (S : Set (ℝ × Space n)), MeasurableSet S →
          AEStronglyMeasurable
            (fun q ↦ |u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q)
            (prodMeas n T) := by
      intro S hS
      exact ((hsol.2.2.2.1.norm.aemeasurable.mul
        ((contDiff_blowUpTestFun n T d ℓ η).continuous.aemeasurable.pow_const (1 / p))).mul
        (AEMeasurable.indicator (aemeasurable_const (b := (1 : ℝ))) hS)).aestronglyMeasurable
    have h_holder_term :
        ∀ {S : Set (ℝ × Space n)} {f0 g : ℝ × Space n → ℝ} {Bg Bf : ℝ},
          MeasurableSet S → (∀ q, 0 ≤ g q) →
          AEStronglyMeasurable g (prodMeas n T) →
          Integrable (fun q ↦ g q ^ conjExp p) (prodMeas n T) →
          Integrable f0 (prodMeas n T) →
          (∀ᵐ q ∂(prodMeas n T),
            f0 q ≤ |u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q * g q) →
          (∫ q, (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p
            ∂(prodMeas n T)) ≤ Bf →
          (∫ q, g q ^ conjExp p ∂(prodMeas n T)) ≤ Bg →
          0 ≤ Bg →
          (∫ q, f0 q ∂(prodMeas n T)) ≤ Bg ^ (1 / conjExp p) * Bf ^ (1 / p) := by
      intro S f0 g Bg Bf hS hg0 hg_meas hgp_int hf0_int hpt hBf hBg hBg0
      have hhol := holder_prod_bound hp
        (fun q ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (blowUpTestFun_nonneg n T d ℓ η q) _))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) q))
        hg0 (h_f_meas S hS) hg_meas (h_fp_int S hS) hgp_int hf0_int hpt
      have hf_nn : 0 ≤ ∫ q,
          (|u q.1 q.2| * ψ q ^ (1 / p) * S.indicator (1 : ℝ × Space n → ℝ) q) ^ p
          ∂(prodMeas n T) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _)
          (Real.rpow_nonneg (blowUpTestFun_nonneg n T d ℓ η _) _))
          (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) p
      have hg_nn : 0 ≤ ∫ q, g q ^ conjExp p ∂(prodMeas n T) :=
        integral_nonneg fun q ↦ Real.rpow_nonneg (hg0 q) _
      calc
        ∫ q, f0 q ∂(prodMeas n T)
          ≤ _ := hhol
        _ ≤ Bf ^ (1 / p) * Bg ^ (1 / conjExp p) :=
            mul_le_mul (Real.rpow_le_rpow hf_nn hBf (by positivity))
              (Real.rpow_le_rpow hg_nn hBg (by positivity))
              (Real.rpow_nonneg hg_nn _) (Real.rpow_nonneg (hf_nn.trans hBf) _)
        _ = Bg ^ (1 / conjExp p) * Bf ^ (1 / p) := mul_comm _ _
    have hA_meas := measurableSet_spatialAnnulus n T d
    have hI1_h :
        (∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestDtt ψ t x) ≤
          (C₁ ^ conjExp p * Vn) ^ (1 / conjExp p) * tailTime T ^ (1 / p) := by
      let S₁ : Set (ℝ × Space n) := Icc (T / 2) T ×ˢ Metric.closedBall 0 (T ^ d)
      have hpt1 := weakTestDtt_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbd₁ hbd₂
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_prod _ (hsol.integrable_u_mul_weakTestDtt hp hψ_tf)]
      refine h_holder_term (measurableSet_Icc.prod measurableSet_closedBall)
        (compFun1_nonneg hT0 hC₁)
        ((((aemeasurable_const (b := C₁ * T ^ (-2 : ℝ))).mul
          (aemeasurable_const.indicator measurableSet_Icc)).comp_fst).mul
          ((aemeasurable_const (b := (1 : ℝ))).indicator
            measurableSet_closedBall).comp_snd).aestronglyMeasurable
        (integrable_compFun1_rpow hT0 hp hC₁) (hsol.integrable_u_mul_weakTestDtt hp hψ_tf)
        ?_ (h_f_time_le S₁ (measurableSet_Icc.prod measurableSet_closedBall) fun _ hq ↦ hq.1.1)
        ((integral_compFun1_rpow_le hn hT0 hp hC₁).trans_eq
          (by dsimp only [d, Vn]; rw [he, Real.rpow_zero, mul_one])) (by positivity)
      filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
      have h1 : u q.1 q.2 * weakTestDtt ψ q.1 q.2 ≤ |u q.1 q.2| * |weakTestDtt ψ q.1 q.2| := by
        rw [← abs_mul]; exact le_abs_self _
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpt1 q.1 q.2 hq) (abs_nonneg _))
      dsimp only [ψ, d, ℓ, η, C₁] at h2 ⊢
      by_cases hx1 : q.1 ∈ Icc (T / 2) T <;>
        by_cases hx2 : q.2 ∈ Metric.closedBall (0 : Space n) (T ^ blowUpScalingExp β) <;>
        simp [compFun1_def, hx1, hx2] at h2 ⊢ <;> linarith
    have hI2_h :
        -(∫ t in (0 : ℝ)..T, ∫ x : Space n, u t x * weakTestLap ψ t x) ≤
          (C₂ ^ conjExp p * Vn) ^ (1 / conjExp p) * tailSpace T ^ (1 / p) := by
      let S₂ : Set (ℝ × Space n) := Icc 0 T ×ˢ spatialAnnulus n T d
      have hpt2 := weakTestLap_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← integral_prod _ (hsol.integrable_u_mul_weakTestLap hp hψ_tf), ← integral_neg]
      refine h_holder_term (measurableSet_Icc.prod hA_meas)
        (compFun2_nonneg hT0 hC₂)
        ((((aemeasurable_const (b := C₂ * T ^ (-2 * d))).mul
          (aemeasurable_const.indicator measurableSet_Icc)).comp_fst).mul
          ((aemeasurable_const (b := (1 : ℝ))).indicator hA_meas).comp_snd).aestronglyMeasurable
        (integrable_compFun2_rpow hT0 hp hC₂) (hsol.integrable_u_mul_weakTestLap hp hψ_tf).neg
        ?_ (h_f_space_le S₂ (measurableSet_Icc.prod hA_meas) fun _ hq ↦ hq.2.1)
        ((integral_compFun2_rpow_le hn hT0 hp hC₂).trans
          (by
            dsimp only [Vn]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp2_le (by positivity)))
        (by positivity)
      filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
      have h1 : -(u q.1 q.2 * weakTestLap ψ q.1 q.2) ≤ |u q.1 q.2| * |weakTestLap ψ q.1 q.2| := by
        rw [← abs_mul]; exact neg_le_abs _
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpt2 q.1 q.2 hq) (abs_nonneg _))
      dsimp only [ψ, d, ℓ, η, C₂] at h2 ⊢
      have hx1 : q.1 ∈ Icc 0 T := Ioo_subset_Icc_self hq
      by_cases hx2 : q.2 ∈ spatialAnnulus n T (blowUpScalingExp β)
      · simpa only [compFun2_def, hx1, hx2, mem_prod, and_self, indicator_of_mem, Pi.one_apply,
          mul_one, mul_assoc] using h2
      · simpa only [compFun2_def, hx1, hx2, mem_prod, and_false, not_false_eq_true,
          indicator_of_notMem, mul_zero] using h2
    have hI3_h :
        (∫ t in (0 : ℝ)..T, (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) ≤
          (C₃ ^ conjExp p * Vn) ^ (1 / conjExp p) * tailTime T ^ (1 / p) := by
      let S₃ : Set (ℝ × Space n) := Icc (T / 2) T ×ˢ spatialAnnulus n T d
      have hpt3 := damping_weakTestLapDt_blowUpTestFun_abs_le (n := n) (d := d) (β := β)
        hT hp hbd₁ hbdg hbdΔ
      have hrew : (fun t : ℝ ↦ (1 + t) ^ (-β) * ∫ x : Space n, u t x * weakTestLapDt ψ t x) =
          fun t : ℝ ↦ ∫ x : Space n, u t x * ((1 + t) ^ (-β) * weakTestLapDt ψ t x) := by
        ext t; rw [← integral_const_mul]; congr 1; ext x; ring
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc, hrew,
        ← integral_prod _ (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf)]
      refine h_holder_term (measurableSet_Icc.prod hA_meas)
        (compFun3_nonneg hT0 hC₃)
        ((((aemeasurable_const (b := C₃ * T ^ (-β - 1 - 2 * d))).mul
          (aemeasurable_const.indicator measurableSet_Icc)).comp_fst).mul
          ((aemeasurable_const (b := (1 : ℝ))).indicator hA_meas).comp_snd).aestronglyMeasurable
        (integrable_compFun3_rpow hT0 hp hC₃) (hsol.integrable_damping_mul_weakTestLapDt hp hψ_tf)
        ?_ (h_f_time_le S₃ (measurableSet_Icc.prod hA_meas) fun _ hq ↦ hq.1.1)
        ((integral_compFun3_rpow_le hn hT0 hp hC₃).trans
          (by
            dsimp only [Vn]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp3_le (by positivity)))
        (by positivity)
      filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
      have h1 : u q.1 q.2 * ((1 + q.1) ^ (-β) * weakTestLapDt ψ q.1 q.2) ≤
          |u q.1 q.2| * ((1 + q.1) ^ (-β) * |weakTestLapDt ψ q.1 q.2|) := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hq.1]) _)]
      have h2 := h1.trans (mul_le_mul_of_nonneg_left (hpt3 q.1 q.2 hq) (abs_nonneg _))
      by_cases hx1 : q.1 ∈ Icc (T / 2) T <;>
        by_cases hx2 : q.2 ∈ spatialAnnulus n T d <;>
        simp [compFun3_def, hx1, hx2] at h2 ⊢ <;> linarith
    have hI4_h :
        -(∫ t in (0 : ℝ)..T, β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x) ≤
          (C₄ ^ conjExp p * Vn * D) ^ (1 / conjExp p) * tailSpace T ^ (1 / p) := by
      let S₄ : Set (ℝ × Space n) := Icc 0 T ×ˢ spatialAnnulus n T d
      have hpt2 := weakTestLap_blowUpTestFun_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
      have hg₄_meas : AEStronglyMeasurable (compFun4 n T d β C₄) (prodMeas n T) := by
        have ht_m : AEStronglyMeasurable
            (fun t : ℝ ↦ C₄ * T ^ (-2 * d) * (1 + t) ^ (-(β + 1)) * (Icc 0 T).indicator 1 t)
            (volume.restrict (Ioo 0 T)) :=
          (((integrable_one_add_rpow_Ioo (-(β + 1)) T).aestronglyMeasurable.const_mul
              (C₄ * T ^ (-2 * d))).indicator (s := Icc 0 T) measurableSet_Icc).congr
            (Eventually.of_forall fun t ↦ by dsimp only; by_cases ht : t ∈ Icc 0 T <;> simp [ht])
        exact ht_m.comp_fst.mul
          ((aemeasurable_const.indicator hA_meas).comp_snd.aestronglyMeasurable)
      have hrew :
          (fun t : ℝ ↦ β * (1 + t) ^ (-(β + 1)) * ∫ x : Space n, u t x * weakTestLap ψ t x) =
            fun t : ℝ ↦
              ∫ x : Space n, u t x * (β * (1 + t) ^ (-(β + 1)) * weakTestLap ψ t x) := by
        ext t; rw [← integral_const_mul]; congr 1; ext x; ring
      rw [intervalIntegral.integral_of_le hT0.le, ← restrict_Ioo_eq_restrict_Ioc, hrew,
        ← integral_prod _ (hsol.integrable_damping_mul_weakTestLap hp hψ_tf), ← integral_neg]
      refine h_holder_term (measurableSet_Icc.prod hA_meas)
        (compFun4_nonneg hT0 hC₄) hg₄_meas
        (integrable_compFun4_rpow hT0 hp hC₄)
        (hsol.integrable_damping_mul_weakTestLap hp hψ_tf).neg
        ?_ (h_f_space_le S₄ (measurableSet_Icc.prod hA_meas) fun _ hq ↦ hq.2.1)
        ?_ (by positivity)
      · filter_upwards [prodMeas_ae_fst_mem_Ioo n T] with q hq
        have hq1_pos : 0 < 1 + q.1 := by linarith [hq.1]
        have h1 : -(u q.1 q.2 * (β * (1 + q.1) ^ (-(β + 1)) * weakTestLap ψ q.1 q.2)) ≤
            |u q.1 q.2| * (|β| * (1 + q.1) ^ (-(β + 1)) * |weakTestLap ψ q.1 q.2|) := by
          refine (neg_le_abs _).trans ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hq1_pos.le _)]
        have h2 := h1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hpt2 q.1 q.2 hq) (by positivity)) (abs_nonneg _))
        by_cases hx1 : q.1 ∈ Icc 0 T <;>
          by_cases hx2 : q.2 ∈ spatialAnnulus n T d <;>
          simp [compFun4_def, hx1, hx2] at h2 ⊢ <;> linarith
      · have hD_t := hD_bound hT
        dsimp only [d] at hD_t
        rw [he, Real.rpow_zero, mul_one] at hD_t
        refine (integral_compFun4_rpow_le hn hT0 hp hC₄).trans ?_
        rw [mul_assoc (C₄ ^ conjExp p * Vn)]
        exact mul_le_mul_of_nonneg_left hD_t
          (mul_nonneg (Real.rpow_nonneg hC₄ (conjExp p)) hVn)
    have hI5_h :
        (∫ x : Space n, u₀ x * weakTestLap ψ 0 x) ≤
          C₂ * T ^ (-2 * d) * ∫ x : Space n, |u₀ x| := by
      have hpt0 := weakTestLap_blowUpTestFun_zero_abs_le (n := n) (d := d) hT hp hbdg hbdΔ
      refine (integral_mono_ae (hsol.integrable_u0_mul_weakTestLap hψ_tf)
        (hu₀_int.abs.const_mul _) (Eventually.of_forall fun x ↦ ?_)).trans_eq
        (integral_const_mul _ _)
      dsimp only [ψ, ℓ, η]
      calc
        u₀ x * weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) 0 x
          ≤ |u₀ x * weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p))
              0 x| := le_abs_self _
        _ = |u₀ x| *
              |weakTestLap (blowUpTestFun n T d (cutoffSpatialExp p) (cutoffTemporalExp p)) 0 x| :=
            abs_mul _ _
        _ ≤ |u₀ x| * (C₂ * T ^ (-2 * d)) := mul_le_mul_of_nonneg_left (hpt0 x) (abs_nonneg _)
        _ = C₂ * T ^ (-2 * d) * |u₀ x| := by ring
    have htt_nn : 0 ≤ tailTime T ^ (1 / p) := by
      dsimp only [tailTime]
      exact Real.rpow_nonneg
        (integral_nonneg fun q : ℝ × Space n ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) q.1)) _
    have hts_nn : 0 ≤ tailSpace T ^ (1 / p) := by
      dsimp only [tailSpace]
      exact Real.rpow_nonneg
        (integral_nonneg fun q : ℝ × Space n ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) q.2)) _
    have hu0_nn : 0 ≤ T ^ (-2 * d) * ∫ x : Space n, |u₀ x| :=
      mul_nonneg (Real.rpow_nonneg hT0.le _) (integral_nonneg fun _ ↦ abs_nonneg _)
    have hK_time :
        (C₁ ^ conjExp p * Vn) ^ (1 / conjExp p) + (C₃ ^ conjExp p * Vn) ^ (1 / conjExp p) ≤ KH :=
      le_trans (le_max_left _ _) (le_max_left _ _)
    have hK_space :
        (C₂ ^ conjExp p * Vn) ^ (1 / conjExp p) +
          (C₄ ^ conjExp p * Vn * D) ^ (1 / conjExp p) ≤ KH :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hK_u0 : C₂ ≤ KH := le_max_right _ C₂
    have hb_t := mul_le_mul_of_nonneg_right hK_time htt_nn
    have hb_s := mul_le_mul_of_nonneg_right hK_space hts_nn
    have hb_u := mul_le_mul_of_nonneg_right hK_u0 hu0_nn
    linarith [hweak, hint_up, hI1_h, hI2_h, hI3_h, hI4_h, hI5_h]
  have hlim_rhs :
      Tendsto (fun T : ℝ ↦ KH * (tailTime T ^ (1 / p) + tailSpace T ^ (1 / p) +
        T ^ (-2 * d) * ∫ x : Space n, |u₀ x|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ ↦ tailTime T ^ (1 / p)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (one_div_ne_zero hp0.ne')] using
        htailTime_lim.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))
    have h2 : Tendsto (fun T : ℝ ↦ tailSpace T ^ (1 / p)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (one_div_ne_zero hp0.ne')] using
        htailSpace_lim.rpow_const (Or.inr (by positivity : (0 : ℝ) ≤ 1 / p))
    have h3 : Tendsto (fun T : ℝ ↦ T ^ (-2 * d)) atTop (𝓝 0) := by
      have : -2 * d = -(2 * d) := by ring
      rw [this]; exact tendsto_rpow_neg_atTop (by positivity)
    simpa only [add_zero, zero_mul, mul_zero] using
      ((h1.add h2).add (h3.mul_const (∫ x : Space n, |u₀ x|))).const_mul KH
  have hlim_lhs := tendsto_integral_u1_mul_spatialCutoff hd0 ℓ hu₁_int
  exact absurd (le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hholder_atTop) (not_le_of_gt hu₁_pos)


/-! ### Main blow-up theorems -/

/-- Nonexistence of global weak solutions in the generalized Kato regime `IsBlowUpExponent n β p`
whenever `(u₀, u₁) ∈ (L¹(ℝⁿ) ∩ H¹(ℝⁿ)) × (L¹(ℝⁿ) ∩ L²(ℝⁿ))` satisfies `∫_{ℝⁿ} u₁(x) dx > 0`. -/
theorem not_isGlobalWeakSolution_of_isBlowUpExponent {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : IsBlowUpExponent n β p) (u₀ : H1Space n) (u₁ : L2Space n)
    (hu₀_int : Integrable (h1ValueL n u₀ : Space n → ℝ) volume)
    (hu₁_int : Integrable (u₁ : Space n → ℝ) volume)
    (hu₁_pos : 0 < ∫ x : Space n, (u₁ : Space n → ℝ) x) :
    ¬ ∃ u : ℝ → Space n → ℝ,
      IsGlobalWeakSolution n β p (h1ValueL n u₀ : Space n → ℝ) (u₁ : Space n → ℝ) u := by
  rintro ⟨u, hu⟩
  rcases lt_or_eq_of_le (blowUp_exponent_nonpos hn hp) with hlt | heq
  · exact not_isGlobalWeakSolution_of_exponent_lt_zero hn hp.one_lt hu hu₀_int hu₁_int hu₁_pos hlt
  · exact not_isGlobalWeakSolution_of_exponent_eq_zero hn hp.one_lt hu hu₀_int hu₁_int hu₁_pos heq

/-- Nonexistence of global mild solutions in the generalized Kato regime `IsBlowUpExponent n β p`
whenever `(u₀, u₁) ∈ (L¹(ℝⁿ) ∩ H¹(ℝⁿ)) × (L¹(ℝⁿ) ∩ L²(ℝⁿ))` satisfies `∫_{ℝⁿ} u₁(x) dx > 0`. -/
theorem not_exists_globalMildSolution {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : IsBlowUpExponent n β p) (u₀ : H1Space n) (u₁ : L2Space n)
    (hu₀_int : Integrable (h1ValueL n u₀ : Space n → ℝ) volume)
    (hu₁_int : Integrable (u₁ : Space n → ℝ) volume)
    (hu₁_pos : 0 < ∫ x : Space n, (u₁ : Space n → ℝ) x) :
    ¬ ∃ u : ℝ → H1Space n,
      IsGlobalMildSolution hn β (hp.isAdmissibleExponent hn) u₀ u₁ u := by
  rintro ⟨u, hu⟩
  obtain ⟨u_rep, -, -, -, hweak⟩ := hu.exists_isGlobalWeakSolution
  exact not_isGlobalWeakSolution_of_isBlowUpExponent hn hp u₀ u₁ hu₀_int hu₁_int hu₁_pos
    ⟨u_rep, hweak⟩

/-- Finite-time blow-up of mild solutions in the generalized Kato regime `IsBlowUpExponent n β p`:
1. No global mild solution exists on `[0, ∞)`;
2. The maximal lifespan `T_max` is strictly finite (`T_max < ⊤`);
3. `‖u(t)‖_{H¹} + ‖u_t(t)‖_{L²} → ∞` as `t → T_max⁻`. -/
theorem blowUp_maximalMildSolution {n : ℕ} (hn : 1 ≤ n) {β p : ℝ}
    (hp : IsBlowUpExponent n β p) (u₀ : H1Space n) (u₁ : L2Space n)
    (hu₀_int : Integrable (h1ValueL n u₀ : Space n → ℝ) volume)
    (hu₁_int : Integrable (u₁ : Space n → ℝ) volume)
    (hu₁_pos : 0 < ∫ x : Space n, (u₁ : Space n → ℝ) x) :
    (¬ ∃ u, IsGlobalMildSolution hn β (hp.isAdmissibleExponent hn) u₀ u₁ u) ∧
      maximalLifespan hn β (hp.isAdmissibleExponent hn) u₀ u₁ < ⊤ ∧
      Tendsto
        (fun t ↦ ‖maximalMildSolution hn β (hp.isAdmissibleExponent hn) u₀ u₁ t‖ +
          ‖derivWithin
            (fun τ ↦ h1ValueL n (maximalMildSolution hn β (hp.isAdmissibleExponent hn) u₀ u₁ τ))
            {τ : ℝ | 0 ≤ τ ∧
              ENNReal.ofReal τ < maximalLifespan hn β (hp.isAdmissibleExponent hn) u₀ u₁} t‖)
        (𝓝[<] (maximalLifespan hn β (hp.isAdmissibleExponent hn) u₀ u₁).toReal) atTop := by
  have hadm := hp.isAdmissibleExponent hn
  have hno_mild := not_exists_globalMildSolution hn hp u₀ u₁ hu₀_int hu₁_int hu₁_pos
  have hfin : maximalLifespan hn β hadm u₀ u₁ < ⊤ := by
    by_contra hnot
    have htop : maximalLifespan hn β hadm u₀ u₁ = ⊤ := top_le_iff.mp (not_lt.mp hnot)
    exact hno_mild ⟨maximalMildSolution hn β hadm u₀ u₁,
      isGlobalMildSolution_maximalMildSolution_of_eq_top hn β hadm u₀ u₁ htop⟩
  exact ⟨hno_mild, hfin, tendsto_norm_add_vel_maximalMildSolution hn β hadm u₀ u₁ hfin⟩

end Papers.arxiv_2111_01433
