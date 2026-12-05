module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05288.InterfaceVarianceBase
public import Papers.arxiv_2109_05288.InterfaceVarianceClassII

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Interface Flux Variance Scaling (Class IIIa/IIIc) and Main Entropy Production Theorem

Final scaling theorems (`eq:var_hyunif`, Eq. (17) at `main.tex:415`; `eq:main_res`, Eq. (18) at
`main.tex:433`; `supp.tex:1419-1423, 1464-1476`) for Cocconi, Salbreux, and Pruessner,
*"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* **Class IIIa (`0 < η < 1`)** & **Class IIIc (`1 < η < d`)**: `L ^ (2 - d - η) * Var(J; B_L)`
  converges to strictly positive, `β`-independent limits.
* **Cutoff `β` dependence (Eqs. (S77)–(S78), `supp.tex:1464-1476`)**: exact `β^η` dependence holds
  in Class I (`-1 < η < 0`), while all three Class III sub-regimes (`0 < η < 1`, `η = 1`,
  `1 < η < d`) have `β`-independent scaling prefactors.
* **Non-solenoidal white noise (`main.tex:418-425`)**: `Var ~ L ^ (d - 1)` area scaling for
  constant spectral density.
* **Main result (`eq:main_res`, Eq. (18), `main.tex:433-442`)**: 5-regime asymptotics and
  equilibrium-like (`-1 < η < 1`), critical (`η = 1`), and genuinely non-equilibrium (`1 < η < d`)
  trichotomy for `mesoEntropyPerStateAsymp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Metric Asymptotics
open scoped BigOperators Topology Pointwise

/-! ### 1. Class IIIa Scaling (`0 < η < 1`) -/

section ClassIIIaScaling

private lemma norm_unitVec_fin_eq_one {m : ℕ} (hm : 1 ≤ m) :
    ‖((EuclideanSpace.equiv (Fin m) ℝ).symm
      (fun i : Fin m ↦ if i = ⟨0, hm⟩ then (1 : ℝ) else 0))‖ = 1 := by
  let u : EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm (fun i : Fin m ↦ if i = ⟨0, hm⟩ then (1 : ℝ) else 0)
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin m, ‖u i‖ ^ 2 = 1 := by
      have hterm (i : Fin m) : ‖u i‖ ^ 2 = if i = ⟨0, hm⟩ then (1 : ℝ) else 0 := by
        dsimp only [u]
        split_ifs <;> simp [*]
      simp_rw [hterm]
      simp
    exact hsum
  nlinarith [norm_nonneg u]

/-- Global `L^1(ℝ^m)` integrability of `u ↦ ‖u‖ ^ (η - (m + 1)) * (1 - γ_m(1; u))` for
`1 ≤ m` and `0 < η < 1`. -/
theorem integrable_rpow_mul_one_sub_torquatoBallOverlap {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * (1 - torquatoBallOverlap m 1 u)) volume := by
  let c : ℝ := torquatoLinearCoeff m
  have hc : 0 ≤ c := by dsimp [c]; rw [torquatoLinearCoeff_def]; positivity
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * (1 - torquatoBallOverlap m 1 u)) volume :=
    ((measurable_norm.pow_const _).mul
      (continuous_const.sub (continuous_torquatoBallOverlap m 1)).measurable).aestronglyMeasurable
  refine integrable_of_norm_bounds hm (R := 2) (M₀ := c) (M₁ := 1) (q := (m : ℝ) - η)
    (p := (m : ℝ) + 1 - η) zero_lt_two hc zero_le_one (by linarith) (by linarith) hmeas
    (fun u hu _ ↦ ?_) (fun u hu ↦ ?_)
  · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hb := torquatoBallOverlap_one_sub_le hm one_pos u
    rw [div_one] at hb
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hupos.le _), abs_of_nonneg hb.1]
    calc ‖u‖ ^ (η - ((m : ℝ) + 1)) * (1 - torquatoBallOverlap m 1 u)
        ≤ ‖u‖ ^ (η - ((m : ℝ) + 1)) * (c * ‖u‖) :=
          mul_le_mul_of_nonneg_left hb.2 (Real.rpow_nonneg hupos.le _)
      _ = c * (‖u‖ ^ (η - ((m : ℝ) + 1)) * ‖u‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = c * ‖u‖ ^ (-((m : ℝ) - η)) := by
          rw [← Real.rpow_add hupos]; congr 2; ring
  · have hzero := torquatoBallOverlap_eq_zero_of_two_mul_le m (by linarith : 2 * (1 : ℝ) ≤ ‖u‖)
    rw [hzero, sub_zero, mul_one, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _), one_mul]
    exact le_of_eq (congrArg (‖u‖ ^ ·) (by ring))

/-- Strict positivity of `∫ u, ‖u‖ ^ (η - (m + 1)) * (1 - γ_m(1; u))` for `1 ≤ m`, `0 < η < 1`.
-/
theorem integral_rpow_mul_one_sub_torquatoBallOverlap_pos {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) :
    0 < ∫ u : EuclideanSpace ℝ (Fin m),
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * (1 - torquatoBallOverlap m 1 u) := by
  let E := EuclideanSpace ℝ (Fin m)
  let g : E → ℝ := fun u ↦ ‖u‖ ^ (η - ((m : ℝ) + 1)) * (1 - torquatoBallOverlap m 1 u)
  have hg_int := integrable_rpow_mul_one_sub_torquatoBallOverlap hm hη0 hη1
  have hg_nonneg : ∀ u : E, 0 ≤ g u := fun u ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _)
      (sub_nonneg.mpr (torquatoBallOverlap_le_one m 1 u))
  rw [← setIntegral_univ]
  change 0 < ∫ u in (univ : Set E), g u ∂volume
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int.integrableOn]
  let u₀ : E := (3 : ℝ) • (EuclideanSpace.equiv (Fin m) ℝ).symm
    (fun i : Fin m ↦ if i = ⟨0, hm⟩ then (1 : ℝ) else 0)
  have hu₀ : ‖u₀‖ = 3 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_unitVec_fin_eq_one hm, mul_one]
  have hsub : ball u₀ (1 / 2) ⊆ Function.support g ∩ univ := fun u hu ↦ ⟨by
    have htri : ‖u₀‖ - ‖u‖ ≤ ‖u₀ - u‖ := norm_sub_norm_le u₀ u
    have hdist : ‖u₀ - u‖ < 1 / 2 := by
      rw [← dist_eq_norm, dist_comm]; exact mem_ball.mp hu
    have hu2 : 2 < ‖u‖ := by linarith
    have hzero := torquatoBallOverlap_eq_zero_of_two_mul_le m (by linarith : 2 * (1 : ℝ) ≤ ‖u‖)
    change g u ≠ 0
    dsimp only [g]
    rw [hzero, sub_zero, mul_one]
    exact (Real.rpow_pos_of_pos (by linarith) _).ne', mem_univ u⟩
  exact lt_of_lt_of_le (measure_ball_pos volume u₀ (by norm_num)) (measure_mono hsub)

/-- **Class IIIa variance scaling (`0 < η < 1`, Eq. (17) at `main.tex:415`, `supp.tex:1420-1422`)**:
`L ^ (2 - d - η) * Var(J; B_L)` converges as `L → ∞` to a strictly positive, `β`-independent
limit. -/
theorem interfaceFluxVariance_classIIIa_tendsto (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη0 : 0 < η) (hη1 : η < 1) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        (-regularizedInterfaceCorrAsymptCoeff d lam V η) *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          ‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap (d - 1) 1 u))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hdR : (d : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let C : E → ℝ := regularizedInterfaceCorrIntegral lam V η β
  let A : ℝ := regularizedInterfaceCorrAsymptCoeff d lam V η
  let v₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have hC_cont : Continuous C :=
    continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ
  have hC_int : Integrable C volume :=
    regularizedInterfaceCorrIntegral_integrable d hd lam V η β (by linarith) hη1.le hβ
  have hC_zero : (∫ r : E, C r) = 0 := by
    rw [integral_regularizedInterfaceCorrIntegral_eq d hd lam V η β (by linarith) hη1.le hβ]
    simp [hη1.ne]
  have heq : (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) * interfaceFluxVariance C (ball 0 L)) =ᶠ[atTop]
      fun L : ℝ ↦ v₁ * (- ∫ u : E,
        (L ^ ((d : ℝ) - η) * C (L • u)) * (1 - torquatoBallOverlap m 1 u)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    have hvar := (interfaceFluxVariance_eq_mul_torquatoBallOverlap hm hL
      (integrableOn_regularizedInterfaceCorrIntegral_ball d hd lam V η β (2 * L) hηd hβ)).1
    have hsub_int : Integrable (fun r : E ↦ C r * (1 - torquatoBallOverlap m L r)) volume := by
      refine hC_int.norm.mono' (hC_cont.mul (continuous_const.sub
        (continuous_torquatoBallOverlap m L))).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
      have hb := torquatoBallOverlap_one_sub_le hm hL r
      have hb1 : 1 - torquatoBallOverlap m L r ≤ 1 := by linarith [torquatoBallOverlap_nonneg m L r]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hb1
    have hsplit : (∫ r : E, C r * torquatoBallOverlap m L r) =
        - ∫ r : E, C r * (1 - torquatoBallOverlap m L r) := by
      rw [show (fun r : E ↦ C r * torquatoBallOverlap m L r) =
          fun r ↦ C r - C r * (1 - torquatoBallOverlap m L r) from funext fun r ↦ by ring,
        integral_sub hC_int hsub_int, hC_zero, zero_sub]
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun r : E ↦ C r * (1 - torquatoBallOverlap m L r)) L (hR := hL.le)
    rw [show Module.finrank ℝ E = m by simp [E, m], smul_eq_mul] at hcomp
    have hchange : (∫ r : E, C r * (1 - torquatoBallOverlap m L r)) =
        L ^ m * ∫ u : E, C (L • u) * (1 - torquatoBallOverlap m 1 u) := by
      have hsc : (fun u : E ↦ C (L • u) * (1 - torquatoBallOverlap m L (L • u))) =
          fun u ↦ C (L • u) * (1 - torquatoBallOverlap m 1 u) :=
        funext fun u ↦ by rw [torquatoBallOverlap_scale m hL u]
      rw [← hsc, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hL.ne'), one_mul]
    have hpow : L ^ (2 - (d : ℝ) - η) * (L ^ m * L ^ m) = L ^ ((d : ℝ) - η) := by
      rw [← Real.rpow_natCast L m, ← Real.rpow_add hL, ← Real.rpow_add hL, hdR]
      congr 1; ring
    rw [hvar, volume_ball_fin_eq m hm hL.le, hsplit, hchange]
    calc L ^ (2 - (d : ℝ) - η) * (L ^ m * v₁ *
            -(L ^ m * ∫ u : E, C (L • u) * (1 - torquatoBallOverlap m 1 u)))
        = v₁ * -((L ^ (2 - (d : ℝ) - η) * (L ^ m * L ^ m)) *
            ∫ u : E, C (L • u) * (1 - torquatoBallOverlap m 1 u)) := by ring
      _ = v₁ * (- ∫ u : E, (L ^ ((d : ℝ) - η) * C (L • u)) *
            (1 - torquatoBallOverlap m 1 u)) := by
          rw [hpow, ← integral_const_mul]
          congr 2
          refine integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  obtain ⟨M₁, hM₁, hB₁⟩ := (regularizedInterfaceCorrExact_bounds d hd lam V η β hηd hβ).2
  have hdom_int : Integrable (fun u : E ↦ M₁ * (‖u‖ ^ (η - (d : ℝ)) *
      (1 - torquatoBallOverlap m 1 u))) volume := by
    have hbase := integrable_rpow_mul_one_sub_torquatoBallOverlap hm hη0 hη1
    rw [← hdR] at hbase
    exact hbase.const_mul M₁
  have hae_ne : ∀ᵐ u ∂(volume : Measure E), u ≠ 0 := by
    rw [ae_iff]; simp
  have hdct : Tendsto (fun L : ℝ ↦ ∫ u : E,
        (L ^ ((d : ℝ) - η) * C (L • u)) * (1 - torquatoBallOverlap m 1 u))
      atTop (𝓝 (∫ u : E, (A * ‖u‖ ^ (η - (d : ℝ))) * (1 - torquatoBallOverlap m 1 u))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : E ↦ M₁ * (‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap m 1 u)))
      (Eventually.of_forall fun L ↦ Continuous.aestronglyMeasurable
        ((continuous_const.mul (hC_cont.comp (continuous_const_smul L))).mul
          (continuous_const.sub (continuous_torquatoBallOverlap m 1))))
      ?_ hdom_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
      refine ae_of_all _ fun u ↦ ?_
      have h10 : 0 ≤ 1 - torquatoBallOverlap m 1 u :=
        sub_nonneg.mpr (torquatoBallOverlap_le_one m 1 u)
      by_cases hu : u = 0
      · subst hu; simp [torquatoBallOverlap_zero hm one_pos]
      · have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hLu : 0 < L * ‖u‖ := mul_pos hL hupos
        have hC_bd : |C (L • u)| ≤ M₁ * (L * ‖u‖) ^ (η - (d : ℝ)) := by
          dsimp only [C]
          rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ,
            norm_smul, Real.norm_of_nonneg hL.le]
          exact hB₁ (L * ‖u‖) hLu
        have hpow : L ^ ((d : ℝ) - η) * (L * ‖u‖) ^ (η - (d : ℝ)) = ‖u‖ ^ (η - (d : ℝ)) := by
          rw [Real.mul_rpow hL.le hupos.le, ← mul_assoc, ← Real.rpow_add hL,
            show (d : ℝ) - η + (η - (d : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _),
          abs_of_nonneg h10]
        calc L ^ ((d : ℝ) - η) * |C (L • u)| * (1 - torquatoBallOverlap m 1 u)
            ≤ L ^ ((d : ℝ) - η) * (M₁ * (L * ‖u‖) ^ (η - (d : ℝ))) *
                (1 - torquatoBallOverlap m 1 u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_bd
                (Real.rpow_nonneg hL.le _)) h10
          _ = M₁ * (‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap m 1 u)) := by
              rw [show L ^ ((d : ℝ) - η) * (M₁ * (L * ‖u‖) ^ (η - (d : ℝ))) =
                M₁ * (L ^ ((d : ℝ) - η) * (L * ‖u‖) ^ (η - (d : ℝ))) by ring, hpow]; ring
    · refine hae_ne.mono fun u hu ↦ ?_
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hL_tend : Tendsto (fun L : ℝ ↦ L * ‖u‖) atTop atTop :=
        tendsto_id.atTop_mul_const hupos
      have hex_lim := (regularizedInterfaceCorrExact_tendsto_mul_rpow d hd lam V η β hηd hβ).comp
        hL_tend
      have hpt : Tendsto (fun L : ℝ ↦ L ^ ((d : ℝ) - η) * C (L • u)) atTop
          (𝓝 (A * ‖u‖ ^ (η - (d : ℝ)))) := by
        have hconst : Tendsto (fun L : ℝ ↦ ‖u‖ ^ (η - (d : ℝ)) * ((L * ‖u‖) ^ ((d : ℝ) - η) *
            regularizedInterfaceCorrExact d lam V η β (L * ‖u‖))) atTop
            (𝓝 (‖u‖ ^ (η - (d : ℝ)) * A)) :=
          tendsto_const_nhds.mul hex_lim
        rw [mul_comm (‖u‖ ^ (η - (d : ℝ))) A] at hconst
        refine hconst.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
        have hpow : ‖u‖ ^ (η - (d : ℝ)) * (L * ‖u‖) ^ ((d : ℝ) - η) = L ^ ((d : ℝ) - η) := by
          rw [Real.mul_rpow hL.le hupos.le, mul_left_comm, ← Real.rpow_add hupos,
            show η - (d : ℝ) + ((d : ℝ) - η) = 0 by ring, Real.rpow_zero, mul_one]
        dsimp only [C]
        rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ,
          norm_smul, Real.norm_of_nonneg hL.le, ← mul_assoc, hpow]
      exact hpt.mul_const _
  have hlim_eq : -(∫ u : E, (A * ‖u‖ ^ (η - (d : ℝ))) * (1 - torquatoBallOverlap m 1 u)) =
      (-A) * ∫ u : E, ‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap m 1 u) := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, ← neg_mul]
  have htarget := (hdct.neg.const_mul v₁).congr' heq.symm
  rw [hlim_eq, ← mul_assoc] at htarget
  dsimp only [v₁, A, m, C] at htarget
  exact htarget

/-- Strict positivity of the Class IIIa (`0 < η < 1`) variance scaling limit for `lam > 0`,
`V ≠ 0`. -/
theorem interfaceFluxVariance_classIIIa_limit_pos (d : ℕ) (hd : 2 ≤ d) {lam V η : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη0 : 0 < η) (hη1 : η < 1) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      (-regularizedInterfaceCorrAsymptCoeff d lam V η) *
      ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap (d - 1) 1 u) := by
  have hm : 1 ≤ d - 1 := by omega
  have hdR : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hv₁ := unitBallVolume_pos (d - 1) hm
  have hA := regularizedInterfaceCorrAsymptCoeff_neg hd hlam hV (by linarith) hη1
  have hApos : 0 < -regularizedInterfaceCorrAsymptCoeff d lam V η := neg_pos.mpr hA
  have hIpos := integral_rpow_mul_one_sub_torquatoBallOverlap_pos hm hη0 hη1
  rw [← hdR] at hIpos
  positivity

end ClassIIIaScaling

/-! ### 2. Class IIIc Scaling (`1 < η < d`) -/

section ClassIIIcScaling

/-- Global `L^1(ℝ^m)` integrability of `u ↦ ‖u‖ ^ (η - (m + 1)) * γ_m(1; u)` for `1 ≤ m` and
`1 < η < m + 1`. -/
theorem integrable_rpow_mul_torquatoBallOverlap {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη1 : 1 < η) (_hηd : η < (m : ℝ) + 1) :
    Integrable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * torquatoBallOverlap m 1 u) volume := by
  have hmeas : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin m) ↦
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * torquatoBallOverlap m 1 u) volume :=
    ((measurable_norm.pow_const _).mul
      (continuous_torquatoBallOverlap m 1).measurable).aestronglyMeasurable
  refine integrable_of_norm_bounds hm (R := 2) (M₀ := 1) (M₁ := 0) (q := (m : ℝ) + 1 - η)
    (p := (m : ℝ) + 1) zero_lt_two zero_le_one le_rfl (by linarith) (by linarith) hmeas
    (fun u _ _ ↦ ?_) (fun u hu ↦ ?_)
  · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
      abs_of_nonneg (torquatoBallOverlap_nonneg m 1 u), one_mul]
    calc ‖u‖ ^ (η - ((m : ℝ) + 1)) * torquatoBallOverlap m 1 u
        ≤ ‖u‖ ^ (η - ((m : ℝ) + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (torquatoBallOverlap_le_one m 1 u)
            (Real.rpow_nonneg (norm_nonneg u) _)
      _ = ‖u‖ ^ (-((m : ℝ) + 1 - η)) := by rw [mul_one]; exact congrArg (‖u‖ ^ ·) (by ring)
  · have hzero := torquatoBallOverlap_eq_zero_of_two_mul_le m (by linarith : 2 * (1 : ℝ) ≤ ‖u‖)
    simp [hzero]

/-- Strict positivity of `∫ u, ‖u‖ ^ (η - (m + 1)) * γ_m(1; u)` for `1 ≤ m` and `1 < η < m + 1`.
-/
theorem integral_rpow_mul_torquatoBallOverlap_pos {m : ℕ} (hm : 1 ≤ m) {η : ℝ}
    (hη1 : 1 < η) (hηd : η < (m : ℝ) + 1) :
    0 < ∫ u : EuclideanSpace ℝ (Fin m),
      ‖u‖ ^ (η - ((m : ℝ) + 1)) * torquatoBallOverlap m 1 u := by
  let E := EuclideanSpace ℝ (Fin m)
  let g : E → ℝ := fun u ↦ ‖u‖ ^ (η - ((m : ℝ) + 1)) * torquatoBallOverlap m 1 u
  have hg_int := integrable_rpow_mul_torquatoBallOverlap hm hη1 hηd
  have hg_nonneg : ∀ u : E, 0 ≤ g u := fun u ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg u) _) (torquatoBallOverlap_nonneg m 1 u)
  rw [← setIntegral_univ]
  change 0 < ∫ u in (univ : Set E), g u ∂volume
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hg_nonneg) hg_int.integrableOn]
  let u₀ : E := (EuclideanSpace.equiv (Fin m) ℝ).symm
    (fun i : Fin m ↦ if i = ⟨0, hm⟩ then (1 : ℝ) else 0)
  have hu₀ : ‖u₀‖ = 1 := norm_unitVec_fin_eq_one hm
  have hsub : ball u₀ (1 / 2) ⊆ Function.support g ∩ univ := fun u hu ↦ ⟨by
    have htri1 : ‖u₀‖ - ‖u‖ ≤ ‖u₀ - u‖ := norm_sub_norm_le u₀ u
    have htri2 : ‖u‖ - ‖u₀‖ ≤ ‖u - u₀‖ := norm_sub_norm_le u u₀
    have hdist : ‖u - u₀‖ < 1 / 2 := by rw [← dist_eq_norm]; exact mem_ball.mp hu
    have hdist' : ‖u₀ - u‖ < 1 / 2 := by rw [norm_sub_rev]; exact hdist
    have hpos : 0 < ‖u‖ := by linarith
    have hlt2 : ‖u‖ < 2 * (1 : ℝ) := by linarith
    have hγ := torquatoBallOverlap_pos_of_lt_two_mul hm one_pos hlt2
    change g u ≠ 0
    exact (mul_pos (Real.rpow_pos_of_pos hpos _) hγ).ne', mem_univ u⟩
  exact lt_of_lt_of_le (measure_ball_pos volume u₀ (by norm_num)) (measure_mono hsub)

/-- **Class IIIc variance scaling (`1 < η < d`, Eq. (17) at `main.tex:415`, `supp.tex:1420-1422`)**:
`L ^ (2 - d - η) * Var(J; B_L)` converges as `L → ∞` to a strictly positive, `β`-independent
limit. -/
theorem interfaceFluxVariance_classIIIc_tendsto (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη1 : 1 < η) (hηd : η < d) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        regularizedInterfaceCorrAsymptCoeff d lam V η *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          ‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap (d - 1) 1 u)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hdR : (d : ℝ) = (m : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  let C : E → ℝ := regularizedInterfaceCorrIntegral lam V η β
  let A : ℝ := regularizedInterfaceCorrAsymptCoeff d lam V η
  let v₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have hC_cont : Continuous C :=
    continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd hβ
  have heq : (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) * interfaceFluxVariance C (ball 0 L)) =ᶠ[atTop]
      fun L : ℝ ↦ v₁ * ∫ u : E,
        (L ^ ((d : ℝ) - η) * C (L • u)) * torquatoBallOverlap m 1 u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    have hvar := (interfaceFluxVariance_eq_mul_torquatoBallOverlap hm hL
      (integrableOn_regularizedInterfaceCorrIntegral_ball d hd lam V η β (2 * L) hηd hβ)).1
    have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
      (fun r : E ↦ C r * torquatoBallOverlap m L r) L (hR := hL.le)
    rw [show Module.finrank ℝ E = m by simp [E, m], smul_eq_mul] at hcomp
    have hchange : (∫ r : E, C r * torquatoBallOverlap m L r) =
        L ^ m * ∫ u : E, C (L • u) * torquatoBallOverlap m 1 u := by
      have hsc : (fun u : E ↦ C (L • u) * torquatoBallOverlap m L (L • u)) =
          fun u ↦ C (L • u) * torquatoBallOverlap m 1 u :=
        funext fun u ↦ by rw [torquatoBallOverlap_scale m hL u]
      rw [← hsc, hcomp, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero m hL.ne'), one_mul]
    have hpow : L ^ (2 - (d : ℝ) - η) * (L ^ m * L ^ m) = L ^ ((d : ℝ) - η) := by
      rw [← Real.rpow_natCast L m, ← Real.rpow_add hL, ← Real.rpow_add hL, hdR]
      congr 1; ring
    rw [hvar, volume_ball_fin_eq m hm hL.le, hchange]
    calc L ^ (2 - (d : ℝ) - η) * (L ^ m * v₁ *
            (L ^ m * ∫ u : E, C (L • u) * torquatoBallOverlap m 1 u))
        = v₁ * ((L ^ (2 - (d : ℝ) - η) * (L ^ m * L ^ m)) *
            ∫ u : E, C (L • u) * torquatoBallOverlap m 1 u) := by ring
      _ = v₁ * ∫ u : E, (L ^ ((d : ℝ) - η) * C (L • u)) * torquatoBallOverlap m 1 u := by
          rw [hpow, ← integral_const_mul]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  obtain ⟨M₁, hM₁, hB₁⟩ := (regularizedInterfaceCorrExact_bounds d hd lam V η β hηd hβ).2
  have hdom_int : Integrable (fun u : E ↦ M₁ * (‖u‖ ^ (η - (d : ℝ)) *
      torquatoBallOverlap m 1 u)) volume := by
    have hbase := integrable_rpow_mul_torquatoBallOverlap hm hη1 (hdR ▸ hηd)
    rw [← hdR] at hbase
    exact hbase.const_mul M₁
  have hae_ne : ∀ᵐ u ∂(volume : Measure E), u ≠ 0 := by
    rw [ae_iff]; simp
  have hdct : Tendsto (fun L : ℝ ↦ ∫ u : E,
        (L ^ ((d : ℝ) - η) * C (L • u)) * torquatoBallOverlap m 1 u)
      atTop (𝓝 (∫ u : E, (A * ‖u‖ ^ (η - (d : ℝ))) * torquatoBallOverlap m 1 u)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u : E ↦ M₁ * (‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap m 1 u))
      (Eventually.of_forall fun L ↦ Continuous.aestronglyMeasurable
        ((continuous_const.mul (hC_cont.comp (continuous_const_smul L))).mul
          (continuous_torquatoBallOverlap m 1)))
      ?_ hdom_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
      refine hae_ne.mono fun u hu ↦ ?_
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hLu : 0 < L * ‖u‖ := mul_pos hL hupos
      have hγ_nn : 0 ≤ torquatoBallOverlap m 1 u := torquatoBallOverlap_nonneg m 1 u
      have hC_bd : |C (L • u)| ≤ M₁ * (L * ‖u‖) ^ (η - (d : ℝ)) := by
        dsimp only [C]
        rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ,
          norm_smul, Real.norm_of_nonneg hL.le]
        exact hB₁ (L * ‖u‖) hLu
      have hpow : L ^ ((d : ℝ) - η) * (L * ‖u‖) ^ (η - (d : ℝ)) = ‖u‖ ^ (η - (d : ℝ)) := by
        rw [Real.mul_rpow hL.le hupos.le, ← mul_assoc, ← Real.rpow_add hL,
          show (d : ℝ) - η + (η - (d : ℝ)) = 0 by ring, Real.rpow_zero, one_mul]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hL.le _),
        abs_of_nonneg hγ_nn]
      calc L ^ ((d : ℝ) - η) * |C (L • u)| * torquatoBallOverlap m 1 u
          ≤ L ^ ((d : ℝ) - η) * (M₁ * (L * ‖u‖) ^ (η - (d : ℝ))) * torquatoBallOverlap m 1 u :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC_bd
              (Real.rpow_nonneg hL.le _)) hγ_nn
        _ = M₁ * (‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap m 1 u) := by
            rw [show L ^ ((d : ℝ) - η) * (M₁ * (L * ‖u‖) ^ (η - (d : ℝ))) =
              M₁ * (L ^ ((d : ℝ) - η) * (L * ‖u‖) ^ (η - (d : ℝ))) by ring, hpow]; ring
    · refine hae_ne.mono fun u hu ↦ ?_
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hL_tend : Tendsto (fun L : ℝ ↦ L * ‖u‖) atTop atTop :=
        tendsto_id.atTop_mul_const hupos
      have hex_lim := (regularizedInterfaceCorrExact_tendsto_mul_rpow d hd lam V η β hηd hβ).comp
        hL_tend
      have hpt : Tendsto (fun L : ℝ ↦ L ^ ((d : ℝ) - η) * C (L • u)) atTop
          (𝓝 (A * ‖u‖ ^ (η - (d : ℝ)))) := by
        have hconst : Tendsto (fun L : ℝ ↦ ‖u‖ ^ (η - (d : ℝ)) * ((L * ‖u‖) ^ ((d : ℝ) - η) *
            regularizedInterfaceCorrExact d lam V η β (L * ‖u‖))) atTop
            (𝓝 (‖u‖ ^ (η - (d : ℝ)) * A)) :=
          tendsto_const_nhds.mul hex_lim
        rw [mul_comm (‖u‖ ^ (η - (d : ℝ))) A] at hconst
        refine hconst.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
        have hpow : ‖u‖ ^ (η - (d : ℝ)) * (L * ‖u‖) ^ ((d : ℝ) - η) = L ^ ((d : ℝ) - η) := by
          rw [Real.mul_rpow hL.le hupos.le, mul_left_comm, ← Real.rpow_add hupos,
            show η - (d : ℝ) + ((d : ℝ) - η) = 0 by ring, Real.rpow_zero, mul_one]
        dsimp only [C]
        rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hηd hβ,
          norm_smul, Real.norm_of_nonneg hL.le, ← mul_assoc, hpow]
      exact hpt.mul_const _
  have hlim_eq : ∫ u : E, (A * ‖u‖ ^ (η - (d : ℝ))) * torquatoBallOverlap m 1 u =
      A * ∫ u : E, ‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap m 1 u := by
    simp_rw [mul_assoc, integral_const_mul]
  have htarget := (hdct.const_mul v₁).congr' heq.symm
  rw [hlim_eq, ← mul_assoc] at htarget
  dsimp only [v₁, A, m, C] at htarget
  exact htarget

/-- Strict positivity of the Class IIIc (`1 < η < d`) variance scaling limit for `lam > 0`,
`V ≠ 0`. -/
theorem interfaceFluxVariance_classIIIc_limit_pos (d : ℕ) (hd : 2 ≤ d) {lam V η : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη1 : 1 < η) (hηd : η < d) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      regularizedInterfaceCorrAsymptCoeff d lam V η *
      ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap (d - 1) 1 u := by
  have hm : 1 ≤ d - 1 := by omega
  have hdR : (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hv₁ := unitBallVolume_pos (d - 1) hm
  have hA := regularizedInterfaceCorrAsymptCoeff_pos hd hlam hV hη1 hηd
  have hIpos := integral_rpow_mul_torquatoBallOverlap_pos hm hη1 (hdR ▸ hηd)
  rw [← hdR] at hIpos
  positivity

end ClassIIIcScaling

/-! ### 3. Cutoff `β`-Dependence and Non-Solenoidal White Noise (`main.tex:418-425`) -/

section Erratum64AndWhiteNoise

/-- **Cutoff `β` dependence (Eqs. (S77)–(S78), `supp.tex:1464-1476`)**:
* In Class I (`-1 < η < 0`), the exact scaling limit of `L ^ (2 - d) * Var(J; B_L)` is strictly
  proportional to `β ^ η` (`L(β) = β ^ η * L(1)`), so distinct UV cutoffs `β₁ ≠ β₂` yield
  strictly distinct scaling prefactors (whereas the paper omitted `β ^ η` in `η < 0`).
* In contrast, across all three Class III sub-regimes (`0 < η < 1`, `η = 1`, `1 < η < d`), the
  leading scaling limit of `L ^ (2 - d - η) * Var(J; B_L)` is strictly positive and completely
  independent of `β` (refuting the paper's `β ^ (-η)` factor for `0 < η < d`). -/
theorem erratum_beta_dependence (d : ℕ) (hd : 2 ≤ d) {lam V β₁ β₂ : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hne : β₁ ≠ β₂) :
    (∀ η : ℝ, -1 < η → η < 0 →
      let limI (β : ℝ) : ℝ :=
        (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
          torquatoLinearCoeff (d - 1) *
          (-∫ r : EuclideanSpace ℝ (Fin (d - 1)),
            ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r)
      0 < limI 1 ∧ limI β₁ = β₁ ^ η * limI 1 ∧ limI β₁ ≠ limI β₂) ∧
    (∀ η : ℝ, 0 < η → η < d → ∃ c₃ : ℝ, 0 < c₃ ∧
      (Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
          interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β₁)
            (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 c₃)) ∧
      (Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ) - η) *
          interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β₂)
            (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L)) atTop (𝓝 c₃)) ∧
      β₁ ^ (-η) * c₃ ≠ β₂ ^ (-η) * c₃) := by
  refine ⟨fun η hη0 hη1 ↦ ?_, fun η hη0 hηd ↦ ?_⟩
  · dsimp only
    have hpos1 := interfaceFluxVariance_classI_limit_pos d hd hlam hV hη0 hη1 one_pos
    have hscale (β : ℝ) (hβ : 0 < β) :
        (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
          torquatoLinearCoeff (d - 1) *
          (-∫ r : EuclideanSpace ℝ (Fin (d - 1)),
            ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) =
        β ^ η * ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
          torquatoLinearCoeff (d - 1) *
          (-∫ r : EuclideanSpace ℝ (Fin (d - 1)),
            ‖r‖ * regularizedInterfaceCorrIntegral lam V η 1 r)) := by
      rw [neg_integral_norm_mul_corr_beta_eq d hd lam V η hη0 hη1 hβ]
      ring
    have hpow_ne : β₁ ^ η ≠ β₂ ^ η := by
      intro hpow
      have hinj := (Real.strictAntiOn_rpow_Ioi_of_exponent_neg hη1).injOn
      exact hne (hinj (mem_Ioi.mpr hβ₁) (mem_Ioi.mpr hβ₂) hpow)
    refine ⟨hpos1, hscale β₁ hβ₁, fun heq ↦ ?_⟩
    rw [hscale β₁ hβ₁, hscale β₂ hβ₂] at heq
    exact hpow_ne (mul_right_cancel₀ hpos1.ne' heq)
  · have hpow_ne : β₁ ^ (-η) ≠ β₂ ^ (-η) := by
      intro hpow
      have hinj := (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (neg_neg_of_pos hη0)).injOn
      exact hne (hinj (mem_Ioi.mpr hβ₁) (mem_Ioi.mpr hβ₂) hpow)
    rcases lt_trichotomy η 1 with hlt | rfl | hgt
    · refine ⟨_, interfaceFluxVariance_classIIIa_limit_pos d hd hlam hV hη0 hlt,
        interfaceFluxVariance_classIIIa_tendsto d hd lam V η β₁ hη0 hlt hβ₁,
        interfaceFluxVariance_classIIIa_tendsto d hd lam V η β₂ hη0 hlt hβ₂, ?_⟩
      exact fun heq ↦ hpow_ne (mul_right_cancel₀
        (interfaceFluxVariance_classIIIa_limit_pos d hd hlam hV hη0 hlt).ne' heq)
    · have hc := interfaceFluxVariance_classIIIb_limit_pos d hd hlam hV
      refine ⟨_, hc, ?_, ?_, fun heq ↦ hpow_ne (mul_right_cancel₀ hc.ne' heq)⟩
      · simpa [show 2 - (d : ℝ) - 1 = 1 - (d : ℝ) by ring] using
          interfaceFluxVariance_classIIIb_tendsto d hd lam V β₁ hβ₁
      · simpa [show 2 - (d : ℝ) - 1 = 1 - (d : ℝ) by ring] using
          interfaceFluxVariance_classIIIb_tendsto d hd lam V β₂ hβ₂
    · refine ⟨_, interfaceFluxVariance_classIIIc_limit_pos d hd hlam hV hgt hηd,
        interfaceFluxVariance_classIIIc_tendsto d hd lam V η β₁ hgt hηd hβ₁,
        interfaceFluxVariance_classIIIc_tendsto d hd lam V η β₂ hgt hηd hβ₂, ?_⟩
      exact fun heq ↦ hpow_ne (mul_right_cancel₀
        (interfaceFluxVariance_classIIIc_limit_pos d hd hlam hV hgt hηd).ne' heq)

/-- UV-regularized interface correlation function for a non-solenoidal white-noise current field
with constant spectral density `c` (`main.tex:418-425`). -/
def nonSolenoidalWhiteNoiseCorr {m : ℕ} (c β : ℝ)
    (rTilde : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ)) *
    (∫ kTilde : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
        ((c * Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)).re

/-- Definitional expansion of `nonSolenoidalWhiteNoiseCorr`. -/
theorem nonSolenoidalWhiteNoiseCorr_def {m : ℕ} (c β : ℝ)
    (rTilde : EuclideanSpace ℝ (Fin m)) :
    nonSolenoidalWhiteNoiseCorr c β rTilde =
      (2 * Real.pi) ^ (-(m : ℝ)) *
        (∫ kTilde : EuclideanSpace ℝ (Fin m),
          Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
            ((c * Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)).re := by
  rfl

/-- Proportionality between `nonSolenoidalWhiteNoiseCorr` and the `η = 1` solenoidal kernel. -/
theorem nonSolenoidalWhiteNoiseCorr_eq {m : ℕ} (c β : ℝ)
    (rTilde : EuclideanSpace ℝ (Fin m)) :
    nonSolenoidalWhiteNoiseCorr c β rTilde =
      (c / interfaceSpectralDensityCoeff 1 1 1) *
        regularizedInterfaceCorrIntegral 1 1 1 β rTilde := by
  have hcoef : 0 < interfaceSpectralDensityCoeff 1 1 1 :=
    interfaceSpectralDensityCoeff_pos one_pos one_ne_zero (by norm_num)
  let a : ℝ := c / interfaceSpectralDensityCoeff 1 1 1
  have hfun : (fun kTilde : EuclideanSpace ℝ (Fin m) ↦
        Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
          ((c * Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)) =
      fun kTilde ↦ (a : ℂ) * (Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
        ((interfaceSpectralDensity 1 1 1 kTilde * Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)) := by
    ext kTilde
    have hid : c = a * interfaceSpectralDensity 1 1 1 kTilde := by
      rw [interfaceSpectralDensity_apply, sub_self, Real.rpow_zero, mul_one]
      dsimp only [a]; field_simp [hcoef.ne']
    conv_lhs => rw [hid]
    push_cast; ring
  rw [nonSolenoidalWhiteNoiseCorr_def, hfun, integral_const_mul, Complex.re_ofReal_mul,
    regularizedInterfaceCorrIntegral_def]
  dsimp only [a]; ring

/-- **Non-solenoidal white noise area scaling (`main.tex:418-425`)**: for constant spectral density
`c > 0`, `L ^ (1 - d) * Var(J_{white}; B_L) → v_{B_1} * c > 0`, exhibiting `L ^ (d - 1)` area
scaling. -/
theorem nonSolenoidalWhiteNoiseCorr_variance_tendsto (d : ℕ) (hd : 2 ≤ d) {c β : ℝ}
    (hc : 0 < c) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
        interfaceFluxVariance (nonSolenoidalWhiteNoiseCorr c β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal * c)) ∧
      0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal * c := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hm : 1 ≤ d - 1 := by omega
  have hcoef : 0 < interfaceSpectralDensityCoeff 1 1 1 :=
    interfaceSpectralDensityCoeff_pos one_pos one_ne_zero (by norm_num)
  let a : ℝ := c / interfaceSpectralDensityCoeff 1 1 1
  have hvar (L : ℝ) : interfaceFluxVariance (nonSolenoidalWhiteNoiseCorr c β) (ball (0 : E) L) =
      a * interfaceFluxVariance (regularizedInterfaceCorrIntegral 1 1 1 β) (ball (0 : E) L) := by
    rw [interfaceFluxVariance_def, interfaceFluxVariance_def]
    simp_rw [nonSolenoidalWhiteNoiseCorr_eq c β, integral_const_mul]
    rfl
  have hlim := (interfaceFluxVariance_classIIIb_tendsto d hd 1 1 β hβ).const_mul a
  have hlim' : Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
      interfaceFluxVariance (nonSolenoidalWhiteNoiseCorr c β) (ball (0 : E) L)) atTop
      (𝓝 (a * ((volume (ball (0 : E) 1)).toReal * interfaceSpectralDensityCoeff 1 1 1))) := by
    refine hlim.congr fun L ↦ ?_
    rw [hvar L]; ring
  have hval : a * ((volume (ball (0 : E) 1)).toReal * interfaceSpectralDensityCoeff 1 1 1) =
      (volume (ball (0 : E) 1)).toReal * c := by
    dsimp only [a]; field_simp [hcoef.ne']
  rw [hval] at hlim'
  exact ⟨hlim', mul_pos (unitBallVolume_pos (d - 1) hm) hc⟩

end Erratum64AndWhiteNoise

/-! ### 4. Main Result: Mesoscopic Entropy Production Scaling (`eq:main_res`) -/

section MainEntropyScaling

private lemma mesoEntropyPerStateAsymp_factor (d N : ℕ) (hd : 2 ≤ d) {h L : ℝ} (hL : 0 < L)
    (varJ : ℝ) :
    mesoEntropyPerStateAsymp d N h L varJ =
      ((d : ℝ) * (N : ℝ) ^ d / h) * (L ^ (1 - (d : ℝ)) * varJ) := by
  rw [mesoEntropyPerStateAsymp_apply]
  have hpow : (L ^ (d - 1))⁻¹ = L ^ (1 - (d : ℝ)) := by
    rw [← Real.rpow_natCast L (d - 1), ← Real.rpow_neg hL.le,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    congr 1; ring
  rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc, hpow]
  ring

private lemma mesoEntropyPerStateAsymp_mul_rpow (d N : ℕ) (hd : 2 ≤ d) {h L : ℝ}
    (hL : 0 < L) (q varJ : ℝ) :
    L ^ q * mesoEntropyPerStateAsymp d N h L varJ =
      ((d : ℝ) * (N : ℝ) ^ d / h) * (L ^ (1 - (d : ℝ) + q) * varJ) := by
  rw [mesoEntropyPerStateAsymp_factor d N hd hL varJ]
  have hpow : L ^ q * L ^ (1 - (d : ℝ)) = L ^ (1 - (d : ℝ) + q) := by
    rw [← Real.rpow_add hL]; congr 1; ring
  calc L ^ q * (((d : ℝ) * (N : ℝ) ^ d / h) * (L ^ (1 - (d : ℝ)) * varJ))
      = ((d : ℝ) * (N : ℝ) ^ d / h) * ((L ^ q * L ^ (1 - (d : ℝ))) * varJ) := by ring
    _ = ((d : ℝ) * (N : ℝ) ^ d / h) * (L ^ (1 - (d : ℝ) + q) * varJ) := by rw [hpow]

/-- **Main result, Class I (`-1 < η < 0`, `eq:main_res`, Eq. (18), `main.tex:433`)**:
`L * ⟨ṡ^{(meso)}⟩_asymp(L)` converges to a strictly positive finite constant (`∝ L⁻¹`), and hence
`⟨ṡ^{(meso)}⟩_asymp(L) → 0`. -/
theorem mesoEntropyPerStateAsymp_classI_tendsto (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V η β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hη0 : -1 < η) (hη1 : η < 0)
    (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    let cI : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
      ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        torquatoLinearCoeff (d - 1) *
        (-∫ r : EuclideanSpace ℝ (Fin (d - 1)),
          ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r))
    0 < cI ∧ Tendsto (fun L : ℝ ↦ L * S L) atTop (𝓝 cI) ∧ Tendsto S atTop (𝓝 0) := by
  dsimp only
  let cI : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      torquatoLinearCoeff (d - 1) *
      (-∫ r : EuclideanSpace ℝ (Fin (d - 1)),
        ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r))
  have hc_pos : 0 < cI := by
    have hK : 0 < (d : ℝ) * (N : ℝ) ^ d / h := by positivity
    exact mul_pos hK (interfaceFluxVariance_classI_limit_pos d hd hlam hV hη0 hη1 hβ)
  have hL_tend : Tendsto (fun L : ℝ ↦ L * mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 cI) := by
    have hbase := (interfaceFluxVariance_classI_tendsto d hd lam V η β hη0 hη1 hβ).const_mul
      ((d : ℝ) * (N : ℝ) ^ d / h)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    conv_rhs => lhs; rw [← Real.rpow_one L]
    rw [mesoEntropyPerStateAsymp_mul_rpow d N hd hL 1,
      show 1 - (d : ℝ) + 1 = 2 - (d : ℝ) by ring]
  have hS_zero : Tendsto (fun L : ℝ ↦ mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.mul hL_tend
    rw [zero_mul] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    field_simp [hL.ne']
  exact ⟨hc_pos, hL_tend, hS_zero⟩

/-- **Main result, Class II (`η = 0`, `eq:main_res`, Eq. (18), `main.tex:433`)**:
`(L / log (L / β)) * ⟨ṡ^{(meso)}⟩_asymp(L)` converges to a strictly positive finite constant
(`∝ L⁻¹ log (L / β)`), and hence `⟨ṡ^{(meso)}⟩_asymp(L) → 0`. -/
theorem mesoEntropyPerStateAsymp_classII_tendsto (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 0 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    let cII : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
      ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        torquatoLinearCoeff (d - 1) *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ) *
        (-regularizedInterfaceCorrAsymptCoeff d lam V 0))
    0 < cII ∧ Tendsto (fun L : ℝ ↦ (L / Real.log (L / β)) * S L) atTop (𝓝 cII) ∧
      Tendsto S atTop (𝓝 0) := by
  dsimp only
  let cII : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      torquatoLinearCoeff (d - 1) *
      ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ) *
      (-regularizedInterfaceCorrAsymptCoeff d lam V 0))
  have hc_pos : 0 < cII := by
    have hK : 0 < (d : ℝ) * (N : ℝ) ^ d / h := by positivity
    exact mul_pos hK (interfaceFluxVariance_classII_limit_pos d hd hlam hV)
  have hL_tend : Tendsto (fun L : ℝ ↦ (L / Real.log (L / β)) * mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 0 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 cII) := by
    have hbase := (interfaceFluxVariance_classII_tendsto d hd lam V β hβ).const_mul
      ((d : ℝ) * (N : ℝ) ^ d / h)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop β] with L (hLβ : β < L)
    have hL : 0 < L := lt_trans hβ hLβ
    have hlog : Real.log (L / β) ≠ 0 := (Real.log_pos ((one_lt_div hβ).mpr hLβ)).ne'
    have hd2 : (d : ℝ) - 2 = ((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd, Nat.cast_ofNat]
    have hd1 : d - 1 = (d - 2) + 1 := by omega
    rw [mesoEntropyPerStateAsymp_apply, hd2, Real.rpow_natCast, hd1, pow_succ]
    field_simp [hL.ne', hlog, hh.ne']
  have hlog_div_L : Tendsto (fun L : ℝ ↦ Real.log (L / β) / L) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h2 := (h1.comp (tendsto_id.atTop_div_const hβ)).div_const β
    rw [zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L _
    dsimp only [Function.comp_apply, id_eq]
    field_simp [hβ.ne']
  have hS_zero : Tendsto (fun L : ℝ ↦ mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 0 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 0) := by
    have hmul := hlog_div_L.mul hL_tend
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop β] with L (hLβ : β < L)
    have hL : 0 < L := lt_trans hβ hLβ
    have hlog : Real.log (L / β) ≠ 0 := (Real.log_pos ((one_lt_div hβ).mpr hLβ)).ne'
    field_simp [hL.ne', hlog]
  exact ⟨hc_pos, hL_tend, hS_zero⟩

/-- **Main result, Class IIIa (`0 < η < 1`, `eq:main_res`, Eq. (18), `main.tex:433`)**:
`L ^ (1 - η) * ⟨ṡ^{(meso)}⟩_asymp(L)` converges to a strictly positive finite constant
(`∝ L ^ (η - 1)`), and hence `⟨ṡ^{(meso)}⟩_asymp(L) → 0`. -/
theorem mesoEntropyPerStateAsymp_classIIIa_tendsto (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V η β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hη0 : 0 < η) (hη1 : η < 1)
    (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    let cIIIa : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
      ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        (-regularizedInterfaceCorrAsymptCoeff d lam V η) *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          ‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap (d - 1) 1 u))
    0 < cIIIa ∧ Tendsto (fun L : ℝ ↦ L ^ (1 - η) * S L) atTop (𝓝 cIIIa) ∧
      Tendsto S atTop (𝓝 0) := by
  dsimp only
  let cIIIa : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      (-regularizedInterfaceCorrAsymptCoeff d lam V η) *
      ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ‖u‖ ^ (η - (d : ℝ)) * (1 - torquatoBallOverlap (d - 1) 1 u))
  have hc_pos : 0 < cIIIa := by
    have hK : 0 < (d : ℝ) * (N : ℝ) ^ d / h := by positivity
    exact mul_pos hK (interfaceFluxVariance_classIIIa_limit_pos d hd hlam hV hη0 hη1)
  have hL_tend : Tendsto (fun L : ℝ ↦ L ^ (1 - η) * mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 cIIIa) := by
    have hbase := (interfaceFluxVariance_classIIIa_tendsto d hd lam V η β hη0 hη1 hβ).const_mul
      ((d : ℝ) * (N : ℝ) ^ d / h)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [mesoEntropyPerStateAsymp_mul_rpow d N hd hL (1 - η),
      show 1 - (d : ℝ) + (1 - η) = 2 - (d : ℝ) - η by ring]
  have hS_zero : Tendsto (fun L : ℝ ↦ mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun L : ℝ ↦ L ^ (-(1 - η))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith)
    have hmul := hrpow.mul hL_tend
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [← mul_assoc, ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero, one_mul]
  exact ⟨hc_pos, hL_tend, hS_zero⟩

/-- **Main result, Class IIIb (`η = 1`, `eq:main_res`, Eq. (18), `main.tex:433-442`)**:
`⟨ṡ^{(meso)}⟩_asymp(L)` converges to a strictly positive finite constant at the critical value
`η = 1`. -/
theorem mesoEntropyPerStateAsymp_classIIIb_tendsto (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 1 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    let cIIIb : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
      ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        interfaceSpectralDensityCoeff lam V 1)
    0 < cIIIb ∧ Tendsto S atTop (𝓝 cIIIb) := by
  dsimp only
  let cIIIb : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      interfaceSpectralDensityCoeff lam V 1)
  have hc_pos : 0 < cIIIb := by
    have hK : 0 < (d : ℝ) * (N : ℝ) ^ d / h := by positivity
    exact mul_pos hK (interfaceFluxVariance_classIIIb_limit_pos d hd hlam hV)
  have hL_tend : Tendsto (fun L : ℝ ↦ mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 1 β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 cIIIb) := by
    have hbase := (interfaceFluxVariance_classIIIb_tendsto d hd lam V β hβ).const_mul
      ((d : ℝ) * (N : ℝ) ^ d / h)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [mesoEntropyPerStateAsymp_factor d N hd hL]
  exact ⟨hc_pos, hL_tend⟩

/-- **Main result, Class IIIc (`1 < η < d`, `eq:main_res`, Eq. (18), `main.tex:433-442`)**:
`L ^ (1 - η) * ⟨ṡ^{(meso)}⟩_asymp(L)` converges to a strictly positive finite constant
(`∝ L ^ (η - 1)`), and hence `⟨ṡ^{(meso)}⟩_asymp(L) → +∞` (genuinely non-equilibrium scaling).
-/
theorem mesoEntropyPerStateAsymp_classIIIc_tendsto (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V η β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hη1 : 1 < η) (hηd : η < d)
    (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    let cIIIc : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
      ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        regularizedInterfaceCorrAsymptCoeff d lam V η *
        ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
          ‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap (d - 1) 1 u)
    0 < cIIIc ∧ Tendsto (fun L : ℝ ↦ L ^ (1 - η) * S L) atTop (𝓝 cIIIc) ∧
      Tendsto S atTop atTop := by
  dsimp only
  let cIIIc : ℝ := ((d : ℝ) * (N : ℝ) ^ d / h) *
    ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      regularizedInterfaceCorrAsymptCoeff d lam V η *
      ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ‖u‖ ^ (η - (d : ℝ)) * torquatoBallOverlap (d - 1) 1 u)
  have hc_pos : 0 < cIIIc := by
    have hK : 0 < (d : ℝ) * (N : ℝ) ^ d / h := by positivity
    exact mul_pos hK (interfaceFluxVariance_classIIIc_limit_pos d hd hlam hV hη1 hηd)
  have hL_tend : Tendsto (fun L : ℝ ↦ L ^ (1 - η) * mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop (𝓝 cIIIc) := by
    have hbase := (interfaceFluxVariance_classIIIc_tendsto d hd lam V η β hη1 hηd hβ).const_mul
      ((d : ℝ) * (N : ℝ) ^ d / h)
    refine hbase.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [mesoEntropyPerStateAsymp_mul_rpow d N hd hL (1 - η),
      show 1 - (d : ℝ) + (1 - η) = 2 - (d : ℝ) - η by ring]
  have hS_top : Tendsto (fun L : ℝ ↦ mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))) atTop atTop := by
    have hrpow : Tendsto (fun L : ℝ ↦ L ^ (η - 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hmul := Filter.Tendsto.atTop_mul_pos hc_pos hrpow hL_tend
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    rw [← mul_assoc, ← Real.rpow_add hL, show η - 1 + (1 - η) = 0 by ring, Real.rpow_zero,
      one_mul]
  exact ⟨hc_pos, hL_tend, hS_top⟩

/-- **Three-regime asymptotic trichotomy (`main.tex:433-442`)**: for `2 ≤ d`, `0 < N`, `0 < h`,
`0 < lam`, `V ≠ 0`, `0 < β`, and `-1 < η < d`:
1. Equilibrium-like (`-1 < η < 1`): `⟨ṡ^{(meso)}⟩_asymp(L) → 0`.
2. Critical (`η = 1`): `⟨ṡ^{(meso)}⟩_asymp(L) → c_crit > 0`.
3. Genuinely non-equilibrium (`1 < η < d`): `⟨ṡ^{(meso)}⟩_asymp(L) → +∞`. -/
theorem mesoEntropyPerStateAsymp_regime_trichotomy (d N : ℕ) (hd : 2 ≤ d) (hN : 0 < N)
    {h lam V η β : ℝ} (hh : 0 < h) (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : -1 < η) (hη_hi : η < d)
    (hβ : 0 < β) :
    let S (L : ℝ) : ℝ := mesoEntropyPerStateAsymp d N h L
      (interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
        (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
    (η < 1 → Tendsto S atTop (𝓝 0)) ∧
    (η = 1 → ∃ c_crit : ℝ, 0 < c_crit ∧ Tendsto S atTop (𝓝 c_crit)) ∧
    (1 < η → Tendsto S atTop atTop) := by
  refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rcases lt_trichotomy η 0 with hneg | rfl | hpos
    · exact (mesoEntropyPerStateAsymp_classI_tendsto d N hd hN hh hlam hV hη_lo hneg hβ).2.2
    · exact (mesoEntropyPerStateAsymp_classII_tendsto d N hd hN hh hlam hV hβ).2.2
    · exact (mesoEntropyPerStateAsymp_classIIIa_tendsto d N hd hN hh hlam hV hpos h1 hβ).2.2
  · subst h1
    have hres := mesoEntropyPerStateAsymp_classIIIb_tendsto d N hd hN hh hlam hV hβ
    exact ⟨_, hres.1, hres.2⟩
  · exact (mesoEntropyPerStateAsymp_classIIIc_tendsto d N hd hN hh hlam hV h1 hη_hi hβ).2.2

end MainEntropyScaling

end Papers.arxiv_2109_05288

end
