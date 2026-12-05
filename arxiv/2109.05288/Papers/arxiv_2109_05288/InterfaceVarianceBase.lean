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

public import Papers.arxiv_2109_05288.CorrelationZeroMode
public import Papers.arxiv_2109_05288.TorquatoOverlap
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Interface Flux Variance Scaling: Base Helpers, Class I, and Class IIIb

First part of the interface current variance scaling theorems (`eq:var_hyunif`, Eq. (17) at
`main.tex:415`, `supp.tex:1421, 1460-1468`) for Cocconi, Salbreux, and Pruessner,
*"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* Ball volume scaling, unit-sphere measure formulas, and correlation rescaling under `r ↦ β • u`.
* **Class I (`-1 < η < 0`)**: `L ^ (2 - d) * Var(J; B_L)` converges to a strictly positive
  boundary-dipole limit proportional to `β ^ η`.
* **General `Integrable` kernels & Class IIIb (`η = 1`)**: `L ^ (1 - d) * Var(J; B_L)` converges
  to `v_{B_1} * ∫ C`, yielding strict area scaling at `η = 1` and refuting `supp.tex:1421`'s
  Dirac-delta and `O(1)` zeroth-order-term claim.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Metric Asymptotics
open scoped BigOperators Topology Pointwise ENNReal

/-! ### 1. Ball Volumes, Sphere Measure, and Correlation Rescaling -/

section BallVolumeAndScale

/-- Strict positivity of the unit open ball volume in `EuclideanSpace ℝ (Fin m)` for `1 ≤ m`. -/
theorem unitBallVolume_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  exact ENNReal.toReal_pos (isOpen_ball.measure_pos _ (nonempty_ball.mpr one_pos)).ne'
    isBounded_ball.measure_lt_top.ne

/-- Homogeneous volume scaling `(volume (ball 0 L)).toReal = L ^ m * (volume (ball 0 1)).toReal`
in `EuclideanSpace ℝ (Fin m)` for `1 ≤ m` and `0 ≤ L`. -/
theorem volume_ball_fin_eq (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 ≤ L) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal =
      L ^ m * (volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hL_ball := EuclideanSpace.volume_ball (Fin m) (0 : EuclideanSpace ℝ (Fin m)) L
  have h1_ball := EuclideanSpace.volume_ball (Fin m) (0 : EuclideanSpace ℝ (Fin m)) 1
  rw [Fintype.card_fin] at hL_ball h1_ball
  have hL_real := congrArg ENNReal.toReal hL_ball
  have h1_real := congrArg ENNReal.toReal h1_ball
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL,
    ENNReal.toReal_ofReal (by positivity)] at hL_real
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)] at h1_real
  rw [hL_real, h1_real]

/-- Exact real surface measure of the unit sphere in `EuclideanSpace ℝ (Fin m)` for `1 ≤ m`. -/
theorem toSphere_real_univ_eq (m : ℕ) (hm : 1 ≤ m) :
    (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ =
      2 * Real.pi ^ ((m : ℝ) / 2) / Real.Gamma ((m : ℝ) / 2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, show Module.finrank ℝ
    (EuclideanSpace ℝ (Fin m)) = m by simp, ENNReal.toReal_ofReal (by positivity)]

/-- Strict positivity of the real unit-sphere surface measure for `1 ≤ m`. -/
theorem toSphere_real_univ_pos (m : ℕ) (hm : 1 ≤ m) :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ := by
  rw [toSphere_real_univ_eq m hm]
  exact div_pos (mul_pos two_pos (Real.rpow_pos_of_pos Real.pi_pos _))
    (Real.Gamma_pos_of_pos (by positivity))

/-- Scaling of `regularizedInterfaceCorrExact` under `(β, rNorm) ↦ (1, rNorm / β)`. -/
theorem regularizedInterfaceCorrExact_scale (d : ℕ) (lam V η : ℝ) {β : ℝ} (hβ : 0 < β)
    (uNorm : ℝ) :
    regularizedInterfaceCorrExact d lam V η β (β * uNorm) =
      β ^ (η - (d : ℝ)) * regularizedInterfaceCorrExact d lam V η 1 uNorm := by
  rw [regularizedInterfaceCorrExact_def, regularizedInterfaceCorrExact_def]
  have harg : -((β * uNorm) ^ 2 / β ^ 2) = -(uNorm ^ 2 / 1 ^ 2) := by
    field_simp [hβ.ne']
  rw [harg, one_rpow, mul_one]
  ring

/-- Scaling of `regularizedInterfaceCorrIntegral` under `r = β • u`. -/
theorem regularizedInterfaceCorrIntegral_scale (d : ℕ) (hd : 2 ≤ d) (lam V η : ℝ) (hη : η < d)
    {β : ℝ} (hβ : 0 < β) (u : EuclideanSpace ℝ (Fin (d - 1))) :
    regularizedInterfaceCorrIntegral lam V η β (β • u) =
      β ^ (η - (d : ℝ)) * regularizedInterfaceCorrIntegral lam V η 1 u := by
  rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η β hη hβ,
    regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V η 1 hη one_pos,
    norm_smul, Real.norm_of_nonneg hβ.le,
    regularizedInterfaceCorrExact_scale d lam V η hβ ‖u‖]

/-- Global `rNorm ≥ 1` remainder estimate from `eq:asympt_sypergeom`: there exists `K > 0` such
that `|C^R_{xx}(0, rNorm; β) - A(d, η) rNorm^(η - d)| ≤ K * rNorm^(η - d - 1)` for all
`rNorm ≥ 1`. -/
theorem regularizedInterfaceCorrExact_one_rpow_isBigO_sub (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη : η < d) (hβ : 0 < β) :
    ∃ K : ℝ, 0 < K ∧ ∀ rNorm : ℝ, 1 ≤ rNorm →
      |regularizedInterfaceCorrExact d lam V η β rNorm -
        regularizedInterfaceCorrAsymptCoeff d lam V η * rNorm ^ (η - (d : ℝ))| ≤
          K * rNorm ^ (η - (d : ℝ) - 1) := by
  let A := regularizedInterfaceCorrAsymptCoeff d lam V η
  let C := regularizedInterfaceCorrExact d lam V η β
  obtain ⟨K₀, hK₀⟩ :=
    Asymptotics.isBigO_iff.mp (regularizedInterfaceCorrExact_isBigO_sub d hd lam V η β hη hβ)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hK₀
  let R₀ : ℝ := max R 1
  have hR₀ : 1 ≤ R₀ := le_max_right R 1
  let g : ℝ → ℝ := fun r ↦ r ^ ((d : ℝ) + 1 - η) * |C r - A * r ^ (η - (d : ℝ))|
  have hg_cont : ContinuousOn g (Icc 1 R₀) := by
    have hc1 : ContinuousOn (fun r : ℝ ↦ r ^ ((d : ℝ) + 1 - η)) (Icc 1 R₀) :=
      ContinuousOn.rpow_const continuousOn_id fun r hr ↦ Or.inl (by linarith [hr.1])
    have hc2 : ContinuousOn (fun r : ℝ ↦ C r - A * r ^ (η - (d : ℝ))) (Icc 1 R₀) :=
      (continuous_regularizedInterfaceCorrExact d lam V η β).continuousOn.sub
        (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id
          fun r hr ↦ Or.inl (by linarith [hr.1])))
    exact hc1.mul hc2.abs
  obtain ⟨rmax, hrmax_mem, hrmax⟩ := isCompact_Icc.exists_isMaxOn (⟨1, ⟨le_rfl, hR₀⟩⟩ :
    (Icc 1 R₀).Nonempty) hg_cont
  let B : ℝ := g rmax
  have hB : 0 ≤ B :=
    mul_nonneg (Real.rpow_nonneg (by linarith [hrmax_mem.1]) _) (abs_nonneg _)
  let K : ℝ := max B K₀ + 1
  refine ⟨K, by positivity, fun r hr ↦ ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_cases hle : r ≤ R₀
  · have hgr : g r ≤ B := hrmax ⟨hr, hle⟩
    have hpow : r ^ (η - (d : ℝ) - 1) * r ^ ((d : ℝ) + 1 - η) = 1 := by
      rw [← Real.rpow_add hrpos, show η - (d : ℝ) - 1 + ((d : ℝ) + 1 - η) = 0 by ring,
        Real.rpow_zero]
    calc |C r - A * r ^ (η - (d : ℝ))|
        = r ^ (η - (d : ℝ) - 1) * g r := by
            dsimp only [g]; rw [← mul_assoc, hpow, one_mul]
      _ ≤ r ^ (η - (d : ℝ) - 1) * B := mul_le_mul_of_nonneg_left hgr (Real.rpow_nonneg hrpos.le _)
      _ = B * r ^ (η - (d : ℝ) - 1) := mul_comm _ _
      _ ≤ K * r ^ (η - (d : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right ((le_max_left B K₀).trans (by linarith))
            (Real.rpow_nonneg hrpos.le _)
  · have hgeR : R ≤ r := (le_max_left R 1).trans (lt_of_not_ge hle).le
    have hbig := hR r hgeR
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hrpos.le _)] at hbig
    exact hbig.trans (mul_le_mul_of_nonneg_right ((le_max_right B K₀).trans (by linarith))
      (Real.rpow_nonneg hrpos.le _))

end BallVolumeAndScale

/-! ### 2. Class I Scaling (`-1 < η < 0`) -/

section ClassIScaling

/-- **Class I variance scaling (`-1 < η < 0`, Eq. (17) at `main.tex:415`, `supp.tex:1460-1465`)**:
`L ^ (2 - d) * Var(J; B_L)` converges as `L → ∞` to
`v_{B_1} * c_{d - 1} * (- ∫ r, ‖r‖ * C^R_{xx}(0, r; β))`. -/
theorem interfaceFluxVariance_classI_tendsto (d : ℕ) (hd : 2 ≤ d) (lam V η β : ℝ)
    (hη_lo : -1 < η) (hη_hi : η < 0) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦ L ^ (2 - (d : ℝ)) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V η β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        torquatoLinearCoeff (d - 1) *
        (- ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
          ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  let C : E → ℝ := regularizedInterfaceCorrIntegral lam V η β
  have hC_int : Integrable C volume :=
    regularizedInterfaceCorrIntegral_integrable d hd lam V η β hη_lo (by linarith) hβ
  have hC_zero : (∫ r : E, C r) = 0 := by
    rw [integral_regularizedInterfaceCorrIntegral_eq d hd lam V η β hη_lo (by linarith) hβ]
    simp [(by linarith : η ≠ 1)]
  have hrC_int : Integrable (fun r : E ↦ ‖r‖ * C r) volume :=
    integrable_norm_mul_regularizedInterfaceCorrIntegral d hd lam V η β hη_lo hη_hi hβ
  let c : ℝ := torquatoLinearCoeff m
  let v₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have heq : (fun L : ℝ ↦ L ^ (2 - (d : ℝ)) * interfaceFluxVariance C (ball 0 L)) =ᶠ[atTop]
      fun L : ℝ ↦ v₁ * (- ∫ r : E, C r * (L * (1 - torquatoBallOverlap m L r))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    have hvar := (interfaceFluxVariance_eq_mul_torquatoBallOverlap hm hL
      (integrableOn_regularizedInterfaceCorrIntegral_ball d hd lam V η β (2 * L) hηd hβ)).1
    have hsub_int : Integrable (fun r : E ↦ C r * (1 - torquatoBallOverlap m L r)) volume := by
      refine hC_int.norm.mono' ((continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd
        hβ).mul (continuous_const.sub (continuous_torquatoBallOverlap m L))).aestronglyMeasurable
        (ae_of_all _ fun r ↦ ?_)
      have hb := torquatoBallOverlap_one_sub_le hm hL r
      have hb1 : 1 - torquatoBallOverlap m L r ≤ 1 := by
        linarith [torquatoBallOverlap_nonneg m L r]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
      exact mul_le_of_le_one_right (abs_nonneg _) hb1
    have hsplit : (∫ r : E, C r * torquatoBallOverlap m L r) =
        - ∫ r : E, C r * (1 - torquatoBallOverlap m L r) := by
      have hsub_fn : (fun r : E ↦ C r * torquatoBallOverlap m L r) =
          fun r ↦ C r - C r * (1 - torquatoBallOverlap m L r) := funext fun r ↦ by ring
      rw [hsub_fn, integral_sub hC_int hsub_int, hC_zero, zero_sub]
    have hpow : L ^ (2 - (d : ℝ)) * L ^ m = L := by
      rw [← Real.rpow_natCast L m, ← Real.rpow_add hL, Nat.cast_sub (by omega : 1 ≤ d),
        Nat.cast_one, show 2 - (d : ℝ) + ((d : ℝ) - 1) = 1 by ring, Real.rpow_one]
    rw [hvar, volume_ball_fin_eq m hm hL.le, hsplit]
    calc L ^ (2 - (d : ℝ)) * (L ^ m * v₁ * -∫ r : E, C r * (1 - torquatoBallOverlap m L r))
        = v₁ * -((L ^ (2 - (d : ℝ)) * L ^ m) * ∫ r : E, C r * (1 - torquatoBallOverlap m L r)) :=
          by ring
      _ = v₁ * (- ∫ r : E, C r * (L * (1 - torquatoBallOverlap m L r))) := by
          rw [hpow, ← integral_const_mul,
            show (fun r : E ↦ L * (C r * (1 - torquatoBallOverlap m L r))) =
              fun r ↦ C r * (L * (1 - torquatoBallOverlap m L r)) from funext fun r ↦ by ring]
  obtain ⟨K, _, hK⟩ := torquatoBallOverlap_linear_remainder hm
  have hint_lim : Tendsto (fun L : ℝ ↦ ∫ r : E, C r * (L * (1 - torquatoBallOverlap m L r)))
      atTop (𝓝 (∫ r : E, C r * (c * ‖r‖))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r : E ↦ c * |‖r‖ * C r|)
      (Eventually.of_forall fun L ↦ ((continuous_regularizedInterfaceCorrIntegral d hd lam V η β hηd
        hβ).mul (continuous_const.mul (continuous_const.sub
        (continuous_torquatoBallOverlap m L)))).aestronglyMeasurable) ?_
      (hrC_int.abs.const_mul c) (ae_of_all _ fun r ↦ ?_)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
      refine ae_of_all _ fun r ↦ ?_
      have h1 := torquatoBallOverlap_one_sub_le hm hL r
      have h2 : L * (1 - torquatoBallOverlap m L r) ≤ c * ‖r‖ := by
        calc L * (1 - torquatoBallOverlap m L r)
            ≤ L * (c * (‖r‖ / L)) := mul_le_mul_of_nonneg_left h1.2 hL.le
          _ = c * ‖r‖ := by field_simp [hL.ne']
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le h1.1)]
      calc |C r| * (L * (1 - torquatoBallOverlap m L r))
          ≤ |C r| * (c * ‖r‖) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ = c * |‖r‖ * C r| := by rw [abs_mul, abs_norm]; ring
    · have hpt : Tendsto (fun L : ℝ ↦ L * (1 - torquatoBallOverlap m L r) - c * ‖r‖)
          atTop (𝓝 0) := by
        have hbd : ∀ᶠ L : ℝ in atTop,
            ‖L * (1 - torquatoBallOverlap m L r) - c * ‖r‖‖ ≤ (K * ‖r‖ ^ 3) * L ^ (-2 : ℝ) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
          have hrem := hK L hL r
          have hid : L * (1 - torquatoBallOverlap m L r) - c * ‖r‖ =
              L * (1 - torquatoBallOverlap m L r - c * (‖r‖ / L)) := by
            field_simp [hL.ne']
          rw [Real.norm_eq_abs, hid, abs_mul, abs_of_pos hL]
          calc L * |1 - torquatoBallOverlap m L r - c * (‖r‖ / L)|
              ≤ L * (K * (‖r‖ / L) ^ 3) := mul_le_mul_of_nonneg_left hrem hL.le
            _ = (K * ‖r‖ ^ 3) * L ^ (-2 : ℝ) := by
                rw [Real.rpow_neg hL.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast]
                field_simp [hL.ne']
        have hzero : Tendsto (fun L : ℝ ↦ (K * ‖r‖ ^ 3) * L ^ (-2 : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (K * ‖r‖ ^ 3)
        exact squeeze_zero_norm' hbd hzero
      have hL_pt : Tendsto (fun L : ℝ ↦ L * (1 - torquatoBallOverlap m L r)) atTop (𝓝 (c * ‖r‖)) :=
        by simpa using hpt.add_const (c * ‖r‖)
      exact tendsto_const_nhds.mul hL_pt
  have hlim_eq : ∫ r : E, C r * (c * ‖r‖) = c * ∫ r : E, ‖r‖ * C r := by
    simp_rw [show ∀ r : E, C r * (c * ‖r‖) = c * (‖r‖ * C r) from fun r ↦ by ring,
      integral_const_mul]
  have htarget := (hint_lim.neg.const_mul v₁).congr' heq.symm
  rw [hlim_eq, show v₁ * -(c * ∫ r : E, ‖r‖ * C r) = v₁ * c * (-∫ r : E, ‖r‖ * C r) by ring]
    at htarget
  dsimp only [v₁, c, m, C] at htarget
  exact htarget

/-- Strict positivity of the Class I variance scaling limit when `lam > 0` and `V ≠ 0`. -/
theorem interfaceFluxVariance_classI_limit_pos (d : ℕ) (hd : 2 ≤ d) {lam V η β : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hη_lo : -1 < η) (hη_hi : η < 0) (hβ : 0 < β) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      torquatoLinearCoeff (d - 1) *
      (- ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
        ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) := by
  have hm : 1 ≤ d - 1 := by omega
  have hv₁ := unitBallVolume_pos (d - 1) hm
  have hc : 0 < torquatoLinearCoeff (d - 1) := by
    rw [torquatoLinearCoeff_def]
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
  have hpos := neg_integral_norm_mul_regularizedInterfaceCorrIntegral_pos d hd hlam hV hη_lo hη_hi
    hβ
  positivity

/-- Exact `β ^ η` scaling of the Class I dipole moment `-∫ ‖r‖ C^R_{xx}(0, r; β)` for
`-1 < η < 0` and `0 < β` (`supp.tex:1465`). -/
theorem neg_integral_norm_mul_corr_beta_eq (d : ℕ) (hd : 2 ≤ d) (lam V η : ℝ)
    (_hη_lo : -1 < η) (hη_hi : η < 0) {β : ℝ} (hβ : 0 < β) :
    (- ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
        ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) =
      β ^ η * (- ∫ u : EuclideanSpace ℝ (Fin (d - 1)),
        ‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hηd : η < d := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have heq : (fun u : E ↦ ‖β • u‖ * regularizedInterfaceCorrIntegral lam V η β (β • u)) =
      fun u ↦ β ^ (η - (d : ℝ) + 1) * (‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u) :=
    funext fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hβ.le,
        regularizedInterfaceCorrIntegral_scale d hd lam V η hηd hβ u]
      have h1 : β * β ^ (η - (d : ℝ)) = β ^ (η - (d : ℝ) + 1) := by
        nth_rw 1 [← Real.rpow_one β]; rw [← Real.rpow_add hβ]; congr 1; ring
      calc β * ‖u‖ * (β ^ (η - (d : ℝ)) * regularizedInterfaceCorrIntegral lam V η 1 u)
          = (β * β ^ (η - (d : ℝ))) * (‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u) :=
            by ring
        _ = β ^ (η - (d : ℝ) + 1) * (‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u) := by
            rw [h1]
  have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure E)
    (fun r : E ↦ ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r) β (hR := hβ.le)
  rw [show Module.finrank ℝ E = d - 1 by simp [E]] at hcomp
  have hpow : β ^ (d - 1 : ℕ) * β ^ (η - (d : ℝ) + 1) = β ^ η := by
    rw [← Real.rpow_natCast β (d - 1), ← Real.rpow_add hβ, Nat.cast_sub (by omega : 1 ≤ d),
      Nat.cast_one]
    congr 1; ring
  calc - ∫ r : E, ‖r‖ * regularizedInterfaceCorrIntegral lam V η β r
      = -(β ^ (d - 1 : ℕ) * ∫ u : E, ‖β • u‖ *
          regularizedInterfaceCorrIntegral lam V η β (β • u)) := by
          rw [hcomp, smul_eq_mul, mul_inv_cancel_left₀ (pow_pos hβ _).ne']
    _ = -(β ^ (d - 1 : ℕ) * (β ^ (η - (d : ℝ) + 1) *
          ∫ u : E, ‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u)) := by
          rw [heq, integral_const_mul]
    _ = β ^ η * (- ∫ u : E, ‖u‖ * regularizedInterfaceCorrIntegral lam V η 1 u) := by
          rw [← neg_mul_eq_mul_neg, ← mul_assoc, hpow]

end ClassIScaling

/-! ### 3. General Integrable Kernels, Class IIIb (`η = 1`), and Erratum #6.3 -/

section ClassIIIbAndErratum63

/-- **Area scaling for any globally integrable covariance kernel**: if `C ∈ L¹(ℝ^m)` (`1 ≤ m`),
then `L ^ (-m) * Var(C; B_L) → v_{B_1} * ∫ r, C r` as `L → ∞`. -/
theorem interfaceFluxVariance_tendsto_of_integrable {m : ℕ} (hm : 1 ≤ m)
    {C : EuclideanSpace ℝ (Fin m) → ℝ} (hC : Integrable C volume) :
    Tendsto (fun L : ℝ ↦ L ^ (-(m : ℝ)) *
        interfaceFluxVariance C (ball (0 : EuclideanSpace ℝ (Fin m)) L)) atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin m)) 1)).toReal *
        ∫ r : EuclideanSpace ℝ (Fin m), C r)) := by
  let E := EuclideanSpace ℝ (Fin m)
  let v₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have heq : (fun L : ℝ ↦ L ^ (-(m : ℝ)) * interfaceFluxVariance C (ball 0 L)) =ᶠ[atTop]
      fun L : ℝ ↦ v₁ * ∫ r : E, C r * torquatoBallOverlap m L r := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    have hvar := (interfaceFluxVariance_eq_mul_torquatoBallOverlap hm hL hC.integrableOn).1
    have hpow : L ^ (-(m : ℝ)) * L ^ m = 1 := by
      rw [← Real.rpow_natCast L m, ← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero]
    rw [hvar, volume_ball_fin_eq m hm hL.le]
    calc L ^ (-(m : ℝ)) * (L ^ m * v₁ * ∫ r : E, C r * torquatoBallOverlap m L r)
        = (L ^ (-(m : ℝ)) * L ^ m) * (v₁ * ∫ r : E, C r * torquatoBallOverlap m L r) := by ring
      _ = v₁ * ∫ r : E, C r * torquatoBallOverlap m L r := by rw [hpow, one_mul]
  have hint_lim : Tendsto (fun L : ℝ ↦ ∫ r : E, C r * torquatoBallOverlap m L r) atTop
      (𝓝 (∫ r : E, C r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r : E ↦ |C r|)
      (Eventually.of_forall fun L ↦
        hC.aestronglyMeasurable.mul (continuous_torquatoBallOverlap m L).aestronglyMeasurable)
      (Eventually.of_forall fun L ↦ ae_of_all _ fun r ↦ ?_) hC.abs (ae_of_all _ fun r ↦ ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (torquatoBallOverlap_nonneg m L r)]
      exact mul_le_of_le_one_right (abs_nonneg _) (torquatoBallOverlap_le_one m L r)
    · have h1 : Tendsto (fun L : ℝ ↦ torquatoBallOverlap m L r) atTop (𝓝 1) := by
        have hzero : Tendsto (fun L : ℝ ↦ torquatoBallOverlap m L r - 1) atTop (𝓝 0) := by
          have hbd : ∀ᶠ L : ℝ in atTop,
              ‖torquatoBallOverlap m L r - 1‖ ≤ (torquatoLinearCoeff m * ‖r‖) * L ^ (-1 : ℝ) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
            have hb := torquatoBallOverlap_one_sub_le hm hL r
            rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hb.1]
            calc 1 - torquatoBallOverlap m L r
                ≤ torquatoLinearCoeff m * (‖r‖ / L) := hb.2
              _ = (torquatoLinearCoeff m * ‖r‖) * L ^ (-1 : ℝ) := by
                  rw [Real.rpow_neg_one]; ring
          have hz : Tendsto (fun L : ℝ ↦ (torquatoLinearCoeff m * ‖r‖) * L ^ (-1 : ℝ)) atTop
              (𝓝 0) := by
            simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul
              (torquatoLinearCoeff m * ‖r‖)
          exact squeeze_zero_norm' hbd hz
        simpa using hzero.add_const 1
      simpa using tendsto_const_nhds.mul h1
  have htarget := (hint_lim.const_mul v₁).congr' heq.symm
  dsimp only [v₁] at htarget
  exact htarget

/-- **Class IIIb variance scaling (`η = 1`, Eq. (17) at `main.tex:415`, `supp.tex:1421`)**:
`L ^ (1 - d) * Var(J; B_L)` converges to `v_{B_1} * interfaceSpectralDensityCoeff lam V 1`. -/
theorem interfaceFluxVariance_classIIIb_tendsto (d : ℕ) (hd : 2 ≤ d) (lam V β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
        interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 1 β)
          (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        interfaceSpectralDensityCoeff lam V 1)) := by
  have hm : 1 ≤ d - 1 := by omega
  have hC := regularizedInterfaceCorrIntegral_integrable d hd lam V 1 β
    (by norm_num) le_rfl hβ
  have hzero := integral_regularizedInterfaceCorrIntegral_eq d hd lam V 1 β (by norm_num) le_rfl hβ
  simp only [↓reduceIte] at hzero
  have hlim := interfaceFluxVariance_tendsto_of_integrable hm hC
  rw [hzero, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
    show -((d : ℝ) - 1) = 1 - (d : ℝ) by ring] at hlim
  exact hlim

/-- Strict positivity of the Class IIIb (`η = 1`) area-scaling limit for `lam > 0`, `V ≠ 0`. -/
theorem interfaceFluxVariance_classIIIb_limit_pos (d : ℕ) (hd : 2 ≤ d) {lam V : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      interfaceSpectralDensityCoeff lam V 1 :=
  mul_pos (unitBallVolume_pos (d - 1) (by omega))
    (interfaceSpectralDensityCoeff_pos hlam hV (by norm_num))

/-- **Marginal `η = 1` behavior (`supp.tex:1421`)**: at `η = 1`:
1. `C^R_{xx}(0, r; β)` is strictly positive everywhere (not a Dirac delta).
2. The higher-order overlap integral `∫ r, C^R_{xx}(0, r; β) * (1 - γ_{d-1}(L; r))` vanishes as
   `L → ∞` (contributing only `o(L^{d-1})`).
3. The leading `L^{d-1}` scaling comes purely from the zeroth-order `v_{B_L} ∫ C^R_{xx}` term
   with a strictly positive, `β`-independent prefactor. -/
theorem erratum_eta_one_dirac_and_zeroth_term (d : ℕ) (hd : 2 ≤ d) {lam V β : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) (hβ : 0 < β) :
    (∀ r : EuclideanSpace ℝ (Fin (d - 1)),
        0 < regularizedInterfaceCorrIntegral lam V 1 β r) ∧
      Tendsto (fun L : ℝ ↦ ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
          regularizedInterfaceCorrIntegral lam V 1 β r * (1 - torquatoBallOverlap (d - 1) L r))
        atTop (𝓝 0) ∧
      Tendsto (fun L : ℝ ↦ L ^ (1 - (d : ℝ)) *
          interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 1 β)
            (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
        atTop
        (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
          ∫ r : EuclideanSpace ℝ (Fin (d - 1)),
            regularizedInterfaceCorrIntegral lam V 1 β r)) ∧
      0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        ∫ r : EuclideanSpace ℝ (Fin (d - 1)), regularizedInterfaceCorrIntegral lam V 1 β r := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let C : E → ℝ := regularizedInterfaceCorrIntegral lam V 1 β
  have hηd : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hC_pos : ∀ r : E, 0 < C r := fun r ↦ by
    dsimp only [C]
    rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V 1 β hηd hβ r]
    exact regularizedInterfaceCorrExact_eta_one_pos d hd hlam hV hβ ‖r‖
  have hC_int : Integrable C volume :=
    regularizedInterfaceCorrIntegral_integrable d hd lam V 1 β (by norm_num) le_rfl hβ
  have hrem_lim : Tendsto (fun L : ℝ ↦ ∫ r : E, C r * (1 - torquatoBallOverlap (d - 1) L r))
      atTop (𝓝 0) := by
    have hm : 1 ≤ d - 1 := by omega
    have hdom : Tendsto (fun L : ℝ ↦ ∫ r : E, C r * (1 - torquatoBallOverlap (d - 1) L r))
        atTop (𝓝 (∫ r : E, C r * (0 : ℝ))) :=
      tendsto_integral_filter_of_dominated_convergence (fun r : E ↦ |C r|)
        (Eventually.of_forall fun L ↦ hC_int.aestronglyMeasurable.mul
          (continuous_const.sub (continuous_torquatoBallOverlap (d - 1) L)).aestronglyMeasurable)
        (Eventually.of_forall fun L ↦ ae_of_all _ fun r ↦ by
          have h0 : 0 ≤ 1 - torquatoBallOverlap (d - 1) L r :=
            sub_nonneg.mpr (torquatoBallOverlap_le_one (d - 1) L r)
          have h1 : 1 - torquatoBallOverlap (d - 1) L r ≤ 1 := by
            linarith [torquatoBallOverlap_nonneg (d - 1) L r]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
          exact mul_le_of_le_one_right (abs_nonneg _) h1)
        hC_int.abs
        (ae_of_all _ fun r ↦ by
          have hzero : Tendsto (fun L : ℝ ↦ 1 - torquatoBallOverlap (d - 1) L r) atTop (𝓝 0) := by
            have hbd : ∀ᶠ L : ℝ in atTop,
                ‖1 - torquatoBallOverlap (d - 1) L r‖ ≤
                  (torquatoLinearCoeff (d - 1) * ‖r‖) * L ^ (-1 : ℝ) := by
              filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
              have hb := torquatoBallOverlap_one_sub_le hm hL r
              rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
              calc 1 - torquatoBallOverlap (d - 1) L r
                  ≤ torquatoLinearCoeff (d - 1) * (‖r‖ / L) := hb.2
                _ = (torquatoLinearCoeff (d - 1) * ‖r‖) * L ^ (-1 : ℝ) := by
                    rw [Real.rpow_neg_one]; ring
            have hz : Tendsto (fun L : ℝ ↦ (torquatoLinearCoeff (d - 1) * ‖r‖) * L ^ (-1 : ℝ))
                atTop (𝓝 0) := by
              simpa using (tendsto_rpow_neg_atTop zero_lt_one).const_mul
                (torquatoLinearCoeff (d - 1) * ‖r‖)
            exact squeeze_zero_norm' hbd hz
          simpa using tendsto_const_nhds.mul hzero)
    simpa only [mul_zero, integral_zero] using hdom
  have hval := integral_regularizedInterfaceCorrIntegral_eq d hd lam V 1 β (by norm_num) le_rfl hβ
  simp only [↓reduceIte] at hval
  have hvar := interfaceFluxVariance_classIIIb_tendsto d hd lam V β hβ
  have hpos := interfaceFluxVariance_classIIIb_limit_pos d hd hlam hV
  rw [← hval] at hvar hpos
  exact ⟨hC_pos, hrem_lim, hvar, hpos⟩

end ClassIIIbAndErratum63

end Papers.arxiv_2109_05288

end
