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
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Interface Flux Variance Scaling: Class II Logarithmic Scaling (`η = 0`)

Second part of the interface current variance scaling theorems (`eq:log_scal_L`,
`eq:var_hyunif`, Eq. (17) at `main.tex:415`, `supp.tex:1425-1448, 1466`) for Cocconi, Salbreux, and
Pruessner, *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`:

* Radial exterior, annulus, and ball power-law integral identities in `ℝ^m`.
* **Class II (`η = 0`)**: `(L ^ (d - 2) * log (L / β))⁻¹ * Var(J; B_L)` converges to a strictly
  positive `β`-independent logarithmic prefactor (`eq:log_scal_L`, `supp.tex:1442-1448`).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_05288

open MeasureTheory Real Set Filter Metric Asymptotics
open scoped BigOperators Topology Pointwise ENNReal

/-! ### 1. Radial Integral Identities and Class II (`η = 0`) Scaling -/

section ClassIIScaling

private lemma integral_compl_ball_rpow_neg_dim (m : ℕ) (hm : 1 ≤ m) {R : ℝ} (hR : 0 < R) :
    (∫ r in (ball (0 : EuclideanSpace ℝ (Fin m)) R)ᶜ, ‖r‖ ^ (-((m : ℝ) + 1))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ) * R⁻¹ := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let f : E → ℝ := (ball (0 : E) R)ᶜ.indicator (fun r ↦ ‖r‖ ^ (-((m : ℝ) + 1)))
  have hf_meas : Measurable f :=
    (measurable_norm.pow_const (-((m : ℝ) + 1))).indicator measurableSet_ball.compl
  have hf_int : Integrable f volume := by
    refine integrable_of_norm_bounds hm (q := 0) (p := (m : ℝ) + 1) hR zero_le_one zero_le_one
      (by positivity) (by linarith) hf_meas.aestronglyMeasurable
      (fun x _ hx ↦ by
        have hnot : x ∉ (ball (0 : E) R)ᶜ := fun h ↦ h (mem_ball_zero_iff.mpr hx)
        simp [f, hnot])
      (fun x hx ↦ by
        have hmem : x ∈ (ball (0 : E) R)ᶜ := by simpa [mem_ball_zero_iff] using hx
        dsimp only [f]
        rw [indicator_of_mem hmem, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul])
  have hinner (u : Metric.sphere (0 : E) 1) :
      (∫ s in Ioi (0 : ℝ), s ^ (m - 1) • f (s • (u : E))) = R⁻¹ := by
    have hae : (fun s : ℝ ↦ s ^ (m - 1) • f (s • (u : E))) =ᵐ[volume.restrict (Ioi 0)]
        (Ioi R).indicator (fun s : ℝ ↦ s ^ (-2 : ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne R)] with s (hs : 0 < s) hsR
      have hnorm : ‖s • (u : E)‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hs.le]
      rcases lt_or_gt_of_ne hsR with hlt | hgt
      · have hnot : s • (u : E) ∉ (ball (0 : E) R)ᶜ := by simpa [hnorm] using hlt
        have hnot2 : s ∉ Ioi R := by simpa using hlt.le
        simp [f, hnot, hnot2]
      · have hmem : s • (u : E) ∈ (ball (0 : E) R)ᶜ := by simpa [hnorm] using hgt.le
        have hmem2 : s ∈ Ioi R := hgt
        dsimp only [f]
        rw [indicator_of_mem hmem2, smul_eq_mul, indicator_of_mem hmem, hnorm,
          ← Real.rpow_natCast s (m - 1), ← Real.rpow_add hs, Nat.cast_sub hm, Nat.cast_one,
          show (m : ℝ) - 1 + -((m : ℝ) + 1) = -2 by ring]
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
      max_eq_right hR.le, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
    norm_num; rw [Real.rpow_neg_one]
  rw [← integral_indicator measurableSet_ball.compl]
  change ∫ r : E, f r = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi f hf_int,
    show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
  simp_rw [hinner, integral_const, smul_eq_mul]

private lemma integral_annulus_rpow_neg_dim (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 1 < 2 * L) :
    (∫ r in ball (0 : EuclideanSpace ℝ (Fin m)) (2 * L) \
        closedBall (0 : EuclideanSpace ℝ (Fin m)) 1, ‖r‖ ^ (-(m : ℝ))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ) * Real.log (2 * L) := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  let f : E → ℝ := (closedBall (0 : E) 1)ᶜ.indicator (fun r ↦ ‖r‖ ^ (-(m : ℝ)))
  have hf_meas : Measurable f :=
    (measurable_norm.pow_const (-(m : ℝ))).indicator measurableSet_closedBall.compl
  have hf_int : IntegrableOn f (ball 0 (2 * L)) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := isBounded_ball.measure_lt_top.ne)
      (hC := eNorm_ne_top)).mono' (hf_meas.aestronglyMeasurable.restrict)
      (ae_restrict_mem measurableSet_ball |>.mono fun r _ ↦ ?_)
    dsimp only [f]
    by_cases hr : r ∈ (closedBall (0 : E) 1)ᶜ
    · have hr1 : 1 ≤ ‖r‖ :=
        (show 1 < ‖r‖ by simpa [mem_closedBall_zero_iff, not_le] using hr).le
      rw [Real.norm_eq_abs, indicator_of_mem hr, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg r) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr (Nat.cast_nonneg m))
    · simp [hr]
  have hinner (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) (2 * L)) :
      (∫ θ : Metric.sphere (0 : E) 1, f (s • (θ : E)) ∂(volume : Measure E).toSphere) =
        ((volume : Measure E).toSphere.real univ) * (if 1 < s then s ^ (-(m : ℝ)) else 0) := by
    have hconst : (fun θ : Metric.sphere (0 : E) 1 ↦ f (s • (θ : E))) =
        fun _ ↦ if 1 < s then s ^ (-(m : ℝ)) else 0 := funext fun θ ↦ by
      have hnorm : ‖s • (θ : E)‖ = s := by
        rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
      dsimp only [f]
      split_ifs with hs1
      · have hmem : s • (θ : E) ∈ (closedBall (0 : E) 1)ᶜ := by simpa [hnorm] using hs1
        rw [indicator_of_mem hmem, hnorm]
      · have hnot : s • (θ : E) ∉ (closedBall (0 : E) 1)ᶜ := by simpa [hnorm] using hs1
        rw [indicator_of_notMem hnot]
    rw [hconst, integral_const, smul_eq_mul, Measure.real]
  have hset_eq : (∫ r in ball (0 : E) (2 * L) \ closedBall (0 : E) 1, ‖r‖ ^ (-(m : ℝ))) =
      ∫ r in ball (0 : E) (2 * L), f r := by
    rw [sdiff_eq, ← setIntegral_indicator measurableSet_closedBall.compl]
  rw [hset_eq, TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_int,
    show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
  have hcongr : (∫ s in Ioo (0 : ℝ) (2 * L), s ^ (m - 1) •
        ∫ θ : Metric.sphere (0 : E) 1, f (s • (θ : E)) ∂(volume : Measure E).toSphere) =
      ((volume : Measure E).toSphere.real univ) *
        ∫ s in Ioo (0 : ℝ) (2 * L), (Ioc 1 (2 * L)).indicator (fun s : ℝ ↦ s⁻¹) s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [smul_eq_mul, hinner s hs]
    split_ifs with hs1
    · have hmem : s ∈ Ioc 1 (2 * L) := ⟨hs1, hs.2.le⟩
      rw [indicator_of_mem hmem, mul_left_comm, ← Real.rpow_natCast s (m - 1),
        ← Real.rpow_add hs.1, Nat.cast_sub hm, Nat.cast_one,
        show (m : ℝ) - 1 + -(m : ℝ) = -1 by ring, Real.rpow_neg_one]
    · have hnot : s ∉ Ioc 1 (2 * L) := fun h ↦ hs1 h.1
      rw [indicator_of_notMem hnot, mul_zero, mul_zero]
  have hinv_int : (∫ s in Ioo (0 : ℝ) (2 * L), (Ioc 1 (2 * L)).indicator (fun s : ℝ ↦ s⁻¹) s) =
      Real.log (2 * L) := by
    rw [setIntegral_indicator measurableSet_Ioc,
      show Ioo (0 : ℝ) (2 * L) ∩ Ioc 1 (2 * L) = Ioo 1 (2 * L) by
        ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioc]
        exact ⟨fun ⟨⟨_, hb⟩, hc, _⟩ ↦ ⟨hc, hb⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1, h2.le⟩⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le,
      integral_inv (Set.notMem_uIcc_of_lt zero_lt_one (by linarith))]
    simp
  rw [hcongr, hinv_int]

private lemma integral_ball_rpow_two_sub_dim (m : ℕ) (hm : 1 ≤ m) {L : ℝ} (hL : 0 < L) :
    (∫ r in ball (0 : EuclideanSpace ℝ (Fin m)) (2 * L), ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) =
      ((volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ) * (2 * L ^ 2) := by
  let E := EuclideanSpace ℝ (Fin m)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hIoo_int : IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) • (s ^ ((2 : ℝ) - (m : ℝ))))
      (Ioo 0 (2 * L)) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s) (Icc 0 (2 * L)) := continuousOn_id
    refine hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun s hs ↦ ?_) measurableSet_Ioo
    rw [smul_eq_mul, ← Real.rpow_natCast s (m - 1), ← Real.rpow_add hs.1, Nat.cast_sub hm,
      Nat.cast_one, show (m : ℝ) - 1 + (2 - (m : ℝ)) = 1 by ring, Real.rpow_one]
  have hf_int : IntegrableOn (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) (ball 0 (2 * L)) := by
    rw [show (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) = fun r ↦ ‖r - 0‖ ^ ((2 : ℝ) - (m : ℝ))
        from funext fun r ↦ by rw [sub_zero],
      TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := (0 : E)) (r := 2 * L)
        (f := fun s : ℝ ↦ s ^ ((2 : ℝ) - (m : ℝ))),
      show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
    exact hIoo_int
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hf_int,
    show Module.finrank ℝ E - 1 = m - 1 by simp [E]]
  have hcongr : (∫ s in Ioo (0 : ℝ) (2 * L), s ^ (m - 1) •
        ∫ θ : Metric.sphere (0 : E) 1, ‖s • (θ : E)‖ ^ ((2 : ℝ) - (m : ℝ))
          ∂(volume : Measure E).toSphere) =
      ((volume : Measure E).toSphere.real univ) * ∫ s in Ioo (0 : ℝ) (2 * L), s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hconst : (fun θ : Metric.sphere (0 : E) 1 ↦ ‖s • (θ : E)‖ ^ ((2 : ℝ) - (m : ℝ))) =
        fun _ ↦ s ^ ((2 : ℝ) - (m : ℝ)) := funext fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    rw [hconst, integral_const, smul_eq_mul, smul_eq_mul, Measure.real,
      ← mul_assoc, mul_comm (s ^ (m - 1)), mul_assoc, ← Real.rpow_natCast s (m - 1),
      ← Real.rpow_add hs.1, Nat.cast_sub hm, Nat.cast_one,
      show (m : ℝ) - 1 + (2 - (m : ℝ)) = 1 by ring, Real.rpow_one]
  have hid_int : (∫ s in Ioo (0 : ℝ) (2 * L), s) = 2 * L ^ 2 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      integral_id]
    ring
  rw [hcongr, hid_int]

/-- **Class II logarithmic variance scaling (`η = 0`, `eq:log_scal_L`, Eq. (17) at
`main.tex:415`, `supp.tex:1427-1448, 1466`)**: for `2 ≤ d` and `0 < β`,
`(L ^ (d - 2) * log (L / β))⁻¹ * Var(J; B_L)` converges to
`v_{B_1} * c_{d - 1} * ω_{d - 2} * (-A(d, 0))` as `L → ∞`. -/
theorem interfaceFluxVariance_classII_tendsto (d : ℕ) (hd : 2 ≤ d) (lam V β : ℝ) (hβ : 0 < β) :
    Tendsto (fun L : ℝ ↦
        (L ^ ((d : ℝ) - 2) * Real.log (L / β))⁻¹ *
          interfaceFluxVariance (regularizedInterfaceCorrIntegral lam V 0 β)
            (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) L))
      atTop
      (𝓝 ((volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
        torquatoLinearCoeff (d - 1) *
        ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ) *
        (-regularizedInterfaceCorrAsymptCoeff d lam V 0))) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let m := d - 1
  have hm : 1 ≤ m := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E]; omega)
  have hηd : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let C : E → ℝ := regularizedInterfaceCorrIntegral lam V 0 β
  let A : ℝ := regularizedInterfaceCorrAsymptCoeff d lam V 0
  let c : ℝ := torquatoLinearCoeff m
  let ω : ℝ := (volume : Measure E).toSphere.real univ
  let v₁ : ℝ := (volume (ball (0 : E) 1)).toReal
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]; rw [torquatoLinearCoeff_def]; positivity
  have hC_int : Integrable C volume :=
    regularizedInterfaceCorrIntegral_integrable d hd lam V 0 β (by norm_num) (by norm_num) hβ
  have hC_zero : (∫ r : E, C r) = 0 := by
    rw [integral_regularizedInterfaceCorrIntegral_eq d hd lam V 0 β (by norm_num) (by norm_num) hβ]
    simp
  obtain ⟨⟨_, _, _⟩, ⟨M₁, hM₁, hC_far⟩⟩ :=
    regularizedInterfaceCorrExact_bounds d hd lam V 0 β hηd hβ
  obtain ⟨K₁, hK₁, hC_diff⟩ :=
    regularizedInterfaceCorrExact_one_rpow_isBigO_sub d hd lam V 0 β hηd hβ
  obtain ⟨K₂, hK₂, hγ_rem⟩ := torquatoBallOverlap_linear_remainder hm
  let f : ℝ → E → ℝ := fun L r ↦ (-C r) * (L * (1 - torquatoBallOverlap m L r))
  have hf_int (L : ℝ) (hL : 0 < L) : Integrable (f L) volume := by
    refine (hC_int.abs.const_mul L).mono' ((continuous_regularizedInterfaceCorrIntegral d hd lam V 0
      β hηd hβ).neg.mul (continuous_const.mul (continuous_const.sub
      (continuous_torquatoBallOverlap m L)))).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    have hb := torquatoBallOverlap_one_sub_le hm hL r
    have hb1 : 1 - torquatoBallOverlap m L r ≤ 1 := by linarith [torquatoBallOverlap_nonneg m L r]
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos hL, abs_of_nonneg hb.1]
    calc |C r| * (L * (1 - torquatoBallOverlap m L r))
        ≤ |C r| * (L * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb1 hL.le)
          (abs_nonneg _)
      _ = L * |C r| := by ring
  have hrew : (fun L : ℝ ↦ (L ^ ((d : ℝ) - 2) * Real.log (L / β))⁻¹ *
        interfaceFluxVariance C (ball 0 L)) =ᶠ[atTop]
      fun L : ℝ ↦ v₁ * ((Real.log (L / β))⁻¹ * ∫ r : E, f L r) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L (hL : 0 < L)
    have hvar := (interfaceFluxVariance_eq_mul_torquatoBallOverlap hm hL
      (integrableOn_regularizedInterfaceCorrIntegral_ball d hd lam V 0 β (2 * L) hηd hβ)).1
    have hsub_int : Integrable (fun r : E ↦ C r * (1 - torquatoBallOverlap m L r)) volume := by
      have := (hf_int L hL).neg.div_const L
      refine this.congr (ae_of_all _ fun r ↦ ?_)
      change -(f L r) / L = C r * (1 - torquatoBallOverlap m L r)
      dsimp only [f]; field_simp [hL.ne']
    have hsplit : (∫ r : E, C r * torquatoBallOverlap m L r) =
        - ∫ r : E, C r * (1 - torquatoBallOverlap m L r) := by
      rw [show (fun r : E ↦ C r * torquatoBallOverlap m L r) =
          fun r ↦ C r - C r * (1 - torquatoBallOverlap m L r) from funext fun r ↦ by ring,
        integral_sub hC_int hsub_int, hC_zero, zero_sub]
    have hpow : (L ^ ((d : ℝ) - 2))⁻¹ * L ^ m = L := by
      rw [← Real.rpow_neg hL.le, ← Real.rpow_natCast L m, ← Real.rpow_add hL,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one,
        show -((d : ℝ) - 2) + ((d : ℝ) - 1) = 1 by ring, Real.rpow_one]
    rw [hvar, volume_ball_fin_eq m hm hL.le, hsplit, mul_inv]
    calc ((L ^ ((d : ℝ) - 2))⁻¹ * (Real.log (L / β))⁻¹) *
          (L ^ m * v₁ * -∫ r : E, C r * (1 - torquatoBallOverlap m L r))
        = v₁ * ((Real.log (L / β))⁻¹ * -(((L ^ ((d : ℝ) - 2))⁻¹ * L ^ m) *
            ∫ r : E, C r * (1 - torquatoBallOverlap m L r))) := by ring
      _ = v₁ * ((Real.log (L / β))⁻¹ * ∫ r : E, f L r) := by
          rw [hpow, ← integral_const_mul, ← integral_neg,
            show (fun r : E ↦ -(L * (C r * (1 - torquatoBallOverlap m L r)))) = f L from
              funext fun r ↦ by dsimp only [f]; ring]
  let B₁ : Set E := closedBall (0 : E) 1
  have hB_bound : ∀ L : ℝ, 0 < L → |∫ r in B₁, f L r| ≤ c * ∫ r : E, |C r| := fun L hL ↦ by
    refine (abs_integral_le_integral_abs).trans ?_
    have hint_B : IntegrableOn (fun r : E ↦ c * |C r|) B₁ :=
      (hC_int.abs.const_mul c).integrableOn
    calc ∫ r in B₁, ‖f L r‖
        ≤ ∫ r in B₁, c * |C r| := by
          refine setIntegral_mono_on ((hf_int L hL).norm.integrableOn) hint_B
            measurableSet_closedBall fun r hr ↦ ?_
          have hr1 : ‖r‖ ≤ 1 := by simpa [B₁, mem_closedBall_zero_iff] using hr
          have hb := torquatoBallOverlap_one_sub_le hm hL r
          have hle : L * (1 - torquatoBallOverlap m L r) ≤ c := by
            calc L * (1 - torquatoBallOverlap m L r) ≤ L * (c * (‖r‖ / L)) :=
                  mul_le_mul_of_nonneg_left hb.2 hL.le
              _ = c * ‖r‖ := by field_simp [hL.ne']
              _ ≤ c * 1 := mul_le_mul_of_nonneg_left hr1 hc_nonneg
              _ = c := mul_one c
          dsimp only [f]
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_mul, abs_of_pos hL, abs_of_nonneg hb.1]
          exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ ≤ ∫ r : E, c * |C r| := setIntegral_le_integral (hC_int.abs.const_mul c)
          (ae_of_all _ fun r ↦ mul_nonneg hc_nonneg (abs_nonneg _))
      _ = c * ∫ r : E, |C r| := integral_const_mul _ _
  have hm1 : (d : ℝ) = (m : ℝ) + 1 := by
    dsimp [m]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
  have hCompl1_int : IntegrableOn (fun r : E ↦ ‖r‖ ^ (-((m : ℝ) + 1))) (ball (0 : E) 1)ᶜ := by
    let g : E → ℝ := (ball (0 : E) 1)ᶜ.indicator (fun r ↦ ‖r‖ ^ (-((m : ℝ) + 1)))
    have hg : Integrable g volume := integrable_of_norm_bounds hm (q := 0) (p := (m : ℝ) + 1)
      one_pos zero_le_one zero_le_one (by positivity) (by linarith)
      ((measurable_norm.pow_const (-((m : ℝ) + 1))).indicator
        measurableSet_ball.compl).aestronglyMeasurable
      (fun x _ hx ↦ by
        have hnot : x ∉ (ball (0 : E) 1)ᶜ := fun h ↦ h (mem_ball_zero_iff.mpr hx)
        simp [g, hnot])
      (fun x hx ↦ by
        have hmem : x ∈ (ball (0 : E) 1)ᶜ := by simpa [mem_ball_zero_iff] using hx
        dsimp only [g]
        rw [indicator_of_mem hmem, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul])
    exact (integrable_indicator_iff measurableSet_ball.compl).mp hg
  have hOut_bound : ∀ L : ℝ, 1 < 2 * L →
      |∫ r in (ball (0 : E) (2 * L))ᶜ, f L r| ≤ M₁ * ω / 2 := fun L hL1 ↦ by
    have hL : 0 < L := by linarith
    have h2L : 0 < 2 * L := by linarith
    have hdom_int : IntegrableOn (fun r : E ↦ L * M₁ * ‖r‖ ^ (-((m : ℝ) + 1)))
        (ball (0 : E) (2 * L))ᶜ := by
      have hsub : (ball (0 : E) (2 * L))ᶜ ⊆ (ball (0 : E) 1)ᶜ :=
        compl_subset_compl.mpr (Metric.ball_subset_ball hL1.le)
      exact (hCompl1_int.mono_set hsub).const_mul (L * M₁)
    refine (abs_integral_le_integral_abs).trans ?_
    calc ∫ r in (ball (0 : E) (2 * L))ᶜ, ‖f L r‖
        ≤ ∫ r in (ball (0 : E) (2 * L))ᶜ, L * M₁ * ‖r‖ ^ (-((m : ℝ) + 1)) := by
          refine setIntegral_mono_on ((hf_int L hL).norm.integrableOn) hdom_int
            measurableSet_ball.compl fun r hr ↦ ?_
          have hr2L : 2 * L ≤ ‖r‖ := by simpa [mem_ball_zero_iff, not_lt] using hr
          have hrpos : 0 < ‖r‖ := lt_of_lt_of_le h2L hr2L
          have hγ0 : torquatoBallOverlap m L r = 0 :=
            torquatoBallOverlap_eq_zero_of_two_mul_le m hr2L
          have hC_bd : |C r| ≤ M₁ * ‖r‖ ^ (-((m : ℝ) + 1)) := by
            dsimp only [C]
            rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V 0 β hηd hβ r,
              show -((m : ℝ) + 1) = (0 : ℝ) - (d : ℝ) by rw [hm1]; ring]
            exact hC_far ‖r‖ hrpos
          dsimp only [f]
          rw [hγ0, sub_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hL,
            mul_comm |C r| L]
          calc L * |C r| ≤ L * (M₁ * ‖r‖ ^ (-((m : ℝ) + 1))) :=
                mul_le_mul_of_nonneg_left hC_bd hL.le
            _ = L * M₁ * ‖r‖ ^ (-((m : ℝ) + 1)) := by ring
      _ = L * M₁ * ∫ r in (ball (0 : E) (2 * L))ᶜ, ‖r‖ ^ (-((m : ℝ) + 1)) :=
          integral_const_mul _ _
      _ = L * M₁ * (ω * (2 * L)⁻¹) := by
          rw [integral_compl_ball_rpow_neg_dim m hm h2L]
      _ = M₁ * ω / 2 := by field_simp [hL.ne']
  let M_B : ℝ := c * ∫ r : E, |C r|
  let M_Out : ℝ := M₁ * ω / 2
  let M_A1 : ℝ := K₁ * c * ω
  let M_A2 : ℝ := 2 * |A| * K₂ * ω
  have hAnn_err : ∀ L : ℝ, 1 < 2 * L →
      |(∫ r in ball (0 : E) (2 * L) \ B₁, f L r) -
        (-A * c * ω * Real.log (2 * L))| ≤ M_A1 + M_A2 := fun L hL1 ↦ by
    have hL : 0 < L := by linarith
    let A_L : Set E := ball (0 : E) (2 * L) \ B₁
    have hA_meas : MeasurableSet A_L := measurableSet_ball.diff measurableSet_closedBall
    let mainF : E → ℝ := fun r ↦ (-A * c) * ‖r‖ ^ (-(m : ℝ))
    let errA : E → ℝ := fun r ↦
      (A * ‖r‖ ^ (-(d : ℝ)) - C r) * (L * (1 - torquatoBallOverlap m L r))
    let errB : E → ℝ := fun r ↦
      (-A * ‖r‖ ^ (-(d : ℝ))) * (L * (1 - torquatoBallOverlap m L r) - c * ‖r‖)
    have hmain_int : IntegrableOn mainF A_L := by
      have hmain_meas : AEStronglyMeasurable mainF (volume.restrict A_L) := by
        have hcont : ContinuousOn mainF A_L :=
          continuousOn_const.mul (ContinuousOn.rpow_const continuous_norm.continuousOn fun r hr ↦
            by
              have hr1 : 1 < ‖r‖ := by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2
              exact Or.inl (ne_of_gt (lt_trans zero_lt_one hr1)))
        exact hcont.aestronglyMeasurable hA_meas
      refine (integrableOn_const (C := |A * c|) (hs := (measure_mono sdiff_subset |>.trans_lt
        isBounded_ball.measure_lt_top).ne) (hC := eNorm_ne_top)).mono' hmain_meas
        (ae_restrict_mem hA_meas |>.mono fun r hr ↦ ?_)
      have hr1 : 1 ≤ ‖r‖ :=
        (show 1 < ‖r‖ by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2).le
      dsimp only [mainF]
      rw [Real.norm_eq_abs, abs_mul, show |-A * c| = |A * c| by rw [neg_mul, abs_neg],
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg r) _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.rpow_le_one_of_one_le_of_nonpos hr1 (neg_nonpos.mpr (Nat.cast_nonneg m)))
    have herrB_int : IntegrableOn errB A_L := by
      have hdom : IntegrableOn (fun r : E ↦ (|A| * K₂ * L ^ (-2 : ℝ)) *
          ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) (ball (0 : E) (2 * L)) := by
        have hIoo : IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) • (s ^ ((2 : ℝ) - (m : ℝ))))
            (Ioo 0 (2 * L)) := by
          have hcont : ContinuousOn (fun s : ℝ ↦ s) (Icc 0 (2 * L)) := continuousOn_id
          refine hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
            (fun s hs ↦ ?_) measurableSet_Ioo
          rw [smul_eq_mul, ← Real.rpow_natCast s (m - 1), ← Real.rpow_add hs.1, Nat.cast_sub hm,
            Nat.cast_one, show (m : ℝ) - 1 + (2 - (m : ℝ)) = 1 by ring, Real.rpow_one]
        have hf0 : IntegrableOn (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) (ball 0 (2 * L)) := by
          rw [show (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) = fun r ↦ ‖r - 0‖ ^ ((2 : ℝ) - (m : ℝ))
              from funext fun r ↦ by rw [sub_zero],
            TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := (0 : E))
              (r := 2 * L) (f := fun s : ℝ ↦ s ^ ((2 : ℝ) - (m : ℝ))),
            show Module.finrank ℝ E - 1 = m - 1 by simp [E, m]]
          exact hIoo
        exact hf0.const_mul _
      have herrB_meas : AEStronglyMeasurable errB (volume.restrict A_L) := by
        have hcont : ContinuousOn errB A_L := by
          refine (continuousOn_const.mul (ContinuousOn.rpow_const continuous_norm.continuousOn
            fun r hr ↦ Or.inl ?_)).mul ((continuous_const.mul (continuous_const.sub
            (continuous_torquatoBallOverlap m L))).sub
            (continuous_const.mul continuous_norm)).continuousOn
          have hr1 : 1 < ‖r‖ := by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2
          exact ne_of_gt (lt_trans zero_lt_one hr1)
        exact hcont.aestronglyMeasurable hA_meas
      refine (hdom.mono_set sdiff_subset).mono' herrB_meas
        (ae_restrict_mem hA_meas |>.mono fun r hr ↦ ?_)
      have hr1 : 1 < ‖r‖ := by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2
      have hrpos : 0 < ‖r‖ := by linarith
      have hrem := hγ_rem L hL r
      have hid : |L * (1 - torquatoBallOverlap m L r) - c * ‖r‖| ≤
          K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ) := by
        have hid_eq : L * (1 - torquatoBallOverlap m L r) - c * ‖r‖ =
            L * (1 - torquatoBallOverlap m L r - c * (‖r‖ / L)) := by field_simp [hL.ne']
        rw [hid_eq, abs_mul, abs_of_pos hL]
        calc L * |1 - torquatoBallOverlap m L r - c * (‖r‖ / L)|
            ≤ L * (K₂ * (‖r‖ / L) ^ 3) := mul_le_mul_of_nonneg_left hrem hL.le
          _ = K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ) := by
              rw [Real.rpow_neg hL.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
              field_simp [hL.ne']
      dsimp only [errB]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg hrpos.le _)]
      calc |A| * ‖r‖ ^ (-(d : ℝ)) * |L * (1 - torquatoBallOverlap m L r) - c * ‖r‖|
          ≤ |A| * ‖r‖ ^ (-(d : ℝ)) * (K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ)) :=
            mul_le_mul_of_nonneg_left hid (by positivity)
        _ = (|A| * K₂ * L ^ (-2 : ℝ)) * (‖r‖ ^ (-(d : ℝ)) * ‖r‖ ^ (3 : ℝ)) := by ring
        _ = (|A| * K₂ * L ^ (-2 : ℝ)) * ‖r‖ ^ ((2 : ℝ) - (m : ℝ)) := by
            rw [← Real.rpow_add hrpos, hm1]; congr 2; ring
    have herrA_eq : ∀ r ∈ A_L, errA r = f L r - mainF r - errB r := fun r hr ↦ by
      have hr1 : 1 < ‖r‖ := by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2
      have hrpos : 0 < ‖r‖ := by linarith
      have hpow : ‖r‖ ^ (-(d : ℝ)) * ‖r‖ = ‖r‖ ^ (-(m : ℝ)) := by
        nth_rw 2 [← Real.rpow_one ‖r‖]; rw [← Real.rpow_add hrpos, hm1]; congr 1; ring
      dsimp only [errA, f, mainF, errB]
      calc (A * ‖r‖ ^ (-(d : ℝ)) - C r) * (L * (1 - torquatoBallOverlap m L r))
          = (-C r) * (L * (1 - torquatoBallOverlap m L r)) +
              (A * ‖r‖ ^ (-(d : ℝ))) * (c * ‖r‖) -
              (-A * ‖r‖ ^ (-(d : ℝ))) * (L * (1 - torquatoBallOverlap m L r) - c * ‖r‖) := by ring
        _ = (-C r) * (L * (1 - torquatoBallOverlap m L r)) -
              (-A * c) * ‖r‖ ^ (-(m : ℝ)) -
              (-A * ‖r‖ ^ (-(d : ℝ))) * (L * (1 - torquatoBallOverlap m L r) - c * ‖r‖) := by
            rw [show (A * ‖r‖ ^ (-(d : ℝ))) * (c * ‖r‖) =
              -((-A * c) * (‖r‖ ^ (-(d : ℝ)) * ‖r‖)) by ring, hpow]; ring
    have herrA_int : IntegrableOn errA A_L := by
      have hfA : IntegrableOn (fun r : E ↦ f L r - mainF r - errB r) A_L :=
        ((hf_int L hL).integrableOn.sub hmain_int).sub herrB_int
      exact hfA.congr_fun (fun r hr ↦ (herrA_eq r hr).symm) hA_meas
    have hsplit_A : ∫ r in A_L, f L r =
        (∫ r in A_L, mainF r) + (∫ r in A_L, errA r) + ∫ r in A_L, errB r := by
      have hsub_eq : ∫ r in A_L, (mainF r + errA r + errB r) = ∫ r in A_L, f L r :=
        setIntegral_congr_fun hA_meas fun r hr ↦ by rw [herrA_eq r hr]; ring
      rw [← hsub_eq, integral_add (f := fun r ↦ mainF r + errA r) (g := errB)
        (hmain_int.add herrA_int) herrB_int, integral_add hmain_int herrA_int]
    have hmain_val : ∫ r in A_L, mainF r = -A * c * ω * Real.log (2 * L) := by
      dsimp only [mainF]
      rw [integral_const_mul, integral_annulus_rpow_neg_dim m hm hL1]
      ring
    have herrA_bd : |∫ r in A_L, errA r| ≤ M_A1 := by
      have hA_sub : A_L ⊆ (ball (0 : E) 1)ᶜ := fun r hr hmem ↦
        hr.2 (ball_subset_closedBall hmem)
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ r in A_L, ‖errA r‖
          ≤ ∫ r in A_L, (K₁ * c) * ‖r‖ ^ (-((m : ℝ) + 1)) := by
            refine setIntegral_mono_on herrA_int.norm ((hCompl1_int.mono_set hA_sub).const_mul _)
              hA_meas fun r hr ↦ ?_
            have hr1 : 1 ≤ ‖r‖ :=
              (show 1 < ‖r‖ by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2).le
            have hrpos : 0 < ‖r‖ := by linarith
            have hd_diff : |A * ‖r‖ ^ (-(d : ℝ)) - C r| ≤ K₁ * ‖r‖ ^ (-(d : ℝ) - 1) := by
              have hd_diff0 := hC_diff ‖r‖ hr1
              rw [zero_sub] at hd_diff0
              rw [abs_sub_comm]; dsimp only [C, A]
              rw [regularizedInterfaceCorrIntegral_eq_exact_all d hd lam V 0 β hηd hβ r]
              exact hd_diff0
            have hb := torquatoBallOverlap_one_sub_le hm hL r
            have hL_bd : L * (1 - torquatoBallOverlap m L r) ≤ c * ‖r‖ := by
              calc L * (1 - torquatoBallOverlap m L r) ≤ L * (c * (‖r‖ / L)) :=
                    mul_le_mul_of_nonneg_left hb.2 hL.le
                _ = c * ‖r‖ := by field_simp [hL.ne']
            dsimp only [errA]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hL.le hb.1)]
            calc |A * ‖r‖ ^ (-(d : ℝ)) - C r| * (L * (1 - torquatoBallOverlap m L r))
                ≤ (K₁ * ‖r‖ ^ (-(d : ℝ) - 1)) * (c * ‖r‖) :=
                  mul_le_mul hd_diff hL_bd (mul_nonneg hL.le hb.1) (by positivity)
              _ = (K₁ * c) * (‖r‖ ^ (-(d : ℝ) - 1) * ‖r‖) := by ring
              _ = (K₁ * c) * ‖r‖ ^ (-((m : ℝ) + 1)) := by
                  nth_rw 2 [← Real.rpow_one ‖r‖]; rw [← Real.rpow_add hrpos, hm1]
                  congr 2; ring
        _ ≤ ∫ r in (ball (0 : E) 1)ᶜ, (K₁ * c) * ‖r‖ ^ (-((m : ℝ) + 1)) :=
            setIntegral_mono_set (hCompl1_int.const_mul _)
              (ae_of_all _ fun r ↦ mul_nonneg (by positivity)
                (Real.rpow_nonneg (norm_nonneg r) _)) (ae_of_all _ fun _ hr ↦ hA_sub hr)
        _ = M_A1 := by
            rw [integral_const_mul, integral_compl_ball_rpow_neg_dim m hm one_pos, inv_one,
              mul_one]
    have herrB_bd : |∫ r in A_L, errB r| ≤ M_A2 := by
      have hIoo : IntegrableOn (fun s : ℝ ↦ s ^ (m - 1) • (s ^ ((2 : ℝ) - (m : ℝ))))
          (Ioo 0 (2 * L)) := by
        have hcont : ContinuousOn (fun s : ℝ ↦ s) (Icc 0 (2 * L)) := continuousOn_id
        refine hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self |>.congr_fun
          (fun s hs ↦ ?_) measurableSet_Ioo
        rw [smul_eq_mul, ← Real.rpow_natCast s (m - 1), ← Real.rpow_add hs.1, Nat.cast_sub hm,
          Nat.cast_one, show (m : ℝ) - 1 + (2 - (m : ℝ)) = 1 by ring, Real.rpow_one]
      have hf0 : IntegrableOn (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) (ball 0 (2 * L)) := by
        rw [show (fun r : E ↦ ‖r‖ ^ ((2 : ℝ) - (m : ℝ))) = fun r ↦ ‖r - 0‖ ^ ((2 : ℝ) - (m : ℝ))
            from funext fun r ↦ by rw [sub_zero],
          TauCeti.integrableOn_fun_norm_sub_addHaar (μ := volume) (c := (0 : E))
            (r := 2 * L) (f := fun s : ℝ ↦ s ^ ((2 : ℝ) - (m : ℝ))),
          show Module.finrank ℝ E - 1 = m - 1 by simp [E, m]]
        exact hIoo
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ r in A_L, ‖errB r‖
          ≤ ∫ r in A_L, (|A| * K₂ * L ^ (-2 : ℝ)) * ‖r‖ ^ ((2 : ℝ) - (m : ℝ)) := by
            refine setIntegral_mono_on herrB_int.norm ((hf0.mono_set sdiff_subset).const_mul _)
              hA_meas fun r hr ↦ ?_
            have hr1 : 1 < ‖r‖ := by simpa [B₁, mem_closedBall_zero_iff, not_le] using hr.2
            have hrpos : 0 < ‖r‖ := by linarith
            have hrem := hγ_rem L hL r
            have hid : |L * (1 - torquatoBallOverlap m L r) - c * ‖r‖| ≤
                K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ) := by
              have hid_eq : L * (1 - torquatoBallOverlap m L r) - c * ‖r‖ =
                  L * (1 - torquatoBallOverlap m L r - c * (‖r‖ / L)) := by field_simp [hL.ne']
              rw [hid_eq, abs_mul, abs_of_pos hL]
              calc L * |1 - torquatoBallOverlap m L r - c * (‖r‖ / L)|
                  ≤ L * (K₂ * (‖r‖ / L) ^ 3) := mul_le_mul_of_nonneg_left hrem hL.le
                _ = K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ) := by
                    rw [Real.rpow_neg hL.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                      Real.rpow_natCast]
                    field_simp [hL.ne']
            dsimp only [errB]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
              abs_of_nonneg (Real.rpow_nonneg hrpos.le _)]
            calc |A| * ‖r‖ ^ (-(d : ℝ)) * |L * (1 - torquatoBallOverlap m L r) - c * ‖r‖|
                ≤ |A| * ‖r‖ ^ (-(d : ℝ)) * (K₂ * L ^ (-2 : ℝ) * ‖r‖ ^ (3 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hid (by positivity)
              _ = (|A| * K₂ * L ^ (-2 : ℝ)) * (‖r‖ ^ (-(d : ℝ)) * ‖r‖ ^ (3 : ℝ)) := by ring
              _ = (|A| * K₂ * L ^ (-2 : ℝ)) * ‖r‖ ^ ((2 : ℝ) - (m : ℝ)) := by
                  rw [← Real.rpow_add hrpos, hm1]; congr 2; ring
        _ ≤ ∫ r in ball (0 : E) (2 * L), (|A| * K₂ * L ^ (-2 : ℝ)) * ‖r‖ ^ ((2 : ℝ) - (m : ℝ)) :=
            setIntegral_mono_set (hf0.const_mul _)
              (ae_of_all _ fun r ↦ mul_nonneg (by positivity)
                (Real.rpow_nonneg (norm_nonneg r) _))
              (ae_of_all _ fun _ hr ↦ sdiff_subset hr)
        _ = (|A| * K₂ * L ^ (-2 : ℝ)) * (ω * (2 * L ^ 2)) := by
            rw [integral_const_mul, integral_ball_rpow_two_sub_dim m hm hL]
        _ = M_A2 := by
            rw [Real.rpow_neg hL.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            dsimp [M_A2]; field_simp [hL.ne']
    change |(∫ r in A_L, f L r) - (-A * c * ω * Real.log (2 * L))| ≤ M_A1 + M_A2
    rw [hsplit_A, hmain_val, add_assoc, add_sub_cancel_left]
    exact (abs_add_le _ _).trans (add_le_add herrA_bd herrB_bd)
  have hL_full : ∀ L : ℝ, max 1 β < L →
      |((Real.log (L / β))⁻¹ * ∫ r : E, f L r) - (-A * c * ω)| ≤
        (M_B + M_Out + M_A1 + M_A2) / Real.log (L / β) +
          |A * c * ω| * |Real.log (2 * L) / Real.log (L / β) - 1| := fun L hL_gt ↦ by
    have hL1 : 1 < L := (le_max_left 1 β).trans_lt hL_gt
    have hLβ : β < L := (le_max_right 1 β).trans_lt hL_gt
    have hL : 0 < L := by linarith
    have h2L : 1 < 2 * L := by linarith
    have hlog_pos : 0 < Real.log (L / β) := Real.log_pos ((one_lt_div hβ).mpr hLβ)
    have hB_sub : B₁ ⊆ ball (0 : E) (2 * L) := closedBall_subset_ball (by linarith)
    have hsplit1 : (∫ r : E, f L r) =
        (∫ r in ball (0 : E) (2 * L), f L r) + ∫ r in (ball (0 : E) (2 * L))ᶜ, f L r :=
      (integral_add_compl measurableSet_ball (hf_int L hL)).symm
    have hsplit2 : (∫ r in ball (0 : E) (2 * L), f L r) =
        (∫ r in ball (0 : E) (2 * L) \ B₁, f L r) + ∫ r in B₁, f L r := by
      rw [setIntegral_sdiff measurableSet_closedBall (hf_int L hL).integrableOn hB_sub]
      ring
    have hI_diff : |(∫ r : E, f L r) - (-A * c * ω * Real.log (2 * L))| ≤
        M_B + M_Out + M_A1 + M_A2 := by
      have hid : (∫ r : E, f L r) - (-A * c * ω * Real.log (2 * L)) =
          (∫ r in B₁, f L r) + (∫ r in (ball (0 : E) (2 * L))ᶜ, f L r) +
            ((∫ r in ball (0 : E) (2 * L) \ B₁, f L r) - (-A * c * ω * Real.log (2 * L))) := by
        rw [hsplit1, hsplit2]; ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add (hB_bound L hL) (hOut_bound L h2L))) (hAnn_err L h2L) |>.trans_eq (by ring))
    have hid2 : ((Real.log (L / β))⁻¹ * ∫ r : E, f L r) - (-A * c * ω) =
        (Real.log (L / β))⁻¹ * ((∫ r : E, f L r) - (-A * c * ω * Real.log (2 * L))) +
          (-A * c * ω) * (Real.log (2 * L) / Real.log (L / β) - 1) := by
      field_simp [hlog_pos.ne']; ring
    rw [hid2]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos (inv_pos.mpr hlog_pos), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hI_diff hlog_pos.le
    · rw [abs_mul, show |-A * c * ω| = |A * c * ω| by rw [neg_mul, neg_mul, abs_neg], mul_assoc]
  have hlog_div : Tendsto (fun L : ℝ ↦ Real.log (2 * L) / Real.log (L / β)) atTop (𝓝 1) := by
    have hlog_top : Tendsto (fun L : ℝ ↦ Real.log L) atTop atTop := tendsto_log_atTop
    have h1 : Tendsto (fun L : ℝ ↦ (Real.log 2 / Real.log L + 1) /
        (1 - Real.log β / Real.log L)) atTop (𝓝 ((0 + 1) / (1 - 0))) :=
      ((tendsto_const_nhds.div_atTop hlog_top).add_const 1).div
        (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlog_top)) (by norm_num)
    simp only [zero_add, sub_zero, div_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 β)] with L hL
    have hL1 : 1 < L := (le_max_left 1 β).trans_lt hL
    have hLpos : 0 < L := by linarith
    have hlogL : Real.log L ≠ 0 := (Real.log_pos hL1).ne'
    rw [Real.log_mul two_ne_zero hLpos.ne', Real.log_div hLpos.ne' hβ.ne']
    field_simp [hlogL]
  have hlog_top2 : Tendsto (fun L : ℝ ↦ Real.log (L / β)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_id.atTop_div_const hβ)
  have hbd_zero : Tendsto (fun L : ℝ ↦ (M_B + M_Out + M_A1 + M_A2) / Real.log (L / β) +
      |A * c * ω| * |Real.log (2 * L) / Real.log (L / β) - 1|) atTop (𝓝 0) := by
    simpa [add_zero, mul_zero] using (tendsto_const_nhds.div_atTop hlog_top2).add
      (tendsto_const_nhds.mul ((hlog_div.sub_const 1).abs))
  have hmain_lim : Tendsto (fun L : ℝ ↦ (Real.log (L / β))⁻¹ * ∫ r : E, f L r) atTop
      (𝓝 (-A * c * ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd_zero)
    filter_upwards [eventually_gt_atTop (max 1 β)] with L hL
    rw [Real.norm_eq_abs]
    exact hL_full L hL
  have hfinal := (hmain_lim.const_mul v₁).congr' hrew.symm
  rw [show v₁ * (-A * c * ω) = v₁ * c * ω * (-A) by ring] at hfinal
  dsimp only [v₁, c, ω, A, m, C] at hfinal
  exact hfinal

/-- Strict positivity of the Class II (`η = 0`) logarithmic scaling limit for `lam > 0`, `V ≠ 0`. -/
theorem interfaceFluxVariance_classII_limit_pos (d : ℕ) (hd : 2 ≤ d) {lam V : ℝ}
    (hlam : 0 < lam) (hV : V ≠ 0) :
    0 < (volume (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) 1)).toReal *
      torquatoLinearCoeff (d - 1) *
      ((volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).toSphere.real univ) *
      (-regularizedInterfaceCorrAsymptCoeff d lam V 0) := by
  have hm : 1 ≤ d - 1 := by omega
  have hv₁ := unitBallVolume_pos (d - 1) hm
  have hc : 0 < torquatoLinearCoeff (d - 1) := by
    rw [torquatoLinearCoeff_def]
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by positivity)))
  have hω := toSphere_real_univ_pos (d - 1) hm
  have hA := regularizedInterfaceCorrAsymptCoeff_neg hd hlam hV (by norm_num : (-1 : ℝ) < 0)
    (by norm_num : (0 : ℝ) < 1)
  have hApos : 0 < -regularizedInterfaceCorrAsymptCoeff d lam V 0 := neg_pos.mpr hA
  positivity

end ClassIIScaling

end Papers.arxiv_2109_05288

end
