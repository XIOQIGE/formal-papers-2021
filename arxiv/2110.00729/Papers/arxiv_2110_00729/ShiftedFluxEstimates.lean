module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Kirane, Ahmad Z. Fino, Sebti
   Kerbal, "Nonexistence of global positive solutions for p-Laplacian equations with non-linear
   memory", arXiv:2110.00729, https://arxiv.org/abs/2110.00729. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00729.SpatialCapacityDensity

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2110_00729.TimeIntegrationByParts

/-!
# Shifted-Multiplier Flux Estimates for Carathéodory Operators

This module proves the fixed-$\varepsilon$ weighted coercivity bound and the $\varepsilon \to 0^+$
multiplicative and additive separable flux estimates from Section 3 of Kirane–Fino–Kerbal
(`arXiv:2110.00729v1`) for general Carathéodory fluxes satisfying the power-coercivity condition
(1.10) under standard Lean axioms.

## Main declarations

* Shifted-multiplier flux bounds (`Papers.arxiv_2110_00729`):
  `flux_power_weighted_estimate_eps`, `flux_linear_bound_separable`,
  `flux_linear_additive_bound_separable`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3,
  `\label{Eq1}`, `\label{young1}`, and the `ε → 0⁺` passage (`main.tex:440–522`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

section ShiftedMultiplierEstimates

private lemma integrableOn_flux_power_weighted_eps {d : ℕ} {p c₃ T B ε α : ℝ} (hp : 1 < p)
    (hε : 0 < ε) (hα : α < 0)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu_w : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u)
    {ψ_t : ℝ → ℝ} (hψt_cont : Continuous ψ_t) {k : ℕ} :
    IntegrableOn (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) *
        (u z + ε) ^ (α - 1) * (ψ_t z.1 * paperSpatialProfile B z.2 ^ k))
      (localizedCylinder d T B) volume := by
  have hA_int := integrableOn_flux_norm_rpow_localizedCylinder (B := B) hp hAc hAp hu_nn hu_w
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hφ_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ψ_t z.1 * paperSpatialProfile B z.2 ^ k) :=
    (hψt_cont.comp continuous_fst).mul
      (((contDiff_paperSpatialProfile B (n := 1)).continuous.pow k).comp continuous_snd)
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin d)) (2 * B))).exists_bound_of_continuousOn hφ_cont.continuousOn
  have hmult_m : AEStronglyMeasurable
      (fun z ↦ (u z + ε) ^ (α - 1) * (ψ_t z.1 * paperSpatialProfile B z.2 ^ k))
      (volume.restrict (localizedCylinder d T B)) :=
    ((((aestronglyMeasurable_cyl_of_localLp hu_w.1).add
      aestronglyMeasurable_const).aemeasurable.pow_const
        (α - 1)).aestronglyMeasurable).mul hφ_cont.aestronglyMeasurable
  have hp_int := hA_int.bdd_mul (c := ε ^ (α - 1) * max Mφ 0) hmult_m (by
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
      z hz huz
    have hz_cpt : z ∈ Set.Icc 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B) :=
      ⟨Ioo_subset_Icc_self hz.1, Metric.ball_subset_closedBall hz.2⟩
    have hMφz : |ψ_t z.1 * paperSpatialProfile B z.2 ^ k| ≤ max Mφ 0 :=
      (by simpa only [Real.norm_eq_abs] using hMφ z hz_cpt : _ ≤ Mφ).trans (le_max_left Mφ 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hε (by linarith) (by linarith)) hMφz
      (abs_nonneg _) (Real.rpow_nonneg hε.le _))
  exact hp_int.congr (Filter.Eventually.of_forall fun z ↦ by ring)

/-- Fixed-$\varepsilon > 0$ shifted-multiplier coercivity estimate on `localizedCylinder d T B`
for an arbitrary $C^1$ nonnegative temporal factor $\psi_t$ vanishing on $[T, \infty)$ and
spatial cutoff $\varphi_1^k$ ($k \ge \max\{2, p\}$), with constant $C_\alpha > 0$ depending only
on $(p, c_3, \alpha)$. -/
theorem flux_power_weighted_estimate_eps {p c₃ α : ℝ} (hp : 1 < p) (hc₃ : 0 < c₃)
    (hα_gt : -1 < α) (hα_lt : α < 0) :
    ∃ C > 0, ∀ {d : ℕ} {q γ B T ε : ℝ}
      {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)}
      {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {ψ_t : ℝ → ℝ} {k : ℕ},
      0 < B → 0 < T → 0 < ε → max 1 (p - 1) < q → 0 < γ → γ < 1 →
      2 ≤ k → p ≤ (k : ℝ) →
      IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
      IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
      ContDiff ℝ 1 ψ_t → (∀ t ∈ Set.Icc 0 T, 0 ≤ ψ_t t) → (∀ t, T ≤ t → ψ_t t = 0) →
      ∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) * (u z + ε) ^ (α - 1) *
            (ψ_t z.1 * paperSpatialProfile B z.2 ^ k) ≤
        C * (∫ z in localizedCylinder d T B,
              (u z + ε) ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2) +
          C * (∫ z in localizedCylinder d T B,
              (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hα_abs : 0 < |α| := abs_pos.mpr hα_lt.ne
  have hα1_pos : 0 < α + 1 := by linarith
  have hp'_gt : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  have hp'_conj : (p / (p - 1)) / (p / (p - 1) - 1) = p := by field_simp [hp1.ne']; ring
  let η : ℝ := (|α| * c₃) / 2
  have hη : 0 < η := by positivity
  let cY : ℝ := p⁻¹ * (η * (p / (p - 1))) ^ (-(p - 1))
  have hcY : 0 < cY := by positivity
  let C : ℝ := max (cY / η) ((1 / (α + 1)) / η)
  have hC : 0 < C := lt_of_lt_of_le (div_pos hcY hη) (le_max_left _ _)
  refine ⟨C, hC, fun {d q γ B T ε A u₀ u ψ_t k} hB hT hε hq _ hγ1 hk2 hkp hAc hAp hu
      hψt_cd hψt_nn hψt_zero ↦ ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hq0 : 0 < q := zero_lt_one.trans (lt_of_le_of_lt (le_max_left 1 (p - 1)) hq)
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (sub_pos.mpr hγ1)
  let ψ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ paperSpatialProfile B x ^ k
  have hψx_cd : ContDiff ℝ ∞ ψ_x := contDiff_spatialProfilePow B k
  have hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B) :=
    tsupport_spatialProfilePow_subset hB hk1
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := separableSpaceTime ψ_t ψ_x
  have hφ_adm := isAdmissibleTestFun_shiftedPowerTest_separable hp hT hB hε hα_lt
    hu.2.2.1 hu.2.2.2.2.1 hψt_cd.continuous.continuousOn hψt_zero hψx_cd hψx_supp
  have hweak := hu.2.2.2.2.2.2 (shiftedPowerTest u ε α φ) hφ_adm
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have hLHS_nn : 0 ≤ Real.Gamma (1 - γ) * ∫ z in spaceTimeSlab d T,
      MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
        shiftedPowerTest u ε α φ z := by
    refine mul_nonneg hG.le (integral_nonneg_of_ae ?_)
    have hnn_slice : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume,
        ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), 0 ≤ u (s, x) := by
      have hprod : ∀ᵐ z ∂(volume.restrict (Set.Ioo 0 T)).prod volume, 0 ≤ u z := by
        simpa [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
          Measure.restrict_univ] using hu.2.2.2.2.1
      exact Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap (μ := volume)
          (ν := volume.restrict (Set.Ioo 0 T))).quasiMeasurePreserving.ae hprod)
    have hlift : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T),
        ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), 0 ≤ u (s, z.2) := by
      have hqmp := Measure.quasiMeasurePreserving_snd
        (μ := volume.restrict (Set.Ioo (0 : ℝ) T))
        (ν := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      simpa [spaceTimeSlab_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
        Measure.restrict_univ] using hqmp.ae hnn_slice
    filter_upwards [ae_restrict_mem (measurableSet_spaceTimeSlab d T), hu.2.2.2.2.1, hlift] with
      z hz huz hux
    rw [mem_spaceTimeSlab_iff] at hz
    have hRL_nn : 0 ≤ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0
        (fun s ↦ u (s, z.2) ^ q) z.1 := by
      rw [MeasureTheory.riemannLiouvilleIntegral_def]
      refine integral_nonneg_of_ae ?_
      have hux_t := ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right hz.2.le) le_rfl) hux
      filter_upwards [ae_restrict_mem measurableSet_Ioo, hux_t] with s hs hus
      rw [smul_eq_mul]
      exact mul_nonneg (div_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _) hG.le)
        (Real.rpow_nonneg hus q)
    have hφ_nn : 0 ≤ shiftedPowerTest u ε α φ z := by
      rw [shiftedPowerTest_def]
      dsimp only [φ]
      rw [separableSpaceTime_apply]
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz))
          (pow_nonneg (paperSpatialProfile_nonneg B z.2) k))
    exact mul_nonneg hRL_nn hφ_nn
  have htime_ibp := integral_slabWeakTimeDeriv_shiftedPowerTest_separableSpaceTime_eq
    hT hB hε hα_gt hα_lt hu.1 hu.2.2.2.1 hu.2.2.2.2.1 hu.2.2.2.2.2.1
    hψt_cd (hψt_zero T le_rfl) hψx_cd hψx_supp
  have hinit_nn : 0 ≤ ∫ x in openBall2B d B, (u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x) := by
    refine integral_nonneg_of_ae ?_
    have hu0_nn : ∀ᵐ x ∂volume, 0 ≤ u₀ x := by
      filter_upwards [hu.1.ae_nonneg_init_of_ae_nonneg hT hu.2.2.2.2.1, hu.2.2.2.2.2.1] with
        x h1 h2; rwa [← h2]
    filter_upwards [ae_mono Measure.restrict_le_self hu0_nn] with x hux
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg (hψt_nn 0 (left_mem_Icc.mpr hT.le))
        (pow_nonneg (paperSpatialProfile_nonneg B x) k))
  have htime_le :
      ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * shiftedPowerTest u ε α φ z ≤
        (1 / (α + 1)) * ∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by
    rw [htime_ibp.2.2]
    have hneg_le : -(∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2)) ≤
        ∫ z in localizedCylinder d T B, (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by
      have habs_int : IntegrableOn (fun z ↦ (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2)
          (localizedCylinder d T B) volume :=
        htime_ibp.1.norm.congr (by
          filter_upwards [hu_nn_cyl] with z huz
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
            abs_of_nonneg (pow_nonneg (paperSpatialProfile_nonneg B z.2) k), mul_assoc])
      rw [← integral_neg]
      refine integral_mono_ae htime_ibp.1.neg habs_int ?_
      filter_upwards [hu_nn_cyl] with z huz
      have h2 : 0 ≤ (u z + ε) ^ (α + 1) * ψ_x z.2 :=
        mul_nonneg (Real.rpow_nonneg (by linarith) _)
          (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
      calc -((u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2))
          = (-deriv ψ_t z.1) * ((u z + ε) ^ (α + 1) * ψ_x z.2) := by ring
        _ ≤ |deriv ψ_t z.1| * ((u z + ε) ^ (α + 1) * ψ_x z.2) :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) h2
        _ = (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by ring
    have hdrop : -(1 / (α + 1)) * (∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2)) -
        (1 / (α + 1)) * (∫ x in openBall2B d B, (u₀ x + ε) ^ (α + 1) * (ψ_t 0 * ψ_x x)) ≤
      (1 / (α + 1)) * -(∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * (deriv ψ_t z.1 * ψ_x z.2)) := by
      nlinarith [mul_nonneg (one_div_nonneg.mpr hα1_pos.le) hinit_nn]
    exact hdrop.trans (mul_le_mul_of_nonneg_left hneg_le (one_div_nonneg.mpr hα1_pos.le))
  have hflux_loc : ∫ z in spaceTimeSlab d T,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z))
          (halfSpaceWeakGrad (shiftedPowerTest u ε α φ) z) =
      ∫ z in localizedCylinder d T B,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (shiftedPowerGrad T u ε α φ z) := by
    have hloc1 : ∫ z in spaceTimeSlab d T,
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z))
            (halfSpaceWeakGrad (shiftedPowerTest u ε α φ) z) =
        ∫ z in localizedCylinder d T B,
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z))
            (halfSpaceWeakGrad (shiftedPowerTest u ε α φ) z) := by
      refine setIntegral_spaceTimeSlab_eq_localizedCylinder_of_ae ?_
      have hgrad0 := halfSpaceWeakGrad_ae_eq_zero_of_notMem_openBall2B hB hφ_adm fun t _ x hx ↦ by
        rw [shiftedPowerTest_def]
        dsimp only [φ, ψ_x]
        rw [separableSpaceTime_apply, paperSpatialProfile_eq_zero_of_le_norm hB hx.le,
          zero_pow (by omega), mul_zero, mul_zero]
      filter_upwards [hgrad0] with z hz hx; rw [hz hx, inner_zero_right]
    rw [hloc1]
    refine integral_congr_ae ?_
    filter_upwards [halfSpaceWeakGrad_shiftedPowerTest_separable_ae_eq hp hT hB hε hα_lt
      hu.2.2.1 hu.2.2.2.2.1 hψt_cd.continuous.continuousOn hψt_zero hψx_cd hψx_supp] with z hz
    rw [hz]
  let g_main : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) * (u z + ε) ^ (α - 1) *
      (ψ_t z.1 * ψ_x z.2)
  let g_cap : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (u z + ε) ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  have hg_main_int : IntegrableOn g_main (localizedCylinder d T B) volume :=
    integrableOn_flux_power_weighted_eps (k := k) hp hε hα_lt hAc hAp hu.2.2.2.2.1 hu.2.2.1
      hψt_cd.continuous
  have hg_cap_int : IntegrableOn g_cap (localizedCylinder d T B) volume := by
    have hpow_int := integrableOn_shift_rpow_any (B := B) hq0 (by linarith : p - 1 + α ≤ q) hε
      hu.2.1 hu.2.2.2.2.1
    have hw_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ψ_t z.1 * spatialGradCapDensity p B k z.2)
        (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :=
      ((hψt_cd.continuous.comp continuous_fst).mul
        ((continuous_spatialGradCapDensity hp hkp).comp continuous_snd)).continuousOn
    simpa only [g_cap, mul_assoc] using
      integrableOn_mul_continuousOn_Icc_closedBall hpow_int hw_cont
  have hg_sp_int : IntegrableOn
      (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (shiftedPowerGrad T u ε α φ z))
      (localizedCylinder d T B) volume := by
    have hu_slab_m : AEStronglyMeasurable u (volume.restrict (spaceTimeSlab d T)) := by
      have huniv : spaceTimeSlab d T =
          ⋃ n : ℕ, Set.Ioo 0 T ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) n := by
        ext ⟨t, x⟩
        simp only [mem_spaceTimeSlab_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_Ioo,
          Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun ⟨h1, h2⟩ ↦ let ⟨n, hn⟩ := exists_nat_ge ‖x‖; ⟨n, ⟨h1, h2⟩, hn⟩,
          fun ⟨_, ⟨h1, h2⟩, _⟩ ↦ ⟨h1, h2⟩⟩
      rw [huniv]
      exact aestronglyMeasurable_iUnion_iff.mpr fun n ↦
        (hu.2.2.1.1 _ (isCompact_closedBall 0 n)).aestronglyMeasurable
    have hslab := (hAp.integrableOn_flux_inner_testFun hp hAc hu.2.2.2.2.1 hu_slab_m hu.2.2.1
      hφ_adm).mono_set (localizedCylinder_subset_spaceTimeSlab d T B)
    refine hslab.congr ?_
    filter_upwards [halfSpaceWeakGrad_shiftedPowerTest_separable_ae_eq hp hT hB hε hα_lt
      hu.2.2.1 hu.2.2.2.2.1 hψt_cd.continuous.continuousOn hψt_zero hψx_cd hψx_supp] with z hz
    rw [hz]
  have hpt : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B),
      inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (shiftedPowerGrad T u ε α φ z) ≤
        -η * g_main z + cY * g_cap z := by
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
      z hz huz
    have huε : 0 < u z + ε := by linarith
    have hψt0 : 0 ≤ ψ_t z.1 := hψt_nn z.1 (Ioo_subset_Icc_self hz.1)
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    have hφ_nn : 0 ≤ ψ_t z.1 * ψ_x z.2 := mul_nonneg hψt0 (pow_nonneg hφ1_nn k)
    rw [shiftedPowerGrad_separableSpaceTime, inner_add_right, real_inner_smul_right,
      real_inner_smul_right]
    have hterm1 : α * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z) ≤
        -(|α| * c₃) * g_main z := by
      have hco := hAp.2 z.1 z.2 (u z) (slabWeakGrad T u z) hz.1.1 huz
      have hmul := mul_le_mul_of_nonneg_left hco
        (mul_nonneg (mul_nonneg hα_abs.le (Real.rpow_nonneg huε.le (α - 1))) hφ_nn)
      have hl : α * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
            inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z) =
          -(|α| * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
            inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z)) := by
        calc α * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
              inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z)
            = -((-α) * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
                inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z)) := by ring
          _ = -(|α| * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
                inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (slabWeakGrad T u z)) := by
              rw [abs_of_neg hα_lt]
      have hr : -(|α| * c₃) * g_main z =
          -(|α| * (u z + ε) ^ (α - 1) * (ψ_t z.1 * ψ_x z.2) *
            (c₃ * ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)))) := by
        dsimp only [g_main]; ring
      rw [hl, hr]; exact neg_le_neg hmul
    have hterm2 : (u z + ε) ^ α * ψ_t z.1 *
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (∇ ψ_x z.2) ≤
        η * g_main z + cY * g_cap z := by
      have hnn_rhs : 0 ≤ η * g_main z + cY * g_cap z :=
        add_nonneg (mul_nonneg hη.le (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg huε.le _)) hφ_nn))
          (mul_nonneg hcY.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg huε.le _) hψt0)
            (spatialGradCapDensity_nonneg p B k z.2)))
      rcases eq_or_lt_of_le hψt0 with hψt_eq | hψt_pos
      · rwa [← hψt_eq, mul_zero, zero_mul]
      · rcases eq_or_lt_of_le hφ1_nn with hφ1_eq | hφ1_pos
        · have hg0 : ∇ ψ_x z.2 = 0 := by
            dsimp only [ψ_x]
            rw [gradient_paperSpatialProfile_pow,
              gradient_paperSpatialProfile_eq_zero_of_eq_zero hφ1_eq.symm, smul_zero]
          rwa [hg0, inner_zero_right, mul_zero]
        · have hψx_pos : 0 < ψ_x z.2 := pow_pos hφ1_pos k
          have hφ_pos : 0 < ψ_t z.1 * ψ_x z.2 := mul_pos hψt_pos hψx_pos
          have hcs : (u z + ε) ^ α * ψ_t z.1 *
                inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (∇ ψ_x z.2) ≤
              (u z + ε) ^ α * ψ_t z.1 *
                (‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖∇ ψ_x z.2‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm _ _)
              (mul_nonneg (Real.rpow_nonneg huε.le _) hψt_pos.le)
          let a : ℝ := ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
            (u z + ε) ^ ((α - 1) * (p - 1) / p) * (ψ_t z.1 * ψ_x z.2) ^ ((p - 1) / p)
          let b : ℝ := (u z + ε) ^ (α - (α - 1) * (p - 1) / p) *
            (ψ_t z.1 * ‖∇ ψ_x z.2‖) * (ψ_t z.1 * ψ_x z.2) ^ (-(p - 1) / p)
          have hab : a * b = (u z + ε) ^ α * ψ_t z.1 *
              (‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖∇ ψ_x z.2‖) := by
            have hu_exp : (u z + ε) ^ ((α - 1) * (p - 1) / p) *
                (u z + ε) ^ (α - (α - 1) * (p - 1) / p) = (u z + ε) ^ α := by
              rw [← Real.rpow_add huε]; congr 1; ring
            have hφ_exp : (ψ_t z.1 * ψ_x z.2) ^ ((p - 1) / p) *
                (ψ_t z.1 * ψ_x z.2) ^ (-(p - 1) / p) = 1 := by
              rw [← Real.rpow_add hφ_pos, show (p - 1) / p + -(p - 1) / p = 0 by ring,
                Real.rpow_zero]
            calc a * b
                = ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
                    ((u z + ε) ^ ((α - 1) * (p - 1) / p) *
                      (u z + ε) ^ (α - (α - 1) * (p - 1) / p)) *
                    ((ψ_t z.1 * ψ_x z.2) ^ ((p - 1) / p) *
                      (ψ_t z.1 * ψ_x z.2) ^ (-(p - 1) / p)) *
                    (ψ_t z.1 * ‖∇ ψ_x z.2‖) := by dsimp only [a, b]; ring
              _ = (u z + ε) ^ α * ψ_t z.1 *
                    (‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖∇ ψ_x z.2‖) := by
                  rw [hu_exp, hφ_exp]; ring
          have ha_pow : a ^ (p / (p - 1)) = g_main z := by
            dsimp only [a, g_main]
            rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg huε.le _))
                (Real.rpow_nonneg hφ_pos.le _),
              Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg huε.le _),
              ← Real.rpow_mul huε.le,
              show (α - 1) * (p - 1) / p * (p / (p - 1)) = α - 1 by field_simp [hp0.ne', hp1.ne'],
              ← Real.rpow_mul hφ_pos.le,
              show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
          have hb_pow : b ^ p = g_cap z := by
            have hcap : spatialGradCapDensity p B k z.2 = ‖∇ ψ_x z.2‖ ^ p * ψ_x z.2 ^ (1 - p) := by
              rw [spatialGradCapDensity_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hφ1_pos.ne']
            have hψt_comb : ψ_t z.1 ^ p * ψ_t z.1 ^ (1 - p) = ψ_t z.1 := by
              rw [← Real.rpow_add hψt_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
            dsimp only [b, g_cap]
            rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg huε.le _)
                  (mul_nonneg hψt_pos.le (norm_nonneg _))) (Real.rpow_nonneg hφ_pos.le _),
              Real.mul_rpow (Real.rpow_nonneg huε.le _) (mul_nonneg hψt_pos.le (norm_nonneg _)),
              Real.mul_rpow hψt_pos.le (norm_nonneg _), ← Real.rpow_mul huε.le,
              show (α - (α - 1) * (p - 1) / p) * p = p - 1 + α by field_simp [hp0.ne']; ring,
              ← Real.rpow_mul hφ_pos.le,
              show -(p - 1) / p * p = 1 - p by field_simp [hp0.ne']; ring,
              Real.mul_rpow hψt_pos.le hψx_pos.le, hcap]
            calc (u z + ε) ^ (p - 1 + α) * (ψ_t z.1 ^ p * ‖∇ ψ_x z.2‖ ^ p) *
                    (ψ_t z.1 ^ (1 - p) * ψ_x z.2 ^ (1 - p))
                = (u z + ε) ^ (p - 1 + α) * (ψ_t z.1 ^ p * ψ_t z.1 ^ (1 - p)) *
                    (‖∇ ψ_x z.2‖ ^ p * ψ_x z.2 ^ (1 - p)) := by ring
              _ = (u z + ε) ^ (p - 1 + α) * ψ_t z.1 *
                    (‖∇ ψ_x z.2‖ ^ p * ψ_x z.2 ^ (1 - p)) := by rw [hψt_comb]
          have hy := weighted_young_le hp'_gt hη (by positivity : 0 ≤ a) (by positivity : 0 ≤ b)
          rw [hp'_conj, hab, ha_pow, hb_pow] at hy
          exact hcs.trans hy
    have hη_id : -(|α| * c₃) * g_main z + η * g_main z = -η * g_main z := by
      dsimp only [η]; ring
    linarith [add_le_add hterm1 hterm2]
  have hsp_le : ∫ z in localizedCylinder d T B,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (shiftedPowerGrad T u ε α φ z) ≤
      -η * (∫ z in localizedCylinder d T B, g_main z) +
        cY * (∫ z in localizedCylinder d T B, g_cap z) := by
    have h1 := integral_mono_ae hg_sp_int
      ((hg_main_int.const_mul (-η)).add (hg_cap_int.const_mul cY)) hpt
    have hadd := integral_add (hg_main_int.const_mul (-η)) (hg_cap_int.const_mul cY)
    rw [integral_const_mul, integral_const_mul] at hadd
    exact h1.trans_eq hadd
  have hcap_nn : 0 ≤ ∫ z in localizedCylinder d T B, g_cap z := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
      z hz huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))) (spatialGradCapDensity_nonneg p B k z.2)
  have htime_nn : 0 ≤ ∫ z in localizedCylinder d T B,
      (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_cyl] with z huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
      (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
  have hcomb : η * (∫ z in localizedCylinder d T B, g_main z) ≤
      cY * (∫ z in localizedCylinder d T B, g_cap z) +
        (1 / (α + 1)) * ∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by
    rw [hflux_loc] at hweak; linarith
  have hdiv : ∫ z in localizedCylinder d T B, g_main z ≤
      (cY / η) * (∫ z in localizedCylinder d T B, g_cap z) +
        ((1 / (α + 1)) / η) * ∫ z in localizedCylinder d T B,
          (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2 := by
    have h := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hη.le)
    rw [inv_mul_cancel_left₀ hη.ne'] at h
    exact h.trans_eq (by ring)
  exact hdiv.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hcap_nn)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) htime_nn))

/-- Multiplicative Hölder linear flux bound on `localizedCylinder d T B` after passing
$\varepsilon \to 0^+$: for any $C^1$ nonnegative $\psi_t$ vanishing on $[T, \infty)$ and
$k \ge \max\{2, p\}$, the flux integral is bounded by
$C (K_1 + K_2)^{(p - 1)/p} K_3^{1/p}$ with $K_1, K_3$ supported on the annulus and $C > 0$
depending only on $(p, c_3, \alpha)$. -/
theorem flux_linear_bound_separable {p c₃ α : ℝ} (hp : 1 < p) (hc₃ : 0 < c₃)
    (hα_gt1 : -1 < α) (hα_gtp : 1 - p < α) (hα_lt : α < 0) :
    ∃ C > 0, ∀ {d : ℕ} {q γ B T : ℝ}
      {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)}
      {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {ψ_t : ℝ → ℝ} {k : ℕ},
      0 < B → 0 < T → max 1 (p - 1) < q → 1 - q / (p - 1) < α → 0 < γ → γ < 1 →
      2 ≤ k → p ≤ (k : ℝ) →
      IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
      IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
      ContDiff ℝ 1 ψ_t → (∀ t ∈ Set.Icc 0 T, 0 ≤ ψ_t t) → (∀ t, T ≤ t → ψ_t t = 0) →
      ∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
            ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B y ^ k) z.2‖ ≤
        C *
          ((∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
              u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2) +
            ∫ z in localizedCylinder d T B,
              u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k) ^ ((p - 1) / p) *
          (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
              u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hp'_gt : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  have hconj : (p / (p - 1)).HolderConjugate p := by
    rw [Real.holderConjugate_iff_eq_conjExponent hp'_gt]; field_simp [hp1.ne']; ring
  obtain ⟨Cα, hCα, hflux_eps⟩ := flux_power_weighted_estimate_eps hp hc₃ hα_gt1 hα_lt
  refine ⟨Cα ^ ((p - 1) / p), Real.rpow_pos_of_pos hCα _,
    fun {d q γ B T A u₀ u ψ_t k} hB hT hq hα_gtq hγ0 hγ1 hk2 hkp hAc hAp hu
      hψt_cd hψt_nn hψt_zero ↦ ?_⟩
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hr3_lt : (1 - α) * (p - 1) < q := by
    linarith [(lt_div_iff₀ hp1).mp (by linarith : 1 - α < q / (p - 1))]
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  let ψ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ paperSpatialProfile B x ^ k
  have hψx_cd : ContDiff ℝ ∞ ψ_x := contDiff_spatialProfilePow B k
  let K₁ε : ℝ → ℝ := fun ε ↦ ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    (u z + ε) ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  let K₂ε : ℝ → ℝ := fun ε ↦ ∫ z in localizedCylinder d T B,
    (u z + ε) ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2
  let K₃ε : ℝ → ℝ := fun ε ↦ ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    (u z + ε) ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  have hfixed : ∀ ε > 0,
      ∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖ψ_t z.1 • ∇ ψ_x z.2‖ ≤
        Cα ^ ((p - 1) / p) * (K₁ε ε + K₂ε ε) ^ ((p - 1) / p) * K₃ε ε ^ (1 / p) := by
    intro ε hε
    let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * (u z + ε) ^ ((α - 1) * (p - 1) / p) *
        (ψ_t z.1 * ψ_x z.2) ^ ((p - 1) / p)
    let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
      (u z + ε) ^ ((1 - α) * (p - 1) / p) *
        (ψ_t z.1 * spatialGradCapDensity p B k z.2) ^ (1 / p)
    have hf_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] f := by
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (by linarith) _))
        (Real.rpow_nonneg (mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))
          (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)) _)
    have hg_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] g := by
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))
          (spatialGradCapDensity_nonneg p B k z.2)) _)
    have hfg_ae : (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖ψ_t z.1 • ∇ ψ_x z.2‖) =ᵐ[
        volume.restrict (localizedCylinder d T B)] fun z ↦ f z * g z := by
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      have huε : 0 < u z + ε := by linarith
      have hψt0 : 0 ≤ ψ_t z.1 := hψt_nn z.1 (Ioo_subset_Icc_self hz.1)
      have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
      rcases eq_or_lt_of_le hψt0 with hψt_eq | hψt_pos
      · dsimp only [f, g]
        rw [← hψt_eq, zero_smul, norm_zero, mul_zero, zero_mul,
          Real.zero_rpow (div_pos hp1 hp0).ne', mul_zero, zero_mul]
      · rcases eq_or_lt_of_le hφ1_nn with hφ1_eq | hφ1_pos
        · have hg0 : ∇ ψ_x z.2 = 0 := by
            dsimp only [ψ_x]
            rw [gradient_paperSpatialProfile_pow,
              gradient_paperSpatialProfile_eq_zero_of_eq_zero hφ1_eq.symm, smul_zero]
          dsimp only [f, g]
          rw [hg0, smul_zero, norm_zero, mul_zero]
          dsimp only [ψ_x]
          rw [← hφ1_eq, zero_pow (by omega), mul_zero, Real.zero_rpow (div_pos hp1 hp0).ne',
            mul_zero, zero_mul]
        · have hψx_pos : 0 < ψ_x z.2 := pow_pos hφ1_pos k
          have hcap : spatialGradCapDensity p B k z.2 = ‖∇ ψ_x z.2‖ ^ p * ψ_x z.2 ^ (1 - p) := by
            rw [spatialGradCapDensity_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hφ1_pos.ne']
          have hu_comb : (u z + ε) ^ ((α - 1) * (p - 1) / p) *
              (u z + ε) ^ ((1 - α) * (p - 1) / p) = 1 := by
            rw [← Real.rpow_add huε, show (α - 1) * (p - 1) / p + (1 - α) * (p - 1) / p = 0 by ring,
              Real.rpow_zero]
          have hψt_comb : ψ_t z.1 ^ ((p - 1) / p) * ψ_t z.1 ^ (1 / p) = ψ_t z.1 := by
            rw [← Real.rpow_add hψt_pos,
              show (p - 1) / p + 1 / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
          have hψx_comb : ψ_x z.2 ^ ((p - 1) / p) * ψ_x z.2 ^ ((1 - p) / p) = 1 := by
            rw [← Real.rpow_add hψx_pos, show (p - 1) / p + (1 - p) / p = 0 by ring,
              Real.rpow_zero]
          dsimp only [f, g]
          rw [norm_smul, Real.norm_of_nonneg hψt_pos.le, hcap,
            Real.mul_rpow hψt_pos.le hψx_pos.le,
            Real.mul_rpow hψt_pos.le (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg hψx_pos.le _)),
            Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hψx_pos.le _),
            ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one,
            ← Real.rpow_mul hψx_pos.le, show (1 - p) * (1 / p) = (1 - p) / p by ring]
          calc ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * (ψ_t z.1 * ‖∇ ψ_x z.2‖)
              = ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * 1 * (ψ_t z.1 * 1) * ‖∇ ψ_x z.2‖ := by ring
            _ = ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
                  ((u z + ε) ^ ((α - 1) * (p - 1) / p) * (u z + ε) ^ ((1 - α) * (p - 1) / p)) *
                  ((ψ_t z.1 ^ ((p - 1) / p) * ψ_t z.1 ^ (1 / p)) *
                    (ψ_x z.2 ^ ((p - 1) / p) * ψ_x z.2 ^ ((1 - p) / p))) *
                  ‖∇ ψ_x z.2‖ := by rw [hu_comb, hψt_comb, hψx_comb]
            _ = ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * (u z + ε) ^ ((α - 1) * (p - 1) / p) *
                  (ψ_t z.1 ^ ((p - 1) / p) * ψ_x z.2 ^ ((p - 1) / p)) *
                  ((u z + ε) ^ ((1 - α) * (p - 1) / p) *
                    (ψ_t z.1 ^ (1 / p) * (‖∇ ψ_x z.2‖ * ψ_x z.2 ^ ((1 - p) / p)))) := by ring
    have hf_pow_ae : (fun z ↦ f z ^ (p / (p - 1))) =ᵐ[volume.restrict (localizedCylinder d T B)]
        fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) * (u z + ε) ^ (α - 1) *
          (ψ_t z.1 * ψ_x z.2) := by
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      have huε : 0 < u z + ε := by linarith
      have hφ_nn : 0 ≤ ψ_t z.1 * ψ_x z.2 :=
        mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))
          (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
      dsimp only [f]
      rw [Real.mul_rpow (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg huε.le _))
          (Real.rpow_nonneg hφ_nn _),
        Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg huε.le _),
        ← Real.rpow_mul huε.le,
        show (α - 1) * (p - 1) / p * (p / (p - 1)) = α - 1 by field_simp [hp0.ne', hp1.ne'],
        ← Real.rpow_mul hφ_nn,
        show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one]
    have hg_pow_ae : (fun z ↦ g z ^ p) =ᵐ[volume.restrict (localizedCylinder d T B)]
        fun z ↦ (u z + ε) ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2 := by
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      have huε : 0 < u z + ε := by linarith
      have hcap_nn : 0 ≤ ψ_t z.1 * spatialGradCapDensity p B k z.2 :=
        mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)) (spatialGradCapDensity_nonneg p B k z.2)
      dsimp only [g]
      rw [Real.mul_rpow (Real.rpow_nonneg huε.le _) (Real.rpow_nonneg hcap_nn _),
        ← Real.rpow_mul huε.le, div_mul_cancel₀ _ hp0.ne', ← Real.rpow_mul hcap_nn,
        one_div_mul_cancel hp0.ne', Real.rpow_one, mul_assoc]
    have hu_m := aestronglyMeasurable_cyl_of_localLp (B := B) hu.2.2.1.1
    have hAm := aestronglyMeasurable_flux_cyl (B := B) hAc hu.2.2.2.2.1 hu.2.2.1
    have hf_m : AEStronglyMeasurable f (volume.restrict (localizedCylinder d T B)) :=
      (hAm.norm.mul (((hu_m.add aestronglyMeasurable_const).aemeasurable.pow_const
        _).aestronglyMeasurable)).mul ((((hψt_cd.continuous.comp continuous_fst).mul
          (hψx_cd.continuous.comp continuous_snd)).aestronglyMeasurable.aemeasurable.pow_const
          _).aestronglyMeasurable)
    have hg_m : AEStronglyMeasurable g (volume.restrict (localizedCylinder d T B)) :=
      (((hu_m.add aestronglyMeasurable_const).aemeasurable.pow_const _).aestronglyMeasurable).mul
        ((((hψt_cd.continuous.comp continuous_fst).mul
          ((continuous_spatialGradCapDensity hp hkp).comp
            continuous_snd)).aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
    have hf_Lp : MemLp f (ENNReal.ofReal (p / (p - 1)))
        (volume.restrict (localizedCylinder d T B)) := by
      rw [← MeasureTheory.integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.mpr hp'0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'0.le]
      refine (integrableOn_flux_power_weighted_eps (k := k) hp hε hα_lt hAc hAp hu.2.2.2.2.1
        hu.2.2.1 hψt_cd.continuous).congr ?_
      filter_upwards [hf_nn, hf_pow_ae] with z hfn hfp
      rw [← hfp, Real.norm_of_nonneg hfn]
    have hg_Lp : MemLp g (ENNReal.ofReal p) (volume.restrict (localizedCylinder d T B)) := by
      rw [← MeasureTheory.integrable_norm_rpow_iff hg_m (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]
      have hpow_int := integrableOn_shift_rpow_any (B := B) hq0 hr3_lt.le hε hu.2.1 hu.2.2.2.2.1
      have hw_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
          ψ_t z.1 * spatialGradCapDensity p B k z.2)
          (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :=
        ((hψt_cd.continuous.comp continuous_fst).mul
          ((continuous_spatialGradCapDensity hp hkp).comp continuous_snd)).continuousOn
      have hprod_int : IntegrableOn
          (fun z ↦ (u z + ε) ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2)
          (localizedCylinder d T B) volume := by
        simpa only [mul_assoc] using integrableOn_mul_continuousOn_Icc_closedBall hpow_int hw_cont
      refine hprod_int.congr ?_
      filter_upwards [hg_nn, hg_pow_ae] with z hgn hgp
      rw [← hgp, Real.norm_of_nonneg hgn]
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_Lp hg_Lp
    rw [← integral_congr_ae hfg_ae, integral_congr_ae hf_pow_ae, integral_congr_ae hg_pow_ae,
      show 1 / (p / (p - 1)) = (p - 1) / p by field_simp [hp0.ne', hp1.ne']] at hholder
    have hstep := hflux_eps hB hT hε hq hγ0 hγ1 hk2 hkp hAc hAp hu hψt_cd hψt_nn hψt_zero
    rw [setIntegral_localizedCylinder_eq_annulus hp0 hB k _] at hstep hholder
    have hu_nn_ann : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ annulusB d B), 0 ≤ u z :=
      ae_mono (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl
        (annulusB_subset_openBall2B d B)) le_rfl) hu_nn_cyl
    have hmain_nn : 0 ≤ ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) * (u z + ε) ^ (α - 1) *
          (ψ_t z.1 * ψ_x z.2) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with
        z hz huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (by linarith) _))
        (mul_nonneg (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))
          (pow_nonneg (paperSpatialProfile_nonneg B z.2) k))
    have hK1_nn : 0 ≤ K₁ε ε := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
        hu_nn_ann] with z hz huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))) (spatialGradCapDensity_nonneg p B k z.2)
    have hK2_nn : 0 ≤ K₂ε ε := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [hu_nn_cyl] with z huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) (abs_nonneg _))
        (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
    have hK3_nn : 0 ≤ K₃ε ε := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
        hu_nn_ann] with z hz huz
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (hψt_nn z.1 (Ioo_subset_Icc_self hz.1))) (spatialGradCapDensity_nonneg p B k z.2)
    have hpow_le : (∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)) * (u z + ε) ^ (α - 1) *
            (ψ_t z.1 * ψ_x z.2)) ^ ((p - 1) / p) ≤
        Cα ^ ((p - 1) / p) * (K₁ε ε + K₂ε ε) ^ ((p - 1) / p) :=
      (Real.rpow_le_rpow hmain_nn (by linarith) (div_nonneg hp1.le hp0.le)).trans_eq
        (Real.mul_rpow hCα.le (add_nonneg hK1_nn hK2_nn))
    exact hholder.trans (mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hK3_nn _))
  have hS_ann_m : MeasurableSet (Set.Ioo 0 T ×ˢ annulusB d B) :=
    measurableSet_Ioo.prod (measurableSet_annulusB d B)
  have hS_ann_sub : Set.Ioo 0 T ×ˢ annulusB d B ⊆ localizedCylinder d T B :=
    Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B)
  have hw1_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ψ_t z.1 * spatialGradCapDensity p B k z.2)
      (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :=
    ((hψt_cd.continuous.comp continuous_fst).mul
      ((continuous_spatialGradCapDensity hp hkp).comp continuous_snd)).continuousOn
  have hw2_cont : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      |deriv ψ_t z.1| * ψ_x z.2) (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)) :=
    (((hψt_cd.continuous_deriv le_rfl).abs.comp continuous_fst).mul
      (hψx_cd.continuous.comp continuous_snd)).continuousOn
  have hlim1 : Tendsto (fun n : ℕ ↦ K₁ε (1 / (n + 1 : ℝ))) atTop
      (𝓝 (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
        u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2)) := by
    simpa only [K₁ε, mul_assoc] using
      tendsto_setIntegral_shift_rpow_mul (by linarith : 0 < p - 1 + α)
        (by linarith : p - 1 + α ≤ q) hS_ann_m hS_ann_sub hu.2.1 hu.2.2.2.2.1 hw1_cont
  have hlim2 : Tendsto (fun n : ℕ ↦ K₂ε (1 / (n + 1 : ℝ))) atTop
      (𝓝 (∫ z in localizedCylinder d T B, u z ^ (α + 1) * |deriv ψ_t z.1| * ψ_x z.2)) := by
    simpa only [K₂ε, mul_assoc] using
      tendsto_setIntegral_shift_rpow_mul (by linarith : 0 < α + 1) (by linarith : α + 1 ≤ q)
        (measurableSet_localizedCylinder d T B) Set.Subset.rfl hu.2.1 hu.2.2.2.2.1 hw2_cont
  have hlim3 : Tendsto (fun n : ℕ ↦ K₃ε (1 / (n + 1 : ℝ))) atTop
      (𝓝 (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
        u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2)) := by
    simpa only [K₃ε, mul_assoc] using
      tendsto_setIntegral_shift_rpow_mul (mul_pos (by linarith) hp1) hr3_lt.le
        hS_ann_m hS_ann_sub hu.2.1 hu.2.2.2.2.1 hw1_cont
  have hcont1 : Continuous (fun y : ℝ ↦ y ^ ((p - 1) / p)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg hp1.le hp0.le)
  have hcont3 : Continuous (fun y : ℝ ↦ y ^ (1 / p)) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
  have hlim_rhs := (((hcont1.continuousAt.tendsto.comp (hlim1.add hlim2)).const_mul
    (Cα ^ ((p - 1) / p))).mul (hcont3.continuousAt.tendsto.comp hlim3))
  exact ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall fun n ↦ hfixed _ (by positivity))

/-- Additive Young corollary of `flux_linear_bound_separable` (`I₁ ≤ C (K₁ + K₂ + K₃)`), matching
the additive flux estimate in Section 3. -/
theorem flux_linear_additive_bound_separable {p c₃ α : ℝ} (hp : 1 < p) (hc₃ : 0 < c₃)
    (hα_gt1 : -1 < α) (hα_gtp : 1 - p < α) (hα_lt : α < 0) :
    ∃ C > 0, ∀ {d : ℕ} {q γ B T : ℝ}
      {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d)}
      {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
      {ψ_t : ℝ → ℝ} {k : ℕ},
      0 < B → 0 < T → max 1 (p - 1) < q → 1 - q / (p - 1) < α → 0 < γ → γ < 1 →
      2 ≤ k → p ≤ (k : ℝ) →
      IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
      IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
      ContDiff ℝ 1 ψ_t → (∀ t ∈ Set.Icc 0 T, 0 ≤ ψ_t t) → (∀ t, T ≤ t → ψ_t t = 0) →
      ∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
            ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B y ^ k) z.2‖ ≤
        C *
          ((∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
              u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2) +
            (∫ z in localizedCylinder d T B,
              u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k) +
            ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
              u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'_gt : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  have hconj : (p / (p - 1)).HolderConjugate p := by
    rw [Real.holderConjugate_iff_eq_conjExponent hp'_gt]; field_simp [hp1.ne']; ring
  obtain ⟨C, hC, hmult⟩ := flux_linear_bound_separable hp hc₃ hα_gt1 hα_gtp hα_lt
  refine ⟨C, hC, fun {d q γ B T A u₀ u ψ_t k} hB hT hq hα_gtq hγ0 hγ1 hk2 hkp hAc hAp hu
      hψt_cd hψt_nn hψt_zero ↦ ?_⟩
  have hbd := hmult hB hT hq hα_gtq hγ0 hγ1 hk2 hkp hAc hAp hu hψt_cd hψt_nn hψt_zero
  let K₁ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  let K₂ : ℝ := ∫ z in localizedCylinder d T B,
    u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k
  let K₃ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have hu_nn_ann : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ annulusB d B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B))
      le_rfl) hu_nn_cyl
  have hK₁ : 0 ≤ K₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
      hu_nn_ann] with z hz huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
      (spatialGradCapDensity_nonneg p B k z.2)
  have hK₂ : 0 ≤ K₂ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_cyl] with z huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (abs_nonneg _))
      (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
  have hK₃ : 0 ≤ K₃ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
      hu_nn_ann] with z hz huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
      (spatialGradCapDensity_nonneg p B k z.2)
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg (add_nonneg hK₁ hK₂) ((p - 1) / p))
    (Real.rpow_nonneg hK₃ (1 / p)) hconj
  rw [← Real.rpow_mul (add_nonneg hK₁ hK₂),
    show (p - 1) / p * (p / (p - 1)) = 1 by field_simp [hp0.ne', hp1.ne'], Real.rpow_one,
    ← Real.rpow_mul hK₃, one_div_mul_cancel hp0.ne', Real.rpow_one] at hy
  have hy_le : (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤ K₁ + K₂ + K₃ := by
    linarith [div_le_self (add_nonneg hK₁ hK₂) hp'_gt.le, div_le_self hK₃ hp.le]
  calc ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
          ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B y ^ k) z.2‖
      ≤ C * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p) := hbd
    _ = C * ((K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p)) := mul_assoc _ _ _
    _ ≤ C * (K₁ + K₂ + K₃) := mul_le_mul_of_nonneg_left hy_le hC.le

end ShiftedMultiplierEstimates

end Papers.arxiv_2110_00729

end
