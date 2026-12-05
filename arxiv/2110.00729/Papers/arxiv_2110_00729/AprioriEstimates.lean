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

public import Papers.arxiv_2110_00729.ShiftedFluxEstimates

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2110_00729.TimeIntegrationByParts

/-!
# Linear Weak Inequalities and Temporal Absorption Estimates

This module proves the general separable linear weak inequality, the linear a priori estimate
`\label{estiA}`, and the temporal Hölder/Young absorption estimate `\label{conditionI1}` from
Section 3 of Kirane–Fino–Kerbal (`arXiv:2110.00729v1`) under standard Lean axioms.

## Main declarations

* Linear weak inequality and `estiA` (`Papers.arxiv_2110_00729`):
  `linear_weak_inequality_separable`, `estiA_caratheodory`,
  `integral_u_mul_abs_deriv_paperTestPhi_le`, `conditionI1_bound`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3,
  `\label{estiA}`, `\label{conditionI1}` (`main.tex:429–439`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

section LinearEstimates

/-- General separable linear weak inequality on `spaceTimeSlab d T`: for any nonnegative $C^1$
temporal cutoff $\psi_t$ vanishing on $[T, \infty)$ and spatial power cutoff $\varphi_1^k$
($k \ge 1$), the memory pairing is controlled by the flux and time-derivative integrals on
`localizedCylinder d T B`. -/
theorem linear_weak_inequality_separable {d : ℕ} {p q γ c₃ B T : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hp : 1 < p)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    {ψ_t : ℝ → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u)
    (hψt_cd : ContDiff ℝ 1 ψ_t) (hψt_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ_t t)
    (hψt_zero : ∀ t, T ≤ t → ψ_t t = 0) :
    Real.Gamma (1 - γ) *
        ∫ z in spaceTimeSlab d T,
          MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
            (ψ_t z.1 * paperSpatialProfile B z.2 ^ k) ≤
      (∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
            ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B y ^ k) z.2‖) +
        ∫ z in localizedCylinder d T B,
          u z * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hp'_gt : 1 < p / (p - 1) := (one_lt_div hp1).mpr (by linarith)
  let ψ_x : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ paperSpatialProfile B x ^ k
  have hψx_cd : ContDiff ℝ ∞ ψ_x := contDiff_spatialProfilePow B k
  have hψx_supp : tsupport ψ_x ⊆ Metric.closedBall 0 (2 * B) :=
    tsupport_spatialProfilePow_subset hB hk
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := separableSpaceTime ψ_t ψ_x
  have hφ_adm := isAdmissibleTestFun_separableSpaceTime hB hψt_cd.continuous.continuousOn
    hψt_zero hψx_cd hψx_supp (ENNReal.ofReal p)
  have hweak := hu.2.2.2.2.2.2 φ hφ_adm
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have htime_ibp := integral_slabWeakTimeDeriv_separableSpaceTime_eq hT hB hu.1 hu.2.2.2.1
    hu.2.2.2.2.2.1 hψt_cd (hψt_zero T le_rfl) hψx_cd hψx_supp
  have hinit_nn : 0 ≤ ∫ x in openBall2B d B, u₀ x * (ψ_t 0 * ψ_x x) := by
    refine integral_nonneg_of_ae ?_
    have hu0_nn : ∀ᵐ x ∂volume, 0 ≤ u₀ x := by
      filter_upwards [hu.1.ae_nonneg_init_of_ae_nonneg hT hu.2.2.2.2.1, hu.2.2.2.2.2.1] with
        x h1 h2; rwa [← h2]
    filter_upwards [ae_mono Measure.restrict_le_self hu0_nn] with x hux
    exact mul_nonneg hux (mul_nonneg (hψt_nn 0 (left_mem_Icc.mpr hT.le))
      (pow_nonneg (paperSpatialProfile_nonneg B x) k))
  have htime_le : ∫ z in spaceTimeSlab d T, slabWeakTimeDeriv T u z * φ z ≤
      ∫ z in localizedCylinder d T B, u z * |deriv ψ_t z.1| * ψ_x z.2 := by
    rw [htime_ibp.2.2]
    have habs_int : IntegrableOn (fun z ↦ u z * |deriv ψ_t z.1| * ψ_x z.2)
        (localizedCylinder d T B) volume := by
      refine htime_ibp.1.norm.congr ?_
      filter_upwards [hu_nn_cyl] with z huz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg huz,
        abs_of_nonneg (pow_nonneg (paperSpatialProfile_nonneg B z.2) k), mul_assoc]
    have hneg_le : -(∫ z in localizedCylinder d T B, u z * (deriv ψ_t z.1 * ψ_x z.2)) ≤
        ∫ z in localizedCylinder d T B, u z * |deriv ψ_t z.1| * ψ_x z.2 := by
      calc -(∫ z in localizedCylinder d T B, u z * (deriv ψ_t z.1 * ψ_x z.2))
          = ∫ z in localizedCylinder d T B, -(u z * (deriv ψ_t z.1 * ψ_x z.2)) :=
            (integral_neg _).symm
        _ ≤ ∫ z in localizedCylinder d T B, u z * |deriv ψ_t z.1| * ψ_x z.2 := by
            refine integral_mono_ae htime_ibp.1.neg habs_int ?_
            filter_upwards [hu_nn_cyl] with z huz
            have h2 : 0 ≤ u z * ψ_x z.2 :=
              mul_nonneg huz (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
            calc -(u z * (deriv ψ_t z.1 * ψ_x z.2))
                = (-deriv ψ_t z.1) * (u z * ψ_x z.2) := by ring
              _ ≤ |deriv ψ_t z.1| * (u z * ψ_x z.2) := mul_le_mul_of_nonneg_right (neg_le_abs _) h2
              _ = u z * |deriv ψ_t z.1| * ψ_x z.2 := by ring
    linarith
  have hflux_le : ∫ z in spaceTimeSlab d T,
        inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) ≤
      ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖ψ_t z.1 • ∇ ψ_x z.2‖ := by
    have hloc : ∫ z in spaceTimeSlab d T,
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) =
        ∫ z in localizedCylinder d T B,
          inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (ψ_t z.1 • ∇ ψ_x z.2) := by
      have hloc1 : ∫ z in spaceTimeSlab d T,
            inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) =
          ∫ z in localizedCylinder d T B,
            inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (halfSpaceWeakGrad φ z) := by
        refine setIntegral_spaceTimeSlab_eq_localizedCylinder_of_ae ?_
        have hgrad0 := halfSpaceWeakGrad_ae_eq_zero_of_notMem_openBall2B hB hφ_adm fun t _ x hx ↦ by
          dsimp only [φ, ψ_x]
          rw [separableSpaceTime_apply, paperSpatialProfile_eq_zero_of_le_norm hB hx.le,
            zero_pow (by omega), mul_zero]
        filter_upwards [hgrad0] with z hz hx; rw [hz hx, inner_zero_right]
      rw [hloc1]
      refine integral_congr_ae ?_
      filter_upwards [ae_mono (Measure.restrict_mono
        (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _)) le_rfl)
        (halfSpaceWeakGrad_separableSpaceTime_ae_eq hB hψt_cd.continuous.continuousOn hψt_zero
          hψx_cd hψx_supp)] with z hz
      rw [hz]
    rw [hloc]
    have hA_p'_int := integrableOn_flux_norm_rpow_localizedCylinder (B := B) hp hAc hAp
      hu.2.2.2.2.1 hu.2.2.1
    have _ : IsFiniteMeasure (volume.restrict (localizedCylinder d T B)) :=
      isFiniteMeasure_restrict.2 (volume_localizedCylinder_lt_top' d T B).ne
    have hsub_K : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B) :=
      Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall
    have hμ_ac : volume.restrict (localizedCylinder d T B) ≪
        volume.restrict (Set.Ioi 0 ×ˢ Set.univ) :=
      (Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _))
        le_rfl).absolutelyContinuous
    have hu_m : AEStronglyMeasurable u (volume.restrict (localizedCylinder d T B)) :=
      ((hu.2.2.1.1 _ (isCompact_closedBall 0 (2 * B))).mono_measure
        (Measure.restrict_mono hsub_K le_rfl)).aestronglyMeasurable
    have hAm : AEStronglyMeasurable (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z))
        (volume.restrict (localizedCylinder d T B)) :=
      hAc.aestronglyMeasurable_comp hμ_ac hu_m
        ((hu.2.2.1.slabWeakGrad_memLp (isCompact_closedBall 0 (2 * B))).mono_measure
          (Measure.restrict_mono hsub_K le_rfl)).aestronglyMeasurable hu_nn_cyl
    have hA_Lp : MemLp (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z))
        (ENNReal.ofReal (p / (p - 1))) (volume.restrict (localizedCylinder d T B)) := by
      rw [← MeasureTheory.integrable_norm_rpow_iff hAm (ENNReal.ofReal_pos.mpr hp'0).ne'
        ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp'0.le]
      exact hA_p'_int
    have hA_L1 : IntegrableOn (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖)
        (localizedCylinder d T B) volume :=
      (hA_Lp.integrable (by simpa using ENNReal.ofReal_le_ofReal hp'_gt.le)).norm
    have hg_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ ψ_t z.1 • ∇ ψ_x z.2) :=
      (hψt_cd.continuous.comp continuous_fst).smul
        (((hψx_cd.of_le (by simp)).continuous_gradient one_ne_zero).comp continuous_snd)
    have hrhs_int : IntegrableOn
        (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ * ‖ψ_t z.1 • ∇ ψ_x z.2‖)
        (localizedCylinder d T B) volume :=
      integrableOn_mul_continuousOn_Icc_closedBall hA_L1 hg_cont.norm.continuousOn
    have hlhs_int : IntegrableOn
        (fun z ↦ inner ℝ (A z.1 z.2 (u z) (slabWeakGrad T u z)) (ψ_t z.1 • ∇ ψ_x z.2))
        (localizedCylinder d T B) volume :=
      hrhs_int.mono' (hAm.inner hg_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z ↦ by
          simpa [Real.norm_eq_abs] using abs_real_inner_le_norm _ _)
    exact integral_mono_ae hlhs_int hrhs_int
      (Filter.Eventually.of_forall fun z ↦ real_inner_le_norm _ _)
  simpa only [φ, separableSpaceTime_apply] using hweak.le.trans (add_le_add hflux_le htime_le)

/-- Linear a priori estimate (`\label{estiA}`) for general Carathéodory fluxes satisfying
power coercivity (1.10), testing the weak formulation against `paperTestPhi B T (1 - γ) k η`. -/
theorem estiA_caratheodory {d : ℕ} {p q γ c₃ B T η : ℝ} {k : ℕ}
    (hB : 0 < B) (hT : 0 < T) (hp : 1 < p) (hq : 0 < q) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hk2 : 2 ≤ k) (hη : 2 + (1 - γ) < η)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    (hu : IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u) :
    Real.Gamma (1 - γ) * ∫ z in localizedCylinder d T B,
        u z ^ q * paperTildePhi B T (k : ℝ) η z ≤
      (∫ z in localizedCylinder d T B,
          ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
            ‖∇ (fun y ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (z.1, y)) z.2‖) +
        ∫ z in localizedCylinder d T B,
          u z * |deriv (fun t ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (t, z.2)) z.1| := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hk1 : 1 ≤ k := by omega
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  let ψ_t : ℝ → ℝ := MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)
  have hψt_cd : ContDiff ℝ 1 ψ_t := contDiff_one_timePart_paperTestPhi hT hδ0 hδ1 (by linarith)
  have hψt_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ ψ_t t := fun t _ ↦ by
    dsimp only [ψ_t]
    rw [(riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 (by linarith)).2 t]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
      (Real.Gamma_pos_of_pos (by linarith)).le) (Real.rpow_nonneg hT.le _))
      (timeCutoffPower_nonneg T (η - δ) t)
  have hψt_zero : ∀ t, T ≤ t → ψ_t t = 0 :=
    fun t ht ↦ timePart_paperTestPhi_eq_zero_of_ge hT hδ0 hδ1 (by linarith) ht
  have hlin := linear_weak_inequality_separable hB hT hp hk1 hAc hAp hu hψt_cd hψt_nn hψt_zero
  have hLHS : Real.Gamma (1 - γ) * ∫ z in spaceTimeSlab d T,
        MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
          (ψ_t z.1 * paperSpatialProfile B z.2 ^ k) =
      Real.Gamma (1 - γ) * ∫ z in localizedCylinder d T B,
        u z ^ q * paperTildePhi B T (k : ℝ) η z := by
    have heq : (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
          MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
            (ψ_t z.1 * paperSpatialProfile B z.2 ^ k)) =
        fun z ↦ MeasureTheory.riemannLiouvilleIntegral (1 - γ) 0 (fun s ↦ u (s, z.2) ^ q) z.1 *
          paperTestPhi B T (1 - γ) (k : ℝ) η z := by
      ext z; rw [paperTestPhi_eq_separableSpaceTime_nat, separableSpaceTime_apply]
    rw [heq]
    exact gamma_mul_integral_riemannLiouville_mul_paperTestPhi_eq hB hT hq hγ0 hγ1 hk_ge2 hη hu.2.1
  have hgrad_eq : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (z.1, y)) z.2 =
        ψ_t z.1 • ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B y ^ k) z.2 := by
    intro z
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (z.1, y)) =
        fun y ↦ separableSpaceTime ψ_t (fun x : EuclideanSpace ℝ (Fin d) ↦
          paperSpatialProfile B x ^ k) (z.1, y) := by
      ext y; rw [paperTestPhi_eq_separableSpaceTime_nat]
    rw [hfun, gradient_separableSpaceTime]
  have hderiv_eq : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      |deriv (fun t ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (t, z.2)) z.1| =
        |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k := fun z ↦ by
    have hfun : (fun t ↦ paperTestPhi B T (1 - γ) (k : ℝ) η (t, z.2)) =
        fun t ↦ paperSpatialProfile B z.2 ^ k * ψ_t t := by
      ext t; rw [paperTestPhi_apply, Real.rpow_natCast]
    rw [hfun, deriv_const_mul _ (hψt_cd.differentiable one_ne_zero z.1), abs_mul,
      abs_of_nonneg (pow_nonneg (paperSpatialProfile_nonneg B z.2) k), mul_comm]
  rw [hLHS] at hlin
  refine hlin.trans_eq ?_
  congr 1
  · exact setIntegral_congr_fun (measurableSet_localizedCylinder d T B) fun z _ ↦ by
      rw [hgrad_eq z]
  · exact setIntegral_congr_fun (measurableSet_localizedCylinder d T B) fun z _ ↦ by
      rw [hderiv_eq z, mul_assoc]

/-- Multiplicative Hölder bound for the temporal term $I_2$ against `paperTestPhi`:
$$\int_{\mathcal{B}_{T,B}} u |\partial_t \varphi| \le
\Bigl(\int_{\mathcal{B}_{T,B}} u^q \tilde{\varphi}\Bigr)^{1/q}
\Bigl(\int_{\mathcal{B}_{T,B}} \varphi_1^k \varphi_2^{-1/(q-1)}
  |D_{t|T}^{1+\delta}\varphi_2|^{q/(q-1)}\Bigr)^{(q-1)/q}.$$ -/
theorem integral_u_mul_abs_deriv_paperTestPhi_le {d : ℕ} {q δ B T η : ℝ} {k : ℕ}
    (hT : 0 < T) (hq : 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hk1 : 1 ≤ k) (hη : (1 + δ) * (q / (q - 1)) + 1 < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    ∫ z in localizedCylinder d T B,
        u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1| ≤
      (∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ (1 / q) *
        (∫ z in localizedCylinder d T B,
            paperSpatialProfile B z.2 ^ (k : ℝ) * timeCutoffPower T η z.1 ^ (-1 / (q - 1)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| ^ (q / (q - 1))) ^ ((q - 1) / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hq'_pos : 0 < q / (q - 1) := div_pos hq0 hq1
  have hq'_gt : 1 < q / (q - 1) := (one_lt_div hq1).mpr (by linarith)
  have hconj : q.HolderConjugate (q / (q - 1)) :=
    (Real.holderConjugate_iff_eq_conjExponent hq).mpr rfl
  have hη1δ : 1 + δ < η := by nlinarith
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let ψ_t : ℝ → ℝ := MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)
  have hψt_cd : ContDiff ℝ 1 ψ_t := contDiff_one_timePart_paperTestPhi hT hδ0 hδ1 hη1δ
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    u z * paperTildePhi B T (k : ℝ) η z ^ (1 / q)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q)) *
      timeCutoffPower T η z.1 ^ (-1 / q) *
      |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) z.1|
  have hf_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] f := by
    filter_upwards [hu_nn_cyl] with z huz
    refine mul_nonneg huz (Real.rpow_nonneg ?_ _)
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
      (timeCutoffPower_nonneg T η z.1)
  have hg_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] g :=
    Filter.Eventually.of_forall fun z ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _)) (abs_nonneg _)
  have hfg_ae :
      (fun z ↦ u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1|) =ᵐ[
        volume.restrict (localizedCylinder d T B)] fun z ↦ f z * g z := by
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B)] with z hz
    have hder : |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1| =
        paperSpatialProfile B z.2 ^ (k : ℝ) *
          |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
            (timeCutoffPower T η) z.1| := by
      have hfun : (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) =
          fun t ↦ paperSpatialProfile B z.2 ^ (k : ℝ) * ψ_t t := by
        ext t; rw [paperTestPhi_apply]
      rw [hfun, deriv_const_mul _ (hψt_cd.differentiable one_ne_zero z.1),
        deriv_timePart_paperTestPhi, abs_mul, abs_neg,
        abs_of_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)]
    have hφ2_pos : 0 < timeCutoffPower T η z.1 := by
      rw [timeCutoffPower_of_le hT η hz.1.2.le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)) _
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    rw [hder]
    rcases eq_or_lt_of_le hφ1_nn with h0 | hpos
    · dsimp only [f, g]
      simp only [paperTildePhi_apply, ← h0, Real.zero_rpow hk0.ne',
        Real.zero_rpow (one_div_pos.mpr hq0).ne',
        Real.zero_rpow (mul_pos hk0 (div_pos hq1 hq0)).ne', zero_mul, mul_zero]
    · have h1 : paperSpatialProfile B z.2 ^ ((k : ℝ) * (1 / q)) *
          paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q)) =
          paperSpatialProfile B z.2 ^ (k : ℝ) := by
        rw [← Real.rpow_add hpos]; congr 1; field_simp [hq0.ne']; ring
      have h2 : timeCutoffPower T η z.1 ^ (1 / q) * timeCutoffPower T η z.1 ^ (-1 / q) = 1 := by
        rw [← Real.rpow_add hφ2_pos, show 1 / q + -1 / q = 0 by ring, Real.rpow_zero]
      dsimp only [f, g]
      rw [paperTildePhi_apply, Real.mul_rpow (Real.rpow_nonneg hpos.le _) hφ2_pos.le,
        ← Real.rpow_mul hpos.le]
      calc u z * (paperSpatialProfile B z.2 ^ (k : ℝ) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1|)
          = u z * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (1 / q)) *
                paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q))) * 1 *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| := by rw [h1]; ring
        _ = u z * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (1 / q)) *
                paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q))) *
              (timeCutoffPower T η z.1 ^ (1 / q) * timeCutoffPower T η z.1 ^ (-1 / q)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| := by rw [h2]
        _ = u z * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (1 / q)) *
                timeCutoffPower T η z.1 ^ (1 / q)) *
              (paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q)) *
                timeCutoffPower T η z.1 ^ (-1 / q) *
                |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                  (timeCutoffPower T η) z.1|) := by ring
  have hf_pow_ae : (fun z ↦ f z ^ q) =ᵐ[volume.restrict (localizedCylinder d T B)]
      fun z ↦ u z ^ q * paperTildePhi B T (k : ℝ) η z := by
    filter_upwards [hu_nn_cyl] with z huz
    have htilde_nn : 0 ≤ paperTildePhi B T (k : ℝ) η z := by
      rw [paperTildePhi_apply]
      exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1)
    dsimp only [f]
    rw [Real.mul_rpow huz (Real.rpow_nonneg htilde_nn _), ← Real.rpow_mul htilde_nn,
      one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hg_pow_ae : (fun z ↦ g z ^ (q / (q - 1))) =ᵐ[volume.restrict (localizedCylinder d T B)]
      fun z ↦ paperSpatialProfile B z.2 ^ (k : ℝ) * timeCutoffPower T η z.1 ^ (-1 / (q - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
          (timeCutoffPower T η) z.1| ^ (q / (q - 1)) := by
    filter_upwards with z
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    have hφ2_nn : 0 ≤ timeCutoffPower T η z.1 := timeCutoffPower_nonneg T η z.1
    dsimp only [g]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hφ1_nn _) (Real.rpow_nonneg hφ2_nn _))
        (abs_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hφ1_nn _) (Real.rpow_nonneg hφ2_nn _),
      ← Real.rpow_mul hφ1_nn,
      show (k : ℝ) * ((q - 1) / q) * (q / (q - 1)) = (k : ℝ) by field_simp [hq0.ne', hq1.ne'],
      ← Real.rpow_mul hφ2_nn,
      show -1 / q * (q / (q - 1)) = -1 / (q - 1) by field_simp [hq0.ne', hq1.ne']]
  have htilde_cont : Continuous (paperTildePhi (d := d) B T (k : ℝ) η) :=
    (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hk0.le).mul ((continuous_timeCutoffPower T (by linarith)).comp continuous_fst)
  have hu_m : AEStronglyMeasurable u (volume.restrict (localizedCylinder d T B)) :=
    ((hu_2q _ (isCompact_closedBall 0 (2 * B))).mono_measure
      (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall)
        le_rfl)).aestronglyMeasurable
  have hf_m : AEStronglyMeasurable f (volume.restrict (localizedCylinder d T B)) :=
    hu_m.mul
      ((htilde_cont.aestronglyMeasurable.aemeasurable.pow_const (1 / q)).aestronglyMeasurable)
  have hf_Lp : MemLp f (ENNReal.ofReal q) (volume.restrict (localizedCylinder d T B)) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq0.le]
    have hprod := integrableOn_mul_continuousOn_Icc_closedBall
      (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn)
      htilde_cont.continuousOn
    refine hprod.congr ?_
    filter_upwards [hf_nn, hf_pow_ae] with z hfn hfp
    rw [← hfp, Real.norm_of_nonneg hfn]
  have hg_contOn : ContinuousOn g (localizedCylinder d T B) := by
    have h1 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1) / q))) (localizedCylinder d T B) :=
      (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr (mul_nonneg hk0.le (div_nonneg hq1.le hq0.le))).continuousOn
    have h2 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        timeCutoffPower T η z.1 ^ (-1 / q)) (localizedCylinder d T B) := by
      refine (((continuous_timeCutoffPower T (by linarith)).comp
        continuous_fst).continuousOn).rpow_const fun z hz ↦ Or.inl ?_
      change timeCutoffPower T η z.1 ≠ 0
      rw [timeCutoffPower_of_le hT η hz.1.2.le]
      exact (Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)) _).ne'
    have h3 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) z.1|)
        (localizedCylinder d T B) := by
      have hcd2 := (riemannLiouvilleDerivRightTwo_timeCutoffPower hT hδ0 hδ1 hη1δ).1
      have hcont2 : Continuous (MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
          (timeCutoffPower T η)) := by
        have heq : MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) =
            iteratedDeriv 2 (MeasureTheory.riemannLiouvilleIntegralRight (1 - δ) T
              (timeCutoffPower T η)) :=
          funext (riemannLiouvilleDerivRightOrder_two_eq_iteratedDeriv δ T (timeCutoffPower T η))
        rw [heq]; exact hcd2.continuous_iteratedDeriv 2 le_rfl
      exact (hcont2.abs.comp continuous_fst).continuousOn
    exact (h1.mul h2).mul h3
  have hg_Lp : MemLp g (ENNReal.ofReal (q / (q - 1)))
      (volume.restrict (localizedCylinder d T B)) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff
      (hg_contOn.aestronglyMeasurable (measurableSet_localizedCylinder d T B))
      (ENNReal.ofReal_pos.mpr hq'_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq'_pos.le]
    have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η - δ) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
    have hcap_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ (k : ℝ) *
          ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1)) *
            T ^ (-(1 + δ) * (q / (q - 1))) *
            (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1))))) :=
      (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr hk0.le).mul (continuous_const.mul
        (((continuous_const.sub (continuous_id.div_const T)).rpow_const
          fun _ ↦ Or.inr (by linarith)).comp continuous_fst))
    have hcap_int : IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ (k : ℝ) *
          ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1)) *
            T ^ (-(1 + δ) * (q / (q - 1))) *
            (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1)))))
        (localizedCylinder d T B) volume :=
      (hcap_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall 0 (2 * B)))).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
    refine hcap_int.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hg_nn, hg_pow_ae] with
      z hz hgn hgp
    rw [Real.norm_of_nonneg hgn, hgp]
    have hpos : 0 < 1 - z.1 / T := sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)
    rw [timeCutoffPower_of_le hT η hz.1.2.le,
      riemannLiouvilleDerivRightTwo_timeCutoffPower_of_mem_Icc hT hδ0 hδ1 hη1δ
        (Ioo_subset_Icc_self hz.1),
      abs_of_pos (mul_pos (mul_pos hG (Real.rpow_pos_of_pos hT _)) (Real.rpow_pos_of_pos hpos _)),
      ← Real.rpow_mul hpos.le,
      Real.mul_rpow (mul_nonneg hG.le (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow hG.le (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hpos.le]
    have hcomb : (1 - z.1 / T) ^ (η * (-1 / (q - 1))) *
        (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1))) =
        (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1))) := by
      rw [← Real.rpow_add hpos,
        show η * (-1 / (q - 1)) + (η - δ - 1) * (q / (q - 1)) = η - (δ + 1) * (q / (q - 1)) by
          field_simp [hq1.ne']; ring]
    calc paperSpatialProfile B z.2 ^ (k : ℝ) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1)) *
              T ^ (-(1 + δ) * (q / (q - 1))) * (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1))))
        = paperSpatialProfile B z.2 ^ (k : ℝ) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1)) *
              T ^ (-(1 + δ) * (q / (q - 1))) *
              ((1 - z.1 / T) ^ (η * (-1 / (q - 1))) *
                (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1))))) := by rw [hcomb]
      _ = paperSpatialProfile B z.2 ^ (k : ℝ) * (1 - z.1 / T) ^ (η * (-1 / (q - 1))) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1)) *
              T ^ (-(1 + δ) * (q / (q - 1))) *
              (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1)))) := by ring
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_Lp hg_Lp
  rwa [← integral_congr_ae hfg_ae, integral_congr_ae hf_pow_ae, integral_congr_ae hg_pow_ae,
    show 1 / (q / (q - 1)) = (q - 1) / q by field_simp [hq0.ne', hq1.ne']] at hholder

/-- Weighted Young absorption bound for the temporal term $I_2$ (`\label{conditionI1}`):
for any weight $w > 0$, there exists $C > 0$ depending only on $(q, w)$ such that
$$\int_{\mathcal{B}_{T,B}} u |\partial_t \varphi| \le
w \int_{\mathcal{B}_{T,B}} u^q \tilde{\varphi} +
C \int_{\mathcal{B}_{T,B}} \varphi_1^k \varphi_2^{-1/(q-1)}
  |D_{t|T}^{1+\delta}\varphi_2|^{q/(q-1)}.$$ -/
theorem conditionI1_bound {q w : ℝ} (hq : 1 < q) (hw : 0 < w) :
    ∃ C > 0, ∀ {d : ℕ} {δ B T η : ℝ} {k : ℕ}
      {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
      0 < T → 0 < δ → δ < 1 → 1 ≤ k →
      (1 + δ) * (q / (q - 1)) + 1 < η →
      MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u →
      (∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) →
      ∫ z in localizedCylinder d T B,
          u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1| ≤
        w * (∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) +
          C * ∫ z in localizedCylinder d T B,
            paperSpatialProfile B z.2 ^ (k : ℝ) * timeCutoffPower T η z.1 ^ (-1 / (q - 1)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| ^ (q / (q - 1)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  let C : ℝ := (q / (q - 1))⁻¹ * (w * q) ^ (-((q / (q - 1)) - 1))
  refine ⟨C, by positivity, fun {d δ B T η k u} hT hδ0 hδ1 hk1 hη hu_2q hu_nn ↦ ?_⟩
  have hhold :=
    integral_u_mul_abs_deriv_paperTestPhi_le (B := B) hT hq hδ0 hδ1 hk1 hη hu_2q hu_nn
  let A_int : ℝ := ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let B_int : ℝ := ∫ z in localizedCylinder d T B,
    paperSpatialProfile B z.2 ^ (k : ℝ) * timeCutoffPower T η z.1 ^ (-1 / (q - 1)) *
      |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
        (timeCutoffPower T η) z.1| ^ (q / (q - 1))
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hA_nn : 0 ≤ A_int := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_cyl] with z huz
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg huz q)
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1))
  have hB_nn : 0 ≤ B_int :=
    setIntegral_nonneg (measurableSet_localizedCylinder d T B) fun z _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
        (Real.rpow_nonneg (abs_nonneg _) _)
  have hy := weighted_young_le hq hw (Real.rpow_nonneg hA_nn (1 / q))
    (Real.rpow_nonneg hB_nn ((q - 1) / q))
  rw [← Real.rpow_mul hA_nn, one_div_mul_cancel hq0.ne', Real.rpow_one,
    ← Real.rpow_mul hB_nn, show (q - 1) / q * (q / (q - 1)) = 1 by field_simp [hq0.ne', hq1.ne'],
    Real.rpow_one] at hy
  exact hhold.trans hy

end LinearEstimates

end Papers.arxiv_2110_00729

end
