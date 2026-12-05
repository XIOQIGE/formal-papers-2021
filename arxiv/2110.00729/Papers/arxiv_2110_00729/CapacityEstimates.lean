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

public import Papers.arxiv_2110_00729.AprioriEstimates
public import Papers.arxiv_2110_00729.ShiftedFluxEstimates
public import Papers.arxiv_2110_00729.SpatialCapacityDensity

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2110_00729.CriticalMemoryShell
import Papers.arxiv_2110_00729.Preliminaries
import Papers.arxiv_2110_00729.TestCutoffs
import Papers.arxiv_2110_00729.TimeIntegrationByParts
import Papers.arxiv_2110_00729.WeakSolution

/-!
# Unified Section 3 Capacity Estimates with α-Cancellation

This module combines the linear a priori estimate (`estiA_caratheodory`), temporal absorption
(`conditionI1_bound`), and shifted-multiplier flux estimate (`flux_linear_bound_separable`) with
the exact spatial and temporal capacity scaling bounds from `TestCutoffs` to derive the combined
Section 3 inequalities (`\label{2000}`, `\label{newweaksolution5}`, `\label{2001}`) of
Kirane–Fino–Kerbal (`arXiv:2110.00729v1`), in which the auxiliary parameter $\alpha$ cancels
identically from all spatial-temporal scaling factors under standard Lean axioms.

## Main declarations

* Capacity scaling factors (`Papers.arxiv_2110_00729`):
  `capacityFactorOne`, `capacityFactorTwo`, `capacityFactorOne_rpow`, `capacityFactorTwo_rpow`.
* Combined Section 3 capacity bounds:
  `capacity_multiplicative_bound`, `capacity_critical_qc_bound`, `capacity_subcritical_bound`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3,
  `\label{2000}`, `\label{newweaksolution5}`, `\label{2001}` (`main.tex:523–625`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

section ScalingFactors

/-- Temporal-capacity scaling factor $B^{d (q - 1) / q} T^{(q - 1) / q - (\delta + 1)}$ for
the $I_2$ capacity term. -/
@[expose]
def capacityFactorOne (d : ℕ) (q δ B T : ℝ) : ℝ :=
  B ^ ((d : ℝ) * (q - 1) / q) * T ^ ((q - 1) / q - (δ + 1))

/-- Unapplied definitional unfolding of `capacityFactorOne`. -/
theorem capacityFactorOne_def (d : ℕ) (q δ B T : ℝ) :
    capacityFactorOne d q δ B T =
      B ^ ((d : ℝ) * (q - 1) / q) * T ^ ((q - 1) / q - (δ + 1)) := rfl

/-- Pointwise evaluation of `capacityFactorOne`. -/
@[simp, grind =]
theorem capacityFactorOne_apply (d : ℕ) (q δ B T : ℝ) :
    capacityFactorOne d q δ B T =
      B ^ ((d : ℝ) * (q - 1) / q) * T ^ ((q - 1) / q - (δ + 1)) := rfl

/-- `capacityFactorOne` is nonnegative whenever `0 < B` and `0 < T`. -/
theorem capacityFactorOne_nonneg (d : ℕ) (q δ : ℝ) {B T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    0 ≤ capacityFactorOne d q δ B T :=
  mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)

/-- Spatial-flux capacity scaling factor
$B^{d (q - p + 1) / q - p} T^{(q - p + 1) / q - \delta}$ for the $K_1, K_3$ capacity terms. -/
@[expose]
def capacityFactorTwo (d : ℕ) (p q δ B T : ℝ) : ℝ :=
  B ^ ((d : ℝ) * (q - p + 1) / q - p) * T ^ ((q - p + 1) / q - δ)

/-- Unapplied definitional unfolding of `capacityFactorTwo`. -/
theorem capacityFactorTwo_def (d : ℕ) (p q δ B T : ℝ) :
    capacityFactorTwo d p q δ B T =
      B ^ ((d : ℝ) * (q - p + 1) / q - p) * T ^ ((q - p + 1) / q - δ) := rfl

/-- Pointwise evaluation of `capacityFactorTwo`. -/
@[simp, grind =]
theorem capacityFactorTwo_apply (d : ℕ) (p q δ B T : ℝ) :
    capacityFactorTwo d p q δ B T =
      B ^ ((d : ℝ) * (q - p + 1) / q - p) * T ^ ((q - p + 1) / q - δ) := rfl

/-- `capacityFactorTwo` is nonnegative whenever `0 < B` and `0 < T`. -/
theorem capacityFactorTwo_nonneg (d : ℕ) (p q δ : ℝ) {B T : ℝ} (hB : 0 < B) (hT : 0 < T) :
    0 ≤ capacityFactorTwo d p q δ B T :=
  mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)

/-- Exact scaling identity for `capacityFactorOne` at $B = T^\theta$. -/
theorem capacityFactorOne_rpow (d : ℕ) {q : ℝ} (hq : 1 < q) (δ θ : ℝ) {T : ℝ} (hT : 0 < T) :
    capacityFactorOne d q δ (T ^ θ) T = T ^ (((q - 1) / q) * scalingExp1 d q δ θ) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq).ne'
  have hq1 : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
  rw [capacityFactorOne_apply, ← Real.rpow_mul hT.le, ← Real.rpow_add hT, scalingExp1_def]
  congr 1
  field_simp [hq0, hq1]
  ring

/-- Exact scaling identity for `capacityFactorTwo` at $B = T^\theta$. -/
theorem capacityFactorTwo_rpow (d : ℕ) {p q : ℝ} (hq : p - 1 < q) (δ θ : ℝ) {T : ℝ}
    (hT : 0 < T) (hq0 : q ≠ 0) :
    capacityFactorTwo d p q δ (T ^ θ) T = T ^ (((q - p + 1) / q) * scalingExp2 d p q δ θ) := by
  have hqp : q - p + 1 ≠ 0 := by linarith
  rw [capacityFactorTwo_apply, ← Real.rpow_mul hT.le, ← Real.rpow_add hT, scalingExp2_def]
  congr 1
  field_simp [hq0, hqp]
  ring

/-- Exact scaling identity for `capacityFactorOne` at $B = R^{-\theta} T^\theta$. -/
theorem capacityFactorOne_mul_rpow (d : ℕ) {q : ℝ} (hq : 1 < q) (δ θ : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) :
    capacityFactorOne d q δ (R ^ (-θ) * T ^ θ) T =
      R ^ (-(((d : ℝ) * (q - 1) / q) * θ)) * T ^ (((q - 1) / q) * scalingExp1 d q δ θ) := by
  rw [capacityFactorOne_apply,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hR.le, mul_assoc, ← capacityFactorOne_apply d q δ (T ^ θ) T,
    capacityFactorOne_rpow d hq δ θ hT]
  congr 2
  ring

/-- Exact scaling identity for `capacityFactorTwo` at $B = R^{-\theta} T^\theta$. -/
theorem capacityFactorTwo_mul_rpow (d : ℕ) {p q : ℝ} (hq : p - 1 < q) (δ θ : ℝ) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hq0 : q ≠ 0) :
    capacityFactorTwo d p q δ (R ^ (-θ) * T ^ θ) T =
      R ^ (-(((d : ℝ) * (q - p + 1) / q - p) * θ)) *
        T ^ (((q - p + 1) / q) * scalingExp2 d p q δ θ) := by
  rw [capacityFactorTwo_apply,
    Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hT.le _),
    ← Real.rpow_mul hR.le, mul_assoc, ← capacityFactorTwo_apply d p q δ (T ^ θ) T,
    capacityFactorTwo_rpow d hq δ θ hT hq0]
  congr 2
  ring

end ScalingFactors

section HolderCapacityHelpers

private lemma annulus_rpow_fluxCap_holder_le {d : ℕ} {p q r δ B T η : ℝ} {k : ℕ}
    (hT : 0 < T) (hp : 1 < p) (hr0 : 0 < r) (hrq : r < q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk2 : 2 ≤ k) (hkp : p ≤ (k : ℝ))
    (hk_s : p * q / (q - r) < (k : ℝ)) (hη : δ * (q / (q - r)) + 1 < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
        u z ^ r * MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) z.1 *
          spatialGradCapDensity p B k z.2 ≤
      (k : ℝ) ^ p *
        (∫ z in Set.Ioo 0 T ×ˢ annulusB d B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ (r / q) *
        (∫ z in localizedCylinder d T B,
            paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
              ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
              timeCutoffPower T η z.1 ^ (-r / (q - r)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
                (timeCutoffPower T η) z.1| ^ (q / (q - r))) ^ ((q - r) / q) := by
  have hq0 : 0 < q := hr0.trans hrq
  have hqr : 0 < q - r := sub_pos.mpr hrq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr1_gt : 1 < q / r := (one_lt_div hr0).mpr hrq
  have hr1_pos : 0 < q / r := div_pos hq0 hr0
  have hr2_pos : 0 < q / (q - r) := div_pos hq0 hqr
  have hconj : (q / r).HolderConjugate (q / (q - r)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr1_gt]
    field_simp [hr0.ne', hqr.ne']
  have hδη : δ < η := by
    have hq_ge : 1 < q / (q - r) := (one_lt_div hqr).mpr (by linarith)
    nlinarith
  let ψ_t : ℝ → ℝ := MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)
  have hψt_eq : ψ_t = fun t ↦ (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) *
      timeCutoffPower T (η - δ) t :=
    funext (riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 hδη).2
  have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hψt_nn : ∀ t, 0 ≤ ψ_t t := fun t ↦ by
    rw [hψt_eq]
    exact mul_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hT.le _))
      (timeCutoffPower_nonneg T (η - δ) t)
  have hψt_cont : Continuous ψ_t := by
    rw [hψt_eq]
    exact continuous_const.mul (continuous_timeCutoffPower T (by linarith))
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Ioo 0 T ×ˢ annulusB d B
  have hSm : MeasurableSet S := measurableSet_Ioo.prod (measurableSet_annulusB d B)
  have hS_sub : S ⊆ localizedCylinder d T B :=
    Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B)
  have hu_nn_S : ∀ᵐ z ∂volume.restrict S, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (hS_sub.trans (localizedCylinder_subset_spaceTimeSlab d T B))
      le_rfl) hu_nn
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    u z ^ r * paperTildePhi B T (k : ℝ) η z ^ (r / q)
  let e_k : ℝ := (k : ℝ) - p - (k : ℝ) * (r / q)
  have he_k_pos : 0 < e_k := by
    have heq : e_k = (q - r) / q * ((k : ℝ) - p * q / (q - r)) := by
      dsimp [e_k]; field_simp [hq0.ne', hqr.ne']; ring
    rw [heq]
    exact mul_pos (div_pos hqr hq0) (sub_pos.mpr hk_s)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (k : ℝ) ^ p * paperSpatialProfile B z.2 ^ e_k * ‖∇ (paperSpatialProfile B) z.2‖ ^ p *
      timeCutoffPower T η z.1 ^ (-r / q) * |ψ_t z.1|
  have hf_nn : 0 ≤ᵐ[volume.restrict S] f := by
    filter_upwards [hu_nn_S] with z huz
    refine mul_nonneg (Real.rpow_nonneg huz r) (Real.rpow_nonneg ?_ _)
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
      (timeCutoffPower_nonneg T η z.1)
  have hg_nn : 0 ≤ᵐ[volume.restrict S] g :=
    Filter.Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hk0.le _)
        (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _))
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
      (abs_nonneg _)
  have hp_lt_s : p < p * q / (q - r) := by rw [lt_div_iff₀ hqr]; nlinarith
  have hkp_ne : (k : ℝ) - p ≠ 0 := by linarith [hk_s, hp_lt_s]
  have hfg_ae : (fun z ↦ u z ^ r * ψ_t z.1 * spatialGradCapDensity p B k z.2) =ᵐ[
      volume.restrict S] fun z ↦ f z * g z := by
    filter_upwards [ae_restrict_mem hSm] with z hz
    have hφ2_pos : 0 < timeCutoffPower T η z.1 := by
      rw [timeCutoffPower_of_le hT η hz.1.2.le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)) _
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    dsimp only [f, g]
    rw [spatialGradCapDensity_eq_mul_pow hp hkp z.2, abs_of_nonneg (hψt_nn z.1)]
    rcases eq_or_lt_of_le hφ1_nn with h0 | hpos
    · simp only [paperTildePhi_apply, ← h0, Real.zero_rpow hk0.ne',
        Real.zero_rpow (div_pos hr0 hq0).ne', Real.zero_rpow he_k_pos.ne',
        Real.zero_rpow hkp_ne, zero_mul, mul_zero]
    · have h1 : paperSpatialProfile B z.2 ^ ((k : ℝ) * (r / q)) *
          paperSpatialProfile B z.2 ^ e_k = paperSpatialProfile B z.2 ^ ((k : ℝ) - p) := by
        rw [← Real.rpow_add hpos]; congr 1; dsimp [e_k]; ring
      have h2 : timeCutoffPower T η z.1 ^ (r / q) * timeCutoffPower T η z.1 ^ (-r / q) = 1 := by
        rw [← Real.rpow_add hφ2_pos, show r / q + -r / q = 0 by ring, Real.rpow_zero]
      rw [paperTildePhi_apply, Real.mul_rpow (Real.rpow_nonneg hpos.le _) hφ2_pos.le,
        ← Real.rpow_mul hpos.le]
      calc u z ^ r * ψ_t z.1 * ((k : ℝ) ^ p * paperSpatialProfile B z.2 ^ ((k : ℝ) - p) *
              ‖∇ (paperSpatialProfile B) z.2‖ ^ p)
          = u z ^ r * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (r / q)) *
                paperSpatialProfile B z.2 ^ e_k) * 1 *
              ((k : ℝ) ^ p * ‖∇ (paperSpatialProfile B) z.2‖ ^ p * ψ_t z.1) := by rw [h1]; ring
        _ = u z ^ r * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (r / q)) *
                paperSpatialProfile B z.2 ^ e_k) *
              (timeCutoffPower T η z.1 ^ (r / q) * timeCutoffPower T η z.1 ^ (-r / q)) *
              ((k : ℝ) ^ p * ‖∇ (paperSpatialProfile B) z.2‖ ^ p * ψ_t z.1) := by rw [h2]
        _ = u z ^ r * (paperSpatialProfile B z.2 ^ ((k : ℝ) * (r / q)) *
                timeCutoffPower T η z.1 ^ (r / q)) *
              ((k : ℝ) ^ p * paperSpatialProfile B z.2 ^ e_k * ‖∇ (paperSpatialProfile B) z.2‖ ^ p *
                timeCutoffPower T η z.1 ^ (-r / q) * ψ_t z.1) := by ring
  have hf_pow_ae : (fun z ↦ f z ^ (q / r)) =ᵐ[volume.restrict S]
      fun z ↦ u z ^ q * paperTildePhi B T (k : ℝ) η z := by
    filter_upwards [hu_nn_S] with z huz
    have htilde_nn : 0 ≤ paperTildePhi B T (k : ℝ) η z := by
      rw [paperTildePhi_apply]
      exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1)
    dsimp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg huz r) (Real.rpow_nonneg htilde_nn _),
      ← Real.rpow_mul huz, ← Real.rpow_mul htilde_nn,
      show r * (q / r) = q by field_simp [hr0.ne'],
      show (r / q) * (q / r) = 1 by field_simp [hr0.ne', hq0.ne'], Real.rpow_one]
  let cap : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
      ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
      timeCutoffPower T η z.1 ^ (-r / (q - r)) * |ψ_t z.1| ^ (q / (q - r))
  have hg_pow_ae : (fun z ↦ g z ^ (q / (q - r))) =ᵐ[volume.restrict S]
      fun z ↦ (k : ℝ) ^ (p * (q / (q - r))) * cap z := by
    filter_upwards with z
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    have hφ2_nn : 0 ≤ timeCutoffPower T η z.1 := timeCutoffPower_nonneg T η z.1
    dsimp only [g, cap]
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0.le _)
          (Real.rpow_nonneg hφ1_nn _)) (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg hφ2_nn _)) (abs_nonneg _),
      Real.mul_rpow (mul_nonneg (mul_nonneg (Real.rpow_nonneg hk0.le _)
          (Real.rpow_nonneg hφ1_nn _)) (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg hφ2_nn _),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hφ1_nn _))
        (Real.rpow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg hk0.le _) (Real.rpow_nonneg hφ1_nn _),
      ← Real.rpow_mul hk0.le, ← Real.rpow_mul hφ1_nn,
      show e_k * (q / (q - r)) = (k : ℝ) - p * q / (q - r) by
        dsimp [e_k]; field_simp [hq0.ne', hqr.ne']; ring,
      ← Real.rpow_mul (norm_nonneg _),
      show p * (q / (q - r)) = p * q / (q - r) by ring,
      ← Real.rpow_mul hφ2_nn,
      show -r / q * (q / (q - r)) = -r / (q - r) by field_simp [hq0.ne', hqr.ne']]
    ring
  have htilde_cont : Continuous (paperTildePhi (d := d) B T (k : ℝ) η) :=
    (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hk0.le).mul ((continuous_timeCutoffPower T (by linarith)).comp continuous_fst)
  have hu_m : AEStronglyMeasurable u (volume.restrict S) :=
    (aestronglyMeasurable_cyl_of_localLp (B := B) hu_2q).mono_measure
      (Measure.restrict_mono hS_sub le_rfl)
  have hf_m : AEStronglyMeasurable f (volume.restrict S) :=
    ((hu_m.aemeasurable.pow_const r).aestronglyMeasurable).mul
      ((htilde_cont.aestronglyMeasurable.aemeasurable.pow_const (r / q)).aestronglyMeasurable)
  have huq_tilde_int : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T (k : ℝ) η z)
      (localizedCylinder d T B) volume := by
    have hq_int := integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn
    exact integrableOn_mul_continuousOn_Icc_closedBall hq_int htilde_cont.continuousOn
  have hf_Lp : MemLp f (ENNReal.ofReal (q / r)) (volume.restrict S) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.mpr hr1_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr1_pos.le]
    refine (huq_tilde_int.mono_set hS_sub).congr ?_
    filter_upwards [hf_nn, hf_pow_ae] with z hfn hfp
    rw [← hfp, Real.norm_of_nonneg hfn]
  have hg_contOn : ContinuousOn g (localizedCylinder d T B) := by
    have h1 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        (k : ℝ) ^ p * paperSpatialProfile B z.2 ^ e_k * ‖∇ (paperSpatialProfile B) z.2‖ ^ p)
        (localizedCylinder d T B) :=
      ((continuous_const.mul (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp
          continuous_snd).rpow_const fun _ ↦ Or.inr he_k_pos.le)).mul
        ((((contDiff_paperSpatialProfile B (n := 1)).continuous_gradient one_ne_zero).comp
          continuous_snd).norm.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn
    have h2 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        timeCutoffPower T η z.1 ^ (-r / q)) (localizedCylinder d T B) := by
      refine (((continuous_timeCutoffPower T (by linarith)).comp
        continuous_fst).continuousOn).rpow_const fun z hz ↦ Or.inl ?_
      change timeCutoffPower T η z.1 ≠ 0
      rw [timeCutoffPower_of_le hT η hz.1.2.le]
      exact (Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)) _).ne'
    have h3 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦ |ψ_t z.1|)
        (localizedCylinder d T B) :=
      (hψt_cont.abs.comp continuous_fst).continuousOn
    exact (h1.mul h2).mul h3
  have hcap_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
      paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
        ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
        ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (q / (q - r)) *
          T ^ (-δ * (q / (q - r))) *
          (1 - z.1 / T) ^ (η - δ * (q / (q - r))))) :=
    ((((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr (sub_pos.mpr hk_s).le).mul
      ((((contDiff_paperSpatialProfile B (n := 1)).continuous_gradient one_ne_zero).comp
        continuous_snd).norm.rpow_const fun _ ↦ Or.inr (by positivity))).mul
      (continuous_const.mul (((continuous_const.sub (continuous_id.div_const T)).rpow_const
        fun _ ↦ Or.inr (by linarith)).comp continuous_fst))
  have hcap_int_cyl : IntegrableOn cap (localizedCylinder d T B) volume := by
    have hbase : IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
          ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
          ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (q / (q - r)) *
            T ^ (-δ * (q / (q - r))) *
            (1 - z.1 / T) ^ (η - δ * (q / (q - r)))))
        (localizedCylinder d T B) volume :=
      (hcap_cont.continuousOn.integrableOn_compact
        (isCompact_Icc.prod (isCompact_closedBall 0 (2 * B)))).mono_set
        (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
    refine hbase.congr ?_
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B)] with z hz
    have hpos : 0 < 1 - z.1 / T := sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)
    dsimp only [cap]
    rw [timeCutoffPower_of_le hT η hz.1.2.le, hψt_eq]
    dsimp only
    rw [timeCutoffPower_of_le hT (η - δ) hz.1.2.le,
      abs_of_pos (mul_pos (mul_pos hG (Real.rpow_pos_of_pos hT _)) (Real.rpow_pos_of_pos hpos _)),
      ← Real.rpow_mul hpos.le,
      Real.mul_rpow (mul_nonneg hG.le (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow hG.le (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hpos.le]
    have hcomb : (1 - z.1 / T) ^ (η * (-r / (q - r))) *
        (1 - z.1 / T) ^ ((η - δ) * (q / (q - r))) =
        (1 - z.1 / T) ^ (η - δ * (q / (q - r))) := by
      rw [← Real.rpow_add hpos,
        show η * (-r / (q - r)) + (η - δ) * (q / (q - r)) = η - δ * (q / (q - r)) by
          field_simp [hqr.ne']; ring]
    calc paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
            ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (q / (q - r)) *
              T ^ (-δ * (q / (q - r))) * (1 - z.1 / T) ^ (η - δ * (q / (q - r))))
        = paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
            ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (q / (q - r)) *
              T ^ (-δ * (q / (q - r))) *
              ((1 - z.1 / T) ^ (η * (-r / (q - r))) *
                (1 - z.1 / T) ^ ((η - δ) * (q / (q - r))))) := by rw [hcomb]
      _ = paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - r)) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - r)) *
            (1 - z.1 / T) ^ (η * (-r / (q - r))) *
            ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (q / (q - r)) *
              T ^ (-δ * (q / (q - r))) * (1 - z.1 / T) ^ ((η - δ) * (q / (q - r)))) := by ring
  have hg_Lp : MemLp g (ENNReal.ofReal (q / (q - r))) (volume.restrict S) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff
      ((hg_contOn.mono hS_sub).aestronglyMeasurable hSm)
      (ENNReal.ofReal_pos.mpr hr2_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr2_pos.le]
    refine ((hcap_int_cyl.mono_set hS_sub).const_mul ((k : ℝ) ^ (p * (q / (q - r))))).congr ?_
    filter_upwards [hg_nn, hg_pow_ae] with z hgn hgp
    rw [← hgp, Real.norm_of_nonneg hgn]
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_Lp hg_Lp
  rw [← integral_congr_ae hfg_ae, integral_congr_ae hf_pow_ae, integral_congr_ae hg_pow_ae,
    show 1 / (q / r) = r / q by field_simp [hr0.ne', hq0.ne'],
    show 1 / (q / (q - r)) = (q - r) / q by field_simp [hqr.ne', hq0.ne'],
    integral_const_mul] at hholder
  have hcap_nn : 0 ≤ ∫ z in S, cap z :=
    setIntegral_nonneg hSm fun z _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _) (Real.rpow_nonneg (norm_nonneg _) _))
      (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _)) (Real.rpow_nonneg (abs_nonneg _) _)
  have hcap_mono : ∫ z in S, cap z ≤ ∫ z in localizedCylinder d T B, cap z :=
    setIntegral_mono_set hcap_int_cyl
      (Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
        (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
        (Real.rpow_nonneg (abs_nonneg _) _))
      hS_sub.eventuallySubset
  have hY_nn : 0 ≤ ∫ z in S, u z ^ q * paperTildePhi B T (k : ℝ) η z := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_S] with z huz
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg huz q)
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1))
  have hconst_pow : ((k : ℝ) ^ (p * (q / (q - r)))) ^ ((q - r) / q) = (k : ℝ) ^ p := by
    rw [← Real.rpow_mul hk0.le, show p * (q / (q - r)) * ((q - r) / q) = p by
      field_simp [hq0.ne', hqr.ne']]
  calc ∫ z in S, u z ^ r * ψ_t z.1 * spatialGradCapDensity p B k z.2
      ≤ (∫ z in S, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ (r / q) *
          ((k : ℝ) ^ (p * (q / (q - r))) * ∫ z in S, cap z) ^ ((q - r) / q) := hholder
    _ = (k : ℝ) ^ p * (∫ z in S, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ (r / q) *
          (∫ z in S, cap z) ^ ((q - r) / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hk0.le _) hcap_nn, hconst_pow]; ring
    _ ≤ (k : ℝ) ^ p * (∫ z in S, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ (r / q) *
          (∫ z in localizedCylinder d T B, cap z) ^ ((q - r) / q) := by
        gcongr

private lemma temporal_perturbed_holder_le {d : ℕ} {q α δ B T η : ℝ} {k : ℕ}
    (hT : 0 < T) (hq : 1 < q) (hα0 : -1 < α) (hα1 : α < 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hk1 : 1 ≤ k) (hη : (1 + δ) * (q / (q - 1 - α)) + 1 < η)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    ∫ z in localizedCylinder d T B,
        u z ^ (α + 1) *
          |deriv (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)) z.1| *
          paperSpatialProfile B z.2 ^ k ≤
      (∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
          ((α + 1) / q) *
        (∫ z in localizedCylinder d T B,
            paperSpatialProfile B z.2 ^ (k : ℝ) *
              timeCutoffPower T η z.1 ^ (-(α + 1) / (q - 1 - α)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| ^ (q / (q - 1 - α))) ^ ((q - 1 - α) / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hα1_pos : 0 < α + 1 := by linarith
  have hden : 0 < q - 1 - α := by linarith
  have hden_gt : α + 1 < q := by linarith
  have hr1_gt : 1 < q / (α + 1) := (one_lt_div hα1_pos).mpr hden_gt
  have hr1_pos : 0 < q / (α + 1) := div_pos hq0 hα1_pos
  have hr2_pos : 0 < q / (q - 1 - α) := div_pos hq0 hden
  have hconj : (q / (α + 1)).HolderConjugate (q / (q - 1 - α)) := by
    rw [Real.holderConjugate_iff_eq_conjExponent hr1_gt]
    field_simp [hα1_pos.ne', hden.ne']
    ring
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hη1δ : 1 + δ < η := by
    have hr2_gt : 1 < q / (q - 1 - α) := (one_lt_div hden).mpr (by linarith)
    nlinarith
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    u z ^ (α + 1) * paperTildePhi B T (k : ℝ) η z ^ ((α + 1) / q)
  let g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q)) *
      timeCutoffPower T η z.1 ^ (-(α + 1) / q) *
      |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) z.1|
  have hf_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] f := by
    filter_upwards [hu_nn_cyl] with z huz
    refine mul_nonneg (Real.rpow_nonneg huz _) (Real.rpow_nonneg ?_ _)
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
      (timeCutoffPower_nonneg T η z.1)
  have hg_nn : 0 ≤ᵐ[volume.restrict (localizedCylinder d T B)] g :=
    Filter.Eventually.of_forall fun z ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _)) (abs_nonneg _)
  have hfg_ae : (fun z ↦ u z ^ (α + 1) *
        |deriv (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)) z.1| *
        paperSpatialProfile B z.2 ^ k) =ᵐ[volume.restrict (localizedCylinder d T B)]
      fun z ↦ f z * g z := by
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B)] with z hz
    have hφ2_pos : 0 < timeCutoffPower T η z.1 := by
      rw [timeCutoffPower_of_le hT η hz.1.2.le]
      exact Real.rpow_pos_of_pos (sub_pos.mpr ((div_lt_one hT).mpr hz.1.2)) _
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    rw [deriv_timePart_paperTestPhi, abs_neg, ← Real.rpow_natCast (paperSpatialProfile B z.2) k]
    rcases eq_or_lt_of_le hφ1_nn with h0 | hpos
    · dsimp only [f, g]
      simp only [paperTildePhi_apply, ← h0, Real.zero_rpow hk0.ne',
        Real.zero_rpow (div_pos hα1_pos hq0).ne',
        Real.zero_rpow (mul_pos hk0 (div_pos hden hq0)).ne', zero_mul, mul_zero]
    · have h1 : paperSpatialProfile B z.2 ^ ((k : ℝ) * ((α + 1) / q)) *
          paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q)) =
          paperSpatialProfile B z.2 ^ (k : ℝ) := by
        rw [← Real.rpow_add hpos]; congr 1; field_simp [hq0.ne']; ring
      have h2 : timeCutoffPower T η z.1 ^ ((α + 1) / q) *
          timeCutoffPower T η z.1 ^ (-(α + 1) / q) = 1 := by
        rw [← Real.rpow_add hφ2_pos, show (α + 1) / q + -(α + 1) / q = 0 by ring, Real.rpow_zero]
      dsimp only [f, g]
      rw [paperTildePhi_apply, Real.mul_rpow (Real.rpow_nonneg hpos.le _) hφ2_pos.le,
        ← Real.rpow_mul hpos.le]
      calc u z ^ (α + 1) * |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
              (timeCutoffPower T η) z.1| * paperSpatialProfile B z.2 ^ (k : ℝ)
          = u z ^ (α + 1) * (paperSpatialProfile B z.2 ^ ((k : ℝ) * ((α + 1) / q)) *
                paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q))) * 1 *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| := by rw [h1]; ring
        _ = u z ^ (α + 1) * (paperSpatialProfile B z.2 ^ ((k : ℝ) * ((α + 1) / q)) *
                paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q))) *
              (timeCutoffPower T η z.1 ^ ((α + 1) / q) *
                timeCutoffPower T η z.1 ^ (-(α + 1) / q)) *
              |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                (timeCutoffPower T η) z.1| := by rw [h2]
        _ = u z ^ (α + 1) * (paperSpatialProfile B z.2 ^ ((k : ℝ) * ((α + 1) / q)) *
                timeCutoffPower T η z.1 ^ ((α + 1) / q)) *
              (paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q)) *
                timeCutoffPower T η z.1 ^ (-(α + 1) / q) *
                |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
                  (timeCutoffPower T η) z.1|) := by ring
  have hf_pow_ae : (fun z ↦ f z ^ (q / (α + 1))) =ᵐ[volume.restrict (localizedCylinder d T B)]
      fun z ↦ u z ^ q * paperTildePhi B T (k : ℝ) η z := by
    filter_upwards [hu_nn_cyl] with z huz
    have htilde_nn : 0 ≤ paperTildePhi B T (k : ℝ) η z := by
      rw [paperTildePhi_apply]
      exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1)
    dsimp only [f]
    rw [Real.mul_rpow (Real.rpow_nonneg huz _) (Real.rpow_nonneg htilde_nn _),
      ← Real.rpow_mul huz, ← Real.rpow_mul htilde_nn,
      show (α + 1) * (q / (α + 1)) = q by field_simp [hα1_pos.ne'],
      show (α + 1) / q * (q / (α + 1)) = 1 by field_simp [hα1_pos.ne', hq0.ne'], Real.rpow_one]
  have hg_pow_ae : (fun z ↦ g z ^ (q / (q - 1 - α))) =ᵐ[
      volume.restrict (localizedCylinder d T B)] fun z ↦
      paperSpatialProfile B z.2 ^ (k : ℝ) * timeCutoffPower T η z.1 ^ (-(α + 1) / (q - 1 - α)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
          (timeCutoffPower T η) z.1| ^ (q / (q - 1 - α)) := by
    filter_upwards with z
    have hφ1_nn : 0 ≤ paperSpatialProfile B z.2 := paperSpatialProfile_nonneg B z.2
    have hφ2_nn : 0 ≤ timeCutoffPower T η z.1 := timeCutoffPower_nonneg T η z.1
    dsimp only [g]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hφ1_nn _) (Real.rpow_nonneg hφ2_nn _))
        (abs_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg hφ1_nn _) (Real.rpow_nonneg hφ2_nn _),
      ← Real.rpow_mul hφ1_nn,
      show (k : ℝ) * ((q - 1 - α) / q) * (q / (q - 1 - α)) = (k : ℝ) by
        field_simp [hq0.ne', hden.ne'],
      ← Real.rpow_mul hφ2_nn,
      show -(α + 1) / q * (q / (q - 1 - α)) = -(α + 1) / (q - 1 - α) by
        field_simp [hq0.ne', hden.ne']]
  have htilde_cont : Continuous (paperTildePhi (d := d) B T (k : ℝ) η) :=
    (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr hk0.le).mul ((continuous_timeCutoffPower T (by linarith)).comp continuous_fst)
  have hu_m : AEStronglyMeasurable u (volume.restrict (localizedCylinder d T B)) :=
    aestronglyMeasurable_cyl_of_localLp hu_2q
  have hf_m : AEStronglyMeasurable f (volume.restrict (localizedCylinder d T B)) :=
    ((hu_m.aemeasurable.pow_const _).aestronglyMeasurable).mul
      ((htilde_cont.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable)
  have hf_Lp : MemLp f (ENNReal.ofReal (q / (α + 1)))
      (volume.restrict (localizedCylinder d T B)) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff hf_m (ENNReal.ofReal_pos.mpr hr1_pos).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr1_pos.le]
    have hprod := integrableOn_mul_continuousOn_Icc_closedBall
      (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn)
      htilde_cont.continuousOn
    refine hprod.congr ?_
    filter_upwards [hf_nn, hf_pow_ae] with z hfn hfp
    rw [← hfp, Real.norm_of_nonneg hfn]
  have hg_contOn : ContinuousOn g (localizedCylinder d T B) := by
    have h1 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ ((k : ℝ) * ((q - 1 - α) / q))) (localizedCylinder d T B) :=
      (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr (mul_nonneg hk0.le (div_nonneg hden.le hq0.le))).continuousOn
    have h2 : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        timeCutoffPower T η z.1 ^ (-(α + 1) / q)) (localizedCylinder d T B) := by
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
  have hg_Lp : MemLp g (ENNReal.ofReal (q / (q - 1 - α)))
      (volume.restrict (localizedCylinder d T B)) := by
    rw [← MeasureTheory.integrable_norm_rpow_iff
      (hg_contOn.aestronglyMeasurable (measurableSet_localizedCylinder d T B))
      (ENNReal.ofReal_pos.mpr hr2_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr2_pos.le]
    have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η - δ) :=
      div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
    have hcap_cont : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ (k : ℝ) *
          ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1 - α)) *
            T ^ (-(1 + δ) * (q / (q - 1 - α))) *
            (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1 - α))))) :=
      (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
        fun _ ↦ Or.inr hk0.le).mul (continuous_const.mul
        (((continuous_const.sub (continuous_id.div_const T)).rpow_const
          fun _ ↦ Or.inr (by linarith)).comp continuous_fst))
    have hcap_int : IntegrableOn (fun z : ℝ × EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B z.2 ^ (k : ℝ) *
          ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1 - α)) *
            T ^ (-(1 + δ) * (q / (q - 1 - α))) *
            (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1 - α)))))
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
    have hcomb : (1 - z.1 / T) ^ (η * (-(α + 1) / (q - 1 - α))) *
        (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1 - α))) =
        (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1 - α))) := by
      rw [← Real.rpow_add hpos,
        show η * (-(α + 1) / (q - 1 - α)) + (η - δ - 1) * (q / (q - 1 - α)) =
          η - (δ + 1) * (q / (q - 1 - α)) by field_simp [hden.ne']; ring]
    calc paperSpatialProfile B z.2 ^ (k : ℝ) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1 - α)) *
              T ^ (-(1 + δ) * (q / (q - 1 - α))) *
              (1 - z.1 / T) ^ (η - (δ + 1) * (q / (q - 1 - α))))
        = paperSpatialProfile B z.2 ^ (k : ℝ) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1 - α)) *
              T ^ (-(1 + δ) * (q / (q - 1 - α))) *
              ((1 - z.1 / T) ^ (η * (-(α + 1) / (q - 1 - α))) *
                (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1 - α))))) := by rw [hcomb]
      _ = paperSpatialProfile B z.2 ^ (k : ℝ) *
            (1 - z.1 / T) ^ (η * (-(α + 1) / (q - 1 - α))) *
            ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ (q / (q - 1 - α)) *
              T ^ (-(1 + δ) * (q / (q - 1 - α))) *
              (1 - z.1 / T) ^ ((η - δ - 1) * (q / (q - 1 - α)))) := by ring
  have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hconj hf_nn hg_nn hf_Lp hg_Lp
  rwa [← integral_congr_ae hfg_ae, integral_congr_ae hf_pow_ae, integral_congr_ae hg_pow_ae,
    show 1 / (q / (α + 1)) = (α + 1) / q by field_simp [hα1_pos.ne', hq0.ne'],
    show 1 / (q / (q - 1 - α)) = (q - 1 - α) / q by field_simp [hden.ne', hq0.ne']] at hholder

end HolderCapacityHelpers

section CombinedCapacityEstimates

private lemma integral_rpow_mul_paperTildePhi_nonneg {d : ℕ} {B T η q : ℝ} {k : ℕ}
    {S : Set (ℝ × EuclideanSpace ℝ (Fin d))} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ᵐ z ∂volume.restrict S, 0 ≤ u z) :
    0 ≤ ∫ z in S, u z ^ q * paperTildePhi B T (k : ℝ) η z := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu_nn] with z huz
  rw [paperTildePhi_apply]
  exact mul_nonneg (Real.rpow_nonneg huz q)
    (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
      (timeCutoffPower_nonneg T η z.1))

/-- Master multiplicative Section 3 capacity estimate with exact $\alpha$-cancellation:
controls $Y = \int_{\mathcal{B}_{T,B}} u^q \tilde{\varphi}$ in terms of $Y$, the annular integral
$Y_\Delta = \int_{(0, T) \times \Delta(B)} u^q \tilde{\varphi}$, and the scaling factors
`capacityFactorOne` and `capacityFactorTwo`. -/
theorem capacity_multiplicative_bound {d : ℕ} {p q γ c₃ : ℝ} (hp : 1 < p)
    (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₃ : 0 < c₃) :
    ∃ (α : ℝ) (k : ℕ) (η C : ℝ),
      -1 < α ∧ α < 0 ∧ 2 ≤ k ∧ 2 + (1 - γ) < η ∧ 0 < C ∧
      ∀ {B T : ℝ}
        {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
        0 < B → 0 < T →
        IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
        IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
        ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z ≤
          C *
            ((∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
                (1 / q) * capacityFactorOne d q (1 - γ) B T +
              (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
                  u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ ((p - 1) / q) *
                capacityFactorTwo d p q (1 - γ) B T +
              (∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
                  (((α + 1) / q) * ((p - 1) / p)) *
                (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
                    u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
                  (((1 - α) * (p - 1) / q) * (1 / p)) *
                capacityFactorOne d q (1 - γ) B T ^ ((p - 1) / p) *
                capacityFactorTwo d p q (1 - γ) B T ^ (1 / p)) := by
  set δ := 1 - γ
  have hδ0 : 0 < δ := sub_pos.mpr hγ1
  have hδ1 : δ < 1 := by dsimp [δ]; linarith
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  have hqp_pos : 0 < q - p + 1 := by linarith
  have hqp_div : 1 < q / (p - 1) := (one_lt_div hp1).mpr hqp
  let mα : ℝ := max (-1) (max (1 - p) (1 - q / (p - 1)))
  have hmα_neg : mα < 0 := max_lt (by norm_num) (max_lt (by linarith) (by linarith))
  let α : ℝ := mα / 2
  have hα_gt_m : mα < α := by dsimp [α]; linarith
  have hα_lt : α < 0 := div_neg_of_neg_of_pos hmα_neg two_pos
  have hα_gt1 : -1 < α := lt_of_le_of_lt (le_max_left _ _) hα_gt_m
  have hα_gtp : 1 - p < α := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hα_gt_m
  have hα_gtq : 1 - q / (p - 1) < α :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hα_gt_m
  have hr1_pos : 0 < p - 1 + α := by linarith
  have hr1_lt : p - 1 + α < q := by linarith
  have hD1 : 0 < q - (p - 1 + α) := sub_pos.mpr hr1_lt
  have hr3_pos : 0 < (1 - α) * (p - 1) := mul_pos (by linarith) hp1
  have hr3_lt : (1 - α) * (p - 1) < q := by
    linarith [(lt_div_iff₀ hp1).mp (by linarith : 1 - α < q / (p - 1))]
  have hD3 : 0 < q - (1 - α) * (p - 1) := sub_pos.mpr hr3_lt
  have hD2 : 0 < q - 1 - α := by linarith
  obtain ⟨k, hk_gt⟩ := exists_nat_gt
    (max (max (2 : ℝ) p) (max (p * q / (q - (p - 1 + α))) (p * q / (q - (1 - α) * (p - 1)))))
  have hk2_r : (2 : ℝ) < (k : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hk_gt
  have hk2 : 2 ≤ k := by exact_mod_cast hk2_r.le
  have hkp : p ≤ (k : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hk_gt.le
  have hk_s1 : p * q / (q - (p - 1 + α)) < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hk_gt
  have hk_s3 : p * q / (q - (1 - α) * (p - 1)) < (k : ℝ) :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hk_gt
  let η : ℝ := 1 + max (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
    (max ((1 + δ) * (q / (q - 1 - α)) + 1)
      (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
  have hη_2δ : 2 + δ < η := by
    have h1 := le_max_left (2 + δ) ((1 + δ) * (q / (q - 1)) + 1)
    have h2 := le_max_left (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
      (max ((1 + δ) * (q / (q - 1 - α)) + 1)
        (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
    dsimp only [η]; linarith
  have hη_I2 : (1 + δ) * (q / (q - 1)) + 1 < η := by
    have h1 := le_max_right (2 + δ) ((1 + δ) * (q / (q - 1)) + 1)
    have h2 := le_max_left (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
      (max ((1 + δ) * (q / (q - 1 - α)) + 1)
        (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
    dsimp only [η]; linarith
  have hη_K2 : (1 + δ) * (q / (q - 1 - α)) + 1 < η := by
    have h1 := le_max_left ((1 + δ) * (q / (q - 1 - α)) + 1)
      (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1))
    have h2 := le_max_right (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
      (max ((1 + δ) * (q / (q - 1 - α)) + 1)
        (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
    dsimp only [η]; linarith
  have hη_K1 : δ * (q / (q - (p - 1 + α))) + 1 < η := by
    have h1 := le_max_left (δ * (q / (q - (p - 1 + α))) + 1)
      (δ * (q / (q - (1 - α) * (p - 1))) + 1)
    have h2 := le_max_right ((1 + δ) * (q / (q - 1 - α)) + 1)
      (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1))
    have h3 := le_max_right (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
      (max ((1 + δ) * (q / (q - 1 - α)) + 1)
        (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
    dsimp only [η]; linarith
  have hη_K3 : δ * (q / (q - (1 - α) * (p - 1))) + 1 < η := by
    have h1 := le_max_right (δ * (q / (q - (p - 1 + α))) + 1)
      (δ * (q / (q - (1 - α) * (p - 1))) + 1)
    have h2 := le_max_right ((1 + δ) * (q / (q - 1 - α)) + 1)
      (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1))
    have h3 := le_max_right (max (2 + δ) ((1 + δ) * (q / (q - 1)) + 1))
      (max ((1 + δ) * (q / (q - 1 - α)) + 1)
        (max (δ * (q / (q - (p - 1 + α))) + 1) (δ * (q / (q - (1 - α) * (p - 1))) + 1)))
    dsimp only [η]; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨C_I2, hCI2, hcap_I2⟩ := localizedCylinder_temporal_capacity_bound_conj (d := d)
    hq1 hδ0 hδ1 hk_pos hη_I2
  obtain ⟨C_K2, hCK2, hcap_K2⟩ := localizedCylinder_temporal_capacity_bound_perturbed (d := d)
    hq1 hα_gt1 hα_lt hδ0 hδ1 hk_pos hη_K2
  have hk_s1' : p * q / (q - p + 1 - α) < (k : ℝ) := by
    simpa [show q - p + 1 - α = q - (p - 1 + α) by ring] using hk_s1
  have hη_K1' : δ * (q / (q - p + 1 - α)) + 1 < η := by
    simpa [show q - p + 1 - α = q - (p - 1 + α) by ring] using hη_K1
  obtain ⟨C_K1, hCK1, hcap_K1⟩ := localizedCylinder_spatiotemporal_capacity_bound_perturbed_one
    (d := d) hp hqp hα_gtp hα_lt hδ0 hδ1 hk_s1' hη_K1'
  obtain ⟨C_K3, hCK3, hcap_K3⟩ := localizedCylinder_spatiotemporal_capacity_bound_perturbed_two
    (d := d) hp hα_lt hr3_lt hδ0 hδ1 hk_s3 hη_K3
  obtain ⟨C_flux, hCflux, hflux⟩ := flux_linear_bound_separable hp hc₃ hα_gt1 hα_gtp hα_lt
  have hG_pos : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos hδ0
  let c0 : ℝ := C_I2 ^ ((q - 1) / q)
  let c1 : ℝ := C_flux * ((k : ℝ) ^ p * C_K1 ^ ((q - p + 1 - α) / q)) ^ ((p - 1) / p) *
    ((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p)
  let c2 : ℝ := C_flux * (C_K2 ^ ((q - 1 - α) / q)) ^ ((p - 1) / p) *
    ((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p)
  have hc0 : 0 < c0 := Real.rpow_pos_of_pos hCI2 _
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  let C : ℝ := max c0 (max c1 c2) / Real.Gamma (1 - γ)
  refine ⟨α, k, η, C, hα_gt1, hα_lt, hk2, hη_2δ, by positivity,
    fun {B T A u₀ u} hB hT hAc hAp hu ↦ ?_⟩
  have hΔ_sub : Set.Ioo 0 T ×ˢ annulusB d B ⊆ localizedCylinder d T B :=
    Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B)
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have hu_nn_Δ : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ annulusB d B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hΔ_sub le_rfl) hu_nn_cyl
  let Y : ℝ := ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let Y_Δ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  have hY_nn : 0 ≤ Y := integral_rpow_mul_paperTildePhi_nonneg hu_nn_cyl
  have hY_Δ_nn : 0 ≤ Y_Δ := integral_rpow_mul_paperTildePhi_nonneg hu_nn_Δ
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
  have hestiA := estiA_caratheodory hB hT hp hq0 hγ0 hγ1 hk2 hη_2δ hAc hAp hu
  change Real.Gamma (1 - γ) * Y ≤ _ at hestiA
  have hI2_hold := integral_u_mul_abs_deriv_paperTestPhi_le (B := B) hT hq1 hδ0 hδ1
    (by omega : 1 ≤ k) hη_I2 hu.2.1 hu.2.2.2.2.1
  have hI2_cap := hcap_I2 B T hB hT
  have hI2_le : ∫ z in localizedCylinder d T B,
        u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1| ≤
      c0 * (Y ^ (1 / q) * capacityFactorOne d q δ B T) := by
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_localizedCylinder d T B)
        fun z _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
          (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
      hI2_cap (div_nonneg hq_sub1.le hq0.le)
    rw [Real.mul_rpow (mul_nonneg hCI2.le (pow_nonneg hB.le d)) (Real.rpow_nonneg hT.le _),
      Real.mul_rpow hCI2.le (pow_nonneg hB.le d), ← Real.rpow_natCast B d,
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le,
      show (d : ℝ) * ((q - 1) / q) = (d : ℝ) * (q - 1) / q by ring,
      show (1 - (δ + 1) * q / (q - 1)) * ((q - 1) / q) = (q - 1) / q - (δ + 1) by
        field_simp [hq0.ne', hq_sub1.ne']] at hpow
    calc ∫ z in localizedCylinder d T B,
          u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1|
        ≤ Y ^ (1 / q) * (C_I2 ^ ((q - 1) / q) * B ^ ((d : ℝ) * (q - 1) / q) *
            T ^ ((q - 1) / q - (δ + 1))) :=
          hI2_hold.trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY_nn _))
      _ = c0 * (Y ^ (1 / q) * capacityFactorOne d q δ B T) := by
          dsimp only [c0]; rw [capacityFactorOne_apply]; ring
  have hflux_bd := hflux hB hT hq hα_gtq hγ0 hγ1 hk2 hkp hAc hAp hu hψt_cd hψt_nn hψt_zero
  let K₁ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    u z ^ (p - 1 + α) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  let K₂ : ℝ := ∫ z in localizedCylinder d T B,
    u z ^ (α + 1) * |deriv ψ_t z.1| * paperSpatialProfile B z.2 ^ k
  let K₃ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
    u z ^ ((1 - α) * (p - 1)) * ψ_t z.1 * spatialGradCapDensity p B k z.2
  have hK1_nn : 0 ≤ K₁ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
      hu_nn_Δ] with z hz huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
      (spatialGradCapDensity_nonneg p B k z.2)
  have hK2_nn : 0 ≤ K₂ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nn_cyl] with z huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (abs_nonneg _))
      (pow_nonneg (paperSpatialProfile_nonneg B z.2) k)
  have hK3_nn : 0 ≤ K₃ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_annulusB d B)),
      hu_nn_Δ] with z hz huz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg huz _) (hψt_nn z.1 (Ioo_subset_Icc_self hz.1)))
      (spatialGradCapDensity_nonneg p B k z.2)
  have hK1_le : K₁ ≤ ((k : ℝ) ^ p * C_K1 ^ ((q - p + 1 - α) / q)) *
      Y_Δ ^ ((p - 1 + α) / q) *
      (B ^ ((d : ℝ) * (q - p + 1 - α) / q - p) * T ^ ((q - p + 1 - α) / q - δ)) := by
    have hhold := annulus_rpow_fluxCap_holder_le (B := B) hT hp hr1_pos hr1_lt hδ0 hδ1 hk2 hkp
      hk_s1 hη_K1 hu.2.1 hu.2.2.2.2.1
    have hcap1 : ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ ((k : ℝ) - p * q / (q - (p - 1 + α))) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - (p - 1 + α))) *
            timeCutoffPower T η z.1 ^ (-(p - 1 + α) / (q - (p - 1 + α))) *
            |ψ_t z.1| ^ (q / (q - (p - 1 + α))) ≤
        C_K1 * B ^ ((d : ℝ) - p * q / (q - p + 1 - α)) *
          T ^ (1 - δ * q / (q - p + 1 - α)) := by
      simpa only [show q - (p - 1 + α) = q - p + 1 - α by ring,
        show -(p - 1 + α) / (q - p + 1 - α) = -(p - 1 + α) / (q - p + 1 - α) by rfl] using
        hcap_K1 B T hB hT
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_localizedCylinder d T B)
        fun z _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
      hcap1 (div_nonneg (by linarith : 0 ≤ q - p + 1 - α) hq0.le)
    rw [Real.mul_rpow (mul_nonneg hCK1.le (Real.rpow_nonneg hB.le _)) (Real.rpow_nonneg hT.le _),
      Real.mul_rpow hCK1.le (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hT.le,
      show ((d : ℝ) - p * q / (q - p + 1 - α)) * ((q - p + 1 - α) / q) =
        (d : ℝ) * (q - p + 1 - α) / q - p by
        field_simp [hq0.ne', (by linarith : q - p + 1 - α ≠ 0)],
      show (1 - δ * q / (q - p + 1 - α)) * ((q - p + 1 - α) / q) = (q - p + 1 - α) / q - δ by
        field_simp [hq0.ne', (by linarith : q - p + 1 - α ≠ 0)]] at hpow
    have hhold' : K₁ ≤ (k : ℝ) ^ p * Y_Δ ^ ((p - 1 + α) / q) *
        (C_K1 ^ ((q - p + 1 - α) / q) * B ^ ((d : ℝ) * (q - p + 1 - α) / q - p) *
          T ^ ((q - p + 1 - α) / q - δ)) := by
      have hsub := hhold.trans (mul_le_mul_of_nonneg_left
        (by simpa only [show q - (p - 1 + α) = q - p + 1 - α by ring] using hpow)
        (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hY_Δ_nn _)))
      exact hsub
    exact hhold'.trans_eq (by ring)
  have hK3_le : K₃ ≤ ((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) *
      Y_Δ ^ (((1 - α) * (p - 1)) / q) *
      (B ^ ((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) *
        T ^ ((q - (1 - α) * (p - 1)) / q - δ)) := by
    have hhold := annulus_rpow_fluxCap_holder_le (B := B) hT hp hr3_pos hr3_lt hδ0 hδ1 hk2 hkp
      hk_s3 hη_K3 hu.2.1 hu.2.2.2.2.1
    have hcap3 := hcap_K3 B T hB hT
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_localizedCylinder d T B)
        fun z _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
          (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
      hcap3 (div_nonneg hD3.le hq0.le)
    rw [Real.mul_rpow (mul_nonneg hCK3.le (Real.rpow_nonneg hB.le _)) (Real.rpow_nonneg hT.le _),
      Real.mul_rpow hCK3.le (Real.rpow_nonneg hB.le _), ← Real.rpow_mul hB.le,
      ← Real.rpow_mul hT.le,
      show ((d : ℝ) - p * q / (q - (1 - α) * (p - 1))) * ((q - (1 - α) * (p - 1)) / q) =
        (d : ℝ) * (q - (1 - α) * (p - 1)) / q - p by field_simp [hq0.ne', hD3.ne'],
      show (1 - δ * q / (q - (1 - α) * (p - 1))) * ((q - (1 - α) * (p - 1)) / q) =
        (q - (1 - α) * (p - 1)) / q - δ by field_simp [hq0.ne', hD3.ne']] at hpow
    exact (hhold.trans (mul_le_mul_of_nonneg_left hpow
      (mul_nonneg (Real.rpow_nonneg hk_pos.le _) (Real.rpow_nonneg hY_Δ_nn _)))).trans_eq (by ring)
  have hK2_le : K₂ ≤ C_K2 ^ ((q - 1 - α) / q) * Y ^ ((α + 1) / q) *
      (B ^ ((d : ℝ) * (q - 1 - α) / q) * T ^ ((q - 1 - α) / q - (δ + 1))) := by
    have hhold := temporal_perturbed_holder_le (B := B) hT hq1 hα_gt1 hα_lt hδ0 hδ1
      (by omega : 1 ≤ k) hη_K2 hu.2.1 hu.2.2.2.2.1
    have hcap2 := hcap_K2 B T hB hT
    have hpow := Real.rpow_le_rpow (setIntegral_nonneg (measurableSet_localizedCylinder d T B)
        fun z _ ↦ mul_nonneg (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
          (Real.rpow_nonneg (timeCutoffPower_nonneg T η z.1) _))
          (Real.rpow_nonneg (abs_nonneg _) _))
      hcap2 (div_nonneg hD2.le hq0.le)
    rw [Real.mul_rpow (mul_nonneg hCK2.le (pow_nonneg hB.le d)) (Real.rpow_nonneg hT.le _),
      Real.mul_rpow hCK2.le (pow_nonneg hB.le d), ← Real.rpow_natCast B d,
      ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le,
      show (d : ℝ) * ((q - 1 - α) / q) = (d : ℝ) * (q - 1 - α) / q by ring,
      show (1 - (δ + 1) * q / (q - 1 - α)) * ((q - 1 - α) / q) = (q - 1 - α) / q - (δ + 1) by
        field_simp [hq0.ne', hD2.ne']] at hpow
    exact (hhold.trans (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY_nn _))).trans_eq
      (by ring)
  have hK1_K3 : C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
      c1 * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) := by
    have hK1_pow : K₁ ^ ((p - 1) / p) ≤
        ((k : ℝ) ^ p * C_K1 ^ ((q - p + 1 - α) / q)) ^ ((p - 1) / p) *
        (Y_Δ ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
          (B ^ (((d : ℝ) * (q - p + 1 - α) / q - p) * ((p - 1) / p)) *
            T ^ (((q - p + 1 - α) / q - δ) * ((p - 1) / p)))) := by
      have hp_rpow := Real.rpow_le_rpow hK1_nn hK1_le (div_nonneg hp1.le hp0.le)
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hY_Δ_nn _))
          (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_Δ_nn _),
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hY_Δ_nn, ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le] at hp_rpow
      exact hp_rpow.trans_eq (by ring)
    have hK3_pow : K₃ ^ (1 / p) ≤ ((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p) *
        (Y_Δ ^ ((((1 - α) * (p - 1)) / q) * (1 / p)) *
          (B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) *
            T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)))) := by
      have hp_rpow := Real.rpow_le_rpow hK3_nn hK3_le (one_div_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hY_Δ_nn _))
          (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_Δ_nn _),
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hY_Δ_nn, ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le] at hp_rpow
      exact hp_rpow.trans_eq (by ring)
    have hY_comb : Y_Δ ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
        Y_Δ ^ ((((1 - α) * (p - 1)) / q) * (1 / p)) = Y_Δ ^ ((p - 1) / q) := by
      rcases eq_or_lt_of_le hY_Δ_nn with h0 | hpos
      · have he1 : ((p - 1 + α) / q) * ((p - 1) / p) ≠ 0 := by positivity
        have he2 : (((1 - α) * (p - 1)) / q) * (1 / p) ≠ 0 := by positivity
        have he3 : (p - 1) / q ≠ 0 := by positivity
        rw [← h0, Real.zero_rpow he1, Real.zero_rpow he2, Real.zero_rpow he3, mul_zero]
      · rw [← Real.rpow_add hpos]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hB_comb : B ^ (((d : ℝ) * (q - p + 1 - α) / q - p) * ((p - 1) / p)) *
        B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) =
        B ^ ((d : ℝ) * (q - p + 1) / q - p) := by
      rw [← Real.rpow_add hB]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hT_comb : T ^ (((q - p + 1 - α) / q - δ) * ((p - 1) / p)) *
        T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)) =
        T ^ ((q - p + 1) / q - δ) := by
      rw [← Real.rpow_add hT]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hmul := mul_le_mul hK1_pow hK3_pow (Real.rpow_nonneg hK3_nn _) (by positivity)
    calc C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p)
        = C_flux * (K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p)) := mul_assoc _ _ _
      _ ≤ C_flux * ((((k : ℝ) ^ p * C_K1 ^ ((q - p + 1 - α) / q)) ^ ((p - 1) / p) *
            (Y_Δ ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
              (B ^ (((d : ℝ) * (q - p + 1 - α) / q - p) * ((p - 1) / p)) *
                T ^ (((q - p + 1 - α) / q - δ) * ((p - 1) / p))))) *
            (((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p) *
              (Y_Δ ^ ((((1 - α) * (p - 1)) / q) * (1 / p)) *
                (B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) *
                  T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)))))) :=
          mul_le_mul_of_nonneg_left hmul hCflux.le
      _ = c1 * ((Y_Δ ^ (((p - 1 + α) / q) * ((p - 1) / p)) *
              Y_Δ ^ ((((1 - α) * (p - 1)) / q) * (1 / p))) *
            ((B ^ (((d : ℝ) * (q - p + 1 - α) / q - p) * ((p - 1) / p)) *
                B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p))) *
              (T ^ (((q - p + 1 - α) / q - δ) * ((p - 1) / p)) *
                T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p))))) := by
          dsimp only [c1]; ring
      _ = c1 * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) := by
          rw [hY_comb, hB_comb, hT_comb, capacityFactorTwo_apply]
  have hK2_K3 : C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
      c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
        Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
        capacityFactorOne d q δ B T ^ ((p - 1) / p) *
        capacityFactorTwo d p q δ B T ^ (1 / p)) := by
    have hK2_pow : K₂ ^ ((p - 1) / p) ≤ (C_K2 ^ ((q - 1 - α) / q)) ^ ((p - 1) / p) *
        (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
          (B ^ (((d : ℝ) * (q - 1 - α) / q) * ((p - 1) / p)) *
            T ^ (((q - 1 - α) / q - (δ + 1)) * ((p - 1) / p)))) := by
      have hp_rpow := Real.rpow_le_rpow hK2_nn hK2_le (div_nonneg hp1.le hp0.le)
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hY_nn _))
          (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_nn _),
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hY_nn, ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le] at hp_rpow
      exact hp_rpow.trans_eq (by ring)
    have hK3_pow : K₃ ^ (1 / p) ≤ ((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p) *
        (Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          (B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) *
            T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)))) := by
      have hp_rpow := Real.rpow_le_rpow hK3_nn hK3_le (one_div_nonneg.mpr hp0.le)
      rw [Real.mul_rpow (mul_nonneg (by positivity) (Real.rpow_nonneg hY_Δ_nn _))
          (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _)),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hY_Δ_nn _),
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hY_Δ_nn, ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le] at hp_rpow
      exact hp_rpow.trans_eq (by ring)
    have hB_comb : B ^ (((d : ℝ) * (q - 1 - α) / q) * ((p - 1) / p)) *
        B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) =
        B ^ (((d : ℝ) * (q - 1) / q) * ((p - 1) / p)) *
          B ^ (((d : ℝ) * (q - p + 1) / q - p) * (1 / p)) := by
      rw [← Real.rpow_add hB, ← Real.rpow_add hB]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hT_comb : T ^ (((q - 1 - α) / q - (δ + 1)) * ((p - 1) / p)) *
        T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)) =
        T ^ (((q - 1) / q - (δ + 1)) * ((p - 1) / p)) *
          T ^ (((q - p + 1) / q - δ) * (1 / p)) := by
      rw [← Real.rpow_add hT, ← Real.rpow_add hT]; congr 1; field_simp [hp0.ne', hq0.ne']; ring
    have hS1_pow : capacityFactorOne d q δ B T ^ ((p - 1) / p) =
        B ^ (((d : ℝ) * (q - 1) / q) * ((p - 1) / p)) *
          T ^ (((q - 1) / q - (δ + 1)) * ((p - 1) / p)) := by
      rw [capacityFactorOne_apply,
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le]
    have hS2_pow : capacityFactorTwo d p q δ B T ^ (1 / p) =
        B ^ (((d : ℝ) * (q - p + 1) / q - p) * (1 / p)) *
          T ^ (((q - p + 1) / q - δ) * (1 / p)) := by
      rw [capacityFactorTwo_apply,
        Real.mul_rpow (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hT.le _),
        ← Real.rpow_mul hB.le, ← Real.rpow_mul hT.le]
    have hmul := mul_le_mul hK2_pow hK3_pow (Real.rpow_nonneg hK3_nn _) (by positivity)
    calc C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p)
        = C_flux * (K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p)) := mul_assoc _ _ _
      _ ≤ C_flux * (((C_K2 ^ ((q - 1 - α) / q)) ^ ((p - 1) / p) *
            (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              (B ^ (((d : ℝ) * (q - 1 - α) / q) * ((p - 1) / p)) *
                T ^ (((q - 1 - α) / q - (δ + 1)) * ((p - 1) / p))))) *
            (((k : ℝ) ^ p * C_K3 ^ ((q - (1 - α) * (p - 1)) / q)) ^ (1 / p) *
              (Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
                (B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p)) *
                  T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p)))))) :=
          mul_le_mul_of_nonneg_left hmul hCflux.le
      _ = c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
            ((B ^ (((d : ℝ) * (q - 1 - α) / q) * ((p - 1) / p)) *
                B ^ (((d : ℝ) * (q - (1 - α) * (p - 1)) / q - p) * (1 / p))) *
              (T ^ (((q - 1 - α) / q - (δ + 1)) * ((p - 1) / p)) *
                T ^ (((q - (1 - α) * (p - 1)) / q - δ) * (1 / p))))) := by
          dsimp only [c2]; ring
      _ = c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
            capacityFactorOne d q δ B T ^ ((p - 1) / p) *
            capacityFactorTwo d p q δ B T ^ (1 / p)) := by
          rw [hB_comb, hT_comb, hS1_pow, hS2_pow]; ring
  have hsubadd : (K₁ + K₂) ^ ((p - 1) / p) ≤ K₁ ^ ((p - 1) / p) + K₂ ^ ((p - 1) / p) :=
    Real.rpow_add_le_add_rpow hK1_nn hK2_nn (div_nonneg hp1.le hp0.le)
      ((div_le_one hp0).mpr (by linarith))
  have hflux_comb : C_flux * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p) ≤
      c1 * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) +
        c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
          Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          capacityFactorOne d q δ B T ^ ((p - 1) / p) *
          capacityFactorTwo d p q δ B T ^ (1 / p)) := by
    calc C_flux * (K₁ + K₂) ^ ((p - 1) / p) * K₃ ^ (1 / p)
        ≤ C_flux * (K₁ ^ ((p - 1) / p) + K₂ ^ ((p - 1) / p)) * K₃ ^ (1 / p) := by
          gcongr
      _ = C_flux * K₁ ^ ((p - 1) / p) * K₃ ^ (1 / p) +
            C_flux * K₂ ^ ((p - 1) / p) * K₃ ^ (1 / p) := by ring
      _ ≤ _ := add_le_add hK1_K3 hK2_K3
  have hflux_eq : ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
          ‖∇ (fun y ↦ paperTestPhi B T δ (k : ℝ) η (z.1, y)) z.2‖ =
      ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
          ‖ψ_t z.1 • ∇ (fun y ↦ paperSpatialProfile B y ^ k) z.2‖ := by
    refine setIntegral_congr_fun (measurableSet_localizedCylinder d T B) fun z _ ↦ ?_
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ paperTestPhi B T δ (k : ℝ) η (z.1, y)) =
        fun y ↦ separableSpaceTime ψ_t (fun x ↦ paperSpatialProfile B x ^ k) (z.1, y) := by
      ext y; rw [paperTestPhi_eq_separableSpaceTime_nat]
    rw [hfun, gradient_separableSpaceTime]
  have hI1_le : ∫ z in localizedCylinder d T B,
        ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
          ‖∇ (fun y ↦ paperTestPhi B T δ (k : ℝ) η (z.1, y)) z.2‖ ≤
      c1 * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) +
        c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
          Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          capacityFactorOne d q δ B T ^ ((p - 1) / p) *
          capacityFactorTwo d p q δ B T ^ (1 / p)) :=
    hflux_eq.symm ▸ (hflux_bd.trans hflux_comb)
  let M₀ : ℝ := max c0 (max c1 c2)
  have hM₀_nn : 0 ≤ M₀ := le_trans hc0.le (le_max_left _ _)
  have hGamma_le : Real.Gamma (1 - γ) * Y ≤ M₀ *
      (Y ^ (1 / q) * capacityFactorOne d q δ B T +
        Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T +
        Y ^ (((α + 1) / q) * ((p - 1) / p)) *
          Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          capacityFactorOne d q δ B T ^ ((p - 1) / p) *
          capacityFactorTwo d p q δ B T ^ (1 / p)) := by
    calc Real.Gamma (1 - γ) * Y
        ≤ (∫ z in localizedCylinder d T B,
            ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ *
              ‖∇ (fun y ↦ paperTestPhi B T δ (k : ℝ) η (z.1, y)) z.2‖) +
          ∫ z in localizedCylinder d T B,
            u z * |deriv (fun t ↦ paperTestPhi B T δ (k : ℝ) η (t, z.2)) z.1| := hestiA
      _ ≤ c1 * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) +
            c2 * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
              capacityFactorOne d q δ B T ^ ((p - 1) / p) *
              capacityFactorTwo d p q δ B T ^ (1 / p)) +
            c0 * (Y ^ (1 / q) * capacityFactorOne d q δ B T) := add_le_add hI1_le hI2_le
      _ ≤ M₀ * (Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T) +
            M₀ * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
              capacityFactorOne d q δ B T ^ ((p - 1) / p) *
              capacityFactorTwo d p q δ B T ^ (1 / p)) +
            M₀ * (Y ^ (1 / q) * capacityFactorOne d q δ B T) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_right ((le_max_left c1 c2).trans (le_max_right c0 _))
              (mul_nonneg (Real.rpow_nonneg hY_Δ_nn _)
                (capacityFactorTwo_nonneg d p q δ hB hT))
          · exact mul_le_mul_of_nonneg_right ((le_max_right c1 c2).trans (le_max_right c0 _))
              (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hY_nn _)
                (Real.rpow_nonneg hY_Δ_nn _))
                (Real.rpow_nonneg (capacityFactorOne_nonneg d q δ hB hT) _))
                (Real.rpow_nonneg (capacityFactorTwo_nonneg d p q δ hB hT) _))
          · exact mul_le_mul_of_nonneg_right (le_max_left c0 _)
              (mul_nonneg (Real.rpow_nonneg hY_nn _)
                (capacityFactorOne_nonneg d q δ hB hT))
      _ = M₀ * (Y ^ (1 / q) * capacityFactorOne d q δ B T +
            Y_Δ ^ ((p - 1) / q) * capacityFactorTwo d p q δ B T +
            Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
              capacityFactorOne d q δ B T ^ ((p - 1) / p) *
              capacityFactorTwo d p q δ B T ^ (1 / p)) := by ring
  have hdiv := mul_le_mul_of_nonneg_left hGamma_le (inv_nonneg.mpr hG_pos.le)
  rw [inv_mul_cancel_left₀ hG_pos.ne'] at hdiv
  exact hdiv.trans_eq (by dsimp only [C, M₀]; ring)

/-- Absorbed critical-$q_c$ Section 3 capacity estimate (`\label{2001}`): absorbs the temporal
$Y^{1/q}$ term into the LHS via weighted Young's inequality while retaining the annular factor
$Y_\Delta$ for the $T \to \infty$ passage. -/
theorem capacity_critical_qc_bound {d : ℕ} {p q γ c₃ : ℝ} (hp : 1 < p)
    (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₃ : 0 < c₃) :
    ∃ (α : ℝ) (k : ℕ) (η C : ℝ),
      -1 < α ∧ α < 0 ∧ 2 ≤ k ∧ 2 + (1 - γ) < η ∧ 0 < C ∧
      ∀ {B T : ℝ}
        {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
        0 < B → 0 < T →
        IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
        IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
        ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z ≤
          C *
            (capacityFactorOne d q (1 - γ) B T ^ (q / (q - 1)) +
              (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
                  u z ^ q * paperTildePhi B T (k : ℝ) η z) ^ ((p - 1) / q) *
                capacityFactorTwo d p q (1 - γ) B T +
              (∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
                  (((α + 1) / q) * ((p - 1) / p)) *
                (∫ z in Set.Ioo 0 T ×ˢ annulusB d B,
                    u z ^ q * paperTildePhi B T (k : ℝ) η z) ^
                  (((1 - α) * (p - 1) / q) * (1 / p)) *
                capacityFactorOne d q (1 - γ) B T ^ ((p - 1) / p) *
                capacityFactorTwo d p q (1 - γ) B T ^ (1 / p)) := by
  obtain ⟨α, k, η, C, hα0, hα1, hk2, hη, hC, hmult⟩ :=
    capacity_multiplicative_bound (d := d) hp hq hγ0 hγ1 hc₃
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  let w : ℝ := 1 / (2 * C)
  have hw : 0 < w := by positivity
  let cY : ℝ := (q / (q - 1))⁻¹ * (w * q) ^ (-((q / (q - 1)) - 1))
  have hcY : 0 < cY := by positivity
  let C' : ℝ := 2 * max (C * cY) C
  refine ⟨α, k, η, C', hα0, hα1, hk2, hη, by positivity, fun {B T A u₀ u} hB hT hAc hAp hu ↦ ?_⟩
  have hbd := hmult hB hT hAc hAp hu
  let Y : ℝ := ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let Y_Δ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let S₁ : ℝ := capacityFactorOne d q (1 - γ) B T
  let S₂ : ℝ := capacityFactorTwo d p q (1 - γ) B T
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have hu_nn_Δ : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ annulusB d B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl
      (annulusB_subset_openBall2B d B)) le_rfl) hu_nn_cyl
  have hY_nn : 0 ≤ Y := integral_rpow_mul_paperTildePhi_nonneg hu_nn_cyl
  have hY_Δ_nn : 0 ≤ Y_Δ := integral_rpow_mul_paperTildePhi_nonneg hu_nn_Δ
  have hS1_nn : 0 ≤ S₁ := capacityFactorOne_nonneg d q (1 - γ) hB hT
  have hy := weighted_young_le hq1 hw (Real.rpow_nonneg hY_nn (1 / q)) hS1_nn
  rw [← Real.rpow_mul hY_nn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hy
  have hC_hy : C * (Y ^ (1 / q) * S₁) ≤ (1 / 2) * Y + (C * cY) * S₁ ^ (q / (q - 1)) := by
    calc C * (Y ^ (1 / q) * S₁) ≤ C * (w * Y + cY * S₁ ^ (q / (q - 1))) :=
          mul_le_mul_of_nonneg_left hy hC.le
      _ = (C * w) * Y + (C * cY) * S₁ ^ (q / (q - 1)) := by ring
      _ = (1 / 2) * Y + (C * cY) * S₁ ^ (q / (q - 1)) := by
          dsimp only [w]; field_simp [hC.ne']
  change Y ≤ C * _ at hbd
  have hhalf : (1 / 2 : ℝ) * Y ≤
      (C * cY) * S₁ ^ (q / (q - 1)) +
        C * (Y_Δ ^ ((p - 1) / q) * S₂) +
        C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) * Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := by
    linarith
  let M : ℝ := max (C * cY) C
  have hM_le : (1 / 2 : ℝ) * Y ≤
      M * (S₁ ^ (q / (q - 1)) + Y_Δ ^ ((p - 1) / q) * S₂ +
        Y ^ (((α + 1) / q) * ((p - 1) / p)) * Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
          S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := by
    have h1 : 0 ≤ S₁ ^ (q / (q - 1)) := Real.rpow_nonneg hS1_nn _
    have h2 : 0 ≤ Y_Δ ^ ((p - 1) / q) * S₂ :=
      mul_nonneg (Real.rpow_nonneg hY_Δ_nn _) (capacityFactorTwo_nonneg d p q (1 - γ) hB hT)
    have h3 : 0 ≤ Y ^ (((α + 1) / q) * ((p - 1) / p)) *
        Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
        S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hY_nn _)
        (Real.rpow_nonneg hY_Δ_nn _)) (Real.rpow_nonneg hS1_nn _))
        (Real.rpow_nonneg (capacityFactorTwo_nonneg d p q (1 - γ) hB hT) _)
    calc (1 / 2 : ℝ) * Y
        ≤ (C * cY) * S₁ ^ (q / (q - 1)) + C * (Y_Δ ^ ((p - 1) / q) * S₂) +
            C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
              S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := hhalf
      _ ≤ M * S₁ ^ (q / (q - 1)) + M * (Y_Δ ^ ((p - 1) / q) * S₂) +
            M * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
              Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
              S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := by
          gcongr
          · exact le_max_left _ _
          · exact le_max_right _ _
          · exact le_max_right _ _
      _ = M * _ := by ring
  linarith

/-- Fully absorbed Section 3 capacity estimate (`\label{2000}`, `\label{newweaksolution5}`):
for any `p > 1`, `q > max{1, p - 1}`, `0 < γ < 1`, and `c₃ > 0`, there exist fixed parameters
`(k, η, C)` (depending on `(d, p, q, γ, c₃)`) such that for all `B, T > 0`,
`Y ≤ C * (S₁^{q/(q-1)} + S₂^{q/(q-p+1)} + (S₁^{(p-1)/p} S₂^{1/p})^{1/(1 - 2(p-1)/(pq))})`. -/
theorem capacity_subcritical_bound {d : ℕ} {p q γ c₃ : ℝ} (hp : 1 < p)
    (hq : max 1 (p - 1) < q) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc₃ : 0 < c₃) :
    ∃ (k : ℕ) (η C : ℝ),
      2 ≤ k ∧ 2 + (1 - γ) < η ∧ 0 < C ∧
      ∀ {B T : ℝ}
        {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)}
        {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ},
        0 < B → 0 < T →
        IsCaratheodoryFlux d A → IsFluxPowerCoercive d p c₃ A →
        IsCaratheodoryWeakSolutionOn d p q γ A T u₀ u →
        ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z ≤
          C *
            (capacityFactorOne d q (1 - γ) B T ^ (q / (q - 1)) +
              capacityFactorTwo d p q (1 - γ) B T ^ (q / (q - p + 1)) +
              (capacityFactorOne d q (1 - γ) B T ^ ((p - 1) / p) *
                capacityFactorTwo d p q (1 - γ) B T ^ (1 / p)) ^
                (1 / (1 - 2 * (p - 1) / (p * q)))) := by
  obtain ⟨α, k, η, C, hα0, hα1, hk2, hη, hC, hmult⟩ :=
    capacity_multiplicative_bound (d := d) hp hq hγ0 hγ1 hc₃
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq1 : 1 < q := lt_of_le_of_lt (le_max_left 1 (p - 1)) hq
  have hqp : p - 1 < q := lt_of_le_of_lt (le_max_right 1 (p - 1)) hq
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_sub1 : 0 < q - 1 := sub_pos.mpr hq1
  have hqp_pos : 0 < q - p + 1 := by linarith
  let e₃ : ℝ := 2 * (p - 1) / (p * q)
  have he3_pos : 0 < e₃ := div_pos (mul_pos two_pos hp1) (mul_pos hp0 hq0)
  have h2p_lt_pq : 2 * (p - 1) < p * q := by
    rcases le_or_gt 2 p with hp2 | hp2
    · nlinarith
    · nlinarith
  have he3_lt1 : e₃ < 1 := (div_lt_one (mul_pos hp0 hq0)).mpr h2p_lt_pq
  have hr1 : 1 < q := hq1
  have hr2 : 1 < q / (p - 1) := (one_lt_div hp1).mpr hqp
  have hr3 : 1 < 1 / e₃ := (one_lt_div he3_pos).mpr he3_lt1
  let w : ℝ := 1 / (6 * C)
  have hw : 0 < w := by positivity
  let cY1 : ℝ := (q / (q - 1))⁻¹ * (w * q) ^ (-((q / (q - 1)) - 1))
  let cY2 : ℝ := (q / (q - p + 1))⁻¹ * (w * (q / (p - 1))) ^ (-(q / (q - p + 1) - 1))
  let cY3 : ℝ := (1 / (1 - e₃))⁻¹ * (w * (1 / e₃)) ^ (-(1 / (1 - e₃) - 1))
  let C' : ℝ := 2 * max (C * cY1) (max (C * cY2) (C * cY3))
  refine ⟨k, η, C', hk2, hη, by positivity, fun {B T A u₀ u} hB hT hAc hAp hu ↦ ?_⟩
  have hbd := hmult hB hT hAc hAp hu
  let Y : ℝ := ∫ z in localizedCylinder d T B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let Y_Δ : ℝ := ∫ z in Set.Ioo 0 T ×ˢ annulusB d B, u z ^ q * paperTildePhi B T (k : ℝ) η z
  let S₁ : ℝ := capacityFactorOne d q (1 - γ) B T
  let S₂ : ℝ := capacityFactorTwo d p q (1 - γ) B T
  have hΔ_sub : Set.Ioo 0 T ×ˢ annulusB d B ⊆ localizedCylinder d T B :=
    Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B)
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl)
      hu.2.2.2.2.1
  have hu_nn_Δ : ∀ᵐ z ∂volume.restrict (Set.Ioo 0 T ×ˢ annulusB d B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono hΔ_sub le_rfl) hu_nn_cyl
  have hY_nn : 0 ≤ Y := integral_rpow_mul_paperTildePhi_nonneg hu_nn_cyl
  have hY_Δ_nn : 0 ≤ Y_Δ := integral_rpow_mul_paperTildePhi_nonneg hu_nn_Δ
  have hS1_nn : 0 ≤ S₁ := capacityFactorOne_nonneg d q (1 - γ) hB hT
  have hS2_nn : 0 ≤ S₂ := capacityFactorTwo_nonneg d p q (1 - γ) hB hT
  have htilde_cont : Continuous (paperTildePhi (d := d) B T (k : ℝ) η) :=
    (((contDiff_paperSpatialProfile B (n := 1)).continuous.comp continuous_snd).rpow_const
      fun _ ↦ Or.inr (by positivity)).mul
      ((continuous_timeCutoffPower T (by linarith)).comp continuous_fst)
  have huq_tilde_int : IntegrableOn (fun z ↦ u z ^ q * paperTildePhi B T (k : ℝ) η z)
      (localizedCylinder d T B) volume :=
    integrableOn_mul_continuousOn_Icc_closedBall
      (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu.2.1 hu.2.2.2.2.1)
      htilde_cont.continuousOn
  have hY_Δ_le_Y : Y_Δ ≤ Y := by
    refine setIntegral_mono_set huq_tilde_int ?_ hΔ_sub.eventuallySubset
    filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with z _ huz
    rw [paperTildePhi_apply]
    exact mul_nonneg (Real.rpow_nonneg huz q)
      (mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) _)
        (timeCutoffPower_nonneg T η z.1))
  have hY_Δ_pow1 : Y_Δ ^ ((p - 1) / q) ≤ Y ^ ((p - 1) / q) :=
    Real.rpow_le_rpow hY_Δ_nn hY_Δ_le_Y (div_nonneg hp1.le hq0.le)
  have hY_Δ_pow2 : Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) ≤
      Y ^ (((1 - α) * (p - 1) / q) * (1 / p)) :=
    Real.rpow_le_rpow hY_Δ_nn hY_Δ_le_Y
      (mul_nonneg (div_nonneg (mul_nonneg (by linarith) hp1.le) hq0.le) (one_div_nonneg.mpr hp0.le))
  have hY_comb : Y ^ (((α + 1) / q) * ((p - 1) / p)) *
      Y ^ (((1 - α) * (p - 1) / q) * (1 / p)) = Y ^ e₃ := by
    rcases eq_or_lt_of_le hY_nn with h0 | hpos
    · have ha1 : ((α + 1) / q) * ((p - 1) / p) ≠ 0 := by
        have : 0 < α + 1 := by linarith
        positivity
      have ha2 : ((1 - α) * (p - 1) / q) * (1 / p) ≠ 0 := by
        have : 0 < 1 - α := by linarith
        positivity
      rw [← h0, Real.zero_rpow ha1, Real.zero_rpow ha2, Real.zero_rpow he3_pos.ne', mul_zero]
    · rw [← Real.rpow_add hpos]; congr 1; dsimp only [e₃]; ring
  have hy1 := weighted_young_le hr1 hw (Real.rpow_nonneg hY_nn (1 / q)) hS1_nn
  rw [← Real.rpow_mul hY_nn, one_div_mul_cancel hq0.ne', Real.rpow_one] at hy1
  have hy2 := weighted_young_le hr2 hw (Real.rpow_nonneg hY_nn ((p - 1) / q)) hS2_nn
  rw [← Real.rpow_mul hY_nn, show (p - 1) / q * (q / (p - 1)) = 1 by field_simp [hp1.ne', hq0.ne'],
    Real.rpow_one, show (q / (p - 1)) / (q / (p - 1) - 1) = q / (q - p + 1) by
      field_simp [hp1.ne', hq0.ne', hqp_pos.ne']; ring] at hy2
  let S₃ : ℝ := S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)
  have hS3_nn : 0 ≤ S₃ := mul_nonneg (Real.rpow_nonneg hS1_nn _) (Real.rpow_nonneg hS2_nn _)
  have hy3 := weighted_young_le hr3 hw (Real.rpow_nonneg hY_nn e₃) hS3_nn
  rw [← Real.rpow_mul hY_nn, mul_one_div_cancel he3_pos.ne', Real.rpow_one,
    show (1 / e₃) / (1 / e₃ - 1) = 1 / (1 - e₃) by
      field_simp [he3_pos.ne', (sub_pos.mpr he3_lt1).ne']] at hy3
  have hterm1 : C * (Y ^ (1 / q) * S₁) ≤ (1 / 6) * Y + (C * cY1) * S₁ ^ (q / (q - 1)) := by
    calc C * (Y ^ (1 / q) * S₁) ≤ C * (w * Y + cY1 * S₁ ^ (q / (q - 1))) :=
          mul_le_mul_of_nonneg_left hy1 hC.le
      _ = (1 / 6) * Y + (C * cY1) * S₁ ^ (q / (q - 1)) := by dsimp only [w]; field_simp [hC.ne']
  have hterm2 : C * (Y_Δ ^ ((p - 1) / q) * S₂) ≤
      (1 / 6) * Y + (C * cY2) * S₂ ^ (q / (q - p + 1)) := by
    calc C * (Y_Δ ^ ((p - 1) / q) * S₂)
        ≤ C * (Y ^ ((p - 1) / q) * S₂) := by gcongr
      _ ≤ C * (w * Y + cY2 * S₂ ^ (q / (q - p + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ hC.le
          exact hy2
      _ = (1 / 6) * Y + (C * cY2) * S₂ ^ (q / (q - p + 1)) := by
          dsimp only [w]; field_simp [hC.ne']
  have hterm3 : C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
        Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) *
        S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) ≤
      (1 / 6) * Y + (C * cY3) * S₃ ^ (1 / (1 - e₃)) := by
    calc C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) * S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p))
        ≤ C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y ^ (((1 - α) * (p - 1) / q) * (1 / p)) * S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := by
          gcongr
      _ = C * (Y ^ e₃ * S₃) := by
          dsimp only [S₃]; rw [← hY_comb]; ring_nf
      _ ≤ C * (w * Y + cY3 * S₃ ^ (1 / (1 - e₃))) :=
          mul_le_mul_of_nonneg_left hy3 hC.le
      _ = (1 / 6) * Y + (C * cY3) * S₃ ^ (1 / (1 - e₃)) := by
          dsimp only [w]; field_simp [hC.ne']
  change Y ≤ C * _ at hbd
  have hhalf : (1 / 2 : ℝ) * Y ≤
      (C * cY1) * S₁ ^ (q / (q - 1)) + (C * cY2) * S₂ ^ (q / (q - p + 1)) +
        (C * cY3) * S₃ ^ (1 / (1 - e₃)) := by
    have hsplit : C * (Y ^ (1 / q) * S₁ + Y_Δ ^ ((p - 1) / q) * S₂ +
          Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) * S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) =
        C * (Y ^ (1 / q) * S₁) + C * (Y_Δ ^ ((p - 1) / q) * S₂) +
          C * (Y ^ (((α + 1) / q) * ((p - 1) / p)) *
            Y_Δ ^ (((1 - α) * (p - 1) / q) * (1 / p)) * S₁ ^ ((p - 1) / p) * S₂ ^ (1 / p)) := by
      ring
    linarith [hbd, hsplit, hterm1, hterm2, hterm3]
  let M : ℝ := max (C * cY1) (max (C * cY2) (C * cY3))
  have hM_le : (1 / 2 : ℝ) * Y ≤
      M * (S₁ ^ (q / (q - 1)) + S₂ ^ (q / (q - p + 1)) + S₃ ^ (1 / (1 - e₃))) := by
    have h1 : 0 ≤ S₁ ^ (q / (q - 1)) := Real.rpow_nonneg hS1_nn _
    have h2 : 0 ≤ S₂ ^ (q / (q - p + 1)) := Real.rpow_nonneg hS2_nn _
    have h3 : 0 ≤ S₃ ^ (1 / (1 - e₃)) := Real.rpow_nonneg hS3_nn _
    calc (1 / 2 : ℝ) * Y
        ≤ (C * cY1) * S₁ ^ (q / (q - 1)) + (C * cY2) * S₂ ^ (q / (q - p + 1)) +
            (C * cY3) * S₃ ^ (1 / (1 - e₃)) := hhalf
      _ ≤ M * S₁ ^ (q / (q - 1)) + M * S₂ ^ (q / (q - p + 1)) + M * S₃ ^ (1 / (1 - e₃)) := by
          gcongr
          · exact le_max_left _ _
          · exact (le_max_left _ _).trans (le_max_right _ _)
          · exact (le_max_right _ _).trans (le_max_right _ _)
      _ = M * _ := by ring
  linarith

end CombinedCapacityEstimates

end Papers.arxiv_2110_00729

end
