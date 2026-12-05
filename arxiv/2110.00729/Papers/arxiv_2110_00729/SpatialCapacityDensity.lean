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

public import Papers.arxiv_2110_00729.CriticalMemoryShell

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2110_00729.TimeIntegrationByParts
import TauCeti.Analysis.Calculus.Gradient

/-!
# Weighted Young Inequality and Spatial Gradient-Capacity Density

This module provides the weighted Young inequality, the spatial gradient-capacity density
$\|\nabla(\varphi_1^k)(x)\|^p (\varphi_1(x)^k)^{1 - p}$ (`spatialGradCapDensity`) with its
scale-invariant upper bound $C B^{-p}$, and cylinder integrability / dominated-convergence
lemmas used in the Section 3 a priori estimates of Kirane–Fino–Kerbal (`arXiv:2110.00729v1`)
under standard Lean axioms.

## Main declarations

* Weighted Young and gradient-capacity density (`Papers.arxiv_2110_00729`):
  `weighted_young_le`, `gradient_paperSpatialProfile_eq_zero_of_eq_zero`,
  `spatialGradCapDensity`, `spatialGradCapDensity_def`, `spatialGradCapDensity_apply`,
  `spatialGradCapDensity_nonneg`, `spatialGradCapDensity_eq_zero_of_notMem_annulusB`,
  `spatialGradCapDensity_eq_mul_pow`, `continuous_spatialGradCapDensity`,
  `exists_spatialGradCapDensity_le`.
* Cutoff support and localized cylinder integrability:
  `volume_openBall2B_lt_top'`, `volume_localizedCylinder_lt_top'`, `contDiff_spatialProfilePow`,
  `tsupport_spatialProfilePow_subset`, `halfSpaceWeakGrad_ae_eq_zero_of_notMem_openBall2B`,
  `aestronglyMeasurable_cyl_of_localLp`, `aestronglyMeasurable_flux_cyl`,
  `integrableOn_rpow_of_memLocalSpaceTimeLp`, `integrableOn_shift_rpow_any`,
  `integrableOn_mul_continuousOn_Icc_closedBall`, `integrableOn_flux_norm_rpow_localizedCylinder`,
  `setIntegral_localizedCylinder_eq_annulus`, `tendsto_setIntegral_shift_rpow_mul`.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`): Section 3,
  `\label{young1}`, `\label{2000}`, `\label{2001}` (`main.tex:496–553`).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient NNReal Topology

section Helpers

/-- Weighted Young inequality for conjugate exponents $r > 1$, $r' = r / (r - 1)$, weight
$\eta > 0$, and $a, b \ge 0$:
$$a b \le \eta a^r + (r')^{-1} (\eta r)^{-(r' - 1)} b^{r'}.$$ -/
theorem weighted_young_le {r η a b : ℝ} (hr : 1 < r) (hη : 0 < η) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤
      η * a ^ r + (r / (r - 1))⁻¹ * (η * r) ^ (-((r / (r - 1)) - 1)) * b ^ (r / (r - 1)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let r' : ℝ := r / (r - 1)
  have hconj : r.HolderConjugate r' := (Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl
  have hηr : 0 < η * r := mul_pos hη hr0
  let t : ℝ := (η * r) ^ (1 / r)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hηr _
  have hyoung := Real.young_inequality_of_nonneg (mul_nonneg ht_pos.le ha)
    (mul_nonneg (inv_nonneg.mpr ht_pos.le) hb) hconj
  have hprod : (t * a) * (t⁻¹ * b) = a * b := by
    calc (t * a) * (t⁻¹ * b) = (t * t⁻¹) * (a * b) := by ring
      _ = a * b := by rw [mul_inv_cancel₀ ht_pos.ne', one_mul]
  have hterm1 : (t * a) ^ r / r = η * a ^ r := by
    rw [Real.mul_rpow ht_pos.le ha, ← Real.rpow_mul hηr.le, one_div_mul_cancel hr0.ne',
      Real.rpow_one]
    field_simp [hr0.ne']
  have hterm2 : (t⁻¹ * b) ^ r' / r' = r'⁻¹ * (η * r) ^ (-(r' - 1)) * b ^ r' := by
    have hexp : 1 / r * (-r') = -(r' - 1) := by
      dsimp [r']; field_simp [hr0.ne', hr1.ne']; ring
    rw [Real.mul_rpow (inv_nonneg.mpr ht_pos.le) hb, Real.inv_rpow ht_pos.le,
      ← Real.rpow_neg ht_pos.le, ← Real.rpow_mul hηr.le, hexp, div_eq_inv_mul, mul_assoc]
  rw [hprod, hterm1, hterm2] at hyoung
  exact hyoung

/-- At any point where `paperSpatialProfile B x = 0`, its gradient vanishes since
`paperSpatialProfile B` is nonnegative and smooth on $\mathbb{R}^d$. -/
theorem gradient_paperSpatialProfile_eq_zero_of_eq_zero {d : ℕ} {B : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : paperSpatialProfile B x = 0) :
    ∇ (paperSpatialProfile B) x = 0 := by
  have hmin : IsLocalMin (paperSpatialProfile B) x :=
    Filter.Eventually.of_forall fun y ↦ by rw [hx]; exact paperSpatialProfile_nonneg B y
  exact (TauCeti.gradient_eq_zero_iff).mpr hmin.fderiv_eq_zero

/-- Spatial gradient-capacity density
$\|\nabla(\varphi_1^k)(x)\|^p (\varphi_1(x)^k)^{1 - p}$ (defined as $0$ where $\varphi_1(x) = 0$).
-/
@[expose]
def spatialGradCapDensity {d : ℕ} (p B : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if paperSpatialProfile B x = 0 then 0
  else ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p * (paperSpatialProfile B x ^ k) ^ (1 - p)

/-- Unapplied definitional unfolding of `spatialGradCapDensity`. -/
theorem spatialGradCapDensity_def {d : ℕ} (p B : ℝ) (k : ℕ) :
    spatialGradCapDensity (d := d) p B k = fun x ↦
      if paperSpatialProfile B x = 0 then 0
      else ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p *
        (paperSpatialProfile B x ^ k) ^ (1 - p) := rfl

/-- Pointwise evaluation of `spatialGradCapDensity`. -/
@[simp, grind =]
theorem spatialGradCapDensity_apply {d : ℕ} (p B : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradCapDensity p B k x =
      if paperSpatialProfile B x = 0 then 0
      else ‖∇ (fun y ↦ paperSpatialProfile B y ^ k) x‖ ^ p *
        (paperSpatialProfile B x ^ k) ^ (1 - p) := rfl

/-- `spatialGradCapDensity` is everywhere nonnegative. -/
theorem spatialGradCapDensity_nonneg {d : ℕ} (p B : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ spatialGradCapDensity p B k x := by
  rw [spatialGradCapDensity_apply]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (pow_nonneg (paperSpatialProfile_nonneg B x) k) _)

/-- For $B > 0$ and $p > 0$, `spatialGradCapDensity` vanishes outside `annulusB d B`. -/
theorem spatialGradCapDensity_eq_zero_of_notMem_annulusB {d : ℕ} {p B : ℝ} (hp : 0 < p)
    (hB : 0 < B) (k : ℕ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ annulusB d B) :
    spatialGradCapDensity p B k x = 0 := by
  rw [spatialGradCapDensity_apply]
  split_ifs
  · rfl
  · rw [gradient_paperSpatialProfile_pow,
      gradient_paperSpatialProfile_eq_zero_of_notMem_annulusB hB hx, smul_zero, norm_zero,
      Real.zero_rpow hp.ne', zero_mul]

/-- Closed-form product representation of `spatialGradCapDensity` for $p > 1$ and $k \ge p$:
`spatialGradCapDensity p B k x = k^p * paperSpatialProfile B x ^ (k - p) * ‖∇ φ₁(x)‖^p`. -/
theorem spatialGradCapDensity_eq_mul_pow {d : ℕ} {p B : ℝ} (hp : 1 < p) {k : ℕ}
    (hkp : p ≤ (k : ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGradCapDensity p B k x =
      (k : ℝ) ^ p * paperSpatialProfile B x ^ ((k : ℝ) - p) *
        ‖∇ (paperSpatialProfile B) x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hk0 : (0 : ℝ) < k := hp0.trans_le hkp
  have hk1 : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk0)
  rw [spatialGradCapDensity_apply]
  split_ifs with h0
  · rw [gradient_paperSpatialProfile_eq_zero_of_eq_zero h0, norm_zero,
      Real.zero_rpow hp0.ne', mul_zero]
  · have hpos : 0 < paperSpatialProfile B x :=
      lt_of_le_of_ne (paperSpatialProfile_nonneg B x) (Ne.symm h0)
    rw [gradient_paperSpatialProfile_pow, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hk0.le (pow_nonneg hpos.le _)),
      Real.mul_rpow (mul_nonneg hk0.le (pow_nonneg hpos.le _)) (norm_nonneg _),
      Real.mul_rpow hk0.le (pow_nonneg hpos.le _), ← Real.rpow_natCast _ (k - 1),
      ← Real.rpow_mul hpos.le, Nat.cast_sub hk1, Nat.cast_one, ← Real.rpow_natCast _ k,
      ← Real.rpow_mul hpos.le]
    have hcomb : paperSpatialProfile B x ^ (((k : ℝ) - 1) * p) *
        paperSpatialProfile B x ^ ((k : ℝ) * (1 - p)) =
        paperSpatialProfile B x ^ ((k : ℝ) - p) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    calc (k : ℝ) ^ p * paperSpatialProfile B x ^ (((k : ℝ) - 1) * p) *
            ‖∇ (paperSpatialProfile B) x‖ ^ p * paperSpatialProfile B x ^ ((k : ℝ) * (1 - p))
        = (k : ℝ) ^ p * (paperSpatialProfile B x ^ (((k : ℝ) - 1) * p) *
            paperSpatialProfile B x ^ ((k : ℝ) * (1 - p))) *
            ‖∇ (paperSpatialProfile B) x‖ ^ p := by ring
      _ = (k : ℝ) ^ p * paperSpatialProfile B x ^ ((k : ℝ) - p) *
            ‖∇ (paperSpatialProfile B) x‖ ^ p := by rw [hcomb]

/-- `spatialGradCapDensity p B k` is continuous on $\mathbb{R}^d$ whenever $p > 1$ and $k \ge p$.
-/
theorem continuous_spatialGradCapDensity {d : ℕ} {p B : ℝ} (hp : 1 < p) {k : ℕ}
    (hkp : p ≤ (k : ℝ)) :
    Continuous (spatialGradCapDensity (d := d) p B k) := by
  have heq : spatialGradCapDensity (d := d) p B k =
      fun x ↦ (k : ℝ) ^ p * paperSpatialProfile B x ^ ((k : ℝ) - p) *
        ‖∇ (paperSpatialProfile B) x‖ ^ p :=
    funext (spatialGradCapDensity_eq_mul_pow hp hkp)
  rw [heq]
  have hp0 : 0 < p := zero_lt_one.trans hp
  exact (continuous_const.mul ((contDiff_paperSpatialProfile B (n := 1)).continuous.rpow_const
      fun _ ↦ Or.inr (by linarith))).mul
    ((((contDiff_paperSpatialProfile B (n := 1)).continuous_gradient one_ne_zero).norm).rpow_const
      fun _ ↦ Or.inr hp0.le)

/-- Uniform scale-invariant upper bound `spatialGradCapDensity p B k x ≤ C * B ^ (-p)` everywhere
on $\mathbb{R}^d$ for $p > 1$ and $k \ge p$. -/
theorem exists_spatialGradCapDensity_le {d : ℕ} {p : ℝ} (hp : 1 < p) {k : ℕ}
    (hkp : p ≤ (k : ℝ)) :
    ∃ C > 0, ∀ (B : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < B →
      spatialGradCapDensity p B k x ≤ C * B ^ (-p) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_grad_pow_div_pow_le (d := d) hp hkp
  refine ⟨C, hC, fun B x hB ↦ ?_⟩
  rw [spatialGradCapDensity_apply]
  split_ifs with h0
  · positivity
  · exact hbd B x hB (lt_of_le_of_ne (paperSpatialProfile_nonneg B x) (Ne.symm h0))

/-- `openBall2B d B` has finite Lebesgue measure. -/
theorem volume_openBall2B_lt_top' (d : ℕ) (B : ℝ) : volume (openBall2B d B) < ⊤ :=
  lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)).measure_lt_top

/-- `localizedCylinder d T B` has finite Lebesgue measure. -/
theorem volume_localizedCylinder_lt_top' (d : ℕ) (T B : ℝ) :
    volume (localizedCylinder d T B) < ⊤ := by
  change ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (localizedCylinder d T B) < ⊤
  rw [localizedCylinder_def, Measure.prod_prod]
  exact ENNReal.mul_lt_top (by simp) (volume_openBall2B_lt_top' d B)

/-- Smoothness of the spatial power cutoff `x ↦ paperSpatialProfile B x ^ k`. -/
theorem contDiff_spatialProfilePow {d : ℕ} (B : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ k) :=
  (contDiff_paperSpatialProfile (d := d) (n := (⊤ : ℕ∞)) B).pow k

/-- Topological support of `x ↦ paperSpatialProfile B x ^ k` ($k \ge 1, B > 0$) lies in the closed
ball of radius $2B$. -/
theorem tsupport_spatialProfilePow_subset {d : ℕ} {B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    tsupport (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ k) ⊆
      Metric.closedBall 0 (2 * B) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hx
  have hx' : paperSpatialProfile B x ≠ 0 := fun h0 ↦ hx (by rw [h0, zero_pow (by omega)])
  exact tsupport_paperSpatialProfile_subset_closedBall hB (subset_tsupport _ hx')

/-- If an admissible test function vanishes for $\|x\| > 2B$, its spatial weak gradient vanishes
almost everywhere outside `openBall2B d B` on `spaceTimeSlab d T`. -/
theorem halfSpaceWeakGrad_ae_eq_zero_of_notMem_openBall2B {d : ℕ} {p : ℝ≥0∞} {T B : ℝ}
    (hB : 0 < B) {φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsAdmissibleTestFun d p T φ)
    (hφ_zero : ∀ t > 0, ∀ x, 2 * B < ‖x‖ → φ (t, x) = 0) :
    ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T),
      z.2 ∉ openBall2B d B → halfSpaceWeakGrad φ z = 0 := by
  let U : Opens (EuclideanSpace ℝ (Fin d)) :=
    ⟨{x | 2 * B < ‖x‖}, isOpen_lt continuous_const continuous_norm⟩
  have hslice_zero_w : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      TauCeti.HasWeakFDerivOn volume U (fun y ↦ φ (t, y)) 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact TauCeti.hasWeakFDerivOn_zero.congr_ae
      (ae_restrict_of_forall_mem U.isOpen.measurableSet fun y hy ↦ (hφ_zero t ht y hy).symm)
  have hmeas_g := hφ.halfSpaceWeakGrad_aestronglyMeasurable
  let gm := hmeas_g.mk (halfSpaceWeakGrad φ)
  have hslice_m : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      gm (t, x) = halfSpaceWeakGrad φ (t, x) := by
    have hμ : (volume.restrict (Set.Ioi (0 : ℝ))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d))) =
        volume.restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have h : gm =ᵐ[(volume.restrict (Set.Ioi (0 : ℝ))).prod volume] halfSpaceWeakGrad φ := by
      rw [hμ]; exact hmeas_g.ae_eq_mk.symm
    exact Measure.ae_ae_of_ae_prod h
  have hslice_0 : ∀ᵐ t ∂volume.restrict (Set.Ioi 0), ∀ᵐ x ∂volume,
      2 * B < ‖x‖ → gm (t, x) = 0 := by
    filter_upwards [hφ.hasHalfSpaceWeakGrad, hslice_zero_w, hslice_m] with t ht1 ht2 htm
    have hae := (ae_restrict_iff' U.isOpen.measurableSet).mp ((ht1.mono le_top).ae_eq ht2)
    filter_upwards [htm, hae] with x hx hgx hxU
    rw [hx]
    have hgx' : innerSL ℝ (halfSpaceWeakGrad φ (t, x)) = innerSL ℝ 0 := by simpa using hgx hxU
    exact innerSL_inj.mp hgx'
  have hmeas_set : MeasurableSet {z : ℝ × EuclideanSpace ℝ (Fin d) | 2 * B < ‖z.2‖ → gm z = 0} := by
    have hset : {z : ℝ × EuclideanSpace ℝ (Fin d) | 2 * B < ‖z.2‖ → gm z = 0} =
        ({z : ℝ × EuclideanSpace ℝ (Fin d) | 2 * B < ‖z.2‖})ᶜ ∪
          {z : ℝ × EuclideanSpace ℝ (Fin d) | gm z = 0} := by
      ext z; simp [imp_iff_not_or]
    rw [hset]
    exact ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage
      measurable_snd).compl.union
      (measurableSet_eq_fun hmeas_g.stronglyMeasurable_mk.measurable measurable_const)
  have hgm0 : ∀ᵐ z ∂volume.restrict (Set.Ioi 0 ×ˢ Set.univ), 2 * B < ‖z.2‖ → gm z = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (Measure.ae_prod_iff_ae_ae hmeas_set).mpr
      (by simpa [Measure.restrict_univ] using hslice_0)
  have hgt : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T),
      2 * B < ‖z.2‖ → halfSpaceWeakGrad φ z = 0 := by
    refine ae_mono (Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Ioi_self Set.Subset.rfl)
      le_rfl) ?_
    filter_upwards [hgm0, hmeas_g.ae_eq_mk] with z hz hzeq hx
    rw [hzeq]; exact hz hx
  have hsphere : volume {z : ℝ × EuclideanSpace ℝ (Fin d) | ‖z.2‖ = 2 * B} = 0 := by
    have heq : {z : ℝ × EuclideanSpace ℝ (Fin d) | ‖z.2‖ = 2 * B} =
        Set.univ ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) (2 * B) := by
      ext z; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.addHaar_sphere_of_ne_zero volume (0 : EuclideanSpace ℝ (Fin d))
        (ne_of_gt (by positivity : (0 : ℝ) < 2 * B)), mul_zero]
  have hnot_sphere : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), ‖z.2‖ ≠ 2 * B :=
    ae_mono Measure.restrict_le_self (by
      change ∀ᵐ z : ℝ × EuclideanSpace ℝ (Fin d) ∂volume, ‖z.2‖ ≠ 2 * B
      rw [ae_iff]; convert hsphere using 2; ext z; simp)
  filter_upwards [hgt, hnot_sphere] with z hgtz hns hx
  have hge : 2 * B ≤ ‖z.2‖ := not_lt.mp (hx ∘ mem_openBall2B_iff.mpr)
  exact hgtz (lt_of_le_of_ne hge (Ne.symm hns))

/-- Local $L^p$ space-time membership implies a.e. strong measurability on `localizedCylinder`. -/
theorem aestronglyMeasurable_cyl_of_localLp {d : ℕ} {p : ℝ≥0∞} {T B : ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemLocalSpaceTimeLp d p T u) :
    AEStronglyMeasurable u (volume.restrict (localizedCylinder d T B)) :=
  ((hu _ (isCompact_closedBall 0 (2 * B))).mono_measure
    (Measure.restrict_mono (Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall)
      le_rfl)).aestronglyMeasurable

/-- Composing a Carathéodory flux with `(u, ∇u)` is a.e. strongly measurable on
`localizedCylinder d T B`. -/
theorem aestronglyMeasurable_flux_cyl {d : ℕ} {p : ℝ≥0∞} {T B : ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hAc : IsCaratheodoryFlux d A) {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu_w : MemLpTimeW1pLoc d p T u) :
    AEStronglyMeasurable (fun z ↦ A z.1 z.2 (u z) (slabWeakGrad T u z))
      (volume.restrict (localizedCylinder d T B)) := by
  have hsub_K : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B) :=
    Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall
  have hμ_ac : volume.restrict (localizedCylinder d T B) ≪
      volume.restrict (Set.Ioi 0 ×ˢ Set.univ) :=
    (Measure.restrict_mono (Set.prod_mono Set.Ioo_subset_Ioi_self (Set.subset_univ _))
      le_rfl).absolutelyContinuous
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  exact hAc.aestronglyMeasurable_comp hμ_ac (aestronglyMeasurable_cyl_of_localLp hu_w.1)
    ((hu_w.slabWeakGrad_memLp (isCompact_closedBall 0 (2 * B))).mono_measure
      (Measure.restrict_mono hsub_K le_rfl)).aestronglyMeasurable hu_nn_cyl

/-- Integrability of `z ↦ u z ^ r` on `localizedCylinder d T B` for $0 < r \le q$ when $u \ge 0$
a.e. and $u \in L^{2q}_{\mathrm{loc}}(Q_T)$. -/
theorem integrableOn_rpow_of_memLocalSpaceTimeLp {d : ℕ} {T B q r : ℝ}
    (hr0 : 0 < r) (hrq : r ≤ q)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    IntegrableOn (fun z ↦ u z ^ r) (localizedCylinder d T B) volume := by
  have _ : IsFiniteMeasure (volume.restrict (localizedCylinder d T B)) :=
    isFiniteMeasure_restrict.2 (volume_localizedCylinder_lt_top' d T B).ne
  have hsub : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B) :=
    Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall
  have hu_Lp : MemLp u (ENNReal.ofReal r) (volume.restrict (localizedCylinder d T B)) :=
    ((hu_2q _ (isCompact_closedBall 0 (2 * B))).mono_measure
      (Measure.restrict_mono hsub le_rfl)).mono_exponent (ENNReal.ofReal_le_ofReal (by linarith))
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hnorm_int : IntegrableOn (fun z ↦ ‖u z‖ ^ r) (localizedCylinder d T B) volume := by
    have h := (MeasureTheory.integrable_norm_rpow_iff hu_Lp.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr0).ne' ENNReal.ofReal_ne_top).mpr hu_Lp
    simpa [IntegrableOn, ENNReal.toReal_ofReal hr0.le] using h
  exact hnorm_int.congr (by filter_upwards [hu_nn_cyl] with z huz; rw [Real.norm_of_nonneg huz])

private lemma rpow_shift_le_two_rpow_mul {u ε q r : ℝ} (hu : 0 ≤ u) (hε0 : 0 ≤ ε)
    (hr0 : 0 < r) (hrq : r ≤ q) :
    (u + ε) ^ r ≤ (2 * max 1 ε) ^ q * (u ^ q + 1) := by
  have hq0 : 0 < q := hr0.trans_le hrq
  have hm1 : 1 ≤ max 1 ε := le_max_left 1 ε
  have hle1 : u + ε ≤ 2 * max u (max 1 ε) := by
    linarith [le_max_left u (max 1 ε), (le_max_right 1 ε).trans (le_max_right u (max 1 ε))]
  have h2m_ge1 : 1 ≤ 2 * max u (max 1 ε) := by linarith [hm1.trans (le_max_right u (max 1 ε))]
  have hpow1 : (u + ε) ^ r ≤ (2 * max u (max 1 ε)) ^ q :=
    (Real.rpow_le_rpow (by linarith) hle1 hr0.le).trans
      (Real.rpow_le_rpow_of_exponent_le h2m_ge1 hrq)
  have hmax_le : max u (max 1 ε) ≤ max 1 ε * max u 1 :=
    max_le (by calc u = 1 * u := (one_mul _).symm
        _ ≤ max 1 ε * max u 1 := mul_le_mul hm1 (le_max_left _ _) hu (by positivity))
      (by calc max 1 ε = max 1 ε * 1 := (mul_one _).symm
        _ ≤ max 1 ε * max u 1 := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hpow2 : (2 * max u (max 1 ε)) ^ q ≤ (2 * max 1 ε) ^ q * (max u 1) ^ q :=
    (Real.rpow_le_rpow (by positivity) (by nlinarith) hq0.le).trans_eq
      (Real.mul_rpow (by positivity) (by positivity))
  have hmax_q : (max u 1) ^ q ≤ u ^ q + 1 := by
    rcases le_total u 1 with hle | hge
    · rw [max_eq_right hle, Real.one_rpow]; linarith [Real.rpow_nonneg hu q]
    · rw [max_eq_left hge]; linarith
  exact hpow1.trans (hpow2.trans (mul_le_mul_of_nonneg_left hmax_q (by positivity)))

/-- Integrability of `z ↦ (u z + ε) ^ r` on `localizedCylinder d T B` for any $r \le q$ and
$\varepsilon > 0$ when $u \ge 0$ a.e. and $u \in L^{2q}_{\mathrm{loc}}(Q_T)$. -/
theorem integrableOn_shift_rpow_any {d : ℕ} {T B q r ε : ℝ}
    (hq0 : 0 < q) (hrq : r ≤ q) (hε : 0 < ε)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z) :
    IntegrableOn (fun z ↦ (u z + ε) ^ r) (localizedCylinder d T B) volume := by
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hmeas : AEStronglyMeasurable (fun z ↦ (u z + ε) ^ r)
      (volume.restrict (localizedCylinder d T B)) :=
    (((aestronglyMeasurable_cyl_of_localLp hu_2q).add
      aestronglyMeasurable_const).aemeasurable.pow_const r).aestronglyMeasurable
  rcases le_or_gt r 0 with hr_le | hr_pos
  · refine (integrableOn_const (C := ε ^ r) (volume_localizedCylinder_lt_top' d T B).ne).mono'
      hmeas ?_
    filter_upwards [hu_nn_cyl] with z huz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_rpow_of_nonpos hε (by linarith) hr_le
  · have huq_int := integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn
    have h1_int : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
        (localizedCylinder d T B) volume :=
      integrableOn_const (volume_localizedCylinder_lt_top' d T B).ne
    refine ((huq_int.add h1_int).const_mul ((2 * max 1 ε) ^ q)).mono' hmeas ?_
    filter_upwards [hu_nn_cyl] with z huz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact rpow_shift_le_two_rpow_mul huz hε.le hr_pos hrq

/-- Product integrability on `localizedCylinder d T B` of an `L¹` function and a factor continuous
on `[0, T] × closedBall 0 (2 * B)`. -/
theorem integrableOn_mul_continuousOn_Icc_closedBall {d : ℕ} {T B : ℝ}
    {f g : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IntegrableOn f (localizedCylinder d T B) volume)
    (hg : ContinuousOn g (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B))) :
    IntegrableOn (fun z ↦ f z * g z) (localizedCylinder d T B) volume := by
  let K_cpt : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hsub : localizedCylinder d T B ⊆ K_cpt :=
    Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  have hK_cpt : IsCompact K_cpt := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hg
  have hp : Integrable (fun z ↦ g z * f z) (volume.restrict (localizedCylinder d T B)) :=
    hf.bdd_mul ((hg.mono hsub).aestronglyMeasurable (measurableSet_localizedCylinder d T B))
      (ae_restrict_of_forall_mem (measurableSet_localizedCylinder d T B) fun z hz ↦ hM z (hsub hz))
  simpa only [IntegrableOn, mul_comm] using hp

/-- Integrability of `‖A(t, x, u, ∇u)‖ ^ (p / (p - 1))` on `localizedCylinder d T B` under
power coercivity (1.10). -/
theorem integrableOn_flux_norm_rpow_localizedCylinder {d : ℕ} {p c₃ T B : ℝ} (hp : 1 < p)
    {A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    (hAc : IsCaratheodoryFlux d A) (hAp : IsFluxPowerCoercive d p c₃ A)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    (hu_w : MemLpTimeW1pLoc d (ENNReal.ofReal p) T u) :
    IntegrableOn (fun z ↦ ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1)))
      (localizedCylinder d T B) volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp'0 : 0 < p / (p - 1) := div_pos hp0 hp1
  have hsub_K : localizedCylinder d T B ⊆ Set.Ioo 0 T ×ˢ Metric.closedBall 0 (2 * B) :=
    Set.prod_mono Set.Subset.rfl Metric.ball_subset_closedBall
  have hu_nn_cyl : ∀ᵐ z ∂volume.restrict (localizedCylinder d T B), 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (localizedCylinder_subset_spaceTimeSlab d T B) le_rfl) hu_nn
  have hg_Lp : MemLp (slabWeakGrad T u) (ENNReal.ofReal p)
      (volume.restrict (localizedCylinder d T B)) :=
    (hu_w.slabWeakGrad_memLp (isCompact_closedBall 0 (2 * B))).mono_measure
      (Measure.restrict_mono hsub_K le_rfl)
  have hAm := aestronglyMeasurable_flux_cyl (B := B) hAc hu_nn hu_w
  have hgp_int : IntegrableOn (fun z ↦ ‖slabWeakGrad T u z‖ ^ p)
      (localizedCylinder d T B) volume := by
    have h := (MeasureTheory.integrable_norm_rpow_iff hg_Lp.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top).mpr hg_Lp
    simpa [IntegrableOn, ENNReal.toReal_ofReal hp0.le] using h
  let c₀ : ℝ := c₃ ^ (-(p - 1))
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos hAp.1 _
  refine (hgp_int.const_mul (c₀ ^ (p / (p - 1)))).mono'
    (hAm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_localizedCylinder d T B), hu_nn_cyl] with z hz huz
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc ‖A z.1 z.2 (u z) (slabWeakGrad T u z)‖ ^ (p / (p - 1))
      ≤ (c₀ * ‖slabWeakGrad T u z‖ ^ (p - 1)) ^ (p / (p - 1)) :=
        Real.rpow_le_rpow (norm_nonneg _) (hAp.norm_le hp hz.1.1 huz) hp'0.le
    _ = c₀ ^ (p / (p - 1)) * ‖slabWeakGrad T u z‖ ^ p := by
        rw [Real.mul_rpow hc₀.le (Real.rpow_nonneg (norm_nonneg _) _),
          ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hp1.ne']

/-- Integrals weighted by `spatialGradCapDensity p B k` on `localizedCylinder d T B` restrict to
the spatial annulus `(0, T) × annulusB d B`. -/
theorem setIntegral_localizedCylinder_eq_annulus {d : ℕ} {p T B : ℝ} (hp : 0 < p)
    (hB : 0 < B) (k : ℕ) (h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ z in localizedCylinder d T B, h z * spatialGradCapDensity p B k z.2 =
      ∫ z in Set.Ioo 0 T ×ˢ annulusB d B, h z * spatialGradCapDensity p B k z.2 := by
  have hsub : Set.Ioo 0 T ×ˢ annulusB d B ⊆ localizedCylinder d T B :=
    Set.prod_mono Set.Subset.rfl (annulusB_subset_openBall2B d B)
  rw [← integral_indicator (measurableSet_localizedCylinder d T B),
    ← integral_indicator (measurableSet_Ioo.prod (measurableSet_annulusB d B))]
  congr 1; ext z
  by_cases hza : z ∈ Set.Ioo 0 T ×ˢ annulusB d B
  · simp [hza, hsub hza]
  · by_cases hzc : z ∈ localizedCylinder d T B
    · have hnot : z.2 ∉ annulusB d B := fun ha ↦ hza ⟨hzc.1, ha⟩
      rw [Set.indicator_of_mem hzc, Set.indicator_of_notMem hza,
        spatialGradCapDensity_eq_zero_of_notMem_annulusB hp hB k hnot, mul_zero]
    · simp [hza, hzc]

/-- Dominated-convergence passage as $\varepsilon = 1 / (n + 1) \to 0^+$ for shifted power
integrals against a continuous weight on `[0, T] × closedBall 0 (2 * B)`. -/
theorem tendsto_setIntegral_shift_rpow_mul {d : ℕ} {T B q r : ℝ}
    (hr0 : 0 < r) (hrq : r ≤ q)
    {S : Set (ℝ × EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S)
    (hS_sub : S ⊆ localizedCylinder d T B)
    {u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_2q : MemLocalSpaceTimeLp d (ENNReal.ofReal (2 * q)) T u)
    (hu_nn : ∀ᵐ z ∂volume.restrict (spaceTimeSlab d T), 0 ≤ u z)
    {w : ℝ × EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B))) :
    Tendsto (fun n : ℕ ↦ ∫ z in S, (u z + 1 / (n + 1 : ℝ)) ^ r * w z) atTop
      (𝓝 (∫ z in S, u z ^ r * w z)) := by
  have hq0 : 0 < q := hr0.trans_le hrq
  let K_cpt : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hS_cpt : S ⊆ K_cpt :=
    hS_sub.trans (Set.prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  have hK_cpt : IsCompact K_cpt := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hw_cont
  let M₀ : ℝ := max M 0
  have huq_int : IntegrableOn (fun z ↦ u z ^ q) S volume :=
    (integrableOn_rpow_of_memLocalSpaceTimeLp (B := B) hq0 le_rfl hu_2q hu_nn).mono_set hS_sub
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (volume_localizedCylinder_lt_top' d T B)
  have hu_nn_S : ∀ᵐ z ∂volume.restrict S, 0 ≤ u z :=
    ae_mono (Measure.restrict_mono (hS_sub.trans (localizedCylinder_subset_spaceTimeSlab d T B))
      le_rfl) hu_nn
  have hu_m : AEStronglyMeasurable u (volume.restrict S) :=
    ((hu_2q _ (isCompact_closedBall 0 (2 * B))).mono_measure
      (Measure.restrict_mono (hS_sub.trans (Set.prod_mono Set.Subset.rfl
        Metric.ball_subset_closedBall)) le_rfl)).aestronglyMeasurable
  have hw_m : AEStronglyMeasurable w (volume.restrict S) :=
    (hw_cont.mono hS_cpt).aestronglyMeasurable hSm
  let bound : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ (2 : ℝ) ^ q * (u z ^ q + 1) * M₀
  have h1_int : IntegrableOn (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) S volume :=
    integrableOn_const hS_fin.ne
  have hbound_int : Integrable bound (volume.restrict S) :=
    ((huq_int.add h1_int).const_mul ((2 : ℝ) ^ q)).mul_const M₀
  refine MeasureTheory.tendsto_integral_of_dominated_convergence bound ?_ hbound_int ?_ ?_
  · intro n
    have hpow_m : AEStronglyMeasurable (fun z ↦ (u z + 1 / (n + 1 : ℝ)) ^ r)
        (volume.restrict S) :=
      ((hu_m.add aestronglyMeasurable_const).aemeasurable.pow_const r).aestronglyMeasurable
    exact hpow_m.mul hw_m
  · intro n
    have hε0 : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    have hε1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    filter_upwards [ae_restrict_mem hSm, hu_nn_S] with z hz huz
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    have h1 : (u z + 1 / (n + 1 : ℝ)) ^ r ≤ (2 : ℝ) ^ q * (u z ^ q + 1) := by
      have h := rpow_shift_le_two_rpow_mul huz hε0.le hr0 hrq
      rwa [max_eq_left hε1, mul_one] at h
    have h2 : |w z| ≤ M₀ :=
      (by simpa only [Real.norm_eq_abs] using hM z (hS_cpt hz) : |w z| ≤ M).trans (le_max_left M 0)
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  · filter_upwards [hu_nn_S] with z _
    have hcont : Continuous (fun y : ℝ ↦ y ^ r) := continuous_id.rpow_const fun _ ↦ Or.inr hr0.le
    have hlim_arg : Tendsto (fun n : ℕ ↦ u z + 1 / (n + 1 : ℝ)) atTop (𝓝 (u z)) := by
      simpa [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact (hcont.continuousAt.tendsto.comp hlim_arg).mul tendsto_const_nhds

end Helpers

end Papers.arxiv_2110_00729

end
