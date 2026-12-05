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

public import PaperLib.Analysis.PDE.ParabolicCapacity.Cutoffs
public import Papers.arxiv_2110_00729.Preliminaries
public import Papers.arxiv_2110_00729.WeakSolution

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Smooth Space-Time Cutoffs and Parabolic Capacity Scaling Bounds

This module formalizes the explicit smooth radial spatial cutoff $\varphi_1$, the product
test functions $\tilde{\varphi}$ and $\varphi = D_{t|T}^\delta \tilde{\varphi}$ from Section 3
(`\label{testfunction}`) of Kirane–Fino–Kerbal (`arXiv:2110.00729v1`), admissibility in the weak
formulation, and the exact polynomial scaling bounds in $(B, T)$ on the localized cylinder
$\mathcal{B}_{T, B} = (0, T) \times \Omega(B)$ feeding into the subcritical and critical capacity
estimates (`\label{2000}`, `\label{newweaksolution5}`, `\label{2001}`).

## Main declarations

* Spatial radial cutoff (`Papers.«arxiv-2110.00729»`):
  `paperSpatialProfile`, `paperSpatialProfile_nonneg`, `paperSpatialProfile_le_one`,
  `paperSpatialProfile_eq_one_of_norm_le`, `paperSpatialProfile_eq_zero_of_le_norm`,
  `contDiff_paperSpatialProfile`, `gradient_paperSpatialProfile_eq_zero_of_notMem_annulusB`,
  `exists_norm_gradient_paperSpatialProfile_le`.
* Product test functions:
  `paperTildePhi`, `paperTestPhi`, `paperTestPhi_eq`, `paperTestPhi_nonneg`,
  `paperTestPhi_apply_top`, `contDiff_paperTestPhi`, `tsupport_paperTestPhi_subset`,
  `hasCompactSlabSupport_paperTestPhi`, `isAdmissibleTestFun_paperTestPhi`.
* Capacity integral scaling bounds on `localizedCylinder`:
  `setIntegral_openBall2B_paperSpatialProfile_pow`,
  `setIntegral_openBall2B_paperSpatialProfile_mul_norm_gradient`,
  `setIntegral_Ioo_timeCutoffPower_rlDerivTwo_rpow`,
  `setIntegral_Ioo_timeCutoffPower_rlDerivOne_rpow`,
  `localizedCylinder_temporal_capacity_bound`,
  `localizedCylinder_spatiotemporal_capacity_bound`, and regime specializations.

## Source correspondence

* `main.tex` (`arXiv:2110.00729v1`):
  Section 3, `\label{testfunction}`, `\label{conditionI1}`, `\label{2000}`,
  `\label{newweaksolution5}`, `\label{2001}`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_00729

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal

/-! ### 1. Smooth Spatial Radial Cutoff -/

section SpatialCutoff

/-- Smooth radial spatial cutoff $\varphi_1(x)$ on $\mathbb{R}^d$, equal to $1$ on
$\{\|x\| \le B\}$, smoothly decreasing on the annulus $\{B < \|x\| < 2B\}$, and vanishing on
$\{\|x\| \ge 2B\}$. -/
def paperSpatialProfile {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2))

lemma paperSpatialProfile_def {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperSpatialProfile B x =
      TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)) := rfl

@[simp, grind =]
theorem paperSpatialProfile_apply {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperSpatialProfile B x =
      TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)) := rfl

/-- `paperSpatialProfile B` is everywhere nonnegative. -/
theorem paperSpatialProfile_nonneg {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ paperSpatialProfile B x :=
  TauCeti.PDE.radialCutoffProfile_nonneg _

/-- `paperSpatialProfile B` is bounded above by `1`. -/
theorem paperSpatialProfile_le_one {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    paperSpatialProfile B x ≤ 1 :=
  TauCeti.PDE.radialCutoffProfile_le_one _

/-- For `B > 0`, `paperSpatialProfile B x = 1` whenever `‖x‖ ≤ B`. -/
theorem paperSpatialProfile_eq_one_of_norm_le {d : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ B) :
    paperSpatialProfile B x = 1 := by
  have hsq : ‖x‖ ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  have hle : 1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) ≤ 1 := by
    linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity : 0 ≤ 3 * B ^ 2)]
  exact TauCeti.PDE.radialCutoffProfile_eq_one_of_le hle

/-- For `B > 0`, `paperSpatialProfile B x = 0` whenever `2 * B ≤ ‖x‖`. -/
theorem paperSpatialProfile_eq_zero_of_le_norm {d : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * B ≤ ‖x‖) :
    paperSpatialProfile B x = 0 := by
  have hsq : 4 * B ^ 2 ≤ ‖x‖ ^ 2 := by
    calc 4 * B ^ 2 = (2 * B) ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  have hdiv : 1 ≤ (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) :=
    (one_le_div (by positivity)).mpr (by linarith)
  exact TauCeti.PDE.radialCutoffProfile_eq_zero_of_ge (by linarith)

/-- `paperSpatialProfile B` is infinitely smooth on $\mathbb{R}^d$. -/
theorem contDiff_paperSpatialProfile {d : ℕ} {n : ℕ∞} (B : ℝ) :
    ContDiff ℝ n (paperSpatialProfile (d := d) B) :=
  TauCeti.PDE.contDiff_radialCutoffProfile.comp
    (contDiff_const.add (((contDiff_norm_sq ℝ).sub contDiff_const).div_const (3 * B ^ 2)))

/-- Topological support of `paperSpatialProfile B` is contained in `Metric.closedBall 0 (2 * B)`. -/
theorem tsupport_paperSpatialProfile_subset_closedBall {d : ℕ} {B : ℝ} (hB : 0 < B) :
    tsupport (paperSpatialProfile (d := d) B) ⊆ Metric.closedBall 0 (2 * B) := by
  refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun hgt ↦ hx (paperSpatialProfile_eq_zero_of_le_norm hB hgt.le)

/-- `paperSpatialProfile B` has compact support for `B > 0`. -/
theorem hasCompactSupport_paperSpatialProfile {d : ℕ} {B : ℝ} (hB : 0 < B) :
    HasCompactSupport (paperSpatialProfile (d := d) B) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)).of_isClosed_subset
    (isClosed_tsupport _) (tsupport_paperSpatialProfile_subset_closedBall hB)

/-- Rescaling identity `paperSpatialProfile B x = paperSpatialProfile 1 (B⁻¹ • x)` for `B > 0`. -/
theorem paperSpatialProfile_eq_comp_inv_smul {d : ℕ} {B : ℝ} (hB : 0 < B)
    (x : EuclideanSpace ℝ (Fin d)) :
    paperSpatialProfile B x = paperSpatialProfile 1 (B⁻¹ • x) := by
  rw [paperSpatialProfile_apply, paperSpatialProfile_apply, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hB]
  congr 1
  field_simp [hB.ne']

/-- Explicit radial chain-rule formula for the gradient of `paperSpatialProfile B`. -/
theorem gradient_paperSpatialProfile_eq {d : ℕ} (B : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (paperSpatialProfile B) x =
      (deriv TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)) *
        (2 / (3 * B ^ 2))) • x := by
  have hnsq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) ((2 : ℝ) • x) x := by
    simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x
  have hprof : HasDerivAt TauCeti.PDE.radialCutoffProfile
      (deriv TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)))
      (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)) :=
    ((TauCeti.PDE.contDiff_radialCutoffProfile (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have harg1d : HasDerivAt (fun s : ℝ ↦ 1 + (s - B ^ 2) / (3 * B ^ 2))
      (1 / (3 * B ^ 2)) (‖x‖ ^ 2) :=
    (((hasDerivAt_id (‖x‖ ^ 2)).sub_const (B ^ 2)).div_const (3 * B ^ 2)).const_add 1
      |>.congr_deriv (by ring)
  have hcomp1d : HasDerivAt
      (fun s : ℝ ↦ TauCeti.PDE.radialCutoffProfile (1 + (s - B ^ 2) / (3 * B ^ 2)))
      (deriv TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2)) *
        (1 / (3 * B ^ 2))) (‖x‖ ^ 2) :=
    HasDerivAt.comp (h₂ := TauCeti.PDE.radialCutoffProfile) (‖x‖ ^ 2) hprof harg1d
  have hgrad := HasDerivAt.comp_hasGradientAt
    (f := fun s : ℝ ↦ TauCeti.PDE.radialCutoffProfile (1 + (s - B ^ 2) / (3 * B ^ 2)))
    (g := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) hcomp1d hnsq
  refine hgrad.gradient.trans ?_
  rw [smul_smul]
  congr 1
  ring

/-- Rescaling identity for `∇ (paperSpatialProfile B)` when `B > 0`. -/
theorem gradient_paperSpatialProfile_eq_inv_smul {d : ℕ} {B : ℝ} (hB : 0 < B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (paperSpatialProfile B) x = B⁻¹ • ∇ (paperSpatialProfile 1) (B⁻¹ • x) := by
  rw [gradient_paperSpatialProfile_eq B x, gradient_paperSpatialProfile_eq 1 (B⁻¹ • x),
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hB, smul_smul, smul_smul]
  congr 1
  have harg : 1 + ((B⁻¹ * ‖x‖) ^ 2 - 1 ^ 2) / (3 * 1 ^ 2) =
      1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) := by
    field_simp [hB.ne']
  rw [harg]
  field_simp [hB.ne']

private lemma deriv_radialCutoffProfile_eq_zero_of_le {s : ℝ} (hs : s ≤ 1) :
    deriv TauCeti.PDE.radialCutoffProfile s = 0 := by
  have hd : HasDerivWithinAt TauCeti.PDE.radialCutoffProfile
      (deriv TauCeti.PDE.radialCutoffProfile s) (Set.Iic s) s :=
    ((TauCeti.PDE.contDiff_radialCutoffProfile (n := 1)).differentiable
      one_ne_zero s).hasDerivAt.hasDerivWithinAt
  have hc : HasDerivWithinAt TauCeti.PDE.radialCutoffProfile 0 (Set.Iic s) s :=
    (hasDerivWithinAt_const s (Set.Iic s) (1 : ℝ)).congr
      (fun y hy ↦ TauCeti.PDE.radialCutoffProfile_eq_one_of_le (hy.trans hs))
      (TauCeti.PDE.radialCutoffProfile_eq_one_of_le hs)
  rw [← hd.derivWithin (uniqueDiffWithinAt_Iic s), hc.derivWithin (uniqueDiffWithinAt_Iic s)]

private lemma deriv_radialCutoffProfile_eq_zero_of_ge {s : ℝ} (hs : 2 ≤ s) :
    deriv TauCeti.PDE.radialCutoffProfile s = 0 := by
  have hd : HasDerivWithinAt TauCeti.PDE.radialCutoffProfile
      (deriv TauCeti.PDE.radialCutoffProfile s) (Set.Ici s) s :=
    ((TauCeti.PDE.contDiff_radialCutoffProfile (n := 1)).differentiable
      one_ne_zero s).hasDerivAt.hasDerivWithinAt
  have hc : HasDerivWithinAt TauCeti.PDE.radialCutoffProfile 0 (Set.Ici s) s :=
    (hasDerivWithinAt_const s (Set.Ici s) (0 : ℝ)).congr
      (fun y hy ↦ TauCeti.PDE.radialCutoffProfile_eq_zero_of_ge (hs.trans hy))
      (TauCeti.PDE.radialCutoffProfile_eq_zero_of_ge hs)
  rw [← hd.derivWithin (uniqueDiffWithinAt_Ici s), hc.derivWithin (uniqueDiffWithinAt_Ici s)]

/-- For `B > 0`, the gradient of `paperSpatialProfile B` vanishes outside the open annulus
`annulusB d B = {x | B < ‖x‖ ∧ ‖x‖ < 2 * B}` (i.e., when `‖x‖ ≤ B` or `2 * B ≤ ‖x‖`). -/
theorem gradient_paperSpatialProfile_eq_zero_of_notMem_annulusB {d : ℕ} {B : ℝ} (hB : 0 < B)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ annulusB d B) :
    ∇ (paperSpatialProfile B) x = 0 := by
  rw [gradient_paperSpatialProfile_eq]
  rw [mem_annulusB_iff, not_and_or, not_lt, not_lt] at hx
  rcases hx with hle | hge
  · have hsq : ‖x‖ ^ 2 ≤ B ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hle
    have hs : 1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) ≤ 1 := by
      linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsq) (by positivity : 0 ≤ 3 * B ^ 2)]
    rw [deriv_radialCutoffProfile_eq_zero_of_le hs, zero_mul, zero_smul]
  · have hsq : 4 * B ^ 2 ≤ ‖x‖ ^ 2 := by
      calc 4 * B ^ 2 = (2 * B) ^ 2 := by ring
        _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hge
    have hdiv : 1 ≤ (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) :=
      (one_le_div (by positivity)).mpr (by linarith)
    rw [deriv_radialCutoffProfile_eq_zero_of_ge (by linarith), zero_mul, zero_smul]

/-- Uniform scale-invariant gradient bound `‖∇ (paperSpatialProfile B) x‖ ≤ C₁ / B` with `C₁ > 0`
independent of `B > 0` and `x ∈ ℝ^d`. -/
theorem exists_norm_gradient_paperSpatialProfile_le (d : ℕ) :
    ∃ C₁ > 0, ∀ (B : ℝ) (x : EuclideanSpace ℝ (Fin d)), 0 < B →
      ‖∇ (paperSpatialProfile B) x‖ ≤ C₁ / B := by
  have hd_cont : Continuous (deriv TauCeti.PDE.radialCutoffProfile) :=
    (TauCeti.PDE.contDiff_radialCutoffProfile (n := 1)).continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd_cont.continuousOn (s := Set.Icc (1 : ℝ) 2))
  let M₀ := max M 0
  refine ⟨(4 / 3) * (M₀ + 1), by positivity, fun B x hB ↦ ?_⟩
  by_cases hx : x ∈ annulusB d B
  · rw [mem_annulusB_iff] at hx
    have hsq1 : B ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith) hx.1.le
    have hsq2 : ‖x‖ ^ 2 ≤ 4 * B ^ 2 := by
      calc ‖x‖ ^ 2 ≤ (2 * B) ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx.2.le
        _ = 4 * B ^ 2 := by ring
    have hs_mem : 1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) ∈ Set.Icc (1 : ℝ) 2 := by
      refine ⟨by linarith [div_nonneg (sub_nonneg.mpr hsq1) (by positivity : 0 ≤ 3 * B ^ 2)], ?_⟩
      have hdiv : (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have hder_le : |deriv TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2))| ≤
        M₀ + 1 := by
      have h1 := hM _ hs_mem
      rw [Real.norm_eq_abs] at h1
      linarith [le_max_left M 0]
    rw [gradient_paperSpatialProfile_eq, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : 0 < 2 / (3 * B ^ 2))]
    calc |deriv TauCeti.PDE.radialCutoffProfile (1 + (‖x‖ ^ 2 - B ^ 2) / (3 * B ^ 2))| *
            (2 / (3 * B ^ 2)) * ‖x‖
        ≤ (M₀ + 1) * (2 / (3 * B ^ 2)) * (2 * B) := by
          gcongr
          exact hx.2.le
      _ = ((4 / 3) * (M₀ + 1)) / B := by
          field_simp [hB.ne']
          ring
  · rw [gradient_paperSpatialProfile_eq_zero_of_notMem_annulusB hB hx, norm_zero]
    positivity

end SpatialCutoff

/-! ### 2. Product Test Functions and Admissibility -/

section ProductTestFunctions

/-- Auxiliary product cutoff $\tilde{\varphi}(t, x) = \varphi_1(x)^\ell \varphi_2(t)$ on
$\mathbb{R} \times \mathbb{R}^d$. -/
def paperTildePhi {d : ℕ} (B T ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1

lemma paperTildePhi_def {d : ℕ} (B T ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    paperTildePhi B T ℓ η z = paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 := rfl

@[simp, grind =]
theorem paperTildePhi_apply {d : ℕ} (B T ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    paperTildePhi B T ℓ η z = paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 := rfl

/-- Test function $\varphi(t, x) = D_{t|T}^\delta \tilde{\varphi}(t, x) =
\varphi_1(x)^\ell D_{t|T}^\delta \varphi_2(t)$ on $\mathbb{R} \times \mathbb{R}^d$. -/
def paperTestPhi {d : ℕ} (B T δ ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  paperSpatialProfile B z.2 ^ ℓ *
    MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) z.1

lemma paperTestPhi_def {d : ℕ} (B T δ ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    paperTestPhi B T δ ℓ η z = paperSpatialProfile B z.2 ^ ℓ *
      MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) z.1 := rfl

@[simp, grind =]
theorem paperTestPhi_apply {d : ℕ} (B T δ ℓ η : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    paperTestPhi B T δ ℓ η z = paperSpatialProfile B z.2 ^ ℓ *
      MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) z.1 := rfl

/-- Explicit power-law evaluation of `paperTestPhi` when `0 < T`, `0 < δ < 1`, and `δ < η`. -/
theorem paperTestPhi_eq {d : ℕ} {B T δ ℓ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : δ < η) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    paperTestPhi B T δ ℓ η z = paperSpatialProfile B z.2 ^ ℓ *
      ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) *
        timeCutoffPower T (η - δ) z.1) := by
  rw [paperTestPhi_apply, (riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 hη).2 z.1]

/-- `paperTestPhi B T δ ℓ η` is everywhere nonnegative. -/
theorem paperTestPhi_nonneg {d : ℕ} {B T δ ℓ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : δ < η) (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    0 ≤ paperTestPhi B T δ ℓ η z := by
  rw [paperTestPhi_eq hT hδ0 hδ1 hη]
  have hG1 : 0 ≤ Real.Gamma (η + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hG2 : 0 ≤ Real.Gamma (η + 1 - δ) := (Real.Gamma_pos_of_pos (by linarith)).le
  exact mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg B z.2) ℓ)
    (mul_nonneg (mul_nonneg (div_nonneg hG1 hG2) (Real.rpow_nonneg hT.le _))
      (timeCutoffPower_nonneg T (η - δ) z.1))

/-- `paperTestPhi B T δ ℓ η` vanishes at `t = T`. -/
theorem paperTestPhi_apply_top {d : ℕ} {B T δ ℓ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη : δ < η) (x : EuclideanSpace ℝ (Fin d)) :
    paperTestPhi B T δ ℓ η (T, x) = 0 := by
  rw [paperTestPhi_eq hT hδ0 hδ1 hη, timeCutoffPower_of_ge hT (sub_pos.mpr hη) le_rfl]
  simp

private lemma hasDerivAt_max_zero_rpow' {κ : ℝ} (hκ : 1 < κ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ max y 0 ^ κ) (κ * max x 0 ^ (κ - 1)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, Real.zero_rpow (by linarith : κ - 1 ≠ 0), mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [max_eq_right (mem_Iio.mp hy).le, Real.zero_rpow (by linarith)]
  · rw [max_self, Real.zero_rpow (by linarith : κ - 1 ≠ 0), mul_zero, hasDerivAt_iff_tendsto_slope]
    have htend : Tendsto (fun y : ℝ ↦ ‖y‖ ^ (κ - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun y : ℝ ↦ ‖y‖ ^ (κ - 1)) 0 :=
        continuous_norm.continuousAt.rpow_const (Or.inr (by linarith))
      simpa [Real.zero_rpow (by linarith : κ - 1 ≠ 0)] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    rw [slope_def_field, sub_zero, max_self, Real.zero_rpow (by linarith), sub_zero]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [max_eq_right hy0, Real.zero_rpow (by linarith), zero_div, norm_zero]
      exact Real.rpow_nonneg (norm_nonneg y) _
    · rw [max_eq_left hy0.le, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hy0, abs_div,
        abs_of_pos (Real.rpow_pos_of_pos hy0 _), abs_of_pos hy0, ← Real.rpow_sub_one hy0.ne']
  · rw [max_eq_left hx.le]
    refine (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [max_eq_left (mem_Ioi.mp hy).le]

private lemma contDiff_one_max_zero_rpow {κ : ℝ} (hκ : 1 < κ) :
    ContDiff ℝ 1 (fun y : ℝ ↦ max y 0 ^ κ) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun y ↦ (hasDerivAt_max_zero_rpow' hκ y).differentiableAt, ?_⟩
  have hder : deriv (fun y : ℝ ↦ max y 0 ^ κ) = fun y ↦ κ * max y 0 ^ (κ - 1) :=
    funext fun y ↦ (hasDerivAt_max_zero_rpow' hκ y).deriv
  rw [hder]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    fun _ ↦ Or.inr (by linarith))

private lemma contDiff_two_timeCutoffPower (T : ℝ) {κ : ℝ} (hκ : 2 < κ) :
    ContDiff ℝ 2 (timeCutoffPower T κ) := by
  have hcd2 : ContDiff ℝ 2 (fun y : ℝ ↦ max y 0 ^ κ) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_cast, contDiff_succ_iff_deriv]
    have hder : deriv (fun y : ℝ ↦ max y 0 ^ κ) = fun y ↦ κ * max y 0 ^ (κ - 1) :=
      funext fun y ↦ (hasDerivAt_max_zero_rpow' (by linarith) y).deriv
    refine ⟨fun y ↦ (hasDerivAt_max_zero_rpow' (by linarith) y).differentiableAt, by simp, ?_⟩
    rw [hder]
    exact contDiff_const.mul (contDiff_one_max_zero_rpow (by linarith))
  exact hcd2.comp (contDiff_const.sub (contDiff_id.div_const T))

/-- `paperTestPhi B T δ ℓ η` is `C^2` on $\mathbb{R} \times \mathbb{R}^d$ whenever `0 < T`,
`0 < δ < 1`, `2 ≤ ℓ`, and `2 + δ < η`. -/
theorem contDiff_paperTestPhi {d : ℕ} {B T δ ℓ η : ℝ} (hT : 0 < T) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓ : 2 ≤ ℓ) (hη : 2 + δ < η) :
    ContDiff ℝ 2 (paperTestPhi (d := d) B T δ ℓ η) := by
  have heq : paperTestPhi (d := d) B T δ ℓ η = fun z ↦
      paperSpatialProfile B z.2 ^ ℓ *
        ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) *
          timeCutoffPower T (η - δ) z.1) :=
    funext (paperTestPhi_eq hT hδ0 hδ1 (by linarith))
  rw [heq]
  have hspace : ContDiff ℝ (2 : ℕ) (fun x : EuclideanSpace ℝ (Fin d) ↦
      paperSpatialProfile B x ^ ℓ) :=
    (contDiff_paperSpatialProfile B (n := 2)).rpow_const_of_le (by exact_mod_cast hℓ)
  have htime : ContDiff ℝ 2 (fun t : ℝ ↦
      (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) * timeCutoffPower T (η - δ) t) :=
    contDiff_const.mul (contDiff_two_timeCutoffPower T (by linarith))
  exact (hspace.comp contDiff_snd).mul (htime.comp contDiff_fst)

/-- Topological support of `paperTestPhi B T δ ℓ η` in $\mathbb{R} \times \mathbb{R}^d$ is
contained in $(-\infty, T] \times \overline{B(0, 2B)}$. -/
theorem tsupport_paperTestPhi_subset {d : ℕ} {B T δ ℓ η : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 0 < ℓ) (hη : δ < η) :
    tsupport (paperTestPhi (d := d) B T δ ℓ η) ⊆
      Set.Iic T ×ˢ Metric.closedBall 0 (2 * B) := by
  refine closure_minimal (fun z hz ↦ ?_) (isClosed_Iic.prod Metric.isClosed_closedBall)
  rw [Function.mem_support, paperTestPhi_eq hT hδ0 hδ1 hη] at hz
  refine ⟨le_of_not_gt fun hgt ↦ hz ?_, ?_⟩
  · rw [timeCutoffPower_of_ge hT (sub_pos.mpr hη) hgt.le]
    simp
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_not_gt fun hgt ↦ hz ?_
    rw [paperSpatialProfile_eq_zero_of_le_norm hB hgt.le, Real.zero_rpow hℓ.ne']
    simp

/-- On the half-space $[0, \infty) \times \mathbb{R}^d$, the topological support of `paperTestPhi`
is contained in $[0, T] \times \overline{B(0, 2B)}$. -/
theorem tsupport_paperTestPhi_half_subset {d : ℕ} {B T δ ℓ η : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 0 < ℓ) (hη : δ < η) :
    tsupport (fun z : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) ↦
        paperTestPhi B T δ ℓ η (z.1, z.2)) ⊆
      ((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 T) ×ˢ
        Metric.closedBall 0 (2 * B) := by
  have hcl : IsClosed (((Subtype.val : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc (0 : ℝ) T) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 * B)) :=
    (isClosed_Icc.preimage continuous_subtype_val).prod Metric.isClosed_closedBall
  refine closure_minimal (fun z hz ↦ ?_) hcl
  rw [Function.mem_support, paperTestPhi_eq hT hδ0 hδ1 hη] at hz
  refine ⟨⟨z.1.2, le_of_not_gt fun hgt ↦ hz ?_⟩, ?_⟩
  · rw [timeCutoffPower_of_ge hT (sub_pos.mpr hη) hgt.le]
    simp
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_not_gt fun hgt ↦ hz ?_
    rw [paperSpatialProfile_eq_zero_of_le_norm hB hgt.le, Real.zero_rpow hℓ.ne']
    simp

/-- `paperTestPhi B T δ ℓ η` has compact slab support on `[0, T]`. -/
theorem hasCompactSlabSupport_paperTestPhi {d : ℕ} {B T δ ℓ η : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 0 < ℓ) (hη : δ < η) :
    HasCompactSlabSupport d T (paperTestPhi B T δ ℓ η) := by
  refine hasCompactSlabSupport_iff_exists_radius.mpr
    ⟨2 * B, by positivity, fun t _ x hx ↦ ?_⟩
  rw [paperTestPhi_eq hT hδ0 hδ1 hη] at hx
  refine ⟨le_of_not_gt fun hgt ↦ hx ?_, le_of_not_gt fun hgt ↦ hx ?_⟩
  · rw [timeCutoffPower_of_ge hT (sub_pos.mpr hη) hgt.le]
    simp
  · rw [paperSpatialProfile_eq_zero_of_le_norm hB hgt.le, Real.zero_rpow hℓ.ne']
    simp

private lemma memLp_of_continuous_of_vanishes_outside_Icc_closedBall {d : ℕ} {B T : ℝ}
    {F : Type*} [NormedAddCommGroup F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} (hf_cont : Continuous f)
    (hf_supp : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) → f z = 0)
    (r : ℝ≥0∞) :
    MemLp f r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B)
  have hK_cpt : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 (2 * B))
  have : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK_cpt.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hK_cpt.exists_bound_of_continuousOn hf_cont.continuousOn
  have hK_lp : MemLp f r (volume.restrict K) :=
    MemLp.of_bound hf_cont.aestronglyMeasurable M
      (ae_restrict_of_forall_mem hK_cpt.measurableSet hM)
  have hind_vol : MemLp (K.indicator f) r volume :=
    (memLp_indicator_iff_restrict hK_cpt.measurableSet.nullMeasurableSet).mpr hK_lp
  have hind_lp : MemLp (K.indicator f) r (volume.restrict (Set.Ioi 0 ×ˢ Set.univ)) :=
    hind_vol.mono_measure Measure.restrict_le_self
  refine hind_lp.ae_eq ?_
  filter_upwards [ae_restrict_mem (isOpen_Ioi.prod isOpen_univ).measurableSet] with z hz
  by_cases hzK : z ∈ K
  · exact Set.indicator_of_mem hzK f
  · rw [Set.indicator_of_notMem hzK, hf_supp z hz.1 hzK]

/-- `paperTestPhi B T δ ℓ η` is an admissible test function in the sense of Definition 3.1. -/
theorem isAdmissibleTestFun_paperTestPhi {d : ℕ} {B T δ ℓ η : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 2 ≤ ℓ) (hη : 2 + δ < η) (p : ℝ≥0∞) :
    IsAdmissibleTestFun d p T (paperTestPhi B T δ ℓ η) := by
  have hcd2 : ContDiff ℝ 2 (paperTestPhi (d := d) B T δ ℓ η) :=
    contDiff_paperTestPhi hT hδ0 hδ1 hℓ hη
  have hsupp : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) →
      paperTestPhi B T δ ℓ η z = 0 := by
    intro z hz1 hzK
    rw [paperTestPhi_eq hT hδ0 hδ1 (by linarith)]
    simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, not_and_or,
      not_le] at hzK
    rcases hzK with (h0 | hT') | hB'
    · linarith
    · rw [timeCutoffPower_of_ge hT (by linarith) hT'.le]
      simp
    · rw [paperSpatialProfile_eq_zero_of_le_norm hB hB'.le, Real.zero_rpow (by linarith)]
      simp
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∇ (fun x ↦ paperTestPhi B T δ ℓ η (z.1, x)) z.2
  have hg_eq : g = fun z ↦
      MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) z.1 •
        ∇ (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ ℓ) z.2 := by
    ext ⟨t, x⟩
    simp only [g]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ paperTestPhi B T δ ℓ η (t, y)) =
        MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) t •
          fun y : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B y ^ ℓ := by
      ext y
      simp only [paperTestPhi_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hfun, TauCeti.gradient_const_smul, RCLike.conj_to_real]
  have hg_cont : Continuous g := by
    rw [hg_eq]
    have htime_cont : Continuous
        (MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η)) := by
      have heq : MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) =
          fun t ↦ (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) *
            timeCutoffPower T (η - δ) t :=
        funext (riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 (by linarith)).2
      rw [heq]
      exact continuous_const.mul (continuous_timeCutoffPower T (by linarith))
    have hspace_cd : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B x ^ ℓ) :=
      ((contDiff_paperSpatialProfile B (n := 2)).rpow_const_of_le (by exact_mod_cast hℓ)).of_le
        (by norm_num)
    exact (htime_cont.comp continuous_fst).smul
      ((hspace_cd.continuous_gradient one_ne_zero).comp continuous_snd)
  have hg_supp : ∀ z : ℝ × EuclideanSpace ℝ (Fin d),
      0 < z.1 → z ∉ Set.Icc 0 T ×ˢ Metric.closedBall 0 (2 * B) → g z = 0 := by
    intro z hz1 hzK
    rw [hg_eq]
    dsimp only
    simp only [Set.mem_prod, Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, not_and_or,
      not_le] at hzK
    rcases hzK with (h0 | hT') | hB'
    · linarith
    · rw [(riemannLiouvilleDerivRight_timeCutoffPower hT hδ0 hδ1 (by linarith)).2 z.1,
        timeCutoffPower_of_ge hT (by linarith) hT'.le]
      simp
    · have hev : (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ ℓ) =ᶠ[𝓝 z.2]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hB'] with y hy
        rw [paperSpatialProfile_eq_zero_of_le_norm hB (le_of_lt hy), Real.zero_rpow (by linarith)]
      rw [hev.gradient_eq]
      simp
  refine ⟨memLp_of_continuous_of_vanishes_outside_Icc_closedBall hcd2.continuous hsupp 2,
    memLp_of_continuous_of_vanishes_outside_Icc_closedBall hcd2.continuous hsupp p,
    ⟨g, ?_, memLp_of_continuous_of_vanishes_outside_Icc_closedBall hg_cont hg_supp p⟩,
    hasCompactSlabSupport_paperTestPhi hB hT hδ0 hδ1 (by linarith) (by linarith)⟩
  rw [hasHalfSpaceWeakGrad_iff]
  refine Eventually.of_forall fun t ↦ ?_
  have hslice : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) ↦ paperTestPhi B T δ ℓ η (t, x)) :=
    (hcd2.of_le (by norm_num)).comp (contDiff_const.prodMk contDiff_id)
  exact TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hslice.contDiffOn

end ProductTestFunctions

/-! ### 3. Spatial, Temporal, and Space-Time Capacity Scaling Bounds -/

section CapacityScaling

/-- Exact spatial mass scaling on `openBall2B d B`:
$\int_{\Omega(B)} \varphi_1(x)^\ell\,dx = \bigl(\int_{\Omega(1)} \varphi_1(y)^\ell\,dy\bigr) B^d$.
-/
theorem setIntegral_openBall2B_paperSpatialProfile_pow {d : ℕ} {B ℓ : ℝ} (hB : 0 < B)
    (hℓ : 0 < ℓ) :
    ∫ x in openBall2B d B, paperSpatialProfile B x ^ ℓ =
      (∫ y in openBall2B d 1, paperSpatialProfile 1 y ^ ℓ) * B ^ d := by
  have hzero : ∀ {R : ℝ}, 0 < R → ∀ x ∉ openBall2B d R, paperSpatialProfile R x ^ ℓ = 0 := by
    intro R hR x hx
    rw [mem_openBall2B_iff, not_lt] at hx
    rw [paperSpatialProfile_eq_zero_of_le_norm hR hx, Real.zero_rpow hℓ.ne']
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hB),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero zero_lt_one)]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ ℓ) =
      fun x ↦ paperSpatialProfile 1 (B⁻¹ • x) ^ ℓ :=
    funext fun x ↦ by rw [paperSpatialProfile_eq_comp_inv_smul hB x]
  rw [hfun, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile 1 y ^ ℓ) hB.le,
    finrank_euclideanSpace_fin, smul_eq_mul, mul_comm]

/-- Exact spatial gradient-capacity scaling on `openBall2B d B`:
$\int_{\Omega(B)} \varphi_1(x)^{\ell - s} |\nabla \varphi_1(x)|^s\,dx =
C_{\mathrm{space}} B^{d - s}$. -/
theorem setIntegral_openBall2B_paperSpatialProfile_mul_norm_gradient {d : ℕ} {B s ℓ : ℝ}
    (hB : 0 < B) (hℓs : s < ℓ) :
    ∫ x in openBall2B d B,
        paperSpatialProfile B x ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) x‖ ^ s =
      (∫ y in openBall2B d 1,
          paperSpatialProfile 1 y ^ (ℓ - s) * ‖∇ (paperSpatialProfile 1) y‖ ^ s) *
        B ^ ((d : ℝ) - s) := by
  have hzero : ∀ {R : ℝ}, 0 < R → ∀ x ∉ openBall2B d R,
      paperSpatialProfile R x ^ (ℓ - s) * ‖∇ (paperSpatialProfile R) x‖ ^ s = 0 := by
    intro R hR x hx
    rw [mem_openBall2B_iff, not_lt] at hx
    rw [paperSpatialProfile_eq_zero_of_le_norm hR hx, Real.zero_rpow (sub_pos.mpr hℓs).ne',
      zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hzero hB),
    setIntegral_eq_integral_of_forall_compl_eq_zero (hzero zero_lt_one)]
  have hfun : (fun x : EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile B x ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) x‖ ^ s) =
      fun x ↦ B ^ (-s) * (paperSpatialProfile 1 (B⁻¹ • x) ^ (ℓ - s) *
        ‖∇ (paperSpatialProfile 1) (B⁻¹ • x)‖ ^ s) := by
    ext x
    rw [paperSpatialProfile_eq_comp_inv_smul hB x, gradient_paperSpatialProfile_eq_inv_smul hB x,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hB,
      Real.mul_rpow (inv_nonneg.mpr hB.le) (norm_nonneg _), Real.inv_rpow hB.le,
      ← Real.rpow_neg hB.le]
    ring
  rw [hfun, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        paperSpatialProfile 1 y ^ (ℓ - s) * ‖∇ (paperSpatialProfile 1) y‖ ^ s) hB.le,
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
    ← Real.rpow_natCast B d, ← Real.rpow_add hB, neg_add_eq_sub, mul_comm (B ^ ((d : ℝ) - s))]

private lemma setIntegral_Ioo_one_sub_div_rpow {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) :
    ∫ t in Set.Ioo 0 T, (1 - t / T) ^ κ = T / (κ + 1) := by
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun x : ℝ ↦ -(T / (κ + 1)) * (1 - x / T) ^ (κ + 1)) ((1 - t / T) ^ κ) t := by
    intro t _
    have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x / T) (-T⁻¹) t := by
      simpa [one_div] using (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id t).div_const T)
    have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x / T) ^ (κ + 1))
        ((κ + 1) * (1 - t / T) ^ (κ + 1 - 1) * (-T⁻¹)) t :=
      (Real.hasDerivAt_rpow_const (Or.inr (by linarith : 1 ≤ κ + 1))).comp t hinner
    refine (hpow.const_mul (-(T / (κ + 1)))).congr_deriv ?_
    rw [show κ + 1 - 1 = κ by ring]
    field_simp [hT.ne', (by linarith : κ + 1 ≠ 0)]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - t / T) ^ κ) volume 0 T :=
    ((continuous_const.sub (continuous_id.div_const T)).rpow_const
      fun _ ↦ Or.inr hκ.le).intervalIntegrable 0 T
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have hκ1 : κ + 1 ≠ 0 := by linarith
  simp [hT.ne', Real.zero_rpow hκ1]

/-- Exact temporal capacity scaling on `(0, T)` for the second-order fractional derivative
$D_{t|T}^{1 + \delta} \varphi_2$. -/
theorem setIntegral_Ioo_timeCutoffPower_rlDerivTwo_rpow {T δ r η : ℝ} (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hr : 1 < r) (hη : (1 + δ) * r + 1 < η) :
    ∫ t in Set.Ioo 0 T, timeCutoffPower T η t ^ (-(r - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
          (timeCutoffPower T η) t| ^ r =
      ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r / (η - (δ + 1) * r + 1)) *
        T ^ (1 - (δ + 1) * r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have h1δ : 1 + δ < η := by nlinarith
  have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η - δ) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ timeCutoffPower T η t ^ (-(r - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) t| ^ r)
      (fun t : ℝ ↦ (Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r * T ^ (-(1 + δ) * r) *
        (1 - t / T) ^ (η - (δ + 1) * r))
      (Set.Ioo 0 T) := by
    intro t ht
    dsimp only
    have hpos : 0 < 1 - t / T := sub_pos.mpr ((div_lt_one hT).mpr ht.2)
    rw [timeCutoffPower_of_le hT η ht.2.le,
      riemannLiouvilleDerivRightTwo_timeCutoffPower_of_mem_Icc hT hδ0 hδ1 h1δ
        (Ioo_subset_Icc_self ht)]
    have habs : |(Real.Gamma (η + 1) / Real.Gamma (η - δ)) * T ^ (-(1 + δ)) *
          (1 - t / T) ^ (η - δ - 1)| =
        (Real.Gamma (η + 1) / Real.Gamma (η - δ)) * T ^ (-(1 + δ)) *
          (1 - t / T) ^ (η - δ - 1) :=
      abs_of_pos (mul_pos (mul_pos hG (Real.rpow_pos_of_pos hT _)) (Real.rpow_pos_of_pos hpos _))
    rw [habs, ← Real.rpow_mul hpos.le,
      Real.mul_rpow (mul_nonneg hG.le (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow hG.le (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hpos.le]
    have hmul : (1 - t / T) ^ (η * -(r - 1)) * (1 - t / T) ^ ((η - δ - 1) * r) =
        (1 - t / T) ^ (η - (δ + 1) * r) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc (1 - t / T) ^ (η * -(r - 1)) *
          ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r * T ^ (-(1 + δ) * r) *
            (1 - t / T) ^ ((η - δ - 1) * r))
        = (Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r * T ^ (-(1 + δ) * r) *
            ((1 - t / T) ^ (η * -(r - 1)) * (1 - t / T) ^ ((η - δ - 1) * r)) := by ring
      _ = (Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r * T ^ (-(1 + δ) * r) *
            (1 - t / T) ^ (η - (δ + 1) * r) := by rw [hmul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    setIntegral_Ioo_one_sub_div_rpow hT (by linarith : 0 < η - (δ + 1) * r)]
  have hT_pow : T ^ (-(1 + δ) * r) * T = T ^ (1 - (δ + 1) * r) := by
    rw [← Real.rpow_add_one hT.ne']
    congr 1
    ring
  calc (Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r * T ^ (-(1 + δ) * r) *
        (T / (η - (δ + 1) * r + 1))
      = ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r / (η - (δ + 1) * r + 1)) *
          (T ^ (-(1 + δ) * r) * T) := by ring
    _ = ((Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r / (η - (δ + 1) * r + 1)) *
          T ^ (1 - (δ + 1) * r) := by rw [hT_pow]

/-- Exact temporal capacity scaling on `(0, T)` for the first-order fractional derivative
$D_{t|T}^\delta \varphi_2$. -/
theorem setIntegral_Ioo_timeCutoffPower_rlDerivOne_rpow {T δ p s η : ℝ} (hT : 0 < T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hp : 1 < p) (hs : p < s) (hη : δ * (s / p) + 1 < η) :
    ∫ t in Set.Ioo 0 T, timeCutoffPower T η t ^ (-(s / p - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
          (timeCutoffPower T η) t| ^ (s / p) =
      ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) / (η - δ * (s / p) + 1)) *
        T ^ (1 - δ * (s / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs0 : 0 < s := hp0.trans hs
  have hsp0 : 0 < s / p := div_pos hs0 hp0
  have hδη : δ < η := by nlinarith
  have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ timeCutoffPower T η t ^ (-(s / p - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) t| ^ (s / p))
      (fun t : ℝ ↦ (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) * T ^ (-δ * (s / p)) *
        (1 - t / T) ^ (η - δ * (s / p)))
      (Set.Ioo 0 T) := by
    intro t ht
    dsimp only
    have hpos : 0 < 1 - t / T := sub_pos.mpr ((div_lt_one hT).mpr ht.2)
    rw [timeCutoffPower_of_le hT η ht.2.le,
      riemannLiouvilleDerivRight_timeCutoffPower_of_mem_Icc hT hδ0 hδ1 hδη
        (Ioo_subset_Icc_self ht)]
    have habs : |(Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) *
          (1 - t / T) ^ (η - δ)| =
        (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) * T ^ (-δ) * (1 - t / T) ^ (η - δ) :=
      abs_of_pos (mul_pos (mul_pos hG (Real.rpow_pos_of_pos hT _)) (Real.rpow_pos_of_pos hpos _))
    rw [habs, ← Real.rpow_mul hpos.le,
      Real.mul_rpow (mul_nonneg hG.le (Real.rpow_nonneg hT.le _)) (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow hG.le (Real.rpow_nonneg hT.le _),
      ← Real.rpow_mul hT.le, ← Real.rpow_mul hpos.le]
    have hmul : (1 - t / T) ^ (η * -(s / p - 1)) * (1 - t / T) ^ ((η - δ) * (s / p)) =
        (1 - t / T) ^ (η - δ * (s / p)) := by
      rw [← Real.rpow_add hpos]
      congr 1
      ring
    calc (1 - t / T) ^ (η * -(s / p - 1)) *
          ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) * T ^ (-δ * (s / p)) *
            (1 - t / T) ^ ((η - δ) * (s / p)))
        = (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) * T ^ (-δ * (s / p)) *
            ((1 - t / T) ^ (η * -(s / p - 1)) * (1 - t / T) ^ ((η - δ) * (s / p))) := by ring
      _ = (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) * T ^ (-δ * (s / p)) *
            (1 - t / T) ^ (η - δ * (s / p)) := by rw [hmul]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    setIntegral_Ioo_one_sub_div_rpow hT (by linarith : 0 < η - δ * (s / p))]
  have hT_pow : T ^ (-δ * (s / p)) * T = T ^ (1 - δ * (s / p)) := by
    rw [← Real.rpow_add_one hT.ne']
    congr 1
    ring
  calc (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) * T ^ (-δ * (s / p)) *
        (T / (η - δ * (s / p) + 1))
      = ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) / (η - δ * (s / p) + 1)) *
          (T ^ (-δ * (s / p)) * T) := by ring
    _ = ((Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) / (η - δ * (s / p) + 1)) *
          T ^ (1 - δ * (s / p)) := by rw [hT_pow]

/-- Temporal capacity integral bound on `localizedCylinder d T B` with a constant `C > 0`
independent of `B > 0` and `T > 0`. -/
theorem localizedCylinder_temporal_capacity_bound {d : ℕ} {δ r ℓ η : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hr : 1 < r) (hℓ : 0 < ℓ) (hη : (1 + δ) * r + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 ^ (-(r - 1)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
              (timeCutoffPower T η) z.1| ^ r ≤
        C * B ^ d * T ^ (1 - (δ + 1) * r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hprod_pos : 0 < (1 + δ) * r := by positivity
  let C_space : ℝ := ∫ y in openBall2B d 1, paperSpatialProfile 1 y ^ ℓ
  let C_time : ℝ := (Real.Gamma (η + 1) / Real.Gamma (η - δ)) ^ r / (η - (δ + 1) * r + 1)
  have hC_space : 0 ≤ C_space :=
    setIntegral_nonneg (measurableSet_openBall2B d 1) fun y _ ↦
      Real.rpow_nonneg (paperSpatialProfile_nonneg 1 y) ℓ
  have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η - δ) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hC_time : 0 < C_time := div_pos (Real.rpow_pos_of_pos hG r) (by linarith)
  refine ⟨(C_space + 1) * C_time, by positivity, fun B T hB hT ↦ ?_⟩
  have hprod : (∫ z in localizedCylinder d T B,
        paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 ^ (-(r - 1)) *
          |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
            (timeCutoffPower T η) z.1| ^ r) =
      (∫ t in Set.Ioo 0 T, timeCutoffPower T η t ^ (-(r - 1)) *
          |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
            (timeCutoffPower T η) t| ^ r) *
        (∫ x in openBall2B d B, paperSpatialProfile B x ^ ℓ) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← integral_prod_mul (fun t : ℝ ↦ timeCutoffPower T η t ^ (-(r - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T (timeCutoffPower T η) t| ^ r)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ paperSpatialProfile B x ^ ℓ)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring
  rw [hprod, setIntegral_Ioo_timeCutoffPower_rlDerivTwo_rpow hT hδ0 hδ1 hr hη,
    setIntegral_openBall2B_paperSpatialProfile_pow hB hℓ]
  have heq : (C_time * T ^ (1 - (δ + 1) * r)) * (C_space * B ^ d) =
      (C_space * C_time) * B ^ d * T ^ (1 - (δ + 1) * r) := by ring
  rw [heq]
  have hle : C_space * C_time ≤ (C_space + 1) * C_time := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (pow_nonneg hB.le d))
    (Real.rpow_nonneg hT.le _)

/-- Spatio-temporal gradient capacity integral bound on `localizedCylinder d T B` with a
constant `C > 0` independent of `B > 0` and `T > 0`. -/
theorem localizedCylinder_spatiotemporal_capacity_bound {d : ℕ} {p δ s ℓ η : ℝ} (hp : 1 < p)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hs : p < s) (hℓs : s < ℓ) (hη : δ * (s / p) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) z.2‖ ^ s *
            timeCutoffPower T η z.1 ^ (-(s / p - 1)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
              (timeCutoffPower T η) z.1| ^ (s / p) ≤
        C * B ^ ((d : ℝ) - s) * T ^ (1 - δ * (s / p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hs0 : 0 < s := hp0.trans hs
  have hprod_pos : 0 < δ * (s / p) := by positivity
  let C_space : ℝ := ∫ y in openBall2B d 1,
    paperSpatialProfile 1 y ^ (ℓ - s) * ‖∇ (paperSpatialProfile 1) y‖ ^ s
  let C_time : ℝ := (Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ)) ^ (s / p) /
    (η - δ * (s / p) + 1)
  have hC_space : 0 ≤ C_space :=
    setIntegral_nonneg (measurableSet_openBall2B d 1) fun y _ ↦
      mul_nonneg (Real.rpow_nonneg (paperSpatialProfile_nonneg 1 y) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
  have hG : 0 < Real.Gamma (η + 1) / Real.Gamma (η + 1 - δ) :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hC_time : 0 < C_time := div_pos (Real.rpow_pos_of_pos hG _) (by linarith)
  refine ⟨(C_space + 1) * C_time, by positivity, fun B T hB hT ↦ ?_⟩
  have hprod : (∫ z in localizedCylinder d T B,
        paperSpatialProfile B z.2 ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) z.2‖ ^ s *
          timeCutoffPower T η z.1 ^ (-(s / p - 1)) *
          |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
            (timeCutoffPower T η) z.1| ^ (s / p)) =
      (∫ t in Set.Ioo 0 T, timeCutoffPower T η t ^ (-(s / p - 1)) *
          |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
            (timeCutoffPower T η) t| ^ (s / p)) *
        (∫ x in openBall2B d B,
          paperSpatialProfile B x ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) x‖ ^ s) := by
    rw [localizedCylinder_def, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← integral_prod_mul (fun t : ℝ ↦ timeCutoffPower T η t ^ (-(s / p - 1)) *
        |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T (timeCutoffPower T η) t| ^ (s / p))
        (fun x : EuclideanSpace ℝ (Fin d) ↦
          paperSpatialProfile B x ^ (ℓ - s) * ‖∇ (paperSpatialProfile B) x‖ ^ s)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    ring
  rw [hprod, setIntegral_Ioo_timeCutoffPower_rlDerivOne_rpow hT hδ0 hδ1 hp hs hη,
    setIntegral_openBall2B_paperSpatialProfile_mul_norm_gradient hB hℓs]
  have heq : (C_time * T ^ (1 - δ * (s / p))) * (C_space * B ^ ((d : ℝ) - s)) =
      (C_space * C_time) * B ^ ((d : ℝ) - s) * T ^ (1 - δ * (s / p)) := by ring
  rw [heq]
  have hle : C_space * C_time ≤ (C_space + 1) * C_time := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hB.le _))
    (Real.rpow_nonneg hT.le _)

/-- Specialization of `localizedCylinder_temporal_capacity_bound` at $r = q / (q - 1)$. -/
theorem localizedCylinder_temporal_capacity_bound_conj {d : ℕ} {q δ ℓ η : ℝ} (hq : 1 < q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 0 < ℓ) (hη : (1 + δ) * (q / (q - 1)) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ ℓ * timeCutoffPower T η z.1 ^ (-1 / (q - 1)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
              (timeCutoffPower T η) z.1| ^ (q / (q - 1)) ≤
        C * B ^ d * T ^ (1 - (δ + 1) * q / (q - 1)) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hr : 1 < q / (q - 1) := (one_lt_div hq1).mpr (by linarith)
  have hexp1 : -(q / (q - 1) - 1) = -1 / (q - 1) := by
    field_simp [hq1.ne']
    ring
  have hexp2 : 1 - (δ + 1) * (q / (q - 1)) = 1 - (δ + 1) * q / (q - 1) := by ring
  simpa only [hexp1, hexp2] using
    localizedCylinder_temporal_capacity_bound (d := d) hδ0 hδ1 hr hℓ hη

/-- Specialization of `localizedCylinder_temporal_capacity_bound` at
$r = q / (q - 1 - \alpha)$ for small $\alpha < 0$. -/
theorem localizedCylinder_temporal_capacity_bound_perturbed {d : ℕ} {q α δ ℓ η : ℝ}
    (hq : 1 < q) (hα0 : -1 < α) (hα1 : α < 0) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓ : 0 < ℓ)
    (hη : (1 + δ) * (q / (q - 1 - α)) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ ℓ *
            timeCutoffPower T η z.1 ^ (-(α + 1) / (q - 1 - α)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 2 (1 + δ) T
              (timeCutoffPower T η) z.1| ^ (q / (q - 1 - α)) ≤
        C * B ^ d * T ^ (1 - (δ + 1) * q / (q - 1 - α)) := by
  have hden : 0 < q - 1 - α := by linarith
  have hr : 1 < q / (q - 1 - α) := (one_lt_div hden).mpr (by linarith)
  have hexp1 : -(q / (q - 1 - α) - 1) = -(α + 1) / (q - 1 - α) := by
    field_simp [hden.ne']
    ring
  have hexp2 : 1 - (δ + 1) * (q / (q - 1 - α)) = 1 - (δ + 1) * q / (q - 1 - α) := by ring
  simpa only [hexp1, hexp2] using
    localizedCylinder_temporal_capacity_bound (d := d) hδ0 hδ1 hr hℓ hη

/-- Specialization of `localizedCylinder_spatiotemporal_capacity_bound` at
$s = p q / (q - p + 1)$. -/
theorem localizedCylinder_spatiotemporal_capacity_bound_critical {d : ℕ} {p q δ ℓ η : ℝ}
    (hp : 1 < p) (hq : p - 1 < q) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hℓs : p * q / (q - p + 1) < ℓ) (hη : δ * (q / (q - p + 1)) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ (ℓ - p * q / (q - p + 1)) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - p + 1)) *
            timeCutoffPower T η z.1 ^ (-(p - 1) / (q - p + 1)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
              (timeCutoffPower T η) z.1| ^ (q / (q - p + 1)) ≤
        C * B ^ ((d : ℝ) - p * q / (q - p + 1)) * T ^ (1 - δ * q / (q - p + 1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden : 0 < q - p + 1 := by linarith
  have hs : p < p * q / (q - p + 1) := by
    rw [lt_div_iff₀ hden]
    nlinarith
  have hsp : (p * q / (q - p + 1)) / p = q / (q - p + 1) := by
    field_simp [hp0.ne', hden.ne']
  have hexp : -(q / (q - p + 1) - 1) = -(p - 1) / (q - p + 1) := by
    field_simp [hden.ne']
    ring
  have hT_exp : 1 - δ * (q / (q - p + 1)) = 1 - δ * q / (q - p + 1) := by ring
  have hη' : δ * ((p * q / (q - p + 1)) / p) + 1 < η := by rwa [hsp]
  simpa only [hsp, hexp, hT_exp] using
    localizedCylinder_spatiotemporal_capacity_bound (d := d) hp hδ0 hδ1 hs hℓs hη'

/-- Specialization of `localizedCylinder_spatiotemporal_capacity_bound` at
$s = p q / (q - p + 1 - \alpha)$ for small $\alpha < 0$ with $\alpha > 1 - p$. -/
theorem localizedCylinder_spatiotemporal_capacity_bound_perturbed_one {d : ℕ}
    {p q α δ ℓ η : ℝ} (hp : 1 < p) (hq : p - 1 < q) (hα_p : 1 - p < α) (hα1 : α < 0)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓs : p * q / (q - p + 1 - α) < ℓ)
    (hη : δ * (q / (q - p + 1 - α)) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ (ℓ - p * q / (q - p + 1 - α)) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - p + 1 - α)) *
            timeCutoffPower T η z.1 ^ (-(p - 1 + α) / (q - p + 1 - α)) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
              (timeCutoffPower T η) z.1| ^ (q / (q - p + 1 - α)) ≤
        C * B ^ ((d : ℝ) - p * q / (q - p + 1 - α)) * T ^ (1 - δ * q / (q - p + 1 - α)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden : 0 < q - p + 1 - α := by linarith
  have hs : p < p * q / (q - p + 1 - α) := by
    rw [lt_div_iff₀ hden]
    nlinarith [mul_pos hp0 (by linarith : (0 : ℝ) < p - 1 + α)]
  have hsp : (p * q / (q - p + 1 - α)) / p = q / (q - p + 1 - α) := by
    field_simp [hp0.ne', hden.ne']
  have hexp : -(q / (q - p + 1 - α) - 1) = -(p - 1 + α) / (q - p + 1 - α) := by
    field_simp [hden.ne']
    ring
  have hT_exp : 1 - δ * (q / (q - p + 1 - α)) = 1 - δ * q / (q - p + 1 - α) := by ring
  have hη' : δ * ((p * q / (q - p + 1 - α)) / p) + 1 < η := by rwa [hsp]
  simpa only [hsp, hexp, hT_exp] using
    localizedCylinder_spatiotemporal_capacity_bound (d := d) hp hδ0 hδ1 hs hℓs hη'

/-- Specialization of `localizedCylinder_spatiotemporal_capacity_bound` at
$s = p q / (q - (1 - \alpha)(p - 1))$ for small $\alpha < 0$. -/
theorem localizedCylinder_spatiotemporal_capacity_bound_perturbed_two {d : ℕ}
    {p q α δ ℓ η : ℝ} (hp : 1 < p) (hα1 : α < 0) (hq : (1 - α) * (p - 1) < q)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hℓs : p * q / (q - (1 - α) * (p - 1)) < ℓ)
    (hη : δ * (q / (q - (1 - α) * (p - 1))) + 1 < η) :
    ∃ C > 0, ∀ (B T : ℝ), 0 < B → 0 < T →
      ∫ z in localizedCylinder d T B,
          paperSpatialProfile B z.2 ^ (ℓ - p * q / (q - (1 - α) * (p - 1))) *
            ‖∇ (paperSpatialProfile B) z.2‖ ^ (p * q / (q - (1 - α) * (p - 1))) *
            timeCutoffPower T η z.1 ^ (-((1 - α) * (p - 1)) / (q - (1 - α) * (p - 1))) *
            |MeasureTheory.riemannLiouvilleDerivRightOrder 1 δ T
              (timeCutoffPower T η) z.1| ^ (q / (q - (1 - α) * (p - 1))) ≤
        C * B ^ ((d : ℝ) - p * q / (q - (1 - α) * (p - 1))) *
          T ^ (1 - δ * q / (q - (1 - α) * (p - 1))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden : 0 < q - (1 - α) * (p - 1) := by linarith
  have hs : p < p * q / (q - (1 - α) * (p - 1)) := by
    rw [lt_div_iff₀ hden]
    nlinarith [mul_pos (sub_pos.mpr (hα1.trans zero_lt_one)) (sub_pos.mpr hp)]
  have hsp : (p * q / (q - (1 - α) * (p - 1))) / p = q / (q - (1 - α) * (p - 1)) := by
    field_simp [hp0.ne', hden.ne']
  have hexp : -(q / (q - (1 - α) * (p - 1)) - 1) =
      -((1 - α) * (p - 1)) / (q - (1 - α) * (p - 1)) := by
    field_simp [hden.ne']
    ring
  have hT_exp : 1 - δ * (q / (q - (1 - α) * (p - 1))) =
      1 - δ * q / (q - (1 - α) * (p - 1)) := by ring
  have hη' : δ * ((p * q / (q - (1 - α) * (p - 1))) / p) + 1 < η := by rwa [hsp]
  simpa only [hsp, hexp, hT_exp] using
    localizedCylinder_spatiotemporal_capacity_bound (d := d) hp hδ0 hδ1 hs hℓs hη'

end CapacityScaling

end Papers.arxiv_2110_00729

end
