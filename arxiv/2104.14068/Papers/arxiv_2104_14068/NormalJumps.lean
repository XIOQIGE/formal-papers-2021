module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Kohl, Eduardo Corona, Vani Cheruvu,
   Shravan Veerapaneni, "Fast and accurate solvers for simulating Janus particle suspensions in
   Stokes flow", arXiv:2104.14068 (v1), https://arxiv.org/abs/2104.14068. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14068.SurfaceJumps

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.RingTheory.MvPolynomial.Harmonic

/-!
# Normal-Derivative Layer Jumps on `S²` (`SL'⁺_λ`, `SL'⁻_λ`, and `[∂_ν DL_λ] = 0`)

Proves the unit-sphere identity `unitSL' lam σ u u = unitDL lam σ u`, the constant-density and
general continuous-density normal jump relations `tendsto_unitSL'_nhdsGT` (`SL'_λ - I / 2`) and
`tendsto_unitSL'_nhdsLT` (`SL'_λ + I / 2`), the quadratic Taylor remainder bound
`taylor_quad_bound_of_contDiffAt`, linear-harmonic continuity `unitDL'_linear_nhds_eq`, and
jump-free continuity of the normal derivative of the double-layer potential
`tendsto_unitDL'_nhds_eq` (`[∂_ν DL_λ] = 0`) for `C²` densities at `u ∈ S²`.

## Source correspondence

* `background.tex:129-132`, `Discretization.tex:78-84`, `Bipolar.tex:69-75`,
  `Appendix.tex:93-122`: normal-derivative jump relations across spherical surfaces.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Normal-Derivative Single-Layer (`SL'_λ`) Jumps on `S²` -/

section SLPrimeJumps

private lemma radial_fderiv_eq_deriv_ray {U : ℝ³ → ℝ} {u : S²} {r : ℝ}
    (hdiff : DifferentiableAt ℝ U (r • (u : ℝ³))) {g : ℝ → ℝ}
    (hg_ev : (fun t ↦ U (t • (u : ℝ³))) =ᶠ[𝓝 r] g) :
    fderiv ℝ U (r • (u : ℝ³)) (u : ℝ³) = deriv g r := by
  have hγ : HasDerivAt (fun t : ℝ ↦ t • (u : ℝ³)) (u : ℝ³) r := by
    simpa using (hasDerivAt_id r).smul_const (u : ℝ³)
  have hc := hdiff.hasFDerivAt.comp_hasDerivAt r hγ
  exact (hc.congr_of_eventuallyEq hg_ev.symm).deriv.symm

/-- Off-surface evaluation of `unitSL'` on a constant density (`r > 0, r ≠ 1`). -/
theorem unitSL'_const_eq (lam c : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) (u : S²) :
    unitSL' lam (fun _ ↦ c) (r • (u : ℝ³)) (u : ℝ³) = c * deriv (slRad 0 lam) r := by
  have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
      norm_eq_of_mem_sphere u, mul_one]
    exact hr1
  obtain ⟨hdiff, hfd⟩ := fderiv_sphereSL lam 0 zero_le_one
    (continuousOn_const : ContinuousOn (fun _ : ℝ³ ↦ c) (Metric.sphere 0 1)) hx (u : ℝ³)
  have hfun : sphereSL lam 0 1 (fun _ ↦ c) = unitSL lam (fun _ ↦ c) :=
    funext fun z ↦ (unitSL_def lam _ z).symm
  rw [hfun] at hdiff hfd
  rw [unitSL'_def, ← hfd]
  have hopen : IsOpen (Set.Ioi (0 : ℝ) \ {1}) := isOpen_Ioi.sdiff isClosed_singleton
  have hev : (fun t : ℝ ↦ unitSL lam (fun _ ↦ c) (t • (u : ℝ³))) =ᶠ[𝓝 r]
      fun t ↦ c * slRad 0 lam t := by
    filter_upwards [hopen.mem_nhds ⟨hr, hr1⟩] with t ht
    exact unitSL_const_eq lam c ht.1.le ht.2 u
  have hd : DifferentiableAt ℝ (slRad 0 lam) r :=
    ((contDiffOn_slRad 0 lam).contDiffAt (hopen.mem_nhds ⟨hr, hr1⟩)).differentiableAt (by simp)
  rw [radial_fderiv_eq_deriv_ray hdiff hev, deriv_const_mul c hd]

/-- Pointwise kernel identity `screenedSL'Kernel lam u y u = screenedDLKernel lam u y y`
for `u, y ∈ S²`. -/
theorem unitSL'_eq_unitDL_on_sphere (lam : ℝ) (σ : ℝ³ → ℝ) (u : S²) :
    unitSL' lam σ (u : ℝ³) (u : ℝ³) = unitDL lam σ (u : ℝ³) := by
  rw [unitSL'_def, sphereSL'_def, sphereIntegral_unit, unitDL_def, sphereDL_def,
    sphereIntegral_unit]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
    rw [particleNormal_def, sub_zero, inv_one, one_smul]
  have hin : -⟪(u : ℝ³), (u : ℝ³) - (y : ℝ³)⟫_ℝ = ⟪(y : ℝ³), (u : ℝ³) - (y : ℝ³)⟫_ℝ := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm (y : ℝ³) (u : ℝ³),
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
      norm_eq_of_mem_sphere y]
    ring
  dsimp only
  rw [hn]
  congr 1
  by_cases hd : ‖(u : ℝ³) - (y : ℝ³)‖ = 0
  · simp [screenedSL'Kernel_def, screenedDLKernel_def, hd]
  · rw [screenedSL'Kernel_def, screenedDLKernel_def]
    have hin' : ⟪(u : ℝ³), (u : ℝ³) - (y : ℝ³)⟫_ℝ = -⟪(y : ℝ³), (u : ℝ³) - (y : ℝ³)⟫_ℝ := by
      linarith [hin]
    field_simp [Real.pi_ne_zero, hd]
    rw [hin']
    ring

/-- On-sphere constant-density value `unitSL' lam (fun _ ↦ c) u u = c * dlRad 0 lam 1`. -/
theorem unitSL'_const_one_eq (lam c : ℝ) (hlam : 0 ≤ lam) (u : S²) :
    unitSL' lam (fun _ ↦ c) (u : ℝ³) (u : ℝ³) = c * dlRad 0 lam 1 := by
  rw [unitSL'_eq_unitDL_on_sphere, unitDL_const_one_eq lam c hlam u]

private lemma ae_Ioo_of_uIoc_local :
    ∀ᵐ t ∂(volume.restrict (Set.uIoc (-1 : ℝ) 1)), t ∈ Set.Ioo (-1 : ℝ) 1 := by
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

private lemma intervalIntegrable_inv_sqrt_two_sub_nj :
    IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (2 * (1 - t)))⁻¹) volume (-1) 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (-(1 / 2 : ℝ))) volume (-1) 1 := by
    have hc := ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left 1).symm
    rwa [show (1 : ℝ) - 2 = -1 by norm_num, sub_zero] at hc
  refine (h1.const_mul (Real.sqrt 2)⁻¹).congr_ae ?_
  filter_upwards [ae_Ioo_of_uIoc_local] with t ht
  have hsq : Real.sqrt (2 * (1 - t)) = Real.sqrt 2 * Real.sqrt (1 - t) :=
    Real.sqrt_mul (by norm_num) (1 - t)
  rw [hsq, mul_inv, Real.sqrt_eq_rpow (1 - t), ← Real.rpow_neg (sub_nonneg.mpr ht.2.le)]

private lemma intervalIntegrable_slRadialKernel_one_nj {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (slRadialKernel lam 1) volume (-1) 1 := by
  have hsm : ContinuousOn (slRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : slRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul hsq)).continuousOn.div
      (continuous_const.mul hsq).continuousOn fun t ht ↦ by
        have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
  refine (intervalIntegrable_inv_sqrt_two_sub_nj.const_mul (4 * Real.pi)⁻¹).mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_Ioo_of_uIoc_local] with t ht
    rw [slRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp : Real.exp (-lam * Real.sqrt (2 * (1 - t))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (2 * (1 - t))])
    calc Real.exp (-lam * Real.sqrt (2 * (1 - t))) / (4 * Real.pi * Real.sqrt (2 * (1 - t)))
        ≤ 1 / (4 * Real.pi * Real.sqrt (2 * (1 - t))) := by gcongr
      _ = (4 * Real.pi)⁻¹ * (Real.sqrt (2 * (1 - t)))⁻¹ := by ring

private lemma intervalIntegrable_dlRadialKernel_one_nj {lam : ℝ} (hlam : 0 ≤ lam) :
    IntervalIntegrable (dlRadialKernel lam 1) volume (-1) 1 := by
  have hsm : ContinuousOn (dlRadialKernel lam 1) (Set.Ioo (-1 : ℝ) 1) := by
    have heq : dlRadialKernel lam 1 = fun t ↦
        Real.exp (-lam * Real.sqrt (2 * (1 - t))) * (1 * t - 1) /
            (4 * Real.pi * Real.sqrt (2 * (1 - t))) *
          (lam / Real.sqrt (2 * (1 - t)) + 1 / (2 * (1 - t))) :=
      funext fun t ↦ by
        rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
    rw [heq]
    have hsq : Continuous (fun t : ℝ ↦ Real.sqrt (2 * (1 - t))) :=
      Real.continuous_sqrt.comp (by fun_prop)
    refine ContinuousOn.mul ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hsq)).mul
        (by fun_prop)).continuousOn.div (continuous_const.mul hsq).continuousOn fun t ht ↦ by
          have := Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t)); positivity
    · exact (continuousOn_const.div hsq.continuousOn fun t ht ↦
        (Real.sqrt_pos.mpr (by linarith [ht.2] : 0 < 2 * (1 - t))).ne').add
        (continuousOn_const.div (by fun_prop : Continuous fun t : ℝ ↦ 2 * (1 - t)).continuousOn
          fun t ht ↦ by linarith [ht.2])
  refine (intervalIntegrable_inv_sqrt_two_sub_nj.const_mul
    ((8 * Real.pi)⁻¹ * (2 * lam + 1))).mono_fun' ?_ ?_
  · rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hsm.aestronglyMeasurable measurableSet_Ioo
  · filter_upwards [ae_Ioo_of_uIoc_local] with t ht
    set D : ℝ := Real.sqrt (2 * (1 - t))
    have hD : 0 < D := Real.sqrt_pos.mpr (by linarith [ht.2])
    have hD2 : D ^ 2 = 2 * (1 - t) := Real.sq_sqrt (by linarith [ht.2])
    have hD_le : D ≤ 2 :=
      (Real.sqrt_le_sqrt (by linarith [ht.1] : 2 * (1 - t) ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num))
    have hsimp : dlRadialKernel lam 1 t =
        -(Real.exp (-lam * D) * (lam * D + 1)) / (8 * Real.pi * D) := by
      have hD_def : Real.sqrt (2 * (1 - t)) = D := rfl
      rw [dlRadialKernel_def, show 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = 2 * (1 - t) by ring]
      simp only [hD_def]
      rw [← hD2]
      field_simp [Real.pi_ne_zero, hD.ne']
      rw [hD2]; ring
    have hexp : Real.exp (-lam * D) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    rw [hsimp, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
      abs_of_pos (by positivity : 0 < 8 * Real.pi * D)]
    calc Real.exp (-lam * D) * (lam * D + 1) / (8 * Real.pi * D)
        ≤ 1 * (lam * 2 + 1) / (8 * Real.pi * D) := by gcongr
      _ = (8 * Real.pi)⁻¹ * (2 * lam + 1) * D⁻¹ := by ring

private lemma two_dlRad_zero_one_add_slRad_zero_one {lam : ℝ} (hlam : 0 ≤ lam) :
    2 * dlRad 0 lam 1 + slRad 0 lam 1 = -(lam / 2) * ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre 0).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)) := by
  have hdl := intervalIntegrable_dlRadialKernel_one_nj hlam
  have hsl := intervalIntegrable_slRadialKernel_one_nj hlam
  rw [dlRad_def, slRad_def, MvPolynomial.funkHeckeEigenvalue_def,
    MvPolynomial.funkHeckeEigenvalue_def]
  simp only [Polynomial.legendre_zero, Polynomial.eval_one, one_mul]
  have hcomb : 2 * (2 * Real.pi * ∫ t in (-1 : ℝ)..1, dlRadialKernel lam 1 t) +
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, slRadialKernel lam 1 t =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1, (2 * dlRadialKernel lam 1 t + slRadialKernel lam 1 t) := by
    rw [intervalIntegral.integral_add (hdl.const_mul 2) hsl, intervalIntegral.integral_const_mul]
    ring
  rw [hcomb]
  have hrhs : -(lam / 2) * ∫ t in (-1 : ℝ)..1, Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)) =
      2 * Real.pi * ∫ t in (-1 : ℝ)..1,
        (2 * Real.pi)⁻¹ * (-(lam / 2) * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    field_simp [Real.pi_ne_zero]
  rw [hrhs]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hae] with t ht1 hmem
  rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hmem
  have hlt : t < 1 := lt_of_le_of_ne hmem.2 ht1
  set D : ℝ := Real.sqrt (2 * (1 - t))
  have hD : 0 < D := Real.sqrt_pos.mpr (by linarith)
  have hD2 : D ^ 2 = 2 * (1 - t) := Real.sq_sqrt (by linarith)
  have hD_def : Real.sqrt (1 - 2 * 1 * t + 1 ^ 2) = D := by
    congr 1; ring
  rw [dlRadialKernel_def, slRadialKernel_def, hD_def]
  change 2 * (Real.exp (-lam * D) * (1 * t - 1) / (4 * Real.pi * D) *
      (lam / D + 1 / (1 - 2 * 1 * t + 1 ^ 2))) +
      Real.exp (-lam * D) / (4 * Real.pi * D) =
    (2 * Real.pi)⁻¹ * (-(lam / 2) * Real.exp (-lam * D))
  have h1t : 1 - 2 * 1 * t + (1 : ℝ) ^ 2 = D ^ 2 := by rw [hD2]; ring
  have ht1' : 1 * t - 1 = -(D ^ 2) / 2 := by rw [hD2]; ring
  rw [h1t, ht1']
  field_simp [Real.pi_ne_zero, hD.ne']
  ring

private lemma tendsto_deriv_slRad_zero_nhdsGT {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (deriv (slRad 0 lam)) (𝓝[>] 1) (𝓝 (dlRad 0 lam 1 - 1 / 2)) := by
  have h := tendsto_deriv_slRad_nhdsGT 0 hlam
  have hid := two_dlRad_zero_one_add_slRad_zero_one hlam
  have heq : -(dlRad 0 lam 1 + 1 / 2) - slRad 0 lam 1 - (lam / 2) * ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre 0).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)) =
      dlRad 0 lam 1 - 1 / 2 := by linarith
  rwa [heq] at h

private lemma tendsto_deriv_slRad_zero_nhdsLT {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (deriv (slRad 0 lam)) (𝓝[<] 1) (𝓝 (dlRad 0 lam 1 + 1 / 2)) := by
  have h := tendsto_deriv_slRad_nhdsLT 0 hlam
  have hid := two_dlRad_zero_one_add_slRad_zero_one hlam
  have heq : -(dlRad 0 lam 1 - 1 / 2) - slRad 0 lam 1 - (lam / 2) * ∫ t in (-1 : ℝ)..1,
      (Polynomial.legendre 0).eval t * Real.exp (-lam * Real.sqrt (1 - 2 * 1 * t + 1 ^ 2)) =
      dlRad 0 lam 1 + 1 / 2 := by linarith
  rwa [heq] at h

private lemma sl'_kernel_abs_le_of_ne {lam r : ℝ} (hlam : 0 ≤ lam)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) {u y : S²} (hy : y ≠ u) :
    |screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³)| ≤
      (4 * Real.pi)⁻¹ * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3) +
        ((lam + Real.sqrt 2) / (4 * Real.pi)) * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ +
        lam / (4 * Real.pi) := by
  have hin : ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ =
      (r - 1) + (1 / 2 : ℝ) * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
    have hq := norm_sub_sq_real (u : ℝ³) (y : ℝ³)
    rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y] at hq
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]
    linarith
  set d₁ : ℝ := ‖(u : ℝ³) - (y : ℝ³)‖
  set dᵣ : ℝ := ‖r • (u : ℝ³) - (y : ℝ³)‖
  have hdᵣ_pos : 0 < dᵣ := norm_smul_sub_pos_of_ne (by linarith [hr.1]) hy
  have hle_in : |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤
      |r - 1| + (1 / 2 : ℝ) * d₁ ^ 2 := by
    rw [hin]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (by
      rw [abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_norm]))
  have hexp : Real.exp (-lam * dᵣ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hbd_main : |screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³)| ≤
      (4 * Real.pi)⁻¹ * ((|r - 1| + (1 / 2 : ℝ) * d₁ ^ 2) * (1 / dᵣ ^ 3 + lam / dᵣ ^ 2)) := by
    rw [screenedSL'Kernel_def, abs_neg, abs_mul, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hdᵣ_pos),
      abs_of_nonneg (by positivity : 0 ≤ 1 / dᵣ + lam)]
    calc |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| / (4 * Real.pi) *
          (Real.exp (-lam * dᵣ) / dᵣ ^ 2) * (1 / dᵣ + lam)
        ≤ (|r - 1| + (1 / 2 : ℝ) * d₁ ^ 2) / (4 * Real.pi) * (1 / dᵣ ^ 2) * (1 / dᵣ + lam) := by
          gcongr
      _ = (4 * Real.pi)⁻¹ *
            ((|r - 1| + (1 / 2 : ℝ) * d₁ ^ 2) * (1 / dᵣ ^ 3 + lam / dᵣ ^ 2)) := by
          field_simp [Real.pi_ne_zero, hdᵣ_pos.ne']
  have hd_ratio : (1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hdᵣ_pos), one_mul]
    have hsq : r * d₁ ^ 2 ≤ dᵣ ^ 2 := by
      dsimp [dᵣ, d₁]; rw [norm_smul_sub_unit_sq]; linarith [sq_nonneg (r - 1)]
    nlinarith [hr.1, sq_nonneg d₁]
  have ht1 : lam * (|r - 1| / dᵣ ^ 2) ≤ lam * d₁⁻¹ :=
    mul_le_mul_of_nonneg_left (abs_r_sub_one_div_sq_le_of_ne hr.1 hy) hlam
  have ht2 : lam * ((1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2) ≤ lam := by
    calc lam * ((1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2) ≤ lam * 1 := mul_le_mul_of_nonneg_left hd_ratio hlam
      _ = lam := mul_one lam
  have ht3 : (1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 3 ≤ Real.sqrt 2 * d₁⁻¹ := by
    have hinv := inv_norm_smul_sub_le_of_ne hr.1 hy
    calc (1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 3 = ((1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2) * dᵣ⁻¹ := by
          field_simp [hdᵣ_pos.ne']
      _ ≤ 1 * (Real.sqrt 2 * d₁⁻¹) :=
          mul_le_mul hd_ratio hinv (inv_nonneg.mpr hdᵣ_pos.le) zero_le_one
      _ = Real.sqrt 2 * d₁⁻¹ := one_mul _
  refine hbd_main.trans ?_
  have hexp_alg : (|r - 1| + (1 / 2 : ℝ) * d₁ ^ 2) * (1 / dᵣ ^ 3 + lam / dᵣ ^ 2) =
      (|r - 1| / dᵣ ^ 3) + lam * (|r - 1| / dᵣ ^ 2) + lam * ((1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2) +
        (1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 3 := by
    field_simp [hdᵣ_pos.ne']; ring
  rw [hexp_alg]
  calc (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3 + lam * (|r - 1| / dᵣ ^ 2) +
          lam * ((1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 2) + (1 / 2 : ℝ) * d₁ ^ 2 / dᵣ ^ 3)
      ≤ (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3 + lam * d₁⁻¹ + lam + Real.sqrt 2 * d₁⁻¹) := by
          gcongr
    _ = (4 * Real.pi)⁻¹ * (|r - 1| / dᵣ ^ 3) +
          ((lam + Real.sqrt 2) / (4 * Real.pi)) * d₁⁻¹ + lam / (4 * Real.pi) := by ring

private lemma measurable_sl'_kernel_on_sphere (lam : ℝ) (u : S²) (r : ℝ) :
    Measurable fun y : S² ↦ screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) := by
  have hd : Measurable fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
    (continuous_const.sub continuous_subtype_val).norm.measurable
  have hn : Continuous fun y : S² ↦ ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ :=
    continuous_const.inner (continuous_const.sub continuous_subtype_val)
  have heq : (fun y : S² ↦ screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³)) =
      fun y : S² ↦ -(⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ / (4 * Real.pi) *
        (Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) *
        (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ + lam)) :=
    funext fun y ↦ screenedSL'Kernel_def lam _ _ _
  rw [heq]
  exact (((hn.measurable.div_const (4 * Real.pi)).mul
    ((Real.continuous_exp.measurable.comp (measurable_const.mul hd)).div (hd.pow_const 2))).mul
    ((measurable_const.div hd).add measurable_const)).neg

private lemma integrable_abs_sl'_kernel_on_sphere {lam : ℝ} (hlam : 0 ≤ lam) (u : S²)
    {r : ℝ} (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) :
    Integrable (fun y : S² ↦ |screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³)|)
      (volume : Measure ℝ³).toSphere := by
  obtain ⟨hP_int, _⟩ := integral_toSphere_abs_r_sub_one_div_cube_le hr u
  refine (((hP_int.const_mul (4 * Real.pi)⁻¹).add
    ((MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul
      ((lam + Real.sqrt 2) / (4 * Real.pi)))).add
    (integrable_const (lam / (4 * Real.pi)))).mono'
    ((continuous_abs.measurable.comp (measurable_sl'_kernel_on_sphere lam u r))
      |>.aestronglyMeasurable) ?_
  filter_upwards [ae_ne_toSphere u] with y hy
  rw [Real.norm_eq_abs, abs_abs]
  exact sl'_kernel_abs_le_of_ne hlam hr hy

private lemma tendsto_unitSL'_of_zero {lam : ℝ} (hlam : 0 ≤ lam) {u : S²} {δ : S² → ℝ}
    (hδc : Continuous δ) (hδu : δ u = 0) :
    Tendsto (fun r : ℝ ↦ ∫ y : S²,
        screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) * δ y
        ∂(volume : Measure ℝ³).toSphere) (𝓝 1)
      (𝓝 (∫ y : S², screenedSL'Kernel lam (u : ℝ³) (y : ℝ³) (u : ℝ³) * δ y
        ∂(volume : Measure ℝ³).toSphere)) := by
  let K : ℝ → S² → ℝ := fun r y ↦ screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³)
  have hKm : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, Measurable (K r) := fun r _ ↦
    measurable_sl'_kernel_on_sphere lam u r
  let c₁ : ℝ := (lam + Real.sqrt 2) / (4 * Real.pi)
  let c₂ : ℝ := lam / (4 * Real.pi)
  let M : ℝ := 1 + c₁ * (∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere) +
    c₂ * (4 * Real.pi)
  have hKL1 : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2,
      Integrable (fun y : S² ↦ |K r y|) (volume : Measure ℝ³).toSphere ∧
        ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := fun r hr ↦ by
    obtain ⟨hP_int, hP_le⟩ := integral_toSphere_abs_r_sub_one_div_cube_le hr u
    let G₁ : S² → ℝ := fun y ↦ (4 * Real.pi)⁻¹ * (|r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3)
    let G₂ : S² → ℝ := fun y ↦ c₁ * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹
    let G : S² → ℝ := fun y ↦ G₁ y + G₂ y + c₂
    have hG₁ : Integrable G₁ (volume : Measure ℝ³).toSphere := hP_int.const_mul (4 * Real.pi)⁻¹
    have hG₂ : Integrable G₂ (volume : Measure ℝ³).toSphere :=
      (MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul c₁
    have hG_int : Integrable G (volume : Measure ℝ³).toSphere :=
      (hG₁.add hG₂).add (integrable_const c₂)
    have hint := integrable_abs_sl'_kernel_on_sphere hlam u hr
    have hG_le : ∫ y : S², G y ∂(volume : Measure ℝ³).toSphere ≤ M := by
      have hi_add1 : ∫ y : S², G y ∂(volume : Measure ℝ³).toSphere =
          (∫ y : S², G₁ y + G₂ y ∂(volume : Measure ℝ³).toSphere) +
            ∫ _ : S², c₂ ∂(volume : Measure ℝ³).toSphere :=
        integral_add (hG₁.add hG₂) (integrable_const c₂)
      have hi_add2 : ∫ y : S², G₁ y + G₂ y ∂(volume : Measure ℝ³).toSphere =
          (∫ y : S², G₁ y ∂(volume : Measure ℝ³).toSphere) +
            ∫ y : S², G₂ y ∂(volume : Measure ℝ³).toSphere :=
        integral_add hG₁ hG₂
      have hi_G₁ : ∫ y : S², G₁ y ∂(volume : Measure ℝ³).toSphere =
          (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
            ∂(volume : Measure ℝ³).toSphere :=
        integral_const_mul _ _
      have hi_G₂ : ∫ y : S², G₂ y ∂(volume : Measure ℝ³).toSphere =
          c₁ * ∫ y : S², ‖(u : ℝ³) - (y : ℝ³)‖⁻¹ ∂(volume : Measure ℝ³).toSphere :=
        integral_const_mul _ _
      have hi_c₂ : ∫ _ : S², c₂ ∂(volume : Measure ℝ³).toSphere = c₂ * (4 * Real.pi) := by
        rw [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
          ← TauCeti.PDE.unitSphereArea_def, TauCeti.PDE.unitSphereArea_three, smul_eq_mul,
          mul_comm]
      have h1 : (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
          ∂(volume : Measure ℝ³).toSphere ≤ 1 := by
        calc (4 * Real.pi)⁻¹ * ∫ y : S², |r - 1| / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3
              ∂(volume : Measure ℝ³).toSphere
            ≤ (4 * Real.pi)⁻¹ * (4 * Real.pi) :=
              mul_le_mul_of_nonneg_left hP_le (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      rw [hi_add1, hi_add2, hi_G₁, hi_G₂, hi_c₂]
      linarith
    have hle : ∫ y : S², |K r y| ∂(volume : Measure ℝ³).toSphere ≤ M := by
      refine (integral_mono_ae hint hG_int ?_).trans hG_le
      filter_upwards [ae_ne_toSphere u] with y hy
      exact sl'_kernel_abs_le_of_ne hlam hr hy
    exact ⟨hint, hle⟩
  have hK_away : ∀ η > (0 : ℝ), ∃ B : ℝ, ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ y : S²,
      η ≤ ‖(u : ℝ³) - (y : ℝ³)‖ → |K r y| ≤ B := fun η hη ↦ by
    let d_min : ℝ := η / Real.sqrt 2
    refine ⟨3 / (4 * Real.pi) * (1 / d_min ^ 3 + lam / d_min ^ 2), fun r hr y hy ↦ ?_⟩
    have hdy : d_min ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
      dsimp [d_min]; rw [div_le_iff₀ (by positivity), mul_comm]
      exact hy.trans (norm_unit_sub_le_sqrt_two_mul_smul_sub hr.1 u y)
    have hdp : 0 < ‖r • (u : ℝ³) - (y : ℝ³)‖ := lt_of_lt_of_le (by positivity) hdy
    have hcs : |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ := by
      simpa [norm_eq_of_mem_sphere u] using
        abs_real_inner_le_norm (u : ℝ³) (r • (u : ℝ³) - (y : ℝ³))
    have hle3 : ‖r • (u : ℝ³) - (y : ℝ³)‖ ≤ 3 := by
      calc ‖r • (u : ℝ³) - (y : ℝ³)‖ ≤ ‖r • (u : ℝ³)‖ + ‖(y : ℝ³)‖ := norm_sub_le _ _
        _ = |r| * 1 + 1 := by
            rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y]
        _ ≤ 2 * 1 + 1 := by
            gcongr; rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.2
        _ = 3 := by norm_num
    have hexp : Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [K]
    rw [screenedSL'Kernel_def, abs_neg, abs_mul, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 4 * Real.pi),
      abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos (sq_pos_of_pos hdp),
      abs_of_nonneg (by positivity :
        0 ≤ 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ + lam)]
    calc |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| / (4 * Real.pi) *
          (Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) *
          (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ + lam)
        ≤ ‖r • (u : ℝ³) - (y : ℝ³)‖ / (4 * Real.pi) * (1 / d_min ^ 2) * (1 / d_min + lam) := by
          gcongr
      _ ≤ 3 / (4 * Real.pi) * (1 / d_min ^ 2) * (1 / d_min + lam) := by gcongr
      _ = 3 / (4 * Real.pi) * (1 / d_min ^ 3 + lam / d_min ^ 2) := by ring
  have hK_pt : ∀ y : S², y ≠ u → Tendsto (fun r : ℝ ↦ K r y) (𝓝 1) (𝓝 (K 1 y)) := fun y hy ↦ by
    have hnz : ‖(1 : ℝ) • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := by
      simpa using sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm))
    have hnc : Continuous (fun r : ℝ ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖) :=
      ((continuous_id.smul continuous_const).sub continuous_const).norm
    have hni : Continuous (fun r : ℝ ↦ ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ) :=
      continuous_const.inner ((continuous_id.smul continuous_const).sub continuous_const)
    have hc : ContinuousAt (fun r : ℝ ↦
        -(⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ / (4 * Real.pi) *
          (Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) *
          (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ + lam))) 1 :=
      (((hni.continuousAt.div_const (4 * Real.pi)).mul
        ((Real.continuous_exp.comp (continuous_const.mul hnc)).continuousAt.div
          (hnc.pow 2).continuousAt (pow_ne_zero 2 hnz))).mul
        ((continuousAt_const.div hnc.continuousAt hnz).add continuousAt_const)).neg
    simpa only [K, screenedSL'Kernel_def] using hc.tendsto
  simpa only [K, one_smul] using tendsto_toSphere_kernel_mul_of_zero hKm hKL1 hK_away hK_pt hδc hδu

private lemma tendsto_unitSL'_within {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere (0 : ℝ³) 1)) (u : S²) {s : Set ℝ}
    (hs_le : 𝓝[s] (1 : ℝ) ≤ 𝓝 1) (hs_Icc : ∀ᶠ r in 𝓝[s] (1 : ℝ), r ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hs_const : ∀ᶠ r in 𝓝[s] (1 : ℝ), 0 < r ∧ r ≠ 1) {jump : ℝ}
    (hjump : Tendsto (deriv (slRad 0 lam)) (𝓝[s] 1) (𝓝 (dlRad 0 lam 1 + jump))) :
    Tendsto (fun r : ℝ ↦ unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³)) (𝓝[s] 1)
      (𝓝 (unitSL' lam σ (u : ℝ³) (u : ℝ³) + σ (u : ℝ³) * jump)) := by
  have hσc : Continuous fun y : S² ↦ σ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hσ
  let δ : S² → ℝ := fun y ↦ σ (y : ℝ³) - σ (u : ℝ³)
  have hδc : Continuous δ := hσc.sub continuous_const
  have hrem := (tendsto_unitSL'_of_zero hlam hδc (sub_self _)).mono_left hs_le
  have hc_lim : Tendsto (fun r : ℝ ↦ unitSL' lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³)) (u : ℝ³))
      (𝓝[s] 1) (𝓝 (unitSL' lam (fun _ ↦ σ (u : ℝ³)) (u : ℝ³) (u : ℝ³) + σ (u : ℝ³) * jump)) := by
    have hev : (fun r : ℝ ↦
        unitSL' lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[s] (1 : ℝ)]
        fun r ↦ σ (u : ℝ³) * deriv (slRad 0 lam) r := by
      filter_upwards [hs_const] with r hr
      exact unitSL'_const_eq lam (σ (u : ℝ³)) hr.1 hr.2 u
    have h1 := hjump.const_mul (σ (u : ℝ³))
    rw [mul_add, ← unitSL'_const_one_eq lam (σ (u : ℝ³)) hlam u] at h1
    exact h1.congr' hev.symm
  have hsplit (r : ℝ) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) :
      unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³) =
        (∫ y : S², screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) * δ y
          ∂(volume : Measure ℝ³).toSphere) +
        unitSL' lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³)) (u : ℝ³) := by
    have hL1 := integrable_abs_sl'_kernel_on_sphere hlam u hr
    have hm := measurable_sl'_kernel_on_sphere lam u r
    have hi₁ := integrable_toSphere_mul_of_l1 hm ⟨hL1, le_rfl⟩ hδc
    have hi₂ := integrable_toSphere_mul_of_l1 hm ⟨hL1, le_rfl⟩
      (continuous_const : Continuous fun _ : S² ↦ σ (u : ℝ³))
    rw [unitSL'_def, sphereSL'_def, sphereIntegral_unit, unitSL'_def, sphereSL'_def,
      sphereIntegral_unit, ← integral_add hi₁ hi₂]
    congr 1; ext y; dsimp [δ]; ring
  have hsplit_ev : (fun r : ℝ ↦ unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³)) =ᶠ[𝓝[s] (1 : ℝ)]
      fun r ↦ (∫ y : S², screenedSL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) * δ y
        ∂(volume : Measure ℝ³).toSphere) +
        unitSL' lam (fun _ ↦ σ (u : ℝ³)) (r • (u : ℝ³)) (u : ℝ³) := by
    filter_upwards [hs_Icc] with r hr
    exact hsplit r hr
  have hsplit_1 : unitSL' lam σ (u : ℝ³) (u : ℝ³) + σ (u : ℝ³) * jump =
      (∫ y : S², screenedSL'Kernel lam (u : ℝ³) (y : ℝ³) (u : ℝ³) * δ y
        ∂(volume : Measure ℝ³).toSphere) +
      (unitSL' lam (fun _ ↦ σ (u : ℝ³)) (u : ℝ³) (u : ℝ³) + σ (u : ℝ³) * jump) := by
    have h1 := hsplit 1 ⟨by norm_num, by norm_num⟩
    rw [one_smul] at h1; linarith
  rw [hsplit_1]
  exact (hrem.add hc_lim).congr' hsplit_ev.symm

/-- Exterior normal-derivative single-layer jump `SL'⁺_λ` (`unitSL' lam σ (r • u) u →
unitSL' lam σ u u - σ u / 2` as `r → 1⁺`) for any continuous density `σ` on `S²`. -/
theorem tendsto_unitSL'_nhdsGT {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³)) (𝓝[>] 1)
      (𝓝 (unitSL' lam σ (u : ℝ³) (u : ℝ³) - σ (u : ℝ³) / 2)) := by
  have hjump : Tendsto (deriv (slRad 0 lam)) (𝓝[>] 1) (𝓝 (dlRad 0 lam 1 + (-1 / 2 : ℝ))) := by
    simpa only [← sub_eq_add_neg, neg_div] using tendsto_deriv_slRad_zero_nhdsGT hlam
  have h := tendsto_unitSL'_within hlam hσ u (nhdsWithin_le_nhds (s := Set.Ioi 1))
    (by filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with r hr
        exact ⟨by linarith [hr.1], hr.2.le⟩)
    (by filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
        exact ⟨zero_lt_one.trans hr, hr.ne'⟩)
    hjump
  simpa only [show σ (u : ℝ³) * (-1 / 2 : ℝ) = -(σ (u : ℝ³) / 2) by ring, ← sub_eq_add_neg]
    using h

/-- Interior normal-derivative single-layer jump `SL'⁻_λ` (`unitSL' lam σ (r • u) u →
unitSL' lam σ u u + σ u / 2` as `r → 1⁻`) for any continuous density `σ` on `S²`. -/
theorem tendsto_unitSL'_nhdsLT {lam : ℝ} (hlam : 0 ≤ lam) {σ : ℝ³ → ℝ}
    (hσ : ContinuousOn σ (Metric.sphere (0 : ℝ³) 1)) (u : S²) :
    Tendsto (fun r : ℝ ↦ unitSL' lam σ (r • (u : ℝ³)) (u : ℝ³)) (𝓝[<] 1)
      (𝓝 (unitSL' lam σ (u : ℝ³) (u : ℝ³) + σ (u : ℝ³) / 2)) := by
  have h := tendsto_unitSL'_within hlam hσ u (nhdsWithin_le_nhds (s := Set.Iio 1))
    (by filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
        exact ⟨hr.1.le, by linarith [hr.2]⟩)
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact ⟨hr.1, hr.2.ne⟩)
    (tendsto_deriv_slRad_zero_nhdsLT hlam)
  simpa only [← div_eq_mul_inv, show σ (u : ℝ³) * (1 / 2 : ℝ) = σ (u : ℝ³) / 2 by ring] using h

end SLPrimeJumps

/-! ### Quadratic Taylor Remainder Bound and Continuity of `∂_ν DL_λ` (`[∂_ν DL_λ] = 0`) -/

section DLPrimeContinuity

/-- Quadratic remainder bound for a continuous sphere function `μ` that is `C²` at `u ∈ S²`:
`|μ(y) - (μ(u) + fderiv ℝ μ u (y - u))| ≤ C ‖u - y‖²` uniformly on `S²`. -/
theorem taylor_quad_bound_of_contDiffAt {μ : ℝ³ → ℝ} {u : S²}
    (hμ_cont : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) (hμ_cd : ContDiffAt ℝ 2 μ (u : ℝ³)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : S²,
      |μ (y : ℝ³) - (μ (u : ℝ³) + fderiv ℝ μ (u : ℝ³) ((y : ℝ³) - (u : ℝ³)))| ≤
        C * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by
  have hdiff_ev : ∀ᶠ w in 𝓝 (u : ℝ³), DifferentiableAt ℝ μ w :=
    ((hμ_cd.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)).mono
      fun _ hw ↦ hw.differentiableAt one_ne_zero
  have hf'_diff : DifferentiableAt ℝ (fderiv ℝ μ) (u : ℝ³) :=
    (hμ_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨K, hK_pos, hK_ev⟩ := hf'_diff.isBigO_sub.exists_pos
  have hK_bound : ∀ᶠ w in 𝓝 (u : ℝ³),
      ‖fderiv ℝ μ w - fderiv ℝ μ (u : ℝ³)‖ ≤ K * ‖w - (u : ℝ³)‖ := by
    filter_upwards [hK_ev.bound] with w hw
    simpa [Real.norm_of_nonneg hK_pos.le] using hw
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ :=
    Metric.mem_nhds_iff.mp (hdiff_ev.and hK_bound)
  let L : ℝ³ → ℝ := fun z ↦ μ (u : ℝ³) + fderiv ℝ μ (u : ℝ³) (z - (u : ℝ³))
  let δ : S² → ℝ := fun y ↦ μ (y : ℝ³) - L (y : ℝ³)
  have hL_cont : Continuous L :=
    continuous_const.add
      ((fderiv ℝ μ (u : ℝ³)).continuous.comp (continuous_id.sub continuous_const))
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ_cont
  have hδc : Continuous δ := hμc.sub (hL_cont.comp continuous_subtype_val)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hδc.continuousOn
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB u (Set.mem_univ u))
  let r₀ : ℝ := ρ / 2
  have hr₀_pos : 0 < r₀ := half_pos hρ_pos
  let C : ℝ := max K (B / r₀ ^ 2)
  refine ⟨C, le_trans hK_pos.le (le_max_left _ _), fun y ↦ ?_⟩
  by_cases hy : ‖(u : ℝ³) - (y : ℝ³)‖ ≤ r₀
  · let g : ℝ³ → ℝ := fun z ↦ μ z - L z
    have hsub : Metric.closedBall (u : ℝ³) ‖(u : ℝ³) - (y : ℝ³)‖ ⊆ Metric.ball (u : ℝ³) ρ := by
      intro z hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      rw [Metric.mem_ball, dist_eq_norm]
      dsimp only [r₀] at hy
      linarith [half_lt_self hρ_pos]
    have hgrad_le : ∀ z ∈ Metric.closedBall (u : ℝ³) ‖(u : ℝ³) - (y : ℝ³)‖,
        HasFDerivWithinAt g (fderiv ℝ μ z - fderiv ℝ μ (u : ℝ³))
          (Metric.closedBall (u : ℝ³) ‖(u : ℝ³) - (y : ℝ³)‖) z ∧
        ‖fderiv ℝ μ z - fderiv ℝ μ (u : ℝ³)‖ ≤ K * ‖(u : ℝ³) - (y : ℝ³)‖ := by
      intro z hz
      obtain ⟨hzd, hzk⟩ := hρ_sub (hsub hz)
      have hL_fd : HasFDerivAt L (fderiv ℝ μ (u : ℝ³)) z := by
        have hcomp := (fderiv ℝ μ (u : ℝ³)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const (u : ℝ³))
        rw [ContinuousLinearMap.comp_id] at hcomp
        simpa [L] using hcomp.const_add (μ (u : ℝ³))
      have hdg : HasFDerivWithinAt g (fderiv ℝ μ z - fderiv ℝ μ (u : ℝ³))
          (Metric.closedBall (u : ℝ³) ‖(u : ℝ³) - (y : ℝ³)‖) z := by
        dsimp only [g]
        exact (hzd.hasFDerivAt.sub hL_fd).hasFDerivWithinAt
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact ⟨hdg, hzk.trans (mul_le_mul_of_nonneg_left hz hK_pos.le)⟩
    have hmv := (convex_closedBall (u : ℝ³) ‖(u : ℝ³) - (y : ℝ³)‖)
      |>.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hgrad_le z hz).1) (fun z hz ↦ (hgrad_le z hz).2)
      (Metric.mem_closedBall_self (norm_nonneg _))
      (Metric.mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]))
    have hgu : g (u : ℝ³) = 0 := by simp [g, L]
    rw [hgu, sub_zero, Real.norm_eq_abs, norm_sub_rev (y : ℝ³) (u : ℝ³)] at hmv
    calc |μ (y : ℝ³) - L (y : ℝ³)| ≤ K * ‖(u : ℝ³) - (y : ℝ³)‖ * ‖(u : ℝ³) - (y : ℝ³)‖ := hmv
      _ = K * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by ring
      _ ≤ C * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have hy_gt : r₀ < ‖(u : ℝ³) - (y : ℝ³)‖ := lt_of_not_ge hy
    have hyB : |μ (y : ℝ³) - L (y : ℝ³)| ≤ B := by
      simpa [δ, Real.norm_eq_abs] using hB y (Set.mem_univ y)
    calc |μ (y : ℝ³) - L (y : ℝ³)| ≤ B := hyB
      _ = (B / r₀ ^ 2) * r₀ ^ 2 := by field_simp [hr₀_pos.ne']
      _ ≤ (B / r₀ ^ 2) * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := by gcongr
      _ ≤ C * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Continuity across `S²` (`[∂_ν DL_λ] = 0`) for affine densities `z ↦ c₀ + ⟪v, z⟫_ℝ`. -/
theorem unitDL'_linear_nhds_eq {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ℝ) (v : ℝ³) (u : S²) :
    ∃ L : ℝ,
      Tendsto (fun r : ℝ ↦ unitDL' lam (fun z ↦ c₀ + ⟪v, z⟫_ℝ) (r • (u : ℝ³)) (u : ℝ³))
        (𝓝[>] 1) (𝓝 L) ∧
      Tendsto (fun r : ℝ ↦ unitDL' lam (fun z ↦ c₀ + ⟪v, z⟫_ℝ) (r • (u : ℝ³)) (u : ℝ³))
        (𝓝[<] 1) (𝓝 L) := by
  let p₀ : MvPolynomial (Fin 3) ℝ := 1
  have hp₀ : p₀ ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := by
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (by decide : 0 ≤ 1)]
    exact MvPolynomial.isHomogeneous_one (Fin 3) ℝ
  let p₁ : MvPolynomial (Fin 3) ℝ := ∑ i : Fin 3, MvPolynomial.C (v.ofLp i) * MvPolynomial.X i
  have hp₁ : p₁ ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := by
    rw [MvPolynomial.harmonicSubmodule_eq_of_le_one (by decide : 1 ≤ 1)]
    exact Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 1) fun i _ ↦
      show (MvPolynomial.C (v.ofLp i) * MvPolynomial.X i).IsHomogeneous 1 from
        MvPolynomial.isHomogeneous_C_mul_X (v.ofLp i) i
  have hp₀_eq (z : ℝ³) : MvPolynomial.eval z p₀ = 1 := by simp [p₀]
  have hp₁_eq (z : ℝ³) : MvPolynomial.eval z p₁ = ⟪v, z⟫_ℝ := by
    simp [p₁, PiLp.inner_apply, mul_comm]
  let Lf : ℝ³ → ℝ := fun z ↦ c₀ + ⟪v, z⟫_ℝ
  have hLf_cont : Continuous Lf := continuous_const.add (continuous_const.inner continuous_id)
  have hsplit_dl (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) :
      unitDL lam Lf (r • (u : ℝ³)) =
        c₀ * dlRad 0 lam r + ⟪v, (u : ℝ³)⟫_ℝ * dlRad 1 lam r := by
    have hcontK (f : ℝ³ → ℝ) (hf : Continuous f) :
        Continuous fun y : S² ↦ screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³)
          (particleNormal 0 1 (y : ℝ³)) * f (y : ℝ³) := by
      have hsq : Continuous fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
        (continuous_const.sub continuous_subtype_val).norm
      have hnz : ∀ y : S², ‖r • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := fun y hy ↦ by
        have heq := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hy))
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere u,
          norm_eq_of_mem_sphere y, mul_one] at heq
        exact hr1 heq
      have hn : Continuous fun y : S² ↦
          ⟪particleNormal 0 1 (y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ :=
        continuous_particleNormal_zero_one.inner (continuous_const.sub continuous_subtype_val)
      have hK : Continuous fun y : S² ↦
          screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) := by
        refine ((((Real.continuous_exp.comp (continuous_const.mul hsq)).mul hn).div
          (continuous_const.mul hsq) fun y ↦ mul_ne_zero (by positivity) (hnz y)).mul
          ((continuous_const.div hsq hnz).add
            (continuous_const.div (hsq.pow 2) fun y ↦ pow_ne_zero 2 (hnz y)))).congr
          fun y ↦ (screenedDLKernel_def lam _ _ _).symm
      exact hK.mul (hf.comp continuous_subtype_val)
    have hi₀ : Integrable (fun y : S² ↦
        screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) * c₀)
        (volume : Measure ℝ³).toSphere :=
      (hcontK (fun _ ↦ c₀) continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi₁ : Integrable (fun y : S² ↦
        screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) *
          ⟪v, (y : ℝ³)⟫_ℝ) (volume : Measure ℝ³).toSphere :=
      (hcontK (fun z ↦ ⟪v, z⟫_ℝ)
        (continuous_const.inner continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : unitDL lam Lf (r • (u : ℝ³)) =
        c₀ * unitDL lam (fun z ↦ MvPolynomial.eval z p₀) (r • (u : ℝ³)) +
          unitDL lam (fun z ↦ MvPolynomial.eval z p₁) (r • (u : ℝ³)) := by
      rw [unitDL_def, sphereDL_def, sphereIntegral_unit, unitDL_def, sphereDL_def,
        sphereIntegral_unit, unitDL_def, sphereDL_def, sphereIntegral_unit]
      have h0eq : (c₀ * ∫ y : S², screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³)
          (particleNormal 0 1 (y : ℝ³)) * MvPolynomial.eval (y : ℝ³) p₀
          ∂(volume : Measure ℝ³).toSphere) =
          ∫ y : S², screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) *
            c₀ ∂(volume : Measure ℝ³).toSphere := by
        rw [← integral_const_mul]
        congr 1; ext y; rw [hp₀_eq]; ring
      have h1eq : (∫ y : S², screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³)
          (particleNormal 0 1 (y : ℝ³)) * MvPolynomial.eval (y : ℝ³) p₁
          ∂(volume : Measure ℝ³).toSphere) =
          ∫ y : S², screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) *
            ⟪v, (y : ℝ³)⟫_ℝ ∂(volume : Measure ℝ³).toSphere := by
        congr 1; ext y; rw [hp₁_eq]
      rw [h0eq, h1eq, ← integral_add hi₀ hi₁]
      congr 1; ext y; dsimp [Lf]; ring
    rw [hsum, unitDL_sphereEval_eq hp₀ lam hr.le hr1 u,
      unitDL_sphereEval_eq hp₁ lam hr.le hr1 u, MvPolynomial.sphereEval_apply,
      MvPolynomial.sphereEval_apply, hp₀_eq, hp₁_eq]
    ring
  have hval (r : ℝ) (hr : 0 < r) (hr1 : r ≠ 1) :
      unitDL' lam Lf (r • (u : ℝ³)) (u : ℝ³) =
        c₀ * deriv (dlRad 0 lam) r + ⟪v, (u : ℝ³)⟫_ℝ * deriv (dlRad 1 lam) r := by
    have hx : r • (u : ℝ³) ∉ Metric.sphere (0 : ℝ³) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le,
        norm_eq_of_mem_sphere u, mul_one]
      exact hr1
    obtain ⟨hdiff, hfd⟩ :=
      fderiv_sphereDL lam 0 zero_le_one hLf_cont.continuousOn hx (u : ℝ³)
    have hfun : sphereDL lam 0 1 Lf = unitDL lam Lf := funext fun z ↦ (unitDL_def lam Lf z).symm
    rw [hfun] at hdiff hfd
    rw [unitDL'_def, ← hfd]
    have hopen : IsOpen (Set.Ioi (0 : ℝ) \ {1}) := isOpen_Ioi.sdiff isClosed_singleton
    have hev : (fun t : ℝ ↦ unitDL lam Lf (t • (u : ℝ³))) =ᶠ[𝓝 r]
        fun t ↦ c₀ * dlRad 0 lam t + ⟪v, (u : ℝ³)⟫_ℝ * dlRad 1 lam t := by
      filter_upwards [hopen.mem_nhds ⟨hr, hr1⟩] with t ht
      exact hsplit_dl t ht.1 ht.2
    have hd0 : DifferentiableAt ℝ (dlRad 0 lam) r :=
      ((contDiffOn_dlRad 0 lam).contDiffAt (hopen.mem_nhds ⟨hr, hr1⟩)).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ (dlRad 1 lam) r :=
      ((contDiffOn_dlRad 1 lam).contDiffAt (hopen.mem_nhds ⟨hr, hr1⟩)).differentiableAt (by simp)
    rw [radial_fderiv_eq_deriv_ray hdiff hev,
      deriv_fun_add (hd0.const_mul c₀) (hd1.const_mul ⟪v, (u : ℝ³)⟫_ℝ),
      deriv_const_mul c₀ hd0, deriv_const_mul ⟪v, (u : ℝ³)⟫_ℝ hd1]
  obtain ⟨L₀, hL₀_gt, hL₀_lt⟩ := tendsto_deriv_dlRad_nhds 0 hlam
  obtain ⟨L₁, hL₁_gt, hL₁_lt⟩ := tendsto_deriv_dlRad_nhds 1 hlam
  refine ⟨c₀ * L₀ + ⟪v, (u : ℝ³)⟫_ℝ * L₁, ?_, ?_⟩
  · refine ((hL₀_gt.const_mul c₀).add (hL₁_gt.const_mul ⟪v, (u : ℝ³)⟫_ℝ)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 1 < r)
    exact (hval r (zero_lt_one.trans hr) hr.ne').symm
  · refine ((hL₀_lt.const_mul c₀).add (hL₁_lt.const_mul ⟪v, (u : ℝ³)⟫_ℝ)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    exact (hval r hr.1 hr.2.ne).symm

private lemma dl'_kernel_abs_le_of_ne {lam r : ℝ} (hlam : 0 ≤ lam)
    (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) {u y : S²} (hy : y ≠ u) :
    |screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) (y : ℝ³)| ≤
      ((9 * lam ^ 2 + 12 * lam + 4) / (4 * Real.pi)) / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 := by
  set dᵣ : ℝ := ‖r • (u : ℝ³) - (y : ℝ³)‖
  have hdᵣ_pos : 0 < dᵣ := norm_smul_sub_pos_of_ne (by linarith [hr.1]) hy
  have hdᵣ_le3 : dᵣ ≤ 3 := by
    calc dᵣ ≤ ‖r • (u : ℝ³)‖ + ‖(y : ℝ³)‖ := norm_sub_le _ _
      _ = |r| * 1 + 1 := by
          rw [norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y]
      _ ≤ 2 * 1 + 1 := by gcongr; rw [abs_of_nonneg (by linarith [hr.1])]; exact hr.2
      _ = 3 := by norm_num
  have hiu : |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤ dᵣ := by
    simpa [norm_eq_of_mem_sphere u] using abs_real_inner_le_norm (u : ℝ³) (r • (u : ℝ³) - (y : ℝ³))
  have hiy : |⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤ dᵣ := by
    simpa [norm_eq_of_mem_sphere y] using abs_real_inner_le_norm (y : ℝ³) (r • (u : ℝ³) - (y : ℝ³))
  have hiuy : |⟪(u : ℝ³), (y : ℝ³)⟫_ℝ| ≤ 1 := by
    simpa [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere y] using
      abs_real_inner_le_norm (u : ℝ³) (y : ℝ³)
  have hprod : |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
      ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ| ≤ dᵣ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hiu hiy (abs_nonneg _) hdᵣ_pos.le
  have ht1 : |1 / dᵣ ^ 3 * (lam ^ 2 + 2 * lam / dᵣ + 2 / dᵣ ^ 2) *
      (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ * ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ)| ≤
      lam ^ 2 / dᵣ + 2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / dᵣ ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ lam ^ 2 + 2 * lam / dᵣ + 2 / dᵣ ^ 2)]
    calc 1 / dᵣ ^ 3 * (lam ^ 2 + 2 * lam / dᵣ + 2 / dᵣ ^ 2) *
          |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ * ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ|
        ≤ 1 / dᵣ ^ 3 * (lam ^ 2 + 2 * lam / dᵣ + 2 / dᵣ ^ 2) * dᵣ ^ 2 := by gcongr
      _ = lam ^ 2 / dᵣ + 2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3 := by field_simp [hdᵣ_pos.ne']
  have ht2_in : |1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ -
      1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
        ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ)| ≤ 2 / dᵣ := by
    have hA : |1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ| ≤ 1 / dᵣ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hiuy (by positivity)).trans_eq (mul_one _)
    have hB : |1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
        ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ)| ≤ 1 / dᵣ := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 1 / dᵣ ^ 3 * |⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
            ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ|
          ≤ 1 / dᵣ ^ 3 * dᵣ ^ 2 := by gcongr
        _ = 1 / dᵣ := by field_simp [hdᵣ_pos.ne']
    calc _ ≤ |1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ| +
          |1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
            ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ)| := abs_sub _ _
      _ ≤ 1 / dᵣ + 1 / dᵣ := add_le_add hA hB
      _ = 2 / dᵣ := by ring
  have ht2 : |(lam / dᵣ + 1 / dᵣ ^ 2) * (1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ -
      1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
        ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ))| ≤ 2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam / dᵣ + 1 / dᵣ ^ 2)]
    calc (lam / dᵣ + 1 / dᵣ ^ 2) * |1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ -
          1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
            ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ)|
        ≤ (lam / dᵣ + 1 / dᵣ ^ 2) * (2 / dᵣ) := by gcongr
      _ = 2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3 := by ring
  have hexp : Real.exp (-lam * dᵣ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h_sum : lam ^ 2 / dᵣ + 4 * lam / dᵣ ^ 2 + 4 / dᵣ ^ 3 ≤
      (9 * lam ^ 2 + 12 * lam + 4) / dᵣ ^ 3 := by
    have h1 : lam ^ 2 / dᵣ ≤ 9 * lam ^ 2 / dᵣ ^ 3 := by
      calc lam ^ 2 / dᵣ = lam ^ 2 * dᵣ ^ 2 / dᵣ ^ 3 := by field_simp [hdᵣ_pos.ne']
        _ ≤ lam ^ 2 * 3 ^ 2 / dᵣ ^ 3 := by gcongr
        _ = 9 * lam ^ 2 / dᵣ ^ 3 := by ring
    have h2 : 4 * lam / dᵣ ^ 2 ≤ 12 * lam / dᵣ ^ 3 := by
      calc 4 * lam / dᵣ ^ 2 = 4 * lam * dᵣ / dᵣ ^ 3 := by field_simp [hdᵣ_pos.ne']
        _ ≤ 4 * lam * 3 / dᵣ ^ 3 := by gcongr
        _ = 12 * lam / dᵣ ^ 3 := by ring
    calc lam ^ 2 / dᵣ + 4 * lam / dᵣ ^ 2 + 4 / dᵣ ^ 3
        ≤ 9 * lam ^ 2 / dᵣ ^ 3 + 12 * lam / dᵣ ^ 3 + 4 / dᵣ ^ 3 := by gcongr
      _ = (9 * lam ^ 2 + 12 * lam + 4) / dᵣ ^ 3 := by ring
  rw [screenedDL'Kernel_def, abs_neg, abs_mul, abs_div, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  calc Real.exp (-lam * dᵣ) / (4 * Real.pi) *
        |1 / dᵣ ^ 3 * (lam ^ 2 + 2 * lam / dᵣ + 2 / dᵣ ^ 2) *
            (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ * ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ) -
          (lam / dᵣ + 1 / dᵣ ^ 2) * (1 / dᵣ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ -
            1 / dᵣ ^ 3 * (⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ *
              ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ))|
      ≤ 1 / (4 * Real.pi) *
          ((lam ^ 2 / dᵣ + 2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3) + (2 * lam / dᵣ ^ 2 + 2 / dᵣ ^ 3)) := by
          gcongr
          exact (abs_sub _ _).trans (add_le_add ht1 ht2)
    _ = (4 * Real.pi)⁻¹ * (lam ^ 2 / dᵣ + 4 * lam / dᵣ ^ 2 + 4 / dᵣ ^ 3) := by ring
    _ ≤ (4 * Real.pi)⁻¹ * ((9 * lam ^ 2 + 12 * lam + 4) / dᵣ ^ 3) := by gcongr
    _ = ((9 * lam ^ 2 + 12 * lam + 4) / (4 * Real.pi)) / dᵣ ^ 3 := by ring

private lemma measurable_dl'_kernel_on_sphere (lam : ℝ) (u : S²) (r : ℝ) :
    Measurable fun y : S² ↦
      screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) (particleNormal 0 1 (y : ℝ³)) := by
  have hd : Measurable fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
    (continuous_const.sub continuous_subtype_val).norm.measurable
  let np : S² → ℝ³ := fun y ↦ particleNormal 0 1 (y : ℝ³)
  have hn : Continuous np := continuous_particleNormal_zero_one
  let fxu : S² → ℝ := fun y ↦ ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
  let fyu : S² → ℝ := fun y ↦ ⟪np y, r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
  let fny : S² → ℝ := fun y ↦ ⟪(u : ℝ³), np y⟫_ℝ
  have hxu : Continuous fxu :=
    continuous_const.inner (continuous_const.sub continuous_subtype_val)
  have hyu : Continuous fyu :=
    hn.inner (continuous_const.sub continuous_subtype_val)
  have hny : Continuous fny := continuous_const.inner hn
  have heq : (fun y : S² ↦
      screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) (particleNormal 0 1 (y : ℝ³))) =
      fun y : S² ↦ -(Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / (4 * Real.pi) *
        (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ +
          2 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) * (fxu y * fyu y) -
          (lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) *
            (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ * fny y -
              1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 * (fxu y * fyu y)))) :=
    funext fun y ↦ screenedDL'Kernel_def lam _ _ _ _
  rw [heq]
  have m1 : Measurable fun y : S² ↦ Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / (4 * Real.pi) :=
    (Real.continuous_exp.measurable.comp (hd.const_mul (-lam))).div_const (4 * Real.pi)
  have m2 : Measurable fun y : S² ↦ 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 *
      (lam ^ 2 + 2 * lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 2 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) :=
    ((hd.pow_const 3).const_div 1).mul
      (((hd.const_div (2 * lam)).const_add (lam ^ 2)).add ((hd.pow_const 2).const_div 2))
  have m3 : Measurable fun y : S² ↦ fxu y * fyu y := hxu.measurable.mul hyu.measurable
  have m4 : Measurable fun y : S² ↦
      lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 :=
    (hd.const_div lam).add ((hd.pow_const 2).const_div 1)
  have m5 : Measurable fun y : S² ↦ 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ * fny y -
      1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 * (fxu y * fyu y) :=
    ((hd.const_div 1).mul hny.measurable).sub (((hd.pow_const 3).const_div 1).mul m3)
  exact (m1.mul ((m2.mul m3).sub (m4.mul m5))).neg

/-- Jump-free continuity of `∂_ν DL_λ[μ]` across `S²` (`[∂_ν DL_λ] = 0`) for any continuous
density `μ` on `S²` that is `C²` at `u ∈ S²`. Note that `unitDL' lam μ u u` need not converge as
a Lebesgue integral; this states that the exterior and interior normal limits exist and coincide. -/
theorem tendsto_unitDL'_nhds_eq {lam : ℝ} (hlam : 0 ≤ lam) {μ : ℝ³ → ℝ}
    (hμ_cont : ContinuousOn μ (Metric.sphere (0 : ℝ³) 1)) {u : S²}
    (hμ_cd : ContDiffAt ℝ 2 μ (u : ℝ³)) :
    ∃ L : ℝ,
      Tendsto (fun r : ℝ ↦ unitDL' lam μ (r • (u : ℝ³)) (u : ℝ³)) (𝓝[>] 1) (𝓝 L) ∧
      Tendsto (fun r : ℝ ↦ unitDL' lam μ (r • (u : ℝ³)) (u : ℝ³)) (𝓝[<] 1) (𝓝 L) := by
  let c₀ : ℝ := μ (u : ℝ³) - fderiv ℝ μ (u : ℝ³) (u : ℝ³)
  let v : ℝ³ := (InnerProductSpace.toDual ℝ ℝ³).symm (fderiv ℝ μ (u : ℝ³))
  let Lf : ℝ³ → ℝ := fun z ↦ c₀ + ⟪v, z⟫_ℝ
  have hLf_eq (z : ℝ³) : Lf z = μ (u : ℝ³) + fderiv ℝ μ (u : ℝ³) (z - (u : ℝ³)) := by
    have hv : ∀ w : ℝ³, ⟪v, w⟫_ℝ = fderiv ℝ μ (u : ℝ³) w := fun w ↦ by
      simp [v, InnerProductSpace.toDual_symm_apply]
    rw [map_sub]
    dsimp [Lf, c₀]
    rw [hv z]
    ring
  obtain ⟨C, hC_nn, hC_quad⟩ := taylor_quad_bound_of_contDiffAt hμ_cont hμ_cd
  let δ : S² → ℝ := fun y ↦ μ (y : ℝ³) - Lf (y : ℝ³)
  have hμc : Continuous fun y : S² ↦ μ (y : ℝ³) :=
    continuousOn_iff_continuous_domRestrict.mp hμ_cont
  have hLfc : Continuous fun y : S² ↦ Lf (y : ℝ³) :=
    (continuous_const.add (continuous_const.inner continuous_id)).comp continuous_subtype_val
  have hδc : Continuous δ := hμc.sub hLfc
  have hδ_bound : ∀ y : S², |δ y| ≤ C * ‖(u : ℝ³) - (y : ℝ³)‖ ^ 2 := fun y ↦ by
    simpa only [δ, hLf_eq (y : ℝ³)] using hC_quad y
  let A_lam : ℝ := (9 * lam ^ 2 + 12 * lam + 4) / (4 * Real.pi)
  let B_dom : ℝ := A_lam * C * (2 * Real.sqrt 2)
  have hB_dom_nn : 0 ≤ B_dom := by positivity
  let G_dom : S² → ℝ := fun y ↦ B_dom * ‖(u : ℝ³) - (y : ℝ³)‖⁻¹
  have hG_int : Integrable G_dom (volume : Measure ℝ³).toSphere :=
    (MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul B_dom
  let F : ℝ → S² → ℝ := fun r y ↦
    screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) (particleNormal 0 1 (y : ℝ³)) * δ y
  have hF_dom : ∀ r ∈ Set.Icc (1 / 2 : ℝ) 2, ∀ᵐ y ∂(volume : Measure ℝ³).toSphere,
      ‖F r y‖ ≤ G_dom y := fun r hr ↦ by
    filter_upwards [ae_ne_toSphere u] with y hy
    have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
      rw [particleNormal_def, sub_zero, inv_one, one_smul]
    dsimp only [F, G_dom]
    rw [Real.norm_eq_abs, abs_mul, hn]
    have hK := dl'_kernel_abs_le_of_ne hlam hr hy
    have hδy := hδ_bound y
    set d₁ : ℝ := ‖(u : ℝ³) - (y : ℝ³)‖
    set dᵣ : ℝ := ‖r • (u : ℝ³) - (y : ℝ³)‖
    have hd₁_pos : 0 < d₁ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm)))
    have hdᵣ_pos : 0 < dᵣ := norm_smul_sub_pos_of_ne (by linarith [hr.1]) hy
    have hd12 : d₁ ^ 2 ≤ 2 * dᵣ ^ 2 := by
      have h1 := norm_unit_sub_le_sqrt_two_mul_smul_sub hr.1 u y
      have hsq := mul_self_le_mul_self (norm_nonneg _) h1
      calc d₁ ^ 2 = d₁ * d₁ := sq d₁
        _ ≤ (Real.sqrt 2 * dᵣ) * (Real.sqrt 2 * dᵣ) := hsq
        _ = (Real.sqrt 2) ^ 2 * dᵣ ^ 2 := by ring
        _ = 2 * dᵣ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
    have hinv := inv_norm_smul_sub_le_of_ne hr.1 hy
    have hpow3 : d₁ ^ 2 / dᵣ ^ 3 ≤ 2 * Real.sqrt 2 * d₁⁻¹ := by
      calc d₁ ^ 2 / dᵣ ^ 3 = (d₁ ^ 2 / dᵣ ^ 2) * dᵣ⁻¹ := by field_simp [hdᵣ_pos.ne']
        _ ≤ 2 * (Real.sqrt 2 * d₁⁻¹) := by
            refine mul_le_mul ?_ hinv (inv_nonneg.mpr hdᵣ_pos.le) (by norm_num)
            rw [div_le_iff₀ (sq_pos_of_pos hdᵣ_pos)]
            exact hd12
        _ = 2 * Real.sqrt 2 * d₁⁻¹ := by ring
    calc |screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³) (u : ℝ³) (y : ℝ³)| * |δ y|
        ≤ (A_lam / dᵣ ^ 3) * (C * d₁ ^ 2) :=
          mul_le_mul hK hδy (abs_nonneg _) (by positivity)
      _ = A_lam * C * (d₁ ^ 2 / dᵣ ^ 3) := by ring
      _ ≤ A_lam * C * (2 * Real.sqrt 2 * d₁⁻¹) :=
          mul_le_mul_of_nonneg_left hpow3 (mul_nonneg (by positivity) hC_nn)
      _ = B_dom * d₁⁻¹ := by dsimp [B_dom]; ring
  have hF_pt : ∀ᵐ y ∂(volume : Measure ℝ³).toSphere,
      Tendsto (fun r : ℝ ↦ F r y) (𝓝 1) (𝓝 (F 1 y)) := by
    filter_upwards [ae_ne_toSphere u] with y hy
    have hnz : ‖(1 : ℝ) • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := by
      simpa using sub_ne_zero.mpr (fun h ↦ hy (Subtype.ext h.symm))
    have hnc : Continuous (fun r : ℝ ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖) :=
      ((continuous_id.smul continuous_const).sub continuous_const).norm
    have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
      rw [particleNormal_def, sub_zero, inv_one, one_smul]
    let fxu : ℝ → ℝ := fun r ↦ ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
    let fyu : ℝ → ℝ := fun r ↦ ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
    have hxu : Continuous fxu :=
      continuous_const.inner ((continuous_id.smul continuous_const).sub continuous_const)
    have hyu : Continuous fyu :=
      continuous_const.inner ((continuous_id.smul continuous_const).sub continuous_const)
    have hc : ContinuousAt (fun r : ℝ ↦
        -(Real.exp (-lam * ‖r • (u : ℝ³) - (y : ℝ³)‖) / (4 * Real.pi) *
          (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 * (lam ^ 2 + 2 * lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ +
            2 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) * (fxu r * fyu r) -
            (lam / ‖r • (u : ℝ³) - (y : ℝ³)‖ + 1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2) *
              (1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ -
                1 / ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 3 * (fxu r * fyu r)))) * δ y) 1 := by
      refine ContinuousAt.mul ?_ continuousAt_const
      refine ContinuousAt.neg ?_
      refine ((Real.continuous_exp.comp (continuous_const.mul hnc)).continuousAt.div_const
        (4 * Real.pi)).mul ?_
      refine ContinuousAt.sub ?_ ?_
      · exact (((continuousAt_const.div (hnc.pow 3).continuousAt (pow_ne_zero 3 hnz)).mul
          ((continuousAt_const.add (continuousAt_const.div hnc.continuousAt hnz)).add
            (continuousAt_const.div (hnc.pow 2).continuousAt (pow_ne_zero 2 hnz)))).mul
          (hxu.continuousAt.mul hyu.continuousAt))
      · exact ((continuousAt_const.div hnc.continuousAt hnz).add
          (continuousAt_const.div (hnc.pow 2).continuousAt (pow_ne_zero 2 hnz))).mul
          (((continuousAt_const.div hnc.continuousAt hnz).mul continuousAt_const).sub
            ((continuousAt_const.div (hnc.pow 3).continuousAt (pow_ne_zero 3 hnz)).mul
              (hxu.continuousAt.mul hyu.continuousAt)))
    simpa only [F, screenedDL'Kernel_def, hn] using hc.tendsto
  have hrem_lim : Tendsto (fun r : ℝ ↦ ∫ y : S², F r y ∂(volume : Measure ℝ³).toSphere) (𝓝 1)
      (𝓝 (∫ y : S², F 1 y ∂(volume : Measure ℝ³).toSphere)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound := G_dom) ?_ ?_ hG_int hF_pt
    · filter_upwards with r
      exact ((measurable_dl'_kernel_on_sphere lam u r).mul hδc.measurable).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)]
        with r hr
      exact hF_dom r hr
  obtain ⟨L_lin, hlin_gt, hlin_lt⟩ := unitDL'_linear_nhds_eq hlam c₀ v u
  have hsplit (r : ℝ) (hr : r ∈ Set.Icc (1 / 2 : ℝ) 2) (hr1 : r ≠ 1) :
      unitDL' lam μ (r • (u : ℝ³)) (u : ℝ³) =
        (∫ y : S², F r y ∂(volume : Measure ℝ³).toSphere) +
        unitDL' lam Lf (r • (u : ℝ³)) (u : ℝ³) := by
    have hLfc_all : Continuous Lf := continuous_const.add (continuous_const.inner continuous_id)
    have hcontLf : Integrable (fun y : S² ↦ screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³)
        (u : ℝ³) (particleNormal 0 1 (y : ℝ³)) * Lf (y : ℝ³)) (volume : Measure ℝ³).toSphere := by
      have hnz : ∀ y : S², ‖r • (u : ℝ³) - (y : ℝ³)‖ ≠ 0 := fun y hy ↦ by
        have heq := congrArg norm (sub_eq_zero.mp (norm_eq_zero.mp hy))
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hr.1]), norm_eq_of_mem_sphere u,
          norm_eq_of_mem_sphere y, mul_one] at heq
        exact hr1 heq
      have hnc : Continuous fun y : S² ↦ ‖r • (u : ℝ³) - (y : ℝ³)‖ :=
        (continuous_const.sub continuous_subtype_val).norm
      let np : S² → ℝ³ := fun y ↦ particleNormal 0 1 (y : ℝ³)
      have hn : Continuous np := continuous_particleNormal_zero_one
      let fxu : S² → ℝ := fun y ↦ ⟪(u : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
      let fyu : S² → ℝ := fun y ↦ ⟪np y, r • (u : ℝ³) - (y : ℝ³)⟫_ℝ
      let fny : S² → ℝ := fun y ↦ ⟪(u : ℝ³), np y⟫_ℝ
      have hxu : Continuous fxu :=
        continuous_const.inner (continuous_const.sub continuous_subtype_val)
      have hyu : Continuous fyu :=
        hn.inner (continuous_const.sub continuous_subtype_val)
      have hny : Continuous fny := continuous_const.inner hn
      have hK : Continuous fun y : S² ↦ screenedDL'Kernel lam (r • (u : ℝ³)) (y : ℝ³)
          (u : ℝ³) (particleNormal 0 1 (y : ℝ³)) := by
        refine (((Real.continuous_exp.comp (continuous_const.mul hnc)).div_const
          (4 * Real.pi)).mul ((((continuous_const.div (hnc.pow 3)
            fun y ↦ pow_ne_zero 3 (hnz y)).mul ((continuous_const.add
              (continuous_const.div hnc hnz)).add (continuous_const.div (hnc.pow 2)
                fun y ↦ pow_ne_zero 2 (hnz y)))).mul (hxu.mul hyu)).sub
          (((continuous_const.div hnc hnz).add (continuous_const.div (hnc.pow 2)
            fun y ↦ pow_ne_zero 2 (hnz y))).mul (((continuous_const.div hnc hnz).mul hny).sub
              ((continuous_const.div (hnc.pow 3) fun y ↦ pow_ne_zero 3 (hnz y)).mul
                (hxu.mul hyu)))))).neg.congr fun y ↦ (screenedDL'Kernel_def lam _ _ _ _).symm
      exact (hK.mul (hLfc_all.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF_int : Integrable (F r) (volume : Measure ℝ³).toSphere :=
      hG_int.mono'
        ((measurable_dl'_kernel_on_sphere lam u r).mul hδc.measurable).aestronglyMeasurable
        (hF_dom r hr)
    rw [unitDL'_def, sphereDL'_def, sphereIntegral_unit, unitDL'_def, sphereDL'_def,
      sphereIntegral_unit, ← integral_add hF_int hcontLf]
    congr 1; ext y; dsimp [F, δ]; ring
  refine ⟨(∫ y : S², F 1 y ∂(volume : Measure ℝ³).toSphere) + L_lin, ?_, ?_⟩
  · refine ((hrem_lim.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))).add hlin_gt).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with r hr
    exact (hsplit r ⟨by linarith [hr.1], hr.2.le⟩ hr.1.ne').symm
  · refine ((hrem_lim.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))).add hlin_lt).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with r hr
    exact (hsplit r ⟨hr.1.le, by linarith [hr.2]⟩ hr.2.ne).symm

end DLPrimeContinuity

end Papers.arxiv_2104_14068

end
