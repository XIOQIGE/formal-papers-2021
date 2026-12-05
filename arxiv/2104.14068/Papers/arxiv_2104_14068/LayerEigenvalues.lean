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

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import Papers.arxiv_2104_14068.LayerSpectra

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.MvPolynomial.Laplacian

/-!
# Radial Funk–Hecke Reduction and Spherical Bessel Representation of Layer Potentials

Funk–Hecke diagonalization of `unitSL` and `unitDL` on spherical harmonics (`slRad`, `dlRad`),
off-surface `C^∞` smoothness of the radial factors on `(0, ∞) \ {1}`, derivation of the spherical
Bessel ODE from `(Δ - λ²) = 0` via homogeneous harmonic polynomials and Euler's identity, and
reduction to single-term `k_n(λ r)` (`r > 1`) and `i_n(λ r)` (`0 < r < 1`) representations via
far-field decay and origin boundedness for `arXiv:2104.14068v1`.

## Source correspondence

* `Appendix.tex` (``, lines 8–33): separation into radial and spherical
  harmonic modes, spherical Bessel ODE, and selection of `k_n(λ r)` for `r > 1` and `i_n(λ r)`
  for `r < 1`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Real RealInnerProductSpace Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### Funk–Hecke Radial Kernels and Diagonalization -/

section RadialReduction

/-- 1D Funk–Hecke radial kernel profile for `unitSL lam` at radius `r`. -/
def slRadialKernel (lam r t : ℝ) : ℝ :=
  Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) /
    (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2))

theorem slRadialKernel_def (lam r t : ℝ) :
    slRadialKernel lam r t =
      Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) /
        (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) := by
  rw [slRadialKernel]

/-- 1D Funk–Hecke radial kernel profile for `unitDL lam` at radius `r`. -/
def dlRadialKernel (lam r t : ℝ) : ℝ :=
  Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) * (r * t - 1) /
      (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) *
    (lam / Real.sqrt (1 - 2 * r * t + r ^ 2) + 1 / (1 - 2 * r * t + r ^ 2))

theorem dlRadialKernel_def (lam r t : ℝ) :
    dlRadialKernel lam r t =
      Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) * (r * t - 1) /
          (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) *
        (lam / Real.sqrt (1 - 2 * r * t + r ^ 2) + 1 / (1 - 2 * r * t + r ^ 2)) := by
  rw [dlRadialKernel]

/-- Degree-`n` radial eigenvalue factor of `unitSL lam` at radius `r`. -/
def slRad (n : ℕ) (lam r : ℝ) : ℝ := MvPolynomial.funkHeckeEigenvalue n (slRadialKernel lam r)

theorem slRad_def (n : ℕ) (lam r : ℝ) :
    slRad n lam r = MvPolynomial.funkHeckeEigenvalue n (slRadialKernel lam r) := by
  rw [slRad]

/-- Degree-`n` radial eigenvalue factor of `unitDL lam` at radius `r`. -/
def dlRad (n : ℕ) (lam r : ℝ) : ℝ := MvPolynomial.funkHeckeEigenvalue n (dlRadialKernel lam r)

theorem dlRad_def (n : ℕ) (lam r : ℝ) :
    dlRad n lam r = MvPolynomial.funkHeckeEigenvalue n (dlRadialKernel lam r) := by
  rw [dlRad]

private lemma quad_pos_of_ne_one {r t : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < 1 - 2 * r * t + r ^ 2 := by
  have hid : 1 - 2 * r * t + r ^ 2 = (r - 1) ^ 2 + 2 * r * (1 - t) := by ring
  have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
  have h2 : 0 ≤ 2 * r * (1 - t) := by nlinarith [ht.2]
  linarith

private lemma norm_sub_smul_sphere_sq (r : ℝ) (u y : S²) :
    ‖r • (u : ℝ³) - (y : ℝ³)‖ ^ 2 = 1 - 2 * r * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + r ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u,
    norm_eq_of_mem_sphere y, mul_one, sq_abs, real_inner_smul_left]
  ring

private lemma norm_sub_smul_sphere_eq (r : ℝ) (u y : S²) :
    ‖r • (u : ℝ³) - (y : ℝ³)‖ =
      Real.sqrt (1 - 2 * r * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ + r ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_smul_sphere_sq]

private lemma screenedGreen_smul_sphere (lam r : ℝ) (u y : S²) :
    screenedGreen lam (r • (u : ℝ³)) (y : ℝ³) =
      slRadialKernel lam r ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := by
  rw [screenedGreen_def, slRadialKernel_def, norm_sub_smul_sphere_eq]

private lemma screenedDLKernel_smul_sphere (lam r : ℝ) (u y : S²) :
    screenedDLKernel lam (r • (u : ℝ³)) (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) =
      dlRadialKernel lam r ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ := by
  have hn : particleNormal 0 1 (y : ℝ³) = (y : ℝ³) := by
    rw [particleNormal_def, sub_zero, inv_one, one_smul]
  have hin : ⟪(y : ℝ³), r • (u : ℝ³) - (y : ℝ³)⟫_ℝ = r * ⟪(u : ℝ³), (y : ℝ³)⟫_ℝ - 1 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm (y : ℝ³) (u : ℝ³),
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere y]
    ring
  rw [hn, screenedDLKernel_def, dlRadialKernel_def, hin, norm_sub_smul_sphere_sq,
    norm_sub_smul_sphere_eq]

/-- Off-surface `IntervalIntegrable` property of `slRadialKernel lam r` on `[-1, 1]`. -/
theorem intervalIntegrable_slRadialKernel (lam : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) :
    IntervalIntegrable (slRadialKernel lam r) volume (-1) 1 := by
  have hcont : ContinuousOn (slRadialKernel lam r) (Set.Icc (-1 : ℝ) 1) := by
    have heq : slRadialKernel lam r = fun t ↦
        Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) /
          (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) :=
      funext (slRadialKernel_def lam r)
    rw [heq]
    have hsqrt : Continuous (fun t : ℝ ↦ Real.sqrt (1 - 2 * r * t + r ^ 2)) :=
      Real.continuous_sqrt.comp (by fun_prop)
    exact (Real.continuous_exp.comp (continuous_const.mul hsqrt)).continuousOn.div
      (continuous_const.mul hsqrt).continuousOn fun t ht ↦ by
        have hsq := Real.sqrt_pos.mpr (quad_pos_of_ne_one hr hr1 ht)
        positivity
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
    hcont.integrableOn_Icc

/-- Off-surface `IntervalIntegrable` property of `dlRadialKernel lam r` on `[-1, 1]`. -/
theorem intervalIntegrable_dlRadialKernel (lam : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) :
    IntervalIntegrable (dlRadialKernel lam r) volume (-1) 1 := by
  have hcont : ContinuousOn (dlRadialKernel lam r) (Set.Icc (-1 : ℝ) 1) := by
    have heq : dlRadialKernel lam r = fun t ↦
        Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) * (r * t - 1) /
            (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) *
          (lam / Real.sqrt (1 - 2 * r * t + r ^ 2) + 1 / (1 - 2 * r * t + r ^ 2)) :=
      funext (dlRadialKernel_def lam r)
    rw [heq]
    have hquad : Continuous (fun t : ℝ ↦ 1 - 2 * r * t + r ^ 2) := by fun_prop
    have hsqrt : Continuous (fun t : ℝ ↦ Real.sqrt (1 - 2 * r * t + r ^ 2)) :=
      Real.continuous_sqrt.comp hquad
    refine ContinuousOn.mul ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hsqrt)).mul
          (by fun_prop)).continuousOn.div
        (continuous_const.mul hsqrt).continuousOn fun t ht ↦ by
          have hsq := Real.sqrt_pos.mpr (quad_pos_of_ne_one hr hr1 ht)
          positivity
    · exact (continuousOn_const.div hsqrt.continuousOn fun t ht ↦
        (Real.sqrt_pos.mpr (quad_pos_of_ne_one hr hr1 ht)).ne').add
        (continuousOn_const.div hquad.continuousOn fun t ht ↦
          (quad_pos_of_ne_one hr hr1 ht).ne')
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
    hcont.integrableOn_Icc

/-- Funk–Hecke diagonalization of `unitSL` on any degree-`n` spherical harmonic off `S²`. -/
theorem unitSL_sphericalHarmonic_eq (n : ℕ) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n)
    (lam : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) {σ : ℝ³ → ℝ}
    (hσ : ∀ y : S², σ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitSL lam σ (r • (u : ℝ³)) = slRad n lam r * (Y : C(S², ℝ)) u := by
  rw [unitSL_def, sphereSL_def, sphereIntegral_unit]
  simp_rw [hσ, screenedGreen_smul_sphere]
  exact (MvPolynomial.integral_toSphere_funkHecke_fin_three u
    (intervalIntegrable_slRadialKernel lam hr hr1) Y).trans (by rw [slRad_def])

/-- Funk–Hecke diagonalization of `unitDL` on any degree-`n` spherical harmonic off `S²`. -/
theorem unitDL_sphericalHarmonic_eq (n : ℕ) (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n)
    (lam : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) {μ : ℝ³ → ℝ}
    (hμ : ∀ y : S², μ (y : ℝ³) = (Y : C(S², ℝ)) y) (u : S²) :
    unitDL lam μ (r • (u : ℝ³)) = dlRad n lam r * (Y : C(S², ℝ)) u := by
  rw [unitDL_def, sphereDL_def, sphereIntegral_unit]
  simp_rw [hμ, screenedDLKernel_smul_sphere]
  exact (MvPolynomial.integral_toSphere_funkHecke_fin_three u
    (intervalIntegrable_dlRadialKernel lam hr hr1) Y).trans (by rw [dlRad_def])

/-- Off-surface action of `unitSL` on a harmonic homogeneous polynomial `p`. -/
theorem unitSL_sphereEval_eq {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n) (lam : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≠ 1) (u : S²) :
    unitSL lam (fun y ↦ MvPolynomial.eval y p) (r • (u : ℝ³)) =
      slRad n lam r * MvPolynomial.sphereEval p u := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n :=
    ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
  exact unitSL_sphericalHarmonic_eq n Y lam hr hr1
    (fun y ↦ by rw [MvPolynomial.sphereEval_apply]) u

/-- Off-surface action of `unitDL` on a harmonic homogeneous polynomial `p`. -/
theorem unitDL_sphereEval_eq {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n) (lam : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hr1 : r ≠ 1) (u : S²) :
    unitDL lam (fun y ↦ MvPolynomial.eval y p) (r • (u : ℝ³)) =
      dlRad n lam r * MvPolynomial.sphereEval p u := by
  let Y : MvPolynomial.sphericalHarmonicSubmodule (Fin 3) n :=
    ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp⟩
  exact unitDL_sphericalHarmonic_eq n Y lam hr hr1
    (fun y ↦ by rw [MvPolynomial.sphereEval_apply]) u

end RadialReduction

/-! ### Off-Surface Smoothness, Spherical Bessel ODE, and Uniqueness -/

section RadialBessel

private noncomputable def refPole : S² := ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩

private lemma continuous_mvPoly_eval (p : MvPolynomial (Fin 3) ℝ) :
    Continuous (fun x : ℝ³ ↦ MvPolynomial.eval x p) :=
  ((AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap p).contDiff (n := 2)).continuous

private lemma exists_zonalPoly (n : ℕ) :
    ∃ p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n,
      ∀ u : S², MvPolynomial.sphereEval p u =
        (MvPolynomial.zonalHarmonic n refPole : C(S², ℝ)) u := by
  obtain ⟨p, hp, hpeq⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
    (MvPolynomial.zonalHarmonic n refPole).2
  exact ⟨p, hp, fun u ↦ congrArg (fun f : C(S², ℝ) ↦ f u) hpeq⟩

private lemma zonalPoly_refPole_val {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : ∀ u : S², MvPolynomial.sphereEval p u =
      (MvPolynomial.zonalHarmonic n refPole : C(S², ℝ)) u) :
    MvPolynomial.sphereEval p refPole = 2 * (n : ℝ) + 1 := by
  rw [hp refPole, MvPolynomial.zonalHarmonic_fin_three_apply, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere refPole, one_pow, Polynomial.legendre_eval_one, mul_one]

/-- Off-surface `C^∞` smoothness of `slRad n lam` on `(0, ∞) \ {1}`. -/
theorem contDiffOn_slRad (n : ℕ) (lam : ℝ) :
    ContDiffOn ℝ ∞ (slRad n lam) (Set.Ioi (0 : ℝ) \ {1}) := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole = 2 * (n : ℝ) + 1 := zonalPoly_refPole_val hpeq
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have heq : Set.EqOn (slRad n lam)
      (fun r ↦ (2 * (n : ℝ) + 1)⁻¹ *
        sphereSL lam 0 1 (fun y ↦ MvPolynomial.eval y p) (r • (refPole : ℝ³)))
      (Set.Ioi (0 : ℝ) \ {1}) := fun r hr ↦ by
    dsimp only
    rw [← unitSL_def, unitSL_sphereEval_eq hp lam hr.1.le hr.2 refPole, href]
    field_simp [hne]
  have hU : ContDiffOn ℝ ∞ (sphereSL lam 0 1 (fun y ↦ MvPolynomial.eval y p))
      (Metric.sphere (0 : ℝ³) 1)ᶜ :=
    contDiffOn_sphereSL lam 0 zero_le_one (continuous_mvPoly_eval p).continuousOn
  have hγ : ContDiff ℝ ∞ (fun r : ℝ ↦ r • (refPole : ℝ³)) :=
    contDiff_id.smul contDiff_const
  have hmap : Set.MapsTo (fun r : ℝ ↦ r • (refPole : ℝ³)) (Set.Ioi (0 : ℝ) \ {1})
      (Metric.sphere (0 : ℝ³) 1)ᶜ := fun r hr hmem ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere refPole, mul_one] at hmem
    exact hr.2 hmem
  exact (contDiffOn_const.mul (hU.comp hγ.contDiffOn hmap)).congr heq

/-- Off-surface `C^∞` smoothness of `dlRad n lam` on `(0, ∞) \ {1}`. -/
theorem contDiffOn_dlRad (n : ℕ) (lam : ℝ) :
    ContDiffOn ℝ ∞ (dlRad n lam) (Set.Ioi (0 : ℝ) \ {1}) := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole = 2 * (n : ℝ) + 1 := zonalPoly_refPole_val hpeq
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have heq : Set.EqOn (dlRad n lam)
      (fun r ↦ (2 * (n : ℝ) + 1)⁻¹ *
        sphereDL lam 0 1 (fun y ↦ MvPolynomial.eval y p) (r • (refPole : ℝ³)))
      (Set.Ioi (0 : ℝ) \ {1}) := fun r hr ↦ by
    dsimp only
    rw [← unitDL_def, unitDL_sphereEval_eq hp lam hr.1.le hr.2 refPole, href]
    field_simp [hne]
  have hU : ContDiffOn ℝ ∞ (sphereDL lam 0 1 (fun y ↦ MvPolynomial.eval y p))
      (Metric.sphere (0 : ℝ³) 1)ᶜ :=
    contDiffOn_sphereDL lam 0 zero_le_one (continuous_mvPoly_eval p).continuousOn
  have hγ : ContDiff ℝ ∞ (fun r : ℝ ↦ r • (refPole : ℝ³)) :=
    contDiff_id.smul contDiff_const
  have hmap : Set.MapsTo (fun r : ℝ ↦ r • (refPole : ℝ³)) (Set.Ioi (0 : ℝ) \ {1})
      (Metric.sphere (0 : ℝ³) 1)ᶜ := fun r hr hmem ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.1.le,
      norm_eq_of_mem_sphere refPole, mul_one] at hmem
    exact hr.2 hmem
  exact (contDiffOn_const.mul (hU.comp hγ.contDiffOn hmap)).congr heq

private lemma contDiffAt_norm_of_ne {y : ℝ³} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (fun z : ℝ³ ↦ ‖z‖) y := by
  have hns : ContDiffAt ℝ 2 (fun z : ℝ³ ↦ ‖z‖ ^ 2) y :=
    ((contDiff_id.norm_sq ℝ).contDiffAt).of_le le_top
  have hns0 : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
  have hcd : ContDiffAt ℝ 2 (fun z : ℝ³ ↦ (‖z‖ ^ 2) ^ (1 / 2 : ℝ)) y :=
    hns.rpow_const_of_ne hns0
  refine hcd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]

private lemma inner_self_grad_mvPoly_eval {n : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p.IsHomogeneous n) (y : ℝ³) :
    ⟪y, ∇ (fun z : ℝ³ ↦ MvPolynomial.eval z p) y⟫_ℝ = (n : ℝ) * MvPolynomial.eval y p := by
  have hd : DifferentiableAt ℝ (fun z : ℝ³ ↦ MvPolynomial.eval z p) y :=
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap p).contDiff
        (n := 1)).differentiable one_ne_zero y
  have hfd : fderiv ℝ (fun z : ℝ³ ↦ MvPolynomial.eval z p) y y =
      ⟪∇ (fun z : ℝ³ ↦ MvPolynomial.eval z p) y, y⟫_ℝ := by
    rw [← toDual_apply_apply]
    exact congrArg (fun M : ℝ³ →L[ℝ] ℝ ↦ M y)
      (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).fderiv
  rw [real_inner_comm, ← hfd, MvPolynomial.fderiv_eval_euclidean_apply]
  have heul := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simpa [map_sum, mul_comm (MvPolynomial.eval y (MvPolynomial.pderiv _ p))] using heul

private lemma radial_mul_rpow_ode_equiv {f : ℝ → ℝ} (n : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≠ 1) (hf : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ) \ {1})) :
    let g : ℝ → ℝ := fun t ↦ f t * t ^ (-(n : ℝ))
    deriv (deriv g) r + (2 * (n : ℝ) + 2) / r * deriv g r = lam ^ 2 * g r →
      r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r -
        (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * f r = 0 := by
  intro g hg
  have hI : IsOpen (Set.Ioi (0 : ℝ) \ {1} : Set ℝ) := isOpen_Ioi.sdiff isClosed_singleton
  have hrI : r ∈ Set.Ioi (0 : ℝ) \ {1} := ⟨hr, hr1⟩
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioi (0 : ℝ) \ {1}) :=
    hf.deriv_of_isOpen hI (by norm_num)
  have hfp1 : HasDerivAt f (deriv f r) r :=
    ((hf.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by norm_num)).hasDerivAt
  have hfp2 : HasDerivAt (deriv f) (deriv (deriv f) r) r :=
    ((hf1.contDiffAt (hI.mem_nhds hrI)).differentiableAt (by norm_num)).hasDerivAt
  have hrp1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ))) ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hrp2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1))
      ((-(n : ℝ) - 1) * r ^ (-(n : ℝ) - 1 - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hg1 : deriv g r = deriv f r * r ^ (-(n : ℝ)) + f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1)) :=
    (hfp1.mul hrp1).deriv
  have hev_g1 : deriv g =ᶠ[𝓝 r]
      fun t ↦ deriv f t * t ^ (-(n : ℝ)) + f t * ((-(n : ℝ)) * t ^ (-(n : ℝ) - 1)) := by
    filter_upwards [hI.mem_nhds hrI] with t ht
    have hft : HasDerivAt f (deriv f t) t :=
      ((hf.contDiffAt (hI.mem_nhds ht)).differentiableAt (by norm_num)).hasDerivAt
    have hrpt : HasDerivAt (fun s : ℝ ↦ s ^ (-(n : ℝ))) ((-(n : ℝ)) * t ^ (-(n : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
    exact (hft.mul hrpt).deriv
  have hd_A : HasDerivAt (fun t ↦ deriv f t * t ^ (-(n : ℝ)))
      (deriv (deriv f) r * r ^ (-(n : ℝ)) + deriv f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1))) r :=
    hfp2.mul hrp1
  have hd_B : HasDerivAt (fun t ↦ f t * ((-(n : ℝ)) * t ^ (-(n : ℝ) - 1)))
      (deriv f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1)) +
        f r * ((-(n : ℝ)) * ((-(n : ℝ) - 1) * r ^ (-(n : ℝ) - 1 - 1)))) r :=
    hfp1.mul (hrp2.const_mul (-(n : ℝ)))
  have hg2 : deriv (deriv g) r =
      deriv (deriv f) r * r ^ (-(n : ℝ)) +
        2 * deriv f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1)) +
        f r * ((n : ℝ) * ((n : ℝ) + 1) * r ^ (-(n : ℝ) - 2)) := by
    rw [((hd_A.add hd_B).congr_of_eventuallyEq hev_g1).deriv]
    rw [show -(n : ℝ) - 1 - 1 = -(n : ℝ) - 2 by ring]
    ring
  have hpow0 : r ^ (-(n : ℝ)) * r ^ ((n : ℝ) + 2) = r ^ 2 := by
    rw [← Real.rpow_add hr, show -(n : ℝ) + ((n : ℝ) + 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hpow1 : r ^ (-(n : ℝ) - 1) * r ^ ((n : ℝ) + 2) = r := by
    rw [← Real.rpow_add hr, show -(n : ℝ) - 1 + ((n : ℝ) + 2) = 1 by ring, Real.rpow_one]
  have hpow2 : r ^ (-(n : ℝ) - 2) * r ^ ((n : ℝ) + 2) = 1 := by
    rw [← Real.rpow_add hr, show -(n : ℝ) - 2 + ((n : ℝ) + 2) = 0 by ring, Real.rpow_zero]
  have hzero : (deriv (deriv g) r + (2 * (n : ℝ) + 2) / r * deriv g r - lam ^ 2 * g r) *
      r ^ ((n : ℝ) + 2) = 0 := by
    rw [sub_eq_zero.mpr hg, zero_mul]
  rw [hg2, hg1] at hzero
  dsimp only [g] at hzero
  calc r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r -
        (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * f r
      = (deriv (deriv f) r * (r ^ (-(n : ℝ)) * r ^ ((n : ℝ) + 2)) +
          2 * (-(n : ℝ)) * deriv f r * (r ^ (-(n : ℝ) - 1) * r ^ ((n : ℝ) + 2)) +
          f r * ((n : ℝ) * ((n : ℝ) + 1) * (r ^ (-(n : ℝ) - 2) * r ^ ((n : ℝ) + 2)))) +
          (2 * (n : ℝ) + 2) *
            (deriv f r * (r⁻¹ * (r ^ (-(n : ℝ)) * r ^ ((n : ℝ) + 2))) +
              f r * ((-(n : ℝ)) * (r⁻¹ * (r ^ (-(n : ℝ) - 1) * r ^ ((n : ℝ) + 2))))) -
          lam ^ 2 * (f r * (r ^ (-(n : ℝ)) * r ^ ((n : ℝ) + 2))) := by
        rw [hpow0, hpow1, hpow2]
        field_simp [hr.ne']
        ring
    _ = (deriv (deriv f) r * r ^ (-(n : ℝ)) +
          2 * deriv f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1)) +
          f r * ((n : ℝ) * ((n : ℝ) + 1) * r ^ (-(n : ℝ) - 2)) +
          (2 * (n : ℝ) + 2) / r *
            (deriv f r * r ^ (-(n : ℝ)) + f r * ((-(n : ℝ)) * r ^ (-(n : ℝ) - 1))) -
          lam ^ 2 * (f r * r ^ (-(n : ℝ)))) * r ^ ((n : ℝ) + 2) := by ring
    _ = 0 := hzero

private lemma sphericalBesselODE_of_unitPotential (n : ℕ) (lam : ℝ) (f : ℝ → ℝ)
    (U : ℝ³ → ℝ) {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ n)
    (hu₀ : MvPolynomial.sphereEval p refPole ≠ 0)
    (hf_cd : ContDiffOn ℝ 2 f (Set.Ioi (0 : ℝ) \ {1}))
    (hU_eq : ∀ y : ℝ³, 0 < ‖y‖ → ‖y‖ ≠ 1 → ∀ hy : y ≠ 0,
      U y = f ‖y‖ * MvPolynomial.sphereEval p
        ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)⟩)
    (hU_pde : ∀ y : ℝ³, y ∉ Metric.sphere (0 : ℝ³) 1 → Δ U y = lam ^ 2 * U y)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r ^ 2 * deriv (deriv f) r + 2 * r * deriv f r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * f r = 0 := by
  obtain ⟨hp_hom, hp_lap⟩ := MvPolynomial.mem_harmonicSubmodule_iff.mp hp
  let g : ℝ → ℝ := fun t ↦ f t * t ^ (-(n : ℝ))
  let A : ℝ³ → ℝ := fun z ↦ g ‖z‖
  let B : ℝ³ → ℝ := fun z ↦ MvPolynomial.eval z p
  let y : ℝ³ := r • (refPole : ℝ³)
  have hy_norm : ‖y‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere refPole, mul_one]
  have hy0 : y ≠ 0 := norm_pos_iff.mp (hy_norm ▸ hr)
  have hy_not : y ∉ Metric.sphere (0 : ℝ³) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, hy_norm]; exact hr1
  have hI_open : IsOpen (Set.Ioi (0 : ℝ) \ {1} : Set ℝ) := isOpen_Ioi.sdiff isClosed_singleton
  have hrp_cd : ContDiffOn ℝ 2 (fun t : ℝ ↦ t ^ (-(n : ℝ))) (Set.Ioi (0 : ℝ) \ {1}) :=
    ContDiffOn.rpow_const_of_ne (contDiffOn_id (s := Set.Ioi (0 : ℝ) \ {1})) fun t ht ↦ ht.1.ne'
  have hg_cdOn : ContDiffOn ℝ 2 g (Set.Ioi (0 : ℝ) \ {1}) := hf_cd.mul hrp_cd
  have hg_cd : ContDiffAt ℝ 2 g ‖y‖ :=
    hg_cdOn.contDiffAt (hI_open.mem_nhds ⟨hy_norm ▸ hr, hy_norm ▸ hr1⟩)
  have hA_cd : ContDiffAt ℝ 2 A y := hg_cd.comp y (contDiffAt_norm_of_ne hy0)
  have hB_cd : ContDiffAt ℝ 2 B y :=
    ((AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap p).contDiff (n := 2)).contDiffAt
  have hS_open : IsOpen {z : ℝ³ | 0 < ‖z‖ ∧ ‖z‖ ≠ 1} :=
    (isOpen_Ioi.sdiff isClosed_singleton).preimage continuous_norm
  have hU_ev : U =ᶠ[𝓝 y] fun z ↦ A z * B z := by
    filter_upwards [hS_open.mem_nhds ⟨hy_norm ▸ hr, hy_norm ▸ hr1⟩] with z hz
    have hz0 : z ≠ 0 := norm_pos_iff.mp hz.1
    rw [hU_eq z hz.1 hz.2 hz0]
    dsimp only [A, B, g]
    rw [hp_hom.eval_eq_norm_pow_mul_sphereEval hz0]
    have hinv : ‖z‖ ^ (-(n : ℝ)) * ‖z‖ ^ n = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hz.1, neg_add_cancel, Real.rpow_zero]
    calc f ‖z‖ * MvPolynomial.sphereEval p
          ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz0)⟩
        = (f ‖z‖ * (‖z‖ ^ (-(n : ℝ)) * ‖z‖ ^ n)) *
            MvPolynomial.sphereEval p
              ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hz0)⟩ := by
          rw [hinv, mul_one]
      _ = _ := by ring
  have hΔ_lhs : Δ U y = lam ^ 2 * (g r * B y) := by
    rw [hU_pde y hy_not, hU_ev.eq_of_nhds]; dsimp only [A]; rw [hy_norm]
  have hΔ_rhs : Δ U y = Δ (fun z ↦ A z * B z) y :=
    (InnerProductSpace.laplacian_congr_nhds hU_ev).eq_of_nhds
  have hΔB : Δ B y = 0 := by
    dsimp only [B]
    rw [MvPolynomial.laplacian_eval_euclidean]
    dsimp only
    rw [hp_lap, map_zero]
  have hΔA : Δ A y = deriv (deriv g) r + 2 * deriv g r / r := by
    dsimp only [A]
    rw [hg_cd.laplacian_comp_norm hy0, finrank_euclideanSpace_fin, hy_norm]
    norm_num
  have hgradA : ∇ A y = (deriv g r / r) • y := by
    have hg_cd_r : ContDiffAt ℝ 2 g r := hy_norm ▸ hg_cd
    have hdn : HasDerivAt g (deriv g r) ‖y‖ := by
      rw [hy_norm]; exact (hg_cd_r.differentiableAt (by norm_num)).hasDerivAt
    have hgn : HasGradientAt (fun z : ℝ³ ↦ ‖z‖) (r⁻¹ • y) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact (TauCeti.hasFDerivAt_norm_of_ne hy0).congr_fderiv (by ext w; simp [hy_norm])
    have hcomp := hdn.comp_hasGradientAt (g := fun z : ℝ³ ↦ ‖z‖) hgn
    change HasGradientAt A (deriv g r • (r⁻¹ • y)) y at hcomp
    rw [hcomp.gradient, smul_smul, div_eq_mul_inv]
  have hinnerAB : ⟪∇ A y, ∇ B y⟫_ℝ = (n : ℝ) * deriv g r / r * B y := by
    rw [hgradA, real_inner_smul_left, inner_self_grad_mvPoly_eval hp_hom y]
    change (deriv g r / r) * ((n : ℝ) * B y) = _
    ring
  have hBy_ne : B y ≠ 0 := by
    dsimp only [B]
    let w : S² := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy0)⟩
    have hw : w = refPole := by
      ext i; simp [w, y, hy_norm, inv_smul_smul₀ hr.ne']
    rw [hp_hom.eval_eq_norm_pow_mul_sphereEval hy0]
    change ‖y‖ ^ n * MvPolynomial.sphereEval p w ≠ 0
    rw [hy_norm, hw]
    exact mul_ne_zero (pow_ne_zero n hr.ne') hu₀
  have heq_mul := hΔ_lhs.symm.trans (hΔ_rhs.trans (hA_cd.laplacian_fun_mul hB_cd))
  rw [hΔB, mul_zero, zero_add, hΔA, hinnerAB] at heq_mul
  have hode_g : deriv (deriv g) r + (2 * (n : ℝ) + 2) / r * deriv g r = lam ^ 2 * g r := by
    have hdiff : (lam ^ 2 * g r - (deriv (deriv g) r + (2 * (n : ℝ) + 2) / r * deriv g r)) * B y =
        0 := by
      linear_combination heq_mul
    exact (eq_of_sub_eq_zero ((mul_eq_zero.mp hdiff).resolve_right hBy_ne)).symm
  exact radial_mul_rpow_ode_equiv n lam hr hr1 hf_cd hode_g

/-- Spherical Bessel ODE satisfied by `slRad n lam` on `(0, ∞) \ {1}`. -/
theorem sphericalBesselODE_slRad (n : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r ^ 2 * deriv (deriv (slRad n lam)) r + 2 * r * deriv (slRad n lam) r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * slRad n lam r = 0 := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole ≠ 0 := by
    rw [zonalPoly_refPole_val hpeq]; positivity
  exact sphericalBesselODE_of_unitPotential n lam (slRad n lam)
    (sphereSL lam 0 1 (fun y ↦ MvPolynomial.eval y p)) hp href
    ((contDiffOn_slRad n lam).of_le (by simp))
    (fun y hy0 hy1 hy ↦ by
      let u : S² := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)⟩
      have hy_eq : ‖y‖ • (u : ℝ³) = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
      conv_lhs => rw [← hy_eq, ← unitSL_def]
      exact unitSL_sphereEval_eq hp lam hy0.le hy1 u)
    (fun y hy ↦ laplacian_sphereSL lam 0 zero_le_one (continuous_mvPoly_eval p).continuousOn hy)
    hr hr1

/-- Spherical Bessel ODE satisfied by `dlRad n lam` on `(0, ∞) \ {1}`. -/
theorem sphericalBesselODE_dlRad (n : ℕ) (lam : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r ≠ 1) :
    r ^ 2 * deriv (deriv (dlRad n lam)) r + 2 * r * deriv (dlRad n lam) r -
      (lam ^ 2 * r ^ 2 + (n : ℝ) * ((n : ℝ) + 1)) * dlRad n lam r = 0 := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole ≠ 0 := by
    rw [zonalPoly_refPole_val hpeq]; positivity
  exact sphericalBesselODE_of_unitPotential n lam (dlRad n lam)
    (sphereDL lam 0 1 (fun y ↦ MvPolynomial.eval y p)) hp href
    ((contDiffOn_dlRad n lam).of_le (by simp))
    (fun y hy0 hy1 hy ↦ by
      let u : S² := ⟨‖y‖⁻¹ • y, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)⟩
      have hy_eq : ‖y‖ • (u : ℝ³) = y := smul_inv_smul₀ (norm_ne_zero_iff.mpr hy) y
      conv_lhs => rw [← hy_eq, ← unitDL_def]
      exact unitDL_sphereEval_eq hp lam hy0.le hy1 u)
    (fun y hy ↦ laplacian_sphereDL lam 0 zero_le_one (continuous_mvPoly_eval p).continuousOn hy)
    hr hr1

private lemma tendsto_smul_refPole_cocompact :
    Tendsto (fun r : ℝ ↦ r • (refPole : ℝ³)) atTop (Filter.cocompact ℝ³) := by
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.mp hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ³)
  filter_upwards [eventually_gt_atTop (max R 0)] with r hr
  apply hKs
  intro hrK
  have hrle := hR hrK
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
    Real.norm_of_nonneg ((le_max_right R 0).trans_lt hr).le,
    norm_eq_of_mem_sphere refPole, mul_one] at hrle
  linarith [lt_of_le_of_lt (le_max_left R 0) hr]

private lemma tendsto_slRad_atTop (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (slRad n lam) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole = 2 * (n : ℝ) + 1 := zonalPoly_refPole_val hpeq
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hU : Tendsto (fun r : ℝ ↦ (2 * (n : ℝ) + 1)⁻¹ *
      sphereSL lam 0 1 (fun y ↦ MvPolynomial.eval y p) (r • (refPole : ℝ³))) atTop (𝓝 0) := by
    simpa using ((tendsto_sphereSL_cocompact hlam 0 zero_le_one
      (continuous_mvPoly_eval p).continuousOn).comp tendsto_smul_refPole_cocompact).const_mul
        (2 * (n : ℝ) + 1)⁻¹
  refine hU.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have h1 := unitSL_sphereEval_eq hp lam (by linarith) hr.ne' refPole
  rw [unitSL_def] at h1
  rw [h1, href]
  field_simp [hne]

private lemma tendsto_dlRad_atTop (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (dlRad n lam) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpeq⟩ := exists_zonalPoly n
  have href : MvPolynomial.sphereEval p refPole = 2 * (n : ℝ) + 1 := zonalPoly_refPole_val hpeq
  have hne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hU : Tendsto (fun r : ℝ ↦ (2 * (n : ℝ) + 1)⁻¹ *
      sphereDL lam 0 1 (fun y ↦ MvPolynomial.eval y p) (r • (refPole : ℝ³))) atTop (𝓝 0) := by
    simpa using ((tendsto_sphereDL_cocompact hlam 0 zero_le_one
      (continuous_mvPoly_eval p).continuousOn).comp tendsto_smul_refPole_cocompact).const_mul
        (2 * (n : ℝ) + 1)⁻¹
  refine hU.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
  have h1 := unitDL_sphereEval_eq hp lam (by linarith) hr.ne' refPole
  rw [unitDL_def] at h1
  rw [h1, href]
  field_simp [hne]

private lemma elim_modSphBesselI_atTop (n : ℕ) {lam A B : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_lim : Tendsto f atTop (𝓝 0))
    (hf_eq : ∀ r > 1, f r = A * modSphBesselI n (lam * r) + B * modSphBesselK n (lam * r)) :
    A = 0 := by
  have hk_lim : Tendsto (fun r : ℝ ↦ B * modSphBesselK n (lam * r)) atTop (𝓝 0) := by
    simpa using ((tendsto_modSphBesselK_atTop n).comp
      (tendsto_id.const_mul_atTop hlam)).const_mul B
  have hAi_lim : Tendsto (fun r : ℝ ↦ A * modSphBesselI n (lam * r)) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun r : ℝ ↦ f r - B * modSphBesselK n (lam * r)) atTop (𝓝 0) := by
      simpa using hf_lim.sub hk_lim
    refine hdiff.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    linarith [hf_eq r hr]
  by_contra hA
  have hA_pos : 0 < |A| := abs_pos.mpr hA
  have hi_top : Tendsto (fun r : ℝ ↦ |A * modSphBesselI n (lam * r)|) atTop atTop := by
    have h1 := (tendsto_modSphBesselI_atTop n).comp (tendsto_id.const_mul_atTop hlam)
    refine (h1.const_mul_atTop hA_pos).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hk_pos : 0 < modSphBesselI n (lam * r) := modSphBesselI_pos n (mul_pos hlam hr)
    dsimp only [Function.comp_apply, id_eq]
    rw [abs_mul, abs_of_pos hk_pos]
  have hnorm0 : Tendsto (fun r : ℝ ↦ |A * modSphBesselI n (lam * r)|) atTop (𝓝 0) := by
    simpa using hAi_lim.abs
  exact not_tendsto_nhds_of_tendsto_atTop hi_top 0 hnorm0

private lemma elim_modSphBesselK_nhdsGT_zero (n : ℕ) {lam A B : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf_bdd : ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), |f r| ≤ C)
    (hf_eq : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      f r = A * modSphBesselI n (lam * r) + B * modSphBesselK n (lam * r)) :
    B = 0 := by
  obtain ⟨Cf, hCf⟩ := hf_bdd
  obtain ⟨CI, hCI⟩ := bdd_modSphBesselI_Ioo n
  set M : ℝ := Cf + |A| * CI
  set δ : ℝ := min (1 / 2) (1 / lam)
  have hδ : 0 < δ := lt_min (by norm_num) (one_div_pos.mpr hlam)
  have hBk_bdd : ∀ᶠ r in 𝓝[>] (0 : ℝ), |B * modSphBesselK n (lam * r)| ≤ M := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have hr12 : r ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    have hr1 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, by linarith [hr12.2]⟩
    have hlr1 : lam * r ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨mul_pos hlam hr.1, (mul_lt_mul_of_pos_left (hr.2.trans_le (min_le_right _ _)) hlam).trans_eq
        (mul_one_div_cancel hlam.ne')⟩
    have heq : B * modSphBesselK n (lam * r) = f r - A * modSphBesselI n (lam * r) := by
      linarith [hf_eq r hr1]
    calc |B * modSphBesselK n (lam * r)|
        = |f r - A * modSphBesselI n (lam * r)| := by rw [heq]
      _ ≤ |f r| + |A * modSphBesselI n (lam * r)| := abs_sub _ _
      _ = |f r| + |A| * |modSphBesselI n (lam * r)| := by rw [abs_mul]
      _ ≤ Cf + |A| * CI :=
          add_le_add (hCf r hr12) (mul_le_mul_of_nonneg_left (hCI _ hlr1) (abs_nonneg _))
  by_contra hB
  have hB_pos : 0 < |B| := abs_pos.mpr hB
  have hlim_zero : Tendsto (fun r : ℝ ↦ lam * r) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun r : ℝ ↦ lam * r) (𝓝[>] (0 : ℝ)) (𝓝 (lam * 0)) :=
        (continuous_const_mul lam).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [mul_zero] at h0
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r) using mul_pos hlam hr
  have hk_top : Tendsto (fun r : ℝ ↦ |B * modSphBesselK n (lam * r)|) (𝓝[>] (0 : ℝ)) atTop := by
    have h1 := (tendsto_modSphBesselK_nhdsGT_zero n).comp hlim_zero
    refine (h1.const_mul_atTop hB_pos).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hk_pos : 0 < modSphBesselK n (lam * r) := modSphBesselK_pos n (mul_pos hlam hr)
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos hk_pos]
  obtain ⟨r, hr1, hr2⟩ :=
    (Filter.Eventually.and (hk_top.eventually (eventually_gt_atTop M)) hBk_bdd).exists
  linarith

/-- Uniform bound `|P_m(t)| ≤ 1` for `t ∈ [-1, 1]`. -/
theorem legendre_abs_le_one (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.legendre m).eval t| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1, |(Polynomial.legendre m).eval s| ≤ 1 by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [Polynomial.legendre_eval_neg, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul] at hneg
  intro s hs
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  let P := Polynomial.legendre m
  let P' := Polynomial.derivative P
  let E : ℝ → ℝ := fun x ↦
    (1 - x ^ 2) * (P'.eval x) ^ 2 + (m : ℝ) * (m + 1) * (P.eval x) ^ 2
  have hderiv (x : ℝ) : HasDerivAt E (2 * x * (P'.eval x) ^ 2) x := by
    refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
      (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul
        ((P'.hasDerivAt x).pow 2)).add
      (((P.hasDerivAt x).pow 2).const_mul ((m : ℝ) * (m + 1)))).congr_deriv ?_
    have hode := congr_arg (Polynomial.eval x) (Polynomial.legendre_ode m)
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination 2 * P'.eval x * hode
  have hEs : E s ≤ E 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x).deriv, interior_Icc] at *; have := hx.1; positivity)
    hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hE1 : E 1 = (m : ℝ) * (m + 1) := by
    dsimp [E, P]; rw [Polynomial.legendre_eval_one]; ring
  have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
    mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  have hm_pos : (0 : ℝ) < (m : ℝ) * (m + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)) (by positivity)
  exact abs_le_one_iff_mul_self_le_one.mpr
    (by rw [← sq]; nlinarith [hEs, hE1, hterm, hm_pos])

private lemma bdd_slRad_Ioo (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), |slRad n lam r| ≤ C := by
  refine ⟨2 * Real.pi * (2 * (1 / (2 * Real.pi))), fun r hr ↦ ?_⟩
  rw [slRad_def, MvPolynomial.funkHeckeEigenvalue_def, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(Polynomial.legendre n).eval t * slRadialKernel lam r t‖ ≤ 1 * (1 / (2 * Real.pi)) := by
    intro t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc ht
    have hs : 1 / 2 ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := by
      have hid : 1 - 2 * r * t + r ^ 2 = (1 - r) ^ 2 + 2 * r * (1 - t) := by ring
      have h1r : (1 / 2 : ℝ) ^ 2 ≤ 1 - 2 * r * t + r ^ 2 := by
        nlinarith [hr.1, hr.2, ht'.2]
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := Real.sqrt_le_sqrt h1r
    have hexp : Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (1 - 2 * r * t + r ^ 2)])
    have hk_bd : |slRadialKernel lam r t| ≤ 1 / (2 * Real.pi) := by
      rw [slRadialKernel_def, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
      calc Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) /
              (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2))
          ≤ 1 / (4 * Real.pi * (1 / 2)) := by gcongr
        _ = 1 / (2 * Real.pi) := by field_simp [Real.pi_ne_zero]; norm_num
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (legendre_abs_le_one n ht') hk_bd (abs_nonneg _) zero_le_one
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs] at hint
  calc |∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * slRadialKernel lam r t|
      ≤ 1 * (1 / (2 * Real.pi)) * |(1 : ℝ) - -1| := hint
    _ = 2 * (1 / (2 * Real.pi)) := by norm_num; ring

private lemma bdd_dlRad_Ioo (n : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∃ C : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) (1 / 2), |dlRad n lam r| ≤ C := by
  refine ⟨2 * Real.pi * (2 * (3 / (4 * Real.pi) * (2 * lam + 4))), fun r hr ↦ ?_⟩
  rw [dlRad_def, MvPolynomial.funkHeckeEigenvalue_def, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t ∈ Set.uIoc (-1 : ℝ) 1,
      ‖(Polynomial.legendre n).eval t * dlRadialKernel lam r t‖ ≤
        1 * (3 / (4 * Real.pi) * (2 * lam + 4)) := by
    intro t ht
    have ht' : t ∈ Set.Icc (-1 : ℝ) 1 := by
      simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] using Set.uIoc_subset_uIcc ht
    have hq_ge : (1 / 2 : ℝ) ^ 2 ≤ 1 - 2 * r * t + r ^ 2 := by
      nlinarith [hr.1, hr.2, ht'.2]
    have hs : 1 / 2 ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := by
      calc (1 / 2 : ℝ) = Real.sqrt ((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (1 - 2 * r * t + r ^ 2) := Real.sqrt_le_sqrt hq_ge
    have hexp : Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg (1 - 2 * r * t + r ^ 2)])
    have hrt : |r * t - 1| ≤ 3 / 2 := by
      have h1 : |r * t| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos hr.1]
        exact (mul_le_mul hr.2.le (abs_le.mpr ht') (abs_nonneg t) (by norm_num)).trans_eq
          (by norm_num)
      exact (abs_sub (r * t) 1).trans (by rw [abs_one]; linarith)
    have hk_bd : |dlRadialKernel lam r t| ≤ 3 / (4 * Real.pi) * (2 * lam + 4) := by
      rw [dlRadialKernel_def, abs_mul, abs_div, abs_mul,
        abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < 4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)),
        abs_of_nonneg (add_nonneg (div_nonneg hlam (Real.sqrt_nonneg _)) (by positivity))]
      have hpart1 : Real.exp (-lam * Real.sqrt (1 - 2 * r * t + r ^ 2)) * |r * t - 1| /
          (4 * Real.pi * Real.sqrt (1 - 2 * r * t + r ^ 2)) ≤ 3 / (4 * Real.pi) := by
        calc _ ≤ (1 * (3 / 2)) / (4 * Real.pi * (1 / 2)) := by gcongr
          _ = 3 / (4 * Real.pi) := by field_simp [Real.pi_ne_zero]
      have hpart2 : lam / Real.sqrt (1 - 2 * r * t + r ^ 2) + 1 / (1 - 2 * r * t + r ^ 2) ≤
          2 * lam + 4 := by
        calc _ ≤ lam / (1 / 2) + 1 / (1 / 2 : ℝ) ^ 2 := by gcongr
          _ = 2 * lam + 4 := by ring
      exact mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (legendre_abs_le_one n ht') hk_bd (abs_nonneg _) zero_le_one
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const hle
  rw [Real.norm_eq_abs] at hint
  calc |∫ t in (-1 : ℝ)..1, (Polynomial.legendre n).eval t * dlRadialKernel lam r t|
      ≤ 1 * (3 / (4 * Real.pi) * (2 * lam + 4)) * |(1 : ℝ) - -1| := hint
    _ = 2 * (3 / (4 * Real.pi) * (2 * lam + 4)) := by norm_num; ring

/-- Exterior radial representation of `slRad n lam` for `r > 1` (`Appendix.tex:30`). -/
theorem exists_const_slRad_outer (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ a_o : ℝ, ∀ r > 1, slRad n lam r = a_o * modSphBesselK n (lam * r) := by
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ zero_lt_one.trans hr
  have hcd : ContDiffOn ℝ 2 (slRad n lam) (Set.Ioi 1) :=
    ((contDiffOn_slRad n lam).of_le (by simp)).mono fun r hr ↦ ⟨zero_lt_one.trans hr, hr.ne'⟩
  obtain ⟨A, B, hAB⟩ := eq_linear_comb_of_sphericalBesselODE n hlam isOpen_Ioi isPreconnected_Ioi
    hsub hcd fun r hr ↦ sphericalBesselODE_slRad n lam (zero_lt_one.trans hr) hr.ne'
  have hA0 : A = 0 := elim_modSphBesselI_atTop n hlam (tendsto_slRad_atTop n hlam.le) hAB
  refine ⟨B, fun r hr ↦ ?_⟩
  simpa [hA0] using hAB r hr

/-- Interior radial representation of `slRad n lam` for `0 < r < 1` (`Appendix.tex:31`). -/
theorem exists_const_slRad_inner (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ a_i : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, slRad n lam r = a_i * modSphBesselI n (lam * r) := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  have hcd : ContDiffOn ℝ 2 (slRad n lam) (Set.Ioo 0 1) :=
    ((contDiffOn_slRad n lam).of_le (by simp)).mono fun _ hr ↦ ⟨hr.1, hr.2.ne⟩
  obtain ⟨A, B, hAB⟩ := eq_linear_comb_of_sphericalBesselODE n hlam isOpen_Ioo isPreconnected_Ioo
    hsub hcd fun r hr ↦ sphericalBesselODE_slRad n lam hr.1 hr.2.ne
  have hB0 : B = 0 := elim_modSphBesselK_nhdsGT_zero n hlam (bdd_slRad_Ioo n hlam.le) hAB
  refine ⟨A, fun r hr ↦ ?_⟩
  simpa [hB0] using hAB r hr

/-- Exterior radial representation of `dlRad n lam` for `r > 1` (`Appendix.tex:87`). -/
theorem exists_const_dlRad_outer (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ a_o : ℝ, ∀ r > 1, dlRad n lam r = a_o * modSphBesselK n (lam * r) := by
  have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ zero_lt_one.trans hr
  have hcd : ContDiffOn ℝ 2 (dlRad n lam) (Set.Ioi 1) :=
    ((contDiffOn_dlRad n lam).of_le (by simp)).mono fun r hr ↦ ⟨zero_lt_one.trans hr, hr.ne'⟩
  obtain ⟨A, B, hAB⟩ := eq_linear_comb_of_sphericalBesselODE n hlam isOpen_Ioi isPreconnected_Ioi
    hsub hcd fun r hr ↦ sphericalBesselODE_dlRad n lam (zero_lt_one.trans hr) hr.ne'
  have hA0 : A = 0 := elim_modSphBesselI_atTop n hlam (tendsto_dlRad_atTop n hlam.le) hAB
  refine ⟨B, fun r hr ↦ ?_⟩
  simpa [hA0] using hAB r hr

/-- Interior radial representation of `dlRad n lam` for `0 < r < 1` (`Appendix.tex:88`). -/
theorem exists_const_dlRad_inner (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    ∃ a_i : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1, dlRad n lam r = a_i * modSphBesselI n (lam * r) := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hr.1
  have hcd : ContDiffOn ℝ 2 (dlRad n lam) (Set.Ioo 0 1) :=
    ((contDiffOn_dlRad n lam).of_le (by simp)).mono fun _ hr ↦ ⟨hr.1, hr.2.ne⟩
  obtain ⟨A, B, hAB⟩ := eq_linear_comb_of_sphericalBesselODE n hlam isOpen_Ioo isPreconnected_Ioo
    hsub hcd fun r hr ↦ sphericalBesselODE_dlRad n lam hr.1 hr.2.ne
  have hB0 : B = 0 := elim_modSphBesselK_nhdsGT_zero n hlam (bdd_dlRad_Ioo n hlam.le) hAB
  refine ⟨A, fun r hr ↦ ?_⟩
  simpa [hB0] using hAB r hr

end RadialBessel

end Papers.arxiv_2104_14068

end
