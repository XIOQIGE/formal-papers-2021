module

public import Papers.arxiv_2106_11224.CoupledParabolicISS

import PaperLib.Analysis.PDE.SemilinearParabolicODE.Witnesses
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Subsection 5.1 Specific Example: Simultaneous Instability and Dwell-Time ISS

Formalization of Subsection 5.1 (`ISS-2.tex:1193--1222`) of Dashkovskiy and Slynko
(`arXiv:2106.11224v1`), verifying that the coupled parabolic--ODE impulsive system with parameters
$a = 1$, $l = \pi$, $c = 0.5$, $D(z) = 0.05 z$, $B(z) = 0.05 z(\pi - z)$, $\alpha(z) = 1$,
$\beta(z) = 0$, $\gamma(z) = 0.05$, $\delta = 0.25$, and $\Phi(s) = -s^3$:

1. Satisfies all hypotheses of Proposition 3 (case (b)) on every dwell-time window
   $[\theta_1, \theta_2] \subseteq [0.02, 1.08]$ (`exampleCoupledSystem_proposition3`,
   `exampleCoupledSystem_dwellTime_ISS`).
2. Has unforced continuous dynamics whose state norm diverges to $+\infty$ as $t \to +\infty$
   from $(0, 1)$ (`exampleCoupledSystem_continuous_unstable`).
3. Has unforced discrete jump operator preserving the first Dirichlet eigenmode $(\varphi_1, 0)$
   with eigenvalue $1$, so the discrete dynamics is not asymptotically stable
   (`exampleCoupledSystem_discrete_unstable`), while its spectral radius equals $1$ rather than
   exceeding $1$ (`exampleCoupledSystem_discrete_spectral_radius_one`).

## Main declarations

* `exampleCoupledSystem_D_norm_sq`, `exampleCoupledSystem_B_norm_sq`,
  `exampleCoupledSystem_gamma_norm_sq`, `exampleCoupledSystem_vartheta_eq`: exact norm and
  parameter identities for `exampleCoupledSystem`.
* `exampleCoupledSystem_params_pos`, `exampleCoupledSystem_dwellTime_window`: rigorous bounds on
  `varthetaParam`, `matA0MaxEig`, `matB0MaxEig`, `sigmaParam`, eigenvector signs, and the
  dwell-time interval `[1 / 50, 27 / 25]`.
* `exampleCoupledSystem_proposition3`, `exampleCoupledSystem_dwellTime_ISS`: dwell-time ISS
  verification for `exampleCoupledSystem`.
* `exampleCoupledSystem_continuous_unstable`, `exampleCoupledSystem_discrete_unstable`,
  `exampleCoupledSystem_discrete_spectral_radius_one`: simultaneous instability of both unforced
  continuous and discrete subsystems, and refutation of $r_\sigma(\mathcal{B}) > 1$.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Subsection 5.1,
  lines 1193--1222):
  * Norm & parameter bounds (`ISS-2.tex:1196--1214`): `exampleCoupledSystem_D_norm_sq`,
    `exampleCoupledSystem_B_norm_sq`, `exampleCoupledSystem_gamma_norm_sq`,
    `exampleCoupledSystem_vartheta_eq`, `exampleCoupledSystem_params_pos`,
    `exampleCoupledSystem_dwellTime_window`.
  * Dwell-time ISS (`ISS-2.tex:1215--1220`): `exampleCoupledSystem_proposition3`,
    `exampleCoupledSystem_dwellTime_ISS`.
  * Continuous & discrete instability (`ISS-2.tex:1221`):
    `exampleCoupledSystem_continuous_unstable`, `exampleCoupledSystem_discrete_unstable`,
    `exampleCoupledSystem_discrete_spectral_radius_one`.

## Formalization notes

* In Subsection 5.1 (`ISS-2.tex:1221`, `arXiv:2106.11224v1`), the paper notes that the spectral
  radius of the linear jump operator is larger than `1`; in fact, for `\alpha(z) \equiv 1` and
  `\beta(z) \equiv 0`, `\mathcal{B}(x, y) = (x, 0.05 \int_0^\pi x(z)\,dz + 0.25 y)` has
  eigenvalue `1` and uniformly bounded orbits (spectral radius equal to `1` rather than `> 1`,
  still failing asymptotic stability; see `exampleCoupledSystem_discrete_unstable`,
  `exampleCoupledSystem_discrete_spectral_radius_one`, and `Papers/arxiv_2106_11224/README.md`
  (`## Formalization Notes`)).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter Matrix MeasureTheory Metric Set SemilinearParabolicODE TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology
open intervalIntegral

section Subsection5_1

private abbrev exS := exampleCoupledSystem
private lemma ex_a : exS.a = 1 := rfl
private lemma ex_c : exS.c = 0.5 := rfl
private lemma ex_α (z : ℝ) : exS.α z = 1 := rfl
private lemma ex_β : exS.β = 0 := rfl
private lemma ex_δ : exS.δ = 0.25 := rfl
private lemma symMat2_00 (p q r : ℝ) : symMat2 p q r 0 0 = p := rfl
private lemma symMat2_01 (p q r : ℝ) : symMat2 p q r 0 1 = q := rfl
private lemma symMat2_11 (p q r : ℝ) : symMat2 p q r 1 1 = r := rfl
private lemma symMat2MaxEig_eq (p q r : ℝ) :
    symMat2MaxEig p q r = (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2 := rfl
private lemma matA0MaxEig_eq {l : ℝ} (P : CoupledParabolicSystem l) :
    matA0MaxEig P = symMat2MaxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) := rfl

private lemma memLp_of_continuousOn_Icc' {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    MemLp f 2 (volume.restrict (Ioo 0 l)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

private lemma l2Norm_toLp_sq {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    ‖(MemLp.toLp f (memLp_of_continuousOn_Icc' hf) : Lp ℝ 2 (volume.restrict (Ioo 0 l)))‖ ^ 2 =
      ∫ z in (0 : ℝ)..l, f z ^ 2 := by
  rw [l2NormIoo_toLp hl (memLp_of_continuousOn_Icc' hf), l2NormIoo_sq hl]

/-- Exact squared $L^2(0, \pi)$ norm of $D(z) = 0.05 z$ in Subsection 5.1. -/
theorem exampleCoupledSystem_D_norm_sq : ‖exampleCoupledSystem.D‖ ^ 2 = Real.pi ^ 3 / 1200 := by
  have hc : ContinuousOn (fun z : ℝ ↦ (0.05 : ℝ) * z) (Icc 0 Real.pi) :=
    (continuous_const.mul continuous_id).continuousOn
  rw [show exS.D = MemLp.toLp (fun z : ℝ ↦ (0.05 : ℝ) * z) (memLp_of_continuousOn_Icc' hc) from rfl,
    l2Norm_toLp_sq Real.pi_pos hc,
    show (fun z : ℝ ↦ ((0.05 : ℝ) * z) ^ 2) = fun z ↦ (1 / 400 : ℝ) * z ^ 2 by ext z; ring,
    intervalIntegral.integral_const_mul, integral_pow]; norm_num; ring

/-- Exact squared $H_0^1(0, \pi)$ norm of $B(z) = 0.05 z(\pi - z)$ in Subsection 5.1. -/
theorem exampleCoupledSystem_B_norm_sq : ‖exampleCoupledSystem.B‖ ^ 2 = Real.pi ^ 3 / 1200 := by
  rw [norm_dirichletH10Space_sq_eq_integral Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  have hspec := (ofContDiffOnDirichletH10 Real.pi_pos
    ((contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).contDiffOn :
      ContDiffOn ℝ 1 (fun z : ℝ ↦ 0.05 * (z * (Real.pi - z))) (Icc 0 Real.pi))
    (by simp) (by simp)).choose_spec
  have hae : (fun z ↦ (W1p.gradient (exS.B.toW1p0 : W1p volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ 2) :
      ℝ → ℝ) z ^ 2) =ᵐ[volume.restrict (Ioo 0 Real.pi)]
      fun z ↦ (1 / 400 : ℝ) * Real.pi ^ 2 - (1 / 100 : ℝ) * Real.pi * z +
        (1 / 100 : ℝ) * z ^ 2 := by
    filter_upwards [hspec.2.1] with z hz
    have hd : HasDerivAt (fun r : ℝ ↦ 0.05 * (r * (Real.pi - r))) (0.05 * (Real.pi - 2 * z)) z := by
      convert ((hasDerivAt_id' z).mul ((hasDerivAt_const z Real.pi).sub
        (hasDerivAt_id' z))).const_mul 0.05 using 1; dsimp only [Pi.sub_apply]; ring
    exact (congrArg (· ^ 2) hz).trans (by rw [show (fun x : ℝ ↦ 0.05 * (id x * (Real.pi - id x))) =
      fun r : ℝ ↦ 0.05 * (r * (Real.pi - r)) from rfl, hd.deriv]; ring)
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦
      (1 / 400 : ℝ) * Real.pi ^ 2 * r - (1 / 200 : ℝ) * Real.pi * r ^ 2 + (1 / 300 : ℝ) * r ^ 3)
      (fun t _ ↦ by
        convert (((hasDerivAt_id' t).const_mul ((1 / 400 : ℝ) * Real.pi ^ 2)).sub
          (((hasDerivAt_id' t).pow 2).const_mul ((1 / 200 : ℝ) * Real.pi))).add
          (((hasDerivAt_id' t).pow 3).const_mul (1 / 300 : ℝ)) using 1; ring)
      (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)]; ring

/-- Exact squared $L^2(0, \pi)$ norm of $\gamma(z) = 0.05$ in Subsection 5.1. -/
theorem exampleCoupledSystem_gamma_norm_sq : ‖exampleCoupledSystem.γ‖ ^ 2 = Real.pi / 400 := by
  rw [show exS.γ = MemLp.toLp (fun _ : ℝ ↦ (0.05 : ℝ))
      (memLp_of_continuousOn_Icc' continuous_const.continuousOn) from rfl,
    l2Norm_toLp_sq Real.pi_pos continuous_const.continuousOn, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]; ring

private lemma exampleCoupledSystem_BD_sq :
    (‖exS.B‖ + (Real.pi / Real.pi) * ‖exS.D‖) ^ 2 = Real.pi ^ 3 / 300 := by
  have hD : ‖exS.D‖ = Real.sqrt (Real.pi ^ 3 / 1200) := by
    rw [← exampleCoupledSystem_D_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hB : ‖exS.B‖ = Real.sqrt (Real.pi ^ 3 / 1200) := by
    rw [← exampleCoupledSystem_B_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [div_self Real.pi_ne_zero, one_mul, hD, hB,
    show (Real.sqrt (Real.pi ^ 3 / 1200) + Real.sqrt (Real.pi ^ 3 / 1200)) ^ 2 =
      4 * Real.sqrt (Real.pi ^ 3 / 1200) ^ 2 by ring, Real.sq_sqrt (by positivity)]; ring

/-- Exact closed form $\vartheta = \frac{3}{4} - \sqrt{\pi^3 / 300}$ in Subsection 5.1. -/
theorem exampleCoupledSystem_vartheta_eq :
    varthetaParam exampleCoupledSystem = 3 / 4 - Real.sqrt (Real.pi ^ 3 / 300) := by
  have hsq : (‖exS.B‖ + ‖exS.D‖) ^ 2 = Real.sqrt (Real.pi ^ 3 / 300) ^ 2 := by
    have hbd := exampleCoupledSystem_BD_sq
    rw [div_self Real.pi_ne_zero, one_mul] at hbd
    rw [hbd, Real.sq_sqrt (by positivity)]
  have hsum := (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg (Real.pi ^ 3 / 300))).mp hsq
  rw [varthetaParam_def, ex_a, ex_c, div_self Real.pi_ne_zero, one_mul,
    show Real.pi ^ 2 * (1 : ℝ) ^ 2 / Real.pi ^ 2 = 1 by field_simp [Real.pi_ne_zero]]
  change 1 - ‖exS.B‖ - ‖exS.D‖ - 0.5 ^ 2 = _; linarith

private lemma exampleCoupledSystem_alpha_sup : supNormIcc Real.pi exS.α = 1 := by
  rw [supNormIcc_def]
  rw [show ((fun z : ℝ ↦ |exS.α z|) '' Icc 0 Real.pi) = {1} from Set.ext fun x ↦
    ⟨fun ⟨_, _, h⟩ ↦ h ▸ by simp [ex_α],
      fun h ↦ ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, h ▸ by simp [ex_α]⟩⟩, csSup_singleton]

/-- Positivity of $\vartheta$ and eigenvector cone signs for $A_0$ and $B_0$ in Subsection 5.1. -/
theorem exampleCoupledSystem_params_pos :
    5 / 12 < varthetaParam exampleCoupledSystem ∧
    0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * exampleCoupledSystem.a ^ 2 / Real.pi ^ 2)
      (‖exampleCoupledSystem.B‖ + (Real.pi / Real.pi) * ‖exampleCoupledSystem.D‖)
      (2 * exampleCoupledSystem.c ^ 2) ∧
    symMat2EigvecSign (matB0 exampleCoupledSystem 0 0) (matB0 exampleCoupledSystem 0 1)
      (matB0 exampleCoupledSystem 1 1) < 0 := by
  have hpi_lt := Real.pi_lt_d4; have hsq_lt : Real.sqrt (Real.pi ^ 3 / 300) < 1 / 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [Real.pi_pos, sq_nonneg Real.pi])
  refine ⟨by rw [exampleCoupledSystem_vartheta_eq]; linarith,
    symMat2EigvecSign_pos_of_lt (by positivity)
      (by rw [ex_a, ex_c]; field_simp [Real.pi_ne_zero]; norm_num), ?_⟩
  have ha2 : 0 ≤ supNormIcc Real.pi (fun z ↦ exS.α z *
      iteratedDerivWithin 2 exS.α (Icc 0 Real.pi) z) :=
    supNormIcc_nonneg Real.pi_pos ((exS.hα.of_le one_le_two).continuousOn.mul
      (exS.hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc Real.pi_pos)))
  have hb11 : 1 ≤ matB0 exS 0 0 := by
    rw [matB0_00_def, exampleCoupledSystem_alpha_sup, div_self Real.pi_ne_zero]
    nlinarith [sq_nonneg ‖exS.γ‖]
  have hb22 : matB0 exS 1 1 = 1 / 16 := by
    rw [matB0_11_def, ex_δ, ex_β, norm_zero]; norm_num
  exact symMat2EigvecSign_neg_of_gt (matB0_entries_nonneg exS).2.1 (by linarith)

private lemma log_le_cubic_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x ^ 3 - 1) / 3 - 3 * (x ^ 2 - 1) / 2 + 3 * (x - 1) := by
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc 1 x) :=
    continuousOn_id.inv₀ fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < t).ne'
  have hle : ∫ t in (1 : ℝ)..x, t⁻¹ ≤ ∫ t in (1 : ℝ)..x, (t ^ 2 - 3 * t + 3) :=
    intervalIntegral.integral_mono_on hx (hinv_cont.intervalIntegrable_of_Icc hx)
      (Continuous.intervalIntegrable (by fun_prop) 1 x) fun t ht ↦ by
        rw [inv_eq_one_div, div_le_iff₀ (zero_lt_one.trans_le ht.1)]
        nlinarith [pow_nonneg (sub_nonneg.mpr ht.1) 3]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r : ℝ ↦
    r ^ 3 / 3 - 3 * r ^ 2 / 2 + 3 * r) (fun t _ ↦ by
      convert ((((hasDerivAt_id' t).pow 3).div_const 3).sub
        ((((hasDerivAt_id' t).pow 2).const_mul 3).div_const 2)).add
        ((hasDerivAt_id' t).const_mul 3) using 1)
    (Continuous.intervalIntegrable (by fun_prop) 1 x)
  have hftc' : ∫ t in (1 : ℝ)..x, (t ^ 2 - 3 * t + 3) =
      x ^ 3 / 3 - 3 * x ^ 2 / 2 + 3 * x - (1 ^ 3 / 3 - 3 * 1 ^ 2 / 2 + 3 * 1) := by
    convert hftc using 2; ext t; ring
  rw [← div_one x, ← integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hx), div_one]
  linarith

/-- Rigorous dwell-time window verification for Subsection 5.1 (`ISS-2.tex:1218`): any
`[θ₁, θ₂] ⊆ [1 / 50, 27 / 25]` (`[0.02, 1.08]`) satisfies the strict inequalities of
Proposition 3(b). -/
theorem exampleCoupledSystem_dwellTime_window :
    (varthetaParam exampleCoupledSystem)⁻¹ * Real.log (matB0MaxEig exampleCoupledSystem) <
      1 / 50 ∧
    (27 / 25 : ℝ) <
      (matA0MaxEig exampleCoupledSystem)⁻¹ * Real.log (2 / sigmaParam exampleCoupledSystem) ∧
    0 < matA0MaxEig exampleCoupledSystem ∧ 0 < sigmaParam exampleCoupledSystem ∧
    0 < matB0MaxEig exampleCoupledSystem := by
  have hpi_lt := Real.pi_lt_d4; have hϑ_lb : (0.4284 : ℝ) < varthetaParam exS := by
    have hsq := (Real.sqrt_lt' (by norm_num)).mpr
      (by nlinarith [Real.pi_pos, sq_nonneg Real.pi] : Real.pi ^ 3 / 300 < (0.3216 : ℝ) ^ 2)
    rw [exampleCoupledSystem_vartheta_eq]; linarith
  have hd2α : ∀ z : ℝ, iteratedDerivWithin 2 exS.α (Icc 0 Real.pi) z = 0 := fun z ↦ by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      show derivWithin exS.α (Icc 0 Real.pi) = Function.const ℝ (0 : ℝ) from funext fun _ ↦ by
        rw [show exS.α = Function.const ℝ (1 : ℝ) from rfl, derivWithin_const]; rfl,
      derivWithin_const]; rfl
  have ha2_sup : supNormIcc Real.pi (fun z ↦ exS.α z *
      iteratedDerivWithin 2 exS.α (Icc 0 Real.pi) z) = 0 := by
    rw [supNormIcc_def]
    rw [show ((fun z : ℝ ↦ |exS.α z * iteratedDerivWithin 2 exS.α (Icc 0 Real.pi) z|) ''
        Icc 0 Real.pi) = {0} from Set.ext fun x ↦
      ⟨fun ⟨z, _, h⟩ ↦ by dsimp only at h; rw [← h, hd2α z, mul_zero, abs_zero]; rfl,
       fun h ↦ ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by dsimp only; rw [hd2α 0, mul_zero, abs_zero, h]⟩⟩,
      csSup_singleton]
  have hb11_eq : matB0 exS 0 0 = 1 + Real.pi / 400 := by
    rw [matB0_00_def, exampleCoupledSystem_alpha_sup, ha2_sup,
      exampleCoupledSystem_gamma_norm_sq, div_self Real.pi_ne_zero]; ring
  have hb22_eq : matB0 exS 1 1 = 1 / 16 := by
    rw [matB0_11_def, ex_δ, ex_β, norm_zero]; norm_num
  have hb12_sq : matB0 exS 0 1 ^ 2 = Real.pi / 6400 := by
    let dβ := (W1p.gradient (exS.β.toW1p0 : W1p volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ 2) : ℝ → ℝ)
    have hdβ0 : dβ =ᵐ[volume.restrict (Ioo 0 Real.pi)] fun _ ↦ 0 := by
      have hg0 : W1p.gradient (exS.β.toW1p0 : W1p volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ 2) = 0 := by
        rw [← W1p.gradientL_apply, show (exS.β.toW1p0 :
          W1p volume ⟨Ioo 0 Real.pi, isOpen_Ioo⟩ 2) = 0 by rw [ex_β]; rfl, map_zero]
      dsimp [dβ]; rw [hg0]; exact Lp.coeFn_zero _ _ _
    have h1 : l2NormIoo Real.pi (fun z ↦ exS.α z * dβ z) = 0 := by
      rw [l2NormIoo_def, intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_congr_ae (hdβ0.mono fun z hz ↦
          show (exS.α z * dβ z) ^ 2 = (0 : ℝ) by simp [hz]),
        MeasureTheory.integral_zero, Real.sqrt_zero]
    have h2 : l2NormIoo Real.pi (fun z ↦
        derivWithin exS.α (Icc 0 Real.pi) z * dβ z + exS.γ z * exS.δ) =
        l2NormIoo Real.pi (fun z ↦ exS.γ z * 0.25) := by
      rw [l2NormIoo_def, l2NormIoo_def]; congr 1
      rw [intervalIntegral.integral_of_le Real.pi_pos.le,
        intervalIntegral.integral_of_le Real.pi_pos.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (hdβ0.mono fun z hz ↦ by
        change (derivWithin exS.α (Icc 0 Real.pi) z * dβ z + exS.γ z * exS.δ) ^ 2 =
          (exS.γ z * 0.25) ^ 2; rw [hz, mul_zero, zero_add, ex_δ])
    rw [show matB0 exS 0 1 = l2NormIoo Real.pi (fun z ↦ exS.γ z * 0.25) by
        rw [matB0_01_def, div_self Real.pi_ne_zero, mul_one, h1, add_zero]; exact h2,
      l2NormIoo_sq Real.pi_pos,
      show (fun z ↦ ((exS.γ z : ℝ) * 0.25) ^ 2) = fun z ↦ (1 / 16 : ℝ) * (exS.γ z : ℝ) ^ 2 by
        ext z; ring,
      intervalIntegral.integral_const_mul, ← l2NormIoo_sq Real.pi_pos,
      l2NormIoo_lp Real.pi_pos, exampleCoupledSystem_gamma_norm_sq]; ring
  have hB0_ub : matB0MaxEig exS < 1.008377 := by
    have hdiscr := (Real.sqrt_lt' (by norm_num)).mpr (by rw [hb11_eq, hb22_eq, hb12_sq]; nlinarith :
      (matB0 exS 0 0 - matB0 exS 1 1) ^ 2 + 4 * matB0 exS 0 1 ^ 2 < (0.9464 : ℝ) ^ 2)
    rw [hb11_eq, hb22_eq] at hdiscr
    rw [matB0MaxEig_def, symMat2MaxEig_eq, hb11_eq, hb22_eq]; linarith
  have hB0_pos : 0 < matB0MaxEig exS := lt_of_lt_of_le zero_lt_one (by
    have hq := symMat2_quad_le_maxEig (matB0 exS 0 0) (matB0 exS 0 1) (matB0 exS 1 1) 1 0
    rw [← matB0MaxEig_def, hb11_eq] at hq; nlinarith [Real.pi_pos])
  have h1 : (varthetaParam exS)⁻¹ * Real.log (matB0MaxEig exS) < 1 / 50 := by
    have hlog_ub := (Real.log_le_sub_one_of_pos hB0_pos).trans_lt (by linarith :
      matB0MaxEig exS - 1 < 0.008377)
    rw [inv_mul_lt_iff₀ (by linarith)]
    rcases le_total 0 (Real.log (matB0MaxEig exS)) with hln | hln <;> nlinarith [hϑ_lb]
  have hσ_gt : 1 < sigmaParam exS := by
    rw [sigmaParam_def, hb11_eq, hb22_eq]
    linarith [Real.pi_pos, (matB0_entries_nonneg exS).2.1]
  have hb12_ub : matB0 exS 0 1 < 0.02216 :=
    (sq_lt_sq₀ (matB0_entries_nonneg exS).2.1 (by norm_num)).mp (by rw [hb12_sq]; nlinarith)
  have hσ_ub : sigmaParam exS < 1.1147 := by
    rw [sigmaParam_def, hb11_eq, hb22_eq]; linarith
  have hA0_pos : 0 < matA0MaxEig exS := by
    have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * exS.a ^ 2 / Real.pi ^ 2)
      (‖exS.B‖ + (Real.pi / Real.pi) * ‖exS.D‖) (2 * exS.c ^ 2) 0 1
    rw [← matA0MaxEig_eq, ex_c] at hq; norm_num at hq; linarith
  have hA0_ub : matA0MaxEig exS < 0.540685 := by
    have hpi_c : -2 * Real.pi ^ 2 * (1 : ℝ) ^ 2 / Real.pi ^ 2 = -2 := by
      field_simp [Real.pi_ne_zero]
    have hdiscr : Real.sqrt ((-2 * Real.pi ^ 2 * exS.a ^ 2 / Real.pi ^ 2 - 2 * exS.c ^ 2) ^ 2 +
        4 * (‖exS.B‖ + (Real.pi / Real.pi) * ‖exS.D‖) ^ 2) < 2.58137 := by
      refine (Real.sqrt_lt' (by norm_num)).mpr ?_
      rw [exampleCoupledSystem_BD_sq, ex_a, ex_c, hpi_c]; nlinarith [Real.pi_pos, sq_nonneg Real.pi]
    rw [ex_a, ex_c, hpi_c] at hdiscr
    rw [matA0MaxEig_eq, symMat2MaxEig_eq, ex_a, ex_c, hpi_c]; linarith
  have h2 : (27 / 25 : ℝ) < (matA0MaxEig exS)⁻¹ * Real.log (2 / sigmaParam exS) := by
    have hlog_σ : Real.log (sigmaParam exS) < 0.10863 := by
      have hcub := log_le_cubic_of_one_le hσ_gt.le; set u := sigmaParam exS - 1
      have hu0 : 0 < u := sub_pos.mpr hσ_gt; have hu1 : u < 0.1147 := by dsimp [u]; linarith
      have hfac : (0.1147 - (0.1147 : ℝ) ^ 2 / 2 + 0.1147 ^ 3 / 3) -
          (u - u ^ 2 / 2 + u ^ 3 / 3) =
          (0.1147 - u) * (1 - (0.1147 + u) / 2 + (0.1147 ^ 2 + 0.1147 * u + u ^ 2) / 3) := by
        ring
      have hmono : u - u ^ 2 / 2 + u ^ 3 / 3 ≤
          0.1147 - (0.1147 : ℝ) ^ 2 / 2 + 0.1147 ^ 3 / 3 := by
        linarith [mul_nonneg (sub_nonneg.mpr hu1.le)
          (by nlinarith : 0 ≤ 1 - (0.1147 + u) / 2 + (0.1147 ^ 2 + 0.1147 * u + u ^ 2) / 3)]
      linarith [show (sigmaParam exS ^ 3 - 1) / 3 - 3 * (sigmaParam exS ^ 2 - 1) / 2 +
        3 * (sigmaParam exS - 1) = u - u ^ 2 / 2 + u ^ 3 / 3 by dsimp [u]; ring]
    have hlog2 := Real.log_two_gt_d9
    rw [lt_inv_mul_iff₀ hA0_pos, Real.log_div two_ne_zero (by linarith)]; nlinarith
  exact ⟨h1, h2, hA0_pos, by linarith, hB0_pos⟩

/-- Verification that `exampleCoupledSystem` satisfies all hypotheses of `proposition3` (case (b))
on any dwell-time interval `[θ₁, θ₂] ⊆ [1 / 50, 27 / 25]`, in particular `[0.02, 1.08]`. -/
theorem exampleCoupledSystem_proposition3 {θ₁ θ₂ : ℝ} (hθ₁ : 1 / 50 ≤ θ₁) (hθ₂ : θ₂ ≤ 27 / 25)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂) :
    IsImpulsiveISS (coupledImpulsiveTraj exampleCoupledSystem τ) := by
  obtain ⟨_, hA0_sign, hB0_sign⟩ := exampleCoupledSystem_params_pos
  obtain ⟨h1, h2, _, _, _⟩ := exampleCoupledSystem_dwellTime_window
  exact proposition3 exS hτ hdwell (by linarith [exampleCoupledSystem_params_pos.1])
    hA0_sign (Or.inr ⟨hB0_sign, h1.trans_le hθ₁, hθ₂.trans_lt h2⟩)

/-- Subsection 5.1 dwell-time ISS theorem (`ISS-2.tex:1218`): for every impulsive schedule `τ`
satisfying `0.02 ≤ τ_{k+1} - τ_k ≤ 1.08`, `coupledImpulsiveTraj exampleCoupledSystem τ` is
input-to-state stable. -/
theorem exampleCoupledSystem_dwellTime_ISS {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, (1 / 50 : ℝ) ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ 27 / 25) :
    IsImpulsiveISS (coupledImpulsiveTraj exampleCoupledSystem τ) :=
  exampleCoupledSystem_proposition3 le_rfl le_rfl hτ hdwell

/-- Unforced continuous instability (`d₁ = 0`, `ISS-2.tex:1221`): starting from `(0, 1)`,
`‖coupledFlow exampleCoupledSystem t 0 z₀ 0‖` diverges to `+∞` as `t → +∞`. -/
theorem exampleCoupledSystem_continuous_unstable :
    let z₀ : CoupledState Real.pi := WithLp.toLp 2 (0, 1)
    z₀ ≠ 0 ∧ Tendsto (fun t ↦ ‖coupledFlow exampleCoupledSystem t 0 z₀ 0‖) atTop atTop := by
  dsimp only; set z₀ : CoupledState Real.pi := WithLp.toLp 2 (0, 1)
  refine ⟨fun h0 ↦ by
    have h2 := congrArg (fun u : CoupledState Real.pi ↦ u.ofLp.2) h0; norm_num [z₀] at h2, ?_⟩
  set x : ℝ → DirichletH10Space Real.pi := fun t ↦ (coupledFlow exS t 0 z₀ 0).ofLp.1
  set y : ℝ → ℝ := fun t ↦ (coupledFlow exS t 0 z₀ 0).ofLp.2
  have hsol := coupledFlow_isSol exS 0 z₀ 0
  have hBD_lt : (Real.pi / Real.pi * ‖exS.D‖ + ‖exS.B‖) ^ 2 < 1 / 9 := by
    rw [show Real.pi / Real.pi * ‖exS.D‖ + ‖exS.B‖ = ‖exS.B‖ + Real.pi / Real.pi * ‖exS.D‖ by ring,
      exampleCoupledSystem_BD_sq]
    have hpi_lt := Real.pi_lt_d4; nlinarith [Real.pi_pos, sq_nonneg Real.pi]
  let f : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 4 : ℝ) * t) * (y t ^ 2 - ‖x t‖ ^ 2)
  have he_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * s))
      (-(1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t)) t := fun t ↦ by
    convert ((hasDerivAt_id' t).const_mul (-(1 / 4 : ℝ))).exp using 1; ring
  have hf_mono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((hsol.continuousOn_y.mono fun _ ht ↦ ⟨ht, WithTop.coe_lt_top _⟩).pow 2).sub
          ((hsol.continuousOn_x.mono fun _ ht ↦ ⟨ht, WithTop.coe_lt_top _⟩).norm.pow 2)))
      (fun t ht ↦ ((he_deriv t).mul (hasDerivAt_W_coupled exS 0 hsol
        (by rwa [interior_Ici] at ht) (WithTop.coe_lt_top t)).choose_spec.2).differentiableAt
        |>.differentiableWithinAt) fun t ht ↦ ?_
    obtain ⟨w, hxw, hw'⟩ := hasDerivAt_W_coupled exS 0 hsol
      (by rwa [interior_Ici] at ht) (WithTop.coe_lt_top t)
    change 0 ≤ deriv ((fun s ↦ Real.exp (-(1 / 4 : ℝ) * s)) * fun s ↦ y s ^ 2 - ‖x s‖ ^ 2) t
    rw [((he_deriv t).mul hw').deriv]
    have hlb := wDot_lower_bound exS hxw (y t) (coupledEval₁ (0 : CoupledSignal Real.pi) t)
      (by norm_num : (0 : ℝ) < 1 / 16)
    rw [show ‖coupledEval₁ (0 : CoupledSignal Real.pi) t‖ = 0 from norm_zero,
      zero_pow two_ne_zero, mul_zero, sub_zero] at hlb
    have hyoung := two_mul_le_eps (by norm_num : (0 : ℝ) < 1 / 8) |y t|
      ((Real.pi / Real.pi * ‖exS.D‖ + ‖exS.B‖) * ‖x t‖); rw [sq_abs] at hyoung
    have hbd_x := mul_le_mul_of_nonneg_right hBD_lt.le (sq_nonneg ‖x t‖)
    have hpi_cancel : 2 * Real.pi ^ 2 * exS.a ^ 2 / Real.pi ^ 2 = 2 := by
      rw [ex_a]; field_simp [Real.pi_ne_zero]
    have hw_ge : (1 / 4 : ℝ) * (y t ^ 2 - ‖x t‖ ^ 2) ≤
        wDot exS (x t) w (y t) (coupledEval₁ 0 t) := by
      rw [ex_c, hpi_cancel] at hlb; nlinarith [sq_nonneg ‖x t‖, sq_nonneg (y t),
        show ((Real.pi / Real.pi * ‖exS.D‖ + ‖exS.B‖) * ‖x t‖) ^ 2 =
          (Real.pi / Real.pi * ‖exS.D‖ + ‖exS.B‖) ^ 2 * ‖x t‖ ^ 2 by ring]
    have hexp_pos := Real.exp_pos (-(1 / 4 : ℝ) * t); nlinarith
  have hf0 : f 0 = 1 := by dsimp only [f, x, y]; rw [hsol.init_x, hsol.init_y]; simp [z₀]
  have hnorm_lb : ∀ t : ℝ, 0 ≤ t →
      Real.exp ((1 / 4 : ℝ) * t) ≤ ‖coupledFlow exS t 0 z₀ 0‖ ^ 2 := fun t ht ↦ by
    have hft := hf_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht; rw [hf0] at hft
    have hmul := mul_le_mul_of_nonneg_left hft (Real.exp_pos ((1 / 4 : ℝ) * t)).le
    rw [show Real.exp ((1 / 4 : ℝ) * t) * f t = y t ^ 2 - ‖x t‖ ^ 2 by
      dsimp [f]; rw [← mul_assoc, ← Real.exp_add, show (1 / 4 : ℝ) * t + -(1 / 4 : ℝ) * t = 0
        by ring, Real.exp_zero, one_mul]] at hmul
    have hnorm : ‖x t‖ ^ 2 + y t ^ 2 = ‖coupledFlow exS t 0 z₀ 0‖ ^ 2 := by
      simpa only [vH1_def] using vH1_eq_norm_sq (coupledFlow exS t 0 z₀ 0)
    nlinarith [sq_nonneg ‖x t‖]
  refine tendsto_atTop_mono' atTop (Filter.eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
    ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 8))))
  refine (sq_le_sq₀ (Real.exp_pos _).le (norm_nonneg _)).mp ?_
  rw [← Real.exp_nat_mul]; dsimp only [Function.comp_apply, id_eq]
  exact (le_of_eq (by ring_nf)).trans (hnorm_lb t ht)

/-- Unforced discrete non-asymptotic-stability (`d₂ = 0`, `ISS-2.tex:1221`): on the first Dirichlet
eigenmode `(φ₁, 0) ≠ 0`, `coupledJump exampleCoupledSystem · 0` preserves `φ₁`, so the discrete
trajectory never decays to `0`. -/
theorem exampleCoupledSystem_discrete_unstable :
    ∃ z₀ : CoupledState Real.pi, z₀ ≠ 0 ∧ ∀ k : ℕ, Real.sqrt (Real.pi / 2) ≤
        ‖(fun z ↦ coupledJump exampleCoupledSystem z 0)^[k] z₀‖ := by
  obtain ⟨φ₁, _, _, _, _, _, hφ₁_sq, _, _, _, _, _⟩ :=
    prop_spo_linear_eigenmode_witness Real.pi_pos one_ne_zero 0.5 0
  have hφ₁_norm : ‖φ₁‖ = Real.sqrt (Real.pi / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp <| by
      rw [hφ₁_sq, Real.sq_sqrt (by positivity)]; field_simp [Real.pi_ne_zero]
  refine ⟨WithLp.toLp 2 (φ₁, 0), fun h0 ↦ ?_, fun k ↦ ?_⟩
  · have h1 : φ₁ = 0 := congrArg (fun u : CoupledState Real.pi ↦ u.ofLp.1) h0
    rw [h1, norm_zero] at hφ₁_norm
    linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < Real.pi / 2)]
  · have hfst : ∀ m : ℕ,
        ((fun z ↦ coupledJump exS z 0)^[m] (WithLp.toLp 2 (φ₁, 0))).ofLp.1 = φ₁ := by
      intro m; induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        set zm := (fun z ↦ coupledJump exS z 0)^[m] (WithLp.toLp 2 (φ₁, 0))
        have hα1 : mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) zm.ofLp.1 =
            zm.ofLp.1 := by
          have hrep : dirichletH10RepL Real.pi_pos
              (mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) zm.ofLp.1) =
              dirichletH10RepL Real.pi_pos zm.ofLp.1 := by
            ext r; simp only [dirichletH10RepL_mulContDiffDirichletH10, ex_α, one_mul]
          rw [dirichletH10RepL_apply, dirichletH10RepL_apply] at hrep
          exact DirichletH10Space.ext (Subtype.ext
            (W1p.intervalRepresentativeL_injective (p := (2 : ENNReal)) Real.pi_pos hrep))
        change (mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) zm.ofLp.1 +
          zm.ofLp.2 • exS.β + (0 : CoupledState Real.pi).ofLp.1) = φ₁
        rw [hα1, ex_β, smul_zero, add_zero, show (0 : CoupledState Real.pi).ofLp.1 = 0 from rfl,
          add_zero, ih]
    calc Real.sqrt (Real.pi / 2) = ‖φ₁‖ := hφ₁_norm.symm
      _ = ‖((fun z ↦ coupledJump exS z 0)^[k] (WithLp.toLp 2 (φ₁, 0))).ofLp.1‖ :=
          congrArg norm (hfst k).symm
      _ ≤ _ := coupledState_norm_fst_le _

private lemma exJump_fst_eq (z : CoupledState Real.pi) :
    (coupledJump exS z 0).ofLp.1 = z.ofLp.1 := by
  have hα1 : mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) z.ofLp.1 = z.ofLp.1 := by
    have hrep : dirichletH10RepL Real.pi_pos
        (mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) z.ofLp.1) =
        dirichletH10RepL Real.pi_pos z.ofLp.1 := by
      ext r; simp only [dirichletH10RepL_mulContDiffDirichletH10, ex_α, one_mul]
    rw [dirichletH10RepL_apply, dirichletH10RepL_apply] at hrep
    exact DirichletH10Space.ext (Subtype.ext
      (W1p.intervalRepresentativeL_injective (p := (2 : ENNReal)) Real.pi_pos hrep))
  change mulContDiffDirichletH10 Real.pi_pos (exS.hα.of_le one_le_two) z.ofLp.1 +
    z.ofLp.2 • exS.β + (0 : CoupledState Real.pi).ofLp.1 = z.ofLp.1
  rw [hα1, ex_β, smul_zero, add_zero, show (0 : CoupledState Real.pi).ofLp.1 = 0 from rfl, add_zero]

private lemma exJump_snd_eq (z : CoupledState Real.pi) :
    (coupledJump exS z 0).ofLp.2 =
      (∫ r in (0 : ℝ)..Real.pi, exS.γ r * dirichletH10ToL2L Real.pi z.ofLp.1 r) +
        (1 / 4 : ℝ) * z.ofLp.2 := by
  change (∫ r in (0 : ℝ)..Real.pi, exS.γ r * dirichletH10ToL2L Real.pi z.ofLp.1 r) +
    exS.δ * z.ofLp.2 + (0 : CoupledState Real.pi).ofLp.2 = _
  rw [ex_δ, show (0 : CoupledState Real.pi).ofLp.2 = 0 from rfl, add_zero]; ring

/-- Refutation of the spectral-radius claim `r_σ(ℬ) > 1` in Subsection 5.1 (`ISS-2.tex:1221`,
`arXiv:2106.11224v1`): for `exampleCoupledSystem`, the unforced discrete jump operator
`ℬ(x, y) = (x, ∫₀^π 0.05 x(z) dz + 0.25 y)` has a nonzero fixed point `z₀` (`ℬ z₀ = z₀`,
eigenvalue `1`), yet every discrete orbit `(ℬ^[k] z)` is uniformly bounded by `C * ‖z‖` (so the
spectral radius equals `1` rather than exceeding `1`, and no initial state diverges to `+∞`). -/
theorem exampleCoupledSystem_discrete_spectral_radius_one :
    (∃ z₀ : CoupledState Real.pi, z₀ ≠ 0 ∧
      coupledJump exampleCoupledSystem z₀ 0 = z₀) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (z : CoupledState Real.pi) (k : ℕ),
      ‖(fun u ↦ coupledJump exampleCoupledSystem u 0)^[k] z‖ ≤ C * ‖z‖) ∧
    ¬ ∃ z : CoupledState Real.pi,
      Tendsto (fun k ↦ ‖(fun u ↦ coupledJump exampleCoupledSystem u 0)^[k] z‖) atTop atTop := by
  let L : DirichletH10Space Real.pi → ℝ := fun x ↦
    ∫ r in (0 : ℝ)..Real.pi, exS.γ r * dirichletH10ToL2L Real.pi x r
  obtain ⟨φ₁, _, _, _, _, _, hφ₁_sq, _, _, _, _, _⟩ :=
    prop_spo_linear_eigenmode_witness Real.pi_pos one_ne_zero 0.5 0
  let z₀ : CoupledState Real.pi := WithLp.toLp 2 (φ₁, (4 / 3 : ℝ) * L φ₁)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have h1 : φ₁ = 0 := congrArg (fun u : CoupledState Real.pi ↦ u.ofLp.1) h0
    rw [h1, norm_zero, zero_pow two_ne_zero] at hφ₁_sq
    have hpos : 0 < Real.pi ^ 2 / (2 * Real.pi) := by positivity
    linarith
  have hz₀_fix : coupledJump exS z₀ 0 = z₀ := by
    change WithLp.toLp 2 ((coupledJump exS z₀ 0).ofLp.1, (coupledJump exS z₀ 0).ofLp.2) =
      WithLp.toLp 2 (z₀.ofLp.1, z₀.ofLp.2)
    refine congrArg (WithLp.toLp 2) (Prod.ext (exJump_fst_eq z₀) ?_)
    rw [exJump_snd_eq z₀]; change L φ₁ + (1 / 4 : ℝ) * ((4 / 3 : ℝ) * L φ₁) = (4 / 3 : ℝ) * L φ₁
    ring
  have hiter : ∀ (z : CoupledState Real.pi) (k : ℕ),
      ((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.1 = z.ofLp.1 ∧
      ((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.2 =
        (4 / 3 : ℝ) * L z.ofLp.1 + (1 / 4 : ℝ) ^ k * (z.ofLp.2 - (4 / 3 : ℝ) * L z.ofLp.1) := by
    intro z k; induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(exJump_fst_eq _).trans ih.1, ?_⟩
      rw [exJump_snd_eq _]; change L _ + (1 / 4 : ℝ) * _ = _
      rw [ih.1, ih.2, pow_succ']; ring
  have hL_bd : ∀ x : DirichletH10Space Real.pi, |L x| ≤ ‖exS.γ‖ * ‖x‖ := fun x ↦ by
    dsimp [L]; rw [l2_integral_eq_inner Real.pi_pos]
    refine (abs_real_inner_le_norm exS.γ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa [div_self Real.pi_ne_zero] using norm_dirichletH10ToL2L_le Real.pi_pos x
  let C : ℝ := 2 + (8 / 3 : ℝ) * ‖exS.γ‖
  have hC_pos : 0 < C := by positivity
  have hC_bd : ∀ (z : CoupledState Real.pi) (k : ℕ),
      ‖(fun u ↦ coupledJump exS u 0)^[k] z‖ ≤ C * ‖z‖ := fun z k ↦ by
    obtain ⟨hfst, hsnd⟩ := hiter z k
    have hpow_le : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hL_z : |L z.ofLp.1| ≤ ‖exS.γ‖ * ‖z‖ := (hL_bd z.ofLp.1).trans
      (mul_le_mul_of_nonneg_left (coupledState_norm_fst_le z) (norm_nonneg _))
    have h2_le : |((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.2| ≤
        (1 + (8 / 3 : ℝ) * ‖exS.γ‖) * ‖z‖ := by
      rw [hsnd]
      have htri := abs_add_le ((4 / 3 : ℝ) * L z.ofLp.1)
        ((1 / 4 : ℝ) ^ k * (z.ofLp.2 - (4 / 3 : ℝ) * L z.ofLp.1))
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 3),
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ k)] at htri
      have hterm : (1 / 4 : ℝ) ^ k * |z.ofLp.2 - (4 / 3 : ℝ) * L z.ofLp.1| ≤
          |z.ofLp.2| + (4 / 3 : ℝ) * |L z.ofLp.1| := by
        calc (1 / 4 : ℝ) ^ k * |z.ofLp.2 - (4 / 3 : ℝ) * L z.ofLp.1|
            ≤ 1 * |z.ofLp.2 - (4 / 3 : ℝ) * L z.ofLp.1| :=
              mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ ≤ |z.ofLp.2| + (4 / 3 : ℝ) * |L z.ofLp.1| := by
              rw [one_mul]; simpa [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 / 3)] using
                abs_sub z.ofLp.2 ((4 / 3 : ℝ) * L z.ofLp.1)
      have hz2 := coupledState_abs_snd_le z
      linarith
    have h1_le : ‖((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.1‖ ≤ ‖z‖ := by
      rw [hfst]; exact coupledState_norm_fst_le z
    calc ‖(fun u ↦ coupledJump exS u 0)^[k] z‖
        ≤ ‖((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.1‖ +
            |((fun u ↦ coupledJump exS u 0)^[k] z).ofLp.2| := coupledState_norm_le_add _
      _ ≤ ‖z‖ + (1 + (8 / 3 : ℝ) * ‖exS.γ‖) * ‖z‖ := add_le_add h1_le h2_le
      _ = C * ‖z‖ := by dsimp [C]; ring
  refine ⟨⟨z₀, hz₀_ne, hz₀_fix⟩, ⟨C, hC_pos, hC_bd⟩, ?_⟩
  rintro ⟨z, htend⟩
  obtain ⟨k, hk⟩ := (htend.eventually_gt_atTop (C * ‖z‖)).exists
  linarith [hC_bd z k]

end Subsection5_1

end Papers.arxiv_2106_11224

end
