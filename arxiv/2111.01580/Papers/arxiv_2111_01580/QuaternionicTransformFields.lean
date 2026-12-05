module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dmitry Bryukhov, "Potential Vector Fields in R^4 and New Generalizations of the Cauchy-Riemann
System", arXiv:2111.01580 (v2), https://arxiv.org/abs/2111.01580. Original paper copyright (c)
2021 Dmitry Bryukhov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_01580.RadiallyHolomorphic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integral-Transform and Bessel Potential Meridional Vector Fields

Formalization of the radial holomorphicity, radial anti-holomorphicity, radial derivatives, and
$\alpha = 2$ potential meridional vector field PDEs for the one-sided Laplace–Fueter transform,
the Fourier–Fueter cosine and sine transforms, and the integer-order quaternionic Bessel functions
$J_n(x)$ and $J_0(x)$ in Section 5 of `arXiv:2111.01580v2`.

## Main declarations

* Original-function measurability and Laplace–Fueter radial holomorphicity:
  `IsOriginalFunction.measurable`, `isRadiallyHolomorphicOn_laplaceFueter`,
  `isRadiallyAntiHolomorphicOn_star_laplaceFueter`.
* Fourier–Fueter cosine and sine transforms and their potential meridional vector fields:
  `fourierFueterCosMeridV0`, `fourierFueterCosMeridVRho`,
  `isRadiallyHolomorphicOn_fourierFueterCos`, `isMeridVecSystemAt_fourierFueterCos`,
  `isAlphaAxialFieldAt_two_fourierFueterCos`,
  `fourierFueterSinMeridV0`, `fourierFueterSinMeridVRho`,
  `isRadiallyHolomorphicOn_fourierFueterSin`, `isMeridVecSystemAt_fourierFueterSin`,
  `isAlphaAxialFieldAt_two_fourierFueterSin`.
* Quaternionic Bessel functions $J_n(x)$ and the order-zero Bessel meridional vector field:
  `isRadiallyHolomorphicOn_quatBesselJ`, `radialDeriv_quatBesselJ`,
  `isRadiallyAntiHolomorphicOn_star_quatBesselJ`,
  `besselZeroMeridV0`, `besselZeroMeridVRho`, `besselZeroMeridV0_eq_re_besselJ`,
  `besselZeroMeridVRho_eq_neg_im_besselJ`, `contDiff_besselZeroMeridV0`,
  `contDiff_besselZeroMeridVRho`, `isMeridVecSystemAt_besselZeroMerid`,
  `isAlphaAxialFieldAt_two_besselZeroMerid`.

## Source correspondence

Formalizes Section 5 (radial holomorphicity/anti-holomorphicity of Laplace–Fueter, Fourier–Fueter
cosine/sine transforms, and $J_n(x)$, plus the $\alpha = 2$ potential meridional vector field
models for Fourier–Fueter transforms and $J_0(x)$) of Dmitry Bryukhov, *Potential Vector Fields in
$\mathbb{R}^4$ and New Generalizations of the Cauchy-Riemann System*, `arXiv:2111.01580v2`.
-/

@[expose] public section

namespace Papers.arxiv_2111_01580

open Filter Set Topology MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Quaternion ContDiff

/-! ### 1. Laplace–Fueter Radial Holomorphicity -/

private lemma continuousAt_of_isHolderAt {η : ℝ → ℝ} {τ : ℝ} (h : IsHolderAt η τ) :
    ContinuousAt η τ := by
  obtain ⟨A, _, γ, ⟨hγ0, _⟩, δ₀, hδ₀, hbound⟩ := h
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hcont : Continuous fun d : ℝ ↦ A * |d| ^ γ :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hγ0.le).const_mul A
  have hlim : Tendsto (fun d : ℝ ↦ A * |d| ^ γ) (𝓝 0) (𝓝 0) := by
    have ht := hcont.continuousAt.tendsto (x := 0)
    rwa [abs_zero, Real.zero_rpow hγ0.ne', mul_zero] at ht
  obtain ⟨δ₁, hδ₁, hε'⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hd_le : |y - τ| ≤ δ₀ := (hy.trans_le (min_le_left δ₀ δ₁)).le
  have hd_lt : dist (y - τ) 0 < δ₁ := by
    simpa [Real.dist_eq] using hy.trans_le (min_le_right δ₀ δ₁)
  have h1 : |η y - η τ| ≤ A * |y - τ| ^ γ := by
    simpa [add_sub_cancel] using hbound (y - τ) hd_le
  have h2 : A * |y - τ| ^ γ < ε := by
    have := hε' hd_lt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    exact this
  exact h1.trans_lt h2

/-- Every real-valued original function (`IsOriginalFunction η`) is Borel measurable on
$\mathbb{R}$, since its set of discontinuities is at most countable. -/
theorem IsOriginalFunction.measurable {η : ℝ → ℝ} (hη : IsOriginalFunction η) :
    Measurable η := by
  have hS : ∀ n : ℕ, ∃ S : Finset ℝ,
      ∀ τ ∈ Set.Icc (-(n : ℝ)) (n : ℝ), τ ∉ (S : Set ℝ) → IsHolderAt η τ :=
    fun n ↦ let ⟨S, h1, _⟩ := hη.1 (-(n : ℝ)) (n : ℝ); ⟨S, h1⟩
  choose S hS_spec using hS
  refine measurable_of_countable_not_continuousAt ?_
  refine ((Set.countable_iUnion fun n : ℕ ↦ (S n).countable_toSet)).mono fun τ hτ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt |τ|
  have hmem : τ ∈ Set.Icc (-(n : ℝ)) (n : ℝ) := abs_le.mp hn.le
  rw [Set.mem_iUnion]
  by_contra hnot
  push Not at hnot
  exact hτ (continuousAt_of_isHolderAt (hS_spec n τ hmem (hnot n)))

private lemma hasDerivAt_complexLaplace {η : ℝ → ℝ} (hmeas : Measurable η)
    {M s₀ : ℝ} (hM : 0 < M) (hbound : ∀ τ ≥ 0, |η τ| ≤ M * Real.exp (s₀ * τ))
    {z₀ : ℂ} (hz₀ : s₀ < z₀.re) :
    HasDerivAt (fun z : ℂ ↦ ∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.exp (-z * (τ : ℂ)))
      (∫ τ in Set.Ioi (0 : ℝ), -(τ : ℂ) * (η τ : ℂ) * Complex.exp (-z₀ * (τ : ℂ))) z₀ := by
  set δ : ℝ := (z₀.re - s₀) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let s : Set ℂ := {z : ℂ | s₀ + δ < z.re}
  have hs_open : IsOpen s := isOpen_lt continuous_const Complex.continuous_re
  have hz₀_mem : z₀ ∈ s := by simp [s, δ]; linarith
  let F : ℂ → ℝ → ℂ := fun z τ ↦ (η τ : ℂ) * Complex.exp (-z * (τ : ℂ))
  let F' : ℂ → ℝ → ℂ := fun z τ ↦ -(τ : ℂ) * (η τ : ℂ) * Complex.exp (-z * (τ : ℂ))
  have hdom_exp : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(δ / 2) * τ)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  let bound : ℝ → ℝ := fun τ ↦ (M * (2 / δ)) * Real.exp (-(δ / 2) * τ)
  have hbound_int : Integrable bound μ := hdom_exp.const_mul (M * (2 / δ))
  have hF_meas (z : ℂ) : AEStronglyMeasurable (F z) μ :=
    ((Complex.continuous_ofReal.measurable.comp hmeas).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) μ :=
    (((continuous_neg.comp Complex.continuous_ofReal).measurable.mul
      (Complex.continuous_ofReal.measurable.comp hmeas)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable
  have hF_int : Integrable (F z₀) μ := by
    have hdom0 : Integrable (fun τ : ℝ ↦ M * Real.exp (-δ * τ)) μ :=
      (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul M
    refine hdom0.mono' (hF_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z₀ * (τ : ℂ)).re = -z₀.re * τ := by simp
    rw [hre]
    calc |η τ| * Real.exp (-z₀.re * τ)
        ≤ (M * Real.exp (s₀ * τ)) * Real.exp (-z₀.re * τ) :=
          mul_le_mul_of_nonneg_right (hbound τ hτ.le) (Real.exp_nonneg _)
      _ = M * Real.exp ((s₀ - z₀.re) * τ) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ M * Real.exp (-δ * τ) := by
          gcongr; linarith [show s₀ - z₀.re ≤ -δ by dsimp [δ]; linarith]
  have h_bound : ∀ᵐ τ ∂μ, ∀ z ∈ s, ‖F' z τ‖ ≤ bound τ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ) z hz
    have hz_re : s₀ + δ < z.re := hz
    have hτ_le : τ ≤ (2 / δ) * Real.exp ((δ / 2) * τ) := by
      have h1 : (δ / 2) * τ + 1 ≤ Real.exp ((δ / 2) * τ) := Real.add_one_le_exp _
      have h2 : (δ / 2) * τ ≤ Real.exp ((δ / 2) * τ) := by linarith
      calc τ = (2 / δ) * ((δ / 2) * τ) := by field_simp [hδ.ne']
        _ ≤ (2 / δ) * Real.exp ((δ / 2) * τ) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hτ, Complex.norm_exp]
    have hre : (-z * (τ : ℂ)).re = -z.re * τ := by simp
    rw [hre]
    calc τ * |η τ| * Real.exp (-z.re * τ)
        ≤ ((2 / δ) * Real.exp ((δ / 2) * τ)) * (M * Real.exp (s₀ * τ)) *
            Real.exp (-(s₀ + δ) * τ) := by
          have h1 : τ * |η τ| ≤ ((2 / δ) * Real.exp ((δ / 2) * τ)) * (M * Real.exp (s₀ * τ)) :=
            mul_le_mul hτ_le (hbound τ hτ.le) (abs_nonneg _) (by positivity)
          have h2 : Real.exp (-z.re * τ) ≤ Real.exp (-(s₀ + δ) * τ) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
      _ = bound τ := by
          dsimp only [bound]
          calc (2 / δ) * Real.exp ((δ / 2) * τ) * (M * Real.exp (s₀ * τ)) *
                Real.exp (-(s₀ + δ) * τ)
              = (M * (2 / δ)) *
                  (Real.exp ((δ / 2) * τ) * Real.exp (s₀ * τ) * Real.exp (-(s₀ + δ) * τ)) := by ring
            _ = (M * (2 / δ)) * Real.exp (-(δ / 2) * τ) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have h_diff : ∀ᵐ τ ∂μ, ∀ z ∈ s, HasDerivAt (F · τ) (F' z τ) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ z _
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w * (τ : ℂ)))
        (Complex.exp (-z * (τ : ℂ)) * -(τ : ℂ)) z :=
      Complex.hasDerivAt_exp (-z * (τ : ℂ)) |>.comp z
        (((hasDerivAt_id' z).neg.mul_const (τ : ℂ)).congr_deriv (by ring))
    exact (hexp.const_mul (η τ : ℂ)).congr_deriv (by dsimp [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (hs_open.mem_nhds hz₀_mem)
    (Eventually.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int h_diff).2

private lemma laplaceFueter_sliceEmbed_eq {η : ℝ → ℝ} (hmeas : Measurable η)
    {M s₀ : ℝ} (hbound : ∀ τ ≥ 0, |η τ| ≤ M * Real.exp (s₀ * τ))
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) {z : ℂ} (hz : s₀ < z.re) :
    laplaceFueter η (Quaternion.sliceEmbed I z) =
      Quaternion.sliceEmbed I (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.exp (-z * (τ : ℂ))) := by
  let fc : ℝ → ℂ := fun τ ↦ (η τ : ℂ) * Complex.exp (-z * (τ : ℂ))
  have hfc_int : IntegrableOn fc (Set.Ioi 0) := by
    set δ : ℝ := z.re - s₀
    have hδ : 0 < δ := sub_pos.mpr hz
    have hdom : IntegrableOn (fun τ : ℝ ↦ M * Real.exp (-δ * τ)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hδ) 0).const_mul M
    refine hdom.mono' (((Complex.continuous_ofReal.measurable.comp hmeas).mul
        (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (τ : ℂ)).re = -z.re * τ := by simp
    rw [hre]
    calc |η τ| * Real.exp (-z.re * τ)
        ≤ (M * Real.exp (s₀ * τ)) * Real.exp (-z.re * τ) :=
          mul_le_mul_of_nonneg_right (hbound τ hτ.le) (Real.exp_nonneg _)
      _ = M * Real.exp (-δ * τ) := by
          dsimp [δ]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hcomm := (Quaternion.sliceEmbedCLM I).integral_comp_comm hfc_int
  rw [Quaternion.sliceEmbedCLM_apply] at hcomm
  rw [laplaceFueter_def, ← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
  rw [Quaternion.sliceEmbedCLM_apply]
  have harg : (-τ : ℝ) • Quaternion.sliceEmbed I z = Quaternion.sliceEmbed I (-z * (τ : ℂ)) := by
    rw [← Quaternion.sliceEmbed_smul]; congr 1
    rw [Complex.real_smul, Complex.ofReal_neg]; ring
  rw [harg, quatExp_sliceEmbed hI, ← Quaternion.sliceEmbed_smul]
  congr 1

/-- For any original function $\eta$ (`IsOriginalFunction η`) with exponential growth bound
$|\eta(\tau)| \le M e^{s_0 \tau}$ ($\tau \ge 0$), the one-sided Laplace–Fueter transform
$\mathfrak{LF}\{\eta; x\}$ is radially holomorphic on $\{x \in \mathbb{H} \mid x_0 > s_0 \wedge
\rho(x) > 0\}$. -/
theorem isRadiallyHolomorphicOn_laplaceFueter {η : ℝ → ℝ} (hη : IsOriginalFunction η)
    {M s₀ : ℝ} (hM : 0 < M) (hbound : ∀ τ ≥ 0, |η τ| ≤ M * Real.exp (s₀ * τ)) :
    IsRadiallyHolomorphicOn (laplaceFueter η) {x : ℍ | s₀ < x.re ∧ 0 < quatRho x} := by
  have hmeas := hη.measurable
  refine isRadiallyHolomorphicOn_of_sliceEmbed fun x ⟨hs₀, hx⟩ ↦ ?_
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  have hopen : IsOpen {z : ℂ | s₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨hx, _, _, hasDerivAt_complexLaplace hmeas hM hbound (by simpa using hs₀), ?_⟩
  filter_upwards [hopen.mem_nhds (by simpa using hs₀)] with z hz
  exact laplaceFueter_sliceEmbed_eq hmeas hbound hI hz

/-- For any original function $\eta$ with exponential bound $|\eta(\tau)| \le M e^{s_0 \tau}$
($\tau \ge 0$), the conjugated Laplace–Fueter transform
$x \mapsto \overline{\mathfrak{LF}\{\eta; x\}}$ is radially anti-holomorphic on
$\{x \in \mathbb{H} \mid x_0 > s_0 \wedge \rho(x) > 0\}$ (Section 5, lines 1639–1647). -/
theorem isRadiallyAntiHolomorphicOn_star_laplaceFueter {η : ℝ → ℝ} (hη : IsOriginalFunction η)
    {M s₀ : ℝ} (hM : 0 < M) (hbound : ∀ τ ≥ 0, |η τ| ≤ M * Real.exp (s₀ * τ)) :
    IsRadiallyAntiHolomorphicOn (fun x ↦ star (laplaceFueter η x))
      {x : ℍ | s₀ < x.re ∧ 0 < quatRho x} :=
  (isRadiallyAntiHolomorphicOn_star_iff _ _).mpr
    (isRadiallyHolomorphicOn_laplaceFueter hη hM hbound)

/-! ### 2. Fourier–Fueter Transforms and Potential Meridional Vector Fields -/

/-- Longitudinal meridional component $V_0(x_0, \rho) =
\int_0^\infty \eta(\tau) \cosh(\rho\tau)\cos(x_0\tau)\,d\tau$ generated by the Fourier–Fueter
cosine transform (Section 5, line 1679). -/
noncomputable def fourierFueterCosMeridV0 (η : ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.cosh (ρ * τ) * Real.cos (x₀ * τ)

/-- Radial meridional component $V_\rho(x_0, \rho) =
\int_0^\infty \eta(\tau) \sinh(\rho\tau)\sin(x_0\tau)\,d\tau$ generated by the Fourier–Fueter
cosine transform (Section 5, line 1682). -/
noncomputable def fourierFueterCosMeridVRho (η : ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (ρ * τ) * Real.sin (x₀ * τ)

/-- Longitudinal meridional component $V_0(x_0, \rho) =
\int_0^\infty \eta(\tau) \cosh(\rho\tau)\sin(x_0\tau)\,d\tau$ generated by the Fourier–Fueter
sine transform (Section 5, line 1714). -/
noncomputable def fourierFueterSinMeridV0 (η : ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  ∫ τ in Set.Ioi (0 : ℝ), η τ * Real.cosh (ρ * τ) * Real.sin (x₀ * τ)

/-- Radial meridional component $V_\rho(x_0, \rho) =
-\int_0^\infty \eta(\tau) \sinh(\rho\tau)\cos(x_0\tau)\,d\tau$ generated by the Fourier–Fueter
sine transform (Section 5, line 1715). -/
noncomputable def fourierFueterSinMeridVRho (η : ℝ → ℝ) (x₀ ρ : ℝ) : ℝ :=
  -∫ τ in Set.Ioi (0 : ℝ), η τ * Real.sinh (ρ * τ) * Real.cos (x₀ * τ)

private lemma complex_cos_norm_le_exp (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have hle1 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  have hle2 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    _ = (Real.exp (-z.im) + Real.exp z.im) / 2 := by rw [h1, h2]
    _ ≤ Real.exp |z.im| := by linarith

private lemma complex_sin_norm_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by rw [Complex.norm_exp]; simp
  have hle1 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self z.im)
  have hle2 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs z.im)
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 := by
        gcongr; exact norm_sub_le _ _
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ Real.exp |z.im| := by linarith

private lemma integrableOn_compact_support_exp {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) (C : ℝ) (hC : 0 ≤ C) :
    IntegrableOn (fun τ : ℝ ↦ |η τ| * (R * Real.exp (C * τ))) (Set.Ioi 0) ∧
    IntegrableOn (fun τ : ℝ ↦ |η τ| * Real.exp (C * τ)) (Set.Ioi 0) := by
  have hsupp_eq (k : ℝ) : Set.EqOn (fun τ : ℝ ↦ |η τ| * (k * Real.exp (C * τ)))
      (Set.indicator (Set.Ioo 0 R) (fun τ ↦ |η τ| * (k * Real.exp (C * τ)))) (Set.Ioi 0) := by
    intro τ hτ
    by_cases hlt : τ < R
    · have hmem : τ ∈ Set.Ioo (0 : ℝ) R := ⟨hτ, hlt⟩
      simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem (fun h : τ ∈ Set.Ioo 0 R ↦ hlt h.2), hsupp τ (not_lt.mp hlt)]
  have hcore (k : ℝ) (hk : 0 ≤ k) :
      IntegrableOn (fun τ : ℝ ↦ |η τ| * (k * Real.exp (C * τ))) (Set.Ioi 0) := by
    have hdom := hint.norm.mul_const (k * Real.exp (C * R))
    have hIoo : IntegrableOn (fun τ : ℝ ↦ |η τ| * (k * Real.exp (C * τ))) (Set.Ioo 0 R) := by
      refine hdom.mono' (hint.norm.aestronglyMeasurable.mul
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id))).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hkexp : 0 ≤ k * Real.exp (C * τ) := mul_nonneg hk (Real.exp_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hkexp]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hτ.2.le hC)) hk) (abs_nonneg _)
    have hind : IntegrableOn
        (Set.indicator (Set.Ioo 0 R) (fun τ ↦ |η τ| * (k * Real.exp (C * τ)))) (Set.Ioi 0) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr hIoo |>.integrableOn
    exact hind.congr_fun (fun τ hτ ↦ (hsupp_eq k hτ).symm) measurableSet_Ioi
  exact ⟨hcore R hR, by simpa using hcore 1 zero_le_one⟩

private lemma hasDerivAt_complexFourierCosSin {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) (z₀ : ℂ) :
    let μ := volume.restrict (Set.Ioi (0 : ℝ))
    Integrable (fun τ : ℝ ↦ (η τ : ℂ) * Complex.cos (z₀ * (τ : ℂ))) μ ∧
    Integrable (fun τ : ℝ ↦ (η τ : ℂ) * Complex.sin (z₀ * (τ : ℂ))) μ ∧
    HasDerivAt (fun z : ℂ ↦ ∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * (τ : ℂ)))
      (∫ τ in Set.Ioi (0 : ℝ), -(τ : ℂ) * (η τ : ℂ) * Complex.sin (z₀ * (τ : ℂ))) z₀ ∧
    HasDerivAt (fun z : ℂ ↦ ∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * (τ : ℂ)))
      (∫ τ in Set.Ioi (0 : ℝ), (τ : ℂ) * (η τ : ℂ) * Complex.cos (z₀ * (τ : ℂ))) z₀ := by
  intro μ
  set C : ℝ := |z₀.im| + 1
  have hC : 0 ≤ C := by positivity
  obtain ⟨hdom1, hdom0⟩ := integrableOn_compact_support_exp hR hint hsupp C hC
  let s : Set ℂ := Metric.ball z₀ 1
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ one_pos
  have hη_ae : AEStronglyMeasurable (fun τ : ℝ ↦ (η τ : ℂ)) μ := by
    have heq : Set.EqOn (fun τ : ℝ ↦ (η τ : ℂ))
        (Set.indicator (Set.Ioo 0 R) (fun τ ↦ (η τ : ℂ))) (Set.Ioi 0) := by
      intro τ hτ
      by_cases hlt : τ < R
      · have hmem : τ ∈ Set.Ioo (0 : ℝ) R := ⟨hτ, hlt⟩
        simp [Set.indicator_of_mem hmem]
      · simp [Set.indicator_of_notMem (fun h : τ ∈ Set.Ioo 0 R ↦ hlt h.2), hsupp τ (not_lt.mp hlt)]
    have hIoo : AEStronglyMeasurable (fun τ : ℝ ↦ (η τ : ℂ)) (volume.restrict (Set.Ioo 0 R)) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hIoo).mono_measure
      Measure.restrict_le_self |>.congr (ae_restrict_mem measurableSet_Ioi |>.mono fun τ hτ ↦
        (heq hτ).symm)
  let Fc : ℂ → ℝ → ℂ := fun z τ ↦ (η τ : ℂ) * Complex.cos (z * (τ : ℂ))
  let Fc' : ℂ → ℝ → ℂ := fun z τ ↦ -(τ : ℂ) * (η τ : ℂ) * Complex.sin (z * (τ : ℂ))
  let Fs : ℂ → ℝ → ℂ := fun z τ ↦ (η τ : ℂ) * Complex.sin (z * (τ : ℂ))
  let Fs' : ℂ → ℝ → ℂ := fun z τ ↦ (τ : ℂ) * (η τ : ℂ) * Complex.cos (z * (τ : ℂ))
  have hFc_meas (z : ℂ) : AEStronglyMeasurable (Fc z) μ :=
    hη_ae.mul (Complex.continuous_cos.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hFs_meas (z : ℂ) : AEStronglyMeasurable (Fs z) μ :=
    hη_ae.mul (Complex.continuous_sin.comp
      (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hFc'_meas : AEStronglyMeasurable (Fc' z₀) μ :=
    ((continuous_neg.comp Complex.continuous_ofReal).aestronglyMeasurable.mul hη_ae).mul
      (Complex.continuous_sin.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hFs'_meas : AEStronglyMeasurable (Fs' z₀) μ :=
    (Complex.continuous_ofReal.aestronglyMeasurable.mul hη_ae).mul
      (Complex.continuous_cos.comp
        (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have him_le {z : ℂ} (hz : z ∈ s) {τ : ℝ} (hτ : 0 < τ) : |(z * (τ : ℂ)).im| ≤ C * τ := by
    have hnorm_lt : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
    have hdist : |z.im - z₀.im| < 1 := (Complex.abs_im_le_norm (z - z₀)).trans_lt hnorm_lt
    have hzim : |z.im| ≤ C := by
      dsimp [C]; linarith [abs_sub_abs_le_abs_sub z.im z₀.im, abs_lt.mp hdist]
    have him : (z * (τ : ℂ)).im = z.im * τ := by simp
    rw [him, abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_right hzim hτ.le
  have hz₀_ball : z₀ ∈ s := Metric.mem_ball_self one_pos
  have hFc_int : Integrable (Fc z₀) μ := by
    refine hdom0.mono' (hFc_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((complex_cos_norm_le_exp _).trans (Real.exp_le_exp.mpr (him_le hz₀_ball hτ)))
      (abs_nonneg _)
  have hFs_int : Integrable (Fs z₀) μ := by
    refine hdom0.mono' (hFs_meas z₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      ((complex_sin_norm_le_exp _).trans (Real.exp_le_exp.mpr (him_le hz₀_ball hτ)))
      (abs_nonneg _)
  have hτ_eta_le {τ : ℝ} (hτ : 0 < τ) : τ * |η τ| ≤ |η τ| * R := by
    by_cases hlt : τ < R
    · nlinarith [abs_nonneg (η τ)]
    · simp [hsupp τ (not_lt.mp hlt)]
  have h_bound_c : ∀ᵐ τ ∂μ, ∀ z ∈ s, ‖Fc' z τ‖ ≤ |η τ| * (R * Real.exp (C * τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ z hz
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hτ, ← mul_assoc]
    exact mul_le_mul (hτ_eta_le hτ)
      ((complex_sin_norm_le_exp _).trans (Real.exp_le_exp.mpr (him_le hz hτ)))
      (norm_nonneg _) (by positivity)
  have h_bound_s : ∀ᵐ τ ∂μ, ∀ z ∈ s, ‖Fs' z τ‖ ≤ |η τ| * (R * Real.exp (C * τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ z hz
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hτ, ← mul_assoc]
    exact mul_le_mul (hτ_eta_le hτ)
      ((complex_cos_norm_le_exp _).trans (Real.exp_le_exp.mpr (him_le hz hτ)))
      (norm_nonneg _) (by positivity)
  have h_diff_c : ∀ᵐ τ ∂μ, ∀ z ∈ s, HasDerivAt (Fc · τ) (Fc' z τ) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ z _
    have hcos := (Complex.hasDerivAt_cos (z * (τ : ℂ))).comp z
      (((hasDerivAt_id' z).mul_const (τ : ℂ)).congr_deriv (by ring))
    exact (hcos.const_mul (η τ : ℂ)).congr_deriv (by dsimp [Fc']; ring)
  have h_diff_s : ∀ᵐ τ ∂μ, ∀ z ∈ s, HasDerivAt (Fs · τ) (Fs' z τ) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _ z _
    have hsin := (Complex.hasDerivAt_sin (z * (τ : ℂ))).comp z
      (((hasDerivAt_id' z).mul_const (τ : ℂ)).congr_deriv (by ring))
    exact (hsin.const_mul (η τ : ℂ)).congr_deriv (by dsimp [Fs']; ring)
  exact ⟨hFc_int, hFs_int,
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds (Eventually.of_forall hFc_meas)
      hFc_int hFc'_meas h_bound_c hdom1 h_diff_c).2,
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds (Eventually.of_forall hFs_meas)
      hFs_int hFs'_meas h_bound_s hdom1 h_diff_s).2⟩

private lemma fourierFueter_sliceEmbed_eq {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0)
    {I : ℍ} (hI : I ∈ Quaternion.imaginaryUnitSphere) (z : ℂ) :
    fourierFueterCos η (Quaternion.sliceEmbed I z) =
      Quaternion.sliceEmbed I (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * (τ : ℂ))) ∧
    fourierFueterSin η (Quaternion.sliceEmbed I z) =
      Quaternion.sliceEmbed I (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * (τ : ℂ))) := by
  obtain ⟨hFc_int, hFs_int, _, _⟩ := hasDerivAt_complexFourierCosSin hR hint hsupp z
  have hcomm_c := (Quaternion.sliceEmbedCLM I).integral_comp_comm hFc_int
  have hcomm_s := (Quaternion.sliceEmbedCLM I).integral_comp_comm hFs_int
  rw [Quaternion.sliceEmbedCLM_apply] at hcomm_c hcomm_s
  refine ⟨?_, ?_⟩
  · rw [fourierFueterCos_def, ← hcomm_c]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [Quaternion.sliceEmbedCLM_apply, ← Quaternion.sliceEmbed_smul, quatCos_sliceEmbed hI,
      ← Quaternion.sliceEmbed_smul]
    congr 1; rw [Complex.real_smul, Complex.real_smul, mul_comm z (τ : ℂ)]
  · rw [fourierFueterSin_def, ← hcomm_s]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    rw [Quaternion.sliceEmbedCLM_apply, ← Quaternion.sliceEmbed_smul, quatSin_sliceEmbed hI,
      ← Quaternion.sliceEmbed_smul]
    congr 1; rw [Complex.real_smul, Complex.real_smul, mul_comm z (τ : ℂ)]

/-- For any compactly supported kernel $\eta$ integrable on $(0, R)$ and vanishing on $[R, \infty)$,
the Fourier–Fueter cosine transform $\mathfrak{FF}c\{\eta; x\}$ is radially holomorphic on
$\{x \in \mathbb{H} \mid \rho(x) > 0\}$. -/
theorem isRadiallyHolomorphicOn_fourierFueterCos {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) :
    IsRadiallyHolomorphicOn (fourierFueterCos η) {x : ℍ | 0 < quatRho x} := by
  refine isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦ ?_
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  exact ⟨hx, _, _, (hasDerivAt_complexFourierCosSin hR hint hsupp ⟨x.re, quatRho x⟩).2.2.1,
    Eventually.of_forall fun z ↦ (fourierFueter_sliceEmbed_eq hR hint hsupp hI z).1⟩

/-- For any compactly supported kernel $\eta$ integrable on $(0, R)$ and vanishing on $[R, \infty)$,
the Fourier–Fueter sine transform $\mathfrak{FF}s\{\eta; x\}$ is radially holomorphic on
$\{x \in \mathbb{H} \mid \rho(x) > 0\}$. -/
theorem isRadiallyHolomorphicOn_fourierFueterSin {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) :
    IsRadiallyHolomorphicOn (fourierFueterSin η) {x : ℍ | 0 < quatRho x} := by
  refine isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦ ?_
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  exact ⟨hx, _, _, (hasDerivAt_complexFourierCosSin hR hint hsupp ⟨x.re, quatRho x⟩).2.2.2,
    Eventually.of_forall fun z ↦ (fourierFueter_sliceEmbed_eq hR hint hsupp hI z).2⟩

private lemma meridVecSystem_of_holomorphic_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {V₀ Vρ : ℝ → ℝ → ℝ}
    (hV₀ : ∀ x₀ ρ : ℝ, V₀ x₀ ρ = (f ⟨x₀, ρ⟩).re)
    (hVρ : ∀ x₀ ρ : ℝ, Vρ x₀ ρ = -(f ⟨x₀, ρ⟩).im) :
    ContDiff ℝ ⊤ (Function.uncurry V₀) ∧
    ContDiff ℝ ⊤ (Function.uncurry Vρ) ∧
    (∀ x₀ ρ : ℝ, IsMeridVecSystemAt V₀ Vρ x₀ ρ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), 0 < cylRho x →
      IsAlphaAxialFieldAt 2 (fueterMeridField V₀ Vρ) x) := by
  let emb : ℝ × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight Complex.I
  have hemb_apply : ∀ p : ℝ × ℝ, emb p = ⟨p.1, p.2⟩ := fun p ↦ by
    apply Complex.ext <;> simp [emb, Complex.real_smul]
  have hf_smooth : ContDiff ℝ ⊤ f := hf.contDiff.restrict_scalars ℝ
  have hV₀_eq : Function.uncurry V₀ = Complex.reCLM ∘ f ∘ emb := by
    funext p; simp [Function.uncurry, hV₀, hemb_apply]
  have hVρ_eq : Function.uncurry Vρ = (-Complex.imCLM) ∘ f ∘ emb := by
    funext p; simp [Function.uncurry, hVρ, hemb_apply]
  have hcd0 : ContDiff ℝ ⊤ (Function.uncurry V₀) := by
    rw [hV₀_eq]; exact Complex.reCLM.contDiff.comp (hf_smooth.comp emb.contDiff)
  have hcd1 : ContDiff ℝ ⊤ (Function.uncurry Vρ) := by
    rw [hVρ_eq]; exact (-Complex.imCLM).contDiff.comp (hf_smooth.comp emb.contDiff)
  have hsys : ∀ x₀ ρ : ℝ, IsMeridVecSystemAt V₀ Vρ x₀ ρ := fun x₀ ρ ↦ by
    set z₀ : ℂ := ⟨x₀, ρ⟩
    set f' : ℂ := deriv f z₀
    have hfR : HasFDerivAt f (f' • (1 : ℂ →L[ℝ] ℂ)) z₀ := (hf z₀).hasDerivAt.complexToReal_fderiv
    have hγ₁ : HasDerivAt (fun t : ℝ ↦ emb (t, ρ)) (1 : ℂ) x₀ := by
      have h := emb.hasFDerivAt.comp_hasDerivAt x₀
        ((hasDerivAt_id' x₀).prodMk (hasDerivAt_const x₀ ρ))
      refine h.congr_deriv ?_; apply Complex.ext <;> simp [emb]
    have hγ₂ : HasDerivAt (fun r : ℝ ↦ emb (x₀, r)) Complex.I ρ := by
      have h := emb.hasFDerivAt.comp_hasDerivAt ρ
        ((hasDerivAt_const ρ x₀).prodMk (hasDerivAt_id' ρ))
      refine h.congr_deriv ?_; apply Complex.ext <;> simp [emb]
    have hd₁ : HasDerivAt (fun t : ℝ ↦ f (emb (t, ρ))) f' x₀ := by
      have hc := (show emb (x₀, ρ) = z₀ from hemb_apply (x₀, ρ)) ▸ hfR
      exact (hc.comp_hasDerivAt x₀ hγ₁).congr_deriv (by simp [one_apply_eq_self])
    have hd₂ : HasDerivAt (fun r : ℝ ↦ f (emb (x₀, r))) (f' * Complex.I) ρ := by
      have hc := (show emb (x₀, ρ) = z₀ from hemb_apply (x₀, ρ)) ▸ hfR
      exact (hc.comp_hasDerivAt ρ hγ₂).congr_deriv (by simp [one_apply_eq_self, mul_comm])
    have hV₀_x : meridPartialX0 V₀ x₀ ρ = f'.re := by
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x₀ hd₁).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (by simp [hV₀, hemb_apply] : V₀ t ρ = (f (emb (t, ρ))).re))
      simpa [meridPartialX0_def] using h.deriv
    have hV₀_r : meridPartialRho V₀ x₀ ρ = -f'.im := by
      have h := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt ρ hd₂).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (by simp [hV₀, hemb_apply] : V₀ x₀ r = (f (emb (x₀, r))).re))
      simpa [meridPartialRho_def] using h.deriv
    have hVρ_x : meridPartialX0 Vρ x₀ ρ = -f'.im := by
      have h := ((-Complex.imCLM).hasFDerivAt.comp_hasDerivAt x₀ hd₁).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ (by simp [hVρ, hemb_apply] : Vρ t ρ = -(f (emb (t, ρ))).im))
      simpa [meridPartialX0_def] using h.deriv
    have hVρ_r : meridPartialRho Vρ x₀ ρ = -f'.re := by
      have h := ((-Complex.imCLM).hasFDerivAt.comp_hasDerivAt ρ hd₂).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ (by simp [hVρ, hemb_apply] : Vρ x₀ r = -(f (emb (x₀, r))).im))
      simpa [meridPartialRho_def] using h.deriv
    change meridPartialX0 V₀ x₀ ρ + meridPartialRho Vρ x₀ ρ = 0 ∧
      meridPartialRho V₀ x₀ ρ = meridPartialX0 Vρ x₀ ρ
    rw [hV₀_x, hV₀_r, hVρ_x, hVρ_r]
    exact ⟨by ring, rfl⟩
  refine ⟨hcd0, hcd1, hsys, fun x hx ↦ ?_⟩
  exact (isAlphaAxialFieldAt_two_fueterMeridField_iff hx
    (hcd0.contDiffAt.differentiableAt (by simp))
    (hcd1.contDiffAt.differentiableAt (by simp))).mpr (hsys (x 0) (cylRho x))

private lemma fourierFueter_merid_eq_complex {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) (x₀ ρ : ℝ) :
    fourierFueterCosMeridV0 η x₀ ρ =
      (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos ((⟨x₀, ρ⟩ : ℂ) * (τ : ℂ))).re ∧
    fourierFueterCosMeridVRho η x₀ ρ =
      -(∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos ((⟨x₀, ρ⟩ : ℂ) * (τ : ℂ))).im ∧
    fourierFueterSinMeridV0 η x₀ ρ =
      (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin ((⟨x₀, ρ⟩ : ℂ) * (τ : ℂ))).re ∧
    fourierFueterSinMeridVRho η x₀ ρ =
      -(∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin ((⟨x₀, ρ⟩ : ℂ) * (τ : ℂ))).im := by
  set z : ℂ := ⟨x₀, ρ⟩
  obtain ⟨hFc_int, hFs_int, _, _⟩ := hasDerivAt_complexFourierCosSin hR hint hsupp z
  have hcos_pt (τ : ℝ) :
      ((η τ : ℂ) * Complex.cos (z * (τ : ℂ))).re = η τ * Real.cosh (ρ * τ) * Real.cos (x₀ * τ) ∧
      ((η τ : ℂ) * Complex.cos (z * (τ : ℂ))).im =
        -(η τ * Real.sinh (ρ * τ) * Real.sin (x₀ * τ)) := by
    have hzτ : z * (τ : ℂ) = ((x₀ * τ : ℝ) : ℂ) + ((ρ * τ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    have hcos_eq : Complex.cos (z * (τ : ℂ)) =
        ⟨Real.cos (x₀ * τ) * Real.cosh (ρ * τ), -(Real.sin (x₀ * τ) * Real.sinh (ρ * τ))⟩ := by
      rw [hzτ, Complex.cos_add_mul_I]
      apply Complex.ext <;> simp [-Complex.ofReal_mul, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
        Complex.sinh_ofReal_im]
    rw [hcos_eq]
    exact ⟨by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring,
      by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring⟩
  have hsin_pt (τ : ℝ) :
      ((η τ : ℂ) * Complex.sin (z * (τ : ℂ))).re = η τ * Real.cosh (ρ * τ) * Real.sin (x₀ * τ) ∧
      ((η τ : ℂ) * Complex.sin (z * (τ : ℂ))).im = η τ * Real.sinh (ρ * τ) * Real.cos (x₀ * τ) := by
    have hzτ : z * (τ : ℂ) = ((x₀ * τ : ℝ) : ℂ) + ((ρ * τ : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z]
    have hsin_eq : Complex.sin (z * (τ : ℂ)) =
        ⟨Real.sin (x₀ * τ) * Real.cosh (ρ * τ), Real.cos (x₀ * τ) * Real.sinh (ρ * τ)⟩ := by
      rw [hzτ, Complex.sin_add_mul_I]
      apply Complex.ext <;> simp [-Complex.ofReal_mul, Complex.cos_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
        Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re,
        Complex.sinh_ofReal_im]
    rw [hsin_eq]
    exact ⟨by simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring,
      by simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring⟩
  have hrc := (Complex.reCLM.integral_comp_comm hFc_int).symm
  have hic := ((-Complex.imCLM).integral_comp_comm hFc_int).symm
  have hrs := (Complex.reCLM.integral_comp_comm hFs_int).symm
  have his := (Complex.imCLM.integral_comp_comm hFs_int).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fourierFueterCosMeridV0, show (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * τ)).re =
      Complex.reCLM (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * τ)) from rfl, hrc]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ (hcos_pt τ).1.symm
  · rw [fourierFueterCosMeridVRho,
      show -(∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * τ)).im =
        (-Complex.imCLM) (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.cos (z * τ)) from rfl, hic]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    change _ = -((η τ : ℂ) * Complex.cos (z * τ)).im; rw [(hcos_pt τ).2, neg_neg]
  · rw [fourierFueterSinMeridV0, show (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * τ)).re =
      Complex.reCLM (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * τ)) from rfl, hrs]
    exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ (hsin_pt τ).1.symm
  · rw [fourierFueterSinMeridVRho,
      show (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * τ)).im =
        Complex.imCLM (∫ τ in Set.Ioi (0 : ℝ), (η τ : ℂ) * Complex.sin (z * τ)) from rfl, his]
    exact congrArg Neg.neg (setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ (hsin_pt τ).2.symm)

/-- The meridional components `(fourierFueterCosMeridV0 η, fourierFueterCosMeridVRho η)` satisfy
the meridian vector system `\label{Bryukhov-merid-vec}` (`IsMeridVecSystemAt`) everywhere. -/
theorem isMeridVecSystemAt_fourierFueterCos {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) (x₀ ρ : ℝ) :
    IsMeridVecSystemAt (fourierFueterCosMeridV0 η) (fourierFueterCosMeridVRho η) x₀ ρ :=
  (meridVecSystem_of_holomorphic_pair
    (fun z ↦ (hasDerivAt_complexFourierCosSin hR hint hsupp z).2.2.1.differentiableAt)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).1)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.1)).2.2.1 x₀ ρ

/-- The potential meridional field generated by the Fourier–Fueter cosine transform satisfies the
$\alpha = 2$ axial static potential field system (`IsAlphaAxialFieldAt 2`) at every point with
$\rho(x) > 0$. -/
theorem isAlphaAxialFieldAt_two_fourierFueterCos {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    IsAlphaAxialFieldAt 2
      (fueterMeridField (fourierFueterCosMeridV0 η) (fourierFueterCosMeridVRho η)) x :=
  (meridVecSystem_of_holomorphic_pair
    (fun z ↦ (hasDerivAt_complexFourierCosSin hR hint hsupp z).2.2.1.differentiableAt)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).1)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.1)).2.2.2 x hx

/-- The meridional components `(fourierFueterSinMeridV0 η, fourierFueterSinMeridVRho η)` satisfy
the meridian vector system (`IsMeridVecSystemAt`) everywhere. -/
theorem isMeridVecSystemAt_fourierFueterSin {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0) (x₀ ρ : ℝ) :
    IsMeridVecSystemAt (fourierFueterSinMeridV0 η) (fourierFueterSinMeridVRho η) x₀ ρ :=
  (meridVecSystem_of_holomorphic_pair
    (fun z ↦ (hasDerivAt_complexFourierCosSin hR hint hsupp z).2.2.2.differentiableAt)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.2.1)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.2.2)).2.2.1 x₀ ρ

/-- The potential meridional field generated by the Fourier–Fueter sine transform satisfies the
$\alpha = 2$ axial static potential field system (`IsAlphaAxialFieldAt 2`) at every point with
$\rho(x) > 0$. -/
theorem isAlphaAxialFieldAt_two_fourierFueterSin {η : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hint : IntegrableOn η (Set.Ioo 0 R)) (hsupp : ∀ τ ≥ R, η τ = 0)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : 0 < cylRho x) :
    IsAlphaAxialFieldAt 2
      (fueterMeridField (fourierFueterSinMeridV0 η) (fourierFueterSinMeridVRho η)) x :=
  (meridVecSystem_of_holomorphic_pair
    (fun z ↦ (hasDerivAt_complexFourierCosSin hR hint hsupp z).2.2.2.differentiableAt)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.2.1)
    (fun a b ↦ (fourierFueter_merid_eq_complex hR hint hsupp a b).2.2.2)).2.2.2 x hx

/-! ### 3. Quaternionic Bessel Functions $J_n$ and Order-Zero Meridional Vector Field -/

/-- Every integer-order quaternionic Bessel function $J_n(x)$ (`quatBesselJ n`) is radially
holomorphic on $\{x \in \mathbb{H} \mid \rho(x) > 0\}$. -/
theorem isRadiallyHolomorphicOn_quatBesselJ (n : ℕ) :
    IsRadiallyHolomorphicOn (quatBesselJ n) {x : ℍ | 0 < quatRho x} :=
  isRadiallyHolomorphicOn_of_sliceEmbed fun x hx ↦
    ⟨hx, Complex.besselJ (n : ℂ), _,
      by simpa using Complex.hasDerivAt_besselJ_int (n : ℤ) ⟨x.re, quatRho x⟩,
      Eventually.of_forall fun z ↦
        quatBesselJ_sliceEmbed (quatUnitIm_mem_imaginaryUnitSphere hx) n z⟩

/-- Radial derivative of integer-order quaternionic Bessel functions on $\{\rho > 0\}$:
$J_0'(x) = -J_1(x)$ and $J_{n+1}'(x) = \frac{1}{2}(J_n(x) - J_{n+2}(x))$. -/
theorem radialDeriv_quatBesselJ (n : ℕ) {x : ℍ} (hx : 0 < quatRho x) :
    radialDeriv (quatBesselJ n) x =
      if n = 0 then -quatBesselJ 1 x
      else (2⁻¹ : ℝ) • (quatBesselJ (n - 1) x - quatBesselJ (n + 1) x) := by
  have hI := quatUnitIm_mem_imaginaryUnitSphere hx
  have hd : HasDerivAt (Complex.besselJ (n : ℂ))
      ((Complex.besselJ (((n : ℤ) : ℂ) - 1) ⟨x.re, quatRho x⟩ -
        Complex.besselJ (((n : ℤ) : ℂ) + 1) ⟨x.re, quatRho x⟩) / 2) ⟨x.re, quatRho x⟩ := by
    simpa using Complex.hasDerivAt_besselJ_int (n : ℤ) ⟨x.re, quatRho x⟩
  rw [radialDeriv_eq_of_sliceEmbed hx hd
    (Eventually.of_forall fun z ↦ quatBesselJ_sliceEmbed hI n z)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    have hc1 : (((0 : ℕ) : ℤ) : ℂ) - 1 = -1 := by norm_num
    have hc2 : (((0 : ℕ) : ℤ) : ℂ) + 1 = ((1 : ℕ) : ℂ) := by norm_num
    have hneg1 : Complex.besselJ (-1 : ℂ) ⟨x.re, quatRho x⟩ =
        -Complex.besselJ ((1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩ := by
      simpa using Complex.besselJ_neg_int (1 : ℤ) ⟨x.re, quatRho x⟩
    rw [hc1, hc2, hneg1,
      show (-Complex.besselJ ((1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩ -
          Complex.besselJ ((1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩) / 2 =
        -Complex.besselJ ((1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩ by ring,
      Quaternion.sliceEmbed_neg, ← quatBesselJ_sliceEmbed hI 1, ← eq_sliceEmbed_quatUnitIm hx]
  · simp only [hn.ne', ↓reduceIte]
    have hm1 : ((n : ℤ) : ℂ) - 1 = ((n - 1 : ℕ) : ℂ) := by
      have : 1 ≤ n := hn; push_cast [this]; ring
    have hp1 : ((n : ℤ) : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hm1, hp1, show (Complex.besselJ ((n - 1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩ -
          Complex.besselJ ((n + 1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩) / 2 =
        (2⁻¹ : ℝ) • (Complex.besselJ ((n - 1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩ -
          Complex.besselJ ((n + 1 : ℕ) : ℂ) ⟨x.re, quatRho x⟩) by
        rw [Complex.real_smul]; push_cast; ring,
      Quaternion.sliceEmbed_smul, Quaternion.sliceEmbed_sub, ← quatBesselJ_sliceEmbed hI,
      ← quatBesselJ_sliceEmbed hI, ← eq_sliceEmbed_quatUnitIm hx]

/-- Every conjugated quaternionic Bessel function $x \mapsto \overline{J_n(x)}$ is radially
anti-holomorphic on $\{x \in \mathbb{H} \mid \rho(x) > 0\}$. -/
theorem isRadiallyAntiHolomorphicOn_star_quatBesselJ (n : ℕ) :
    IsRadiallyAntiHolomorphicOn (fun x ↦ star (quatBesselJ n x)) {x : ℍ | 0 < quatRho x} :=
  (isRadiallyAntiHolomorphicOn_star_iff _ _).mpr (isRadiallyHolomorphicOn_quatBesselJ n)

/-- Longitudinal meridional component $V_0(x_0, \rho) =
\int_0^1 \frac{\cosh(\rho\tau)}{\sqrt{1 - \tau^2}} \cos(x_0\tau)\,d\tau$ of the order-zero Bessel
meridional field Example (Section 5, lines 1787–1788). -/
noncomputable def besselZeroMeridV0 (x₀ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, Real.cosh (ρ * τ) / Real.sqrt (1 - τ ^ 2) * Real.cos (x₀ * τ)

/-- Radial meridional component $V_\rho(x_0, \rho) =
\int_0^1 \frac{\sinh(\rho\tau)}{\sqrt{1 - \tau^2}} \sin(x_0\tau)\,d\tau$ of the order-zero Bessel
meridional field Example (Section 5, lines 1788–1790). -/
noncomputable def besselZeroMeridVRho (x₀ ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, Real.sinh (ρ * τ) / Real.sqrt (1 - τ ^ 2) * Real.sin (x₀ * τ)

private lemma chebyshevWeight_zero_integrableOn :
    IntegrableOn (chebyshevWeight 0) (Set.Ioo (0 : ℝ) 1) ∧
    ∀ τ ≥ (1 : ℝ), chebyshevWeight 0 τ = 0 := by
  refine ⟨integrableOn_inv_sqrt_one_sub_sq_Ioo.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioo,
    fun τ hτ ↦ ?_⟩
  · simp [chebyshevWeight_def, hτ.1.le, hτ.2]
  · simp [chebyshevWeight_def, not_lt_of_ge hτ]

private lemma besselZeroMerid_eq_fourierFueterCos (x₀ ρ : ℝ) :
    besselZeroMeridV0 x₀ ρ = fourierFueterCosMeridV0 (chebyshevWeight 0) x₀ ρ ∧
    besselZeroMeridVRho x₀ ρ = fourierFueterCosMeridVRho (chebyshevWeight 0) x₀ ρ := by
  have hconv (f : ℝ → ℝ) :
      ∫ τ in (0 : ℝ)..1, f τ / Real.sqrt (1 - τ ^ 2) =
        ∫ τ in Set.Ioi (0 : ℝ), chebyshevWeight 0 τ * f τ := by
    have hsupp : Set.EqOn (fun τ ↦ chebyshevWeight 0 τ * f τ)
        (Set.indicator (Set.Ioo (0 : ℝ) 1) (fun τ ↦ f τ / Real.sqrt (1 - τ ^ 2)))
        (Set.Ioi (0 : ℝ)) := by
      intro τ hτ
      by_cases h1 : τ < 1
      · have hmem : τ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ, h1⟩
        simp [Set.indicator_of_mem hmem, chebyshevWeight_def, hτ.le, h1, div_eq_mul_inv, mul_comm]
      · simp [chebyshevWeight_def, h1]
    rw [setIntegral_congr_fun measurableSet_Ioi hsupp, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr Set.Ioo_subset_Ioi_self, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  refine ⟨?_, ?_⟩
  · simpa [besselZeroMeridV0, fourierFueterCosMeridV0, mul_assoc, mul_div_right_comm] using
      hconv (fun τ ↦ Real.cosh (ρ * τ) * Real.cos (x₀ * τ))
  · simpa [besselZeroMeridVRho, fourierFueterCosMeridVRho, mul_assoc, mul_div_right_comm] using
      hconv (fun τ ↦ Real.sinh (ρ * τ) * Real.sin (x₀ * τ))

/-- Exact real-part identity $V_0(x_0, \rho) = \frac{\pi}{2} \mathrm{Re}\,J_0(x_0 + i\rho)$ for all
$x_0, \rho \in \mathbb{R}$. -/
theorem besselZeroMeridV0_eq_re_besselJ (x₀ ρ : ℝ) :
    besselZeroMeridV0 x₀ ρ = (Real.pi / 2) * (Complex.besselJ 0 ⟨x₀, ρ⟩).re := by
  obtain ⟨hint0, hsupp0⟩ := chebyshevWeight_zero_integrableOn
  set I0 : ℍ := ⟨0, 1, 0, 0⟩
  have hI0 : I0 ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  have heq := fourierFueterCos_chebyshevWeight_eq_quatBesselJ 0 (Quaternion.sliceEmbed I0 ⟨x₀, ρ⟩)
  rw [Nat.mul_zero, (fourierFueter_sliceEmbed_eq zero_le_one hint0 hsupp0 hI0 ⟨x₀, ρ⟩).1,
    quatBesselJ_sliceEmbed hI0 0 ⟨x₀, ρ⟩, pow_zero, mul_one, Nat.cast_zero,
    ← Quaternion.sliceEmbed_smul] at heq
  have hc := Quaternion.sliceEmbed_injective hI0 heq
  have hre := congrArg Complex.re hc
  rw [Complex.real_smul, Complex.re_ofReal_mul,
    ← (fourierFueter_merid_eq_complex zero_le_one hint0 hsupp0 x₀ ρ).1,
    ← (besselZeroMerid_eq_fourierFueterCos x₀ ρ).1] at hre
  exact hre.symm

/-- Exact imaginary-part identity $V_\rho(x_0, \rho) = -\frac{\pi}{2} \mathrm{Im}\,J_0(x_0 + i\rho)$
for all $x_0, \rho \in \mathbb{R}$. -/
theorem besselZeroMeridVRho_eq_neg_im_besselJ (x₀ ρ : ℝ) :
    besselZeroMeridVRho x₀ ρ = -(Real.pi / 2) * (Complex.besselJ 0 ⟨x₀, ρ⟩).im := by
  obtain ⟨hint0, hsupp0⟩ := chebyshevWeight_zero_integrableOn
  set I0 : ℍ := ⟨0, 1, 0, 0⟩
  have hI0 : I0 ∈ Quaternion.imaginaryUnitSphere := Quaternion.imI_mem_imaginaryUnitSphere
  have heq := fourierFueterCos_chebyshevWeight_eq_quatBesselJ 0 (Quaternion.sliceEmbed I0 ⟨x₀, ρ⟩)
  rw [Nat.mul_zero, (fourierFueter_sliceEmbed_eq zero_le_one hint0 hsupp0 hI0 ⟨x₀, ρ⟩).1,
    quatBesselJ_sliceEmbed hI0 0 ⟨x₀, ρ⟩, pow_zero, mul_one, Nat.cast_zero,
    ← Quaternion.sliceEmbed_smul] at heq
  have hc := Quaternion.sliceEmbed_injective hI0 heq
  have him := congrArg Complex.im hc
  rw [Complex.real_smul, Complex.im_ofReal_mul] at him
  have hff := (fourierFueter_merid_eq_complex zero_le_one hint0 hsupp0 x₀ ρ).2.1
  have hbess := (besselZeroMerid_eq_fourierFueterCos x₀ ρ).2
  linarith

private lemma besselZeroMerid_bundle :
    ContDiff ℝ ⊤ (Function.uncurry besselZeroMeridV0) ∧
    ContDiff ℝ ⊤ (Function.uncurry besselZeroMeridVRho) ∧
    (∀ x₀ ρ : ℝ, IsMeridVecSystemAt besselZeroMeridV0 besselZeroMeridVRho x₀ ρ) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), 0 < cylRho x →
      IsAlphaAxialFieldAt 2 (fueterMeridField besselZeroMeridV0 besselZeroMeridVRho) x) := by
  refine meridVecSystem_of_holomorphic_pair (f := fun z ↦ ((Real.pi / 2 : ℝ) : ℂ) *
      Complex.besselJ 0 z) (fun z ↦ ?_) (fun x₀ ρ ↦ ?_) (fun x₀ ρ ↦ ?_)
  · have hb : DifferentiableAt ℂ (Complex.besselJ 0) z := by
      simpa using (Complex.hasDerivAt_besselJ_int 0 z).differentiableAt
    exact hb.const_mul ((Real.pi / 2 : ℝ) : ℂ)
  · rw [besselZeroMeridV0_eq_re_besselJ, Complex.re_ofReal_mul]
  · rw [besselZeroMeridVRho_eq_neg_im_besselJ, Complex.im_ofReal_mul]; ring

/-- Smoothness (`ContDiff ℝ ⊤`) of `besselZeroMeridV0` on $\mathbb{R}^2$. -/
theorem contDiff_besselZeroMeridV0 : ContDiff ℝ ⊤ (Function.uncurry besselZeroMeridV0) :=
  besselZeroMerid_bundle.1

/-- Smoothness (`ContDiff ℝ ⊤`) of `besselZeroMeridVRho` on $\mathbb{R}^2$. -/
theorem contDiff_besselZeroMeridVRho : ContDiff ℝ ⊤ (Function.uncurry besselZeroMeridVRho) :=
  besselZeroMerid_bundle.2.1

/-- `(besselZeroMeridV0, besselZeroMeridVRho)` satisfies the meridian vector field system
`\label{Bryukhov-merid-vec}` (`IsMeridVecSystemAt`) at every $(x_0, \rho) \in \mathbb{R}^2$. -/
theorem isMeridVecSystemAt_besselZeroMerid (x₀ ρ : ℝ) :
    IsMeridVecSystemAt besselZeroMeridV0 besselZeroMeridVRho x₀ ρ :=
  besselZeroMerid_bundle.2.2.1 x₀ ρ

/-- The order-zero Bessel meridional vector field `fueterMeridField besselZeroMeridV0
besselZeroMeridVRho` satisfies the $\alpha = 2$ axial static potential field system
(`IsAlphaAxialFieldAt 2`) at every $x \in \mathbb{R}^4$ with $\rho(x) > 0$. -/
theorem isAlphaAxialFieldAt_two_besselZeroMerid {x : EuclideanSpace ℝ (Fin 4)}
    (hx : 0 < cylRho x) :
    IsAlphaAxialFieldAt 2 (fueterMeridField besselZeroMeridV0 besselZeroMeridVRho) x :=
  besselZeroMerid_bundle.2.2.2 x hx

end Papers.arxiv_2111_01580
