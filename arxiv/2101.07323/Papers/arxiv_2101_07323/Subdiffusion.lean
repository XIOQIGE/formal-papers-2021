module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Alegría, Juan C. Pozo, "Non-local
   in time telegraph equations and very slowly growing variances", arXiv:2101.07323 (v1),
   https://arxiv.org/abs/2101.07323, DOI: https://doi.org/10.1090/proc/15390.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07323.PCSubordinator
public import Papers.arxiv_2101_07323.UltraslowKernels
public import PaperLib.Analysis.Asymptotics.Tauberian.KaramataFeller
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Kernel
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Basic
import TauCeti.Analysis.CompletelyMonotone.FiniteDifference.Laplace
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Subordinated Non-Local Subdiffusion, Mean Square Displacement, and Ultraslow Regimes

Formalization of Section 4 (``, ``) of `arXiv:2101.07323v1`
under standard Lean axioms:

- Isotropic $d$-dimensional heat kernel law `heatFundamentalLaw`, measurability in operational
  time $\tau$, characteristic function, and subordinated probability law
  `subdiffusionFundamentalLaw`.
- Spatial Fourier-mode non-local subdiffusion equation `IsSubdiffusionFundamentalCharFun` solved by
  `subdiffusionFundamentalLaw`.
- Mean square displacement `subdiffusionMSD`, exact identity $M(t) = 2d(1 * \ell)(t)$,
  positivity and strict monotonicity on $[0, \infty)$, and Laplace transform
  $\widehat{M}(s) = \frac{2d}{s}\widehat{\ell}(s)$.
- Karamata–Feller Tauberian asymptotics for $M(t)$ at $+\infty$, weighted distributed-order
  $(\mathcal{PC})$ kernel criterion (`weightedDistOrderKernel`), and ultraslow subdiffusion growth
  rates relative to $\log t$ for $(\phi_n, \psi_n)$, $(\phi_1^\delta, \psi_1^\delta)$, and
  $(\phi_n^\delta, \psi_n^\delta)$.

## Main declarations

- `Papers.arxiv_2101_07323.isProbabilityMeasure_heatFundamentalLaw`,
  `Papers.arxiv_2101_07323.measurable_heatFundamentalLaw`,
  `Papers.arxiv_2101_07323.charFun_heatFundamentalLaw`
- `Papers.arxiv_2101_07323.IsPCKernelPair.isProbabilityMeasure_subdiffusionFundamentalLaw`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.charFun_subdiffusionFundamentalLaw`
- `Papers.arxiv_2101_07323.IsSubdiffusionFundamentalCharFun` and
  `IsPCKernelPair.isSubdiffusionFundamentalCharFun_subdiffusionFundamentalLaw`
- `Papers.arxiv_2101_07323.integral_norm_sq_heatFundamentalLaw`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_eq_zero_of_nonpos`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.subdiffusionMSD_eq_two_mul_dim_conv_one`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.subdiffusionMSD_nonneg`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.subdiffusionMSD_pos`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.monotoneOn_subdiffusionMSD`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.strictMonoOn_subdiffusionMSD`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.integrableOn_exp_mul_subdiffusionMSD`,
  `Papers.arxiv_2101_07323.IsPCKernelPair.realLaplaceTransform_subdiffusionMSD`
- `Papers.arxiv_2101_07323.IsPCKernelPair.subdiffusionMSD_asymp_atTop`,
  `Papers.arxiv_2101_07323.weightedDistOrderKernel`,
  `Papers.arxiv_2101_07323.isPCKernel_weightedDistOrderKernel`
- `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowConj_isLittleO_log`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowBaseConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowBaseConj_isLittleO_log`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowPowerConj_asymp_atTop`,
  `Papers.arxiv_2101_07323.subdiffusionMSD_ultraslowPowerConj_isLittleO_log`

## Source correspondence

In `Non-local-Tele-_Alegria-Pozo_-Accepted-Version.tex`
(`arXiv:2101.07323v1`), Section 4 (``, ``, lines 690–721):

- Subordinated subdiffusion fundamental law, spatial Fourier-mode equation, and mean square
  displacement: `subdiffusionFundamentalLaw`, `IsSubdiffusionFundamentalCharFun`,
  `IsPCKernelPair.isSubdiffusionFundamentalCharFun_subdiffusionFundamentalLaw`,
  `IsPCKernelPair.subdiffusionMSD_eq_two_mul_dim_conv_one`,
  `IsPCKernelPair.strictMonoOn_subdiffusionMSD`.
- Asymptotics of MSD, weighted distributed-order kernels, and ultraslow logarithmic regimes:
  `IsPCKernelPair.subdiffusionMSD_asymp_atTop`, `isPCKernel_weightedDistOrderKernel`,
  `subdiffusionMSD_ultraslowConj_asymp_atTop`, `subdiffusionMSD_ultraslowConj_isLittleO_log`,
  `subdiffusionMSD_ultraslowBaseConj_asymp_atTop`,
  `subdiffusionMSD_ultraslowBaseConj_isLittleO_log`,
  `subdiffusionMSD_ultraslowPowerConj_asymp_atTop`,
  `subdiffusionMSD_ultraslowPowerConj_isLittleO_log`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2101_07323

open Asymptotics Filter LaplaceTransform MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-! ### 1. Heat Kernel and Subdiffusion Law API -/

/-- The $d$-dimensional heat kernel law $\mathcal{N}(0, 2\tau I_d)$ on
`EuclideanSpace ℝ (Fin d)` is a probability measure for every operational time $\tau \ge 0$. -/
theorem isProbabilityMeasure_heatFundamentalLaw (d : ℕ) (τ : ℝ≥0) :
    IsProbabilityMeasure (heatFundamentalLaw d τ) := by
  rw [heatFundamentalLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.aemeasurable).mpr inferInstance

/-- Measurable dependence of the $d$-dimensional heat kernel law `heatFundamentalLaw d τ` on
operational time $\tau \in \mathbb{R}_{\ge 0}$. -/
theorem measurable_heatFundamentalLaw (d : ℕ) : Measurable (heatFundamentalLaw d) := by
  have hpi : Measurable fun τ : ℝ≥0 ↦
      Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ) := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (μ := fun τ : ℝ≥0 ↦ Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ))
      (S := pi univ '' pi univ fun _ : Fin d ↦ {s : Set ℝ | MeasurableSet s}) ?_ ?_ ?_
    · exact generateFrom_pi.symm
    · exact isPiSystem_pi
    · rintro _ ⟨s, hs, rfl⟩
      have h_eq : (fun τ : ℝ≥0 ↦
            (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ)) (pi univ s)) =
          fun τ : ℝ≥0 ↦ ∏ i : Fin d, gaussianReal (0 : ℝ) (2 * τ) (s i) := by
        ext τ
        exact Measure.pi_pi _ s
      rw [h_eq]
      refine Finset.measurable_fun_prod Finset.univ fun i _ ↦ ?_
      have hs_i : MeasurableSet (s i) := hs i trivial
      exact (Measure.measurable_coe hs_i).comp
        (measurable_gaussianReal.comp
          (measurable_const.prodMk (measurable_const.mul measurable_id)))
  rw [show heatFundamentalLaw d = fun τ : ℝ≥0 ↦
      (Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ)).map
        (EuclideanSpace.equiv (Fin d) ℝ).symm from
      funext fun τ ↦ heatFundamentalLaw_def d τ]
  exact (Measure.measurable_map _
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable).comp hpi

/-- Exact characteristic function of the $d$-dimensional heat kernel law:
$\mathbb{E}[\exp(\mathrm{i}\langle X_\tau, \xi\rangle)] = \mathrm{e}^{-\tau \lVert\xi\rVert^2}$. -/
theorem charFun_heatFundamentalLaw (d : ℕ) (τ : ℝ≥0) (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (heatFundamentalLaw d τ) ξ = (Real.exp (-(τ : ℝ) * ‖ξ‖ ^ 2) : ℂ) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
  rw [charFun_apply, heatFundamentalLaw_def]
  have he_m : AEMeasurable e (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)) :=
    e.continuous.measurable.aemeasurable
  have hchar_m : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I))
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)).map e) :=
    (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const))).mul
        continuous_const)).aestronglyMeasurable
  rw [integral_map he_m hchar_m]
  have hsplit : (fun y : Fin d → ℝ ↦ Complex.exp ((⟪e y, ξ⟫ : ℂ) * Complex.I)) =
      fun y : Fin d → ℝ ↦ ∏ i : Fin d, Complex.exp ((ξ i : ℂ) * (y i : ℂ) * Complex.I) := by
    ext y
    have hinner : ⟪e y, ξ⟫ = ∑ i : Fin d, ξ i * y i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [e]
    rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Complex.ofReal_mul]
  rw [hsplit, MeasureTheory.integral_fintype_prod_eq_prod
    (fun (i : Fin d) (z : ℝ) ↦ Complex.exp ((ξ i : ℂ) * (z : ℂ) * Complex.I))]
  have hcoord : ∀ i : Fin d,
      (∫ x : ℝ, Complex.exp ((ξ i : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 (2 * τ)) =
        Complex.exp (-(τ : ℂ) * (ξ i : ℂ) ^ 2) := fun i ↦ by
    rw [← charFun_apply_real, charFun_gaussianReal]
    congr 1
    push_cast
    ring
  simp_rw [hcoord, ← Complex.exp_sum]
  rw [Complex.ofReal_exp]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq]
  push_cast
  rw [Finset.mul_sum]

/-- For every $(k, \ell) \in (\mathcal{PC})$ and $t \in \mathbb{R}$,
`subdiffusionFundamentalLaw d ℓ t` is a probability measure on `EuclideanSpace ℝ (Fin d)`. -/
theorem IsPCKernelPair.isProbabilityMeasure_subdiffusionFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (d : ℕ) (t : ℝ) :
    IsProbabilityMeasure (subdiffusionFundamentalLaw d ℓ t) := by
  have : IsProbabilityMeasure (pcSubordinatorLaw ℓ t) :=
    h.isProbabilityMeasure_pcSubordinatorLaw t
  have : ∀ τ : ℝ≥0, IsProbabilityMeasure (heatFundamentalLaw d τ) :=
    fun τ ↦ isProbabilityMeasure_heatFundamentalLaw d τ
  refine ⟨?_⟩
  rw [subdiffusionFundamentalLaw_def,
    Measure.bind_apply MeasurableSet.univ (measurable_heatFundamentalLaw d).aemeasurable]
  simp

/-- Exact characteristic function of the subordinated $d$-dimensional subdiffusion law for
$t \ge 0$:
$\mathbb{E}[\exp(\mathrm{i}\langle X(t), \xi\rangle)] = 1 - \lVert\xi\rVert^2
(1 * r_{\lVert\xi\rVert^2})(t)$. -/
theorem IsPCKernelPair.charFun_subdiffusionFundamentalLaw {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {d : ℕ} {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (subdiffusionFundamentalLaw d ℓ t) ξ =
      (pcSubordinatorLaplace ℓ t (‖ξ‖ ^ 2) : ℂ) := by
  have : IsProbabilityMeasure (subdiffusionFundamentalLaw d ℓ t) :=
    h.isProbabilityMeasure_subdiffusionFundamentalLaw d t
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I)) (subdiffusionFundamentalLaw d ℓ t) := by
    refine Integrable.of_bound
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const))).mul
          continuous_const)).aestronglyMeasurable) 1 (Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  rw [subdiffusionFundamentalLaw_def] at hint
  rw [charFun_apply, subdiffusionFundamentalLaw_def,
    Measure.integral_bind (measurable_heatFundamentalLaw d).aemeasurable hint]
  simp_rw [← charFun_apply, charFun_heatFundamentalLaw]
  rw [integral_complex_ofReal]
  congr 1
  have heq : (fun τ : ℝ≥0 ↦ Real.exp (-(τ : ℝ) * ‖ξ‖ ^ 2)) =
      fun τ : ℝ≥0 ↦ Real.exp (-(‖ξ‖ ^ 2) * (τ : ℝ)) := funext fun τ ↦ by ring_nf
  rw [heq, h.integral_exp_neg_mul_pcSubordinatorLaw ht (sq_nonneg ‖ξ‖)]

/-! ### 2. Spatial Fourier-Mode Subdiffusion PDE -/

/-- Spatial Fourier-mode formulation of the non-local subdiffusion equation
$\partial_t (k * (u - u_0)) - \Delta u = 0$ with $u_0 = \delta_0$: for every spatial frequency
$\xi \in \mathbb{R}^d$, $t \mapsto \varphi(t, \xi)$ is continuous on $[0, \infty)$ with
$\varphi(0, \xi) = 1$, the convolution integrand for $G_c := k * (\varphi(\cdot, \xi) - 1)$ is
integrable on $[0, t]$ for every $t > 0$, $G_c$ is continuous on $[0, \infty)$ with right limit
$0$ at $0^+$, and for every $t > 0$ the function $G_c$ is differentiable at $t$ and satisfies
$\partial_t (k * (\varphi(\cdot, \xi) - 1))(t) + \lVert\xi\rVert^2 \varphi(t, \xi) = 0$. -/
def IsSubdiffusionFundamentalCharFun {d : ℕ} (k : ℝ → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ ξ : EuclideanSpace ℝ (Fin d),
    ContinuousOn (fun t ↦ φ t ξ) (Ici 0) ∧
      φ 0 ξ = 1 ∧
      (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) ξ - 1)) (Icc 0 t) volume) ∧
      ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) (Ici 0) ∧
      Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ t > 0,
        DifferentiableAt ℝ
            (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t ∧
          deriv (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t +
            (‖ξ‖ ^ 2 : ℂ) * φ t ξ = 0

theorem isSubdiffusionFundamentalCharFun_def {d : ℕ} (k : ℝ → ℝ)
    (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) :
    IsSubdiffusionFundamentalCharFun k φ =
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        ContinuousOn (fun t ↦ φ t ξ) (Ici 0) ∧
          φ 0 ξ = 1 ∧
          (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) ξ - 1)) (Icc 0 t) volume) ∧
          ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) (Ici 0) ∧
          Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))
            (𝓝[>] 0) (𝓝 0) ∧
          ∀ t > 0,
            DifferentiableAt ℝ
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t ∧
              deriv (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t +
                (‖ξ‖ ^ 2 : ℂ) * φ t ξ = 0 := by rfl

theorem isSubdiffusionFundamentalCharFun_iff {d : ℕ} {k : ℝ → ℝ}
    {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℂ} :
    IsSubdiffusionFundamentalCharFun k φ ↔
      ∀ ξ : EuclideanSpace ℝ (Fin d),
        ContinuousOn (fun t ↦ φ t ξ) (Ici 0) ∧
          φ 0 ξ = 1 ∧
          (∀ t > 0, IntegrableOn (fun s ↦ (k s : ℂ) * (φ (t - s) ξ - 1)) (Icc 0 t) volume) ∧
          ContinuousOn (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) (Ici 0) ∧
          Tendsto (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1))
            (𝓝[>] 0) (𝓝 0) ∧
          ∀ t > 0,
            DifferentiableAt ℝ
                (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t ∧
              deriv (complexHalfLineConv (fun s ↦ (k s : ℂ)) (fun s ↦ φ s ξ - 1)) t +
                (‖ξ‖ ^ 2 : ℂ) * φ t ξ = 0 := by rfl

private lemma locallyIntegrableOn_Ici_iff {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} :
    LocallyIntegrableOn f (Ici (0 : ℝ)) volume ↔
      ∀ T ≥ (0 : ℝ), IntegrableOn f (Icc 0 T) volume := by
  refine ⟨fun hf _ _ ↦ hf.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc,
    fun hf x hx ↦ ?_⟩
  refine ⟨Icc 0 (x + 1), ?_, hf (x + 1) (by linarith [mem_Ici.mp hx])⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iio (x + 1), Iio_mem_nhds (by linarith), fun y hy ↦ ⟨hy.2, hy.1.le⟩⟩

private lemma conv_left_scalarResolvent_eq_pcSubordinatorLaplace {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) {u s : ℝ} (hu : 0 < u) (hs : 0 ≤ s) :
    halfLineConv k (scalarResolvent s ℓ) u = pcSubordinatorLaplace ℓ u s := by
  have hsum := (h.add_const_scalarResolvent hs).conv_eq_one hu
  have hr_loc := locallyIntegrableOn_scalarResolvent s h.locIntegrable_right
  have hsum_int : ∫ y in Icc 0 u, (k y + s) * scalarResolvent s ℓ (u - y) = 1 := by
    simpa only [halfLineConv_apply] using hsum
  have htot_i : IntegrableOn (fun y ↦ (k y + s) * scalarResolvent s ℓ (u - y)) (Icc 0 u) :=
    not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans hsum_int)
  have hsr_i : IntegrableOn (fun y ↦ s * scalarResolvent s ℓ (u - y)) (Icc 0 u) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hu.le]
    have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.le).mpr
      (locallyIntegrableOn_Ici_iff.mp hr_loc u hu.le)).comp_sub_left u
    exact ((by simpa only [sub_self, sub_zero] using hsub.symm :
      IntervalIntegrable (fun y ↦ scalarResolvent s ℓ (u - y)) volume 0 u)).const_mul s
  have hkr_i : IntegrableOn (fun y ↦ k y * scalarResolvent s ℓ (u - y)) (Icc 0 u) :=
    (htot_i.sub hsr_i).congr_fun (fun y _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Icc
  have hadd_fn : (fun y ↦ k y + s) = k + fun y ↦ s * (1 : ℝ → ℝ) y := funext fun _ ↦ by simp
  have hsr_i' : IntegrableOn
      (fun y ↦ (fun z ↦ s * (1 : ℝ → ℝ) z) y * scalarResolvent s ℓ (u - y)) (Icc 0 u) := by
    simpa using hsr_i
  rw [hadd_fn, halfLineConv_add_left hkr_i hsr_i', halfLineConv_const_mul] at hsum
  rw [pcSubordinatorLaplace_apply]
  linarith

/-- For every $(k, \ell) \in (\mathcal{PC})$ and dimension $d$, the characteristic function of
`subdiffusionFundamentalLaw d ℓ` solves the spatial Fourier-mode non-local subdiffusion equation
`IsSubdiffusionFundamentalCharFun k`. -/
theorem IsPCKernelPair.isSubdiffusionFundamentalCharFun_subdiffusionFundamentalLaw
    {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) (d : ℕ) :
    IsSubdiffusionFundamentalCharFun k
      (fun t ξ ↦ charFun (subdiffusionFundamentalLaw d ℓ t) ξ) := by
  intro ξ
  let s : ℝ := ‖ξ‖ ^ 2
  have hs : 0 ≤ s := sq_nonneg ‖ξ‖
  have hcont : ContinuousOn (fun t ↦ charFun (subdiffusionFundamentalLaw d ℓ t) ξ) (Ici 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (h.continuousOn_pcSubordinatorLaplace_t s)).congr
      fun t ht ↦ h.charFun_subdiffusionFundamentalLaw ht ξ
  have hzero : charFun (subdiffusionFundamentalLaw d ℓ 0) ξ = 1 := by
    rw [h.charFun_subdiffusionFundamentalLaw le_rfl ξ, pcSubordinatorLaplace_apply_zero,
      Complex.ofReal_one]
  have hconv0 : complexHalfLineConv (fun u ↦ (k u : ℂ))
      (fun u ↦ charFun (subdiffusionFundamentalLaw d ℓ u) ξ - 1) 0 = 0 := by
    rw [complexHalfLineConv_apply, Icc_self,
      Measure.restrict_eq_zero.mpr Real.volume_singleton, integral_zero_measure]
  have hconv_int : ∀ t > 0, IntegrableOn
      (fun y ↦ (k y : ℂ) * (charFun (subdiffusionFundamentalLaw d ℓ (t - y)) ξ - 1))
      (Icc 0 t) volume := fun t ht ↦ by
    have hk_int : IntegrableOn k (Icc 0 t) volume :=
      locallyIntegrableOn_Ici_iff.mp h.locIntegrable_left t ht.le
    have hsub_cont : ContinuousOn
        (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ (t - y)) ξ - 1) (Icc 0 t) :=
      (hcont.comp (continuous_const.sub continuous_id).continuousOn
        fun y (hy : y ∈ Icc 0 t) ↦ mem_Ici.mpr (sub_nonneg.mpr hy.2)).sub continuousOn_const
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hsub_cont
    refine (hk_int.norm.const_mul C).mono'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hk_int.aestronglyMeasurable).mul
        (hsub_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, Complex.norm_real, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _)
  let g : ℝ → ℝ := fun u ↦ pcSubordinatorLaplace ℓ (max u 0) s
  have hg_cont : Continuous g := by
    refine ContinuousOn.comp_continuous (h.continuousOn_pcSubordinatorLaplace_t s)
      (continuous_id.max continuous_const) fun u ↦ mem_Ici.mpr (le_max_right u 0)
  have hr_loc := locallyIntegrableOn_scalarResolvent s h.locIntegrable_right
  have hformula : ∀ u ∈ Ioi (0 : ℝ),
      complexHalfLineConv (fun y ↦ (k y : ℂ))
        (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ y) ξ - 1) u =
      ((-s * ∫ y in (0 : ℝ)..u, g y : ℝ) : ℂ) := fun u (hu : 0 < u) ↦ by
    have h_inner : complexHalfLineConv (fun y ↦ (k y : ℂ))
        (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ y) ξ - 1) u =
        (halfLineConv k (fun y ↦ pcSubordinatorLaplace ℓ y s - 1) u : ℂ) := by
      rw [complexHalfLineConv_apply, halfLineConv_apply]
      have hcongr : ∫ y in Icc 0 u,
            (k y : ℂ) * (charFun (subdiffusionFundamentalLaw d ℓ (u - y)) ξ - 1) =
          ∫ y in Icc 0 u, ((k y * (pcSubordinatorLaplace ℓ (u - y) s - 1) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Icc fun y hy ↦ ?_
        rw [h.charFun_subdiffusionFundamentalLaw (sub_nonneg.mpr hy.2) ξ]
        simp [s]
      rw [hcongr, integral_complex_ofReal]
    rw [h_inner]
    congr 1
    have hsub : (fun y ↦ pcSubordinatorLaplace ℓ y s - 1) =
        fun y ↦ (-s) * halfLineConv 1 (scalarResolvent s ℓ) y := by
      ext y; rw [pcSubordinatorLaplace_apply]; ring
    rw [hsub, halfLineConv_mul_const, halfLineConv_comm k,
      ← halfLineConv_one_assoc hr_loc h.locIntegrable_left u]
    have hcomm_kr : halfLineConv (scalarResolvent s ℓ) k = halfLineConv k (scalarResolvent s ℓ) :=
      funext fun y ↦ halfLineConv_comm (scalarResolvent s ℓ) k y
    rw [hcomm_kr]
    have hae : halfLineConv k (scalarResolvent s ℓ) =ᵐ[volume.restrict (Ici 0)] g := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
      dsimp only [g]
      rw [max_eq_left hy.le]
      exact conv_left_scalarResolvent_eq_pcSubordinatorLaplace h hy hs
    rw [halfLineConv_congr_ae_Ici (Eventually.of_forall fun _ ↦ rfl) hae u,
      halfLineConv_comm 1 g u, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hu.le]
    simp only [Pi.one_apply, mul_one]
  have hF_ext_cont : Continuous (fun u : ℝ ↦ ((-s * ∫ y in (0 : ℝ)..u, g y : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.mul (continuous_iff_continuousAt.mpr fun u ↦
      (hg_cont.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt))
  have hconv_cont : ContinuousOn (complexHalfLineConv (fun y ↦ (k y : ℂ))
      (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ y) ξ - 1)) (Ici 0) := by
    refine hF_ext_cont.continuousOn.congr fun u (hu : 0 ≤ u) ↦ ?_
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · dsimp only
      rw [hconv0, intervalIntegral.integral_same, mul_zero, Complex.ofReal_zero]
    · exact hformula u hu_pos
  have hconv_tendsto : Tendsto (complexHalfLineConv (fun y ↦ (k y : ℂ))
      (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ y) ξ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [hconv0] using
      (hconv_cont 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  refine ⟨hcont, hzero, hconv_int, hconv_cont, hconv_tendsto, fun t ht ↦ ?_⟩
  have hderiv_g : HasStrictDerivAt (fun u : ℝ ↦ -s * ∫ y in (0 : ℝ)..u, g y) (-s * g t) t :=
    (hg_cont.integral_hasStrictDerivAt 0 t).const_mul (-s)
  have hderiv_c : HasDerivAt (fun u : ℝ ↦ ((-s * ∫ y in (0 : ℝ)..u, g y : ℝ) : ℂ))
      ((-s * g t : ℝ) : ℂ) t :=
    hderiv_g.hasDerivAt.ofReal_comp
  have hderiv_conv : HasDerivAt
      (complexHalfLineConv (fun y ↦ (k y : ℂ))
        (fun y ↦ charFun (subdiffusionFundamentalLaw d ℓ y) ξ - 1))
      ((-s * g t : ℝ) : ℂ) t :=
    hderiv_c.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds ht) hformula)
  refine ⟨hderiv_conv.differentiableAt, ?_⟩
  dsimp only
  rw [hderiv_conv.deriv, h.charFun_subdiffusionFundamentalLaw ht.le ξ]
  dsimp only [g, s]
  rw [max_eq_left ht.le]
  push_cast
  ring

/-! ### 3. Mean Square Displacement -/

private lemma integrable_norm_sq_heatFundamentalLaw (d : ℕ) (τ : ℝ≥0) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (heatFundamentalLaw d τ) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
  rw [heatFundamentalLaw_def]
  have hfm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)).map e) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  refine (integrable_map_measure hfm e.continuous.measurable.aemeasurable).mpr ?_
  change Integrable (fun y : Fin d → ℝ ↦ ‖e y‖ ^ 2)
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ))
  have hcomp : (fun y : Fin d → ℝ ↦ ‖e y‖ ^ 2) = fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hcomp]
  refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
  have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal (0 : ℝ) (2 * τ)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
  exact MeasureTheory.integrable_comp_eval (i := i) (f := fun z : ℝ ↦ z ^ 2)
    (μ := fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ)) hsq

/-- Exact second moment of the $d$-dimensional heat kernel law:
$\int_{\mathbb{R}^d} \lVert x \rVert^2\,\mathrm{d}G_\tau(x) = 2 d \tau$. -/
theorem integral_norm_sq_heatFundamentalLaw (d : ℕ) (τ : ℝ≥0) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(heatFundamentalLaw d τ) = 2 * (d : ℝ) * (τ : ℝ) := by
  let e : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm
  have hfm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)).map e) :=
    (continuous_norm.pow 2).aestronglyMeasurable
  rw [heatFundamentalLaw_def, integral_map e.continuous.measurable.aemeasurable hfm]
  change ∫ y : Fin d → ℝ, ‖e y‖ ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (2 * τ)) = _
  have hcomp : (fun y : Fin d → ℝ ↦ ‖e y‖ ^ 2) = fun y : Fin d → ℝ ↦ ∑ i : Fin d, y i ^ 2 := by
    ext y; rw [EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hcomp, integral_finsetSum Finset.univ fun i _ ↦ ?_]
  · have hcoord : ∀ i : Fin d,
        (∫ y : Fin d → ℝ, y i ^ 2 ∂Measure.pi fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ)) =
          2 * (τ : ℝ) := fun i ↦ by
      rw [MeasureTheory.integral_comp_eval (i := i) (f := fun z : ℝ ↦ z ^ 2)
        (μ := fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ))
        (by fun_prop : Continuous fun z : ℝ ↦ z ^ 2).aestronglyMeasurable]
      have hvar := variance_eq_sub (μ := gaussianReal (0 : ℝ) (2 * τ)) (X := id)
        (memLp_id_gaussianReal 2)
      rw [variance_id_gaussianReal] at hvar
      simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hvar
      simpa using hvar.symm
    simp_rw [hcoord, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  · have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal (0 : ℝ) (2 * τ)) :=
      (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp (memLp_id_gaussianReal 2)
    exact MeasureTheory.integrable_comp_eval (i := i) (f := fun z : ℝ ↦ z ^ 2)
      (μ := fun _ : Fin d ↦ gaussianReal (0 : ℝ) (2 * τ)) hsq

/-- For nonpositive time $t \le 0$, the mean square displacement `subdiffusionMSD d ℓ t` is $0$. -/
theorem subdiffusionMSD_eq_zero_of_nonpos (d : ℕ) (ℓ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    subdiffusionMSD d ℓ t = 0 := by
  rw [subdiffusionMSD_apply, subdiffusionFundamentalLaw_def, pcSubordinatorLaw_of_nonpos ℓ ht,
    Measure.dirac_bind (measurable_heatFundamentalLaw d),
    integral_norm_sq_heatFundamentalLaw, NNReal.coe_zero, mul_zero]

/-- Exact mean square displacement formula $M(t) = 2d (1 * \ell)(t)$ for all $t \ge 0$ and
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.subdiffusionMSD_eq_two_mul_dim_conv_one {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (d : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    subdiffusionMSD d ℓ t = 2 * (d : ℝ) * halfLineConv 1 ℓ t := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      (subdiffusionFundamentalLaw d ℓ t) := by
    have hfm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        ((pcSubordinatorLaw ℓ t).bind (heatFundamentalLaw d)) :=
      (continuous_norm.pow 2).aestronglyMeasurable
    rw [subdiffusionFundamentalLaw_def,
      Measure.integrable_bind_iff (measurable_heatFundamentalLaw d) hfm]
    refine ⟨Eventually.of_forall (integrable_norm_sq_heatFundamentalLaw d), ?_⟩
    have hnorm : (fun τ : ℝ≥0 ↦ ∫ x : EuclideanSpace ℝ (Fin d), ‖‖x‖ ^ 2‖ ∂heatFundamentalLaw d τ) =
        fun τ : ℝ≥0 ↦ 2 * (d : ℝ) * (τ : ℝ) := by
      ext τ
      simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_norm_sq_heatFundamentalLaw d τ
    rw [hnorm]
    exact (h.integrable_coe_pcSubordinatorLaw ht).const_mul (2 * (d : ℝ))
  rw [subdiffusionFundamentalLaw_def] at hint
  rw [subdiffusionMSD_apply, subdiffusionFundamentalLaw_def,
    Measure.integral_bind (measurable_heatFundamentalLaw d).aemeasurable hint]
  simp_rw [integral_norm_sq_heatFundamentalLaw]
  rw [integral_const_mul, h.integral_coe_pcSubordinatorLaw ht]

private lemma tendsto_nhdsGT_zero_atTop_of_isPCKernelPair {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) : Tendsto k (𝓝[>] 0) atTop := by
  by_contra hno
  rw [Filter.tendsto_atTop] at hno
  push Not at hno
  rcases hno with ⟨M, hM⟩
  have hbd : ∀ t > 0, k t ≤ M := fun t ht ↦ by
    have hfreq := hM
    rw [Filter.frequently_iff] at hfreq
    obtain ⟨u, hu_mem, hu_lt⟩ := hfreq (Ioo_mem_nhdsGT ht)
    exact (h.antitoneOn_left hu_mem.1 ht hu_mem.2.le).trans hu_lt.le
  have hconv_le : ∀ t > 0, 1 ≤ max M 0 * halfLineConv 1 ℓ t := fun t ht ↦ by
    have h1 := h.conv_eq_one ht
    rw [← h1, halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have h_int : IntegrableOn (fun s ↦ k s * ℓ (t - s)) (Ioo 0 t) volume :=
      not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans (by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Icc, ← halfLineConv_apply, h1]))
    have h_ell : IntegrableOn (fun s ↦ max M 0 * ℓ (t - s)) (Ioo 0 t) volume := by
      refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Icc
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
      have hsub := ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
        (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right t ht.le)).comp_sub_left t
      exact ((by simpa only [sub_self, sub_zero] using hsub.symm :
        IntervalIntegrable (fun s ↦ ℓ (t - s)) volume 0 t)).const_mul (max M 0)
    have hae_nonneg : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ ℓ s := h.ae_nonneg_right
    have hae_sub : ∀ᵐ s ∂(volume.restrict (Ioo 0 t)), 0 ≤ ℓ (t - s) := by
      have hnull : volume ({u : ℝ | ¬ (0 ≤ ℓ u)} ∩ Ioi 0) = 0 := by
        rw [ae_iff, Measure.restrict_apply' measurableSet_Ioi] at hae_nonneg; exact hae_nonneg
      rw [ae_restrict_iff' measurableSet_Ioo, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_)
        ((Measure.measurePreserving_sub_left volume t).measure_preimage
          (NullMeasurableSet.of_null hnull) |>.trans hnull)
      rw [mem_ofPred_eq, Classical.not_imp] at hs
      exact ⟨hs.2, sub_pos.mpr hs.1.2⟩
    calc (∫ s in Ioo 0 t, k s * ℓ (t - s))
        ≤ ∫ s in Ioo 0 t, max M 0 * ℓ (t - s) := by
          refine setIntegral_mono_ae_restrict h_int h_ell ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sub] with s hs hℓs
          exact mul_le_mul_of_nonneg_right ((hbd s hs.1).trans (le_max_left M 0)) hℓs
      _ = max M 0 * halfLineConv 1 ℓ t := by
          rw [integral_const_mul, halfLineConv_apply, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
          simp only [Pi.one_apply, one_mul]
  have hcont : ContinuousWithinAt (fun t ↦ max M 0 * halfLineConv 1 ℓ t) (Ici 0) 0 :=
    (continuousOn_const.mul (continuousOn_halfLineConv_of_continuousOn_left
      continuousOn_const h.locIntegrable_right)) 0 le_rfl
  have hlim : Tendsto (fun t ↦ max M 0 * halfLineConv 1 ℓ t) (𝓝[>] 0) (𝓝 0) := by
    have h0 : max M 0 * halfLineConv 1 ℓ 0 = 0 := by
      rw [halfLineConv_eq_zero_of_nonpos le_rfl, mul_zero]
    simpa only [h0] using hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hle0 : (1 : ℝ) ≤ 0 := ge_of_tendsto hlim
    (eventually_nhdsWithin_of_forall fun t ht ↦ hconv_le t ht)
  linarith

private lemma monotoneOn_conv_one_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    MonotoneOn (halfLineConv 1 ℓ) (Ici 0) := by
  intro a ha b _ hab
  have hint_b := locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right b (ha.trans hab)
  have heq_a : halfLineConv 1 ℓ a = ∫ s in Ioc 0 a, ℓ s := by
    rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simp only [Pi.one_apply, mul_one]
  have heq_b : halfLineConv 1 ℓ b = ∫ s in Ioc 0 b, ℓ s := by
    rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    simp only [Pi.one_apply, mul_one]
  rw [heq_a, heq_b, ← Ioc_union_Ioc_eq_Ioc ha hab,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_b.mono_set ((Ioc_subset_Ioc_right hab).trans Ioc_subset_Icc_self))
      (hint_b.mono_set ((Ioc_subset_Ioc_left ha).trans Ioc_subset_Icc_self))]
  have hnonneg : 0 ≤ ∫ s in Ioc a b, ℓ s :=
    setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
      (ae_restrict_of_ae_restrict_of_subset
        ((Ioc_subset_Ioc_left ha).trans Ioc_subset_Ioi_self) h.ae_nonneg_right))
  linarith

private lemma strictMonoOn_conv_one_right {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ) :
    StrictMonoOn (halfLineConv 1 ℓ) (Ici 0) := by
  have hmono := monotoneOn_conv_one_right h
  intro a ha b hb hab
  refine lt_of_le_of_ne (hmono ha hb hab.le) fun heq ↦ ?_
  let S : Set ℝ := {t ∈ Icc 0 a | halfLineConv 1 ℓ t = halfLineConv 1 ℓ a}
  have hS_ne : S.Nonempty := ⟨a, ⟨ha, le_rfl⟩, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let α : ℝ := sInf S
  have hα_mem : α ∈ S := by
    have hcont : Continuous ((Icc (0 : ℝ) a).domRestrict (halfLineConv 1 ℓ)) :=
      continuousOn_iff_continuous_domRestrict.mp
        ((continuousOn_halfLineConv_of_continuousOn_left continuousOn_const
          h.locIntegrable_right).mono Icc_subset_Ici_self)
    have hcomp_sub : IsCompact {t : Icc (0 : ℝ) a |
        (Icc (0 : ℝ) a).domRestrict (halfLineConv 1 ℓ) t = halfLineConv 1 ℓ a} :=
      (isClosed_singleton.preimage hcont).isCompact
    have hS_comp : IsCompact S := by
      convert hcomp_sub.image continuous_subtype_val
      ext x
      simp only [S, mem_image, mem_ofPred_eq, Subtype.exists, mem_Icc, exists_and_right,
        exists_eq_right, Set.domRestrict_apply]
      tauto
    exact hS_comp.isClosed.csInf_mem hS_ne hS_bdd
  have hα_ge : 0 ≤ α := hα_mem.1.1
  have hα_le : α ≤ a := hα_mem.1.2
  have hα_lt_b : α < b := lt_of_le_of_lt hα_le hab
  have hℓ_zero_ab : ℓ =ᵐ[volume.restrict (Ioc α b)] 0 := by
    have hint_ab : IntegrableOn ℓ (Ioc α b) volume :=
      (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right b hb).mono_set
        ((Ioc_subset_Ioc_left hα_ge).trans Ioc_subset_Icc_self)
    have hnn_ab : 0 ≤ᵐ[volume.restrict (Ioc α b)] ℓ :=
      ae_restrict_of_ae_restrict_of_subset ((Ioc_subset_Ioc_left hα_ge).trans Ioc_subset_Ioi_self)
        h.ae_nonneg_right
    have hint0 : ∫ s in Ioc α b, ℓ s = 0 := by
      have heq_b : halfLineConv 1 ℓ b = ∫ s in Ioc 0 b, ℓ s := by
        rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        simp only [Pi.one_apply, mul_one]
      have heq_α : halfLineConv 1 ℓ α = ∫ s in Ioc 0 α, ℓ s := by
        rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        simp only [Pi.one_apply, mul_one]
      have hint_α : IntegrableOn ℓ (Ioc 0 α) volume :=
        (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right α hα_ge).mono_set
          Ioc_subset_Icc_self
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint_α hint_ab
      rw [Ioc_union_Ioc_eq_Ioc hα_ge hα_lt_b.le] at hsplit
      linarith [hα_mem.2, heq, heq_b, heq_α, hsplit]
    exact (setIntegral_eq_zero_iff_of_nonneg_ae hnn_ab hint_ab).mp hint0
  rcases eq_or_lt_of_le hα_ge with hα0 | hα_pos
  · have hα_eq : α = 0 := hα0.symm
    have hconv0 : halfLineConv k ℓ b = 0 := by
      rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      refine integral_eq_zero_of_ae ?_
      have hℓ_zero_0b : ℓ =ᵐ[volume.restrict (Ioc 0 b)] 0 := by rwa [hα_eq] at hℓ_zero_ab
      filter_upwards [hℓ_zero_0b] with s hs
      simp [hs]
    linarith [h.conv_eq_one (by linarith : 0 < b)]
  · have hlim := tendsto_nhdsGT_zero_atTop_of_isPCKernelPair h
    rcases Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim.eventually_ge_atTop (k (b - α) + 1))) with
      ⟨r, hr_pos, hr⟩
    let η : ℝ := min (α / 2) (r / 2)
    have hη_pos : 0 < η := lt_min (half_pos hα_pos) (half_pos hr_pos)
    have hα_sub_pos : 0 < α - η := by linarith [min_le_left (α / 2) (r / 2)]
    have hnotS : α - η ∉ S := fun hmem ↦ by linarith [csInf_le hS_bdd hmem]
    have hlt_sub : halfLineConv 1 ℓ (α - η) < halfLineConv 1 ℓ α := by
      refine lt_of_le_of_ne (hmono hα_sub_pos.le hα_ge (by linarith)) fun h1 ↦ hnotS ?_
      exact ⟨⟨hα_sub_pos.le, by linarith⟩, h1.trans hα_mem.2⟩
    have hpos_int : 0 < ∫ s in Ioc (α - η) α, ℓ s := by
      have heq1 : halfLineConv 1 ℓ α = ∫ s in Ioc 0 α, ℓ s := by
        rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        simp only [Pi.one_apply, mul_one]
      have heq2 : halfLineConv 1 ℓ (α - η) = ∫ s in Ioc 0 (α - η), ℓ s := by
        rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
        simp only [Pi.one_apply, mul_one]
      have hint1 := (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right α hα_ge).mono_set
        ((Ioc_subset_Ioc_right (sub_le_self α hη_pos.le)).trans Ioc_subset_Icc_self)
      have hint2 := (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right α hα_ge).mono_set
        ((Ioc_subset_Ioc_left hα_sub_pos.le).trans Ioc_subset_Icc_self)
      have hsplit := setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        hint1 hint2
      rw [Ioc_union_Ioc_eq_Ioc hα_sub_pos.le (by linarith)] at hsplit
      linarith
    have h1_α : halfLineConv k ℓ α = ∫ s in Ioc 0 α, k (α - s) * ℓ s := by
      rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ mul_comm _ _
    have h1_b : halfLineConv k ℓ b = ∫ s in Ioc 0 α, k (b - s) * ℓ s := by
      rw [halfLineConv_comm, halfLineConv_apply, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
        ← Ioc_union_Ioc_eq_Ioc hα_ge hα_lt_b.le]
      have h_ib : IntegrableOn (fun s ↦ ℓ s * k (b - s)) (Ioc 0 b) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans (by
          rw [← halfLineConv_apply, halfLineConv_comm]; exact h.conv_eq_one (by linarith)))
      rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (h_ib.mono_set (Ioc_subset_Ioc_right hα_lt_b.le))
        (h_ib.mono_set (Ioc_subset_Ioc_left hα_ge))]
      have htail0 : ∫ s in Ioc α b, ℓ s * k (b - s) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hℓ_zero_ab] with s hs
        simp [hs]
      rw [htail0, add_zero]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ mul_comm _ _
    have hi_α : IntegrableOn (fun s ↦ k (α - s) * ℓ s) (Ioc 0 α) volume := by
      rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hi_α_rev : IntegrableOn (fun s ↦ ℓ s * k (α - s)) (Icc 0 α) volume :=
        not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans (by
          rw [← halfLineConv_apply, halfLineConv_comm]; exact h.conv_eq_one hα_pos))
      exact hi_α_rev.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Icc
    have hi_b : IntegrableOn (fun s ↦ k (b - s) * ℓ s) (Ioc 0 α) volume := by
      have h_ib : IntegrableOn (fun s ↦ ℓ s * k (b - s)) (Ioc 0 b) volume := by
        rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact not_not.mp fun hni ↦ zero_ne_one ((integral_undef hni).symm.trans (by
          rw [← halfLineConv_apply, halfLineConv_comm]; exact h.conv_eq_one (by linarith)))
      exact (h_ib.mono_set (Ioc_subset_Ioc_right hα_lt_b.le)).congr_fun
        (fun s _ ↦ mul_comm _ _) measurableSet_Ioc
    have h_diff_pos : 0 < ∫ s in Ioc 0 α, (k (α - s) - k (b - s)) * ℓ s := by
      have hi_diff : IntegrableOn (fun s ↦ (k (α - s) - k (b - s)) * ℓ s) (Ioc 0 α) volume :=
        (hi_α.sub hi_b).congr_fun (fun s _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
      have hnonneg_diff : 0 ≤ᵐ[volume.restrict (Ioc 0 α)]
          fun s ↦ (k (α - s) - k (b - s)) * ℓ s := by
        have h_sub_nn : ∀ᵐ s ∂(volume.restrict (Ioc 0 α)), 0 ≤ ℓ s :=
          ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self h.ae_nonneg_right
        have h_sub_lt : ∀ᵐ s ∂(volume.restrict (Ioc 0 α)), s < α := by
          rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hs.2
        filter_upwards [ae_restrict_mem measurableSet_Ioc, h_sub_nn, h_sub_lt] with s hs hℓs hsα
        have hk_le : k (b - s) ≤ k (α - s) :=
          h.antitoneOn_left (sub_pos.mpr hsα) (by linarith [hs.2, hα_lt_b] : 0 < b - s)
            (by linarith)
        exact mul_nonneg (sub_nonneg.mpr hk_le) hℓs
      have hge_sub : ∫ s in Ioc (α - η) α, ℓ s ≤
          ∫ s in Ioc 0 α, (k (α - s) - k (b - s)) * ℓ s := by
        have hsub_le : ∫ s in Ioc (α - η) α, ℓ s ≤
            ∫ s in Ioc (α - η) α, (k (α - s) - k (b - s)) * ℓ s := by
          have hi_ell : IntegrableOn ℓ (Ioc (α - η) α) volume :=
            (locallyIntegrableOn_Ici_iff.mp h.locIntegrable_right α hα_ge).mono_set
              ((Ioc_subset_Ioc_left hα_sub_pos.le).trans Ioc_subset_Icc_self)
          refine setIntegral_mono_ae_restrict hi_ell
            (hi_diff.mono_set (Ioc_subset_Ioc_left hα_sub_pos.le)) ?_
          have h_sub_nn : ∀ᵐ s ∂(volume.restrict (Ioc (α - η) α)), 0 ≤ ℓ s :=
            ae_restrict_of_ae_restrict_of_subset
              ((Ioc_subset_Ioc_left hα_sub_pos.le).trans Ioc_subset_Ioi_self) h.ae_nonneg_right
          have h_sub_lt : ∀ᵐ s ∂(volume.restrict (Ioc (α - η) α)), s < α := by
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact hs.2
          filter_upwards [ae_restrict_mem measurableSet_Ioc, h_sub_nn, h_sub_lt] with s hs hℓs hsα
          have hdist : dist (α - s) 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hsα)]
            linarith [hs.1, min_le_right (α / 2) (r / 2)]
          have hk1 : k (b - α) + 1 ≤ k (α - s) := hr hdist (sub_pos.mpr hsα)
          have hk2 : k (b - s) ≤ k (b - α) :=
            h.antitoneOn_left (sub_pos.mpr hα_lt_b) (by linarith [hs.2, hα_lt_b] : 0 < b - s)
              (by linarith [hs.2])
          exact le_mul_of_one_le_left hℓs (by linarith)
        have hmon := setIntegral_mono_set hi_diff hnonneg_diff
          (Eventually.of_forall fun _ hx ↦ Ioc_subset_Ioc_left hα_sub_pos.le hx)
        exact hsub_le.trans hmon
      exact lt_of_lt_of_le hpos_int hge_sub
    have hdiff_eq : ∫ s in Ioc 0 α, (k (α - s) - k (b - s)) * ℓ s =
        halfLineConv k ℓ α - halfLineConv k ℓ b := by
      rw [h1_α, h1_b, ← integral_sub hi_α hi_b]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by ring
    rw [hdiff_eq, h.conv_eq_one hα_pos, h.conv_eq_one (by linarith), sub_self] at h_diff_pos
    exact lt_irrefl 0 h_diff_pos

/-- Nonnegativity of the mean square displacement `subdiffusionMSD d ℓ t` for all
$t \in \mathbb{R}$. -/
theorem IsPCKernelPair.subdiffusionMSD_nonneg {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    (d : ℕ) (t : ℝ) : 0 ≤ subdiffusionMSD d ℓ t := by
  by_cases ht : t ≤ 0
  · rw [subdiffusionMSD_eq_zero_of_nonpos d ℓ ht]
  · have ht' : 0 ≤ t := (not_le.mp ht).le
    rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ht']
    have h0 : (0 : ℝ) ≤ halfLineConv 1 ℓ t := by
      simpa only [halfLineConv_eq_zero_of_nonpos le_rfl] using
        monotoneOn_conv_one_right h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht') ht'
    exact mul_nonneg (by positivity) h0

/-- Strict positivity $M(t) > 0$ for all $t > 0$ when $d \ge 1$ and
$(k, \ell) \in (\mathcal{PC})$. -/
theorem IsPCKernelPair.subdiffusionMSD_pos {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) : 0 < subdiffusionMSD d ℓ t := by
  rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ht.le]
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  have hconv_pos : 0 < halfLineConv 1 ℓ t := by
    simpa only [halfLineConv_eq_zero_of_nonpos le_rfl] using
      strictMonoOn_conv_one_right h (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.le) ht
  exact mul_pos hd_pos hconv_pos

/-- Monotonicity of the mean square displacement $M(t)$ on $[0, \infty)$. -/
theorem IsPCKernelPair.monotoneOn_subdiffusionMSD {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    (d : ℕ) : MonotoneOn (subdiffusionMSD d ℓ) (Ici 0) := by
  intro a ha b hb hab
  rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ha,
    h.subdiffusionMSD_eq_two_mul_dim_conv_one d hb]
  exact mul_le_mul_of_nonneg_left (monotoneOn_conv_one_right h ha hb hab) (by positivity)

/-- Strict monotonicity of the mean square displacement $M(t)$ on $[0, \infty)$ for $d \ge 1$. -/
theorem IsPCKernelPair.strictMonoOn_subdiffusionMSD {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {d : ℕ} (hd : 1 ≤ d) : StrictMonoOn (subdiffusionMSD d ℓ) (Ici 0) := by
  intro a ha b hb hab
  rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ha,
    h.subdiffusionMSD_eq_two_mul_dim_conv_one d hb]
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  exact mul_lt_mul_of_pos_left (strictMonoOn_conv_one_right h ha hb hab) hd_pos

/-- Exponentially damped $L^1(0, \infty)$ integrability of `subdiffusionMSD d ℓ` for every $s > 0$.
-/
theorem IsPCKernelPair.integrableOn_exp_mul_subdiffusionMSD {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (d : ℕ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t ↦ Real.exp (-s * t) * subdiffusionMSD d ℓ t) (Ioi 0) volume := by
  have h1 : IntegrableOn (fun t ↦ Real.exp (-s * t) * (1 : ℝ)) (Ioi 0) volume := by
    simpa only [mul_one] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  have hconv : IntegrableOn (fun t ↦ 2 * (d : ℝ) * (Real.exp (-s * t) * halfLineConv 1 ℓ t))
      (Ioi 0) volume :=
    (integrableOn_exp_neg_mul_halfLineConv h1 (h.integrableOn_exp_mul_right hs)).const_mul
      (2 * (d : ℝ))
  refine hconv.congr_fun (fun t (ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ht.le]
  ring

/-- Exact unilateral real Laplace transform of the mean square displacement:
$\widehat{M}(s) = \frac{2d}{s}\,\widehat{\ell}(s)$ for all $s > 0$. -/
theorem IsPCKernelPair.realLaplaceTransform_subdiffusionMSD {k ℓ : ℝ → ℝ}
    (h : IsPCKernelPair k ℓ) (d : ℕ) {s : ℝ} (hs : 0 < s) :
    realLaplaceTransform (subdiffusionMSD d ℓ) s =
      (2 * (d : ℝ) / s) * realLaplaceTransform ℓ s := by
  have h1 : IntegrableOn (fun t ↦ Real.exp (-s * t) * (1 : ℝ → ℝ) t) (Ioi 0) volume := by
    simpa only [Pi.one_apply, mul_one] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  rw [realLaplaceTransform_def, setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) ↦ by
      rw [h.subdiffusionMSD_eq_two_mul_dim_conv_one d ht.le,
        show Real.exp (-s * t) * (2 * (d : ℝ) * halfLineConv 1 ℓ t) =
          (2 * (d : ℝ)) * (Real.exp (-s * t) * halfLineConv 1 ℓ t) by ring]),
    integral_const_mul, ← realLaplaceTransform_def,
    realLaplaceTransform_halfLineConv h1 (h.integrableOn_exp_mul_right hs),
    show (1 : ℝ → ℝ) = fun _ ↦ 1 from rfl, realLaplaceTransform_const_one hs]
  ring

/-! ### 4. General MSD Asymptotics and Weighted Kochubei Criterion -/

/-- General Karamata–Feller asymptotic formula for the mean square displacement: if $d \ge 1$,
$\varrho > -1$, and $t \mapsto \widehat{\ell}(t^{-1})$ is regularly varying of index $\varrho$ at
$+\infty$, then $M(t) \sim \frac{2d}{\Gamma(1 + \varrho)}\,\widehat{\ell}(t^{-1})$ as
$t \to +\infty$. -/
theorem IsPCKernelPair.subdiffusionMSD_asymp_atTop {k ℓ : ℝ → ℝ} (h : IsPCKernelPair k ℓ)
    {d : ℕ} (hd : 1 ≤ d) {ϱ : ℝ} (hϱ : -1 < ϱ)
    (hlap : IsRegularlyVarying (fun t ↦ realLaplaceTransform ℓ t⁻¹) ϱ) :
    subdiffusionMSD d ℓ ~[atTop] fun t ↦
      (2 * (d : ℝ) / Real.Gamma (1 + ϱ)) * realLaplaceTransform ℓ t⁻¹ := by
  have hpos : ∀ t > 0, 0 < realLaplaceTransform ℓ t⁻¹ := fun _ ht ↦
    h.realLaplaceTransform_right_pos (inv_pos.mpr ht)
  obtain ⟨L, _, hL_sv, hL_fac⟩ := exists_slowlyVarying_mul_rpow_of_isRegularlyVarying hpos hlap
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) := by
    have : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hd)
    positivity
  let β : ℝ := 1 + ϱ
  have hβ : 0 < β := by linarith
  let L₂ : ℝ → ℝ := fun t ↦ (2 * (d : ℝ)) * L t
  have hL₂_sv : IsSlowlyVarying L₂ := hL_sv.const_mul hd_pos
  have h_eq_lap : (fun s : ℝ ↦ ∫ t in Ioi 0, Real.exp (-s * t) * subdiffusionMSD d ℓ t) ~[𝓝[>] 0]
      fun s ↦ s ^ (-β) * L₂ s⁻¹ := by
    refine EventuallyEq.isEquivalent (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    dsimp only
    rw [← realLaplaceTransform_def, h.realLaplaceTransform_subdiffusionMSD d hs,
      show realLaplaceTransform ℓ s = realLaplaceTransform ℓ (s⁻¹)⁻¹ by rw [inv_inv],
      hL_fac s⁻¹ (inv_pos.mpr hs), Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    dsimp only [β, L₂]
    have hpow : s ^ (-(1 + ϱ)) = s⁻¹ * s ^ (-ϱ) := by
      rw [neg_add, Real.rpow_add hs, Real.rpow_neg_one]
    rw [hpow]
    ring
  have hkf := (karamata_feller_nhdsGT_zero_iff_atTop hβ hL₂_sv
    (Or.inl ((h.monotoneOn_subdiffusionMSD d).mono Ioi_subset_Ici_self))
    (fun _ hs ↦ h.integrableOn_exp_mul_subdiffusionMSD d hs)).mp h_eq_lap
  refine hkf.trans (EventuallyEq.isEquivalent ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ ?_))
  dsimp only [β, L₂]
  rw [add_sub_cancel_left, hL_fac t ht]
  ring

/-- Weighted distributed-order Riemann–Liouville kernel
$k_\sigma(t) = \int_0^1 g_\alpha(t)\,\sigma(\alpha)\,\mathrm{d}\alpha$. -/
def weightedDistOrderKernel (σ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ α in (0 : ℝ)..1, rlKernel α t * σ α

theorem weightedDistOrderKernel_def (σ : ℝ → ℝ) :
    weightedDistOrderKernel σ = fun t ↦ ∫ α in (0 : ℝ)..1, rlKernel α t * σ α := by rfl

@[simp, grind =]
theorem weightedDistOrderKernel_apply (σ : ℝ → ℝ) (t : ℝ) :
    weightedDistOrderKernel σ t = ∫ α in (0 : ℝ)..1, rlKernel α t * σ α := by rfl

private noncomputable def weightedThetaIntegrand (σ : ℝ → ℝ) (t α : ℝ) : ℝ :=
  t ^ (α - 1) * (α / Real.Gamma (α + 1)) * σ α

private lemma rlKernel_mul_eq_weightedThetaIntegrand (σ : ℝ → ℝ) {t α : ℝ} (hα : 0 ≤ α) :
    rlKernel α t * σ α = weightedThetaIntegrand σ t α := by
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp [rlKernel_apply, weightedThetaIntegrand]
  · rw [rlKernel_apply, weightedThetaIntegrand, Real.Gamma_add_one hpos.ne']
    field_simp [hpos.ne', (Real.Gamma_pos_of_pos hpos).ne']

private lemma continuousOn_weightedThetaIntegrand_prod {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Icc 0 1)) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ ↦ weightedThetaIntegrand σ p.1 p.2) (Icc a b ×ˢ Icc 0 1) := by
  have hpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (p.2 - 1)) (Icc a b ×ˢ Icc 0 1) :=
    ContinuousOn.rpow continuousOn_fst (continuousOn_snd.sub continuousOn_const)
      fun p hp ↦ Or.inl (ha.trans_le hp.1.1).ne'
  have hgam : ContinuousOn (fun p : ℝ × ℝ ↦ Real.Gamma (p.2 + 1)) (Icc a b ×ˢ Icc 0 1) :=
    fun p hp ↦ ((Real.differentiableAt_Gamma fun m h ↦ by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      change p.2 + 1 = -↑m at h; linarith [hp.2.1]).continuousAt.comp
        (continuousAt_snd.add continuousAt_const)).continuousWithinAt
  have hσ_snd : ContinuousOn (fun p : ℝ × ℝ ↦ σ p.2) (Icc a b ×ˢ Icc 0 1) :=
    hσ_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  exact (hpow.mul (continuousOn_snd.div hgam fun p hp ↦
    (Real.Gamma_pos_of_pos (by linarith [hp.2.1])).ne')).mul hσ_snd

private lemma continuousOn_weightedDistOrderKernel {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Icc 0 1)) :
    ContinuousOn (weightedDistOrderKernel σ) (Ioi 0) := by
  have heq : weightedDistOrderKernel σ = fun t ↦ ∫ α in (0 : ℝ)..1, weightedThetaIntegrand σ t α :=
    funext fun t ↦ by
      rw [weightedDistOrderKernel_apply]
      exact intervalIntegral.integral_congr fun α hα ↦ by
        rw [uIcc_of_le zero_le_one] at hα; exact rlKernel_mul_eq_weightedThetaIntegrand σ hα.1
  rw [heq]
  intro t₀ (ht₀ : 0 < t₀)
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (continuousOn_weightedThetaIntegrand_prod hσ_cont (a := t₀ / 2) (b := 2 * t₀)
      (half_pos ht₀))
  have hnhds : Ioo (t₀ / 2) (2 * t₀) ∈ 𝓝 t₀ :=
    Ioo_mem_nhds (half_lt_self ht₀) (by linarith)
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ C) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hnhds] with t ht
    have hcont_t : ContinuousOn (weightedThetaIntegrand σ t) (Icc 0 1) :=
      (continuousOn_weightedThetaIntegrand_prod hσ_cont (a := t) (b := t)
        (by linarith [ht.1])).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hα ↦ ⟨⟨le_rfl, le_rfl⟩, hα⟩
    exact (hcont_t.mono (by
      rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  · filter_upwards [hnhds] with t ht
    filter_upwards with α hα
    rw [uIoc_of_le zero_le_one] at hα
    exact hC (t, α) ⟨⟨ht.1.le, ht.2.le⟩, Ioc_subset_Icc_self hα⟩
  · filter_upwards with α _
    have hcont_pow : ContinuousAt (fun t : ℝ ↦ t ^ (α - 1)) t₀ :=
      ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht₀.ne')
    exact (hcont_pow.mul continuousAt_const).mul continuousAt_const

private lemma fwdDiffList_intervalIntegral_shift {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Icc 0 1)) {a : ℝ} (ha : 0 < a) :
    ∀ (l : List ℝ), (∀ h ∈ l, 0 ≤ h) → ∀ {s : ℝ}, 0 ≤ s →
      TauCeti.fwdDiffList l (fun t ↦ weightedDistOrderKernel σ (t + a)) s =
        ∫ α in (0 : ℝ)..1,
          TauCeti.fwdDiffList l (fun t ↦ weightedThetaIntegrand σ (t + a) α) s := by
  intro l
  induction l with
  | nil =>
      intro _ s _
      simp only [TauCeti.fwdDiffList_nil, weightedDistOrderKernel_apply]
      exact intervalIntegral.integral_congr fun α hα ↦ by
        rw [uIcc_of_le zero_le_one] at hα; exact rlKernel_mul_eq_weightedThetaIntegrand σ hα.1
  | cons h l ih =>
      intro hl s hs
      have hh : 0 ≤ h := hl h (by simp)
      have hrest : ∀ k ∈ l, 0 ≤ k := fun k hk ↦ hl k (List.mem_cons_of_mem h hk)
      have hint_fwd : ∀ (l' : List ℝ), (∀ k ∈ l', 0 ≤ k) → ∀ {u : ℝ}, 0 ≤ u →
          IntervalIntegrable
            (fun α ↦ TauCeti.fwdDiffList l' (fun t ↦ weightedThetaIntegrand σ (t + a) α) u)
            volume 0 1 := by
        intro l'
        induction l' with
        | nil =>
            intro _ u hu
            simp only [TauCeti.fwdDiffList_nil]
            have hcont_u : ContinuousOn (fun α ↦ weightedThetaIntegrand σ (u + a) α) (Icc 0 1) :=
              (continuousOn_weightedThetaIntegrand_prod hσ_cont (a := u + a) (b := u + a)
                (by linarith)).comp (continuousOn_const.prodMk continuousOn_id)
                fun _ hα ↦ ⟨⟨le_rfl, le_rfl⟩, hα⟩
            exact hcont_u.intervalIntegrable_of_Icc zero_le_one
        | cons k l'' ih'' =>
            intro hl'' u hu
            have hk : 0 ≤ k := hl'' k (by simp)
            have hrest'' : ∀ m ∈ l'', 0 ≤ m := fun m hm ↦ hl'' m (List.mem_cons_of_mem k hm)
            simp only [TauCeti.fwdDiffList_cons, fwdDiff]
            exact (ih'' hrest'' (by linarith)).sub (ih'' hrest'' hu)
      simp only [TauCeti.fwdDiffList_cons, fwdDiff]
      rw [ih hrest (by linarith : 0 ≤ s + h), ih hrest hs,
        ← intervalIntegral.integral_sub (hint_fwd l hrest (by linarith)) (hint_fwd l hrest hs)]

/-- Weighted Kochubei criterion: if $\sigma \in C([0, 1])$ is nonnegative and positive on a set of
positive Lebesgue measure, then
$k_\sigma(t) = \int_0^1 g_\alpha(t)\,\sigma(\alpha)\,\mathrm{d}\alpha$
is completely monotone on $(0, \infty)$, locally integrable on $[0, \infty)$, and of type
$(\mathcal{PC})$. -/
theorem isPCKernel_weightedDistOrderKernel {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Icc 0 1)) (hσ_nn : ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ σ α)
    (hσ_supp : 0 < volume {α ∈ Icc (0 : ℝ) 1 | σ α ≠ 0}) :
    TauCeti.IsCompletelyMonotoneOnIoi (weightedDistOrderKernel σ) ∧
      LocallyIntegrableOn (weightedDistOrderKernel σ) (Ici 0) volume ∧
      IsPCKernel (weightedDistOrderKernel σ) := by
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi (weightedDistOrderKernel σ) := by
    refine TauCeti.isCompletelyMonotoneOnIoi_of_forall_comp_add_const fun a ha ↦ ?_
    have hdiff : TauCeti.IsDifferenceCompletelyMonotone
        (fun t ↦ weightedDistOrderKernel σ (t + a)) := by
      rw [TauCeti.isDifferenceCompletelyMonotone_iff]
      intro l hl s hs
      rw [fwdDiffList_intervalIntegral_shift hσ_cont ha l hl hs,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_nonneg_of_ae_restrict zero_le_one ?_
      have h_Ioc : ∀ α ∈ Ioc (0 : ℝ) 1, 0 ≤ (-1 : ℝ) ^ l.length *
          TauCeti.fwdDiffList l (fun t ↦ weightedThetaIntegrand σ (t + a) α) s := by
        intro α hα
        have hcm_α : TauCeti.IsCompletelyMonotone (fun t ↦ rlKernel α (t + a)) :=
          (isCompletelyMonotoneOnIoi_rlKernel hα.1 hα.2).isCompletelyMonotone_comp_add_const ha
        have hdiff_α := TauCeti.isDifferenceCompletelyMonotone_iff.mp
          hcm_α.isDifferenceCompletelyMonotone l hl s hs
        have hcongr_α : TauCeti.fwdDiffList l (fun t ↦ weightedThetaIntegrand σ (t + a) α) s =
            σ α * TauCeti.fwdDiffList l (fun t ↦ rlKernel α (t + a)) s := by
          have heq_f : (fun t ↦ weightedThetaIntegrand σ (t + a) α) =
              fun t ↦ σ α • rlKernel α (t + a) := by
            ext t
            rw [smul_eq_mul, mul_comm, rlKernel_mul_eq_weightedThetaIntegrand σ hα.1.le]
          rw [heq_f, TauCeti.fwdDiffList_const_smul]
          rfl
        rw [hcongr_α, ← mul_assoc, mul_comm ((-1 : ℝ) ^ l.length) (σ α), mul_assoc]
        exact mul_nonneg (hσ_nn α (Ioc_subset_Icc_self hα)) hdiff_α
      have h_mem : ∀ᵐ α ∂(volume.restrict (Icc 0 1)), α ∈ Ioc (0 : ℝ) 1 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        exact (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := 1)).mono fun α h ht ↦ h.mpr ht
      exact h_mem.mono fun α hα ↦ by simpa only [Pi.zero_apply] using h_Ioc α hα
    have hcont_at0 :
        ContinuousWithinAt (fun t ↦ weightedDistOrderKernel σ (t + a)) (Ici 0) 0 := by
      have hc : ContinuousOn (fun t ↦ weightedDistOrderKernel σ (t + a)) (Ici 0) :=
        (continuousOn_weightedDistOrderKernel hσ_cont).comp
          (by fun_prop : ContinuousOn (fun t : ℝ ↦ t + a) (Ici 0))
          fun t (ht : 0 ≤ t) ↦ mem_Ioi.mpr (by linarith)
      exact hc 0 le_rfl
    exact (hdiff.isContinuousCompletelyMonotoneOnIoi hcont_at0).isCompletelyMonotoneOnIoi
  have hloc : LocallyIntegrableOn (weightedDistOrderKernel σ) (Ici 0) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ_cont
    refine locallyIntegrableOn_Ici_iff.mpr fun T hT ↦ ?_
    refine IntegrableOn.congr_set_ae ?_ Ioc_ae_eq_Icc.symm
    have hθ_int : IntegrableOn (fun t ↦ max M 0 * thetaKernel 1 t) (Ioc 0 T) volume :=
      ((locallyIntegrableOn_Ici_iff.mp locallyIntegrableOn_thetaKernel_one T hT).mono_set
        Ioc_subset_Icc_self).const_mul (max M 0)
    refine hθ_int.mono'
      (((continuousOn_weightedDistOrderKernel hσ_cont).mono
        Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn_t : 0 ≤ weightedDistOrderKernel σ t := hcm.nonneg ht.1
    rw [Real.norm_of_nonneg hnn_t, weightedDistOrderKernel_apply, thetaKernel_apply,
      iterDistKernel_one, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun α hα ↦ ?_
    · have hcont_t : ContinuousOn (fun α ↦ rlKernel α t * σ α) (Icc 0 1) := by
        have heq : EqOn (fun α ↦ rlKernel α t * σ α) (weightedThetaIntegrand σ t) (Icc 0 1) :=
          fun α hα' ↦ rlKernel_mul_eq_weightedThetaIntegrand σ hα'.1
        exact ((continuousOn_weightedThetaIntegrand_prod hσ_cont (a := t) (b := t) ht.1).comp
          (continuousOn_const.prodMk continuousOn_id)
          fun _ hα' ↦ ⟨⟨le_rfl, le_rfl⟩, hα'⟩).congr heq
      exact hcont_t.intervalIntegrable_of_Icc zero_le_one
    · have hcont_1 : ContinuousOn (fun α ↦ max M 0 * rlKernel α t) (Icc 0 1) := by
        have h1 : ContinuousOn (fun α ↦ rlKernel α t * 1) (Icc 0 1) := by
          have heq1 : EqOn (fun α ↦ rlKernel α t * 1)
              (weightedThetaIntegrand (fun _ ↦ 1) t) (Icc 0 1) :=
            fun α hα' ↦ rlKernel_mul_eq_weightedThetaIntegrand (fun _ ↦ 1) hα'.1
          exact ((continuousOn_weightedThetaIntegrand_prod continuousOn_const (a := t) (b := t)
            ht.1).comp (continuousOn_const.prodMk continuousOn_id)
            fun _ hα' ↦ ⟨⟨le_rfl, le_rfl⟩, hα'⟩).congr heq1
        have heq2 : EqOn (fun α ↦ max M 0 * rlKernel α t)
            (fun α ↦ max M 0 * (rlKernel α t * 1)) (Icc 0 1) := fun α _ ↦ by simp only [mul_one]
        exact ((continuousOn_const (c := max M 0)).mul h1).congr heq2
      exact hcont_1.intervalIntegrable_of_Icc zero_le_one
    · have hrl_nn : 0 ≤ rlKernel α t := by
        rcases eq_or_lt_of_le hα.1 with rfl | hpos
        · simp [rlKernel_apply]
        · exact rlKernel_nonneg hpos ht.1
      have hσ_le : σ α ≤ max M 0 := (le_abs_self (σ α)).trans ((hM α hα).trans (le_max_left M 0))
      rw [mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left hσ_le hrl_nn
  have hzero : Tendsto (weightedDistOrderKernel σ) (𝓝[>] 0) atTop := by
    have h_ex : ∃ α₀ ∈ Ioo (0 : ℝ) 1, 0 < σ α₀ := by
      by_contra hno
      push Not at hno
      have hsub : {α ∈ Icc (0 : ℝ) 1 | σ α ≠ 0} ⊆ ({0, 1} : Set ℝ) := by
        intro α hα
        by_contra h01
        have hIoo : α ∈ Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hα.1.1 (fun h ↦ h01 (Or.inl h.symm)),
           lt_of_le_of_ne hα.1.2 (fun h ↦ h01 (Or.inr h))⟩
        exact hα.2 (le_antisymm (hno α hIoo) (hσ_nn α hα.1))
      have hnull : volume {α ∈ Icc (0 : ℝ) 1 | σ α ≠ 0} = 0 :=
        measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume)
      exact hσ_supp.ne' hnull
    rcases h_ex with ⟨α₀, hα₀, hσα₀⟩
    have hcont_at : ContinuousAt σ α₀ :=
      (hσ_cont.continuousAt (Icc_mem_nhds hα₀.1 hα₀.2))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp hcont_at.tendsto (σ α₀ / 2) (half_pos hσα₀))
    let r : ℝ := min (δ / 2) (min (α₀ / 2) ((1 - α₀) / 2))
    have hr_pos : 0 < r :=
      lt_min (half_pos hδ_pos) (lt_min (half_pos hα₀.1) (half_pos (sub_pos.mpr hα₀.2)))
    let a : ℝ := α₀ - r
    let b : ℝ := α₀ + r
    have ha_pos : 0 < a := by
      linarith [min_le_right (δ / 2) (min (α₀ / 2) ((1 - α₀) / 2)),
        min_le_left (α₀ / 2) ((1 - α₀) / 2)]
    have hb_lt : b < 1 := by
      linarith [min_le_right (δ / 2) (min (α₀ / 2) ((1 - α₀) / 2)),
        min_le_right (α₀ / 2) ((1 - α₀) / 2)]
    have hab : a < b := by linarith
    let c : ℝ := σ α₀ / 2
    have hc_pos : 0 < c := half_pos hσα₀
    have hσ_low : ∀ α ∈ Icc a b, c ≤ σ α := fun α hα ↦ by
      have hdist : dist α α₀ < δ := by
        dsimp only [a, b, r] at hα
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hα.1, hα.2,
          min_le_left (δ / 2) (min (α₀ / 2) ((1 - α₀) / 2)), hδ_pos]
      have hd := hball hdist
      rw [Real.dist_eq, abs_lt] at hd
      dsimp only [c]
      linarith
    have hγ_cont : ContinuousOn (fun α : ℝ ↦ α / Real.Gamma (α + 1)) (Icc a b) := by
      have hgam : ContinuousOn (fun α : ℝ ↦ Real.Gamma (α + 1)) (Icc a b) := fun α hα ↦
        ((Real.differentiableAt_Gamma fun m h ↦ by
          have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
          change α + 1 = -↑m at h; linarith [ha_pos, hα.1]).continuousAt.comp
            (continuousAt_id.add continuousAt_const)).continuousWithinAt
      exact continuousOn_id.div hgam fun α hα ↦
        (Real.Gamma_pos_of_pos (by linarith [ha_pos, hα.1])).ne'
    obtain ⟨α_m, hα_m, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, ⟨le_rfl, hab.le⟩⟩ hγ_cont
    let m : ℝ := α_m / Real.Gamma (α_m + 1)
    have hm_pos : 0 < m := div_pos (ha_pos.trans_le hα_m.1)
      (Real.Gamma_pos_of_pos (by linarith [ha_pos, hα_m.1]))
    have hlow : ∀ t ∈ Ioc (0 : ℝ) 1, (b - a) * (m * c) * t ^ (b - 1) ≤
        weightedDistOrderKernel σ t := fun t ht ↦ by
      have hint_01 : ContinuousOn (weightedThetaIntegrand σ t) (Icc 0 1) :=
        (continuousOn_weightedThetaIntegrand_prod hσ_cont (a := t) (b := t) ht.1).comp
          (continuousOn_const.prodMk continuousOn_id) fun _ hα ↦ ⟨⟨le_rfl, le_rfl⟩, hα⟩
      have hi_01 : IntervalIntegrable (weightedThetaIntegrand σ t) volume 0 1 :=
        hint_01.intervalIntegrable_of_Icc zero_le_one
      have hi_0a : IntervalIntegrable (weightedThetaIntegrand σ t) volume 0 a :=
        hi_01.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le ha_pos.le]
          exact fun α hα ↦ ⟨hα.1, hα.2.trans (hab.trans hb_lt).le⟩)
      have hi_a1 : IntervalIntegrable (weightedThetaIntegrand σ t) volume a 1 :=
        hi_01.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le (hab.trans hb_lt).le]
          exact fun α hα ↦ ⟨ha_pos.le.trans hα.1, hα.2⟩)
      have hi_ab : IntervalIntegrable (weightedThetaIntegrand σ t) volume a b :=
        hi_01.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le hab.le]
          exact fun α hα ↦ ⟨ha_pos.le.trans hα.1, hα.2.trans hb_lt.le⟩)
      have hi_b1 : IntervalIntegrable (weightedThetaIntegrand σ t) volume b 1 :=
        hi_01.mono_set (by
          rw [uIcc_of_le zero_le_one, uIcc_of_le hb_lt.le]
          exact fun α hα ↦ ⟨(ha_pos.trans hab).le.trans hα.1, hα.2⟩)
      have h_nn_wt : ∀ α ∈ Icc (0 : ℝ) 1, 0 ≤ weightedThetaIntegrand σ t α := fun α hα ↦ by
        dsimp only [weightedThetaIntegrand]
        exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos ht.1 _).le
          (div_nonneg hα.1 (Real.Gamma_pos_of_pos (by linarith [hα.1])).le)) (hσ_nn α hα)
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi_0a hi_a1
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hi_ab hi_b1
      have h0a_nn : 0 ≤ ∫ α in (0 : ℝ)..a, weightedThetaIntegrand σ t α :=
        intervalIntegral.integral_nonneg ha_pos.le fun α hα ↦
          h_nn_wt α ⟨hα.1, hα.2.trans ((hab.trans hb_lt).le)⟩
      have hb1_nn : 0 ≤ ∫ α in b..1, weightedThetaIntegrand σ t α :=
        intervalIntegral.integral_nonneg hb_lt.le fun α hα ↦
          h_nn_wt α ⟨(ha_pos.trans hab).le.trans hα.1, hα.2⟩
      have h_ab_low : (b - a) * (m * c) * t ^ (b - 1) ≤
          ∫ α in a..b, weightedThetaIntegrand σ t α := by
        have hconst : (b - a) * (m * c) * t ^ (b - 1) =
            ∫ _ in a..b, m * c * t ^ (b - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hi_ab fun α hα ↦ ?_
        dsimp only [weightedThetaIntegrand]
        have hpow_le : t ^ (b - 1) ≤ t ^ (α - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith [hα.2])
        have hm_le : m ≤ α / Real.Gamma (α + 1) := hm_min hα
        have h1 : m * c ≤ (α / Real.Gamma (α + 1)) * σ α :=
          mul_le_mul hm_le (hσ_low α hα) hc_pos.le (div_nonneg (ha_pos.trans_le hα.1).le
            (Real.Gamma_pos_of_pos (by linarith [ha_pos, hα.1])).le)
        calc m * c * t ^ (b - 1)
            ≤ (α / Real.Gamma (α + 1)) * σ α * t ^ (b - 1) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_pos_of_pos ht.1 _).le
          _ ≤ (α / Real.Gamma (α + 1)) * σ α * t ^ (α - 1) :=
              mul_le_mul_of_nonneg_left hpow_le (mul_nonneg (div_nonneg (ha_pos.trans_le hα.1).le
                (Real.Gamma_pos_of_pos (by linarith [ha_pos, hα.1])).le)
                (hσ_nn α ⟨ha_pos.le.trans hα.1, hα.2.trans hb_lt.le⟩))
          _ = t ^ (α - 1) * (α / Real.Gamma (α + 1)) * σ α := by ring
      have heq_01 :
          weightedDistOrderKernel σ t = ∫ α in (0 : ℝ)..1, weightedThetaIntegrand σ t α := by
        rw [weightedDistOrderKernel_apply]
        exact intervalIntegral.integral_congr fun α hα ↦ by
          rw [uIcc_of_le zero_le_one] at hα; exact rlKernel_mul_eq_weightedThetaIntegrand σ hα.1
      linarith
    have hpow_top : Tendsto (fun t : ℝ ↦ (b - a) * (m * c) * t ^ (b - 1)) (𝓝[>] 0) atTop := by
      have h_inv : Tendsto (fun t : ℝ ↦ t⁻¹ ^ (1 - b)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hb_lt)).comp tendsto_inv_nhdsGT_zero
      have h_eq : (fun t : ℝ ↦ t⁻¹ ^ (1 - b)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ t ^ (b - 1) := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_sub]
      exact (h_inv.congr' h_eq).const_mul_atTop (mul_pos (sub_pos.mpr hab) (mul_pos hm_pos hc_pos))
    exact tendsto_atTop_mono' _ (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) hlow) hpow_top
  obtain ⟨ℓ, -, -, hpair, -⟩ := exists_cm_pcKernelPair_of_tendsto_nhdsGT_atTop hcm hloc hzero
  exact ⟨hcm, hloc, isPCKernel_iff.mpr ⟨ℓ, hpair⟩⟩

/-! ### 5. Ultraslow Subdiffusion MSD Applications -/

private lemma iterLog_isLittleO_log {n : ℕ} (hn : 2 ≤ n) : iterLog n =o[atTop] Real.log := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hn with h2 | hgt
      · cases h2
        refine (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).congr_left ?_
        intro t
        rw [iterLog_succ_apply, iterLog_one]
        rfl
      · have ih' := ih (Nat.le_of_lt_succ hgt)
        have hstep : iterLog (n + 1) =o[atTop] iterLog n :=
          (Real.isLittleO_log_id_atTop.comp_tendsto (tendsto_iterLog_atTop n)).congr_left fun t ↦
            (iterLog_succ_apply n t).symm
        exact hstep.trans ih'

private lemma rpow_isLittleO_id {δ : ℝ} (hδ : δ < 1) :
    (fun x : ℝ ↦ x ^ δ) =o[atTop] id := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ δ / x) atTop (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (δ - 1)) atTop (𝓝 0) := by
      simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hδ)
    refine hpow.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    rw [Real.rpow_sub hx, Real.rpow_one]
  exact isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono fun _ hx h0 ↦
    absurd h0 hx.ne') |>.mpr h1

/-- Asymptotic growth of the mean square displacement for the iterated-logarithm pair
$(\phi_n, \psi_n)$ ($n \ge 1$): $M(t) \sim 2d \log^{[n]}(t)$ as $t \to \infty$. -/
theorem subdiffusionMSD_ultraslowConj_asymp_atTop {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    subdiffusionMSD d (ultraslowConj n) ~[atTop] fun t ↦ 2 * (d : ℝ) * iterLog n t := by
  have hasymp := (isPCKernelPair_ultraslowPair hn).subdiffusionMSD_asymp_atTop hd
    (by norm_num : (-1 : ℝ) < 0) (isSlowlyVarying_laplace_inv_ultraslowConj hn).isRegularlyVarying
  simp only [add_zero, Real.Gamma_one, div_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * (d : ℝ))).mul
    (isEquivalent_laplace_ultraslowConj_atTop hn))

/-- Strictly sublogarithmic mean square displacement $M(t) = o(\log t)$ as $t \to \infty$ for the
iterated-logarithm pair $(\phi_n, \psi_n)$ whenever $n \ge 2$. -/
theorem subdiffusionMSD_ultraslowConj_isLittleO_log {d n : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ n) :
    subdiffusionMSD d (ultraslowConj n) =o[atTop] Real.log := by
  have hasymp := subdiffusionMSD_ultraslowConj_asymp_atTop hd (by omega : 1 ≤ n)
  exact hasymp.isBigO.trans_isLittleO ((iterLog_isLittleO_log hn).const_mul_left (2 * (d : ℝ)))

/-- Asymptotic growth of the mean square displacement for the fractional-logarithmic pair
$(\phi_1^\delta, \psi_1^\delta)$ ($\delta \in (0, 1]$): $M(t) \sim 2d (\log t)^\delta$ as
$t \to \infty$. -/
theorem subdiffusionMSD_ultraslowBaseConj_asymp_atTop {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    subdiffusionMSD d (ultraslowBaseConj δ) ~[atTop] fun t ↦ 2 * (d : ℝ) * Real.log t ^ δ := by
  have hasymp := (isPCKernelPair_ultraslowBasePair hδ₀ hδ₁).subdiffusionMSD_asymp_atTop hd
    (by norm_num : (-1 : ℝ) < 0)
    (isSlowlyVarying_laplace_inv_ultraslowBaseConj hδ₀ hδ₁).isRegularlyVarying
  simp only [add_zero, Real.Gamma_one, div_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * (d : ℝ))).mul
    (isEquivalent_laplace_ultraslowBaseConj_atTop hδ₀ hδ₁))

/-- Strictly sublogarithmic mean square displacement $M(t) = o(\log t)$ as $t \to \infty$ for
$(\phi_1^\delta, \psi_1^\delta)$ with $0 < \delta < 1$. -/
theorem subdiffusionMSD_ultraslowBaseConj_isLittleO_log {d : ℕ} (hd : 1 ≤ d) {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    subdiffusionMSD d (ultraslowBaseConj δ) =o[atTop] Real.log := by
  have hasymp := subdiffusionMSD_ultraslowBaseConj_asymp_atTop hd hδ₀ hδ₁.le
  exact hasymp.isBigO.trans_isLittleO
    (((rpow_isLittleO_id hδ₁).comp_tendsto Real.tendsto_log_atTop).const_mul_left (2 * (d : ℝ)))

/-- Asymptotic growth of the mean square displacement for the fractional iterated-logarithm pair
$(\phi_n^\delta, \psi_n^\delta)$ ($n \ge 1$, $\delta \in (0, 1]$):
$M(t) \sim 2d (\log^{[n]}(t))^\delta$ as $t \to \infty$. -/
theorem subdiffusionMSD_ultraslowPowerConj_asymp_atTop {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) :
    subdiffusionMSD d (ultraslowPowerConj n δ) ~[atTop]
      fun t ↦ 2 * (d : ℝ) * iterLog n t ^ δ := by
  have hasymp := (isPCKernelPair_ultraslowPowerPair hn hδ₀ hδ₁).subdiffusionMSD_asymp_atTop hd
    (by norm_num : (-1 : ℝ) < 0)
    (isSlowlyVarying_laplace_inv_ultraslowPowerConj hn hδ₀ hδ₁).isRegularlyVarying
  simp only [add_zero, Real.Gamma_one, div_one] at hasymp
  exact hasymp.trans ((IsEquivalent.refl (u := fun _ ↦ 2 * (d : ℝ))).mul
    (isEquivalent_laplace_ultraslowPowerConj_atTop hn hδ₀ hδ₁))

/-- Strictly sublogarithmic mean square displacement $M(t) = o(\log t)$ as $t \to \infty$ for
$(\phi_n^\delta, \psi_n^\delta)$ whenever $n \ge 2$ or $\delta < 1$. -/
theorem subdiffusionMSD_ultraslowPowerConj_isLittleO_log {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) (hslow : 2 ≤ n ∨ δ < 1) :
    subdiffusionMSD d (ultraslowPowerConj n δ) =o[atTop] Real.log := by
  have hasymp := subdiffusionMSD_ultraslowPowerConj_asymp_atTop hd hn hδ₀ hδ₁
  have ho_iter : (fun t ↦ iterLog n t ^ δ) =o[atTop] Real.log := by
    rcases hslow with hn2 | hδlt
    · have hbig : (fun t ↦ iterLog n t ^ δ) =O[atTop] iterLog n := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [(tendsto_iterLog_atTop n).eventually_ge_atTop 1] with t ht
        have hle : iterLog n t ^ δ ≤ iterLog n t ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht hδ₁
        rw [Real.rpow_one] at hle
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ht) δ),
          Real.norm_of_nonneg (zero_le_one.trans ht), one_mul]
        exact hle
      exact hbig.trans_isLittleO (iterLog_isLittleO_log hn2)
    · have ho_n := (rpow_isLittleO_id hδlt).comp_tendsto (tendsto_iterLog_atTop n)
      rcases eq_or_lt_of_le hn with rfl | hn_gt
      · exact ho_n.congr_right fun t ↦ iterLog_one t
      · exact ho_n.trans_isBigO (iterLog_isLittleO_log hn_gt).isBigO
  exact hasymp.isBigO.trans_isLittleO (ho_iter.const_mul_left (2 * (d : ℝ)))

end Papers.arxiv_2101_07323
