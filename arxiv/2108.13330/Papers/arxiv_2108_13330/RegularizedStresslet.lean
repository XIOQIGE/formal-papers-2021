module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Thomas Beale, Christina Jones, Jillian
   Reale, Svetlana Tlupova, "A Novel Regularization for Higher Accuracy in the Solution of 3D
   Stokes Flow", arXiv:2108.13330v2, https://arxiv.org/abs/2108.13330v2, DOI:
   https://doi.org/10.2140/involve.2022.15.515. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.StokesBoundaryIntegral.StressletGauss
public import Papers.arxiv_2108_13330.ChartErrorIntegral
public import Papers.arxiv_2108_13330.SmoothingKernels

import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.NormRpow
/-!
# Regularized Subtracted Stokes Double-Layer Potential and $O(\delta^5)$ On-Surface Error

This module formalizes the regularized subtracted double-layer potential for three-dimensional
Stokes flow from Section 2 (`\label{sec:numerical_method}`, Equation (6) `\label{StressletHH}`)
and proves the on-surface $O(\delta^5)$ regularization accuracy theorem from Section 3
(`\label{sec:new_regularization}`, Equations (11)–(15)) of J. Thomas Beale, Christina Jones,
Jillian Reale, and Svetlana Tlupova, *"A Novel Regularization for Higher Accuracy in the Solution
of 3D Stokes Flow"* (`Higher_regularization_revised.tex`).

## Main declarations

- `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted`: the regularized subtracted 3D Stokes
  double-layer potential $\mathbf{w}_\delta(\mathbf{y})$ (`\label{StressletHH}`, Eq. (6)) with
  general radial smoothing factor $s : \mathbb{R} \to \mathbb{R}$.
- `Papers.«arxiv-2108.13330».regDoubleLayerProfile`: equivalent globally smooth kernel
  formulation replacing $s(\|y - x\|/\delta)/\|y - x\|^5$ with
  $\delta^{-5} G(\|y - x\|^2/\delta^2)$.
- `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_eq_profile`,
  `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_new_eq_profile`,
  `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_orig_eq_profile`: exact equivalence between
  `regDoubleLayerSubtracted` and `regDoubleLayerProfile` everywhere on $\mathbb{R}^3$ (including on
  $\partial\Omega$) whenever $s(r) = r^5 G(r^2)$ for all $r \in \mathbb{R}$.
- `Papers.«arxiv-2108.13330».exists_regDoubleLayerSubtracted_new_error_le_pow_five`: on-surface
  $O(\delta^5)$ regularization error bound for the new fifth-degree smoothing kernel
  `stokesSurfaceSmoothingNew` on any bounded $C^5$ domain $\Omega \subset \mathbb{R}^3$ and $C^4$
  density $q$, showing that odd parity in the subtracted tangent-aligned chart expansion cancels
  the non-zero zeroth moment $\int_0^\infty (s_3^\#(r) - 1)\,dr \ne 0$ while the single moment
  condition $\int_0^\infty r^2 (s_3^\#(r) - 1)\,dr = 0$ eliminates the $O(\delta^3)$ term.
- `Papers.«arxiv-2108.13330».exists_regDoubleLayerSubtracted_orig_error_le_pow_five`: analogous
  on-surface $O(\delta^5)$ regularization error bound for the original seventh-degree smoothing
  kernel `stokesSurfaceSmoothingOrig`.

## Source correspondence

* `Higher_regularization_revised.tex`:
  - Section 2 (`\label{sec:numerical_method}`, `\label{DoubleLayer_subtract}`,
    `\label{StressletHH}`, Eqs. (4), (6)):
    `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted`,
    `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_self`,
    `Papers.«arxiv-2108.13330».regDoubleLayerProfile`,
    `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_eq_profile`,
    `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_new_eq_profile`,
    `Papers.«arxiv-2108.13330».regDoubleLayerSubtracted_orig_eq_profile`.
  - Section 3 (`\label{sec:new_regularization}`, Eqs. (11)–(15)):
    `Papers.«arxiv-2108.13330».exists_regDoubleLayerSubtracted_new_error_le_pow_five`,
    `Papers.«arxiv-2108.13330».exists_regDoubleLayerSubtracted_orig_error_le_pow_five`.

-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_13330

/-! ### Section 1: Regularized Subtracted Double-Layer Potential -/

/-- Regularized subtracted three-dimensional Stokes double-layer potential (`\label{StressletHH}`,
Eq. (6)) with radial smoothing factor `s : ℝ → ℝ`, regularization scale `δ : ℝ`, domain
`Ω ⊂ ℝ³`, density `q : ℝ³ → ℝ³`, subtraction base point `x₀`, and evaluation point `y`:
$$w_{\delta, i}(y) = -\frac{3}{4\pi}\int_{\partial\Omega}
  \langle y - x, q(x) - q(x_0) \rangle \langle y - x, \nu_\Omega(x) \rangle (y_i - x_i)
  \frac{s(\|y - x\| / \delta)}{\|y - x\|^5}\,d\sigma(x)
  + \frac{1}{8\pi} c_\Omega(y) q_i(x_0).$$ -/
def regDoubleLayerSubtracted (s : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    -(3 / (4 * Real.pi)) *
        (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
          (y - x).ofLp i * (s (‖y - x‖ / δ) / ‖y - x‖ ^ 5)
          ∂(euclideanSurfaceMeasure Ω)) +
      (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i

/-- Definitional unfolding of `regDoubleLayerSubtracted`. -/
theorem regDoubleLayerSubtracted_def (s : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regDoubleLayerSubtracted s δ Ω q x₀ y =
      WithLp.toLp 2 fun i : Fin 3 ↦
        -(3 / (4 * Real.pi)) *
            (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
              (y - x).ofLp i * (s (‖y - x‖ / δ) / ‖y - x‖ ^ 5)
              ∂(euclideanSurfaceMeasure Ω)) +
          (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i := (rfl)

/-- Coordinate evaluation of `regDoubleLayerSubtracted`. -/
@[simp, grind =]
theorem regDoubleLayerSubtracted_ofLp_apply (s : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (regDoubleLayerSubtracted s δ Ω q x₀ y).ofLp i =
      -(3 / (4 * Real.pi)) *
          (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (y - x).ofLp i * (s (‖y - x‖ / δ) / ‖y - x‖ ^ 5)
            ∂(euclideanSurfaceMeasure Ω)) +
        (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i := (rfl)

/-- On-surface evaluation of `regDoubleLayerSubtracted` at `y = x₀ ∈ frontier Ω` on an open
domain `Ω`, where the boundary solid-angle term simplifies to `(1 / 2) * (q x₀).ofLp i`. -/
theorem regDoubleLayerSubtracted_self (s : ℝ → ℝ) (δ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) (i : Fin 3) :
    (regDoubleLayerSubtracted s δ Ω q x₀ x₀).ofLp i =
      -(3 / (4 * Real.pi)) *
          (∫ x, ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (x₀ - x).ofLp i * (s (‖x₀ - x‖ / δ) / ‖x₀ - x‖ ^ 5)
            ∂(euclideanSurfaceMeasure Ω)) +
        (1 / 2) * (q x₀).ofLp i := by
  rw [regDoubleLayerSubtracted_ofLp_apply, stokesSolidAngleWeight_of_mem_frontier hΩ hx₀]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  congr 1; field_simp; ring

/-- Globally smooth radial-profile formulation of the regularized subtracted double-layer
potential, replacing `s (‖y - x‖ / δ) / ‖y - x‖ ^ 5` by `δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2)`. -/
def regDoubleLayerProfile (G : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    -(3 / (4 * Real.pi)) *
        (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
          (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2))
          ∂(euclideanSurfaceMeasure Ω)) +
      (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i

/-- Definitional unfolding of `regDoubleLayerProfile`. -/
theorem regDoubleLayerProfile_def (G : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regDoubleLayerProfile G δ Ω q x₀ y =
      WithLp.toLp 2 fun i : Fin 3 ↦
        -(3 / (4 * Real.pi)) *
            (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
              (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2))
              ∂(euclideanSurfaceMeasure Ω)) +
          (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i := (rfl)

/-- Coordinate evaluation of `regDoubleLayerProfile`. -/
@[simp, grind =]
theorem regDoubleLayerProfile_ofLp_apply (G : ℝ → ℝ) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (regDoubleLayerProfile G δ Ω q x₀ y).ofLp i =
      -(3 / (4 * Real.pi)) *
          (∫ x, ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2))
            ∂(euclideanSurfaceMeasure Ω)) +
        (1 / (8 * Real.pi)) * stokesSolidAngleWeight Ω y * (q x₀).ofLp i := (rfl)

/-- Whenever `s r = r ^ 5 * G (r ^ 2)` for all `r : ℝ`, `regDoubleLayerSubtracted s` coincides
identically with the nonsingular radial-profile integral `regDoubleLayerProfile G` everywhere on
`ℝ³` (including on `frontier Ω`, because `(y - x).ofLp i = 0` at `x = y`). -/
theorem regDoubleLayerSubtracted_eq_profile {s G : ℝ → ℝ}
    (h : ∀ r : ℝ, s r = r ^ 5 * G (r ^ 2)) (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regDoubleLayerSubtracted s δ Ω q x₀ y = regDoubleLayerProfile G δ Ω q x₀ y := by
  ext i
  simp only [regDoubleLayerSubtracted_ofLp_apply, regDoubleLayerProfile_ofLp_apply]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases eq_or_ne y x with rfl | hyx
  · simp
  · have hn : ‖y - x‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx))
    congr 1; rw [h, div_pow, div_pow, inv_pow]; generalize ‖y - x‖ ^ 5 = A at hn ⊢; field_simp [hn]

/-- Specialization of `regDoubleLayerSubtracted_eq_profile` to `stokesSurfaceSmoothingNew`. -/
theorem regDoubleLayerSubtracted_new_eq_profile (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regDoubleLayerSubtracted stokesSurfaceSmoothingNew δ Ω q x₀ y =
      regDoubleLayerProfile stokesSurfaceProfileNew δ Ω q x₀ y :=
  regDoubleLayerSubtracted_eq_profile stokesSurfaceSmoothingNew_eq_pow_five_mul_profile δ Ω q x₀ y

/-- Specialization of `regDoubleLayerSubtracted_eq_profile` to `stokesSurfaceSmoothingOrig`. -/
theorem regDoubleLayerSubtracted_orig_eq_profile (δ : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) :
    regDoubleLayerSubtracted stokesSurfaceSmoothingOrig δ Ω q x₀ y =
      regDoubleLayerProfile stokesSurfaceProfileOrig δ Ω q x₀ y :=
  regDoubleLayerSubtracted_eq_profile stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile δ Ω q x₀ y

/-- On any bounded $C^{1,0}$ domain `Ω`, for continuous `G` and continuous boundary density `q`,
the regularized double-layer integrand is integrable with respect to `euclideanSurfaceMeasure Ω`. -/
theorem integrable_regDoubleLayerProfile {G : ℝ → ℝ} (hG : Continuous G) (δ : ℝ)
    {k : ℕ} {γ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain k γ Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω))
    (x₀ y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    Integrable (fun x ↦ ⟪y - x, q x - q x₀⟫_ℝ * ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
      (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2)))
      (euclideanSurfaceMeasure Ω) := by
  have hfin : IsFiniteMeasure (μHE[3 - 1].restrict (frontier Ω)) := by
    rw [← euclideanSurfaceMeasure_def]; exact hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hc3 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2))) := by fun_prop
  have hcont : ContinuousOn (fun x ↦ ⟪y - x, q x - q x₀⟫_ℝ *
      ⟪y - x, domainOutwardUnitNormal Ω x⟫_ℝ *
      (y - x).ofLp i * (δ⁻¹ ^ 5 * G (‖y - x‖ ^ 2 / δ ^ 2))) (frontier Ω) := by
    have hn_cont := hΩ.continuousOn_domainOutwardUnitNormal
    fun_prop
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  rw [euclideanSurfaceMeasure_def]
  exact Integrable.mono' (integrable_const (max B 0))
    (hcont.aestronglyMeasurable isClosed_frontier.measurableSet)
    (by rw [ae_restrict_iff' isClosed_frontier.measurableSet]
        exact Eventually.of_forall fun x hx ↦ (hB x hx).trans (le_max_left _ _))

/-! ### Section 2: Subtracted Surface Error Identity -/

private lemma isBoundedCkHolderDomain_of_le {k m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsBoundedCkHolderDomain k 0 Ω) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    IsBoundedCkHolderDomain m 0 Ω := by
  rcases isBoundedCkHolderDomain_iff.mp hΩ with ⟨hd, hbdd, hne, r₀, M, hck⟩
  rcases hasCkHolderBoundary_iff.mp hck with ⟨hd0, _, hγ0, hγ1, hr₀, hM, hopen, hcharts⟩
  refine isBoundedCkHolderDomain_iff.mpr ⟨hd, hbdd, hne, r₀, M, hasCkHolderBoundary_iff.mpr
    ⟨hd0, hm1, hγ0, hγ1, hr₀, hM, hopen, fun z hz ↦ ?_⟩⟩
  obtain ⟨C, hcent, h0, hcd, hbd, _, hmatch⟩ := hcharts z hz
  exact ⟨C, hcent, h0, hcd.of_le (by exact_mod_cast hmk),
    fun j hj y' ↦ hbd j (hj.trans hmk) y', fun h0 ↦ absurd h0 (lt_irrefl 0), hmatch⟩

private def exactDoubleLayer (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
    ∫ x, ∑ j : Fin 3,
      ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
      ∂(euclideanSurfaceMeasure Ω)

private lemma exact_stresslet_sub_integrand_eq (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x₀ x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (8 * Real.pi)⁻¹ * ∑ j : Fin 3,
        ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j =
      -(3 / (4 * Real.pi)) *
        (⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
          (x₀ - x).ofLp i * (1 / ‖x₀ - x‖ ^ 5)) := by
  have hinner : ⟪x₀ - x, q x - q x₀⟫_ℝ = ∑ j : Fin 3, (x₀ - x).ofLp j * (q x - q x₀).ofLp j := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
  rw [hinner]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [stressletColVec_eq_smul, real_inner_smul_left]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

private lemma integrable_exact_stresslet_sub_integrand
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) (i : Fin 3) :
    Integrable (fun x ↦ ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
      (x₀ - x).ofLp i * (1 / ‖x₀ - x‖ ^ 5)) (euclideanSurfaceMeasure Ω) := by
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  have hK : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hint_s : ∀ j : Fin 3, Integrable
      (fun x ↦ ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j)
      (euclideanSurfaceMeasure Ω) := fun j ↦ by
    have h_int := hΩ.integrable_stresslet_frontier hx₀ i j
    have hf : ContinuousOn (fun x ↦ (q x - q x₀).ofLp j) (frontier Ω) :=
      (EuclideanSpace.proj j).continuous.comp_continuousOn (hq.sub continuousOn_const)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf
    refine Integrable.mono' (h_int.norm.const_mul (max B 0)) (h_int.aestronglyMeasurable.mul
      (by rw [euclideanSurfaceMeasure_def]
          exact hf.aestronglyMeasurable isClosed_frontier.measurableSet)) ?_
    rw [euclideanSurfaceMeasure_def, ae_restrict_iff' isClosed_frontier.measurableSet]
    exact Eventually.of_forall fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max B 0)]
      exact mul_le_mul_of_nonneg_left ((hB x hx).trans (le_max_left _ _)) (abs_nonneg _)
  have hrew : (fun x ↦ ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
      (x₀ - x).ofLp i * (1 / ‖x₀ - x‖ ^ 5)) =
      fun x ↦ (-(3 / (4 * Real.pi)))⁻¹ * ((8 * Real.pi)⁻¹ * ∑ j : Fin 3,
        ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j) := by
    funext x; rw [exact_stresslet_sub_integrand_eq]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  rw [hrew]; exact ((integrable_finsetSum _ fun j _ ↦ hint_s j).const_mul _).const_mul _

private lemma regDoubleLayerSubtracted_sub_exact_ofLp_apply
    {s G : ℝ → ℝ} (hfac : ∀ r : ℝ, s r = r ^ 5 * G (r ^ 2)) (hG : Continuous G) (δ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 2 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hq : ContinuousOn q (frontier Ω))
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) (i : Fin 3) :
    (regDoubleLayerSubtracted s δ Ω q x₀ x₀ - exactDoubleLayer Ω q x₀).ofLp i =
      -(3 / (4 * Real.pi)) *
        ∫ x, ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
          (x₀ - x).ofLp i * ((s (‖x₀ - x‖ / δ) - 1) / ‖x₀ - x‖ ^ 5)
          ∂(euclideanSurfaceMeasure Ω) := by
  have hsub := hΩ.integral_stresslet_sub_frontier_eq hq hx₀ i
  have h_ex : (exactDoubleLayer Ω q x₀).ofLp i =
      -(3 / (4 * Real.pi)) *
          (∫ x, ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (x₀ - x).ofLp i * (1 / ‖x₀ - x‖ ^ 5) ∂(euclideanSurfaceMeasure Ω)) +
        (1 / 2) * (q x₀).ofLp i := by
    change (8 * Real.pi)⁻¹ * _ = _
    have h1 : (∫ x, ∑ j : Fin 3,
        ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
        ∂(euclideanSurfaceMeasure Ω)) =
      (∫ x, ∑ j : Fin 3,
        ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x - q x₀).ofLp j
        ∂(euclideanSurfaceMeasure Ω)) + 4 * Real.pi * (q x₀).ofLp i := by linarith
    rw [h1, mul_add, ← integral_const_mul]
    simp_rw [exact_stresslet_sub_integrand_eq]
    rw [integral_const_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp; ring
  have h_reg : (regDoubleLayerSubtracted s δ Ω q x₀ x₀).ofLp i =
      -(3 / (4 * Real.pi)) *
          (∫ x, ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
            (x₀ - x).ofLp i * (δ⁻¹ ^ 5 * G (‖x₀ - x‖ ^ 2 / δ ^ 2))
            ∂(euclideanSurfaceMeasure Ω)) +
        (1 / 2) * (q x₀).ofLp i := by
    rw [regDoubleLayerSubtracted_eq_profile hfac, regDoubleLayerProfile_ofLp_apply,
      stokesSolidAngleWeight_of_mem_frontier hΩ.isOpen hx₀]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp; ring
  rw [PiLp.sub_apply, h_reg, h_ex, add_sub_add_right_eq_sub, ← mul_sub,
    ← integral_sub (integrable_regDoubleLayerProfile hG δ hΩ hq x₀ x₀ i)
      (integrable_exact_stresslet_sub_integrand hΩ hq hx₀ i)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rcases eq_or_ne x₀ x with rfl | hx₀x
  · simp
  · have hprof : δ⁻¹ ^ 5 * G (‖x₀ - x‖ ^ 2 / δ ^ 2) = s (‖x₀ - x‖ / δ) / ‖x₀ - x‖ ^ 5 := by
      have hn : ‖x₀ - x‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀x))
      rw [hfac, div_pow, div_pow, inv_pow]; generalize ‖x₀ - x‖ ^ 5 = A at hn ⊢; field_simp [hn]
    rw [hprof]; ring


private lemma exists_regDoubleLayerSubtracted_error_le_pow_five_of_moment
    {s G : ℝ → ℝ} (hfac : ∀ r : ℝ, s r = r ^ 5 * G (r ^ 2))
    (hG : Continuous G) (hs_cont : Continuous s)
    (hE_cd : ContDiffOn ℝ 2 (fun u ↦ (s u - 1) / u ^ 5) (Ioi 0))
    {N_tail : ℕ} {C_tail : ℝ}
    (htail : ∀ r ≥ 0, |s r - 1| ≤ C_tail * (1 + r ^ N_tail) * Real.exp (-r ^ 2))
    (hE_bounds : ∃ C > 0, ∀ u > 0,
      |(s u - 1) / u ^ 5| ≤ C / u ^ 5 ∧ |(s u - 1) / u ^ 5| ≤ C / u ^ 11 ∧
      |(s u - 1) / u ^ 5| ≤ C / u ^ 15 ∧
      |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C / u ^ 6 ∧
      |deriv (fun t ↦ (s t - 1) / t ^ 5) u| ≤ C / u ^ 12 ∧
      |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C / u ^ 7 ∧
      |deriv (deriv (fun t ↦ (s t - 1) / t ^ 5)) u| ≤ C / u ^ 14)
    (hmom : ∫ r in Ioi (0 : ℝ), r ^ 2 * (s r - 1) = 0)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 5 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted s δ Ω q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
            ∂(euclideanSurfaceMeasure Ω))‖ ≤ C * δ ^ 5 := by
  have hΩ2 : IsBoundedCkHolderDomain 2 0 Ω :=
    isBoundedCkHolderDomain_of_le hΩ (by norm_num) (by norm_num)
  have : IsFiniteMeasure (euclideanSurfaceMeasure Ω) := hΩ.isFiniteMeasure_euclideanSurfaceMeasure
  obtain ⟨C_E, _, hE_all⟩ := hE_bounds
  obtain ⟨Q, r₀, M, ψ, hr₀, hM, hψ_cd, hψ0, hfderiv0, _, _, _, hmatch⟩ :=
    hΩ.exists_tangent_aligned_chart hx₀
  let C_chart : BoundaryGraphChart 3 := { center := x₀, rotation := Q, profile := ψ }
  let ε_ψ : ℝ := min (min (r₀ / 2) M) ((2 * M + 2) * r₀)
  have hε_ψ : 0 < ε_ψ := by dsimp only [ε_ψ]; positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuousAt_iff.mp (hψ_cd.continuous.continuousAt (x := 0)) ε_ψ hε_ψ
  let r₁ : ℝ := min (r₀ / 2) δ₁
  have hr₁ : 0 < r₁ := lt_min (half_pos hr₀) hδ₁_pos
  have hr₁_r₀ : r₁ < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀)
  have hψ_small : ∀ ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₁,
      |ψ ξ| < r₀ / 2 ∧ |ψ ξ| < M ∧ |ψ ξ| < (2 * M + 2) * r₀ := by
    intro ξ hξ
    have h1 : |ψ ξ| < ε_ψ := by
      have hdist : dist ξ 0 < δ₁ := by
        rw [dist_zero_right]; exact lt_of_lt_of_le (mem_ball_zero_iff.mp hξ) (min_le_right _ _)
      simpa [hψ0, Real.dist_eq] using hδ₁ hdist
    exact ⟨lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_left _ _)),
      lt_of_lt_of_le h1 ((min_le_left _ _).trans (min_le_right _ _)),
      lt_of_lt_of_le h1 (min_le_right _ _)⟩
  let Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun ξ ↦ x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))
  let Γ_patch : Set (EuclideanSpace ℝ (Fin 3)) := Φ '' ball 0 r₁
  have hΦ_cont : Continuous Φ :=
    continuous_const.add (Q.symm.continuous.comp
      (((contDiff_euclideanSplitJoin_pair (by norm_num : 0 < 3)).of_le (by norm_num)).comp
        (contDiff_id.prodMk hψ_cd)).continuous)
  have hΓ_meas : MeasurableSet Γ_patch := by
    have hball_eq : ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ =
        ⋃ n : ℕ, closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₁ - 1 / (n + 1 : ℝ)) := by
      ext ξ; simp only [mem_ball_zero_iff, mem_iUnion, mem_closedBall_zero_iff]
      refine ⟨fun hlt ↦ ?_, fun ⟨n, hle⟩ ↦ lt_of_le_of_lt hle (sub_lt_self _ (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (r₁ - ‖ξ‖)⁻¹
      have hpos : 0 < r₁ - ‖ξ‖ := sub_pos.mpr hlt
      refine ⟨n, ?_⟩
      have h2 : 1 / (n + 1 : ℝ) < r₁ - ‖ξ‖ := by
        rw [one_div]; exact inv_lt_of_inv_lt₀ hpos (hn.trans (lt_add_one _))
      linarith
    have himg : Γ_patch =
        ⋃ n : ℕ, Φ '' closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₁ - 1 / (n + 1 : ℝ)) := by
      dsimp only [Γ_patch]; rw [hball_eq, Set.image_iUnion]
    rw [himg]
    exact MeasurableSet.iUnion fun n ↦
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (r₁ - 1 / (n + 1 : ℝ))).image
        hΦ_cont).isClosed.measurableSet
  have hΓ_sub : Γ_patch ⊆ frontier Ω := by
    rintro _ ⟨ξ, hξ, rfl⟩
    let w : EuclideanSpace ℝ (Fin 3) := @euclideanSplitJoin 3 ξ (ψ ξ)
    have hw_cyl : w ∈ boundaryCylinder 3 r₀ M := by
      rw [mem_boundaryCylinder, tangentialCoord_euclideanSplitJoin,
        verticalCoord_euclideanSplitJoin (by norm_num)]
      exact ⟨(mem_ball_zero_iff.mp hξ).trans hr₁_r₀, (hψ_small ξ hξ).2.2⟩
    have hw_fr : w ∈ C_chart.toCoord '' frontier Ω ∩ boundaryCylinder 3 r₀ M := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).2, mem_ofPred_eq]
      exact ⟨hw_cyl, by simp [w]⟩
    rw [mem_inter_iff, C_chart.mem_image_toCoord, BoundaryGraphChart.fromCoord_apply] at hw_fr
    exact hw_fr.1
  have hball_sub : ball x₀ r₁ ∩ frontier Ω ⊆ Γ_patch := by
    intro x ⟨hx_ball, hx_fr⟩
    have hx_cyl : x ∈ ball C_chart.center r₀ ∩ frontier Ω :=
      ⟨ball_subset_ball hr₁_r₀.le hx_ball, hx_fr⟩
    rw [C_chart.inter_ball_frontier_eq hmatch hr₀ hM.le, mem_ofPred_eq] at hx_cyl
    let ξ : EuclideanSpace ℝ (Fin 2) := tangentialCoord (C_chart.toCoord x)
    have hξ_mem : ξ ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) r₁ := by
      rw [mem_ball_zero_iff]
      calc ‖ξ‖ ≤ ‖C_chart.toCoord x‖ := norm_tangentialCoord_le _
        _ = ‖Q (x - x₀)‖ := by simp [C_chart, BoundaryGraphChart.toCoord_apply]
        _ = ‖x - x₀‖ := Q.norm_map _
        _ < r₁ := mem_ball_iff_norm.mp hx_ball
    refine ⟨ξ, hξ_mem, ?_⟩
    have hto : C_chart.toCoord x = @euclideanSplitJoin 3 ξ (ψ ξ) := by
      have hv : verticalCoord (C_chart.toCoord x) = ψ ξ := hx_cyl.2
      rw [← hv]; exact (euclideanSplitJoin_tangentialCoord_verticalCoord _).symm
    have hfrom := congrArg C_chart.fromCoord hto
    rw [C_chart.fromCoord_toCoord, BoundaryGraphChart.fromCoord_apply] at hfrom
    exact hfrom.symm
  have hfar_ge : ∀ x ∈ frontier Ω \ Γ_patch, r₁ ≤ ‖x₀ - x‖ := by
    intro x ⟨hx_fr, hx_not⟩
    by_contra hlt; push Not at hlt
    exact hx_not (hball_sub ⟨by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hlt, hx_fr⟩)
  have hK_comp : IsCompact (frontier Ω) :=
    hΩ.isBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hq_cont : Continuous q := hq.continuous
  obtain ⟨B_q, hBq⟩ := hK_comp.exists_bound_of_continuousOn
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      ‖x₀ - x‖ ^ 3 * ‖q x - q x₀‖).continuousOn
  let M_q : ℝ := max B_q 0
  let K₅ : ℝ := 2 + ((Nat.factorial 5) : ℝ) + ((Nat.factorial (5 + N_tail)) : ℝ)
  let C_far : ℝ := M_q * r₁⁻¹ ^ 5 * (|C_tail| * K₅ * r₁⁻¹ ^ 5) *
    (euclideanSurfaceMeasure Ω).real univ
  have hCfar_nn : 0 ≤ C_far := by dsimp only [C_far, M_q, K₅]; positivity
  have hnear_i : ∀ i : Fin 3, ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      |∫ x in Γ_patch, ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
        (x₀ - x).ofLp i * ((s (‖x₀ - x‖ / δ) - 1) / ‖x₀ - x‖ ^ 5)
        ∂(euclideanSurfaceMeasure Ω)| ≤ C * δ ^ 5 := by
    intro i
    obtain ⟨C_i, hCi_pos, hCi⟩ := integral_chart_error_le_pow_five hs_cont hE_cd htail
      (fun u hu ↦ (hE_all u hu).1) (fun u hu ↦ (hE_all u hu).2.1)
      (fun u hu ↦ (hE_all u hu).2.2.1) (fun u hu ↦ (hE_all u hu).2.2.2.1)
      (fun u hu ↦ (hE_all u hu).2.2.2.2.1) (fun u hu ↦ (hE_all u hu).2.2.2.2.2.1)
      (fun u hu ↦ (hE_all u hu).2.2.2.2.2.2) hmom hψ_cd hψ0 hfderiv0 hq x₀ hr₁ i
    refine ⟨C_i, hCi_pos, fun δ hδ ↦ ?_⟩
    obtain ⟨hδ_pos, hδ1⟩ := hδ
    let g_i : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
        (x₀ - x).ofLp i * ((s (‖x₀ - x‖ / δ) - 1) / ‖x₀ - x‖ ^ 5)
    have hmeas_eq : (euclideanSurfaceMeasure Ω).restrict Γ_patch = μHE[2].restrict Γ_patch := by
      rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hΓ_meas, inter_eq_left.mpr hΓ_sub]
    have himg_eq : Γ_patch =
        (chartSplitIso3 C_chart).symm '' (TauCeti.normalGraphEmbedding ψ '' ball 0 r₁) := by
      rw [← Set.image_comp]; refine Set.image_congr fun ξ _ ↦ ?_
      simp [Function.comp_apply, normalGraphEmbedding_eq3, chartSplitIso3_symm_apply,
        BoundaryGraphChart.fromCoord_apply, C_chart, Φ]
    have hmp : MeasurePreserving (chartSplitIso3 C_chart).symm μHE[2] μHE[2] :=
      (chartSplitIso3 C_chart).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure 2
    have hfrk : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    have hpull : ∫ x in Γ_patch, g_i x ∂(euclideanSurfaceMeasure Ω) =
        ∫ ξ in ball (0 : EuclideanSpace ℝ (Fin 2)) r₁,
          Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) * g_i (Φ ξ) := by
      rw [hmeas_eq, himg_eq,
        hmp.setIntegral_image_emb (chartSplitIso3 C_chart).symm.toHomeomorph.measurableEmbedding]
      have hg_int :=
        TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
          (φ := ψ) (s := ball (0 : EuclideanSpace ℝ (Fin 2)) r₁) isOpen_ball.measurableSet
          (fun ξ _ ↦ (hψ_cd.differentiable (by norm_num)).differentiableAt)
          (fun w ↦ g_i ((chartSplitIso3 C_chart).symm w))
      rw [hfrk] at hg_int; rw [hg_int]
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun ξ _ ↦ ?_
      simp [smul_eq_mul, normalGraphEmbedding_eq3, chartSplitIso3_symm_apply,
        BoundaryGraphChart.fromCoord_apply, C_chart, Φ]
    have hae_integrand : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) * g_i (Φ ξ)) =ᵐ[volume.restrict (ball 0 r₁)]
        fun ξ : EuclideanSpace ℝ (Fin 2) ↦
          ⟪-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))),
            q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
          (ψ ξ - fderiv ℝ ψ ξ ξ) * (-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))).ofLp i *
          (δ⁻¹ ^ 5 * ((s (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) - 1) /
            (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) ^ 5)) := by
      rw [EventuallyEq, ae_restrict_iff' isOpen_ball.measurableSet]
      filter_upwards [show ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2) ∂volume, ξ ≠ 0 by rw [ae_iff]; simp]
        with ξ hξ0 hξ
      have hν := domainOutwardUnitNormal_boundaryGraphChart (by norm_num : 2 ≤ 3)
        hmatch (hψ_cd.of_le (by norm_num)).contDiffOn (ball_subset_ball hr₁_r₀.le hξ)
        (hψ_small ξ hξ).2.2
      have hsub_Φ : x₀ - Φ ξ = -(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) := by
        dsimp only [Φ]; abel
      have hgrad_norm : ‖∇ ψ ξ‖ = ‖fderiv ℝ ψ ξ‖ :=
        LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ψ ξ)
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) := by positivity
      have hinner_ν : Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) *
          ⟪x₀ - Φ ξ, domainOutwardUnitNormal Ω (Φ ξ)⟫_ℝ = ψ ξ - fderiv ℝ ψ ξ ξ := by
        have hΦ_eq : C_chart.center + C_chart.rotation.symm (@euclideanSplitJoin 3 ξ (ψ ξ)) =
            Φ ξ := rfl
        rw [hsub_Φ, ← hΦ_eq, hν]
        dsimp only [C_chart]
        rw [inner_neg_left, Q.symm.inner_map_map, real_inner_smul_right,
          inner_euclideanSplitJoin_of_pos (by norm_num : 0 < 3), hgrad_norm]
        have hgrad_inner : ⟪ξ, ∇ ψ ξ⟫_ℝ = fderiv ℝ ψ ξ ξ := by
          rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
        rw [hgrad_inner]; have hne_s := hsqrt_pos.ne'; field_simp [hne_s]; ring
      have hv_ne : ‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ ≠ 0 := by
        have hge : ‖ξ‖ ≤ ‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ := by
          rw [norm_neg, Q.symm.norm_map]
          exact Real.le_sqrt_of_sq_le (by
            rw [norm_sq_euclideanSplitJoin (by norm_num)]; linarith [sq_nonneg (ψ ξ)]) |>.trans_eq
            (Real.sqrt_sq (norm_nonneg _))
        exact (lt_of_lt_of_le (norm_pos_iff.mpr hξ0) hge).ne'
      have hquot : (s (‖x₀ - Φ ξ‖ / δ) - 1) / ‖x₀ - Φ ξ‖ ^ 5 =
          δ⁻¹ ^ 5 * ((s (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) - 1) /
            (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) ^ 5) := by
        rw [hsub_Φ, div_pow, inv_pow]
        have hd5 : δ ^ 5 ≠ 0 := pow_ne_zero 5 hδ_pos.ne'
        have hv5 : ‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ ^ 5 ≠ 0 := pow_ne_zero 5 hv_ne
        field_simp
      dsimp only [g_i]
      calc Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) *
            (⟪x₀ - Φ ξ, q (Φ ξ) - q x₀⟫_ℝ * ⟪x₀ - Φ ξ, domainOutwardUnitNormal Ω (Φ ξ)⟫_ℝ *
              (x₀ - Φ ξ).ofLp i * ((s (‖x₀ - Φ ξ‖ / δ) - 1) / ‖x₀ - Φ ξ‖ ^ 5))
          = ⟪x₀ - Φ ξ, q (Φ ξ) - q x₀⟫_ℝ *
              (Real.sqrt (1 + ‖fderiv ℝ ψ ξ‖ ^ 2) * ⟪x₀ - Φ ξ, domainOutwardUnitNormal Ω (Φ ξ)⟫_ℝ) *
              (x₀ - Φ ξ).ofLp i * ((s (‖x₀ - Φ ξ‖ / δ) - 1) / ‖x₀ - Φ ξ‖ ^ 5) := by ring
        _ = ⟪-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))),
              q (x₀ + Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ))) - q x₀⟫_ℝ *
            (ψ ξ - fderiv ℝ ψ ξ ξ) * (-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))).ofLp i *
            (δ⁻¹ ^ 5 * ((s (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) - 1) /
              (‖-(Q.symm (@euclideanSplitJoin 3 ξ (ψ ξ)))‖ / δ) ^ 5)) := by
            rw [hinner_ν, hquot, hsub_Φ]
    rw [hpull, integral_congr_ae hae_integrand]
    exact (hCi δ ⟨hδ_pos, hδ1⟩).2
  choose C_near hCnear_pos hCnear using hnear_i
  refine ⟨∑ i : Fin 3, (3 / (4 * Real.pi)) * (C_near i + C_far),
    Finset.sum_pos (fun i _ ↦ by have := hCnear_pos i; positivity) Finset.univ_nonempty,
    fun δ hδ ↦ ?_⟩
  obtain ⟨hδ_pos, hδ1⟩ := hδ
  have hcomp_i : ∀ i : Fin 3,
      |(regDoubleLayerSubtracted s δ Ω q x₀ x₀ - exactDoubleLayer Ω q x₀).ofLp i| ≤
        ((3 / (4 * Real.pi)) * (C_near i + C_far)) * δ ^ 5 := by
    intro i
    rw [regDoubleLayerSubtracted_sub_exact_ofLp_apply hfac hG δ hΩ2
        hq.continuous.continuousOn hx₀ i,
      abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 3 / (4 * Real.pi))]
    let g_i : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦
      ⟪x₀ - x, q x - q x₀⟫_ℝ * ⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ *
        (x₀ - x).ofLp i * ((s (‖x₀ - x‖ / δ) - 1) / ‖x₀ - x‖ ^ 5)
    have hint_g : Integrable g_i (euclideanSurfaceMeasure Ω) := by
      have h1 := integrable_regDoubleLayerProfile hG δ hΩ2 hq.continuous.continuousOn x₀ x₀ i
      have h2 := integrable_exact_stresslet_sub_integrand hΩ2 hq.continuous.continuousOn hx₀ i
      refine (h1.sub h2).congr (Eventually.of_forall fun x ↦ ?_)
      rw [Pi.sub_apply]; dsimp only [g_i]
      rcases eq_or_ne x₀ x with rfl | hx₀x
      · simp
      · have hn : ‖x₀ - x‖ ^ 5 ≠ 0 := pow_ne_zero 5 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀x))
        have hprof : δ⁻¹ ^ 5 * G (‖x₀ - x‖ ^ 2 / δ ^ 2) = s (‖x₀ - x‖ / δ) / ‖x₀ - x‖ ^ 5 := by
          rw [hfac, div_pow, div_pow, inv_pow]; generalize ‖x₀ - x‖ ^ 5 = A at hn ⊢; field_simp [hn]
        rw [hprof]; ring
    have hsplit_g : ∫ x, g_i x ∂(euclideanSurfaceMeasure Ω) =
        (∫ x in Γ_patch, g_i x ∂(euclideanSurfaceMeasure Ω)) +
        (∫ x in Γ_patchᶜ, g_i x ∂(euclideanSurfaceMeasure Ω)) :=
      (integral_add_compl hΓ_meas hint_g).symm
    have hfar_le : |∫ x in Γ_patchᶜ, g_i x ∂(euclideanSurfaceMeasure Ω)| ≤ C_far * δ ^ 5 := by
      rw [← Real.norm_eq_abs]
      by_cases hμ0 : (euclideanSurfaceMeasure Ω).real univ = 0
      · have hμ_univ : euclideanSurfaceMeasure Ω univ = 0 := by
          rcases (ENNReal.toReal_eq_zero_iff _).mp hμ0 with h | h
          · exact h
          · exact absurd h (measure_ne_top _ _)
        have hμ_zero : euclideanSurfaceMeasure Ω = 0 := Measure.measure_univ_eq_zero.mp hμ_univ
        rw [hμ_zero, Measure.restrict_zero, integral_zero_measure, norm_zero]
        positivity
      · refine (norm_integral_le_integral_norm _).trans ?_
        have hae_far : ∀ᵐ x ∂((euclideanSurfaceMeasure Ω).restrict Γ_patchᶜ),
            ‖g_i x‖ ≤ C_far / (euclideanSurfaceMeasure Ω).real univ * δ ^ 5 := by
          rw [euclideanSurfaceMeasure_def, Measure.restrict_restrict hΓ_meas.compl,
            ae_restrict_iff' (hΓ_meas.compl.inter isClosed_frontier.measurableSet),
            ← euclideanSurfaceMeasure_def]
          refine Eventually.of_forall fun x ⟨hx_compl, hx_fr⟩ ↦ ?_
          have hx_ge : r₁ ≤ ‖x₀ - x‖ := hfar_ge x ⟨hx_fr, hx_compl⟩
          have hnx_pos : 0 < ‖x₀ - x‖ := lt_of_lt_of_le hr₁ hx_ge
          have hu_pos : 0 < ‖x₀ - x‖ / δ := div_pos hnx_pos hδ_pos
          have hs_sub : |s (‖x₀ - x‖ / δ) - 1| ≤ (|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5 := by
            have h1 := (htail (‖x₀ - x‖ / δ) hu_pos.le).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_abs_self C_tail)
                  (add_nonneg zero_le_one (pow_nonneg hu_pos.le N_tail)))
                (Real.exp_nonneg _))
            have h2 : |C_tail| * ((1 + (‖x₀ - x‖ / δ) ^ N_tail) * Real.exp (-(‖x₀ - x‖ / δ) ^ 2)) ≤
                |C_tail| * (K₅ / (‖x₀ - x‖ / δ) ^ 5) :=
              mul_le_mul_of_nonneg_left (gaussian_weighted_le_inv_pow hu_pos N_tail 5)
                (abs_nonneg C_tail)
            have h3 : |C_tail| * (K₅ / (‖x₀ - x‖ / δ) ^ 5) ≤
                (|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5 := by
              have hpow_ge : (r₁ / δ) ^ 5 ≤ (‖x₀ - x‖ / δ) ^ 5 :=
                pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hx_ge hδ_pos.le) 5
              calc |C_tail| * (K₅ / (‖x₀ - x‖ / δ) ^ 5)
                  ≤ |C_tail| * (K₅ / (r₁ / δ) ^ 5) := by gcongr
                _ = (|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5 := by
                    have hne1 := hr₁.ne'; have hne2 := hδ_pos.ne'; field_simp
            exact ((h1.trans_eq (mul_assoc _ _ _)).trans h2).trans h3
          have hi1 := abs_real_inner_le_norm (x₀ - x) (q x - q x₀)
          have hi2 : |⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ| ≤ ‖x₀ - x‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_of_le_one_right (norm_nonneg _) (norm_domainOutwardUnitNormal_le_one Ω x))
          have hi3 : |(x₀ - x).ofLp i| ≤ ‖x₀ - x‖ := PiLp.norm_apply_le (x₀ - x) i
          have hq_bd : ‖x₀ - x‖ ^ 3 * ‖q x - q x₀‖ ≤ M_q :=
            (le_abs_self _).trans ((hBq x hx_fr).trans (le_max_left B_q 0))
          dsimp only [g_i]
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos (pow_pos hnx_pos 5)]
          calc |⟪x₀ - x, q x - q x₀⟫_ℝ| * |⟪x₀ - x, domainOutwardUnitNormal Ω x⟫_ℝ| *
                |(x₀ - x).ofLp i| * (|s (‖x₀ - x‖ / δ) - 1| / ‖x₀ - x‖ ^ 5)
              ≤ (‖x₀ - x‖ * ‖q x - q x₀‖) * ‖x₀ - x‖ * ‖x₀ - x‖ *
                  (((|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5) / r₁ ^ 5) := by gcongr
            _ = (‖x₀ - x‖ ^ 3 * ‖q x - q x₀‖) * r₁⁻¹ ^ 5 * (|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5 := by
                have hne1 := hr₁.ne'; field_simp
            _ ≤ M_q * r₁⁻¹ ^ 5 * (|C_tail| * K₅ * r₁⁻¹ ^ 5) * δ ^ 5 := by gcongr
            _ = C_far / (euclideanSurfaceMeasure Ω).real univ * δ ^ 5 := by
                dsimp only [C_far]; field_simp [hμ0]
        refine (setIntegral_mono_ae_restrict hint_g.integrableOn.norm
          (integrableOn_const (hs := measure_ne_top _ _)) hae_far).trans ?_
        rw [setIntegral_const, smul_eq_mul, mul_comm]
        have hmeas_le : (euclideanSurfaceMeasure Ω).real Γ_patchᶜ ≤
            (euclideanSurfaceMeasure Ω).real univ := measureReal_mono (subset_univ _)
        calc (C_far / (euclideanSurfaceMeasure Ω).real univ * δ ^ 5) *
              (euclideanSurfaceMeasure Ω).real Γ_patchᶜ
            ≤ (C_far / (euclideanSurfaceMeasure Ω).real univ * δ ^ 5) *
                (euclideanSurfaceMeasure Ω).real univ := by gcongr
          _ = C_far * δ ^ 5 := by field_simp [hμ0]
    rw [hsplit_g]
    calc (3 / (4 * Real.pi)) *
          |(∫ x in Γ_patch, g_i x ∂(euclideanSurfaceMeasure Ω)) +
            (∫ x in Γ_patchᶜ, g_i x ∂(euclideanSurfaceMeasure Ω))|
        ≤ (3 / (4 * Real.pi)) *
            (|∫ x in Γ_patch, g_i x ∂(euclideanSurfaceMeasure Ω)| +
              |∫ x in Γ_patchᶜ, g_i x ∂(euclideanSurfaceMeasure Ω)|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ ≤ (3 / (4 * Real.pi)) * (C_near i * δ ^ 5 + C_far * δ ^ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add (hCnear i δ ⟨hδ_pos, hδ1⟩) hfar_le) (by positivity)
      _ = ((3 / (4 * Real.pi)) * (C_near i + C_far)) * δ ^ 5 := by ring
  let diff := regDoubleLayerSubtracted s δ Ω q x₀ x₀ - exactDoubleLayer Ω q x₀
  have hnorm_le : ‖diff‖ ≤ ∑ i : Fin 3, |diff.ofLp i| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _),
      EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin 3, ‖diff.ofLp i‖ ^ 2 = |diff.ofLp i| ^ 2 := fun _ ↦ rfl
    simp_rw [hsq, Fin.sum_univ_three]
    nlinarith [abs_nonneg (diff.ofLp 0), abs_nonneg (diff.ofLp 1), abs_nonneg (diff.ofLp 2)]
  calc ‖diff‖ ≤ ∑ i : Fin 3, |diff.ofLp i| := hnorm_le
    _ ≤ ∑ i : Fin 3, ((3 / (4 * Real.pi)) * (C_near i + C_far)) * δ ^ 5 :=
        Finset.sum_le_sum fun i _ ↦ hcomp_i i
    _ = (∑ i : Fin 3, (3 / (4 * Real.pi)) * (C_near i + C_far)) * δ ^ 5 :=
        (Finset.sum_mul _ _ _).symm

/-- **On-surface $O(\delta^5)$ regularization accuracy (`\label{sec:new_regularization}`,
Eqs. (11)–(15))**:
for the new fifth-degree surface stresslet smoothing factor `stokesSurfaceSmoothingNew`, on any
bounded $C^5$ domain $\Omega \subset \mathbb{R}^3$, any $C^4$ density $q$, and any boundary point
$x_0 \in \partial\Omega$, the regularized subtracted double-layer potential converges to the exact
on-surface Stokes double-layer potential at rate $O(\delta^5)$ as $\delta \downarrow 0^+$.
Because the subtracted double-layer integrand has odd leading parity in a tangent-aligned chart,
the non-zero zeroth moment $\int_0^\infty (s_3^\#(r) - 1)\,dr = -\frac{16}{9\sqrt{\pi}} \ne 0$
cancels automatically, leaving only the single second-moment condition
$\int_0^\infty r^2 (s_3^\#(r) - 1)\,dr = 0$. -/
theorem exists_regDoubleLayerSubtracted_new_error_le_pow_five
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 5 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingNew δ Ω q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
            ∂(euclideanSurfaceMeasure Ω))‖ ≤ C * δ ^ 5 := by
  obtain ⟨C_tail, _, htail⟩ := exists_stokesSurfaceSmoothingNew_sub_one_bound
  exact exists_regDoubleLayerSubtracted_error_le_pow_five_of_moment
    stokesSurfaceSmoothingNew_eq_pow_five_mul_profile contDiff_stokesSurfaceProfileNew.continuous
    contDiff_stokesSurfaceSmoothingNew.continuous
    (contDiffOn_stokesSurfaceSmoothingNew_error_quotient.of_le (by norm_num)) htail
    (error_quotient_high_power_bounds_of_gaussian
      exists_deriv_stokesSurfaceSmoothingNew_error_quotient_gaussian_bounds)
    integral_Ioi_sq_mul_stokesSurfaceSmoothingNew_sub_one hΩ hq hx₀

/-- **On-surface $O(\delta^5)$ regularization accuracy for the original seventh-degree kernel**:
for `stokesSurfaceSmoothingOrig`, on any bounded $C^5$ domain $\Omega \subset \mathbb{R}^3$, any
$C^4$ density $q$, and any boundary point $x_0 \in \partial\Omega$, the regularized subtracted
double-layer potential converges to the exact on-surface Stokes double-layer potential at rate
$O(\delta^5)$ as $\delta \downarrow 0^+$. -/
theorem exists_regDoubleLayerSubtracted_orig_error_le_pow_five
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsBoundedCkHolderDomain 5 0 Ω)
    {q : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hq : ContDiff ℝ 4 q)
    {x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ C > 0, ∀ δ ∈ Ioc (0 : ℝ) 1,
      ‖regDoubleLayerSubtracted stokesSurfaceSmoothingOrig δ Ω q x₀ x₀ -
        (WithLp.toLp 2 fun i : Fin 3 ↦ (8 * Real.pi)⁻¹ *
          ∫ x, ∑ j : Fin 3,
            ⟪stressletColVec x₀ i j x, domainOutwardUnitNormal Ω x⟫_ℝ * (q x).ofLp j
            ∂(euclideanSurfaceMeasure Ω))‖ ≤ C * δ ^ 5 := by
  obtain ⟨C_tail, _, htail⟩ := exists_stokesSurfaceSmoothingOrig_sub_one_bound
  exact exists_regDoubleLayerSubtracted_error_le_pow_five_of_moment
    stokesSurfaceSmoothingOrig_eq_pow_five_mul_profile contDiff_stokesSurfaceProfileOrig.continuous
    contDiff_stokesSurfaceSmoothingOrig.continuous
    (contDiffOn_stokesSurfaceSmoothingOrig_error_quotient.of_le (by norm_num)) htail
    (error_quotient_high_power_bounds_of_gaussian
      exists_deriv_stokesSurfaceSmoothingOrig_error_quotient_gaussian_bounds)
    integral_Ioi_sq_mul_stokesSurfaceSmoothingOrig_sub_one hΩ hq hx₀

end Papers.arxiv_2108_13330

end
