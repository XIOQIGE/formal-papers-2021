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

public import Papers.arxiv_2104_14068.BoundaryJumps
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.Quadrature.CircleTrapezoidal
public import PaperLib.Optimization.Complementarity.Basic
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Orthogonality
public import PaperLib.Analysis.Electromagnetism.DipoleKernel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth & Spectral Quadrature, Surface Gradients, Collision LCP, and Validation Geometry

Formalizes Section 3 (`Discretization.tex`) of `arXiv:2104.14068v1`:

* Smooth Gauss–Legendre / periodic-trapezoidal quadrature on spheres (`sphericalQuad`,
  `sphereSL_eq_colat_azimuth_integral`, `sphericalQuad_exact_poly_trig`).
* Well-separated far-field vs. near-field target decomposition (`IsWellSeparated`, `farField`,
  `nearField`, `infDist_particleSurface_eq`).
* Truncated spherical harmonic transform (`paperSHTCoeff`, `truncatedSHT`, `truncatedSHTSolid`)
  and exact spectral evaluation of screened Laplace layer operators and normal derivatives on and
  off the unit sphere (`eq:truncatedsph`, `eq:neval_example`).
* Orthogonal surface-gradient vs. normal-derivative decomposition (`surfaceGradientOnSphere`,
  `gradient_decomp_surface_normal`, `eqn:grad_pot`) and Dirichlet ansatz normal derivatives.
* Linear complementarity problem formulation of contact resolution (`IsCollisionLCP`) and the
  three-particle validation geometry (`validationCenters`, `validationRadii`, `fig:BIE_validation`).

## Source correspondence

* `Discretization.tex:18-28` (``): smooth spherical quadrature and single-layer
  spherical coordinate representation.
* `Discretization.tex:30-36`: well-separated targets, far field, and near field.
* `Discretization.tex:44-61` (``, ``): truncated SHT
  and spectral near-singular/singular evaluation.
* `Discretization.tex:69-85` (``): surface-gradient and normal-derivative
  decomposition and Dirichlet ansatz boundary traces.
* `Discretization.tex:91, 121-131` (``): collision LCP and three-sphere
  validation test geometry.

## Formalization Notes

* `Discretization.tex:21`: azimuthal quadrature node omits index `k` (`2\pi/(2p+2)` instead of
  `2\pi k/(2p+2)`); `sphericalAzimuthNode` uses the corrected index-dependent formula.
* `Discretization.tex:49, 57`: truncated SHT inner sum begins at `m = 0` instead of `m = -n`;
  `truncatedSHT` and `truncatedSHTSolid` sum over all `-n ≤ m ≤ n`.
* `Discretization.tex:130`: center `(-1,0 2)` omits a comma; `validationCenters 2` is
  `(-1, 0, 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14068

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti
open scoped ContDiff Gradient Matrix.Norms.L2Operator Polynomial Real RealInnerProductSpace
open scoped Matrix Topology

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-! ### 1. Smooth Spherical Quadrature (`Discretization.tex:18-28`, `eq:SLSC`) -/

section SmoothQuadrature

/-- Gauss–Legendre cosine node `t_j = 2 ξ_j - 1 ∈ (-1, 1)` for `(p + 1)`-point spherical
quadrature (`Discretization.tex:21`). -/
def sphericalGaussLegendreCosNode (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  2 * Quadrature.gaussLegendreUnitNodes p j - 1

/-- Gauss–Legendre colatitude node `θ_j = arccos(t_j) ∈ (0, π)` (`Discretization.tex:21`). -/
def sphericalGaussLegendreColatNode (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  Real.arccos (sphericalGaussLegendreCosNode p j)

/-- Gauss–Legendre weight `w_j = 2 ω_j` on `[-1, 1]` for `(p + 1)`-point spherical quadrature. -/
def sphericalGaussLegendreWeight (p : ℕ) (j : Fin (p + 1)) : ℝ :=
  2 * (Quadrature.gaussLegendreUnitRule p).weights j

/-- Equidistant azimuthal node `φ_k = 2π k / (2p + 2)` (`k : Fin (2p + 2)`), repairing the
omitted `k` factor in `Discretization.tex:21`. -/
def sphericalAzimuthNode (p : ℕ) (k : Fin (2 * p + 2)) : ℝ :=
  Quadrature.circleTrapezoidalNode (2 * p + 2) k

/-- Order-`p` Gauss–Legendre / periodic-trapezoidal quadrature rule on `S(c, r)`. -/
def sphericalQuad (p : ℕ) (c : ℝ³) (r : ℝ) (f : ℝ³ → ℝ) : ℝ :=
  r ^ 2 * (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) *
    ∑ j : Fin (p + 1), ∑ k : Fin (2 * p + 2),
      sphericalGaussLegendreWeight p j *
        f (c + r • (SphericalHarmonic.colatSpherePoint
          (sphericalGaussLegendreColatNode p j) (sphericalAzimuthNode p k) : ℝ³))

theorem sphericalGaussLegendreCosNode_def (p : ℕ) (j : Fin (p + 1)) :
    sphericalGaussLegendreCosNode p j = 2 * Quadrature.gaussLegendreUnitNodes p j - 1 := by
  rw [sphericalGaussLegendreCosNode]

theorem sphericalGaussLegendreColatNode_def (p : ℕ) (j : Fin (p + 1)) :
    sphericalGaussLegendreColatNode p j = Real.arccos (sphericalGaussLegendreCosNode p j) := by
  rw [sphericalGaussLegendreColatNode]

theorem sphericalGaussLegendreWeight_def (p : ℕ) (j : Fin (p + 1)) :
    sphericalGaussLegendreWeight p j = 2 * (Quadrature.gaussLegendreUnitRule p).weights j := by
  rw [sphericalGaussLegendreWeight]

theorem sphericalAzimuthNode_def (p : ℕ) (k : Fin (2 * p + 2)) :
    sphericalAzimuthNode p k = Quadrature.circleTrapezoidalNode (2 * p + 2) k := by
  rw [sphericalAzimuthNode]

theorem sphericalQuad_def (p : ℕ) (c : ℝ³) (r : ℝ) (f : ℝ³ → ℝ) :
    sphericalQuad p c r f =
      r ^ 2 * (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) *
        ∑ j : Fin (p + 1), ∑ k : Fin (2 * p + 2),
          sphericalGaussLegendreWeight p j *
            f (c + r • (SphericalHarmonic.colatSpherePoint
              (sphericalGaussLegendreColatNode p j) (sphericalAzimuthNode p k) : ℝ³)) := by
  rw [sphericalQuad]

/-- Every Gauss–Legendre cosine node lies strictly inside `(-1, 1)`. -/
theorem sphericalGaussLegendreCosNode_mem_Ioo (p : ℕ) (j : Fin (p + 1)) :
    sphericalGaussLegendreCosNode p j ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hj := Quadrature.gaussLegendreUnitNodes_mem_Ioo p j
  rw [sphericalGaussLegendreCosNode_def]
  exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- Every Gauss–Legendre colatitude node lies strictly inside `(0, π)`. -/
theorem sphericalGaussLegendreColatNode_mem_Ioo (p : ℕ) (j : Fin (p + 1)) :
    sphericalGaussLegendreColatNode p j ∈ Set.Ioo (0 : ℝ) π := by
  have hj := sphericalGaussLegendreCosNode_mem_Ioo p j
  rw [sphericalGaussLegendreColatNode_def]
  exact ⟨Real.arccos_pos.mpr hj.2, Real.arccos_lt_pi.mpr hj.1⟩

/-- Every Gauss–Legendre spherical quadrature weight is strictly positive. -/
theorem sphericalGaussLegendreWeight_pos (p : ℕ) (j : Fin (p + 1)) :
    0 < sphericalGaussLegendreWeight p j := by
  rw [sphericalGaussLegendreWeight_def]
  exact mul_pos two_pos (Quadrature.isPositive_gaussLegendreUnitRule p j)

/-- Gauss–Legendre spherical weights on `[-1, 1]` sum to `2`. -/
theorem sum_sphericalGaussLegendreWeight (p : ℕ) :
    ∑ j : Fin (p + 1), sphericalGaussLegendreWeight p j = 2 := by
  simp_rw [sphericalGaussLegendreWeight_def, ← Finset.mul_sum,
    (Quadrature.isExactOfDegree_gaussLegendreUnitRule p).sum_weights, mul_one]

private lemma mem_particleSurface_sphereMap (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (z : S²) :
    c + r • (z : ℝ³) ∈ particleSurface c r := by
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr, norm_eq_of_mem_sphere z, mul_one]

private lemma integrable_sphereMap_of_continuousOn (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {f : ℝ³ → ℝ}
    (hf : ContinuousOn f (particleSurface c r)) :
    Integrable (fun z : S² ↦ f (c + r • (z : ℝ³))) (volume : Measure ℝ³).toSphere := by
  have hcont : Continuous fun z : S² ↦ f (c + r • (z : ℝ³)) :=
    hf.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r))
      (mem_particleSurface_sphereMap c hr)
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Surface integral on `S(c, r)` (`0 ≤ r`) in colatitude-azimuth spherical coordinates. -/
theorem sphereIntegral_eq_colat_azimuth_integral (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) {f : ℝ³ → ℝ}
    (hf : ContinuousOn f (particleSurface c r)) :
    sphereIntegral c r f =
      r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          f (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) * Real.sin θ := by
  rw [sphereIntegral_def, smul_eq_mul,
    SphericalHarmonic.integral_unitSphere3D_real (integrable_sphereMap_of_continuousOn c hr hf)]

private lemma integrable_screenedGreen_sphereMap (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 < r)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (particleSurface c r)) (x : ℝ³) :
    Integrable (fun z : S² ↦ screenedGreen lam x (c + r • (z : ℝ³)) * μ (c + r • (z : ℝ³)))
      (volume : Measure ℝ³).toSphere := by
  have hμc : Continuous fun z : S² ↦ μ (c + r • (z : ℝ³)) :=
    hμ.comp_continuous (continuous_const.add (continuous_subtype_val.const_smul r))
      (mem_particleSurface_sphereMap c hr.le)
  by_cases hx : x ∈ particleSurface c r
  · have hu_norm : ‖r⁻¹ • (x - c)‖ = 1 := by
      rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hx
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), hx, inv_mul_cancel₀ hr.ne']
    let u : S² := ⟨r⁻¹ • (x - c), mem_sphere_zero_iff_norm.mpr hu_norm⟩
    have hxu : x = c + r • (u : ℝ³) := by
      simp [u, smul_smul, mul_inv_cancel₀ hr.ne']
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hμc.continuousOn
    have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hB u (Set.mem_univ u))
    have hGm : Measurable fun z : S² ↦ screenedGreen lam x (c + r • (z : ℝ³)) := by
      have hd : Measurable fun z : S² ↦ ‖x - (c + r • (z : ℝ³))‖ :=
        (continuous_const.sub (continuous_const.add
          (continuous_subtype_val.const_smul r))).norm.measurable
      have heq : (fun z : S² ↦ screenedGreen lam x (c + r • (z : ℝ³))) = fun z : S² ↦
          Real.exp (-lam * ‖x - (c + r • (z : ℝ³))‖) /
            (4 * π * ‖x - (c + r • (z : ℝ³))‖) :=
        funext fun z : S² ↦ screenedGreen_def lam x (c + r • (z : ℝ³))
      rw [heq]
      exact (Real.continuous_exp.measurable.comp (measurable_const.mul hd)).div
        (measurable_const.mul hd)
    have hm : AEStronglyMeasurable
        (fun z : S² ↦ screenedGreen lam x (c + r • (z : ℝ³)) * μ (c + r • (z : ℝ³)))
        (volume : Measure ℝ³).toSphere :=
      (hGm.mul hμc.measurable).aestronglyMeasurable
    let C : ℝ := Real.exp (|lam| * (2 * r)) / (4 * π * r)
    refine ((MvPolynomial.integrable_toSphere_inv_norm_sub u).const_mul (C * B)).mono' hm ?_
    filter_upwards with z
    have hdist : ‖x - (c + r • (z : ℝ³))‖ = r * ‖(u : ℝ³) - (z : ℝ³)‖ := by
      have hsub : x - (c + r • (z : ℝ³)) = r • ((u : ℝ³) - (z : ℝ³)) := by rw [hxu]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg hr.le]
    rw [Real.norm_eq_abs, abs_mul, screenedGreen_def, hdist]
    have hG_le : |Real.exp (-lam * (r * ‖(u : ℝ³) - (z : ℝ³)‖)) /
        (4 * π * (r * ‖(u : ℝ³) - (z : ℝ³)‖))| ≤ C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by
      rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le (by positivity))]
      by_cases hdz : ‖(u : ℝ³) - (z : ℝ³)‖ = 0
      · simp [hdz]
      · have hdp : 0 < ‖(u : ℝ³) - (z : ℝ³)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdz)
        have hle2 : ‖(u : ℝ³) - (z : ℝ³)‖ ≤ 2 :=
          (norm_sub_le (u : ℝ³) (z : ℝ³)).trans
            (by rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere z]; norm_num)
        have hexp : Real.exp (-lam * (r * ‖(u : ℝ³) - (z : ℝ³)‖)) ≤
            Real.exp (|lam| * (2 * r)) := by
          refine Real.exp_le_exp.mpr ?_
          calc -lam * (r * ‖(u : ℝ³) - (z : ℝ³)‖)
              ≤ |(-lam) * (r * ‖(u : ℝ³) - (z : ℝ³)‖)| := le_abs_self _
            _ = |lam| * (r * ‖(u : ℝ³) - (z : ℝ³)‖) := by
                rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hr.le (norm_nonneg _))]
            _ ≤ |lam| * (r * 2) := by gcongr
            _ = |lam| * (2 * r) := by ring
        calc Real.exp (-lam * (r * ‖(u : ℝ³) - (z : ℝ³)‖)) /
              (4 * π * (r * ‖(u : ℝ³) - (z : ℝ³)‖))
            ≤ Real.exp (|lam| * (2 * r)) / (4 * π * (r * ‖(u : ℝ³) - (z : ℝ³)‖)) := by gcongr
          _ = C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by simp only [C]; ring
    have hμb : |μ (c + r • (z : ℝ³))| ≤ B := by simpa [Real.norm_eq_abs] using hB z (Set.mem_univ z)
    calc |Real.exp (-lam * (r * ‖(u : ℝ³) - (z : ℝ³)‖)) /
            (4 * π * (r * ‖(u : ℝ³) - (z : ℝ³)‖))| * |μ (c + r • (z : ℝ³))|
        ≤ (C * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹) * B := mul_le_mul hG_le hμb (abs_nonneg _) (by positivity)
      _ = C * B * ‖(u : ℝ³) - (z : ℝ³)‖⁻¹ := by ring
  · have hd : Continuous fun z : S² ↦ ‖x - (c + r • (z : ℝ³))‖ :=
      (continuous_const.sub (continuous_const.add (continuous_subtype_val.const_smul r))).norm
    have hnz : ∀ z : S², 4 * π * ‖x - (c + r • (z : ℝ³))‖ ≠ 0 := fun z hz ↦ by
      have hsub0 : ‖x - (c + r • (z : ℝ³))‖ = 0 :=
        (mul_eq_zero.mp hz).resolve_left (by positivity)
      have hEq : x = c + r • (z : ℝ³) := sub_eq_zero.mp (norm_eq_zero.mp hsub0)
      exact hx (hEq ▸ mem_particleSurface_sphereMap c hr.le z)
    have hGc : Continuous fun z : S² ↦ screenedGreen lam x (c + r • (z : ℝ³)) :=
      ((Real.continuous_exp.comp (continuous_const.mul hd)).div (continuous_const.mul hd)
        hnz).congr fun z ↦ (screenedGreen_def lam x _).symm
    exact (hGc.mul hμc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Spherical-coordinate representation of the single-layer potential `sphereSL`
(`Discretization.tex:25-28`, ``). -/
theorem sphereSL_eq_colat_azimuth_integral (lam : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 < r)
    {μ : ℝ³ → ℝ} (hμ : ContinuousOn μ (particleSurface c r)) (x : ℝ³) :
    sphereSL lam c r μ x =
      r ^ 2 * ∫ θ in (0 : ℝ)..π,
        (∫ φ in (0 : ℝ)..(2 * π),
          screenedGreen lam x (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) *
            μ (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) * Real.sin θ := by
  rw [sphereSL_def, sphereIntegral_def, smul_eq_mul,
    SphericalHarmonic.integral_unitSphere3D_real (integrable_screenedGreen_sphereMap lam c hr hμ x)]

private lemma trigPoly_exists_mvPolynomial {d : ℕ} {T : ℝ → ℝ}
    (hT : Quadrature.IsTrigPolyDeg d T) :
    ∃ Q : MvPolynomial (Fin 2) ℝ,
      ∀ φ : ℝ, T φ = MvPolynomial.eval ![Real.cos φ, Real.sin φ] Q := by
  induction hT with
  | monomial _hab c =>
    rename_i a b
    exact ⟨MvPolynomial.C c * (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b), fun φ ↦ by simp⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨Q₁, hQ₁⟩ := ih₁
    obtain ⟨Q₂, hQ₂⟩ := ih₂
    exact ⟨Q₁ + Q₂, fun φ ↦ by simp [hQ₁ φ, hQ₂ φ]⟩

private lemma measurable_mvPolynomial_eval {α : Type*} [MeasurableSpace α]
    (Q : MvPolynomial (Fin 2) ℝ) (h0 h1 : α → ℝ) (hm0 : Measurable h0) (hm1 : Measurable h1) :
    Measurable fun x ↦ MvPolynomial.eval ![h0 x, h1 x] Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact measurable_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    fin_cases i
    · exact hp.mul hm0
    · exact hp.mul hm1

private lemma integrable_poly_trig_sphereMap (c : ℝ³) {r : ℝ} {f : ℝ³ → ℝ}
    (P : ℝ[X]) {d : ℕ} {T : ℝ → ℝ} (hT : Quadrature.IsTrigPolyDeg d T)
    (hf : ∀ θ φ, f (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) =
      P.eval (Real.cos θ) * T φ) :
    Integrable (fun z : S² ↦ f (c + r • (z : ℝ³))) (volume : Measure ℝ³).toSphere := by
  obtain ⟨Q, hQ⟩ := trigPoly_exists_mvPolynomial hT
  let den : S² → ℝ := fun z ↦ Real.sqrt (1 - (z : ℝ³) 2 ^ 2)
  let g : S² → ℝ := fun z ↦ P.eval ((z : ℝ³) 2) *
    MvPolynomial.eval ![((z : ℝ³) 0) / den z, ((z : ℝ³) 1) / den z] Q
  have hcoord (i : Fin 3) : Continuous fun z : S² ↦ (z : ℝ³) i :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val
  have hden_cont : Continuous den :=
    (continuous_const.sub ((hcoord 2).pow 2)).sqrt
  have hg_meas : Measurable g :=
    (P.continuous.measurable.comp (hcoord 2).measurable).mul
      (measurable_mvPolynomial_eval Q _ _ ((hcoord 0).measurable.div hden_cont.measurable)
        ((hcoord 1).measurable.div hden_cont.measurable))
  let nPole : S² := ⟨EuclideanSpace.single 2 (1 : ℝ), by simp⟩
  let sPole : S² := ⟨EuclideanSpace.single 2 (-1 : ℝ), by simp⟩
  have hae : (fun z : S² ↦ f (c + r • (z : ℝ³))) =ᵐ[(volume : Measure ℝ³).toSphere] g := by
    filter_upwards [ae_ne_toSphere nPole, ae_ne_toSphere sPole] with z hzN hzS
    obtain ⟨θ, hθ, φ, _, hcol⟩ := SphericalHarmonic.exists_colatSpherePoint_eq z
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc hθ
    have hsin_ne : Real.sin θ ≠ 0 := by
      intro h0
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [h0] at hsc
      have hcos_sq : Real.cos θ ^ 2 = 1 := by linarith
      have hz_eq : (z : ℝ³) = EuclideanSpace.single 2 (Real.cos θ) := by
        rw [← hcol, SphericalHarmonic.coe_colatSpherePoint]
        ext i; fin_cases i <;> simp [h0]
      rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
      · exact hzN (Subtype.ext (by simpa [nPole, h1] using hz_eq))
      · exact hzS (Subtype.ext (by simpa [sPole, hm1] using hz_eq))
    have hz0 : (z : ℝ³) 0 = Real.sin θ * Real.cos φ := by
      rw [← hcol, SphericalHarmonic.coe_colatSpherePoint]; simp
    have hz1 : (z : ℝ³) 1 = Real.sin θ * Real.sin φ := by
      rw [← hcol, SphericalHarmonic.coe_colatSpherePoint]; simp
    have hz2 : (z : ℝ³) 2 = Real.cos θ := by
      rw [← hcol, SphericalHarmonic.coe_colatSpherePoint]; simp
    have hden_eq : den z = Real.sin θ := by
      dsimp [den]
      rw [hz2, show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ],
        Real.sqrt_sq hsin_nn]
    have hfz : f (c + r • (z : ℝ³)) = P.eval (Real.cos θ) * T φ := by
      rw [← hcol, hf θ φ]
    rw [hfz, hQ φ]
    dsimp [g]
    rw [hz2, hden_eq, hz0, hz1, mul_div_cancel_left₀ _ hsin_ne,
      mul_div_cancel_left₀ _ hsin_ne]
  have hf_meas : AEStronglyMeasurable (fun z : S² ↦ f (c + r • (z : ℝ³)))
      (volume : Measure ℝ³).toSphere :=
    hg_meas.aestronglyMeasurable.congr hae.symm
  obtain ⟨BP, hBP⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  obtain ⟨BT, hBT⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
    hT.continuous.continuousOn
  have hBP_nn : 0 ≤ BP := le_trans (norm_nonneg _) (hBP 0 (by norm_num))
  have hBT_nn : 0 ≤ BT :=
    le_trans (norm_nonneg _) (hBT 0 ⟨neg_nonpos.mpr Real.pi_pos.le, Real.pi_pos.le⟩)
  refine ((integrable_const (BP * BT)).mono' hf_meas ?_)
  filter_upwards with z
  obtain ⟨θ, _, φ, hφ, hcol⟩ := SphericalHarmonic.exists_colatSpherePoint_eq z
  rw [← hcol, hf θ φ, Real.norm_eq_abs, abs_mul]
  have hp : |P.eval (Real.cos θ)| ≤ BP := by
    simpa [Real.norm_eq_abs] using
      hBP (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have ht : |T φ| ≤ BT := by simpa [Real.norm_eq_abs] using hBT φ hφ
  exact mul_le_mul hp ht (abs_nonneg _) hBP_nn

/-- Exactness of order-`p` Gauss–Legendre / periodic-trapezoidal quadrature `sphericalQuad p` on
spherical harmonic / polynomial-trigonometric products `P(cos θ) * T(φ)` with
`deg P ≤ 2p + 1` and trig degree `d ≤ 2p + 1` (`Discretization.tex:18-28`). -/
theorem sphericalQuad_exact_poly_trig (p : ℕ) (c : ℝ³) {r : ℝ} (hr : 0 ≤ r) (f : ℝ³ → ℝ)
    (P : ℝ[X]) (hP : P.natDegree ≤ 2 * p + 1) {d : ℕ} {T : ℝ → ℝ}
    (hT : Quadrature.IsTrigPolyDeg d T) (hd : d ≤ 2 * p + 1)
    (hf : ∀ θ φ, f (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) =
      P.eval (Real.cos θ) * T φ) :
    sphericalQuad p c r f = sphereIntegral c r f := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [sphericalQuad_def, sphereIntegral_def]
  have hint : Integrable (fun z : S² ↦ f (c + r • (z : ℝ³))) (volume : Measure ℝ³).toSphere :=
    integrable_poly_trig_sphereMap c P hT hf
  rw [sphereIntegral_def, smul_eq_mul, SphericalHarmonic.integral_unitSphere3D_real hint]
  set Iφ : ℝ := ∫ φ in (0 : ℝ)..(2 * π), T φ
  have hint_inner (θ : ℝ) :
      ∫ φ in (0 : ℝ)..(2 * π), f (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³)) =
        P.eval (Real.cos θ) * Iφ := by
    simp_rw [hf θ]
    exact intervalIntegral.integral_const_mul (P.eval (Real.cos θ)) T
  have hint_outer :
      (∫ θ in (0 : ℝ)..π,
          (∫ φ in (0 : ℝ)..(2 * π),
            f (c + r • (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))) * Real.sin θ) =
        Iφ * ∫ θ in (0 : ℝ)..π, P.eval (Real.cos θ) * Real.sin θ := by
    simp_rw [hint_inner]
    rw [show (fun θ ↦ P.eval (Real.cos θ) * Iφ * Real.sin θ) =
        fun θ ↦ Iφ * (P.eval (Real.cos θ) * Real.sin θ) by ext θ; ring,
      intervalIntegral.integral_const_mul]
  have hcos_sub : ∫ θ in (0 : ℝ)..π, P.eval (Real.cos θ) * Real.sin θ =
      ∫ t in (-1 : ℝ)..1, P.eval t := by
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := (0 : ℝ)) (b := π)
      (f := Real.cos) (f' := fun θ ↦ -Real.sin θ) (g := fun t ↦ P.eval t)
      (fun θ _ ↦ Real.hasDerivAt_cos θ) Real.continuous_sin.neg.continuousOn
      P.continuous.continuousOn
    rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1 : ℝ) 1,
      show ∫ θ in (0 : ℝ)..π, ((fun t ↦ P.eval t) ∘ Real.cos) θ * -Real.sin θ =
        -(∫ θ in (0 : ℝ)..π, P.eval (Real.cos θ) * Real.sin θ) by
        simp_rw [Function.comp_apply, mul_neg, intervalIntegral.integral_neg]] at hsub
    linarith
  have hGL : ∫ t in (-1 : ℝ)..1, P.eval t =
      ∑ j : Fin (p + 1), sphericalGaussLegendreWeight p j *
        P.eval (Real.cos (sphericalGaussLegendreColatNode p j)) := by
    have hex := (Quadrature.isExactOfDegree_gaussLegendreUnitRule p).evalInterval_poly
      (-1 : ℝ) (2 : ℝ) hP
    rw [show (-1 : ℝ) + 2 = 1 by norm_num, Quadrature.UnitRule.evalInterval_apply,
      smul_eq_mul, Finset.mul_sum, Quadrature.gaussLegendreUnitRule_nodes] at hex
    rw [← hex]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcos_j : Real.cos (sphericalGaussLegendreColatNode p j) =
        -1 + 2 * Quadrature.gaussLegendreUnitNodes p j := by
      have hmem := sphericalGaussLegendreCosNode_mem_Ioo p j
      rw [sphericalGaussLegendreColatNode_def, Real.cos_arccos hmem.1.le hmem.2.le,
        sphericalGaussLegendreCosNode_def]
      ring
    rw [hcos_j, sphericalGaussLegendreWeight_def, smul_eq_mul]
    ring
  have hTrap : Iφ = (2 * Real.pi / ((2 * p + 2 : ℕ) : ℝ)) *
      ∑ k : Fin (2 * p + 2), T (sphericalAzimuthNode p k) := by
    simpa [Iφ, sphericalAzimuthNode_def] using
      Quadrature.integral_trigPoly_eq_trapezoidal hT (by omega : d < 2 * p + 2)
  have hswap : (∑ j : Fin (p + 1), ∑ k : Fin (2 * p + 2),
      sphericalGaussLegendreWeight p j *
        (P.eval (Real.cos (sphericalGaussLegendreColatNode p j)) * T (sphericalAzimuthNode p k))) =
      (∑ k : Fin (2 * p + 2), T (sphericalAzimuthNode p k)) *
        ∑ j : Fin (p + 1), sphericalGaussLegendreWeight p j *
          P.eval (Real.cos (sphericalGaussLegendreColatNode p j)) := by
    rw [Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hint_outer, hcos_sub, hGL, hTrap, sphericalQuad_def]
  simp_rw [hf]
  rw [hswap]
  ring

end SmoothQuadrature

/-! ### 2. Well-Separated Far Field vs. Near Field (`Discretization.tex:30-36`) -/

section NearFarField

/-- A target `x : ℝ³` is `η`-well-separated from `S(c, r)` when `2 η r ≤ dist(x, S(c, r))`
(`Discretization.tex:33`). -/
def IsWellSeparated (η : ℝ) (c : ℝ³) (r : ℝ) (x : ℝ³) : Prop :=
  2 * η * r ≤ Metric.infDist x (particleSurface c r)

theorem isWellSeparated_def (η : ℝ) (c : ℝ³) (r : ℝ) (x : ℝ³) :
    IsWellSeparated η c r x = (2 * η * r ≤ Metric.infDist x (particleSurface c r)) := by
  rw [IsWellSeparated]

@[simp]
theorem isWellSeparated_iff {η : ℝ} {c : ℝ³} {r : ℝ} {x : ℝ³} :
    IsWellSeparated η c r x ↔ 2 * η * r ≤ Metric.infDist x (particleSurface c r) := by
  rw [isWellSeparated_def]

/-- Far field of sphere `S(c, r)` at separation parameter `η` (`Discretization.tex:36`). -/
def farField (η : ℝ) (c : ℝ³) (r : ℝ) : Set ℝ³ :=
  {x : ℝ³ | IsWellSeparated η c r x}

/-- Near field of sphere `S(c, r)`: complement of `farField η c r` (`Discretization.tex:36`). -/
def nearField (η : ℝ) (c : ℝ³) (r : ℝ) : Set ℝ³ :=
  (farField η c r)ᶜ

theorem farField_def (η : ℝ) (c : ℝ³) (r : ℝ) :
    farField η c r = {x : ℝ³ | IsWellSeparated η c r x} := by
  rw [farField]

theorem nearField_def (η : ℝ) (c : ℝ³) (r : ℝ) :
    nearField η c r = (farField η c r)ᶜ := by
  rw [nearField]

@[simp]
theorem mem_farField_iff {η : ℝ} {c : ℝ³} {r : ℝ} {x : ℝ³} :
    x ∈ farField η c r ↔ IsWellSeparated η c r x := by
  rw [farField_def]; rfl

@[simp]
theorem mem_nearField_iff {η : ℝ} {c : ℝ³} {r : ℝ} {x : ℝ³} :
    x ∈ nearField η c r ↔ ¬ IsWellSeparated η c r x := by
  rw [nearField_def, Set.mem_compl_iff, mem_farField_iff]

/-- Exact distance from `x : ℝ³` to a positive-radius sphere `S(c, r)`: `|‖x - c‖ - r|`. -/
theorem infDist_particleSurface_eq (c : ℝ³) {r : ℝ} (hr : 0 < r) (x : ℝ³) :
    Metric.infDist x (particleSurface c r) = |‖x - c‖ - r| := by
  have hsne : (particleSurface c r).Nonempty := by
    refine ⟨c + r • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    simp
  refine le_antisymm ?_ ((Metric.le_infDist hsne).mpr fun y hy ↦ ?_)
  · by_cases hxc : x = c
    · subst hxc
      obtain ⟨y₀, hy₀⟩ := hsne
      have hd : dist x y₀ = |‖x - x‖ - r| := by
        rw [particleSurface_def, Metric.mem_sphere, dist_comm] at hy₀
        rw [hy₀, sub_self, norm_zero, zero_sub, abs_neg, abs_of_pos hr]
      exact (Metric.infDist_le_dist_of_mem hy₀).trans_eq hd
    · have hxpos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
      let y₀ : ℝ³ := c + (r / ‖x - c‖) • (x - c)
      have hy₀ : y₀ ∈ particleSurface c r := by
        rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm]
        simp only [y₀, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos hr hxpos)]
        field_simp [hxpos.ne']
      have hd : dist x y₀ = |‖x - c‖ - r| := by
        have hsub : x - y₀ = ((‖x - c‖ - r) / ‖x - c‖) • (x - c) := by
          dsimp [y₀]
          rw [sub_div, div_self hxpos.ne', sub_smul, one_smul, sub_add_eq_sub_sub]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos hxpos, div_mul_cancel₀ _ hxpos.ne']
      exact (Metric.infDist_le_dist_of_mem hy₀).trans_eq hd
  · rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hy
    rw [dist_eq_norm, ← hy]
    exact (abs_norm_sub_norm_le (x - c) (y - c)).trans_eq (by congr 1; abel)

/-- Characterization of `IsWellSeparated η c r x` for `0 < r` via `2 η r ≤ |‖x - c‖ - r|`. -/
theorem isWellSeparated_iff_abs_norm_sub (η : ℝ) (c : ℝ³) {r : ℝ} (hr : 0 < r) (x : ℝ³) :
    IsWellSeparated η c r x ↔ 2 * η * r ≤ |‖x - c‖ - r| := by
  rw [isWellSeparated_iff, infDist_particleSurface_eq c hr x]

/-- For positive separation `η > 0` and radius `r > 0`, `farField η c r` is disjoint from
`particleSurface c r`. -/
theorem farField_disjoint_particleSurface {η : ℝ} (hη : 0 < η) (c : ℝ³) {r : ℝ} (hr : 0 < r) :
    Disjoint (farField η c r) (particleSurface c r) := by
  rw [Set.disjoint_left]
  intro x hxF hxS
  rw [mem_farField_iff, isWellSeparated_iff_abs_norm_sub η c hr] at hxF
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hxS
  rw [hxS, sub_self, abs_zero] at hxF
  linarith [mul_pos (mul_pos two_pos hη) hr]

end NearFarField

/-! ### 3. Truncated SHT & Spectral Evaluation (`Discretization.tex:44-61`) -/

section TruncatedSHT

/-- Forward spherical harmonic transform coefficient
`\hat{μ}_n^m = ∫_{S²} μ(y) \overline{Y_n^m(y)} dS(y)` (`Discretization.tex:44`). -/
def paperSHTCoeff (μ : ℝ³ → ℂ) (n : ℕ) (m : ℤ) : ℂ :=
  ∫ y : S², μ (y : ℝ³) * star (paperHarmonicOnSphere n m y) ∂(volume : Measure ℝ³).toSphere

/-- Truncated spherical harmonic expansion up to degree `p` (`eq:truncatedsph`,
`Discretization.tex:49`), summing over all `-n ≤ m ≤ n`. -/
def truncatedSHT (p : ℕ) (coeff : ℕ → ℤ → ℂ) (θ φ : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    coeff n m * paperSphericalHarmonic n m θ φ

private def paperSolidHarmonic (n : ℕ) (m : ℤ) (x : ℝ³) : ℂ :=
  (if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1) *
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (SphericalHarmonic.solidHarmonicPoly3D n m)

/-- Polynomial harmonic 3D extension of the degree-`p` truncated SHT on `ℝ³`, matching
`truncatedSHT p coeff θ φ` on `S²`. -/
def truncatedSHTSolid (p : ℕ) (coeff : ℕ → ℤ → ℂ) (x : ℝ³) : ℂ :=
  ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
    coeff n m * paperSolidHarmonic n m x

/-- Radial spectral evaluation coefficient for `unitSLC`. -/
def slEvalCoeff (lam r : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ r then 2 * lam * modSphBesselI n lam / Real.pi * modSphBesselK n (lam * r)
  else 2 * lam * modSphBesselK n lam / Real.pi * modSphBesselI n (lam * r)

/-- Radial spectral evaluation coefficient for `unitDLC` off `S²`. -/
def dlEvalCoeff (lam r : ℝ) (n : ℕ) : ℝ :=
  if 1 < r then
    2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi * modSphBesselK n (lam * r)
  else
    2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi * modSphBesselI n (lam * r)

/-- Radial spectral evaluation coefficient for `unitSL'C` off `S²`. -/
def sl'EvalCoeff (lam r : ℝ) (n : ℕ) : ℝ :=
  if 1 < r then
    2 * lam ^ 2 * modSphBesselI n lam / Real.pi * deriv (modSphBesselK n) (lam * r)
  else
    2 * lam ^ 2 * modSphBesselK n lam / Real.pi * deriv (modSphBesselI n) (lam * r)

/-- Radial spectral evaluation coefficient for `unitDL'C` off `S²`. -/
def dl'EvalCoeff (lam r : ℝ) (n : ℕ) : ℝ :=
  if 1 < r then
    2 * lam ^ 3 * deriv (modSphBesselI n) lam / Real.pi * deriv (modSphBesselK n) (lam * r)
  else
    2 * lam ^ 3 * deriv (modSphBesselK n) lam / Real.pi * deriv (modSphBesselI n) (lam * r)

theorem paperSHTCoeff_def (μ : ℝ³ → ℂ) (n : ℕ) (m : ℤ) :
    paperSHTCoeff μ n m =
      ∫ y : S², μ (y : ℝ³) * star (paperHarmonicOnSphere n m y)
        ∂(volume : Measure ℝ³).toSphere := by
  rw [paperSHTCoeff]

theorem truncatedSHT_def (p : ℕ) (coeff : ℕ → ℤ → ℂ) (θ φ : ℝ) :
    truncatedSHT p coeff θ φ =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        coeff n m * paperSphericalHarmonic n m θ φ := by
  rw [truncatedSHT]

theorem truncatedSHTSolid_def (p : ℕ) (coeff : ℕ → ℤ → ℂ) (x : ℝ³) :
    truncatedSHTSolid p coeff x =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        coeff n m * ((if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1) *
          MvPolynomial.eval (fun i ↦ (x i : ℂ)) (SphericalHarmonic.solidHarmonicPoly3D n m)) := by
  rw [truncatedSHTSolid]; rfl

theorem slEvalCoeff_def (lam r : ℝ) (n : ℕ) :
    slEvalCoeff lam r n =
      if 1 ≤ r then 2 * lam * modSphBesselI n lam / Real.pi * modSphBesselK n (lam * r)
      else 2 * lam * modSphBesselK n lam / Real.pi * modSphBesselI n (lam * r) := by
  rw [slEvalCoeff]

theorem dlEvalCoeff_def (lam r : ℝ) (n : ℕ) :
    dlEvalCoeff lam r n =
      if 1 < r then
        2 * lam ^ 2 * deriv (modSphBesselI n) lam / Real.pi * modSphBesselK n (lam * r)
      else
        2 * lam ^ 2 * deriv (modSphBesselK n) lam / Real.pi * modSphBesselI n (lam * r) := by
  rw [dlEvalCoeff]

theorem sl'EvalCoeff_def (lam r : ℝ) (n : ℕ) :
    sl'EvalCoeff lam r n =
      if 1 < r then
        2 * lam ^ 2 * modSphBesselI n lam / Real.pi * deriv (modSphBesselK n) (lam * r)
      else
        2 * lam ^ 2 * modSphBesselK n lam / Real.pi * deriv (modSphBesselI n) (lam * r) := by
  rw [sl'EvalCoeff]

theorem dl'EvalCoeff_def (lam r : ℝ) (n : ℕ) :
    dl'EvalCoeff lam r n =
      if 1 < r then
        2 * lam ^ 3 * deriv (modSphBesselI n) lam / Real.pi * deriv (modSphBesselK n) (lam * r)
      else
        2 * lam ^ 3 * deriv (modSphBesselK n) lam / Real.pi *
          deriv (modSphBesselI n) (lam * r) := by
  rw [dl'EvalCoeff]

private lemma paperSolidHarmonic_apply_sphere (n : ℕ) (m : ℤ) (y : S²) :
    paperSolidHarmonic n m (y : ℝ³) = paperHarmonicOnSphere n m y := by
  rw [paperSolidHarmonic, paperHarmonicOnSphere_def, ContinuousMap.smul_apply, smul_eq_mul,
    SphericalHarmonic.sphereHarmonic3D_def, SphericalHarmonic.sphereEval3DC_apply]

theorem truncatedSHTSolid_colatSpherePoint (p : ℕ) (coeff : ℕ → ℤ → ℂ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    truncatedSHTSolid p coeff (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      truncatedSHT p coeff θ φ := by
  rw [truncatedSHTSolid, truncatedSHT_def]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [paperSolidHarmonic_apply_sphere, paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

private lemma paperSolidHarmonic_continuous (n : ℕ) (m : ℤ) :
    Continuous (paperSolidHarmonic n m) := by
  refine continuous_const.mul ?_
  induction SphericalHarmonic.solidHarmonicPoly3D n m using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i))

/-- Coordinate expression of `paperSHTCoeff μ n m` as `SphericalHarmonic.sphericalInner`. -/
theorem paperSHTCoeff_eq_sphericalInner {μ : ℝ³ → ℂ} (n : ℕ) (m : ℤ)
    (hμ : Integrable (fun y : S² ↦ μ (y : ℝ³) * star (paperHarmonicOnSphere n m y))
      (volume : Measure ℝ³).toSphere) :
    paperSHTCoeff μ n m =
      SphericalHarmonic.sphericalInner
        (fun φ θ ↦ μ (SphericalHarmonic.colatSpherePoint θ φ : ℝ³))
        (fun φ θ ↦ paperSphericalHarmonic n m θ φ) := by
  rw [paperSHTCoeff_def, SphericalHarmonic.integral_unitSphere3D hμ,
    SphericalHarmonic.sphericalInner_def]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
  congr 1
  refine intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [paperHarmonicOnSphere_colatSpherePoint n m hθ φ]

/-- Full Kronecker-delta `L²(S²)` orthonormality of `paperSphericalHarmonic`. -/
theorem sphericalInner_paperHarmonic {n₁ n₂ : ℕ} {m₁ m₂ : ℤ}
    (hm₁ : |m₁| ≤ (n₁ : ℤ)) (hm₂ : |m₂| ≤ (n₂ : ℤ)) :
    SphericalHarmonic.sphericalInner
        (fun φ θ ↦ paperSphericalHarmonic n₁ m₁ θ φ)
        (fun φ θ ↦ paperSphericalHarmonic n₂ m₂ θ φ) =
      if (n₁, m₁) = (n₂, m₂) then 1 else 0 := by
  let c : ℤ → ℂ := fun m ↦ if 0 ≤ m then (-1 : ℂ) ^ m.toNat else 1
  have hcm (n : ℕ) (m : ℤ) : ∀ φ θ,
      paperSphericalHarmonic n m θ φ = c m * SphericalHarmonic.sphericalHarmonic n m φ θ := by
    intro φ θ
    rw [paperSphericalHarmonic_def]
    dsimp [c]
    split_ifs with hm
    · rw [SphericalHarmonic.sphericalHarmonic_eq_neg_one_pow_mul_unsigned n hm, ← mul_assoc,
        ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by norm_num, one_pow, one_mul]
    · rw [one_mul, SphericalHarmonic.sphericalHarmonic_eq_unsigned_of_nonpos n (le_of_not_ge hm)]
  have hsplit : SphericalHarmonic.sphericalInner
      (fun φ θ ↦ paperSphericalHarmonic n₁ m₁ θ φ)
      (fun φ θ ↦ paperSphericalHarmonic n₂ m₂ θ φ) =
      c m₁ * star (c m₂) * SphericalHarmonic.sphericalInner
        (SphericalHarmonic.sphericalHarmonic n₁ m₁)
        (SphericalHarmonic.sphericalHarmonic n₂ m₂) := by
    simp only [SphericalHarmonic.sphericalInner_def]
    have hθ (θ : ℝ) : (∫ φ in (0 : ℝ)..(2 * π),
        paperSphericalHarmonic n₁ m₁ θ φ * star (paperSphericalHarmonic n₂ m₂ θ φ)) *
          (Real.sin θ : ℂ) =
        (c m₁ * star (c m₂)) *
          ((∫ φ in (0 : ℝ)..(2 * π),
            SphericalHarmonic.sphericalHarmonic n₁ m₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic n₂ m₂ φ θ)) * (Real.sin θ : ℂ)) := by
      have hfun : (fun φ ↦ paperSphericalHarmonic n₁ m₁ θ φ *
          star (paperSphericalHarmonic n₂ m₂ θ φ)) =
          fun φ ↦ (c m₁ * star (c m₂)) *
            (SphericalHarmonic.sphericalHarmonic n₁ m₁ φ θ *
              star (SphericalHarmonic.sphericalHarmonic n₂ m₂ φ θ)) := by
        ext φ
        rw [hcm n₁ m₁ φ θ, hcm n₂ m₂ φ θ, star_mul']
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
      ring
    simp_rw [hθ, intervalIntegral.integral_const_mul]
  rw [hsplit, SphericalHarmonic.sphericalInner_sphericalHarmonic hm₁ hm₂]
  split_ifs with heq
  · rcases Prod.ext_iff.mp heq with ⟨_, rfl⟩
    have hc_sq : c m₁ * star (c m₁) = 1 := by
      dsimp [c]
      split_ifs
      · simp [← mul_pow]
      · simp
    rw [hc_sq, mul_one]
  · rw [mul_zero]

/-- Forward SHT of `truncatedSHTSolid p coeff` recovers `coeff n m` for `n ≤ p` and `0` for
`n > p` (`eq:truncatedsph`). -/
theorem paperSHTCoeff_truncatedSHTSolid (p : ℕ) (coeff : ℕ → ℤ → ℂ) (n : ℕ) (m : ℤ)
    (hm : |m| ≤ (n : ℤ)) :
    paperSHTCoeff (truncatedSHTSolid p coeff) n m = if n ≤ p then coeff n m else 0 := by
  have hortho (k : ℕ) (l : ℤ) (hl : |l| ≤ (k : ℤ)) :
      ∫ y : S², paperHarmonicOnSphere k l y * star (paperHarmonicOnSphere n m y)
        ∂(volume : Measure ℝ³).toSphere =
        if (k, l) = (n, m) then 1 else 0 := by
    have hcont : Continuous fun y : S² ↦
        paperHarmonicOnSphere k l y * star (paperHarmonicOnSphere n m y) :=
      (paperHarmonicOnSphere k l).continuous.mul
        ((paperHarmonicOnSphere n m).continuous.star)
    rw [SphericalHarmonic.integral_unitSphere3D
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      ← sphericalInner_paperHarmonic hl hm, SphericalHarmonic.sphericalInner_def]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    rw [paperHarmonicOnSphere_colatSpherePoint k l hθ φ,
      paperHarmonicOnSphere_colatSpherePoint n m hθ φ]
  have hint (k : ℕ) (l : ℤ) :
      Integrable (fun y : S² ↦
        coeff k l * (paperSolidHarmonic k l (y : ℝ³) * star (paperHarmonicOnSphere n m y)))
        (volume : Measure ℝ³).toSphere :=
    ((continuous_const.mul (((paperSolidHarmonic_continuous k l).comp continuous_subtype_val).mul
      (paperHarmonicOnSphere n m).continuous.star))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_fn : (fun y : S² ↦
      truncatedSHTSolid p coeff (y : ℝ³) * star (paperHarmonicOnSphere n m y)) =
      fun y : S² ↦ ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        coeff k l * (paperSolidHarmonic k l (y : ℝ³) * star (paperHarmonicOnSphere n m y)) := by
    ext y
    simp only [truncatedSHTSolid, Finset.sum_mul, mul_assoc]
  rw [paperSHTCoeff_def, hsum_fn, integral_finsetSum _ fun k _ ↦
    integrable_finsetSum _ fun l _ ↦ hint k l]
  have hterm : (∑ k ∈ Finset.range (p + 1), ∫ y : S²,
      (∑ l ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        coeff k l * (paperSolidHarmonic k l (y : ℝ³) * star (paperHarmonicOnSphere n m y)))
      ∂(volume : Measure ℝ³).toSphere) =
      ∑ k ∈ Finset.range (p + 1), ∑ l ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        coeff k l * if (k, l) = (n, m) then 1 else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ hint k l]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [integral_const_mul]
    simp_rw [paperSolidHarmonic_apply_sphere]
    rw [hortho k l (abs_le.mpr (Finset.mem_Icc.mp hl))]
  rw [hterm]
  by_cases hnp : n ≤ p
  · simp only [hnp, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · rw [Finset.sum_eq_single m]
      · simp
      · intro l _ hlm; simp [hlm]
      · intro hm_not; exact absurd (Finset.mem_Icc.mpr (abs_le.mp hm)) hm_not
    · intro k _ hkn
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp [show (k, l) ≠ (n, m) from fun h ↦ hkn (congrArg Prod.fst h)]
    · intro hn_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hnp)) hn_not
  · simp only [hnp, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    have hkn : k ≠ n := by have := Finset.mem_range.mp hk; omega
    simp [show (k, l) ≠ (n, m) from fun h ↦ hkn (congrArg Prod.fst h)]

private lemma sphereIntegral_kernel_truncatedSHTSolid (K : ℝ³ → ℝ)
    (hK : ∀ n m, Integrable (fun y : S² ↦ (K (y : ℝ³) : ℂ) * paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere)
    (p : ℕ) (coeff : ℕ → ℤ → ℂ) :
    sphereIntegral (0 : ℝ³) 1 (fun y ↦ (K y : ℂ) * truncatedSHTSolid p coeff y) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        coeff n m * sphereIntegral (0 : ℝ³) 1 (fun y ↦ (K y : ℂ) * paperSolidHarmonic n m y) := by
  have hint (n : ℕ) (m : ℤ) :
      Integrable (fun y : S² ↦ coeff n m * ((K (y : ℝ³) : ℂ) * paperHarmonicOnSphere n m y))
        (volume : Measure ℝ³).toSphere :=
    (hK n m).const_mul _
  have hsum_fn : (fun y : S² ↦ (K (y : ℝ³) : ℂ) * truncatedSHTSolid p coeff (y : ℝ³)) =
      fun y : S² ↦ ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        coeff n m * ((K (y : ℝ³) : ℂ) * paperHarmonicOnSphere n m y) := by
    ext y
    simp only [truncatedSHTSolid, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [paperSolidHarmonic_apply_sphere]; ring
  simp only [sphereIntegral_def, one_pow, one_smul, zero_add]
  rw [hsum_fn, integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_finsetSum _ fun m _ ↦ hint n m]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [paperSolidHarmonic_apply_sphere]

private lemma integrable_screenedGreen_harmonic (lam : ℝ) (x : ℝ³) (n : ℕ) (m : ℤ) :
    Integrable (fun y : S² ↦ (screenedGreen lam x (y : ℝ³) : ℂ) * paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere := by
  have hre_cont : ContinuousOn (fun y : ℝ³ ↦ (paperSolidHarmonic n m y).re)
      (particleSurface 0 1) :=
    (Complex.continuous_re.comp (paperSolidHarmonic_continuous n m)).continuousOn
  have him_cont : ContinuousOn (fun y : ℝ³ ↦ (paperSolidHarmonic n m y).im)
      (particleSurface 0 1) :=
    (Complex.continuous_im.comp (paperSolidHarmonic_continuous n m)).continuousOn
  have hre := Complex.ofRealCLM.integrable_comp
    (integrable_screenedGreen_sphereMap lam 0 zero_lt_one hre_cont x)
  have him := (Complex.ofRealCLM.integrable_comp
    (integrable_screenedGreen_sphereMap lam 0 zero_lt_one him_cont x)).const_mul Complex.I
  convert hre.add him using 1
  ext y
  have hy := paperSolidHarmonic_apply_sphere n m y
  simp only [Complex.ofRealCLM_apply, Pi.add_apply, zero_add, one_smul, ← hy]
  conv_lhs => rw [← Complex.re_add_im (paperSolidHarmonic n m (y : ℝ³))]
  push_cast; ring

private lemma integrable_continuous_sphere_mul_harmonic {K : ℝ³ → ℝ}
    (hK : Continuous fun y : S² ↦ K (y : ℝ³)) (n : ℕ) (m : ℤ) :
    Integrable (fun y : S² ↦ (K (y : ℝ³) : ℂ) * paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere :=
  ((Complex.continuous_ofReal.comp hK).mul
    (paperHarmonicOnSphere n m).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_norm_sub_sphere {x : ℝ³} (hx : x ∉ Metric.sphere (0 : ℝ³) 1) :
    (Continuous fun y : S² ↦ ‖x - (y : ℝ³)‖) ∧ ∀ y : S², ‖x - (y : ℝ³)‖ ≠ 0 := by
  refine ⟨(continuous_const.sub continuous_subtype_val).norm, fun y hy ↦ ?_⟩
  exact hx ((sub_eq_zero.mp (norm_eq_zero.mp hy)) ▸ y.2)

private lemma integrable_screenedDLKernel_harmonic (lam : ℝ) {x : ℝ³}
    (hx : x ∉ Metric.sphere (0 : ℝ³) 1) (n : ℕ) (m : ℤ) :
    Integrable (fun y : S² ↦
        (screenedDLKernel lam x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) : ℂ) *
          paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere := by
  obtain ⟨hd, hnz⟩ := continuous_norm_sub_sphere hx
  have hn : Continuous fun y : S² ↦ particleNormal 0 1 (y : ℝ³) := by
    simpa [particleNormal_def] using (continuous_subtype_val : Continuous fun y : S² ↦ (y : ℝ³))
  have hin : Continuous fun y : S² ↦ ⟪particleNormal 0 1 (y : ℝ³), x - (y : ℝ³)⟫_ℝ :=
    hn.inner (continuous_const.sub continuous_subtype_val)
  have hK : Continuous fun y : S² ↦
      screenedDLKernel lam x (y : ℝ³) (particleNormal 0 1 (y : ℝ³)) :=
    ((((Real.continuous_exp.comp (continuous_const.mul hd)).mul hin).div
      (continuous_const.mul hd) fun y ↦ mul_ne_zero (by positivity) (hnz y)).mul
      ((continuous_const.div hd hnz).add
        (continuous_const.div (hd.pow 2) fun y ↦ pow_ne_zero 2 (hnz y)))).congr
      fun y ↦ (screenedDLKernel_def lam x _ _).symm
  exact integrable_continuous_sphere_mul_harmonic
    (K := fun y : ℝ³ ↦ screenedDLKernel lam x y (particleNormal 0 1 y)) hK n m

private lemma integrable_screenedSL'Kernel_harmonic (lam : ℝ) {x : ℝ³}
    (hx : x ∉ Metric.sphere (0 : ℝ³) 1) (νx : ℝ³) (n : ℕ) (m : ℤ) :
    Integrable (fun y : S² ↦
        (screenedSL'Kernel lam x (y : ℝ³) νx : ℂ) * paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere := by
  obtain ⟨hd, hnz⟩ := continuous_norm_sub_sphere hx
  have hin : Continuous fun y : S² ↦ ⟪νx, x - (y : ℝ³)⟫_ℝ :=
    continuous_const.inner (continuous_const.sub continuous_subtype_val)
  have hK : Continuous fun y : S² ↦ screenedSL'Kernel lam x (y : ℝ³) νx :=
    (((hin.div_const (4 * Real.pi)).mul
      ((Real.continuous_exp.comp (continuous_const.mul hd)).div
        (hd.pow 2) fun y ↦ pow_ne_zero 2 (hnz y))).mul
      ((continuous_const.div hd hnz).add continuous_const)).neg.congr
      fun y ↦ (screenedSL'Kernel_def lam x _ _).symm
  exact integrable_continuous_sphere_mul_harmonic
    (K := fun y : ℝ³ ↦ screenedSL'Kernel lam x y νx) hK n m

private lemma integrable_screenedDL'Kernel_harmonic (lam : ℝ) {x : ℝ³}
    (hx : x ∉ Metric.sphere (0 : ℝ³) 1) (νx : ℝ³) (n : ℕ) (m : ℤ) :
    Integrable (fun y : S² ↦
        (screenedDL'Kernel lam x (y : ℝ³) νx (particleNormal 0 1 (y : ℝ³)) : ℂ) *
          paperHarmonicOnSphere n m y)
      (volume : Measure ℝ³).toSphere := by
  obtain ⟨hd, hnz⟩ := continuous_norm_sub_sphere hx
  have hn : Continuous fun y : S² ↦ particleNormal 0 1 (y : ℝ³) := by
    simpa [particleNormal_def] using (continuous_subtype_val : Continuous fun y : S² ↦ (y : ℝ³))
  have hzx : Continuous fun y : S² ↦ ⟪νx, x - (y : ℝ³)⟫_ℝ :=
    continuous_const.inner (continuous_const.sub continuous_subtype_val)
  have hzy : Continuous fun y : S² ↦ ⟪particleNormal 0 1 (y : ℝ³), x - (y : ℝ³)⟫_ℝ :=
    hn.inner (continuous_const.sub continuous_subtype_val)
  have hnxy : Continuous fun y : S² ↦ ⟪νx, particleNormal 0 1 (y : ℝ³)⟫_ℝ :=
    continuous_const.inner hn
  have hK : Continuous fun y : S² ↦
      screenedDL'Kernel lam x (y : ℝ³) νx (particleNormal 0 1 (y : ℝ³)) :=
    (((Real.continuous_exp.comp (continuous_const.mul hd)).div_const (4 * Real.pi)).mul
      ((((continuous_const.div (hd.pow 3) fun y ↦ pow_ne_zero 3 (hnz y)).mul
        ((continuous_const.add (continuous_const.div hd hnz)).add
          (continuous_const.div (hd.pow 2) fun y ↦ pow_ne_zero 2 (hnz y)))).mul
        (hzx.mul hzy)).sub
      (((continuous_const.div hd hnz).add
        (continuous_const.div (hd.pow 2) fun y ↦ pow_ne_zero 2 (hnz y))).mul
        (((continuous_const.div hd hnz).mul hnxy).sub
          ((continuous_const.div (hd.pow 3) fun y ↦ pow_ne_zero 3 (hnz y)).mul
            (hzx.mul hzy)))))).neg.congr fun y ↦ (screenedDL'Kernel_def lam x _ _ _).symm
  exact integrable_continuous_sphere_mul_harmonic
    (K := fun y : ℝ³ ↦ screenedDL'Kernel lam x y νx (particleNormal 0 1 y)) hK n m

private lemma polarPoint3D_notMem_unitSphere {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≠ 1) (θ φ : ℝ) :
    SphericalHarmonic.polarPoint3D r θ φ ∉ Metric.sphere (0 : ℝ³) 1 := by
  rw [SphericalHarmonic.polarPoint3D_eq_smul_colatSpherePoint, Metric.mem_sphere, dist_zero_right,
    norm_smul, Real.norm_of_nonneg hr0,
    norm_eq_of_mem_sphere (SphericalHarmonic.colatSpherePoint θ φ), mul_one]
  exact hr1

/-- Exact on-sphere spectral evaluation of `unitSLC` on `truncatedSHTSolid` (`eq:truncatedsph`,
`Discretization.tex:49`). -/
theorem unitSLC_truncatedSHT_on_sphere (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam : ℝ} (hlam : 0 < lam)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitSLC lam (truncatedSHTSolid p coeff) (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (slEvalCoeff lam 1 n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  rw [unitSLC_def, sphereSLC_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedGreen_harmonic lam _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitSLC_paperHarmonic_one n m hlam
    (paperSolidHarmonic_apply_sphere n m) (SphericalHarmonic.colatSpherePoint θ φ)
  rw [unitSLC_def, sphereSLC_def] at hspec
  rw [hspec, paperHarmonicOnSphere_colatSpherePoint n m hθ φ, slEvalCoeff_def]
  simp only [le_rfl, ↓reduceIte, mul_one]
  push_cast; ring

/-- Exterior (`r > 1`) spectral evaluation of `unitSLC` on `truncatedSHTSolid`
(`eq:neval_example`, `Discretization.tex:57`). -/
theorem unitSLC_truncatedSHT_outer (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitSLC lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (slEvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  rw [unitSLC_def, sphereSLC_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedGreen_harmonic lam _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitSLC_paperHarmonic_outer_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitSLC_def, sphereSLC_def] at hspec
  rw [hspec, slEvalCoeff_def]
  simp only [hr.le, ↓reduceIte]
  ring

/-- Interior (`0 < r < 1`) spectral evaluation of `unitSLC` on `truncatedSHTSolid`. -/
theorem unitSLC_truncatedSHT_inner (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitSLC lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (slEvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  rw [unitSLC_def, sphereSLC_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedGreen_harmonic lam _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitSLC_paperHarmonic_inner_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitSLC_def, sphereSLC_def] at hspec
  rw [hspec, slEvalCoeff_def]
  simp only [not_le_of_gt hr.2, ↓reduceIte]
  ring

/-- Exterior (`r > 1`) spectral evaluation of `unitDLC` on `truncatedSHTSolid`. -/
theorem unitDLC_truncatedSHT_outer (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitDLC lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (dlEvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere (zero_lt_one.trans hr).le hr.ne' θ φ
  rw [unitDLC_def, sphereDLC_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedDLKernel_harmonic lam hx) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitDLC_paperHarmonic_outer_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitDLC_def, sphereDLC_def] at hspec
  rw [hspec, dlEvalCoeff_def]
  simp only [hr, ↓reduceIte]
  ring

/-- Interior (`0 < r < 1`) spectral evaluation of `unitDLC` on `truncatedSHTSolid`. -/
theorem unitDLC_truncatedSHT_inner (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitDLC lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (dlEvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere hr.1.le hr.2.ne θ φ
  rw [unitDLC_def, sphereDLC_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedDLKernel_harmonic lam hx) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitDLC_paperHarmonic_inner_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitDLC_def, sphereDLC_def] at hspec
  rw [hspec, dlEvalCoeff_def]
  simp only [not_lt_of_ge hr.2.le, ↓reduceIte]
  ring

/-- Exterior (`r > 1`) spectral evaluation of `unitSL'C` on `truncatedSHTSolid`. -/
theorem unitSL'C_truncatedSHT_outer (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitSL'C lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (sl'EvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere (zero_lt_one.trans hr).le hr.ne' θ φ
  rw [unitSL'C_def, sphereSL'C_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedSL'Kernel_harmonic lam hx _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitSL'C_paperHarmonic_outer_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitSL'C_def, sphereSL'C_def] at hspec
  rw [hspec, sl'EvalCoeff_def]
  simp only [hr, ↓reduceIte]
  ring

/-- Interior (`0 < r < 1`) spectral evaluation of `unitSL'C` on `truncatedSHTSolid`. -/
theorem unitSL'C_truncatedSHT_inner (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitSL'C lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (sl'EvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere hr.1.le hr.2.ne θ φ
  rw [unitSL'C_def, sphereSL'C_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedSL'Kernel_harmonic lam hx _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitSL'C_paperHarmonic_inner_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitSL'C_def, sphereSL'C_def] at hspec
  rw [hspec, sl'EvalCoeff_def]
  simp only [not_lt_of_ge hr.2.le, ↓reduceIte]
  ring

/-- Exterior (`r > 1`) spectral evaluation of `unitDL'C` on `truncatedSHTSolid`. -/
theorem unitDL'C_truncatedSHT_outer (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : 1 < r) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitDL'C lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (dl'EvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere (zero_lt_one.trans hr).le hr.ne' θ φ
  rw [unitDL'C_def, sphereDL'C_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedDL'Kernel_harmonic lam hx _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitDL'C_paperHarmonic_outer_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitDL'C_def, sphereDL'C_def] at hspec
  rw [hspec, dl'EvalCoeff_def]
  simp only [hr, ↓reduceIte]
  ring

/-- Interior (`0 < r < 1`) spectral evaluation of `unitDL'C` on `truncatedSHTSolid`. -/
theorem unitDL'C_truncatedSHT_inner (p : ℕ) (coeff : ℕ → ℤ → ℂ) {lam r : ℝ} (hlam : 0 < lam)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) π) (φ : ℝ) :
    unitDL'C lam (truncatedSHTSolid p coeff) (SphericalHarmonic.polarPoint3D r θ φ)
        (SphericalHarmonic.colatSpherePoint θ φ : ℝ³) =
      ∑ n ∈ Finset.range (p + 1), ∑ m ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (dl'EvalCoeff lam r n : ℂ) * coeff n m * paperSphericalHarmonic n m θ φ := by
  have hx := polarPoint3D_notMem_unitSphere hr.1.le hr.2.ne θ φ
  rw [unitDL'C_def, sphereDL'C_def, sphereIntegral_kernel_truncatedSHTSolid _
    (integrable_screenedDL'Kernel_harmonic lam hx _) p coeff]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hspec := unitDL'C_paperHarmonic_inner_polarPoint3D n m hlam hr hθ φ
    (paperSolidHarmonic_apply_sphere n m)
  rw [unitDL'C_def, sphereDL'C_def] at hspec
  rw [hspec, dl'EvalCoeff_def]
  simp only [not_lt_of_ge hr.2.le, ↓reduceIte]
  ring

end TruncatedSHT

/-! ### 4. Surface Gradient & Normal Derivatives (`Discretization.tex:69-85`, `eqn:grad_pot`) -/

section SurfaceGradient

/-- Tangential surface gradient `∇_Γ φ(x) = P_⊥(x - c) (∇ φ x)` on `S(c, r)`
(`Discretization.tex:73-75`). -/
def surfaceGradientOnSphere (c : ℝ³) (φ : ℝ³ → ℝ) (x : ℝ³) : ℝ³ :=
  Electromagnetism.projPerp (x - c) (∇ φ x)

theorem surfaceGradientOnSphere_def (c : ℝ³) (φ : ℝ³ → ℝ) (x : ℝ³) :
    surfaceGradientOnSphere c φ x = Electromagnetism.projPerp (x - c) (∇ φ x) := by
  rw [surfaceGradientOnSphere]

/-- Orthogonality of `surfaceGradientOnSphere c φ x` to `particleNormal c r x`. -/
theorem inner_surfaceGradientOnSphere_normal_eq_zero (c : ℝ³) (r : ℝ) (φ : ℝ³ → ℝ) (x : ℝ³) :
    ⟪surfaceGradientOnSphere c φ x, particleNormal c r x⟫_ℝ = 0 := by
  rw [surfaceGradientOnSphere_def, particleNormal_def, inner_smul_right,
    ← Electromagnetism.inner_projPerp_symm, Electromagnetism.projPerp_apply_self,
    inner_zero_right, mul_zero]

private lemma inner_gradient_eq_fderiv (φ : ℝ³ → ℝ) (x v : ℝ³) :
    ⟪∇ φ x, v⟫_ℝ = fderiv ℝ φ x v := by
  rw [gradient, InnerProductSpace.toDual_symm_apply]

/-- Gradient decomposition `∇ φ = ∇_Γ φ + ∂_ν φ · n` on `particleSurface c r` (`0 < r`)
(`Discretization.tex:74`, ``). -/
theorem gradient_decomp_surface_normal (c : ℝ³) {r : ℝ} (hr : 0 < r) (φ : ℝ³ → ℝ)
    {x : ℝ³} (hx : x ∈ particleSurface c r) :
    ∇ φ x = surfaceGradientOnSphere c φ x +
      (fderiv ℝ φ x (particleNormal c r x)) • particleNormal c r x := by
  have hnorm : ‖x - c‖ = r := by
    simpa [particleSurface_def, Metric.mem_sphere, dist_eq_norm] using hx
  have hpar : Electromagnetism.projParallel (x - c) (∇ φ x) =
      (fderiv ℝ φ x (particleNormal c r x)) • particleNormal c r x := by
    rw [Electromagnetism.projParallel_apply, hnorm, particleNormal_def, real_inner_comm,
      inner_gradient_eq_fderiv, map_smul, smul_eq_mul, smul_smul]
    congr 1
    field_simp [hr.ne']
  have hsum := Electromagnetism.projParallel_add_projPerp_apply (x - c) (∇ φ x)
  rw [hpar, ← surfaceGradientOnSphere_def, add_comm] at hsum
  exact hsum.symm

/-- Off-surface normal derivative `∂_ν φ = (SL'_λ + DL'_λ)[μ]` for the Dirichlet ansatz
`φ = (SL_λ + DL_λ)[μ]` (`Discretization.tex:78`). -/
theorem dirichletAnsatz_normalDeriv_offSurface {M : ℕ} (lam : ℝ) (c : Fin M → ℝ³)
    {r : Fin M → ℝ} (hr : ∀ i, 0 ≤ r i) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i)))
    {x : ℝ³} (hx : x ∉ unionSurfaces c r) (νx : ℝ³) :
    ⟪∇ (fun y ↦ particlesSL lam c r μ y + particlesDL lam c r μ y) x, νx⟫_ℝ =
      particlesSL' lam c r μ x νx + particlesDL' lam c r μ x νx := by
  rw [inner_gradient_eq_fderiv]
  exact fderiv_particlesSL_add_DL_offSurface lam c hr hμ hμ hx νx

/-- Exterior normal-derivative trace `lim_{t → 1⁺} ∂_ν φ(c_k + t r_k u) = (SL'_λ + HadDL'_λ)[μ]
- (1/2) μ` for the Dirichlet ansatz `φ = (SL_λ + DL_λ)[μ]` (`Discretization.tex:82`). -/
theorem tendsto_dirichletAnsatz_normalDeriv_exteriorSurface {M : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {c : Fin M → ℝ³} {r : Fin M → ℝ} (hdisj : IsDisjointParticles c r) {μ : ℝ³ → ℝ}
    (hμ : ∀ i, ContinuousOn μ (particleSurface (c i) (r i))) (k : Fin M) (u : S²)
    (hμ_cd : ContDiffAt ℝ 2 μ (c k + r k • (u : ℝ³))) :
    Tendsto (fun t : ℝ ↦
        ⟪∇ (fun y ↦ particlesSL lam c r μ y + particlesDL lam c r μ y)
            (c k + (t * r k) • (u : ℝ³)),
          particleNormal (c k) (r k) (c k + r k • (u : ℝ³))⟫_ℝ)
      (𝓝[>] 1)
      (𝓝 (particlesSL' lam c r μ (c k + r k • (u : ℝ³))
            (particleNormal (c k) (r k) (c k + r k • (u : ℝ³))) +
          particlesHadDL' lam c r μ k (c k + r k • (u : ℝ³)) -
          μ (c k + r k • (u : ℝ³)) / 2)) := by
  have hrk : r k ≠ 0 := ((isDisjointParticles_iff.mp hdisj).1 k).ne'
  have hnu : particleNormal (c k) (r k) (c k + r k • (u : ℝ³)) = (u : ℝ³) := by
    rw [particleNormal_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hrk, one_smul]
  simp_rw [inner_gradient_eq_fderiv, hnu]
  exact tendsto_fderiv_particlesSL_add_DL_nhdsGT hlam hdisj hμ hμ k u hμ_cd

end SurfaceGradient

/-! ### 5. Collision LCP & Section 3.4 Validation Geometry (`Discretization.tex:91, 121-131`) -/

section CollisionAndValidation

/-- Linear complementarity problem formulation of multi-particle collision contact forces
`0 ≤ f`, `0 ≤ M *ᵥ f + q`, `f ⬝ (M *ᵥ f + q) = 0` (`Discretization.tex:91`). -/
def IsCollisionLCP {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q f : ι → ℝ) : Prop :=
  Complementarity.IsLCPSolution M q f

theorem isCollisionLCP_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q f : ι → ℝ) :
    IsCollisionLCP M q f = Complementarity.IsLCPSolution M q f := by
  rw [IsCollisionLCP]

@[simp]
theorem isCollisionLCP_iff {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} {q f : ι → ℝ} :
    IsCollisionLCP M q f ↔
      (∀ i, 0 ≤ f i) ∧ (∀ i, 0 ≤ (M *ᵥ f + q) i) ∧ ∀ i, f i * (M *ᵥ f + q) i = 0 := by
  rw [isCollisionLCP_def, Complementarity.isLCPSolution_iff]

/-- Uniqueness of collision LCP forces for any P-matrix `M`. -/
theorem collisionLCP_unique_of_isPMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsPMatrix) {q f₁ f₂ : ι → ℝ}
    (h₁ : IsCollisionLCP M q f₁) (h₂ : IsCollisionLCP M q f₂) : f₁ = f₂ :=
  Complementarity.eq_of_isLCPSolution_of_isPMatrix hM h₁ h₂

/-- Uniqueness of collision LCP forces for any positive-definite mobility/compliance matrix `M`. -/
theorem collisionLCP_unique_of_posDef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {q f₁ f₂ : ι → ℝ}
    (h₁ : IsCollisionLCP M q f₁) (h₂ : IsCollisionLCP M q f₂) : f₁ = f₂ := by
  classical
  exact collisionLCP_unique_of_isPMatrix (Matrix.isPMatrix_of_posDef hM) h₁ h₂

/-- Uniqueness of collision LCP forces for any strictly row diagonally dominant matrix `M` with
positive diagonal. -/
theorem collisionLCP_unique_of_strictDiagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hdom : M.IsStrictlyRowDiagDominant) (hdiag : ∀ i, 0 < M i i)
    {q f₁ f₂ : ι → ℝ} (h₁ : IsCollisionLCP M q f₁) (h₂ : IsCollisionLCP M q f₂) :
    f₁ = f₂ :=
  collisionLCP_unique_of_isPMatrix
    (Matrix.isPMatrix_of_isStrictlyRowDiagDominant_of_diag_pos hdom hdiag) h₁ h₂

/-- Existence and uniqueness of collision LCP forces under `‖1 - M‖ < 1` in the `ℓ₂` operator
norm. -/
theorem collisionLCP_existsUnique_of_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : ‖(1 : Matrix ι ι ℝ) - M‖ < 1) (q : ι → ℝ) :
    ∃! f : ι → ℝ, IsCollisionLCP M q f :=
  Complementarity.existsUnique_isLCPSolution_of_l2_opNorm_sub_lt_one hM q

/-- Centers `(-1.5, 1, 0), (-3, 0, 0), (-1, 0, 2)` of the three-sphere validation test in
Section 3.4 (`fig:BIE_validation`, repairing the missing comma in `(-1,0 2)` at
`Discretization.tex:130`). -/
def validationCenters : Fin 3 → ℝ³ :=
  ![WithLp.toLp 2 ![-1.5, 1, 0], WithLp.toLp 2 ![-3, 0, 0], WithLp.toLp 2 ![-1, 0, 2]]

/-- Radii `0.5, 1, 0.7` of the three-sphere validation test in Section 3.4
(`fig:BIE_validation`, `Discretization.tex:130`). -/
def validationRadii : Fin 3 → ℝ :=
  ![0.5, 1, 0.7]

theorem validationCenters_def :
    validationCenters =
      ![WithLp.toLp 2 ![-1.5, 1, 0], WithLp.toLp 2 ![-3, 0, 0], WithLp.toLp 2 ![-1, 0, 2]] := by
  rw [validationCenters]

theorem validationRadii_def :
    validationRadii = ![0.5, 1, 0.7] := by
  rw [validationRadii]

private lemma validation_pair_sep (i j : Fin 3) (hij : i ≠ j) :
    1.1 * validationRadii i + validationRadii j <
      ‖validationCenters i - validationCenters j‖ := by
  have hlt_norm {a : ℝ} {u : ℝ³} (ha : 0 ≤ a) (hsq : a ^ 2 < ‖u‖ ^ 2) : a < ‖u‖ := by
    by_contra hle
    have h1 : ‖u‖ ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) (not_lt.mp hle)
    linarith
  have hsq_sum (u : ℝ³) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs]
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | refine hlt_norm (by simp [validationRadii]; norm_num) ?_;
      rw [hsq_sum]; simp [validationCenters, validationRadii]; norm_num

/-- The three-sphere validation configuration satisfies `IsDisjointParticles`. -/
theorem validation_isDisjointParticles :
    IsDisjointParticles validationCenters validationRadii := by
  rw [isDisjointParticles_iff]
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp [validationRadii] <;> norm_num
  · have hsep := validation_pair_sep i j hij
    have hpos : 0 < validationRadii i := by fin_cases i <;> simp [validationRadii] <;> norm_num
    linarith

/-- Every validation target shell at distance `10⁻¹ ^ k * r_i` (`k ≥ 1`) outside particle `i` lies
inside the unbounded exterior fluid domain `Ω_∞`. -/
theorem validation_targetShell_subset_exteriorDomain (i : Fin 3) {k : ℕ} (hk : 1 ≤ k) :
    particleSurface (validationCenters i) ((1 + (10 : ℝ)⁻¹ ^ k) * validationRadii i) ⊆
      exteriorDomain validationCenters validationRadii none := by
  intro x hx
  rw [particleSurface_def, Metric.mem_sphere, dist_eq_norm] at hx
  have hpow_le : (10 : ℝ)⁻¹ ^ k ≤ 1 / 10 := by
    calc (10 : ℝ)⁻¹ ^ k ≤ (10 : ℝ)⁻¹ ^ 1 :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hk
      _ = 1 / 10 := by norm_num
  have hpow_pos : (0 : ℝ) < (10 : ℝ)⁻¹ ^ k := by positivity
  have hri_pos : 0 < validationRadii i :=
    (isDisjointParticles_iff.mp validation_isDisjointParticles).1 i
  rw [exteriorDomain_def, shellInterior_none, Set.mem_sdiff, Set.mem_iUnion]
  refine ⟨Set.mem_univ x, ?_⟩
  rintro ⟨j, hj⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hj
  by_cases hij : j = i
  · subst hij
    have hlt : validationRadii j < (1 + (10 : ℝ)⁻¹ ^ k) * validationRadii j := by nlinarith
    linarith
  · have hsep := validation_pair_sep i j (Ne.symm hij)
    have htri : ‖validationCenters i - validationCenters j‖ ≤
        ‖x - validationCenters i‖ + ‖x - validationCenters j‖ := by
      calc ‖validationCenters i - validationCenters j‖
          = ‖(validationCenters i - x) + (x - validationCenters j)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖validationCenters i - x‖ + ‖x - validationCenters j‖ := norm_add_le _ _
        _ = ‖x - validationCenters i‖ + ‖x - validationCenters j‖ := by rw [norm_sub_rev]
    have hxi_le : ‖x - validationCenters i‖ ≤ 1.1 * validationRadii i := by
      rw [hx]
      nlinarith
    linarith

end CollisionAndValidation

end Papers.arxiv_2104_14068

end
