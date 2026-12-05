module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Gramian
public import Papers.arxiv_2104_12328.Observability
public import Papers.arxiv_2104_12328.Persistence
public import Papers.arxiv_2104_12328.RegularGramian
public import Papers.arxiv_2104_12328.VariationalFlow

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 2D Bearing-Only Localization Persistence Classification

Formalizes Section 5 (Proposition 5.1 and Remark 5.2) and Appendix J of `arXiv:2104.12328` under
standard Lean axioms: the planar single-integrator bearing-only localization system
(`MHE.bearingDyn`, `MHE.bearingOutput`), its flow, variational flow, output Jacobian, and
observability Gramian quadratic form, a `C^∞` core regularization bridge
(`MHE.bearingOutputSmooth`) connecting Corollaries 4.8 and 4.16 to the exact bearing output away
from the beacon, the persistence classification of radial constant, circular, and outward spiral
trajectories, and compiling counterexamples for `(5.7)` and `(5.8)`.

## Main declarations

* System, flow, Jacobian, and Gramian: `MHE.bearingDyn`, `MHE.bearingDyn_def`,
  `MHE.bearingDyn_apply`, `MHE.contDiff_bearingDyn`, `MHE.hasGlobalControlFlow_bearingDyn`,
  `MHE.hasGlobalSystemFlow_bearingDyn`, `MHE.controlFlow_bearingDyn_eq`,
  `MHE.refTraj_bearingDyn_eq`, `MHE.flowDeriv_bearingDyn_eq`, `MHE.bearingOutput`,
  `MHE.bearingOutput_def`, `MHE.bearingOutput_apply`, `MHE.outputJac_bearingOutput_apply`,
  `MHE.outputJac_bearingOutput_coords`, `MHE.norm_sq_outputJac_bearingOutput`,
  `MHE.inner_obsGramian_bearingOutput_eq`.
* Smooth core regularization: `MHE.bearingOutputSmooth`, `MHE.contDiff_bearingOutputSmooth`,
  `MHE.bearingOutputSmooth_eq_bearingOutput`, `MHE.cumOutputError_bearingOutput_eq_smooth`,
  `MHE.obsGramian_bearingOutput_eq_smooth`.
* Trajectories, Proposition 5.1, Remark 5.2, and Erratum 7: `MHE.bearingAngle`,
  `MHE.bearingAngle_def`, `MHE.bearingAngle_apply`, `MHE.cos_sin_bearingAngle`,
  `MHE.radialConstInput`, `MHE.radialConstInput_def`, `MHE.radialConstInput_apply`,
  `MHE.circularInput`, `MHE.circularInput_def`, `MHE.circularInput_apply`,
  `MHE.refTraj_circularInput`, `MHE.outwardSpiralInput`, `MHE.outwardSpiralInput_def`,
  `MHE.outwardSpiralInput_apply`, `MHE.refTraj_outwardSpiralInput`,
  `MHE.not_isUniversalInput_radialConstInput`, `MHE.not_isWeaklyPersistentAt_radialConstInput`,
  `MHE.not_isUniformlyObservable_bearingDyn_of_nonempty`,
  `MHE.not_isUniformlyObservable_bearingDyn`, `MHE.inner_obsGramian_circularInput_bounds`,
  `MHE.isWeaklyRegularlyPersistentWithFiniteSensitivityAt_circularInput`,
  `MHE.isWeaklyRegularlyPersistentAt_circularInput`,
  `MHE.inner_obsGramian_outwardSpiralInput_ge`,
  `MHE.isWeaklyPersistentWithFiniteSensitivityAt_outwardSpiralInput`,
  `MHE.isWeaklyPersistentAt_outwardSpiralInput`,
  `MHE.tendsto_norm_obsGramian_outwardSpiralInput`,
  `MHE.not_exists_obsGramian_lower_bound_outwardSpiralInput`,
  `MHE.circularInput_free_radius_beacon_collision`,
  `MHE.outwardSpiralInput_factored_omega_mismatch`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2104_12328.MHE

local notation "Plane2" => EuclideanSpace ℝ (Fin 2)

private noncomputable def e₀ : Plane2 := EuclideanSpace.single 0 1
private noncomputable def e₁ : Plane2 := EuclideanSpace.single 1 1
@[simp] private lemma vec2_zero (a b : ℝ) : (!₂[a, b] : Plane2) 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : (!₂[a, b] : Plane2) 1 = b := rfl
private lemma vec2_eq_smul (a b : ℝ) : (!₂[a, b] : Plane2) = a • e₀ + b • e₁ := by
  ext i; fin_cases i <;> simp [e₀, e₁]
private lemma norm_sq_plane2 (v : Plane2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma inner_plane2 (u v : Plane2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
private lemma continuous_vec2 {f₀ f₁ : ℝ → ℝ} (h₀ : Continuous f₀) (h₁ : Continuous f₁) :
    Continuous (fun s ↦ (!₂[f₀ s, f₁ s] : Plane2)) := by
  simp_rw [vec2_eq_smul]; exact (h₀.smul continuous_const).add (h₁.smul continuous_const)
private lemma hasDerivAt_vec2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ s : ℝ} (h₀ : HasDerivAt f₀ d₀ s)
    (h₁ : HasDerivAt f₁ d₁ s) : HasDerivAt (fun τ ↦ (!₂[f₀ τ, f₁ τ] : Plane2)) !₂[d₀, d₁] s := by
  simp_rw [vec2_eq_smul]; exact (h₀.smul_const e₀).add (h₁.smul_const e₁)

/-- Planar single-integrator state dynamics `x' = u` (`eq:dyn_1landmark_continuous_time`). -/
def bearingDyn (p : Plane2 × Plane2) : Plane2 := p.2
theorem bearingDyn_def (p : Plane2 × Plane2) : bearingDyn p = p.2 := by rfl
@[simp, grind =] theorem bearingDyn_apply (p : Plane2 × Plane2) : bearingDyn p = p.2 := by rfl
theorem contDiff_bearingDyn {n : WithTop ℕ∞} : ContDiff ℝ n bearingDyn := contDiff_snd

/-- Unit-vector bearing measurement `h(x, w) = (ℓ - x) / ‖ℓ - x‖` toward beacon `ℓ ∈ ℝ²`. -/
noncomputable def bearingOutput (ℓ : Plane2) (p : Plane2 × Plane2) : Plane2 :=
  ‖ℓ - p.1‖⁻¹ • (ℓ - p.1)
theorem bearingOutput_def (ℓ : Plane2) (p : Plane2 × Plane2) :
    bearingOutput ℓ p = ‖ℓ - p.1‖⁻¹ • (ℓ - p.1) := by rfl
@[simp, grind =] theorem bearingOutput_apply (ℓ : Plane2) (p : Plane2 × Plane2) :
    bearingOutput ℓ p = ‖ℓ - p.1‖⁻¹ • (ℓ - p.1) := by rfl

local notation "cFlow[" u ", " s ", " t₁ ", " ξ "]" => controlFlow bearingDyn u s t₁ ξ
local notation "rTraj[" u ", " x₀ ", " s "]" => refTraj bearingDyn u x₀ s
local notation "oGram[" h ", " u ", " t ", " T ", " ξ "]" => obsGramian bearingDyn h u t T ξ
local notation "cErr[" h ", " u ", " t₁ ", " t₂ ", " ξ₁ ", " ξ₂ "]" =>
  cumOutputError bearingDyn h u t₁ t₂ ξ₁ ξ₂

/-- Global control flow existence for `bearingDyn` under any piecewise-continuous input. -/
theorem hasGlobalControlFlow_bearingDyn {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) : HasGlobalControlFlow bearingDyn u := by
  intro s₁ s₂ hs₁ hs₁₂ ξ
  have hint : IntegrableOn u (uIcc s₁ s₂) volume := by
    rw [uIcc_of_le hs₁₂]
    simpa using hu.integrableOn_comp_Icc hs₁ hs₁₂ (continuousOn_const (c := (0 : Plane2)))
      continuous_snd
  have hprim : ContinuousOn (fun s ↦ ∫ τ in s₁..s, u τ) (Icc s₁ s₂) := by
    simpa only [uIcc_of_le hs₁₂] using intervalIntegral.continuousOn_primitive_interval hint
  exact ⟨fun s ↦ ξ + ∫ τ in s₁..s, u τ, continuousOn_const.add hprim, fun _ _ ↦ rfl⟩

/-- System-level global flow existence for `bearingDyn` on any input constraint set `U`. -/
theorem hasGlobalSystemFlow_bearingDyn (U : Set Plane2) : HasGlobalSystemFlow bearingDyn U :=
  fun _ hu ↦ hasGlobalControlFlow_bearingDyn hu

/-- Explicit single-integrator flow formula (`eq:flow_single_int`). -/
theorem controlFlow_bearingDyn_eq {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {s₁ s : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s)
    (ξ : Plane2) : cFlow[u, s, s₁, ξ] = ξ + ∫ τ in s₁..s, u τ := by
  obtain ⟨γ, hγ⟩ := hasGlobalControlFlow_bearingDyn hu hs₁ hs₁₂ ξ
  rw [controlFlow_eq_of_isControlSol contDiff_bearingDyn hu hs₁ hγ s ⟨hs₁₂, le_rfl⟩,
    hγ.2 s ⟨hs₁₂, le_rfl⟩]; rfl

/-- Explicit single-integrator reference trajectory formula (`eq:flow_single_int` at `s₁ = 0`). -/
theorem refTraj_bearingDyn_eq {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {s : ℝ} (hs : 0 ≤ s) (x₀ : Plane2) :
    rTraj[u, x₀, s] = x₀ + ∫ τ in 0..s, u τ := controlFlow_bearingDyn_eq hu le_rfl hs x₀

/-- Identity variational flow (`eq:diff_flow_single_int`) for `bearingDyn`. -/
theorem flowDeriv_bearingDyn_eq {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {s₁ s : ℝ} (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s)
    (ξ : Plane2) : flowDeriv bearingDyn u s s₁ ξ = ContinuousLinearMap.id ℝ Plane2 := by
  rw [flowDeriv_def, show (fun ξ' ↦ cFlow[u, s, s₁, ξ']) =
    fun ξ' ↦ ξ' + ∫ τ in s₁..s, u τ from funext (controlFlow_bearingDyn_eq hu hs₁ hs₁₂)]
  exact ((hasFDerivAt_id ξ).add_const _).fderiv

private lemma hasFDerivAt_bearingOutput_fst {ℓ ξ : Plane2} (hξ : ξ ≠ ℓ) :
    HasFDerivAt (fun x : Plane2 ↦ ‖ℓ - x‖⁻¹ • (ℓ - x))
      ((-‖ℓ - ξ‖⁻¹) • ContinuousLinearMap.id ℝ Plane2 +
        (‖ℓ - ξ‖ ^ 3)⁻¹ • (innerSL ℝ (ξ - ℓ)).smulRight (ξ - ℓ)) ξ := by
  have hr : 0 < ‖ℓ - ξ‖ := norm_sub_pos_iff.mpr hξ.symm
  have hd : HasFDerivAt (fun x : Plane2 ↦ ℓ - x) (-ContinuousLinearMap.id ℝ Plane2) ξ :=
    ((hasFDerivAt_const (𝕜 := ℝ) ℓ ξ).sub (hasFDerivAt_id ξ)).congr_fderiv (zero_sub _)
  have hsq := hd.inner ℝ hd
  have hsq_ξ : ⟪ℓ - ξ, ℓ - ξ⟫_ℝ = ‖ℓ - ξ‖ ^ 2 := real_inner_self_eq_norm_sq (ℓ - ξ)
  have hnorm : HasFDerivAt (fun x : Plane2 ↦ ‖ℓ - x‖) _ ξ :=
    (hsq.sqrt (by rw [hsq_ξ]; positivity)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ norm_eq_sqrt_real_inner (ℓ - x))
  refine (((hasDerivAt_inv hr.ne').comp_hasFDerivAt ξ hnorm).smul hd).congr_fderiv ?_
  ext v i
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, hsq_ξ, Real.sqrt_sq hr.le, add_apply, smul_apply, neg_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul, inner_neg_left,
    inner_neg_right]
  have h1 : ⟪v, ℓ - ξ⟫_ℝ = -⟪ξ - ℓ, v⟫_ℝ := by
    rw [real_inner_comm, ← neg_sub ξ ℓ, inner_neg_left]
  have h2 : ⟪ℓ - ξ, v⟫_ℝ = -⟪ξ - ℓ, v⟫_ℝ := by rw [← neg_sub ξ ℓ, inner_neg_left]
  rw [h1, h2]; field_simp [hr.ne']; ring

/-- Coordinate-free state Jacobian formula for `bearingOutput ℓ` away from `ℓ`. -/
theorem outputJac_bearingOutput_apply {ℓ ξ : Plane2} (hξ : ξ ≠ ℓ) (w v : Plane2) :
    outputJac (bearingOutput ℓ) ξ w v =
      -‖ℓ - ξ‖⁻¹ • v + (‖ℓ - ξ‖ ^ 3)⁻¹ • ⟪ξ - ℓ, v⟫_ℝ • (ξ - ℓ) := by
  have hp := (hasFDerivAt_bearingOutput_fst hξ).comp (ξ, w)
    (ContinuousLinearMap.fst ℝ Plane2 Plane2).hasFDerivAt
  change HasFDerivAt (bearingOutput ℓ) _ (ξ, w) at hp
  rw [outputJac_apply, hp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', add_apply, neg_smul,
    neg_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]

/-- Explicit matrix-coordinate formula (`eq:diff_h_bearing`) for `outputJac (bearingOutput ℓ)`. -/
theorem outputJac_bearingOutput_coords {ℓ ξ : Plane2} (hξ : ξ ≠ ℓ) (w v : Plane2) :
    outputJac (bearingOutput ℓ) ξ w v 0 =
      (-(ξ - ℓ) 1 ^ 2 * v 0 + (ξ - ℓ) 0 * (ξ - ℓ) 1 * v 1) / ‖ℓ - ξ‖ ^ 3 ∧
    outputJac (bearingOutput ℓ) ξ w v 1 =
      ((ξ - ℓ) 0 * (ξ - ℓ) 1 * v 0 - (ξ - ℓ) 0 ^ 2 * v 1) / ‖ℓ - ξ‖ ^ 3 := by
  have hr : 0 < ‖ℓ - ξ‖ := norm_sub_pos_iff.mpr hξ.symm
  have hr2 : ‖ℓ - ξ‖ ^ 2 = (ξ - ℓ) 0 ^ 2 + (ξ - ℓ) 1 ^ 2 := by rw [norm_sub_rev, norm_sq_plane2]
  rw [outputJac_bearingOutput_apply hξ w v, inner_plane2]
  constructor <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> field_simp [hr.ne']
  · linear_combination -v 0 * hr2
  · linear_combination -v 1 * hr2

/-- Planar Lagrange identity for `‖outputJac (bearingOutput ℓ) ξ w v‖ ^ 2`. -/
theorem norm_sq_outputJac_bearingOutput {ℓ ξ : Plane2} (hξ : ξ ≠ ℓ) (w v : Plane2) :
    ‖outputJac (bearingOutput ℓ) ξ w v‖ ^ 2 =
      ((ξ - ℓ) 0 * v 1 - (ξ - ℓ) 1 * v 0) ^ 2 / ‖ℓ - ξ‖ ^ 4 := by
  have hr : 0 < ‖ℓ - ξ‖ := norm_sub_pos_iff.mpr hξ.symm
  have hr2 : ‖ℓ - ξ‖ ^ 2 = (ξ - ℓ) 0 ^ 2 + (ξ - ℓ) 1 ^ 2 := by rw [norm_sub_rev, norm_sq_plane2]
  obtain ⟨h0, h1⟩ := outputJac_bearingOutput_coords hξ w v
  have hnum : (-(ξ - ℓ) 1 ^ 2 * v 0 + (ξ - ℓ) 0 * (ξ - ℓ) 1 * v 1) ^ 2 +
      ((ξ - ℓ) 0 * (ξ - ℓ) 1 * v 0 - (ξ - ℓ) 0 ^ 2 * v 1) ^ 2 =
      ‖ℓ - ξ‖ ^ 2 * ((ξ - ℓ) 0 * v 1 - (ξ - ℓ) 1 * v 0) ^ 2 := by rw [hr2]; ring
  rw [norm_sq_plane2, h0, h1, div_pow, div_pow, ← add_div, hnum]; field_simp [hr.ne']

private noncomputable def bearingBump (ρ : ℝ) : ContDiffBump (0 : ℝ) :=
  let r := if 0 < ρ then ρ else 1
  have hr : 0 < r := by dsimp [r]; split_ifs <;> linarith
  ⟨r ^ 2 / 2, r ^ 2, by positivity, by linarith [sq_pos_of_pos hr]⟩
private noncomputable def bearingRegSq (ρ u : ℝ) : ℝ :=
  (1 - bearingBump ρ u) * u + bearingBump ρ u * (if 0 < ρ then ρ else 1) ^ 2

private lemma bearingRegSq_pos (ρ : ℝ) {u : ℝ} (hu : 0 ≤ u) : 0 < bearingRegSq ρ u := by
  let r := if 0 < ρ then ρ else 1
  have hr : 0 < r := by dsimp [r]; split_ifs <;> linarith
  change 0 < (1 - bearingBump ρ u) * u + bearingBump ρ u * r ^ 2
  rcases le_or_gt u (r ^ 2 / 2) with hle | hgt
  · have hmem : u ∈ closedBall (0 : ℝ) (bearingBump ρ).rIn := by
      rw [mem_closedBall_iff_norm, sub_zero, Real.norm_of_nonneg hu]; exact hle
    rw [(bearingBump ρ).one_of_mem_closedBall hmem]; positivity
  · have hb1 : bearingBump ρ u ≤ 1 := (bearingBump ρ).le_one
    have hb0 : 0 ≤ bearingBump ρ u := (bearingBump ρ).nonneg
    have h1 := mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hb1)
    have h2 := mul_le_mul_of_nonneg_left (by linarith [sq_pos_of_pos hr] : r ^ 2 / 2 ≤ r ^ 2) hb0
    linarith [sq_pos_of_pos hr]

private lemma bearingRegSq_eq_self {ρ u : ℝ} (hρ : 0 < ρ) (hu : ρ ^ 2 ≤ u) :
    bearingRegSq ρ u = u := by
  have hdist : (bearingBump ρ).rOut ≤ dist u 0 := by
    simp only [bearingBump, hρ, ↓reduceIte, Real.dist_eq, sub_zero,
      abs_of_nonneg ((sq_nonneg ρ).trans hu)]; exact hu
  simp [bearingRegSq, hρ, (bearingBump ρ).zero_of_le_dist hdist]

/-- Smooth (`C^∞`) core-regularized bearing output agreeing with `bearingOutput ℓ` outside `ρ`. -/
noncomputable def bearingOutputSmooth (ℓ : Plane2) (ρ : ℝ) (p : Plane2 × Plane2) : Plane2 :=
  (Real.sqrt (bearingRegSq ρ ⟪ℓ - p.1, ℓ - p.1⟫_ℝ))⁻¹ • (ℓ - p.1)

section SmoothCore
open scoped ContDiff

/-- `bearingOutputSmooth ℓ ρ` is `C^∞` on all of `ℝ² × ℝ²`. -/
theorem contDiff_bearingOutputSmooth (ℓ : Plane2) (ρ : ℝ) :
    ContDiff ℝ ∞ (bearingOutputSmooth ℓ ρ) := by
  have hsub : ContDiff ℝ ∞ (fun p : Plane2 × Plane2 ↦ ℓ - p.1) := contDiff_const.sub contDiff_fst
  have hbump : ContDiff ℝ ∞ (bearingBump ρ : ℝ → ℝ) := (bearingBump ρ).contDiff
  have hreg : ContDiff ℝ ∞ (bearingRegSq ρ) :=
    ((contDiff_const.sub hbump).mul contDiff_id).add (hbump.mul contDiff_const)
  have hcomp : ContDiff ℝ ∞ (fun p : Plane2 × Plane2 ↦ bearingRegSq ρ ⟪ℓ - p.1, ℓ - p.1⟫_ℝ) :=
    hreg.comp (hsub.inner ℝ hsub)
  have hpos : ∀ p : Plane2 × Plane2, 0 < bearingRegSq ρ ⟪ℓ - p.1, ℓ - p.1⟫_ℝ :=
    fun _ ↦ bearingRegSq_pos ρ real_inner_self_nonneg
  exact ((hcomp.sqrt fun p ↦ (hpos p).ne').inv fun p ↦ (Real.sqrt_pos.mpr (hpos p)).ne').smul hsub

end SmoothCore

/-- Outside `ρ ≤ ‖p.1 - ℓ‖`, `bearingOutputSmooth ℓ ρ` coincides with `bearingOutput ℓ`. -/
theorem bearingOutputSmooth_eq_bearingOutput {ℓ : Plane2} {ρ : ℝ} (hρ : 0 < ρ)
    {p : Plane2 × Plane2} (hp : ρ ≤ ‖p.1 - ℓ‖) :
    bearingOutputSmooth ℓ ρ p = bearingOutput ℓ p := by
  have hsq : ρ ^ 2 ≤ ⟪ℓ - p.1, ℓ - p.1⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq, norm_sub_rev]; exact pow_le_pow_left₀ hρ.le hp 2
  rw [bearingOutputSmooth, bearingRegSq_eq_self hρ hsq, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _), bearingOutput_apply]

private lemma outputJac_bearingOutputSmooth_eq {ℓ x w : Plane2} {ρ : ℝ} (hρ : 0 < ρ)
    (hx : ρ < ‖x - ℓ‖) :
    outputJac (bearingOutputSmooth ℓ ρ) x w = outputJac (bearingOutput ℓ) x w := by
  have heq : bearingOutputSmooth ℓ ρ =ᶠ[𝓝 (x, w)] bearingOutput ℓ := by
    refine Metric.eventually_nhds_iff.mpr ⟨‖x - ℓ‖ - ρ, sub_pos.mpr hx, fun p hp ↦ ?_⟩
    have hp1 : ‖p.1 - x‖ < ‖x - ℓ‖ - ρ :=
      (norm_fst_le (p - (x, w))).trans_lt (by simpa [dist_eq_norm] using hp)
    have htri := norm_sub_le_norm_sub_add_norm_sub x p.1 ℓ
    rw [norm_sub_rev x p.1] at htri; exact bearingOutputSmooth_eq_bearingOutput hρ (by linarith)
  rw [outputJac_def, outputJac_def, heq.fderiv_eq]

private lemma cFlow_refTraj {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {t T s : ℝ} (ht : T ≤ t) (hs : s ∈ Icc (t - T) t)
    (x₀ : Plane2) : cFlow[u, s, t - T, rTraj[u, x₀, t - T]] = rTraj[u, x₀, s] :=
  (refTraj_eq_controlFlow contDiff_bearingDyn hu
    (hasGlobalControlFlow_bearingDyn hu) ht hs x₀).symm

private lemma cFlow_sub_refTraj {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {t T s : ℝ} (ht : T ≤ t) (hs : s ∈ Icc (t - T) t)
    (x₀ ξ : Plane2) : cFlow[u, s, t - T, ξ] - rTraj[u, x₀, s] = ξ - rTraj[u, x₀, t - T] := by
  rw [controlFlow_bearingDyn_eq hu (sub_nonneg.mpr ht) hs.1, ← cFlow_refTraj hu ht hs x₀,
    controlFlow_bearingDyn_eq hu (sub_nonneg.mpr ht) hs.1]; abel

private lemma norm_controlFlow_sub_beacon_ge {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {ℓ x₀ : Plane2} {t T r_min : ℝ} (ht : T ≤ t)
    (hr_traj : ∀ s ∈ Icc (t - T) t, r_min ≤ ‖rTraj[u, x₀, s] - ℓ‖) {s : ℝ}
    (hs : s ∈ Icc (t - T) t) {ξ : Plane2} (hξ : ξ ∈ closedBall rTraj[u, x₀, t - T] (r_min / 2)) :
    r_min / 2 ≤ ‖cFlow[u, s, t - T, ξ] - ℓ‖ := by
  have htri := norm_sub_le_norm_sub_add_norm_sub rTraj[u, x₀, s] cFlow[u, s, t - T, ξ] ℓ
  rw [norm_sub_rev rTraj[u, x₀, s] cFlow[u, s, t - T, ξ], cFlow_sub_refTraj hu ht hs x₀ ξ] at htri
  linarith [hr_traj s hs, mem_closedBall_iff_norm.mp hξ]

/-- On `closedBall (refTraj bearingDyn u x₀ (t - T)) (r_min / 2)`, `cumOutputError` for
`bearingOutput ℓ` coincides with `bearingOutputSmooth ℓ (r_min / 4)`. -/
theorem cumOutputError_bearingOutput_eq_smooth {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {ℓ x₀ : Plane2} {t T r_min : ℝ} (hT : 0 < T)
    (ht : T ≤ t) (hr : 0 < r_min) (hr_traj : ∀ s ∈ Icc (t - T) t, r_min ≤ ‖rTraj[u, x₀, s] - ℓ‖)
    {ξ₁ ξ₂ : Plane2} (hξ₁ : ξ₁ ∈ closedBall rTraj[u, x₀, t - T] (r_min / 2))
    (hξ₂ : ξ₂ ∈ closedBall rTraj[u, x₀, t - T] (r_min / 2)) :
    cErr[bearingOutput ℓ, u, t - T, t, ξ₁, ξ₂] =
      cErr[bearingOutputSmooth ℓ (r_min / 4), u, t - T, t, ξ₁, ξ₂] := by
  rw [cumOutputError_def, cumOutputError_def]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (sub_le_self t hT.le)] at hs
  have h1 := norm_controlFlow_sub_beacon_ge hu ht hr_traj hs hξ₁
  have h2 := norm_controlFlow_sub_beacon_ge hu ht hr_traj hs hξ₂
  rw [bearingOutputSmooth_eq_bearingOutput (by positivity) (by linarith : r_min / 4 ≤ _),
    bearingOutputSmooth_eq_bearingOutput (by positivity) (by linarith : r_min / 4 ≤ _)]

/-- Along any trajectory staying strictly outside radius `ρ > 0` around `ℓ`, `obsGramian` for
`bearingOutput ℓ` coincides with `bearingOutputSmooth ℓ ρ`. -/
theorem obsGramian_bearingOutput_eq_smooth {u : ℝ → Plane2} {ℓ ξ : Plane2} {t T ρ : ℝ}
    (hT : 0 ≤ T) (hρ : 0 < ρ) (hsep : ∀ s ∈ Icc (t - T) t, ρ < ‖cFlow[u, s, t - T, ξ] - ℓ‖) :
    oGram[bearingOutput ℓ, u, t, T, ξ] = oGram[bearingOutputSmooth ℓ ρ, u, t, T, ξ] := by
  rw [obsGramian_def, obsGramian_def]; refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (sub_le_self t hT)] at hs
  have hsens : outputSens bearingDyn (bearingOutput ℓ) u s (t - T) ξ =
      outputSens bearingDyn (bearingOutputSmooth ℓ ρ) u s (t - T) ξ := by
    rw [outputSens_def, outputSens_def, outputJac_bearingOutputSmooth_eq hρ (hsep s hs)]
  rw [hsens]

/-- Explicit observability Gramian quadratic-form formula (`ex_article.tex:1138-1141`). -/
theorem inner_obsGramian_bearingOutput_eq {u : ℝ → Plane2} {U : Set Plane2}
    (hu : IsPiecewiseContinuousInput u U) {ℓ ξ : Plane2} {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (havoid : ∀ s ∈ Icc (t - T) t, cFlow[u, s, t - T, ξ] ≠ ℓ) (v : Plane2) :
    ⟪oGram[bearingOutput ℓ, u, t, T, ξ] v, v⟫_ℝ = ∫ s in (t - T)..t,
      (((cFlow[u, s, t - T, ξ] - ℓ) 0 * v 1 - (cFlow[u, s, t - T, ξ] - ℓ) 1 * v 0) ^ 2) /
        ‖ℓ - cFlow[u, s, t - T, ξ]‖ ^ 4 := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  have hcont : ContinuousOn (fun s ↦ ‖cFlow[u, s, t - T, ξ] - ℓ‖) (Icc (t - T) t) :=
    ((isControlSol_controlFlow contDiff_bearingDyn hu (hasGlobalControlFlow_bearingDyn hu)
      hs₁ hs₁₂ ξ).1.sub continuousOn_const).norm
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hs₁₂) hcont
  have hr₀ : 0 < ‖cFlow[u, s₀, t - T, ξ] - ℓ‖ := norm_sub_pos_iff.mpr (havoid s₀ hs₀)
  let ρ := ‖cFlow[u, s₀, t - T, ξ] - ℓ‖ / 2; have hρ : 0 < ρ := half_pos hr₀
  have hsep : ∀ s ∈ Icc (t - T) t, ρ < ‖cFlow[u, s, t - T, ξ] - ℓ‖ :=
    fun s hs ↦ (half_lt_self hr₀).trans_le (isMinOn_iff.mp hmin s hs)
  have hh1 : ContDiff ℝ 1 (bearingOutputSmooth ℓ ρ) :=
    (contDiff_bearingOutputSmooth ℓ ρ).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [obsGramian_bearingOutput_eq_smooth hT.le hρ hsep, inner_obsGramian_eq_integral
    contDiff_bearingDyn hh1 hu (hasGlobalControlFlow_bearingDyn hu) hT ht ξ v v]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hs₁₂] at hs
  rw [real_inner_self_eq_norm_sq, outputSens_apply,
    outputJac_bearingOutputSmooth_eq hρ (hsep s hs), flowDeriv_bearingDyn_eq hu hs₁ hs.1 ξ,
    ContinuousLinearMap.id_apply, norm_sq_outputJac_bearingOutput (havoid s hs) (u s) v]

private lemma pci_univ {u : ℝ → Plane2} (hu : Continuous u) : IsPiecewiseContinuousInput u univ :=
  .of_continuousOn hu.continuousOn fun _ _ ↦ mem_univ _

private lemma refTraj_of_hasDerivAt {u G : ℝ → Plane2} {s : ℝ} (hs : 0 ≤ s) (hu : Continuous u)
    (hG : ∀ τ, HasDerivAt G (u τ) τ) (x₀ : Plane2) : rTraj[u, x₀, s] = x₀ + (G s - G 0) := by
  rw [refTraj_bearingDyn_eq (pci_univ hu) hs x₀,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hG τ)
      (hu.intervalIntegrable (μ := volume) 0 s)]

private lemma inner_obsGramian_refTraj_eq {u : ℝ → Plane2} (hu : Continuous u) {ℓ x₀ : Plane2}
    {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hpos : ∀ s ∈ Icc (t - T) t, 0 < ‖rTraj[u, x₀, s] - ℓ‖) (v : Plane2) :
    ⟪oGram[bearingOutput ℓ, u, t, T, rTraj[u, x₀, t - T]] v, v⟫_ℝ = ∫ s in (t - T)..t,
      (((rTraj[u, x₀, s] - ℓ) 0 * v 1 - (rTraj[u, x₀, s] - ℓ) 1 * v 0) ^ 2) /
        ‖rTraj[u, x₀, s] - ℓ‖ ^ 4 := by
  have hpci := pci_univ hu
  have havoid : ∀ s ∈ Icc (t - T) t, cFlow[u, s, t - T, rTraj[u, x₀, t - T]] ≠ ℓ :=
    fun s hs h ↦ (hpos s hs).ne' (by rw [cFlow_refTraj hpci ht hs] at h; simp [h])
  rw [inner_obsGramian_bearingOutput_eq hpci hT ht havoid v]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le (sub_le_self t hT.le)] at hs; rw [cFlow_refTraj hpci ht hs, norm_sub_rev ℓ]

/-- Initial polar bearing angle `ψ₀ := arg((x₀ - ℓ)₀ + i (x₀ - ℓ)₁)` around beacon `ℓ`. -/
noncomputable def bearingAngle (ℓ x₀ : Plane2) : ℝ := Complex.arg ⟨(x₀ - ℓ) 0, (x₀ - ℓ) 1⟩
theorem bearingAngle_def (ℓ x₀ : Plane2) :
    bearingAngle ℓ x₀ = Complex.arg ⟨(x₀ - ℓ) 0, (x₀ - ℓ) 1⟩ := by rfl
@[simp, grind =] theorem bearingAngle_apply (ℓ x₀ : Plane2) :
    bearingAngle ℓ x₀ = Complex.arg ⟨(x₀ - ℓ) 0, (x₀ - ℓ) 1⟩ := by rfl

/-- Polar decomposition of `x₀ - ℓ` in terms of `‖ℓ - x₀‖` and `bearingAngle ℓ x₀`. -/
theorem cos_sin_bearingAngle (ℓ x₀ : Plane2) :
    ‖ℓ - x₀‖ * Real.cos (bearingAngle ℓ x₀) = (x₀ - ℓ) 0 ∧
    ‖ℓ - x₀‖ * Real.sin (bearingAngle ℓ x₀) = (x₀ - ℓ) 1 := by
  let z : ℂ := ⟨(x₀ - ℓ) 0, (x₀ - ℓ) 1⟩
  have hsq : ‖z‖ ^ 2 = ‖ℓ - x₀‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_mk, norm_sub_rev, norm_sq_plane2]; ring
  rw [bearingAngle_apply, ← (sq_eq_sq₀ (norm_nonneg z) (norm_nonneg _)).mp hsq]
  exact ⟨Complex.norm_mul_cos_arg z, Complex.norm_mul_sin_arg z⟩

/-- Radial constant input trajectory `u_cst(s) = σ • (ℓ - x₀)` (`eq:ex_input_cst`). -/
noncomputable def radialConstInput (ℓ x₀ : Plane2) (σ _s : ℝ) : Plane2 := σ • (ℓ - x₀)
theorem radialConstInput_def (ℓ x₀ : Plane2) (σ s : ℝ) :
    radialConstInput ℓ x₀ σ s = σ • (ℓ - x₀) := by rfl
@[simp, grind =] theorem radialConstInput_apply (ℓ x₀ : Plane2) (σ s : ℝ) :
    radialConstInput ℓ x₀ σ s = σ • (ℓ - x₀) := by rfl

/-- Circular input trajectory `u_circ(s, ω)` with radius `r₀ = ‖ℓ - x₀‖` (`eq:ex_input_circ`). -/
noncomputable def circularInput (ℓ x₀ : Plane2) (ω s : ℝ) : Plane2 :=
  !₂[-ω * ‖ℓ - x₀‖ * Real.sin (ω * s + bearingAngle ℓ x₀),
    ω * ‖ℓ - x₀‖ * Real.cos (ω * s + bearingAngle ℓ x₀)]
theorem circularInput_def (ℓ x₀ : Plane2) (ω s : ℝ) :
    circularInput ℓ x₀ ω s = !₂[-ω * ‖ℓ - x₀‖ * Real.sin (ω * s + bearingAngle ℓ x₀),
      ω * ‖ℓ - x₀‖ * Real.cos (ω * s + bearingAngle ℓ x₀)] := by rfl
@[simp, grind =] theorem circularInput_apply (ℓ x₀ : Plane2) (ω s : ℝ) :
    circularInput ℓ x₀ ω s = !₂[-ω * ‖ℓ - x₀‖ * Real.sin (ω * s + bearingAngle ℓ x₀),
      ω * ‖ℓ - x₀‖ * Real.cos (ω * s + bearingAngle ℓ x₀)] := by rfl

/-- Outward spiral input trajectory `u_spi(s, ω, α)` matching `(J.3)` (`eq:ex_state_spi`). -/
noncomputable def outwardSpiralInput (ℓ x₀ : Plane2) (ω α s : ℝ) : Plane2 :=
  Real.exp (α * s) • !₂[‖ℓ - x₀‖ * (-ω * Real.sin (ω * s + bearingAngle ℓ x₀) +
      α * Real.cos (ω * s + bearingAngle ℓ x₀)),
    ‖ℓ - x₀‖ * (ω * Real.cos (ω * s + bearingAngle ℓ x₀) +
      α * Real.sin (ω * s + bearingAngle ℓ x₀))]
theorem outwardSpiralInput_def (ℓ x₀ : Plane2) (ω α s : ℝ) :
    outwardSpiralInput ℓ x₀ ω α s = Real.exp (α * s) •
      !₂[‖ℓ - x₀‖ * (-ω * Real.sin (ω * s + bearingAngle ℓ x₀) +
          α * Real.cos (ω * s + bearingAngle ℓ x₀)),
        ‖ℓ - x₀‖ * (ω * Real.cos (ω * s + bearingAngle ℓ x₀) +
          α * Real.sin (ω * s + bearingAngle ℓ x₀))] := by rfl
@[simp, grind =] theorem outwardSpiralInput_apply (ℓ x₀ : Plane2) (ω α s : ℝ) :
    outwardSpiralInput ℓ x₀ ω α s = Real.exp (α * s) •
      !₂[‖ℓ - x₀‖ * (-ω * Real.sin (ω * s + bearingAngle ℓ x₀) +
          α * Real.cos (ω * s + bearingAngle ℓ x₀)),
        ‖ℓ - x₀‖ * (ω * Real.cos (ω * s + bearingAngle ℓ x₀) +
          α * Real.sin (ω * s + bearingAngle ℓ x₀))] := by rfl

private lemma bearingOutput_ray_eq {ℓ d w₁ w₂ : Plane2} {c₁ c₂ : ℝ} (h : 0 < c₁ * c₂) :
    bearingOutput ℓ (ℓ - c₁ • d, w₁) = bearingOutput ℓ (ℓ - c₂ • d, w₂) := by
  have hray {c : ℝ} (hc : c ≠ 0) (w : Plane2) :
      bearingOutput ℓ (ℓ - c • d, w) = (c / |c|) • (‖d‖⁻¹ • d) := by
    rw [bearingOutput_apply]; dsimp only
    rw [sub_sub_self, norm_smul, Real.norm_eq_abs, mul_inv, smul_smul, smul_smul]
    congr 1; field_simp [abs_ne_zero.mpr hc]
  rcases mul_pos_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [hray h₁.ne' w₁, hray h₂.ne' w₂, abs_of_pos h₁, abs_of_pos h₂,
      div_self h₁.ne', div_self h₂.ne']
  · rw [hray h₁.ne w₁, hray h₂.ne w₂, abs_of_neg h₁, abs_of_neg h₂, div_neg, div_neg,
      div_self h₁.ne, div_self h₂.ne]

private lemma controlFlow_radialConstInput {ℓ x₀ : Plane2} (σ : ℝ) {s₁ s : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ ≤ s) (ξ : Plane2) :
    cFlow[radialConstInput ℓ x₀ σ, s, s₁, ξ] = ξ + ((s - s₁) * σ) • (ℓ - x₀) := by
  have hu : Continuous (radialConstInput ℓ x₀ σ) := by
    unfold radialConstInput; exact continuous_const
  rw [controlFlow_bearingDyn_eq (pci_univ hu) hs₁ hs₁₂ ξ]
  simp only [radialConstInput_apply, intervalIntegral.integral_const, smul_smul]

/-- Proposition 5.1(1a) (`prop:ex_per`): `radialConstInput ℓ x₀ σ` is not universal. -/
theorem not_isUniversalInput_radialConstInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) (σ : ℝ) :
    ¬ IsUniversalInput bearingDyn (bearingOutput ℓ) (radialConstInput ℓ x₀ σ) := by
  rintro ⟨t, _, huniv⟩
  let d := ℓ - x₀; have hd : d ≠ 0 := sub_ne_zero.mpr hℓ.symm
  let M := |σ| * t + 1; let ξ₁ := ℓ - M • d; let ξ₂ := ℓ - (M + 1) • d
  have hne : ξ₁ ≠ ξ₂ := fun heq ↦ hd <| by
    ext i; have hi := congr_arg (fun v : Plane2 ↦ v i) heq
    simp only [ξ₁, ξ₂, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
    linarith
  obtain ⟨s, hs, hdiff⟩ := huniv ξ₁ ξ₂ hne; apply hdiff
  have hc₁ : 0 < M - s * σ := by
    have hle : s * σ ≤ |σ| * t := (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_nonneg hs.1, mul_comm]
      exact mul_le_mul_of_nonneg_left hs.2 (abs_nonneg σ)
    dsimp [M]; linarith
  have hf₁ : cFlow[radialConstInput ℓ x₀ σ, s, 0, ξ₁] = ℓ - (M - s * σ) • d := by
    rw [controlFlow_radialConstInput σ le_rfl hs.1 ξ₁, sub_zero]; ext i; simp [ξ₁, d]; ring
  have hf₂ : cFlow[radialConstInput ℓ x₀ σ, s, 0, ξ₂] = ℓ - (M + 1 - s * σ) • d := by
    rw [controlFlow_radialConstInput σ le_rfl hs.1 ξ₂, sub_zero]; ext i; simp [ξ₂, d]; ring
  rw [hf₁, hf₂]; exact bearingOutput_ray_eq (mul_pos hc₁ (by linarith))

/-- Proposition 5.1(1b) (`prop:ex_per`): `radialConstInput ℓ x₀ σ` is not weakly persistent. -/
theorem not_isWeaklyPersistentAt_radialConstInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) (σ : ℝ) :
    ¬ IsWeaklyPersistentAt bearingDyn (bearingOutput ℓ) (radialConstInput ℓ x₀ σ) x₀ := by
  rintro ⟨T, hT, hpers⟩
  let d := ℓ - x₀; have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hℓ.symm)
  let t := if σ ≤ 0 then T else T + 2 / σ
  have ht : T ≤ t := by
    dsimp [t]; split_ifs with hσ; · exact le_rfl
    · linarith [div_pos zero_lt_two (lt_of_not_ge hσ)]
  obtain ⟨R, hR, κ, hκ, hbound⟩ := hpers t ht
  let δ := if σ ≤ 0 then R / (2 * ‖d‖) else -(R / (2 * ‖d‖))
  have hδ_abs : |δ| = R / (2 * ‖d‖) := by
    dsimp [δ]; split_ifs <;> simp [abs_of_pos (by positivity : 0 < R / (2 * ‖d‖))]
  let c := rTraj[radialConstInput ℓ x₀ σ, x₀, t - T]; let ξ := c - δ • d
  have hξ_mem : ξ ∈ closedBall c R := by
    rw [mem_closedBall_iff_norm, show ξ - c = -(δ • d) by dsimp [ξ]; abel, norm_neg, norm_smul,
      Real.norm_eq_abs, hδ_abs]
    linarith [show R / (2 * ‖d‖) * ‖d‖ = R / 2 by field_simp [hd_pos.ne']]
  have hpos : 0 < κ ‖c - ξ‖ := hκ.pos <| by
    rw [show c - ξ = δ • d by dsimp [ξ]; abel, norm_smul, Real.norm_eq_abs, hδ_abs]; positivity
  have hc_eq : c = x₀ + ((t - T) * σ) • d := by
    simpa [c, refTraj_def] using controlFlow_radialConstInput σ le_rfl (sub_nonneg.mpr ht) x₀
  have herr : cErr[bearingOutput ℓ, radialConstInput ℓ x₀ σ, t - T, t, c, ξ] = 0 := by
    rw [cumOutputError_def]
    have hcongr : EqOn (fun s ↦ ‖bearingOutput ℓ (cFlow[radialConstInput ℓ x₀ σ, s, t - T, c],
          radialConstInput ℓ x₀ σ s) -
        bearingOutput ℓ (cFlow[radialConstInput ℓ x₀ σ, s, t - T, ξ],
          radialConstInput ℓ x₀ σ s)‖ ^ 2) (fun _ ↦ 0) (uIcc (t - T) t) := by
      intro s hs; rw [uIcc_of_le (sub_le_self t hT.le)] at hs
      have hf₁ : cFlow[radialConstInput ℓ x₀ σ, s, t - T, c] = ℓ - (1 - s * σ) • d := by
        rw [controlFlow_radialConstInput σ (sub_nonneg.mpr ht) hs.1 c, hc_eq]
        ext i; simp [d]; ring
      have hf₂ : cFlow[radialConstInput ℓ x₀ σ, s, t - T, ξ] = ℓ - (1 + δ - s * σ) • d := by
        rw [controlFlow_radialConstInput σ (sub_nonneg.mpr ht) hs.1 ξ]
        ext i; simp [ξ, hc_eq, d]; ring
      have hmul : 0 < (1 - s * σ) * (1 + δ - s * σ) := by
        rcases le_or_gt σ 0 with hσ | hσ
        · have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
          have hδ_pos : 0 < δ := by simp only [δ, hσ, ↓reduceIte]; positivity
          have hc₁ : 0 < 1 - s * σ := by linarith [mul_nonpos_of_nonneg_of_nonpos hs0 hσ]
          exact mul_pos hc₁ (by linarith)
        · have hlt := hs.1; simp only [t, hσ.not_ge, ↓reduceIte] at hlt
          have h2 := mul_le_mul_of_nonneg_right (by linarith : 2 / σ ≤ s) hσ.le
          rw [div_mul_cancel₀ 2 hσ.ne'] at h2
          have hδ_neg : δ < 0 := by
            simp only [δ, hσ.not_ge, ↓reduceIte]; exact neg_neg_of_pos (by positivity)
          exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      dsimp only; rw [hf₁, hf₂, bearingOutput_ray_eq hmul, sub_self, norm_zero]; ring
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith [hbound c (mem_closedBall_self hR.le) ξ hξ_mem]

/-- Remark 5.2 (nonempty `U`): bearing-only localization is never uniformly observable. -/
theorem not_isUniformlyObservable_bearingDyn_of_nonempty {U : Set Plane2} (hU : U.Nonempty)
    (ℓ : Plane2) : ¬ IsUniformlyObservable bearingDyn (bearingOutput ℓ) U := by
  obtain ⟨w₀, hw₀⟩ := hU; intro hunif
  by_cases hw : w₀ = 0
  · subst hw; let x₀ : Plane2 := ℓ + !₂[1, 0]
    have hx₀ : x₀ ≠ ℓ := fun h ↦ by
      have : (x₀ - ℓ) 0 = 0 := by rw [h, sub_self, PiLp.zero_apply]
      simp [x₀] at this
    have heq : radialConstInput ℓ x₀ 0 = fun _ ↦ 0 := funext fun _ ↦ by simp
    exact not_isUniversalInput_radialConstInput hx₀ 0
      (hunif _ (heq ▸ isPiecewiseContinuousInput_const hw₀))
  · let x₀ : Plane2 := ℓ - w₀
    have hx₀ : x₀ ≠ ℓ := fun h ↦ hw (sub_eq_zero.mp (by simpa [x₀] using congr_arg (ℓ - ·) h))
    have heq : radialConstInput ℓ x₀ 1 = fun _ ↦ w₀ := funext fun _ ↦ by simp [x₀]
    exact not_isUniversalInput_radialConstInput hx₀ 1
      (hunif _ (heq ▸ isPiecewiseContinuousInput_const hw₀))

/-- Remark 5.2 (`U = univ`): bearing-only localization is not uniformly observable on `ℝ²`. -/
theorem not_isUniformlyObservable_bearingDyn (ℓ : Plane2) :
    ¬ IsUniformlyObservable bearingDyn (bearingOutput ℓ) univ :=
  not_isUniformlyObservable_bearingDyn_of_nonempty univ_nonempty ℓ

private lemma continuous_circularInput (ℓ x₀ : Plane2) (ω : ℝ) :
    Continuous (circularInput ℓ x₀ ω) := by refine continuous_vec2 ?_ ?_ <;> fun_prop

private lemma norm_circularInput (ℓ x₀ : Plane2) (ω s : ℝ) :
    ‖circularInput ℓ x₀ ω s‖ = |ω| * ‖ℓ - x₀‖ := by
  have hsq : ‖circularInput ℓ x₀ ω s‖ ^ 2 = (|ω| * ‖ℓ - x₀‖) ^ 2 := by
    rw [norm_sq_plane2, circularInput_apply, vec2_zero, vec2_one]
    linear_combination (ω * ‖ℓ - x₀‖) ^ 2 * Real.sin_sq_add_cos_sq (ω * s + bearingAngle ℓ x₀) -
      ‖ℓ - x₀‖ ^ 2 * sq_abs ω
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Closed-form circular reference trajectory (`eq:ex_state_circ`, `(J.2)`). -/
theorem refTraj_circularInput (ℓ x₀ : Plane2) (ω : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    rTraj[circularInput ℓ x₀ ω, x₀, s] =
      ℓ + !₂[‖ℓ - x₀‖ * Real.cos (ω * s + bearingAngle ℓ x₀),
        ‖ℓ - x₀‖ * Real.sin (ω * s + bearingAngle ℓ x₀)] := by
  let r₀ := ‖ℓ - x₀‖; let ψ₀ := bearingAngle ℓ x₀
  let G : ℝ → Plane2 := fun τ ↦ !₂[r₀ * Real.cos (ω * τ + ψ₀), r₀ * Real.sin (ω * τ + ψ₀)]
  have hG : ∀ τ, HasDerivAt G (circularInput ℓ x₀ ω τ) τ := fun τ ↦ by
    have hθ : HasDerivAt (fun z ↦ ω * z + ψ₀) ω τ := by
      simpa using ((hasDerivAt_id τ).const_mul ω).add_const ψ₀
    exact hasDerivAt_vec2 ((hθ.cos.const_mul r₀).congr_deriv (by ring))
      ((hθ.sin.const_mul r₀).congr_deriv (by ring))
  rw [refTraj_of_hasDerivAt hs (continuous_circularInput ℓ x₀ ω) hG x₀]
  obtain ⟨hc, hsn⟩ := cos_sin_bearingAngle ℓ x₀
  have hG0 : G 0 = x₀ - ℓ := by
    ext i; fin_cases i <;> [simpa [G, r₀, ψ₀] using hc; simpa [G, r₀, ψ₀] using hsn]
  rw [hG0]; abel

private lemma norm_refTraj_circularInput_sub (ℓ x₀ : Plane2) (ω : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ‖rTraj[circularInput ℓ x₀ ω, x₀, s] - ℓ‖ = ‖ℓ - x₀‖ := by
  rw [refTraj_circularInput ℓ x₀ ω hs, add_sub_cancel_left]
  have hsq : ‖(!₂[‖ℓ - x₀‖ * Real.cos (ω * s + bearingAngle ℓ x₀),
      ‖ℓ - x₀‖ * Real.sin (ω * s + bearingAngle ℓ x₀)] : Plane2)‖ ^ 2 = ‖ℓ - x₀‖ ^ 2 := by
    rw [norm_sq_plane2, vec2_zero, vec2_one]
    linear_combination ‖ℓ - x₀‖ ^ 2 * Real.cos_sq_add_sin_sq (ω * s + bearingAngle ℓ x₀)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma abs_osc_le {A B M θ : ℝ} (hM : 0 ≤ M) (hAB : A ^ 2 + B ^ 2 = M ^ 2) :
    |A * Real.cos θ + B * Real.sin θ| ≤ M := by
  have hid : (A * Real.cos θ + B * Real.sin θ) ^ 2 + (A * Real.sin θ - B * Real.cos θ) ^ 2 =
      (A ^ 2 + B ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
  rw [hAB, Real.cos_sq_add_sin_sq, mul_one] at hid
  have hle : (A * Real.cos θ + B * Real.sin θ) ^ 2 ≤ M ^ 2 := by
    linarith [sq_nonneg (A * Real.sin θ - B * Real.cos θ)]
  exact abs_le.mpr (abs_le_of_sq_le_sq' hle hM)

/-- Exact eigenvalue sandwich `(1 / (2 r₀²)) (T ∓ |sin(ω T)| / ω) ‖v‖²` for the observability
Gramian quadratic form along `circularInput ℓ x₀ ω` (Appendix J, item 2). -/
theorem inner_obsGramian_circularInput_bounds {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) {ω T t : ℝ}
    (hω : 0 < ω) (hT : 0 < T) (ht : T ≤ t) (v : Plane2) :
    let r₀ := ‖ℓ - x₀‖
    let g := ⟪oGram[bearingOutput ℓ, circularInput ℓ x₀ ω, t, T,
      rTraj[circularInput ℓ x₀ ω, x₀, t - T]] v, v⟫_ℝ
    (1 / (2 * r₀ ^ 2)) * (T - |Real.sin (ω * T)| / ω) * ‖v‖ ^ 2 ≤ g ∧
    g ≤ (1 / (2 * r₀ ^ 2)) * (T + |Real.sin (ω * T)| / ω) * ‖v‖ ^ 2 := by
  intro r₀ g; have hr₀ : 0 < r₀ := norm_sub_pos_iff.mpr hℓ.symm
  let ψ₀ := bearingAngle ℓ x₀; let a := v 1; let b := v 0
  have hg_eq : g = (1 / r₀ ^ 2) * ∫ s in (t - T)..t,
      (a * Real.cos (ω * s + ψ₀) - b * Real.sin (ω * s + ψ₀)) ^ 2 := by
    have hpos : ∀ s ∈ Icc (t - T) t, 0 < ‖rTraj[circularInput ℓ x₀ ω, x₀, s] - ℓ‖ := fun s hs ↦ by
      rw [norm_refTraj_circularInput_sub ℓ x₀ ω ((sub_nonneg.mpr ht).trans hs.1)]; exact hr₀
    dsimp [g]; rw [inner_obsGramian_refTraj_eq (continuous_circularInput ℓ x₀ ω) hT ht hpos v,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sub_le_self t hT.le)] at hs
    have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
    rw [norm_refTraj_circularInput_sub ℓ x₀ ω hs0, refTraj_circularInput ℓ x₀ ω hs0,
      add_sub_cancel_left, vec2_zero, vec2_one]; dsimp [r₀, ψ₀, a, b]; field_simp [hr₀.ne']
  let F : ℝ → ℝ := fun s ↦ ((a ^ 2 + b ^ 2) / 2) * s +
    ((a ^ 2 - b ^ 2) / (4 * ω)) * Real.sin (2 * (ω * s + ψ₀)) +
    (a * b / (2 * ω)) * Real.cos (2 * (ω * s + ψ₀))
  have hF_deriv : ∀ s ∈ uIcc (t - T) t,
      HasDerivAt F ((a * Real.cos (ω * s + ψ₀) - b * Real.sin (ω * s + ψ₀)) ^ 2) s := by
    intro s _
    have h2θ : HasDerivAt (fun z ↦ 2 * (ω * z + ψ₀)) (2 * ω) s :=
      ((((hasDerivAt_id s).const_mul ω).add_const ψ₀).const_mul 2).congr_deriv (by ring)
    refine ((((hasDerivAt_id s).const_mul ((a ^ 2 + b ^ 2) / 2)).add
      (h2θ.sin.const_mul ((a ^ 2 - b ^ 2) / (4 * ω)))).add
      (h2θ.cos.const_mul (a * b / (2 * ω)))).congr_deriv ?_
    rw [Real.sin_two_mul, Real.cos_two_mul', show a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) *
      (Real.cos (ω * s + ψ₀) ^ 2 + Real.sin (ω * s + ψ₀) ^ 2) by
      rw [Real.cos_sq_add_sin_sq, mul_one]]
    field_simp [hω.ne']; ring
  have hint_val := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  let φ := 2 * (ω * (t - T) + ψ₀) + ω * T
  have hφ₁ : 2 * (ω * t + ψ₀) = φ + ω * T := by dsimp [φ]; ring
  have hφ₂ : 2 * (ω * (t - T) + ψ₀) = φ - ω * T := by dsimp [φ]; ring
  have hsin_diff : Real.sin (2 * (ω * t + ψ₀)) - Real.sin (2 * (ω * (t - T) + ψ₀)) =
      2 * Real.cos φ * Real.sin (ω * T) := by rw [hφ₁, hφ₂, Real.sin_add, Real.sin_sub]; ring
  have hcos_diff : Real.cos (2 * (ω * t + ψ₀)) - Real.cos (2 * (ω * (t - T) + ψ₀)) =
      -2 * Real.sin φ * Real.sin (ω * T) := by rw [hφ₁, hφ₂, Real.cos_add, Real.cos_sub]; ring
  let osc := (a ^ 2 - b ^ 2) * Real.cos φ + (-2 * a * b) * Real.sin φ
  have hv_sq : a ^ 2 + b ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_plane2]; dsimp [a, b]; ring
  have hosc_abs : |osc| ≤ ‖v‖ ^ 2 := abs_osc_le (sq_nonneg ‖v‖) (by rw [← hv_sq]; ring)
  have hF_sub : F t - F (t - T) = (‖v‖ ^ 2 / 2) * T + (Real.sin (ω * T) / (2 * ω)) * osc := by
    have hlin : F t - F (t - T) = ((a ^ 2 + b ^ 2) / 2) * T +
        ((a ^ 2 - b ^ 2) / (4 * ω)) *
          (Real.sin (2 * (ω * t + ψ₀)) - Real.sin (2 * (ω * (t - T) + ψ₀))) +
        (a * b / (2 * ω)) *
          (Real.cos (2 * (ω * t + ψ₀)) - Real.cos (2 * (ω * (t - T) + ψ₀))) := by dsimp [F]; ring
    rw [hlin, hv_sq, hsin_diff, hcos_diff]; dsimp [osc]; field_simp [hω.ne']; ring
  have hterm_abs : |(Real.sin (ω * T) / (2 * ω)) * osc| ≤
      (|Real.sin (ω * T)| / (2 * ω)) * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * ω)]
    exact mul_le_mul_of_nonneg_left hosc_abs (by positivity)
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hterm_abs
  rw [hg_eq, hint_val, hF_sub]; constructor
  · rw [show (1 / (2 * r₀ ^ 2)) * (T - |Real.sin (ω * T)| / ω) * ‖v‖ ^ 2 =
      (1 / r₀ ^ 2) * ((‖v‖ ^ 2 / 2) * T - (|Real.sin (ω * T)| / (2 * ω)) * ‖v‖ ^ 2) by
      field_simp [hr₀.ne', hω.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [show (1 / (2 * r₀ ^ 2)) * (T + |Real.sin (ω * T)| / ω) * ‖v‖ ^ 2 =
      (1 / r₀ ^ 2) * ((‖v‖ ^ 2 / 2) * T + (|Real.sin (ω * T)| / (2 * ω)) * ‖v‖ ^ 2) by
      field_simp [hr₀.ne', hω.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Proposition 5.1(2) with explicit horizon `T > 0` and finite sensitivity (`prop:ex_per`). -/
theorem isWeaklyRegularlyPersistentWithFiniteSensitivityAt_circularInput {ℓ x₀ : Plane2}
    (hℓ : x₀ ≠ ℓ) {ω T : ℝ} (hω : 0 < ω) (hT : 0 < T) :
    IsWeaklyRegularlyPersistentWithFiniteSensitivityAt bearingDyn (bearingOutput ℓ)
      (circularInput ℓ x₀ ω) x₀ T := by
  let r₀ := ‖ℓ - x₀‖; have hr₀ : 0 < r₀ := norm_sub_pos_iff.mpr hℓ.symm
  let U := closedBall (0 : Plane2) (|ω| * r₀)
  have hu : IsPiecewiseContinuousInput (circularInput ℓ x₀ ω) U :=
    .of_continuousOn (continuous_circularInput ℓ x₀ ω).continuousOn fun s _ ↦ by
      rw [mem_closedBall_zero_iff, norm_circularInput]
  have hreg : IsRegularlyBoundedAt bearingDyn (circularInput ℓ x₀ ω) x₀ T := by
    refine ⟨1, one_pos, ‖ℓ‖ + r₀ + 2, by positivity, fun t ht s hs ξ hξ ↦ ?_⟩
    have hdiff := cFlow_sub_refTraj hu ht hs x₀ ξ
    have h2 := norm_add_le (rTraj[circularInput ℓ x₀ ω, x₀, s] - ℓ) ℓ
    rw [sub_add_cancel,
      norm_refTraj_circularInput_sub ℓ x₀ ω ((sub_nonneg.mpr ht).trans hs.1)] at h2
    linarith [norm_le_norm_add_norm_sub' cFlow[circularInput ℓ x₀ ω, s, t - T, ξ]
      rTraj[circularInput ℓ x₀ ω, x₀, s], hdiff ▸ mem_closedBall_iff_norm.mp hξ]
  have hsin : |Real.sin (ω * T)| < ω * T := by
    simpa [abs_of_pos (mul_pos hω hT)] using Real.abs_sin_lt_abs (mul_pos hω hT).ne'
  have hgram_sm : ∃ μ' > 0, ∀ t ≥ T, ∀ v : Plane2, μ' * ‖v‖ ^ 2 ≤
      ⟪oGram[bearingOutputSmooth ℓ (r₀ / 4), circularInput ℓ x₀ ω, t, T,
        rTraj[circularInput ℓ x₀ ω, x₀, t - T]] v, v⟫_ℝ := by
    refine ⟨(1 / (2 * r₀ ^ 2)) * (T - |Real.sin (ω * T)| / ω),
      mul_pos (by positivity) (sub_pos.mpr ((div_lt_iff₀ hω).mpr (by linarith))), fun t ht v ↦ ?_⟩
    have hsep : ∀ s ∈ Icc (t - T) t, r₀ / 4 <
        ‖cFlow[circularInput ℓ x₀ ω, s, t - T, rTraj[circularInput ℓ x₀ ω, x₀, t - T]] - ℓ‖ := by
      intro s hs; rw [cFlow_refTraj hu ht hs,
        norm_refTraj_circularInput_sub ℓ x₀ ω ((sub_nonneg.mpr ht).trans hs.1)]; linarith
    rw [← obsGramian_bearingOutput_eq_smooth hT.le (by positivity) hsep]
    exact (inner_obsGramian_circularInput_bounds hℓ hω hT ht v).1
  have hh3 : ContDiff ℝ 3 (bearingOutputSmooth ℓ (r₀ / 4)) :=
    (contDiff_bearingOutputSmooth ℓ (r₀ / 4)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨_, R_s, hR_s, κ, hκ, hbound_s⟩ :=
    isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff.mp
      (isWeaklyRegularlyPersistentWithFiniteSensitivityAt_of_obsGramian_lower_bound hT
        contDiff_bearingDyn hh3 (isCompact_closedBall 0 _) hu (hasGlobalControlFlow_bearingDyn hu)
        hreg hgram_sm)
  refine isWeaklyRegularlyPersistentWithFiniteSensitivityAt_iff.mpr
    ⟨hT, min R_s (r₀ / 2), lt_min hR_s (half_pos hr₀), κ, hκ, fun t ht ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hr_traj : ∀ s ∈ Icc (t - T) t, r₀ ≤ ‖rTraj[circularInput ℓ x₀ ω, x₀, s] - ℓ‖ := fun s hs ↦
    (norm_refTraj_circularInput_sub ℓ x₀ ω ((sub_nonneg.mpr ht).trans hs.1)).symm.le
  rw [cumOutputError_bearingOutput_eq_smooth hu hT ht hr₀ hr_traj
    (closedBall_subset_closedBall (min_le_right _ _) hξ₁)
    (closedBall_subset_closedBall (min_le_right _ _) hξ₂)]
  exact hbound_s t ht ξ₁ (closedBall_subset_closedBall (min_le_left _ _) hξ₁) ξ₂
    (closedBall_subset_closedBall (min_le_left _ _) hξ₂)

/-- Proposition 5.1(2) (`prop:ex_per`): `circularInput ℓ x₀ ω` is weakly regularly persistent. -/
theorem isWeaklyRegularlyPersistentAt_circularInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) {ω : ℝ}
    (hω : 0 < ω) :
    IsWeaklyRegularlyPersistentAt bearingDyn (bearingOutput ℓ) (circularInput ℓ x₀ ω) x₀ :=
  (isWeaklyRegularlyPersistentWithFiniteSensitivityAt_circularInput hℓ hω
    one_pos).isWeaklyRegularlyPersistentAt

private lemma continuous_outwardSpiralInput (ℓ x₀ : Plane2) (ω α : ℝ) :
    Continuous (outwardSpiralInput ℓ x₀ ω α) := by
  refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul ?_
  refine continuous_vec2 ?_ ?_ <;> fun_prop

/-- Closed-form outward spiral reference trajectory (`eq:ex_state_spi`, `(J.3)`). -/
theorem refTraj_outwardSpiralInput (ℓ x₀ : Plane2) (ω α : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, s] = ℓ + (‖ℓ - x₀‖ * Real.exp (α * s)) •
      !₂[Real.cos (ω * s + bearingAngle ℓ x₀), Real.sin (ω * s + bearingAngle ℓ x₀)] := by
  let r₀ := ‖ℓ - x₀‖; let ψ₀ := bearingAngle ℓ x₀
  let G : ℝ → Plane2 := fun τ ↦ !₂[r₀ * Real.exp (α * τ) * Real.cos (ω * τ + ψ₀),
    r₀ * Real.exp (α * τ) * Real.sin (ω * τ + ψ₀)]
  have hG : ∀ τ, HasDerivAt G (outwardSpiralInput ℓ x₀ ω α τ) τ := fun τ ↦ by
    have hexp : HasDerivAt (fun z ↦ Real.exp (α * z)) (Real.exp (α * τ) * α) τ := by
      simpa using ((hasDerivAt_id τ).const_mul α).exp
    have hθ : HasDerivAt (fun z ↦ ω * z + ψ₀) ω τ := by
      simpa using ((hasDerivAt_id τ).const_mul ω).add_const ψ₀
    refine (hasDerivAt_vec2 ((hexp.const_mul r₀).mul hθ.cos)
      ((hexp.const_mul r₀).mul hθ.sin)).congr_deriv ?_
    ext i; fin_cases i <;> simp [outwardSpiralInput_apply, r₀, ψ₀] <;> ring
  rw [refTraj_of_hasDerivAt hs (continuous_outwardSpiralInput ℓ x₀ ω α) hG x₀]
  obtain ⟨hc, hsn⟩ := cos_sin_bearingAngle ℓ x₀
  have hG0 : G 0 = x₀ - ℓ := by
    ext i; fin_cases i <;> [simpa [G, r₀, ψ₀] using hc; simpa [G, r₀, ψ₀] using hsn]
  have hGs : G s = (r₀ * Real.exp (α * s)) •
      !₂[Real.cos (ω * s + ψ₀), Real.sin (ω * s + ψ₀)] := by
    ext i; fin_cases i <;> simp [G, r₀, ψ₀, mul_assoc]
  rw [hG0, hGs]; abel

private lemma norm_refTraj_outwardSpiralInput_sub (ℓ x₀ : Plane2) (ω α : ℝ) {s : ℝ}
    (hs : 0 ≤ s) : ‖rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, s] - ℓ‖ =
      ‖ℓ - x₀‖ * Real.exp (α * s) := by
  rw [refTraj_outwardSpiralInput ℓ x₀ ω α hs, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
  have hsq : ‖(!₂[Real.cos (ω * s + bearingAngle ℓ x₀),
      Real.sin (ω * s + bearingAngle ℓ x₀)] : Plane2)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_sq_plane2, vec2_zero, vec2_one, Real.cos_sq_add_sin_sq, one_pow]
  rw [(sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq, mul_one]

private lemma spiral_integrand_eq {r₀ α s c sn a b : ℝ} (hr₀ : r₀ ≠ 0) :
    ((r₀ * Real.exp (α * s) * c * a - r₀ * Real.exp (α * s) * sn * b) ^ 2) /
      (r₀ * Real.exp (α * s)) ^ 4 =
      (Real.exp (-2 * α * s) / r₀ ^ 2) * (c * a - sn * b) ^ 2 := by
  have hexp4 : Real.exp (α * s) ^ 4 = Real.exp (2 * α * s) * Real.exp (α * s) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [mul_pow, hexp4, show Real.exp (-2 * α * s) = (Real.exp (2 * α * s))⁻¹ by
    rw [← Real.exp_neg]; congr 1; ring]
  field_simp [hr₀, (Real.exp_pos (α * s)).ne', (Real.exp_pos (2 * α * s)).ne']

/-- Exact lower bound `(J.7)` (`eq:lower_bound_eigenvalue_spi`, with exact `r(t) = r₀ exp(α t)`
scaling) for the observability Gramian quadratic form along `outwardSpiralInput ℓ x₀ ω α`. -/
theorem inner_obsGramian_outwardSpiralInput_ge {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) {ω α T t : ℝ}
    (hα : 0 < α) (hT : 0 < T) (ht : T ≤ t) (v : Plane2) :
    let r₀ := ‖ℓ - x₀‖; let S := Real.sqrt (α ^ 2 + ω ^ 2)
    (Real.exp (-2 * α * t) / (4 * α * r₀ ^ 2)) *
      ((1 - α / S) * Real.exp (2 * α * T) - (1 + α / S)) * ‖v‖ ^ 2 ≤
      ⟪oGram[bearingOutput ℓ, outwardSpiralInput ℓ x₀ ω α, t, T,
        rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]] v, v⟫_ℝ := by
  intro r₀ S; have hr₀ : 0 < r₀ := norm_sub_pos_iff.mpr hℓ.symm
  have hS2_pos : 0 < α ^ 2 + ω ^ 2 := by positivity
  have hS_sq : S ^ 2 = α ^ 2 + ω ^ 2 := Real.sq_sqrt hS2_pos.le
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hS2_pos
  let ψ₀ := bearingAngle ℓ x₀; let a := v 1; let b := v 0
  have hg_eq : ⟪oGram[bearingOutput ℓ, outwardSpiralInput ℓ x₀ ω α, t, T,
      rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]] v, v⟫_ℝ =
      (1 / r₀ ^ 2) * ∫ s in (t - T)..t,
        Real.exp (-2 * α * s) * (a * Real.cos (ω * s + ψ₀) - b * Real.sin (ω * s + ψ₀)) ^ 2 := by
    rw [inner_obsGramian_refTraj_eq (continuous_outwardSpiralInput ℓ x₀ ω α) hT ht (fun s hs ↦ by
        rw [norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α ((sub_nonneg.mpr ht).trans hs.1)]
        exact mul_pos hr₀ (Real.exp_pos _)) v, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sub_le_self t hT.le)] at hs
    have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
    rw [norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α hs0,
      refTraj_outwardSpiralInput ℓ x₀ ω α hs0, add_sub_cancel_left]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      r₀, ψ₀, a, b]
    rw [spiral_integrand_eq hr₀.ne']; ring
  let p := (a ^ 2 - b ^ 2) / 2; let q := -(a * b)
  let A := (-α * p - ω * q) / (2 * (α ^ 2 + ω ^ 2))
  let B := (ω * p - α * q) / (2 * (α ^ 2 + ω ^ 2))
  let osc : ℝ → ℝ := fun s ↦ A * Real.cos (2 * (ω * s + ψ₀)) + B * Real.sin (2 * (ω * s + ψ₀))
  let H : ℝ → ℝ := fun s ↦ Real.exp (-2 * α * s) * (-‖v‖ ^ 2 / (4 * α) + osc s)
  have hv_sq : a ^ 2 + b ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_plane2]; dsimp [a, b]; ring
  have hH_deriv : ∀ s ∈ uIcc (t - T) t, HasDerivAt H
      (Real.exp (-2 * α * s) *
        (a * Real.cos (ω * s + ψ₀) - b * Real.sin (ω * s + ψ₀)) ^ 2) s := by
    intro s _
    have hexp : HasDerivAt (fun z ↦ Real.exp (-2 * α * z))
        (Real.exp (-2 * α * s) * (-2 * α)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2 * α)).exp
    have h2θ : HasDerivAt (fun z ↦ 2 * (ω * z + ψ₀)) (2 * ω) s :=
      ((((hasDerivAt_id s).const_mul ω).add_const ψ₀).const_mul 2).congr_deriv (by ring)
    refine (hexp.mul ((hasDerivAt_const s (-‖v‖ ^ 2 / (4 * α))).add
      ((h2θ.cos.const_mul A).add (h2θ.sin.const_mul B)))).congr_deriv ?_
    dsimp [osc, A, B, p, q]
    rw [← hv_sq, Real.sin_two_mul, Real.cos_two_mul', show a ^ 2 + b ^ 2 = (a ^ 2 + b ^ 2) *
      (Real.cos (ω * s + ψ₀) ^ 2 + Real.sin (ω * s + ψ₀) ^ 2) by
      rw [Real.cos_sq_add_sin_sq, mul_one]]
    field_simp [hα.ne', hS2_pos.ne']; ring
  have hint_val := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  have hosc_bound : ∀ s, |osc s| ≤ ‖v‖ ^ 2 / (4 * S) := fun s ↦ abs_osc_le (by positivity) (by
    rw [div_pow (‖v‖ ^ 2) (4 * S), mul_pow, hS_sq, ← hv_sq]
    dsimp [A, B, p, q]; field_simp [hS2_pos.ne']; ring)
  have h1 := mul_le_mul_of_nonneg_left (abs_le.mp (hosc_bound t)).1 (Real.exp_nonneg (-2 * α * t))
  have h2 := mul_le_mul_of_nonneg_left (abs_le.mp (hosc_bound (t - T))).2
    (Real.exp_nonneg (-2 * α * (t - T)))
  have hH_ge : (Real.exp (-2 * α * t) / (4 * α)) *
      ((1 - α / S) * Real.exp (2 * α * T) - (1 + α / S)) * ‖v‖ ^ 2 ≤ H t - H (t - T) := by
    have hrew : Real.exp (-2 * α * t) * (-‖v‖ ^ 2 / (4 * α) + -(‖v‖ ^ 2 / (4 * S))) -
        Real.exp (-2 * α * (t - T)) * (-‖v‖ ^ 2 / (4 * α) + ‖v‖ ^ 2 / (4 * S)) =
        (Real.exp (-2 * α * t) / (4 * α)) *
          ((1 - α / S) * Real.exp (2 * α * T) - (1 + α / S)) * ‖v‖ ^ 2 := by
      rw [show Real.exp (-2 * α * (t - T)) = Real.exp (-2 * α * t) * Real.exp (2 * α * T) by
        rw [← Real.exp_add]; congr 1; ring]
      field_simp [hα.ne', hS_pos.ne']; ring
    dsimp [H]; linarith
  rw [hg_eq, hint_val, show (Real.exp (-2 * α * t) / (4 * α * r₀ ^ 2)) *
      ((1 - α / S) * Real.exp (2 * α * T) - (1 + α / S)) * ‖v‖ ^ 2 =
      (1 / r₀ ^ 2) * ((Real.exp (-2 * α * t) / (4 * α)) *
        ((1 - α / S) * Real.exp (2 * α * T) - (1 + α / S)) * ‖v‖ ^ 2) by
    field_simp [hr₀.ne', hα.ne']]
  exact mul_le_mul_of_nonneg_left hH_ge (by positivity)

/-- Proposition 5.1(3a) with finite sensitivity (`prop:ex_per`): `outwardSpiralInput ℓ x₀ ω α` is
weakly persistent with finite sensitivity at `x₀`. -/
theorem isWeaklyPersistentWithFiniteSensitivityAt_outwardSpiralInput {ℓ x₀ : Plane2}
    (hℓ : x₀ ≠ ℓ) {ω α : ℝ} (hω : 0 < ω) (hα : 0 < α) :
    IsWeaklyPersistentWithFiniteSensitivityAt bearingDyn (bearingOutput ℓ)
      (outwardSpiralInput ℓ x₀ ω α) x₀ := by
  let r₀ := ‖ℓ - x₀‖; have hr₀ : 0 < r₀ := norm_sub_pos_iff.mpr hℓ.symm
  let S := Real.sqrt (α ^ 2 + ω ^ 2)
  have hα_lt_S : α < S := by
    rw [← Real.sqrt_sq hα.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg α) (by linarith [sq_pos_of_pos hω])
  have hS_pos : 0 < S := hα.trans hα_lt_S
  have hratio_gt_one : 1 < (S + α) / (S - α) :=
    (one_lt_div (sub_pos.mpr hα_lt_S)).mpr (by linarith)
  have hlog_pos : 0 < Real.log ((S + α) / (S - α)) := Real.log_pos hratio_gt_one
  let T := (1 / (2 * α)) * Real.log ((S + α) / (S - α)) + 1; have hT : 0 < T := by positivity
  have hu := pci_univ (continuous_outwardSpiralInput ℓ x₀ ω α)
  have hgram_sm : ∃ T' > 0, ∀ t ≥ T', ∀ v : Plane2, v ≠ 0 →
      0 < ⟪oGram[bearingOutputSmooth ℓ (r₀ / 4), outwardSpiralInput ℓ x₀ ω α, t, T',
        rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T']] v, v⟫_ℝ := by
    refine ⟨T, hT, fun t ht v hv ↦ ?_⟩
    have hsep : ∀ s ∈ Icc (t - T) t, r₀ / 4 <
        ‖cFlow[outwardSpiralInput ℓ x₀ ω α, s, t - T,
          rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]] - ℓ‖ := by
      intro s hs; have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
      rw [cFlow_refTraj hu ht hs, norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α hs0]
      linarith [le_mul_of_one_le_right hr₀.le (Real.one_le_exp (mul_nonneg hα.le hs0))]
    rw [← obsGramian_bearingOutput_eq_smooth hT.le (by positivity) hsep]
    have h2αT : Real.log ((S + α) / (S - α)) < 2 * α * T := by
      have : 2 * α * T = Real.log ((S + α) / (S - α)) + 2 * α := by
        dsimp [T]; field_simp [hα.ne']
      linarith
    have hexp_gt : (S + α) / (S - α) < Real.exp (2 * α * T) := by
      simpa [Real.exp_log (zero_lt_one.trans hratio_gt_one)] using Real.exp_lt_exp.mpr h2αT
    have h1 : 0 < S - α := sub_pos.mpr hα_lt_S
    have h2 := mul_lt_mul_of_pos_left hexp_gt (div_pos h1 hS_pos)
    rw [show ((S - α) / S) * ((S + α) / (S - α)) = 1 + α / S by field_simp [h1.ne', hS_pos.ne'],
      show (S - α) / S = 1 - α / S by field_simp [hS_pos.ne']] at h2
    exact (mul_pos (mul_pos (by positivity) (by linarith))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
      (inner_obsGramian_outwardSpiralInput_ge hℓ hα hT ht v)
  have hh2 : ContDiff ℝ 2 (bearingOutputSmooth ℓ (r₀ / 4)) :=
    (contDiff_bearingOutputSmooth ℓ (r₀ / 4)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨T', hT', hpers_sm⟩ :=
    isWeaklyPersistentWithFiniteSensitivityAt_of_obsGramian_pos contDiff_bearingDyn hh2 hu
      (hasGlobalControlFlow_bearingDyn hu) hgram_sm
  refine ⟨T', hT', fun t ht ↦ ?_⟩
  obtain ⟨R_t, hR_t, κ_t, hκ_t, hbound_t⟩ := hpers_sm t ht
  refine ⟨min R_t (r₀ / 2), lt_min hR_t (half_pos hr₀), κ_t, hκ_t, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  have hr_traj : ∀ s ∈ Icc (t - T') t,
      r₀ ≤ ‖rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, s] - ℓ‖ := fun s hs ↦ by
    have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs.1
    rw [norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α hs0]
    exact le_mul_of_one_le_right hr₀.le (Real.one_le_exp (mul_nonneg hα.le hs0))
  rw [cumOutputError_bearingOutput_eq_smooth hu hT' ht hr₀ hr_traj
    (closedBall_subset_closedBall (min_le_right _ _) hξ₁)
    (closedBall_subset_closedBall (min_le_right _ _) hξ₂)]
  exact hbound_t ξ₁ (closedBall_subset_closedBall (min_le_left _ _) hξ₁) ξ₂
    (closedBall_subset_closedBall (min_le_left _ _) hξ₂)

/-- Proposition 5.1(3a) (`prop:ex_per`): `outwardSpiralInput ℓ x₀ ω α` is weakly persistent. -/
theorem isWeaklyPersistentAt_outwardSpiralInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) {ω α : ℝ}
    (hω : 0 < ω) (hα : 0 < α) :
    IsWeaklyPersistentAt bearingDyn (bearingOutput ℓ) (outwardSpiralInput ℓ x₀ ω α) x₀ :=
  (isWeaklyPersistentWithFiniteSensitivityAt_outwardSpiralInput hℓ hω hα).isWeaklyPersistentAt

/-- Proposition 5.1(3b) (`prop:ex_per`): for `x₀ ≠ ℓ`, `0 < α`, and EVERY `T > 0`, the operator
norm of `obsGramian` along `outwardSpiralInput ℓ x₀ ω α` tends to `0` as `t → +∞`. -/
theorem tendsto_norm_obsGramian_outwardSpiralInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ) (ω : ℝ)
    {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    Tendsto (fun t ↦ ‖oGram[bearingOutput ℓ, outwardSpiralInput ℓ x₀ ω α, t, T,
      rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]]‖) atTop (𝓝 0) := by
  let r₀ := ‖ℓ - x₀‖; have hr₀ : 0 < r₀ := norm_sub_pos_iff.mpr hℓ.symm
  have hu := pci_univ (continuous_outwardSpiralInput ℓ x₀ ω α)
  have hdec : Tendsto (fun t ↦ (T / r₀ ^ 2) * Real.exp (-2 * α * (t - T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-2 * α) * t + 2 * α * T) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by linarith)).atBot_add tendsto_const_nhds
    have hexp : Tendsto (fun t ↦ Real.exp (-2 * α * (t - T))) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hlin).congr fun t ↦ by
        simp only [Function.comp_apply]; congr 1; ring
    simpa only [mul_zero] using hexp.const_mul (T / r₀ ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdec
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  rw [obsGramian_def]; have hs₁₂ : t - T ≤ t := sub_le_self t hT.le
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-2 * α * (t - T)) / r₀ ^ 2) fun s hs ↦ ?_).trans_eq
    (by rw [sub_sub_cancel, abs_of_pos hT]; ring)
  rw [uIoc_of_le hs₁₂] at hs; have hs_Icc : s ∈ Icc (t - T) t := ⟨hs.1.le, hs.2⟩
  have hs0 : 0 ≤ s := (sub_nonneg.mpr ht).trans hs_Icc.1
  let S_op := outputSens bearingDyn (bearingOutput ℓ) (outwardSpiralInput ℓ x₀ ω α) s (t - T)
    rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]
  have hS_norm : ‖S_op‖ ≤ Real.exp (-α * (t - T)) / r₀ := by
    refine S_op.opNorm_le_bound (by positivity) fun v ↦ le_of_sq_le_sq ?_ (by positivity)
    have hx_ne : rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, s] ≠ ℓ := fun heq ↦ by
      have := norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α hs0
      rw [heq, sub_self, norm_zero] at this; exact (mul_pos hr₀ (Real.exp_pos _)).ne this
    dsimp [S_op]
    rw [outputSens_apply, flowDeriv_bearingDyn_eq hu (sub_nonneg.mpr ht) hs_Icc.1,
      ContinuousLinearMap.id_apply, cFlow_refTraj hu ht hs_Icc,
      norm_sq_outputJac_bearingOutput hx_ne, norm_sub_rev ℓ,
      norm_refTraj_outwardSpiralInput_sub ℓ x₀ ω α hs0,
      refTraj_outwardSpiralInput ℓ x₀ ω α hs0, add_sub_cancel_left]
    simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, r₀]
    let θ := ω * s + bearingAngle ℓ x₀
    have habs := abs_osc_le (norm_nonneg v) (A := v 1) (B := -v 0) (θ := θ)
      (by rw [norm_sq_plane2]; ring)
    have hcs : (Real.cos θ * v 1 - Real.sin θ * v 0) ^ 2 ≤ ‖v‖ ^ 2 := by
      simpa [sub_eq_add_neg, mul_comm] using
        sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg (norm_nonneg v)).symm)
    have hexp_le : Real.exp (-2 * α * s) ≤ Real.exp (-2 * α * (t - T)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs_Icc.1 hα.le])
    have hrhs : (Real.exp (-α * (t - T)) / r₀ * ‖v‖) ^ 2 =
        (Real.exp (-2 * α * (t - T)) / r₀ ^ 2) * ‖v‖ ^ 2 := by
      rw [mul_pow, div_pow, ← Real.exp_nat_mul]; congr 3; ring
    rw [spiral_integrand_eq hr₀.ne', hrhs]
    exact mul_le_mul (div_le_div_of_nonneg_right hexp_le (sq_nonneg r₀)) hcs
      (sq_nonneg _) (by positivity)
  calc
    ‖S_op.adjoint.comp S_op‖ ≤ ‖S_op.adjoint‖ * ‖S_op‖ := S_op.adjoint.opNorm_comp_le S_op
    _ = ‖S_op‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
    _ ≤ (Real.exp (-α * (t - T)) / r₀) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hS_norm 2
    _ = Real.exp (-2 * α * (t - T)) / r₀ ^ 2 := by rw [div_pow, ← Real.exp_nat_mul]; congr 2; ring

/-- Remark 5.2 consequence: `outwardSpiralInput ℓ x₀ ω α` admits NO horizon `T > 0` and uniform
lower bound `μ > 0` on the observability Gramian quadratic form. -/
theorem not_exists_obsGramian_lower_bound_outwardSpiralInput {ℓ x₀ : Plane2} (hℓ : x₀ ≠ ℓ)
    (ω : ℝ) {α : ℝ} (hα : 0 < α) :
    ¬ ∃ T > 0, ∃ μ > 0, ∀ t ≥ T, ∀ v : Plane2, μ * ‖v‖ ^ 2 ≤
      ⟪oGram[bearingOutput ℓ, outwardSpiralInput ℓ x₀ ω α, t, T,
        rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]] v, v⟫_ℝ := by
  rintro ⟨T, hT, μ, hμ, hlow⟩
  have htend := tendsto_norm_obsGramian_outwardSpiralInput hℓ ω hα hT
  obtain ⟨t, ht_lt, ht⟩ :=
    ((Metric.tendsto_nhds.mp htend μ hμ).and (eventually_ge_atTop T)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht_lt
  let C := oGram[bearingOutput ℓ, outwardSpiralInput ℓ x₀ ω α, t, T,
    rTraj[outwardSpiralInput ℓ x₀ ω α, x₀, t - T]]
  have hv_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1 := hlow t ht e₀; rw [hv_norm, one_pow, mul_one] at h1
  have h2 : ⟪C e₀, e₀⟫_ℝ ≤ ‖C‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (C.le_opNorm e₀)
      (norm_nonneg _)).trans_eq (by rw [hv_norm]; ring))
  linarith

/-- Formalization note (`eq:ex_input_circ`, `(5.7)`): free radius `r_c > 0` causes beacon collision
at `s = π`, and swapped `atan2(ℓ₁ - x_{0,1}, ℓ₂ - x_{0,2})` breaks constant beacon distance. -/
theorem circularInput_free_radius_beacon_collision :
    (let ℓ : Plane2 := 0; let x₀ : Plane2 := !₂[2, 0]
     let u_free : ℝ → Plane2 := fun s ↦ !₂[-Real.sin (s + bearingAngle ℓ x₀),
       Real.cos (s + bearingAngle ℓ x₀)]
     rTraj[u_free, x₀, Real.pi] = ℓ) ∧
    (let ℓ : Plane2 := 0; let x₀ : Plane2 := !₂[1, 0]
     let ψ_swap := Complex.arg ⟨(ℓ - x₀) 1, (ℓ - x₀) 0⟩
     let u_swap : ℝ → Plane2 := fun s ↦ !₂[-Real.sin (s + ψ_swap), Real.cos (s + ψ_swap)]
     ‖rTraj[u_swap, x₀, Real.pi / 2] - ℓ‖ ≠ ‖ℓ - x₀‖) := by
  constructor
  · dsimp only
    have hψ : bearingAngle 0 !₂[2, 0] = 0 := by
      rw [bearingAngle_apply, show (⟨((!₂[2, 0] : Plane2) - 0) 0,
        ((!₂[2, 0] : Plane2) - 0) 1⟩ : ℂ) = (2 : ℝ) by apply Complex.ext <;> simp]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    let u_free : ℝ → Plane2 := fun s ↦ !₂[-Real.sin (s + bearingAngle 0 !₂[2, 0]),
      Real.cos (s + bearingAngle 0 !₂[2, 0])]
    have hc : Continuous u_free := by refine continuous_vec2 ?_ ?_ <;> fun_prop
    have hG : ∀ τ, HasDerivAt (fun s ↦ (!₂[Real.cos s, Real.sin s] : Plane2)) (u_free τ) τ :=
      fun τ ↦ (hasDerivAt_vec2 (Real.hasDerivAt_cos τ) (Real.hasDerivAt_sin τ)).congr_deriv
        (by dsimp only [u_free]; rw [hψ, add_zero])
    rw [refTraj_of_hasDerivAt Real.pi_pos.le hc hG]
    ext i; fin_cases i <;> [(simp; norm_num); simp]
  · dsimp only; let x₀ : Plane2 := !₂[1, 0]
    have hψ : Complex.arg ⟨((0 : Plane2) - x₀) 1, ((0 : Plane2) - x₀) 0⟩ = -(Real.pi / 2) := by
      rw [show (⟨((0 : Plane2) - x₀) 1, ((0 : Plane2) - x₀) 0⟩ : ℂ) = -Complex.I by
        apply Complex.ext <;> simp [x₀], Complex.arg_neg_I]
    let u_swap : ℝ → Plane2 := fun s ↦
      !₂[-Real.sin (s + Complex.arg ⟨((0 : Plane2) - x₀) 1, ((0 : Plane2) - x₀) 0⟩),
        Real.cos (s + Complex.arg ⟨((0 : Plane2) - x₀) 1, ((0 : Plane2) - x₀) 0⟩)]
    have hc : Continuous u_swap := by refine continuous_vec2 ?_ ?_ <;> fun_prop
    have hG : ∀ τ, HasDerivAt (fun s ↦ (!₂[Real.sin s, -Real.cos s] : Plane2)) (u_swap τ) τ :=
      fun τ ↦ by
        have h0 : HasDerivAt Real.sin (-Real.sin (τ + -(Real.pi / 2))) τ := by
          rw [← sub_eq_add_neg, Real.sin_sub_pi_div_two, neg_neg]; exact Real.hasDerivAt_sin τ
        have h1 : HasDerivAt (fun z ↦ -Real.cos z) (Real.cos (τ + -(Real.pi / 2))) τ := by
          rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
          exact (Real.hasDerivAt_cos τ).neg.congr_deriv (neg_neg _)
        exact (hasDerivAt_vec2 h0 h1).congr_deriv (by dsimp only [u_swap]; rw [hψ])
    rw [refTraj_of_hasDerivAt (by positivity) hc hG]
    intro heq; have hsq := congr_arg (· ^ 2) heq
    rw [norm_sq_plane2, norm_sq_plane2] at hsq; simp at hsq

/-- Formalization note (`eq:ex_input_spi`, `(5.8)`): factoring `ω` outside `α [cos, sin]^T` in
`(5.8)` disagrees with the spiral trajectory `(J.3)` (`refTraj_outwardSpiralInput`). -/
theorem outwardSpiralInput_factored_omega_mismatch :
    let ℓ : Plane2 := 0; let x₀ : Plane2 := !₂[1, 0]
    let u_lit : ℝ → Plane2 := fun s ↦ (2 * Real.exp s) •
      !₂[-Real.sin (2 * s + bearingAngle ℓ x₀) + Real.cos (2 * s + bearingAngle ℓ x₀),
        Real.cos (2 * s + bearingAngle ℓ x₀) + Real.sin (2 * s + bearingAngle ℓ x₀)]
    rTraj[u_lit, x₀, Real.pi / 2] ≠ rTraj[outwardSpiralInput ℓ x₀ 2 1, x₀, Real.pi / 2] := by
  dsimp only; let x₀ : Plane2 := !₂[1, 0]
  have hψ : bearingAngle 0 x₀ = 0 := by
    rw [bearingAngle_apply, show (⟨(x₀ - 0) 0, (x₀ - 0) 1⟩ : ℂ) = (1 : ℝ) by
      apply Complex.ext <;> simp [x₀]]
    exact Complex.arg_ofReal_of_nonneg zero_le_one
  have hr₀ : ‖(0 : Plane2) - x₀‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_plane2]; simp [x₀])
  let u_lit : ℝ → Plane2 := fun s ↦ (2 * Real.exp s) •
    !₂[-Real.sin (2 * s + bearingAngle 0 x₀) + Real.cos (2 * s + bearingAngle 0 x₀),
      Real.cos (2 * s + bearingAngle 0 x₀) + Real.sin (2 * s + bearingAngle 0 x₀)]
  have hc : Continuous u_lit := by
    refine (continuous_const.mul Real.continuous_exp).smul (continuous_vec2 ?_ ?_) <;> fun_prop
  let G : ℝ → Plane2 := fun s ↦
    !₂[(2 / 5 * Real.exp s) * (3 * Real.cos (2 * s) + Real.sin (2 * s)),
      (2 / 5 * Real.exp s) * (-Real.cos (2 * s) + 3 * Real.sin (2 * s))]
  have hG : ∀ τ, HasDerivAt G (u_lit τ) τ := fun τ ↦ by
    have h2τ : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 τ := by simpa using (hasDerivAt_id τ).const_mul 2
    have h0 := ((Real.hasDerivAt_exp τ).const_mul ((2 : ℝ) / 5)).mul
      ((h2τ.cos.const_mul 3).add h2τ.sin)
    have h1 := ((Real.hasDerivAt_exp τ).const_mul ((2 : ℝ) / 5)).mul
      (h2τ.cos.neg.add (h2τ.sin.const_mul 3))
    refine (hasDerivAt_vec2 h0 h1).congr_deriv ?_
    dsimp only [u_lit]; rw [hψ]; simp only [add_zero]; ext i; fin_cases i <;> simp <;> ring
  intro heq; have h0_eq := congr_arg (fun v : Plane2 ↦ v 0) heq
  rw [refTraj_of_hasDerivAt (by positivity) hc hG,
    refTraj_outwardSpiralInput 0 x₀ 2 1 (by positivity)] at h0_eq
  have hp : 2 * (Real.pi / 2) = Real.pi := mul_div_cancel₀ _ two_ne_zero
  simp only [G, x₀, hψ, hr₀, add_zero, one_mul, zero_add, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hp, Real.cos_pi, Real.sin_pi,
    Real.exp_zero, mul_zero, Real.cos_zero, Real.sin_zero] at h0_eq
  linarith [Real.exp_pos (Real.pi / 2)]

end Papers.arxiv_2104_12328.MHE
