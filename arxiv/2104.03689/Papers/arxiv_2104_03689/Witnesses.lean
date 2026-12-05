/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples
public import Papers.arxiv_2104_03689.SuperlevelConvexity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Topology.Circle.AddCircle

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Disproof (`arXiv:2104.03689v2`)

Provides concrete non-degenerate constructions establishing non-vacuity of the definitions and
theorems in `Papers.arxiv_2104_03689`, together with 2-dimensional joint-hypothesis disproofs
for Theorem `\label{convex5new}` (`arXiv:2104.03689v2`):

1. `steiner_el_h1_superharmonic_witness_2d`: radial droplet witness on `Q₄ = (-2, 2)²` for
   `CahnHilliard.doubleWellPotential`.
2. `hypothesisH2_witness`: independent satisfiability witness for `HypothesisH2`.
3. `isPhaseCutoff_witness`, `nonconstant_mem_volumeConstrainedSpace_2d`: non-vacuity of
   `IsPhaseCutoff`, `AdmissiblePhaseSpace`, and `VolumeConstrainedSpace` on `𝕋_{2π}` with positive
   droplet volume.
4. `v2_laplacian_coeff_witness_2d`: non-vacuity witness for
   `v2_case_lt_one_laplacian_coeff_eq_and_pos` and `v2_case_eq_one_laplacian_coeff_pos`.
5. `periodic_standing_hypotheses_witness_2d` (in `PeriodicWitnesses`): genuinely `(2πℤ)²`-periodic
   2-dimensional joint witness simultaneously satisfying `IsDoubleWellPotential`, `IsPhaseCutoff`,
   `IsTorusPeriodic`, `SatisfiesUniformBounds`, `IsSteinerSymmetricAtOrigin`,
   `SatisfiesCahnHilliardEL`, `HypothesisH1`, and superharmonicity `Δ u ≤ 0` on `S_{1/2}`.
6. `unadjusted_convex5_inconsistent_2d`, `unadjusted_convex5new_inconsistent_2d`: specialize
   `not_joint_convex5_hypotheses` and `not_joint_convex5new_hypotheses` (Theorem
   `\label{convex5new}`) to `Q₄ = (-2, 2)²` (see `Papers/arxiv_2104_03689/README.md`).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_03689

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff Laplacian

/-- Auxiliary coupling potential `χ₂(s) = -(s² - 1)² / 4 - s / 4` in dimension `d = 2` so that
`CahnHilliard.doubleWellPotential'(s) + χ₂'(s) = -1 / 4`. -/
def quadraticRadialCoupling (s : ℝ) : ℝ :=
  -(s ^ 2 - 1) ^ 2 / 4 - s / 4

/-- `quadraticRadialCoupling` is smooth (`C^∞`). -/
theorem contDiff_quadraticRadialCoupling : ContDiff ℝ ∞ quadraticRadialCoupling := by
  unfold quadraticRadialCoupling
  fun_prop

/-- Derivative of `quadraticRadialCoupling`. -/
theorem deriv_quadraticRadialCoupling (s : ℝ) :
    deriv quadraticRadialCoupling s = -(s * (s ^ 2 - 1)) - 1 / 4 := by
  unfold quadraticRadialCoupling
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 - 1) ^ 2 / 4 - t / 4)
      (-(2 * (s ^ 2 - 1) ^ 1 * (2 * s)) / 4 - 1 / 4) s := by
    have ha := (((hasDerivAt_pow 2 s).sub_const 1).pow 2).neg.div_const 4
    have hb := (hasDerivAt_id s).div_const 4
    refine (ha.sub hb).congr_deriv ?_
    ring
  rw [h1.deriv]
  ring

/-- Quadratic radial droplet `u₂(x) = 1 - ‖x‖² / 16` on `Q₄ = (-2, 2)²` (`d = 2`, `p = 4`). -/
def quadraticRadialDroplet (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - ‖x‖ ^ 2 / 16

/-- Smoothness of `quadraticRadialDroplet`. -/
theorem contDiff_quadraticRadialDroplet : ContDiff ℝ ∞ quadraticRadialDroplet := by
  unfold quadraticRadialDroplet
  have hnorm2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ inner ℝ x x := by
      ext x; rw [real_inner_self_eq_norm_sq]
    rw [heq]
    exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
  exact contDiff_const.sub (hnorm2.div_const 16)

/-- **Joint single-parameter non-vacuity witness in `d = 2`**: On the 2-dimensional fundamental
cube `Q₄ = (-2, 2)²`, `quadraticRadialDroplet` (`u₂(x) = 1 - ‖x‖² / 16`) with the single parameter
tuple `(φ = 1, lamPhi = 0, lamOmega = 1, G = CahnHilliard.doubleWellPotential,
χ = quadraticRadialCoupling)` simultaneously satisfies `IsDoubleWellPotential`,
`IsSteinerSymmetricAtOrigin 4`,
`SatisfiesCahnHilliardEL 4 1 0 1 CahnHilliard.doubleWellPotential quadraticRadialCoupling`,
`HypothesisH1 4 quadraticRadialDroplet (15 / 16)` (with `S_{15/16} = ball 0 1`), and
superharmonicity `Δ u₂ ≤ 0` on `S_{15/16}`. -/
theorem steiner_el_h1_superharmonic_witness_2d :
    IsDoubleWellPotential CahnHilliard.doubleWellPotential ∧
    IsSteinerSymmetricAtOrigin (4 : ℝ) quadraticRadialDroplet ∧
    SatisfiesCahnHilliardEL (4 : ℝ) 1 0 1 CahnHilliard.doubleWellPotential
      quadraticRadialCoupling quadraticRadialDroplet ∧
    HypothesisH1 (4 : ℝ) quadraticRadialDroplet (15 / 16) ∧
    (∀ x ∈ superlevelSet (4 : ℝ) quadraticRadialDroplet (15 / 16),
      Δ quadraticRadialDroplet x ≤ 0) := by
  have hu_at_0 : quadraticRadialDroplet 0 = 1 := by
    simp [quadraticRadialDroplet]
  have hfderiv : ∀ z : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ quadraticRadialDroplet z =
        -(1 / 8 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) z := by
    intro z
    have heq : quadraticRadialDroplet = fun y ↦ 1 - (1 / 16 : ℝ) * inner ℝ y y := by
      ext y
      unfold quadraticRadialDroplet
      rw [real_inner_self_eq_norm_sq]
      ring
    rw [heq]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ 1 - (1 / 16 : ℝ) * inner ℝ y y)
        (-((1 / 16 : ℝ) • (fderivInnerCLM ℝ (z, z) ∘SL
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))))) z :=
      (((hasFDerivAt_id z).inner (𝕜 := ℝ) (hasFDerivAt_id z)).const_mul (1 / 16 : ℝ)).const_sub 1
    refine (h1.congr_fderiv ?_).fderiv
    ext w
    simp only [neg_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, InnerProductSpace.toDual_apply_apply, real_inner_comm w z]
    ring
  have hsuper_eq : superlevelSet (4 : ℝ) quadraticRadialDroplet (15 / 16) =
      ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext x
    simp only [mem_superlevelSet_iff, mem_fundamentalCube_iff, mem_ball, dist_zero_right,
      quadraticRadialDroplet]
    refine ⟨fun ⟨_, hlt⟩ ↦ ?_, fun hnorm ↦ ⟨fun i ↦ ?_, ?_⟩⟩
    · have hsq : ‖x‖ ^ 2 < 1 := by linarith
      nlinarith [norm_nonneg x]
    · have hi : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith
    · have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      linarith
  have hclos_eq : closure (superlevelSet (4 : ℝ) quadraticRadialDroplet (15 / 16)) =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [hsuper_eq, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
  have hlap_const : ∀ x : EuclideanSpace ℝ (Fin 2), Δ quadraticRadialDroplet x = -1 / 4 := by
    intro x
    have heq : quadraticRadialDroplet =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (fun r : ℝ ↦ 1 - r / 16) (‖y‖ ^ 2) := rfl
    rw [heq]
    have hg : ContDiff ℝ 2 (fun r : ℝ ↦ 1 - r / 16) := by fun_prop
    rw [hg.laplacian_comp_norm_sq x]
    have hd1 : deriv (fun r : ℝ ↦ 1 - r / 16) (‖x‖ ^ 2) = -1 / 16 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ 1 - r / 16) (-(1 / 16 : ℝ)) (‖x‖ ^ 2) :=
        ((hasDerivAt_id (‖x‖ ^ 2)).div_const 16).const_sub 1
      rw [h1.deriv]
      ring
    have hd2 : deriv (deriv (fun r : ℝ ↦ 1 - r / 16)) (‖x‖ ^ 2) = 0 := by
      have hfn : deriv (fun r : ℝ ↦ 1 - r / 16) = fun _ ↦ (-1 / 16 : ℝ) := by
        ext r
        have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t / 16) (-(1 / 16 : ℝ)) r :=
          ((hasDerivAt_id r).div_const 16).const_sub 1
        rw [h1.deriv]
        ring
      rw [hfn, deriv_const]
    rw [hd1, hd2, finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  refine ⟨isDoubleWellPotential_doubleWellPotential,
    ⟨contDiff_quadraticRadialDroplet.contDiffOn, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun x _ ↦ by rw [hlap_const x]; norm_num⟩
  · -- Coordinate reflection symmetry
    intro i x _
    unfold quadraticRadialDroplet
    congr 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases i <;> simp [Function.update_apply, Fin.sum_univ_two]
  · -- Strict global maximum at `0`
    intro x _ hx0
    unfold quadraticRadialDroplet
    have hnpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero]
    linarith
  · -- Strict decrease along rays
    intro e he r s hr hrs _
    unfold quadraticRadialDroplet
    have hnr : ‖r • e‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr, he, mul_one]
    have hns : ‖s • e‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg (hr.trans hrs.le), he, mul_one]
    rw [hnr, hns]
    nlinarith
  · -- Negative directional derivative in the positive orthant
    intro e _ he_pos x _ hx_pos
    rw [hfderiv x]
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fin.sum_univ_two]
    have h1 : 0 < x 0 * e 0 := mul_pos (hx_pos 0) (he_pos 0)
    have h2 : 0 < x 1 * e 1 := mul_pos (hx_pos 1) (he_pos 1)
    linarith
  · -- Negative coordinate partial derivatives for `x i > 0`
    intro i x _ hxi
    rw [hfderiv x]
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial]
    linarith
  · -- Critical points characterization on `Q₄`
    intro x hx
    constructor
    · intro hfd
      left
      by_contra hx0
      have hval := congrFun (congrArg DFunLike.coe hfd) x
      rw [hfderiv x] at hval
      simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq, zero_apply] at hval
      have hnpos : 0 < ‖x‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0)
      linarith
    · rintro (rfl | hmin)
      · rw [hfderiv 0]
        ext v
        simp
      · exfalso
        let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦
          if 0 ≤ x i then (x i + (4 : ℝ) / 2) / 2 else (x i - (4 : ℝ) / 2) / 2
        have hy : y ∈ fundamentalCube 2 4 := by
          intro i
          have hxi := abs_lt.mp (hx i)
          simp only [y]
          split_ifs with h0
          · rw [abs_lt]; constructor <;> linarith
          · push Not at h0; rw [abs_lt]; constructor <;> linarith
        have hnorm_lt : ‖x‖ ^ 2 < ‖y‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, Fin.sum_univ_two]
          have hc0 : |x 0| ^ 2 < |y 0| ^ 2 := by
            have hx0 := abs_lt.mp (hx 0)
            simp only [y]
            split_ifs with h0
            · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; nlinarith
            · push Not at h0
              rw [abs_of_neg h0, abs_of_neg (by linarith)]; nlinarith
          have hc1 : |x 1| ^ 2 < |y 1| ^ 2 := by
            have hx1 := abs_lt.mp (hx 1)
            simp only [y]
            split_ifs with h0
            · rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; nlinarith
            · push Not at h0
              rw [abs_of_neg h0, abs_of_neg (by linarith)]; nlinarith
          linarith
        have hle := hmin y hy
        unfold quadraticRadialDroplet at hle
        linarith
  · -- Euler–Lagrange equation `-Δ u₂ + G'(u₂) + 0 + 1 * χ₂'(u₂) = 0`
    intro x _
    rw [hlap_const x, CahnHilliard.deriv_doubleWellPotential, deriv_quadraticRadialCoupling]
    norm_num
    ring
  · -- Hypothesis `(H1)` for `c_star = 15 / 16`
    refine ⟨by rw [hu_at_0]; norm_num, ?_, ?_, ?_, ?_⟩
    · refine ⟨EuclideanSpace.single 0 (3 / 2), fun i ↦ ?_, ?_⟩
      · fin_cases i <;> norm_num [EuclideanSpace.single]
      · unfold quadraticRadialDroplet
        rw [PiLp.norm_single, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        norm_num
    · rw [hsuper_eq]
      exact convex_ball 0 1
    · rw [hclos_eq]
      intro x hx i
      rw [mem_closedBall, dist_zero_right] at hx
      have hi : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      linarith
    · intro z₀ hz₀
      rw [frontier_eq_closure_inter_closure, hclos_eq, hsuper_eq] at hz₀
      refine ⟨0, 1, zero_lt_one, by rw [hsuper_eq], ?_⟩
      rw [mem_sphere_zero_iff_norm]
      have hle1 : ‖z₀‖ ≤ 1 := by
        simpa [mem_closedBall, dist_zero_right] using hz₀.1
      have hge1 : 1 ≤ ‖z₀‖ := by
        by_contra hlt
        push Not at hlt
        have hnot_clos : z₀ ∉ closure (ball (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ := by
          intro hclos
          obtain ⟨w, hw_ball, hwc⟩ := Metric.mem_closure_iff.mp hclos (1 - ‖z₀‖) (by linarith)
          rw [mem_compl_iff, mem_ball, dist_zero_right] at hw_ball
          have hsub := norm_sub_norm_le w z₀
          rw [← dist_eq_norm, dist_comm] at hsub
          linarith
        exact hnot_clos hz₀.2
      linarith

/-- **Independent satisfiability witness for `HypothesisH2`**: At `c_* = 15 / 16` and on
`(15 / 16, 1)`, the nonlinearity
`elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id s = s * (s² - 1) + 2` satisfies
`HypothesisH2` (`0 ≤ f(15 / 16)` and `0 < f'(s)` for `s ∈ (15 / 16, 1)`). -/
theorem hypothesisH2_witness :
    HypothesisH2 (4 : ℝ) quadraticRadialDroplet
      (elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id) (15 / 16) := by
  have hu_at_0 : quadraticRadialDroplet 0 = 1 := by
    simp [quadraticRadialDroplet]
  have hf_eq : elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id =
      fun s : ℝ ↦ s * (s ^ 2 - 1) + 2 := by
    ext s
    rw [elNonlinearity_def, CahnHilliard.deriv_doubleWellPotential, deriv_id]
    ring
  refine ⟨?_, ?_, fun s hs ↦ ?_⟩
  · rw [hf_eq]
    fun_prop
  · rw [hf_eq]
    norm_num
  · rw [hu_at_0] at hs
    rw [hf_eq]
    have hderiv_eq : deriv (fun t : ℝ ↦ t * (t ^ 2 - 1) + 2) s = 3 * s ^ 2 - 1 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t * (t ^ 2 - 1) + 2)
          ((1 * (s ^ 2 - 1) + s * (2 * s)) + 0) s := by
        have ha := (hasDerivAt_id s).mul ((hasDerivAt_pow 2 s).sub_const 1)
        refine (ha.add_const 2).congr_deriv ?_
        dsimp only [id_eq]
        ring
      rw [h1.deriv]
      ring
    rw [hderiv_eq]
    nlinarith [hs.1, hs.2]

/-- Smooth phase cutoff `χ(s) = Real.smoothTransition (4 * (s - 1 / 2))` for `φ = 1 / 64`. -/
def standardPhaseCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (4 * (s - 1 / 2))

/-- **Non-vacuity witness for `IsPhaseCutoff`**: For `φ = 1 / 64` (so `φ^{1/3} = 1 / 4`),
`standardPhaseCutoff` satisfies `IsPhaseCutoff (1 / 64) standardPhaseCutoff`. -/
theorem isPhaseCutoff_witness :
    IsPhaseCutoff (1 / 64) standardPhaseCutoff := by
  have hrpow : (1 / 64 : ℝ) ^ ((1 : ℝ) / 3) = 1 / 4 := by
    rw [show (1 / 64 : ℝ) = ((1 / 4 : ℝ) ^ (3 : ℕ)) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  refine ⟨by norm_num, ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))
  · rw [hrpow] at hs
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · rw [hrpow] at hs
    exact Real.smoothTransition.one_of_one_le (by linarith)

/-- Nonconstant smooth function on `𝕋_{2π}²` with prescribed mean `-1 + 1 / 64` and positive
droplet volume under `standardPhaseCutoff`. -/
def torusCosPhase (X : TorusDomain 2 (2 * Real.pi)) : ℝ :=
  -1 + 1 / 64 + (3 / 2) * (AddCircle.toCircle (X 0) : ℂ).re

private lemma nonconstant_mem_volumeConstrainedSpace_2d_aux (hp : Fact (0 < 2 * Real.pi)) :
    (∃ X₁ X₂ : TorusDomain 2 (2 * Real.pi), torusCosPhase X₁ ≠ torusCosPhase X₂) ∧
    torusCosPhase ∈ AdmissiblePhaseSpace (2 * Real.pi) (1 / 64) ∧
    ∃ vol : ℝ, 0 < vol ∧
      torusCosPhase ∈ VolumeConstrainedSpace (2 * Real.pi) (1 / 64) vol standardPhaseCutoff := by
  let _hp := hp
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    innerSL ℝ (EuclideanSpace.single 0 (1 : ℝ))
  have hc0_eq : ∀ x : EuclideanSpace ℝ (Fin 2), c0 x = x 0 := fun x ↦ by
    simp [c0, innerSL_apply_apply, EuclideanSpace.inner_single_left]
  have hcont : Continuous torusCosPhase :=
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_apply 0)))))
  have hlift_cd : ContDiff ℝ 1 (liftFromTorus 2 (2 * Real.pi) torusCosPhase) := by
    have hlift_eq : liftFromTorus 2 (2 * Real.pi) torusCosPhase =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ -1 + 1 / 64 + (3 / 2) * Real.cos (c0 x) := by
      ext x
      simp only [liftFromTorus_apply, torusCosPhase, toTorus_apply,
        AddCircle.re_toCircle_coe, hc0_eq]
      rw [div_self Real.two_pi_pos.ne', one_mul]
    rw [hlift_eq]
    exact contDiff_const.add (contDiff_const.mul (Real.contDiff_cos.comp c0.contDiff))
  let f_cos : TorusDomain 2 (2 * Real.pi) → ℝ := fun X ↦ (AddCircle.toCircle (X 0) : ℂ).re
  let g_shift : TorusDomain 2 (2 * Real.pi) :=
    fun i ↦ if i = 0 then ((2 * Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) else 0
  have hf_neg : ∀ X : TorusDomain 2 (2 * Real.pi), f_cos (g_shift + X) = -f_cos X := fun X ↦ by
    dsimp only [f_cos]
    have h0 : (g_shift + X) 0 =
        ((2 * Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) + X 0 := rfl
    rw [h0, AddCircle.toCircle_add, AddCircle.toCircle_half_period Real.two_pi_pos.ne']
    simp
  have hf_int_zero : ∫ X : TorusDomain 2 (2 * Real.pi), f_cos X = 0 :=
    MeasureTheory.integral_eq_zero_of_add_left_eq_neg hf_neg
  have hf_cont : Continuous f_cos :=
    Complex.continuous_re.comp (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply 0)))
  have hf_int : MeasureTheory.Integrable f_cos MeasureTheory.volume :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f_cos)
  have hmean : hasPrescribedMean (2 * Real.pi) (1 / 64) torusCosPhase := by
    rw [hasPrescribedMean_iff]
    have hrewrite : torusCosPhase =
        (fun _ ↦ (-1 + 1 / 64 : ℝ)) + fun X ↦ (3 / 2 : ℝ) * f_cos X := rfl
    rw [hrewrite, MeasureTheory.average_add
      (MeasureTheory.integrable_const _) (hf_int.const_mul _),
      MeasureTheory.average_const (volume : Measure (TorusDomain 2 (2 * Real.pi))) (-1 + 1 / 64),
      MeasureTheory.average_eq,
      MeasureTheory.integral_const_mul, hf_int_zero, mul_zero, smul_zero, add_zero]
  have hadm : torusCosPhase ∈ AdmissiblePhaseSpace (2 * Real.pi) (1 / 64) :=
    mem_admissiblePhaseSpace_of_continuous_contDiff hcont hlift_cd hmean
  have hne : ∃ X₁ X₂ : TorusDomain 2 (2 * Real.pi), torusCosPhase X₁ ≠ torusCosPhase X₂ := by
    refine ⟨0, g_shift, ?_⟩
    have h1 : torusCosPhase 0 = -1 + 1 / 64 + 3 / 2 := by
      simp [torusCosPhase]
    have h2 : torusCosPhase g_shift = -1 + 1 / 64 - 3 / 2 := by
      have hg0 : g_shift 0 = ((2 * Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := rfl
      simp only [torusCosPhase, hg0, AddCircle.toCircle_half_period Real.two_pi_pos.ne',
        Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
      ring
    linarith
  have hchi_cont : Continuous (fun X ↦ standardPhaseCutoff (torusCosPhase X)) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul (hcont.sub continuous_const))
  have hchi_int : MeasureTheory.Integrable (fun X ↦ standardPhaseCutoff (torusCosPhase X))
      MeasureTheory.volume :=
    hchi_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hchi_pos0 : 0 < standardPhaseCutoff (torusCosPhase 0) := by
    have hval : torusCosPhase 0 = 33 / 64 := by
      simp only [torusCosPhase, Pi.zero_apply, AddCircle.toCircle_zero, Circle.coe_one,
        Complex.one_re]
      ring
    unfold standardPhaseCutoff
    rw [hval]
    exact Real.smoothTransition.pos_of_pos (by norm_num)
  have hsupp_open : IsOpen {X : TorusDomain 2 (2 * Real.pi) |
      0 < standardPhaseCutoff (torusCosPhase X)} :=
    isOpen_lt continuous_const hchi_cont
  have hsupp_sub : {X : TorusDomain 2 (2 * Real.pi) |
      0 < standardPhaseCutoff (torusCosPhase X)} ⊆
      Function.support (fun X ↦ standardPhaseCutoff (torusCosPhase X)) := fun X hX ↦ hX.ne'
  have hchi_nn : (0 : TorusDomain 2 (2 * Real.pi) → ℝ) ≤
      fun X ↦ standardPhaseCutoff (torusCosPhase X) := fun _ ↦ Real.smoothTransition.nonneg _
  have hvol_pos : 0 < dropletVolume (2 * Real.pi) standardPhaseCutoff torusCosPhase := by
    rw [dropletVolume_def, MeasureTheory.integral_pos_iff_support_of_nonneg hchi_nn hchi_int]
    exact MeasureTheory.Measure.measure_pos_of_nonempty_interior _
      ⟨0, interior_mono hsupp_sub (hsupp_open.interior_eq.symm ▸ hchi_pos0)⟩
  refine ⟨hne, hadm, dropletVolume (2 * Real.pi) standardPhaseCutoff torusCosPhase, hvol_pos,
    hadm, hchi_int, rfl⟩

/-- **Non-vacuity witness for `AdmissiblePhaseSpace` and `VolumeConstrainedSpace`**:
`torusCosPhase` is nonconstant, belongs to `AdmissiblePhaseSpace (2 * π) (1 / 64)` (`H¹ ∩ L⁴`),
and belongs to `VolumeConstrainedSpace (2 * π) (1 / 64) vol standardPhaseCutoff` with
`0 < vol`. -/
theorem nonconstant_mem_volumeConstrainedSpace_2d :
    ∃ (hp : Fact (0 < 2 * Real.pi)),
      let _ := hp
      (∃ X₁ X₂ : TorusDomain 2 (2 * Real.pi), torusCosPhase X₁ ≠ torusCosPhase X₂) ∧
      torusCosPhase ∈ AdmissiblePhaseSpace (2 * Real.pi) (1 / 64) ∧
      ∃ vol : ℝ, 0 < vol ∧
        torusCosPhase ∈ VolumeConstrainedSpace (2 * Real.pi) (1 / 64) vol standardPhaseCutoff := by
  have hp : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact ⟨hp, nonconstant_mem_volumeConstrainedSpace_2d_aux hp⟩

/-- **2-dimensional Steiner-symmetric joint-hypothesis disproof on `Q₄ = (-2, 2)²`**: On the
2-dimensional domain `Q₄ = (-2, 2)²` (`d = 2`, `p = 4`) with `φ = 1`, no smooth functions
`G, χ, u` and level `c_*` can simultaneously satisfy `IsSteinerSymmetricAtOrigin 4 u`,
`SatisfiesCahnHilliardEL 4 1 lamPhi lamOmega G χ u`, `HypothesisH1 4 u c_star`, and
`HypothesisH2 4 u (elNonlinearity 1 lamPhi lamOmega G χ) c_star`. See
`Papers/arxiv_2104_03689/README.md`. -/
theorem unadjusted_convex5_inconsistent_2d {lamPhi lamOmega c_star : ℝ}
    {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin (4 : ℝ) u)
    (hel : SatisfiesCahnHilliardEL (4 : ℝ) 1 lamPhi lamOmega G χ u)
    (hH1 : HypothesisH1 (4 : ℝ) u c_star)
    (hH2 : HypothesisH2 (4 : ℝ) u (elNonlinearity 1 lamPhi lamOmega G χ) c_star) :
    False :=
  not_joint_convex5_hypotheses (by norm_num : 1 ≤ 2) (by norm_num : (0 : ℝ) < 4)
    zero_lt_one hG hχ hu hel hH1 hH2

/-- **Direct 2-dimensional joint-hypothesis disproof on `Q₄ = (-2, 2)²`**: On the 2-dimensional
domain `Q₄ = (-2, 2)²` (`d = 2`, `p = 4`) with `φ = 1`, no `C²` function `u` with a local maximum
at `0` and level `c_* < u(0)` can simultaneously satisfy
`SatisfiesCahnHilliardEL 4 1 lamPhi lamOmega G χ u` and
`HypothesisH2 4 u (elNonlinearity 1 lamPhi lamOmega G χ) c_star`. See
`Papers/arxiv_2104_03689/README.md`. -/
theorem unadjusted_convex5new_inconsistent_2d {lamPhi lamOmega c_star : ℝ}
    {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hcd : ContDiffOn ℝ 2 u (fundamentalCube 2 4))
    (hmax : IsLocalMax u 0) (hc_lt : c_star < u 0)
    (hel : SatisfiesCahnHilliardEL (4 : ℝ) 1 lamPhi lamOmega G χ u)
    (hH2 : HypothesisH2 (4 : ℝ) u (elNonlinearity 1 lamPhi lamOmega G χ) c_star) :
    False :=
  not_joint_convex5new_hypotheses (by norm_num : (0 : ℝ) < 4) zero_lt_one hG hχ hcd hmax hc_lt
    hel hH2

/-- **Non-vacuity witness for `v2_case_lt_one_laplacian_coeff_eq_and_pos` and
`v2_case_eq_one_laplacian_coeff_pos`**: The concrete 2-dimensional function `quadraticRadialDroplet`
together with `elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id` satisfies every joint
hypothesis of both `v2` Laplacian coefficient lemmas at `c_* = 15 / 16`, `a = 2`, `b = 1 / 2`,
`y₀ = 0`, and `z₀ = e₀ / 2`. -/
theorem v2_laplacian_coeff_witness_2d :
    ∃ (y₀ z₀ : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
      0 < a ∧ 0 < b ∧ ((b < 1 ∧ 1 < a) ∨ (1 < b ∧ a < 1)) ∧ b ≠ 1 ∧
      HypothesisH2 (4 : ℝ) quadraticRadialDroplet
        (elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id) (15 / 16) ∧
      (15 / 16 : ℝ) < quadraticRadialDroplet z₀ ∧
      quadraticRadialDroplet z₀ < quadraticRadialDroplet y₀ ∧
      quadraticRadialDroplet y₀ ≤ quadraticRadialDroplet 0 ∧
      (1 - b ^ 2 * ((a - b) / (a - 1)) + (b ^ 2 / a ^ 2) * ((1 - b) / (a - 1)) =
        (1 / a ^ 2) * (1 - b) * (a - b) * (a * b + a + b) ∧
      0 < elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id (quadraticRadialDroplet y₀) -
        elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id (quadraticRadialDroplet z₀) +
        (1 / a ^ 2) *
          elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id (quadraticRadialDroplet z₀) *
          (1 - b) * (a - b) * (a * b + a + b)) ∧
      0 < (2 * b ^ 3 - 3 * b ^ 2 + 1) *
        elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id (quadraticRadialDroplet z₀) +
        (elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id
            (quadraticRadialDroplet y₀) -
          elNonlinearity 1 1 1 CahnHilliard.doubleWellPotential id
            (quadraticRadialDroplet z₀)) := by
  let y₀ : EuclideanSpace ℝ (Fin 2) := 0
  let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hu0 : quadraticRadialDroplet 0 = 1 := by simp [quadraticRadialDroplet]
  have huz : quadraticRadialDroplet z₀ = 63 / 64 := by
    unfold quadraticRadialDroplet
    rw [show ‖z₀‖ = 1 / 2 by
      simp [z₀, PiLp.norm_single]]
    norm_num
  have hlt1 : (15 / 16 : ℝ) < quadraticRadialDroplet z₀ := by rw [huz]; norm_num
  have hlt2 : quadraticRadialDroplet z₀ < quadraticRadialDroplet y₀ := by
    rw [huz]; simpa [y₀, hu0] using (by norm_num : (63 / 64 : ℝ) < 1)
  have hle3 : quadraticRadialDroplet y₀ ≤ quadraticRadialDroplet 0 := le_rfl
  refine ⟨y₀, z₀, 2, 1 / 2, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩,
    by norm_num, hypothesisH2_witness, hlt1, hlt2, hle3, ?_, ?_⟩
  · exact v2_case_lt_one_laplacian_coeff_eq_and_pos (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) hypothesisH2_witness hlt1 hlt2 hle3
  · exact v2_case_eq_one_laplacian_coeff_pos (by norm_num) (by norm_num)
      hypothesisH2_witness hlt1 hlt2 hle3

end Papers.arxiv_2104_03689
