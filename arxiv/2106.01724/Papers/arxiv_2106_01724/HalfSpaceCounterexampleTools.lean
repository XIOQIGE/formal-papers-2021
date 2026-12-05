module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2106_01724.ExhaustionTools

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.Compact

/-!
# Smooth Half-Space Subsolution Bridge for Counterexample Profiles

This module provides the classical-to-weak subsolution bridge
`isWeakSolution_of_smooth_subsolution_affineHalfSpace` on affine half-spaces `{w > 0}` together with
local germ invariance, additivity, smooth positive shift, and power-chain-rule helpers
(`smoothShift`, `subLaplacian_rpow_of_pos`) used in `Examples.lean` to construct genuine
`IsWeakSolution` counterexamples refuting the literal sign-changing formulations of Theorems 1.2
and 1.3 (`README.md#formalization-notes` §1).

## Main declarations

- `leftFieldX_congr_nhds`, `leftFieldY_congr_nhds`, `subLaplacian_congr_nhds`: local germ
  invariance of horizontal vector fields and $\Delta_{\mathrm{H}}$.
- `leftFieldX_add_of_contDiff`, `leftFieldY_add_of_contDiff`, `subLaplacian_add_of_contDiff`:
  additivity of horizontal vector fields and $\Delta_{\mathrm{H}}$ on smooth profiles.
- `subLaplacian_rpow_of_pos`: sub-Laplacian power chain rule for strictly positive $C^2$ profiles.
- `smoothShift`, `smoothShift_ge_quarter`, `smoothShift_eq_add_one`, `contDiff_smoothShift`:
  globally $C^\infty$ strictly positive extension of $t \mapsto t + 1$ from $[0, \infty)$ to
  $\mathbb{R}$.
- `isWeakSolution_of_smooth_subsolution_affineHalfSpace`: smooth classical subsolutions on an
  affine half-space `{w > 0}` satisfy `IsWeakSolution` for $m_1 = m_2 = 1$ via interior boundary
  cutoff exhaustion against test functions vanishing to first order on $\partial\Omega$.
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

private abbrev ProdSpace (N : ℕ) := EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ

private instance instIsFiniteMeasureOnCompactsVolume (N : ℕ) :
    IsFiniteMeasureOnCompacts (volume : Measure (HeisenbergGroupN N)) where
  lt_top_of_isCompact K hK := by
    rcases hK.isBounded.subset_closedBall (1 : HeisenbergGroupN N) with ⟨r, hr⟩
    refine (measure_mono
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))).trans_lt ?_
    rw [HeisenbergGroupN.volume_closedBall_eq 1 (le_max_right r 0)]
    exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N) ENNReal.ofReal_lt_top

/-! ### 1. Local Germ Invariance, Additivity, and Power Chain Rule for $\Delta_{\mathrm{H}}$ -/

/-- Local germ invariance of `leftFieldX`: if $f = g$ near $\eta$, then
$X_j f(\eta) = X_j g(\eta)$. -/
theorem leftFieldX_congr_nhds {N : ℕ} {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (h : f =ᶠ[𝓝 η] g) (j : Fin N) :
    HeisenbergGroupN.leftFieldX j f η = HeisenbergGroupN.leftFieldX j g η := by
  have hc : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    have hcomp : HeisenbergGroupN.homeomorphProd ∘
        (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
        fun s ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
          η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
      ext s
      · simp
      · simp
      · simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
          HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]
        ring
    rw [hcomp]; fun_prop
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rw [show η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η by ext <;> simp] at ht
  have hev : (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ g (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := ht.eventually h
  rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def, hev.deriv_eq]

/-- Local germ invariance of `leftFieldY`: if $f = g$ near $\eta$, then
$Y_j f(\eta) = Y_j g(\eta)$. -/
theorem leftFieldY_congr_nhds {N : ℕ} {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (h : f =ᶠ[𝓝 η] g) (j : Fin N) :
    HeisenbergGroupN.leftFieldY j f η = HeisenbergGroupN.leftFieldY j g η := by
  have hc : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
    rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
    have hcomp : HeisenbergGroupN.homeomorphProd ∘
        (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
        fun s ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
          η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
      ext s
      · simp
      · simp
      · simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
          HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]
        ring
    rw [hcomp]; fun_prop
  have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto
  rw [show η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η by ext <;> simp] at ht
  have hev : (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ g (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := ht.eventually h
  rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def, hev.deriv_eq]

/-- Local germ invariance of `subLaplacian`: if $f = g$ near $\eta$, then
$\Delta_{\mathrm{H}} f(\eta) = \Delta_{\mathrm{H}} g(\eta)$. -/
theorem subLaplacian_congr_nhds {N : ℕ} {f g : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (h : f =ᶠ[𝓝 η] g) :
    HeisenbergGroupN.subLaplacian f η = HeisenbergGroupN.subLaplacian g η := by
  rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hX : HeisenbergGroupN.leftFieldX j f =ᶠ[𝓝 η] HeisenbergGroupN.leftFieldX j g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with ζ hζ
    exact leftFieldX_congr_nhds hζ j
  have hY : HeisenbergGroupN.leftFieldY j f =ᶠ[𝓝 η] HeisenbergGroupN.leftFieldY j g := by
    filter_upwards [eventually_eventually_nhds.mpr h] with ζ hζ
    exact leftFieldY_congr_nhds hζ j
  rw [leftFieldX_congr_nhds hX j, leftFieldY_congr_nhds hY j]

private theorem subLaplacian_zero_of_ev_const {N : ℕ} {f : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N} {c : ℝ} (h : f =ᶠ[𝓝 η] fun _ ↦ c) :
    HeisenbergGroupN.subLaplacian f η = 0 := by
  rw [subLaplacian_congr_nhds h, HeisenbergGroupN.subLaplacian_def]
  simp [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]

private theorem horizGradNorm_zero_of_ev_const {N : ℕ} {f : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N} {c : ℝ} (h : f =ᶠ[𝓝 η] fun _ ↦ c) :
    horizGradNorm f η = 0 := by
  rw [horizGradNorm_def, horizGradNormSq_def]
  have hX : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j f η = 0 := fun j ↦ by
    rw [leftFieldX_congr_nhds h j, HeisenbergGroupN.leftFieldX_def]; simp
  have hY : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j f η = 0 := fun j ↦ by
    rw [leftFieldY_congr_nhds h j, HeisenbergGroupN.leftFieldY_def]; simp
  simp [hX, hY]

private theorem diffAt_curve_X {N : ℕ} {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0 := by
    have hc : (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y, η.τ - 2 * (s * η.y j)) := by
      ext s
      · simp
      · simp
      · have hin : inner ℝ (s • EuclideanSpace.single j (1 : ℝ)) η.y = s * η.y j := by
          rw [real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
        simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
          inner_zero_right, zero_sub, hin]; ring
    rw [hc]; fun_prop
  have hf' : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩)) := by
    rwa [h0]
  change DifferentiableAt ℝ ((f ∘ HeisenbergGroupN.equivProd.symm) ∘ fun s : ℝ ↦
    HeisenbergGroupN.equivProd (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) 0
  exact hf'.comp (0 : ℝ) hcurve

private theorem diffAt_curve_Y {N : ℕ} {f : HeisenbergGroupN N → ℝ} {η : HeisenbergGroupN N}
    (hf : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η))
    (j : Fin N) :
    DifferentiableAt ℝ (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
  have h0 : HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) =
      HeisenbergGroupN.equivProd η := by ext <;> simp
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦
      HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0 := by
    have hc : (fun s : ℝ ↦
        HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1, η.τ + 2 * (s * η.x j)) := by
      ext s
      · simp
      · simp
      · have hin : inner ℝ η.x (s • EuclideanSpace.single j (1 : ℝ)) = s * η.x j := by
          rw [real_inner_smul_right, EuclideanSpace.inner_single_right]; simp
        simp only [HeisenbergGroupN.equivProd_apply, HeisenbergGroupN.mul_τ,
          inner_zero_left, sub_zero, hin]; ring
    rw [hc]; fun_prop
  have hf' : DifferentiableAt ℝ (f ∘ HeisenbergGroupN.equivProd.symm)
      (HeisenbergGroupN.equivProd (η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩)) := by
    rwa [h0]
  change DifferentiableAt ℝ ((f ∘ HeisenbergGroupN.equivProd.symm) ∘ fun s : ℝ ↦
    HeisenbergGroupN.equivProd (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) 0
  exact hf'.comp (0 : ℝ) hcurve

/-- Additivity of `leftFieldX` on globally $C^1$ profiles on `HeisenbergGroupN N`. -/
theorem leftFieldX_add_of_contDiff {N : ℕ} {f g : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ HeisenbergGroupN.equivProd.symm))
    (hg : ContDiff ℝ 1 (g ∘ HeisenbergGroupN.equivProd.symm))
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldX j (fun ζ ↦ f ζ + g ζ) η =
      HeisenbergGroupN.leftFieldX j f η + HeisenbergGroupN.leftFieldX j g η := by
  have hc1 := diffAt_curve_X (hf.contDiffAt.differentiableAt one_ne_zero) j (η := η)
  have hc2 := diffAt_curve_X (hg.contDiffAt.differentiableAt one_ne_zero) j (η := η)
  rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def,
    HeisenbergGroupN.leftFieldX_def]
  exact (hc1.hasDerivAt.fun_add hc2.hasDerivAt).deriv

/-- Additivity of `leftFieldY` on globally $C^1$ profiles on `HeisenbergGroupN N`. -/
theorem leftFieldY_add_of_contDiff {N : ℕ} {f g : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 1 (f ∘ HeisenbergGroupN.equivProd.symm))
    (hg : ContDiff ℝ 1 (g ∘ HeisenbergGroupN.equivProd.symm))
    (j : Fin N) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.leftFieldY j (fun ζ ↦ f ζ + g ζ) η =
      HeisenbergGroupN.leftFieldY j f η + HeisenbergGroupN.leftFieldY j g η := by
  have hc1 := diffAt_curve_Y (hf.contDiffAt.differentiableAt one_ne_zero) j (η := η)
  have hc2 := diffAt_curve_Y (hg.contDiffAt.differentiableAt one_ne_zero) j (η := η)
  rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def,
    HeisenbergGroupN.leftFieldY_def]
  exact (hc1.hasDerivAt.fun_add hc2.hasDerivAt).deriv

private theorem contDiff_one_leftFieldX_local {N : ℕ} (j : Fin N) {f : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)) :
    ContDiff ℝ 1 (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have heqF : (HeisenbergGroupN.leftFieldX j f ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : ProdSpace N ↦ fderiv ℝ F p (EuclideanSpace.single j 1, 0, 0) -
        2 * p.2.1 j * fderiv ℝ F p (0, 0, 1) := by
    ext p
    have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
    have hd : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
      rw [hξ]; exact hf.contDiffAt.differentiableAt two_ne_zero
    change HeisenbergGroupN.leftFieldX j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hd,
      HeisenbergGroupN.centralDeriv_eq_fderiv hd, hξ]; rfl
  rw [heqF]
  have hyj : ContDiff ℝ 1 (fun p : ProdSpace N ↦ p.2.1 j) := by
    have h : (fun p : ProdSpace N ↦ p.2.1 j) =
        fun p : ProdSpace N ↦ inner ℝ (EuclideanSpace.single j (1 : ℝ)) p.2.1 := by
      ext p; rw [EuclideanSpace.inner_single_left]; simp
    rw [h]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      (contDiff_fst.comp contDiff_snd)
  exact (hDF.clm_apply contDiff_const).sub
    ((contDiff_const.mul hyj).mul (hDF.clm_apply contDiff_const))

private theorem contDiff_one_leftFieldY_local {N : ℕ} (j : Fin N) {f : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)) :
    ContDiff ℝ 1 (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm) := by
  let F := f ∘ HeisenbergGroupN.equivProd.symm
  have hDF : ContDiff ℝ 1 (fderiv ℝ F) := hf.fderiv_right (m := 1) (by norm_num)
  have heqF : (HeisenbergGroupN.leftFieldY j f ∘ HeisenbergGroupN.equivProd.symm) =
      fun p : ProdSpace N ↦ fderiv ℝ F p (0, EuclideanSpace.single j 1, 0) +
        2 * p.1 j * fderiv ℝ F p (0, 0, 1) := by
    ext p
    have hξ := HeisenbergGroupN.equivProd.apply_symm_apply p
    have hd : DifferentiableAt ℝ F
        (HeisenbergGroupN.equivProd (HeisenbergGroupN.equivProd.symm p)) := by
      rw [hξ]; exact hf.contDiffAt.differentiableAt two_ne_zero
    change HeisenbergGroupN.leftFieldY j f (HeisenbergGroupN.equivProd.symm p) = _
    rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hd,
      HeisenbergGroupN.centralDeriv_eq_fderiv hd, hξ]; rfl
  rw [heqF]
  have hxj : ContDiff ℝ 1 (fun p : ProdSpace N ↦ p.1 j) := by
    have h : (fun p : ProdSpace N ↦ p.1 j) =
        fun p : ProdSpace N ↦ inner ℝ (EuclideanSpace.single j (1 : ℝ)) p.1 := by
      ext p; rw [EuclideanSpace.inner_single_left]; simp
    rw [h]
    exact (innerSL ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp contDiff_fst
  exact (hDF.clm_apply contDiff_const).add
    ((contDiff_const.mul hxj).mul (hDF.clm_apply contDiff_const))

/-- Additivity of `subLaplacian` on globally $C^2$ profiles on `HeisenbergGroupN N`. -/
theorem subLaplacian_add_of_contDiff {N : ℕ} {f g : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm))
    (hg : ContDiff ℝ 2 (g ∘ HeisenbergGroupN.equivProd.symm)) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun ζ ↦ f ζ + g ζ) η =
      HeisenbergGroupN.subLaplacian f η + HeisenbergGroupN.subLaplacian g η := by
  rw [HeisenbergGroupN.subLaplacian_def, HeisenbergGroupN.subLaplacian_def,
    HeisenbergGroupN.subLaplacian_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hXeq : HeisenbergGroupN.leftFieldX j (fun ζ ↦ f ζ + g ζ) =
      fun ζ ↦ HeisenbergGroupN.leftFieldX j f ζ + HeisenbergGroupN.leftFieldX j g ζ :=
    funext fun ζ ↦ leftFieldX_add_of_contDiff (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) j ζ
  have hYeq : HeisenbergGroupN.leftFieldY j (fun ζ ↦ f ζ + g ζ) =
      fun ζ ↦ HeisenbergGroupN.leftFieldY j f ζ + HeisenbergGroupN.leftFieldY j g ζ :=
    funext fun ζ ↦ leftFieldY_add_of_contDiff (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) j ζ
  rw [hXeq, hYeq,
    leftFieldX_add_of_contDiff (contDiff_one_leftFieldX_local j hf)
      (contDiff_one_leftFieldX_local j hg) j η,
    leftFieldY_add_of_contDiff (contDiff_one_leftFieldY_local j hf)
      (contDiff_one_leftFieldY_local j hg) j η]
  ring

/-- Chain rule for the sub-Laplacian of a real power $f^r$ of a strictly positive globally $C^2$
profile $f$ on `HeisenbergGroupN N`. -/
theorem subLaplacian_rpow_of_pos {N : ℕ} {f : HeisenbergGroupN N → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ HeisenbergGroupN.equivProd.symm)) (hf_pos : ∀ ζ, 0 < f ζ)
    (r : ℝ) (η : HeisenbergGroupN N) :
    HeisenbergGroupN.subLaplacian (fun ζ ↦ f ζ ^ r) η =
      r * (r - 1) * f η ^ (r - 2) * horizGradNormSq f η +
        r * f η ^ (r - 1) * HeisenbergGroupN.subLaplacian f η := by
  have hX1 : ∀ (q : ℝ) (j : Fin N) (ζ : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ ^ q) ζ =
        q * f ζ ^ (q - 1) * HeisenbergGroupN.leftFieldX j f ζ := fun q j ζ ↦ by
    have hcurve := diffAt_curve_X (hf.contDiffAt.differentiableAt two_ne_zero) j (η := ζ)
    have h0 : ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ζ := by ext <;> simp
    have hpos0 : f (ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩) ≠ 0 := by
      rw [h0]; exact (hf_pos ζ).ne'
    rw [HeisenbergGroupN.leftFieldX_def, deriv_rpow_const hcurve (Or.inl hpos0), h0,
      ← HeisenbergGroupN.leftFieldX_def]
    ring
  have hY1 : ∀ (q : ℝ) (j : Fin N) (ζ : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ ^ q) ζ =
        q * f ζ ^ (q - 1) * HeisenbergGroupN.leftFieldY j f ζ := fun q j ζ ↦ by
    have hcurve := diffAt_curve_Y (hf.contDiffAt.differentiableAt two_ne_zero) j (η := ζ)
    have h0 : ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ζ := by ext <;> simp
    have hpos0 : f (ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩) ≠ 0 := by
      rw [h0]; exact (hf_pos ζ).ne'
    rw [HeisenbergGroupN.leftFieldY_def, deriv_rpow_const hcurve (Or.inl hpos0), h0,
      ← HeisenbergGroupN.leftFieldY_def]
    ring
  have hrpow_cd : ∀ q : ℝ,
      ContDiff ℝ 2 ((fun ξ ↦ q * f ξ ^ (r - 1)) ∘ HeisenbergGroupN.equivProd.symm) := fun q ↦
    contDiff_const.mul (hf.rpow contDiff_const fun _ ↦ (hf_pos _).ne')
  have hXX : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ ^ r)) η =
        r * (r - 1) * f η ^ (r - 2) * HeisenbergGroupN.leftFieldX j f η ^ 2 +
          r * f η ^ (r - 1) * HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j f) η :=
    fun j ↦ by
      have heq1 : HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ ^ r) =
          fun ξ ↦ (r * f ξ ^ (r - 1)) * HeisenbergGroupN.leftFieldX j f ξ :=
        funext (hX1 r j)
      have hXf_d := ((contDiff_one_leftFieldX_local j hf).contDiffAt
        (x := HeisenbergGroupN.equivProd η)).differentiableAt one_ne_zero
      rw [heq1, leftFieldX_mul ((hrpow_cd r).contDiffAt.differentiableAt two_ne_zero) hXf_d j]
      have hconst_mul : HeisenbergGroupN.leftFieldX j (fun ξ ↦ r * f ξ ^ (r - 1)) η =
          r * HeisenbergGroupN.leftFieldX j (fun ξ ↦ f ξ ^ (r - 1)) η := by
        rw [HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldX_def, deriv_const_mul_field]
      rw [hconst_mul, hX1 (r - 1) j η]
      have hexp : r - 1 - 1 = r - 2 := by ring
      rw [hexp]; ring
  have hYY : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ ^ r)) η =
        r * (r - 1) * f η ^ (r - 2) * HeisenbergGroupN.leftFieldY j f η ^ 2 +
          r * f η ^ (r - 1) * HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j f) η :=
    fun j ↦ by
      have heq1 : HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ ^ r) =
          fun ξ ↦ (r * f ξ ^ (r - 1)) * HeisenbergGroupN.leftFieldY j f ξ :=
        funext (hY1 r j)
      have hYf_d := ((contDiff_one_leftFieldY_local j hf).contDiffAt
        (x := HeisenbergGroupN.equivProd η)).differentiableAt one_ne_zero
      rw [heq1, leftFieldY_mul ((hrpow_cd r).contDiffAt.differentiableAt two_ne_zero) hYf_d j]
      have hconst_mul : HeisenbergGroupN.leftFieldY j (fun ξ ↦ r * f ξ ^ (r - 1)) η =
          r * HeisenbergGroupN.leftFieldY j (fun ξ ↦ f ξ ^ (r - 1)) η := by
        rw [HeisenbergGroupN.leftFieldY_def, HeisenbergGroupN.leftFieldY_def, deriv_const_mul_field]
      rw [hconst_mul, hY1 (r - 1) j η]
      have hexp : r - 1 - 1 = r - 2 := by ring
      rw [hexp]; ring
  rw [HeisenbergGroupN.subLaplacian_def, horizGradNormSq_def, HeisenbergGroupN.subLaplacian_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hXX j, hYY j]; ring

/-! ### 2. Smooth Strictly Positive Shift -/

/-- Smooth strictly positive shift $\tilde{s}(t) = \phi(4t + 4) + (1 - \phi(4t + 4))(t + 1)$,
satisfying $\tilde{s}(t) \ge 1/4$ on $\mathbb{R}$ and $\tilde{s}(t) = t + 1$ for $t \ge -1/2$. -/
noncomputable def smoothShift (t : ℝ) : ℝ :=
  unitCutoff (4 * t + 4) + (1 - unitCutoff (4 * t + 4)) * (t + 1)

/-- `smoothShift` is bounded below by $1/4$ everywhere on $\mathbb{R}$. -/
theorem smoothShift_ge_quarter (t : ℝ) : 1 / 4 ≤ smoothShift t := by
  dsimp only [smoothShift]
  have h0 : 0 ≤ unitCutoff (4 * t + 4) := unitCutoff_nonneg _
  have h1 : unitCutoff (4 * t + 4) ≤ 1 := unitCutoff_le_one _
  rcases le_or_gt t (-3 / 4) with ht | ht
  · rw [unitCutoff_eq_one (by linarith)]; norm_num
  · nlinarith

/-- `smoothShift t` agrees identically with `t + 1` on $[-1/2, \infty)$. -/
theorem smoothShift_eq_add_one {t : ℝ} (ht : -1 / 2 ≤ t) : smoothShift t = t + 1 := by
  dsimp only [smoothShift]
  rw [unitCutoff_eq_zero (by linarith)]; ring

/-- `smoothShift` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_smoothShift : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) smoothShift := by
  have hlin : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t : ℝ ↦ 4 * t + 4) :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  exact (contDiff_unitCutoff.comp hlin).add
    ((contDiff_const.sub (contDiff_unitCutoff.comp hlin)).mul (contDiff_id.add contDiff_const))

/-! ### 3. Interior Boundary Cutoffs and Classical-to-Weak Half-Space Bridge -/

private theorem signedRpow_one (x : ℝ) : signedRpow x 1 = x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [signedRpow_of_neg hx, Real.rpow_one, neg_neg]
  · simp
  · rw [signedRpow_of_pos hx, Real.rpow_one]

private theorem exists_unitCutoff_deriv_le :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ∀ t : ℝ, |deriv unitCutoff t| ≤ M₁ ∧ |deriv (deriv unitCutoff) t| ≤ M₂ := by
  have huc2 : ContDiff ℝ 2 unitCutoff :=
    contDiff_unitCutoff.of_le (WithTop.coe_le_coe.mpr le_top)
  have huc3 : ContDiff ℝ 3 unitCutoff :=
    contDiff_unitCutoff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd_d1 : ContDiff ℝ 1 (deriv unitCutoff) :=
    (huc2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hcd_d2 : ContDiff ℝ 2 (deriv unitCutoff) :=
    (huc3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
  have hd1 : Continuous (deriv unitCutoff) := hcd_d1.continuous
  have hd2 : Continuous (deriv (deriv unitCutoff)) :=
    ((hcd_d2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).continuous
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hd1.continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 2) hd2.continuousOn
  refine ⟨max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht0 : t < 0
  · have hev : unitCutoff =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht0] with s hs
      exact unitCutoff_eq_one (le_trans hs.le zero_le_one)
    have hev1 : deriv unitCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      have hev' : ∀ᶠ s in 𝓝 t, unitCutoff =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
        eventually_eventually_nhds.mpr hev
      filter_upwards [hev'] with s hs
      rw [Filter.EventuallyEq.deriv_eq hs]; simp
    rw [hev.deriv_eq, hev1.deriv_eq]; simp
  · by_cases ht2 : 2 < t
    · have hev : unitCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht2] with s hs; exact unitCutoff_eq_zero hs.le
      have hev1 : deriv unitCutoff =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        have hev' : ∀ᶠ s in 𝓝 t, unitCutoff =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
          eventually_eventually_nhds.mpr hev
        filter_upwards [hev'] with s hs
        rw [Filter.EventuallyEq.deriv_eq hs]; simp
      rw [hev.deriv_eq, hev1.deriv_eq]; simp
    · have hmem : t ∈ Icc (0 : ℝ) 2 := ⟨not_lt.mp ht0, not_lt.mp ht2⟩
      exact ⟨(Real.norm_eq_abs _ ▸ hB₁ t hmem).trans (le_max_left _ _),
        (Real.norm_eq_abs _ ▸ hB₂ t hmem).trans (le_max_left _ _)⟩

private theorem contDiff_affineWeight_zero {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    ContDiff ℝ 2 (affineWeight a b c 0 ∘ HeisenbergGroupN.equivProd.symm) := by
  have ha : ContDiff ℝ 2 (fun q : ProdSpace N ↦ inner ℝ a q.1) :=
    (innerSL ℝ a).contDiff.comp contDiff_fst
  have hb : ContDiff ℝ 2 (fun q : ProdSpace N ↦ inner ℝ b q.2.1) :=
    (innerSL ℝ b).contDiff.comp (contDiff_fst.comp contDiff_snd)
  have hc : ContDiff ℝ 2 (fun q : ProdSpace N ↦ c * q.2.2) :=
    contDiff_const.mul (contDiff_snd.comp contDiff_snd)
  exact ((ha.add hb).add hc).add contDiff_const

private theorem continuous_affineWeight_zero {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) :
    Continuous (affineWeight a b c 0) := by
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hτ : Continuous (fun η : HeisenbergGroupN N ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have heq : affineWeight a b c 0 = fun η ↦ inner ℝ a η.x + inner ℝ b η.y + c * η.τ + 0 :=
    funext fun η ↦ affineWeight_def a b c 0 η
  rw [heq]
  exact (((continuous_const.inner hx).add (continuous_const.inner hy)).add
    (continuous_const.mul hτ)).add continuous_const

private noncomputable def interiorCutoff {N : ℕ} (a b : EuclideanSpace ℝ (Fin N)) (c ε : ℝ)
    (η : HeisenbergGroupN N) : ℝ :=
  1 - unitCutoff (affineWeight a b c 0 η / ε)

private theorem continuous_interiorCutoff {N : ℕ} (a b : EuclideanSpace ℝ (Fin N)) (c ε : ℝ) :
    Continuous (interiorCutoff a b c ε) :=
  continuous_const.sub
    (contDiff_unitCutoff.continuous.comp ((continuous_affineWeight_zero a b c).div_const ε))

private theorem contDiff_interiorCutoff {N : ℕ} (a b : EuclideanSpace ℝ (Fin N)) (c ε : ℝ) :
    ContDiff ℝ 2 (interiorCutoff a b c ε ∘ HeisenbergGroupN.equivProd.symm) := by
  have huc2 : ContDiff ℝ 2 unitCutoff :=
    contDiff_unitCutoff.of_le (WithTop.coe_le_coe.mpr le_top)
  exact contDiff_const.sub (huc2.comp ((contDiff_affineWeight_zero a b c).div_const ε))

private theorem interiorCutoff_bounds {N : ℕ} (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    {ε : ℝ} (hε : 0 < ε) {M₁ M₂ : ℝ}
    (hM : ∀ t : ℝ, |deriv unitCutoff t| ≤ M₁ ∧ |deriv (deriv unitCutoff) t| ≤ M₂)
    (η : HeisenbergGroupN N) :
    horizGradNorm (interiorCutoff a b c ε) η ≤
        M₁ * ε⁻¹ * horizGradNorm (affineWeight a b c 0) η ∧
      |HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η| ≤
        M₂ * (ε⁻¹) ^ 2 * horizGradNormSq (affineWeight a b c 0) η := by
  let g : ℝ → ℝ := fun t ↦ 1 - unitCutoff (t * ε⁻¹)
  have huc1 : ContDiff ℝ 1 unitCutoff :=
    contDiff_unitCutoff.of_le (WithTop.coe_le_coe.mpr le_top)
  have huc2 : ContDiff ℝ 2 unitCutoff :=
    contDiff_unitCutoff.of_le (WithTop.coe_le_coe.mpr le_top)
  have hg1 : ∀ t : ℝ, HasDerivAt g (-(deriv unitCutoff (t * ε⁻¹) * ε⁻¹)) t := fun t ↦ by
    have hmul : HasDerivAt (fun s : ℝ ↦ s * ε⁻¹) ε⁻¹ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ε⁻¹
    have huc := ((huc1.differentiable one_ne_zero) (t * ε⁻¹)).hasDerivAt
    simpa [g] using (huc.comp t hmul).const_sub (1 : ℝ)
  have hg_d1 : deriv g = fun t ↦ -(deriv unitCutoff (t * ε⁻¹) * ε⁻¹) :=
    funext fun t ↦ (hg1 t).deriv
  have hg_has : ∀ t : ℝ, HasDerivAt g (deriv g t) t := fun t ↦
    (hg1 t).congr_deriv (congrFun hg_d1 t).symm
  have hd_uc : Differentiable ℝ (deriv unitCutoff) :=
    ((huc2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const).differentiable one_ne_zero
  have hg2 : ∀ t : ℝ, HasDerivAt (deriv g)
      (-(deriv (deriv unitCutoff) (t * ε⁻¹) * (ε⁻¹) ^ 2)) t := fun t ↦ by
    rw [hg_d1]
    have hmul : HasDerivAt (fun s : ℝ ↦ s * ε⁻¹) ε⁻¹ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ε⁻¹
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv unitCutoff (s * ε⁻¹))
        (deriv (deriv unitCutoff) (t * ε⁻¹) * ε⁻¹) t := by
      change HasDerivAt ((deriv unitCutoff) ∘ fun s : ℝ ↦ s * ε⁻¹) _ t
      exact (hd_uc (t * ε⁻¹)).hasDerivAt.comp t hmul
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv unitCutoff (s * ε⁻¹) * ε⁻¹)
        (deriv (deriv unitCutoff) (t * ε⁻¹) * (ε⁻¹) ^ 2) t := by
      simpa only [mul_assoc, sq] using h1.mul_const ε⁻¹
    exact h2.fun_neg
  have hg2_d : deriv (deriv g) = fun t ↦ -(deriv (deriv unitCutoff) (t * ε⁻¹) * (ε⁻¹) ^ 2) :=
    funext fun t ↦ (hg2 t).deriv
  have hg2_has : ∀ t : ℝ, HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t ↦
    (hg2 t).congr_deriv (congrFun hg2_d t).symm
  have hX1 : ∀ (j : Fin N) (ζ : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldX j (interiorCutoff a b c ε) ζ =
        deriv g (affineWeight a b c 0 ζ) * (a j - 2 * c * ζ.y j) := fun j ζ ↦ by
    have hcurve : (fun s : ℝ ↦ interiorCutoff a b c ε (ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s ↦ g (affineWeight a b c 0 ζ + (a j - 2 * c * ζ.y j) * s) := by
      ext s
      simp only [interiorCutoff, g, div_eq_mul_inv, affineWeight_def, HeisenbergGroupN.mul_x,
        HeisenbergGroupN.mul_y, HeisenbergGroupN.mul_τ, add_zero, inner_add_right,
        real_inner_smul_right, EuclideanSpace.inner_single_right, inner_zero_right, zero_sub,
        real_inner_smul_left, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
      congr 2; ring
    rw [HeisenbergGroupN.leftFieldX_def, hcurve]
    have haff : HasDerivAt (fun s : ℝ ↦ affineWeight a b c 0 ζ + (a j - 2 * c * ζ.y j) * s)
        (a j - 2 * c * ζ.y j) 0 := by
      simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (a j - 2 * c * ζ.y j)).const_add
          (affineWeight a b c 0 ζ)
    change deriv (g ∘ fun s ↦ affineWeight a b c 0 ζ + (a j - 2 * c * ζ.y j) * s) 0 = _
    simpa only [mul_zero, add_zero] using ((hg_has _).comp (0 : ℝ) haff).deriv
  have hY1 : ∀ (j : Fin N) (ζ : HeisenbergGroupN N),
      HeisenbergGroupN.leftFieldY j (interiorCutoff a b c ε) ζ =
        deriv g (affineWeight a b c 0 ζ) * (b j + 2 * c * ζ.x j) := fun j ζ ↦ by
    have hcurve : (fun s : ℝ ↦ interiorCutoff a b c ε (ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s ↦ g (affineWeight a b c 0 ζ + (b j + 2 * c * ζ.x j) * s) := by
      ext s
      simp only [interiorCutoff, g, div_eq_mul_inv, affineWeight_def, HeisenbergGroupN.mul_x,
        HeisenbergGroupN.mul_y, HeisenbergGroupN.mul_τ, add_zero, inner_add_right,
        real_inner_smul_right, EuclideanSpace.inner_single_right, inner_zero_left, sub_zero,
        starRingEnd_apply, star_trivial]
      congr 2; ring
    rw [HeisenbergGroupN.leftFieldY_def, hcurve]
    have haff : HasDerivAt (fun s : ℝ ↦ affineWeight a b c 0 ζ + (b j + 2 * c * ζ.x j) * s)
        (b j + 2 * c * ζ.x j) 0 := by
      simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (b j + 2 * c * ζ.x j)).const_add
          (affineWeight a b c 0 ζ)
    change deriv (g ∘ fun s ↦ affineWeight a b c 0 ζ + (b j + 2 * c * ζ.x j) * s) 0 = _
    simpa only [mul_zero, add_zero] using ((hg_has _).comp (0 : ℝ) haff).deriv
  have hX2 : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j (interiorCutoff a b c ε)) η =
        deriv (deriv g) (affineWeight a b c 0 η) * (a j - 2 * c * η.y j) ^ 2 := fun j ↦ by
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j (interiorCutoff a b c ε)
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
        fun s ↦ deriv g (affineWeight a b c 0 η + (a j - 2 * c * η.y j) * s) *
          (a j - 2 * c * η.y j) := by
      ext s; rw [hX1]
      simp only [affineWeight_def, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
        HeisenbergGroupN.mul_τ, add_zero, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, inner_zero_right, zero_sub, real_inner_smul_left,
        EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial]
      congr 2; ring
    rw [HeisenbergGroupN.leftFieldX_def, hcurve]
    have haff : HasDerivAt (fun s : ℝ ↦ affineWeight a b c 0 η + (a j - 2 * c * η.y j) * s)
        (a j - 2 * c * η.y j) 0 := by
      simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (a j - 2 * c * η.y j)).const_add
          (affineWeight a b c 0 η)
    change deriv (fun y ↦ (deriv g ∘ fun s ↦ affineWeight a b c 0 η + (a j - 2 * c * η.y j) * s) y *
      (a j - 2 * c * η.y j)) 0 = _
    simpa only [mul_zero, add_zero, mul_assoc, sq] using
      (((hg2_has _).comp (0 : ℝ) haff).mul_const (a j - 2 * c * η.y j)).deriv
  have hY2 : ∀ j : Fin N,
      HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j (interiorCutoff a b c ε)) η =
        deriv (deriv g) (affineWeight a b c 0 η) * (b j + 2 * c * η.x j) ^ 2 := fun j ↦ by
    have hcurve : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j (interiorCutoff a b c ε)
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
        fun s ↦ deriv g (affineWeight a b c 0 η + (b j + 2 * c * η.x j) * s) *
          (b j + 2 * c * η.x j) := by
      ext s; rw [hY1]
      simp only [affineWeight_def, HeisenbergGroupN.mul_x, HeisenbergGroupN.mul_y,
        HeisenbergGroupN.mul_τ, add_zero, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, inner_zero_left, sub_zero, starRingEnd_apply,
        star_trivial]
      congr 2; ring
    rw [HeisenbergGroupN.leftFieldY_def, hcurve]
    have haff : HasDerivAt (fun s : ℝ ↦ affineWeight a b c 0 η + (b j + 2 * c * η.x j) * s)
        (b j + 2 * c * η.x j) 0 := by
      simpa only [mul_one] using
        ((hasDerivAt_id' (0 : ℝ)).const_mul (b j + 2 * c * η.x j)).const_add
          (affineWeight a b c 0 η)
    change deriv (fun y ↦ (deriv g ∘ fun s ↦ affineWeight a b c 0 η + (b j + 2 * c * η.x j) * s) y *
      (b j + 2 * c * η.x j)) 0 = _
    simpa only [mul_zero, add_zero, mul_assoc, sq] using
      (((hg2_has _).comp (0 : ℝ) haff).mul_const (b j + 2 * c * η.x j)).deriv
  have hgrad_eq : horizGradNorm (interiorCutoff a b c ε) η =
      |deriv g (affineWeight a b c 0 η)| * horizGradNorm (affineWeight a b c 0) η := by
    rw [horizGradNorm_def, horizGradNorm_def, horizGradNormSq_def, horizGradNormSq_def]
    have hsum : (∑ j : Fin N, (HeisenbergGroupN.leftFieldX j (interiorCutoff a b c ε) η ^ 2 +
        HeisenbergGroupN.leftFieldY j (interiorCutoff a b c ε) η ^ 2)) =
        deriv g (affineWeight a b c 0 η) ^ 2 *
          ∑ j : Fin N, (HeisenbergGroupN.leftFieldX j (affineWeight a b c 0) η ^ 2 +
            HeisenbergGroupN.leftFieldY j (affineWeight a b c 0) η ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hX1, hY1, leftFieldX_affineWeight, leftFieldY_affineWeight]; ring
    rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hlap_eq : HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η =
      deriv (deriv g) (affineWeight a b c 0 η) * horizGradNormSq (affineWeight a b c 0) η := by
    rw [HeisenbergGroupN.subLaplacian_def, horizGradNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hX2, hY2, leftFieldX_affineWeight, leftFieldY_affineWeight]; ring
  have hd1_le : |deriv g (affineWeight a b c 0 η)| ≤ M₁ * ε⁻¹ := by
    rw [hg_d1, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    exact mul_le_mul_of_nonneg_right (hM _).1 (inv_nonneg.mpr hε.le)
  have hd2_le : |deriv (deriv g) (affineWeight a b c 0 η)| ≤ M₂ * (ε⁻¹) ^ 2 := by
    rw [hg2_d, abs_neg, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hε) 2)]
    exact mul_le_mul_of_nonneg_right (hM _).2 (sq_nonneg _)
  exact ⟨hgrad_eq ▸ mul_le_mul_of_nonneg_right hd1_le (horizGradNorm_nonneg _ _),
    by rw [hlap_eq, abs_mul, abs_of_nonneg (horizGradNormSq_nonneg _ _)];
       exact mul_le_mul_of_nonneg_right hd2_le (horizGradNormSq_nonneg _ _)⟩

private theorem affineWeight_symm_add_smul {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) (v₀ : ProdSpace N)
    (hv₀ : inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2 = 1)
    (q : ProdSpace N) (t : ℝ) :
    affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm (q + t • v₀)) =
      affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q) + t := by
  simp only [affineWeight_def, HeisenbergGroupN.equivProd_symm_apply, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, inner_add_right, real_inner_smul_right, smul_eq_mul, add_zero]
  calc inner ℝ a q.1 + t * inner ℝ a v₀.1 + (inner ℝ b q.2.1 + t * inner ℝ b v₀.2.1) +
        c * (q.2.2 + t * v₀.2.2)
      = (inner ℝ a q.1 + inner ℝ b q.2.1 + c * q.2.2) +
          t * (inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2) := by ring
    _ = (inner ℝ a q.1 + inner ℝ b q.2.1 + c * q.2.2) + t := by rw [hv₀, mul_one]

private theorem proj_mem_frontier_affineHalfSpace {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) (v₀ : ProdSpace N)
    (hv₀ : inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2 = 1) (q : ProdSpace N) :
    HeisenbergGroupN.equivProd.symm
      (q - (affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q)) • v₀) ∈
        frontier (affineHalfSpace a b c 0) := by
  let tq := affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q)
  let q₀ := q - tq • v₀
  let η₀ := HeisenbergGroupN.equivProd.symm q₀
  have h0_val : affineWeight a b c 0 η₀ = 0 := by
    have h1 := affineWeight_symm_add_smul a b c v₀ hv₀ q (-tq)
    simpa only [η₀, q₀, tq, sub_eq_add_neg, neg_smul, add_neg_cancel] using h1
  have hnot_Ω : η₀ ∉ affineHalfSpace a b c 0 := by
    rw [affineHalfSpace_def]
    change ¬ 0 < affineWeight a b c 0 η₀
    rw [h0_val]; exact lt_irrefl 0
  have hclos : η₀ ∈ closure (affineHalfSpace a b c 0) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hcont_c : Continuous (fun t : ℝ ↦ HeisenbergGroupN.homeomorphProd.symm (q₀ + t • v₀)) :=
      HeisenbergGroupN.homeomorphProd.symm.continuous.comp (by fun_prop)
    have hc0 : HeisenbergGroupN.homeomorphProd.symm (q₀ + (0 : ℝ) • v₀) = η₀ := by simp [η₀]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_c.continuousAt (x := (0 : ℝ))) r hr
    have hdist_half : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
    refine ⟨HeisenbergGroupN.homeomorphProd.symm (q₀ + (δ / 2) • v₀), ?_, ?_⟩
    · rw [affineHalfSpace_def]
      change 0 < affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm (q₀ + (δ / 2) • v₀))
      rw [affineWeight_symm_add_smul a b c v₀ hv₀ q₀ (δ / 2), h0_val, zero_add]
      exact half_pos hδ_pos
    · rw [dist_comm, ← hc0]
      exact hδ hdist_half
  rw [(isOpen_affineHalfSpace a b c 0).frontier_eq]
  exact ⟨hclos, hnot_Ω⟩

private theorem contDiff_interiorCutoff_mul_admissible {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) {ψ : HeisenbergGroupN N → ℝ}
    (hψ : IsAdmissibleTest (affineHalfSpace a b c 0) ψ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 ((fun η ↦ interiorCutoff a b c ε η * ψ η) ∘ HeisenbergGroupN.equivProd.symm) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  rcases lt_or_ge (affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q)) ε with hlt | hge
  · have hopen_lt : IsOpen
        {q' : ProdSpace N | affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q') < ε} :=
      isOpen_lt (contDiff_affineWeight_zero a b c).continuous continuous_const
    have hev0 : ((fun η ↦ interiorCutoff a b c ε η * ψ η) ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 q]
        0 := by
      filter_upwards [hopen_lt.mem_nhds hlt] with q' hq'
      have huc1 : unitCutoff (affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q') / ε) = 1 :=
        unitCutoff_eq_one ((div_le_one hε).mpr (le_of_lt hq'))
      change (1 - unitCutoff (affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q') / ε)) * _ =
        0
      rw [huc1, sub_self, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev0
  · have hq_mem : q ∈ HeisenbergGroupN.equivProd '' affineHalfSpace a b c 0 :=
      ⟨HeisenbergGroupN.equivProd.symm q, by
        rw [affineHalfSpace_def]
        change 0 < affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q)
        linarith,
        HeisenbergGroupN.equivProd.apply_symm_apply q⟩
    have hopen_im : IsOpen (HeisenbergGroupN.equivProd '' affineHalfSpace a b c 0) :=
      HeisenbergGroupN.homeomorphProd.isOpenMap _ (isOpen_affineHalfSpace a b c 0)
    have hψ_at : ContDiffAt ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm) q :=
      hψ.2.2.2.2.1.contDiffAt (hopen_im.mem_nhds hq_mem)
    exact (contDiff_interiorCutoff a b c ε).contDiffAt.mul hψ_at

private theorem affineHalfSpace_eps_ineq {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ)
    {u ψ : HeisenbergGroupN N → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ HeisenbergGroupN.equivProd.symm))
    (hpde : ∀ η ∈ affineHalfSpace a b c 0,
      HeisenbergGroupN.subLaplacian u η + HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p ≤ 0)
    (hψ : IsAdmissibleTest (affineHalfSpace a b c 0) ψ) {ε : ℝ} (hε : 0 < ε) :
    ∫ η in affineHalfSpace a b c 0,
        HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * (interiorCutoff a b c ε η * ψ η) ≤
      -∫ η in affineHalfSpace a b c 0,
        u η * HeisenbergGroupN.subLaplacian (fun ξ ↦ interiorCutoff a b c ε ξ * ψ ξ) η := by
  let ψε : HeisenbergGroupN N → ℝ := fun ξ ↦ interiorCutoff a b c ε ξ * ψ ξ
  have hψε_cd : ContDiff ℝ 2 (ψε ∘ HeisenbergGroupN.equivProd.symm) :=
    contDiff_interiorCutoff_mul_admissible a b c hψ hε
  have hψε_supp : HasCompactSupport ψε := hψ.2.1.mul_left
  have hibp := integral_mul_subLaplacian_eq hu hψε_cd hψε_supp
  have hout_Ω : ∀ η ∉ affineHalfSpace a b c 0,
      ψε η = 0 ∧ HeisenbergGroupN.subLaplacian ψε η = 0 := by
    intro η hη
    have hw_le : affineWeight a b c 0 η ≤ 0 := by
      rw [affineHalfSpace_def] at hη
      exact not_lt.mp hη
    have hw_lt : affineWeight a b c 0 η < ε := hw_le.trans_lt hε
    have hev0 : ψε =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
      filter_upwards [((continuous_affineWeight_zero a b c).continuousAt (x := η)).eventually
        (Iio_mem_nhds hw_lt)] with ζ hζ
      have huc1 : unitCutoff (affineWeight a b c 0 ζ / ε) = 1 :=
        unitCutoff_eq_one ((div_le_one hε).mpr (mem_Iio.mp hζ).le)
      dsimp only [ψε, interiorCutoff]
      rw [huc1, sub_self, zero_mul]
    exact ⟨hev0.self_of_nhds, subLaplacian_zero_of_ev_const hev0⟩
  have hset1 : ∫ η in affineHalfSpace a b c 0, u η * HeisenbergGroupN.subLaplacian ψε η =
      ∫ η, u η * HeisenbergGroupN.subLaplacian ψε η :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ by simp [(hout_Ω η hη).2]
  have hset2 : ∫ η in affineHalfSpace a b c 0, HeisenbergGroupN.subLaplacian u η * ψε η =
      ∫ η, HeisenbergGroupN.subLaplacian u η * ψε η :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun η hη ↦ by simp [(hout_Ω η hη).1]
  have hpt : ∀ η ∈ affineHalfSpace a b c 0,
      HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψε η ≤
        -(HeisenbergGroupN.subLaplacian u η * ψε η) := fun η hη ↦ by
    have hnn : 0 ≤ ψε η :=
      mul_nonneg (sub_nonneg.mpr (unitCutoff_le_one _)) (hψ.2.2.1 η)
    have h1 := mul_le_mul_of_nonneg_right (hpde η hη) hnn
    linarith
  have hu_cont : Continuous u := by
    have hu_eq : u = (u ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := by
      ext η; rfl
    rw [hu_eq]; exact hu.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
    rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
      funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
    exact Continuous.dist continuous_id continuous_const
  have hψε_cont : Continuous ψε := (continuous_interiorCutoff a b c ε).mul hψ.continuous
  have hint1 : IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψε η)
      (affineHalfSpace a b c 0) volume := by
    have hc : Continuous (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψε η) :=
      ((hkn_cont.rpow_const fun _ ↦ Or.inr hγ).mul
        ((hu_cont.abs).rpow_const fun _ ↦ Or.inr hp.le)).mul hψε_cont
    exact (hc.integrable_of_hasCompactSupport hψε_supp.mul_left).integrableOn
  have hint2 : IntegrableOn
      (fun η ↦ -(HeisenbergGroupN.subLaplacian u η * ψε η))
      (affineHalfSpace a b c 0) volume := by
    have hc : Continuous (fun η ↦ -(HeisenbergGroupN.subLaplacian u η * ψε η)) :=
      ((continuous_subLaplacian_of_contDiff hu).mul hψε_cont).neg
    exact (hc.integrable_of_hasCompactSupport hψε_supp.mul_left.neg).integrableOn
  calc ∫ η in affineHalfSpace a b c 0, HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψε η
      ≤ ∫ η in affineHalfSpace a b c 0, -(HeisenbergGroupN.subLaplacian u η * ψε η) :=
        setIntegral_mono_on hint1 hint2 (isOpen_affineHalfSpace a b c 0).measurableSet hpt
    _ = -∫ η in affineHalfSpace a b c 0, HeisenbergGroupN.subLaplacian u η * ψε η := integral_neg _
    _ = -∫ η in affineHalfSpace a b c 0, u η * HeisenbergGroupN.subLaplacian ψε η := by
        rw [hset2, ← hibp, hset1]

private theorem horizGradNorm_le_of_fderiv_le {N : ℕ} {ψ : HeisenbergGroupN N → ℝ}
    (hψ1 : ContDiff ℝ 1 (ψ ∘ HeisenbergGroupN.equivProd.symm))
    {B_K η_tol : ℝ} (hB_nn : 0 ≤ B_K) (hη_nn : 0 ≤ η_tol) {η : HeisenbergGroupN N}
    (hη_B : HeisenbergGroupN.koranyiNorm η ≤ B_K)
    (hDF_q : ‖fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η)‖ ≤
      η_tol) :
    horizGradNorm ψ η ≤ (2 * B_K + 1) * (2 * (N : ℝ) + 1) * η_tol := by
  let FP := ψ ∘ HeisenbergGroupN.equivProd.symm
  let q := HeisenbergGroupN.equivProd η
  have hd_ψ : DifferentiableAt ℝ FP q := (hψ1.differentiable one_ne_zero) q
  have hx_le : ∀ j : Fin N, |η.x j| ≤ B_K := fun j ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le η.x j).trans
      ((HeisenbergGroupN.norm_x_le_koranyiNorm η).trans hη_B)
  have hy_le : ∀ j : Fin N, |η.y j| ≤ B_K := fun j ↦
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le η.y j).trans
      ((HeisenbergGroupN.norm_y_le_koranyiNorm η).trans hη_B)
  have h1_z : |fderiv ℝ FP q (0, 0, 1)| ≤ η_tol := by
    refine (ContinuousLinearMap.le_opNorm (fderiv ℝ FP q) _).trans ?_
    have hnv : ‖(((0 : EuclideanSpace ℝ (Fin N)), (0 : EuclideanSpace ℝ (Fin N)),
        (1 : ℝ)) : ProdSpace N)‖ ≤ 1 := by simp [Prod.norm_def]
    nlinarith [norm_nonneg (fderiv ℝ FP q)]
  have hX_le : ∀ j : Fin N, |HeisenbergGroupN.leftFieldX j ψ η| ≤
      (2 * B_K + 1) * η_tol := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldX_eq_fderiv j hd_ψ,
      HeisenbergGroupN.centralDeriv_eq_fderiv hd_ψ, sub_eq_add_neg]
    have h1 : |fderiv ℝ FP q (EuclideanSpace.single j 1, 0, 0)| ≤ η_tol := by
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ FP q) _).trans ?_
      have hnv : ‖((EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)),
          (0 : ℝ)) : ProdSpace N)‖ ≤ 1 := by simp [Prod.norm_def]
      nlinarith [norm_nonneg (fderiv ℝ FP q)]
    have hprod : |-(2 * η.y j * fderiv ℝ FP q (0, 0, 1))| ≤ 2 * B_K * η_tol := by
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hy_le j) zero_le_two) h1_z
        (abs_nonneg _) (by positivity)
    calc |fderiv ℝ FP q (EuclideanSpace.single j 1, 0, 0) +
            -(2 * η.y j * fderiv ℝ FP q (0, 0, 1))|
        ≤ η_tol + 2 * B_K * η_tol := (abs_add_le _ _).trans (add_le_add h1 hprod)
      _ = (2 * B_K + 1) * η_tol := by ring
  have hY_le : ∀ j : Fin N, |HeisenbergGroupN.leftFieldY j ψ η| ≤
      (2 * B_K + 1) * η_tol := fun j ↦ by
    rw [HeisenbergGroupN.leftFieldY_eq_fderiv j hd_ψ,
      HeisenbergGroupN.centralDeriv_eq_fderiv hd_ψ]
    have h1 : |fderiv ℝ FP q (0, EuclideanSpace.single j 1, 0)| ≤ η_tol := by
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ FP q) _).trans ?_
      have hnv : ‖(((0 : EuclideanSpace ℝ (Fin N)), EuclideanSpace.single j (1 : ℝ),
          (0 : ℝ)) : ProdSpace N)‖ ≤ 1 := by simp [Prod.norm_def]
      nlinarith [norm_nonneg (fderiv ℝ FP q)]
    have hprod : |2 * η.x j * fderiv ℝ FP q (0, 0, 1)| ≤ 2 * B_K * η_tol := by
      rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hx_le j) zero_le_two) h1_z
        (abs_nonneg _) (by positivity)
    calc |fderiv ℝ FP q (0, EuclideanSpace.single j 1, 0) +
            2 * η.x j * fderiv ℝ FP q (0, 0, 1)|
        ≤ η_tol + 2 * B_K * η_tol := (abs_add_le _ _).trans (add_le_add h1 hprod)
      _ = (2 * B_K + 1) * η_tol := by ring
  have hsq_le : horizGradNormSq ψ η ≤ ((2 * B_K + 1) * (2 * (N : ℝ) + 1) * η_tol) ^ 2 := by
    rw [horizGradNormSq_def]
    have hterm : ∀ j : Fin N,
        HeisenbergGroupN.leftFieldX j ψ η ^ 2 + HeisenbergGroupN.leftFieldY j ψ η ^ 2 ≤
          2 * ((2 * B_K + 1) * η_tol) ^ 2 := fun j ↦ by
      have hx2 : HeisenbergGroupN.leftFieldX j ψ η ^ 2 ≤ ((2 * B_K + 1) * η_tol) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hX_le j) 2
      have hy2 : HeisenbergGroupN.leftFieldY j ψ η ^ 2 ≤ ((2 * B_K + 1) * η_tol) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_le j) 2
      linarith
    calc (∑ j : Fin N, _)
        ≤ ∑ _ : Fin N, 2 * ((2 * B_K + 1) * η_tol) ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 2 * (N : ℝ) * ((2 * B_K + 1) * η_tol) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ (2 * (N : ℝ) + 1) ^ 2 * ((2 * B_K + 1) * η_tol) ^ 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) (sq_nonneg _)
      _ = ((2 * B_K + 1) * (2 * (N : ℝ) + 1) * η_tol) ^ 2 := by ring
  rw [horizGradNorm_def]
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

private theorem affineHalfSpace_comm_integral_eq_strip {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) (u ψ : HeisenbergGroupN N → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hA_meas : MeasurableSet
      {η ∈ tsupport ψ | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε}) :
    (∫ η in affineHalfSpace a b c 0,
        u η * (2 * horizGradInner (interiorCutoff a b c ε) ψ η +
          ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η)) =
      ∫ η in {η ∈ tsupport ψ | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε},
        u η * (2 * horizGradInner (interiorCutoff a b c ε) ψ η +
          ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η) := by
  let A := {η ∈ tsupport ψ | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε}
  let comm : HeisenbergGroupN N → ℝ := fun η ↦
    u η * (2 * horizGradInner (interiorCutoff a b c ε) ψ η +
      ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η)
  have h_outside_ΩA : ∀ η ∈ affineHalfSpace a b c 0 \ A, comm η = 0 := by
    rintro η ⟨hηΩ, hηA⟩
    by_cases hηK : η ∈ tsupport ψ
    · have hw_pos : 0 < affineWeight a b c 0 η := by
        rw [affineHalfSpace_def] at hηΩ; exact hηΩ
      have hw_gt : 2 * ε < affineWeight a b c 0 η := by
        by_contra hle; exact hηA ⟨hηK, hw_pos.le, not_lt.mp hle⟩
      have hev1 : interiorCutoff a b c ε =ᶠ[𝓝 η] fun _ ↦ (1 : ℝ) := by
        filter_upwards [((continuous_affineWeight_zero a b c).continuousAt (x := η)).eventually
          (Ioi_mem_nhds hw_gt)] with ζ hζ
        have hge2 : 2 ≤ affineWeight a b c 0 ζ / ε := (le_div_iff₀ hε).mpr (mem_Ioi.mp hζ).le
        dsimp only [interiorCutoff]
        rw [unitCutoff_eq_zero hge2, sub_zero]
      have hg0 : horizGradNorm (interiorCutoff a b c ε) η = 0 :=
        horizGradNorm_zero_of_ev_const hev1
      have hlap0 : HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η = 0 :=
        subLaplacian_zero_of_ev_const hev1
      have hin0 : horizGradInner (interiorCutoff a b c ε) ψ η = 0 := by
        have := abs_horizGradInner_le (interiorCutoff a b c ε) ψ η
        rw [hg0, zero_mul] at this; exact abs_nonpos_iff.mp this
      simp [comm, hin0, hlap0]
    · have hev0 : ψ =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hηK
      have hg0 : horizGradNorm ψ η = 0 := horizGradNorm_zero_of_ev_const hev0
      have hin0 : horizGradInner (interiorCutoff a b c ε) ψ η = 0 := by
        have := abs_horizGradInner_le (interiorCutoff a b c ε) ψ η
        rw [hg0, mul_zero] at this; exact abs_nonpos_iff.mp this
      simp [comm, hev0.self_of_nhds, hin0]
  have h_A_diff_Ω : ∀ η ∈ A \ affineHalfSpace a b c 0, comm η = 0 := by
    rintro η ⟨⟨_, _, _⟩, hnotΩ⟩
    have hw0 : affineWeight a b c 0 η ≤ 0 := by
      rw [affineHalfSpace_def] at hnotΩ; exact not_lt.mp hnotΩ
    have hw_lt : affineWeight a b c 0 η < ε := hw0.trans_lt hε
    have hev0 : interiorCutoff a b c ε =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := by
      filter_upwards [((continuous_affineWeight_zero a b c).continuousAt (x := η)).eventually
        (Iio_mem_nhds hw_lt)] with ζ hζ
      have hle1 : affineWeight a b c 0 ζ / ε ≤ 1 := (div_le_one hε).mpr (mem_Iio.mp hζ).le
      dsimp only [interiorCutoff]
      rw [unitCutoff_eq_one hle1, sub_self]
    have hg0 : horizGradNorm (interiorCutoff a b c ε) η = 0 :=
      horizGradNorm_zero_of_ev_const hev0
    have hlap0 : HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η = 0 :=
      subLaplacian_zero_of_ev_const hev0
    have hin0 : horizGradInner (interiorCutoff a b c ε) ψ η = 0 := by
      have := abs_horizGradInner_le (interiorCutoff a b c ε) ψ η
      rw [hg0, zero_mul] at this; exact abs_nonpos_iff.mp this
    simp [comm, hin0, hlap0]
  rw [← integral_indicator (isOpen_affineHalfSpace a b c 0).measurableSet,
    ← integral_indicator hA_meas]
  congr 1; ext η
  by_cases hηΩ : η ∈ affineHalfSpace a b c 0 <;> by_cases hηA : η ∈ A
  · rw [Set.indicator_of_mem hηΩ, Set.indicator_of_mem hηA]
  · rw [Set.indicator_of_mem hηΩ, Set.indicator_of_notMem hηA]
    exact h_outside_ΩA η ⟨hηΩ, hηA⟩
  · rw [Set.indicator_of_notMem hηΩ, Set.indicator_of_mem hηA]
    exact (h_A_diff_Ω η ⟨hηA, hηΩ⟩).symm
  · rw [Set.indicator_of_notMem hηΩ, Set.indicator_of_notMem hηA]

private theorem affineHalfSpace_comm_norm_le {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) (v₀ : ProdSpace N)
    (hv₀ : inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2 = 1)
    {u ψ : HeisenbergGroupN N → ℝ}
    (hψ : IsAdmissibleTest (affineHalfSpace a b c 0) ψ)
    {M₁ M₂ Mu' Mw' B_K R_big η_tol ρ ε : ℝ}
    (hM_uc : ∀ t : ℝ, |deriv unitCutoff t| ≤ M₁ ∧ |deriv (deriv unitCutoff) t| ≤ M₂)
    (hM₁_nn : 0 ≤ M₁) (hM₂_nn : 0 ≤ M₂) (hMu'_nn : 0 ≤ Mu') (hMw'_nn : 0 ≤ Mw')
    (hB_nn : 0 ≤ B_K) (hη_tol_pos : 0 < η_tol) (hε : 0 < ε) (hε_le1 : ε ≤ 1)
    (hε_ρ : 2 * ε * (‖v₀‖ + 1) < ρ)
    (hMu : ∀ η ∈ tsupport ψ, |u η| ≤ Mu')
    (hMw : ∀ η ∈ tsupport ψ, horizGradNorm (affineWeight a b c 0) η ≤ Mw')
    (hη_B : ∀ η ∈ tsupport ψ, HeisenbergGroupN.koranyiNorm η ≤ B_K)
    (hKP_ball : ∀ η ∈ tsupport ψ, ‖HeisenbergGroupN.equivProd η‖ + 2 * ‖v₀‖ ≤ R_big)
    (hρ_uc : ∀ x ∈ Metric.closedBall (0 : ProdSpace N) R_big,
      ∀ y ∈ Metric.closedBall (0 : ProdSpace N) R_big, dist x y < ρ →
        dist (fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) x)
          (fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) y) < η_tol)
    {η : HeisenbergGroupN N}
    (hηA : η ∈ {ξ ∈ tsupport ψ | 0 ≤ affineWeight a b c 0 ξ ∧ affineWeight a b c 0 ξ ≤ 2 * ε}) :
    ‖u η * (2 * horizGradInner (interiorCutoff a b c ε) ψ η +
        ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η)‖ ≤
      (Mu' * (2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
        2 * ‖v₀‖ * M₂ * Mw' ^ 2) + 1) * η_tol * ε⁻¹ := by
  rcases hηA with ⟨hηK, hw_nn, hw_le⟩
  let q := HeisenbergGroupN.equivProd η
  let tw := affineWeight a b c 0 η
  let q₀ := q - tw • v₀
  have htw_eq : tw = affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q) := by
    simp only [tw, q, HeisenbergGroupN.equivProd.symm_apply_apply]
  have htw_le2 : tw ≤ 2 := hw_le.trans (by linarith)
  have hq₀_ball : q₀ ∈ Metric.closedBall (0 : ProdSpace N) R_big := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_sub_le q (tw • v₀)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn] at htri
    have hmul : tw * ‖v₀‖ ≤ 2 * ‖v₀‖ := mul_le_mul_of_nonneg_right htw_le2 (norm_nonneg v₀)
    linarith [hKP_ball η hηK]
  have hq₀_df0 : fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) q₀ = 0 := by
    have hfr := proj_mem_frontier_affineHalfSpace a b c v₀ hv₀ q
    rw [← htw_eq] at hfr
    have hdf := hψ.2.2.2.2.2.1 _ hfr
    rwa [HeisenbergGroupN.equivProd.apply_symm_apply] at hdf
  have hDF_seg : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (q₀ + (s * tw) • v₀)‖ ≤ η_tol := by
    intro s hs
    have hy_ball : q₀ + (s * tw) • v₀ ∈ Metric.closedBall (0 : ProdSpace N) R_big := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hid : q₀ + (s * tw) • v₀ = q - ((1 - s) * tw) • v₀ := by
        have hsc : (1 - s) * tw = tw - s * tw := by ring
        dsimp only [q₀]; rw [hsc, sub_smul]; abel
      rw [hid]
      have htri := norm_sub_le q (((1 - s) * tw) • v₀)
      have h1s_nn : 0 ≤ (1 - s) * tw := mul_nonneg (sub_nonneg.mpr hs.2) hw_nn
      have h1s_le2 : (1 - s) * tw ≤ 2 := by nlinarith [hs.1, hs.2, htw_le2, hw_nn]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1s_nn] at htri
      have hmul : (1 - s) * tw * ‖v₀‖ ≤ 2 * ‖v₀‖ :=
        mul_le_mul_of_nonneg_right h1s_le2 (norm_nonneg v₀)
      linarith [hKP_ball η hηK]
    have hdist : dist q₀ (q₀ + (s * tw) • v₀) < ρ := by
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs.1 hw_nn)]
      have hs1 : s * tw ≤ 2 * ε := by nlinarith [hs.2]
      have : s * tw * ‖v₀‖ ≤ 2 * ε * ‖v₀‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg v₀)
      linarith
    have hlt := hρ_uc q₀ hq₀_ball _ hy_ball hdist
    rw [hq₀_df0, dist_zero_left] at hlt
    exact hlt.le
  have hDF_q : ‖fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) q‖ ≤ η_tol := by
    simpa only [q₀, one_mul, sub_add_cancel] using hDF_seg 1 ⟨zero_le_one, le_rfl⟩
  have hgrad_ψ : horizGradNorm ψ η ≤ (2 * B_K + 1) * (2 * (N : ℝ) + 1) * η_tol :=
    horizGradNorm_le_of_fderiv_le hψ.1 hB_nn hη_tol_pos.le (hη_B η hηK) hDF_q
  have hval_ψ : |ψ η| ≤ 2 * ‖v₀‖ * η_tol * ε := by
    let g_seg : ℝ → ℝ := fun s ↦ (ψ ∘ HeisenbergGroupN.equivProd.symm) (q₀ + (s * tw) • v₀)
    let g'_seg : ℝ → ℝ := fun s ↦
      fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (q₀ + (s * tw) • v₀) (tw • v₀)
    have hg_der : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g_seg (g'_seg s) (Icc 0 1) s :=
      fun s _ ↦ by
        have hl : HasDerivAt (fun t : ℝ ↦ q₀ + (t * tw) • v₀) (tw • v₀) s := by
          have h1 : HasDerivAt (fun t : ℝ ↦ t * tw) tw s := by
            simpa only [one_mul] using (hasDerivAt_id' s).mul_const tw
          exact (h1.smul_const v₀).const_add q₀
        exact (((hψ.1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt s
          hl).hasDerivWithinAt
    have hg_bnd : ∀ s ∈ Icc (0 : ℝ) 1, ‖g'_seg s‖ ≤ 2 * ‖v₀‖ * η_tol * ε := fun s hs ↦ by
      dsimp only [g'_seg]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw_nn]
      have h1 := mul_le_mul (hDF_seg s hs)
        (mul_le_mul_of_nonneg_right hw_le (norm_nonneg v₀))
        (by positivity) hη_tol_pos.le
      linarith
    have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_der hg_bnd
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hg0 : g_seg 0 = 0 := by
      dsimp only [g_seg, Function.comp_apply]
      rw [zero_mul, zero_smul, add_zero]
      exact hψ.2.2.2.1 (HeisenbergGroupN.equivProd.symm q₀) (by
        rw [affineHalfSpace_def]
        change ¬ 0 < affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q₀)
        rw [not_lt]
        have h1 := affineWeight_symm_add_smul a b c v₀ hv₀ q (-tw)
        have h0 : affineWeight a b c 0 (HeisenbergGroupN.equivProd.symm q₀) = 0 := by
          simpa only [q₀, ← htw_eq, sub_eq_add_neg, neg_smul, add_neg_cancel] using h1
        rw [h0])
    have hg1 : g_seg 1 = ψ η := by
      dsimp only [g_seg, Function.comp_apply, q]
      rw [one_mul, sub_add_cancel, HeisenbergGroupN.equivProd.symm_apply_apply]
    rw [hg1, hg0, sub_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] at hmvt
    exact hmvt
  obtain ⟨hχ_g, hχ_l⟩ := interiorCutoff_bounds a b c hε hM_uc η
  have hMw_η := hMw η hηK
  have hMw_sq : horizGradNormSq (affineWeight a b c 0) η ≤ Mw' ^ 2 := by
    rw [← horizGradNorm_sq]
    exact pow_le_pow_left₀ (horizGradNorm_nonneg _ _) hMw_η 2
  have hin_le : |horizGradInner (interiorCutoff a b c ε) ψ η| ≤
      M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) * η_tol * ε⁻¹ := by
    refine (abs_horizGradInner_le (interiorCutoff a b c ε) ψ η).trans ?_
    have h1 : horizGradNorm (interiorCutoff a b c ε) η ≤ M₁ * ε⁻¹ * Mw' :=
      hχ_g.trans (mul_le_mul_of_nonneg_left hMw_η (by positivity))
    refine (mul_le_mul h1 hgrad_ψ (horizGradNorm_nonneg _ _) (by positivity)).trans_eq ?_
    ring
  have hlap_le : |ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η| ≤
      2 * ‖v₀‖ * M₂ * Mw' ^ 2 * η_tol * ε⁻¹ := by
    rw [abs_mul]
    have h2 : |HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η| ≤
        M₂ * (ε⁻¹) ^ 2 * Mw' ^ 2 :=
      hχ_l.trans (mul_le_mul_of_nonneg_left hMw_sq (by positivity))
    refine (mul_le_mul hval_ψ h2 (abs_nonneg _) (by positivity)).trans_eq ?_
    calc 2 * ‖v₀‖ * η_tol * ε * (M₂ * (ε⁻¹) ^ 2 * Mw' ^ 2)
        = 2 * ‖v₀‖ * M₂ * Mw' ^ 2 * η_tol * ((ε * ε⁻¹) * ε⁻¹) := by ring
      _ = 2 * ‖v₀‖ * M₂ * Mw' ^ 2 * η_tol * ε⁻¹ := by rw [mul_inv_cancel₀ hε.ne', one_mul]
  rw [Real.norm_eq_abs, abs_mul]
  have hsum_le : |2 * horizGradInner (interiorCutoff a b c ε) ψ η +
      ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η| ≤
      (2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
        2 * ‖v₀‖ * M₂ * Mw' ^ 2) * η_tol * ε⁻¹ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos zero_lt_two]
    calc 2 * |horizGradInner (interiorCutoff a b c ε) ψ η| +
          |ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η|
        ≤ 2 * (M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) * η_tol * ε⁻¹) +
            2 * ‖v₀‖ * M₂ * Mw' ^ 2 * η_tol * ε⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hin_le zero_le_two) hlap_le
      _ = (2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
            2 * ‖v₀‖ * M₂ * Mw' ^ 2) * η_tol * ε⁻¹ := by ring
  calc |u η| * |2 * horizGradInner (interiorCutoff a b c ε) ψ η +
          ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η|
      ≤ Mu' * ((2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
          2 * ‖v₀‖ * M₂ * Mw' ^ 2) * η_tol * ε⁻¹) :=
        mul_le_mul (hMu η hηK) hsum_le (abs_nonneg _) hMu'_nn
    _ ≤ (Mu' * (2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
          2 * ‖v₀‖ * M₂ * Mw' ^ 2) + 1) * η_tol * ε⁻¹ := by
        have : 0 ≤ η_tol * ε⁻¹ := by positivity
        linarith

private theorem affineHalfSpace_comm_tendsto_zero {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ) (v₀ : ProdSpace N)
    (hv₀ : inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2 = 1)
    (hvol_strip : ∀ K : Set (HeisenbergGroupN N), IsCompact K →
      ∃ C_vol : ℝ, 0 ≤ C_vol ∧ ∀ ε : ℝ, 0 < ε →
        volume.real {η ∈ K | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε} ≤
          C_vol * ε)
    {u ψ : HeisenbergGroupN N → ℝ} (hu_cont : Continuous u)
    (hψ : IsAdmissibleTest (affineHalfSpace a b c 0) ψ) :
    Tendsto (fun n : ℕ ↦ ∫ η in affineHalfSpace a b c 0,
        u η * (2 * horizGradInner (interiorCutoff a b c (1 / ((n : ℝ) + 1))) ψ η +
          ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c (1 / ((n : ℝ) + 1))) η))
      atTop (𝓝 0) := by
  obtain ⟨C_vol, hCvol_nn, hvol⟩ := hvol_strip (tsupport ψ) hψ.2.1
  obtain ⟨M₁, M₂, hM₁_nn, hM₂_nn, hM_uc⟩ := exists_unitCutoff_deriv_le
  obtain ⟨Mu, hMu⟩ := hψ.2.1.exists_bound_of_continuousOn hu_cont.continuousOn
  obtain ⟨Mw, hMw⟩ := hψ.2.1.exists_bound_of_continuousOn
    (continuous_horizGradNorm_affineWeight a b c 0).continuousOn
  obtain ⟨R_K, hR_K⟩ := hψ.2.1.isBounded.subset_closedBall (1 : HeisenbergGroupN N)
  obtain ⟨R_P, hR_P⟩ :=
    (hψ.2.1.image HeisenbergGroupN.homeomorphProd.continuous).isBounded.subset_closedBall
      (0 : ProdSpace N)
  let B_K : ℝ := max R_K 1
  let Mu' : ℝ := max Mu 0
  let Mw' : ℝ := max Mw 0
  let R_big : ℝ := max R_P 0 + 2 * ‖v₀‖
  let C_pt : ℝ := Mu' * (2 * M₁ * Mw' * ((2 * B_K + 1) * (2 * (N : ℝ) + 1)) +
    2 * ‖v₀‖ * M₂ * Mw' ^ 2) + 1
  have hCpt_pos : 0 < C_pt := by dsimp [C_pt, Mu', Mw', B_K]; positivity
  have hDF_cont : Continuous (fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm)) :=
    (hψ.1.fderiv_right (m := 0) (by norm_num)).continuous
  have huc := (isCompact_closedBall (0 : ProdSpace N) R_big).uniformContinuousOn_of_continuous
    hDF_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let η_tol : ℝ := δ / (2 * (C_pt * (C_vol + 1)))
  have hη_tol_pos : 0 < η_tol := by dsimp [η_tol]; positivity
  obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc η_tol hη_tol_pos
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (2 * (‖v₀‖ + 1) / ρ + 2)
  refine ⟨N₁, fun n hn ↦ ?_⟩
  let ε : ℝ := 1 / ((n : ℝ) + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε_le1 : ε ≤ 1 := by
    dsimp only [ε]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hε_ρ : 2 * ε * (‖v₀‖ + 1) < ρ := by
    have hn_gt : 2 * (‖v₀‖ + 1) / ρ < (n : ℝ) + 1 := by
      have hN_le : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have hdiv_nn : 0 ≤ 2 * (‖v₀‖ + 1) / ρ := by positivity
      linarith
    have h1 := (div_lt_iff₀ hρ_pos).mp hn_gt
    have h2 : ε * ((n : ℝ) + 1) = 1 := one_div_mul_cancel (by positivity)
    nlinarith [norm_nonneg v₀]
  let A := {η ∈ tsupport ψ | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε}
  have hA_comp : IsCompact A := hψ.2.1.inter_right
    ((isClosed_le continuous_const (continuous_affineWeight_zero a b c)).inter
      (isClosed_le (continuous_affineWeight_zero a b c) continuous_const))
  have hcomm_pt : ∀ η ∈ A,
      ‖u η * (2 * horizGradInner (interiorCutoff a b c ε) ψ η +
          ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c ε) η)‖ ≤
        C_pt * η_tol * ε⁻¹ := fun η hηA ↦
    affineHalfSpace_comm_norm_le a b c v₀ hv₀ hψ hM_uc hM₁_nn hM₂_nn
      (le_max_right _ _) (le_max_right _ _) (by dsimp [B_K]; positivity) hη_tol_pos hε hε_le1 hε_ρ
      (fun ξ hξ ↦ (Real.norm_eq_abs _ ▸ hMu ξ hξ).trans (le_max_left _ _))
      (fun ξ hξ ↦ (Real.norm_of_nonneg (horizGradNorm_nonneg _ _) ▸ hMw ξ hξ).trans
        (le_max_left _ _))
      (fun ξ hξ ↦ (HeisenbergGroupN.dist_one_right ξ ▸
        Metric.mem_closedBall.mp (hR_K hξ)).trans (le_max_left _ _))
      (fun ξ hξ ↦ by
        have h1 : ‖HeisenbergGroupN.equivProd ξ‖ ≤ max R_P 0 := by
          have hm : HeisenbergGroupN.homeomorphProd ξ ∈ Metric.closedBall (0 : ProdSpace N) R_P :=
            hR_P ⟨ξ, hξ, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hm
          exact hm.trans (le_max_left _ _)
        dsimp only [R_big]; linarith)
      hρ_uc hηA
  rw [Real.dist_eq, sub_zero,
    affineHalfSpace_comm_integral_eq_strip a b c u ψ hε hA_comp.isClosed.measurableSet,
    ← Real.norm_eq_abs]
  have hA_fin : volume A < ⊤ := hA_comp.measure_lt_top
  have hset_le := norm_setIntegral_le_of_norm_le_const hA_fin hcomm_pt
  have hvol_le := hvol ε hε
  have hprod_le : (C_pt * η_tol * ε⁻¹) * volume.real A ≤ C_pt * C_vol * η_tol := by
    refine (mul_le_mul_of_nonneg_left hvol_le (by positivity)).trans_eq ?_
    calc C_pt * η_tol * ε⁻¹ * (C_vol * ε)
        = C_pt * C_vol * η_tol * (ε⁻¹ * ε) := by ring
      _ = C_pt * C_vol * η_tol := by rw [inv_mul_cancel₀ hε.ne', mul_one]
  have hlt_δ : C_pt * C_vol * η_tol < δ := by
    dsimp only [η_tol]
    have hden : 0 < 2 * (C_pt * (C_vol + 1)) := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hden]
    nlinarith [hCpt_pos, hCvol_nn, hδ]
  exact (hset_le.trans hprod_le).trans_lt hlt_δ

/-- Classical-to-weak subsolution bridge on an affine half-space `{w > 0}`: any globally $C^2$
function $u$ satisfying $\Delta_{\mathrm{H}} u + |\eta|_{\mathrm{H}}^\gamma |u|^p \le 0$ pointwise
on `affineHalfSpace a b c 0` is a distributional weak solution (`IsWeakSolution`) of the symmetric
$m_1 = m_2 = 1$ system with $(u, v) = (u, u)$, because every admissible test function vanishes to
first order (`ψ = 0` and `fderiv ℝ (ψ ∘ equivProd.symm) = 0`) along the boundary `{w = 0}`. -/
theorem isWeakSolution_of_smooth_subsolution_affineHalfSpace {N : ℕ}
    (a b : EuclideanSpace ℝ (Fin N)) (c : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ)
    (hv₀ : inner ℝ a v₀.1 + inner ℝ b v₀.2.1 + c * v₀.2.2 = 1)
    (hvol_strip : ∀ K : Set (HeisenbergGroupN N), IsCompact K →
      ∃ C_vol : ℝ, 0 ≤ C_vol ∧ ∀ ε : ℝ, 0 < ε →
        volume.real {η ∈ K | 0 ≤ affineWeight a b c 0 η ∧ affineWeight a b c 0 η ≤ 2 * ε} ≤
          C_vol * ε)
    {p γ : ℝ} (hp : 0 < p) (hγ : 0 ≤ γ) {u : HeisenbergGroupN N → ℝ}
    (hu : ContDiff ℝ 2 (u ∘ HeisenbergGroupN.equivProd.symm))
    (hpde : ∀ η ∈ affineHalfSpace a b c 0,
      HeisenbergGroupN.subLaplacian u η + HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p ≤ 0) :
    IsWeakSolution (affineHalfSpace a b c 0) p p 1 1 γ γ u u := by
  let Ω := affineHalfSpace a b c 0
  have hΩ_open : IsOpen Ω := isOpen_affineHalfSpace a b c 0
  have hu_cont : Continuous u := by
    have hu_eq : u = (u ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := by
      ext η; rfl
    rw [hu_eq]; exact hu.continuous.comp HeisenbergGroupN.homeomorphProd.continuous
  have hkn_cont : Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) := by
    rw [show (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN N → ℝ) = fun η ↦ dist η 1 from
      funext fun η ↦ (HeisenbergGroupN.dist_one_right η).symm]
    exact Continuous.dist continuous_id continuous_const
  have hint_v : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
      IntegrableOn (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η) Ω volume := by
    intro ψ hψ
    have hc : Continuous (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η) :=
      ((hkn_cont.rpow_const fun _ ↦ Or.inr hγ).mul
        ((hu_cont.abs).rpow_const fun _ ↦ Or.inr hp.le)).mul hψ.continuous
    exact (hc.integrable_of_hasCompactSupport hψ.2.1.mul_left).integrableOn
  have hint_um1 : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
      IntegrableOn (fun η ↦ signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η) Ω volume := by
    intro ψ hψ
    obtain ⟨M, hM⟩ := hψ.2.1.exists_bound_of_continuousOn hu_cont.continuousOn
    have hmeas : AEStronglyMeasurable
        (fun η ↦ signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η)
        (volume.restrict Ω) := by
      have h1 : AEStronglyMeasurable u (volume.restrict Ω) := hu_cont.aestronglyMeasurable
      have hm := continuous_mul.comp_aestronglyMeasurable
        (h1.prodMk hψ.2.2.2.2.2.2.aestronglyMeasurable)
      exact hm.congr (Eventually.of_forall fun η ↦ by simp [signedRpow_one])
    refine (hψ.2.2.2.2.2.2.norm.const_mul (max M 0)).mono' hmeas
      (Eventually.of_forall fun η ↦ ?_)
    rw [signedRpow_one, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    by_cases hη : η ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right
        ((Real.norm_eq_abs _ ▸ hM η hη).trans (le_max_left M 0)) (abs_nonneg _)
    · rw [subLaplacian_zero_of_ev_const (notMem_tsupport_iff_eventuallyEq.mp hη),
        abs_zero, mul_zero, mul_zero]
  have hineq : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
      ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η ≤
        -∫ η in Ω, signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η := by
    intro ψ hψ
    let ε_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have hε_pos : ∀ n, 0 < ε_seq n := fun n ↦ by dsimp [ε_seq]; positivity
    have hχ_nn : ∀ n η, 0 ≤ interiorCutoff a b c (ε_seq n) η :=
      fun _ _ ↦ sub_nonneg.mpr (unitCutoff_le_one _)
    have hχ_le1 : ∀ n η, interiorCutoff a b c (ε_seq n) η ≤ 1 :=
      fun _ _ ↦ sub_le_self _ (unitCutoff_nonneg _)
    have hχ_cont : ∀ n, Continuous (interiorCutoff a b c (ε_seq n)) := fun n ↦
      continuous_interiorCutoff a b c (ε_seq n)
    have hχ_tendsto : ∀ η ∈ Ω, Tendsto (fun n ↦ interiorCutoff a b c (ε_seq n) η) atTop (𝓝 1) := by
      intro η hη
      have hw_pos : 0 < affineWeight a b c 0 η := by
        dsimp only [Ω] at hη; rw [affineHalfSpace_def] at hη; exact hη
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (2 / affineWeight a b c 0 η)
      filter_upwards [eventually_ge_atTop N₀] with n hn
      have h2 : 2 ≤ affineWeight a b c 0 η / ε_seq n := by
        dsimp only [ε_seq]
        rw [one_div, div_inv_eq_mul]
        have hn_ge : 2 / affineWeight a b c 0 η ≤ (n : ℝ) + 1 := by
          have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have := mul_le_mul_of_nonneg_left hn_ge hw_pos.le
        rwa [mul_div_cancel₀ _ hw_pos.ne'] at this
      dsimp only [interiorCutoff]
      rw [unitCutoff_eq_zero h2, sub_zero]
    have hlhs_lim : Tendsto
        (fun n ↦ ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p *
          (interiorCutoff a b c (ε_seq n) η * ψ η))
        atTop (𝓝 (∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η) ?_ (hint_v ψ hψ) ?_ ?_
      · intro n
        exact (((hkn_cont.rpow_const fun _ ↦ Or.inr hγ).mul
          ((hu_cont.abs).rpow_const fun _ ↦ Or.inr hp.le)).mul
          ((hχ_cont n).mul hψ.continuous)).aestronglyMeasurable
      · intro n
        refine (ae_restrict_mem hΩ_open.measurableSet).mono fun η _ ↦ ?_
        have hnn : 0 ≤ HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p *
            (interiorCutoff a b c (ε_seq n) η * ψ η) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
            (Real.rpow_nonneg (abs_nonneg _) _)) (mul_nonneg (hχ_nn n η) (hψ.2.2.1 η))
        rw [Real.norm_of_nonneg hnn]
        calc HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p *
              (interiorCutoff a b c (ε_seq n) η * ψ η)
            = (HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η) *
                interiorCutoff a b c (ε_seq n) η := by ring
          _ ≤ (HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η) * 1 :=
              mul_le_mul_of_nonneg_left (hχ_le1 n η)
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
                  (Real.rpow_nonneg (abs_nonneg _) _)) (hψ.2.2.1 η))
          _ = HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p * ψ η := mul_one _
      · refine (ae_restrict_mem hΩ_open.measurableSet).mono fun η hη ↦ ?_
        simpa using ((hχ_tendsto η hη).mul_const (ψ η)).const_mul
          (HeisenbergGroupN.koranyiNorm η ^ γ * |u η| ^ p)
    have hmain_lim : Tendsto
        (fun n ↦ ∫ η in Ω,
          u η * (interiorCutoff a b c (ε_seq n) η * HeisenbergGroupN.subLaplacian ψ η))
        atTop (𝓝 (∫ η in Ω, signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun η ↦ |signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η|) ?_
        (hint_um1 ψ hψ).norm ?_ ?_
      · intro n
        have hu_m : AEStronglyMeasurable u (volume.restrict Ω) := hu_cont.aestronglyMeasurable
        have hχ_m : AEStronglyMeasurable (interiorCutoff a b c (ε_seq n)) (volume.restrict Ω) :=
          (hχ_cont n).aestronglyMeasurable
        have h1 := continuous_mul.comp_aestronglyMeasurable
          (hχ_m.prodMk hψ.2.2.2.2.2.2.aestronglyMeasurable)
        exact continuous_mul.comp_aestronglyMeasurable (hu_m.prodMk h1)
      · intro n
        refine (ae_restrict_mem hΩ_open.measurableSet).mono fun η _ ↦ ?_
        rw [Real.norm_eq_abs, signedRpow_one, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hχ_nn n η)]
        calc |u η| * (interiorCutoff a b c (ε_seq n) η * |HeisenbergGroupN.subLaplacian ψ η|)
            = (|u η| * |HeisenbergGroupN.subLaplacian ψ η|) *
                interiorCutoff a b c (ε_seq n) η := by ring
          _ ≤ (|u η| * |HeisenbergGroupN.subLaplacian ψ η|) * 1 :=
              mul_le_mul_of_nonneg_left (hχ_le1 n η) (by positivity)
          _ = |u η| * |HeisenbergGroupN.subLaplacian ψ η| := mul_one _
      · refine (ae_restrict_mem hΩ_open.measurableSet).mono fun η hη ↦ ?_
        rw [signedRpow_one]
        simpa using
          ((hχ_tendsto η hη).mul_const (HeisenbergGroupN.subLaplacian ψ η)).const_mul (u η)
    have hrhs_split : ∀ n, ∫ η in Ω,
        u η * HeisenbergGroupN.subLaplacian (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η =
          (∫ η in Ω, u η * (interiorCutoff a b c (ε_seq n) η * HeisenbergGroupN.subLaplacian ψ η)) +
            ∫ η in Ω, u η * (2 * horizGradInner (interiorCutoff a b c (ε_seq n)) ψ η +
              ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c (ε_seq n)) η) := by
      intro n
      have hpt_eq : ∀ η ∈ Ω,
          u η * HeisenbergGroupN.subLaplacian (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η =
            u η * (interiorCutoff a b c (ε_seq n) η * HeisenbergGroupN.subLaplacian ψ η) +
              u η * (2 * horizGradInner (interiorCutoff a b c (ε_seq n)) ψ η +
                ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c (ε_seq n)) η) := by
        intro η hη
        have hopen_im : IsOpen (HeisenbergGroupN.equivProd '' Ω) :=
          HeisenbergGroupN.homeomorphProd.isOpenMap Ω hΩ_open
        have hψ_at : ContDiffAt ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm)
            (HeisenbergGroupN.equivProd η) :=
          hψ.2.2.2.2.1.contDiffAt (hopen_im.mem_nhds ⟨η, hη, rfl⟩)
        have hlap_mul :=
          subLaplacian_mul (contDiff_interiorCutoff a b c (ε_seq n)).contDiffAt hψ_at
        rw [hlap_mul]; ring
      have hint_tot : IntegrableOn
          (fun η ↦ u η * HeisenbergGroupN.subLaplacian
            (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η) Ω volume := by
        have hψε_cd := contDiff_interiorCutoff_mul_admissible a b c hψ (hε_pos n)
        have hc : Continuous (fun η ↦ u η * HeisenbergGroupN.subLaplacian
            (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η) :=
          hu_cont.mul (continuous_subLaplacian_of_contDiff hψε_cd)
        have hlap_supp : HasCompactSupport (HeisenbergGroupN.subLaplacian
            (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ)) := by
          refine hψ.2.1.of_isClosed_subset (isClosed_tsupport _)
            (closure_minimal ?_ (isClosed_tsupport ψ))
          intro η hη; by_contra hnot
          have hev_ψ : ψ =ᶠ[𝓝 η] fun _ ↦ (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hev_prod : (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) =ᶠ[𝓝 η]
              fun _ ↦ (0 : ℝ) := by
            filter_upwards [hev_ψ] with ξ hξ
            have hξ0 : ψ ξ = 0 := hξ
            rw [hξ0, mul_zero]
          exact hη (subLaplacian_zero_of_ev_const hev_prod)
        have hprod_supp : HasCompactSupport (fun η ↦ u η * HeisenbergGroupN.subLaplacian
            (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η) := hlap_supp.mul_left
        exact (hc.integrable_of_hasCompactSupport hprod_supp).integrableOn
      have hint_main : IntegrableOn
          (fun η ↦ u η * (interiorCutoff a b c (ε_seq n) η * HeisenbergGroupN.subLaplacian ψ η))
          Ω volume := by
        have hu_m : AEStronglyMeasurable u (volume.restrict Ω) := hu_cont.aestronglyMeasurable
        have hχ_m : AEStronglyMeasurable (interiorCutoff a b c (ε_seq n)) (volume.restrict Ω) :=
          (hχ_cont n).aestronglyMeasurable
        have h1 := continuous_mul.comp_aestronglyMeasurable
          (hχ_m.prodMk hψ.2.2.2.2.2.2.aestronglyMeasurable)
        refine (hint_um1 ψ hψ).norm.mono'
          (continuous_mul.comp_aestronglyMeasurable (hu_m.prodMk h1))
          (Eventually.of_forall fun η ↦ ?_)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, signedRpow_one, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (hχ_nn n η)]
        calc |u η| * (interiorCutoff a b c (ε_seq n) η * |HeisenbergGroupN.subLaplacian ψ η|)
            = (|u η| * |HeisenbergGroupN.subLaplacian ψ η|) *
                interiorCutoff a b c (ε_seq n) η := by ring
          _ ≤ (|u η| * |HeisenbergGroupN.subLaplacian ψ η|) * 1 :=
              mul_le_mul_of_nonneg_left (hχ_le1 n η) (by positivity)
          _ = |u η| * |HeisenbergGroupN.subLaplacian ψ η| := mul_one _
      have hint_comm : IntegrableOn
          (fun η ↦ u η * (2 * horizGradInner (interiorCutoff a b c (ε_seq n)) ψ η +
            ψ η * HeisenbergGroupN.subLaplacian (interiorCutoff a b c (ε_seq n)) η))
          Ω volume := by
        have hsub := hint_tot.fun_sub hint_main
        exact hsub.congr_fun (fun η hη ↦ by dsimp only; rw [hpt_eq η hη]; ring)
          hΩ_open.measurableSet
      rw [setIntegral_congr_fun hΩ_open.measurableSet hpt_eq, integral_add hint_main hint_comm]
    have hcomm_lim := affineHalfSpace_comm_tendsto_zero a b c v₀ hv₀ hvol_strip hu_cont hψ
    have hrhs_lim : Tendsto
        (fun n ↦ -∫ η in Ω, u η * HeisenbergGroupN.subLaplacian
          (fun ξ ↦ interiorCutoff a b c (ε_seq n) ξ * ψ ξ) η)
        atTop (𝓝 (-∫ η in Ω, signedRpow (u η) 1 * HeisenbergGroupN.subLaplacian ψ η)) := by
      have hadd := hmain_lim.add hcomm_lim
      rw [add_zero] at hadd
      exact (hadd.congr fun n ↦ (hrhs_split n).symm).neg
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim
      (Eventually.of_forall fun n ↦ affineHalfSpace_eps_ineq a b c hp hγ hu hpde hψ (hε_pos n))
  exact ⟨memW1pLoc_of_contDiff Ω p hu, memW1pLoc_of_contDiff Ω p hu,
    hint_v, hint_v, hint_um1, hint_um1, hineq, hineq⟩

end Papers.arxiv_2106_01724
