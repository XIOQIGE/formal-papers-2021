module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovChain.MaximalHoeffding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import Papers.arxiv_2104_10837.ContinuumOperator
public import Papers.arxiv_2104_10837.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

/-!
# Quantitative Convergence of Graph Laplace Regression and $\beta = \varepsilon^2$ Counterexample

This module establishes the deterministic large-data convergence estimate for graph Laplace
regression via lazy random walks and maximal Azuma--Hoeffding tail bounds, together with an
explicit counterexample showing the necessity of the $1 + \log(\sqrt{\beta}/\varepsilon)$ factor at
the boundary scaling $\beta = \varepsilon^2$.

## Main declarations

- **Smooth radial barrier function**: `Papers.arxiv_2104_10837.barrierFn`,
  `contDiff_barrierFn`, `isC3OnClosure_barrierFn`, `barrierFn_self`, `norm_sub_le_barrierFn`,
  `abs_barrierFn_sub_le`, `fderiv_barrierFn`, `norm_fderiv_barrierFn_le`,
  `norm_iteratedFDeriv_two_barrierFn_le`, `norm_iteratedFDeriv_three_barrierFn_le`, and
  `c3Norm_barrierFn_le`.
- **Lazy random-walk transition kernel**: `Papers.arxiv_2104_10837.lazyWalkMatrix`,
  `isStochasticMatrix_lazyWalkMatrix`, `isHarmonic_lazyWalkMatrix_of_isLaplaceRegression`,
  `dist_lt_of_lazyWalkMatrix_pos`, `mem_of_lazyWalkMatrix_pos`,
  `labeledDegree_div_le_sum_lazyWalkMatrix`, and `abs_sum_lazyWalkMatrix_mul_sub_le`.
- **Quantitative convergence theorems**: `Papers.arxiv_2104_10837.theorem_app_Conv` and
  `Papers.arxiv_2104_10837.theorem_app_Conv_of_neighborhood`.
- **Boundary counterexample at $\beta = \varepsilon^2$**:
  `Papers.arxiv_2104_10837.exists_counterexample_theorem_app_Conv_at_eps_sq`.

## Source correspondence

- Appendix A (`\label{Appendix:proof}`): deterministic convergence estimate
  `\label{thm:app:Conv}` with the $1 + \log(\sqrt{\beta}/\varepsilon)$ repair at
  $\beta = \varepsilon^2$, neighborhood variant for perturbed datasets, and the random-walk
  barrier/martingale framework.

## Formalization notes

In Theorem `\label{thm:app:Conv}`, the factor $\log(\sqrt{\beta}/\varepsilon)$ vanishes at
$\beta = \varepsilon^2$; `exists_counterexample_theorem_app_Conv_at_eps_sq` constructs an explicit
$3$-point witness in $B(0, 2) \subset \mathbb{R}^3$ satisfying all standing and local hypotheses at
$\varepsilon = 1/2$, $\beta = 1/4$ where $|u'(x'_0) - \ell(x'_0)| = 1/2 > 0$, while
`theorem_app_Conv` proves the estimate with $1 + \log(\sqrt{\beta}/\varepsilon)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10837

open Filter Finset Metric Set
open scoped BigOperators NNReal Topology

/-! ### 1. Smooth Radial Barrier Function -/

section BarrierFn

/-- Smooth radial barrier function $x \mapsto \sqrt{\|x - x_0\|^2 + \gamma^2}$. -/
noncomputable def barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (‖x - x₀‖ ^ 2 + γ ^ 2)

lemma barrierFn_def {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ) :
    barrierFn x₀ γ = fun x ↦ Real.sqrt (‖x - x₀‖ ^ 2 + γ ^ 2) := rfl

@[simp, grind =] lemma barrierFn_apply {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    barrierFn x₀ γ x = Real.sqrt (‖x - x₀‖ ^ 2 + γ ^ 2) := rfl

theorem barrierFn_pos {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 < barrierFn x₀ γ x := by
  rw [barrierFn_apply]
  exact Real.sqrt_pos.mpr (by positivity)

theorem barrierFn_ge {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : γ ≤ barrierFn x₀ γ x := by
  rw [barrierFn_apply]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖x - x₀‖])

theorem contDiff_barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    ContDiff ℝ ⊤ (barrierFn x₀ γ) := by
  have hsq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ 2 + γ ^ 2) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  exact hsq.sqrt fun x ↦ (by positivity : 0 < ‖x - x₀‖ ^ 2 + γ ^ 2).ne'

theorem isC3OnClosure_barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (S : Set (EuclideanSpace ℝ (Fin d))) : IsC3OnClosure S (barrierFn x₀ γ) :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _,
    ((contDiff_barrierFn x₀ hγ).of_le le_top).contDiffOn⟩

theorem barrierFn_self {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ) :
    barrierFn x₀ γ x₀ = γ := by
  simp [barrierFn_apply, Real.sqrt_sq hγ.le]

theorem norm_sub_le_barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖x - x₀‖ ≤ barrierFn x₀ γ x := by
  rw [barrierFn_apply]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg γ])

theorem abs_barrierFn_sub_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) (γ : ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : |barrierFn x₀ γ y - barrierFn x₀ γ x| ≤ ‖y - x‖ := by
  let a : ℝ := ‖y - x₀‖
  let b : ℝ := ‖x - x₀‖
  let u : ℝ := barrierFn x₀ γ y
  let v : ℝ := barrierFn x₀ γ x
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hua : a ≤ u := norm_sub_le_barrierFn x₀ γ y
  have hvb : b ≤ v := norm_sub_le_barrierFn x₀ γ x
  have hdiff_sq : u ^ 2 - v ^ 2 = a ^ 2 - b ^ 2 := by
    dsimp [u, v, a, b, barrierFn_apply]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  have hnorm : |a - b| ≤ ‖y - x‖ := by
    simpa [a, b, sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (y - x₀) (x - x₀)
  rcases eq_or_lt_of_le (add_nonneg hu hv) with huv0 | huv_pos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    change |u - v| ≤ ‖y - x‖
    rw [hu0, hv0, sub_self, abs_zero]
    exact norm_nonneg _
  · have hmul : (u - v) * (u + v) = (a - b) * (a + b) := by linarith
    have hEq : |u - v| * (u + v) = |a - b| * (a + b) := by
      have hab0 : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
      calc |u - v| * (u + v)
          = |u - v| * |u + v| := by rw [abs_of_pos huv_pos]
        _ = |(u - v) * (u + v)| := (abs_mul _ _).symm
        _ = |(a - b) * (a + b)| := by rw [hmul]
        _ = |a - b| * |a + b| := abs_mul _ _
        _ = |a - b| * (a + b) := by rw [abs_of_nonneg hab0]
    have hle : |u - v| * (u + v) ≤ |a - b| * (u + v) := by
      rw [hEq]
      exact mul_le_mul_of_nonneg_left (add_le_add hua hvb) (abs_nonneg _)
    exact ((mul_le_mul_iff_left₀ huv_pos).mp hle).trans hnorm

theorem hasFDerivAt_barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (barrierFn x₀ γ)
      ((barrierFn x₀ γ x)⁻¹ • innerSL ℝ (x - x₀)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - x₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - x₀‖ ^ 2 + γ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    have h0 := ((hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub).add_const (γ ^ 2)
    exact h0.congr_fderiv (by ext v; simp)
  have hne : ‖x - x₀‖ ^ 2 + γ ^ 2 ≠ 0 := (by positivity : 0 < ‖x - x₀‖ ^ 2 + γ ^ 2).ne'
  have hsqrt := hsq.sqrt hne
  refine hsqrt.congr_fderiv (by
    ext v
    simp only [smul_apply, smul_eq_mul, barrierFn_apply]
    have hpos : 0 < Real.sqrt (‖x - x₀‖ ^ 2 + γ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hpos.ne'])

theorem fderiv_barrierFn {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (barrierFn x₀ γ) x = (barrierFn x₀ γ x)⁻¹ • innerSL ℝ (x - x₀) :=
  (hasFDerivAt_barrierFn x₀ hγ x).fderiv

theorem norm_fderiv_barrierFn_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ (barrierFn x₀ γ) x‖ ≤ 1 := by
  rw [fderiv_barrierFn x₀ hγ x, norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
  have hpos := barrierFn_pos x₀ hγ x
  rw [abs_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_iff₀ hpos, mul_one]
  exact norm_sub_le_barrierFn x₀ γ x

theorem norm_iteratedFDeriv_two_barrierFn_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 2 (barrierFn x₀ γ) x‖ ≤ 2 / γ := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := barrierFn x₀ γ
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (f y)⁻¹
  let inSL : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := innerSL ℝ
  let L : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y ↦ inSL (y - x₀)
  have hf_deriv : ∀ y, HasFDerivAt f (fderiv ℝ f y) y :=
    fun y ↦ (hasFDerivAt_barrierFn x₀ hγ y).congr_fderiv (fderiv_barrierFn x₀ hγ y).symm
  have hr_deriv : HasFDerivAt r (-((f x) ^ 2)⁻¹ • fderiv ℝ f x) x := by
    have hinv := (hasDerivAt_inv (barrierFn_pos x₀ hγ x).ne').comp_hasFDerivAt x (hf_deriv x)
    change HasFDerivAt r _ x at hinv
    exact hinv.congr_fderiv (by ext v; change -(f x ^ 2)⁻¹ * fderiv ℝ f x v = _; simp [smul_eq_mul])
  have hL_deriv : HasFDerivAt L inSL x := by
    have heq : L = fun y ↦ inSL y - inSL x₀ := by
      ext y v
      simp [L, inSL]
    rw [heq]
    exact inSL.hasFDerivAt.sub_const _
  have hsmul : HasFDerivAt (fun y ↦ r y • L y)
      (r x • inSL + (-((f x) ^ 2)⁻¹ • fderiv ℝ f x).smulRight (L x)) x :=
    hr_deriv.smul hL_deriv
  have hfd_eq : fderiv ℝ f = fun y ↦ r y • L y :=
    funext fun y ↦ fderiv_barrierFn x₀ hγ y
  have hfd2 : fderiv ℝ (fderiv ℝ f) x =
      r x • inSL + (-((f x) ^ 2)⁻¹ • fderiv ℝ f x).smulRight (L x) := by
    conv_lhs => rw [hfd_eq]
    exact hsmul.fderiv
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hfd2]
  have hfpos := barrierFn_pos x₀ hγ x
  have hγf : γ ≤ f x := barrierFn_ge x₀ γ x
  have hnorm1 : ‖r x • inSL‖ ≤ γ⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hfpos.le)]
    calc (f x)⁻¹ * ‖inSL‖
        ≤ (f x)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (inv_nonneg.mpr hfpos.le)
      _ = (f x)⁻¹ := mul_one _
      _ ≤ γ⁻¹ := (inv_le_inv₀ hfpos hγ).mpr hγf
  have hnorm2 : ‖(-((f x) ^ 2)⁻¹ • fderiv ℝ f x).smulRight (L x)‖ ≤ γ⁻¹ := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hLx : ‖L x‖ = ‖x - x₀‖ := innerSL_apply_norm ℝ (x - x₀)
    rw [hLx]
    have hfd_le : ‖fderiv ℝ f x‖ ≤ 1 := norm_fderiv_barrierFn_le x₀ hγ x
    have hsub_le : ‖x - x₀‖ ≤ f x := norm_sub_le_barrierFn x₀ γ x
    calc ((f x) ^ 2)⁻¹ * ‖fderiv ℝ f x‖ * ‖x - x₀‖
        ≤ ((f x) ^ 2)⁻¹ * 1 * f x := by gcongr
      _ = (f x)⁻¹ := by field_simp [hfpos.ne']
      _ ≤ γ⁻¹ := (inv_le_inv₀ hfpos hγ).mpr hγf
  calc ‖r x • inSL + (-((f x) ^ 2)⁻¹ • fderiv ℝ f x).smulRight (L x)‖
      ≤ ‖r x • inSL‖ + ‖(-((f x) ^ 2)⁻¹ • fderiv ℝ f x).smulRight (L x)‖ :=
        norm_add_le _ _
    _ ≤ γ⁻¹ + γ⁻¹ := add_le_add hnorm1 hnorm2
    _ = 2 / γ := by ring

theorem norm_iteratedFDeriv_three_barrierFn_le {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {γ : ℝ}
    (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ 3 (barrierFn x₀ γ) x‖ ≤ 6 / γ ^ 2 := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := barrierFn x₀ γ
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (f y)⁻¹
  let inSL : EuclideanSpace ℝ (Fin d) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := innerSL ℝ
  let L : EuclideanSpace ℝ (Fin d) → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y ↦ inSL (y - x₀)
  have hf_cd : ContDiff ℝ ⊤ f := contDiff_barrierFn x₀ hγ
  have hr_cd : ContDiff ℝ ⊤ r := hf_cd.inv fun y ↦ (barrierFn_pos x₀ hγ y).ne'
  have hL_cd : ContDiff ℝ ⊤ L := by
    have heq : L = fun y ↦ inSL y - inSL x₀ := by
      ext y v; simp [L, inSL]
    rw [heq]
    exact inSL.contDiff.sub contDiff_const
  have hfd_eq : fderiv ℝ f = fun y ↦ r y • L y :=
    funext fun y ↦ fderiv_barrierFn x₀ hγ y
  have hL_deriv : ∀ y, HasFDerivAt L inSL y := by
    intro y
    have heq : L = fun z ↦ inSL z - inSL x₀ := by
      ext z v; simp [L, inSL]
    rw [heq]
    exact inSL.hasFDerivAt.sub_const _
  have hL_fderiv : fderiv ℝ L = fun _ ↦ inSL :=
    funext fun y ↦ (hL_deriv y).fderiv
  have hL2 : iteratedFDeriv ℝ 2 L x = 0 := by
    rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, hL_fderiv, norm_iteratedFDeriv_one,
      fderiv_const_apply, norm_zero]
  have hL1 : ‖iteratedFDeriv ℝ 1 L x‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, hL_fderiv]
    exact norm_innerSL_le ℝ
  have hL0 : ‖iteratedFDeriv ℝ 0 L x‖ = ‖x - x₀‖ := by
    rw [norm_iteratedFDeriv_zero]
    exact innerSL_apply_norm ℝ (x - x₀)
  have hfpos := barrierFn_pos x₀ hγ x
  have hγf : γ ≤ f x := barrierFn_ge x₀ γ x
  have hr_fderiv_eq : fderiv ℝ r = fun y ↦ (-((f y) ^ 3)⁻¹) • L y := by
    ext y v
    have hfy_deriv : HasFDerivAt f (fderiv ℝ f y) y :=
      (hasFDerivAt_barrierFn x₀ hγ y).congr_fderiv (fderiv_barrierFn x₀ hγ y).symm
    have hinv := (hasDerivAt_inv (barrierFn_pos x₀ hγ y).ne').comp_hasFDerivAt y hfy_deriv
    change HasFDerivAt r _ y at hinv
    rw [hinv.fderiv, fderiv_barrierFn x₀ hγ y]
    change -(f y ^ 2)⁻¹ * ((f y)⁻¹ * L y v) = -(f y ^ 3)⁻¹ * L y v
    have hfy : f y ≠ 0 := (barrierFn_pos x₀ hγ y).ne'
    field_simp [hfy]
  have hr1 : ‖iteratedFDeriv ℝ 1 r x‖ ≤ γ⁻¹ ^ 2 := by
    rw [norm_iteratedFDeriv_one, hr_fderiv_eq, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hfpos.le 3)), innerSL_apply_norm]
    calc ((f x) ^ 3)⁻¹ * ‖x - x₀‖
        ≤ ((f x) ^ 3)⁻¹ * f x :=
          mul_le_mul_of_nonneg_left (norm_sub_le_barrierFn x₀ γ x) (by positivity)
      _ = (f x ^ 2)⁻¹ := by field_simp [hfpos.ne']
      _ ≤ (γ ^ 2)⁻¹ := (inv_le_inv₀ (sq_pos_of_pos hfpos) (sq_pos_of_pos hγ)).mpr
          (pow_le_pow_left₀ hγ.le hγf 2)
      _ = γ⁻¹ ^ 2 := (inv_pow γ 2).symm
  let s : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ -((f y) ^ 3)⁻¹
  have hs_deriv : HasFDerivAt s ((3 * (f x) ^ 2 / ((f x) ^ 3) ^ 2) • fderiv ℝ f x) x := by
    have hfx_deriv : HasFDerivAt f (fderiv ℝ f x) x :=
      (hasFDerivAt_barrierFn x₀ hγ x).congr_fderiv (fderiv_barrierFn x₀ hγ x).symm
    have hf3 : HasFDerivAt (fun y ↦ (f y) ^ 3) ((3 * (f x) ^ 2) • fderiv ℝ f x) x :=
      (hfx_deriv.pow 3).congr_fderiv (by
        ext v; simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]; ring)
    have hinv := (hasDerivAt_inv (pow_ne_zero 3 hfpos.ne')).comp_hasFDerivAt x hf3
    change HasFDerivAt (fun y ↦ ((f y) ^ 3)⁻¹) _ x at hinv
    exact hinv.neg.congr_fderiv (by
      ext v
      simp only [neg_apply, smul_apply, smul_eq_mul]
      ring)
  have hr2 : ‖iteratedFDeriv ℝ 2 r x‖ ≤ 4 * ((f x) ^ 3)⁻¹ := by
    rw [← norm_iteratedFDeriv_fderiv, hr_fderiv_eq, norm_iteratedFDeriv_one]
    have hsmul : HasFDerivAt (fun y ↦ s y • L y)
        (s x • inSL + ((3 * (f x) ^ 2 / ((f x) ^ 3) ^ 2) • fderiv ℝ f x).smulRight (L x))
        x :=
      hs_deriv.smul (hL_deriv x)
    rw [hsmul.fderiv]
    have ht1 : ‖s x • inSL‖ ≤ ((f x) ^ 3)⁻¹ := by
      rw [norm_smul, Real.norm_eq_abs, show s x = -((f x) ^ 3)⁻¹ from rfl, abs_neg,
        abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hfpos.le 3))]
      calc ((f x) ^ 3)⁻¹ * ‖inSL‖
          ≤ ((f x) ^ 3)⁻¹ * 1 := mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (by positivity)
        _ = ((f x) ^ 3)⁻¹ := mul_one _
    have ht2 :
        ‖((3 * (f x) ^ 2 / ((f x) ^ 3) ^ 2) • fderiv ℝ f x).smulRight (L x)‖ ≤
          3 * ((f x) ^ 3)⁻¹ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), innerSL_apply_norm]
      have h1 : ‖fderiv ℝ f x‖ ≤ 1 := norm_fderiv_barrierFn_le x₀ hγ x
      have h2 : ‖x - x₀‖ ≤ f x := norm_sub_le_barrierFn x₀ γ x
      calc (3 * (f x) ^ 2 / ((f x) ^ 3) ^ 2) * ‖fderiv ℝ f x‖ * ‖x - x₀‖
          ≤ (3 * (f x) ^ 2 / ((f x) ^ 3) ^ 2) * 1 * f x := by gcongr
        _ = 3 * ((f x) ^ 3)⁻¹ := by field_simp [hfpos.ne']
    exact (norm_add_le _ _).trans (by linarith)
  rw [← norm_iteratedFDeriv_fderiv, hfd_eq]
  have hle := norm_iteratedFDeriv_smul_le hr_cd hL_cd x (n := 2) (by simp)
  refine hle.trans ?_
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have hc21 : Nat.choose 2 1 = 2 := rfl
  have hsub21 : 2 - 1 = 1 := rfl
  have hsub22 : 2 - 2 = 0 := rfl
  rw [Nat.choose_zero_right, Nat.choose_self, hc21, Nat.sub_zero, hsub21, hsub22,
    Nat.cast_one, one_mul, one_mul, Nat.cast_ofNat, hL2, norm_zero, mul_zero, zero_add, hL0]
  have hterm1 : 2 * ‖iteratedFDeriv ℝ 1 r x‖ * ‖iteratedFDeriv ℝ 1 L x‖ ≤ 2 / γ ^ 2 := by
    calc 2 * ‖iteratedFDeriv ℝ 1 r x‖ * ‖iteratedFDeriv ℝ 1 L x‖
        ≤ 2 * γ⁻¹ ^ 2 * 1 := by gcongr
      _ = 2 / γ ^ 2 := by ring
  have hterm2 : ‖iteratedFDeriv ℝ 2 r x‖ * ‖x - x₀‖ ≤ 4 / γ ^ 2 := by
    calc ‖iteratedFDeriv ℝ 2 r x‖ * ‖x - x₀‖
        ≤ (4 * ((f x) ^ 3)⁻¹) * f x :=
          mul_le_mul hr2 (norm_sub_le_barrierFn x₀ γ x) (norm_nonneg _) (by positivity)
      _ = 4 * ((f x) ^ 2)⁻¹ := by field_simp [hfpos.ne']
      _ ≤ 4 * (γ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left
            ((inv_le_inv₀ (sq_pos_of_pos hfpos) (sq_pos_of_pos hγ)).mpr
              (pow_le_pow_left₀ hγ.le hγf 2)) (by norm_num)
      _ = 4 / γ ^ 2 := by ring
  exact (add_le_add hterm1 hterm2).trans_eq (by ring)

theorem c3Norm_barrierFn_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {R : ℝ}
    (hR : 0 < R) (hS : S ⊆ Metric.ball 0 R) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : x₀ ∈ Metric.ball 0 R) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    c3Norm S (barrierFn x₀ γ) ≤ (2 * R + 10) / γ ^ 2 := by
  have hγ_pos : 0 < γ := hγ.1
  have hγ_le : γ ≤ 1 := hγ.2
  have hγ_sq_le : γ ^ 2 ≤ 1 := by nlinarith
  have hcl : closure S ⊆ Metric.closedBall 0 R :=
    closure_minimal (hS.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hsup_le : ∀ (k : ℕ) (B : ℝ), 0 ≤ B →
      (∀ x ∈ closure S, ‖iteratedFDeriv ℝ k (barrierFn x₀ γ) x‖ ≤ B) →
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ k (barrierFn x₀ γ) x‖) '' closure S) ≤ B := by
    intro k B hB0 hB
    rcases Set.eq_empty_or_nonempty (closure S) with hemp | hne
    · simpa [hemp] using hB0
    · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hB x hx)
  have h0 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 0 (barrierFn x₀ γ) x‖) '' closure S) ≤
      2 * R + 1 := by
    refine hsup_le 0 (2 * R + 1) (by linarith) fun x hx ↦ ?_
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (barrierFn_pos x₀ hγ_pos x)]
    have hbd0 : barrierFn x₀ γ x ≤ ‖x - x₀‖ + γ := by
      rw [barrierFn_apply, Real.sqrt_le_iff]
      exact ⟨add_nonneg (norm_nonneg _) hγ_pos.le,
        by nlinarith [norm_nonneg (x - x₀), hγ_pos.le]⟩
    have hx_norm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hcl hx
    have hx₀_norm : ‖x₀‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
    have htri : ‖x - x₀‖ ≤ ‖x‖ + ‖x₀‖ := norm_sub_le x x₀
    linarith
  have h1 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 1 (barrierFn x₀ γ) x‖) '' closure S) ≤ 1 := by
    refine hsup_le 1 1 zero_le_one fun x _ ↦ ?_
    rw [norm_iteratedFDeriv_one]
    exact norm_fderiv_barrierFn_le x₀ hγ_pos x
  have h2 : sSup ((fun x ↦ ‖iteratedFDeriv ℝ 2 (barrierFn x₀ γ) x‖) '' closure S) ≤ 2 / γ :=
    hsup_le 2 (2 / γ) (by positivity) fun x _ ↦ norm_iteratedFDeriv_two_barrierFn_le x₀ hγ_pos x
  have h3 :
      sSup ((fun x ↦ ‖iteratedFDeriv ℝ 3 (barrierFn x₀ γ) x‖) '' closure S) ≤ 6 / γ ^ 2 :=
    hsup_le 3 (6 / γ ^ 2) (by positivity) fun x _ ↦
      norm_iteratedFDeriv_three_barrierFn_le x₀ hγ_pos x
  rw [c3Norm_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have hk0 : 2 * R + 1 ≤ (2 * R + 1) / γ ^ 2 :=
    le_div_self (by linarith) (by positivity) hγ_sq_le
  have hk1 : (1 : ℝ) ≤ 1 / γ ^ 2 := le_div_self zero_le_one (by positivity) hγ_sq_le
  have hk2 : 2 / γ ≤ 2 / γ ^ 2 := by
    rw [div_le_div_iff₀ hγ_pos (by positivity)]
    nlinarith
  calc _ ≤ (2 * R + 1) + 1 + 2 / γ + 6 / γ ^ 2 := by linarith
    _ ≤ (2 * R + 1) / γ ^ 2 + 1 / γ ^ 2 + 2 / γ ^ 2 + 6 / γ ^ 2 := by linarith
    _ = (2 * R + 10) / γ ^ 2 := by ring

end BarrierFn

/-! ### 2. Lazy Random-Walk Transition Matrix and Harmonic/Drift Lemmas -/

section LazyWalk

/-- Lazy random-walk transition matrix on `Fin N` with active region `D` and degree cap `M_deg`. -/
noncomputable def lazyWalkMatrix {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) (D : Finset (Fin N)) (M_deg : ℝ)
    (i j : Fin N) : ℝ :=
  if i ∈ D then
    if i = j then
      1 - WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg
    else
      adjWeight η ε x' i j / M_deg
  else
    if i = j then 1 else 0

lemma lazyWalkMatrix_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) (D : Finset (Fin N)) (M_deg : ℝ)
    (i j : Fin N) :
    lazyWalkMatrix η ε x' D M_deg i j =
      if i ∈ D then
        if i = j then
          1 - WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg
        else
          adjWeight η ε x' i j / M_deg
      else
        if i = j then 1 else 0 := rfl

@[simp, grind =] lemma lazyWalkMatrix_apply {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) (D : Finset (Fin N)) (M_deg : ℝ)
    (i j : Fin N) :
    lazyWalkMatrix η ε x' D M_deg i j =
      if i ∈ D then
        if i = j then
          1 - WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg
        else
          adjWeight η ε x' i j / M_deg
      else
        if i = j then 1 else 0 := rfl

private lemma row_sum_lazyWalkMatrix_mem {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) {D : Finset (Fin N)} (M_deg : ℝ)
    {i : Fin N} (hi : i ∈ D) :
    ∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j = 1 := by
  have hval : ∀ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j =
      if i = j then 1 - WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg
      else adjWeight η ε x' i j / M_deg := fun j ↦ by simp only [lazyWalkMatrix_def, hi, ↓reduceIte]
  simp_rw [hval]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, (if i = j then
          1 - WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg
        else adjWeight η ε x' i j / M_deg) =
        WeightedGraph.weightedDegree (adjWeight η ε x') i / M_deg := by
    rw [WeightedGraph.weightedDegree_eq_sum,
      ← Finset.add_sum_erase Finset.univ (adjWeight η ε x' i) (Finset.mem_univ i),
      adjWeight_self, zero_add, Finset.sum_div]
    exact Finset.sum_congr rfl fun j hj ↦ by
      have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm; simp [hne]
  rw [hrest]; ring

theorem isStochasticMatrix_lazyWalkMatrix {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x' : Fin N → EuclideanSpace ℝ (Fin d)) (D : Finset (Fin N))
    {M_deg : ℝ} (hM : 0 < M_deg)
    (hdeg : ∀ i ∈ D, WeightedGraph.weightedDegree (adjWeight η ε x') i ≤ M_deg) :
    ProbabilityTheory.Kernel.IsStochasticMatrix (lazyWalkMatrix η ε x' D M_deg) := by
  have hw := isGraphWeight_adjWeight hη hε x'
  rw [ProbabilityTheory.isStochasticMatrix_iff_finite]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [lazyWalkMatrix_def]
    split_ifs with hiD hij
    · exact sub_nonneg.mpr ((div_le_one hM).mpr (hdeg i hiD))
    · exact div_nonneg (hw.nonneg i j) hM.le
    · exact zero_le_one
    · exact le_rfl
  · by_cases hiD : i ∈ D
    · exact row_sum_lazyWalkMatrix_mem η ε x' M_deg hiD
    · simp [hiD]

theorem sum_lazyWalkMatrix_mul_sub {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) {D : Finset (Fin N)} (M_deg : ℝ)
    {i : Fin N} (hi : i ∈ D) (f : Fin N → ℝ) :
    ∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j * (f j - f i) =
      -(graphLaplacian η ε x' f i / M_deg) := by
  have hterm : ∀ j : Fin N,
      lazyWalkMatrix η ε x' D M_deg i j * (f j - f i) =
        -(adjWeight η ε x' i j * (f i - f j) / M_deg) := fun j ↦ by
    simp only [lazyWalkMatrix_def, hi, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ↓reduceIte]; ring
  simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← WeightedGraph.formalLaplacian_eq_sum, ← graphLaplacian_def]

theorem isHarmonic_lazyWalkMatrix_of_isLaplaceRegression {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) {D Z : Finset (Fin N)} (M_deg : ℝ)
    {g u' : Fin N → ℝ} (hu : IsLaplaceRegression η ε x' Z g u') :
    ∀ i ∈ D \ Z, ∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j * u' j = u' i := by
  intro i hi
  rcases Finset.mem_sdiff.mp hi with ⟨hiD, hiZ⟩
  have hlap : graphLaplacian η ε x' u' i = 0 :=
    ((isLaplaceRegression_iff η ε x' Z g u').mp hu).2 i hiZ
  have hsub := sum_lazyWalkMatrix_mul_sub η ε x' M_deg hiD u'
  rw [hlap, zero_div, neg_zero] at hsub
  have hsplit : ∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j * (u' j - u' i) =
      (∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j * u' j) -
        (∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j) * u' i := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, row_sum_lazyWalkMatrix_mem η ε x' M_deg hiD, one_mul, sub_eq_zero] at hsub
  exact hsub

theorem dist_lt_of_lazyWalkMatrix_pos {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) {x' : Fin N → EuclideanSpace ℝ (Fin d)} {D : Finset (Fin N)}
    {M_deg : ℝ} (hM : 0 < M_deg) {i j : Fin N}
    (hpos : 0 < lazyWalkMatrix η ε x' D M_deg i j) :
    dist (x' i) (x' j) < 2 * ε := by
  by_cases hij : i = j
  · subst hij
    simpa [dist_self] using mul_pos (by norm_num : (0 : ℝ) < 2) hε
  · rw [lazyWalkMatrix_def] at hpos
    by_cases hiD : i ∈ D
    · simp only [hiD, hij, ↓reduceIte] at hpos
      have hadj : 0 < adjWeight η ε x' i j := (div_pos_iff_of_pos_right hM).mp hpos
      rw [adjWeight_of_ne η ε x' hij] at hadj
      by_contra hge
      rw [not_lt] at hge
      exact hadj.ne' (rawWeight_eq_zero_of_ge_two_mul hη hε x' hge)
    · simp only [hiD, hij, ↓reduceIte] at hpos
      exact (lt_irrefl (0 : ℝ) hpos).elim

theorem adjWeight_pos_of_lazyWalkMatrix_pos_ne {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) (D : Finset (Fin N)) {M_deg : ℝ} (hM : 0 < M_deg)
    {i j : Fin N} (hij : i ≠ j) (hpos : 0 < lazyWalkMatrix η ε x' D M_deg i j) :
    0 < adjWeight η ε x' i j := by
  rw [lazyWalkMatrix_def] at hpos
  by_cases hiD : i ∈ D
  · simp only [hiD, hij, ↓reduceIte] at hpos
    exact (div_pos_iff_of_pos_right hM).mp hpos
  · simp only [hiD, hij, ↓reduceIte] at hpos
    exact (lt_irrefl (0 : ℝ) hpos).elim

theorem mem_of_lazyWalkMatrix_pos {d N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x' : Fin N → EuclideanSpace ℝ (Fin d)} {D : Finset (Fin N)}
    (hD : ∀ k ∈ D, x' k ∈ interiorRegion Ω (2 * ε)) {M_deg : ℝ} (hM : 0 < M_deg)
    {i j : Fin N} (hi : i ∈ D) (hpos : 0 < lazyWalkMatrix η ε x' D M_deg i j) :
    x' j ∈ Ω := by
  have hdist : dist (x' j) (x' i) < 2 * ε := by
    rw [dist_comm]
    exact dist_lt_of_lazyWalkMatrix_pos hη hε hM hpos
  exact ball_subset_of_mem_interiorRegion hΩ (hD i hi) (Metric.mem_ball.mpr hdist)

theorem labeledDegree_div_le_sum_lazyWalkMatrix {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) {D Z : Finset (Fin N)} {M_deg : ℝ}
    {i : Fin N} (hiD : i ∈ D) (hiZ : i ∉ Z) :
    labeledDegree η ε x' Z i / M_deg ≤ ∑ j ∈ Z, lazyWalkMatrix η ε x' D M_deg i j := by
  rw [labeledDegree_def, Finset.sum_div]
  refine le_of_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
  have hij : i ≠ j := fun h ↦ hiZ (h ▸ hj)
  simp only [lazyWalkMatrix_def, hiD, hij, ↓reduceIte, adjWeight_of_ne η ε x' hij]

theorem abs_sum_lazyWalkMatrix_mul_sub_le {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x' : Fin N → EuclideanSpace ℝ (Fin d)) {D : Finset (Fin N)} {M_deg : ℝ}
    (hM : 0 < M_deg) {i : Fin N} (hiD : i ∈ D) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    |∑ j : Fin N, lazyWalkMatrix η ε x' D M_deg i j * (φ (x' j) - φ (x' i))| ≤
      |graphLaplacian η ε x' (fun k ↦ φ (x' k)) i| / M_deg := by
  rw [sum_lazyWalkMatrix_mul_sub η ε x' M_deg hiD (fun k ↦ φ (x' k)), abs_neg,
    abs_div, abs_of_pos hM]

end LazyWalk

/-! ### 3. Quantitative Convergence Theorems (`thm:app:Conv` & Neighborhood Variant) -/

section Convergence

private lemma dist_le_sqrt_mul_of_forall_coord_abs_le {d : ℕ}
    {x y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k : Fin d, |y k - x k| ≤ δ) :
    dist y x ≤ Real.sqrt d * δ := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum : ∑ k : Fin d, ‖(y - x) k‖ ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
    calc ∑ k : Fin d, ‖(y - x) k‖ ^ 2
        ≤ ∑ _k : Fin d, δ ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            have hk : ‖(y - x) k‖ = |y k - x k| := rfl
            rw [hk]
            exact pow_le_pow_left₀ (abs_nonneg _) (h k) 2
      _ = (d : ℝ) * δ ^ 2 := by simp
  calc Real.sqrt (∑ k : Fin d, ‖(y - x) k‖ ^ 2)
      ≤ Real.sqrt ((d : ℝ) * δ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * Real.sqrt (δ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg d) _
    _ = Real.sqrt d * δ := by rw [Real.sqrt_sq hδ]

private lemma finitePathProb_biUnion_finset_le {V ι : Type*} [Fintype V] [DecidableEq V]
    {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    (s : Finset ι) (B : ι → Set (Fin (K + 1) → V)) :
    ProbabilityTheory.finitePathProb P K x₀ (⋃ i ∈ s, B i) ≤
      ∑ i ∈ s, ProbabilityTheory.finitePathProb P K x₀ (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [ProbabilityTheory.finitePathProb_apply, ProbabilityTheory.finitePathExpect_apply]
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (ProbabilityTheory.finitePathProb_union_le hP K x₀ _ _).trans (add_le_add_right ih _)

private lemma finitePathProb_iUnion_fin_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y) (K : ℕ) (x₀ : V)
    (B : Fin d → Set (Fin (K + 1) → V)) :
    ProbabilityTheory.finitePathProb P K x₀ (⋃ k : Fin d, B k) ≤
      ∑ k : Fin d, ProbabilityTheory.finitePathProb P K x₀ (B k) := by
  have heq : (⋃ k : Fin d, B k) = ⋃ k ∈ (Finset.univ : Finset (Fin d)), B k := by
    ext ω; simp
  rw [heq]
  exact finitePathProb_biUnion_finset_le hP K x₀ Finset.univ B

private lemma finitePathWeight_pos_mem {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) {x' : Fin N → EuclideanSpace ℝ (Fin d)}
    {D : Finset (Fin N)} {M_deg : ℝ} (hM : 0 < M_deg)
    (hdeg : ∀ i ∈ D, WeightedGraph.weightedDegree (adjWeight η ε x') i ≤ M_deg)
    {K : ℕ} {i₀ : Fin N} {ω : Fin (K + 1) → Fin N}
    (hω : 0 < ProbabilityTheory.finitePathWeight (lazyWalkMatrix η ε x' D M_deg) K i₀ ω) :
    ω 0 = i₀ ∧ ∀ t : Fin K, 0 < lazyWalkMatrix η ε x' D M_deg (ω t.castSucc) (ω t.succ) := by
  have hP := (isStochasticMatrix_lazyWalkMatrix hη hε x' D hM hdeg).nonneg
  rw [ProbabilityTheory.finitePathWeight_apply] at hω
  have h0 : ω 0 = i₀ := by
    by_contra hne
    simp [hne] at hω
  refine ⟨h0, fun t ↦ ?_⟩
  by_contra hle
  have hzero : lazyWalkMatrix η ε x' D M_deg (ω t.castSucc) (ω t.succ) = 0 :=
    le_antisymm (not_lt.mp hle) (hP _ _)
  have hprod0 : ∏ s : Fin K, lazyWalkMatrix η ε x' D M_deg (ω s.castSucc) (ω s.succ) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ t) hzero
  rw [hprod0, mul_zero] at hω
  exact lt_irrefl 0 hω

private lemma reachable_of_finitePathWeight_pos {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x' : Fin N → EuclideanSpace ℝ (Fin d)} {D : Finset (Fin N)} {M_deg : ℝ}
    (hM : 0 < M_deg)
    (hdeg : ∀ i ∈ D, WeightedGraph.weightedDegree (adjWeight η ε x') i ≤ M_deg)
    {K : ℕ} {i₀ : Fin N} {ω : Fin (K + 1) → Fin N}
    (hω : 0 < ProbabilityTheory.finitePathWeight (lazyWalkMatrix η ε x' D M_deg) K i₀ ω) :
    ∀ t : Fin (K + 1),
      (WeightedGraph.supportGraph (adjWeight η ε x')
        (isGraphWeight_adjWeight hη hε x')).Reachable i₀ (ω t) := by
  obtain ⟨h0, hstep⟩ := finitePathWeight_pos_mem hη hε hM hdeg hω
  have hreach_nat : ∀ (n : ℕ) (hn : n < K + 1),
      (WeightedGraph.supportGraph (adjWeight η ε x')
        (isGraphWeight_adjWeight hη hε x')).Reachable i₀ (ω ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp [h0]
    | succ n ih =>
      intro hn
      have hn' : n < K + 1 := Nat.lt_of_succ_lt hn
      have hnK : n < K := Nat.lt_of_succ_lt_succ hn
      have hprev := ih hn'
      let t : Fin K := ⟨n, hnK⟩
      have ht_pos := hstep t
      have hcast : t.castSucc = ⟨n, hn'⟩ := Fin.ext rfl
      have hsucc : t.succ = ⟨n + 1, hn⟩ := Fin.ext rfl
      rw [← hcast] at hprev
      by_cases heq : ω ⟨n, hn'⟩ = ω ⟨n + 1, hn⟩
      · rw [← heq]
        simpa [hcast] using hprev
      · rw [← hcast] at heq
        rw [← hsucc] at heq ⊢
        have hadj := adjWeight_pos_of_lazyWalkMatrix_pos_ne η ε x' D hM heq ht_pos
        exact hprev.trans ((WeightedGraph.supportGraph_adj _ _ _ _).mpr hadj).reachable
  intro t
  exact hreach_nat t.1 t.isLt

private lemma stoppedValue_eq_of_lt_stoppedPathIndex {V : Type*} [DecidableEq V]
    (D : Finset V) {K : ℕ} (ω : Fin (K + 1) → V) {t : Fin (K + 1)}
    (ht : t < ProbabilityTheory.stoppedPathIndex D ω) (φ : V → ℝ) :
    ProbabilityTheory.stoppedValue D t ω φ = φ (ω t) := by
  have hall : ∀ s : Fin t.1, (ProbabilityTheory.prefixPath t ω) s.castSucc ∈ D := fun s ↦ by
    have hs : (⟨s.1, by omega⟩ : Fin (K + 1)) < ProbabilityTheory.stoppedPathIndex D ω :=
      lt_of_lt_of_le (Fin.mk_lt_mk.mpr s.isLt) ht.le
    exact ProbabilityTheory.stoppedPathIndex_lt_mem D ω hs
  have hlast : ProbabilityTheory.stoppedPathIndex D (ProbabilityTheory.prefixPath t ω) =
      Fin.last t.1 :=
    (ProbabilityTheory.stoppedPathIndex_eq_last_iff D (ProbabilityTheory.prefixPath t ω)).mpr hall
  rw [ProbabilityTheory.stoppedValue_def, hlast, ProbabilityTheory.prefixPath_apply]
  rfl

private theorem theorem_app_Conv_core {d : ℕ}
    {Ω S : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsAdmissibleDomain Ω)
    (hΩS : Ω ⊆ S) (hS_bdd : Bornology.IsBounded S)
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : IsAdmissibleDensity Ω ρ)
    {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ S)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C₀ > 0, ∃ C_bar > 0, ∀ (N : ℕ) {ε β : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Icc (ε ^ 2) 1 →
      ∀ (x' : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (u' : Fin N → ℝ),
        (∀ z ∈ Z, x' z ∈ S) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) →
          |nodeDegree η ε x' i - etaMassConst (d := d) η * N * ρ (x' i)| ≤
            C * N * Real.sqrt β) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → c * N * β ≤ labeledDegree η ε x' Z i) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → ∀ φ, IsC3OnClosure Ω φ →
          |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i -
            continuumLaplacian η ρ φ (x' i)| ≤ C * c3Norm Ω φ * (Real.sqrt β / ε)) →
        IsLaplaceRegression η ε x' Z (fun i ↦ ℓ (x' i)) u' →
        ∀ i₀ : Fin N,
          x' i₀ ∈ interiorRegion Ω
            ((C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) →
          |u' i₀ - ℓ (x' i₀)| ≤
            (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
  classical
  obtain ⟨R₀, hSR₀⟩ := hS_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  let R_S : ℝ := max R₀ 1
  have hR_S_pos : 0 < R_S := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hS_ball : S ⊆ Metric.ball 0 R_S := hSR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨M_ρ, hM_ρ⟩ := hρ.exists_upperBound
  obtain ⟨x_wit, hx_wit⟩ := hΩ.nonempty
  have hM_ρ_nonneg : 0 ≤ M_ρ := (abs_nonneg (ρ x_wit)).trans (hM_ρ.1 x_wit hx_wit).1
  have hM_ρ_bound : ∀ k ≤ 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k ρ x‖ ≤ M_ρ := fun k hk x hx ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using (hM_ρ.1 x hx).1
    · simpa [norm_iteratedFDeriv_one] using (hM_ρ.1 x hx).2.1
  obtain ⟨C_L, _hC_L_pos, hC_L⟩ := abs_continuumLaplacian_le η hΩ.isOpen
    hΩ.isBounded (hρ.contDiffOn.of_le (by norm_num)) hM_ρ_bound
  let M_deg_coeff : ℝ := etaMassConst (d := d) η * M_ρ + C
  have hmass_nn : 0 ≤ etaMassConst (d := d) η := etaMassConst_nonneg hη.1
  have hM_deg_coeff_pos : 0 < M_deg_coeff := by dsimp [M_deg_coeff]; positivity
  let K_coeff : ℝ := 18 * M_deg_coeff / c
  have hK_coeff_pos : 0 < K_coeff := by dsimp [K_coeff]; positivity
  let b_coeff : ℝ := (C + C_L) * (R_S + 1) / M_deg_coeff
  have hb_coeff_pos : 0 < b_coeff := by dsimp [b_coeff]; positivity
  let M_sq : ℝ := 8 * K_coeff * (8 * (d : ℝ) + 8) + 1
  have hM_sq_ge_one : 1 ≤ M_sq := by
    dsimp [M_sq]; linarith only [show 0 ≤ 8 * K_coeff * (8 * (d : ℝ) + 8) by positivity]
  let C₁ : ℝ := 2 * (K_coeff * b_coeff) + 2 * M_sq
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let C₀ : ℝ := Real.sqrt d * C₁ + 5
  let C_bar : ℝ := max 1 ((L : ℝ) * (Real.sqrt d * C₁ + 2 + R_S))
  refine ⟨C₀, by positivity, C_bar, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N ε β hε hβ x' Z u' hxZ hdeg_up hlab hlap hu i₀ hi₀
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact i₀.elim0
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hε_pos : 0 < ε := hε.1
  have hβ_pos : 0 < β := lt_of_lt_of_le (sq_pos_of_pos hε_pos) hβ.1
  have hsqrtβ_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ_pos
  have hsqrtβ_le : Real.sqrt β ≤ 1 := Real.sqrt_le_one.mpr hβ.2
  have hε_le_sqrtβ : ε ≤ Real.sqrt β :=
    (Real.sqrt_sq hε_pos.le).symm.trans_le (Real.sqrt_le_sqrt hβ.1)
  have hone_le_ratio : 1 ≤ Real.sqrt β / ε := (one_le_div hε_pos).mpr hε_le_sqrtβ
  have hlog_nonneg : 0 ≤ Real.log (Real.sqrt β / ε) := Real.log_nonneg hone_le_ratio
  have h1log_ge_one : 1 ≤ 1 + Real.log (Real.sqrt β / ε) := by linarith only [hlog_nonneg]
  have hε_le_unit : ε ≤ (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
    nlinarith only [le_div_self hε_pos.le hsqrtβ_pos hsqrtβ_le, h1log_ge_one,
      div_pos hε_pos hsqrtβ_pos]
  let τ : ℝ := (C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  let D : Finset (Fin N) := Finset.univ.filter (fun i ↦ x' i ∈ interiorRegion Ω (2 * ε))
  have hi₀_mem_D : i₀ ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, interiorRegion_anti Ω ?_ hi₀⟩
    have hC₀_ge : 5 ≤ C₀ := by
      dsimp [C₀]; linarith only [mul_nonneg (Real.sqrt_nonneg d) hC₁_pos.le]
    calc 2 * ε ≤ 2 * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
          by linarith only [hε_le_unit]
      _ ≤ C₀ * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
          gcongr; linarith only [hC₀_ge]
      _ = τ := by dsimp [τ]; ring
  have hi₀_int : x' i₀ ∈ interiorRegion Ω (2 * ε) := (Finset.mem_filter.mp hi₀_mem_D).2
  let M_deg : ℝ := M_deg_coeff * (N : ℝ)
  have hM_deg_pos : 0 < M_deg := mul_pos hM_deg_coeff_pos hN_real_pos
  have hnd_le_M : ∀ i ∈ D, nodeDegree η ε x' i ≤ M_deg := fun i hi ↦ by
    have hi_int : x' i ∈ interiorRegion Ω (2 * ε) := (Finset.mem_filter.mp hi).2
    have hnd_le : nodeDegree η ε x' i ≤
        etaMassConst (d := d) η * N * ρ (x' i) + C * N * Real.sqrt β := by
      linarith only [(abs_le.mp (hdeg_up i hi_int)).2]
    have hρ_le : ρ (x' i) ≤ M_ρ :=
      (le_abs_self _).trans (hM_ρ.1 (x' i) (interiorRegion_subset Ω (2 * ε) hi_int)).1
    calc nodeDegree η ε x' i ≤ _ := hnd_le
      _ ≤ etaMassConst (d := d) η * (N : ℝ) * M_ρ + C * (N : ℝ) :=
          add_le_add (by gcongr) (mul_le_of_le_one_right (by positivity) hsqrtβ_le)
      _ = M_deg := by dsimp [M_deg, M_deg_coeff]; ring
  have hdeg_D : ∀ i ∈ D, WeightedGraph.weightedDegree (adjWeight η ε x') i ≤ M_deg := fun i hi ↦ by
    linarith only [nodeDegree_eq_weightedDegree_add_self η ε x' i,
      rawWeight_nonneg hη hε_pos x' i i, hnd_le_M i hi]
  let P : Fin N → Fin N → ℝ := lazyWalkMatrix η ε x' D M_deg
  have hP_stoch : ProbabilityTheory.Kernel.IsStochasticMatrix P :=
    isStochasticMatrix_lazyWalkMatrix hη hε_pos x' D hM_deg_pos hdeg_D
  let p₀ : ℝ := c * β / M_deg_coeff
  have hp₀_pos : 0 < p₀ := div_pos (mul_pos hc hβ_pos) hM_deg_coeff_pos
  have hp₀_le_one : p₀ ≤ 1 := by
    have hcNβ : (c * β) * (N : ℝ) ≤ M_deg_coeff * (N : ℝ) := by
      simpa [M_deg, mul_comm, mul_left_comm, mul_assoc] using
        (hlab i₀ hi₀_int).trans ((labeledDegree_le_nodeDegree hη hε_pos x' Z i₀).trans
          (hnd_le_M i₀ hi₀_mem_D))
    exact (div_le_one hM_deg_coeff_pos).mpr (le_of_mul_le_mul_right hcNβ hN_real_pos)
  have hstep_Z : ∀ i ∈ D, i ∉ Z → p₀ ≤ ∑ j ∈ Z, P i j := fun i hiD hiZ ↦ by
    have hp₀_eq : p₀ = (c * (N : ℝ) * β) / M_deg := by
      dsimp [p₀, M_deg]; field_simp [hN_real_pos.ne', hM_deg_coeff_pos.ne']
    calc p₀ = (c * (N : ℝ) * β) / M_deg := hp₀_eq
      _ ≤ labeledDegree η ε x' Z i / M_deg :=
          div_le_div_of_nonneg_right (hlab i (Finset.mem_filter.mp hiD).2) hM_deg_pos.le
      _ ≤ ∑ j ∈ Z, P i j := labeledDegree_div_le_sum_lazyWalkMatrix (M_deg := M_deg) η ε x' hiD hiZ
  let K : ℕ := Nat.ceil ((1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)))
  have h8ratio : 8 ≤ 8 * Real.sqrt β / ε := by
    calc (8 : ℝ) = 8 * 1 := (mul_one 8).symm
      _ ≤ 8 * (Real.sqrt β / ε) := mul_le_mul_of_nonneg_left hone_le_ratio (by norm_num)
      _ = 8 * Real.sqrt β / ε := (mul_div_assoc 8 (Real.sqrt β) ε).symm
  have hlog8_pos : 0 < Real.log (8 * Real.sqrt β / ε) := Real.log_pos (by linarith only [h8ratio])
  have hK_arg_ge_two : 2 ≤ (1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)) :=
    by nlinarith only [one_le_one_div hp₀_pos hp₀_le_one, hlog8_pos]
  have hK_pos : 0 < K := Nat.ceil_pos.mpr (by linarith only [hK_arg_ge_two])
  have hK_ge : (1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)) ≤ (K : ℝ) := Nat.le_ceil _
  have hK_upper : (K : ℝ) ≤ (K_coeff / β) * (1 + Real.log (Real.sqrt β / ε)) := by
    have hceil := Nat.ceil_lt_add_one
      (by linarith only [hK_arg_ge_two] : 0 ≤ (1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)))
    have hlog8_le : Real.log 8 ≤ 7 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hsum_le : 2 + Real.log (8 * Real.sqrt β / ε) ≤ 9 * (1 + Real.log (Real.sqrt β / ε)) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
      linarith only [hlog8_le, hlog_nonneg]
    have hK_le2 : (K : ℝ) ≤ (2 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)) := by
      have h1 : (K : ℝ) ≤ 2 * ((1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε))) := by
        linarith only [hceil, hK_arg_ge_two]
      linarith only [h1, show 2 * ((1 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε))) =
        (2 / p₀) * (2 + Real.log (8 * Real.sqrt β / ε)) by ring]
    calc (K : ℝ) ≤ (2 / p₀) * (9 * (1 + Real.log (Real.sqrt β / ε))) :=
          hK_le2.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
      _ = (K_coeff / β) * (1 + Real.log (Real.sqrt β / ε)) := by
          dsimp [K_coeff, p₀]; field_simp [hc.ne', hβ_pos.ne', hM_deg_coeff_pos.ne']; ring
  let B_hit : Set (Fin (K + 1) → Fin N) :=
    {ω | ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω) ∈ D ∧
      ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω) ∉ Z}
  have hB_hit_prob :
      ProbabilityTheory.finitePathProb P K i₀ B_hit ≤ (1 / 8 : ℝ) * (ε / Real.sqrt β) := by
    have hgeom := ProbabilityTheory.finitePathProb_stopped_sdiff_mem_le
      hP_stoch D Z ⟨hp₀_pos.le, hp₀_le_one⟩ hstep_Z K i₀
    have hpow_le : (1 - p₀) ^ K ≤ Real.exp (-((K : ℝ) * p₀)) := by
      calc (1 - p₀) ^ K ≤ (Real.exp (-p₀)) ^ K :=
            pow_le_pow_left₀ (sub_nonneg.mpr hp₀_le_one)
              (by linarith only [Real.add_one_le_exp (-p₀)]) K
        _ = Real.exp (-((K : ℝ) * p₀)) := by rw [← Real.exp_nat_mul]; ring_nf
    have hKp : 2 + Real.log (8 * Real.sqrt β / ε) ≤ (K : ℝ) * p₀ := by
      have hmul := mul_le_mul_of_nonneg_right hK_ge hp₀_pos.le
      rwa [one_div, mul_right_comm, inv_mul_cancel₀ hp₀_pos.ne', one_mul] at hmul
    calc ProbabilityTheory.finitePathProb P K i₀ B_hit ≤ (1 - p₀) ^ K := hgeom
      _ ≤ Real.exp (-((K : ℝ) * p₀)) := hpow_le
      _ ≤ Real.exp (-(2 + Real.log (8 * Real.sqrt β / ε))) :=
          Real.exp_le_exp.mpr (by linarith only [hKp])
      _ = Real.exp (-2) * Real.exp (-Real.log (8 * Real.sqrt β / ε)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ 1 * (ε / (8 * Real.sqrt β)) := mul_le_mul (Real.exp_le_one_iff.mpr (by norm_num))
          (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
          (Real.exp_pos _).le zero_le_one
      _ = (1 / 8 : ℝ) * (ε / Real.sqrt β) := by ring
  let b : ℝ := b_coeff * ε * Real.sqrt β
  have hb_pos : 0 < b := by positivity
  let R_step : ℝ := 2 * ε
  have hR_step_pos : 0 < R_step := mul_pos (by norm_num) hε_pos
  let δ : ℝ := C₁ * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))
  have hδ_pos : 0 < δ := by positivity
  have hKb_le_half : (K : ℝ) * b ≤ δ / 2 := by
    calc (K : ℝ) * b
        ≤ ((K_coeff / β) * (1 + Real.log (Real.sqrt β / ε))) * (b_coeff * ε * Real.sqrt β) :=
          mul_le_mul_of_nonneg_right hK_upper hb_pos.le
      _ = (K_coeff * b_coeff) * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
          field_simp [hβ_pos.ne', hsqrtβ_pos.ne']; rw [Real.sq_sqrt hβ_pos.le]
      _ ≤ (C₁ / 2) * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
          have hC₁_half : K_coeff * b_coeff ≤ C₁ / 2 := by dsimp [C₁]; linarith only [hM_sq_ge_one]
          gcongr
      _ = δ / 2 := by dsimp [δ]; ring
  let B_coord : Fin d → Set (Fin (K + 1) → Fin N) := fun k ↦
    {ω | ∃ t : Fin (K + 1),
      δ ≤ |ProbabilityTheory.stoppedValue (D \ Z) t ω (fun i ↦ x' i k) - x' i₀ k|}
  have hB_coord_prob : ∀ k : Fin d,
      ProbabilityTheory.finitePathProb P K i₀ (B_coord k) ≤
        (1 / (4 * (d : ℝ))) * (ε / Real.sqrt β) := fun k ↦ by
    have hstep_k : ∀ i ∈ D \ Z, ∀ j : Fin N, 0 < P i j → |x' j k - x' i k| ≤ R_step :=
      fun i _ j hij ↦ by
        have hdist := dist_lt_of_lazyWalkMatrix_pos hη hε_pos hM_deg_pos hij
        have hcoord : |x' j k - x' i k| ≤ dist (x' j) (x' i) := by
          rw [dist_eq_norm]; simpa using PiLp.norm_apply_le (x' j - x' i) k
        rw [dist_comm] at hdist; exact hcoord.trans hdist.le
    have hdrift_k : ∀ i ∈ D \ Z, |∑ j : Fin N, P i j * (x' j k - x' i k)| ≤ b := fun i hi ↦ by
      have hiD : i ∈ D := (Finset.mem_sdiff.mp hi).1
      have hi_int : x' i ∈ interiorRegion Ω (2 * ε) := (Finset.mem_filter.mp hiD).2
      have hlap_k := hlap i hi_int (fun x ↦ x k) (isC3OnClosure_coordProj k Ω)
      have hcont_k := hC_L (fun x ↦ x k) (isC3OnClosure_coordProj k Ω)
        (x' i) (interiorRegion_subset Ω (2 * ε) hi_int)
      have hc3_Ω : c3Norm Ω (fun x ↦ x k) ≤ R_S + 1 :=
        c3Norm_coordProj_le hR_S_pos (hΩS.trans hS_ball) k
      have hgl_norm : |(1 / ((N : ℝ) * ε ^ 2)) *
          graphLaplacian η ε x' (fun m ↦ x' m k) i| ≤
          (C + C_L) * (R_S + 1) * (Real.sqrt β / ε) := by
        have hCL_step : C_L * c3Norm Ω (fun x ↦ x k) ≤ C_L * (R_S + 1) * (Real.sqrt β / ε) :=
          (by gcongr : C_L * c3Norm Ω (fun x ↦ x k) ≤ C_L * (R_S + 1)).trans
            (le_mul_of_one_le_right (by positivity) hone_le_ratio)
        calc |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun m ↦ x' m k) i|
            = |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun m ↦ x' m k) i -
                continuumLaplacian η ρ (fun x ↦ x k) (x' i) +
                continuumLaplacian η ρ (fun x ↦ x k) (x' i)| := by rw [sub_add_cancel]
          _ ≤ _ := abs_add_le _ _
          _ ≤ C * c3Norm Ω (fun x ↦ x k) * (Real.sqrt β / ε) +
              C_L * c3Norm Ω (fun x ↦ x k) := add_le_add hlap_k hcont_k
          _ ≤ C * (R_S + 1) * (Real.sqrt β / ε) +
              C_L * (R_S + 1) * (Real.sqrt β / ε) := add_le_add (by gcongr) hCL_step
          _ = (C + C_L) * (R_S + 1) * (Real.sqrt β / ε) := by ring
      have hgl_mul : |graphLaplacian η ε x' (fun m ↦ x' m k) i| ≤
          ((N : ℝ) * ε ^ 2) * ((C + C_L) * (R_S + 1) * (Real.sqrt β / ε)) := by
        have hpos_den : 0 < (N : ℝ) * ε ^ 2 := by positivity
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hpos_den), one_div, inv_mul_le_iff₀ hpos_den]
          at hgl_norm
        simpa [mul_comm] using hgl_norm
      calc |∑ j : Fin N, P i j * (x' j k - x' i k)|
          ≤ |graphLaplacian η ε x' (fun m ↦ x' m k) i| / M_deg :=
            abs_sum_lazyWalkMatrix_mul_sub_le η ε x' hM_deg_pos hiD (fun x ↦ x k)
        _ ≤ (((N : ℝ) * ε ^ 2) * ((C + C_L) * (R_S + 1) * (Real.sqrt β / ε))) / M_deg :=
            div_le_div_of_nonneg_right hgl_mul hM_deg_pos.le
        _ = b := by
            dsimp [b, b_coeff, M_deg]
            field_simp [hN_real_pos.ne', hε_pos.ne', hM_deg_coeff_pos.ne']
    have hhoeff := ProbabilityTheory.finitePathProb_exists_abs_stopped_sub_ge_le
      hP_stoch (D \ Z) (fun i ↦ x' i k) hR_step_pos hb_pos.le hK_pos i₀ (δ := δ)
      (by linarith only [hKb_le_half, hδ_pos]) hstep_k hdrift_k
    have hexp_ge : Real.log (8 * (d : ℝ) * Real.sqrt β / ε) ≤
        (δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R_step ^ 2) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hΩ.dim_pos
      have hden_le : 2 * (K : ℝ) * R_step ^ 2 ≤
          8 * K_coeff * (ε ^ 2 / β) * (1 + Real.log (Real.sqrt β / ε)) := by
        calc 2 * (K : ℝ) * R_step ^ 2 = 8 * (K : ℝ) * ε ^ 2 := by dsimp [R_step]; ring
          _ ≤ 8 * ((K_coeff / β) * (1 + Real.log (Real.sqrt β / ε))) * ε ^ 2 := by gcongr
          _ = 8 * K_coeff * (ε ^ 2 / β) * (1 + Real.log (Real.sqrt β / ε)) := by ring
      have hnum_ge : (δ / 2) ^ 2 ≤ (δ - (K : ℝ) * b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith only [hKb_le_half]) 2
      have hratio_ge : (8 * (d : ℝ) + 8) * (1 + Real.log (Real.sqrt β / ε)) ≤
          (δ / 2) ^ 2 / (8 * K_coeff * (ε ^ 2 / β) * (1 + Real.log (Real.sqrt β / ε))) := by
        have hM_sq_bd : 8 * K_coeff * (8 * (d : ℝ) + 8) ≤ (C₁ / 2) ^ 2 := by
          have hC₁_ge : M_sq ≤ C₁ / 2 := by
            dsimp [C₁]; linarith only [mul_pos hK_coeff_pos hb_coeff_pos]
          have hsq1 : M_sq ≤ M_sq ^ 2 := le_self_pow₀ hM_sq_ge_one (by norm_num)
          have hM_sq_gt : 8 * K_coeff * (8 * (d : ℝ) + 8) ≤ M_sq := by
            dsimp [M_sq]; linarith only []
          exact hM_sq_gt.trans (hsq1.trans (pow_le_pow_left₀ (by positivity) hC₁_ge 2))
        rw [le_div_iff₀ (by positivity)]
        have hnum_eq : (δ / 2) ^ 2 =
            (C₁ / 2) ^ 2 * (ε ^ 2 / β) * (1 + Real.log (Real.sqrt β / ε)) ^ 2 := by
          dsimp [δ]; rw [div_pow, mul_pow, mul_pow, div_pow, Real.sq_sqrt hβ_pos.le]; ring
        have hmul1 :
            (8 * (d : ℝ) + 8) * (1 + Real.log (Real.sqrt β / ε)) *
              (8 * K_coeff * (ε ^ 2 / β) * (1 + Real.log (Real.sqrt β / ε))) =
            (8 * K_coeff * (8 * (d : ℝ) + 8)) * (ε ^ 2 / β) *
              (1 + Real.log (Real.sqrt β / ε)) ^ 2 := by ring
        rw [hnum_eq, hmul1]; gcongr
      have hlog8d_le : Real.log (8 * (d : ℝ) * Real.sqrt β / ε) ≤
          (8 * (d : ℝ) + 8) * (1 + Real.log (Real.sqrt β / ε)) := by
        rw [mul_div_assoc, Real.log_mul (by positivity) (by positivity)]
        have hl1 : Real.log (8 * (d : ℝ)) ≤ 8 * (d : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 8 * (d : ℝ))]
        have hlin : 8 * (d : ℝ) + Real.log (Real.sqrt β / ε) ≤
            (8 * (d : ℝ) + 8) * (1 + Real.log (Real.sqrt β / ε)) := by
          nlinarith only [hd_pos, hlog_nonneg]
        linarith only [hl1, hlin]
      exact hlog8d_le.trans
        (hratio_ge.trans (div_le_div₀ (by positivity) hnum_ge (by positivity) hden_le))
    calc ProbabilityTheory.finitePathProb P K i₀ (B_coord k)
        ≤ 2 * Real.exp (-((δ - (K : ℝ) * b) ^ 2 / (2 * (K : ℝ) * R_step ^ 2))) := by
          simpa [neg_div] using hhoeff
      _ ≤ 2 * Real.exp (-Real.log (8 * (d : ℝ) * Real.sqrt β / ε)) := by gcongr
      _ = (1 / (4 * (d : ℝ))) * (ε / Real.sqrt β) := by
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hΩ.dim_pos
          rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
          field_simp [hd_pos.ne', hε_pos.ne', hsqrtβ_pos.ne']; ring
  let B : Set (Fin (K + 1) → Fin N) := B_hit ∪ ⋃ k : Fin d, B_coord k
  have hB_prob :
      ProbabilityTheory.finitePathProb P K i₀ B ≤ (1 / 2 : ℝ) * (ε / Real.sqrt β) := by
    have hunion := ProbabilityTheory.finitePathProb_union_le hP_stoch.nonneg K i₀ B_hit
      (⋃ k : Fin d, B_coord k)
    have hcoord_sum : ProbabilityTheory.finitePathProb P K i₀ (⋃ k : Fin d, B_coord k) ≤
        (1 / 4 : ℝ) * (ε / Real.sqrt β) := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hΩ.dim_pos
      calc ProbabilityTheory.finitePathProb P K i₀ (⋃ k : Fin d, B_coord k)
          ≤ ∑ k : Fin d, ProbabilityTheory.finitePathProb P K i₀ (B_coord k) :=
            finitePathProb_iUnion_fin_le hP_stoch.nonneg K i₀ B_coord
        _ ≤ ∑ _k : Fin d, (1 / (4 * (d : ℝ))) * (ε / Real.sqrt β) :=
            Finset.sum_le_sum fun k _ ↦ hB_coord_prob k
        _ = (1 / 4 : ℝ) * (ε / Real.sqrt β) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hd_pos.ne']
    linarith only [hunion, hB_hit_prob, hcoord_sum, div_nonneg hε_pos.le hsqrtβ_pos.le]
  have hgood_props : ∀ ω, 0 < ProbabilityTheory.finitePathWeight P K i₀ ω → ω ∉ B →
      ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω) ∈ Z ∧
        x' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) ∈ Ω ∧
        dist (x' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω))) (x' i₀) ≤
          Real.sqrt d * δ + 2 * ε := fun ω hω_pos hω_notB ↦ by
    have hnot_hit : ω ∉ B_hit := fun h ↦ hω_notB (Or.inl h)
    have hnot_coord : ∀ k : Fin d, ω ∉ B_coord k := fun k hk ↦
      hω_notB (Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
    let s := ProbabilityTheory.stoppedPathIndex (D \ Z) ω
    have hdist_s_lt : dist (x' (ω s)) (x' i₀) < Real.sqrt d * δ + 2 * ε := by
      by_cases hs0 : s = 0
      · rw [hs0, (finitePathWeight_pos_mem hη hε_pos hM_deg_pos hdeg_D hω_pos).1, dist_self]
        positivity
      · have hs_pos : 0 < s.1 := Nat.pos_of_ne_zero (fun h ↦ hs0 (Fin.ext h))
        let t_prev : Fin (K + 1) := ⟨s.1 - 1, by omega⟩
        have ht_lt : t_prev < s := Fin.mk_lt_mk.mpr (by omega)
        have hcoord_prev : ∀ k : Fin d, |x' (ω t_prev) k - x' i₀ k| ≤ δ := fun k ↦ by
          by_contra hgt; rw [not_le] at hgt
          apply hnot_coord k
          refine ⟨t_prev, ?_⟩
          rw [stoppedValue_eq_of_lt_stoppedPathIndex (D \ Z) ω ht_lt (fun i ↦ x' i k)]
          exact hgt.le
        have hdist_prev := dist_le_sqrt_mul_of_forall_coord_abs_le hδ_pos.le hcoord_prev
        let t_edge : Fin K := ⟨s.1 - 1, by omega⟩
        have hpos_step := (finitePathWeight_pos_mem hη hε_pos hM_deg_pos hdeg_D hω_pos).2 t_edge
        rw [show t_edge.castSucc = t_prev from Fin.ext rfl,
          show t_edge.succ = s from Fin.ext (Nat.sub_add_cancel hs_pos)] at hpos_step
        have hdist_step := dist_lt_of_lazyWalkMatrix_pos hη hε_pos hM_deg_pos hpos_step
        rw [dist_comm] at hdist_step
        exact (dist_triangle (x' (ω s)) (x' (ω t_prev)) (x' i₀)).trans_lt
          (by linarith only [hdist_prev, hdist_step])
    have hs_D : ω s ∈ D := by
      have hτ_ge : Real.sqrt d * δ + 2 * ε + 2 * ε ≤ τ := by
        have h4ε : 4 * ε ≤ 5 * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
          by linarith only [hε_le_unit, hε_pos]
        have h1 : Real.sqrt d * δ =
            (Real.sqrt d * C₁) * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
          dsimp [δ]; ring
        have h2 : τ = (Real.sqrt d * C₁ + 5) *
            ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) := by
          dsimp [τ, C₀]; ring
        rw [h2, add_mul, ← h1]; linarith only [h4ε]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_interiorRegion_of_dist_le hΩ (by positivity : 0 ≤ 2 * ε)
          (interiorRegion_anti Ω hτ_ge hi₀) (by simpa [dist_comm] using hdist_s_lt)⟩
    exact ⟨by by_contra hs_notZ; exact hnot_hit ⟨hs_D, hs_notZ⟩,
      interiorRegion_subset Ω (2 * ε) (Finset.mem_filter.mp hs_D).2, hdist_s_lt.le⟩
  have hex_good : ∃ ω_good : Fin (K + 1) → Fin N,
      0 < ProbabilityTheory.finitePathWeight P K i₀ ω_good ∧ ω_good ∉ B := by
    by_contra hno; push Not at hno
    have hsum1 : 1 ≤ ProbabilityTheory.finitePathProb P K i₀ B := by
      rw [ProbabilityTheory.finitePathProb_apply, ProbabilityTheory.finitePathExpect_apply]
      calc (1 : ℝ) = ∑ ω : Fin (K + 1) → Fin N, ProbabilityTheory.finitePathWeight P K i₀ ω :=
            (ProbabilityTheory.sum_finitePathWeight_eq_one hP_stoch K i₀).symm
        _ ≤ ∑ ω : Fin (K + 1) → Fin N,
            ProbabilityTheory.finitePathWeight P K i₀ ω * (if ω ∈ B then 1 else 0) :=
            Finset.sum_le_sum fun ω _ ↦ by
              by_cases hω : 0 < ProbabilityTheory.finitePathWeight P K i₀ ω
              · simp [hno ω hω]
              · have h0 := le_antisymm (not_lt.mp hω)
                  (ProbabilityTheory.finitePathWeight_nonneg hP_stoch.nonneg K i₀ ω)
                simp [h0]
        _ = _ := Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> rfl
    have hB_le_half : (1 / 2 : ℝ) * (ε / Real.sqrt β) ≤ 1 / 2 :=
      by linarith only [(div_le_one hsqrtβ_pos).mpr hε_le_sqrtβ]
    linarith only [hB_prob, hsum1, hB_le_half]
  obtain ⟨ω_good, hω_good_pos, hω_good_notB⟩ := hex_good
  have hreach_i₀ : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε x')
      (isGraphWeight_adjWeight hη hε_pos x')).Reachable i₀ z :=
    ⟨_, (hgood_props ω_good hω_good_pos hω_good_notB).1,
      reachable_of_finitePathWeight_pos hη hε_pos hM_deg_pos hdeg_D hω_good_pos _⟩
  let M_good : ℝ := (L : ℝ) * (Real.sqrt d * δ + 2 * ε)
  let M_bad : ℝ := 2 * (L : ℝ) * R_S
  have hu_eq : u' i₀ = ProbabilityTheory.finitePathExpect P K i₀
      (fun ω ↦ u' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω))) :=
    (ProbabilityTheory.finitePathExpect_stopped_of_isHarmonic hP_stoch (D \ Z) u'
      (isHarmonic_lazyWalkMatrix_of_isLaplaceRegression η ε x' M_deg hu) K i₀).symm
  have hdiff_eq : u' i₀ - ℓ (x' i₀) = ProbabilityTheory.finitePathExpect P K i₀
      (fun ω ↦ u' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) - ℓ (x' i₀)) := by
    rw [ProbabilityTheory.finitePathExpect_sub,
      ProbabilityTheory.finitePathExpect_const hP_stoch K i₀ (ℓ (x' i₀)), hu_eq]
  have habs_exp : |u' i₀ - ℓ (x' i₀)| ≤ ProbabilityTheory.finitePathExpect P K i₀
      (fun ω ↦ |u' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) - ℓ (x' i₀)|) := by
    rw [hdiff_eq, ProbabilityTheory.finitePathExpect_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    rw [ProbabilityTheory.finitePathExpect_apply]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      rw [abs_mul, abs_of_nonneg (ProbabilityTheory.finitePathWeight_nonneg hP_stoch.nonneg K i₀ ω)]
  have hptwise : ∀ ω : Fin (K + 1) → Fin N,
      ProbabilityTheory.finitePathWeight P K i₀ ω *
        |u' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) - ℓ (x' i₀)| ≤
      ProbabilityTheory.finitePathWeight P K i₀ ω *
        (M_good + (if ω ∈ B then 1 else 0) * M_bad) := fun ω ↦ by
    by_cases hω_pos : 0 < ProbabilityTheory.finitePathWeight P K i₀ ω
    · refine mul_le_mul_of_nonneg_left ?_ hω_pos.le
      by_cases hωB : ω ∈ B
      · simp only [hωB, ↓reduceIte, one_mul]
        obtain ⟨z₀, hz₀, hiz₀⟩ := hreach_i₀
        have hreach_s : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε x')
            (isGraphWeight_adjWeight hη hε_pos x')).Reachable
            (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) z :=
          ⟨z₀, hz₀, (reachable_of_finitePathWeight_pos hη hε_pos hM_deg_pos hdeg_D
            hω_pos _).symm.trans hiz₀⟩
        have hdir_sub := hu.abs_sub_le_sup'_of_exists_reachable
          (WeightedGraph.IsDirichletSolution.const (adjWeight η ε x') Z (ℓ (x' i₀))) hreach_s
        have hsup_bd : Z.sup' ⟨hreach_s.choose, hreach_s.choose_spec.1⟩
            (fun z ↦ |ℓ (x' z) - ℓ (x' i₀)|) ≤ M_bad := Finset.sup'_le _ _ fun z hz ↦ by
          have hlip := hℓ.dist_le_mul _ (hxZ z hz) _
            (hΩS (interiorRegion_subset Ω (2 * ε) hi₀_int))
          rw [Real.dist_eq] at hlip
          have h1 : dist (x' z) 0 < R_S := Metric.mem_ball.mp (hS_ball (hxZ z hz))
          have h2 : dist 0 (x' i₀) < R_S := by
            rw [dist_comm]
            exact Metric.mem_ball.mp (hS_ball (hΩS (interiorRegion_subset Ω (2 * ε) hi₀_int)))
          have hdist_2R : dist (x' z) (x' i₀) ≤ 2 * R_S :=
            (dist_triangle (x' z) 0 (x' i₀)).trans (by linarith only [h1, h2])
          exact hlip.trans ((mul_le_mul_of_nonneg_left hdist_2R L.coe_nonneg).trans_eq
            (by dsimp [M_bad]; ring))
        linarith only [hdir_sub.trans hsup_bd, show 0 ≤ M_good by positivity]
      · simp only [hωB, ↓reduceIte, zero_mul, add_zero]
        obtain ⟨hs_Z, hs_Ω, hs_dist⟩ := hgood_props ω hω_pos hωB
        rw [((isLaplaceRegression_iff η ε x' Z (fun i ↦ ℓ (x' i)) u').mp hu).1 _ hs_Z]
        have hlip := hℓ.dist_le_mul _ (hΩS hs_Ω) _
          (hΩS (interiorRegion_subset Ω (2 * ε) hi₀_int))
        rw [Real.dist_eq] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left hs_dist L.coe_nonneg)
    · have h0 := le_antisymm (not_lt.mp hω_pos)
        (ProbabilityTheory.finitePathWeight_nonneg hP_stoch.nonneg K i₀ ω)
      simp [h0]
  have hexp_bound : ProbabilityTheory.finitePathExpect P K i₀
      (fun ω ↦ |u' (ω (ProbabilityTheory.stoppedPathIndex (D \ Z) ω)) - ℓ (x' i₀)|) ≤
      M_good + ProbabilityTheory.finitePathProb P K i₀ B * M_bad := by
    calc _ ≤ ProbabilityTheory.finitePathExpect P K i₀
            (fun ω ↦ M_good + (if ω ∈ B then 1 else 0) * M_bad) :=
          Finset.sum_le_sum fun ω _ ↦ hptwise ω
      _ = M_good + ProbabilityTheory.finitePathProb P K i₀ B * M_bad := by
          rw [ProbabilityTheory.finitePathExpect_add,
            ProbabilityTheory.finitePathExpect_const hP_stoch K i₀ M_good,
            ProbabilityTheory.finitePathExpect_congr (g := fun ω ↦ M_bad * (if ω ∈ B then 1 else 0))
              (fun ω ↦ by ring),
            ProbabilityTheory.finitePathExpect_const_mul, mul_comm M_bad,
            ProbabilityTheory.finitePathProb_apply]
          congr 2; exact ProbabilityTheory.finitePathExpect_congr fun ω ↦ by split_ifs <;> rfl
  have hfinal_M_good : M_good ≤ (L : ℝ) * (Real.sqrt d * C₁ + 2) *
      (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
    dsimp [M_good, δ]
    have h2ε : 2 * ε ≤ 2 * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) :=
      by linarith only [hε_le_unit]
    calc (L : ℝ) * (Real.sqrt d * (C₁ * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) +
          2 * ε)
        ≤ (L : ℝ) * (Real.sqrt d * (C₁ * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) +
          2 * ((ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)))) := by gcongr
      _ = (L : ℝ) * (Real.sqrt d * C₁ + 2) * (ε / Real.sqrt β) *
            (1 + Real.log (Real.sqrt β / ε)) := by ring
  have hfinal_M_bad : ProbabilityTheory.finitePathProb P K i₀ B * M_bad ≤
      (L : ℝ) * R_S * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
    calc ProbabilityTheory.finitePathProb P K i₀ B * M_bad
        ≤ ((1 / 2 : ℝ) * (ε / Real.sqrt β)) * (2 * (L : ℝ) * R_S) :=
          mul_le_mul_of_nonneg_right hB_prob (by positivity)
      _ = (L : ℝ) * R_S * (ε / Real.sqrt β) * 1 := by ring
      _ ≤ (L : ℝ) * R_S * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) :=
          mul_le_mul_of_nonneg_left h1log_ge_one (by positivity)
  calc |u' i₀ - ℓ (x' i₀)|
      ≤ M_good + ProbabilityTheory.finitePathProb P K i₀ B * M_bad := habs_exp.trans hexp_bound
    _ ≤ ((L : ℝ) * (Real.sqrt d * C₁ + 2 + R_S)) *
          (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
        linarith only [add_le_add hfinal_M_good hfinal_M_bad, show
          (L : ℝ) * (Real.sqrt d * C₁ + 2) * (ε / Real.sqrt β) *
            (1 + Real.log (Real.sqrt β / ε)) +
          (L : ℝ) * R_S * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) =
          ((L : ℝ) * (Real.sqrt d * C₁ + 2 + R_S)) *
            (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) by ring]
    _ ≤ C_bar * (ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (div_nonneg hε_pos.le hsqrtβ_pos.le)) (by linarith only [h1log_ge_one])
    _ = (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by ring

/-- Quantitative convergence of graph Laplace regression on an admissible domain, with the
$1 + \log(\sqrt{\beta}/\varepsilon)$ factor covering the boundary $\beta = \varepsilon^2$. -/
theorem theorem_app_Conv {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzOnWith L ℓ Ω)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C₀ > 0, ∃ C_bar > 0, ∀ (N : ℕ) {ε β : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Icc (ε ^ 2) 1 →
      ∀ (x' : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (u' : Fin N → ℝ),
        (∀ i, x' i ∈ Ω) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) →
          |nodeDegree η ε x' i - etaMassConst (d := d) η * N * ρ (x' i)| ≤
            C * N * Real.sqrt β) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → c * N * β ≤ labeledDegree η ε x' Z i) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → ∀ φ, IsC3OnClosure Ω φ →
          |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i -
            continuumLaplacian η ρ φ (x' i)| ≤ C * c3Norm Ω φ * (Real.sqrt β / ε)) →
        IsLaplaceRegression η ε x' Z (fun i ↦ ℓ (x' i)) u' →
        ∀ i₀ : Fin N,
          x' i₀ ∈ interiorRegion Ω
            ((C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) →
          |u' i₀ - ℓ (x' i₀)| ≤
            (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
  obtain ⟨C₀, hC₀, C_bar, hC_bar, hcore⟩ := theorem_app_Conv_core hΩ Subset.rfl hΩ.isBounded
    hρ hη hℓ hc hC
  exact ⟨C₀, hC₀, C_bar, hC_bar, fun N ε β hε hβ x' Z u' hx_mem h1 h3 h4 hu i₀ hi₀ ↦
    hcore N hε hβ x' Z u' (fun z _ ↦ hx_mem z) h1 h3 h4 hu i₀ hi₀⟩

/-- Neighborhood variant of `theorem_app_Conv` for perturbed datasets in `Metric.thickening 1 Ω`,
removing `(∀ i, x' i ∈ Ω)` while keeping the $C^3(\overline{\Omega})$ hypothesis on $\Omega$. -/
theorem theorem_app_Conv_of_neighborhood {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsAdmissibleDensity Ω ρ) {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzWith L ℓ)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ C₀ > 0, ∃ C_bar > 0, ∀ (N : ℕ) {ε β : ℝ},
      ε ∈ Set.Ioo (0 : ℝ) 1 → β ∈ Set.Icc (ε ^ 2) 1 →
      ∀ (x' : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (u' : Fin N → ℝ),
        (∀ i, x' i ∈ Metric.thickening 1 Ω) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) →
          |nodeDegree η ε x' i - etaMassConst (d := d) η * N * ρ (x' i)| ≤
            C * N * Real.sqrt β) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → c * N * β ≤ labeledDegree η ε x' Z i) →
        (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → ∀ φ, IsC3OnClosure Ω φ →
          |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i -
            continuumLaplacian η ρ φ (x' i)| ≤
            C * c3Norm Ω φ * (Real.sqrt β / ε)) →
        IsLaplaceRegression η ε x' Z (fun i ↦ ℓ (x' i)) u' →
        ∀ i₀ : Fin N,
          x' i₀ ∈ interiorRegion Ω
            ((C₀ * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε))) →
          |u' i₀ - ℓ (x' i₀)| ≤
            (C_bar * ε / Real.sqrt β) * (1 + Real.log (Real.sqrt β / ε)) := by
  have hΩ_sub : Ω ⊆ Metric.thickening 1 Ω := fun x hx ↦ by
    rw [Metric.thickening_eq_biUnion_ball]
    exact Set.mem_biUnion hx (Metric.mem_ball_self zero_lt_one)
  have hthick_bdd : Bornology.IsBounded (Metric.thickening 1 Ω) := by
    obtain ⟨R, hR⟩ := hΩ.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin d))
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (r := R + 1)).subset ?_
    intro x hx
    rw [Metric.thickening_eq_biUnion_ball, Set.mem_iUnion₂] at hx
    rcases hx with ⟨y, hyΩ, hxy⟩
    rw [Metric.mem_ball] at hxy ⊢
    have hy0 : dist y 0 < R := hR hyΩ
    exact (dist_triangle x y 0).trans_lt (by linarith)
  obtain ⟨C₀, hC₀, C_bar, hC_bar, hcore⟩ := theorem_app_Conv_core hΩ hΩ_sub hthick_bdd
    hρ hη hℓ.lipschitzOnWith hc hC
  exact ⟨C₀, hC₀, C_bar, hC_bar, fun N ε β hε hβ x' Z u' hx_mem h1 h3 h4 hu i₀ hi₀ ↦
    hcore N hε hβ x' Z u' (fun z _ ↦ hx_mem z) h1 h3 h4 hu i₀ hi₀⟩

end Convergence

/-! ### 4. Counterexample at $\beta = \varepsilon^2$ Without the $+1$ Logarithm Shift -/

section Counterexample

/-- Explicit counterexample to the quantitative convergence bound with factor
$\log(\sqrt{\beta}/\varepsilon)$ at $\beta = \varepsilon^2$: on $B(0, 2) \subset \mathbb{R}^3$ with
uniform probability density, indicator kernel, $\ell(x) = \|x\|$, $\varepsilon = 1/2$,
$\beta = 1/4$, and a $3$-point dataset, all standing and local hypotheses hold for every
$C_0, \bar C > 0$ while $|u'(x'_0) - \ell(x'_0)| = 1/2 > 0$. -/
theorem exists_counterexample_theorem_app_Conv_at_eps_sq :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (η : ℝ → ℝ) (ℓ : EuclideanSpace ℝ (Fin 3) → ℝ) (L : ℝ≥0) (c C : ℝ),
      IsAdmissibleDomain Ω ∧ IsAdmissibleDensity Ω ρ ∧
        MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) ∧
        IsAdmissibleKernel η ∧ LipschitzOnWith L ℓ Ω ∧ 0 < c ∧ 0 < C ∧ c < C ∧
        ∀ C₀ > 0, ∀ C_bar > 0, ∃ (N : ℕ) (ε β : ℝ),
          ε ∈ Set.Ioo (0 : ℝ) 1 ∧ β ∈ Set.Icc (ε ^ 2) 1 ∧
          ∃ (x' : Fin N → EuclideanSpace ℝ (Fin 3)) (Z : Finset (Fin N)) (u' : Fin N → ℝ),
            (∀ i, x' i ∈ Ω) ∧
            (∀ i, x' i ∈ interiorRegion Ω (2 * ε) →
              |nodeDegree η ε x' i - etaMassConst (d := 3) η * N * ρ (x' i)| ≤
                C * N * Real.sqrt β) ∧
            (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → c * N ≤ nodeDegree η ε x' i) ∧
            (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → c * N * β ≤ labeledDegree η ε x' Z i) ∧
            (∀ i, x' i ∈ interiorRegion Ω (2 * ε) → ∀ φ, IsC3OnClosure Ω φ →
              |(1 / ((N : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i -
                continuumLaplacian η ρ φ (x' i)| ≤ C * c3Norm Ω φ * (Real.sqrt β / ε)) ∧
            IsLaplaceRegression η ε x' Z (fun i ↦ ℓ (x' i)) u' ∧
            ∃ i₀ : Fin N,
              x' i₀ ∈ interiorRegion Ω ((C₀ * ε / Real.sqrt β) * Real.log (Real.sqrt β / ε)) ∧
              (C_bar * ε / Real.sqrt β) * Real.log (Real.sqrt β / ε) < |u' i₀ - ℓ (x' i₀)| := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
  have hΩ : IsAdmissibleDomain Ω := isAdmissibleDomain_ball3 0 (by norm_num)
  have hvol_pos : 0 < MeasureTheory.volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty).ne'
      hΩ.volume_lt_top.ne
  let c_vol : ℝ := (MeasureTheory.volume.real Ω)⁻¹
  have hc_vol_pos : 0 < c_vol := inv_pos.mpr hvol_pos
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ c_vol
  have hρ : IsAdmissibleDensity Ω ρ := by
    refine ⟨contDiffOn_const, ⟨c_vol, hc_vol_pos, fun _ _ ↦ le_rfl⟩,
      ⟨c_vol, fun _ _ ↦ ⟨by simp [ρ, abs_of_pos hc_vol_pos], by simp [ρ, hc_vol_pos.le],
        by simp [ρ, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), hc_vol_pos.le]⟩,
        fun _ _ _ _ ↦ by simp [ρ, mul_nonneg hc_vol_pos.le (norm_nonneg _)]⟩⟩
  have hprob : MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) :=
    isProbabilityMeasure_densityMeasure hΩ.measurableSet (fun _ hx ↦ hρ.nonneg hx)
      (hρ.integrableOn hΩ) (by
        simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
        exact mul_inv_cancel₀ hvol_pos.ne')
  let η : ℝ → ℝ := fun t ↦ if t < 0 then 0 else if t ≤ 1 then 1 else 0
  have hη : IsAdmissibleKernel η := isAdmissibleKernel_indicator
  let ℓ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖x‖
  have hℓ : LipschitzOnWith (1 : ℝ≥0) ℓ Ω :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [ℓ, Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] using
        abs_norm_sub_norm_le x y).lipschitzOnWith
  have hρ_bd : ∀ k ≤ 1, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ k ρ x‖ ≤ c_vol := fun k hk _ _ ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp [ρ, norm_iteratedFDeriv_zero, abs_of_pos hc_vol_pos]
    · simp [ρ, norm_iteratedFDeriv_one, hc_vol_pos.le]
  obtain ⟨C_L, hC_L_pos, hC_L⟩ := abs_continuumLaplacian_le η hΩ.isOpen
    hΩ.isBounded (hρ.contDiffOn.of_le (by norm_num)) hρ_bd
  have hmass_nn : 0 ≤ etaMassConst (d := 3) η := etaMassConst_nonneg hη.1
  have hm3 : 0 ≤ etaMassConst (d := 3) η * 3 * c_vol :=
    mul_nonneg (mul_nonneg hmass_nn (by norm_num)) hc_vol_pos.le
  let C : ℝ := 100 + C_L + etaMassConst (d := 3) η * 3 * c_vol
  have hC_pos : 0 < C := by positivity
  have hcC : 1 < C := by dsimp [C]; linarith only [hC_L_pos, hm3]
  refine ⟨Ω, ρ, η, ℓ, 1, 1, C, hΩ, hρ, hprob, hη, hℓ, one_pos, hC_pos, hcC, ?_⟩
  intro C₀ _ C_bar _
  let ε : ℝ := 1 / 2
  let β : ℝ := 1 / 4
  have hsqrtβ : Real.sqrt β = 1 / 2 := by
    rw [show β = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrat : Real.sqrt β / ε = 1 := by rw [hsqrtβ]; norm_num [ε]
  let x' : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![0, EuclideanSpace.single 0 (1 / 2 : ℝ), EuclideanSpace.single 0 (-1 / 2 : ℝ)]
  let Z : Finset (Fin 3) := {1, 2}
  let u' : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hx_mem : ∀ i, x' i ∈ Ω := fun i ↦ by
    fin_cases i <;> simp [Ω, x', Metric.mem_ball, dist_zero_right] <;> norm_num
  have hraw_nn : ∀ i j, 0 ≤ rawWeight η ε x' i j :=
    fun i j ↦ rawWeight_nonneg hη (by norm_num) x' i j
  have hraw_le : ∀ i j, rawWeight η ε x' i j ≤ 8 := fun i j ↦ by
    rw [rawWeight_apply]
    have hη1 : η (‖x' i - x' j‖ / ε) ≤ 1 := by dsimp [η]; split_ifs <;> norm_num
    rw [show (ε ^ 3)⁻¹ = (8 : ℝ) by dsimp [ε]; norm_num]; linarith only [hη1]
  have hraw_diag : ∀ i, rawWeight η ε x' i i = 8 := fun i ↦ by
    rw [rawWeight_apply]; norm_num [ε, η]
  have hraw_01 : rawWeight η ε x' 0 1 = 8 := by
    rw [rawWeight_apply]; simp [x', ε, η]; norm_num
  have hnd_bounds : ∀ i, 8 ≤ nodeDegree η ε x' i ∧ nodeDegree η ε x' i ≤ 24 := fun i ↦ by
    rw [nodeDegree_apply]
    exact ⟨(hraw_diag i).symm.le.trans (Finset.single_le_sum (fun j _ ↦ hraw_nn i j)
      (Finset.mem_univ i)), (Finset.sum_le_sum fun j _ ↦ hraw_le i j).trans_eq (by norm_num)⟩
  have hlab_ge : ∀ i, 8 ≤ labeledDegree η ε x' Z i := fun i ↦ by
    rw [labeledDegree_apply]; fin_cases i
    · exact hraw_01.symm.le.trans
        (Finset.single_le_sum (fun j _ ↦ hraw_nn 0 j) (by decide : (1 : Fin 3) ∈ Z))
    · exact (hraw_diag 1).symm.le.trans
        (Finset.single_le_sum (fun j _ ↦ hraw_nn 1 j) (by decide : (1 : Fin 3) ∈ Z))
    · exact (hraw_diag 2).symm.le.trans
        (Finset.single_le_sum (fun j _ ↦ hraw_nn 2 j) (by decide : (2 : Fin 3) ∈ Z))
  refine ⟨3, ε, β, by norm_num [ε], by norm_num [ε, β], x', Z, u', hx_mem, ?_, ?_, ?_, ?_, ?_,
    0, ?_⟩
  · intro i _
    have h8 := (hnd_bounds i).1
    have h24 := (hnd_bounds i).2
    rw [hsqrtβ, abs_le, show ρ (x' i) = c_vol from rfl, Nat.cast_ofNat]
    dsimp only [C]; constructor <;> linarith only [h8, h24, hC_L_pos, hm3]
  · intro i _; rw [Nat.cast_ofNat]; linarith only [(hnd_bounds i).1]
  · intro i _; dsimp only [β]; rw [Nat.cast_ofNat]; linarith only [hlab_ge i]
  · intro i _ φ hφ
    have hgl_bd : |graphLaplacian η ε x' (fun k ↦ φ (x' k)) i| ≤ 48 * c3Norm Ω φ := by
      rw [graphLaplacian_eq_sum_rawWeight]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j : Fin 3, |rawWeight η ε x' i j * (φ (x' i) - φ (x' j))| ≤
          16 * c3Norm Ω φ := fun j ↦ by
        rw [abs_mul, abs_of_nonneg (hraw_nn i j)]
        have hdiff : |φ (x' i) - φ (x' j)| ≤ 2 * c3Norm Ω φ := by
          have hi := abs_le_c3Norm hΩ.isBounded hφ (subset_closure (hx_mem i))
          have hj := abs_le_c3Norm hΩ.isBounded hφ (subset_closure (hx_mem j))
          have htri := abs_add_le (φ (x' i)) (-φ (x' j))
          rw [abs_neg, ← sub_eq_add_neg] at htri; linarith only [htri, hi, hj]
        exact (mul_le_mul (hraw_le i j) hdiff (abs_nonneg _) (by norm_num)).trans_eq (by ring)
      exact (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by norm_num; ring)
    have hgl_scaled : |(1 / ((3 : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i| ≤
        64 * c3Norm Ω φ := by
      rw [abs_mul, show (1 / ((3 : ℝ) * ε ^ 2)) = 4 / 3 by dsimp [ε]; norm_num,
        abs_of_pos (by norm_num)]; linarith only [hgl_bd]
    have htri := abs_add_le ((1 / ((3 : ℝ) * ε ^ 2)) * graphLaplacian η ε x' (fun k ↦ φ (x' k)) i)
      (-continuumLaplacian η ρ φ (x' i))
    rw [abs_neg, ← sub_eq_add_neg] at htri; rw [hrat, mul_one]
    have h64_le : 64 + C_L ≤ C := by dsimp [C]; linarith only [hm3]
    exact (htri.trans (add_le_add hgl_scaled (hC_L φ hφ (x' i) (hx_mem i)))).trans
      ((by ring : 64 * c3Norm Ω φ + C_L * c3Norm Ω φ = (64 + C_L) * c3Norm Ω φ) ▸
        mul_le_mul_of_nonneg_right h64_le (c3Norm_nonneg Ω φ))
  · rw [isLaplaceRegression_iff]
    refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · rcases Finset.mem_insert.mp hi with rfl | hi2
      · simp [u', ℓ, x']
      · rw [Finset.mem_singleton] at hi2; subst hi2; simp [u', ℓ, x']
    · simp [graphLaplacian_eq_sum_rawWeight, u']
  · rw [hrat, Real.log_one, mul_zero]
    refine ⟨⟨hx_mem 0, Metric.infDist_nonneg⟩, ?_⟩
    simp [u', ℓ, x']

end Counterexample

end Papers.arxiv_2104_10837
