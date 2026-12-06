module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Heidari, Maryam Mohammadi, Stefano
   De Marchi, "A shape preserving quasi-interpolation operator based on a new transcendental
   RBF", arXiv:2106.05714 (v1), https://arxiv.org/abs/2106.05714. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.PL.Interval
public import Papers.arxiv_2106_05714.HyperbolicKernel
public import Papers.arxiv_2106_05714.PlaneCurveGeometry

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Quasi-Interpolation Operators Based on Multiquadric and Hyperbolic Tangent RBFs

This module formalizes first- and second-order divided differences, monotonicity- and
convexity-preserving operator predicates, the Wu–Schaback multiquadric (MQ) and hyperbolic tangent
(RTH) quasi-interpolation operators, cardinal-like and extended ghost-node basis representations,
exact affine polynomial reproduction, partition-of-unity and first-moment identities, and uniform
convergence of the RTH quasi-interpolant to the piecewise-linear interpolant
(`TauCeti.polygonalInterp`) as $c \to 0^+$ from Sections 1, 2.2, and 2.3 of Heidari, Mohammadi,
and De Marchi (`arXiv:2106.05714v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_05714.divDiff1`, `Papers.arxiv_2106_05714.divDiff2`,
  `Papers.arxiv_2106_05714.abs_divDiff2_le_half`.
* `Papers.arxiv_2106_05714.IsMonotonicityPreservingOn`,
  `Papers.arxiv_2106_05714.IsMonotonicityPreserving`,
  `Papers.arxiv_2106_05714.IsConvexityPreservingOn`,
  `Papers.arxiv_2106_05714.IsConvexityPreserving`.
* `Papers.arxiv_2106_05714.wuSchabackQuasiInterp`,
  `Papers.arxiv_2106_05714.mqQuasiInterp`, `Papers.arxiv_2106_05714.rthQuasiInterp`,
  `Papers.arxiv_2106_05714.absQuasiInterp`.
* `Papers.arxiv_2106_05714.wsAlpha0`, `Papers.arxiv_2106_05714.wsAlpha1`,
  `Papers.arxiv_2106_05714.wsPsi`, `Papers.arxiv_2106_05714.wsAlphaPenult`,
  `Papers.arxiv_2106_05714.wsAlphaLast`, `Papers.arxiv_2106_05714.extendedNode`,
  `Papers.arxiv_2106_05714.rthExtendedPhi`, `Papers.arxiv_2106_05714.rthExtendedPsi`,
  `Papers.arxiv_2106_05714.wuSchabackQuasiInterp_eq_alpha_psi_sum`,
  `Papers.arxiv_2106_05714.mqQuasiInterp_eq_alpha_psi_sum`,
  `Papers.arxiv_2106_05714.rthQuasiInterp_eq_alpha_psi_sum`,
  `Papers.arxiv_2106_05714.rthQuasiInterp_eq_divDiff_sum`,
  `Papers.arxiv_2106_05714.rthQuasiInterp_eq_extendedPsi_sum`.
* `Papers.arxiv_2106_05714.wuSchabackQuasiInterp_affine`,
  `Papers.arxiv_2106_05714.mqQuasiInterp_affine`,
  `Papers.arxiv_2106_05714.rthQuasiInterp_affine`,
  `Papers.arxiv_2106_05714.absQuasiInterp_affine`,
  `Papers.arxiv_2106_05714.sum_linear_mul_rthExtendedPsi_eq`,
  `Papers.arxiv_2106_05714.sum_rthExtendedPsi_eq_one`,
  `Papers.arxiv_2106_05714.sum_sub_mul_rthExtendedPsi_eq_zero`,
  `Papers.arxiv_2106_05714.absQuasiInterp_eq_polygonalInterp`,
  `Papers.arxiv_2106_05714.abs_rthQuasiInterp_sub_absQuasiInterp_le`,
  `Papers.arxiv_2106_05714.tendstoUniformly_rthQuasiInterp_absQuasiInterp`.

## Source correspondence

Corresponds to `TANH10.tex` (`arXiv:2106.05714v1`, Section 1,
lines 156–199, Section 2.2, lines 545–586, and Section 2.3, line 681):
* `\label{meq2}` / `\label{eq04}` (lines 160–171): `mqQuasiInterp`, `mqAlpha0`, `mqAlpha1`,
  `mqPsi`, `mqAlphaPenult`, `mqAlphaLast`, `mqQuasiInterp_eq_alpha_psi_sum`,
  `mqQuasiInterp_eq_divDiff_sum`.
* Divided differences and shape-preservation predicates (lines 177–199):
  `divDiff1`, `divDiff2`, `abs_divDiff2_le_half`, `IsMonotonicityPreservingOn`,
  `IsMonotonicityPreserving`, `IsConvexityPreservingOn`, `IsConvexityPreserving`.
* `\label{meq04}`, `\label{meqpsi}` (lines 546–578): `rthQuasiInterp`,
  `rthAlpha0`, `rthAlpha1`, `rthPsi`, `rthAlphaPenult`, `rthAlphaLast`,
  `rthQuasiInterp_eq_alpha_psi_sum`, `rthQuasiInterp_eq_divDiff_sum`, `extendedNode`,
  `rthExtendedPhi`, `rthExtendedPsi`, `rthQuasiInterp_eq_extendedPsi_sum`.
* `\label{rem}`, `\label{linrep}` and piecewise-linear limit (lines 580–586, 681):
  `mqQuasiInterp_affine`, `rthQuasiInterp_affine`, `absQuasiInterp_affine`,
  `sum_linear_mul_rthExtendedPsi_eq`, `sum_rthExtendedPsi_eq_one`,
  `sum_sub_mul_rthExtendedPsi_eq_zero`, `absQuasiInterp_eq_polygonalInterp`,
  `abs_rthQuasiInterp_sub_absQuasiInterp_le`,
  `tendstoUniformly_rthQuasiInterp_absQuasiInterp`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2106_05714

/-! ### 1. Divided Differences and Shape-Preservation Predicates -/

/-- First-order divided difference $f[x_0, x_1] = (f(x_1) - f(x_0)) / (x_1 - x_0)$ of a scalar
function $f : \mathbb{R} \to \mathbb{R}$ at nodes $x_0, x_1 \in \mathbb{R}$. -/
noncomputable def divDiff1 (f : ℝ → ℝ) (x₀ x₁ : ℝ) : ℝ :=
  (f x₁ - f x₀) / (x₁ - x₀)

/-- Definitional formula for `divDiff1`. -/
theorem divDiff1_def (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    divDiff1 f x₀ x₁ = (f x₁ - f x₀) / (x₁ - x₀) := by rfl

/-- Vanishing of `divDiff1` at coincident nodes $x_0 = x_1$. -/
@[simp, grind =]
theorem divDiff1_self (f : ℝ → ℝ) (x₀ : ℝ) : divDiff1 f x₀ x₀ = 0 := by
  simp [divDiff1_def]

/-- Symmetry $f[x_0, x_1] = f[x_1, x_0]$ of the first-order divided difference. -/
theorem divDiff1_symm (f : ℝ → ℝ) (x₀ x₁ : ℝ) :
    divDiff1 f x₀ x₁ = divDiff1 f x₁ x₀ := by
  rw [divDiff1_def, divDiff1_def, ← neg_sub (f x₀) (f x₁), ← neg_sub x₀ x₁, neg_div_neg_eq]

/-- Clearing the denominator in `divDiff1` for distinct nodes $x_0 \ne x_1$. -/
theorem divDiff1_mul_sub (f : ℝ → ℝ) {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) :
    divDiff1 f x₀ x₁ * (x₁ - x₀) = f x₁ - f x₀ :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)

/-- First-order divided difference of an affine function $y \mapsto a y + b$ at distinct nodes
$x_0 \ne x_1$ equals the slope $a$. -/
theorem divDiff1_affine (a b : ℝ) {x₀ x₁ : ℝ} (hne : x₀ ≠ x₁) :
    divDiff1 (fun y ↦ a * y + b) x₀ x₁ = a := by
  have hsub : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [divDiff1_def, show (a * x₁ + b) - (a * x₀ + b) = a * (x₁ - x₀) by ring,
    mul_div_cancel_right₀ a hsub]

/-- Linearity of `divDiff1` under subtraction of functions. -/
theorem divDiff1_sub (f g : ℝ → ℝ) (x₀ x₁ : ℝ) :
    divDiff1 (fun y ↦ f y - g y) x₀ x₁ = divDiff1 f x₀ x₁ - divDiff1 g x₀ x₁ := by
  rw [divDiff1_def, divDiff1_def, divDiff1_def]; ring

/-- Second-order divided difference
$f[x_0, x_1, x_2] = (f[x_1, x_2] - f[x_0, x_1]) / (x_2 - x_0)$ of $f : \mathbb{R} \to \mathbb{R}$
at nodes $x_0, x_1, x_2 \in \mathbb{R}$. -/
noncomputable def divDiff2 (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) : ℝ :=
  (divDiff1 f x₁ x₂ - divDiff1 f x₀ x₁) / (x₂ - x₀)

/-- Definitional formula for `divDiff2`. -/
theorem divDiff2_def (f : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    divDiff2 f x₀ x₁ x₂ = (divDiff1 f x₁ x₂ - divDiff1 f x₀ x₁) / (x₂ - x₀) := by rfl

/-- Vanishing of `divDiff2` when the outer nodes coincide ($x_0 = x_2$). -/
@[simp, grind =]
theorem divDiff2_self_outer (f : ℝ → ℝ) (x₀ x₁ : ℝ) : divDiff2 f x₀ x₁ x₀ = 0 := by
  simp [divDiff2_def]

/-- Clearing the outer span $x_2 - x_0$ in `divDiff2` when $x_0 \ne x_2$. -/
theorem divDiff2_mul_sub (f : ℝ → ℝ) {x₀ x₂ : ℝ} (x₁ : ℝ) (hne : x₀ ≠ x₂) :
    divDiff2 f x₀ x₁ x₂ * (x₂ - x₀) = divDiff1 f x₁ x₂ - divDiff1 f x₀ x₁ :=
  div_mul_cancel₀ _ (sub_ne_zero.mpr hne.symm)

/-- Vanishing of the second-order divided difference of any affine function $y \mapsto a y + b$ at
adjacent distinct nodes $x_0 \ne x_1$ and $x_1 \ne x_2$. -/
theorem divDiff2_affine_eq_zero (a b : ℝ) {x₀ x₁ x₂ : ℝ} (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) :
    divDiff2 (fun y ↦ a * y + b) x₀ x₁ x₂ = 0 := by
  rw [divDiff2_def, divDiff1_affine a b h12, divDiff1_affine a b h01, sub_self, zero_div]

/-- Linearity of `divDiff2` under subtraction of functions. -/
theorem divDiff2_sub (f g : ℝ → ℝ) (x₀ x₁ x₂ : ℝ) :
    divDiff2 (fun y ↦ f y - g y) x₀ x₁ x₂ = divDiff2 f x₀ x₁ x₂ - divDiff2 g x₀ x₁ x₂ := by
  rw [divDiff2_def, divDiff2_def, divDiff2_def, divDiff1_sub, divDiff1_sub]; ring

/-- Classical second-derivative bound $|f[x_0, x_1, x_2]| \le M / 2$ for strictly ordered nodes
$x_0 < x_1 < x_2$ when $f \in C^2[x_0, x_2]$ satisfies $|f''(t)| \le M$ on $[x_0, x_2]$. -/
theorem abs_divDiff2_le_half {f : ℝ → ℝ} {x₀ x₁ x₂ M : ℝ} (h01 : x₀ < x₁) (h12 : x₁ < x₂)
    (hf : ContDiffOn ℝ 2 f (Icc x₀ x₂)) (hM : ∀ t ∈ Icc x₀ x₂, |deriv (deriv f) t| ≤ M) :
    |divDiff2 f x₀ x₁ x₂| ≤ M / 2 := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x₁ ⟨h01.le, h12.le⟩)
  have hf_cont : ContinuousOn f (Icc x₀ x₂) := hf.continuousOn
  have hf_diff : ∀ t ∈ Ioo x₀ x₂, HasDerivAt f (deriv f t) t := fun t ht ↦
    ((hf.differentiableOn (by norm_num)).differentiableAt (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdf_diff : ∀ t ∈ Ioo x₀ x₂, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t ht ↦ by
    have hca : ContDiffAt ℝ 2 f t := hf.contDiffAt (Icc_mem_nhds ht.1 ht.2)
    exact ((hca.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  let g : ℝ → ℝ := fun t ↦ f t - f x₁ - deriv f x₁ * (t - x₁)
  let q : ℝ → ℝ := fun t ↦ (t - x₁) ^ 2 / 2
  have hg_cont : ContinuousOn g (Icc x₀ x₂) :=
    (hf_cont.sub continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub
      continuousOn_const))
  have hq_cont : ContinuousOn q (Icc x₀ x₂) := by dsimp [q]; fun_prop
  have hg_deriv : ∀ t ∈ Ioo x₀ x₂, HasDerivAt g (deriv f t - deriv f x₁) t := fun t ht ↦
    (((hf_diff t ht).sub_const (f x₁)).fun_sub
      (((hasDerivAt_id' t).sub_const x₁).const_mul (deriv f x₁))).congr_deriv (by ring)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (t - x₁) t := fun t ↦
    ((((hasDerivAt_id' t).sub_const x₁).fun_pow 2).div_const 2).congr_deriv (by ring)
  obtain ⟨c₂, hc₂, hrat₂⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope g (fun t ↦ deriv f t - deriv f x₁)
      h12 (hg_cont.mono (Icc_subset_Icc h01.le le_rfl))
      (fun t ht ↦ hg_deriv t ⟨h01.trans ht.1, ht.2⟩) q (fun t ↦ t - x₁)
      (hq_cont.mono (Icc_subset_Icc h01.le le_rfl)) (fun t _ ↦ hq_deriv t)
  obtain ⟨ξ₂, hξ₂, hmvt₂⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hc₂.1
    (fun t ht ↦
      (hdf_diff t ⟨h01.trans_le ht.1, ht.2.trans_lt hc₂.2⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdf_diff t ⟨h01.trans ht.1, ht.2.trans hc₂.2⟩)
  obtain ⟨c₁, hc₁, hrat₁⟩ :=
    exists_ratio_hasDerivAt_eq_ratio_slope g (fun t ↦ deriv f t - deriv f x₁)
      h01 (hg_cont.mono (Icc_subset_Icc le_rfl h12.le))
      (fun t ht ↦ hg_deriv t ⟨ht.1, ht.2.trans h12⟩) q (fun t ↦ t - x₁)
      (hq_cont.mono (Icc_subset_Icc le_rfl h12.le)) (fun t _ ↦ hq_deriv t)
  obtain ⟨ξ₁, hξ₁, hmvt₁⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hc₁.2
    (fun t ht ↦
      (hdf_diff t ⟨hc₁.1.trans_le ht.1, ht.2.trans_lt h12⟩).continuousAt.continuousWithinAt)
    (fun t ht ↦ hdf_diff t ⟨hc₁.1.trans ht.1, ht.2.trans h12⟩)
  have hgx₁ : g x₁ = 0 := by simp [g]
  have hqx₁ : q x₁ = 0 := by simp [q]
  have hslope₂ : divDiff1 f x₁ x₂ - deriv f x₁ = deriv (deriv f) ξ₂ * (x₂ - x₁) / 2 := by
    have hd2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr h12.ne'
    have hdc₂ : c₂ - x₁ ≠ 0 := sub_ne_zero.mpr hc₂.1.ne'
    have hdf₂ : deriv f c₂ - deriv f x₁ = deriv (deriv f) ξ₂ * (c₂ - x₁) := by
      rw [hmvt₂, div_mul_cancel₀ _ hdc₂]
    rw [hgx₁, hqx₁, sub_zero, sub_zero, hdf₂] at hrat₂
    have hgx₂ : g x₂ = q x₂ * deriv (deriv f) ξ₂ :=
      mul_right_cancel₀ hdc₂ (by linear_combination -hrat₂)
    dsimp [g, q] at hgx₂
    rw [divDiff1_def]; field_simp [hd2]; linarith
  have hslope₁ : deriv f x₁ - divDiff1 f x₀ x₁ = deriv (deriv f) ξ₁ * (x₁ - x₀) / 2 := by
    have hd1 : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr h01.ne'
    have hdc₁ : c₁ - x₁ ≠ 0 := sub_ne_zero.mpr hc₁.2.ne
    have hdf₁ : deriv f c₁ - deriv f x₁ = deriv (deriv f) ξ₁ * (c₁ - x₁) := by
      have hm : deriv (deriv f) ξ₁ * (x₁ - c₁) = deriv f x₁ - deriv f c₁ := by
        rw [hmvt₁, div_mul_cancel₀ _ (sub_ne_zero.mpr hc₁.2.ne')]
      linarith
    rw [hgx₁, hqx₁, zero_sub, zero_sub, hdf₁] at hrat₁
    have hgx₀ : g x₀ = q x₀ * deriv (deriv f) ξ₁ :=
      mul_right_cancel₀ hdc₁ (by linear_combination hrat₁)
    dsimp [g, q] at hgx₀
    rw [divDiff1_def]; field_simp [hd1]; linarith
  have hξ₂_mem : ξ₂ ∈ Icc x₀ x₂ := ⟨(h01.trans hξ₂.1).le, (hξ₂.2.trans hc₂.2).le⟩
  have hξ₁_mem : ξ₁ ∈ Icc x₀ x₂ := ⟨(hc₁.1.trans hξ₁.1).le, (hξ₁.2.trans h12).le⟩
  have hnum : divDiff1 f x₁ x₂ - divDiff1 f x₀ x₁ =
      (deriv (deriv f) ξ₂ * (x₂ - x₁) + deriv (deriv f) ξ₁ * (x₁ - x₀)) / 2 := by
    linarith [hslope₂, hslope₁]
  have hd02 : 0 < x₂ - x₀ := sub_pos.mpr (h01.trans h12)
  rw [divDiff2_def, hnum, abs_div, abs_of_pos hd02, div_le_iff₀ hd02]
  have habs_num :
      |(deriv (deriv f) ξ₂ * (x₂ - x₁) + deriv (deriv f) ξ₁ * (x₁ - x₀)) / 2| ≤
        (M * (x₂ - x₁) + M * (x₁ - x₀)) / 2 := by
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) two_pos.le
    rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr h12), abs_of_pos (sub_pos.mpr h01)]
    exact add_le_add (mul_le_mul_of_nonneg_right (hM ξ₂ hξ₂_mem) (sub_pos.mpr h12).le)
      (mul_le_mul_of_nonneg_right (hM ξ₁ hξ₁_mem) (sub_pos.mpr h01).le)
  linarith [habs_num]

/-- An operator $L : (\mathbb{R} \to \mathbb{R}) \to \mathbb{R} \to \mathbb{R}$ associated with
nodes $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ is monotonicity-preserving on $S \subseteq
\mathbb{R}$ if nonnegative (respectively nonpositive) adjacent first-order divided differences of
$f$ imply $(L f)' \ge 0$ (respectively $(L f)' \le 0$) throughout $S$. -/
def IsMonotonicityPreservingOn (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (S : Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    ((∀ j : Fin n, 0 ≤ divDiff1 f (x j.castSucc) (x j.succ)) → ∀ t ∈ S, 0 ≤ deriv (L f) t) ∧
    ((∀ j : Fin n, divDiff1 f (x j.castSucc) (x j.succ) ≤ 0) → ∀ t ∈ S, deriv (L f) t ≤ 0)

/-- Definitional unfolding of `IsMonotonicityPreservingOn`. -/
theorem isMonotonicityPreservingOn_def (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (S : Set ℝ) :
    IsMonotonicityPreservingOn L x S =
      ∀ f : ℝ → ℝ,
        ((∀ j : Fin n, 0 ≤ divDiff1 f (x j.castSucc) (x j.succ)) → ∀ t ∈ S, 0 ≤ deriv (L f) t) ∧
        ((∀ j : Fin n, divDiff1 f (x j.castSucc) (x j.succ) ≤ 0) →
          ∀ t ∈ S, deriv (L f) t ≤ 0) := by rfl

/-- Logical characterization of `IsMonotonicityPreservingOn`. -/
@[simp, grind =]
theorem isMonotonicityPreservingOn_iff {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    {S : Set ℝ} :
    IsMonotonicityPreservingOn L x S ↔
      ∀ f : ℝ → ℝ,
        ((∀ j : Fin n, 0 ≤ divDiff1 f (x j.castSucc) (x j.succ)) → ∀ t ∈ S, 0 ≤ deriv (L f) t) ∧
        ((∀ j : Fin n, divDiff1 f (x j.castSucc) (x j.succ) ≤ 0) →
          ∀ t ∈ S, deriv (L f) t ≤ 0) := by rfl

/-- Monotonicity of `IsMonotonicityPreservingOn` with respect to shrinking the evaluation set. -/
theorem IsMonotonicityPreservingOn.mono {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    {S T : Set ℝ} (h : IsMonotonicityPreservingOn L x T) (hST : S ⊆ T) :
    IsMonotonicityPreservingOn L x S :=
  fun f ↦ ⟨fun hf t ht ↦ (h f).1 hf t (hST ht), fun hf t ht ↦ (h f).2 hf t (hST ht)⟩

/-- Global monotonicity preservation of $L$ on all of $\mathbb{R}$. -/
def IsMonotonicityPreserving (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : Prop :=
  IsMonotonicityPreservingOn L x univ

/-- Definitional unfolding of `IsMonotonicityPreserving`. -/
theorem isMonotonicityPreserving_def (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IsMonotonicityPreserving L x = IsMonotonicityPreservingOn L x univ := by rfl

/-- Equivalence of `IsMonotonicityPreserving` with `IsMonotonicityPreservingOn` on `Set.univ`. -/
@[simp, grind =]
theorem isMonotonicityPreserving_iff {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ} :
    IsMonotonicityPreserving L x ↔ IsMonotonicityPreservingOn L x univ := by rfl

/-- An operator $L : (\mathbb{R} \to \mathbb{R}) \to \mathbb{R} \to \mathbb{R}$ associated with
nodes $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ is convexity-preserving on $S \subseteq
\mathbb{R}$ if nonnegative (respectively nonpositive, respectively zero) consecutive second-order
divided differences $f[x_j, x_{j+1}, x_{j+2}]$ imply $(L f)'' \ge 0$ (respectively $(L f)'' \le 0$,
respectively $(L f)'' = 0$) throughout $S$. -/
def IsConvexityPreservingOn (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (S : Set ℝ) : Prop :=
  ∀ f : ℝ → ℝ,
    ((∀ (j : ℕ) (hj : j + 2 ≤ n),
      0 ≤ divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩)) →
        ∀ t ∈ S, 0 ≤ deriv (deriv (L f)) t) ∧
    ((∀ (j : ℕ) (hj : j + 2 ≤ n),
      divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) ≤ 0) →
        ∀ t ∈ S, deriv (deriv (L f)) t ≤ 0) ∧
    ((∀ (j : ℕ) (hj : j + 2 ≤ n),
      divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) = 0) →
        ∀ t ∈ S, deriv (deriv (L f)) t = 0)

/-- Definitional unfolding of `IsConvexityPreservingOn`. -/
theorem isConvexityPreservingOn_def (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (S : Set ℝ) :
    IsConvexityPreservingOn L x S =
      ∀ f : ℝ → ℝ,
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          0 ≤ divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩)) →
            ∀ t ∈ S, 0 ≤ deriv (deriv (L f)) t) ∧
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) ≤ 0) →
            ∀ t ∈ S, deriv (deriv (L f)) t ≤ 0) ∧
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) = 0) →
            ∀ t ∈ S, deriv (deriv (L f)) t = 0) := by rfl

/-- Logical characterization of `IsConvexityPreservingOn`. -/
@[simp, grind =]
theorem isConvexityPreservingOn_iff {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    {S : Set ℝ} :
    IsConvexityPreservingOn L x S ↔
      ∀ f : ℝ → ℝ,
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          0 ≤ divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩)) →
            ∀ t ∈ S, 0 ≤ deriv (deriv (L f)) t) ∧
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) ≤ 0) →
            ∀ t ∈ S, deriv (deriv (L f)) t ≤ 0) ∧
        ((∀ (j : ℕ) (hj : j + 2 ≤ n),
          divDiff2 f (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (x ⟨j + 2, by omega⟩) = 0) →
            ∀ t ∈ S, deriv (deriv (L f)) t = 0) := by rfl

/-- Monotonicity of `IsConvexityPreservingOn` with respect to shrinking the evaluation set. -/
theorem IsConvexityPreservingOn.mono {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ}
    {S T : Set ℝ} (h : IsConvexityPreservingOn L x T) (hST : S ⊆ T) :
    IsConvexityPreservingOn L x S :=
  fun f ↦ ⟨fun hf t ht ↦ (h f).1 hf t (hST ht), fun hf t ht ↦ (h f).2.1 hf t (hST ht),
    fun hf t ht ↦ (h f).2.2 hf t (hST ht)⟩

/-- Global convexity preservation of $L$ on all of $\mathbb{R}$. -/
def IsConvexityPreserving (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) : Prop :=
  IsConvexityPreservingOn L x univ

/-- Definitional unfolding of `IsConvexityPreserving`. -/
theorem isConvexityPreserving_def (L : (ℝ → ℝ) → ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IsConvexityPreserving L x = IsConvexityPreservingOn L x univ := by rfl

/-- Equivalence of `IsConvexityPreserving` with `IsConvexityPreservingOn` on `Set.univ`. -/
@[simp, grind =]
theorem isConvexityPreserving_iff {L : (ℝ → ℝ) → ℝ → ℝ} {n : ℕ} {x : Fin (n + 1) → ℝ} :
    IsConvexityPreserving L x ↔ IsConvexityPreservingOn L x univ := by rfl

/-! ### 2. Wu–Schaback MQ, RTH, and Piecewise-Linear Quasi-Interpolation Operators -/

private lemma sum_mul_sub_castSucc_succ {N : ℕ} (a : Fin (N + 1) → ℝ) (b : Fin (N + 2) → ℝ) :
    (∑ j : Fin (N + 1), a j * (b j.succ - b j.castSucc)) =
      a (Fin.last N) * b (Fin.last (N + 1)) - a 0 * b 0 -
        ∑ i : Fin N, (a i.succ - a i.castSucc) * b i.castSucc.succ := by
  induction N with
  | zero =>
    simp [Fin.last]; ring
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    have hcomp := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at hcomp
    have hlhs : (∑ i : Fin (N + 1), a i.castSucc * (b i.castSucc.succ - b i.castSucc.castSucc)) =
        ∑ i : Fin (N + 1), a i.castSucc * (b i.succ.castSucc - b i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Fin.succ_castSucc]
    rw [hlhs, hcomp, Fin.sum_univ_castSucc]
    simp only [Fin.castSucc_zero, Fin.succ_last, Fin.succ_castSucc]
    ring

/-- Unified Wu–Schaback univariate quasi-interpolation operator with radial profile
$\varphi : \mathbb{R} \to \mathbb{R}$ on nodes $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$. -/
noncomputable def wuSchabackQuasiInterp (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  match n with
  | 0 => f (x 0)
  | m + 1 =>
    (1 / 2) * (∑ i : Fin m,
      divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
        (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ)) +
      (f (x 0) + f (x (Fin.last (m + 1)))) / 2 +
      (1 / 2) * divDiff1 f (x 0) (x 1) * (t - x 0) -
      (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
        (x (Fin.last (m + 1)) - t)

/-- Definitional unfolding of `wuSchabackQuasiInterp`. -/
theorem wuSchabackQuasiInterp_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t =
      match n with
      | 0 => f (x 0)
      | m + 1 =>
        (1 / 2) * (∑ i : Fin m,
          divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
            (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ)) +
          (f (x 0) + f (x (Fin.last (m + 1)))) / 2 +
          (1 / 2) * divDiff1 f (x 0) (x 1) * (t - x 0) -
          (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
            (x (Fin.last (m + 1)) - t) := by rfl

/-- Evaluation of `wuSchabackQuasiInterp` on a single node ($n = 0$). -/
@[simp, grind =]
theorem wuSchabackQuasiInterp_zero (φ : ℝ → ℝ) (x : Fin 1 → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t = f (x 0) := by rfl

/-- Divided-difference expansion of `wuSchabackQuasiInterp` on $m + 2$ nodes. -/
theorem wuSchabackQuasiInterp_succ (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t =
      (1 / 2) * (∑ i : Fin m,
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ)) +
        (f (x 0) + f (x (Fin.last (m + 1)))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x 1) * (t - x 0) -
        (1 / 2) * divDiff1 f (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) *
          (x (Fin.last (m + 1)) - t) := by rfl

/-- Wu–Schaback multiquadric (MQ) quasi-interpolation operator $\mathcal{L}_{MQ} f$ with shape
parameter $c \in \mathbb{R}$. -/
noncomputable def mqQuasiInterp (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  wuSchabackQuasiInterp (mqApprox c) x f t

/-- Definitional formula for `mqQuasiInterp`. -/
theorem mqQuasiInterp_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    mqQuasiInterp c x f t = wuSchabackQuasiInterp (mqApprox c) x f t := by rfl

/-- Evaluation of `mqQuasiInterp` on a single node ($n = 0$). -/
@[simp, grind =]
theorem mqQuasiInterp_zero (c : ℝ) (x : Fin 1 → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    mqQuasiInterp c x f t = f (x 0) := by rfl

/-- Hyperbolic tangent (RTH) quasi-interpolation operator $\mathcal{L}_{RTH} f$ with shape
parameter $c \in \mathbb{R}$. -/
noncomputable def rthQuasiInterp (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  wuSchabackQuasiInterp (rthApprox c) x f t

/-- Definitional formula for `rthQuasiInterp`. -/
theorem rthQuasiInterp_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rthQuasiInterp c x f t = wuSchabackQuasiInterp (rthApprox c) x f t := by rfl

/-- Evaluation of `rthQuasiInterp` on a single node ($n = 0$). -/
@[simp, grind =]
theorem rthQuasiInterp_zero (c : ℝ) (x : Fin 1 → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rthQuasiInterp c x f t = f (x 0) := by rfl

/-- Singular-limit absolute-value quasi-interpolation operator ($c \to 0^+$ limit of both
$\mathcal{L}_{MQ}$ and $\mathcal{L}_{RTH}$). -/
noncomputable def absQuasiInterp {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  wuSchabackQuasiInterp abs x f t

/-- Definitional formula for `absQuasiInterp`. -/
theorem absQuasiInterp_def {n : ℕ} (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    absQuasiInterp x f t = wuSchabackQuasiInterp abs x f t := by rfl

/-- Evaluation of `absQuasiInterp` on a single node ($n = 0$). -/
@[simp, grind =]
theorem absQuasiInterp_zero (x : Fin 1 → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    absQuasiInterp x f t = f (x 0) := by rfl

/-- Divided-difference representation of `wuSchabackQuasiInterp` for any $n \ge 1$. -/
theorem wuSchabackQuasiInterp_eq_divDiff_sum (φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t =
      (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            φ (t - x ⟨(i : ℕ) + 1, by omega⟩)) +
        (f (x 0) + f (x (Fin.last n))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) * (t - x 0) -
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) * (x (Fin.last n) - t) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [wuSchabackQuasiInterp_succ]
  rfl

/-- Divided-difference representation of `mqQuasiInterp` for any $n \ge 1$. -/
theorem mqQuasiInterp_eq_divDiff_sum (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    mqQuasiInterp c x f t =
      (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            mqBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t) +
        (f (x 0) + f (x (Fin.last n))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) * (t - x 0) -
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) * (x (Fin.last n) - t) := by
  rw [mqQuasiInterp_def, wuSchabackQuasiInterp_eq_divDiff_sum (mqApprox c) hn]
  simp only [mqBasis_eq_mqApprox]

/-- Divided-difference representation of `rthQuasiInterp` for any $n \ge 1$. -/
theorem rthQuasiInterp_eq_divDiff_sum (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rthQuasiInterp c x f t =
      (1 / 2) * (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t) +
        (f (x 0) + f (x (Fin.last n))) / 2 +
        (1 / 2) * divDiff1 f (x 0) (x ⟨1, by omega⟩) * (t - x 0) -
        (1 / 2) * divDiff1 f (x ⟨n - 1, by omega⟩) (x (Fin.last n)) * (x (Fin.last n) - t) := by
  rw [rthQuasiInterp_def, wuSchabackQuasiInterp_eq_divDiff_sum (rthApprox c) hn]
  simp only [rthBasis_eq_rthApprox]

/-- Exact difference identity between `rthQuasiInterp c x f` and `absQuasiInterp x f` for
$n \ge 1$, canceling all boundary terms and isolating the modulus residual
$\phi_j(t) - |t - x_j|$. -/
theorem rthQuasiInterp_sub_absQuasiInterp (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ) (t : ℝ) :
    rthQuasiInterp c x f t - absQuasiInterp x f t =
      (1 / 2) * ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|) := by
  rw [rthQuasiInterp_eq_divDiff_sum c hn, absQuasiInterp_def,
    wuSchabackQuasiInterp_eq_divDiff_sum abs hn]
  have hsub : (∑ i : Fin (n - 1),
      divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t) -
      (∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            |t - x ⟨(i : ℕ) + 1, by omega⟩|) =
      ∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsub]

/-- Left endpoint Wu–Schaback basis function
$\alpha_0(t) = \frac{1}{2} + \frac{\varphi(t - x_1) - (t - x_0)}{2(x_1 - x_0)}$. -/
noncomputable def wsAlpha0 (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  1 / 2 + (φ (t - x ⟨min 1 n, by omega⟩) - (t - x 0)) / (2 * (x ⟨min 1 n, by omega⟩ - x 0))

/-- Definitional formula for `wsAlpha0`. -/
theorem wsAlpha0_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlpha0 φ x t =
      1 / 2 + (φ (t - x ⟨min 1 n, by omega⟩) - (t - x 0)) /
        (2 * (x ⟨min 1 n, by omega⟩ - x 0)) := by rfl

/-- Evaluation of `wsAlpha0` for $n \ge 1$. -/
@[simp, grind =]
theorem wsAlpha0_apply (φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlpha0 φ x t =
      1 / 2 + (φ (t - x ⟨1, by omega⟩) - (t - x 0)) / (2 * (x ⟨1, by omega⟩ - x 0)) := by
  rw [wsAlpha0_def]; simp [Nat.min_eq_left hn]

/-- Second Wu–Schaback basis function
$\alpha_1(t) = \frac{\varphi(t - x_2) - \varphi(t - x_1)}{2(x_2 - x_1)} -
\frac{\varphi(t - x_1) - (t - x_0)}{2(x_1 - x_0)}$. -/
noncomputable def wsAlpha1 (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  (φ (t - x ⟨min 2 n, by omega⟩) - φ (t - x ⟨min 1 n, by omega⟩)) /
      (2 * (x ⟨min 2 n, by omega⟩ - x ⟨min 1 n, by omega⟩)) -
    (φ (t - x ⟨min 1 n, by omega⟩) - (t - x 0)) / (2 * (x ⟨min 1 n, by omega⟩ - x 0))

/-- Definitional formula for `wsAlpha1`. -/
theorem wsAlpha1_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlpha1 φ x t =
      (φ (t - x ⟨min 2 n, by omega⟩) - φ (t - x ⟨min 1 n, by omega⟩)) /
          (2 * (x ⟨min 2 n, by omega⟩ - x ⟨min 1 n, by omega⟩)) -
        (φ (t - x ⟨min 1 n, by omega⟩) - (t - x 0)) /
          (2 * (x ⟨min 1 n, by omega⟩ - x 0)) := by rfl

/-- Evaluation of `wsAlpha1` for $n \ge 2$. -/
@[simp, grind =]
theorem wsAlpha1_apply (φ : ℝ → ℝ) {n : ℕ} (hn : 2 ≤ n) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlpha1 φ x t =
      (φ (t - x ⟨2, by omega⟩) - φ (t - x ⟨1, by omega⟩)) /
          (2 * (x ⟨2, by omega⟩ - x ⟨1, by omega⟩)) -
        (φ (t - x ⟨1, by omega⟩) - (t - x 0)) / (2 * (x ⟨1, by omega⟩ - x 0)) := by
  rw [wsAlpha1_def]
  have h1 : min 1 n = 1 := by omega
  have h2 : min 2 n = 2 := by omega
  simp [h1, h2]

/-- Interior Wu–Schaback basis function
$\psi_j(t) = \frac{\varphi(t - x_{j+1}) - \varphi(t - x_j)}{2(x_{j+1} - x_j)} -
\frac{\varphi(t - x_j) - \varphi(t - x_{j-1})}{2(x_j - x_{j-1})}$. -/
noncomputable def wsPsi (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : ℝ) : ℝ :=
  (φ (t - x ⟨min ((j : ℕ) + 1) n, by omega⟩) - φ (t - x j)) /
      (2 * (x ⟨min ((j : ℕ) + 1) n, by omega⟩ - x j)) -
    (φ (t - x j) - φ (t - x ⟨(j : ℕ) - 1, by omega⟩)) /
      (2 * (x j - x ⟨(j : ℕ) - 1, by omega⟩))

/-- Definitional formula for `wsPsi`. -/
theorem wsPsi_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ) :
    wsPsi φ x j t =
      (φ (t - x ⟨min ((j : ℕ) + 1) n, by omega⟩) - φ (t - x j)) /
          (2 * (x ⟨min ((j : ℕ) + 1) n, by omega⟩ - x j)) -
        (φ (t - x j) - φ (t - x ⟨(j : ℕ) - 1, by omega⟩)) /
          (2 * (x j - x ⟨(j : ℕ) - 1, by omega⟩)) := by rfl

/-- Evaluation of `wsPsi` at any interior node $k + 1$ ($k + 2 \le n$). -/
@[simp, grind =]
theorem wsPsi_apply_interior (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) {k : ℕ}
    (hk : k + 2 ≤ n) (t : ℝ) :
    wsPsi φ x ⟨k + 1, by omega⟩ t =
      (φ (t - x ⟨k + 2, by omega⟩) - φ (t - x ⟨k + 1, by omega⟩)) /
          (2 * (x ⟨k + 2, by omega⟩ - x ⟨k + 1, by omega⟩)) -
        (φ (t - x ⟨k + 1, by omega⟩) - φ (t - x ⟨k, by omega⟩)) /
          (2 * (x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩)) := by
  rw [wsPsi_def]; simp [Nat.min_eq_left hk]

/-- Penultimate Wu–Schaback basis function
$\alpha_{n-1}(t) = \frac{(x_n - t) - \varphi(t - x_{n-1})}{2(x_n - x_{n-1})} -
\frac{\varphi(t - x_{n-1}) - \varphi(t - x_{n-2})}{2(x_{n-1} - x_{n-2})}$. -/
noncomputable def wsAlphaPenult (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ((x (Fin.last n) - t) - φ (t - x ⟨n - 1, by omega⟩)) /
      (2 * (x (Fin.last n) - x ⟨n - 1, by omega⟩)) -
    (φ (t - x ⟨n - 1, by omega⟩) - φ (t - x ⟨n - 2, by omega⟩)) /
      (2 * (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩))

/-- Definitional formula for `wsAlphaPenult`. -/
theorem wsAlphaPenult_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlphaPenult φ x t =
      ((x (Fin.last n) - t) - φ (t - x ⟨n - 1, by omega⟩)) /
          (2 * (x (Fin.last n) - x ⟨n - 1, by omega⟩)) -
        (φ (t - x ⟨n - 1, by omega⟩) - φ (t - x ⟨n - 2, by omega⟩)) /
          (2 * (x ⟨n - 1, by omega⟩ - x ⟨n - 2, by omega⟩)) := by rfl

/-- Right endpoint Wu–Schaback basis function
$\alpha_n(t) = \frac{1}{2} + \frac{\varphi(t - x_{n-1}) - (x_n - t)}{2(x_n - x_{n-1})}$. -/
noncomputable def wsAlphaLast (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  1 / 2 + (φ (t - x ⟨n - 1, by omega⟩) - (x (Fin.last n) - t)) /
    (2 * (x (Fin.last n) - x ⟨n - 1, by omega⟩))

/-- Definitional formula for `wsAlphaLast`. -/
theorem wsAlphaLast_def (φ : ℝ → ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    wsAlphaLast φ x t =
      1 / 2 + (φ (t - x ⟨n - 1, by omega⟩) - (x (Fin.last n) - t)) /
        (2 * (x (Fin.last n) - x ⟨n - 1, by omega⟩)) := by rfl

/-- Left endpoint multiquadric basis function $\alpha_0^{MQ}$. -/
noncomputable def mqAlpha0 (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlpha0 (mqApprox c) x t

/-- Definitional formula for `mqAlpha0`. -/
theorem mqAlpha0_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    mqAlpha0 c x t = wsAlpha0 (mqApprox c) x t := by rfl

/-- Second multiquadric basis function $\alpha_1^{MQ}$. -/
noncomputable def mqAlpha1 (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlpha1 (mqApprox c) x t

/-- Definitional formula for `mqAlpha1`. -/
theorem mqAlpha1_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    mqAlpha1 c x t = wsAlpha1 (mqApprox c) x t := by rfl

/-- Interior multiquadric basis function $\psi_j^{MQ}$. -/
noncomputable def mqPsi (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  wsPsi (mqApprox c) x j t

/-- Definitional formula for `mqPsi`. -/
theorem mqPsi_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : ℝ) : mqPsi c x j t = wsPsi (mqApprox c) x j t := by rfl

/-- Penultimate multiquadric basis function $\alpha_{n-1}^{MQ}$. -/
noncomputable def mqAlphaPenult (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlphaPenult (mqApprox c) x t

/-- Definitional formula for `mqAlphaPenult`. -/
theorem mqAlphaPenult_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    mqAlphaPenult c x t = wsAlphaPenult (mqApprox c) x t := by rfl

/-- Right endpoint multiquadric basis function $\alpha_n^{MQ}$. -/
noncomputable def mqAlphaLast (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlphaLast (mqApprox c) x t

/-- Definitional formula for `mqAlphaLast`. -/
theorem mqAlphaLast_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    mqAlphaLast c x t = wsAlphaLast (mqApprox c) x t := by rfl

/-- Left endpoint RTH basis function $\alpha_0^{RTH}$. -/
noncomputable def rthAlpha0 (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlpha0 (rthApprox c) x t

/-- Definitional formula for `rthAlpha0`. -/
theorem rthAlpha0_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    rthAlpha0 c x t = wsAlpha0 (rthApprox c) x t := by rfl

/-- Second RTH basis function $\alpha_1^{RTH}$. -/
noncomputable def rthAlpha1 (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlpha1 (rthApprox c) x t

/-- Definitional formula for `rthAlpha1`. -/
theorem rthAlpha1_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    rthAlpha1 c x t = wsAlpha1 (rthApprox c) x t := by rfl

/-- Interior RTH basis function $\psi_j^{RTH}$. -/
noncomputable def rthPsi (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  wsPsi (rthApprox c) x j t

/-- Definitional formula for `rthPsi`. -/
theorem rthPsi_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (j : Fin (n + 1))
    (t : ℝ) : rthPsi c x j t = wsPsi (rthApprox c) x j t := by rfl

/-- Penultimate RTH basis function $\alpha_{n-1}^{RTH}$. -/
noncomputable def rthAlphaPenult (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlphaPenult (rthApprox c) x t

/-- Definitional formula for `rthAlphaPenult`. -/
theorem rthAlphaPenult_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    rthAlphaPenult c x t = wsAlphaPenult (rthApprox c) x t := by rfl

/-- Right endpoint RTH basis function $\alpha_n^{RTH}$. -/
noncomputable def rthAlphaLast (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  wsAlphaLast (rthApprox c) x t

/-- Definitional formula for `rthAlphaLast`. -/
theorem rthAlphaLast_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (t : ℝ) :
    rthAlphaLast c x t = wsAlphaLast (rthApprox c) x t := by rfl

/-- Extended node tuple $(x_{-1}, x_0, \dots, x_n, x_{n+1}) : \mathrm{Fin}\,(n + 3) \to
\mathbb{R}$ adjoining ghost nodes `xLeft` ($x_{-1}$) and `xRight` ($x_{n+1}$) to $x$. -/
noncomputable def extendedNode {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (k : Fin (n + 3)) : ℝ :=
  if (k : ℕ) = 0 then xLeft
  else if hk : (k : ℕ) - 1 ≤ n then x ⟨(k : ℕ) - 1, by omega⟩
  else xRight

/-- Definitional formula for `extendedNode`. -/
theorem extendedNode_def {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (k : Fin (n + 3)) :
    extendedNode x xLeft xRight k =
      if (k : ℕ) = 0 then xLeft
      else if hk : (k : ℕ) - 1 ≤ n then x ⟨(k : ℕ) - 1, by omega⟩
      else xRight := by rfl

/-- Left ghost node evaluation `extendedNode x xLeft xRight 0 = xLeft`. -/
@[simp, grind =] theorem extendedNode_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ) :
    extendedNode x xLeft xRight 0 = xLeft := by simp [extendedNode]

/-- Interior/original node evaluation `extendedNode x xLeft xRight j.castSucc.succ = x j`. -/
@[simp, grind =] theorem extendedNode_castSucc_succ {n : ℕ} (x : Fin (n + 1) → ℝ)
    (xLeft xRight : ℝ) (j : Fin (n + 1)) :
    extendedNode x xLeft xRight j.castSucc.succ = x j := by
  have hj : ¬ ((j.castSucc.succ : ℕ) = 0) := by simp
  have hjle : (j.castSucc.succ : ℕ) - 1 ≤ n := by have := j.isLt; simp; omega
  rw [extendedNode, ite_eq_right hj, dite_eq_left hjle]; congr 1

/-- Right ghost node evaluation `extendedNode x xLeft xRight (Fin.last (n + 2)) = xRight`. -/
@[simp, grind =] theorem extendedNode_last {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ) :
    extendedNode x xLeft xRight (Fin.last (n + 2)) = xRight := by
  have h0 : ¬ ((Fin.last (n + 2) : ℕ) = 0) := by simp
  have hle : ¬ ((Fin.last (n + 2) : ℕ) - 1 ≤ n) := by simp
  rw [extendedNode, ite_eq_right h0, dite_eq_right hle]

/-- Extended RTH radial profile family $\phi_{-1}, \phi_0, \dots, \phi_n, \phi_{n+1}$ where
$\phi_{-1}(t) = |t - x_{-1}|$, $\phi_0(t) = |t - x_0|$, $\phi_j(t) = \mathrm{rthBasis}\,c\,x_j\,t$
for $1 \le j \le n - 1$, $\phi_n(t) = |t - x_n|$, and $\phi_{n+1}(t) = |t - x_{n+1}|$. -/
noncomputable def rthExtendedPhi (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (k : Fin (n + 3)) (t : ℝ) : ℝ :=
  if (k : ℕ) = 0 then |t - xLeft|
  else if (k : ℕ) = 1 then |t - x 0|
  else if hk : (k : ℕ) ≤ n then rthBasis c (x ⟨(k : ℕ) - 1, by omega⟩) t
  else if (k : ℕ) = n + 1 then |t - x (Fin.last n)|
  else |t - xRight|

/-- Definitional formula for `rthExtendedPhi`. -/
theorem rthExtendedPhi_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (k : Fin (n + 3)) (t : ℝ) :
    rthExtendedPhi c x xLeft xRight k t =
      if (k : ℕ) = 0 then |t - xLeft|
      else if (k : ℕ) = 1 then |t - x 0|
      else if hk : (k : ℕ) ≤ n then rthBasis c (x ⟨(k : ℕ) - 1, by omega⟩) t
      else if (k : ℕ) = n + 1 then |t - x (Fin.last n)|
      else |t - xRight| := by rfl

/-- Evaluation of `rthExtendedPhi` at index $-1$ (`0 : Fin (n + 3)`). -/
@[simp, grind =] theorem rthExtendedPhi_zero (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ)
    (xLeft xRight t : ℝ) : rthExtendedPhi c x xLeft xRight 0 t = |t - xLeft| := by
  simp [rthExtendedPhi]

/-- Extended RTH basis function
$\psi_j(t) = \frac{\phi_{j+1}(t) - \phi_j(t)}{2(x_{j+1} - x_j)} -
\frac{\phi_j(t) - \phi_{j-1}(t)}{2(x_j - x_{j-1})}$ for $j \in \{0, \dots, n\}$ using ghost nodes
$x_{-1} = \mathrm{xLeft}$ and $x_{n+1} = \mathrm{xRight}$. -/
noncomputable def rthExtendedPsi (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (j : Fin (n + 1)) (t : ℝ) : ℝ :=
  (rthExtendedPhi c x xLeft xRight j.succ.succ t -
      rthExtendedPhi c x xLeft xRight j.castSucc.succ t) /
      (2 * (extendedNode x xLeft xRight j.succ.succ -
        extendedNode x xLeft xRight j.castSucc.succ)) -
    (rthExtendedPhi c x xLeft xRight j.castSucc.succ t -
        rthExtendedPhi c x xLeft xRight j.castSucc.castSucc t) /
      (2 * (extendedNode x xLeft xRight j.castSucc.succ -
        extendedNode x xLeft xRight j.castSucc.castSucc))

/-- Definitional formula for `rthExtendedPsi`. -/
theorem rthExtendedPsi_def (c : ℝ) {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    (j : Fin (n + 1)) (t : ℝ) :
    rthExtendedPsi c x xLeft xRight j t =
      (rthExtendedPhi c x xLeft xRight j.succ.succ t -
          rthExtendedPhi c x xLeft xRight j.castSucc.succ t) /
          (2 * (extendedNode x xLeft xRight j.succ.succ -
            extendedNode x xLeft xRight j.castSucc.succ)) -
        (rthExtendedPhi c x xLeft xRight j.castSucc.succ t -
            rthExtendedPhi c x xLeft xRight j.castSucc.castSucc t) /
          (2 * (extendedNode x xLeft xRight j.castSucc.succ -
            extendedNode x xLeft xRight j.castSucc.castSucc)) := by rfl

/-- Evaluation of `rthExtendedPsi` at $j = 0$ for $n = 1$ (two nodes $x_0, x_1$). -/
@[simp, grind =]
theorem rthExtendedPsi_two_zero (c : ℝ) (x : Fin 2 → ℝ) (xLeft xRight t : ℝ) :
    rthExtendedPsi c x xLeft xRight 0 t =
      (|t - x (Fin.last 1)| - |t - x 0|) / (2 * (x 1 - x 0)) -
        (|t - x 0| - |t - xLeft|) / (2 * (x 0 - xLeft)) := by
  simp [rthExtendedPsi, rthExtendedPhi, extendedNode]

private noncomputable def wsSignedPhi (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight : ℝ) (k : Fin (m + 4)) (t : ℝ) : ℝ :=
  if (k : ℕ) = 0 then t - xLeft
  else if (k : ℕ) = 1 then t - x 0
  else if hk : (k : ℕ) ≤ m + 1 then φ (t - x ⟨(k : ℕ) - 1, by omega⟩)
  else if (k : ℕ) = m + 2 then x (Fin.last (m + 1)) - t
  else xRight - t

private noncomputable def wsSignedPsi (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight : ℝ) (j : Fin (m + 2)) (t : ℝ) : ℝ :=
  (wsSignedPhi φ x xLeft xRight j.succ.succ t -
      wsSignedPhi φ x xLeft xRight j.castSucc.succ t) /
      (2 * (extendedNode x xLeft xRight j.succ.succ -
        extendedNode x xLeft xRight j.castSucc.succ)) -
    (wsSignedPhi φ x xLeft xRight j.castSucc.succ t -
        wsSignedPhi φ x xLeft xRight j.castSucc.castSucc t) /
      (2 * (extendedNode x xLeft xRight j.castSucc.succ -
        extendedNode x xLeft xRight j.castSucc.castSucc))

private lemma extendedNode_of_val_pos {n : ℕ} (x : Fin (n + 1) → ℝ) (xLeft xRight : ℝ)
    {k : Fin (n + 3)} (hk1 : 1 ≤ (k : ℕ)) (hk2 : (k : ℕ) ≤ n + 1) :
    extendedNode x xLeft xRight k = x ⟨(k : ℕ) - 1, by omega⟩ := by
  have h0 : ¬ ((k : ℕ) = 0) := by omega
  have hle : (k : ℕ) - 1 ≤ n := by omega
  rw [extendedNode, ite_eq_right h0, dite_eq_left hle]

private lemma wsSignedPhi_zero_idx (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight t : ℝ) {k : Fin (m + 4)} (hk : (k : ℕ) = 0) :
    wsSignedPhi φ x xLeft xRight k t = t - xLeft := by
  rw [wsSignedPhi, ite_eq_left hk]

private lemma wsSignedPhi_one_idx (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight t : ℝ) {k : Fin (m + 4)} (hk : (k : ℕ) = 1) :
    wsSignedPhi φ x xLeft xRight k t = t - x 0 := by
  have h0 : ¬ ((k : ℕ) = 0) := by omega
  rw [wsSignedPhi, ite_eq_right h0, ite_eq_left hk]

private lemma wsSignedPhi_interior_idx (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight t : ℝ) {k : Fin (m + 4)} (hk1 : 2 ≤ (k : ℕ)) (hk2 : (k : ℕ) ≤ m + 1) :
    wsSignedPhi φ x xLeft xRight k t = φ (t - x ⟨(k : ℕ) - 1, by omega⟩) := by
  have h0 : ¬ ((k : ℕ) = 0) := by omega
  have h1 : ¬ ((k : ℕ) = 1) := by omega
  rw [wsSignedPhi, ite_eq_right h0, ite_eq_right h1, dite_eq_left hk2]

private lemma wsSignedPhi_penult_idx (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight t : ℝ) {k : Fin (m + 4)} (hk : (k : ℕ) = m + 2) :
    wsSignedPhi φ x xLeft xRight k t = x (Fin.last (m + 1)) - t := by
  have h0 : ¬ ((k : ℕ) = 0) := by omega
  have h1 : ¬ ((k : ℕ) = 1) := by omega
  have hle : ¬ ((k : ℕ) ≤ m + 1) := by omega
  rw [wsSignedPhi, ite_eq_right h0, ite_eq_right h1, dite_eq_right hle, ite_eq_left hk]

private lemma wsSignedPhi_last_idx (φ : ℝ → ℝ) {m : ℕ} (x : Fin (m + 2) → ℝ)
    (xLeft xRight t : ℝ) {k : Fin (m + 4)} (hk : (k : ℕ) = m + 3) :
    wsSignedPhi φ x xLeft xRight k t = xRight - t := by
  have h0 : ¬ ((k : ℕ) = 0) := by omega
  have h1 : ¬ ((k : ℕ) = 1) := by omega
  have hle : ¬ ((k : ℕ) ≤ m + 1) := by omega
  have hm2 : ¬ ((k : ℕ) = m + 2) := by omega
  rw [wsSignedPhi, ite_eq_right h0, ite_eq_right h1, dite_eq_right hle, ite_eq_right hm2]

private lemma wuSchabackQuasiInterp_eq_sum_wsSignedPsi (φ : ℝ → ℝ) {m : ℕ}
    {x : Fin (m + 2) → ℝ} (hx : StrictMono x) {xLeft xRight : ℝ} (hL : xLeft < x 0)
    (hR : x (Fin.last (m + 1)) < xRight) (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t =
      ∑ j : Fin (m + 2), f (x j) * wsSignedPsi φ x xLeft xRight j t := by
  let D : Fin (m + 3) → ℝ := fun r ↦
    (wsSignedPhi φ x xLeft xRight r.succ t - wsSignedPhi φ x xLeft xRight r.castSucc t) /
      (2 * (extendedNode x xLeft xRight r.succ - extendedNode x xLeft xRight r.castSucc))
  have hpsi : ∀ j : Fin (m + 2), wsSignedPsi φ x xLeft xRight j t = D j.succ - D j.castSucc :=
    fun _ ↦ rfl
  simp_rw [hpsi]
  rw [sum_mul_sub_castSucc_succ (fun j ↦ f (x j)) D]
  have hD0 : D 0 = -1 / 2 := by
    dsimp [D]
    rw [wsSignedPhi_one_idx _ _ _ _ _ (by simp), wsSignedPhi_zero_idx _ _ _ _ _ (by simp),
      extendedNode_of_val_pos _ _ _ (by simp) (by simp), extendedNode_zero]
    have hne : x 0 - xLeft ≠ 0 := sub_ne_zero.mpr hL.ne'
    change ((t - x 0) - (t - xLeft)) / (2 * (x 0 - xLeft)) = -1 / 2
    field_simp [hne]; ring
  have hDlast : D (Fin.last (m + 2)) = 1 / 2 := by
    change (wsSignedPhi φ x xLeft xRight (Fin.last (m + 2)).succ t -
        wsSignedPhi φ x xLeft xRight (Fin.last (m + 2)).castSucc t) /
      (2 * (extendedNode x xLeft xRight (Fin.last (m + 2)).succ -
        extendedNode x xLeft xRight (Fin.last (m + 2)).castSucc)) = 1 / 2
    rw [wsSignedPhi_last_idx _ _ _ _ _ (by simp), wsSignedPhi_penult_idx _ _ _ _ _ (by simp),
      show (Fin.last (m + 2)).succ = Fin.last (m + 3) from Fin.succ_last (m + 2),
      extendedNode_last,
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        (by simp only [Fin.val_castSucc, Fin.val_last]; omega)]
    have hx_eq : x ⟨((Fin.last (m + 2)).castSucc : ℕ) - 1,
        by simp only [Fin.val_castSucc, Fin.val_last]; omega⟩ = x (Fin.last (m + 1)) := by
      congr 1
    rw [hx_eq]
    have hne : xRight - x (Fin.last (m + 1)) ≠ 0 := sub_ne_zero.mpr hR.ne'
    field_simp [hne]; ring
  let Φ : Fin (m + 2) → ℝ := fun l ↦ wsSignedPhi φ x xLeft xRight l.castSucc.succ t
  have hDinner : ∀ k : Fin (m + 1),
      (f (x k.succ) - f (x k.castSucc)) * D k.castSucc.succ =
        (1 / 2) * (divDiff1 f (x k.castSucc) (x k.succ) * (Φ k.succ - Φ k.castSucc)) := fun k ↦ by
    have hk_succ : (k.castSucc.succ).succ = k.succ.castSucc.succ := by ext; simp
    have hk_cast : (k.castSucc.succ).castSucc = k.castSucc.castSucc.succ := by ext; simp
    change (f (x k.succ) - f (x k.castSucc)) *
        ((wsSignedPhi φ x xLeft xRight (k.castSucc.succ).succ t -
            wsSignedPhi φ x xLeft xRight (k.castSucc.succ).castSucc t) /
          (2 * (extendedNode x xLeft xRight (k.castSucc.succ).succ -
            extendedNode x xLeft xRight (k.castSucc.succ).castSucc))) =
      (1 / 2) * (divDiff1 f (x k.castSucc) (x k.succ) * (Φ k.succ - Φ k.castSucc))
    rw [hk_succ, hk_cast, extendedNode_castSucc_succ, extendedNode_castSucc_succ]
    have hne : x k.succ - x k.castSucc ≠ 0 := sub_ne_zero.mpr (hx k.castSucc_lt_succ).ne'
    dsimp [Φ]; rw [divDiff1_def]; field_simp [hne]
  simp_rw [hDinner, ← Finset.mul_sum]
  rw [sum_mul_sub_castSucc_succ (fun k : Fin (m + 1) ↦ divDiff1 f (x k.castSucc) (x k.succ)) Φ]
  have hΦ0 : Φ 0 = t - x 0 := wsSignedPhi_one_idx _ _ _ _ _ (by simp)
  have hΦlast : Φ (Fin.last (m + 1)) = x (Fin.last (m + 1)) - t :=
    wsSignedPhi_penult_idx _ _ _ _ _ (by simp)
  have h2diff : ∀ i : Fin m,
      (divDiff1 f (x i.succ.castSucc) (x i.succ.succ) -
          divDiff1 f (x i.castSucc.castSucc) (x i.castSucc.succ)) * Φ i.castSucc.succ =
        divDiff2 f (x i.castSucc.castSucc) (x i.castSucc.succ) (x i.succ.succ) *
          (x i.succ.succ - x i.castSucc.castSucc) * φ (t - x i.castSucc.succ) := fun i ↦ by
    have hmid : i.succ.castSucc = i.castSucc.succ := Fin.succ_castSucc i
    have hlt : x i.castSucc.castSucc < x i.succ.succ :=
      (hx i.castSucc.castSucc_lt_succ).trans (by rw [← hmid]; exact hx i.succ.castSucc_lt_succ)
    have hΦi : Φ i.castSucc.succ = φ (t - x i.castSucc.succ) := by
      dsimp [Φ]
      rw [wsSignedPhi_interior_idx _ _ _ _ _ (by simp)
        (by have := i.isLt; simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
      congr 2
    rw [hmid, divDiff2_mul_sub f _ hlt.ne, hΦi]
  simp_rw [h2diff]
  rw [wuSchabackQuasiInterp_succ, hD0, hDlast, hΦ0, hΦlast,
    show (0 : Fin (m + 1)).castSucc = 0 from rfl,
    show (0 : Fin (m + 1)).succ = 1 from rfl, Fin.succ_last m]
  ring

/-- Explicit basis expansion of `wuSchabackQuasiInterp` on $n + 1$ strictly increasing nodes for
all $n \ge 3$ and all $t \in \mathbb{R}$. -/
theorem wuSchabackQuasiInterp_eq_alpha_psi_sum (φ : ℝ → ℝ) {n : ℕ} (hn : 3 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    wuSchabackQuasiInterp φ x f t =
      f (x 0) * wsAlpha0 φ x t +
        f (x ⟨1, by omega⟩) * wsAlpha1 φ x t +
        (∑ j ∈ Finset.Icc (⟨2, by omega⟩ : Fin (n + 1)) ⟨n - 2, by omega⟩,
          f (x j) * wsPsi φ x j t) +
        f (x ⟨n - 1, by omega⟩) * wsAlphaPenult φ x t +
        f (x (Fin.last n)) * wsAlphaLast φ x t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hm : 2 ≤ m := by omega
  let xL : ℝ := x 0 - 1
  let xR : ℝ := x (Fin.last (m + 1)) + 1
  rw [wuSchabackQuasiInterp_eq_sum_wsSignedPsi φ hx (by linarith : xL < x 0)
    (by linarith : x (Fin.last (m + 1)) < xR) f t]
  have hterm0 : wsSignedPsi φ x xL xR ⟨0, by omega⟩ t = wsAlpha0 φ x t := by
    rw [wsSignedPsi,
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      wsSignedPhi_one_idx _ _ _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]),
      wsSignedPhi_zero_idx _ _ _ _ _ (by simp only [Fin.val_castSucc]),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      show ((⟨0, by omega⟩ : Fin (m + 2)).castSucc.castSucc : Fin (m + 4)) = 0 from rfl,
      extendedNode_zero, wsAlpha0_apply φ (by omega)]
    have hx1 : x ⟨((⟨0, by omega⟩ : Fin (m + 2)).succ.succ : ℕ) - 1,
        by simp only [Fin.val_succ]; omega⟩ = x ⟨1, by omega⟩ := by congr 1
    have hx0 : x ⟨((⟨0, by omega⟩ : Fin (m + 2)).castSucc.succ : ℕ) - 1,
        by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩ = x 0 := by congr 1
    rw [hx1, hx0]; ring
  have hterm1 : wsSignedPsi φ x xL xR ⟨1, by omega⟩ t = wsAlpha1 φ x t := by
    rw [wsSignedPsi,
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      wsSignedPhi_one_idx _ _ _ _ _ (by simp only [Fin.val_castSucc]),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      wsAlpha1_apply φ (by omega)]
    rfl
  have hterm_pen : wsSignedPsi φ x xL xR ⟨m, by omega⟩ t = wsAlphaPenult φ x t := by
    rw [wsSignedPsi,
      wsSignedPhi_penult_idx _ _ _ _ _ (by simp only [Fin.val_succ]),
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      wsAlphaPenult_def]
    have h1 : x ⟨((⟨m, by omega⟩ : Fin (m + 2)).succ.succ : ℕ) - 1,
        by simp only [Fin.val_succ]; omega⟩ = x (Fin.last (m + 1)) := by congr 1
    have h2 : x ⟨((⟨m, by omega⟩ : Fin (m + 2)).castSucc.succ : ℕ) - 1,
        by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩ = x ⟨m + 1 - 1, by omega⟩ := by
      congr 1
    have h3 : x ⟨((⟨m, by omega⟩ : Fin (m + 2)).castSucc.castSucc : ℕ) - 1,
        by simp only [Fin.val_castSucc]; omega⟩ = x ⟨m + 1 - 2, by omega⟩ := by congr 1
    rw [h1, h2, h3]
  have hterm_last : wsSignedPsi φ x xL xR (Fin.last (m + 1)) t = wsAlphaLast φ x t := by
    rw [wsSignedPsi,
      wsSignedPhi_last_idx _ _ _ _ _ (by simp only [Fin.val_succ, Fin.val_last]),
      wsSignedPhi_penult_idx _ _ _ _ _
        (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]),
      wsSignedPhi_interior_idx _ _ _ _ _
        (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        (by simp only [Fin.val_castSucc, Fin.val_last]; omega),
      show (Fin.last (m + 1)).succ.succ = Fin.last (m + 3) by ext; simp,
      extendedNode_last,
      extendedNode_of_val_pos _ _ _
        (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega),
      extendedNode_of_val_pos _ _ _
        (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
        (by simp only [Fin.val_castSucc, Fin.val_last]; omega),
      wsAlphaLast_def]
    have h1 : x ⟨((Fin.last (m + 1)).castSucc.succ : ℕ) - 1,
        by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega⟩ =
        x (Fin.last (m + 1)) := by congr 1
    have h2 : x ⟨((Fin.last (m + 1)).castSucc.castSucc : ℕ) - 1,
        by simp only [Fin.val_castSucc, Fin.val_last]; omega⟩ = x ⟨m + 1 - 1, by omega⟩ := by
      congr 1
    rw [h1, h2]; ring
  have hterm_mid : ∀ j ∈ Finset.Icc (⟨2, by omega⟩ : Fin (m + 2)) ⟨m + 1 - 2, by omega⟩,
      wsSignedPsi φ x xL xR j t = wsPsi φ x j t := fun j hj ↦ by
    rcases j with ⟨_ | k, hjlt⟩
    · simp only [Finset.mem_Icc, Fin.le_def] at hj; omega
    simp only [Finset.mem_Icc, Fin.le_def] at hj
    have hk1 : 1 ≤ k := by omega
    have hk2 : k + 2 ≤ m + 1 := by omega
    rw [wsSignedPsi,
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      wsSignedPhi_interior_idx _ _ _ _ _
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      wsSignedPhi_interior_idx _ _ _ _ _ (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ]; omega)
        (by simp only [Fin.val_succ]; omega),
      extendedNode_of_val_pos _ _ _
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)
        (by simp only [Fin.val_succ, Fin.val_castSucc]; omega),
      extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc]; omega)
        (by simp only [Fin.val_castSucc]; omega),
      wsPsi_apply_interior φ x hk2]
    have h1 : x ⟨((⟨k + 1, hjlt⟩ : Fin (m + 2)).succ.succ : ℕ) - 1,
        by simp only [Fin.val_succ]; omega⟩ = x ⟨k + 2, by omega⟩ := by congr 1
    have h2 : x ⟨((⟨k + 1, hjlt⟩ : Fin (m + 2)).castSucc.succ : ℕ) - 1,
        by simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩ =
        x ⟨k + 1, by omega⟩ := by congr 1
    have h3 : x ⟨((⟨k + 1, hjlt⟩ : Fin (m + 2)).castSucc.castSucc : ℕ) - 1,
        by simp only [Fin.val_castSucc]; omega⟩ = x ⟨k, by omega⟩ := by congr 1
    rw [h1, h2, h3]
  let S : Finset (Fin (m + 2)) := Finset.Icc ⟨2, by omega⟩ ⟨m + 1 - 2, by omega⟩
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert ⟨0, by omega⟩
        (insert ⟨1, by omega⟩ (insert ⟨m, by omega⟩ (insert (Fin.last (m + 1)) S))) := by
    ext j; have := j.isLt
    simp only [Finset.mem_univ, Finset.mem_insert, S, Finset.mem_Icc, Fin.ext_iff, Fin.le_def,
      Fin.val_last, true_iff]
    omega
  rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
  · rw [hterm0, hterm1, hterm_pen, hterm_last,
      Finset.sum_congr rfl fun j hj ↦ by rw [hterm_mid j hj]]
    have h0eq : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
    rw [h0eq]; simp only [Nat.add_sub_cancel]; ring
  · simp only [S, Finset.mem_Icc, Fin.le_def, Fin.val_last]; omega
  · simp only [Finset.mem_insert, S, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_last]; omega
  · simp only [Finset.mem_insert, S, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_last]; omega
  · simp only [Finset.mem_insert, S, Finset.mem_Icc, Fin.ext_iff, Fin.le_def, Fin.val_last]; omega

/-- Explicit Wu–Schaback MQ basis expansion of `mqQuasiInterp` for $n \ge 3$ and strictly
increasing nodes $x$. -/
theorem mqQuasiInterp_eq_alpha_psi_sum (c : ℝ) {n : ℕ} (hn : 3 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    mqQuasiInterp c x f t =
      f (x 0) * mqAlpha0 c x t +
        f (x ⟨1, by omega⟩) * mqAlpha1 c x t +
        (∑ j ∈ Finset.Icc (⟨2, by omega⟩ : Fin (n + 1)) ⟨n - 2, by omega⟩,
          f (x j) * mqPsi c x j t) +
        f (x ⟨n - 1, by omega⟩) * mqAlphaPenult c x t +
        f (x (Fin.last n)) * mqAlphaLast c x t :=
  wuSchabackQuasiInterp_eq_alpha_psi_sum (mqApprox c) hn hx f t

/-- Explicit RTH basis expansion of `rthQuasiInterp` for $n \ge 3$ and strictly increasing nodes
$x$. -/
theorem rthQuasiInterp_eq_alpha_psi_sum (c : ℝ) {n : ℕ} (hn : 3 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    rthQuasiInterp c x f t =
      f (x 0) * rthAlpha0 c x t +
        f (x ⟨1, by omega⟩) * rthAlpha1 c x t +
        (∑ j ∈ Finset.Icc (⟨2, by omega⟩ : Fin (n + 1)) ⟨n - 2, by omega⟩,
          f (x j) * rthPsi c x j t) +
        f (x ⟨n - 1, by omega⟩) * rthAlphaPenult c x t +
        f (x (Fin.last n)) * rthAlphaLast c x t :=
  wuSchabackQuasiInterp_eq_alpha_psi_sum (rthApprox c) hn hx f t

/-- Extended basis representation $\mathcal{L}_{RTH} f(t) = \sum_{j=0}^n f(x_j) \psi_j(t)$ on
$[x_0, x_n]$ for all $n \ge 1$, strictly increasing nodes $x$, and ghost nodes
$x_{-1} < x_0$, $x_n < x_{n+1}$. -/
theorem rthQuasiInterp_eq_extendedPsi_sum (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {xLeft xRight : ℝ}
    (hL : xLeft < x 0) (hR : x (Fin.last n) < xRight) (f : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    rthQuasiInterp c x f t =
      ∑ j : Fin (n + 1), f (x j) * rthExtendedPsi c x xLeft xRight j t := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [rthQuasiInterp_def, wuSchabackQuasiInterp_eq_sum_wsSignedPsi (rthApprox c) hx hL hR f t]
  have hphi_eq : ∀ k : Fin (m + 4),
      wsSignedPhi (rthApprox c) x xLeft xRight k t = rthExtendedPhi c x xLeft xRight k t := by
    intro k
    rw [wsSignedPhi, rthExtendedPhi]
    split_ifs
    · exact (abs_of_nonneg (by linarith [ht.1])).symm
    · exact (abs_of_nonneg (by linarith [ht.1])).symm
    · exact (rthBasis_eq_rthApprox c _ t).symm
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
    · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
  exact Finset.sum_congr rfl fun j _ ↦ by
    dsimp [wsSignedPsi, rthExtendedPsi]; simp only [hphi_eq]

/-- Reproduction of affine functions $y \mapsto a y + b$ by `wuSchabackQuasiInterp` on all of
$\mathbb{R}$ for any kernel $\varphi$, $n \ge 1$, and strictly increasing nodes $x$. -/
theorem wuSchabackQuasiInterp_affine (φ : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (a b t : ℝ) :
    wuSchabackQuasiInterp φ x (fun y ↦ a * y + b) t = a * t + b := by
  rw [wuSchabackQuasiInterp_eq_divDiff_sum φ hn x (fun y ↦ a * y + b) t]
  have hsum0 : (∑ i : Fin (n - 1),
      divDiff2 (fun y ↦ a * y + b) (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩)
          (x ⟨(i : ℕ) + 2, by omega⟩) *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
          φ (t - x ⟨(i : ℕ) + 1, by omega⟩)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h01 : x ⟨i, by omega⟩ ≠ x ⟨(i : ℕ) + 1, by omega⟩ :=
      (hx (Fin.lt_def.mpr (by dsimp; omega))).ne
    have h12 : x ⟨(i : ℕ) + 1, by omega⟩ ≠ x ⟨(i : ℕ) + 2, by omega⟩ :=
      (hx (Fin.lt_def.mpr (by dsimp; omega))).ne
    rw [divDiff2_affine_eq_zero a b h01 h12]; ring
  have hd0 : divDiff1 (fun y ↦ a * y + b) (x 0) (x ⟨1, by omega⟩) = a :=
    divDiff1_affine a b (hx (Fin.lt_def.mpr (by simp))).ne
  have hdn : divDiff1 (fun y ↦ a * y + b) (x ⟨n - 1, by omega⟩) (x (Fin.last n)) = a :=
    divDiff1_affine a b (hx (Fin.lt_def.mpr (by simp; omega))).ne
  rw [hsum0, hd0, hdn]; ring

/-- Exact reproduction of affine functions $y \mapsto a y + b$ by `mqQuasiInterp` on all of
$\mathbb{R}$ for $n \ge 1$ and strictly increasing nodes $x$. -/
theorem mqQuasiInterp_affine (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (a b t : ℝ) :
    mqQuasiInterp c x (fun y ↦ a * y + b) t = a * t + b :=
  wuSchabackQuasiInterp_affine (mqApprox c) hn hx a b t

/-- Exact reproduction of affine functions $y \mapsto a y + b$ by `rthQuasiInterp` on all of
$\mathbb{R}$ for $n \ge 1$ and strictly increasing nodes $x$. -/
theorem rthQuasiInterp_affine (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (a b t : ℝ) :
    rthQuasiInterp c x (fun y ↦ a * y + b) t = a * t + b :=
  wuSchabackQuasiInterp_affine (rthApprox c) hn hx a b t

/-- Exact reproduction of affine functions $y \mapsto a y + b$ by `absQuasiInterp` on all of
$\mathbb{R}$ for $n \ge 1$ and strictly increasing nodes $x$. -/
theorem absQuasiInterp_affine {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (a b t : ℝ) :
    absQuasiInterp x (fun y ↦ a * y + b) t = a * t + b :=
  wuSchabackQuasiInterp_affine abs hn hx a b t

/-- Linear polynomial reproduction $\sum_{j=0}^n (a x_j + b) \psi_j(t) = a t + b$ for the extended
RTH basis on $[x_0, x_n]$ when $n \ge 1$. -/
theorem sum_linear_mul_rthExtendedPsi_eq (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {xLeft xRight : ℝ}
    (hL : xLeft < x 0) (hR : x (Fin.last n) < xRight) (a b : ℝ)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    (∑ j : Fin (n + 1), (a * x j + b) * rthExtendedPsi c x xLeft xRight j t) = a * t + b := by
  rw [← rthQuasiInterp_eq_extendedPsi_sum c hn hx hL hR (fun y ↦ a * y + b) ht,
    rthQuasiInterp_affine c hn hx a b t]

/-- Partition-of-unity identity $\sum_{j=0}^n \psi_j(t) = 1$ for the extended RTH basis on
$[x_0, x_n]$ when $n \ge 1$. -/
theorem sum_rthExtendedPsi_eq_one (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {xLeft xRight : ℝ}
    (hL : xLeft < x 0) (hR : x (Fin.last n) < xRight)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    (∑ j : Fin (n + 1), rthExtendedPsi c x xLeft xRight j t) = 1 := by
  simpa using sum_linear_mul_rthExtendedPsi_eq c hn hx hL hR 0 1 ht

/-- First-moment vanishing identity $\sum_{j=0}^n (t - x_j) \psi_j(t) = 0$ for the extended RTH
basis on $[x_0, x_n]$ when $n \ge 1$. -/
theorem sum_sub_mul_rthExtendedPsi_eq_zero (c : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) {xLeft xRight : ℝ}
    (hL : xLeft < x 0) (hR : x (Fin.last n) < xRight)
    {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last n))) :
    (∑ j : Fin (n + 1), (t - x j) * rthExtendedPsi c x xLeft xRight j t) = 0 := by
  have h1 := sum_rthExtendedPsi_eq_one c hn hx hL hR ht
  have hx_sum := sum_linear_mul_rthExtendedPsi_eq c hn hx hL hR 1 0 ht
  simp only [one_mul, add_zero] at hx_sum
  have hsplit : (∑ j : Fin (n + 1), (t - x j) * rthExtendedPsi c x xLeft xRight j t) =
      t * (∑ j : Fin (n + 1), rthExtendedPsi c x xLeft xRight j t) -
        ∑ j : Fin (n + 1), x j * rthExtendedPsi c x xLeft xRight j t := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, h1, hx_sum, mul_one, sub_self]

/-- On $[x_0, x_{m+1}]$, the singular-limit operator `absQuasiInterp x f` coincides identically
with the piecewise-linear interpolant `TauCeti.polygonalInterp x (f ∘ x)`. -/
theorem absQuasiInterp_eq_polygonalInterp {m : ℕ} {x : Fin (m + 2) → ℝ} (hx : StrictMono x)
    (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (x 0) (x (Fin.last (m + 1)))) :
    absQuasiInterp x f t = TauCeti.polygonalInterp x (f ∘ x) t := by
  have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (m + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
  rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos m)] at ht
  obtain ⟨k, hk⟩ := mem_iUnion.mp ht
  rw [TauCeti.polygonalInterp_eq_secantAffineMap hx (f ∘ x) k hk, TauCeti.secantAffineMap_apply]
  let xL : ℝ := x 0 - 1
  let xR : ℝ := x (Fin.last (m + 1)) + 1
  have hL : xL < x 0 := by dsimp [xL]; linarith
  have hR : x (Fin.last (m + 1)) < xR := by dsimp [xR]; linarith
  have ht0 : x 0 ≤ t := (hx.monotone (Fin.zero_le k.castSucc)).trans hk.1
  have htn : t ≤ x (Fin.last (m + 1)) := hk.2.trans (hx.monotone (Fin.le_last k.succ))
  rw [absQuasiInterp_def, wuSchabackQuasiInterp_eq_sum_wsSignedPsi abs hx hL hR f t]
  let X : Fin (m + 4) → ℝ := extendedNode x xL xR
  have hphi_abs : ∀ r : Fin (m + 4), wsSignedPhi abs x xL xR r t = |t - X r| := fun r ↦ by
    have hr_lt := r.isLt
    rcases eq_or_ne (r : ℕ) 0 with hr0 | hr0
    · rw [wsSignedPhi_zero_idx _ _ _ _ _ hr0]
      have hX0 : X r = xL := by dsimp [X]; rw [extendedNode, ite_eq_left hr0]
      rw [hX0]; exact (abs_of_nonneg (by linarith)).symm
    · rcases eq_or_ne (r : ℕ) 1 with hr1 | hr1
      · rw [wsSignedPhi_one_idx _ _ _ _ _ hr1]
        have hX1 : X r = x 0 := by
          dsimp [X]; rw [extendedNode_of_val_pos _ _ _ (by omega) (by omega)]
          congr 1; ext; simp [hr1]
        rw [hX1]; exact (abs_of_nonneg (by linarith)).symm
      · rcases le_or_gt (r : ℕ) (m + 1) with hrle | hrgt
        · rw [wsSignedPhi_interior_idx _ _ _ _ _ (by omega) hrle]
          dsimp [X]; rw [extendedNode_of_val_pos _ _ _ (by omega) (by omega)]
        · rcases eq_or_ne (r : ℕ) (m + 2) with hrm2 | hrm2
          · rw [wsSignedPhi_penult_idx _ _ _ _ _ hrm2]
            have hXm2 : X r = x (Fin.last (m + 1)) := by
              dsimp [X]; rw [extendedNode_of_val_pos _ _ _ (by omega) (by omega)]
              congr 1; ext; simp [hrm2]
            rw [hXm2, abs_sub_comm, abs_of_nonneg (by linarith)]
          · rw [wsSignedPhi_last_idx _ _ _ _ _ (by omega)]
            have hXm3 : X r = xR := by
              have hrl : r = Fin.last (m + 3) := by ext; simp; omega
              dsimp [X]; rw [hrl, extendedNode_last]
            rw [hXm3, abs_sub_comm, abs_of_nonneg (by linarith)]
  have hX_mono : StrictMono X := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    have hi_lt := i.isLt
    rcases eq_or_ne (i : ℕ) 0 with hi0 | hi0
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq]
      change extendedNode x xL xR (0 : Fin (m + 3)).castSucc <
        extendedNode x xL xR (0 : Fin (m + 3)).succ
      rw [show (0 : Fin (m + 3)).castSucc = 0 from rfl, extendedNode_zero,
        extendedNode_of_val_pos _ _ _ (by simp) (by simp)]
      exact hL
    · rcases eq_or_ne (i : ℕ) (m + 2) with him2 | him2
      · have hi_eq : i = Fin.last (m + 2) := by ext; simp [him2]
        rw [hi_eq]
        change extendedNode x xL xR (Fin.last (m + 2)).castSucc <
          extendedNode x xL xR (Fin.last (m + 2)).succ
        rw [show (Fin.last (m + 2)).succ = Fin.last (m + 3) from Fin.succ_last (m + 2),
          extendedNode_last,
          extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc, Fin.val_last]; omega)
            (by simp)]
        have hlast_eq : x ⟨((Fin.last (m + 2)).castSucc : ℕ) - 1,
            by simp only [Fin.val_castSucc, Fin.val_last]; omega⟩ = x (Fin.last (m + 1)) := by
          congr 1
        rw [hlast_eq]; exact hR
      · dsimp [X]
        rw [extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_castSucc]; omega)
            (by simp only [Fin.val_castSucc]; omega),
          extendedNode_of_val_pos _ _ _ (by simp only [Fin.val_succ]; omega)
            (by simp only [Fin.val_succ]; omega)]
        exact hx (Fin.lt_def.mpr (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
  let D : Fin (m + 3) → ℝ := fun r ↦
    (|t - X r.succ| - |t - X r.castSucc|) / (2 * (X r.succ - X r.castSucc))
  have hpsi_D : ∀ j : Fin (m + 2), wsSignedPsi abs x xL xR j t = D j.succ - D j.castSucc :=
    fun j ↦ by
      rw [wsSignedPsi, hphi_abs, hphi_abs, hphi_abs]
      rfl
  have hD_lt : ∀ r : Fin (m + 3), (r : ℕ) ≤ (k : ℕ) → D r = -1 / 2 := fun r hr ↦ by
    have hXr_succ : X r.succ ≤ t := by
      have hle : r.succ ≤ k.castSucc.castSucc.succ := by simp [Fin.le_def]; omega
      have hXk : X k.castSucc.castSucc.succ = x k.castSucc := extendedNode_castSucc_succ _ _ _ _
      exact (hX_mono.monotone hle).trans (hXk.trans_le hk.1)
    have hXr_cast : X r.castSucc < X r.succ := hX_mono r.castSucc_lt_succ
    have hne : X r.succ - X r.castSucc ≠ 0 := sub_ne_zero.mpr hXr_cast.ne'
    dsimp [D]
    rw [abs_of_nonneg (sub_nonneg.mpr hXr_succ),
      abs_of_nonneg (sub_nonneg.mpr (hXr_cast.le.trans hXr_succ))]
    field_simp [hne]; ring
  have hD_gt : ∀ r : Fin (m + 3), (k : ℕ) + 2 ≤ (r : ℕ) → D r = 1 / 2 := fun r hr ↦ by
    have hXr_cast : t ≤ X r.castSucc := by
      have hle : k.succ.castSucc.succ ≤ r.castSucc := by simp [Fin.le_def]; omega
      have hXk : X k.succ.castSucc.succ = x k.succ := extendedNode_castSucc_succ _ _ _ _
      exact (hk.2.trans_eq hXk.symm).trans (hX_mono.monotone hle)
    have hXr_succ : X r.castSucc < X r.succ := hX_mono r.castSucc_lt_succ
    have hne : X r.succ - X r.castSucc ≠ 0 := sub_ne_zero.mpr hXr_succ.ne'
    dsimp [D]
    rw [abs_sub_comm t (X r.succ), abs_of_nonneg (sub_nonneg.mpr (hXr_cast.trans hXr_succ.le)),
      abs_sub_comm t (X r.castSucc), abs_of_nonneg (sub_nonneg.mpr hXr_cast)]
    field_simp [hne]; ring
  have hD_mid : D k.castSucc.succ =
      1 / 2 - (t - x k.castSucc) / (x k.succ - x k.castSucc) := by
    have hs1 : (k.castSucc.succ).succ = k.succ.castSucc.succ := by ext; simp
    have hs0 : (k.castSucc.succ).castSucc = k.castSucc.castSucc.succ := by ext; simp
    change (|t - X (k.castSucc.succ).succ| - |t - X (k.castSucc.succ).castSucc|) /
        (2 * (X (k.castSucc.succ).succ - X (k.castSucc.succ).castSucc)) = _
    rw [hs1, hs0]
    have hX1 : X k.succ.castSucc.succ = x k.succ := extendedNode_castSucc_succ _ _ _ _
    have hX0 : X k.castSucc.castSucc.succ = x k.castSucc := extendedNode_castSucc_succ _ _ _ _
    rw [hX1, hX0, abs_sub_comm t (x k.succ), abs_of_nonneg (sub_nonneg.mpr hk.2),
      abs_of_nonneg (sub_nonneg.mpr hk.1)]
    have hne : x k.succ - x k.castSucc ≠ 0 := sub_ne_zero.mpr (hx k.castSucc_lt_succ).ne'
    field_simp [hne]; ring
  simp_rw [hpsi_D]
  have hpair : ({k.castSucc, k.succ} : Finset (Fin (m + 2))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hpair]
  · rw [Finset.sum_pair k.castSucc_lt_succ.ne]
    have hs2 : (k.succ : Fin (m + 2)).succ = (⟨(k : ℕ) + 2, by omega⟩ : Fin (m + 3)) := by
      ext; simp
    have hs1 : (k.succ : Fin (m + 2)).castSucc = k.castSucc.succ := Fin.succ_castSucc k
    rw [hD_lt k.castSucc.castSucc (by simp), hs2, hD_gt ⟨(k : ℕ) + 2, by omega⟩ le_rfl,
      hs1, hD_mid]
    simp only [Function.comp_apply, smul_eq_mul, inv_eq_one_div]; ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    have hj_ne1 : (j : ℕ) ≠ (k : ℕ) := fun h ↦ hj.1 (Fin.ext h)
    have hj_ne2 : (j : ℕ) ≠ (k : ℕ) + 1 := fun h ↦ hj.2 (Fin.ext h)
    rcases lt_or_gt_of_ne hj_ne1 with hlt | hgt
    · rw [hD_lt j.succ (by simp; omega), hD_lt j.castSucc (by simp; omega), sub_self, mul_zero]
    · rw [hD_gt j.succ (by simp; omega), hD_gt j.castSucc (by simp; omega), sub_self, mul_zero]

/-- Explicit uniform error bound between `rthQuasiInterp c x f` and `absQuasiInterp x f` on all of
$\mathbb{R}$ for $n \ge 1$, strictly increasing nodes $x$, and $c > 0$:
$|\mathcal{L}_{RTH} f(t) - \mathcal{L}_{\mathrm{abs}} f(t)| \le
\frac{14}{100} c \sum_{i=0}^{n-2} |f[x_i, x_{i+1}, x_{i+2}]| (x_{i+2} - x_i)$. -/
theorem abs_rthQuasiInterp_sub_absQuasiInterp_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n)
    {x : Fin (n + 1) → ℝ} (hx : StrictMono x) (f : ℝ → ℝ) (t : ℝ) :
    |rthQuasiInterp c x f t - absQuasiInterp x f t| ≤
      (14 / 100 : ℝ) * c * ∑ i : Fin (n - 1),
        |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) := by
  rw [rthQuasiInterp_sub_absQuasiInterp c hn x f t, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∑ i : Fin (n - 1),
        divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
          (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
            (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)|
      ≤ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
          |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩) *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) *
              (rthBasis c (x ⟨(i : ℕ) + 1, by omega⟩) t - |t - x ⟨(i : ℕ) + 1, by omega⟩|)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∑ i : Fin (n - 1),
          |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) * ((28 / 100 : ℝ) * c) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
        have hspan : 0 < x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩ :=
          sub_pos.mpr (hx (Fin.lt_def.mpr (by dsimp; omega)))
        rw [abs_mul, abs_mul, abs_of_pos hspan, rthBasis_eq_rthApprox, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (abs_abs_sub_rthApprox_le hc _)
          (mul_nonneg (abs_nonneg _) hspan.le)
    _ = (14 / 100 : ℝ) * c * ∑ i : Fin (n - 1),
          |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
            (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩) := by
        rw [← Finset.sum_mul]; ring

/-- Uniform convergence on all of $\mathbb{R}$ of `rthQuasiInterp c x f` to `absQuasiInterp x f`
as $c \to 0^+$ for any nodes $x : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ with `StrictMono x` and any
$f : \mathbb{R} \to \mathbb{R}$. -/
theorem tendstoUniformly_rthQuasiInterp_absQuasiInterp {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : StrictMono x) (f : ℝ → ℝ) :
    TendstoUniformly (fun c t ↦ rthQuasiInterp c x f t) (absQuasiInterp x f) (𝓝[>] 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  cases n with
  | zero =>
    filter_upwards with c t
    simp [rthQuasiInterp_zero, absQuasiInterp_zero, hε]
  | succ m =>
    let S : ℝ := ∑ i : Fin m,
      |divDiff2 f (x ⟨i, by omega⟩) (x ⟨(i : ℕ) + 1, by omega⟩) (x ⟨(i : ℕ) + 2, by omega⟩)| *
        (x ⟨(i : ℕ) + 2, by omega⟩ - x ⟨i, by omega⟩)
    have hlim : Tendsto (fun c : ℝ ↦ (14 / 100 : ℝ) * c * S) (𝓝[>] 0) (𝓝 0) := by
      simpa using
        ((tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)).mul
          tendsto_const_nhds :
          Tendsto (fun c : ℝ ↦ (14 / 100 : ℝ) * c * S) (𝓝[>] 0)
            (𝓝 ((14 / 100 : ℝ) * 0 * S)))
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp hlim).2 ε hε] with c hc hc_lt t
    have hc_pos : 0 < c := hc
    rw [Real.dist_eq, abs_sub_comm]
    exact (abs_rthQuasiInterp_sub_absQuasiInterp_le hc_pos (Nat.succ_pos m) hx f t).trans_lt hc_lt

end Papers.arxiv_2106_05714
