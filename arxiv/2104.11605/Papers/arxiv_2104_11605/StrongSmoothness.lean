/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2104_11605.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.Strong

/-!
# Strong Convexity, Semiconvexity, Strong Smoothness, and Lemma 2

This module formalizes Sections 2.1–2.4 of `main.tex`
(`arXiv:2104.11605v1`, `main.tex:307–391`):

1. **Strong convexity, semiconvexity, strong concavity, and semiconcavity**:
   bridges between Mathlib's `StrongConvexOn` / `StrongConcaveOn` and `OmegaConvexOn` /
   `OmegaConcaveOn` on real normed spaces, quadratic-shift characterizations on real inner
   product spaces, `IsSemiconvexOn` / `IsSemiconcaveOn`, and an explicit non-convex semiconvex
   witness `-‖x‖ ^ 2`.
2. **$C^2$ Hessian characterizations**: equivalence of `StrongConvexOn` and `IsSemiconvexOn`
   with the Hessian spectral lower bounds `α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ` and
   `-β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ` on open convex subsets of real Hilbert
   spaces, together with `⟪fderiv ℝ (gradient Φ) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ Φ) x v w`.
3. **$\sigma$-strong smoothness and quadratic upper gradient inequality**:
   `IsStronglySmoothOn` on real normed spaces, its Hilbert-space Riesz gradient Lipschitz
   characterization, the upper gradient inequality, and vector-valued
   quadratic smoothness `IsVectorSmoothOn`.
4. **Lemma 2, statement discrepancy counterexamples, and sharp repair**:
   the right-hand smoothness inequality on any open convex set, compiling counterexamples for both
   the missing-square discrepancy (`not_lemma2_lhs_unrepaired_missing_sq`) and the proper-domain
   cocoercivity discrepancy (`not_lemma2_cocoercive_on_proper_open_convex`, Drori's phenomenon),
   and the sharp global-domain sandwich (`cocoercive_and_smooth_sandwich_univ`) on any real normed
   space.

Conjugate duality (Lemma 3) and the Cannarsa–Sinestrari theorem (Theorem 2)
build on this module in `Papers.arxiv_2104_11605.StrongSmoothnessDuality`.

## Main declarations

* `strongConvexOn_iff_omegaConvexOn`, `strongConcaveOn_iff_omegaConcaveOn`,
  `IsSemiconvexOn`, `IsSemiconcaveOn`,
  `isSemiconvexOn_iff_convexOn_add_norm_sq`,
  `isSemiconcaveOn_iff_concaveOn_sub_norm_sq`,
  `isSemiconcaveOn_iff_convexOn_half_norm_sq_sub`,
  `neg_norm_sq_semiconvex_not_convex`,
  `pos_norm_sq_semiconcave_not_concave`
* `inner_fderiv_gradient_eq_fderiv_fderiv`, `strongConvexOn_iff_hessian_ge`,
  `isSemiconvexOn_iff_hessian_ge`, `half_norm_sq_hessian_witness`
* `IsStronglySmoothOn`, `isStronglySmoothOn_iff_gradient_lipschitz`,
  `IsStronglySmoothOn.sub_le_fderiv_add`,
  `IsStronglySmoothOn.sub_le_gateauxDeriv_add`,
  `IsVectorSmoothOn`, `IsStronglySmoothOn.isVectorSmoothOn`,
  `half_norm_sq_smooth_witness`
* `IsStronglySmoothOn.bregman_le_half_mul_norm_sq`,
  `not_lemma2_lhs_unrepaired_missing_sq`,
  `not_lemma2_cocoercive_on_proper_open_convex`,
  `cocoercive_and_smooth_sandwich_univ`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, `main.tex:307–391`):

* `\label{M_strongly conv}` (`main.tex:307–320`): `strongConvexOn_iff_omegaConvexOn`,
  `strongConvexOn_iff_convexOn_sub_norm_sq`.
* `\label{L_semiconv}` (`main.tex:321–331`): `IsSemiconvexOn`, `IsSemiconcaveOn`,
  `strongConcaveOn_iff_omegaConcaveOn`,
  `isSemiconvexOn_iff_convexOn_add_norm_sq`,
  `isSemiconcaveOn_iff_concaveOn_sub_norm_sq`,
  `neg_norm_sq_semiconvex_not_convex`,
  `pos_norm_sq_semiconcave_not_concave`.
* $C^2$ Hessian criteria (`main.tex:348–352`): `strongConvexOn_iff_hessian_ge`,
  `isSemiconvexOn_iff_hessian_ge`, `half_norm_sq_hessian_witness`.
* $\sigma$-strong smoothness & `\label{smooth_grad}` (`main.tex:355–373`):
  `IsStronglySmoothOn`, `isStronglySmoothOn_iff_gradient_lipschitz`,
  `IsStronglySmoothOn.sub_le_fderiv_add`,
  `IsStronglySmoothOn.sub_le_gateauxDeriv_add`, `IsVectorSmoothOn`,
  `IsStronglySmoothOn.isVectorSmoothOn`, `half_norm_sq_smooth_witness`.
* `\label{lem3}` (`main.tex:375–391`): `IsStronglySmoothOn.bregman_le_half_mul_norm_sq`,
  `not_lemma2_lhs_unrepaired_missing_sq`,
  `not_lemma2_cocoercive_on_proper_open_convex`,
  `cocoercive_and_smooth_sandwich_univ`.

## Formalization notes

* **Lemma 2 (`\label{lem3}`, `main.tex:375–391`)**:
  The printed left-hand side `(1 / (2 * σ)) * ‖Φ'(y) - Φ'(x)‖` omits the exponent `2`
  (`not_lemma2_lhs_unrepaired_missing_sq`), and even with `^ 2` and `σ > 0` the lower
  bound does not hold on proper open convex subsets `C ⊂neq ℝ²`
  (`not_lemma2_cocoercive_on_proper_open_convex`).
  It holds globally when `C = Set.univ` and `0 < σ` (`cocoercive_and_smooth_sandwich_univ`),
  while the upper bound holds on arbitrary open convex sets
  (`IsStronglySmoothOn.bregman_le_half_mul_norm_sq`).
-/

public section

namespace Papers.arxiv_2104_11605

open Convex Filter Finset MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Strong convexity, semiconvexity, strong concavity, and semiconcavity -/

section PerturbedQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper transferring between Mathlib's `[0, 1]` convexity combination form and
`OmegaConvexOn`'s open `(0, 1)` form. -/
private theorem uniformConvexOn_iff_omegaConvexOn {C : Set E} {φ : ℝ → ℝ} {Φ : E → ℝ} :
    UniformConvexOn C φ Φ ↔ OmegaConvexOn C φ Φ := by
  rw [omegaConvexOn_iff]
  refine and_congr_right fun _ ↦
    ⟨fun h x hx y hy t ht0 ht1 ↦ ?_, fun h x hx y hy a b ha hb hab ↦ ?_⟩
  · simpa only [smul_eq_mul, norm_sub_rev x y, mul_comm t (1 - t)] using
      h hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simp
      · obtain rfl : a = 1 - b := eq_sub_of_add_eq hab
        have hlt : b < 1 := by linarith
        simpa only [smul_eq_mul, norm_sub_rev x y, mul_comm b (1 - b)] using h hx hy hb_pos hlt

/-- Equivalence between Mathlib's `StrongConvexOn C α Φ` and
`OmegaConvexOn C (fun r ↦ (α / 2) * r ^ 2) Φ` on any real normed space. -/
theorem strongConvexOn_iff_omegaConvexOn {C : Set E} {α : ℝ} {Φ : E → ℝ} :
    StrongConvexOn C α Φ ↔ OmegaConvexOn C (fun r ↦ (α / 2) * r ^ 2) Φ :=
  uniformConvexOn_iff_omegaConvexOn

/-- Equivalence between Mathlib's `StrongConcaveOn C α Φ` and
`OmegaConcaveOn C (fun r ↦ (α / 2) * r ^ 2) Φ` on any real normed space. -/
theorem strongConcaveOn_iff_omegaConcaveOn {C : Set E} {α : ℝ} {Φ : E → ℝ} :
    StrongConcaveOn C α Φ ↔ OmegaConcaveOn C (fun r ↦ (α / 2) * r ^ 2) Φ := by
  rw [omegaConcaveOn_iff, ← strongConvexOn_iff_omegaConvexOn]
  exact ⟨fun h ↦ h.neg, fun h ↦ by
    have h1 : StrongConcaveOn C α (-(-Φ)) := UniformConvexOn.neg h
    simpa only [neg_neg] using h1⟩

/-- **`β`-semiconvexity**: `Φ : E → ℝ` is `ω`-convex on `C` with quadratic modulus
`r ↦ -(β / 2) * r ^ 2`. -/
def IsSemiconvexOn (C : Set E) (β : ℝ) (Φ : E → ℝ) : Prop :=
  OmegaConvexOn C (fun r ↦ -(β / 2) * r ^ 2) Φ

theorem isSemiconvexOn_def (C : Set E) (β : ℝ) (Φ : E → ℝ) :
    IsSemiconvexOn C β Φ ↔ OmegaConvexOn C (fun r ↦ -(β / 2) * r ^ 2) Φ := by
  rw [IsSemiconvexOn]

@[simp, grind =]
theorem isSemiconvexOn_iff {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconvexOn C β Φ ↔ OmegaConvexOn C (fun r ↦ -(β / 2) * r ^ 2) Φ :=
  isSemiconvexOn_def C β Φ

/-- **`β`-semiconcavity**: `Φ : E → ℝ` is `ω`-concave on `C` with modulus
`r ↦ -(β / 2) * r ^ 2` (equivalently `-Φ` is `β`-semiconvex on `C`). -/
def IsSemiconcaveOn (C : Set E) (β : ℝ) (Φ : E → ℝ) : Prop :=
  OmegaConcaveOn C (fun r ↦ -(β / 2) * r ^ 2) Φ

theorem isSemiconcaveOn_def (C : Set E) (β : ℝ) (Φ : E → ℝ) :
    IsSemiconcaveOn C β Φ ↔ OmegaConcaveOn C (fun r ↦ -(β / 2) * r ^ 2) Φ := by
  rw [IsSemiconcaveOn]

@[simp, grind =]
theorem isSemiconcaveOn_iff {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconcaveOn C β Φ ↔ OmegaConcaveOn C (fun r ↦ -(β / 2) * r ^ 2) Φ :=
  isSemiconcaveOn_def C β Φ

/-- `IsSemiconvexOn C β Φ` is equivalent to Mathlib's `StrongConvexOn C (-β) Φ`. -/
theorem isSemiconvexOn_iff_strongConvexOn {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconvexOn C β Φ ↔ StrongConvexOn C (-β) Φ := by
  rw [isSemiconvexOn_iff, strongConvexOn_iff_omegaConvexOn]
  simp only [neg_div]

/-- `IsSemiconcaveOn C β Φ` is equivalent to `IsSemiconvexOn C β (-Φ)`. -/
theorem isSemiconcaveOn_iff_neg {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconcaveOn C β Φ ↔ IsSemiconvexOn C β (-Φ) := by
  rw [isSemiconcaveOn_iff, omegaConcaveOn_iff, isSemiconvexOn_iff]

/-- `IsSemiconcaveOn C β Φ` is equivalent to Mathlib's `StrongConcaveOn C (-β) Φ`. -/
theorem isSemiconcaveOn_iff_strongConcaveOn {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconcaveOn C β Φ ↔ StrongConcaveOn C (-β) Φ := by
  rw [isSemiconcaveOn_iff, strongConcaveOn_iff_omegaConcaveOn]
  simp only [neg_div]

theorem IsSemiconvexOn.convex {C : Set E} {β : ℝ} {Φ : E → ℝ} (h : IsSemiconvexOn C β Φ) :
    Convex ℝ C :=
  (isSemiconvexOn_iff.mp h).convex

theorem IsSemiconcaveOn.convex {C : Set E} {β : ℝ} {Φ : E → ℝ} (h : IsSemiconcaveOn C β Φ) :
    Convex ℝ C :=
  (isSemiconcaveOn_iff_neg.mp h).convex

end PerturbedQuadratic

section InnerQuadraticShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, `StrongConvexOn C α Φ` holds iff
`x ↦ Φ x - (α / 2) * ‖x‖ ^ 2` is convex on `C`. -/
theorem strongConvexOn_iff_convexOn_sub_norm_sq {C : Set E} {α : ℝ} {Φ : E → ℝ} :
    StrongConvexOn C α Φ ↔ ConvexOn ℝ C (fun x ↦ Φ x - (α / 2) * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex

/-- On a real inner product space, `StrongConcaveOn C α Φ` holds iff
`x ↦ Φ x + (α / 2) * ‖x‖ ^ 2` is concave on `C`. -/
theorem strongConcaveOn_iff_concaveOn_add_norm_sq {C : Set E} {α : ℝ} {Φ : E → ℝ} :
    StrongConcaveOn C α Φ ↔ ConcaveOn ℝ C (fun x ↦ Φ x + (α / 2) * ‖x‖ ^ 2) :=
  strongConcaveOn_iff_convex

/-- On a real inner product space, `IsSemiconvexOn C β Φ` holds iff
`x ↦ Φ x + (β / 2) * ‖x‖ ^ 2` is convex on `C`. -/
theorem isSemiconvexOn_iff_convexOn_add_norm_sq {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconvexOn C β Φ ↔ ConvexOn ℝ C (fun x ↦ Φ x + (β / 2) * ‖x‖ ^ 2) := by
  rw [isSemiconvexOn_iff_strongConvexOn, strongConvexOn_iff_convex]
  simp only [neg_div, neg_mul, sub_neg_eq_add]

/-- On a real inner product space, `IsSemiconcaveOn C β Φ` holds iff
`x ↦ Φ x - (β / 2) * ‖x‖ ^ 2` is concave on `C`. -/
theorem isSemiconcaveOn_iff_concaveOn_sub_norm_sq {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconcaveOn C β Φ ↔ ConcaveOn ℝ C (fun x ↦ Φ x - (β / 2) * ‖x‖ ^ 2) := by
  rw [isSemiconcaveOn_iff_strongConcaveOn, strongConcaveOn_iff_convex]
  simp only [neg_div, neg_mul]
  rfl

/-- On a real inner product space, `IsSemiconcaveOn C β Φ` holds iff
`x ↦ (β / 2) * ‖x‖ ^ 2 - Φ x` is convex on `C`. -/
theorem isSemiconcaveOn_iff_convexOn_half_norm_sq_sub {C : Set E} {β : ℝ} {Φ : E → ℝ} :
    IsSemiconcaveOn C β Φ ↔ ConvexOn ℝ C (fun x ↦ (β / 2) * ‖x‖ ^ 2 - Φ x) := by
  rw [isSemiconcaveOn_iff_concaveOn_sub_norm_sq, ← neg_convexOn_iff]
  simp only [Pi.neg_def, neg_sub]

/-- Explicit non-convex semiconvex witness: for any `N ≥ 1`, `x ↦ -‖x‖ ^ 2` is `2`-semiconvex
on `EuclideanSpace ℝ (Fin N)` yet is not convex on `Set.univ`. -/
theorem neg_norm_sq_semiconvex_not_convex {N : ℕ} [NeZero N] :
    IsSemiconvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin N))) 2 (fun x ↦ -‖x‖ ^ 2) ∧
      ¬ ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) (fun x ↦ -‖x‖ ^ 2) := by
  refine ⟨isSemiconvexOn_iff_convexOn_add_norm_sq.mpr ?_, fun hconv ↦ ?_⟩
  · have hzero : (fun x : EuclideanSpace ℝ (Fin N) ↦ -‖x‖ ^ 2 + (2 / 2) * ‖x‖ ^ 2) =
        fun _ ↦ (0 : ℝ) := by
      ext x; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  · set e : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hmid := hconv.2 (mem_univ e) (mem_univ (-e))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [show (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 by module] at hmid
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      norm_neg, he, one_pow, smul_eq_mul] at hmid
    norm_num at hmid

/-- Explicit non-concave semiconcave witness: for any `N ≥ 1`, `x ↦ ‖x‖ ^ 2` is `2`-semiconcave
on `EuclideanSpace ℝ (Fin N)` yet is not concave on `Set.univ`. -/
theorem pos_norm_sq_semiconcave_not_concave {N : ℕ} [NeZero N] :
    IsSemiconcaveOn (Set.univ : Set (EuclideanSpace ℝ (Fin N))) 2 (fun x ↦ ‖x‖ ^ 2) ∧
      ¬ ConcaveOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin N))) (fun x ↦ ‖x‖ ^ 2) := by
  refine ⟨isSemiconcaveOn_iff_neg.mpr ?_, fun hconc ↦ ?_⟩
  · simpa only [Pi.neg_def] using (neg_norm_sq_semiconvex_not_convex (N := N)).1
  · exact (neg_norm_sq_semiconvex_not_convex (N := N)).2 hconc.neg

end InnerQuadraticShift

/-! ### 2. `C²` Hessian characterizations -/

section HessianCharacterizations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Identification of the gradient's Fréchet-derivative bilinear form with the second Fréchet
derivative on any real Hilbert space:
`⟪fderiv ℝ (gradient Φ) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ Φ) x v w`. -/
theorem inner_fderiv_gradient_eq_fderiv_fderiv (Φ : E → ℝ) (x v w : E) :
    ⟪fderiv ℝ (gradient Φ) x v, w⟫_ℝ = fderiv ℝ (fderiv ℝ Φ) x v w := by
  have hcomp : fderiv ℝ (gradient Φ) x =
      (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (fderiv ℝ (fderiv ℝ Φ) x) := by
    change fderiv ℝ ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ Φ) x = _
    exact (InnerProductSpace.toDual ℝ E).symm.comp_fderiv
  rw [hcomp, ContinuousLinearMap.comp_apply]
  change ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fderiv ℝ Φ) x v), w⟫_ℝ = _
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ) (E := E),
    LinearIsometryEquiv.apply_symm_apply]

private lemma strongConvexOn_iff_hessian_ge_aux {C : Set E} (hC_open : IsOpen C)
    (hC_conv : Convex ℝ C) {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ C) (c : ℝ) :
    StrongConvexOn C c Φ ↔ ∀ x ∈ C, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ := by
  let Ψ : E → ℝ := fun y ↦ Φ y - (c / 2) * ‖y‖ ^ 2
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ C :=
    hΦ.sub (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hΨ_diff : ∀ x ∈ C, DifferentiableAt ℝ Ψ x := fun x hx ↦
    (hΨ_c2.contDiffAt (hC_open.mem_nhds hx)).differentiableAt two_ne_zero
  have hΦ_diff : ∀ x ∈ C, DifferentiableAt ℝ Φ x := fun x hx ↦
    (hΦ.contDiffAt (hC_open.mem_nhds hx)).differentiableAt two_ne_zero
  have hgrad_eq : ∀ y ∈ C, gradient Ψ y = gradient Φ y - c • y := fun y hy ↦ by
    have hq : HasGradientAt (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) (c • y) y := by
      simpa only [add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add c 0 y
    have hsub : Ψ = Φ - (fun z : E ↦ (c / 2) * ‖z‖ ^ 2) := rfl
    rw [hsub, TauCeti.gradient_sub (hΦ_diff y hy) hq.differentiableAt, hq.gradient]
  have hΨ_hess : ∀ x ∈ C,
      HasFDerivAt (gradient Ψ) (fderiv ℝ (gradient Φ) x - c • ContinuousLinearMap.id ℝ E) x := by
    intro x hx
    have hΦ_grad_diff : DifferentiableAt ℝ (gradient Φ) x :=
      ((hΦ.contDiffAt (hC_open.mem_nhds hx)).gradient_right (m := 1) le_rfl).differentiableAt
        one_ne_zero
    have hlin : HasFDerivAt (fun y : E ↦ gradient Φ y - c • y)
        (fderiv ℝ (gradient Φ) x - c • ContinuousLinearMap.id ℝ E) x :=
      hΦ_grad_diff.hasFDerivAt.sub ((ContinuousLinearMap.id ℝ E).hasFDerivAt.const_smul c)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [hC_open.mem_nhds hx] with y hy
    exact hgrad_eq y hy
  rw [strongConvexOn_iff_convex]
  refine ⟨fun hconv x hx v ↦ ?_, fun hhess ↦ ?_⟩
  · have hpos := hconv.isPositive_of_hasFDerivAt_gradient (hC_open.mem_nhds hx)
      (Eventually.mono (hC_open.mem_nhds hx) fun y hy ↦ hΨ_diff y hy) (hΨ_hess x hx)
    have hv := hpos.inner_nonneg_left v
    rw [ContinuousLinearMap.coe_coe, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hv
    linarith
  · refine TauCeti.convexOn_of_hasFDerivAt_gradient hC_conv hC_open hΨ_diff hΨ_hess
      fun x hx v ↦ ?_
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [hhess x hx v]

/-- **$C^2$ Hessian characterization of `α`-strong convexity**: on an open convex subset `C` of a
real Hilbert space, a `C^2` function `Φ` is `α`-strongly convex on `C` if and only if
`α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ` for all `x ∈ C` and `v : E`. -/
theorem strongConvexOn_iff_hessian_ge {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ C) (α : ℝ) :
    StrongConvexOn C α Φ ↔ ∀ x ∈ C, ∀ v : E, α * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ :=
  strongConvexOn_iff_hessian_ge_aux hC_open hC_conv hΦ α

/-- **$C^2$ Hessian characterization of `β`-semiconvexity**: on an open convex subset `C` of a
real Hilbert space, a `C^2` function `Φ` is `β`-semiconvex on `C` if and only if
`-β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ` for all `x ∈ C` and `v : E`. -/
theorem isSemiconvexOn_iff_hessian_ge {C : Set E} (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    {Φ : E → ℝ} (hΦ : ContDiffOn ℝ 2 Φ C) (β : ℝ) :
    IsSemiconvexOn C β Φ ↔
      ∀ x ∈ C, ∀ v : E, -β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient Φ) x v, v⟫_ℝ := by
  rw [isSemiconvexOn_iff_strongConvexOn]
  exact strongConvexOn_iff_hessian_ge_aux hC_open hC_conv hΦ (-β)

/-- Non-vacuity witness for the `C^2` Hessian characterizations: for any `N : ℕ`, on
`Set.univ ⊆ EuclideanSpace ℝ (Fin N)`, `Φ x = (1 / 2) * ‖x‖ ^ 2` is `C^2` and `1`-strongly
convex, while `-Φ` is `1`-semiconvex. -/
theorem half_norm_sq_hessian_witness {N : ℕ} :
    let C : Set (EuclideanSpace ℝ (Fin N)) := Set.univ
    let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    IsOpen C ∧ Convex ℝ C ∧ ContDiffOn ℝ 2 Φ C ∧ StrongConvexOn C 1 Φ ∧
      IsSemiconvexOn C 1 (-Φ) := by
  intro C Φ
  have hΦ_c2 : ContDiffOn ℝ 2 Φ C :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  have hsc : StrongConvexOn C 1 Φ := strongConvexOn_iff_convexOn_sub_norm_sq.mpr <| by
    have hzero : (fun x : EuclideanSpace ℝ (Fin N) ↦ Φ x - (1 / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; simp only [Φ]; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ
  refine ⟨isOpen_univ, convex_univ, hΦ_c2, hsc, ?_⟩
  rw [isSemiconvexOn_iff_strongConvexOn]
  have hneg : (-Φ) = fun x : EuclideanSpace ℝ (Fin N) ↦ -(1 / 2) * ‖x‖ ^ 2 := by
    ext x; simp only [Pi.neg_apply, Φ]; ring
  rw [hneg]
  exact strongConvexOn_iff_convexOn_sub_norm_sq.mpr <| by
    have hzero : (fun x : EuclideanSpace ℝ (Fin N) ↦
        -(1 / 2) * ‖x‖ ^ 2 - (-1 / 2) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; ring
    rw [hzero]
    exact convexOn_const 0 convex_univ

end HessianCharacterizations

/-! ### 3. `σ`-strong smoothness, upper gradient inequality, and vector smoothness -/

section StronglySmooth

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`σ`-strong smoothness on `C`**: `0 ≤ σ`, `Φ` is `C^1` on `C`, and `fderiv ℝ Φ` is
`σ`-Lipschitz on `C`. -/
def IsStronglySmoothOn (C : Set E) (σ : ℝ) (Φ : E → ℝ) : Prop :=
  0 ≤ σ ∧ ContDiffOn ℝ 1 Φ C ∧
    ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ σ * ‖x - y‖

theorem isStronglySmoothOn_def (C : Set E) (σ : ℝ) (Φ : E → ℝ) :
    IsStronglySmoothOn C σ Φ ↔ 0 ≤ σ ∧ ContDiffOn ℝ 1 Φ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ σ * ‖x - y‖ := by
  rw [IsStronglySmoothOn]

@[simp, grind =]
theorem isStronglySmoothOn_iff {C : Set E} {σ : ℝ} {Φ : E → ℝ} :
    IsStronglySmoothOn C σ Φ ↔ 0 ≤ σ ∧ ContDiffOn ℝ 1 Φ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ σ * ‖x - y‖ :=
  isStronglySmoothOn_def C σ Φ

namespace IsStronglySmoothOn

theorem nonneg {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ) : 0 ≤ σ :=
  (isStronglySmoothOn_def C σ Φ |>.mp h).1

theorem contDiffOn {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ) :
    ContDiffOn ℝ 1 Φ C :=
  (isStronglySmoothOn_def C σ Φ |>.mp h).2.1

theorem lipschitz_fderiv {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) : ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ ≤ σ * ‖x - y‖ :=
  (isStronglySmoothOn_def C σ Φ |>.mp h).2.2 hx hy

theorem mono {C D : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ) (hDC : D ⊆ C) :
    IsStronglySmoothOn D σ Φ :=
  isStronglySmoothOn_def D σ Φ |>.mpr
    ⟨h.nonneg, h.contDiffOn.mono hDC, fun _ hx _ hy ↦ h.lipschitz_fderiv (hDC hx) (hDC hy)⟩

theorem differentiableAt {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ)
    (hC : IsOpen C) {x : E} (hx : x ∈ C) : DifferentiableAt ℝ Φ x :=
  (h.contDiffOn.differentiableOn_one).differentiableAt (hC.mem_nhds hx)

theorem continuousOn_fderiv {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ)
    (hC : IsOpen C) : ContinuousOn (fderiv ℝ Φ) C :=
  h.contDiffOn.continuousOn_fderiv_of_isOpen hC le_rfl

theorem neg {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ) :
    IsStronglySmoothOn C σ (-Φ) := by
  refine isStronglySmoothOn_def C σ (-Φ) |>.mpr ⟨h.nonneg, h.contDiffOn.neg, fun x hx y hy ↦ ?_⟩
  rw [fderiv_neg, fderiv_neg, neg_sub_neg, norm_sub_rev]
  exact h.lipschitz_fderiv hx hy

/-- **Upper gradient inequality**: on an open convex set `C`, a `σ`-strongly smooth function
satisfies `Φ y - Φ x ≤ fderiv ℝ Φ x (y - x) + (σ / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem sub_le_fderiv_add {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ)
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Φ y - Φ x ≤ fderiv ℝ Φ x (y - x) + (σ / 2) * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦
    hC_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_sub : ∀ t : ℝ, γ t - x = t • (y - x) := fun t ↦ by
    simp only [γ]; module
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    simp only [γ]; module
  let φ : ℝ → ℝ := fun t ↦ Φ (γ t)
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ Φ (γ t) (y - x)
  have hφ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact (h.differentiableAt hC_open (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hγ_cont : Continuous γ := by fun_prop
  have hφ'_cont : ContinuousOn φ' (Icc 0 1) := by
    have hfd_cont : ContinuousOn (fun t ↦ fderiv ℝ Φ (γ t)) (Icc 0 1) :=
      (h.continuousOn_fderiv hC_open).comp hγ_cont.continuousOn hγ_mem
    exact (ContinuousLinearMap.apply ℝ ℝ (y - x)).continuous.comp_continuousOn hfd_cont
  have hint : IntervalIntegrable φ' volume 0 1 :=
    hφ'_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : Φ y - Φ x = ∫ t in (0 : ℝ)..1, φ' t := by
    have h1 : φ 1 = Φ y := by simp [φ, γ]
    have h0 : φ 0 = Φ x := by simp [φ, γ]
    rw [← h1, ← h0]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hφ_deriv hint).symm
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ fderiv ℝ Φ x (y - x) + σ * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hdiff : φ' t - fderiv ℝ Φ x (y - x) = (fderiv ℝ Φ (γ t) - fderiv ℝ Φ x) (y - x) := by
      simp [φ']
    have hnorm : (fderiv ℝ Φ (γ t) - fderiv ℝ Φ x) (y - x) ≤
        ‖fderiv ℝ Φ (γ t) - fderiv ℝ Φ x‖ * ‖y - x‖ :=
      (le_abs_self _).trans ((fderiv ℝ Φ (γ t) - fderiv ℝ Φ x).le_opNorm (y - x))
    have hlip := h.lipschitz_fderiv (hγ_mem t ht) hx
    rw [hγ_sub t, norm_smul, Real.norm_of_nonneg ht.1] at hlip
    nlinarith [norm_nonneg (y - x)]
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ Φ x (y - x) + σ * ‖y - x‖ ^ 2 * t) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hint_le := intervalIntegral.integral_mono_on zero_le_one hint hint_rhs hbound
  have hrhs_val : ∫ t in (0 : ℝ)..1, (fderiv ℝ Φ x (y - x) + σ * ‖y - x‖ ^ 2 * t) =
      fderiv ℝ Φ x (y - x) + (σ / 2) * ‖y - x‖ ^ 2 := by
    have hprim : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ x (y - x) * s + (σ / 2) * ‖y - x‖ ^ 2 * s ^ 2)
          (fderiv ℝ Φ x (y - x) + σ * ‖y - x‖ ^ 2 * t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ x (y - x) * s) (fderiv ℝ Φ x (y - x)) t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul (fderiv ℝ Φ x (y - x))
      have h2 : HasDerivAt (fun s : ℝ ↦ (σ / 2) * ‖y - x‖ ^ 2 * s ^ 2)
          (σ * ‖y - x‖ ^ 2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_mul ((σ / 2) * ‖y - x‖ ^ 2) using 1
        ring
      exact h1.add h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_rhs]
    ring
  linarith

/-- Gâteaux-derivative form of the upper gradient inequality on an open convex set `C`. -/
theorem sub_le_gateauxDeriv_add {C : Set E} {σ : ℝ} {Φ : E → ℝ} (h : IsStronglySmoothOn C σ Φ)
    (hC_open : IsOpen C) (hC_conv : Convex ℝ C) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ x (y - x) + (σ / 2) * ‖y - x‖ ^ 2 := by
  rw [(h.differentiableAt hC_open hx).gateauxDeriv_eq_fderiv]
  exact h.sub_le_fderiv_add hC_open hC_conv hx hy

/-- **Bregman upper bound** on any open convex set `C`:
`Φ y - Φ x - _root_.gateauxDeriv ℝ Φ x (y - x) ≤ (σ / 2) * ‖y - x‖ ^ 2`. -/
theorem bregman_le_half_mul_norm_sq {C : Set E} {σ : ℝ} {Φ : E → ℝ}
    (h : IsStronglySmoothOn C σ Φ) (hC_open : IsOpen C) (hC_conv : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    Φ y - Φ x - _root_.gateauxDeriv ℝ Φ x (y - x) ≤ (σ / 2) * ‖y - x‖ ^ 2 := by
  linarith [h.sub_le_gateauxDeriv_add hC_open hC_conv hx hy]

end IsStronglySmoothOn

section VectorSmooth

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]

/-- **Vector-valued quadratic smoothness**: `C` is convex, `Φ` is Gâteaux differentiable on `C`,
and `Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ x (y - x) + ((1 / 2) * ‖y - x‖ ^ 2) • s` for all
`x, y ∈ C`. -/
def IsVectorSmoothOn (C : Set E) (s : F) (Φ : E → F) : Prop :=
  Convex ℝ C ∧ GateauxDifferentiableOn Φ C ∧
    ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
      Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ x (y - x) + ((1 / 2) * ‖y - x‖ ^ 2) • s

theorem isVectorSmoothOn_def (C : Set E) (s : F) (Φ : E → F) :
    IsVectorSmoothOn C s Φ ↔ Convex ℝ C ∧ GateauxDifferentiableOn Φ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
        Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ x (y - x) + ((1 / 2) * ‖y - x‖ ^ 2) • s := by
  rw [IsVectorSmoothOn]

@[simp, grind =]
theorem isVectorSmoothOn_iff {C : Set E} {s : F} {Φ : E → F} :
    IsVectorSmoothOn C s Φ ↔ Convex ℝ C ∧ GateauxDifferentiableOn Φ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C →
        Φ y - Φ x ≤ _root_.gateauxDeriv ℝ Φ x (y - x) + ((1 / 2) * ‖y - x‖ ^ 2) • s :=
  isVectorSmoothOn_def C s Φ

end VectorSmooth

/-- Every `σ`-strongly smooth scalar function on an open convex set `C` satisfies
`IsVectorSmoothOn C σ Φ`. -/
theorem IsStronglySmoothOn.isVectorSmoothOn {C : Set E} {σ : ℝ} {Φ : E → ℝ}
    (h : IsStronglySmoothOn C σ Φ) (hC_open : IsOpen C) (hC_conv : Convex ℝ C) :
    IsVectorSmoothOn C σ Φ := by
  refine isVectorSmoothOn_def C σ Φ |>.mpr ⟨hC_conv, ?_, fun x hx y hy ↦ ?_⟩
  · exact gateauxDifferentiableOn_of_differentiableOn h.contDiffOn.differentiableOn_one hC_open
  · have hle := h.sub_le_gateauxDeriv_add hC_open hC_conv hx hy
    have hsm : ((1 / 2) * ‖y - x‖ ^ 2) • σ = (σ / 2) * ‖y - x‖ ^ 2 := by
      rw [smul_eq_mul]; ring
    rwa [hsm]

end Normed

section HilbertSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On any subset `C` of a real Hilbert space, `IsStronglySmoothOn C σ Φ` holds iff `0 ≤ σ`,
`ContDiffOn ℝ 1 Φ C`, and `gradient Φ` is `σ`-Lipschitz on `C`. -/
theorem isStronglySmoothOn_iff_gradient_lipschitz {C : Set E} {σ : ℝ} {Φ : E → ℝ} :
    IsStronglySmoothOn C σ Φ ↔ 0 ≤ σ ∧ ContDiffOn ℝ 1 Φ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ‖gradient Φ x - gradient Φ y‖ ≤ σ * ‖x - y‖ := by
  rw [isStronglySmoothOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hnorm (x y : E) : ‖gradient Φ x - gradient Φ y‖ = ‖fderiv ℝ Φ x - fderiv ℝ Φ y‖ := by
    simp only [gradient, ← map_sub, LinearIsometryEquiv.norm_map]
  simp_rw [hnorm]

/-- Non-vacuity witness for `IsStronglySmoothOn`, `IsVectorSmoothOn`, and global convex smoothness:
for any `N : ℕ`, on `Set.univ ⊆ EuclideanSpace ℝ (Fin N)`, `Φ x = (1 / 2) * ‖x‖ ^ 2` is convex,
`1`-strongly smooth, and `1`-vector-smooth. -/
theorem half_norm_sq_smooth_witness {N : ℕ} :
    let C : Set (EuclideanSpace ℝ (Fin N)) := Set.univ
    let Φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    IsOpen C ∧ Convex ℝ C ∧ (0 : ℝ) < 1 ∧ ConvexOn ℝ C Φ ∧
      IsStronglySmoothOn C 1 Φ ∧ IsVectorSmoothOn C 1 Φ := by
  intro C Φ
  have hΦ_diff : ∀ z : EuclideanSpace ℝ (Fin N), HasFDerivAt Φ (innerSL ℝ z) z := fun z ↦ by
    have hq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (1 / 2 : ℝ)
    refine hq.congr_fderiv ?_
    ext v
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    ring
  have hΦ_smooth : IsStronglySmoothOn C 1 Φ := by
    refine isStronglySmoothOn_def C 1 Φ |>.mpr ⟨by positivity, ?_, fun x _ y _ ↦ ?_⟩
    · exact (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
    · rw [(hΦ_diff x).fderiv, (hΦ_diff y).fderiv]
      have hsub : innerSL ℝ x - innerSL ℝ y = innerSL ℝ (x - y) := by
        ext v; simp
      rw [hsub]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simpa only [one_mul, innerSL_apply_apply, Real.norm_eq_abs] using
        abs_real_inner_le_norm (x - y) v
  have hΦ_conv : ConvexOn ℝ C Φ := by
    have hsc : StrongConvexOn C 1 Φ := strongConvexOn_iff_convex.mpr <| by
      have hzero : (fun x : EuclideanSpace ℝ (Fin N) ↦ Φ x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; simp only [Φ]; ring
      rw [hzero]
      exact convexOn_const 0 convex_univ
    exact hsc.convexOn (fun r ↦ by positivity)
  exact ⟨isOpen_univ, convex_univ, by positivity, hΦ_conv, hΦ_smooth,
    hΦ_smooth.isVectorSmoothOn isOpen_univ convex_univ⟩

end HilbertSmooth

end StronglySmooth

/-! ### 4. Lemma 2, literal-statement counterexamples, and sharp global repair -/

section Lemma2

/-- **Missing-exponent failure in the gradient-difference Bregman lower bound**: on
`C = Set.univ ⊆ EuclideanSpace ℝ (Fin 1)` with `σ = 1 > 0` and `Φ x = (1 / 2) * ‖x‖ ^ 2`, `Φ` is
convex and `1`-strongly smooth, yet the linear-norm lower bound
`(1 / (2 * σ)) * ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ Φ y - Φ x - fderiv ℝ Φ x (y - x)`
fails at `x = 0` and `y = EuclideanSpace.single 0 (1 / 2)`. -/
theorem not_lemma2_lhs_unrepaired_missing_sq :
    let C : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let σ : ℝ := 1
    let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    IsOpen C ∧ Convex ℝ C ∧ 0 < σ ∧ ConvexOn ℝ C Φ ∧ IsStronglySmoothOn C σ Φ ∧
      ∃ x ∈ C, ∃ y ∈ C,
        ¬ ((1 / (2 * σ)) * ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ≤ Φ y - Φ x - fderiv ℝ Φ x (y - x)) := by
  intro C σ Φ
  have hΦ_diff : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt Φ (innerSL ℝ z) z := fun z ↦ by
    have hq := (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_smul (1 / 2 : ℝ)
    refine hq.congr_fderiv ?_
    ext v
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, innerSL_apply_apply]
    ring
  have hΦ_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1), fderiv ℝ Φ z = innerSL ℝ z :=
    fun z ↦ (hΦ_diff z).fderiv
  have hΦ_smooth : IsStronglySmoothOn C σ Φ := by
    refine isStronglySmoothOn_def C σ Φ |>.mpr ⟨by positivity, ?_, fun x _ y _ ↦ ?_⟩
    · exact (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
    · rw [hΦ_fderiv x, hΦ_fderiv y]
      have hsub : innerSL ℝ x - innerSL ℝ y = innerSL ℝ (x - y) := by
        ext v; simp
      rw [hsub]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      simpa only [σ, one_mul, innerSL_apply_apply, Real.norm_eq_abs] using
        abs_real_inner_le_norm (x - y) v
  have hΦ_conv : ConvexOn ℝ C Φ := by
    have hsc : StrongConvexOn C 1 Φ := strongConvexOn_iff_convex.mpr <| by
      have hzero : (fun x : EuclideanSpace ℝ (Fin 1) ↦ Φ x - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; simp only [Φ]; ring
      rw [hzero]
      exact convexOn_const 0 convex_univ
    exact hsc.convexOn (fun r ↦ by positivity)
  refine ⟨isOpen_univ, convex_univ, by positivity, hΦ_conv, hΦ_smooth,
    0, mem_univ _, EuclideanSpace.single 0 (1 / 2 : ℝ), mem_univ _, ?_⟩
  set y : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hy_norm : ‖y‖ = 1 / 2 := by
    simp [y, PiLp.norm_single]
  have hnorm_op : ‖fderiv ℝ Φ y - fderiv ℝ Φ 0‖ = 1 / 2 := by
    rw [hΦ_fderiv y, hΦ_fderiv 0, map_zero, sub_zero]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      simpa only [innerSL_apply_apply, hy_norm, Real.norm_eq_abs] using abs_real_inner_le_norm y v
    · have hle := (innerSL ℝ y).le_opNorm (EuclideanSpace.single 0 (1 : ℝ))
      have he : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by
        simp [PiLp.norm_single]
      have hin : ⟪y, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ = 1 / 2 := by
        simp [y, PiLp.inner_apply]
      rw [he, mul_one, innerSL_apply_apply, hin, Real.norm_of_nonneg (by norm_num)] at hle
      exact hle
  rw [hnorm_op, hΦ_fderiv 0, map_zero, zero_apply]
  simp only [Φ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero, hy_norm]
  norm_num [σ]

private lemma opNorm_le_of_symmetric_quad_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H →L[ℝ] H} {σ : ℝ} (hσ : 0 ≤ σ)
    (hsym : (T : H →ₗ[ℝ] H).IsSymmetric)
    (hquad : ∀ v : H, 0 ≤ ⟪T v, v⟫_ℝ ∧ ⟪T v, v⟫_ℝ ≤ σ * ‖v‖ ^ 2) :
    ‖T‖ ≤ σ := by
  refine ContinuousLinearMap.opNorm_le_bound _ hσ fun v ↦ ?_
  rcases eq_or_ne (T v) 0 with h0 | hne
  · rw [h0, norm_zero]; positivity
  · set u : H := T v
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hne
    have hA_nonneg : 0 ≤ ⟪T u, u⟫_ℝ := (hquad u).1
    have hdisc : ∀ t : ℝ, 0 ≤ ⟪T u, u⟫_ℝ * t ^ 2 + 2 * ‖u‖ ^ 2 * t + ⟪T v, v⟫_ℝ := fun t ↦ by
      have ht := (hquad (v + t • u)).1
      rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, show ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ from hsym u v] at ht
      have hvu : ⟪T v, u⟫_ℝ = ‖u‖ ^ 2 := by simp [u]
      have huv : ⟪u, T v⟫_ℝ = ‖u‖ ^ 2 := by simp [u]
      have heq : ⟪T v, v⟫_ℝ + t * ⟪T v, u⟫_ℝ + (t * ⟪u, T v⟫_ℝ + t * (t * ⟪T u, u⟫_ℝ)) =
          ⟪T u, u⟫_ℝ * t ^ 2 + 2 * ‖u‖ ^ 2 * t + ⟪T v, v⟫_ℝ := by
        rw [huv]; ring
      linarith [ht, heq]
    have hcs : ‖u‖ ^ 4 ≤ ⟪T v, v⟫_ℝ * ⟪T u, u⟫_ℝ := by
      rcases eq_or_lt_of_le hA_nonneg with hA0 | hA_pos
      · exfalso
        have hu_sq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_pos
        have hval := hdisc (-(⟪T v, v⟫_ℝ + 1) / (2 * ‖u‖ ^ 2))
        rw [← hA0, zero_mul, zero_add] at hval
        have hsimp : 2 * ‖u‖ ^ 2 * (-(⟪T v, v⟫_ℝ + 1) / (2 * ‖u‖ ^ 2)) + ⟪T v, v⟫_ℝ = -1 := by
          field_simp [hu_sq_pos.ne']; ring
        linarith
      · have hval := hdisc (-‖u‖ ^ 2 / ⟪T u, u⟫_ℝ)
        have hmul := mul_le_mul_of_nonneg_left hval hA_pos.le
        have hsimp : ⟪T u, u⟫_ℝ * (⟪T u, u⟫_ℝ * (-‖u‖ ^ 2 / ⟪T u, u⟫_ℝ) ^ 2 +
            2 * ‖u‖ ^ 2 * (-‖u‖ ^ 2 / ⟪T u, u⟫_ℝ) + ⟪T v, v⟫_ℝ) =
            ⟪T v, v⟫_ℝ * ⟪T u, u⟫_ℝ - ‖u‖ ^ 4 := by
          field_simp [hA_pos.ne']; ring
        linarith
    have h1 := (hquad v).2
    have h2 := (hquad u).2
    have hpow : ‖u‖ ^ 4 ≤ (σ * ‖v‖ ^ 2) * (σ * ‖u‖ ^ 2) :=
      hcs.trans (mul_le_mul h1 h2 hA_nonneg (by positivity))
    have hsq : ‖u‖ ^ 2 ≤ (σ * ‖v‖) ^ 2 := by
      have hfac : ‖u‖ ^ 2 * ‖u‖ ^ 2 ≤ (σ * ‖v‖) ^ 2 * ‖u‖ ^ 2 := by
        calc ‖u‖ ^ 2 * ‖u‖ ^ 2 = ‖u‖ ^ 4 := by ring
          _ ≤ (σ * ‖v‖ ^ 2) * (σ * ‖u‖ ^ 2) := hpow
          _ = (σ * ‖v‖) ^ 2 * ‖u‖ ^ 2 := by ring
      exact le_of_mul_le_mul_right hfac (sq_pos_of_pos hu_pos)
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

private noncomputable def droriSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | -(1 / 500 : ℝ) < z 0 ∧ z 0 < (11 / 20 : ℝ) ∧ |z 1| < (1 / 500 : ℝ)}

private noncomputable def droriPhi (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 12 : ℝ) * (z 0) ^ 4 + (2 / 5 : ℝ) * (z 0) ^ 2 * z 1 +
    (1 / 2 : ℝ) * (1 - (z 0) ^ 2) * (z 1) ^ 2 + (1 / 400 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2)

private noncomputable def droriGrad (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 3 : ℝ) * (z 0) ^ 3 + (4 / 5 : ℝ) * z 0 * z 1 - z 0 * (z 1) ^ 2 +
      (1 / 200 : ℝ) * z 0,
    (2 / 5 : ℝ) * (z 0) ^ 2 + (1 - (z 0) ^ 2) * z 1 + (1 / 200 : ℝ) * z 1]

private noncomputable def droriHess (z : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ((z 0) ^ 2 + (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + (1 / 200 : ℝ)) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ))) +
    ((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ))) +
    (1 - (z 0) ^ 2 + (1 / 200 : ℝ)) •
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single 1 (1 : ℝ)))

private lemma isOpen_droriSet : IsOpen droriSet := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have heq : droriSet = (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ⁻¹' Ioo (-(1 / 500)) (11 / 20) ∩
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) ⁻¹' Set.Iio (1 / 500) := by
    ext z; simp [droriSet, Set.mem_Iio, and_assoc]
  rw [heq]
  exact (isOpen_Ioo.preimage h0).inter (isOpen_Iio.preimage h1.abs)

private lemma convex_droriSet : Convex ℝ droriSet := by
  intro u hu v hv s t hs ht hst
  simp only [droriSet, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · obtain rfl : t = 1 := by linarith
      simpa using hv.1
    · have h1 : s * (-(1 / 500 : ℝ)) < s * u 0 := mul_lt_mul_of_pos_left hu.1 hs_pos
      have h2 : t * (-(1 / 500 : ℝ)) ≤ t * v 0 := mul_le_mul_of_nonneg_left hv.1.le ht
      have h3 : (s + t) * (-(1 / 500 : ℝ)) = -(1 / 500 : ℝ) := by rw [hst, one_mul]
      linarith
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · obtain rfl : t = 1 := by linarith
      simpa using hv.2.1
    · have h1 : s * u 0 < s * (11 / 20 : ℝ) := mul_lt_mul_of_pos_left hu.2.1 hs_pos
      have h2 : t * v 0 ≤ t * (11 / 20 : ℝ) := mul_le_mul_of_nonneg_left hv.2.1.le ht
      have h3 : (s + t) * (11 / 20 : ℝ) = (11 / 20 : ℝ) := by rw [hst, one_mul]
      linarith
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · obtain rfl : t = 1 := by linarith
      simpa using hv.2.2
    · have htri : |s * u 1 + t * v 1| ≤ s * |u 1| + t * |v 1| := by
        calc |s * u 1 + t * v 1| ≤ |s * u 1| + |t * v 1| := abs_add_le _ _
          _ = s * |u 1| + t * |v 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      have h1 : s * |u 1| < s * (1 / 500 : ℝ) := mul_lt_mul_of_pos_left hu.2.2 hs_pos
      have h2 : t * |v 1| ≤ t * (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left hv.2.2.le ht
      have h3 : (s + t) * (1 / 500 : ℝ) = (1 / 500 : ℝ) := by rw [hst, one_mul]
      linarith

private lemma hasGradientAt_droriPhi (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt droriPhi (droriGrad z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hder :=
    ((((hp0.pow 4).const_mul (1 / 12 : ℝ)).add
      ((((hp0.pow 2).const_mul (2 / 5 : ℝ)).mul hp1))).add
      ((((hasFDerivAt_const (1 : ℝ) z).sub (hp0.pow 2)).const_mul (1 / 2 : ℝ)).mul
        (hp1.pow 2))).add
      (((hp0.pow 2).add (hp1.pow 2)).const_mul (1 / 400 : ℝ))
  refine hder.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, sub_apply, zero_apply,
    EuclideanSpace.coe_proj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_two, droriGrad, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
    Pi.sub_apply]
  ring

private lemma contDiff_droriPhi : ContDiff ℝ 2 droriPhi := by
  have hp0 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have ht1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 12 : ℝ) * (w 0) ^ 4) :=
    contDiff_const.mul (hp0.pow 4)
  have ht2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ (2 / 5 : ℝ) * (w 0) ^ 2 * w 1) :=
    (contDiff_const.mul (hp0.pow 2)).mul hp1
  have ht3 : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (1 - (w 0) ^ 2) * (w 1) ^ 2) :=
    (contDiff_const.mul (contDiff_const.sub (hp0.pow 2))).mul (hp1.pow 2)
  have ht4 : ContDiff ℝ 2
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ (1 / 400 : ℝ) * ((w 0) ^ 2 + (w 1) ^ 2)) :=
    contDiff_const.mul ((hp0.pow 2).add (hp1.pow 2))
  exact ((ht1.add ht2).add ht3).add ht4

private lemma hasFDerivAt_gradient_droriPhi (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (gradient droriPhi) (droriHess z) z := by
  rw [gradient_eq hasGradientAt_droriPhi]
  have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hg0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ droriGrad w 0)
      (((z 0) ^ 2 + (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + (1 / 200 : ℝ)) •
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        ((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) •
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := by
    have hd := ((((hp0.pow 3).const_mul (1 / 3 : ℝ)).add
      ((hp0.const_mul (4 / 5 : ℝ)).mul hp1)).sub (hp0.mul (hp1.pow 2))).add
      (hp0.const_mul (1 / 200 : ℝ))
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  have hg1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ droriGrad w 1)
      (((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        (1 - (z 0) ^ 2 + (1 / 200 : ℝ)) • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) z := by
    have hd := (((hp0.pow 2).const_mul (2 / 5 : ℝ)).add
      (((hasFDerivAt_const (1 : ℝ) z).sub (hp0.pow 2)).mul hp1)).add
      (hp1.const_mul (1 / 200 : ℝ))
    refine hd.congr_fderiv ?_
    ext v
    simp only [add_apply, sub_apply, smul_apply, zero_apply, EuclideanSpace.coe_proj,
      Pi.sub_apply, smul_eq_mul]
    ring
  have hcomb : droriGrad = fun w ↦ droriGrad w 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      droriGrad w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext w i
    fin_cases i <;> simp [droriGrad]
  rw [hcomb]
  refine ((hg0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    (hg1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))).congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [droriHess, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

private lemma droriHess_quad_bounds {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ droriSet)
    (v : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ ⟪droriHess z v, v⟫_ℝ ∧ ⟪droriHess z v, v⟫_ℝ ≤ (101 / 100 : ℝ) * ‖v‖ ^ 2 := by
  have hx_bd : (z 0) ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by
    have h1 : -(11 / 20 : ℝ) ≤ z 0 := by linarith [hz.1]
    have h2 : z 0 ≤ 11 / 20 := hz.2.1.le
    nlinarith
  have hy1 : -(1 / 500 : ℝ) ≤ z 1 ∧ z 1 ≤ 1 / 500 := abs_le.mp hz.2.2.le
  have hin : ⟪droriHess z v, v⟫_ℝ =
      ((z 0) ^ 2 + (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) * (v 0) ^ 2 +
        2 * ((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) * (v 0 * v 1) +
        (1 - (z 0) ^ 2 + 1 / 200) * (v 1) ^ 2 := by
    simp only [droriHess, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single]
    simp
    ring
  have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hcoeff_off : ((4 / 5 : ℝ) - 2 * z 1) ^ 2 ≤ (4 / 5 + 2 / 500 : ℝ) ^ 2 := by
    have h1 : -(4 / 5 + 2 / 500 : ℝ) ≤ 4 / 5 - 2 * z 1 := by linarith [hy1.1, hy1.2]
    have h2 : (4 / 5 : ℝ) - 2 * z 1 ≤ 4 / 5 + 2 / 500 := by linarith [hy1.1, hy1.2]
    nlinarith
  have hpos_eps : 0 ≤ (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200 := by
    have h1 : -(4 / 5 * (1 / 500 : ℝ)) ≤ 4 / 5 * z 1 := by linarith [hy1.1]
    have hy_sq : (z 1) ^ 2 ≤ (1 / 500 : ℝ) ^ 2 := by nlinarith [hy1.1, hy1.2]
    linarith
  have hf1 : ((4 / 5 : ℝ) - 2 * z 1) ^ 2 ≤ 1 - (z 0) ^ 2 + 1 / 200 := by
    have hnum : (4 / 5 + 2 / 500 : ℝ) ^ 2 + (11 / 20) ^ 2 ≤ 1 + 1 / 200 := by norm_num
    linarith
  have hlo : 0 ≤ ⟪droriHess z v, v⟫_ℝ := by
    have hquad_lo :
        ((z 0) ^ 2 + (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) * (v 0) ^ 2 +
          2 * ((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) * (v 0 * v 1) +
          (1 - (z 0) ^ 2 + 1 / 200) * (v 1) ^ 2 =
        ((4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) * (v 0) ^ 2 +
          ((1 - (z 0) ^ 2 + 1 / 200) - (4 / 5 - 2 * z 1) ^ 2) * (v 1) ^ 2 +
          (z 0 * v 0 + (4 / 5 - 2 * z 1) * v 1) ^ 2 := by ring
    rw [hin, hquad_lo]
    have t1 := mul_nonneg hpos_eps (sq_nonneg (v 0))
    have t2 := mul_nonneg (sub_nonneg.mpr hf1) (sq_nonneg (v 1))
    have t3 := sq_nonneg (z 0 * v 0 + (4 / 5 - 2 * z 1) * v 1)
    linarith
  have hu1 : 0 ≤ (101 / 100 : ℝ) - ((4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) - 1 := by
    have h1 : (4 / 5 : ℝ) * z 1 ≤ 4 / 5 * (1 / 500) := by linarith [hy1.2]
    nlinarith [sq_nonneg (z 1)]
  have hu3 : 0 ≤ 1 - (z 0) ^ 2 - ((4 / 5 : ℝ) - 2 * z 1) ^ 2 := by
    have hnum : (4 / 5 + 2 / 500 : ℝ) ^ 2 + (11 / 20) ^ 2 ≤ 1 := by norm_num
    linarith
  have hhi : ⟪droriHess z v, v⟫_ℝ ≤ (101 / 100 : ℝ) * ‖v‖ ^ 2 := by
    have hquad_hi :
        (101 / 100 : ℝ) * ((v 0) ^ 2 + (v 1) ^ 2) -
          (((z 0) ^ 2 + (4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) * (v 0) ^ 2 +
            2 * ((4 / 5 : ℝ) * z 0 - 2 * z 0 * z 1) * (v 0 * v 1) +
            (1 - (z 0) ^ 2 + 1 / 200) * (v 1) ^ 2) =
        ((101 / 100 : ℝ) - ((4 / 5 : ℝ) * z 1 - (z 1) ^ 2 + 1 / 200) - 1) * (v 0) ^ 2 +
          ((101 / 100 : ℝ) - 1 - 1 / 200) * (v 1) ^ 2 +
          ((1 - (z 0) ^ 2 - (4 / 5 - 2 * z 1) ^ 2) * (v 0) ^ 2 +
            ((4 / 5 - 2 * z 1) * v 0 - z 0 * v 1) ^ 2) := by ring
    rw [hin, hv_sq]
    have t1 := mul_nonneg hu1 (sq_nonneg (v 0))
    have t2 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 101 / 100 - 1 - 1 / 200) (sq_nonneg (v 1))
    have t3 := mul_nonneg hu3 (sq_nonneg (v 0))
    have t4 := sq_nonneg ((4 / 5 - 2 * z 1) * v 0 - z 0 * v 1)
    linarith
  exact ⟨hlo, hhi⟩

/-- **Failure of cocoercivity on proper open convex subsets of `ℝ²` (Drori's phenomenon)**: even
with the squared gradient norm and `σ > 0`, cocoercivity fails on the open rectangle
`C = {z : EuclideanSpace ℝ (Fin 2) | -1/500 < z 0 ∧ z 0 < 11/20 ∧ |z 1| < 1/500}` for the
explicit smooth convex polynomial
`Φ(x₁, x₂) = (1/12) x₁⁴ + (2/5) x₁² x₂ + (1/2) (1 - x₁²) x₂² + (1/400) (x₁² + x₂²)`
with `σ = 101 / 100`. -/
theorem not_lemma2_cocoercive_on_proper_open_convex :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 2))) (σ : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen C ∧ Convex ℝ C ∧ 0 < σ ∧ ConvexOn ℝ C Φ ∧ IsStronglySmoothOn C σ Φ ∧
      ∃ x ∈ C, ∃ y ∈ C,
        ¬ ((1 / (2 * σ)) * ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ^ 2 ≤
          Φ y - Φ x - fderiv ℝ Φ x (y - x)) := by
  have hΦ_conv : ConvexOn ℝ droriSet droriPhi :=
    TauCeti.convexOn_of_hasFDerivAt_gradient convex_droriSet isOpen_droriSet
      (fun z _ ↦ (hasGradientAt_droriPhi z).differentiableAt)
      (fun z _ ↦ hasFDerivAt_gradient_droriPhi z) fun z hz v ↦ (droriHess_quad_bounds hz v).1
  have hΦ_smooth : IsStronglySmoothOn droriSet (101 / 100) droriPhi := by
    refine isStronglySmoothOn_iff_gradient_lipschitz.mpr
      ⟨by norm_num, contDiff_droriPhi.contDiffOn.of_le (by norm_num), fun x hx y hy ↦ ?_⟩
    exact convex_droriSet.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ ↦ (hasFDerivAt_gradient_droriPhi z).hasFDerivWithinAt) (fun z hz ↦
        opNorm_le_of_symmetric_quad_bounds (by norm_num)
          (TauCeti.isSymmetric_of_hasFDerivAt_gradient
            (Eventually.of_forall fun w ↦ (hasGradientAt_droriPhi w).differentiableAt)
            (hasFDerivAt_gradient_droriPhi z))
          (droriHess_quad_bounds hz)) hy hx
  let y : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 / 2 : ℝ) else 0)
  have hy0 : y 0 = 1 / 2 := rfl
  have hy1 : y 1 = 0 := by simp [y]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ droriSet := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.zero_apply]; norm_num
    · simp only [PiLp.zero_apply]; norm_num
    · simp only [PiLp.zero_apply]; norm_num
  have hy_mem : y ∈ droriSet := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hy0]; norm_num
    · rw [hy0]; norm_num
    · rw [hy1]; norm_num
  refine ⟨droriSet, 101 / 100, droriPhi, isOpen_droriSet, convex_droriSet, by norm_num,
    hΦ_conv, hΦ_smooth, 0, h0_mem, y, hy_mem, ?_⟩
  have hgrad0 : fderiv ℝ droriPhi 0 = InnerProductSpace.toDual ℝ _ (droriGrad 0) :=
    (hasGradientAt_droriPhi 0).hasFDerivAt.fderiv
  have hgrad1 : fderiv ℝ droriPhi y = InnerProductSpace.toDual ℝ _ (droriGrad y) :=
    (hasGradientAt_droriPhi y).hasFDerivAt.fderiv
  have hg0_zero : droriGrad 0 = 0 := by
    ext i; fin_cases i <;> simp [droriGrad]
  rw [hgrad0, hgrad1, hg0_zero, map_zero, sub_zero, zero_apply]
  have hnorm_op :
      ‖InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (droriGrad y)‖ = ‖droriGrad y‖ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).norm_map _
  rw [hnorm_op]
  have hgsq : ‖droriGrad y‖ ^ 2 =
      ((1 / 3 : ℝ) * (1 / 2) ^ 3 + (1 / 200 : ℝ) * (1 / 2)) ^ 2 +
        ((2 / 5 : ℝ) * (1 / 2) ^ 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [droriGrad, hy0, hy1, Real.norm_eq_abs, sq_abs]
  have hΦ0 : droriPhi 0 = 0 := by simp [droriPhi]
  have hΦ1 : droriPhi y = (1 / 12 : ℝ) * (1 / 2) ^ 4 + (1 / 400 : ℝ) * (1 / 2) ^ 2 := by
    simp [droriPhi, hy0, hy1]
  rw [hgsq, hΦ0, hΦ1]
  norm_num

/-- **Global two-sided Baillon–Haddad / smoothness sandwich**: on `C = Set.univ` in any real normed
space `E`, if `0 < σ`, `ConvexOn ℝ Set.univ Φ`, and `IsStronglySmoothOn Set.univ σ Φ`, then for all
`x y : E`:
`(1 / (2 * σ)) * ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ^ 2 ≤ Φ y - Φ x - fderiv ℝ Φ x (y - x)` and
`Φ y - Φ x - fderiv ℝ Φ x (y - x) ≤ (σ / 2) * ‖y - x‖ ^ 2`. -/
theorem cocoercive_and_smooth_sandwich_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ} {Φ : E → ℝ} (hσ : 0 < σ) (hconv : ConvexOn ℝ Set.univ Φ)
    (hsmooth : IsStronglySmoothOn Set.univ σ Φ) (x y : E) :
    (1 / (2 * σ)) * ‖fderiv ℝ Φ y - fderiv ℝ Φ x‖ ^ 2 ≤
        Φ y - Φ x - fderiv ℝ Φ x (y - x) ∧
      Φ y - Φ x - fderiv ℝ Φ x (y - x) ≤ (σ / 2) * ‖y - x‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · set D : E →L[ℝ] ℝ := fderiv ℝ Φ y - fderiv ℝ Φ x
    have hD_le : ∀ v : E, ‖v‖ ≤ 1 →
        (‖D‖ / σ) * |D v| ≤ Φ y - Φ x - fderiv ℝ Φ x (y - x) + (σ / 2) * (‖D‖ / σ) ^ 2 := by
      intro v hv
      have hsign : ∀ w : E, ‖w‖ ≤ 1 →
          (‖D‖ / σ) * D w ≤ Φ y - Φ x - fderiv ℝ Φ x (y - x) + (σ / 2) * (‖D‖ / σ) ^ 2 := by
        intro w hw
        set t : ℝ := ‖D‖ / σ; set z : E := y - t • w
        have ht_nonneg : 0 ≤ t := div_nonneg (norm_nonneg _) hσ.le
        have hconv_z : fderiv ℝ Φ x (z - x) ≤ Φ z - Φ x := by
          have hdx := (hsmooth.differentiableAt isOpen_univ (mem_univ x)).hasFDerivAt
          linarith [(strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
            (mem_univ x) (mem_univ z) hdx.hasFDerivWithinAt]
        have hsmooth_z : Φ z - Φ y ≤ fderiv ℝ Φ y (z - y) + (σ / 2) * ‖z - y‖ ^ 2 :=
          hsmooth.sub_le_fderiv_add isOpen_univ convex_univ (mem_univ y) (mem_univ z)
        have hzy : z - y = -(t • w) := by simp [z]
        have hzx : z - x = (y - x) + (z - y) := by abel
        have hnorm_zy : ‖z - y‖ ≤ t := by
          rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg ht_nonneg]
          exact mul_le_of_le_one_right ht_nonneg hw
        have hnorm_sq : ‖z - y‖ ^ 2 ≤ t ^ 2 := by nlinarith [norm_nonneg (z - y)]
        have hD_eval : t * D w = t * (fderiv ℝ Φ y w) - t * (fderiv ℝ Φ x w) := by
          dsimp only [D]; rw [sub_apply]; ring
        have hmap_sub : fderiv ℝ Φ x (z - x) = fderiv ℝ Φ x (y - x) - t * fderiv ℝ Φ x w := by
          rw [hzx, map_add, hzy, map_neg, map_smul, smul_eq_mul]; ring
        have hmap_zy : fderiv ℝ Φ y (z - y) = -(t * fderiv ℝ Φ y w) := by
          rw [hzy, map_neg, map_smul, smul_eq_mul]
        rw [hmap_sub] at hconv_z; rw [hmap_zy] at hsmooth_z
        have hquad_le : (σ / 2) * ‖z - y‖ ^ 2 ≤ (σ / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
        linarith
      rcases le_total 0 (D v) with hv_pos | hv_neg
      · rw [abs_of_nonneg hv_pos]; exact hsign v hv
      · rw [abs_of_nonpos hv_neg]
        simpa only [map_neg, mul_neg] using hsign (-v) (by simpa only [norm_neg] using hv)
    have hD_sq_bound : ‖D‖ ^ 2 ≤ 2 * σ * (Φ y - Φ x - fderiv ℝ Φ x (y - x)) := by
      by_cases hD0 : ‖D‖ = 0
      · rw [hD0]
        have hdx := (hsmooth.differentiableAt isOpen_univ (mem_univ x)).hasFDerivAt
        have hle := (strongConvexOn_zero.mpr hconv).add_add_le_of_hasFDerivWithinAt
          (mem_univ x) (mem_univ y) hdx.hasFDerivWithinAt
        nlinarith [hσ.le]
      · have hD_pos : 0 < ‖D‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hD0)
        set M : ℝ := (σ / ‖D‖) * (Φ y - Φ x - fderiv ℝ Φ x (y - x)) + (σ / 2) * (‖D‖ / σ)
        have hM_eq : (σ / ‖D‖) * (Φ y - Φ x - fderiv ℝ Φ x (y - x) +
            (σ / 2) * (‖D‖ / σ) ^ 2) = M := by
          dsimp only [M]; field_simp [hD_pos.ne', hσ.ne']
        have hM_nonneg : 0 ≤ M := by
          have h0 := hD_le 0 (by simp)
          simp only [map_zero, abs_zero, mul_zero] at h0
          have hmul := mul_le_mul_of_nonneg_left h0 (div_nonneg hσ.le hD_pos.le)
          linarith
        have hop : ‖D‖ ≤ M := by
          refine ContinuousLinearMap.opNorm_le_bound' D hM_nonneg fun w hw ↦ ?_
          have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
          have hu_norm : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
              inv_mul_cancel₀ hw_pos.ne']
          have hstep := hD_le (‖w‖⁻¹ • w) hu_norm
          rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)] at hstep
          have hscale : |D w| / ‖w‖ ≤ M := by
            have h1 := mul_le_mul_of_nonneg_left hstep (div_nonneg hσ.le hD_pos.le)
            have h2 : (σ / ‖D‖) * ((‖D‖ / σ) * (‖w‖⁻¹ * |D w|)) = |D w| / ‖w‖ := by
              field_simp [hD_pos.ne', hσ.ne', hw_pos.ne']
            linarith
          rw [Real.norm_eq_abs]; exact (div_le_iff₀ hw_pos).mp hscale
        have hmul := mul_le_mul_of_nonneg_left hop hD_pos.le
        have hM_mul : ‖D‖ * M = σ * (Φ y - Φ x - fderiv ℝ Φ x (y - x)) + (1 / 2) * ‖D‖ ^ 2 := by
          dsimp only [M]; field_simp [hD_pos.ne', hσ.ne']
        linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  · simpa only [(hsmooth.differentiableAt isOpen_univ (mem_univ x)).gateauxDeriv_eq_fderiv] using
      hsmooth.bregman_le_half_mul_norm_sq isOpen_univ convex_univ (mem_univ x) (mem_univ y)

end Lemma2

end Papers.arxiv_2104_11605
