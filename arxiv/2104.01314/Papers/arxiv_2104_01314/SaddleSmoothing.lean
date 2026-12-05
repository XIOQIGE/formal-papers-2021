module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "A Unified Convergence Rate
   Analysis of The Accelerated Smoothed Gap Reduction Algorithm", arXiv:2104.01314 (v2),
   https://arxiv.org/abs/2104.01314. Original paper copyright (c) 2021 Quoc Tran-Dinh, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.FenchelRockafellar
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.VariationalAnalysis.StrongConvexityDuality
public import Mathlib.Analysis.Convex.Intrinsic

import PaperLib.Optimization.Nonconvex.DirectionalStationarity
import PaperLib.Optimization.VariationalAnalysis.LegendreCoercivity
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Primal-Dual Saddle-Point Formulation, Strong Duality, Gap Function, and Nesterov Smoothing

Formalization of Sections 1–2 and Appendix 1 (Lemma 4) of Quoc Tran-Dinh,
*A Unified Convergence Rate Analysis of The Accelerated Smoothed Gap Reduction Algorithm*
(`arXiv:2104.01314v2`), on real inner product and Hilbert spaces `E` and `F`.

## Main declarations

* **Proper closed convex functional bridges**: `VariationalAnalysis.InGamma0` (canonical carrier),
  `Papers.arxiv_2104_01314.isProper_of_inGamma0`,
  `Papers.arxiv_2104_01314.convex_effDom_of_inGamma0`.
* **Primal, dual, saddle-point formulation & duality**:
  `Papers.arxiv_2104_01314.saddleLagrangian`, `Papers.arxiv_2104_01314.primalObj`,
  `Papers.arxiv_2104_01314.primalOptVal`, `Papers.arxiv_2104_01314.dualObj`,
  `Papers.arxiv_2104_01314.dualOptVal`, `Papers.arxiv_2104_01314.convex_epigraph_primalObj`,
  `Papers.arxiv_2104_01314.convex_epigraph_dualObj`,
  `Papers.arxiv_2104_01314.IsSaddlePoint`, weak duality, strong duality under a saddle point,
  KKT subdifferential characterization, and finite-dimensional Slater saddle-point existence
  (`Papers.arxiv_2104_01314.exists_isSaddlePoint_of_slater`).
* **Restricted gap function**: `Papers.arxiv_2104_01314.erealGapFunc`,
  `Papers.arxiv_2104_01314.gapFunc`, nonnegativity, upper-bound helpers
  (`Papers.arxiv_2104_01314.gapFunc_le_of_forall_le`,
  `Papers.arxiv_2104_01314.gapFunc_le_add_sup_norm_sq`), and vanishing at saddle points.
* **Nesterov proximal smoothing & envelope calculus**: `Papers.arxiv_2104_01314.smoothedFunc`,
  `Papers.arxiv_2104_01314.smoothedGrad`, `Papers.arxiv_2104_01314.smoothedPrimal`,
  `Papers.arxiv_2104_01314.smoothedLinearModel`, exact Moreau–Yosida bridge, smoothness
  (`HasFDerivAt`, `ConvexOn`, `HasLipschitzGrad`), two-point strong smoothness lower bound,
  envelope sandwich (`smoothedFunc_le_toReal`, `toReal_le_smoothedFunc_add`,
  `toReal_le_smoothedFunc_add_sSup`), boundary counterexample on `ℝ` using `TauCeti.negSqrtRay`,
  convexity and comparison in `β`, and linearized Lagrangian upper bound.
* **Basic smoothing inequalities & Lipschitz–strong-convexity bridges**: both parts of Lemma 1,
  conjugate finiteness under strong convexity, uniform subgradient norm bound under Lipschitz
  continuity, and `Papers.arxiv_2104_01314.toReal_primalObj_le_smoothedPrimal_add`.

## Source correspondence

* `\eqref{eq:saddle_point_prob}`, `\eqref{eq:primal_prob}`, `\eqref{eq:dual_prob}` (Section 1):
  `Papers.arxiv_2104_01314.saddleLagrangian`, `Papers.arxiv_2104_01314.primalObj`,
  `Papers.arxiv_2104_01314.primalOptVal`, `Papers.arxiv_2104_01314.dualObj`,
  `Papers.arxiv_2104_01314.dualOptVal`, `Papers.arxiv_2104_01314.convex_epigraph_primalObj`,
  `Papers.arxiv_2104_01314.convex_epigraph_dualObj`.
* `\label{as:A1}`, `\eqref{eq:saddle_point}`, strong duality (Section 2.1):
  `VariationalAnalysis.InGamma0`, `Papers.arxiv_2104_01314.IsSaddlePoint`, strong duality and
  KKT characterization, `Papers.arxiv_2104_01314.exists_isSaddlePoint_of_slater`.
* `\eqref{eq:gap_func}` (Section 2.1): `Papers.arxiv_2104_01314.erealGapFunc`,
  `Papers.arxiv_2104_01314.gapFunc`.
* `\eqref{eq:smoothed_g}`, `\eqref{eq:F_beta}` (Section 2.2):
  `Papers.arxiv_2104_01314.smoothedFunc`, `Papers.arxiv_2104_01314.smoothedGrad`,
  `Papers.arxiv_2104_01314.smoothedPrimal`.
* `\label{le:basic_properties}`, `\eqref{eq:key_est01}` (Section 2.2, Lemma 1):
  `Papers.arxiv_2104_01314.saddleLagrangian_le_smoothedPrimal_add`,
  `Papers.arxiv_2104_01314.toReal_dualObj_sub_le_smoothedPrimal_sub`.
* `\label{le:g_properties}`, `\eqref{eq:smoothed_varphi0}`, `\eqref{eq:key_bound_apdx1}`–
  `\eqref{eq:key_bound_apdx5}` (Appendix 1, Lemma 4): parts `(a)`–`(d)`.

## Formalization Notes

* Lemma 4(b) (`\label{le:g_properties}`, `\eqref{eq:key_bound_apdx3}`) holds at points
  `u ∈ \mathrm{dom}(g)` where `\partial g(u)` is nonempty and bounded; at a boundary point of
  `\mathrm{dom}(g)` where `\partial g(u) = \emptyset` (e.g., `TauCeti.negSqrtRay` at `0`), the
  supremum over `\emptyset` collapses to `0` in `ℝ` while `g_\beta(0, 0) < g(0)`
  (`smoothedFunc_negSqrtRay_lt`).
-/

public section

noncomputable section

open Bornology Filter Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2104_01314

/-! ### Proper closed convex functional bridges -/

section ProperClosedConvex

variable {E : Type*} [AddCommMonoid E] [SMul ℝ E] [TopologicalSpace E]

/-- A functional in `VariationalAnalysis.InGamma0` is proper in the sense of `TauCeti.IsProper`. -/
theorem isProper_of_inGamma0 {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) :
    TauCeti.IsProper φ :=
  TauCeti.isProper_iff.2 ⟨hφ.ne_bot, hφ.exists_ne_top⟩

/-- The effective domain `{x | φ x ≠ ⊤}` of a functional in `VariationalAnalysis.InGamma0` is
convex. -/
theorem convex_effDom_of_inGamma0 {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) :
    Convex ℝ {x : E | φ x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hφ.convex_epigraph

end ProperClosedConvex

/-! ### Saddle-point Lagrangian, primal/dual objectives, weak and strong duality -/

section SaddlePrimalDual

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The convex–concave saddle-point Lagrangian `ℒ(x, y) = f(x) + ⟪K x, y⟫ - g⋆(y)` in real
arithmetic. -/
def saddleLagrangian (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) (y : F) : ℝ :=
  (f x).toReal + ⟪K x, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal

theorem saddleLagrangian_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) (y : F) :
    saddleLagrangian f g K x y =
      (f x).toReal + ⟪K x, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal := by rfl

@[simp, grind =]
theorem saddleLagrangian_apply (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) (y : F) :
    saddleLagrangian f g K x y =
      (f x).toReal + ⟪K x, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal := by rfl

theorem convexOn_saddleLagrangian_left {f : E → EReal} (g : F → EReal) (K : E →L[ℝ] F)
    (hf_bot : ∀ x, f x ≠ ⊥) (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (y : F) :
    ConvexOn ℝ {x : E | f x ≠ ⊤} (fun x ↦ saddleLagrangian f g K x y) := by
  refine ⟨TauCeti.convex_setOf_ne_top hf_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  have hf_toReal := (TauCeti.convexOn_toReal hf_conv hf_bot).2 hx₁ hx₂ ha hb hab
  simp only [saddleLagrangian_apply, map_add, map_smul, inner_add_left, real_inner_smul_left,
    smul_eq_mul] at hf_toReal ⊢
  set c : ℝ := (TauCeti.fenchelConjugate (innerₗ F) g y).toReal
  have hc : a * c + b * c = c := by linear_combination c * hab
  linarith

theorem strongConcaveOn_saddleLagrangian_right (f : E → EReal) {g : F → EReal} (K : E →L[ℝ] F)
    {μg : ℝ} (hgc_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊥)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (x : E) :
    StrongConcaveOn {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤} μg
      (fun y ↦ saddleLagrangian f g K x y) := by
  have hsc := (VariationalAnalysis.isStronglyConvexWith_iff_strongConvexOn hgc_bot).1 hg_sc
  refine ⟨hsc.1, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hcomb := hsc.2 hy₁ hy₂ ha hb hab
  simp only [saddleLagrangian_apply, inner_add_right, real_inner_smul_right, smul_eq_mul]
    at hcomb ⊢
  have hfx : a * (f x).toReal + b * (f x).toReal = (f x).toReal := by
    linear_combination (f x).toReal * hab
  linarith

theorem saddleLagrangian_convexCombo_right_ge (f : E → EReal) {g : F → EReal} (K : E →L[ℝ] F)
    {μg : ℝ} (hgc_bot : ∀ y, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊥)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (x : E) {y₁ y₂ : F}
    (hy₁ : TauCeti.fenchelConjugate (innerₗ F) g y₁ ≠ ⊤)
    (hy₂ : TauCeti.fenchelConjugate (innerₗ F) g y₂ ≠ ⊤) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) :
    (1 - τ) * saddleLagrangian f g K x y₁ + τ * saddleLagrangian f g K x y₂ +
        μg * τ * (1 - τ) / 2 * ‖y₂ - y₁‖ ^ 2 ≤
      saddleLagrangian f g K x ((1 - τ) • y₁ + τ • y₂) := by
  have hle := (strongConcaveOn_saddleLagrangian_right f K hgc_bot hg_sc x).2 hy₁ hy₂
    (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)
  simp only [smul_eq_mul] at hle; rw [norm_sub_rev y₁ y₂] at hle; linarith

/-- Primal composite objective `F(x) = f(x) + g(K x)`. -/
def primalObj (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) : EReal := f x + g (K x)
theorem primalObj_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) :
    primalObj f g K x = f x + g (K x) := by rfl
@[simp, grind =]
theorem primalObj_apply (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (x : E) :
    primalObj f g K x = f x + g (K x) := by rfl

/-- Primal optimal value `F⋆ = inf_x (f(x) + g(K x))`. -/
def primalOptVal (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) : EReal :=
  ⨅ x : E, primalObj f g K x
theorem primalOptVal_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) :
    primalOptVal f g K = ⨅ x : E, primalObj f g K x := by rfl
@[simp, grind =]
theorem primalOptVal_apply (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) :
    primalOptVal f g K = ⨅ x : E, primalObj f g K x := by rfl

/-- Dual composite objective `D(y) = f⋆(-K⋆ y) + g⋆(y)`. -/
def dualObj [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) (y : F) : EReal :=
  TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K y) +
    TauCeti.fenchelConjugate (innerₗ F) g y
theorem dualObj_def [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) (y : F) :
    dualObj f g K y = TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K y) +
      TauCeti.fenchelConjugate (innerₗ F) g y := by rfl
@[simp, grind =]
theorem dualObj_apply [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) (y : F) :
    dualObj f g K y = TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K y) +
      TauCeti.fenchelConjugate (innerₗ F) g y := by rfl

/-- Dual optimal value `D⋆ = inf_y (f⋆(-K⋆ y) + g⋆(y))`. -/
def dualOptVal [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) : EReal := ⨅ y : F, dualObj f g K y
theorem dualOptVal_def [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) : dualOptVal f g K = ⨅ y : F, dualObj f g K y := by rfl
@[simp, grind =]
theorem dualOptVal_apply [CompleteSpace E] [CompleteSpace F] (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) : dualOptVal f g K = ⨅ y : F, dualObj f g K y := by rfl

private lemma convex_epigraph_add_comp {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {h₁ : X → EReal} {h₂ : Y → EReal}
    (h₁_bot : ∀ x, h₁ x ≠ ⊥) (h₁_conv : Convex ℝ {p : X × ℝ | h₁ p.1 ≤ p.2})
    (h₂_bot : ∀ y, h₂ y ≠ ⊥) (h₂_conv : Convex ℝ {p : Y × ℝ | h₂ p.1 ≤ p.2}) (L : X →ₗ[ℝ] Y) :
    Convex ℝ {p : X × ℝ | h₁ p.1 + h₂ (L p.1) ≤ p.2} := by
  rintro ⟨x₁, t₁⟩ h1 ⟨x₂, t₂⟩ h2 a b ha hb hab
  have hdom {x : X} {t : ℝ} (hle : h₁ x + h₂ (L x) ≤ (t : EReal)) :
      h₁ x ≠ ⊤ ∧ h₂ (L x) ≠ ⊤ ∧ (h₁ x).toReal + (h₂ (L x)).toReal ≤ t := by
    have hx : h₁ x ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.top_add_of_ne_bot (h₂_bot (L x))] at hle
      exact EReal.coe_ne_top t (top_le_iff.1 hle)
    have hy : h₂ (L x) ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (h₁_bot x)] at hle
      exact EReal.coe_ne_top t (top_le_iff.1 hle)
    refine ⟨hx, hy, ?_⟩
    rwa [← EReal.coe_toReal hx (h₁_bot x), ← EReal.coe_toReal hy (h₂_bot (L x)),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  obtain ⟨hx₁, hy₁, h1_real⟩ := hdom h1
  obtain ⟨hx₂, hy₂, h2_real⟩ := hdom h2
  change h₁ (a • x₁ + b • x₂) + h₂ (L (a • x₁ + b • x₂)) ≤ ((a • t₁ + b • t₂ : ℝ) : EReal)
  rw [map_add, map_smul, map_smul]
  calc h₁ (a • x₁ + b • x₂) + h₂ (a • L x₁ + b • L x₂)
      ≤ ((a * (h₁ x₁).toReal + b * (h₁ x₂).toReal : ℝ) : EReal) +
          ((a * (h₂ (L x₁)).toReal + b * (h₂ (L x₂)).toReal : ℝ) : EReal) :=
        add_le_add (TauCeti.le_coe_of_convex_epigraph h₁_conv hx₁ hx₂ ha hb hab)
          (TauCeti.le_coe_of_convex_epigraph h₂_conv hy₁ hy₂ ha hb hab)
    _ = ((a * ((h₁ x₁).toReal + (h₂ (L x₁)).toReal) +
          b * ((h₁ x₂).toReal + (h₂ (L x₂)).toReal) : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
    _ ≤ ((a • t₁ + b • t₂ : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff, smul_eq_mul, smul_eq_mul]; nlinarith

/-- The composite primal objective `F(x) = f(x) + g(K x)` has a convex real epigraph when `f` and
`g` belong to `VariationalAnalysis.InGamma0`. -/
theorem convex_epigraph_primalObj {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F) :
    Convex ℝ {p : E × ℝ | primalObj f g K p.1 ≤ p.2} :=
  convex_epigraph_add_comp hf.ne_bot hf.convex_epigraph hg.ne_bot hg.convex_epigraph K.toLinearMap

/-- The composite dual objective `D(y) = f⋆(-K⋆ y) + g⋆(y)` has a convex real epigraph when `f`
and `g` belong to `VariationalAnalysis.InGamma0`. -/
theorem convex_epigraph_dualObj [CompleteSpace E] [CompleteSpace F] {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F) :
    Convex ℝ {p : F × ℝ | dualObj f g K p.1 ≤ p.2} := by
  have hfc := hf.fenchelConjugate
  have hgc := hg.fenchelConjugate
  have hconv := convex_epigraph_add_comp hgc.ne_bot hgc.convex_epigraph hfc.ne_bot
    hfc.convex_epigraph (-ContinuousLinearMap.adjoint K).toLinearMap
  convert hconv using 1
  ext p
  simp only [Set.mem_ofPred_eq, dualObj_apply, ContinuousLinearMap.coe_coe, neg_apply, add_comm]

/-- Pointwise weak duality `-D(y) ≤ F(x)` when `f` and `g` never take `⊥`. -/
theorem neg_dualObj_le_primalObj [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥)
    (K : E →L[ℝ] F) (x : E) (y : F) :
    -dualObj f g K y ≤ primalObj f g K x := by
  rw [dualObj_apply, primalObj_apply]
  rcases eq_or_ne (f x) ⊤ with hfx | hfx
  · rw [hfx, EReal.top_add_of_ne_bot (hg_bot (K x))]; exact le_top
  rcases eq_or_ne (g (K x)) ⊤ with hgx | hgx
  · rw [hgx, EReal.add_top_of_ne_bot (hf_bot x)]; exact le_top
  have hfb := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx (-ContinuousLinearMap.adjoint K y)
  have hgb := TauCeti.fenchelConjugate_ne_bot (innerₗ F) hgx y
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K y)) ⊤
    with hft | hft
  · rw [hft, EReal.top_add_of_ne_bot hgb, EReal.neg_top]; exact bot_le
  rcases eq_or_ne (TauCeti.fenchelConjugate (innerₗ F) g y) ⊤ with hgt | hgt
  · rw [hgt, EReal.add_top_of_ne_bot hfb, EReal.neg_top]; exact bot_le
  have hfy1 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ E) hfx hft
  have hfy2 := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ F) hgx hgt
  simp only [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
    at hfy1 hfy2
  rw [← EReal.coe_toReal hfx (hf_bot x), ← EReal.coe_toReal hgx (hg_bot (K x)),
    ← EReal.coe_toReal hft hfb, ← EReal.coe_toReal hgt hgb, ← EReal.coe_add,
    ← EReal.coe_add, ← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- Weak duality `-D⋆ ≤ F⋆` when `f` and `g` never take `⊥`. -/
theorem neg_dualOptVal_le_primalOptVal [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal} (hf_bot : ∀ x, f x ≠ ⊥) (hg_bot : ∀ u, g u ≠ ⊥)
    (K : E →L[ℝ] F) :
    -dualOptVal f g K ≤ primalOptVal f g K := by
  rw [primalOptVal_apply]
  refine le_iInf fun x ↦ ?_
  rw [dualOptVal_apply, ← neg_neg (primalObj f g K x)]
  refine (EReal.neg_le_neg_iff).2 (le_iInf fun y ↦ ?_)
  have h := neg_dualObj_le_primalObj hf_bot hg_bot K x y
  rwa [← neg_neg (primalObj f g K x), EReal.neg_le_neg_iff] at h

/-- A pair `(xStar, yStar)` is a saddle point of `ℒ` on `dom(f) × dom(g⋆)` if `xStar ∈ dom(f)`,
`yStar ∈ dom(g⋆)`, and `ℒ(xStar, y) ≤ ℒ(xStar, yStar) ≤ ℒ(x, yStar)` for all
`(x, y) ∈ dom(f) × dom(g⋆)`. -/
def IsSaddlePoint (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (xStar : E) (yStar : F) :
    Prop :=
  f xStar ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤ ∧
    ∀ ⦃x : E⦄, f x ≠ ⊤ → ∀ ⦃y : F⦄, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ →
      saddleLagrangian f g K xStar y ≤ saddleLagrangian f g K xStar yStar ∧
        saddleLagrangian f g K xStar yStar ≤ saddleLagrangian f g K x yStar

theorem isSaddlePoint_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (xStar : E)
    (yStar : F) :
    IsSaddlePoint f g K xStar yStar =
      (f xStar ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤ ∧
        ∀ ⦃x : E⦄, f x ≠ ⊤ → ∀ ⦃y : F⦄, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ →
          saddleLagrangian f g K xStar y ≤ saddleLagrangian f g K xStar yStar ∧
            saddleLagrangian f g K xStar yStar ≤ saddleLagrangian f g K x yStar) := by rfl

@[simp, grind =]
theorem isSaddlePoint_iff {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F} {xStar : E}
    {yStar : F} :
    IsSaddlePoint f g K xStar yStar ↔
      f xStar ≠ ⊤ ∧ TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤ ∧
        ∀ ⦃x : E⦄, f x ≠ ⊤ → ∀ ⦃y : F⦄, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ →
          saddleLagrangian f g K xStar y ≤ saddleLagrangian f g K xStar yStar ∧
            saddleLagrangian f g K xStar yStar ≤ saddleLagrangian f g K x yStar := by rfl

private lemma isSaddlePoint_left_iff_mem_subdifferential_fenchelConjugate [CompleteSpace F]
    {f : E → EReal} {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F)
    {xStar : E} {yStar : F}
    (hyStar : TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤) :
    (∀ ⦃y : F⦄, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ →
      saddleLagrangian f g K xStar y ≤ saddleLagrangian f g K xStar yStar) ↔
      K xStar ∈
        TauCeti.subdifferential (innerₗ F) (TauCeti.fenchelConjugate (innerₗ F) g) yStar := by
  have hg_conj := hg.fenchelConjugate
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ F) hg_conj.ne_bot hyStar]
  refine forall₂_congr fun y hy ↦ ?_
  simp only [saddleLagrangian_apply, innerₗ_apply_apply]
  have hlin : ⟪K xStar, y⟫ - ⟪K xStar, yStar⟫ = ⟪y - yStar, K xStar⟫ := by
    rw [real_inner_comm y (K xStar), real_inner_comm yStar (K xStar), inner_sub_left]
  constructor <;> intro h <;> linarith

private lemma isSaddlePoint_right_iff_mem_subdifferential {f : E → EReal} (g : F → EReal)
    (hf : VariationalAnalysis.InGamma0 f) (K : E →L[ℝ] F) [CompleteSpace E] [CompleteSpace F]
    {xStar : E} {yStar : F} (hxStar : f xStar ≠ ⊤) :
    (∀ ⦃x : E⦄, f x ≠ ⊤ →
      saddleLagrangian f g K xStar yStar ≤ saddleLagrangian f g K x yStar) ↔
      -ContinuousLinearMap.adjoint K yStar ∈ TauCeti.subdifferential (innerₗ E) f xStar := by
  rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hf.ne_bot hxStar]
  refine forall₂_congr fun x hx ↦ ?_
  simp only [saddleLagrangian_apply, innerₗ_apply_apply, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right]
  have hlin : ⟪K x, yStar⟫ - ⟪K xStar, yStar⟫ = ⟪K (x - xStar), yStar⟫ := by
    rw [map_sub, inner_sub_left]
  constructor <;> intro h <;> linarith

/-- **KKT subdifferential characterization of saddle points** under proper closed convexity of `f`
and `g`. -/
theorem isSaddlePoint_iff_mem_subdifferential [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) (xStar : E) (yStar : F) :
    IsSaddlePoint f g K xStar yStar ↔
      -ContinuousLinearMap.adjoint K yStar ∈ TauCeti.subdifferential (innerₗ E) f xStar ∧
        yStar ∈ TauCeti.subdifferential (innerₗ F) g (K xStar) := by
  constructor
  · rintro ⟨hxStar, hyStar, hsp⟩
    have hK_mem := (isSaddlePoint_left_iff_mem_subdifferential_fenchelConjugate hg K hyStar).1
      fun y hy ↦ (hsp hxStar hy).1
    exact ⟨(isSaddlePoint_right_iff_mem_subdifferential g hf K hxStar).1
        fun x hx ↦ (hsp hx hyStar).2,
      hg.mem_subdifferential_fenchelConjugate_iff.1 hK_mem⟩
  · rintro ⟨hsub_f, hsub_g⟩
    have hxStar : f xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hsub_f
    have hyStar : TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤ :=
      TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ F) hsub_g
    have hK_mem := hg.mem_subdifferential_fenchelConjugate_iff.2 hsub_g
    refine ⟨hxStar, hyStar, fun x hx y hy ↦
      ⟨(isSaddlePoint_left_iff_mem_subdifferential_fenchelConjugate hg K hyStar).2 hK_mem hy,
        (isSaddlePoint_right_iff_mem_subdifferential g hf K hxStar).2 hsub_f hx⟩⟩

section StrongDuality

variable [CompleteSpace E] [CompleteSpace F] {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
  {xStar : E} {yStar : F}

/-- Under proper closed convexity of `f` and `g`, any saddle point `(xStar, yStar)` satisfies
`g (K xStar) ≠ ⊤`. -/
theorem IsSaddlePoint.apply_linear_ne_top (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    g (K xStar) ≠ ⊤ :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ F)
    ((isSaddlePoint_iff_mem_subdifferential hf hg K xStar yStar).1 hsp).2

/-- Under proper closed convexity of `f` and `g`, any saddle point `(xStar, yStar)` satisfies
`f⋆(-K⋆ yStar) ≠ ⊤`. -/
theorem IsSaddlePoint.fenchelConjugate_neg_adjoint_ne_top (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    TauCeti.fenchelConjugate (innerₗ E) f (-ContinuousLinearMap.adjoint K yStar) ≠ ⊤ :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ E)
    ((isSaddlePoint_iff_mem_subdifferential hf hg K xStar yStar).1 hsp).1

/-- At a saddle point `(xStar, yStar)`,
`primalObj f g K xStar = (saddleLagrangian f g K xStar yStar : EReal)`. -/
theorem IsSaddlePoint.primalObj_eq_coe_saddleLagrangian (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    primalObj f g K xStar = (saddleLagrangian f g K xStar yStar : EReal) := by
  obtain ⟨-, hsub_g⟩ := (isSaddlePoint_iff_mem_subdifferential hf hg K xStar yStar).1 hsp
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ F) hsub_g
  rw [innerₗ_apply_apply] at hfy
  rw [primalObj_apply, ← EReal.coe_toReal hsp.1 (hf.ne_bot xStar),
    ← EReal.coe_toReal (hsp.apply_linear_ne_top hf hg) (hg.ne_bot (K xStar)), ← EReal.coe_add,
    EReal.coe_eq_coe_iff, saddleLagrangian_apply]
  linarith

/-- At a saddle point `(xStar, yStar)`,
`dualObj f g K yStar = (-saddleLagrangian f g K xStar yStar : EReal)`. -/
theorem IsSaddlePoint.dualObj_eq_coe_neg_saddleLagrangian (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    dualObj f g K yStar = (-saddleLagrangian f g K xStar yStar : EReal) := by
  obtain ⟨hsub_f, -⟩ := (isSaddlePoint_iff_mem_subdifferential hf hg K xStar yStar).1 hsp
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hsub_f
  simp only [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hfy
  have hfc := hsp.fenchelConjugate_neg_adjoint_ne_top hf hg
  have hfb := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hsp.1
    (-ContinuousLinearMap.adjoint K yStar)
  have hgb := TauCeti.fenchelConjugate_ne_bot (innerₗ F) (hsp.apply_linear_ne_top hf hg) yStar
  rw [dualObj_apply, ← EReal.coe_toReal hfc hfb, ← EReal.coe_toReal hsp.2.1 hgb, ← EReal.coe_add,
    ← EReal.coe_neg, EReal.coe_eq_coe_iff, saddleLagrangian_apply]
  linarith

/-- Strong duality at a saddle point:
`primalOptVal f g K = (saddleLagrangian f g K xStar yStar : EReal)`. -/
theorem IsSaddlePoint.primalOptVal_eq_coe_saddleLagrangian (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    primalOptVal f g K = (saddleLagrangian f g K xStar yStar : EReal) := by
  refine le_antisymm (by rw [← hsp.primalObj_eq_coe_saddleLagrangian hf hg]; exact iInf_le _ xStar)
    (le_iInf fun x ↦ ?_)
  have hneg := neg_dualObj_le_primalObj hf.ne_bot hg.ne_bot K x yStar
  rw [hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg] at hneg
  simpa using hneg

/-- Strong duality at a saddle point:
`dualOptVal f g K = (-saddleLagrangian f g K xStar yStar : EReal)`. -/
theorem IsSaddlePoint.dualOptVal_eq_coe_neg_saddleLagrangian (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    dualOptVal f g K = (-saddleLagrangian f g K xStar yStar : EReal) := by
  refine le_antisymm
    (by rw [← hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg]; exact iInf_le _ yStar)
    (le_iInf fun y ↦ ?_)
  have hneg := neg_dualObj_le_primalObj hf.ne_bot hg.ne_bot K xStar y
  rw [hsp.primalObj_eq_coe_saddleLagrangian hf hg] at hneg
  rw [← neg_neg (dualObj f g K y), ← EReal.coe_neg]
  exact EReal.neg_le_neg_iff.2 hneg

/-- Strong duality equation `F⋆ = -D⋆` under proper closed convexity and a saddle point. -/
theorem IsSaddlePoint.primalOptVal_eq_neg_dualOptVal (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    primalOptVal f g K = -dualOptVal f g K := by
  rw [hsp.primalOptVal_eq_coe_saddleLagrangian hf hg,
    hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf hg, ← EReal.coe_neg, ← EReal.coe_neg, neg_neg]

/-- Global primal optimality `IsMinOn (primalObj f g K) Set.univ xStar` at a saddle point. -/
theorem IsSaddlePoint.isMinOn_primalObj (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    IsMinOn (primalObj f g K) Set.univ xStar := by
  intro x _
  change primalObj f g K xStar ≤ primalObj f g K x
  rw [hsp.primalObj_eq_coe_saddleLagrangian hf hg,
    ← hsp.primalOptVal_eq_coe_saddleLagrangian hf hg]
  exact iInf_le (primalObj f g K) x

/-- Global dual optimality `IsMinOn (dualObj f g K) Set.univ yStar` at a saddle point. -/
theorem IsSaddlePoint.isMinOn_dualObj (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g) (hsp : IsSaddlePoint f g K xStar yStar) :
    IsMinOn (dualObj f g K) Set.univ yStar := by
  intro y _
  change dualObj f g K yStar ≤ dualObj f g K y
  rw [hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg,
    ← hsp.dualOptVal_eq_coe_neg_saddleLagrangian hf hg]
  exact iInf_le (dualObj f g K) y

end StrongDuality

/-! ### Finite-dimensional Slater condition and saddle-point existence -/

section SlaterExistence

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
private lemma exists_interior_slater_epi
    {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    {D : Set F} (hD_def : D = {u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤})
    {V : Submodule ℝ F} (h0_mem_D : (0 : F) ∈ D)
    (h0_int_Dv : (0 : V) ∈ interior {v : V | (v : F) ∈ D}) (opt : ℝ) :
    (interior {p : V × ℝ | ∃ x : E, f x ≠ ⊤ ∧ ∃ u : F, g u ≠ ⊤ ∧
      (p.1 : F) = u - K x ∧ (f x).toReal + (g u).toReal - opt < p.2}).Nonempty := by
  let Dv : Set V := {v : V | (v : F) ∈ D}
  let n := Module.finrank ℝ V
  let b := stdOrthonormalBasis ℝ V
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_int_Dv)
  set r : ℝ := δ / (2 * (n + 1 : ℝ))
  have hr_pos : 0 < r := div_pos hδ_pos (by positivity)
  have hball_mem (i : Fin n) (s : ℝ) (hs : |s| = 1) : (r * s) • b i ∈ Dv := by
    apply hδ_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, hs, mul_one,
      b.norm_eq_one, mul_one, abs_of_pos hr_pos]
    exact div_lt_self hδ_pos (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  let posV : Fin n → V := fun i ↦ r • b i
  let negV : Fin n → V := fun i ↦ (-r) • b i
  have hpos_Dv (i : Fin n) : (posV i : F) ∈ D := by
    change posV i ∈ Dv; simpa [posV] using hball_mem i 1 abs_one
  have hneg_Dv (i : Fin n) : (negV i : F) ∈ D := by
    change negV i ∈ Dv; simpa [negV, neg_mul] using hball_mem i (-1) (by simp)
  have hex (v : F) (hv : v ∈ D) : ∃ p : E × F, f p.1 ≠ ⊤ ∧ g p.2 ≠ ⊤ ∧ v = p.2 - K p.1 := by
    obtain ⟨u, hu, _, ⟨x, hx, rfl⟩, heq⟩ := Set.mem_sub.1 (hD_def ▸ hv)
    exact ⟨(x, u), hx, hu, heq.symm⟩
  choose pw0 hpw0_f hpw0_g hpw0_eq using hex 0 h0_mem_D
  choose pwP hpwP_f hpwP_g hpwP_eq using fun i ↦ hex (posV i : F) (hpos_Dv i)
  choose pwN hpwN_f hpwN_g hpwN_eq using fun i ↦ hex (negV i : F) (hneg_Dv i)
  set M : ℝ := |(f pw0.1).toReal + (g pw0.2).toReal - opt| +
    ∑ i : Fin n, (|(f (pwP i).1).toReal + (g (pwP i).2).toReal - opt| +
      |(f (pwN i).1).toReal + (g (pwN i).2).toReal - opt|) + 1
  let rBall : ℝ := r / (2 * (n + 1 : ℝ))
  have hrBall_pos : 0 < rBall := div_pos hr_pos (by positivity)
  refine ⟨((0 : V), M + 1), mem_interior.2 ⟨Metric.ball (0 : V) rBall ×ˢ Set.Ioi M, ?_,
    Metric.isOpen_ball.prod isOpen_Ioi, Metric.mem_ball_self hrBall_pos, by simp⟩⟩
  rintro ⟨v, t⟩ ⟨hv_ball, ht_Ioi⟩
  rw [Metric.mem_ball, dist_zero_right] at hv_ball; rw [Set.mem_Ioi] at ht_Ioi
  let c : Fin n → ℝ := fun i ↦ ⟪b i, v⟫
  have hc_abs (i : Fin n) : |c i| ≤ ‖v‖ := by
    simpa [c, b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) v
  let w0 : ℝ := 1 - ∑ i : Fin n, |c i| / r
  have hw0_pos : 0 < w0 := by
    have hsum_le : ∑ i : Fin n, |c i| / r ≤ n * (rBall / r) := by
      calc ∑ i : Fin n, |c i| / r
          ≤ ∑ _i : Fin n, rBall / r := Finset.sum_le_sum fun i _ ↦
            div_le_div_of_nonneg_right ((hc_abs i).trans hv_ball.le) hr_pos.le
        _ = n * (rBall / r) := by simp
    have hlt_one : (n : ℝ) * (rBall / r) < 1 := by
      rw [show (n : ℝ) * (rBall / r) = (n : ℝ) / (2 * (n + 1 : ℝ)) by
        dsimp only [rBall]; field_simp [hr_pos.ne'], div_lt_one (by positivity)]; linarith
    dsimp only [w0]; linarith
  let wP : Fin n → ℝ := fun i ↦ max (c i) 0 / r
  let wN : Fin n → ℝ := fun i ↦ max (-c i) 0 / r
  have hwPN_sum (i : Fin n) : wP i + wN i = |c i| / r := by
    dsimp only [wP, wN]; rw [← add_div]; congr 1
    rcases le_total 0 (c i) with hci | hci
    · simp [max_eq_left hci, max_eq_right (neg_nonpos.2 hci), abs_of_nonneg hci]
    · simp [max_eq_right hci, max_eq_left (neg_nonneg.2 hci), abs_of_nonpos hci]
  have hwPN_vec (i : Fin n) : wP i • posV i + wN i • negV i = c i • b i := by
    dsimp only [wP, wN, posV, negV]; rw [smul_smul, smul_smul, ← add_smul]; congr 1
    rw [div_mul_cancel₀ _ hr_pos.ne', mul_neg, div_mul_cancel₀ _ hr_pos.ne']
    rcases le_total 0 (c i) with hci | hci
    · simp [max_eq_left hci, max_eq_right (neg_nonpos.2 hci)]
    · simp [max_eq_right hci, max_eq_left (neg_nonneg.2 hci)]
  have hwt_sum : w0 + ∑ i : Fin n, (wP i + wN i) = 1 := by simp_rw [hwPN_sum]; dsimp only [w0]; ring
  have hv_eq : ∑ i : Fin n, (wP i • posV i + wN i • negV i) = v := by
    simp_rw [hwPN_vec]; exact b.sum_repr' v
  set x : E := w0 • pw0.1 + ∑ i : Fin n, (wP i • (pwP i).1 + wN i • (pwN i).1)
  set u : F := w0 • pw0.2 + ∑ i : Fin n, (wP i • (pwP i).2 + wN i • (pwN i).2)
  let idx := Option (Fin n × Bool)
  let wtIdx : idx → ℝ := fun
    | none => w0 | some (i, true) => wP i | some (i, false) => wN i
  let xIdx : idx → E := fun
    | none => pw0.1 | some (i, true) => (pwP i).1 | some (i, false) => (pwN i).1
  let uIdx : idx → F := fun
    | none => pw0.2 | some (i, true) => (pwP i).2 | some (i, false) => (pwN i).2
  have hwtIdx_nn (k : idx) : 0 ≤ wtIdx k := by
    rcases k with _ | ⟨i, _ | _⟩ <;> [exact hw0_pos.le;
      exact div_nonneg (le_max_right _ _) hr_pos.le;
      exact div_nonneg (le_max_right _ _) hr_pos.le]
  have hwtIdx_sum : ∑ k : idx, wtIdx k = 1 := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, wtIdx]; exact hwt_sum
  have hx_eq_sum : x = ∑ k : idx, wtIdx k • xIdx k := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, wtIdx, xIdx, x]
  have hu_eq_sum : u = ∑ k : idx, wtIdx k • uIdx k := by
    rw [Fintype.sum_option, Fintype.sum_prod_type]; simp only [Fintype.sum_bool, wtIdx, uIdx, u]
  have hxIdx_dom (k : idx) : f (xIdx k) ≠ ⊤ := by
    rcases k with _ | ⟨i, _ | _⟩ <;> [exact hpw0_f; exact hpwN_f i; exact hpwP_f i]
  have huIdx_dom (k : idx) : g (uIdx k) ≠ ⊤ := by
    rcases k with _ | ⟨i, _ | _⟩ <;> [exact hpw0_g; exact hpwN_g i; exact hpwP_g i]
  refine ⟨x, hx_eq_sum ▸ (convex_effDom_of_inGamma0 hf).sum_mem (fun k _ ↦ hwtIdx_nn k) hwtIdx_sum
    (fun k _ ↦ hxIdx_dom k), u, hu_eq_sum ▸ (convex_effDom_of_inGamma0 hg).sum_mem
    (fun k _ ↦ hwtIdx_nn k) hwtIdx_sum (fun k _ ↦ huIdx_dom k), ?_, ?_⟩
  · have hlin : (v : F) = ∑ i : Fin n, (wP i • (posV i : F) + wN i • (negV i : F)) := by
      conv_lhs => rw [← hv_eq]
      simp only [Submodule.coe_sum, Submodule.coe_add, Submodule.coe_smul_of_tower]
    rw [hlin]; simp only [hpwP_eq, hpwN_eq, x, u, map_add, map_sum, map_smul, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h0_zero : w0 • pw0.2 - w0 • K pw0.1 = 0 := by
      rw [← smul_sub, ← hpw0_eq, smul_zero]
    have h_rhs :
        w0 • pw0.2 + (∑ i : Fin n, wP i • (pwP i).2 + ∑ i : Fin n, wN i • (pwN i).2) -
          (w0 • K pw0.1 + (∑ i : Fin n, wP i • K (pwP i).1 +
            ∑ i : Fin n, wN i • K (pwN i).1)) =
          (w0 • pw0.2 - w0 • K pw0.1) +
            (∑ i : Fin n, wP i • (pwP i).2 - ∑ i : Fin n, wP i • K (pwP i).1 +
              (∑ i : Fin n, wN i • (pwN i).2 - ∑ i : Fin n, wN i • K (pwN i).1)) := by abel
    rw [h_rhs, h0_zero, zero_add]
  · have hf_jensen := (TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot).map_sum_le
      (fun k _ ↦ hwtIdx_nn k) hwtIdx_sum fun k _ ↦ hxIdx_dom k
    have hg_jensen := (TauCeti.convexOn_toReal hg.convex_epigraph hg.ne_bot).map_sum_le
      (fun k _ ↦ hwtIdx_nn k) hwtIdx_sum fun k _ ↦ huIdx_dom k
    simp only [← hx_eq_sum, ← hu_eq_sum, smul_eq_mul] at hf_jensen hg_jensen
    have hterm (k : idx) :
        wtIdx k * ((f (xIdx k)).toReal + (g (uIdx k)).toReal - opt) ≤
          |(f (xIdx k)).toReal + (g (uIdx k)).toReal - opt| := by
      have hle1 : wtIdx k ≤ 1 := hwtIdx_sum ▸
        Finset.single_le_sum (fun j _ ↦ hwtIdx_nn j) (Finset.mem_univ k)
      calc wtIdx k * ((f (xIdx k)).toReal + (g (uIdx k)).toReal - opt)
          ≤ wtIdx k * |(f (xIdx k)).toReal + (g (uIdx k)).toReal - opt| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (hwtIdx_nn k)
        _ ≤ 1 * |(f (xIdx k)).toReal + (g (uIdx k)).toReal - opt| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        _ = _ := one_mul _
    have hsum_le : ∑ k : idx, wtIdx k * ((f (xIdx k)).toReal + (g (uIdx k)).toReal - opt) ≤
        M - 1 := by
      calc ∑ k : idx, wtIdx k * ((f (xIdx k)).toReal + (g (uIdx k)).toReal - opt)
          ≤ ∑ k : idx, |(f (xIdx k)).toReal + (g (uIdx k)).toReal - opt| :=
            Finset.sum_le_sum fun k _ ↦ hterm k
        _ = M - 1 := by
            rw [Fintype.sum_option, Fintype.sum_prod_type]
            simp only [Fintype.sum_bool, xIdx, uIdx, M]; ring
    have hcomb : ∑ k : idx, wtIdx k * ((f (xIdx k)).toReal + (g (uIdx k)).toReal - opt) =
        (∑ k : idx, wtIdx k * (f (xIdx k)).toReal) +
          (∑ k : idx, wtIdx k * (g (uIdx k)).toReal) - opt := by
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, hwtIdx_sum, one_mul]
    change (f x).toReal + (g u).toReal - opt < t
    linarith

/-- **Slater condition implies existence of a dual saddle point** in finite dimensions:
if `f` and `g` are proper, closed, and convex, `0 ∈ ri(dom(g) - K dom(f))`, and `xStar` is a
primal-feasible global minimizer of `primalObj f g K`, then there exists `yStar : F` such that
`IsSaddlePoint f g K xStar yStar`. -/
theorem exists_isSaddlePoint_of_slater {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (hslater : (0 : F) ∈ intrinsicInterior ℝ ({u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}))
    {xStar : E} (hxStar : f xStar ≠ ⊤) (hgKxStar : g (K xStar) ≠ ⊤)
    (hmin : IsMinOn (primalObj f g K) Set.univ xStar) :
    ∃ yStar : F, IsSaddlePoint f g K xStar yStar := by
  let D : Set F := {u : F | g u ≠ ⊤} - K '' {x : E | f x ≠ ⊤}
  let V : Submodule ℝ F := (affineSpan ℝ D).direction
  have h0_mem_D : (0 : F) ∈ D := intrinsicInterior_subset hslater
  have hD_span : affineSpan ℝ D = V.toAffineSubspace := by
    rw [AffineSubspace.ext_iff]
    exact Set.ext fun z ↦ ⟨fun hz ↦ by
      rw [SetLike.mem_coe, Submodule.mem_toAffineSubspace]
      simpa using AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ D h0_mem_D),
      fun hz ↦ by
      rw [SetLike.mem_coe, Submodule.mem_toAffineSubspace] at hz
      simpa using AffineSubspace.vadd_mem_of_mem_direction hz (subset_affineSpan ℝ D h0_mem_D)⟩
  have hD_mem_V : ∀ d ∈ D, d ∈ V := fun d hd ↦ by
    have : d ∈ affineSpan ℝ D := subset_affineSpan ℝ D hd
    rwa [hD_span, Submodule.mem_toAffineSubspace] at this
  let Dv : Set V := {v : V | (v : F) ∈ D}
  have h0_int_Dv : (0 : V) ∈ interior Dv := by
    rw [mem_interior_iff_mem_nhds]
    simpa [Dv, V] using TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hslater
  let opt : ℝ := (f xStar).toReal + (g (K xStar)).toReal
  have hopt_le {x : E} (hx : f x ≠ ⊤) {u : F} (hu : g u ≠ ⊤) (hux : u = K x) :
      opt ≤ (f x).toReal + (g u).toReal := by
    subst hux
    have hle : primalObj f g K xStar ≤ primalObj f g K x := hmin (mem_univ x)
    rw [primalObj_apply, primalObj_apply, ← EReal.coe_toReal hxStar (hf.ne_bot xStar),
      ← EReal.coe_toReal hgKxStar (hg.ne_bot (K xStar)), ← EReal.coe_toReal hx (hf.ne_bot x),
      ← EReal.coe_toReal hu (hg.ne_bot (K x)), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hle
    exact hle
  let S : Set (V × ℝ) := {p : V × ℝ | ∃ x : E, f x ≠ ⊤ ∧ ∃ u : F, g u ≠ ⊤ ∧
    (p.1 : F) = u - K x ∧ (f x).toReal + (g u).toReal - opt < p.2}
  have hS_conv : Convex ℝ S := by
    rintro ⟨v₁, r₁⟩ ⟨x₁, hx₁, u₁, hu₁, hv₁, hr₁⟩ ⟨v₂, r₂⟩ ⟨x₂, hx₂, u₂, hu₂, hv₂, hr₂⟩
      a b ha hb hab
    refine ⟨a • x₁ + b • x₂, convex_effDom_of_inGamma0 hf hx₁ hx₂ ha hb hab,
      a • u₁ + b • u₂, convex_effDom_of_inGamma0 hg hu₁ hu₂ ha hb hab, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, Submodule.coe_add, Submodule.coe_smul_of_tower,
        map_add, map_smul]
      change (a • (v₁ : F) + b • (v₂ : F)) = a • u₁ + b • u₂ - (a • K x₁ + b • K x₂)
      rw [show (v₁ : F) = u₁ - K x₁ from hv₁, show (v₂ : F) = u₂ - K x₂ from hv₂]; module
    · have hf_comb := (TauCeti.convexOn_toReal hf.convex_epigraph hf.ne_bot).2 hx₁ hx₂ ha hb hab
      have hg_comb := (TauCeti.convexOn_toReal hg.convex_epigraph hg.ne_bot).2 hu₁ hu₂ ha hb hab
      simp only [smul_eq_mul] at hf_comb hg_comb
      change (f (a • x₁ + b • x₂)).toReal + (g (a • u₁ + b • u₂)).toReal - opt < a * r₁ + b * r₂
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hr₂
      · rcases eq_or_lt_of_le hb with rfl | hb_pos
        · have ha1 : a = 1 := by linarith
          subst ha1; simpa using hr₁
        · have hopt : a * opt + b * opt = opt := by linear_combination opt * hab
          linarith [mul_lt_mul_of_pos_left hr₁ ha_pos, mul_lt_mul_of_pos_left hr₂ hb_pos]
  have h00_not_S : ((0 : V), (0 : ℝ)) ∉ S := by
    rintro ⟨x, hx, u, hu, hux, hlt⟩
    linarith [hopt_le hx hu (sub_eq_zero.1 (by simpa using hux.symm))]
  obtain ⟨Φ, hΦ_ne, hΦ_S⟩ := geometric_hahn_banach_of_nonempty_interior_point hS_conv
    (fun h ↦ h00_not_S (interior_subset h))
    (exists_interior_slater_epi hf hg rfl h0_mem_D h0_int_Dv opt)
  let ℓV : StrongDual ℝ V := Φ.comp (ContinuousLinearMap.inl ℝ V ℝ)
  let α : ℝ := Φ (0, 1)
  have hΦ_eq (v : V) (r : ℝ) : Φ (v, r) = ℓV v + α * r := by
    have hdecomp : ((v, r) : V × ℝ) = (v, 0) + r • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [hdecomp, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply]; ring
  have hS_le {x : E} (hx : f x ≠ ⊤) {u : F} (hu : g u ≠ ⊤) {v : V} (hv : (v : F) = u - K x)
      {r : ℝ} (hr : (f x).toReal + (g u).toReal - opt < r) : ℓV v + α * r ≤ 0 := by
    have h1 := hΦ_S (v, r) ⟨x, hx, u, hu, hv, hr⟩
    have h0 : Φ ((0 : V), (0 : ℝ)) = 0 := Φ.map_zero
    rw [hΦ_eq, h0] at h1; exact h1
  have hα_nonpos : α ≤ 0 := by
    by_contra! hα_pos
    have h1 := hS_le hxStar hgKxStar (v := 0) (by simp) (r := max 1 (1 / α)) (by
      have : (1 : ℝ) ≤ max 1 (1 / α) := le_max_left _ _
      change (f xStar).toReal + (g (K xStar)).toReal - opt < _; dsimp only [opt]; linarith)
    rw [map_zero, zero_add] at h1
    have hge : 1 ≤ α * max 1 (1 / α) := by
      have := mul_le_mul_of_nonneg_left (le_max_right (1 : ℝ) (1 / α)) hα_pos.le
      rwa [mul_one_div_cancel hα_pos.ne'] at this
    linarith
  have hα_neg : α < 0 := by
    refine lt_of_le_of_ne hα_nonpos fun h0 ↦ ?_
    have hℓV_ne : ℓV ≠ 0 := fun hℓ ↦ hΦ_ne <| ContinuousLinearMap.ext fun p ↦ by
      rw [← Prod.eta p, hΦ_eq, hℓ, h0]; simp
    obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, ℓV v₀ ≠ 0 := by
      by_contra! hall; exact hℓV_ne (ContinuousLinearMap.ext hall)
    have hℓV_le_zero (v : V) (hv : v ∈ Dv) : ℓV v ≤ 0 := by
      obtain ⟨u, hu, _, ⟨x, hx, rfl⟩, heq⟩ := Set.mem_sub.1 hv
      have hle := hS_le hx hu (v := v) heq.symm (r := |(f x).toReal + (g u).toReal - opt| + 1)
        (by linarith [le_abs_self ((f x).toReal + (g u).toReal - opt)])
      rwa [h0, zero_mul, add_zero] at hle
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 h0_int_Dv)
    set s : ℝ := ε / (2 * (‖v₀‖ + 1))
    have hs_pos : 0 < s := div_pos hε_pos (by positivity)
    have hball_mem (t : ℝ) (ht : |t| = s) : t • v₀ ∈ Dv := hε_ball (by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, ht]
      have h1 : s * ‖v₀‖ ≤ s * (‖v₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
      have h2 : s * (‖v₀‖ + 1) = ε / 2 := by
        dsimp only [s]; field_simp [(by positivity : ‖v₀‖ + 1 ≠ 0)]
      linarith)
    have h1 := hℓV_le_zero (s • v₀) (hball_mem s (abs_of_pos hs_pos))
    have h2 := hℓV_le_zero ((-s) • v₀) (hball_mem (-s) (by rw [abs_neg, abs_of_pos hs_pos]))
    rw [map_smul, smul_eq_mul] at h1 h2
    exact hv₀ (le_antisymm (nonpos_of_mul_nonpos_right h1 hs_pos)
      (by linarith [nonpos_of_mul_nonpos_right (by linarith : s * (-ℓV v₀) ≤ 0) hs_pos]))
  have hS_le_zero {x : E} (hx : f x ≠ ⊤) {u : F} (hu : g u ≠ ⊤) {v : V} (hv : (v : F) = u - K x) :
      ℓV v + α * ((f x).toReal + (g u).toReal - opt) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hS_le hx hu hv (r := (f x).toReal + (g u).toReal - opt + ε / (-α))
      (by have : 0 < ε / (-α) := div_pos hε (neg_pos.2 hα_neg); linarith)
    have hsimp : ℓV v + α * ((f x).toReal + (g u).toReal - opt + ε / (-α)) =
        ℓV v + α * ((f x).toReal + (g u).toReal - opt) - ε := by field_simp [hα_neg.ne]; ring
    linarith
  let yV : V := (InnerProductSpace.toDual ℝ V).symm ((-α)⁻¹ • ℓV)
  let yStar : F := (yV : F)
  have hyStar_inner (v : V) : ⟪yStar, (v : F)⟫ = (-α)⁻¹ * ℓV v := by
    dsimp only [yStar]; rw [← Submodule.coe_inner V yV v, InnerProductSpace.toDual_symm_apply]; rfl
  have hlag_le {x : E} (hx : f x ≠ ⊤) {u : F} (hu : g u ≠ ⊤) :
      opt ≤ (f x).toReal + (g u).toReal - ⟪yStar, u - K x⟫ := by
    let v : V := ⟨u - K x, hD_mem_V _ (Set.sub_mem_sub hu ⟨x, hx, rfl⟩)⟩
    have h1 := hS_le_zero hx hu (v := v) rfl
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (neg_pos.2 hα_neg).le)
    rw [mul_zero, mul_add, ← hyStar_inner v] at h2
    have hmul : (-α)⁻¹ * (α * ((f x).toReal + (g u).toReal - opt)) =
        -((f x).toReal + (g u).toReal - opt) := by field_simp [hα_neg.ne]
    change _ ≤ _ - ⟪yStar, (v : F)⟫; linarith
  have hsub_g : yStar ∈ TauCeti.subdifferential (innerₗ F) g (K xStar) := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ F) hg.ne_bot
      hgKxStar).2 fun u hu ↦ ?_
    have h := hlag_le hxStar hu
    rw [innerₗ_apply_apply]
    have _ : ⟪yStar, u - K xStar⟫ = ⟪u - K xStar, yStar⟫ := real_inner_comm _ _
    dsimp only [opt] at h; linarith
  have hsub_f : -ContinuousLinearMap.adjoint K yStar ∈
      TauCeti.subdifferential (innerₗ E) f xStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ E) hf.ne_bot
      hxStar).2 fun x hx ↦ ?_
    have h := hlag_le hx hgKxStar
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub]
    have hswap : ⟪yStar, K xStar - K x⟫ = -⟪K x - K xStar, yStar⟫ := by
      rw [real_inner_comm yStar, show K xStar - K x = -(K x - K xStar) by abel, inner_neg_right]
    rw [hswap] at h; dsimp only [opt] at h; linarith
  exact ⟨yStar, (isSaddlePoint_iff_mem_subdifferential hf hg K xStar yStar).2 ⟨hsub_f, hsub_g⟩⟩

end SlaterExistence

end SaddlePrimalDual

/-! ### Restricted gap function -/

section GapFunction

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Extended-real restricted gap function over `X × Y` (`⨆ x̃ ∈ X, ⨆ ỹ ∈ Y, ...`). -/
def erealGapFunc (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (X : Set E) (Y : Set F)
    (x : E) (y : F) : EReal :=
  ⨆ xTilde ∈ X, ⨆ yTilde ∈ Y,
    ((saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y : ℝ) : EReal)

theorem erealGapFunc_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (X : Set E) (Y : Set F)
    (x : E) (y : F) :
    erealGapFunc f g K X Y x y = ⨆ xTilde ∈ X, ⨆ yTilde ∈ Y,
      ((saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y : ℝ) : EReal) := by rfl

/-- Real-valued restricted gap function
`G_{X×Y}(x, y) = sup { ℒ(x, ỹ) - ℒ(x̃, y) : x̃ ∈ X, ỹ ∈ Y }`. -/
def gapFunc (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (X : Set E) (Y : Set F)
    (x : E) (y : F) : ℝ :=
  sSup {r : ℝ | ∃ xTilde ∈ X, ∃ yTilde ∈ Y,
    r = saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y}

theorem gapFunc_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (X : Set E) (Y : Set F)
    (x : E) (y : F) :
    gapFunc f g K X Y x y = sSup {r : ℝ | ∃ xTilde ∈ X, ∃ yTilde ∈ Y,
      r = saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y} := by rfl

theorem zero_le_erealGapFunc {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} {x : E} {y : F} (hx : x ∈ X) (hy : y ∈ Y) :
    (0 : EReal) ≤ erealGapFunc f g K X Y x y := by
  rw [erealGapFunc_def]
  refine le_trans ?_ (le_biSup (fun xTilde ↦ ⨆ yTilde ∈ Y,
    ((saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y : ℝ) : EReal)) hx)
  refine le_trans ?_ (le_biSup (fun yTilde ↦
    ((saddleLagrangian f g K x yTilde - saddleLagrangian f g K x y : ℝ) : EReal)) hy)
  simp

theorem zero_le_gapFunc {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} {x : E} {y : F} (hx : x ∈ X) (hy : y ∈ Y)
    (hbdd : BddAbove {r : ℝ | ∃ xTilde ∈ X, ∃ yTilde ∈ Y,
      r = saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y}) :
    0 ≤ gapFunc f g K X Y x y :=
  le_csSup hbdd ⟨x, hx, y, hy, (sub_self _).symm⟩

theorem gapFunc_le_of_forall_le {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} (hX : X.Nonempty) (hY : Y.Nonempty) {x : E} {y : F} {C : ℝ}
    (hC : ∀ xTilde ∈ X, ∀ yTilde ∈ Y,
      saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y ≤ C) :
    gapFunc f g K X Y x y ≤ C := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨y₀, hy₀⟩ := hY
  refine csSup_le ⟨_, x₀, hx₀, y₀, hy₀, rfl⟩ ?_
  rintro r ⟨xTilde, hxTilde, yTilde, hyTilde, rfl⟩; exact hC xTilde hxTilde yTilde hyTilde

theorem gapFunc_le_add_sup_norm_sq {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} (hX : X.Nonempty) (hY : Y.Nonempty)
    (hXb : IsBounded X) (hYb : IsBounded Y) {x₀ : E} {yDot : F} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {x : E} {y : F}
    (hbound : ∀ xTilde ∈ X, ∀ yTilde ∈ Y,
      saddleLagrangian f g K x yTilde - saddleLagrangian f g K xTilde y ≤
        A * ‖x₀ - xTilde‖ ^ 2 + B * ‖yTilde - yDot‖ ^ 2) :
    gapFunc f g K X Y x y ≤
      A * sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' X) + B * sSup ((fun z ↦ ‖z - yDot‖ ^ 2) '' Y) := by
  obtain ⟨rX, hrX⟩ := hXb.subset_closedBall x₀; obtain ⟨rY, hrY⟩ := hYb.subset_closedBall yDot
  have hBddX : BddAbove ((fun z ↦ ‖x₀ - z‖ ^ 2) '' X) := by
    refine ⟨(max rX 0) ^ 2, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _)
      (by rw [norm_sub_rev]; exact (mem_closedBall_iff_norm.1 (hrX hz)).trans (le_max_left _ _)) 2
  have hBddY : BddAbove ((fun z ↦ ‖z - yDot‖ ^ 2) '' Y) := by
    refine ⟨(max rY 0) ^ 2, ?_⟩; rintro _ ⟨z, hz, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((mem_closedBall_iff_norm.1 (hrY hz)).trans (le_max_left _ _)) 2
  refine gapFunc_le_of_forall_le hX hY fun xTilde hxTilde yTilde hyTilde ↦ ?_
  have h1 := hbound xTilde hxTilde yTilde hyTilde
  have h2 : ‖x₀ - xTilde‖ ^ 2 ≤ sSup ((fun z ↦ ‖x₀ - z‖ ^ 2) '' X) :=
    le_csSup hBddX ⟨xTilde, hxTilde, rfl⟩
  have h3 : ‖yTilde - yDot‖ ^ 2 ≤ sSup ((fun z ↦ ‖z - yDot‖ ^ 2) '' Y) :=
    le_csSup hBddY ⟨yTilde, hyTilde, rfl⟩
  nlinarith

theorem erealGapFunc_eq_zero_of_isSaddlePoint {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} {xStar : E} {yStar : F}
    (hX : X ⊆ {x : E | f x ≠ ⊤}) (hY : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤})
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePoint f g K xStar yStar) :
    erealGapFunc f g K X Y xStar yStar = 0 := by
  refine le_antisymm ?_ (zero_le_erealGapFunc hxStar hyStar)
  refine iSup₂_le fun xTilde hxTilde ↦ iSup₂_le fun yTilde hyTilde ↦ ?_
  have hpair := hsp.2.2 (hX hxTilde) (hY hyTilde)
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; linarith [hpair.1, hpair.2]

theorem gapFunc_eq_zero_of_isSaddlePoint {f : E → EReal} {g : F → EReal} {K : E →L[ℝ] F}
    {X : Set E} {Y : Set F} {xStar : E} {yStar : F}
    (hX : X ⊆ {x : E | f x ≠ ⊤}) (hY : Y ⊆ {y : F | TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤})
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) (hsp : IsSaddlePoint f g K xStar yStar) :
    gapFunc f g K X Y xStar yStar = 0 := by
  refine le_antisymm
    (gapFunc_le_of_forall_le ⟨xStar, hxStar⟩ ⟨yStar, hyStar⟩ fun xTilde hxTilde yTilde hyTilde ↦ ?_)
    (zero_le_gapFunc hxStar hyStar ⟨0, ?_⟩)
  · have hpair := hsp.2.2 (hX hxTilde) (hY hyTilde); linarith [hpair.1, hpair.2]
  · rintro _ ⟨xTilde, hxTilde, yTilde, hyTilde, rfl⟩
    have hpair := hsp.2.2 (hX hxTilde) (hY hyTilde); linarith [hpair.1, hpair.2]

end GapFunction

/-! ### Nesterov proximal smoothing and Lemma A.1 -/

section NesterovSmoothing

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Nesterov's proximal smoothing of `g` with smoothness parameter `β` and proximal center `yDot`:
`g_β(u, yDot) = sup_{y ∈ dom(g⋆)} (⟪u, y⟫ - g⋆(y) - (β / 2) * ‖y - yDot‖ ^ 2)`. -/
def smoothedFunc (g : F → EReal) (β : ℝ) (yDot u : F) : ℝ :=
  sSup {r : ℝ | ∃ y : F, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ ∧
    r = ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2}

theorem smoothedFunc_def (g : F → EReal) (β : ℝ) (yDot u : F) :
    smoothedFunc g β yDot u = sSup {r : ℝ | ∃ y : F, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ ∧
      r = ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2} := by
  rfl

/-- Gradient map `∇_u g_β(u, yDot) = prox_{g⋆ / β}(yDot + (1 / β) • u)`. -/
def smoothedGrad (g : F → EReal) (β : ℝ) (yDot u : F) : F :=
  TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g) (Real.toNNReal (1 / β))
    (yDot + (1 / β) • u)

theorem smoothedGrad_def (g : F → EReal) (β : ℝ) (yDot u : F) :
    smoothedGrad g β yDot u = TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g)
      (Real.toNNReal (1 / β)) (yDot + (1 / β) • u) := by rfl

/-- Smoothed primal composite function `F_β(x, yDot) = f(x) + g_β(K x, yDot)`. -/
def smoothedPrimal (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (β : ℝ) (yDot : F) (x : E) :
    ℝ :=
  (f x).toReal + smoothedFunc g β yDot (K x)

theorem smoothedPrimal_def (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (β : ℝ) (yDot : F)
    (x : E) : smoothedPrimal f g K β yDot x = (f x).toReal + smoothedFunc g β yDot (K x) := by rfl

@[simp, grind =]
theorem smoothedPrimal_apply (f : E → EReal) (g : F → EReal) (K : E →L[ℝ] F) (β : ℝ) (yDot : F)
    (x : E) : smoothedPrimal f g K β yDot x = (f x).toReal + smoothedFunc g β yDot (K x) := by rfl

/-- Linearized smoothed model
`ℓ_β(uHat, yDot) = ⟪uHat, ∇_u g_β(u, yDot)⟫ - g⋆(∇_u g_β(u, yDot))`. -/
def smoothedLinearModel (g : F → EReal) (β : ℝ) (yDot u uHat : F) : ℝ :=
  ⟪uHat, smoothedGrad g β yDot u⟫ -
    (TauCeti.fenchelConjugate (innerₗ F) g (smoothedGrad g β yDot u)).toReal

theorem smoothedLinearModel_def (g : F → EReal) (β : ℝ) (yDot u uHat : F) :
    smoothedLinearModel g β yDot u uHat = ⟪uHat, smoothedGrad g β yDot u⟫ -
      (TauCeti.fenchelConjugate (innerₗ F) g (smoothedGrad g β yDot u)).toReal := by rfl

@[simp, grind =]
theorem smoothedLinearModel_apply (g : F → EReal) (β : ℝ) (yDot u uHat : F) :
    smoothedLinearModel g β yDot u uHat = ⟪uHat, smoothedGrad g β yDot u⟫ -
      (TauCeti.fenchelConjugate (innerₗ F) g (smoothedGrad g β yDot u)).toReal := by rfl

private lemma smoothed_quad_identity (β : ℝ) (hβ : 0 < β) (yDot u y : F) :
    ⟪u, y⟫ - β / 2 * ‖y - yDot‖ ^ 2 = ⟪u, yDot⟫ + 1 / (2 * β) * ‖u‖ ^ 2 -
      ‖(yDot + (1 / β) • u) - y‖ ^ 2 / (2 * (Real.toNNReal (1 / β) : ℝ)) := by
  rw [Real.coe_toNNReal (1 / β) (by positivity)]
  have h1 : (yDot + (1 / β) • u) - y = (1 / β) • u - (y - yDot) := by module
  have hnorm_smul : ‖(1 / β) • u‖ ^ 2 = (1 / β) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  have h_eq1 : ‖(1 / β) • u - (y - yDot)‖ ^ 2 =
      (1 / β) ^ 2 * ‖u‖ ^ 2 - 2 * (1 / β) * ⟪u, y - yDot⟫ + ‖y - yDot‖ ^ 2 := by
    rw [norm_sub_sq_real, hnorm_smul, real_inner_smul_left]; ring
  rw [h1, h_eq1, norm_sub_sq_real y yDot, inner_sub_right u y yDot]; field_simp [hβ.ne']; ring

section HilbertSmoothing

variable [CompleteSpace F]

/-- Bridge between `smoothedFunc` and `TauCeti.moreauEnvelope` of `g⋆`. -/
theorem smoothedFunc_eq_sub_moreauEnvelope {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F) :
    smoothedFunc g β yDot u = ⟪u, yDot⟫ + 1 / (2 * β) * ‖u‖ ^ 2 -
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ F) g) (Real.toNNReal (1 / β))
        (yDot + (1 / β) • u) := by
  have hg_conj := hg.fenchelConjugate
  have hp := isProper_of_inGamma0 hg_conj
  set τ : ℝ≥0 := Real.toNNReal (1 / β); have hτ : 0 < τ := by simp [τ, hβ]
  set x : F := yDot + (1 / β) • u
  have hy_att := TauCeti.moreauEnvelope_eq_toReal_add_div hp hg_conj.convex_epigraph
    hg_conj.lowerSemicontinuous hτ x
  set yStar : F := TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g) τ x
  have hyStar_top : TauCeti.fenchelConjugate (innerₗ F) g yStar ≠ ⊤ :=
    TauCeti.apply_proximalMap_ne_top hp hg_conj.convex_epigraph hg_conj.lowerSemicontinuous hτ x
  have hbound : ∀ y : F, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ →
      ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2 ≤
        ⟪u, yDot⟫ + 1 / (2 * β) * ‖u‖ ^ 2 -
          TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ F) g) τ x := fun y hy ↦ by
    have hmin := TauCeti.moreauEnvelope_le_toReal_add_div hp hg_conj.convex_epigraph
      hg_conj.lowerSemicontinuous hτ x hy
    linarith [smoothed_quad_identity β hβ yDot u y]
  refine le_antisymm ?_ ?_
  · rw [smoothedFunc_def]
    exact csSup_le ⟨_, yStar, hyStar_top, rfl⟩ fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hbound y hy
  · rw [hy_att, smoothedFunc_def]
    have hbdd : BddAbove {r : ℝ | ∃ y : F, TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤ ∧
        r = ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2} :=
      ⟨_, fun _ ⟨y, hy, heq⟩ ↦ heq ▸ hbound y hy⟩
    refine le_csSup hbdd ⟨yStar, hyStar_top, ?_⟩
    linarith [smoothed_quad_identity β hβ yDot u yStar]

theorem fenchelConjugate_smoothedGrad_ne_top {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F) :
    TauCeti.fenchelConjugate (innerₗ F) g (smoothedGrad g β yDot u) ≠ ⊤ := by
  have hg_conj := hg.fenchelConjugate
  have hτ : 0 < Real.toNNReal (1 / β) := by simp [hβ]
  exact TauCeti.apply_proximalMap_ne_top (isProper_of_inGamma0 hg_conj) hg_conj.convex_epigraph
    hg_conj.lowerSemicontinuous hτ (yDot + (1 / β) • u)

/-- Exact attainment of `smoothedFunc` at `smoothedGrad g β yDot u`. -/
theorem smoothedFunc_eq_eval_smoothedGrad {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F) :
    smoothedFunc g β yDot u =
      ⟪u, smoothedGrad g β yDot u⟫ -
        (TauCeti.fenchelConjugate (innerₗ F) g (smoothedGrad g β yDot u)).toReal -
        β / 2 * ‖smoothedGrad g β yDot u - yDot‖ ^ 2 := by
  have hg_conj := hg.fenchelConjugate
  have hτ : 0 < Real.toNNReal (1 / β) := by simp [hβ]
  rw [smoothedFunc_eq_sub_moreauEnvelope hg hβ yDot u,
    TauCeti.moreauEnvelope_eq_toReal_add_div (isProper_of_inGamma0 hg_conj) hg_conj.convex_epigraph
      hg_conj.lowerSemicontinuous hτ (yDot + (1 / β) • u),
    ← smoothedGrad_def]
  have hid := smoothed_quad_identity β hβ yDot u (smoothedGrad g β yDot u)
  linarith

/-- Strong optimality inequality in `y`: `smoothedGrad g β yDot u` is the unique maximizer of the
smoothed objective over `dom(g⋆)`. -/
theorem eval_add_strong_le_smoothedFunc {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F) {y : F}
    (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2 +
        β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 ≤ smoothedFunc g β yDot u := by
  have hg_conj := hg.fenchelConjugate
  have hτ : 0 < Real.toNNReal (1 / β) := by simp [hβ]
  have hmin := TauCeti.moreauEnvelope_add_div_le_toReal_add_div (isProper_of_inGamma0 hg_conj)
    hg_conj.convex_epigraph hg_conj.lowerSemicontinuous hτ (yDot + (1 / β) • u) hy
  rw [Real.coe_toNNReal (1 / β) (by positivity)] at hmin
  rw [smoothedFunc_eq_sub_moreauEnvelope hg hβ yDot u]
  have hgrad : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g)
      (Real.toNNReal (1 / β)) (yDot + (1 / β) • u) = smoothedGrad g β yDot u := rfl
  rw [hgrad] at hmin
  have hid := smoothed_quad_identity β hβ yDot u y
  rw [Real.coe_toNNReal (1 / β) (by positivity)] at hid
  have hcoef : ‖y - smoothedGrad g β yDot u‖ ^ 2 / (2 * (1 / β)) =
      β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 := by field_simp [hβ.ne']
  linarith

theorem eq_smoothedGrad_of_smoothedFunc_le {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u y : F) (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤)
    (hmax : smoothedFunc g β yDot u ≤
      ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal - β / 2 * ‖y - yDot‖ ^ 2) :
    y = smoothedGrad g β yDot u := by
  have hstr := eval_add_strong_le_smoothedFunc hg hβ yDot u hy
  have hsq : β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 ≤ 0 := by linarith
  have hnorm_sq : ‖y - smoothedGrad g β yDot u‖ ^ 2 ≤ 0 := by nlinarith [hβ]
  exact sub_eq_zero.1 (norm_eq_zero.1
    (le_antisymm (by nlinarith [norm_nonneg (y - smoothedGrad g β yDot u)]) (norm_nonneg _)))

theorem sub_smul_smoothedGrad_mem_subdifferential_fenchelConjugate {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {β : ℝ} (hβ : 0 < β) (yDot u : F) :
    u - β • (smoothedGrad g β yDot u - yDot) ∈
      TauCeti.subdifferential (innerₗ F) (TauCeti.fenchelConjugate (innerₗ F) g)
        (smoothedGrad g β yDot u) := by
  have hg_conj := hg.fenchelConjugate
  have hτ : 0 < Real.toNNReal (1 / β) := by simp [hβ]
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential (isProper_of_inGamma0 hg_conj)
    hg_conj.convex_epigraph hg_conj.lowerSemicontinuous hτ (yDot + (1 / β) • u)
  rw [← smoothedGrad_def, Real.coe_toNNReal (1 / β) (by positivity), one_div, inv_inv] at hmem
  have heq : β • (yDot + β⁻¹ • u - smoothedGrad g β yDot u) =
      u - β • (smoothedGrad g β yDot u - yDot) := by
    rw [smul_sub, smul_add, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]; module
  exact heq ▸ hmem

/-- Fréchet differentiability of `smoothedFunc g β yDot` with gradient `smoothedGrad g β yDot u`
at every `u : F`. -/
theorem hasFDerivAt_smoothedFunc {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F) :
    HasFDerivAt (smoothedFunc g β yDot) (innerSL ℝ (smoothedGrad g β yDot u)) u := by
  have hg_conj := hg.fenchelConjugate
  set τ : ℝ≥0 := Real.toNNReal (1 / β); have hτ : 0 < τ := by simp [τ, hβ]
  have hfun : smoothedFunc g β yDot = fun z ↦ ⟪z, yDot⟫ + 1 / (2 * β) * ‖z‖ ^ 2 -
      TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ F) g) τ (yDot + (1 / β) • z) :=
    funext (smoothedFunc_eq_sub_moreauEnvelope hg hβ yDot)
  rw [hfun]
  have hd1 : HasFDerivAt (fun z : F ↦ ⟪z, yDot⟫) (innerSL ℝ yDot) u := by
    rw [show (fun z : F ↦ ⟪z, yDot⟫) = fun z ↦ ⟪yDot, z⟫ from funext fun z ↦ real_inner_comm yDot z]
    exact (innerSL ℝ yDot).hasFDerivAt
  have hd2 : HasFDerivAt (fun z : F ↦ 1 / (2 * β) * ‖z‖ ^ 2) (innerSL ℝ ((1 / β) • u)) u := by
    refine ((hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul (1 / (2 * β))).congr_fderiv ?_
    ext v; simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul]; ring
  have haff : HasFDerivAt (fun z : F ↦ yDot + (1 / β) • z) ((1 / β) • ContinuousLinearMap.id ℝ F)
      u := by
    have h : HasFDerivAt (fun z : F ↦ (1 / β) • (ContinuousLinearMap.id ℝ F z))
        ((1 / β) • ContinuousLinearMap.id ℝ F) u :=
      (ContinuousLinearMap.id ℝ F).hasFDerivAt.const_smul (1 / β)
    exact (h.const_add yDot).congr_fderiv rfl
  have hm := (TauCeti.hasGradientAt_moreauEnvelope (isProper_of_inGamma0 hg_conj)
    hg_conj.convex_epigraph hg_conj.lowerSemicontinuous hτ (yDot + (1 / β) • u)).hasFDerivAt
  refine ((hd1.add hd2).sub (hm.comp u haff)).congr_fderiv ?_
  ext v
  have hτ_val : (τ : ℝ) = β⁻¹ := by
    dsimp only [τ]; rw [Real.coe_toNNReal _ (by positivity), one_div]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, one_div, hτ_val, inv_inv]
  have hprox : TauCeti.proximalMap (TauCeti.fenchelConjugate (innerₗ F) g) τ (yDot + β⁻¹ • u) =
      smoothedGrad g β yDot u := by simp [smoothedGrad_def, τ, one_div]
  rw [hprox, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_comm v yDot, real_inner_comm v u, real_inner_comm v (smoothedGrad g β yDot u)]
  field_simp [hβ.ne']; ring

/-- Global convexity of `u ↦ smoothedFunc g β yDot u` on `Set.univ` for `0 < β`. -/
theorem convexOn_smoothedFunc {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot : F) :
    ConvexOn ℝ Set.univ (smoothedFunc g β yDot) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  rw [smoothedFunc_eq_eval_smoothedGrad hg hβ yDot (a • u₁ + b • u₂)]
  set y := smoothedGrad g β yDot (a • u₁ + b • u₂)
  have hy_top := fenchelConjugate_smoothedGrad_ne_top hg hβ yDot (a • u₁ + b • u₂)
  have h_le (u : F) : ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal -
      β / 2 * ‖y - yDot‖ ^ 2 ≤ smoothedFunc g β yDot u := by
    linarith [eval_add_strong_le_smoothedFunc hg hβ yDot u hy_top,
      show 0 ≤ β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 by positivity]
  have h1 := h_le u₁; have h2 := h_le u₂
  have hlin : ⟪a • u₁ + b • u₂, y⟫ = a * ⟪u₁, y⟫ + b * ⟪u₂, y⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : a * ((TauCeti.fenchelConjugate (innerₗ F) g y).toReal + β / 2 * ‖y - yDot‖ ^ 2) +
      b * ((TauCeti.fenchelConjugate (innerₗ F) g y).toReal + β / 2 * ‖y - yDot‖ ^ 2) =
      (TauCeti.fenchelConjugate (innerₗ F) g y).toReal + β / 2 * ‖y - yDot‖ ^ 2 := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Strengthened cocoercive Bregman lower bound for `smoothedFunc g β yDot` when `g⋆` is
`μg`-strongly convex. -/
theorem smoothedFunc_add_inner_add_le {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β μg : ℝ} (hβ : 0 < β)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot uHat u : F) :
    smoothedFunc g β yDot uHat + ⟪smoothedGrad g β yDot uHat, u - uHat⟫ ≤
      smoothedFunc g β yDot u -
        (β + μg) / 2 * ‖smoothedGrad g β yDot uHat - smoothedGrad g β yDot u‖ ^ 2 := by
  set yHat := smoothedGrad g β yDot uHat; set y := smoothedGrad g β yDot u
  have hsc_ineq := hg_sc.toReal_add_inner_add_sq_le
    (sub_smul_smoothedGrad_mem_subdifferential_fenchelConjugate hg hβ yDot u)
    (fenchelConjugate_smoothedGrad_ne_top hg hβ yDot uHat)
  rw [inner_sub_right, real_inner_smul_right] at hsc_ineq
  have hpar : ‖yHat - yDot‖ ^ 2 - ‖y - yDot‖ ^ 2 =
      2 * ⟪yHat - y, y - yDot⟫ + ‖yHat - y‖ ^ 2 := by
    rw [show yHat - yDot = (y - yDot) + (yHat - y) by abel, norm_add_sq_real,
      real_inner_comm (y - yDot) (yHat - y)]; ring
  rw [smoothedFunc_eq_eval_smoothedGrad hg hβ yDot uHat,
    smoothedFunc_eq_eval_smoothedGrad hg hβ yDot u]
  have hinner_diff : ⟪uHat, yHat⟫ + ⟪yHat, u - uHat⟫ - ⟪u, y⟫ = ⟪yHat - y, u⟫ := by
    rw [inner_sub_right, inner_sub_left, real_inner_comm uHat yHat, real_inner_comm u y]; ring
  dsimp only [yHat, y] at hsc_ineq hpar hinner_diff ⊢
  have h1 := sub_nonneg.2 hsc_ineq
  have h2 : ⟪smoothedGrad g β yDot uHat - smoothedGrad g β yDot u,
      smoothedGrad g β yDot u - yDot⟫ =
      (‖smoothedGrad g β yDot uHat - yDot‖ ^ 2 - ‖smoothedGrad g β yDot u - yDot‖ ^ 2 -
        ‖smoothedGrad g β yDot uHat - smoothedGrad g β yDot u‖ ^ 2) / 2 := by linarith [hpar]
  rw [h2] at h1; linarith [hinner_diff]

/-- `(β + μg)⁻¹`-Lipschitz gradient smoothness of `smoothedFunc g β yDot` when `g⋆` is
`μg`-strongly convex (`0 < β`, `0 ≤ μg`). -/
theorem hasLipschitzGrad_smoothedFunc {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β μg : ℝ} (hβ : 0 < β) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot : F) :
    TauCeti.HasLipschitzGrad (1 / (β + μg)) (smoothedFunc g β yDot) (smoothedGrad g β yDot) := by
  have hpos : 0 < β + μg := by linarith
  refine ⟨by positivity, hasFDerivAt_smoothedFunc hg hβ yDot, fun u₁ u₂ ↦ ?_⟩
  have h1 := smoothedFunc_add_inner_add_le hg hβ hg_sc yDot u₁ u₂
  have h2 := smoothedFunc_add_inner_add_le hg hβ hg_sc yDot u₂ u₁
  have hsum : (β + μg) * ‖smoothedGrad g β yDot u₁ - smoothedGrad g β yDot u₂‖ ^ 2 ≤
      ⟪smoothedGrad g β yDot u₁ - smoothedGrad g β yDot u₂, u₁ - u₂⟫ := by
    rw [norm_sub_rev (smoothedGrad g β yDot u₂)] at h2
    have hinner : ⟪smoothedGrad g β yDot u₁, u₂ - u₁⟫ + ⟪smoothedGrad g β yDot u₂, u₁ - u₂⟫ =
        -⟪smoothedGrad g β yDot u₁ - smoothedGrad g β yDot u₂, u₁ - u₂⟫ := by
      rw [inner_sub_left, show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right]; ring
    linarith
  have hcs' := hsum.trans ((real_inner_le_norm _ _).trans_eq (mul_comm _ _))
  by_cases h0 : ‖smoothedGrad g β yDot u₁ - smoothedGrad g β yDot u₂‖ = 0
  · rw [h0]; positivity
  · have hdiv : (β + μg) * ‖smoothedGrad g β yDot u₁ - smoothedGrad g β yDot u₂‖ ≤ ‖u₁ - u₂‖ :=
      le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hcs')
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    rw [one_div_mul_eq_div, le_div_iff₀' hpos]; exact hdiv

theorem smoothedFunc_le_add_inner_add_sq {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β μg : ℝ} (hβ : 0 < β) (hμg : 0 ≤ μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot uHat u : F) :
    smoothedFunc g β yDot u ≤ smoothedFunc g β yDot uHat + ⟪smoothedGrad g β yDot uHat, u - uHat⟫ +
      1 / (2 * (β + μg)) * ‖u - uHat‖ ^ 2 := by
  have h := (hasLipschitzGrad_smoothedFunc hg hβ hμg hg_sc yDot).apply_le_add_inner_add_div_norm_sq
    uHat u
  have hcoef : (1 / (β + μg)) / 2 = 1 / (2 * (β + μg)) := by
    have hne : β + μg ≠ 0 := by linarith
    field_simp [hne]
  rwa [hcoef] at h

theorem smoothedFunc_le_toReal {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot : F) {u : F} (hu : g u ≠ ⊤) :
    smoothedFunc g β yDot u ≤ (g u).toReal := by
  rw [smoothedFunc_eq_eval_smoothedGrad hg hβ yDot u]
  have hfy := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ F) hu
    (fenchelConjugate_smoothedGrad_ne_top hg hβ yDot u)
  rw [innerₗ_apply_apply] at hfy
  linarith [show 0 ≤ β / 2 * ‖smoothedGrad g β yDot u - yDot‖ ^ 2 by positivity]

theorem toReal_le_smoothedFunc_add {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot : F) {u y : F} (hy : y ∈ TauCeti.subdifferential (innerₗ F) g u) :
    (g u).toReal ≤ smoothedFunc g β yDot u + β / 2 * ‖y - yDot‖ ^ 2 := by
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ F) hy
  rw [innerₗ_apply_apply] at hfy
  linarith [eval_add_strong_le_smoothedFunc hg hβ yDot u
    (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ F) hy),
    show 0 ≤ β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 by positivity]

theorem toReal_le_smoothedFunc_add_sSup {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β : ℝ} (hβ : 0 < β) (yDot u : F)
    (hne : (TauCeti.subdifferential (innerₗ F) g u).Nonempty)
    (hbdd : BddAbove ((fun y ↦ ‖y - yDot‖) '' TauCeti.subdifferential (innerₗ F) g u)) :
    (g u).toReal ≤ smoothedFunc g β yDot u +
      β / 2 * (sSup ((fun y ↦ ‖y - yDot‖) '' TauCeti.subdifferential (innerₗ F) g u)) ^ 2 := by
  obtain ⟨y, hy⟩ := hne
  have h2 : ‖y - yDot‖ ≤ sSup ((fun z ↦ ‖z - yDot‖) '' TauCeti.subdifferential (innerₗ F) g u) :=
    le_csSup hbdd ⟨y, hy, rfl⟩
  nlinarith [toReal_le_smoothedFunc_add hg hβ yDot hy,
    pow_le_pow_left₀ (norm_nonneg _) h2 2]

/-- Boundary sharpness witness on `ℝ`: `TauCeti.negSqrtRay` is proper, closed, and convex with
`0` in its effective domain and empty subdifferential at `0`, while
`smoothedFunc TauCeti.negSqrtRay 1 0 0 < (TauCeti.negSqrtRay 0).toReal`. -/
theorem smoothedFunc_negSqrtRay_lt :
    VariationalAnalysis.InGamma0 TauCeti.negSqrtRay ∧ TauCeti.negSqrtRay 0 ≠ ⊤ ∧
      TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 = ∅ ∧
      smoothedFunc TauCeti.negSqrtRay 1 0 0 < (TauCeti.negSqrtRay 0).toReal := by
  have hpcc : VariationalAnalysis.InGamma0 TauCeti.negSqrtRay :=
    ⟨⟨TauCeti.isProper_negSqrtRay.ne_bot, TauCeti.isProper_negSqrtRay.exists_ne_top⟩,
      TauCeti.lowerSemicontinuous_negSqrtRay, TauCeti.convex_epigraph_negSqrtRay⟩
  have h0_dom : TauCeti.negSqrtRay 0 ≠ ⊤ := by
    rw [TauCeti.negSqrtRay_of_nonneg le_rfl]; exact EReal.coe_ne_top _
  have hsub_empty : TauCeti.subdifferential (innerₗ ℝ) TauCeti.negSqrtRay 0 = ∅ := by
    ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
    have hmem := TauCeti.mem_subdifferential_topDualPairing_toDual_iff.2 hy
    rwa [TauCeti.subdifferential_negSqrtRay_zero] at hmem
  refine ⟨hpcc, h0_dom, hsub_empty, ?_⟩
  rw [TauCeti.negSqrtRay_of_nonneg le_rfl, Real.sqrt_zero, neg_zero, EReal.toReal_coe,
    smoothedFunc_eq_eval_smoothedGrad hpcc zero_lt_one 0 0, inner_zero_left, zero_sub]
  set y := smoothedGrad TauCeti.negSqrtRay 1 0 0
  have hy_top := fenchelConjugate_smoothedGrad_ne_top hpcc zero_lt_one 0 0
  have hy_bot := hpcc.fenchelConjugate.ne_bot y
  have hnorm_eq : ‖y - 0‖ ^ 2 = ‖y‖ ^ 2 := by rw [sub_zero]
  by_cases hy_small : y ≤ -1 / 2
  · have h0 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) TauCeti.negSqrtRay 0 y
    rw [TauCeti.negSqrtRay_of_nonneg le_rfl, Real.sqrt_zero, neg_zero, innerₗ_apply_apply,
      inner_zero_left, EReal.coe_zero, sub_zero, ← EReal.coe_toReal hy_top hy_bot] at h0
    have hge0 := EReal.coe_le_coe_iff.1 h0
    have hnorm : 1 / 4 ≤ ‖y‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith
    linarith
  · have hy_gt : -1 / 2 < y := not_le.1 hy_small
    have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) TauCeti.negSqrtRay 1 y
    rw [TauCeti.negSqrtRay_of_nonneg zero_le_one, Real.sqrt_one, innerₗ_apply_apply,
      RCLike.inner_apply, conj_trivial, ← EReal.coe_toReal hy_top hy_bot] at hle
    have h1 : ((y * 1 : ℝ) : EReal) - ((-1 : ℝ) : EReal) = ((y * 1 + 1 : ℝ) : EReal) := by
      rw [← EReal.coe_sub]; norm_num
    have hle_real := EReal.coe_le_coe_iff.1 (h1 ▸ hle)
    linarith [sq_nonneg ‖y‖]

theorem convexOn_smoothedFunc_beta {g : F →
    EReal} (hg : VariationalAnalysis.InGamma0 g) (yDot u : F) :
    ConvexOn ℝ (Set.Ioi 0) (fun β ↦ smoothedFunc g β yDot u) := by
  refine ⟨convex_Ioi 0, fun β₁ hβ₁ β₂ hβ₂ a b ha hb hab ↦ ?_⟩
  have hβ_pos : 0 < a * β₁ + b * β₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hβ₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hβ₁) (mul_nonneg hb (le_of_lt hβ₂))
  change smoothedFunc g (a * β₁ + b * β₂) yDot u ≤
    a * smoothedFunc g β₁ yDot u + b * smoothedFunc g β₂ yDot u
  rw [smoothedFunc_eq_eval_smoothedGrad hg hβ_pos yDot u]
  set y := smoothedGrad g (a * β₁ + b * β₂) yDot u
  have hy_top := fenchelConjugate_smoothedGrad_ne_top hg hβ_pos yDot u
  have h_le {β : ℝ} (hβ : 0 < β) : ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal -
      β / 2 * ‖y - yDot‖ ^ 2 ≤ smoothedFunc g β yDot u := by
    linarith [eval_add_strong_le_smoothedFunc hg hβ yDot u hy_top,
      show 0 ≤ β / 2 * ‖y - smoothedGrad g β yDot u‖ ^ 2 by positivity]
  have h1m := mul_le_mul_of_nonneg_left (h_le hβ₁) ha
  have h2m := mul_le_mul_of_nonneg_left (h_le hβ₂) hb
  have hcoef1 : a * (⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal) +
      b * (⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal) =
      ⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal := by
    linear_combination (⟪u, y⟫ - (TauCeti.fenchelConjugate (innerₗ F) g y).toReal) * hab
  linarith

theorem smoothedFunc_le_smoothedFunc_add {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β βHat : ℝ} (hβ : 0 < β) (hβHat : 0 < βHat) (yDot u : F) :
    smoothedFunc g β yDot u ≤ smoothedFunc g βHat yDot u +
      (βHat - β) / 2 * ‖smoothedGrad g β yDot u - yDot‖ ^ 2 := by
  linarith [smoothedFunc_eq_eval_smoothedGrad hg hβ yDot u,
    eval_add_strong_le_smoothedFunc hg hβHat yDot u
      (fenchelConjugate_smoothedGrad_ne_top hg hβ yDot u),
    show 0 ≤ βHat / 2 * ‖smoothedGrad g β yDot u - smoothedGrad g βHat yDot u‖ ^ 2 by positivity]

theorem smoothedFunc_add_inner_eq_smoothedLinearModel_sub {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {β : ℝ} (hβ : 0 < β) (yDot u uHat : F) :
    smoothedFunc g β yDot u + ⟪smoothedGrad g β yDot u, uHat - u⟫ =
      smoothedLinearModel g β yDot u uHat - β / 2 * ‖smoothedGrad g β yDot u - yDot‖ ^ 2 := by
  rw [smoothedFunc_eq_eval_smoothedGrad hg hβ yDot u, smoothedLinearModel_apply,
    inner_sub_right, real_inner_comm (smoothedGrad g β yDot u) uHat,
    real_inner_comm (smoothedGrad g β yDot u) u]; ring

theorem smoothedFunc_add_inner_le_smoothedLinearModel_sub {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {β : ℝ} (hβ : 0 < β) (yDot u uHat : F) :
    smoothedFunc g β yDot u + ⟪smoothedGrad g β yDot u, uHat - u⟫ ≤
      smoothedLinearModel g β yDot u uHat - β / 2 * ‖smoothedGrad g β yDot u - yDot‖ ^ 2 :=
  (smoothedFunc_add_inner_eq_smoothedLinearModel_sub hg hβ yDot u uHat).le

theorem smoothedLinearModel_le_toReal_sub {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g)
    {β μg : ℝ} (hβ : 0 < β)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (yDot u : F) {uHat v : F} (hv : v ∈ TauCeti.subdifferential (innerₗ F) g uHat) :
    smoothedLinearModel g β yDot u uHat ≤
      (g uHat).toReal - μg / 2 * ‖smoothedGrad g β yDot u - v‖ ^ 2 := by
  have hy_top := fenchelConjugate_smoothedGrad_ne_top hg hβ yDot u
  have hsc := hg_sc.toReal_add_inner_add_sq_le
    (hg.mem_subdifferential_fenchelConjugate_iff.2 hv) hy_top
  have hfy := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ F) hv
  rw [innerₗ_apply_apply] at hfy; rw [inner_sub_left] at hsc
  rw [real_inner_comm uHat (smoothedGrad g β yDot u), real_inner_comm uHat v] at hsc
  rw [smoothedLinearModel_apply]; linarith

omit [CompleteSpace F] in
/-- Identity relating `smoothedLinearModel` and `saddleLagrangian`:
`(f x).toReal + ℓ_β(K x, yDot) = ℒ(x, ∇_u g_β(u, yDot))`. -/
theorem toReal_add_smoothedLinearModel_eq_saddleLagrangian (f : E → EReal) (g : F → EReal)
    (K : E →L[ℝ] F) (β : ℝ) (yDot u : F) (x : E) :
    (f x).toReal + smoothedLinearModel g β yDot u (K x) =
      saddleLagrangian f g K x (smoothedGrad g β yDot u) := by
  rw [smoothedLinearModel_apply, saddleLagrangian_apply]; ring

end HilbertSmoothing

end NesterovSmoothing

/-! ### Smoothed Lagrangian bounds and Lipschitz / strong-convexity duality bridges -/

section Lemma1AndBridges

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Upper bound of `saddleLagrangian` by `smoothedPrimal`: for `VariationalAnalysis.InGamma0 g`,
`0 < β`, and `g⋆ y ≠ ⊤`, `ℒ(xBar, y) ≤ F_β(xBar, yDot) + (β / 2) * ‖y - yDot‖ ^ 2`. -/
theorem saddleLagrangian_le_smoothedPrimal_add [CompleteSpace F] (f : E → EReal) {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (K : E →L[ℝ] F) {β : ℝ} (hβ : 0 < β)
    (yDot : F) (xBar : E) {y : F} (hy : TauCeti.fenchelConjugate (innerₗ F) g y ≠ ⊤) :
    saddleLagrangian f g K xBar y ≤
      smoothedPrimal f g K β yDot xBar + β / 2 * ‖y - yDot‖ ^ 2 := by
  have hstr := eval_add_strong_le_smoothedFunc hg hβ yDot (K xBar) hy
  have hnn : 0 ≤ β / 2 * ‖y - smoothedGrad g β yDot (K xBar)‖ ^ 2 := by positivity
  rw [saddleLagrangian_apply, smoothedPrimal_apply]; linarith

/-- Dual objective residual upper bound via `smoothedPrimal`: for proper closed convex `f, g`, a
saddle point `(xStar, yStar)`, `0 < β`, `f xBar ≠ ⊤`, `g⋆ yTilde ≠ ⊤`, and
`xTilde ∈ ∂f⋆(-K⋆ yTilde)`, we have `D(yTilde) ≠ ⊤`, `f(xTilde) ≠ ⊤`, and
`D(yTilde) - D(yStar) ≤ F_β(xBar, yDot) - ℒ(xTilde, yTilde) + (β / 2) * ‖yStar - yDot‖ ^ 2`. -/
theorem toReal_dualObj_sub_le_smoothedPrimal_sub [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {g : F → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (K : E →L[ℝ] F) {xStar : E} {yStar : F} (hsp : IsSaddlePoint f g K xStar yStar)
    {β : ℝ} (hβ : 0 < β) (yDot : F) {xBar : E} (hxBar : f xBar ≠ ⊤)
    {yTilde : F} (hyTilde : TauCeti.fenchelConjugate (innerₗ F) g yTilde ≠ ⊤)
    {xTilde : E}
    (hxTilde : xTilde ∈ TauCeti.subdifferential (innerₗ E)
      (TauCeti.fenchelConjugate (innerₗ E) f) (-ContinuousLinearMap.adjoint K yTilde)) :
    dualObj f g K yTilde ≠ ⊤ ∧ f xTilde ≠ ⊤ ∧
      (dualObj f g K yTilde).toReal - (dualObj f g K yStar).toReal ≤
        smoothedPrimal f g K β yDot xBar - saddleLagrangian f g K xTilde yTilde +
          β / 2 * ‖yStar - yDot‖ ^ 2 := by
  have hfc_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hxTilde
  have hxTilde_sub := hf.mem_subdifferential_fenchelConjugate_iff.1 hxTilde
  have hxTilde_top : f xTilde ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hxTilde_sub
  refine ⟨EReal.add_ne_top hfc_top hyTilde, hxTilde_top, ?_⟩
  have hfy :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hxTilde_sub
  simp only [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hfy
  have hfc_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hxTilde_top
    (-ContinuousLinearMap.adjoint K yTilde)
  have hdual_yTilde : (dualObj f g K yTilde).toReal = -saddleLagrangian f g K xTilde yTilde := by
    rw [dualObj_apply, ← EReal.coe_toReal hfc_top hfc_bot,
      ← EReal.coe_toReal hyTilde (hg.fenchelConjugate.ne_bot yTilde), ← EReal.coe_add,
      EReal.toReal_coe, saddleLagrangian_apply]; linarith
  have hdual_yStar : (dualObj f g K yStar).toReal = -saddleLagrangian f g K xStar yStar := by
    rw [hsp.dualObj_eq_coe_neg_saddleLagrangian hf hg, ← EReal.coe_neg, EReal.toReal_coe]
  have hsp_ineq := (hsp.2.2 hxBar hsp.2.1).2
  have hlem1 := saddleLagrangian_le_smoothedPrimal_add f hg K hβ yDot xBar hsp.2.1
  linarith

theorem fenchelConjugate_ne_top_of_isStronglyConvexWith {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal} (hφ : VariationalAnalysis.InGamma0 φ)
    {μ : ℝ} (hμ : 0 < μ) (hstr : VariationalAnalysis.IsStronglyConvexWith μ φ) (y : H) :
    TauCeti.fenchelConjugate (innerₗ H) φ y ≠ ⊤ :=
  ((VariationalAnalysis.isStronglyConvexWith_iff_hasLipschitzGrad_fenchelConjugate
    hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hμ).1 hstr).1 y

theorem apply_ne_top_of_isStronglyConvexWith_fenchelConjugate [CompleteSpace F]
    {g : F → EReal} (hg : VariationalAnalysis.InGamma0 g) {μg : ℝ} (hμg : 0 < μg)
    (hg_sc : VariationalAnalysis.IsStronglyConvexWith μg (TauCeti.fenchelConjugate (innerₗ F) g))
    (u : F) : g u ≠ ⊤ := by
  have hres := fenchelConjugate_ne_top_of_isStronglyConvexWith hg.fenchelConjugate hμg hg_sc u
  rwa [hg.biconjugate_eq] at hres

theorem exists_mem_subdifferential_and_norm_le_of_lipschitzWith [CompleteSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) (hfin : ∀ z : E, φ z ≠ ⊤)
    {M : ℝ≥0} (hLip : LipschitzWith M (fun z ↦ (φ z).toReal)) (z : E) :
    (TauCeti.subdifferential (innerₗ E) φ z).Nonempty ∧
      ∀ v ∈ TauCeti.subdifferential (innerₗ E) φ z, ‖v‖ ≤ (M : ℝ) := by
  set ψ : E → ℝ := fun w ↦ (φ w).toReal
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    have hdom : {w : E | φ w ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hfin
    exact hdom ▸ TauCeti.convexOn_toReal hφ.convex_epigraph hφ.ne_bot
  obtain ⟨v₀, hv₀⟩ := PaperLib.Optimization.nonempty_subdifferential_innerₗ_coe hψ_conv
    hLip.continuous.continuousAt
  have hcoe_eq : φ = fun w ↦ (ψ w : EReal) := funext fun w ↦
    (EReal.coe_toReal (hfin w) (hφ.ne_bot w)).symm
  refine ⟨⟨v₀, by rwa [hcoe_eq]⟩, fun v hv ↦ ?_⟩
  by_cases hv0 : v = 0
  · subst hv0; simp
  · have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ E) hv (hfin (z + v))
    rw [innerₗ_apply_apply, add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
    have hdist := hLip.dist_le_mul (z + v) z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs] at hdist
    have hle_abs : ψ (z + v) - ψ z ≤ (M : ℝ) * ‖v‖ := (le_abs_self _).trans hdist
    have hmul : ‖v‖ * ‖v‖ ≤ (M : ℝ) * ‖v‖ := by
      have : ‖v‖ ^ 2 ≤ (M : ℝ) * ‖v‖ := by linarith
      simpa [sq] using this
    exact le_of_mul_le_mul_right hmul (norm_pos_iff.2 hv0)

theorem exists_mem_subdifferential_and_norm_le_of_lipschitzOnWith [CompleteSpace E]
    {φ : E → EReal} (hφ : VariationalAnalysis.InGamma0 φ) (hfin : ∀ z : E, φ z ≠ ⊤)
    {M : ℝ≥0} (hLip : LipschitzOnWith M (fun z ↦ (φ z).toReal) {z : E | φ z ≠ ⊤}) (z : E) :
    (TauCeti.subdifferential (innerₗ E) φ z).Nonempty ∧
      ∀ v ∈ TauCeti.subdifferential (innerₗ E) φ z, ‖v‖ ≤ (M : ℝ) := by
  have hdom : {z : E | φ z ≠ ⊤} = Set.univ := Set.eq_univ_of_forall hfin
  rw [hdom, lipschitzOnWith_univ] at hLip
  exact exists_mem_subdifferential_and_norm_le_of_lipschitzWith hφ hfin hLip z

theorem toReal_primalObj_le_smoothedPrimal_add [CompleteSpace F] {f : E → EReal} {g : F → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (hg_fin : ∀ u : F, g u ≠ ⊤)
    {Mg : ℝ≥0} (hg_Lip : LipschitzWith Mg (fun u ↦ (g u).toReal))
    (K : E →L[ℝ] F) {β : ℝ} (hβ : 0 < β) (yDot : F) {x : E} (hx : f x ≠ ⊤)
    (hf_bot : f x ≠ ⊥) :
    primalObj f g K x ≠ ⊤ ∧ (primalObj f g K x).toReal ≤
      smoothedPrimal f g K β yDot x + β / 2 * (‖yDot‖ + (Mg : ℝ)) ^ 2 := by
  refine ⟨EReal.add_ne_top hx (hg_fin (K x)), ?_⟩
  obtain ⟨⟨v, hv⟩, hv_bd⟩ := exists_mem_subdifferential_and_norm_le_of_lipschitzWith hg hg_fin
    hg_Lip (K x)
  have hg_le := toReal_le_smoothedFunc_add hg hβ yDot hv
  have hnorm_tri : ‖v - yDot‖ ≤ ‖yDot‖ + (Mg : ℝ) := by
    have h1 := norm_sub_le v yDot; have h2 := hv_bd v hv; linarith
  have hsq : ‖v - yDot‖ ^ 2 ≤ (‖yDot‖ + (Mg : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_tri 2
  have hprimal_toReal : (primalObj f g K x).toReal = (f x).toReal + (g (K x)).toReal := by
    rw [primalObj_apply, EReal.toReal_add hx hf_bot (hg_fin (K x)) (hg.ne_bot (K x))]
  rw [hprimal_toReal, smoothedPrimal_apply]; nlinarith

end Lemma1AndBridges

end Papers.arxiv_2104_01314

end
