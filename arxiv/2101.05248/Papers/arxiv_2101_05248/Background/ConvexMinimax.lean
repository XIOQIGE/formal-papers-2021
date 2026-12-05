module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.Minimax.FanMinimax
public import PaperLib.Optimization.Minimax.SionMinimax

import PaperLib.Optimization.FirstOrder.StrongSmooth
import TauCeti.Analysis.Convex.Hessian

/-!
# Appendix A.2–A.3: Convexity, Strong Convexity, and Minimax Theorems

First- and second-order characterizations of convexity, concavity, strict convexity/concavity,
and `μ`-strong convexity/concavity (`appendix/background_convex.tex`, Nesterov p. 65), together
with Ky Fan's minimax theorem (`appendix/background_games.tex:8, Fan's minimax theorem`) and Sion
minimax recalls delegating to `PaperLib.Optimization.Minimax.{FanMinimax,SionMinimax}`.

## Main declarations

- **First-order convexity criteria (Theorem 11)**:
  `convexOn_iff_tangent_le`, `concaveOn_iff_tangent_le`,
  `strictConvexOn_iff_tangent_lt`, `strictConcaveOn_iff_tangent_lt`,
  `strongConvexOn_iff_tangent_le`, `strongConcaveOn_iff_tangent_le`.
- **Second-order Hessian criteria (`Nesterov p. 65`)**:
  `strongConvexOn_on_open_iff_hessian_ge`,
  `strongConvexOn_univ_iff_hessian_ge`,
  `strongConcaveOn_on_open_iff_hessian_le`,
  `strongConcaveOn_univ_iff_hessian_le`,
  `strongConvexOn_add_half_norm_sq`,
  `strongConcaveOn_sub_half_norm_sq`.
- **Fan & Sion minimax theorems (`appendix/background_games.tex:8, Fan's minimax theorem`)**:
  `kneserFan_exists_sSup_eq_maximinValue`, `kneserFan_minimax_real`, `sion_minimax_real`.
-/

public section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2101_05248

/-! ### 1. First- and Second-Order Convexity Characterizations (`appendix/background_convex.tex`) -/

section ConvexFirstAndSecondOrder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **First-order characterization of convexity** (Theorem 11, convex case). -/
theorem convexOn_iff_tangent_le {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ ≤ f y :=
  convexOn_iff_tangent_le_of_hasGradientAt hs hg

private lemma hasGradientAt_neg {f : E → ℝ} {g x : E} (h : HasGradientAt f g x) :
    HasGradientAt (-f) (-g) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at h ⊢
  exact h.neg.congr_fderiv (map_neg (InnerProductSpace.toDual ℝ E) g).symm

omit [CompleteSpace E] in
private lemma strongConcaveOn_iff_strongConvexOn_neg {s : Set E} {μ : ℝ} {f : E → ℝ} :
    StrongConcaveOn s μ f ↔ StrongConvexOn s μ (-f) := by
  rw [strongConcaveOn_iff_convex, strongConvexOn_iff_convex, ← neg_convexOn_iff]
  refine iff_of_eq (congrArg (ConvexOn ℝ s) ?_)
  ext x
  simp only [Pi.neg_apply, sub_eq_add_neg, neg_add_rev]
  ring

/-- **First-order characterization of concavity** (Theorem 11, concave dual). -/
theorem concaveOn_iff_tangent_le {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    ConcaveOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + ⟪g x, y - x⟫_ℝ := by
  rw [← neg_convexOn_iff]
  have hneg := convexOn_iff_tangent_le hs (f := -f) (g := -g) fun x hx ↦ hasGradientAt_neg (hg x hx)
  refine hneg.trans (forall₄_congr fun x _ y _ ↦ ?_)
  simp only [Pi.neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- First-order characterization of strict convexity. -/
theorem strictConvexOn_iff_tangent_lt {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrictConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f x + ⟪g x, y - x⟫_ℝ < f y :=
  strictConvexOn_iff_tangent_lt_of_hasGradientAt hs hg

/-- First-order characterization of strict concavity. -/
theorem strictConcaveOn_iff_tangent_lt {s : Set E} (hs : Convex ℝ s) {f : E → ℝ} {g : E → E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrictConcaveOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → f y < f x + ⟪g x, y - x⟫_ℝ := by
  rw [← neg_strictConvexOn_iff]
  have hneg :=
    strictConvexOn_iff_tangent_lt hs (f := -f) (g := -g) fun x hx ↦ hasGradientAt_neg (hg x hx)
  refine hneg.trans (forall₅_congr fun x _ y _ _ ↦ ?_)
  simp only [Pi.neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- First-order characterization of `μ`-strong convexity. -/
theorem strongConvexOn_iff_tangent_le {s : Set E} (hs : Convex ℝ s) {μ : ℝ} {f : E → ℝ}
    {g : E → E} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConvexOn s μ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f x + ⟪g x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y :=
  strongConvexOn_iff_tangent_le_of_hasGradientAt hs hg

/-- First-order characterization of `μ`-strong concavity. -/
theorem strongConcaveOn_iff_tangent_le {s : Set E} (hs : Convex ℝ s) {μ : ℝ} {f : E → ℝ}
    {g : E → E} (hg : ∀ x ∈ s, HasGradientAt f (g x) x) :
    StrongConcaveOn s μ f ↔
      ∀ x ∈ s, ∀ y ∈ s, f y ≤ f x + ⟪g x, y - x⟫_ℝ - μ / 2 * ‖y - x‖ ^ 2 := by
  rw [strongConcaveOn_iff_strongConvexOn_neg,
    strongConvexOn_iff_tangent_le hs (f := -f) (g := -g) fun x hx ↦ hasGradientAt_neg (hg x hx)]
  refine forall₄_congr fun x _ y _ ↦ ?_
  simp only [Pi.neg_apply, inner_neg_left]
  constructor <;> intro h <;> linarith

/-- **Second-order Nesterov characterization of `μ`-strong convexity** on an open convex set `s`:
`StrongConvexOn s μ f ↔ ∀ x ∈ s, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪Hess x v, v⟫_ℝ`. -/
theorem strongConvexOn_on_open_iff_hessian_ge {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    {μ : ℝ} {f : E → ℝ} {g : E → E} {Hess : E → E →L[ℝ] E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) (hHess : ∀ x ∈ s, HasFDerivAt g (Hess x) x) :
    StrongConvexOn s μ f ↔ ∀ x ∈ s, ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪Hess x v, v⟫_ℝ := by
  rw [strongConvexOn_iff_convex]
  let φ : E → ℝ := fun x ↦ f x - μ / 2 * ‖x‖ ^ 2
  let gφ : E → E := fun x ↦ g x - μ • x
  have hφ_grad : ∀ x ∈ s, HasGradientAt φ (gφ x) x := fun x hx ↦ by
    have hfd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x hx)
    exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr (TauCeti.hasFDerivAt_sub_half_mul_norm_sq hfd)
  have hφ_diff : ∀ x ∈ s, DifferentiableAt ℝ φ x := fun x hx ↦ (hφ_grad x hx).differentiableAt
  have hgrad_eq : ∀ x ∈ s, gradient φ x = gφ x := fun x hx ↦ (hφ_grad x hx).gradient
  have hφ_hess : ∀ x ∈ s,
      HasFDerivAt (gradient φ) (Hess x - μ • ContinuousLinearMap.id ℝ E) x := by
    intro x hx
    have hev : gradient φ =ᶠ[𝓝 x] gφ :=
      Filter.mem_of_superset (hso.mem_nhds hx) fun y hy ↦ hgrad_eq y hy
    have hsm : HasFDerivAt (fun y : E ↦ μ • y) (μ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).const_smul μ)
    exact ((hHess x hx).sub hsm).congr_of_eventuallyEq hev
  have hinner_eq : ∀ x v : E,
      ⟪(Hess x - μ • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ = ⟪Hess x v, v⟫_ℝ - μ * ‖v‖ ^ 2 := by
    intro x v
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · intro hconv x hx v
    have hpos := hconv.isPositive_of_hasFDerivAt_gradient (hso.mem_nhds hx)
      (Filter.mem_of_superset (hso.mem_nhds hx) hφ_diff) (hφ_hess x hx)
    have h0 : 0 ≤ ⟪(Hess x - μ • ContinuousLinearMap.id ℝ E) v, v⟫_ℝ := by
      simpa only [RCLike.re_to_real, ContinuousLinearMap.coe_coe] using hpos.2 v
    rw [hinner_eq x v] at h0
    linarith
  · intro hge
    refine TauCeti.convexOn_of_hasFDerivAt_gradient hs hso hφ_diff hφ_hess fun x hx v ↦ ?_
    rw [hinner_eq x v]
    linarith [hge x hx v]

/-- **Second-order Nesterov characterization of `μ`-strong convexity** on `Set.univ`
(`Nesterov p. 65`): `StrongConvexOn univ μ f ↔ ∀ x v : E, μ * ‖v‖ ^ 2 ≤ ⟪Hess x v, v⟫_ℝ`. -/
theorem strongConvexOn_univ_iff_hessian_ge {μ : ℝ} {f : E → ℝ} {g : E → E}
    {Hess : E → E →L[ℝ] E} (hg : ∀ x : E, HasGradientAt f (g x) x)
    (hHess : ∀ x : E, HasFDerivAt g (Hess x) x) :
    StrongConvexOn univ μ f ↔ ∀ x v : E, μ * ‖v‖ ^ 2 ≤ ⟪Hess x v, v⟫_ℝ := by
  simpa using strongConvexOn_on_open_iff_hessian_ge convex_univ isOpen_univ
    (fun x _ ↦ hg x) (fun x _ ↦ hHess x)

/-- **Second-order Nesterov characterization of `μ`-strong concavity** on an open convex set `s`:
`StrongConcaveOn s μ f ↔ ∀ x ∈ s, ∀ v, ⟪Hess x v, v⟫_ℝ ≤ -(μ * ‖v‖ ^ 2)`. -/
theorem strongConcaveOn_on_open_iff_hessian_le {s : Set E} (hs : Convex ℝ s) (hso : IsOpen s)
    {μ : ℝ} {f : E → ℝ} {g : E → E} {Hess : E → E →L[ℝ] E}
    (hg : ∀ x ∈ s, HasGradientAt f (g x) x) (hHess : ∀ x ∈ s, HasFDerivAt g (Hess x) x) :
    StrongConcaveOn s μ f ↔ ∀ x ∈ s, ∀ v : E, ⟪Hess x v, v⟫_ℝ ≤ -(μ * ‖v‖ ^ 2) := by
  rw [strongConcaveOn_iff_strongConvexOn_neg,
    strongConvexOn_on_open_iff_hessian_ge hs hso (f := -f) (g := -g) (Hess := -Hess)
      (fun x hx ↦ hasGradientAt_neg (hg x hx)) (fun x hx ↦ (hHess x hx).neg)]
  refine forall₃_congr fun x _ v ↦ ?_
  have hneg_inner : ⟪(-Hess) x v, v⟫_ℝ = -⟪Hess x v, v⟫_ℝ := inner_neg_left (Hess x v) v
  rw [hneg_inner]
  constructor <;> intro h <;> linarith

/-- **Second-order Nesterov characterization of `μ`-strong concavity** on `Set.univ`:
`StrongConcaveOn univ μ f ↔ ∀ x v : E, ⟪Hess x v, v⟫_ℝ ≤ -(μ * ‖v‖ ^ 2)`. -/
theorem strongConcaveOn_univ_iff_hessian_le {μ : ℝ} {f : E → ℝ} {g : E → E}
    {Hess : E → E →L[ℝ] E} (hg : ∀ x : E, HasGradientAt f (g x) x)
    (hHess : ∀ x : E, HasFDerivAt g (Hess x) x) :
    StrongConcaveOn univ μ f ↔ ∀ x v : E, ⟪Hess x v, v⟫_ℝ ≤ -(μ * ‖v‖ ^ 2) := by
  simpa using strongConcaveOn_on_open_iff_hessian_le convex_univ isOpen_univ
    (fun x _ ↦ hg x) (fun x _ ↦ hHess x)

end ConvexFirstAndSecondOrder

section QuadraticRegularization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding `(μ / 2) * ‖x‖ ^ 2` to a convex function makes it `μ`-strongly convex. -/
theorem strongConvexOn_add_half_norm_sq {s : Set E} {μ : ℝ} {f : E → ℝ} (hf : ConvexOn ℝ s f) :
    StrongConvexOn s μ (fun x ↦ f x + μ / 2 * ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  simpa only [add_sub_cancel_right] using hf

/-- Subtracting `(μ / 2) * ‖x‖ ^ 2` from a concave function makes it `μ`-strongly concave. -/
theorem strongConcaveOn_sub_half_norm_sq {s : Set E} {μ : ℝ} {f : E → ℝ} (hf : ConcaveOn ℝ s f) :
    StrongConcaveOn s μ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) := by
  rw [strongConcaveOn_iff_convex]
  simpa only [sub_add_cancel] using hf

end QuadraticRegularization

/-! ### 2. Fan and Sion Minimax Theorems (`appendix/background_games.tex:8`) -/

section MinimaxBackground

/-- **Ky Fan 1953 / Kneser Minimax Theorem** (real-valued attainment form,
`appendix/background_games.tex:8, Fan's minimax theorem`): delegating directly to
`Optimization.fan_minimax` on the transposed payoff `Function.swap f`. -/
theorem kneserFan_exists_sSup_eq_maximinValue {E F : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    ∃ xStar ∈ X, sSup ((fun y ↦ f xStar y) '' Y) = GameTheory.maximinValue X Y f ∧
      GameTheory.maximinValue X Y f = GameTheory.minimaxValue X Y f := by
  have hclike : Optimization.IsConcaveLikeOn Y X (Function.swap f) :=
    Optimization.isConcaveLikeOn_iff.mpr fun y₁ hy₁ y₂ hy₂ t ht ↦
      ⟨t • y₁ + (1 - t) • y₂, hY_conv hy₁ hy₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _),
        fun x hx ↦ (hconc x hx).2 hy₁ hy₂ ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel _ _)⟩
  have hvlike : Optimization.IsConvexLikeOn Y X (Function.swap f) :=
    Optimization.IsConvexLikeOn.of_convexOn hconv
  rw [GameTheory.maximinValue_def, GameTheory.minimaxValue_def]
  exact Optimization.fan_minimax hY_ne hX_ne hX_comp hbdd_above hlsc hclike hvlike

/-- **Ky Fan 1953 / Kneser Minimax Theorem** (real-valued equality form,
`appendix/background_games.tex:8, Fan's minimax theorem`):
`GameTheory.maximinValue X Y f = GameTheory.minimaxValue X Y f`. -/
theorem kneserFan_minimax_real {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hX_ne : X.Nonempty) (hX_comp : IsCompact X) (hY_ne : Y.Nonempty) (hY_conv : Convex ℝ Y)
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ f x y) X)
    (hconv : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y))
    (hconc : ∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y))
    (hbdd_above : ∀ x ∈ X, BddAbove ((fun y ↦ f x y) '' Y)) :
    GameTheory.maximinValue X Y f = GameTheory.minimaxValue X Y f :=
  (kneserFan_exists_sSup_eq_maximinValue hX_ne hX_comp hY_ne hY_conv hlsc hconv hconc
    hbdd_above).choose_spec.2.2

/-- Sion minimax equality (real-valued form) delegating to `SionMinimax`. -/
theorem sion_minimax_real {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace F] [AddCommGroup F]
    [Module ℝ F] [IsTopologicalAddGroup F] [ContinuousSMul ℝ F] {X : Set E} {Y : Set F}
    {L : E → F → ℝ} (hX_ne : X.Nonempty) (hY_ne : Y.Nonempty) (hY_comp : IsCompact Y)
    (hbdd_below : ∀ y ∈ Y, BddBelow ((fun x ↦ L x y) '' X))
    (hlsc : ∀ y ∈ Y, LowerSemicontinuousOn (fun x ↦ L x y) X)
    (hqconv : ∀ y ∈ Y, QuasiconvexOn ℝ X (fun x ↦ L x y))
    (husc : ∀ x ∈ X, UpperSemicontinuousOn (fun y ↦ L x y) Y)
    (hqconc : ∀ x ∈ X, QuasiconcaveOn ℝ Y (fun y ↦ L x y)) :
    GameTheory.maximinValue X Y L = GameTheory.minimaxValue X Y L :=
  Optimization.maximinValue_eq_minimaxValue_of_quasiconvexOn
    hX_ne hY_ne hY_comp hbdd_below hlsc hqconv husc hqconc

end MinimaxBackground

end Papers.arxiv_2101_05248
