module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, He Wang, Jie Lu, "Distributed
   Optimization with Coupling Constraints", arXiv:2102.12989, https://arxiv.org/abs/2102.12989.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.Analysis.Convex.FenchelIntrinsic
public import TauCeti.Analysis.Convex.EffectiveDomain
public import Papers.arxiv_2102_12989.LiftedProblem

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Assumption 2, Descent Lemma, Proposition 1, and Geometric Multipliers

Formalizes Assumption 2 (`asm:prob`), the convex descent lemma on `dom(h)`, Proposition 1(a)–(e)
(`prop:propertyofproby`), and the geometric multiplier `(28)` (`eq:ystarminimum`) for
`arXiv:2102.12989`. Main declarations: `SeparatedProblem.ProbAssm`, `convex_epigraph_liftH`,
`convex_liftDom`, `convexOn_liftF`, `convexOn_liftH_toReal`, `convexOn_liftObjReal`,
`differentiableAt_liftF`, `gradient_liftF_eq`, `liftF_grad_lipschitz`, `liftF_sub_add_inner_le`,
`liftF_le_add_inner_add_quad`, `liftGLipConst`, `liftGLipConst_pos`, `liftG_convexOn_coord`,
`liftG_lipschitz`, `yStar`, `yStar_isLiftedFeasible`, `yStar_isMinOn`, `IsGeometricMultiplier`,
`IsGeometricMultiplier.compl_slackness`, `exists_isGeometricMultiplier`. Errata: None.
-/

public section

namespace Papers.arxiv_2102_12989

open Filter Set
open scoped BigOperators Gradient InnerProductSpace Matrix Topology

/-! ### 1. Problem Assumptions (`asm:prob`) -/

section ProblemAssumptions

/-- Standing convexity, smoothness, Lipschitz, solvability, and Slater assumptions on the
separated convex optimization problem. -/
structure SeparatedProblem.ProbAssm {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ}
    {pTilde mTilde : ℕ} {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS) where
  /-- Each nonsmooth term `h_i` is proper from below (`h_i(x_i) ≠ ⊥`). -/
  h_ne_bot : ∀ i x, P.h i x ≠ ⊥
  /-- Each effective domain `dom(h_i) = {x | h_i(x) ≠ ⊤}` is convex. -/
  dom_convex : ∀ i, Convex ℝ {x | P.h i x ≠ ⊤}
  /-- Each smooth objective component `f_i` is convex on `dom(h_i)`. -/
  f_convex : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (P.f i)
  /-- Each nonsmooth objective component `(h_i).toReal` is convex on `dom(h_i)`. -/
  h_convex : ∀ i, ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.h i x).toReal)
  /-- Uniform gradient Lipschitz constant `L_f > 0` for the `f_i`. -/
  Lf : ℝ
  /-- Positivity of `L_f`. -/
  Lf_pos : 0 < Lf
  /-- Each `f_i` is differentiable on `dom(h_i)`. -/
  f_diff : ∀ i, ∀ x, P.h i x ≠ ⊤ → DifferentiableAt ℝ (P.f i) x
  /-- Each `∇ f_i` is `L_f`-Lipschitz on `dom(h_i)`. -/
  f_grad_lipschitz : ∀ i, ∀ x, P.h i x ≠ ⊤ → ∀ y, P.h i y ≠ ⊤ →
    ‖∇ (P.f i) x - ∇ (P.f i) y‖ ≤ Lf * ‖x - y‖
  /-- Uniform Lipschitz constant `L_g > 0` for the dense inequality functions `g_i`. -/
  Lg : ℝ
  /-- Positivity of `L_g`. -/
  Lg_pos : 0 < Lg
  /-- Every coordinate of each `g_i` is convex on `dom(h_i)`. -/
  g_convex : ∀ i (ℓ : Fin pTilde), ConvexOn ℝ {x | P.h i x ≠ ⊤} (fun x ↦ (P.g i x).ofLp ℓ)
  /-- Each dense inequality map `g_i` is `L_g`-Lipschitz on `dom(h_i)`. -/
  g_lipschitz : ∀ i, ∀ x, P.h i x ≠ ⊤ → ∀ y, P.h i y ≠ ⊤ →
    ‖P.g i x - P.g i y‖ ≤ Lg * ‖x - y‖
  /-- Uniform Lipschitz constant `L_{g^s} > 0` for the sparse inequality functions `g_{ij}^s`. -/
  Lgs : ℝ
  /-- Positivity of `L_{g^s}`. -/
  Lgs_pos : 0 < Lgs
  /-- Every coordinate of each `g_{ij}^s` is convex on `dom(h_j)`. -/
  gS_convex : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ ℓ : Fin (pS i),
    ConvexOn ℝ {x | P.h j x ≠ ⊤} (fun x ↦ (P.gS i j x).ofLp ℓ)
  /-- Each sparse inequality map `g_{ij}^s` is `L_{g^s}`-Lipschitz on `dom(h_j)`. -/
  gS_lipschitz : ∀ i ∈ P.V_in, ∀ j ∈ P.S_in i, ∀ x, P.h j x ≠ ⊤ → ∀ y, P.h j y ≠ ⊤ →
    ‖P.gS i j x - P.gS i j y‖ ≤ Lgs * ‖x - y‖
  /-- Optimal primal solution `x^\star` to the separated problem. -/
  xStar : XSpace V d
  /-- Feasibility of `x^\star`. -/
  xStar_feasible : P.IsFeasible xStar
  /-- Global optimality of `x^\star` on the feasible set. -/
  xStar_min : IsMinOn P.objReal {x | P.IsFeasible x} xStar
  /-- Slater strict-feasibility witness `\tilde{x}`. -/
  xTilde : XSpace V d
  /-- Each `\tilde{x}_i` belongs to the relative interior of `dom(h_i)`. -/
  xTilde_relint : ∀ i, xTilde i ∈ intrinsicInterior ℝ {x | P.h i x ≠ ⊤}
  /-- Strict dense inequality feasibility at `\tilde{x}`. -/
  xTilde_g : coordLT (∑ i : V, P.g i (xTilde i)) 0
  /-- Dense linear equality feasibility at `\tilde{x}`. -/
  xTilde_A : (∑ i : V, Matrix.toEuclideanLin (P.A i) (xTilde i)) = ∑ i : V, P.b i
  /-- Strict sparse inequality feasibility at `\tilde{x}`. -/
  xTilde_gS : ∀ i ∈ P.V_in, coordLT (∑ j ∈ P.S_in i, P.gS i j (xTilde j)) 0
  /-- Sparse linear equality feasibility at `\tilde{x}`. -/
  xTilde_AS : ∀ i ∈ P.V_eq,
    (∑ j ∈ P.S_eq i, Matrix.toEuclideanLin (P.AS i j) (xTilde j)) = P.bS i

end ProblemAssumptions

private lemma norm_sub_sq_weighted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (a b : E) :
    ‖a - b‖ ^ 2 ≤ (1 + (c ^ 2)⁻¹) * ‖a‖ ^ 2 + (1 + c ^ 2) * ‖b‖ ^ 2 := by
  rw [norm_sub_sq_real a b]
  linarith [show -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ by
      simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-a) b,
    show 0 ≤ (c ^ 2)⁻¹ * ‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + c ^ 2 * ‖b‖ ^ 2 by
      convert sq_nonneg (c⁻¹ * ‖a‖ - c * ‖b‖) using 1; field_simp [hc.ne']; ring]

section Prop1

variable {V : Type*} [Fintype V] [DecidableEq V] {d : V → ℕ} {pTilde mTilde : ℕ}
  {pS mS : V → ℕ} (P : SeparatedProblem V d pTilde mTilde pS mS)

/-! ### 2. Proposition 1(a): Effective Domain and Objective Convexity -/

/-- Convexity of the real epigraph `{ (y, r) | P.liftH y ≤ r }` of the lifted nonsmooth term. -/
theorem SeparatedProblem.convex_epigraph_liftH (PA : P.ProbAssm) :
    Convex ℝ {p : YSpace V d pTilde × ℝ | P.liftH p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ (hr₁ : P.liftH y₁ ≤ (r₁ : EReal))
    ⟨y₂, r₂⟩ (hr₂ : P.liftH y₂ ≤ (r₂ : EReal)) a b ha hb hab
  have hy₁ : y₁ ∈ P.liftDom :=
    (P.liftH_ne_top_iff PA.h_ne_bot y₁).1 (ne_top_of_le_ne_top (EReal.coe_ne_top _) hr₁)
  have hy₂ : y₂ ∈ P.liftDom :=
    (P.liftH_ne_top_iff PA.h_ne_bot y₂).1 (ne_top_of_le_ne_top (EReal.coe_ne_top _) hr₂)
  have hy : a • y₁ + b • y₂ ∈ P.liftDom := P.mem_liftDom_iff.2 fun i ↦ by
    simpa [map_add, map_smul] using
      PA.dom_convex i (P.mem_liftDom_iff.1 hy₁ i) (P.mem_liftDom_iff.1 hy₂ i) ha hb hab
  have hle : ∀ {y : YSpace V d pTilde} {r : ℝ}, P.liftH y ≤ (r : EReal) →
      (P.liftH y).toReal ≤ r := fun {y r} hr ↦ by
    simpa using EReal.toReal_le_toReal hr (P.liftH_ne_bot PA.h_ne_bot y) (EReal.coe_ne_top _)
  have hsum : (P.liftH (a • y₁ + b • y₂)).toReal ≤ a * r₁ + b * r₂ := by
    rw [P.liftH_toReal_eq_sum PA.h_ne_bot hy]
    have h1 : ∑ i : V, (P.h i (yToX (a • y₁ + b • y₂) i)).toReal ≤
        ∑ i : V, (a * (P.h i (yToX y₁ i)).toReal + b * (P.h i (yToX y₂ i)).toReal) :=
      Finset.sum_le_sum fun i _ ↦ by
        simpa [map_add, map_smul, smul_eq_mul] using
          (PA.h_convex i).2 (P.mem_liftDom_iff.1 hy₁ i) (P.mem_liftDom_iff.1 hy₂ i) ha hb hab
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← P.liftH_toReal_eq_sum PA.h_ne_bot hy₁, ← P.liftH_toReal_eq_sum PA.h_ne_bot hy₂] at h1
    nlinarith [hle hr₁, hle hr₂]
  change P.liftH (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal)
  rw [← EReal.coe_toReal ((P.liftH_ne_top_iff PA.h_ne_bot _).2 hy)
    (P.liftH_ne_bot PA.h_ne_bot _)]
  exact EReal.coe_le_coe_iff.2 hsum

/-- Convexity of the lifted effective domain `P.liftDom`. -/
theorem SeparatedProblem.convex_liftDom (PA : P.ProbAssm) : Convex ℝ P.liftDom :=
  (Set.ext (P.liftH_ne_top_iff PA.h_ne_bot) :
      {y : YSpace V d pTilde | P.liftH y ≠ ⊤} = P.liftDom) ▸
    TauCeti.convex_setOf_ne_top (P.convex_epigraph_liftH PA)

/-- Convexity of the smooth lifted objective `P.liftF` on `P.liftDom`. -/
theorem SeparatedProblem.convexOn_liftF (PA : P.ProbAssm) : ConvexOn ℝ P.liftDom P.liftF := by
  refine ⟨P.convex_liftDom PA, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩; simp only [P.liftF_def]
  have h1 : ∑ i : V, P.f i (yToX (a • y₁ + b • y₂) i) ≤
      ∑ i : V, (a * P.f i (yToX y₁ i) + b * P.f i (yToX y₂ i)) := Finset.sum_le_sum fun i _ ↦ by
    simpa [map_add, map_smul, smul_eq_mul] using
      (PA.f_convex i).2 (P.mem_liftDom_iff.1 hy₁ i) (P.mem_liftDom_iff.1 hy₂ i) ha hb hab
  simpa [Finset.sum_add_distrib, Finset.mul_sum, smul_eq_mul] using h1

/-- Convexity of the real representative `y ↦ (P.liftH y).toReal` on `P.liftDom`. -/
theorem SeparatedProblem.convexOn_liftH_toReal (PA : P.ProbAssm) :
    ConvexOn ℝ P.liftDom (fun y ↦ (P.liftH y).toReal) :=
  (Set.ext (P.liftH_ne_top_iff PA.h_ne_bot) :
      {y : YSpace V d pTilde | P.liftH y ≠ ⊤} = P.liftDom) ▸
    TauCeti.convexOn_toReal (P.convex_epigraph_liftH PA) (P.liftH_ne_bot PA.h_ne_bot)

/-- Convexity of the composite real objective `P.liftObjReal` on `P.liftDom`. -/
theorem SeparatedProblem.convexOn_liftObjReal (PA : P.ProbAssm) :
    ConvexOn ℝ P.liftDom P.liftObjReal :=
  (funext P.liftObjReal_def : P.liftObjReal = _) ▸
    (P.convexOn_liftF PA).add (P.convexOn_liftH_toReal PA)

/-! ### 3. Proposition 1(b) and Convex Descent Lemma on `dom(h)` -/

private lemma hasGradientAt_liftF (PA : P.ProbAssm) {y : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) :
    HasGradientAt P.liftF (mkY (WithLp.toLp 2 (fun i ↦ ∇ (P.f i) (yToX y i)), 0)) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let π : ∀ i : V, YSpace V d pTilde →L[ℝ] EuclideanSpace ℝ (Fin (d i)) := fun i ↦
    { toFun := fun z ↦ yToX z i, map_add' := fun _ _ ↦ by simp [map_add],
      map_smul' := fun _ _ ↦ by simp [map_smul],
      cont := (PiLp.continuous_apply 2 _ i).comp yToX.continuous }
  have hsum : HasFDerivAt P.liftF
      (∑ i : V, (InnerProductSpace.toDual ℝ _ (∇ (P.f i) (yToX y i))).comp (π i)) y := by
    rw [show P.liftF = fun z ↦ ∑ i : V, P.f i (yToX z i) from funext P.liftF_def]
    exact HasFDerivAt.fun_sum fun i _ ↦
      (PA.f_diff i _ (P.mem_liftDom_iff.1 hy i)).hasGradientAt.hasFDerivAt.comp y (π i).hasFDerivAt
  convert hsum using 1; ext w
  rw [InnerProductSpace.toDual_apply_apply, ySpace_inner_eq, yToX_mkY, yToT_mkY,
    inner_zero_left, add_zero, PiLp.inner_apply]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]; rfl

/-- Differentiability of `P.liftF` at every point `y ∈ P.liftDom`. -/
theorem SeparatedProblem.differentiableAt_liftF (PA : P.ProbAssm) {y : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) : DifferentiableAt ℝ P.liftF y :=
  (hasGradientAt_liftF P PA hy).differentiableAt

/-- Explicit block formula `∇ P.liftF y = mkY (i ↦ ∇ f_i(x_i), 0)` on `P.liftDom`. -/
theorem SeparatedProblem.gradient_liftF_eq (PA : P.ProbAssm) {y : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) :
    ∇ P.liftF y = mkY (WithLp.toLp 2 (fun i ↦ ∇ (P.f i) (yToX y i)), 0) :=
  (hasGradientAt_liftF P PA hy).gradient

/-- Lipschitz continuity of `∇ P.liftF` on `P.liftDom` with constant `PA.Lf`. -/
theorem SeparatedProblem.liftF_grad_lipschitz (PA : P.ProbAssm) {y y' : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) (hy' : y' ∈ P.liftDom) :
    ‖∇ P.liftF y - ∇ P.liftF y'‖ ≤ PA.Lf * ‖y - y'‖ := by
  have hdiff : ∇ P.liftF y - ∇ P.liftF y' =
      mkY (WithLp.toLp 2 (fun i ↦ ∇ (P.f i) (yToX y i) - ∇ (P.f i) (yToX y' i)), 0) := by
    rw [P.gradient_liftF_eq PA hy, P.gradient_liftF_eq PA hy', ← map_sub]; congr 1; ext i <;> simp
  refine le_of_sq_le_sq ?_ (mul_nonneg PA.Lf_pos.le (norm_nonneg _))
  rw [hdiff, ySpace_norm_sq, yToX_mkY, yToT_mkY, norm_zero, zero_pow (by decide), add_zero,
    PiLp.norm_sq_eq_of_L2, mul_pow]
  calc ∑ i : V, ‖∇ (P.f i) (yToX y i) - ∇ (P.f i) (yToX y' i)‖ ^ 2
      ≤ ∑ i : V, PA.Lf ^ 2 * ‖yToX (y - y') i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        simpa [mul_pow, map_sub] using pow_le_pow_left₀ (norm_nonneg _)
          (PA.f_grad_lipschitz i _ (P.mem_liftDom_iff.1 hy i) _ (P.mem_liftDom_iff.1 hy' i)) 2
    _ = PA.Lf ^ 2 * ‖yToX (y - y')‖ ^ 2 := by rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
    _ ≤ PA.Lf ^ 2 * ‖y - y'‖ ^ 2 := by
        rw [ySpace_norm_sq (y - y')]; nlinarith [sq_nonneg PA.Lf, sq_nonneg ‖yToT (y - y')‖]

/-- First-order convexity lower bound for `P.liftF` on `P.liftDom`. -/
theorem SeparatedProblem.liftF_sub_add_inner_le (PA : P.ProbAssm) {y y' : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) (hy' : y' ∈ P.liftDom) :
    P.liftF y + ⟪∇ P.liftF y, y' - y⟫_ℝ ≤ P.liftF y' := by
  linarith [Optimization.inner_gradient_sub_le_of_convexOn (P.convexOn_liftF PA) hy hy'
    (P.differentiableAt_liftF PA hy)]

/-- Quadratic descent upper bound for `P.liftF` on `P.liftDom`. -/
theorem SeparatedProblem.liftF_le_add_inner_add_quad (PA : P.ProbAssm) {y y' : YSpace V d pTilde}
    (hy : y ∈ P.liftDom) (hy' : y' ∈ P.liftDom) :
    P.liftF y' ≤ P.liftF y + ⟪∇ P.liftF y, y' - y⟫_ℝ + (PA.Lf / 2) * ‖y' - y‖ ^ 2 := by
  let γ : ℝ → YSpace V d pTilde := AffineMap.lineMap y y'
  let F : ℝ → ℝ := fun t ↦ P.liftF (γ t)
  let B : ℝ → ℝ := fun t ↦
    P.liftF y + t * ⟪∇ P.liftF y, y' - y⟫_ℝ + (PA.Lf / 2) * t ^ 2 * ‖y' - y‖ ^ 2
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ P.liftDom :=
    fun _ ht ↦ (P.convex_liftDom PA).mapsTo_lineMap hy hy' ht
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F ⟪∇ P.liftF (γ t), y' - y⟫_ℝ t := fun t ht ↦ by
    simpa [F, γ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      (P.differentiableAt_liftF PA (hγ t ht)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t
        (AffineMap.hasDerivAt_lineMap (a := y) (b := y') (x := t))
  have hBd : ∀ t : ℝ, HasDerivAt B (⟪∇ P.liftF y, y' - y⟫_ℝ + PA.Lf * t * ‖y' - y‖ ^ 2) t :=
    fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ P.liftF y + s * ⟪∇ P.liftF y, y' - y⟫_ℝ)
          ⟪∇ P.liftF y, y' - y⟫_ℝ t := by
        simpa using ((hasDerivAt_id t).mul_const ⟪∇ P.liftF y, y' - y⟫_ℝ).const_add (P.liftF y)
      have h2 : HasDerivAt (fun s : ℝ ↦ (PA.Lf / 2) * s ^ 2 * ‖y' - y‖ ^ 2)
          (PA.Lf * t * ‖y' - y‖ ^ 2) t := by
        convert ((hasDerivAt_pow 2 t).const_mul (PA.Lf / 2)).mul_const (‖y' - y‖ ^ 2) using 1; ring
      exact h1.add h2
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪∇ P.liftF (γ t), y' - y⟫_ℝ ≤ ⟪∇ P.liftF y, y' - y⟫_ℝ + PA.Lf * t * ‖y' - y‖ ^ 2 :=
    fun t ht ↦ by
      have hseg : γ t - y = t • (y' - y) := by simp [γ, AffineMap.lineMap_apply_module]; module
      have hlip : ‖∇ P.liftF (γ t) - ∇ P.liftF y‖ ≤ PA.Lf * (t * ‖y' - y‖) := by
        simpa [hseg, norm_smul, Real.norm_of_nonneg ht.1] using
          P.liftF_grad_lipschitz PA (hγ t (Ico_subset_Icc_self ht)) hy
      have hcs := (real_inner_le_norm (∇ P.liftF (γ t) - ∇ P.liftF y) (y' - y)).trans
        (mul_le_mul_of_nonneg_right hlip (norm_nonneg _))
      rw [inner_sub_left] at hcs; linarith
  simpa [F, B, γ] using image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hFd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hFd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [F, B, γ])
    (fun t _ ↦ (hBd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hBd t).hasDerivWithinAt) hbd (right_mem_Icc.2 zero_le_one)

/-! ### 4. Proposition 1(c): Convexity and Lipschitz Continuity of `G(y)` -/

/-- Lipschitz constant `L` of the stacked inequality map `P.liftG` on `P.liftDom`. -/
noncomputable def SeparatedProblem.liftGLipConst [Nonempty V] (PA : P.ProbAssm) : ℝ :=
  Real.sqrt (↑(Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
      ∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j), (P.S_in j).card) * PA.Lgs ^ 2 +
    1 + PA.Lg ^ 2)

theorem SeparatedProblem.liftGLipConst_def [Nonempty V] (PA : P.ProbAssm) :
    P.liftGLipConst PA = Real.sqrt (↑(Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
        ∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j), (P.S_in j).card) * PA.Lgs ^ 2 +
      1 + PA.Lg ^ 2) := by
  rw [SeparatedProblem.liftGLipConst]

/-- Positivity `0 < L` of the Lipschitz constant of `P.liftG`. -/
theorem SeparatedProblem.liftGLipConst_pos [Nonempty V] (PA : P.ProbAssm) :
    0 < P.liftGLipConst PA := by
  rw [liftGLipConst_def, Real.sqrt_pos]; positivity

/-- Coordinatewise convexity of every entry of `P.liftG` on `P.liftDom`. -/
theorem SeparatedProblem.liftG_convexOn_coord (PA : P.ProbAssm) :
    (∀ (i : V) (ℓ : Fin pTilde), ConvexOn ℝ P.liftDom (fun y ↦ ((P.liftG y i).fst).ofLp ℓ)) ∧
    (∀ (i : V) (ℓ : Fin (qExtraDim P.V_in pS i)),
      ConvexOn ℝ P.liftDom (fun y ↦ ((P.liftG y i).snd).ofLp ℓ)) := by
  refine ⟨fun i ℓ ↦ ⟨P.convex_liftDom PA, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩,
    fun i ℓ ↦ ⟨P.convex_liftDom PA, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩⟩
  · have hg := (PA.g_convex i ℓ).2 (P.mem_liftDom_iff.1 hy₁ i) (P.mem_liftDom_iff.1 hy₂ i)
      ha hb hab
    simp only [liftG_apply, liftGi_fst, PiLp.sub_apply, map_add, map_smul, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul] at hg ⊢; linarith
  · by_cases hi : i ∈ P.V_in
    · simp only [liftG_apply, P.liftGi_snd_of_mem hi, WithLp.ofLp_sum, Finset.sum_apply,
        smul_eq_mul]
      have h1 : ∑ j ∈ P.S_in i, (P.gS i j (yToX (a • y₁ + b • y₂) j)).ofLp
            (Fin.cast (qExtraDim_of_mem hi) ℓ) ≤
          ∑ j ∈ P.S_in i, (a * (P.gS i j (yToX y₁ j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ) +
            b * (P.gS i j (yToX y₂ j)).ofLp (Fin.cast (qExtraDim_of_mem hi) ℓ)) :=
        Finset.sum_le_sum fun j hj ↦ by
          simpa [map_add, map_smul, smul_eq_mul] using
            (PA.gS_convex i hi j hj (Fin.cast (qExtraDim_of_mem hi) ℓ)).2
              (P.mem_liftDom_iff.1 hy₁ j) (P.mem_liftDom_iff.1 hy₂ j) ha hb hab
      simpa [Finset.sum_add_distrib, Finset.mul_sum] using h1
    · simp [P.liftGi_snd_of_notMem hi]

/-- Global `L`-Lipschitz continuity of `P.liftG` on `P.liftDom`. -/
theorem SeparatedProblem.liftG_lipschitz [Nonempty V] (PA : P.ProbAssm)
    {y y' : YSpace V d pTilde} (hy : y ∈ P.liftDom) (hy' : y' ∈ P.liftDom) :
    ‖P.liftG y - P.liftG y'‖ ≤ P.liftGLipConst PA * ‖y - y'‖ := by
  let M : ℕ := Finset.univ.sup' Finset.univ_nonempty fun i : V ↦
    ∑ j ∈ P.V_in.filter (fun j ↦ i ∈ P.S_in j), (P.S_in j).card
  have hdense : ∑ i : V, ‖(P.liftGi i y).fst - (P.liftGi i y').fst‖ ^ 2 ≤
      (1 + PA.Lg ^ 2) * ‖y - y'‖ ^ 2 := by
    have hs : ∑ i : V, ‖(P.liftGi i y).fst - (P.liftGi i y').fst‖ ^ 2 ≤
        ∑ i : V, (1 + PA.Lg ^ 2) * (‖yToX (y - y') i‖ ^ 2 + ‖yToT (y - y') i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        have ha : ‖P.g i (yToX y i) - P.g i (yToX y' i)‖ ≤ PA.Lg * ‖yToX (y - y') i‖ := by
          simpa [map_sub] using
            PA.g_lipschitz i _ (P.mem_liftDom_iff.1 hy i) _ (P.mem_liftDom_iff.1 hy' i)
        have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2)
          (by positivity : 0 ≤ 1 + (PA.Lg ^ 2)⁻¹)
        rw [mul_pow, ← mul_assoc, show (1 + (PA.Lg ^ 2)⁻¹) * PA.Lg ^ 2 = 1 + PA.Lg ^ 2 by
          field_simp [PA.Lg_pos.ne']; ring] at hp
        have hwt := norm_sub_sq_weighted PA.Lg_pos (P.g i (yToX y i) - P.g i (yToX y' i))
          (yToT (y - y') i)
        rw [show (P.liftGi i y).fst - (P.liftGi i y').fst =
            (P.g i (yToX y i) - P.g i (yToX y' i)) - yToT (y - y') i by
          simp only [liftGi_fst, map_sub, PiLp.sub_apply]; abel]; linarith
    simpa only [← Finset.mul_sum, Finset.sum_add_distrib, ← PiLp.norm_sq_eq_of_L2,
      ← ySpace_norm_sq] using hs
  have hsparse : ∑ i : V, ‖(P.liftGi i y).snd - (P.liftGi i y').snd‖ ^ 2 ≤
      ↑M * PA.Lgs ^ 2 * ‖y - y'‖ ^ 2 := by
    let Δ := fun i j ↦ P.gS i j (yToX y j) - P.gS i j (yToX y' j)
    calc ∑ i : V, ‖(P.liftGi i y).snd - (P.liftGi i y').snd‖ ^ 2
        = ∑ i ∈ P.V_in, ‖(P.liftGi i y).snd - (P.liftGi i y').snd‖ ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ P.V_in)
            fun i _ hi ↦ by simp [P.liftGi_snd_of_notMem hi]).symm
      _ ≤ ∑ i ∈ P.V_in, ((P.S_in i).card : ℝ) *
            ∑ j ∈ P.S_in i, PA.Lgs ^ 2 * ‖yToX (y - y') j‖ ^ 2 := Finset.sum_le_sum fun i hi ↦ by
          have heq : ‖(P.liftGi i y).snd - (P.liftGi i y').snd‖ ^ 2 =
              ‖∑ j ∈ P.S_in i, Δ i j‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
            exact Fintype.sum_equiv (Fin.castOrderIso (qExtraDim_of_mem hi)).toEquiv _ _
              fun ℓ ↦ by simp [Δ, P.liftGi_snd_of_mem hi, Finset.sum_sub_distrib]
          have hlip : ∑ j ∈ P.S_in i, ‖Δ i j‖ ^ 2 ≤
              ∑ j ∈ P.S_in i, PA.Lgs ^ 2 * ‖yToX (y - y') j‖ ^ 2 := Finset.sum_le_sum fun j hj ↦ by
            simpa [Δ, map_sub, mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
              (PA.gS_lipschitz i hi j hj _ (P.mem_liftDom_iff.1 hy j) _
                (P.mem_liftDom_iff.1 hy' j)) 2
          rw [heq]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (P.S_in i) (Δ i)) 2).trans
            (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left hlip (Nat.cast_nonneg _)))
      _ = ∑ j : V, ↑(∑ i ∈ P.V_in.filter (fun i ↦ j ∈ P.S_in i), (P.S_in i).card) *
            PA.Lgs ^ 2 * ‖yToX (y - y') j‖ ^ 2 := by
          trans ∑ i ∈ P.V_in, ∑ j : V, if j ∈ P.S_in i then
            ((P.S_in i).card : ℝ) * (PA.Lgs ^ 2 * ‖yToX (y - y') j‖ ^ 2) else 0
          · exact Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter]
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [Finset.sum_ite, Finset.sum_mul, mul_assoc]
      _ ≤ ↑M * PA.Lgs ^ 2 * ‖yToX (y - y')‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
          have hM : (∑ i ∈ P.V_in.filter (fun i ↦ j ∈ P.S_in i), (P.S_in i).card) ≤ M :=
            Finset.le_sup' (fun k : V ↦
              ∑ i ∈ P.V_in.filter (fun i ↦ k ∈ P.S_in i), (P.S_in i).card) (Finset.mem_univ j)
          gcongr
      _ ≤ ↑M * PA.Lgs ^ 2 * ‖y - y'‖ ^ 2 := mul_le_mul_of_nonneg_left
          (by rw [ySpace_norm_sq (y - y')]; linarith [sq_nonneg ‖yToT (y - y')‖]) (by positivity)
  refine le_of_sq_le_sq ?_ (mul_nonneg (P.liftGLipConst_pos PA).le (norm_nonneg _))
  have hsplit : ‖P.liftG y - P.liftG y'‖ ^ 2 =
      ∑ i : V, ‖(P.liftGi i y).fst - (P.liftGi i y').fst‖ ^ 2 +
        ∑ i : V, ‖(P.liftGi i y).snd - (P.liftGi i y').snd‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (x := P.liftG y - P.liftG y'), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (P.liftGi i y - P.liftGi i y')
  have hrad : (P.liftGLipConst PA) ^ 2 = ↑M * PA.Lgs ^ 2 + 1 + PA.Lg ^ 2 := by
    rw [liftGLipConst_def]; exact Real.sq_sqrt (by positivity)
  rw [hsplit, mul_pow, hrad]; linarith

/-! ### 5. Proposition 1(d)–(e): Lifted Solution and Geometric Multipliers `(28)` -/

/-- Canonical lifted optimal solution `y^\star = liftState(x^\star)` for Proposition 1(d). -/
noncomputable def SeparatedProblem.yStar (PA : P.ProbAssm) : YSpace V d pTilde :=
  P.liftState PA.xStar

theorem SeparatedProblem.yStar_def (PA : P.ProbAssm) :
    P.yStar PA = P.liftState PA.xStar := by rw [SeparatedProblem.yStar]

/-- Lifted feasibility of `P.yStar PA`. -/
theorem SeparatedProblem.yStar_isLiftedFeasible [Nonempty V] (PA : P.ProbAssm) :
    P.IsLiftedFeasible (P.yStar PA) := P.isLiftedFeasible_liftState PA.xStar_feasible

/-- Global optimality of `P.yStar PA` for the lifted problem `(11)`. -/
theorem SeparatedProblem.yStar_isMinOn [Nonempty V] (PA : P.ProbAssm) :
    IsMinOn P.liftObjReal {y | P.IsLiftedFeasible y} (P.yStar PA) :=
  (P.liftState_isMinOn PA.h_ne_bot PA.xStar_feasible PA.xStar_min).2

/-- Geometric multiplier predicate `(28)` (`eq:ystarminimum`) for the lifted problem at `yStar`. -/
def SeparatedProblem.IsGeometricMultiplier (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) : Prop :=
  QSpace.le 0 qStar ∧ ∀ y ∈ P.liftDom, P.liftObjReal yStar ≤ P.liftObjReal y +
    ⟪qStar, P.liftG y⟫_ℝ + ⟪uStar, kronOnesT V mTilde pTilde (P.denseB y - P.denseC)⟫_ℝ +
    ⟪vTildeStar, P.sparseB y - P.sparseC⟫_ℝ

theorem SeparatedProblem.isGeometricMultiplier_def (yStar : YSpace V d pTilde)
    (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
    (vTildeStar : VSeqSpace V P.V_eq mS) :
    P.IsGeometricMultiplier yStar qStar uStar vTildeStar = (QSpace.le 0 qStar ∧
      ∀ y ∈ P.liftDom, P.liftObjReal yStar ≤ P.liftObjReal y + ⟪qStar, P.liftG y⟫_ℝ +
        ⟪uStar, kronOnesT V mTilde pTilde (P.denseB y - P.denseC)⟫_ℝ +
        ⟪vTildeStar, P.sparseB y - P.sparseC⟫_ℝ) := by
  rw [SeparatedProblem.IsGeometricMultiplier]

@[simp, grind =]
theorem SeparatedProblem.isGeometricMultiplier_iff {yStar : YSpace V d pTilde}
    {qStar : QSpace V P.V_in pTilde pS} {uStar : LocalU mTilde pTilde}
    {vTildeStar : VSeqSpace V P.V_eq mS} :
    P.IsGeometricMultiplier yStar qStar uStar vTildeStar ↔ (QSpace.le 0 qStar ∧
      ∀ y ∈ P.liftDom, P.liftObjReal yStar ≤ P.liftObjReal y + ⟪qStar, P.liftG y⟫_ℝ +
        ⟪uStar, kronOnesT V mTilde pTilde (P.denseB y - P.denseC)⟫_ℝ +
        ⟪vTildeStar, P.sparseB y - P.sparseC⟫_ℝ) := by
  rw [SeparatedProblem.IsGeometricMultiplier]

/-- Complementary slackness `⟪q^\star, G(y^\star)⟫ = 0` for any geometric multiplier at a lifted
feasible point `y^\star`. -/
theorem SeparatedProblem.IsGeometricMultiplier.compl_slackness {yStar : YSpace V d pTilde}
    {qStar : QSpace V P.V_in pTilde pS} {uStar : LocalU mTilde pTilde}
    {vTildeStar : VSeqSpace V P.V_eq mS}
    (hgm : P.IsGeometricMultiplier yStar qStar uStar vTildeStar)
    (hfeas : P.IsLiftedFeasible yStar) : ⟪qStar, P.liftG yStar⟫_ℝ = 0 := by
  rcases hgm with ⟨hq, hmin⟩
  rcases P.isLiftedFeasible_iff.1 hfeas with ⟨hdom, hg, hB, hBs⟩
  have hn : 0 ≤ ⟪qStar, -P.liftG yStar⟫_ℝ := QSpace.inner_nonneg_of_le hq (QSpace.le_iff.2 fun i ↦
    ⟨coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hg i).1 ℓ,
     coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hg i).2 ℓ⟩)
  rw [inner_neg_right, neg_nonneg] at hn
  have hge0 := hmin yStar hdom; rw [hB, hBs, inner_zero_right, inner_zero_right] at hge0; linarith

private lemma liftState_xTilde_mem_intrinsicInterior (PA : P.ProbAssm) :
    P.liftState PA.xTilde ∈ intrinsicInterior ℝ P.liftDom := by
  set yTilde := P.liftState PA.xTilde
  have hyT_dom : yTilde ∈ P.liftDom := P.mem_liftDom_iff.2 fun i ↦ by
    simpa [yTilde] using intrinsicInterior_subset (PA.xTilde_relint i)
  have hspan_proj : ∀ (i : V) {y : YSpace V d pTilde},
      y ∈ affineSpan ℝ P.liftDom → yToX y i ∈ affineSpan ℝ {x | P.h i x ≠ ⊤} := fun i y hy ↦ by
    let π : YSpace V d pTilde →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d i)) :=
      { toFun := fun z ↦ yToX z i
        linear := { toFun := fun z ↦ yToX z i, map_add' := fun _ _ ↦ by simp [map_add],
                    map_smul' := fun _ _ ↦ by simp [map_smul] }
        map_vadd' := fun _ _ ↦ by simp [vadd_eq_add, map_add, add_comm] }
    exact (affineSpan_le.2 fun z hz ↦ subset_affineSpan ℝ _ (P.mem_liftDom_iff.1 hz i) :
      affineSpan ℝ P.liftDom ≤ (affineSpan ℝ {x | P.h i x ≠ ⊤}).comap π) hy
  have hev : ∀ i : V, ∀ᶠ y in 𝓝 yTilde,
      yToX y i ∈ affineSpan ℝ {x | P.h i x ≠ ⊤} → P.h i (yToX y i) ≠ ⊤ := fun i ↦ by
    have ht : Tendsto (fun y : YSpace V d pTilde ↦ yToX y i) (𝓝 yTilde) (𝓝 (PA.xTilde i)) := by
      have hc := ((PiLp.continuous_apply 2 _ i).comp yToX.continuous).continuousAt (x := yTilde)
      have hval : yToX yTilde i = PA.xTilde i := by simp [yTilde]
      rw [← hval]; exact hc.tendsto
    exact ht.eventually (TauCeti.mem_intrinsicInterior_iff_eventually.1 (PA.xTilde_relint i)).2
  refine TauCeti.mem_intrinsicInterior_iff_eventually.2 ⟨subset_affineSpan ℝ _ hyT_dom, ?_⟩
  filter_upwards [Filter.eventually_all.2 hev] with y hy hyspan
  exact P.mem_liftDom_iff.2 fun i ↦ hy i (hspan_proj i hyspan)

private lemma liftG_liftState_xTilde_lt_zero [Nonempty V] (PA : P.ProbAssm) :
    QSpace.lt (P.liftG (P.liftState PA.xTilde)) 0 := by
  rw [P.liftG_lt_zero_iff]; refine ⟨fun i ↦ coordLT_iff.2 fun ℓ ↦ ?_, fun i hi ↦ ?_⟩
  · simp only [P.yToX_liftState, P.yToT_liftState, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hgℓ : (∑ j : V, P.g j (PA.xTilde j)).ofLp ℓ < 0 := by
      simpa using coordLT_iff.1 PA.xTilde_g ℓ
    have hinv : 0 < ((Fintype.card V : ℝ)⁻¹) := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    linarith [mul_neg_of_pos_of_neg hinv hgℓ]
  · simpa [P.yToX_liftState] using PA.xTilde_gS i hi

private lemma eq_zero_of_QSpace_le_of_inner_lt_zero {q g : QSpace V P.V_in pTilde pS}
    (hq : QSpace.le 0 q) (hg : QSpace.lt g 0) (hinner : ⟪q, g⟫_ℝ = 0) : q = 0 := by
  have hnp1 : ∀ i ℓ, (g i).fst.ofLp ℓ * (q i).fst.ofLp ℓ ≤ 0 := fun i ℓ ↦
    mul_nonpos_of_nonpos_of_nonneg (coordLT_iff.1 (QSpace.lt_iff.1 hg i).1 ℓ).le
      (by simpa using coordLE_iff.1 (QSpace.le_iff.1 hq i).1 ℓ)
  have hnp2 : ∀ i ℓ, (g i).snd.ofLp ℓ * (q i).snd.ofLp ℓ ≤ 0 := fun i ℓ ↦
    mul_nonpos_of_nonpos_of_nonneg (coordLT_iff.1 (QSpace.lt_iff.1 hg i).2 ℓ).le
      (by simpa using coordLE_iff.1 (QSpace.le_iff.1 hq i).2 ℓ)
  have hpi : ∀ i : V, ⟪q i, g i⟫_ℝ ≤ 0 := fun i ↦ by
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    exact add_nonpos (Finset.sum_nonpos fun ℓ _ ↦ hnp1 i ℓ) (Finset.sum_nonpos fun ℓ _ ↦ hnp2 i ℓ)
  rw [PiLp.inner_apply] at hinner
  have hi0 := (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ hpi i).1 hinner
  refine PiLp.ext fun i ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    have hqi := hi0 i (Finset.mem_univ i) <;>
    rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_fst, WithLp.ofLp_snd,
      WithLp.ofLp_snd, PiLp.inner_apply, PiLp.inner_apply] at hqi <;>
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial] at hqi <;> ext ℓ
  · have hs := (Finset.sum_eq_zero_iff_of_nonpos fun ℓ _ ↦ hnp1 i ℓ).1 <| le_antisymm
      (Finset.sum_nonpos fun ℓ _ ↦ hnp1 i ℓ)
      (by linarith [Finset.sum_nonpos (s := Finset.univ) fun ℓ _ ↦ hnp2 i ℓ])
    exact (mul_eq_zero.1 (hs ℓ (Finset.mem_univ ℓ))).resolve_left
      (coordLT_iff.1 (QSpace.lt_iff.1 hg i).1 ℓ).ne
  · have hs := (Finset.sum_eq_zero_iff_of_nonpos fun ℓ _ ↦ hnp2 i ℓ).1 <| le_antisymm
      (Finset.sum_nonpos fun ℓ _ ↦ hnp2 i ℓ)
      (by linarith [Finset.sum_nonpos (s := Finset.univ) fun ℓ _ ↦ hnp1 i ℓ])
    exact (mul_eq_zero.1 (hs ℓ (Finset.mem_univ ℓ))).resolve_left
      (coordLT_iff.1 (QSpace.lt_iff.1 hg i).2 ℓ).ne

private lemma qSpace_le_zero_of_forall_inner_nonneg {qHat : QSpace V P.V_in pTilde pS}
    (h : ∀ q : QSpace V P.V_in pTilde pS, QSpace.le 0 q → 0 ≤ ⟪qHat, q⟫_ℝ) :
    QSpace.le 0 qHat := by
  classical
  refine QSpace.le_iff.2 fun i ↦ ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
  · let q : QSpace V P.V_in pTilde pS := WithLp.toLp 2 fun j ↦
      if j = i then WithLp.toLp 2 (WithLp.toLp 2 (fun k ↦ if k = ℓ then 1 else 0), 0) else 0
    have hq : QSpace.le 0 q := QSpace.le_iff.2 fun j ↦
      ⟨coordLE_iff.2 fun k ↦ by by_cases hj : j = i <;> simp [q, hj]; split_ifs <;> norm_num,
       coordLE_iff.2 fun k ↦ by dsimp [q]; split_ifs <;> simp⟩
    have hinner : ⟪qHat, q⟫_ℝ = (qHat i).fst.ofLp ℓ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [q, hj]) (by simp)]
      simp [q, WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_ite_eq']
    simpa [hinner] using h q hq
  · let q : QSpace V P.V_in pTilde pS := WithLp.toLp 2 fun j ↦ if hj : j = i then
      WithLp.toLp 2 (0, WithLp.toLp 2 (fun k ↦ if k = hj ▸ ℓ then 1 else 0)) else 0
    have hq : QSpace.le 0 q := QSpace.le_iff.2 fun j ↦
      ⟨coordLE_iff.2 fun k ↦ by dsimp [q]; split_ifs <;> simp, coordLE_iff.2 fun k ↦ by
         by_cases hj : j = i
         · subst hj; simp only [q, ↓reduceDIte]; change (0 : ℝ) ≤ if k = ℓ then 1 else 0
           split_ifs <;> norm_num
         · simp [q, hj]⟩
    have hinner : ⟪qHat, q⟫_ℝ = (qHat i).snd.ofLp ℓ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [q, hj]) (by simp)]
      simp [q, WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_ite_eq']
    simpa [hinner] using h q hq

private noncomputable def eqAff :
    YSpace V d pTilde →ᵃ[ℝ] LocalU mTilde pTilde × VSeqSpace V P.V_eq mS :=
  ({ toFun := fun y ↦ (kronOnesT V mTilde pTilde (P.denseB y), P.sparseB y)
     map_add' := fun _ _ ↦ Prod.ext (by simp [map_add]) (by simp [map_add])
     map_smul' := fun _ _ ↦ Prod.ext (by simp [map_smul]) (by simp [map_smul]) } :
    YSpace V d pTilde →ₗ[ℝ] _).toAffineMap -
    AffineMap.const ℝ _ (kronOnesT V mTilde pTilde P.denseC, P.sparseC)

private lemma eqAff_apply (y : YSpace V d pTilde) :
    eqAff P y = (kronOnesT V mTilde pTilde (P.denseB y - P.denseC), P.sparseB y - P.sparseC) :=
  Prod.ext (by simp [eqAff, map_sub]) (by simp [eqAff])

private lemma convex_slaterC1 (PA : P.ProbAssm) :
    Convex ℝ {p : QSpace V P.V_in pTilde pS × Submodule.span ℝ (eqAff P '' P.liftDom) × ℝ |
      ∃ y ∈ P.liftDom, QSpace.le (P.liftG y) p.1 ∧ (p.2.1 : _) = eqAff P y ∧
        P.liftObjReal y ≤ p.2.2} := by
  rintro ⟨q₁, w₁, r₁⟩ ⟨y₁, hy₁, hq₁, hw₁, hr₁⟩ ⟨q₂, w₂, r₂⟩ ⟨y₂, hy₂, hq₂, hw₂, hr₂⟩
    a b ha hb hab
  refine ⟨a • y₁ + b • y₂, P.convex_liftDom PA hy₁ hy₂ ha hb hab, ?_, ?_, ?_⟩
  · refine QSpace.le_trans ?_ (QSpace.le_add (QSpace.le_smul ha hq₁) (QSpace.le_smul hb hq₂))
    refine QSpace.le_iff.2 fun i ↦ ⟨coordLE_iff.2 fun ℓ ↦ ?_, coordLE_iff.2 fun ℓ ↦ ?_⟩
    · simpa [smul_eq_mul] using ((P.liftG_convexOn_coord PA).1 i ℓ).2 hy₁ hy₂ ha hb hab
    · simpa [smul_eq_mul] using ((P.liftG_convexOn_coord PA).2 i ℓ).2 hy₁ hy₂ ha hb hab
  · have hcomb : a • y₁ + b • y₂ = AffineMap.lineMap y₁ y₂ b := by
      rw [AffineMap.lineMap_apply_module, show a = 1 - b by linarith, sub_smul, one_smul]
    have heq : eqAff P (a • y₁ + b • y₂) = a • eqAff P y₁ + b • eqAff P y₂ := by
      rw [hcomb, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module,
        show a = 1 - b by linarith, sub_smul, one_smul]
    change ↑(a • w₁ + b • w₂) = eqAff P (a • y₁ + b • y₂)
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hw₁, hw₂, ← heq]
  · have hobj := (P.convexOn_liftObjReal PA).2 hy₁ hy₂ ha hb hab; simp only [smul_eq_mul] at hobj
    exact hobj.trans (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
      (mul_le_mul_of_nonneg_left hr₂ hb))

/-- Existence of a geometric multiplier `(q^\star, u^\star, \tilde{v}^\star)` satisfying `(28)`
(Proposition 1(e)) via Slater's condition and convex separation on `QSpace × S_sub × ℝ`. -/
theorem SeparatedProblem.exists_isGeometricMultiplier [Nonempty V] (PA : P.ProbAssm) :
    ∃ (qStar : QSpace V P.V_in pTilde pS) (uStar : LocalU mTilde pTilde)
      (vTildeStar : VSeqSpace V P.V_eq mS),
      P.IsGeometricMultiplier (P.yStar PA) qStar uStar vTildeStar := by
  let yStar := P.yStar PA; let ΦStar := P.liftObjReal yStar; let yTilde := P.liftState PA.xTilde
  have hyT_lifted : P.IsLiftedFeasible yTilde := P.isLiftedFeasible_liftState <| P.isFeasible_iff.2
    ⟨P.inDom_iff.2 fun i ↦ intrinsicInterior_subset (PA.xTilde_relint i),
      coordLE.le_of_coordLT PA.xTilde_g, PA.xTilde_A,
      fun i hi ↦ coordLE.le_of_coordLT (PA.xTilde_gS i hi), PA.xTilde_AS⟩
  rcases P.isLiftedFeasible_iff.1 (P.yStar_isLiftedFeasible PA) with
    ⟨hyS_dom, hyS_g, hyS_B, hyS_Bs⟩
  rcases P.isLiftedFeasible_iff.1 hyT_lifted with ⟨hyT_dom, hyT_g, hyT_B, hyT_Bs⟩
  let S_sub := Submodule.span ℝ (eqAff P '' P.liftDom)
  let C₁ : Set (QSpace V P.V_in pTilde pS × S_sub × ℝ) := {p | ∃ y ∈ P.liftDom,
    QSpace.le (P.liftG y) p.1 ∧ (p.2.1 : _) = eqAff P y ∧ P.liftObjReal y ≤ p.2.2}
  let C₂ : Set (QSpace V P.V_in pTilde pS × S_sub × ℝ) := {p | p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 < ΦStar}
  have hC₂_conv : Convex ℝ C₂ := by
    rintro ⟨_, _, r₁⟩ ⟨rfl, rfl, hr₁⟩ ⟨_, _, r₂⟩ ⟨rfl, rfl, hr₂⟩ a b ha hb hab
    refine ⟨by simp, by simp, ?_⟩; change a * r₁ + b * r₂ < ΦStar
    rcases ha.eq_or_lt with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hr₂
    · calc a * r₁ + b * r₂ < a * ΦStar + b * ΦStar := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left hr₁ ha_pos) (mul_le_mul_of_nonneg_left hr₂.le hb)
        _ = ΦStar := by rw [← add_mul, hab, one_mul]
  have hyS_eq0 : eqAff P yStar = 0 := by rw [eqAff_apply, hyS_B, hyS_Bs]; rfl
  have hyT_eq0 : eqAff P yTilde = 0 := by rw [eqAff_apply, hyT_B, hyT_Bs]; rfl
  have hyS_mem : ((0 : QSpace V P.V_in pTilde pS), (0 : S_sub), ΦStar) ∈ C₁ :=
    ⟨yStar, hyS_dom, hyS_g, by simp [hyS_eq0], le_rfl⟩
  have hdisj : Disjoint C₂ C₁ := Set.disjoint_left.2 fun ⟨q, w, r⟩ ⟨hq0, hw0, hr⟩
      ⟨y, hy, hqy, hwy, hry⟩ ↦ by
    subst hq0; subst hw0; dsimp only at hr hry
    have hwy0 : eqAff P y = 0 := hwy.symm; rw [eqAff_apply, Prod.mk_eq_zero] at hwy0
    have hmin : ΦStar ≤ P.liftObjReal y :=
      P.yStar_isMinOn PA (P.isLiftedFeasible_iff.2 ⟨hy, hqy, hwy0.1, hwy0.2⟩)
    linarith
  obtain ⟨φ, γ, hφ_ne, hC₂_le, hC₁_ge⟩ := Convex.exists_linearMap_sep_of_disjoint_convex
    hC₂_conv (convex_slaterC1 P PA) ⟨(0, 0, ΦStar - 1), rfl, rfl, sub_one_lt ΦStar⟩
    ⟨_, hyS_mem⟩ hdisj
  let φQ : QSpace V P.V_in pTilde pS →ₗ[ℝ] ℝ := φ.comp (LinearMap.inl ℝ _ _)
  let φS : S_sub →ₗ[ℝ] ℝ := (φ.comp (LinearMap.inr ℝ _ _)).comp (LinearMap.inl ℝ _ _)
  let α : ℝ := φ (0, 0, 1)
  have hφ_decomp : ∀ q w r, φ (q, w, r) = φQ q + φS w + α * r := fun q w r ↦ by
    have hs : (q, (w, r)) = (q, (0, 0)) + (0, (w, 0)) + r • (0, (0, (1 : ℝ))) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    conv_lhs => rw [hs]
    rw [map_add, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hα_nonneg : 0 ≤ α := by
    by_contra! hα_neg
    have hle := hC₂_le (0, 0, min (ΦStar - 1) ((γ + 1) / α))
      ⟨rfl, rfl, (min_le_left _ _).trans_lt (sub_one_lt ΦStar)⟩
    rw [hφ_decomp, map_zero, map_zero, zero_add, zero_add] at hle
    have hm := mul_le_mul_of_nonpos_left (min_le_right (ΦStar - 1) ((γ + 1) / α)) hα_neg.le
    rw [mul_div_cancel₀ _ hα_neg.ne] at hm; linarith
  have hγ_eq : γ = α * ΦStar := le_antisymm
    (by simpa [hφ_decomp, map_zero] using hC₁_ge (0, 0, ΦStar) hyS_mem)
    (le_of_forall_pos_le_add fun ε hε ↦ by
      have hle := hC₂_le (0, 0, ΦStar - ε / (α + 1))
        ⟨rfl, rfl, sub_lt_self ΦStar (div_pos hε (by linarith))⟩
      rw [hφ_decomp, map_zero, map_zero, zero_add, zero_add] at hle
      have hαδ : ε * (α / (α + 1)) ≤ ε :=
        mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
      linarith [show α * (ε / (α + 1)) = ε * (α / (α + 1)) by ring])
  have hφQ_nonneg : ∀ q : QSpace V P.V_in pTilde pS, QSpace.le 0 q → 0 ≤ φQ q := fun q hq ↦ by
    have hge := hC₁_ge (q, 0, ΦStar) ⟨yStar, hyS_dom, QSpace.le_trans hyS_g hq,
      by simp [hyS_eq0], le_rfl⟩
    rw [hφ_decomp, map_zero, add_zero, hγ_eq] at hge; linarith
  let qHat : QSpace V P.V_in pTilde pS :=
    (InnerProductSpace.toDual ℝ _).symm φQ.toContinuousLinearMap
  have hqHat_apply : ∀ q, ⟪qHat, q⟫_ℝ = φQ q := fun q ↦ by simp [qHat]
  have hqHat_nonneg : QSpace.le 0 qHat :=
    qSpace_le_zero_of_forall_inner_nonneg (P := P) fun q hq ↦ by
      simpa [hqHat_apply] using hφQ_nonneg q hq
  obtain ⟨ψE, hψE_ext⟩ := LinearMap.exists_extend φS
  have hψE_apply : ∀ w : S_sub, ψE (w : LocalU mTilde pTilde × VSeqSpace V P.V_eq mS) = φS w :=
    fun w ↦ by simpa using DFunLike.congr_fun hψE_ext w
  have hα_pos : 0 < α := hα_nonneg.lt_of_ne' fun hα0 ↦ by
    have hγ0 : γ = 0 := by rw [hγ_eq, hα0, zero_mul]
    have hq_tilde_0 : φQ (P.liftG yTilde) = 0 := by
      have hge := hC₁_ge (P.liftG yTilde, 0, P.liftObjReal yTilde)
        ⟨yTilde, hyT_dom, QSpace.le_refl _, by simp [hyT_eq0], le_rfl⟩
      rw [hφ_decomp, map_zero, add_zero, hα0, zero_mul, add_zero, hγ0] at hge
      have hneg : QSpace.le 0 (-P.liftG yTilde) := QSpace.le_iff.2 fun i ↦
        ⟨coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hyT_g i).1 ℓ,
         coordLE_iff.2 fun ℓ ↦ by simpa using coordLE_iff.1 (QSpace.le_iff.1 hyT_g i).2 ℓ⟩
      exact le_antisymm (by simpa [map_neg] using hφQ_nonneg _ hneg) hge
    have hqHat_zero : qHat = 0 := eq_zero_of_QSpace_le_of_inner_lt_zero (P := P) hqHat_nonneg
      (liftG_liftState_xTilde_lt_zero P PA) (by rw [hqHat_apply, hq_tilde_0])
    have hφQ_zero : φQ = 0 := LinearMap.ext fun q ↦ by
      rw [← hqHat_apply, hqHat_zero, inner_zero_left, LinearMap.zero_apply]
    let gAff : YSpace V d pTilde →ᵃ[ℝ] ℝ := ψE.toAffineMap.comp (eqAff P)
    have hgAff_nonneg : ∀ y ∈ P.liftDom, 0 ≤ gAff y := fun y hy ↦ by
      have hge := hC₁_ge (P.liftG y, ⟨eqAff P y, Submodule.subset_span (mem_image_of_mem _ hy)⟩,
        P.liftObjReal y) ⟨y, hy, QSpace.le_refl _, rfl, le_rfl⟩
      rw [hφ_decomp, hφQ_zero, LinearMap.zero_apply, zero_add, hα0, zero_mul, add_zero, hγ0,
        ← hψE_apply] at hge; exact hge
    have hspan_ker : S_sub ≤ LinearMap.ker ψE := Submodule.span_le.2 fun z ⟨y, hy, hz⟩ ↦
      hz ▸ TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hgAff_nonneg
        (liftState_xTilde_mem_intrinsicInterior P PA)
        (by dsimp [gAff]; rw [hyT_eq0, map_zero]) hy
    have hφS_zero : φS = 0 := LinearMap.ext fun w ↦ by
      rw [← hψE_apply w]; exact LinearMap.mem_ker.1 (hspan_ker w.2)
    exact hφ_ne <| LinearMap.ext fun p ↦ by
      rw [← Prod.eta p, ← Prod.eta p.2, hφ_decomp, hφQ_zero, hφS_zero, hα0]; simp
  let ψU : LocalU mTilde pTilde →ₗ[ℝ] ℝ := ψE.comp (LinearMap.inl ℝ _ _)
  let ψV : VSeqSpace V P.V_eq mS →ₗ[ℝ] ℝ := ψE.comp (LinearMap.inr ℝ _ _)
  let uHat : LocalU mTilde pTilde := (InnerProductSpace.toDual ℝ _).symm ψU.toContinuousLinearMap
  let vHat : VSeqSpace V P.V_eq mS := (InnerProductSpace.toDual ℝ _).symm ψV.toContinuousLinearMap
  refine ⟨α⁻¹ • qHat, α⁻¹ • uHat, α⁻¹ • vHat, P.isGeometricMultiplier_iff.2
    ⟨by simpa only [smul_zero] using QSpace.le_smul (inv_nonneg.2 hα_pos.le) hqHat_nonneg,
     fun y hy ↦ ?_⟩⟩
  let w : S_sub := ⟨eqAff P y, Submodule.subset_span (mem_image_of_mem _ hy)⟩
  have hge := hC₁_ge (P.liftG y, w, P.liftObjReal y) ⟨y, hy, QSpace.le_refl _, rfl, le_rfl⟩
  rw [hφ_decomp, hγ_eq, ← hqHat_apply, ← hψE_apply w] at hge
  have hψE_split : ψE (w : LocalU mTilde pTilde × VSeqSpace V P.V_eq mS) =
      ⟪uHat, kronOnesT V mTilde pTilde (P.denseB y - P.denseC)⟫_ℝ +
        ⟪vHat, P.sparseB y - P.sparseC⟫_ℝ := by
    have he : (w : LocalU mTilde pTilde × VSeqSpace V P.V_eq mS) =
        (kronOnesT V mTilde pTilde (P.denseB y - P.denseC), 0) +
          (0, P.sparseB y - P.sparseC) := by
      change eqAff P y = _; rw [eqAff_apply]; exact Prod.ext (by simp) (by simp)
    rw [he, map_add]; simp [uHat, vHat, ψU, ψV]
  rw [hψE_split] at hge
  have hmul := mul_le_mul_of_nonneg_left hge (inv_nonneg.2 hα_pos.le)
  rw [inv_mul_cancel_left₀ hα_pos.ne', mul_add, mul_add, mul_add,
    inv_mul_cancel_left₀ hα_pos.ne'] at hmul
  simp only [real_inner_smul_left]; linarith

end Prop1

end Papers.arxiv_2102_12989
