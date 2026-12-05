module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.Defs

import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Curvature Asymptotics and Morse Finiteness for `arXiv:2102.12275v1`

This module formalizes the differential-algebraic curvature polynomial $H_Q$, non-divisibility
$Q \nmid H_Q$ on smooth semi-algebraic convex bodies, finiteness of non-Morse boundary points
and exceptional directions, local square-root chord asymptotics at Morse boundary points, and
dominated-convergence continuity of `planarChordLength` on $S^1$, under standard Lean axioms.

## Main declarations

- `gradQ`, `curvaturePoly`, `translatePoly`, and polynomial translation invariance.
- `local_boundary_graph_at_extremum`, `not_dvd_curvaturePoly`: local $C^2$ graph parameterization at
  an extremal support point and non-divisibility $Q \nmid H_Q$.
- `finite_frontier_inter_zero_curvaturePoly`, `finite_exceptional_morse_directions`: finiteness of
  non-Morse boundary points and exceptional directions.
- `tendsto_planarChordLength_div_sqrt_rhoNeg`, `tendsto_planarChordLength_div_sqrt_rhoPos`:
  $\sqrt{t}$ chord asymptotics at Morse extreme points.
- `tendsto_planarChordLength_sphere`: continuity of `planarChordLength K · t` on $S^1$.
-/

public section

namespace Papers.arxiv_2102_12275

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Polynomial RealInnerProductSpace Topology

/-! ### 1. Gradient, Curvature Polynomial, and Translation Invariance -/

section CurvaturePoly

/-- Euclidean gradient vector of a bivariate polynomial $Q \in \mathbb{R}[x_0, x_1]$ at
$x \in \mathbb{R}^2$. -/
noncomputable def gradQ (Q : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 0 Q),
    MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 1 Q)]

/-- Function-level definitional equality for `gradQ`. -/
theorem gradQ_def (Q : MvPolynomial (Fin 2) ℝ) :
    gradQ Q = fun x ↦
      WithLp.toLp 2 ![MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 0 Q),
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 1 Q)] := by rfl

/-- Pointwise definitional equality for `gradQ`. -/
theorem gradQ_apply (Q : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradQ Q x =
      WithLp.toLp 2 ![MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 0 Q),
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 1 Q)] := by rfl

/-- Zero-th coordinate of `gradQ Q x`. -/
@[simp]
theorem gradQ_ofLp_zero (Q : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (gradQ Q x).ofLp 0 = MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 0 Q) := by
  rw [gradQ_apply]; rfl

/-- First coordinate of `gradQ Q x`. -/
@[simp]
theorem gradQ_ofLp_one (Q : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (gradQ Q x).ofLp 1 = MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv 1 Q) := by
  rw [gradQ_apply]; rfl

/-- `gradQ Q x ≠ 0` iff at least one partial derivative of `Q` is nonzero at `x`. -/
theorem gradQ_ne_zero_iff (Q : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradQ Q x ≠ 0 ↔
      ∃ i : Fin 2, MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0 := by
  constructor
  · intro hne; by_contra hall; push Not at hall
    exact hne (by ext i; fin_cases i <;> simpa using hall _)
  · rintro ⟨i, hi⟩ h0; apply hi
    have hi0 : (gradQ Q x).ofLp i = 0 := by rw [h0]; rfl
    fin_cases i <;> simpa using hi0

/-- Algebraic curvature polynomial
$H_Q = Q_{00} Q_1^2 - 2 Q_{01} Q_0 Q_1 + Q_{11} Q_0^2$ for $Q \in \mathbb{R}[x_0, x_1]$. -/
noncomputable def curvaturePoly (Q : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  let Q1 := MvPolynomial.pderiv 0 Q
  let Q2 := MvPolynomial.pderiv 1 Q
  MvPolynomial.pderiv 0 Q1 * Q2 ^ 2 - 2 * MvPolynomial.pderiv 1 Q1 * Q1 * Q2 +
    MvPolynomial.pderiv 1 Q2 * Q1 ^ 2

/-- Definitional unfolding of `curvaturePoly`. -/
theorem curvaturePoly_def (Q : MvPolynomial (Fin 2) ℝ) :
    curvaturePoly Q =
      let Q1 := MvPolynomial.pderiv 0 Q
      let Q2 := MvPolynomial.pderiv 1 Q
      MvPolynomial.pderiv 0 Q1 * Q2 ^ 2 - 2 * MvPolynomial.pderiv 1 Q1 * Q1 * Q2 +
        MvPolynomial.pderiv 1 Q2 * Q1 ^ 2 := by rfl

/-- Translation algebra endomorphism $Q(x) \mapsto Q(x + a)$ on $\mathbb{R}[x_0, x_1]$. -/
noncomputable def translatePoly (a : Fin 2 → ℝ) :
    MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i))

/-- Definitional unfolding of `translatePoly`. -/
theorem translatePoly_def (a : Fin 2 → ℝ) :
    translatePoly a =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.X i + MvPolynomial.C (a i)) := by rfl

/-- Evaluation of a translated polynomial shifts the argument by `+ a`. -/
@[simp]
theorem eval_translatePoly (a x : Fin 2 → ℝ) (Q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval x (translatePoly a Q) = MvPolynomial.eval (x + a) Q := by
  rw [translatePoly_def]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, ih₁, ih₂]
  | mul_X P i ih =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
      MvPolynomial.eval_add, MvPolynomial.eval_X, MvPolynomial.eval_C, MvPolynomial.eval_X, ih,
      Pi.add_apply]

/-- Partial derivatives commute with polynomial translation. -/
theorem pderiv_translatePoly (a : Fin 2 → ℝ) (i : Fin 2) (Q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.pderiv i (translatePoly a Q) = translatePoly a (MvPolynomial.pderiv i Q) := by
  rw [translatePoly_def]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, map_add, map_add, ih₁, ih₂]
  | mul_X P k ih =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      map_add, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, add_zero, ih,
      map_add, map_mul, map_mul, MvPolynomial.aeval_X]
    by_cases hki : k = i <;> [subst hki; skip] <;> simp [*]

/-- `curvaturePoly` commutes with polynomial translation. -/
theorem curvaturePoly_translatePoly (a : Fin 2 → ℝ) (Q : MvPolynomial (Fin 2) ℝ) :
    curvaturePoly (translatePoly a Q) = translatePoly a (curvaturePoly Q) := by
  simp only [curvaturePoly_def, pderiv_translatePoly, map_add, map_sub, map_mul, map_pow,
    map_ofNat]

end CurvaturePoly

/-! ### 2. Polynomial Calculus and Local Boundary Graph at Extremum -/

section LocalGraph

private lemma coord_eq_inner (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    x.ofLp i = ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ := by
  rw [EuclideanSpace.inner_single_left]; simp

private lemma gradQ_C (r : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradQ (MvPolynomial.C r) x = 0 := by ext i; fin_cases i <;> simp

private lemma gradQ_add (P₁ P₂ : MvPolynomial (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradQ (P₁ + P₂) x = gradQ P₁ x + gradQ P₂ x := by ext i; fin_cases i <;> simp

private lemma gradQ_mul_X (P : MvPolynomial (Fin 2) ℝ) (k : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    gradQ (P * MvPolynomial.X k) x =
      x.ofLp k • gradQ P x +
        MvPolynomial.eval (WithLp.ofLp x) P • EuclideanSpace.single k (1 : ℝ) := by
  ext i; fin_cases i <;> fin_cases k <;> simp [MvPolynomial.pderiv_X, mul_comm, add_comm]

private lemma contDiff_mvEval (Q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (WithLp.ofLp x) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add P₁ P₂ ih₁ ih₂ => simpa only [MvPolynomial.eval_add] using ih₁.add ih₂
  | mul_X P k ih =>
    have hcoord : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k) := by
      simp_rw [coord_eq_inner k]
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using ih.mul hcoord

private lemma hasGradientAt_mvEval (Q : MvPolynomial (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ MvPolynomial.eval (WithLp.ofLp y) Q)
      (gradQ Q x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  induction Q using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C, gradQ_C, map_zero] using hasFDerivAt_const r x
  | add P₁ P₂ ih₁ ih₂ =>
    rw [gradQ_add, map_add]
    exact (ih₁.add ih₂).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  | mul_X P k ih =>
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp k)
        (toDual ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single k (1 : ℝ))) x := by
      have hlin : (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp k) =
          innerSL ℝ (EuclideanSpace.single k (1 : ℝ)) := by
        ext y; exact coord_eq_inner k y
      rw [hlin]
      exact (innerSL ℝ (EuclideanSpace.single k (1 : ℝ))).hasFDerivAt
    have hmul := ih.mul hcoord
    rw [gradQ_mul_X, map_add, map_smul, map_smul]
    refine hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp) |>.congr_fderiv ?_
    ext v; simp [add_comm]

private lemma hasDerivAt_mvEval_comp (Q : MvPolynomial (Fin 2) ℝ)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {γ' : EuclideanSpace ℝ (Fin 2)} {s : ℝ}
    (hγ : HasDerivAt γ γ' s) :
    HasDerivAt (fun r ↦ MvPolynomial.eval (WithLp.ofLp (γ r)) Q)
      ⟪gradQ Q (γ s), γ'⟫_ℝ s := by
  have hcomp := (hasGradientAt_mvEval Q (γ s)).hasFDerivAt.comp_hasDerivAt s hγ
  simpa [Function.comp_def] using hcomp

private noncomputable def dirDerivPoly (Q : MvPolynomial (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C (v.ofLp 0) * MvPolynomial.pderiv 0 Q +
    MvPolynomial.C (v.ofLp 1) * MvPolynomial.pderiv 1 Q

private lemma eval_dirDerivPoly (Q : MvPolynomial (Fin 2) ℝ)
    (v x : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval (WithLp.ofLp x) (dirDerivPoly Q v) = ⟪gradQ Q x, v⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [dirDerivPoly]

private lemma norm_sq_eq_one_of_norm_eq_one {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    ξ.ofLp 0 ^ 2 + ξ.ofLp 1 ^ 2 = 1 := by
  have hsq : ‖ξ‖ ^ 2 = 1 := by rw [hξ, one_pow]
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

private lemma eq_inner_smul_add_perpUnit2 {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    (v : EuclideanSpace ℝ (Fin 2)) :
    v = ⟪v, ξ⟫_ℝ • ξ + ⟪v, perpUnit2 ξ⟫_ℝ • perpUnit2 ξ := by
  have h1 := norm_sq_eq_one_of_norm_eq_one hξ
  have hin₁ : ⟪v, ξ⟫_ℝ = v.ofLp 0 * ξ.ofLp 0 + v.ofLp 1 * ξ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin₂ : ⟪v, perpUnit2 ξ⟫_ℝ = -v.ofLp 0 * ξ.ofLp 1 + v.ofLp 1 * ξ.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  ext i; fin_cases i
  · simp [hin₁, hin₂, perpUnit2_ofLp_zero]; linear_combination -v.ofLp 0 * h1
  · simp [hin₁, hin₂, perpUnit2_ofLp_one]; linear_combination -v.ofLp 1 * h1

private lemma curvature_identity_along_graph (Q : MvPolynomial (Fin 2) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {φ : ℝ → ℝ} {δ : ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-δ) δ))
    (hQφ : ∀ s ∈ Ioo (-δ) δ,
      MvPolynomial.eval (WithLp.ofLp (p + s • perpUnit2 ξ + φ s • ξ)) Q = 0) :
    ∀ s ∈ Ioo (-δ) δ,
      MvPolynomial.eval (WithLp.ofLp (p + s • perpUnit2 ξ + φ s • ξ)) (curvaturePoly Q) +
        deriv (deriv φ) s * ⟪gradQ Q (p + s • perpUnit2 ξ + φ s • ξ), ξ⟫_ℝ ^ 3 = 0 := by
  intro s hs
  let u := perpUnit2 ξ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun r ↦ p + r • u + φ r • ξ
  let g : ℝ → ℝ := fun r ↦ MvPolynomial.eval (WithLp.ofLp (γ r)) Q
  have hnhds : Ioo (-δ) δ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hφ_diff : DifferentiableOn ℝ φ (Ioo (-δ) δ) := hφ.differentiableOn (by norm_num)
  have hφ'_diff : DifferentiableOn ℝ (deriv φ) (Ioo (-δ) δ) :=
    (hφ.deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞ω)) (by norm_num)).differentiableOn (by norm_num)
  have hγ_deriv : ∀ r ∈ Ioo (-δ) δ, HasDerivAt γ (u + deriv φ r • ξ) r := fun r hr ↦
    (((hasDerivAt_const r p).add ((hasDerivAt_id r).smul_const u)).congr_deriv (by simp)).add
      (((hφ_diff.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt).smul_const ξ)
  have hg_zero : ∀ r ∈ Ioo (-δ) δ,
      ⟪gradQ Q (γ r), u⟫_ℝ + deriv φ r * ⟪gradQ Q (γ r), ξ⟫_ℝ = 0 := fun r hr ↦ by
    have hd : HasDerivAt g (⟪gradQ Q (γ r), u⟫_ℝ + deriv φ r * ⟪gradQ Q (γ r), ξ⟫_ℝ) r := by
      simpa [inner_add_right, inner_smul_right, smul_eq_mul] using
        hasDerivAt_mvEval_comp Q (hγ_deriv r hr)
    exact hd.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hQφ))
  let dg : ℝ → ℝ := fun r ↦ ⟪gradQ Q (γ r), u⟫_ℝ + deriv φ r * ⟪gradQ Q (γ r), ξ⟫_ℝ
  have hdg_eq : dg = fun r ↦ MvPolynomial.eval (WithLp.ofLp (γ r)) (dirDerivPoly Q u) +
      deriv φ r * MvPolynomial.eval (WithLp.ofLp (γ r)) (dirDerivPoly Q ξ) := by
    ext r; simp only [dg, eval_dirDerivPoly]
  have hdg_deriv : HasDerivAt dg
      (⟪gradQ (dirDerivPoly Q u) (γ s), u + deriv φ s • ξ⟫_ℝ +
        (deriv (deriv φ) s * MvPolynomial.eval (WithLp.ofLp (γ s)) (dirDerivPoly Q ξ) +
          deriv φ s * ⟪gradQ (dirDerivPoly Q ξ) (γ s), u + deriv φ s • ξ⟫_ℝ)) s := by
    rw [hdg_eq]
    exact (hasDerivAt_mvEval_comp (dirDerivPoly Q u) (hγ_deriv s hs)).add
      (((hφ'_diff.differentiableAt hnhds).hasDerivAt).mul
        (hasDerivAt_mvEval_comp (dirDerivPoly Q ξ) (hγ_deriv s hs)))
  have h2nd : ⟪gradQ (dirDerivPoly Q u) (γ s), u + deriv φ s • ξ⟫_ℝ +
      (deriv (deriv φ) s * ⟪gradQ Q (γ s), ξ⟫_ℝ +
        deriv φ s * ⟪gradQ (dirDerivPoly Q ξ) (γ s), u + deriv φ s • ξ⟫_ℝ) = 0 := by
    have heq := hdg_deriv.unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem hnhds hg_zero))
    rwa [eval_dirDerivPoly] at heq
  have h1st := hg_zero s hs
  set A : ℝ := MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 0 Q)
  set B : ℝ := MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 1 Q)
  set Q00 : ℝ :=
    MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 Q))
  set Q01 : ℝ :=
    MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 0 Q))
  set Q11 : ℝ :=
    MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 Q))
  have hQ10 :
      MvPolynomial.eval (WithLp.ofLp (γ s)) (MvPolynomial.pderiv 0 (MvPolynomial.pderiv 1 Q)) =
      Q01 := by rw [MvPolynomial.pderiv_comm]
  have hξ_sq := norm_sq_eq_one_of_norm_eq_one hξ
  have hu0 : u.ofLp 0 = -ξ.ofLp 1 := perpUnit2_ofLp_zero ξ
  have hu1 : u.ofLp 1 = ξ.ofLp 0 := perpUnit2_ofLp_one ξ
  have hGu : ⟪gradQ Q (γ s), u⟫_ℝ = -A * ξ.ofLp 1 + B * ξ.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [A, B, hu0, hu1]; ring
  have hGξ : ⟪gradQ Q (γ s), ξ⟫_ℝ = A * ξ.ofLp 0 + B * ξ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [A, B]; ring
  have hcurv : MvPolynomial.eval (WithLp.ofLp (γ s)) (curvaturePoly Q) =
      Q00 * B ^ 2 - 2 * Q01 * A * B + Q11 * A ^ 2 := by
    simp only [curvaturePoly_def, MvPolynomial.eval_add, MvPolynomial.eval_sub,
      MvPolynomial.eval_mul, MvPolynomial.eval_pow, MvPolynomial.eval_ofNat, A, B, Q00, Q01, Q11]
  have hHuu : ⟪gradQ (dirDerivPoly Q u) (γ s), u⟫_ℝ =
      Q00 * ξ.ofLp 1 ^ 2 - 2 * Q01 * ξ.ofLp 0 * ξ.ofLp 1 + Q11 * ξ.ofLp 0 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [dirDerivPoly, hu0, hu1, Q00, Q01, Q11, hQ10]; ring
  have hHuξ : ⟪gradQ (dirDerivPoly Q u) (γ s), ξ⟫_ℝ =
      -Q00 * ξ.ofLp 0 * ξ.ofLp 1 + Q01 * (ξ.ofLp 0 ^ 2 - ξ.ofLp 1 ^ 2) +
        Q11 * ξ.ofLp 0 * ξ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [dirDerivPoly, hu0, hu1, Q00, Q01, Q11, hQ10]; ring
  have hHξu : ⟪gradQ (dirDerivPoly Q ξ) (γ s), u⟫_ℝ =
      -Q00 * ξ.ofLp 0 * ξ.ofLp 1 + Q01 * (ξ.ofLp 0 ^ 2 - ξ.ofLp 1 ^ 2) +
        Q11 * ξ.ofLp 0 * ξ.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [dirDerivPoly, hu0, hu1, Q00, Q01, Q11, hQ10]; ring
  have hHξξ : ⟪gradQ (dirDerivPoly Q ξ) (γ s), ξ⟫_ℝ =
      Q00 * ξ.ofLp 0 ^ 2 + 2 * Q01 * ξ.ofLp 0 * ξ.ofLp 1 + Q11 * ξ.ofLp 1 ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [dirDerivPoly, Q00, Q01, Q11, hQ10]; ring
  rw [inner_add_right, inner_smul_right, hHuu, hHuξ] at h2nd
  rw [inner_add_right, inner_smul_right, hHξu, hHξξ] at h2nd
  change MvPolynomial.eval (WithLp.ofLp (γ s)) (curvaturePoly Q) +
      deriv (deriv φ) s * ⟪gradQ Q (γ s), ξ⟫_ℝ ^ 3 = 0
  rw [hcurv, hGξ]
  rw [hGξ] at h2nd
  rw [hGu, hGξ] at h1st
  set Gt := A * ξ.ofLp 0 + B * ξ.ofLp 1
  set Gs := -A * ξ.ofLp 1 + B * ξ.ofLp 0
  set c0 := ξ.ofLp 0; set c1 := ξ.ofLp 1
  set dp := deriv φ s; set dpp := deriv (deriv φ) s
  have hA : c0 * Gt - c1 * Gs = A := by dsimp [c0, c1, Gt, Gs]; linear_combination A * hξ_sq
  have hB : c1 * Gt + c0 * Gs = B := by dsimp [c0, c1, Gt, Gs]; linear_combination B * hξ_sq
  have hGs : Gs = -(dp * Gt) := by linarith [h1st]
  calc Q00 * B ^ 2 - 2 * Q01 * A * B + Q11 * A ^ 2 + dpp * Gt ^ 3
      = Q00 * (c1 * Gt + c0 * Gs) ^ 2 -
          2 * Q01 * (c0 * Gt - c1 * Gs) * (c1 * Gt + c0 * Gs) +
          Q11 * (c0 * Gt - c1 * Gs) ^ 2 + dpp * Gt ^ 3 := by rw [hA, hB]
    _ = Gt ^ 2 * (Q00 * c1 ^ 2 - 2 * Q01 * c0 * c1 + Q11 * c0 ^ 2 +
          dp * (-Q00 * c0 * c1 + Q01 * (c0 ^ 2 - c1 ^ 2) + Q11 * c0 * c1) +
          (dpp * Gt + dp * (-Q00 * c0 * c1 + Q01 * (c0 ^ 2 - c1 ^ 2) + Q11 * c0 * c1 +
            dp * (Q00 * c0 ^ 2 + 2 * Q01 * c0 * c1 + Q11 * c1 ^ 2)))) := by rw [hGs]; ring
    _ = 0 := by rw [h2nd, mul_zero]

private lemma isInvertible_real_clm {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  let g : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := g) ?_ ?_
  · ext; change L ((L 1)⁻¹ • (1 : ℝ)) = 1; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hL]
  · ext; change (L 1)⁻¹ • L 1 = 1; rw [smul_eq_mul, inv_mul_cancel₀ hL]

private lemma exists_mem_segment_frontier_of_interior {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ interior K) (hq : q ∉ K) :
    ∃ θ ∈ Icc (0 : ℝ) 1, (1 - θ) • p + θ • q ∈ frontier K := by
  by_contra hnone; push Not at hnone
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • p + t • q
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hsub : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' interior K ∪ γ ⁻¹' Kᶜ := fun t ht ↦ by
    by_cases hmem : γ t ∈ K
    · left; by_contra hni; exact hnone t ht ⟨hK.isClosed.closure_eq.symm ▸ hmem, hni⟩
    · right; exact hmem
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_Icc (a := (0 : ℝ)) (b := (1 : ℝ))
    (γ ⁻¹' interior K) (γ ⁻¹' Kᶜ) (isOpen_interior.preimage hγ_cont)
    (hK.isClosed.isOpen_compl.preimage hγ_cont) hsub
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hp⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hq⟩
  exact htV (interior_subset htU)

private lemma hasDerivAt_pair_snd_zero {F : ℝ × ℝ → ℝ}
    (hF : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0)) :
    fderiv ℝ F (0, 0) (0, 1) = deriv (fun s : ℝ ↦ F (0, s)) 0 := by
  have hcomp : HasFDerivAt (fun s : ℝ ↦ F (0, s))
      (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    hF.comp 0 (ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ F (0, s)) (fderiv ℝ F (0, 0) (0, 1)) 0 := by
    simpa [hasFDerivAt_iff_hasDerivAt] using hcomp
  exact hd.deriv.symm

private lemma isPreconnected_between {δ : ℝ} (hδ : 0 < δ) (lo hi : ℝ → ℝ) (y₀ : ℝ)
    (hy₀ : ∀ s ∈ Ioo (-δ) δ, lo s < y₀ ∧ y₀ < hi s) :
    IsPreconnected {w : ℝ × ℝ | w.1 ∈ Ioo (-δ) δ ∧ lo w.1 < w.2 ∧ w.2 < hi w.1} := by
  let S : Set (ℝ × ℝ) := {w | w.1 ∈ Ioo (-δ) δ ∧ lo w.1 < w.2 ∧ w.2 < hi w.1}
  refine IsConnected.isPreconnected (IsPathConnected.isConnected ?_)
  refine ⟨(0, y₀), ⟨⟨by linarith, hδ⟩, hy₀ 0 ⟨by linarith, hδ⟩⟩, ?_⟩
  rintro ⟨s, t⟩ ⟨hs, hst_lo, hst_hi⟩
  have h1 : JoinedIn S (0, y₀) (s, y₀) :=
    (((convex_Ioo (-δ) δ).prod (convex_singleton y₀)).isPathConnected
      ⟨(0, y₀), ⟨⟨by linarith, hδ⟩, rfl⟩⟩ |>.joinedIn
      (0, y₀) ⟨⟨by linarith, hδ⟩, rfl⟩ (s, y₀) ⟨hs, rfl⟩).mono <| by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; rw [mem_singleton_iff] at hb; subst hb; exact ⟨ha, hy₀ a ha⟩
  have h2 : JoinedIn S (s, y₀) (s, t) :=
    (((convex_singleton s).prod (convex_Ioo (lo s) (hi s))).isPathConnected
      ⟨(s, y₀), ⟨rfl, hy₀ s hs⟩⟩ |>.joinedIn
      (s, y₀) ⟨rfl, hy₀ s hs⟩ (s, t) ⟨rfl, hst_lo, hst_hi⟩).mono <| by
      rintro ⟨a, b⟩ ⟨ha, hb⟩; rw [mem_singleton_iff] at ha; subst ha; exact ⟨hs, hb.1, hb.2⟩
  exact h1.trans h2

private lemma exists_interior_near {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex.IsConvexBody K) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier K)
    (v w : EuclideanSpace ℝ (Fin 2)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ q ∈ interior K, |⟪q - p, v⟫_ℝ| < a ∧ |⟪q - p, w⟫_ℝ| < b := by
  have hcl_int : closure (interior K) = K := by
    rw [hK.convex.closure_interior_eq_closure_of_nonempty_interior hK.nonempty_interior,
      hK.isClosed.closure_eq]
  have hp_cl : p ∈ closure (interior K) := by rw [hcl_int]; exact hK.isClosed.closure_eq ▸ hp.1
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |⟪x - p, v⟫_ℝ|) :=
    ((continuous_id.sub continuous_const).inner continuous_const).abs
  have hc2 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |⟪x - p, w⟫_ℝ|) :=
    ((continuous_id.sub continuous_const).inner continuous_const).abs
  have hU : IsOpen {x : EuclideanSpace ℝ (Fin 2) | |⟪x - p, v⟫_ℝ| < a ∧ |⟪x - p, w⟫_ℝ| < b} :=
    (isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_const)
  obtain ⟨q, hq_near, hq_int⟩ :=
    mem_closure_iff_nhds.mp hp_cl _ (hU.mem_nhds (by simp [ha, hb]))
  exact ⟨q, hq_int, hq_near⟩

private lemma mvEval_implicit_graph (Q : MvPolynomial (Fin 2) ℝ)
    (p v w_dir : EuclideanSpace ℝ (Fin 2))
    (hpQ : MvPolynomial.eval (WithLp.ofLp p) Q = 0) (hder : ⟪gradQ Q p, w_dir⟫_ℝ ≠ 0) :
    ∃ δ > 0, ∃ η > 0, δ ≤ η ∧ ∃ ψ : ℝ → ℝ,
      ContDiffOn ℝ 2 ψ (Ioo (-δ) δ) ∧ ψ 0 = 0 ∧
      (∀ s ∈ Ioo (-δ) δ, |ψ s| < η / 2) ∧
      (∀ s t : ℝ, |s| < η → |t| < η →
        (MvPolynomial.eval (WithLp.ofLp (p + s • v + t • w_dir)) Q = 0 ↔ ψ s = t)) := by
  let F : ℝ × ℝ → ℝ := fun z ↦ MvPolynomial.eval (WithLp.ofLp (p + z.1 • v + z.2 • w_dir)) Q
  have hF_cd : ContDiff ℝ ⊤ F :=
    (contDiff_mvEval Q).comp ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const))
  have hF0 : F (0, 0) = 0 := by simpa [F] using hpQ
  have hF_deriv : deriv (fun t : ℝ ↦ F (0, t)) 0 = ⟪gradQ Q p, w_dir⟫_ℝ := by
    have hline : HasDerivAt (fun t : ℝ ↦ p + (0 : ℝ) • v + t • w_dir) w_dir 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w_dir
    simpa [F] using (hasDerivAt_mvEval_comp Q hline).deriv
  have hF_inv : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply isInvertible_real_clm
    change fderiv ℝ F (0, 0) (0, 1) ≠ 0
    rw [hasDerivAt_pair_snd_zero (hF_cd.contDiffAt.differentiableAt (by simp)).hasFDerivAt,
      hF_deriv]
    exact hder
  let ψ := hF_cd.contDiffAt.implicitFunction (by simp) hF_inv
  have hψ0 : ψ 0 = 0 := hF_cd.contDiffAt.implicitFunction_apply_self (by simp) hF_inv
  have hψ_cdAt : ContDiffAt ℝ 2 ψ 0 :=
    (hF_cd.contDiffAt.contDiffAt_implicitFunction (by simp) hF_inv).of_le (by simp)
  obtain ⟨U_cd, hU_cd_nhds, hU_cd⟩ := hψ_cdAt.contDiffOn le_rfl (by simp)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU_cd_nhds
  have hψ_iff : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), F z = 0 ↔ ψ z.1 = z.2 := by
    simpa [hF0] using hF_cd.contDiffAt.eventually_apply_eq_iff_implicitFunction (by simp) hF_inv
  obtain ⟨η, hη_pos, hr₂_ball⟩ := Metric.mem_nhds_iff.mp hψ_iff
  have hF_box : ∀ s t : ℝ, |s| < η → |t| < η → (F (s, t) = 0 ↔ ψ s = t) := fun s t hs ht ↦
    hr₂_ball (show ((s, t) : ℝ × ℝ) ∈ Metric.ball (0, 0) η by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using max_lt hs ht)
  obtain ⟨r₃, hr₃_pos, hr₃_sub⟩ := Metric.mem_nhds_iff.mp
    (hψ_cdAt.continuousAt.eventually (Metric.ball_mem_nhds (ψ 0) (by positivity : 0 < η / 2)))
  let δ := min r₁ (min η r₃)
  refine ⟨δ, lt_min hr₁_pos (lt_min hη_pos hr₃_pos), η, hη_pos,
    (min_le_right _ _).trans (min_le_left _ _), ψ, ?_, hψ0, ?_, hF_box⟩
  · exact hU_cd.mono fun s hs ↦ hr₁_sub (by
      simpa [Metric.mem_ball, Real.dist_eq] using (abs_lt.mpr hs).trans_le (min_le_left _ _))
  · intro s hs
    have hs' : s ∈ Metric.ball (0 : ℝ) r₃ := by
      simpa [Metric.mem_ball, Real.dist_eq] using
        (abs_lt.mpr hs).trans_le ((min_le_right _ _).trans (min_le_right _ _))
    simpa [hψ0, Metric.mem_ball, Real.dist_eq] using hr₃_sub hs'

/-- Local $C^2$ graph parameterization of $\partial K$ at an extremal support point
$p \in \partial K$ with $\langle p, \xi \rangle = \rho_-(\xi)$. -/
theorem local_boundary_graph_at_extremum
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier K)
    (hp_inner : ⟪p, ξ⟫_ℝ = rhoNeg K ξ) :
    ⟪gradQ Q p, perpUnit2 ξ⟫_ℝ = 0 ∧
    ⟪gradQ Q p, ξ⟫_ℝ ≠ 0 ∧
    ∃ δ > 0, ∃ η > 0, ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ 2 φ (Ioo (-δ) δ) ∧
      φ 0 = 0 ∧
      deriv φ 0 = 0 ∧
      (∀ s ∈ Ioo (-δ) δ, p + s • perpUnit2 ξ + φ s • ξ ∈ frontier K) ∧
      (∀ s ∈ Ioo (-δ) δ, 0 ≤ φ s) ∧
      (∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-η) η,
        p + s • perpUnit2 ξ + t • ξ ∈ K ↔ φ s ≤ t) ∧
      MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) +
        deriv (deriv φ) 0 * ⟪gradQ Q p, ξ⟫_ℝ ^ 3 = 0 := by
  let u := perpUnit2 ξ
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  have hu_norm : ‖u‖ = 1 := by simp [u, norm_perpUnit2, hξ]
  have hgu : ⟪gradQ Q p, u⟫_ℝ = 0 := by
    by_contra hgu_ne
    obtain ⟨δ, hδ_pos, η, hη_pos, hδη, ψ, _, hψ0, hψ_small, hψ_box⟩ :=
      mvEval_implicit_graph Q p ξ u (hQ_zero p hp) hgu_ne
    have hnotK_side : ∀ s : ℝ, 0 < |s| → |s| < η → p + s • u ∉ K := fun s hs0 hsr hsK ↦ by
      have hFne : MvPolynomial.eval (WithLp.ofLp (p + (0 : ℝ) • ξ + s • u)) Q ≠ 0 := by
        rw [ne_eq, hψ_box 0 s (by simpa using hη_pos) hsr, hψ0]
        exact fun h0 ↦ by rw [← h0, abs_zero] at hs0; exact lt_irrefl _ hs0
      have hnot_fr : p + s • u ∉ frontier K := fun hfr ↦ hFne (by simpa using hQ_zero _ hfr)
      have hint : p + s • u ∈ interior K := by
        by_contra hni; exact hnot_fr ⟨hK.isClosed.closure_eq.symm ▸ hsK, hni⟩
      have hin := mem_interior_inner_mem_Ioo hK hint hξ_ne
      rw [inner_add_left, inner_smul_left, conj_trivial, inner_perpUnit2_left, mul_zero,
        add_zero, hp_inner] at hin
      exact lt_irrefl _ hin.1
    have hev_out : ∀ᶠ t : ℝ in 𝓝 0,
        p + (-(η / 2)) • u + t • ξ ∉ K ∧ p + (η / 2) • u + t • ξ ∉ K := by
      have hhalf : ∀ c : ℝ, |c| = η / 2 → p + c • u ∉ K :=
        fun c hc ↦ hnotK_side c (by rw [hc]; positivity) (by rw [hc]; linarith)
      have hL : ContinuousAt (fun t : ℝ ↦ p + (-(η / 2)) • u + t • ξ) 0 := by fun_prop
      have hR : ContinuousAt (fun t : ℝ ↦ p + (η / 2) • u + t • ξ) 0 := by fun_prop
      exact (hL.eventually (hK.isClosed.isOpen_compl.mem_nhds
          (by simpa using hhalf (-(η / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])))).and
        (hR.eventually (hK.isClosed.isOpen_compl.mem_nhds
          (by simpa using hhalf (η / 2) (abs_of_pos (by positivity)))))
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.mem_nhds_iff.mp hev_out
    obtain ⟨q, hq_int, hq_t, hq_s⟩ :=
      exists_interior_near hK hp ξ u (lt_min hδ_pos hδ₁_pos) (by positivity : 0 < η / 2)
    obtain ⟨ρ, hρ_pos, hq_ball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
    let t₁ : ℝ := ⟪q - p, ξ⟫_ℝ; let s₁ : ℝ := ⟪q - p, u⟫_ℝ
    let ε : ℝ := min (ρ / 2) ((η / 2 - |s₁|) / 2)
    have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
    have hq' : ∃ q' ∈ interior K, ⟪q' - p, ξ⟫_ℝ = t₁ ∧ ⟪q' - p, u⟫_ℝ ≠ ψ t₁ ∧
        |⟪q' - p, u⟫_ℝ| < η / 2 := by
      by_cases hs₁ : s₁ = ψ t₁
      · refine ⟨q + ε • u, hq_ball ?_, ?_, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le,
            hu_norm, mul_one]; exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
        · rw [show q + ε • u - p = (q - p) + ε • u by abel, inner_add_left, inner_smul_left,
            conj_trivial, inner_perpUnit2_left, mul_zero, add_zero]
        · rw [show q + ε • u - p = (q - p) + ε • u by abel, inner_add_left, inner_smul_left,
            conj_trivial, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]; linarith
        · rw [show q + ε • u - p = (q - p) + ε • u by abel, inner_add_left, inner_smul_left,
            conj_trivial, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
          exact (abs_add_le s₁ ε).trans_lt (by
            rw [abs_of_pos hε_pos]; linarith [min_le_right (ρ / 2) ((η / 2 - |s₁|) / 2)])
      · exact ⟨q, hq_int, rfl, hs₁, hq_s⟩
    obtain ⟨q', hq'_int, hq'_t, hs₁'_ne, hs₁'_lt⟩ := hq'
    let s₁' : ℝ := ⟪q' - p, u⟫_ℝ
    have hq'_eq : q' = p + s₁' • u + t₁ • ξ := by
      have hd := eq_inner_smul_add_perpUnit2 hξ (q' - p); rw [hq'_t] at hd
      calc q' = p + (q' - p) := by abel
        _ = p + (t₁ • ξ + s₁' • u) := by rw [← hd]
        _ = p + s₁' • u + t₁ • ξ := by abel
    have ht₁_δ : t₁ ∈ Ioo (-δ) δ := abs_lt.mp (hq_t.trans_le (min_le_left _ _))
    have ht₁_η : |t₁| < η := (abs_lt.mpr ht₁_δ).trans_le hδη
    have hψt₁ : |ψ t₁| < η / 2 := hψ_small t₁ ht₁_δ
    have hout_t₁ := hδ₁_ball (show t₁ ∈ Metric.ball (0 : ℝ) δ₁ by
      simpa [Metric.mem_ball, Real.dist_eq] using hq_t.trans_le (min_le_right _ _))
    let b : ℝ := if s₁' < ψ t₁ then -(η / 2) else η / 2
    have hb_notK : p + b • u + t₁ • ξ ∉ K := by
      dsimp [b]; split_ifs <;> [exact hout_t₁.1; exact hout_t₁.2]
    obtain ⟨θ, hθ, hz_fr⟩ := exists_mem_segment_frontier_of_interior hK hq'_int hb_notK
    let s_z : ℝ := (1 - θ) * s₁' + θ * b
    have hz_eq : (1 - θ) • q' + θ • (p + b • u + t₁ • ξ) = p + s_z • u + t₁ • ξ := by
      rw [hq'_eq]; dsimp [s_z]; module
    have hsz_abs : |s_z| < η := by
      have hb_le : -(η / 2) ≤ b ∧ b ≤ η / 2 := by
        dsimp [b]; split_ifs <;> exact ⟨by linarith, by linarith⟩
      have h1 := mul_nonneg (sub_nonneg.mpr hθ.2)
        (by linarith [(abs_lt.mp hs₁'_lt).1] : 0 ≤ s₁' + η / 2)
      have h2 := mul_nonneg hθ.1 (by linarith [hb_le.1] : 0 ≤ b + η / 2)
      have h3 := mul_nonneg (sub_nonneg.mpr hθ.2)
        (by linarith [(abs_lt.mp hs₁'_lt).2] : 0 ≤ η / 2 - s₁')
      have h4 := mul_nonneg hθ.1 (by linarith [hb_le.2] : 0 ≤ η / 2 - b)
      exact abs_lt.mpr ⟨by dsimp [s_z]; linarith, by dsimp [s_z]; linarith⟩
    have hFz : MvPolynomial.eval (WithLp.ofLp (p + t₁ • ξ + s_z • u)) Q = 0 := by
      rw [add_right_comm p (t₁ • ξ) (s_z • u), ← hz_eq]; exact hQ_zero _ hz_fr
    rw [hψ_box t₁ s_z ht₁_η hsz_abs] at hFz
    rcases lt_or_gt_of_ne hs₁'_ne with hlt | hgt
    · have hb_lt : b < ψ t₁ := by
        rw [show b = -(η / 2) from ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]
        linarith [(abs_lt.mp hψt₁).1]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · simp [s_z] at hFz; linarith
      · have h1 := mul_le_mul_of_nonneg_left hlt.le (sub_nonneg.mpr hθ.2)
        have h2 := mul_lt_mul_of_pos_left hb_lt hθ_pos
        dsimp [s_z] at hFz; linarith
    · have hb_gt : ψ t₁ < b := by
        rw [show b = η / 2 from ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hgt)]
        linarith [(abs_lt.mp hψt₁).2]
      rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
      · simp [s_z] at hFz; linarith
      · have h1 := mul_le_mul_of_nonneg_left hgt.le (sub_nonneg.mpr hθ.2)
        have h2 := mul_lt_mul_of_pos_left hb_gt hθ_pos
        dsimp [s_z] at hFz; linarith
  have hgξ : ⟪gradQ Q p, ξ⟫_ℝ ≠ 0 := by
    intro h0; apply (gradQ_ne_zero_iff Q p).mpr (hQ_grad p hp)
    rw [eq_inner_smul_add_perpUnit2 hξ (gradQ Q p), h0, hgu, zero_smul, zero_smul, add_zero]
  obtain ⟨δ, hδ_pos, η, hη_pos, hδη, φ, hφ_cdOn, hφ0, hφ_small, hG_box⟩ :=
    mvEval_implicit_graph Q p u ξ (hQ_zero p hp) hgξ
  let Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun w ↦ p + w.1 • u + w.2 • ξ
  have hΦ_cont : Continuous Φ :=
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))
  let B_pos : Set (ℝ × ℝ) := {w | w.1 ∈ Ioo (-δ) δ ∧ φ w.1 < w.2 ∧ w.2 < η}
  let B_neg : Set (ℝ × ℝ) := {w | w.1 ∈ Ioo (-δ) δ ∧ -η < w.2 ∧ w.2 < φ w.1}
  have hdisj_or : ∀ S : Set (ℝ × ℝ), IsPreconnected S →
      (∀ w ∈ S, w.1 ∈ Ioo (-δ) δ ∧ |w.2| < η ∧ φ w.1 ≠ w.2) →
      Φ '' S ⊆ interior K ∨ Φ '' S ⊆ Kᶜ := fun S hS_conn hS ↦ by
    have hdisj : Disjoint (Φ '' S) (frontier K) := by
      rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hfr
      obtain ⟨hw1, hw2, hne⟩ := hS w hw
      exact hne ((hG_box w.1 w.2 ((abs_lt.mpr hw1).trans_le hδη) hw2).mp (hQ_zero _ hfr))
    have hsub : Φ '' S ⊆ interior K ∪ Kᶜ := fun x hx ↦ by
      by_cases hxK : x ∈ K
      · left; by_contra hni
        exact Set.disjoint_left.mp hdisj hx ⟨hK.isClosed.closure_eq.symm ▸ hxK, hni⟩
      · right; exact hxK
    exact (hS_conn.image Φ hΦ_cont.continuousOn).subset_or_subset isOpen_interior
      hK.isClosed.isOpen_compl (Set.disjoint_left.mpr fun x hi hc ↦ hc (interior_subset hi)) hsub
  have hB_neg_notK : ∀ w ∈ B_neg, Φ w ∉ K := by
    have hside := hdisj_or B_neg
      (isPreconnected_between hδ_pos (fun _ ↦ -η) φ (-(η / 2)) fun s hs ↦
        ⟨by linarith, (abs_lt.mp (hφ_small s hs)).1⟩)
      fun w hw ↦ ⟨hw.1, abs_lt.mpr
        ⟨hw.2.1, hw.2.2.trans ((abs_lt.mp (hφ_small w.1 hw.1)).2.trans (by linarith))⟩,
        ne_of_gt hw.2.2⟩
    have h0_mem : Φ (0, -(η / 2)) ∈ Φ '' B_neg :=
      ⟨(0, -(η / 2)), ⟨⟨by linarith, hδ_pos⟩, by linarith, by rw [hφ0]; linarith⟩, rfl⟩
    have h0_notK : Φ (0, -(η / 2)) ∉ K := fun hmem ↦ by
      have hin := (inner_mem_Icc_of_mem hK hmem ξ).1
      rw [show Φ (0, -(η / 2)) = p + (-(η / 2)) • ξ by simp [Φ], inner_add_left,
        inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one,
        hp_inner] at hin; linarith
    rcases hside with h_in | h_out
    · exact False.elim (h0_notK (interior_subset (h_in h0_mem)))
    · exact fun w hw ↦ h_out ⟨w, hw, rfl⟩
  have hB_pos_int : ∀ w ∈ B_pos, Φ w ∈ interior K := by
    have hside := hdisj_or B_pos
      (isPreconnected_between hδ_pos φ (fun _ ↦ η) (η / 2) fun s hs ↦
        ⟨(abs_lt.mp (hφ_small s hs)).2, by linarith⟩)
      fun w hw ↦ ⟨hw.1,
        abs_lt.mpr ⟨by linarith [(abs_lt.mp (hφ_small w.1 hw.1)).1, hw.2.1], hw.2.2⟩,
        ne_of_lt hw.2.1⟩
    obtain ⟨q, hq_int, hq_u, hq_ξ⟩ :=
      exists_interior_near hK hp u ξ hδ_pos (by positivity : 0 < η / 2)
    let sq := ⟪q - p, u⟫_ℝ; let tq := ⟪q - p, ξ⟫_ℝ
    have hq_eq : q = Φ (sq, tq) := by
      have hd := eq_inner_smul_add_perpUnit2 hξ (q - p)
      calc q = p + (q - p) := by abel
        _ = p + (tq • ξ + sq • u) := by rw [← hd]
        _ = Φ (sq, tq) := by dsimp [Φ]; abel
    have hsq_mem : sq ∈ Ioo (-δ) δ := abs_lt.mp hq_u
    have htq_ge : φ sq ≤ tq := by
      by_contra hlt; push Not at hlt
      exact hB_neg_notK (sq, tq) ⟨hsq_mem, by linarith [(abs_lt.mp hq_ξ).1], hlt⟩
        (hq_eq ▸ interior_subset hq_int)
    obtain ⟨ρ, hρ_pos, hq_ball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
    let ε := min (ρ / 2) (η / 4)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hq'_int : Φ (sq, tq + ε) ∈ interior K := by
      rw [show Φ (sq, tq + ε) = q + ε • ξ by rw [hq_eq]; dsimp [Φ]; module]
      apply hq_ball
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hε_pos.le,
        hξ, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hρ_pos)
    have hq'_pos : (sq, tq + ε) ∈ B_pos :=
      ⟨hsq_mem, by linarith, by linarith [(abs_lt.mp hq_ξ).2, min_le_right (ρ / 2) (η / 4)]⟩
    rcases hside with h_in | h_out
    · exact fun w hw ↦ h_in ⟨w, hw, rfl⟩
    · exact False.elim (h_out ⟨(sq, tq + ε), hq'_pos, rfl⟩ (interior_subset hq'_int))
  have hfr : ∀ s ∈ Ioo (-δ) δ, p + s • u + φ s • ξ ∈ frontier K := fun s hs ↦ by
    have hdist : ∀ a b : ℝ, dist (Φ (s, a)) (Φ (s, b)) = |a - b| := fun a b ↦ by
      rw [dist_eq_norm, show Φ (s, a) - Φ (s, b) = (a - b) • ξ by dsimp [Φ]; module,
        norm_smul, Real.norm_eq_abs, hξ, mul_one]
    have hcl_K : Φ (s, φ s) ∈ K := by
      rw [← hK.isClosed.closure_eq, Metric.mem_closure_iff]; intro ε hε
      let dt := min (ε / 2) (η / 4)
      have hdt : 0 < dt := lt_min (by positivity) (by positivity)
      refine ⟨Φ (s, φ s + dt), interior_subset (hB_pos_int (s, φ s + dt) ⟨hs, by linarith,
        by linarith [(abs_lt.mp (hφ_small s hs)).2, min_le_right (ε / 2) (η / 4)]⟩), ?_⟩
      rw [hdist, sub_add_cancel_left, abs_neg, abs_of_pos hdt]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hnot_int : Φ (s, φ s) ∉ interior K := fun hint ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      let dt := min (ε / 2) (η / 4)
      have hdt : 0 < dt := lt_min (by positivity) (by positivity)
      refine hB_neg_notK (s, φ s - dt) ⟨hs,
        by linarith [(abs_lt.mp (hφ_small s hs)).1, min_le_right (ε / 2) (η / 4)], by linarith⟩
        (interior_subset (hball (by
          rw [Metric.mem_ball, hdist, sub_sub_cancel_left, abs_neg, abs_of_pos hdt]
          exact (min_le_left _ _).trans_lt (half_lt_self hε))))
    exact ⟨hK.isClosed.closure_eq.symm ▸ hcl_K, hnot_int⟩
  have hnonneg : ∀ s ∈ Ioo (-δ) δ, 0 ≤ φ s := fun s hs ↦ by
    have hmem : Φ (s, φ s) ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure (hfr s hs)
    have hin := (inner_mem_Icc_of_mem hK hmem ξ).1
    rw [show Φ (s, φ s) = p + s • u + φ s • ξ from rfl, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, conj_trivial, conj_trivial, inner_perpUnit2_left,
      mul_zero, add_zero, real_inner_self_eq_norm_sq, hξ, one_pow, mul_one, hp_inner] at hin
    linarith
  have hderiv0 : deriv φ 0 = 0 := IsLocalMin.deriv_eq_zero <| eventually_nhds_iff.mpr
    ⟨Ioo (-δ) δ, fun s hs ↦ by rw [hφ0]; exact hnonneg s hs, isOpen_Ioo, ⟨by linarith, hδ_pos⟩⟩
  have hbox : ∀ s ∈ Ioo (-δ) δ, ∀ t ∈ Ioo (-η) η,
      p + s • u + t • ξ ∈ K ↔ φ s ≤ t := fun s hs t ht ↦ by
    refine ⟨fun hmem ↦ by_contra fun hlt ↦
      hB_neg_notK (s, t) ⟨hs, ht.1, not_le.mp hlt⟩ hmem, fun hle ↦ ?_⟩
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact interior_subset (hB_pos_int (s, t) ⟨hs, hlt, ht.2⟩)
    · rw [← heq]; exact hK.isClosed.closure_eq ▸ frontier_subset_closure (hfr s hs)
  have hcurv := curvature_identity_along_graph Q p hξ hφ_cdOn
    (fun s hs ↦ hQ_zero _ (hfr s hs)) 0 ⟨by linarith, hδ_pos⟩
  rw [zero_smul, add_zero, hφ0, zero_smul, add_zero] at hcurv
  exact ⟨hgu, hgξ, δ, hδ_pos, η, hη_pos, φ, hφ_cdOn, hφ0, hderiv0, hfr, hnonneg, hbox, hcurv⟩

private noncomputable def mvToPolyPolyHomℝ : MvPolynomial (Fin 2) ℝ →+* (ℝ[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C) ![Polynomial.X, Polynomial.C Polynomial.X]

private noncomputable def polyPolyToMvHomℝ : (ℝ[X])[X] →+* MvPolynomial (Fin 2) ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
    (MvPolynomial.X 0)

private noncomputable def mvToPolyPolyℝ : MvPolynomial (Fin 2) ℝ ≃+* (ℝ[X])[X] where
  toFun := mvToPolyPolyHomℝ
  invFun := polyPolyToMvHomℝ
  left_inv Q := by
    have hcomp : polyPolyToMvHomℝ.comp mvToPolyPolyHomℝ = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun _ ↦ by simp [mvToPolyPolyHomℝ, polyPolyToMvHomℝ])
        fun i ↦ by fin_cases i <;> simp [mvToPolyPolyHomℝ, polyPolyToMvHomℝ]
    exact RingHom.congr_fun hcomp Q
  right_inv P := by
    have hinner : ((mvToPolyPolyHomℝ.comp polyPolyToMvHomℝ).comp Polynomial.C :
        ℝ[X] →+* (ℝ[X])[X]) = Polynomial.C :=
      Polynomial.ringHom_ext (fun _ ↦ by simp [mvToPolyPolyHomℝ, polyPolyToMvHomℝ])
        (by simp [mvToPolyPolyHomℝ, polyPolyToMvHomℝ])
    have hcomp : mvToPolyPolyHomℝ.comp polyPolyToMvHomℝ = RingHom.id _ :=
      Polynomial.ringHom_ext (RingHom.congr_fun hinner)
        (by simp [mvToPolyPolyHomℝ, polyPolyToMvHomℝ])
    exact RingHom.congr_fun hcomp P
  map_mul' := mvToPolyPolyHomℝ.map_mul
  map_add' := mvToPolyPolyHomℝ.map_add

private lemma eval_map_mvToPolyPolyℝ (Q : MvPolynomial (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    ((mvToPolyPolyℝ Q).map (Polynomial.evalRingHom x₁)).eval x₀ =
      MvPolynomial.eval ![x₀, x₁] Q := by
  have hcoe (P : MvPolynomial (Fin 2) ℝ) : mvToPolyPolyℝ P = mvToPolyPolyHomℝ P := rfl
  rw [hcoe]
  induction Q using MvPolynomial.induction_on with
  | C r => simp [mvToPolyPolyHomℝ]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, ih₁, ih₂, MvPolynomial.eval_add]
  | mul_X P k ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, MvPolynomial.eval_mul,
      MvPolynomial.eval_X]
    fin_cases k <;> simp [mvToPolyPolyHomℝ]

private noncomputable def mvToPolyPolySwapℝ : MvPolynomial (Fin 2) ℝ ≃+* (ℝ[X])[X] :=
  (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans mvToPolyPolyℝ

private lemma eval_map_mvToPolyPolySwapℝ (Q : MvPolynomial (Fin 2) ℝ) (x₀ x₁ : ℝ) :
    ((mvToPolyPolySwapℝ Q).map (Polynomial.evalRingHom x₀)).eval x₁ =
      MvPolynomial.eval ![x₀, x₁] Q := by
  rw [mvToPolyPolySwapℝ, RingEquiv.trans_apply]
  change ((mvToPolyPolyℝ ((MvPolynomial.renameEquiv ℝ (Equiv.swap 0 1)) Q)).map
    (Polynomial.evalRingHom x₀)).eval x₁ = _
  rw [eval_map_mvToPolyPolyℝ]
  simp only [MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
  rw [show ![x₁, x₀] ∘ Equiv.swap (0 : Fin 2) 1 = ![x₀, x₁] by ext i; fin_cases i <;> simp]

private lemma eval_C_eval_eq_eval_map (P : (ℝ[X])[X]) (a b : ℝ) :
    (P.eval (Polynomial.C a)).eval b = (P.map (Polynomial.evalRingHom b)).eval a := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | monomial n q => simp

private lemma mvToPolyPolySwapℝ_symm_X :
    mvToPolyPolySwapℝ.symm Polynomial.X = MvPolynomial.X 1 := by
  apply mvToPolyPolySwapℝ.injective
  rw [mvToPolyPolySwapℝ.apply_symm_apply, mvToPolyPolySwapℝ]
  simp [mvToPolyPolyℝ, mvToPolyPolyHomℝ]

private lemma mvToPolyPolySwapℝ_symm_CC (c : ℝ) :
    mvToPolyPolySwapℝ.symm (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c := by
  apply mvToPolyPolySwapℝ.injective
  rw [mvToPolyPolySwapℝ.apply_symm_apply, mvToPolyPolySwapℝ]
  simp [mvToPolyPolyℝ, mvToPolyPolyHomℝ]

private lemma eval_map_ofReal (Q : MvPolynomial (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom Q) =
      (MvPolynomial.eval x Q : ℂ) := by
  rw [MvPolynomial.eval_map]
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add P₁ P₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X P k ih => simp [ih]

/-- Non-divisibility $Q \nmid H_Q$ for any convex body with smooth semi-algebraic boundary
defined by $Q$. -/
theorem not_dvd_curvaturePoly
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0) :
    ¬ (Q ∣ curvaturePoly Q) := by
  intro hdvd
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  obtain ⟨p, hp_fr, hp_in⟩ := exists_mem_frontier_inner_eq_rhoNeg hK hξ_ne
  obtain ⟨_, hgξ, δ, hδ, _, _, φ, hφ_cd, hφ0, hderiv0, hφ_fr, _, _⟩ :=
    local_boundary_graph_at_extremum hK Q hQ_zero hQ_grad hξ hp_fr hp_in
  let u := perpUnit2 ξ
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ p + s • u + φ s • ξ
  have hcont_g : ContinuousAt (fun s ↦ ⟪gradQ Q (γ s), ξ⟫_ℝ) 0 := by
    have hγ0 : ContinuousAt γ 0 :=
      (continuousAt_const.add (continuousAt_id.smul continuousAt_const)).add
        ((hφ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)).smul
          continuousAt_const)
    simpa only [Function.comp_def, eval_dirDerivPoly] using
      (contDiff_mvEval (dirDerivPoly Q ξ)).continuous.continuousAt.comp hγ0
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.mem_nhds_iff.mp
    (hcont_g.eventually (isOpen_ne.mem_nhds (by simpa [γ, hφ0] using hgξ)))
  let ε := min δ ε₀
  have hε_pos : 0 < ε := lt_min hδ hε₀_pos
  have hcurv_all := curvature_identity_along_graph Q p hξ hφ_cd
    (fun s hs ↦ hQ_zero _ (hφ_fr s hs))
  have hφ''_zero : ∀ s ∈ Ioo (-ε) ε, deriv (deriv φ) s = 0 := fun s hs ↦ by
    have hsδ : s ∈ Ioo (-δ) δ :=
      ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
        lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
    have hcurv_s := hcurv_all s hsδ
    have hH0 : MvPolynomial.eval (WithLp.ofLp (γ s)) (curvaturePoly Q) = 0 := by
      rcases hdvd with ⟨M, hM⟩
      rw [hM, MvPolynomial.eval_mul, hQ_zero _ (hφ_fr s hsδ), zero_mul]
    rw [show p + s • perpUnit2 ξ + φ s • ξ = γ s from rfl, hH0, zero_add] at hcurv_s
    exact (mul_eq_zero.mp hcurv_s).resolve_right (pow_ne_zero 3 (hε₀_ball <| by
      simpa [Metric.mem_ball, Real.dist_eq] using (abs_lt.mpr hs).trans_le (min_le_right _ _)))
  have hφ_sub_cd : ContDiffOn ℝ 2 φ (Ioo (-ε) ε) := hφ_cd.mono fun s hs ↦
    ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
  have h0_ε : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
  have hφ'_zero : ∀ s ∈ Ioo (-ε) ε, deriv φ s = 0 := fun s hs ↦ by
    rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      ((hφ_sub_cd.deriv_of_isOpen isOpen_Ioo (m := (1 : ℕ∞ω)) (by norm_num)).differentiableOn
        (by norm_num)) hφ''_zero hs h0_ε, hderiv0]
  have hφ_zero : ∀ s ∈ Ioo (-ε) ε, φ s = 0 := fun s hs ↦ by
    rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (hφ_sub_cd.differentiableOn (by norm_num)) hφ'_zero hs h0_ε, hφ0]
  have hu0 : u = EuclideanSpace.single 0 (-1 : ℝ) := by
    ext i; fin_cases i <;> simp [u, ξ, perpUnit2_ofLp_zero, perpUnit2_ofLp_one]
  have hpoly_zero : ∀ s ∈ Ioo (-ε) ε,
      ((mvToPolyPolySwapℝ Q).eval (Polynomial.C (p.ofLp 1))).eval (p.ofLp 0 - s) = 0 :=
    fun s hs ↦ by
      rw [eval_C_eval_eq_eval_map, eval_map_mvToPolyPolySwapℝ]
      have hmem : p + s • u ∈ frontier K := by
        simpa [γ, hφ_zero s hs] using hφ_fr s
          ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1,
            lt_of_lt_of_le hs.2 (min_le_left _ _)⟩
      have heq : WithLp.ofLp (p + s • u) = ![p.ofLp 0 - s, p.ofLp 1] := by
        ext i; fin_cases i <;> simp [hu0, sub_eq_add_neg]
      rw [← heq]; exact hQ_zero _ hmem
  have hroot_poly : (mvToPolyPolySwapℝ Q).eval (Polynomial.C (p.ofLp 1)) = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ 0 ?_
    refine (Set.Ioo_infinite (by linarith : p.ofLp 0 - ε < p.ofLp 0 + ε)).mono fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq, Polynomial.eval_zero]
    simpa [sub_sub_cancel] using hpoly_zero (p.ofLp 0 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdvd_Q : (MvPolynomial.X 1 - MvPolynomial.C (p.ofLp 1)) ∣ Q := by
    have h := map_dvd mvToPolyPolySwapℝ.symm.toRingHom (Polynomial.dvd_iff_isRoot.mpr hroot_poly)
    rw [map_sub] at h
    simpa [mvToPolyPolySwapℝ_symm_X, mvToPolyPolySwapℝ_symm_CC] using h
  have hdvd_C : (MvPolynomial.X 1 - MvPolynomial.C (p.ofLp 1 : ℂ)) ∣
      MvPolynomial.map Complex.ofRealHom Q := by
    simpa using map_dvd (MvPolynomial.map Complex.ofRealHom) hdvd_Q
  have hnot_unit : ¬ IsUnit (MvPolynomial.X 1 - MvPolynomial.C (p.ofLp 1 : ℂ) :
      MvPolynomial (Fin 2) ℂ) := fun hu ↦ by
    obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
    have h0 := congrArg (MvPolynomial.eval (![0, (p.ofLp 1 : ℂ)] : Fin 2 → ℂ)) hc
    have h1 := congrArg (MvPolynomial.eval (![0, (p.ofLp 1 : ℂ) + 1] : Fin 2 → ℂ)) hc
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, add_sub_cancel_left] at h0 h1
    exact zero_ne_one (h0.trans h1.symm)
  rcases hQ_irr.dvd_iff.mp hdvd_C with hunit | ⟨u_unit, hu_eq⟩
  · exact hnot_unit hunit
  · obtain ⟨q, hq_fr, hq_in⟩ := exists_mem_frontier_inner_eq_rhoPos hK hξ_ne
    have hq_C : MvPolynomial.eval (fun i ↦ (q.ofLp i : ℂ))
        (MvPolynomial.map Complex.ofRealHom Q) = 0 := by
      rw [eval_map_ofReal, hQ_zero q hq_fr, Complex.ofReal_zero]
    have hq_lin : MvPolynomial.eval (fun i ↦ (q.ofLp i : ℂ))
        (MvPolynomial.X 1 - MvPolynomial.C (p.ofLp 1 : ℂ)) = 0 := by
      have h := congrArg (MvPolynomial.eval (fun i ↦ (q.ofLp i : ℂ))) hu_eq
      rw [MvPolynomial.eval_mul, hq_C, zero_mul] at h; exact h.symm
    simp only [MvPolynomial.eval_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
      sub_eq_zero, Complex.ofReal_inj] at hq_lin
    have hp1 : p.ofLp 1 = rhoNeg K ξ := by simpa [ξ, EuclideanSpace.inner_single_right] using hp_in
    have hq1 : q.ofLp 1 = rhoPos K ξ := by simpa [ξ, EuclideanSpace.inner_single_right] using hq_in
    linarith [rhoNeg_lt_rhoPos hK hξ_ne]

end LocalGraph

/-! ### 3. Finiteness of Non-Morse Points and Exceptional Directions -/

section MorseFiniteness

private lemma irreducible_of_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [← e.symm_apply_apply x]; exact hu.map e.symm.toRingHom.toMonoidHom
  · have hmul : x = e.symm a * e.symm b := by rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left; rw [← e.apply_symm_apply a]; exact ha.map e.toRingHom.toMonoidHom
    · right; rw [← e.apply_symm_apply b]; exact hb.map e.toRingHom.toMonoidHom

private lemma irreducible_of_map_complex {Q : MvPolynomial (Fin 2) ℝ}
    (hQ : Irreducible (MvPolynomial.map Complex.ofRealHom Q)) : Irreducible Q := by
  refine ⟨fun hu ↦ hQ.not_isUnit (hu.map (MvPolynomial.map Complex.ofRealHom)), fun A B hAB ↦ ?_⟩
  have hmul : MvPolynomial.map Complex.ofRealHom Q =
      MvPolynomial.map Complex.ofRealHom A * MvPolynomial.map Complex.ofRealHom B := by
    rw [hAB, map_mul]
  have hunit_of : ∀ P : MvPolynomial (Fin 2) ℝ,
      IsUnit (MvPolynomial.map Complex.ofRealHom P) → IsUnit P := fun P hP ↦ by
    obtain ⟨c, hc_unit, hc_eq⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hP
    have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
      ext m; by_cases hm : m = 0
      · subst hm; simp
      · have hmc : (MvPolynomial.map Complex.ofRealHom P).coeff m = 0 := by
          rw [hc_eq, MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
        rw [MvPolynomial.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
        exact Complex.ofReal_eq_zero.mp (by rwa [MvPolynomial.coeff_map] at hmc)
    have h0 : P.coeff 0 ≠ 0 := fun h0 ↦ by
      have h0c : (MvPolynomial.map Complex.ofRealHom P).coeff 0 = 0 := by
        rw [MvPolynomial.coeff_map, h0, map_zero]
      rw [hc_eq, MvPolynomial.coeff_C] at h0c; simp only [↓reduceIte] at h0c
      exact hc_unit.ne_zero h0c
    rw [hP_eq]; exact (isUnit_iff_ne_zero.mpr h0).map MvPolynomial.C
  rcases hQ.isUnit_or_isUnit hmul with hA | hB
  · exact Or.inl (hunit_of A hA)
  · exact Or.inr (hunit_of B hB)

private lemma bezout_poly_poly {P H : (ℝ[X])[X]} (hP_irr : Irreducible P)
    (hP_deg : P.natDegree ≠ 0) (hndvd : ¬ (P ∣ H)) :
    ∃ D : ℝ[X], D ≠ 0 ∧ ∃ A B : (ℝ[X])[X], A * P + B * H = Polynomial.C D := by
  classical
  have hP_prim : P.IsPrimitive := hP_irr.isPrimitive hP_deg
  let ι : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have hP_irr' : Irreducible (P.map ι) :=
    hP_prim.irreducible_iff_irreducible_map_fraction_map.mp hP_irr
  have hndvd' : ¬ (P.map ι ∣ H.map ι) :=
    fun hd ↦ hndvd (hP_prim.dvd_of_fraction_map_dvd_fraction_map hd)
  obtain ⟨A', B', hAB'⟩ := (hP_irr'.isRelPrime_iff_not_dvd.mpr hndvd').isCoprime
  let S : Finset (RatFunc ℝ) := A'.support.image A'.coeff ∪ B'.support.image B'.coeff
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℝ[X]) S
  have hb_ne : (b : ℝ[X]) ≠ 0 := nonZeroDivisors.ne_zero b.2
  have h_ex : ∀ c : RatFunc ℝ, ∃ a : ℝ[X], c ∈ S → ι a = (b : ℝ[X]) • c := fun c ↦ by
    by_cases hc : c ∈ S
    · obtain ⟨a, ha⟩ := hb c hc; exact ⟨a, fun _ ↦ ha⟩
    · exact ⟨0, fun h ↦ absurd h hc⟩
  let liftPoly : (RatFunc ℝ)[X] → (ℝ[X])[X] := fun F ↦
    ∑ i ∈ F.support, Polynomial.monomial i (h_ex (F.coeff i)).choose
  have hliftPoly : ∀ F : (RatFunc ℝ)[X], (∀ i ∈ F.support, F.coeff i ∈ S) →
      (liftPoly F).map ι = Polynomial.C (ι (b : ℝ[X])) * F := fun F hF ↦ by
    dsimp [liftPoly]; rw [Polynomial.map_sum]
    calc ∑ i ∈ F.support, (Polynomial.monomial i (h_ex (F.coeff i)).choose).map ι
        = ∑ i ∈ F.support, Polynomial.monomial i (ι (b : ℝ[X]) * F.coeff i) :=
            Finset.sum_congr rfl fun i hi ↦ by
              rw [Polynomial.map_monomial, (h_ex (F.coeff i)).choose_spec (hF i hi),
                Algebra.smul_def]
      _ = ∑ i ∈ F.support, Polynomial.C (ι (b : ℝ[X])) * Polynomial.monomial i (F.coeff i) :=
            Finset.sum_congr rfl fun i _ ↦ Polynomial.C_mul_monomial.symm
      _ = Polynomial.C (ι (b : ℝ[X])) * ∑ i ∈ F.support, Polynomial.monomial i (F.coeff i) :=
            (Finset.mul_sum _ _ _).symm
      _ = Polynomial.C (ι (b : ℝ[X])) * F := by rw [← F.as_sum_support]
  refine ⟨(b : ℝ[X]), hb_ne, liftPoly A', liftPoly B', ?_⟩
  apply Polynomial.map_injective ι (IsFractionRing.injective ℝ[X] (RatFunc ℝ))
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    hliftPoly A' fun i hi ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi),
    hliftPoly B' fun i hi ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),
    Polynomial.map_C]
  calc (Polynomial.C (ι (b : ℝ[X])) * A') * P.map ι +
        (Polynomial.C (ι (b : ℝ[X])) * B') * H.map ι
      = Polynomial.C (ι (b : ℝ[X])) * (A' * P.map ι + B' * H.map ι) := by ring
    _ = Polynomial.C (ι (b : ℝ[X])) := by rw [hAB', mul_one]

private lemma ofLp_eq_vec {x : EuclideanSpace ℝ (Fin 2)} :
    WithLp.ofLp x = ![x.ofLp 0, x.ofLp 1] := by
  ext i; fin_cases i <;> rfl

private lemma elim_poly_root_of_non_dvd
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    {Q : MvPolynomial (Fin 2) ℝ} (hQ_irr : Irreducible Q)
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hndvd : ¬ (Q ∣ curvaturePoly Q))
    (e : MvPolynomial (Fin 2) ℝ ≃+* (ℝ[X])[X])
    (coord : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ)
    (he_eval : ∀ P x, ((e P).map (Polynomial.evalRingHom (coord x).2)).eval (coord x).1 =
      MvPolynomial.eval (WithLp.ofLp x) P)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ = 1)
    (hcoord_snd : ∀ t : ℝ, (coord (t • v + chordLeft K v t • perpUnit2 v)).2 = t) :
    ∃ D : ℝ[X], D ≠ 0 ∧
      ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) (curvaturePoly Q) = 0 →
        D.IsRoot (coord x).2 := by
  let P := e Q; let H := e (curvaturePoly Q)
  have hP_irr : Irreducible P := irreducible_of_ringEquiv e hQ_irr
  have hP_ndvd : ¬ (P ∣ H) := fun hd ↦ hndvd <| by
    have h := map_dvd e.symm.toRingHom hd; simpa [P, H] using h
  have hP_deg : P.natDegree ≠ 0 := by
    intro hdeg
    obtain ⟨r, hr⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv; norm_num at hv
    have hroot : ∀ t ∈ Ioo (rhoNeg K v) (rhoPos K v), r.eval t = 0 := fun t ht ↦ by
      have hev := hQ_zero _ (add_chordLeft_smul_mem_frontier hK hv ht)
      rw [← he_eval Q] at hev
      change ((P.map (Polynomial.evalRingHom _)).eval _) = 0 at hev
      simpa [← hr, hcoord_snd t] using hev
    have hr0 : r = 0 := Polynomial.eq_of_infinite_eval_eq r 0
      ((Set.Ioo_infinite (rhoNeg_lt_rhoPos hK hv_ne)).mono fun t ht ↦ by
        simpa [Set.mem_ofPred_eq] using hroot t ht)
    exact hP_irr.ne_zero (by rw [← hr, hr0, Polynomial.C_0])
  obtain ⟨D, hD_ne, A, B, hAB⟩ := bezout_poly_poly hP_irr hP_deg hP_ndvd
  refine ⟨D, hD_ne, fun x hx_fr hx_H ↦ ?_⟩
  have hmap := congrArg (fun M : (ℝ[X])[X] ↦
    (M.map (Polynomial.evalRingHom (coord x).2)).eval (coord x).1) hAB
  dsimp only [P, H] at hmap
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
    he_eval Q x, he_eval (curvaturePoly Q) x, hQ_zero x hx_fr, hx_H,
    mul_zero, mul_zero, add_zero] at hmap
  exact hmap.symm

/-- On a convex body with smooth semi-algebraic boundary defined by $Q$, only finitely many
boundary points have vanishing curvature polynomial $H_Q(x) = 0$. -/
theorem finite_frontier_inter_zero_curvaturePoly
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0) :
    {x ∈ frontier K | MvPolynomial.eval (WithLp.ofLp x) (curvaturePoly Q) = 0}.Finite := by
  have hQ_irr_real : Irreducible Q := irreducible_of_map_complex hQ_irr
  have hndvd : ¬ (Q ∣ curvaturePoly Q) := not_dvd_curvaturePoly hK Q hQ_irr hQ_zero hQ_grad
  obtain ⟨D₀, hD₀_ne, hD₀_root⟩ := elim_poly_root_of_non_dvd hK hQ_irr_real hQ_zero hndvd
    mvToPolyPolyℝ (fun x ↦ (x.ofLp 0, x.ofLp 1))
    (fun P x ↦ by rw [eval_map_mvToPolyPolyℝ, ← ofLp_eq_vec])
    (EuclideanSpace.single 1 (1 : ℝ)) (by simp) (fun t ↦ by simp [perpUnit2_ofLp_one])
  obtain ⟨D₁, hD₁_ne, hD₁_root⟩ := elim_poly_root_of_non_dvd hK hQ_irr_real hQ_zero hndvd
    mvToPolyPolySwapℝ (fun x ↦ (x.ofLp 1, x.ofLp 0))
    (fun P x ↦ by rw [eval_map_mvToPolyPolySwapℝ, ← ofLp_eq_vec])
    (EuclideanSpace.single 0 (1 : ℝ)) (by simp) (fun t ↦ by simp [perpUnit2_ofLp_zero])
  let S := {x ∈ frontier K | MvPolynomial.eval (WithLp.ofLp x) (curvaturePoly Q) = 0}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun x ↦ (x.ofLp 0, x.ofLp 1)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    ext i; fin_cases i <;> [exact congrArg Prod.fst hxy; exact congrArg Prod.snd hxy]
  have himg_sub : φ '' S ⊆ (D₁.roots.toFinset : Set ℝ) ×ˢ (D₀.roots.toFinset : Set ℝ) := by
    rintro _ ⟨x, ⟨hx_fr, hx_H⟩, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [Finset.mem_coe, Multiset.mem_toFinset]
    · exact (Polynomial.mem_roots hD₁_ne).mpr (hD₁_root x hx_fr hx_H)
    · exact (Polynomial.mem_roots hD₀_ne).mpr (hD₀_root x hx_fr hx_H)
  exact Set.Finite.of_finite_image
    ((D₁.roots.toFinset.finite_toSet.prod D₀.roots.toFinset.finite_toSet).subset himg_sub)
    hφ_inj.injOn

private lemma unit_direction_eq_or_neg_of_inner_perp_zero
    {ξ v : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    (hperp : ⟪v, perpUnit2 ξ⟫_ℝ = 0) (hne : ⟪v, ξ⟫_ℝ ≠ 0) :
    ξ = ‖v‖⁻¹ • v ∨ ξ = -(‖v‖⁻¹ • v) := by
  have hv : v = ⟪v, ξ⟫_ℝ • ξ := by
    have h := eq_inner_smul_add_perpUnit2 hξ v
    rwa [hperp, zero_smul, add_zero] at h
  have hnorm : ‖v‖ = |⟪v, ξ⟫_ℝ| := by
    conv_lhs => rw [hv]
    rw [norm_smul, Real.norm_eq_abs, hξ, mul_one]
  have hv_ne : ‖v‖ ≠ 0 := fun h0 ↦ hne (abs_eq_zero.mp (hnorm.symm.trans h0))
  rcases eq_or_eq_neg_of_abs_eq hnorm.symm with hpos | hneg
  · left; conv_rhs => rhs; rw [hv, hpos]
    rw [smul_smul, inv_mul_cancel₀ hv_ne, one_smul]
  · right
    calc ξ = (‖v‖⁻¹ * ‖v‖) • ξ := by rw [inv_mul_cancel₀ hv_ne, one_smul]
      _ = -(‖v‖⁻¹ • ((-‖v‖) • ξ)) := by rw [neg_smul, smul_neg, neg_neg, smul_smul]
      _ = -(‖v‖⁻¹ • v) := by rw [← hneg, ← hv]

/-- Only finitely many unit directions $\xi \in S^1$ admit an extremal support point
$p \in \partial K$ with $H_Q(p) = 0$. -/
theorem finite_exceptional_morse_directions
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_irr : Irreducible (MvPolynomial.map Complex.ofRealHom Q))
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0) :
    {ξ : EuclideanSpace ℝ (Fin 2) | ‖ξ‖ = 1 ∧
      ∃ p ∈ frontier K, (⟪p, ξ⟫_ℝ = rhoNeg K ξ ∨ ⟪p, ξ⟫_ℝ = rhoPos K ξ) ∧
        MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) = 0}.Finite := by
  let S := {p ∈ frontier K | MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) = 0}
  have hS : S.Finite := finite_frontier_inter_zero_curvaturePoly hK Q hQ_irr hQ_zero hQ_grad
  let fPos : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ ‖gradQ Q p‖⁻¹ • gradQ Q p
  let fNeg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ -(‖gradQ Q p‖⁻¹ • gradQ Q p)
  refine ((hS.image fPos).union (hS.image fNeg)).subset ?_
  rintro ξ ⟨hξ, p, hp_fr, hp_ext, hp_H⟩
  have hpS : p ∈ S := ⟨hp_fr, hp_H⟩
  rcases hp_ext with hneg | hpos
  · obtain ⟨hperp, hne, _⟩ :=
      local_boundary_graph_at_extremum hK Q hQ_zero hQ_grad hξ hp_fr hneg
    rcases unit_direction_eq_or_neg_of_inner_perp_zero hξ hperp hne with heq | heq
    · exact Or.inl ⟨p, hpS, heq.symm⟩
    · exact Or.inr ⟨p, hpS, heq.symm⟩
  · have hξ' : ‖-ξ‖ = 1 := by simpa using hξ
    obtain ⟨hperp, hne, _⟩ := local_boundary_graph_at_extremum hK Q hQ_zero hQ_grad hξ' hp_fr
      (by rw [inner_neg_right, hpos, rhoNeg_neg])
    rcases unit_direction_eq_or_neg_of_inner_perp_zero hξ' hperp hne with h1 | h2
    · exact Or.inr ⟨p, hpS, by simpa [fNeg] using (congrArg Neg.neg h1).symm⟩
    · exact Or.inl ⟨p, hpS, by simpa [fPos] using (congrArg Neg.neg h2).symm⟩

end MorseFiniteness

/-! ### 4. Local Square-Root Chord Asymptotics at Morse Points -/

section MorseAsymptotics

private lemma taylor_quad_bounds {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiffOn ℝ 2 φ (Ioo (-δ) δ)) (hφ0 : φ 0 = 0) (hφ'0 : deriv φ 0 = 0)
    (hφ_nn : ∀ s ∈ Ioo (-δ) δ, 0 ≤ φ s) (hκ_ne : deriv (deriv φ) 0 ≠ 0) :
    0 < deriv (deriv φ) 0 ∧
      ∀ ε ∈ Ioo 0 (deriv (deriv φ) 0), ∃ δ' ∈ Ioo 0 δ,
        ∀ s ∈ Ioo (-δ') δ',
          ((deriv (deriv φ) 0 - ε) / 2) * s ^ 2 ≤ φ s ∧
            φ s ≤ ((deriv (deriv φ) 0 + ε) / 2) * s ^ 2 := by
  set κ := deriv (deriv φ) 0
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have htay := taylor_isLittleO (convex_Ioo (-δ) δ) h0_mem hφ_cd
  rw [isOpen_Ioo.nhdsWithin_eq h0_mem] at htay
  have htay_eval : ∀ s : ℝ,
      taylorWithinEval φ 2 (Ioo (-δ) δ) 0 s = (κ / 2) * s ^ 2 := fun s ↦ by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 φ (Ioo (-δ) δ) 0 = 0 := by rw [iteratedDerivWithin_zero, hφ0]
    have h1 : iteratedDerivWithin 1 φ (Ioo (-δ) δ) 0 = 0 := by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem, iteratedDeriv_one]; exact hφ'0
    have h2 : iteratedDerivWithin 2 φ (Ioo (-δ) δ) 0 = κ := by
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioo h0_mem, iteratedDeriv_succ, iteratedDeriv_one]
    simp only [h0, h1, h2, smul_eq_mul, mul_zero, add_zero, zero_add, sub_zero]
    norm_num [Nat.factorial]; ring
  have hlo : (fun s : ℝ ↦ φ s - (κ / 2) * s ^ 2) =o[𝓝 0] fun s : ℝ ↦ s ^ 2 :=
    htay.congr (fun s ↦ by rw [htay_eval]) (fun s ↦ by simp)
  have hlo_bound : ∀ c : ℝ, 0 < c → ∃ δ' ∈ Ioo 0 δ,
      ∀ s ∈ Ioo (-δ') δ', |φ s - (κ / 2) * s ^ 2| ≤ c * s ^ 2 := fun c hc ↦ by
    obtain ⟨r, hr_pos, hr_bound⟩ := Metric.mem_nhds_iff.mp (hlo.bound hc)
    refine ⟨min (δ / 2) (r / 2), ⟨lt_min (by positivity) (by positivity),
      (min_le_left _ _).trans_lt (half_lt_self hδ)⟩, fun s hs ↦ ?_⟩
    have hs_r : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hs).trans_le ((min_le_right _ _).trans (half_lt_self hr_pos).le)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)] using hr_bound hs_r
  have hκ_pos : 0 < κ := by
    by_contra hle; push Not at hle
    have hκ_lt : κ < 0 := lt_of_le_of_ne hle hκ_ne
    obtain ⟨δ', hδ', hb⟩ := hlo_bound ((-κ) / 4) (by linarith)
    let s := δ' / 2
    have hs_pos : 0 < s := by positivity [hδ'.1]
    have hs_δ' : s ∈ Ioo (-δ') δ' := ⟨by dsimp [s]; linarith [hδ'.1], half_lt_self hδ'.1⟩
    have hle_s : φ s ≤ (κ / 4) * s ^ 2 := by linarith [(abs_le.mp (hb s hs_δ')).2]
    have hneg_s : (κ / 4) * s ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hs_pos)
    linarith [hφ_nn s ⟨lt_trans (neg_lt_neg hδ'.2) hs_δ'.1, lt_trans hs_δ'.2 hδ'.2⟩]
  refine ⟨hκ_pos, fun ε hε ↦ ?_⟩
  obtain ⟨δ', hδ', hb⟩ := hlo_bound (ε / 2) (by linarith [hε.1])
  exact ⟨δ', hδ', fun s hs ↦ ⟨by linarith [(abs_le.mp (hb s hs)).1],
    by linarith [(abs_le.mp (hb s hs)).2]⟩⟩

private lemma slice_shifted_eq_chordLength {K : Set (EuclideanSpace ℝ (Fin 2))}
    {ξ p : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (hp_inner : ⟪p, ξ⟫_ℝ = rhoNeg K ξ)
    (t : ℝ) :
    planarChordLength K ξ (rhoNeg K ξ + t) =
      volume.real {s' : ℝ | p + s' • perpUnit2 ξ + t • ξ ∈ K} := by
  have hp_eq : p = rhoNeg K ξ • ξ + ⟪p, perpUnit2 ξ⟫_ℝ • perpUnit2 ξ := by
    have h := eq_inner_smul_add_perpUnit2 hξ p
    rwa [hp_inner] at h
  rw [planarChordLength_apply,
    ← chordLength_add_smul K ((rhoNeg K ξ + t) • ξ) (perpUnit2 ξ) ⟪p, perpUnit2 ξ⟫_ℝ,
    chordLength_apply]
  congr 1; ext s'
  have heq : (rhoNeg K ξ + t) • ξ + ⟪p, perpUnit2 ξ⟫_ℝ • perpUnit2 ξ + s' • perpUnit2 ξ =
      p + s' • perpUnit2 ξ + t • ξ := by (conv_rhs => rw [hp_eq]); module
  simp only [Set.mem_ofPred_eq, heq]

/-- At an extremal Morse boundary point $p \in \partial K$ with $\langle p, \xi \rangle =
\rho_-(\xi)$ and $H_Q(p) \neq 0$, the chord length $L(\xi, \rho_-(\xi) + t) / \sqrt{t}$
has a strictly positive finite limit as $t \to 0^+$. -/
theorem tendsto_planarChordLength_div_sqrt_rhoNeg
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier K)
    (hp_inner : ⟪p, ξ⟫_ℝ = rhoNeg K ξ)
    (hp_curv : MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t ↦ planarChordLength K ξ (rhoNeg K ξ + t) / Real.sqrt t)
        (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨_, _, δ, hδ, η, hη, φ, hφ_cd, hφ0, hφ'0, _, hφ_nn, hbox, hcurv⟩ :=
    local_boundary_graph_at_extremum hK Q hQ_zero hQ_grad hξ hp hp_inner
  let u := perpUnit2 ξ
  have hκ_ne : deriv (deriv φ) 0 ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul, add_zero] at hcurv; exact hp_curv hcurv
  obtain ⟨hκ_pos, hquad⟩ := taylor_quad_bounds hδ hφ_cd hφ0 hφ'0 hφ_nn hκ_ne
  set κ := deriv (deriv φ) 0
  have huniq : ∀ q ∈ K, ⟪q, ξ⟫_ℝ = rhoNeg K ξ → q = p := fun q hqK hq_in ↦ by
    by_contra hne
    obtain ⟨δ₁, hδ₁, hquad₁⟩ := hquad (κ / 2) ⟨by positivity, by linarith⟩
    have hq_sub : q - p = ⟪q - p, u⟫_ℝ • u := by
      have hd := eq_inner_smul_add_perpUnit2 hξ (q - p)
      have h0 : ⟪q - p, ξ⟫_ℝ = 0 := by rw [inner_sub_left, hq_in, hp_inner, sub_self]
      rwa [h0, zero_smul, zero_add] at hd
    set s₀ := ⟪q - p, u⟫_ℝ
    have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ hne (sub_eq_zero.mp (by rw [hq_sub, h0, zero_smul]))
    let θ := min (1 / 2 : ℝ) (δ₁ / (2 * |s₀|))
    have hθ_pos : 0 < θ :=
      lt_min (by positivity) (div_pos hδ₁.1 (mul_pos two_pos (abs_pos.mpr hs₀_ne)))
    have hmemK : p + (θ * s₀) • u ∈ K := by
      have hpK : p ∈ K := hK.isClosed.closure_eq ▸ frontier_subset_closure hp
      have hseg :=
        hK.convex.add_smul_sub_mem hpK hqK ⟨hθ_pos.le, (min_le_left _ _).trans (by norm_num)⟩
      rwa [hq_sub, smul_smul] at hseg
    have hθs_abs : |θ * s₀| < δ₁ := by
      rw [abs_mul, abs_of_pos hθ_pos]
      have hle : θ * |s₀| ≤ (δ₁ / (2 * |s₀|)) * |s₀| :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
      have heq : (δ₁ / (2 * |s₀|)) * |s₀| = δ₁ / 2 := by field_simp [abs_ne_zero.mpr hs₀_ne]
      linarith [hδ₁.1]
    have hθs_mem : θ * s₀ ∈ Ioo (-δ) δ :=
      ⟨by linarith [(abs_lt.mp hθs_abs).1, hδ₁.2], by linarith [(abs_lt.mp hθs_abs).2, hδ₁.2]⟩
    have hφ_le : φ (θ * s₀) ≤ 0 :=
      (hbox (θ * s₀) hθs_mem 0 ⟨by linarith, hη⟩).mp (by simpa using hmemK)
    have hφ_lo := (hquad₁ (θ * s₀) (abs_lt.mp hθs_abs)).1
    have hpos_prod : 0 < ((κ - κ / 2) / 2) * (θ * s₀) ^ 2 :=
      mul_pos (by linarith) (sq_pos_of_ne_zero (mul_ne_zero hθ_pos.ne' hs₀_ne))
    linarith
  let c : ℝ := 2 * Real.sqrt (2 / κ)
  refine ⟨c, by positivity, Metric.tendsto_nhds.mpr fun ε_lim hε_lim ↦ ?_⟩
  let f₁ : ℝ → ℝ := fun ε ↦ 2 * Real.sqrt (2 / (κ + ε))
  let f₂ : ℝ → ℝ := fun ε ↦ 2 * Real.sqrt (2 / (κ - ε))
  have hf₁_cont : ContinuousAt f₁ 0 := continuousAt_const.mul (ContinuousAt.sqrt
    (ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id)
      (by simpa using hκ_pos.ne')))
  have hf₂_cont : ContinuousAt f₂ 0 := continuousAt_const.mul (ContinuousAt.sqrt
    (ContinuousAt.div continuousAt_const (continuousAt_const.sub continuousAt_id)
      (by simpa using hκ_pos.ne')))
  have hev_eps : ∀ᶠ ε in 𝓝 (0 : ℝ), c - ε_lim < f₁ ε ∧ f₂ ε < c + ε_lim :=
    (hf₁_cont.eventually (Ioi_mem_nhds (by simpa [f₁, c] using sub_lt_self c hε_lim))).and
      (hf₂_cont.eventually (Iio_mem_nhds (by simpa [f₂, c] using lt_add_of_pos_right c hε_lim)))
  obtain ⟨r_ε, hr_ε_pos, hr_ε_ball⟩ := Metric.mem_nhds_iff.mp hev_eps
  let ε := min (κ / 2) (r_ε / 2)
  have hε_mem : ε ∈ Ioo 0 κ := ⟨lt_min (by positivity) (by positivity),
    (min_le_left _ _).trans_lt (by linarith)⟩
  have hε_bounds := hr_ε_ball (show ε ∈ Metric.ball (0 : ℝ) r_ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_mem.1]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_ε_pos))
  obtain ⟨δ', hδ', hquad'⟩ := hquad ε hε_mem
  let K_out : Set (EuclideanSpace ℝ (Fin 2)) := K ∩ {x | δ' ≤ |⟪x - p, u⟫_ℝ|}
  have h_in_u : ∀ t s' : ℝ, ⟪p + s' • u + t • ξ - p, u⟫_ℝ = s' := fun t s' ↦ by
    rw [show p + s' • u + t • ξ - p = s' • u + t • ξ by abel, inner_add_left, inner_smul_left,
      inner_smul_left, conj_trivial, conj_trivial, real_inner_self_eq_norm_sq, norm_perpUnit2,
      hξ, one_pow, mul_one, inner_perpUnit2_right, mul_zero, add_zero]
  have h_in_ξ : ∀ t s' : ℝ, ⟪p + s' • u + t • ξ - p, ξ⟫_ℝ = t := fun t s' ↦ by
    rw [show p + s' • u + t • ξ - p = s' • u + t • ξ by abel, inner_add_left, inner_smul_left,
      inner_smul_left, conj_trivial, conj_trivial, inner_perpUnit2_left, mul_zero, zero_add,
      real_inner_self_eq_norm_sq, hξ, one_pow, mul_one]
  have hcompact_cut : ∃ t₁ : ℝ, 0 < t₁ ∧ ∀ t < t₁, ∀ s' : ℝ,
      p + s' • u + t • ξ ∈ K → s' ∈ Ioo (-δ') δ' := by
    by_cases hne_out : K_out.Nonempty
    · have hc_in : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |⟪x - p, u⟫_ℝ|) :=
        ((continuous_id.sub continuous_const).inner continuous_const).abs
      have hK_out_cp : IsCompact K_out := hK.isCompact.of_isClosed_subset
        (hK.isClosed.inter (isClosed_le continuous_const hc_in)) inter_subset_left
      let projξ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x - p, ξ⟫_ℝ
      have hcont_f : ContinuousOn projξ K_out :=
        ((continuous_id.sub continuous_const).inner continuous_const).continuousOn
      obtain ⟨x_min, hx_min_mem, hx_min⟩ := hK_out_cp.exists_isMinOn hne_out hcont_f
      have hx_min_pos : 0 < projξ x_min := by
        have hge : 0 ≤ projξ x_min := by
          dsimp [projξ]; rw [inner_sub_left, hp_inner]
          exact sub_nonneg.mpr (inner_mem_Icc_of_mem hK hx_min_mem.1 ξ).1
        refine lt_of_le_of_ne hge (fun h0 ↦ ?_)
        have hx_eq := huniq x_min hx_min_mem.1
          (by dsimp [projξ] at h0; rw [inner_sub_left, hp_inner] at h0; linarith)
        have hnot : δ' ≤ |⟪x_min - p, u⟫_ℝ| := hx_min_mem.2
        rw [hx_eq, sub_self, inner_zero_left, abs_zero] at hnot; linarith [hδ'.1]
      refine ⟨projξ x_min, hx_min_pos, fun t ht s' hs' ↦ ?_⟩
      by_cases hlt : |s'| < δ'
      · exact abs_lt.mp hlt
      · have hmin_le : projξ x_min ≤ projξ (p + s' • u + t • ξ) :=
          hx_min ⟨hs', by rw [Set.mem_ofPred_eq, h_in_u]; exact not_lt.mp hlt⟩
        dsimp [projξ] at hmin_le; rw [h_in_ξ] at hmin_le; linarith
    · refine ⟨1, zero_lt_one, fun t _ s' hs' ↦ abs_lt.mp (not_le.mp fun hle ↦
        hne_out ⟨p + s' • u + t • ξ, ⟨hs', by rw [Set.mem_ofPred_eq, h_in_u]; exact hle⟩⟩)⟩
  obtain ⟨t₁, ht₁_pos, ht₁_cut⟩ := hcompact_cut
  let t₂ := min η (min t₁ (((κ - ε) / 2) * δ' ^ 2))
  have ht₂_pos : 0 < t₂ := lt_min hη (lt_min ht₁_pos
    (mul_pos (by linarith [hε_mem.2]) (sq_pos_of_pos hδ'.1)))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨t₂, ht₂_pos, fun t ht_ball ht_pos ↦ ?_⟩
  rw [mem_Ioi] at ht_pos
  have ht_lt : t < t₂ := by rwa [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_ball
  have ht_η : t ∈ Ioo (-η) η := ⟨by linarith, lt_of_lt_of_le ht_lt (min_le_left _ _)⟩
  have ht_t₁ : t < t₁ := lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_left _ _))
  have ht_δ' : t < ((κ - ε) / 2) * δ' ^ 2 :=
    lt_of_lt_of_le ht_lt ((min_le_right _ _).trans (min_le_right _ _))
  let S_t : Set ℝ := {s' : ℝ | p + s' • u + t • ξ ∈ K}
  let r₁ : ℝ := Real.sqrt (2 * t / (κ + ε))
  let r₂ : ℝ := Real.sqrt (2 * t / (κ - ε))
  have hsub_lo : Icc (-r₁) r₁ ⊆ S_t := fun s' hs' ↦ by
    have hs'_sq : s' ^ 2 ≤ 2 * t / (κ + ε) := by
      calc s' ^ 2 = |s'| ^ 2 := (sq_abs s').symm
        _ ≤ r₁ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hs') 2
        _ = 2 * t / (κ + ε) := Real.sq_sqrt (by positivity [hκ_pos, hε_mem.1])
    have hupper : ((κ + ε) / 2) * s' ^ 2 ≤ t := by
      have hnn : 0 ≤ (κ + ε) / 2 := by linarith [hκ_pos, hε_mem.1]
      have h1 := mul_le_mul_of_nonneg_left hs'_sq hnn
      have hne : κ + ε ≠ 0 := by linarith [hκ_pos, hε_mem.1]
      rwa [show ((κ + ε) / 2) * (2 * t / (κ + ε)) = t by field_simp [hne]] at h1
    have hs'_lt_δ' : s' ∈ Ioo (-δ') δ' := by
      have hsq_lt : s' ^ 2 < δ' ^ 2 := by
        have h1 : ((κ - ε) / 2) * s' ^ 2 ≤ ((κ + ε) / 2) * s' ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hε_mem.1]) (sq_nonneg _)
        exact lt_of_mul_lt_mul_left (by linarith : ((κ - ε) / 2) * s' ^ 2 < ((κ - ε) / 2) * δ' ^ 2)
          (by linarith [hε_mem.2])
      have habs := sq_lt_sq.mp hsq_lt
      rw [abs_of_pos hδ'.1] at habs; exact abs_lt.mp habs
    exact (hbox s' ⟨by linarith [hδ'.2, hs'_lt_δ'.1], by linarith [hδ'.2, hs'_lt_δ'.2]⟩
      t ht_η).mpr (le_trans (hquad' s' hs'_lt_δ').2 hupper)
  have hsub_hi : S_t ⊆ Icc (-r₂) r₂ := fun s' hs' ↦ by
    have hs'_lt_δ' : s' ∈ Ioo (-δ') δ' := ht₁_cut t ht_t₁ s' hs'
    have hlo : ((κ - ε) / 2) * s' ^ 2 ≤ t :=
      le_trans (hquad' s' hs'_lt_δ').1 ((hbox s' ⟨by linarith [hδ'.2, hs'_lt_δ'.1],
        by linarith [hδ'.2, hs'_lt_δ'.2]⟩ t ht_η).mp hs')
    exact abs_le.mp (Real.abs_le_sqrt (by rw [le_div_iff₀ (by linarith [hε_mem.2])]; linarith))
  have hvol_lo : 2 * r₁ ≤ volume.real S_t := by
    have h1 := measureReal_mono hsub_lo (μ := volume)
      ((measure_mono hsub_hi).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
    rwa [Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (2 * t / (κ + ε))]),
      sub_neg_eq_add, ← two_mul] at h1
  have hvol_hi : volume.real S_t ≤ 2 * r₂ := by
    have h2 := measureReal_mono hsub_hi (μ := volume)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    rwa [Real.volume_real_Icc_of_le (by linarith [Real.sqrt_nonneg (2 * t / (κ - ε))]),
      sub_neg_eq_add, ← two_mul] at h2
  have hL_eq : planarChordLength K ξ (rhoNeg K ξ + t) = volume.real S_t :=
    slice_shifted_eq_chordLength hξ hp_inner t
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hdiv_sqrt : ∀ a : ℝ, 0 < a →
      2 * Real.sqrt (2 * t / a) / Real.sqrt t = 2 * Real.sqrt (2 / a) := fun a ha ↦ by
    rw [show 2 * t / a = (2 / a) * t by ring, Real.sqrt_mul (by positivity)]
    field_simp [hsqrt_pos.ne']
  have hdiv_lo : f₁ ε ≤ planarChordLength K ξ (rhoNeg K ξ + t) / Real.sqrt t := by
    dsimp [f₁]; rw [hL_eq, ← hdiv_sqrt (κ + ε) (by linarith [hκ_pos, hε_mem.1])]
    exact div_le_div_of_nonneg_right hvol_lo hsqrt_pos.le
  have hdiv_hi : planarChordLength K ξ (rhoNeg K ξ + t) / Real.sqrt t ≤ f₂ ε := by
    dsimp [f₂]; rw [hL_eq, ← hdiv_sqrt (κ - ε) (by linarith [hε_mem.2])]
    exact div_le_div_of_nonneg_right hvol_hi hsqrt_pos.le
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hε_bounds.1], by linarith [hε_bounds.2]⟩

/-- Symmetric $\sqrt{t}$ chord asymptotic at an extremal Morse boundary point $p \in \partial K$
with $\langle p, \xi \rangle = \rho_+(\xi)$ and $H_Q(p) \neq 0$. -/
theorem tendsto_planarChordLength_div_sqrt_rhoPos
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    (Q : MvPolynomial (Fin 2) ℝ)
    (hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0)
    (hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ frontier K)
    (hp_inner : ⟪p, ξ⟫_ℝ = rhoPos K ξ)
    (hp_curv : MvPolynomial.eval (WithLp.ofLp p) (curvaturePoly Q) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t ↦ planarChordLength K ξ (rhoPos K ξ - t) / Real.sqrt t)
        (𝓝[>] 0) (𝓝 c) := by
  have hξ' : ‖-ξ‖ = 1 := by simpa using hξ
  have hp_in' : ⟪p, -ξ⟫_ℝ = rhoNeg K (-ξ) := by rw [inner_neg_right, hp_inner, rhoNeg_neg]
  obtain ⟨c, hc, htend⟩ := tendsto_planarChordLength_div_sqrt_rhoNeg hK Q hQ_zero hQ_grad
    hξ' hp hp_in' hp_curv
  refine ⟨c, hc, htend.congr fun t ↦ ?_⟩
  rw [rhoNeg_neg, show -rhoPos K ξ + t = -(rhoPos K ξ - t) by ring, planarChordLength_neg]

end MorseAsymptotics

/-! ### 5. Continuity of Planar Chord Length on the Unit Circle -/

section SphereContinuity

private lemma continuous_perpUnit2_local :
    Continuous (perpUnit2 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  have hsub : ∀ v₁ v₂ : EuclideanSpace ℝ (Fin 2),
      perpUnit2 v₁ - perpUnit2 v₂ = perpUnit2 (v₁ - v₂) := fun v₁ v₂ ↦ by
    ext i; fin_cases i <;> simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one]; ring
  exact Metric.continuous_iff.mpr fun v ε hε ↦ ⟨ε, hε, fun v' hv' ↦ by
    rw [dist_eq_norm, hsub, norm_perpUnit2]; exact hv'⟩

/-- Continuity of `planarChordLength K · t` on $S^1$ for every interior slice level
$t \in (\rho_-(\xi_0), \rho_+(\xi_0))$. -/
theorem tendsto_planarChordLength_sphere
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex.IsConvexBody K)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ‖ξ₀‖ = 1)
    {t : ℝ} (ht : t ∈ Ioo (rhoNeg K ξ₀) (rhoPos K ξ₀)) :
    Tendsto (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ planarChordLength K ξ t)
      (𝓝[Metric.sphere 0 1] ξ₀) (𝓝 (planarChordLength K ξ₀ t)) := by
  let S_of : EuclideanSpace ℝ (Fin 2) → Set ℝ := fun ξ ↦ {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K}
  let F : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun ξ ↦ (S_of ξ).indicator 1
  have hS_meas : ∀ ξ : EuclideanSpace ℝ (Fin 2), MeasurableSet (S_of ξ) := fun ξ ↦
    (hK.isClosed.preimage
      (continuous_const.add (continuous_id.smul continuous_const))).measurableSet
  have hF_int : ∀ ξ : EuclideanSpace ℝ (Fin 2), ∫ s : ℝ, F ξ s = planarChordLength K ξ t := by
    intro ξ
    rw [MeasureTheory.integral_indicator_one (hS_meas ξ), planarChordLength_apply,
      chordLength_apply]
  simp_rw [← hF_int]
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
  let bound : ℝ → ℝ := (Icc (-R) R).indicator 1
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (Eventually.of_forall fun ξ ↦ (measurable_const.indicator (hS_meas ξ)).aestronglyMeasurable)
    ?_ hbound_int ?_
  · refine eventually_nhdsWithin_of_forall fun ξ hξ_mem ↦ Eventually.of_forall fun s ↦ ?_
    have hξ : ‖ξ‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hξ_mem
    by_cases hsK : t • ξ + s • perpUnit2 ξ ∈ K
    · have hnorm_le : ‖t • ξ + s • perpUnit2 ξ‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hKR hsK
      have hs_abs : |s| ≤ R := by
        have hin : ⟪t • ξ + s • perpUnit2 ξ, perpUnit2 ξ⟫_ℝ = s := by
          rw [inner_add_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial,
            inner_perpUnit2_right, mul_zero, zero_add, real_inner_self_eq_norm_sq,
            norm_perpUnit2, hξ, one_pow, mul_one]
        calc |s| = |⟪t • ξ + s • perpUnit2 ξ, perpUnit2 ξ⟫_ℝ| := by rw [hin]
          _ ≤ ‖t • ξ + s • perpUnit2 ξ‖ * ‖perpUnit2 ξ‖ := abs_real_inner_le_norm _ _
          _ ≤ R := by rw [norm_perpUnit2, hξ, mul_one]; exact hnorm_le
      simp [F, bound, show s ∈ S_of ξ from hsK, abs_le.mp hs_abs]
    · simp only [F, Set.indicator_of_notMem (show s ∉ S_of ξ from hsK), norm_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s
  · have hZ_null : volume ({chordLeft K ξ₀ t, chordRight K ξ₀ t} : Set ℝ) = 0 :=
      (Set.toFinite _).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hZ_null] with s hs_not
    have hs_neL : s ≠ chordLeft K ξ₀ t := fun h ↦ hs_not (by simp [h])
    have hs_neR : s ≠ chordRight K ξ₀ t := fun h ↦ hs_not (by simp [h])
    have hψ_cont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ t • ξ + s • perpUnit2 ξ) :=
      ((continuous_id : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ξ)).const_smul t).add
        (continuous_perpUnit2_local.const_smul s)
    by_cases hs_mem : s ∈ Icc (chordLeft K ξ₀ t) (chordRight K ξ₀ t)
    · have hs_Ioo : s ∈ Ioo (chordLeft K ξ₀ t) (chordRight K ξ₀ t) :=
        ⟨lt_of_le_of_ne hs_mem.1 hs_neL.symm, lt_of_le_of_ne hs_mem.2 hs_neR⟩
      have hx₀_int : t • ξ₀ + s • perpUnit2 ξ₀ ∈ interior K := by
        change s ∈ {s : ℝ | t • ξ₀ + s • perpUnit2 ξ₀ ∈ interior K}
        rwa [slice_interior_eq_Ioo_chordLeft_chordRight hK hξ₀ ht]
      have hev : (fun ξ ↦ F ξ s) =ᶠ[𝓝 ξ₀] fun _ ↦ F ξ₀ s := by
        filter_upwards [hψ_cont.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds hx₀_int)] with ξ hξ_int
        simp [F, show s ∈ S_of ξ from interior_subset (s := K) hξ_int,
          show s ∈ S_of ξ₀ from interior_subset (s := K) hx₀_int]
      exact tendsto_const_nhds.congr' (hev.symm.filter_mono nhdsWithin_le_nhds)
    · have hx₀_notK : t • ξ₀ + s • perpUnit2 ξ₀ ∉ K := by
        change s ∉ {s : ℝ | t • ξ₀ + s • perpUnit2 ξ₀ ∈ K}
        rwa [slice_eq_Icc_chordLeft_chordRight hK hξ₀ ht]
      have hev : (fun ξ ↦ F ξ s) =ᶠ[𝓝 ξ₀] fun _ ↦ F ξ₀ s := by
        filter_upwards [hψ_cont.continuousAt.preimage_mem_nhds
          (hK.isClosed.isOpen_compl.mem_nhds hx₀_notK)] with ξ hξ_out
        simp [F, show s ∉ S_of ξ from hξ_out, show s ∉ S_of ξ₀ from hx₀_notK]
      exact tendsto_const_nhds.congr' (hev.symm.filter_mono nhdsWithin_le_nhds)

end SphereContinuity

end Papers.arxiv_2102_12275
