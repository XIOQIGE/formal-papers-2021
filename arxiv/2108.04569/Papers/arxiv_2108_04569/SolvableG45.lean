module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04569.AlmostEinstein
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Solvable Lie Group Family `G_{4,5}` with Left-Invariant Skew-Circulant Structure

This module formalizes Subsection 3.2 of Iva Dokuzova, *Curvature properties of Riemannian
manifolds with skew-circulant structures* (`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.SolvableG45`: the 4-dimensional real solvable Lie group
  `ℝ³ ⋊_{a,b} ℝ` with Lie algebra `\mathfrak{g}_{4,5}(a, b)` having nonzero brackets
  `[e₁, e₄] = e₁`, `[e₂, e₄] = a e₂`, `[e₃, e₄] = b e₃`.
* `Papers.arxiv_2108_04569.SolvableG45.riemannianMetric` and `SolvableG45.frame`: the
  left-invariant Riemannian metric `\exp(2t) dx₀² + \exp(2at) dx₁² + \exp(2bt) dx₂² + dt²` and
  orthonormal left-invariant frame `{e₁, e₂, e₃, e₄}` (`\eqref{g}`).
* `Papers.arxiv_2108_04569.SolvableG45.skewCirculantStructure`: the left-invariant
  skew-circulant structure `S e₁ = -e₄, S e₂ = e₁, S e₃ = e₂, S e₄ = e₃` (`\eqref{lie}`).
* `Papers.arxiv_2108_04569.SolvableG45.leviCivitaConnection_const_apply`: Levi-Civita connection
  coefficients `\nabla_{e₁} e₁ = -e₄`, `\nabla_{e₁} e₄ = e₁`, `\nabla_{e₂} e₂ = -a e₄`,
  `\nabla_{e₂} e₄ = a e₂`, `\nabla_{e₃} e₃ = -b e₄`, `\nabla_{e₃} e₄ = b e₃`.
* `Papers.arxiv_2108_04569.SolvableG45.riemannCurvatureTensor_frame_one_one`,
  `SolvableG45.hasCurvatureInvariance_one_one` (Proposition 3.7),
  `SolvableG45.not_hasPartialCurvatureInvariance_one_one`, and
  `SolvableG45.isEinstein_and_scalars_one_one`: at `a = b = 1`, `(G, g, S)` is a
  non-flat Einstein manifold with `τ = -12`, `τ* = 0`, satisfying `\eqref{R}` and
  failing `\eqref{R1}`.

## Source correspondence

* Subsection 3.2 (`\eqref{lie}`, `\eqref{g}`, `\eqref{rlamda}`, Proposition 3.7).
-/

public section

open Bundle Manifold CovariantDerivative VectorField Real
open scoped ContDiff LieGroup Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

local notation "P4" => ℝ × ℝ × ℝ × ℝ
local notation "I4" => 𝓘(ℝ, P4)

/-- The 4-dimensional solvable Lie group `G_{4,5}(a, b) = ℝ³ ⋊_{a,b} ℝ` with multiplication
`(x₀, x₁, x₂, t) * (y₀, y₁, y₂, s) = (x₀ + exp (-t) * y₀, x₁ + exp (-a * t) * y₁,
x₂ + exp (-b * t) * y₂, t + s)`, realizing Mubarakzyanov's Lie algebra `\mathfrak{g}_{4,5}`. -/
def SolvableG45 (_a _b : ℝ) : Type := P4

namespace SolvableG45

variable {a b : ℝ}

/-- Coordinate equivalence between `SolvableG45 a b` and `ℝ × ℝ × ℝ × ℝ`. -/
def toProd : SolvableG45 a b ≃ P4 := Equiv.refl _

instance : TopologicalSpace (SolvableG45 a b) := inferInstanceAs (TopologicalSpace P4)

instance : T2Space (SolvableG45 a b) := inferInstanceAs (T2Space P4)

instance : ChartedSpace P4 (SolvableG45 a b) := inferInstanceAs (ChartedSpace P4 P4)

instance : IsManifold I4 ω (SolvableG45 a b) := inferInstanceAs (IsManifold I4 ω P4)

/-- Point constructor `(x₀, x₁, x₂, t)` on `SolvableG45 a b`. -/
def mk (x₀ x₁ x₂ t : ℝ) : SolvableG45 a b := toProd.symm (x₀, x₁, x₂, t)

/-- First horizontal coordinate `x₀`. -/
def x₀ (p : SolvableG45 a b) : ℝ := (toProd p).1

/-- Second horizontal coordinate `x₁`. -/
def x₁ (p : SolvableG45 a b) : ℝ := (toProd p).2.1

/-- Third horizontal coordinate `x₂`. -/
def x₂ (p : SolvableG45 a b) : ℝ := (toProd p).2.2.1

/-- Vertical height coordinate `t`. -/
def t (p : SolvableG45 a b) : ℝ := (toProd p).2.2.2

@[simp] theorem x₀_mk (u v w s : ℝ) : (mk (a := a) (b := b) u v w s).x₀ = u := by rfl
@[simp] theorem x₁_mk (u v w s : ℝ) : (mk (a := a) (b := b) u v w s).x₁ = v := by rfl
@[simp] theorem x₂_mk (u v w s : ℝ) : (mk (a := a) (b := b) u v w s).x₂ = w := by rfl
@[simp] theorem t_mk (u v w s : ℝ) : (mk (a := a) (b := b) u v w s).t = s := by rfl

@[ext]
theorem ext {p q : SolvableG45 a b} (h₀ : p.x₀ = q.x₀) (h₁ : p.x₁ = q.x₁)
    (h₂ : p.x₂ = q.x₂) (ht : p.t = q.t) : p = q :=
  toProd.injective (Prod.ext h₀ (Prod.ext h₁ (Prod.ext h₂ ht)))

/-! ### Group and Lie group structure -/

instance : Mul (SolvableG45 a b) :=
  ⟨fun p q ↦ mk (p.x₀ + exp (-p.t) * q.x₀) (p.x₁ + exp (-a * p.t) * q.x₁)
    (p.x₂ + exp (-b * p.t) * q.x₂) (p.t + q.t)⟩

instance : One (SolvableG45 a b) := ⟨mk 0 0 0 0⟩

instance : Inv (SolvableG45 a b) :=
  ⟨fun p ↦ mk (-(exp p.t * p.x₀)) (-(exp (a * p.t) * p.x₁))
    (-(exp (b * p.t) * p.x₂)) (-p.t)⟩

@[simp] theorem x₀_mul (p q : SolvableG45 a b) : (p * q).x₀ = p.x₀ + exp (-p.t) * q.x₀ := by rfl
@[simp] theorem x₁_mul (p q : SolvableG45 a b) : (p * q).x₁ = p.x₁ + exp (-a * p.t) * q.x₁ := by rfl
@[simp] theorem x₂_mul (p q : SolvableG45 a b) : (p * q).x₂ = p.x₂ + exp (-b * p.t) * q.x₂ := by rfl
@[simp] theorem t_mul (p q : SolvableG45 a b) : (p * q).t = p.t + q.t := by rfl

@[simp] theorem x₀_one : (1 : SolvableG45 a b).x₀ = 0 := by rfl
@[simp] theorem x₁_one : (1 : SolvableG45 a b).x₁ = 0 := by rfl
@[simp] theorem x₂_one : (1 : SolvableG45 a b).x₂ = 0 := by rfl
@[simp] theorem t_one : (1 : SolvableG45 a b).t = 0 := by rfl

@[simp] theorem x₀_inv (p : SolvableG45 a b) : p⁻¹.x₀ = -(exp p.t * p.x₀) := by rfl
@[simp] theorem x₁_inv (p : SolvableG45 a b) : p⁻¹.x₁ = -(exp (a * p.t) * p.x₁) := by rfl
@[simp] theorem x₂_inv (p : SolvableG45 a b) : p⁻¹.x₂ = -(exp (b * p.t) * p.x₂) := by rfl
@[simp] theorem t_inv (p : SolvableG45 a b) : p⁻¹.t = -p.t := by rfl

instance : Group (SolvableG45 a b) where
  mul_assoc p q r := by
    ext <;> simp only [x₀_mul, x₁_mul, x₂_mul, t_mul, mul_add, neg_add, exp_add] <;> ring
  one_mul p := by ext <;> simp
  mul_one p := by ext <;> simp
  inv_mul_cancel p := by
    ext
    · simp only [x₀_mul, x₀_inv, t_inv, neg_neg, x₀_one]; ring
    · simp only [x₁_mul, x₁_inv, t_inv, neg_mul, mul_neg, neg_neg, x₁_one]; ring
    · simp only [x₂_mul, x₂_inv, t_inv, neg_mul, mul_neg, neg_neg, x₂_one]; ring
    · simp

instance : LieGroup I4 ω (SolvableG45 a b) where
  contMDiff_mul := by
    have h0 : ContDiff ℝ ω (fun q : P4 × P4 ↦ q.1.1 + exp (-q.1.2.2.2) * q.2.1) :=
      contDiff_fst.fst.add ((contDiff_fst.snd.snd.snd.neg.exp).mul contDiff_snd.fst)
    have h1 : ContDiff ℝ ω (fun q : P4 × P4 ↦ q.1.2.1 + exp (-a * q.1.2.2.2) * q.2.2.1) :=
      contDiff_fst.snd.fst.add
        (((contDiff_const.mul contDiff_fst.snd.snd.snd).exp).mul contDiff_snd.snd.fst)
    have h2 : ContDiff ℝ ω (fun q : P4 × P4 ↦ q.1.2.2.1 + exp (-b * q.1.2.2.2) * q.2.2.2.1) :=
      contDiff_fst.snd.snd.fst.add
        (((contDiff_const.mul contDiff_fst.snd.snd.snd).exp).mul contDiff_snd.snd.snd.fst)
    have h3 : ContDiff ℝ ω (fun q : P4 × P4 ↦ q.1.2.2.2 + q.2.2.2.2) :=
      contDiff_fst.snd.snd.snd.add contDiff_snd.snd.snd.snd
    have hpair : ContMDiff ((I4).prod (I4)) 𝓘(ℝ, P4 × P4) ω
        (fun q : SolvableG45 a b × SolvableG45 a b ↦ (toProd q.1, toProd q.2)) :=
      (contMDiff_fst : ContMDiff ((I4).prod (I4)) I4 ω
        (fun q : SolvableG45 a b × SolvableG45 a b ↦ toProd q.1)).prodMk_space
        (contMDiff_snd : ContMDiff ((I4).prod (I4)) I4 ω
          (fun q : SolvableG45 a b × SolvableG45 a b ↦ toProd q.2))
    exact (h0.prodMk (h1.prodMk (h2.prodMk h3))).contMDiff.comp hpair
  contMDiff_inv := by
    have h0 : ContDiff ℝ ω (fun q : P4 ↦ -(exp q.2.2.2 * q.1)) :=
      (contDiff_snd.snd.snd.exp.mul contDiff_fst).neg
    have h1 : ContDiff ℝ ω (fun q : P4 ↦ -(exp (a * q.2.2.2) * q.2.1)) :=
      ((contDiff_const.mul contDiff_snd.snd.snd).exp.mul contDiff_snd.fst).neg
    have h2 : ContDiff ℝ ω (fun q : P4 ↦ -(exp (b * q.2.2.2) * q.2.2.1)) :=
      ((contDiff_const.mul contDiff_snd.snd.snd).exp.mul contDiff_snd.snd.fst).neg
    have h3 : ContDiff ℝ ω (fun q : P4 ↦ -q.2.2.2) := contDiff_snd.snd.snd.neg
    exact (h0.prodMk (h1.prodMk (h2.prodMk h3))).contMDiff

/-! ### Left-invariant Riemannian metric `\eqref{g}` -/

private def c₀ : P4 →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
private def c₁ : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
private def c₂ : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))
private def c₃ : P4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private def metricForm (a b s : ℝ) : P4 →L[ℝ] P4 →L[ℝ] ℝ :=
  exp (2 * s) • c₀.smulRight c₀ + exp (2 * a * s) • c₁.smulRight c₁ +
    exp (2 * b * s) • c₂.smulRight c₂ + c₃.smulRight c₃

private theorem metricForm_apply (a b s : ℝ) (u v : P4) :
    metricForm a b s u v =
      exp (2 * s) * u.1 * v.1 + exp (2 * a * s) * u.2.1 * v.2.1 +
        exp (2 * b * s) * u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2 := by
  simp only [metricForm, c₀, c₁, c₂, c₃, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

private theorem contDiff_metricForm (a b : ℝ) :
    ContDiff ℝ ω (fun r : P4 ↦ metricForm a b r.2.2.2) := by
  have ht : ContDiff ℝ ω (fun r : P4 ↦ r.2.2.2) := contDiff_snd.snd.snd
  exact ((((contDiff_const.mul ht).exp.smul contDiff_const).add
    ((contDiff_const.mul ht).exp.smul contDiff_const)).add
    ((contDiff_const.mul ht).exp.smul contDiff_const)).add contDiff_const

private theorem isCoercive_metricForm (a b s : ℝ) : IsCoercive (metricForm a b s) := by
  let m := min (min (exp (2 * s)) (exp (2 * a * s))) (min (exp (2 * b * s)) 1)
  have hm : 0 < m :=
    lt_min (lt_min (exp_pos _) (exp_pos _)) (lt_min (exp_pos _) zero_lt_one)
  refine ⟨m / 4, by positivity, fun v ↦ ?_⟩
  rw [metricForm_apply]
  have h0 : m ≤ exp (2 * s) := (min_le_left _ _).trans (min_le_left _ _)
  have h1 : m ≤ exp (2 * a * s) := (min_le_left _ _).trans (min_le_right _ _)
  have h2 : m ≤ exp (2 * b * s) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : m ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hsum : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 + v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
    have hmax : ‖v‖ ≤ max (max |v.1| |v.2.1|) (max |v.2.2.1| |v.2.2.2|) := by
      simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      exact ⟨le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _),
        le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    have hsq : ‖v‖ ^ 2 ≤ (max (max |v.1| |v.2.1|) (max |v.2.2.1| |v.2.2.2|)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmax 2
    have h12 : (max |v.1| |v.2.1|) ^ 2 ≤ v.1 ^ 2 + v.2.1 ^ 2 := by
      rcases le_total |v.1| |v.2.1| with h | h
      · rw [max_eq_right h]; simp only [sq_abs]; linarith [sq_nonneg v.1]
      · rw [max_eq_left h]; simp only [sq_abs]; linarith [sq_nonneg v.2.1]
    have h34 : (max |v.2.2.1| |v.2.2.2|) ^ 2 ≤ v.2.2.1 ^ 2 + v.2.2.2 ^ 2 := by
      rcases le_total |v.2.2.1| |v.2.2.2| with h | h
      · rw [max_eq_right h]; simp only [sq_abs]; linarith [sq_nonneg v.2.2.1]
      · rw [max_eq_left h]; simp only [sq_abs]; linarith [sq_nonneg v.2.2.2]
    have htot : (max (max |v.1| |v.2.1|) (max |v.2.2.1| |v.2.2.2|)) ^ 2 ≤
        (max |v.1| |v.2.1|) ^ 2 + (max |v.2.2.1| |v.2.2.2|) ^ 2 := by
      rcases le_total (max |v.1| |v.2.1|) (max |v.2.2.1| |v.2.2.2|) with h | h
      · rw [max_eq_right h]; linarith [sq_nonneg (max |v.1| |v.2.1|)]
      · rw [max_eq_left h]; linarith [sq_nonneg (max |v.2.2.1| |v.2.2.2|)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h0 (sq_nonneg v.1),
    mul_le_mul_of_nonneg_right h1 (sq_nonneg v.2.1),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg v.2.2.1),
    mul_le_mul_of_nonneg_right h3 (sq_nonneg v.2.2.2),
    mul_le_mul_of_nonneg_left hsum hm.le]

private def baseCoerciveMetric (a b : ℝ) :
    ContMDiffRiemannianMetric I4 ω P4 (fun p : P4 ↦ TangentSpace I4 p) :=
  TauCeti.coerciveRiemannianMetric (fun r : P4 ↦ metricForm a b r.2.2.2)
    (contDiff_metricForm a b) (fun r v w ↦ by rw [metricForm_apply, metricForm_apply]; ring)
    fun r ↦ isCoercive_metricForm a b r.2.2.2

/-- Analytic left-invariant Riemannian metric on `SolvableG45 a b`. -/
def riemannianMetric (a b : ℝ) :
    ContMDiffRiemannianMetric I4 ω P4 (fun p : SolvableG45 a b ↦ TangentSpace I4 p) where
  inner p := (baseCoerciveMetric a b).inner (toProd p)
  symm p := (baseCoerciveMetric a b).symm (toProd p)
  pos p := (baseCoerciveMetric a b).pos (toProd p)
  isVonNBounded p := (baseCoerciveMetric a b).isVonNBounded (toProd p)
  contMDiff := (baseCoerciveMetric a b).contMDiff

instance (a b : ℝ) : RiemannianBundle (fun p : SolvableG45 a b ↦ TangentSpace I4 p) :=
  ⟨(riemannianMetric a b).toRiemannianMetric⟩

instance (a b : ℝ) :
    IsContMDiffRiemannianBundle I4 ω P4 (fun p : SolvableG45 a b ↦ TangentSpace I4 p) :=
  Bundle.instIsContMDiffRiemannianBundle (riemannianMetric a b)

@[simp]
theorem inner_def (p : SolvableG45 a b) (v w : TangentSpace I4 p) :
    ⟪v, w⟫ =
      exp (2 * p.t) * (tangentSpaceCastModel I4 p v).1 * (tangentSpaceCastModel I4 p w).1 +
        exp (2 * a * p.t) * (tangentSpaceCastModel I4 p v).2.1 *
          (tangentSpaceCastModel I4 p w).2.1 +
        exp (2 * b * p.t) * (tangentSpaceCastModel I4 p v).2.2.1 *
          (tangentSpaceCastModel I4 p w).2.2.1 +
        (tangentSpaceCastModel I4 p v).2.2.2 * (tangentSpaceCastModel I4 p w).2.2.2 :=
  (TauCeti.coerciveRiemannianMetric_inner _ _ _ _ (toProd p) v w).trans (metricForm_apply _ _ _ _ _)

/-! ### Left-invariant orthonormal frame `{e₁, e₂, e₃, e₄}` (`\eqref{g}`) and brackets -/

/-- The left-invariant vector fields `e₁, e₂, e₃, e₄` (indexed by `0, 1, 2, 3`) of
`SolvableG45 a b`. -/
def frame (a b : ℝ) (p : SolvableG45 a b) (i : Fin 4) : TangentSpace I4 p :=
  (tangentSpaceCastModel I4 p).symm <|
    match i with
    | 0 => (exp (-p.t), 0, 0, 0)
    | 1 => (0, exp (-a * p.t), 0, 0)
    | 2 => (0, 0, exp (-b * p.t), 0)
    | 3 => (0, 0, 0, 1)

/-- `frame a b` is `g`-orthonormal at every point (`g(eᵢ, eⱼ) = δᵢⱼ`, `\eqref{g}`). -/
theorem inner_frame_eq_ite (a b : ℝ) (p : SolvableG45 a b) (i j : Fin 4) :
    ⟪frame a b p i, frame a b p j⟫ = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp only [frame, inner_def, ContinuousLinearEquiv.apply_symm_apply,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, ↓reduceIte]
  all_goals first
    | (norm_num; done)
    | (rw [← exp_add, ← exp_add]; convert Real.exp_zero using 2; ring)

/-- Smoothness of each left-invariant frame field `frame a b · i`. -/
theorem contMDiff_frame (a b : ℝ) (i : Fin 4) :
    ContMDiff I4 (I4).tangent ∞
      (fun p : SolvableG45 a b ↦ TotalSpace.mk' P4 p (frame a b p i)) := by
  have ht : ContDiff ℝ ∞ (fun p : P4 ↦ p.2.2.2) := contDiff_snd.snd.snd
  fin_cases i
  · have h : ContMDiff I4 (I4).tangent ∞
        (fun p : P4 ↦ TotalSpace.mk' P4 p
          ((tangentSpaceCastModel I4 p).symm (exp (-p.2.2.2), 0, 0, 0))) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)
        (V := fun p : P4 ↦ (tangentSpaceCastModel I4 p).symm (exp (-p.2.2.2), 0, 0, 0))).2
        ((ht.neg.exp).prodMk (contDiff_const.prodMk (contDiff_const.prodMk contDiff_const)))
    exact h
  · have h : ContMDiff I4 (I4).tangent ∞
        (fun p : P4 ↦ TotalSpace.mk' P4 p
          ((tangentSpaceCastModel I4 p).symm (0, exp (-a * p.2.2.2), 0, 0))) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)
        (V := fun p : P4 ↦ (tangentSpaceCastModel I4 p).symm (0, exp (-a * p.2.2.2), 0, 0))).2
        (contDiff_const.prodMk
          (((contDiff_const.mul ht).exp).prodMk (contDiff_const.prodMk contDiff_const)))
    exact h
  · have h : ContMDiff I4 (I4).tangent ∞
        (fun p : P4 ↦ TotalSpace.mk' P4 p
          ((tangentSpaceCastModel I4 p).symm (0, 0, exp (-b * p.2.2.2), 0))) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)
        (V := fun p : P4 ↦ (tangentSpaceCastModel I4 p).symm (0, 0, exp (-b * p.2.2.2), 0))).2
        (contDiff_const.prodMk
          (contDiff_const.prodMk (((contDiff_const.mul ht).exp).prodMk contDiff_const)))
    exact h
  · have h : ContMDiff I4 (I4).tangent ∞
        (fun p : P4 ↦ TotalSpace.mk' P4 p
          ((tangentSpaceCastModel I4 p).symm (0, 0, 0, 1))) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)
        (V := fun p : P4 ↦ (tangentSpaceCastModel I4 p).symm (0, 0, 0, 1))).2 contDiff_const
    exact h

private def leftMulLinear (p : SolvableG45 a b) : P4 →L[ℝ] P4 :=
  (exp (-p.t) • c₀).prod ((exp (-a * p.t) • c₁).prod ((exp (-b * p.t) • c₂).prod c₃))

private theorem tangentSpaceCastModel_mfderiv_mul_left (p q : SolvableG45 a b)
    (v : TangentSpace I4 q) :
    tangentSpaceCastModel I4 (p * q) (mfderiv I4 I4 (p * ·) q v) =
      leftMulLinear p (tangentSpaceCastModel I4 q v) := by
  have heq : (p * · : SolvableG45 a b → SolvableG45 a b) =
      toProd.symm ∘ (fun r : P4 ↦ leftMulLinear p r + toProd p) ∘ toProd := by
    funext r
    apply SolvableG45.ext <;>
      (simp only [x₀_mul, x₁_mul, x₂_mul, t_mul];
       simp [leftMulLinear, c₀, c₁, c₂, c₃, x₀, x₁, x₂, t];
       ring)
  have hm :=
    (((leftMulLinear p).hasFDerivAt (x := toProd q)).add_const (toProd p)).hasMFDerivAt.mfderiv
  rw [heq]
  exact congrArg (fun L : TangentSpace I4 q →L[ℝ] TangentSpace I4 (p * q) ↦
    tangentSpaceCastModel I4 (p * q) (L v)) hm

/-- Each `frame a b · i` is left-invariant (`eᵢ(p) = (dL_p)_1 eᵢ(1)`). -/
theorem frame_eq_mulInvariantVectorField (a b : ℝ) (p : SolvableG45 a b) (i : Fin 4) :
    frame a b p i = mulInvariantVectorField (frame a b 1 i) p := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply]
  apply (tangentSpaceCastModel I4 p).injective
  have hp1 : p * (1 : SolvableG45 a b) = p := mul_one p
  have hcast : tangentSpaceCastModel I4 p
      (mfderiv I4 I4 (p * ·) 1 (frame a b 1 i)) =
      leftMulLinear p (tangentSpaceCastModel I4 (1 : SolvableG45 a b) (frame a b 1 i)) := by
    have h := tangentSpaceCastModel_mfderiv_mul_left p (1 : SolvableG45 a b) (frame a b 1 i)
    rw [hp1] at h
    exact h
  rw [hcast]
  fin_cases i <;>
    simp [frame, leftMulLinear, c₀, c₁, c₂, c₃]

private theorem hasFDerivAt_prod4 {f₀ f₁ f₂ f₃ : P4 → ℝ} {f₀' f₁' f₂' f₃' : P4 →L[ℝ] ℝ} {r : P4}
    (h₀ : HasFDerivAt f₀ f₀' r) (h₁ : HasFDerivAt f₁ f₁' r)
    (h₂ : HasFDerivAt f₂ f₂' r) (h₃ : HasFDerivAt f₃ f₃' r) :
    HasFDerivAt (fun q : P4 ↦ ((f₀ q, f₁ q, f₂ q, f₃ q) : P4))
      (f₀'.prod (f₁'.prod (f₂'.prod f₃'))) r :=
  h₀.prodMk (h₁.prodMk (h₂.prodMk h₃))

/-- Lie brackets of `frame a b`: `[e₁, e₄] = e₁`, `[e₂, e₄] = a e₂`, `[e₃, e₄] = b e₃`, and
all horizontal pairs commute (`\eqref{skobki1}`). -/
theorem mlieBracket_frame (a b : ℝ) (p : SolvableG45 a b) :
    mlieBracket I4 (frame a b · 0) (frame a b · 3) p = frame a b p 0 ∧
    mlieBracket I4 (frame a b · 1) (frame a b · 3) p = a • frame a b p 1 ∧
    mlieBracket I4 (frame a b · 2) (frame a b · 3) p = b • frame a b p 2 ∧
    mlieBracket I4 (frame a b · 0) (frame a b · 1) p = 0 ∧
    mlieBracket I4 (frame a b · 0) (frame a b · 2) p = 0 ∧
    mlieBracket I4 (frame a b · 1) (frame a b · 2) p = 0 := by
  have hbr (i j : Fin 4) :
      mlieBracket I4 (frame a b · i) (frame a b · j) p =
        (tangentSpaceCastModel I4 p).symm
          (fderiv ℝ (fun r : P4 ↦ tangentSpaceCastModel I4 (toProd.symm r)
              (frame a b (toProd.symm r) j)) (toProd p)
            (tangentSpaceCastModel I4 p (frame a b p i)) -
          fderiv ℝ (fun r : P4 ↦ tangentSpaceCastModel I4 (toProd.symm r)
              (frame a b (toProd.symm r) i)) (toProd p)
            (tangentSpaceCastModel I4 p (frame a b p j))) := by
    let V (k : Fin 4) : ∀ y : P4, TangentSpace 𝓘(ℝ, P4) y :=
      fun y ↦ tangentSpaceCastModel I4 (toProd.symm y) (frame a b (toProd.symm y) k)
    change VectorField.mlieBracket 𝓘(ℝ, P4) (V i) (V j) (toProd p) = _
    rw [VectorField.mlieBracket_eq_lieBracket]
    rfl
  have hd (c : ℝ) (r : P4) :
      HasFDerivAt (fun q : P4 ↦ exp (c * q.2.2.2))
        (exp (c * r.2.2.2) • c • c₃) r :=
    (((c₃.hasFDerivAt (x := r)).const_mul c).exp)
  have hc0 : HasFDerivAt (fun _ : P4 ↦ (0 : ℝ)) (0 : P4 →L[ℝ] ℝ) (toProd p) :=
    hasFDerivAt_const (0 : ℝ) (toProd p)
  have hconst : fderiv ℝ (fun _ : P4 ↦ ((0, 0, 0, 1) : P4)) (toProd p) = 0 :=
    congrFun (fderiv_const ((0, 0, 0, 1) : P4)) (toProd p)
  have h0 : HasFDerivAt (fun q : P4 ↦ (exp (-q.2.2.2), 0, 0, 0))
      ((exp (-1 * (toProd p).2.2.2) • (-1 : ℝ) • c₃).prod
        ((0 : P4 →L[ℝ] ℝ).prod ((0 : P4 →L[ℝ] ℝ).prod (0 : P4 →L[ℝ] ℝ)))) (toProd p) := by
    simpa using hasFDerivAt_prod4 (hd (-1) (toProd p)) hc0 hc0 hc0
  have h1 := hasFDerivAt_prod4 hc0 (hd (-a) (toProd p)) hc0 hc0
  have h2 := hasFDerivAt_prod4 hc0 hc0 (hd (-b) (toProd p)) hc0
  have ht_symm (r : P4) : (toProd.symm r : SolvableG45 a b).t = r.2.2.2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, ht_symm]
    rw [hconst, h0.fderiv]
    simp [c₃, t]
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, map_smul, ht_symm]
    rw [hconst, h1.fderiv]
    simp [c₃, t]; ring
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, map_smul, ht_symm]
    rw [hconst, h2.fderiv]
    simp [c₃, t]; ring
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, map_zero, ht_symm]
    rw [h0.fderiv, h1.fderiv]
    simp [c₃]
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, map_zero, ht_symm]
    rw [h0.fderiv, h2.fderiv]
    simp [c₃]
  · rw [hbr]
    apply (tangentSpaceCastModel I4 p).injective
    simp only [ContinuousLinearEquiv.apply_symm_apply, frame, map_zero, ht_symm]
    rw [h1.fderiv, h2.fderiv]
    simp [c₃]

private theorem linearIndependent_frame (a b : ℝ) (p : SolvableG45 a b) :
    LinearIndependent ℝ (frame a b p) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 : ⟪(∑ j : Fin 4, c j • frame a b p j), frame a b p i⟫ = 0 := by
    rw [hc, inner_zero_left]
  simp only [sum_inner, real_inner_smul_left, inner_frame_eq_ite, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  exact h0

private def frameBasis (a b : ℝ) (p : SolvableG45 a b) :
    Module.Basis (Fin 4) ℝ (TangentSpace I4 p) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_frame a b p)
    (by
      change Fintype.card (Fin 4) = Module.finrank ℝ P4
      simp [Module.finrank_prod])

@[simp]
private theorem frameBasis_apply (a b : ℝ) (p : SolvableG45 a b) (i : Fin 4) :
    frameBasis a b p i = frame a b p i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i

/-! ### Left-invariant skew-circulant structure (`\eqref{lie}`) -/

private def skewEndoModel (a b s : ℝ) : P4 →L[ℝ] P4 :=
  (exp ((a - 1) * s) • c₁).prod
    ((exp ((b - a) * s) • c₂).prod ((exp (-b * s) • c₃).prod (-(exp s • c₀))))

private theorem skewEndoModel_apply (a b s : ℝ) (v : P4) :
    skewEndoModel a b s v =
      (exp ((a - 1) * s) * v.2.1, exp ((b - a) * s) * v.2.2.1,
        exp (-b * s) * v.2.2.2, -(exp s * v.1)) := by
  simp [skewEndoModel, c₀, c₁, c₂, c₃]

private def prodClm {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] :
    ((P4 →L[ℝ] F₁) × (P4 →L[ℝ] F₂)) →L[ℝ] (P4 →L[ℝ] F₁ × F₂) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ p.1.prod p.2
      map_add' := fun p q ↦ by ext <;> rfl
      map_smul' := fun c p ↦ by ext <;> rfl }
    1
    (fun p ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg p)]
      intro x
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(p.1.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)),
        (p.2.le_opNorm x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))⟩)

private theorem contDiff_clm_prod {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {f : P4 → P4 →L[ℝ] F₁} {g : P4 → P4 →L[ℝ] F₂}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun r ↦ (f r).prod (g r)) := by
  have h := (prodClm (F₁ := F₁) (F₂ := F₂)).contDiff.comp (hf.prodMk hg)
  exact h

private def skewEndoAt (a b : ℝ) (p : SolvableG45 a b) :
    TangentSpace I4 p →L[ℝ] TangentSpace I4 p :=
  (tangentSpaceCastModel I4 p).symm.toContinuousLinearMap.comp
    ((skewEndoModel a b p.t).comp (tangentSpaceCastModel I4 p).toContinuousLinearMap)

/-- The left-invariant smooth skew-circulant Riemannian structure `S` on `SolvableG45 a b`
defined by `Se₁ = -e₄, Se₂ = e₁, Se₃ = e₂, Se₄ = e₃` (`\eqref{lie}`). -/
def skewCirculantStructure (a b : ℝ) :
    SmoothSkewCirculantStructure I4 (SolvableG45 a b) where
  toEndomorphism :=
    ⟨fun p ↦ skewEndoAt a b p, fun p ↦ by
      rw [contMDiffAt_hom_bundle]
      have ht : ContDiff ℝ ∞ (fun r : P4 ↦ r.2.2.2) := contDiff_snd.snd.snd
      have hc : ContDiff ℝ ∞ (fun r : P4 ↦ skewEndoModel a b r.2.2.2) :=
        contDiff_clm_prod
          (((contDiff_const.mul ht).exp).smul (contDiff_const (c := c₁)))
          (contDiff_clm_prod
            (((contDiff_const.mul ht).exp).smul (contDiff_const (c := c₂)))
            (contDiff_clm_prod
              (((contDiff_const.mul ht).exp).smul (contDiff_const (c := c₃)))
              ((ht.exp.smul (contDiff_const (c := c₀))).neg)))
      refine ⟨contMDiffAt_id, ?_⟩
      have hcoord : (fun x : SolvableG45 a b ↦
          ContinuousLinearMap.inCoordinates P4 (TangentSpace I4) P4 (TangentSpace I4)
            p x p x (skewEndoAt a b x)) =
          fun x : P4 ↦ skewEndoModel a b x.2.2.2 := by
        funext x
        exact (inCoordinates_tangent_bundle_core_model_space (I := I4) (I' := I4)
          p x p x (skewEndoAt a b x)).trans (ContinuousLinearMap.ext fun _ ↦ rfl)
      rw [hcoord]
      exact hc.contMDiff.contMDiffAt (x := toProd p)⟩
  exists_isSkewCirculantFrame p := by
    refine ⟨frameBasis a b p, ?_⟩
    rw [isSkewCirculantFrame_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply (tangentSpaceCastModel I4 p).injective <;>
      simp [ContMDiffSection.coeFn_mk, skewEndoAt, frame, skewEndoModel_apply, ← exp_add]
    all_goals ring
  inner_map_eq p u v := by
    simp only [ContMDiffSection.coeFn_mk, skewEndoAt, SolvableG45.inner_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, skewEndoModel_apply]
    have h0 : exp (2 * p.t) * (exp ((a - 1) * p.t) * (tangentSpaceCastModel I4 p u).2.1) *
        (exp ((a - 1) * p.t) * (tangentSpaceCastModel I4 p v).2.1) =
        exp (2 * a * p.t) * (tangentSpaceCastModel I4 p u).2.1 *
          (tangentSpaceCastModel I4 p v).2.1 := by
      have he : exp (2 * p.t) * exp ((a - 1) * p.t) * exp ((a - 1) * p.t) =
          exp (2 * a * p.t) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination (tangentSpaceCastModel I4 p u).2.1 *
        (tangentSpaceCastModel I4 p v).2.1 * he
    have h1 : exp (2 * a * p.t) * (exp ((b - a) * p.t) * (tangentSpaceCastModel I4 p u).2.2.1) *
        (exp ((b - a) * p.t) * (tangentSpaceCastModel I4 p v).2.2.1) =
        exp (2 * b * p.t) * (tangentSpaceCastModel I4 p u).2.2.1 *
          (tangentSpaceCastModel I4 p v).2.2.1 := by
      have he : exp (2 * a * p.t) * exp ((b - a) * p.t) * exp ((b - a) * p.t) =
          exp (2 * b * p.t) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      linear_combination (tangentSpaceCastModel I4 p u).2.2.1 *
        (tangentSpaceCastModel I4 p v).2.2.1 * he
    have h2 : exp (2 * b * p.t) * (exp (-b * p.t) * (tangentSpaceCastModel I4 p u).2.2.2) *
        (exp (-b * p.t) * (tangentSpaceCastModel I4 p v).2.2.2) =
        (tangentSpaceCastModel I4 p u).2.2.2 * (tangentSpaceCastModel I4 p v).2.2.2 := by
      have he : exp (2 * b * p.t) * exp (-b * p.t) * exp (-b * p.t) = 1 := by
        rw [← exp_add, ← exp_add]
        have hz : 2 * b * p.t + -b * p.t + -b * p.t = 0 := by ring
        rw [hz, exp_zero]
      linear_combination (tangentSpaceCastModel I4 p u).2.2.2 *
        (tangentSpaceCastModel I4 p v).2.2.2 * he
    have h3 : (-(exp p.t * (tangentSpaceCastModel I4 p u).1)) *
        (-(exp p.t * (tangentSpaceCastModel I4 p v).1)) =
        exp (2 * p.t) * (tangentSpaceCastModel I4 p u).1 * (tangentSpaceCastModel I4 p v).1 := by
      have he : exp p.t * exp p.t = exp (2 * p.t) := by rw [← exp_add]; congr 1; ring
      linear_combination (tangentSpaceCastModel I4 p u).1 *
        (tangentSpaceCastModel I4 p v).1 * he
    linarith

private theorem skewCirculantStructure_apply (a b : ℝ) (p : SolvableG45 a b) :
    skewCirculantStructure a b p = skewEndoAt a b p := rfl

@[simp]
theorem skewCirculantStructure_frame (a b : ℝ) (p : SolvableG45 a b) :
    skewCirculantStructure a b p (frame a b p 0) = -frame a b p 3 ∧
    skewCirculantStructure a b p (frame a b p 1) = frame a b p 0 ∧
    skewCirculantStructure a b p (frame a b p 2) = frame a b p 1 ∧
    skewCirculantStructure a b p (frame a b p 3) = frame a b p 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply (tangentSpaceCastModel I4 p).injective <;>
    simp only [skewCirculantStructure_apply, skewEndoAt, frame, skewEndoModel_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, map_neg, Prod.neg_mk, neg_zero, ← exp_add]
  all_goals first
    | (norm_num; done)
    | (refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> congr 1 <;> ring)

/-! ### Levi-Civita connection and curvature at `a = b = 1` (Proposition 3.7) -/

/-- Coordinate-constant vector field on `SolvableG45 a b` with model value `v`. -/
def constantField (a b : ℝ) (v : P4) (p : SolvableG45 a b) : TangentSpace I4 p :=
  (tangentSpaceCastModel I4 p).symm v

/-- Every coordinate-constant vector field on `SolvableG45 a b` is smooth. -/
theorem contMDiff_constantField (a b : ℝ) (v : P4) :
    ContMDiff I4 (I4).tangent ∞
      (fun p : SolvableG45 a b ↦ TotalSpace.mk' P4 p (constantField a b v p)) := by
  have h : ContMDiff I4 (I4).tangent ∞
      (fun p : P4 ↦ TotalSpace.mk' P4 p ((tangentSpaceCastModel I4 p).symm v)) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)
      (V := fun p : P4 ↦ (tangentSpaceCastModel I4 p).symm v)).2 contDiff_const
  exact h

@[simp]
theorem leviCivitaConnection_const_apply (p : SolvableG45 a b) (u v : P4) :
    tangentSpaceCastModel I4 p
      (leviCivitaConnection I4 (SolvableG45 a b) (constantField a b v) p
        ((tangentSpaceCastModel I4 p).symm u)) =
      (u.2.2.2 * v.1 + v.2.2.2 * u.1,
        a * (u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
        b * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1),
        -exp (2 * p.t) * u.1 * v.1 - a * exp (2 * a * p.t) * u.2.1 * v.2.1 -
          b * exp (2 * b * p.t) * u.2.2.1 * v.2.2.1) := by
  let ans : P4 := (u.2.2.2 * v.1 + v.2.2.2 * u.1,
    a * (u.2.2.2 * v.2.1 + v.2.2.2 * u.2.1),
    b * (u.2.2.2 * v.2.2.1 + v.2.2.2 * u.2.2.1),
    -exp (2 * p.t) * u.1 * v.1 - a * exp (2 * a * p.t) * u.2.1 * v.2.1 -
      b * exp (2 * b * p.t) * u.2.2.1 * v.2.2.1)
  have heq : leviCivitaConnection I4 (SolvableG45 a b) (constantField a b v) p
      (constantField a b u p) = constantField a b ans p := by
    apply ext_inner_right ℝ
    intro w
    obtain ⟨w, rfl⟩ := (tangentSpaceCastModel I4 p).symm.surjective w
    have h := two_inner_leviCivitaConnection_eq_koszul (I := I4) (M := SolvableG45 a b)
      ((contMDiff_constantField a b u p).mdifferentiableAt (by simp))
      ((contMDiff_constantField a b v p).mdifferentiableAt (by simp))
      ((contMDiff_constantField a b w p).mdifferentiableAt (by simp))
    rw [TauCeti.Manifold.koszul_apply] at h
    have hbr (x y : P4) : mlieBracket I4 (constantField a b x) (constantField a b y) p = 0 :=
      mlieBracket_const_model_space x y (toProd p)
    have hd (x y z : P4) :
        mvfderiv (I := I4)
            (fun q : SolvableG45 a b ↦ ⟪constantField a b x q, constantField a b y q⟫) p
            (constantField a b z p) =
          2 * exp (2 * p.t) * z.2.2.2 * x.1 * y.1 +
            2 * a * exp (2 * a * p.t) * z.2.2.2 * x.2.1 * y.2.1 +
            2 * b * exp (2 * b * p.t) * z.2.2.2 * x.2.2.1 * y.2.2.1 := by
      have hf : (fun q : SolvableG45 a b ↦ ⟪constantField a b x q, constantField a b y q⟫) =
          fun q : SolvableG45 a b ↦ exp (2 * q.t) * x.1 * y.1 +
            exp (2 * a * q.t) * x.2.1 * y.2.1 +
            exp (2 * b * q.t) * x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2 := by
        funext q; simp [SolvableG45.inner_def, constantField]
      rw [hf]
      change mfderiv I4 𝓘(ℝ) (fun y_1 : P4 ↦ exp (2 * c₃ y_1) * x.1 * y.1 +
        exp (2 * a * c₃ y_1) * x.2.1 * y.2.1 +
        exp (2 * b * c₃ y_1) * x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2) (toProd p) z = _
      rw [mfderiv_eq_fderiv]
      have hc3 := c₃.hasFDerivAt (x := toProd p)
      have hderiv := (((((hc3.const_mul 2).exp).mul_const x.1).mul_const y.1).add
        ((((hc3.const_mul (2 * a)).exp).mul_const x.2.1).mul_const y.2.1)).add
        ((((hc3.const_mul (2 * b)).exp).mul_const x.2.2.1).mul_const y.2.2.1)
      have hderiv' := hderiv.add_const (x.2.2.2 * y.2.2.2)
      simp only [Pi.add_apply] at hderiv'
      rw [hderiv'.fderiv]
      have hcomp :
          (((NormedSpace.fromTangentSpace
                (exp (2 * c₃ (toProd p)) * x.1 * y.1 +
                  exp (2 * a * c₃ (toProd p)) * x.2.1 * y.2.1 +
                  exp (2 * b * c₃ (toProd p)) * x.2.2.1 * y.2.2.1 +
                  x.2.2.2 * y.2.2.2)).symm.toContinuousLinearMap.comp
              ((y.1 • x.1 • exp (2 * c₃ (toProd p)) • (2 : ℝ) • c₃ +
                  y.2.1 • x.2.1 • exp (2 * a * c₃ (toProd p)) • (2 * a) • c₃ +
                  y.2.2.1 • x.2.2.1 • exp (2 * b * c₃ (toProd p)) • (2 * b) • c₃).comp
                (NormedSpace.fromTangentSpace (toProd p)).toContinuousLinearMap)) z) =
          (y.1 • x.1 • exp (2 * c₃ (toProd p)) • (2 : ℝ) • c₃ +
              y.2.1 • x.2.1 • exp (2 * a * c₃ (toProd p)) • (2 * a) • c₃ +
              y.2.2.1 • x.2.2.1 • exp (2 * b * c₃ (toProd p)) • (2 * b) • c₃) z := rfl
      rw [hcomp]
      simp [c₃, t, mul_assoc, mul_left_comm, mul_comm]; congr
    simp only [hbr, inner_zero_left, hd] at h
    simp only [SolvableG45.inner_def, constantField, ContinuousLinearEquiv.apply_symm_apply] at h ⊢
    dsimp only [ans]
    linear_combination h / 2
  exact congrArg (tangentSpaceCastModel I4 p) heq

/-- Curvature tensor of `SolvableG45 1 1`: at `a = b = 1`, the metric has constant sectional
curvature `-1`, i.e., `R(x, y)z = g(x, z) y - g(y, z) x` (corresponding to `R_{1212} = R_{1414} =
R₂₃₂₃ = R₃₄₃₄ = R₁₃₁₃ = R₂₄₂₄ = 1` in `\eqref{rlamda}`). -/
theorem curvatureTensor_one_one (p : SolvableG45 1 1) (x y z : TangentSpace I4 p) :
    (leviCivitaConnection I4 (SolvableG45 1 1)).curvatureTensor p x y z =
      ⟪x, z⟫ • y - ⟪y, z⟫ • x := by
  let cov := leviCivitaConnection I4 (SolvableG45 1 1)
  obtain ⟨u, rfl⟩ := (tangentSpaceCastModel I4 p).symm.surjective x
  obtain ⟨v, rfl⟩ := (tangentSpaceCastModel I4 p).symm.surjective y
  obtain ⟨w, rfl⟩ := (tangentSpaceCastModel I4 p).symm.surjective z
  have h1 (a' b' : P4) :
      (fun q : SolvableG45 1 1 ↦ cov (constantField 1 1 b') q (constantField 1 1 a' q)) =
        constantField 1 1
          (a'.2.2.2 * b'.1 + b'.2.2.2 * a'.1, a'.2.2.2 * b'.2.1 + b'.2.2.2 * a'.2.1,
            a'.2.2.2 * b'.2.2.1 + b'.2.2.2 * a'.2.2.1, 0) +
        (fun q : SolvableG45 1 1 ↦ exp (2 * q.t)) •
          constantField 1 1 (0, 0, 0, -a'.1 * b'.1 - a'.2.1 * b'.2.1 - a'.2.2.1 * b'.2.2.1) := by
    funext q
    apply (tangentSpaceCastModel I4 q).injective
    rw [Pi.add_apply, Pi.smul_apply', map_add, map_smul]
    dsimp only [cov, constantField]
    rw [leviCivitaConnection_const_apply]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp
    ring
  have h2 (a' b' d' : P4) :
      tangentSpaceCastModel I4 p
        (cov (fun q ↦ cov (constantField 1 1 d') q (constantField 1 1 b' q)) p
          (constantField 1 1 a' p)) =
        (a'.2.2.2 * (b'.2.2.2 * d'.1 + d'.2.2.2 * b'.1) +
            (-exp (2 * p.t) * b'.1 * d'.1 - exp (2 * p.t) * b'.2.1 * d'.2.1 -
              exp (2 * p.t) * b'.2.2.1 * d'.2.2.1) * a'.1,
          a'.2.2.2 * (b'.2.2.2 * d'.2.1 + d'.2.2.2 * b'.2.1) +
            (-exp (2 * p.t) * b'.1 * d'.1 - exp (2 * p.t) * b'.2.1 * d'.2.1 -
              exp (2 * p.t) * b'.2.2.1 * d'.2.2.1) * a'.2.1,
          a'.2.2.2 * (b'.2.2.2 * d'.2.2.1 + d'.2.2.2 * b'.2.2.1) +
            (-exp (2 * p.t) * b'.1 * d'.1 - exp (2 * p.t) * b'.2.1 * d'.2.1 -
              exp (2 * p.t) * b'.2.2.1 * d'.2.2.1) * a'.2.2.1,
          -exp (2 * p.t) * a'.1 * (b'.2.2.2 * d'.1 + d'.2.2.2 * b'.1) -
            exp (2 * p.t) * a'.2.1 * (b'.2.2.2 * d'.2.1 + d'.2.2.2 * b'.2.1) -
            exp (2 * p.t) * a'.2.2.1 * (b'.2.2.2 * d'.2.2.1 + d'.2.2.2 * b'.2.2.1) +
            2 * exp (2 * p.t) * a'.2.2.2 *
              (-b'.1 * d'.1 - b'.2.1 * d'.2.1 - b'.2.2.1 * d'.2.2.1)) := by
    have hexp : MDifferentiableAt I4 𝓘(ℝ) (fun q : SolvableG45 1 1 ↦ exp (2 * q.t)) p :=
      ((((c₃.hasFDerivAt (x := toProd p)).const_mul 2).exp).differentiableAt.mdifferentiableAt)
    have hmv : mvfderiv (I := I4) (fun q : SolvableG45 1 1 ↦ exp (2 * q.t)) p
        (constantField 1 1 a' p) = 2 * exp (2 * p.t) * a'.2.2.2 := by
      change mfderiv I4 𝓘(ℝ) (fun r : P4 ↦ exp (2 * c₃ r)) (toProd p) a' = _
      rw [mfderiv_eq_fderiv, (((c₃.hasFDerivAt (x := toProd p)).const_mul 2).exp).fderiv]
      have hcomp :
          (((NormedSpace.fromTangentSpace (exp (2 * c₃ (toProd p)))).symm.toContinuousLinearMap.comp
              ((exp (2 * c₃ (toProd p)) • (2 : ℝ) • c₃).comp
                (NormedSpace.fromTangentSpace (toProd p)).toContinuousLinearMap)) a') =
          (exp (2 * c₃ (toProd p)) • (2 : ℝ) • c₃) a' := rfl
      rw [hcomp]
      simp [c₃, t, mul_assoc, mul_comm]; congr
    rw [h1, cov.isCovariantDerivativeOnUniv.add
        ((contMDiff_constantField 1 1 _ p).mdifferentiableAt (by simp))
        (hexp.smul_section ((contMDiff_constantField 1 1 _ p).mdifferentiableAt (by simp))),
      cov.isCovariantDerivativeOnUniv.leibniz
        ((contMDiff_constantField 1 1 _ p).mdifferentiableAt (by simp)) hexp]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul]
    rw [hmv]
    simp only [cov, constantField, leviCivitaConnection_const_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring
  apply (tangentSpaceCastModel I4 p).injective
  change tangentSpaceCastModel I4 p
    (cov.curvatureTensor p (constantField 1 1 u p) (constantField 1 1 v p)
      (constantField 1 1 w p)) = _
  rw [cov.curvatureTensor_apply p (contMDiff_constantField 1 1 u)
    (contMDiff_constantField 1 1 v) (contMDiff_constantField 1 1 w), cov.curvatureOperator_apply]
  have hbr : mlieBracket I4 (constantField 1 1 u) (constantField 1 1 v) p = 0 :=
    mlieBracket_const_model_space u v (toProd p)
  rw [hbr, map_zero, sub_zero, map_sub, h2, h2]
  simp only [map_sub, map_smul, SolvableG45.inner_def,
    ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> simp <;> ring

/-- Exact curvature tensor components `\eqref{rlamda}` in the orthonormal left-invariant frame
`{e₁, e₂, e₃, e₄}` at `a = b = 1`: `R(eᵢ, eⱼ, eₖ, eₕ) = δᵢₖ δⱼₕ - δᵢₕ δⱼₖ` (in Dokuzova's
convention, `R₁₂₁₂ = R₁₄₁₄ = R₂₃₂₃ = R₃₄₃₄ = R₁₃₁₃ = R₂₄₂₄ = 1` and all other components `0`). -/
theorem riemannCurvatureTensor_frame_one_one (p : SolvableG45 1 1) (i j k h : Fin 4) :
    (leviCivitaConnection I4 (SolvableG45 1 1)).riemannCurvatureTensor p
        (frame 1 1 p i) (frame 1 1 p j) (frame 1 1 p k) (frame 1 1 p h) =
      (if i = k then (1 : ℝ) else 0) * (if j = h then 1 else 0) -
        (if i = h then 1 else 0) * (if j = k then 1 else 0) := by
  rw [(leviCivitaConnection I4 (SolvableG45 1 1)).riemannCurvatureTensor_apply,
    curvatureTensor_one_one, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    inner_frame_eq_ite, inner_frame_eq_ite, inner_frame_eq_ite, inner_frame_eq_ite]
  ring

/-- **Proposition 3.7**: for `a = b = 1`, `(SolvableG45 1 1, g, S)` satisfies full curvature
invariance `\eqref{R}`. -/
theorem hasCurvatureInvariance_one_one :
    HasCurvatureInvariance (leviCivitaConnection I4 (SolvableG45 1 1))
      (skewCirculantStructure 1 1) := by
  let cov := leviCivitaConnection I4 (SolvableG45 1 1)
  rw [hasCurvatureInvariance_iff]
  intro p
  let b := frameBasis 1 1 p
  have hb : IsSkewCirculantFrame (skewCirculantStructure 1 1 p) b := by
    rw [isSkewCirculantFrame_iff]
    simp [b, skewCirculantStructure_frame]
  refine (hasCurvatureInvarianceAt_iff_hasSkewCirculantCurvatureComponents
    (isMetricCompatible_leviCivitaConnection I4 (M := SolvableG45 1 1))
    (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := SolvableG45 1 1))
    hb).mpr ?_
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  all_goals
    simp only [b, frameBasis_apply, riemannCurvatureTensor_frame_one_one]
    norm_num

/-- `(SolvableG45 1 1, g, S)` does not satisfy partial curvature invariance `\eqref{R1}`
(`R(e₁, e₃, e₁, e₃) = 1 ≠ 0 = -R(e₁, e₃, e₄, e₂)`). -/
theorem not_hasPartialCurvatureInvariance_one_one :
    ¬ HasPartialCurvatureInvariance (leviCivitaConnection I4 (SolvableG45 1 1))
      (skewCirculantStructure 1 1) := by
  let cov := leviCivitaConnection I4 (SolvableG45 1 1)
  intro hR1
  rw [hasPartialCurvatureInvariance_iff] at hR1
  let p : SolvableG45 1 1 := 1
  have h1 := (hasPartialCurvatureInvarianceAt_iff cov (skewCirculantStructure 1 1) p).mp (hR1 p)
    (frame 1 1 p 0) (frame 1 1 p 2) (frame 1 1 p 0) (frame 1 1 p 2)
  obtain ⟨hs0, _, hs2, _⟩ := skewCirculantStructure_frame 1 1 p
  rw [hs0, hs2] at h1
  have hneg : cov.riemannCurvatureTensor p
      (frame 1 1 p 0) (frame 1 1 p 2) (-frame 1 1 p 3) (frame 1 1 p 1) =
      -cov.riemannCurvatureTensor p
        (frame 1 1 p 0) (frame 1 1 p 2) (frame 1 1 p 3) (frame 1 1 p 1) := by
    simp [cov.riemannCurvatureTensor_apply]
  have hval0 : cov.riemannCurvatureTensor p
      (frame 1 1 p 0) (frame 1 1 p 2) (frame 1 1 p 0) (frame 1 1 p 2) = 1 := by
    rw [riemannCurvatureTensor_frame_one_one]; norm_num
  have hval1 : cov.riemannCurvatureTensor p
      (frame 1 1 p 0) (frame 1 1 p 2) (frame 1 1 p 3) (frame 1 1 p 1) = 0 := by
    rw [riemannCurvatureTensor_frame_one_one]; norm_num
  rw [hneg, hval0, hval1] at h1
  linarith

/-- Ricci tensor components of `SolvableG45 1 1`: `ρ(eᵢ, eⱼ) = -3 δᵢⱼ`, so `(SolvableG45 1 1, g)`
is Einstein with scalar curvature `τ = -12` and associated scalar curvature `τ* = 0`. -/
theorem isEinstein_and_scalars_one_one :
    IsEinstein (leviCivitaConnection I4 (SolvableG45 1 1)) ∧
    (∀ p : SolvableG45 1 1,
      (leviCivitaConnection I4 (SolvableG45 1 1)).scalarCurvature p = -12) ∧
    (∀ p : SolvableG45 1 1,
      associatedScalarCurvature (leviCivitaConnection I4 (SolvableG45 1 1))
        (skewCirculantStructure 1 1) p = 0) := by
  set cov := leviCivitaConnection I4 (SolvableG45 1 1)
  have : ContMDiffCovariantDerivative cov ∞ :=
    inferInstanceAs (ContMDiffCovariantDerivative (leviCivitaConnection I4 (SolvableG45 1 1)) ∞)
  have hric_frame (p : SolvableG45 1 1) (i j : Fin 4) :
      cov.ricciTensor p (frame 1 1 p i) (frame 1 1 p j) = if i = j then -3 else 0 := by
    have hrepr (w : TangentSpace I4 p) (k : Fin 4) :
        (frameBasis 1 1 p).repr w k = ⟪w, frame 1 1 p k⟫ := by
      conv_rhs => rw [← (frameBasis 1 1 p).sum_repr w]
      simp only [sum_inner, real_inner_smul_left, frameBasis_apply, inner_frame_eq_ite,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [cov.ricciTensor_eq_sum p (frameBasis 1 1 p),
      Finset.sum_congr rfl fun k _ ↦ hrepr _ k]
    simp only [frameBasis_apply, ← cov.riemannCurvatureTensor_apply, Fin.sum_univ_four]
    simp only [cov, riemannCurvatureTensor_frame_one_one]
    fin_cases i <;> fin_cases j <;> norm_num
  have hE : IsEinstein cov := by
    refine ⟨-3, fun p x y ↦ ?_⟩
    let b := frameBasis 1 1 p
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      sum_inner, inner_sum, real_inner_smul_left, inner_smul_right]
    simp only [Fin.sum_univ_four, b, frameBasis_apply, hric_frame, inner_frame_eq_ite,
      ite_true]
    norm_num
    ring
  have htau (p : SolvableG45 1 1) : cov.scalarCurvature p = -12 := by
    let b := frameBasis 1 1 p
    have hb : IsSkewCirculantFrame (skewCirculantStructure 1 1 p) b := by
      rw [isSkewCirculantFrame_iff]
      simp [b, skewCirculantStructure_frame]
    rw [cov.scalarCurvature_apply, TauCeti.bilinFormTrace_eq_sum_inv_gram _ b,
      hb.inv_gram_eq ((skewCirculantStructure 1 1).inner_apply_eq p)]
    simp only [b, frameBasis_apply, inner_frame_eq_ite, Fin.sum_univ_four,
      skewCirculantGramInv_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hric_frame]
    norm_num
  have htaus (p : SolvableG45 1 1) :
      associatedScalarCurvature cov (skewCirculantStructure 1 1) p = 0 := by
    have hEp : IsEinsteinAt cov p := by
      obtain ⟨α, hα⟩ := hE
      exact ⟨α, fun x y ↦ hα p x y⟩
    exact associatedScalarCurvature_eq_zero_of_isEinsteinAt
      (isMetricCompatible_leviCivitaConnection I4 (M := SolvableG45 1 1))
      (CovariantDerivative.torsion_leviCivitaConnection_eq_zero I4 (M := SolvableG45 1 1))
      ((hasCurvatureInvariance_iff cov (skewCirculantStructure 1 1)).mp
        hasCurvatureInvariance_one_one p) hEp
  exact ⟨hE, htau, htaus⟩

end SolvableG45

end Papers.arxiv_2108_04569

end
