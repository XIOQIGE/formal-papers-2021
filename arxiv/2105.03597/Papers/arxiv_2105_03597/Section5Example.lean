/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peibiao Zhao, Uday Chand De, Bülent Ünal,
   Krishnendu De, "Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
   spacetime", arXiv:2105.03597 (v1), https://arxiv.org/abs/2105.03597, DOI:
   https://doi.org/10.1142/S0219887821502170. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03597.ConformalWave
public import Papers.arxiv_2105_03597.Defs

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Section 5 Metric Analysis and Positive Existence Theorem (`arXiv:2105.03597v1`, Section 5)

Formalizes the analysis of Section 5 (`manuscript.tex:434-473`) of Peibiao Zhao, Uday Chand De,
Bülent Ünal, and Krishnendu De, *Sufficient conditions for a pseudosymmetric spacetime to be a
perfect fluid spacetime* (`arXiv:2105.03597v1`):

1. On all of `ℝ⁴`, the candidate bilinear form `dx₀² + x₀² dx₁² + x₁² dx₂² - dx₃²` is
   degenerate along `{x₀ = 0} ∪ {x₁ = 0}`, so it does not define a global Lorentzian metric.
2. On the connected open orthant `section5PosDomain = {x ∈ ℝ⁴ | 0 < x₀ ∧ 0 < x₁}` (and on every
   nonempty open subset `U` where `x₀ ≠ 0` and `x₁ ≠ 0`), `section5MetricOn U hU` is a smooth
   time-oriented Lorentzian metric of signature `(3, 1)` realizing the paper's Christoffel symbols
   and curvature `Rm(∂₀, ∂₂, ∂₂, ∂₁) = x₁ / x₀`.
3. Although the paper's `1`-form `v = -(2 / (3 x₀)) dx₀ - (1 / (3 x₁)) dx₁` is smooth, closed,
   and satisfies the subset of Chaki equations checked in `manuscript.tex:445-457`, it violates
   the `(l, h, i, j, k) = (1, 0, 2, 2, 0)` component (`R_{1331,2}`); in fact **no** covector
   `η` satisfies Chaki pseudosymmetry `(PS)_4` at any point of `U`.
4. Positively, `conformalWaveMetric` (with `conformalWaveCovector`) provides a genuine globally
   smooth connected Hausdorff 4D time-oriented non-locally-symmetric Chaki `(PS)_4` spacetime
   with a closed/exact nonzero Chaki `1`-form.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Manifold Module
  QuadraticMap Set TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "I4" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "TS4" => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

/-! ### 1. Section 5 Bilinear Form, Degeneracy on Axes, and Regular Open Domains -/

private def projE4 (i : Fin 4) : E4 →L[ℝ] ℝ := EuclideanSpace.proj i

private def coordVecE (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private lemma hasFDerivAt_coord (i : Fin 4) (x : E4) :
    HasFDerivAt (fun y : E4 ↦ y i) (projE4 i) x := by
  simpa only [projE4, EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) i).hasFDerivAt (x := x)

/-- Ambient bilinear form `dx₀² + x₀² dx₁² + x₁² dx₂² - dx₃²` of Section 5
(`manuscript.tex:438`, with `0`-indexed coordinates `(x₀, x₁, x₂, x₃)` corresponding to
`(x¹, x², x³, x⁴)`). -/
def section5AmbientBilin (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (projE4 0).smulRight (projE4 0) +
    (x 0 ^ 2) • (projE4 1).smulRight (projE4 1) +
    (x 1 ^ 2) • (projE4 2).smulRight (projE4 2) -
    (projE4 3).smulRight (projE4 3)

theorem section5AmbientBilin_def (x : EuclideanSpace ℝ (Fin 4)) :
    section5AmbientBilin x =
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.proj 0) +
        (x 0 ^ 2) • (EuclideanSpace.proj 1).smulRight (EuclideanSpace.proj 1) +
        (x 1 ^ 2) • (EuclideanSpace.proj 2).smulRight (EuclideanSpace.proj 2) -
        (EuclideanSpace.proj 3).smulRight (EuclideanSpace.proj 3) := by
  rfl

@[simp, grind =]
theorem section5AmbientBilin_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    section5AmbientBilin x u v =
      u 0 * v 0 + x 0 ^ 2 * (u 1 * v 1) + x 1 ^ 2 * (u 2 * v 2) - u 3 * v 3 := by
  simp only [section5AmbientBilin, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul]

/-- The ambient Section 5 bilinear form is degenerate wherever `x 0 = 0` or `x 1 = 0`, so it
does not define a nondegenerate metric globally on `ℝ⁴`. -/
theorem section5AmbientBilin_not_nondegenerate_of_coord_zero
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x 0 = 0 ∨ x 1 = 0) :
    ¬ (section5AmbientBilin x).toBilinForm.Nondegenerate := by
  intro hnd
  rcases hx with h0 | h1
  · have hz : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) = 0 := hnd.1 _ fun v ↦ by
      simp [section5AmbientBilin_apply, h0]
    have hc := congrArg (fun w : E4 ↦ w 1) hz
    simp at hc
  · have hz : EuclideanSpace.single (2 : Fin 4) (1 : ℝ) = 0 := hnd.1 _ fun v ↦ by
      simp [section5AmbientBilin_apply, h1]
    have hc := congrArg (fun w : E4 ↦ w 2) hz
    simp at hc

private lemma contMDiff_section5AmbientBilin :
    let A : (x : E4) → TS4 x →L[ℝ] TS4 x →L[ℝ] ℝ := fun x ↦ section5AmbientBilin x
    ContMDiff I4 ((I4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ) x (A x)) := by
  intro A
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TS4) (W := fun y ↦ TS4 y →L[ℝ] ℝ) A).2 fun X hX ↦ ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TS4) (W := Bundle.Trivial E4 ℝ) (fun y ↦ A y (X y))).2 fun Y hY ↦ ?_
  let X' : E4 → E4 := X
  let Y' : E4 → E4 := Y
  have hXd := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hYd := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
  have hc (W : E4 → E4) (hW : ContDiff ℝ ∞ W) (i : Fin 4) := (projE4 i).contDiff.comp hW
  have hf : ContDiff ℝ ∞ (fun x ↦ A x (X x) (Y x)) := by
    have heq : (fun x ↦ A x (X x) (Y x)) = fun x ↦
        X' x 0 * Y' x 0 + x 0 ^ 2 * (X' x 1 * Y' x 1) +
          x 1 ^ 2 * (X' x 2 * Y' x 2) - X' x 3 * Y' x 3 :=
      funext fun x ↦ section5AmbientBilin_apply x (X' x) (Y' x)
    rw [heq]
    exact ((((hc X' hXd 0).mul (hc Y' hYd 0)).add
      (((projE4 0).contDiff.pow 2).mul ((hc X' hXd 1).mul (hc Y' hYd 1)))).add
      (((projE4 1).contDiff.pow 2).mul ((hc X' hXd 2).mul (hc Y' hYd 2)))).sub
      ((hc X' hXd 3).mul (hc Y' hYd 3))
  intro x
  rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- The positive connected open orthant `{x ∈ ℝ⁴ | 0 < x₀ ∧ 0 < x₁}` on which the Section 5
metric and covector are nondegenerate and smooth. -/
def section5PosDomain : Opens (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x : E4 | 0 < x 0 ∧ 0 < x 1}
  is_open' :=
    (isOpen_lt continuous_const (projE4 0).continuous).inter
      (isOpen_lt continuous_const (projE4 1).continuous)

@[simp, grind =]
theorem mem_section5PosDomain_iff (x : EuclideanSpace ℝ (Fin 4)) :
    x ∈ section5PosDomain ↔ 0 < x 0 ∧ 0 < x 1 := Iff.rfl

/-- `section5PosDomain` is preconnected (in fact convex) and nonempty. -/
theorem isPreconnected_section5PosDomain :
    IsPreconnected (section5PosDomain : Set (EuclideanSpace ℝ (Fin 4))) := by
  have hconv : Convex ℝ (section5PosDomain : Set E4) := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    have ha_or_hb : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      linarith
    refine ⟨?_, ?_⟩
    · rcases ha_or_hb with ha' | hb'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx0) (mul_nonneg hb hy0.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx0.le) (mul_pos hb' hy0)
    · rcases ha_or_hb with ha' | hb'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx1) (mul_nonneg hb hy1.le)
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx1.le) (mul_pos hb' hy1)
  exact hconv.isPreconnected

private def section5MetricBilin (y : E4) : TS4 y →L[ℝ] TS4 y →L[ℝ] ℝ :=
  section5AmbientBilin y

private lemma section5Bilin_isSymm (U : Opens E4) (x : U) :
    (restrictOpenTangentSpaceBilinear (I := I4) section5MetricBilin U x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply]
    change section5AmbientBilin x.1
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u))
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v)) =
      section5AmbientBilin x.1
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v))
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u))
    simp only [section5AmbientBilin_apply]
    ring⟩

private lemma section5Bilin_nondegenerate (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) :
    (restrictOpenTangentSpaceBilinear (I := I4)
      section5MetricBilin U x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : TS4 x,
      (∀ v : TS4 x,
        (restrictOpenTangentSpaceBilinear (I := I4)
          section5MetricBilin U x).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    let u' : E4 := NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u)
    have hcomp (i : Fin 4) : u' i = 0 := by
      have hi := hu ((tangentSpaceOpenEquiv (I := I4) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm (coordVecE i)))
      rw [ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpaceBilinear_apply] at hi
      change section5AmbientBilin x.1 u'
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x
          ((tangentSpaceOpenEquiv (I := I4) x).symm
            ((NormedSpace.fromTangentSpace x.1).symm (coordVecE i))))) = 0 at hi
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
        section5AmbientBilin_apply] at hi
      simp only [coordVecE, PiLp.single_apply] at hi
      change u' 0 * (if 0 = i then (1 : ℝ) else 0) +
          x.1 0 ^ 2 * (u' 1 * if 1 = i then 1 else 0) +
          x.1 1 ^ 2 * (u' 2 * if 2 = i then 1 else 0) -
          u' 3 * (if 3 = i then 1 else 0) = 0 at hi
      fin_cases i
      · simpa using hi
      · have h0 : x.1 0 ^ 2 * u' 1 = 0 := by simpa using hi
        exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 (hU x.1 x.2).1)
      · have h1 : x.1 1 ^ 2 * u' 2 = 0 := by simpa using hi
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 (hU x.1 x.2).2)
      · have h3 : -u' 3 = 0 := by simpa using hi
        exact neg_eq_zero.mp h3
    apply (tangentSpaceOpenEquiv (I := I4) x).injective
    apply (NormedSpace.fromTangentSpace x.1).injective
    rw [map_zero, map_zero]
    ext i
    exact hcomp i
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(section5Bilin_isSymm U x).eq]; exact hv u⟩

/-- The Section 5 smooth nondegenerate Lorentzian metric on any open subset `U ⊆ ℝ⁴` avoiding the
coordinate hyperplanes `{x₀ = 0}` and `{x₁ = 0}`. -/
def section5MetricOn (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (I := I4) section5MetricBilin U,
      fun x ↦ contMDiffAt_restrictOpenTangentSpaceBilinear (contMDiff_section5AmbientBilin x.1)⟩
  symm := section5Bilin_isSymm U
  nondegenerate := section5Bilin_nondegenerate U hU

theorem section5MetricOn_def (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    section5MetricOn U hU x u v =
      section5AmbientBilin x.1
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u))
        (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v)) :=
  restrictOpenTangentSpaceBilinear_apply section5MetricBilin U x u v

@[simp, grind =]
theorem section5MetricOn_apply (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    section5MetricOn U hU x u v =
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 0 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 0 +
        x.1 0 ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 1 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 1) +
        x.1 1 ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 2 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 2) -
        NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 3 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 3 := by
  rw [section5MetricOn_def]
  exact section5AmbientBilin_apply x.1 _ _

/-- Specialization of `section5MetricOn` to the connected positive orthant `section5PosDomain`. -/
def section5Metric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := section5PosDomain) :=
  section5MetricOn section5PosDomain
    fun x hx ↦ ⟨((mem_section5PosDomain_iff x).mp hx).1.ne',
      ((mem_section5PosDomain_iff x).mp hx).2.ne'⟩

theorem section5Metric_def :
    section5Metric = section5MetricOn section5PosDomain
      (fun x hx ↦ ⟨((mem_section5PosDomain_iff x).mp hx).1.ne',
        ((mem_section5PosDomain_iff x).mp hx).2.ne'⟩) := by rfl

@[simp, grind =]
theorem section5Metric_apply (x : section5PosDomain)
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    section5Metric x u v =
      NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 0 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 0 +
        x.1 0 ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 1 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 1) +
        x.1 1 ^ 2 *
          (NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 2 *
            NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 2) -
        NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x u) 3 *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 3 := by
  rw [section5Metric_def, section5MetricOn_apply]

/-- `section5MetricOn U hU` has Lorentzian signature `(3, 1)` everywhere on `U`. -/
theorem isLorentzianMetric_section5MetricOn (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) :
    IsLorentzianMetric 3 (section5MetricOn U hU) := by
  rw [isLorentzianMetric_iff]
  intro x
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ ((ℝ × ℝ × ℝ) × ℝ) := (Qsq.prod (Qsq.prod Qsq)).prod (-Qsq)
  let a : ℝ := x.1 0
  let b : ℝ := x.1 1
  have ha : a ≠ 0 := (hU x.1 x.2).1
  have hb : b ≠ 0 := (hU x.1 x.2).2
  let φ : E4 ≃ₗ[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
    { toFun := fun v ↦ ((v 0, a * v 1, b * v 2), v 3)
      invFun := fun p ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1.1, a⁻¹ * p.1.2.1, b⁻¹ * p.1.2.2, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [ha, hb]
      right_inv := fun ⟨⟨p0, p1, p2⟩, p3⟩ ↦ by simp [ha, hb]
      map_add' := fun u v ↦ by simp [mul_add]
      map_smul' := fun c u ↦ by simp [mul_left_comm] }
  let e : (section5MetricOn U hU x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := ((tangentSpaceOpenEquiv (I := I4) x).toLinearEquiv.trans
        (NormedSpace.fromTangentSpace x.1).toLinearEquiv).trans φ
      map_app' := fun v ↦ by
        let v' : E4 := NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v)
        change (v' 0 * v' 0 + ((a * v' 1) * (a * v' 1) + (b * v' 2) * (b * v' 2))) +
            -(v' 3 * v' 3) =
          section5MetricOn U hU x v v
        rw [section5MetricOn_apply]
        change _ = v' 0 * v' 0 + a ^ 2 * (v' 1 * v' 1) + b ^ 2 * (v' 2 * v' 2) - v' 3 * v' 3
        ring }
  have hp := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    (fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr)
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hp.2)
    rw [hp.1, Module.finrank_self] at hsum
    omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hp.1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hp.1]

/-- `section5Metric` is a smooth Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_section5Metric : IsLorentzianMetric 3 section5Metric :=
  isLorentzianMetric_section5MetricOn section5PosDomain _

/-! ### 2. Coordinate Frame, Time Orientation, and Levi-Civita Connection -/

private def openCoordVec (U : Opens E4) (i : Fin 4) (x : U) : TangentSpace I4 x :=
  (tangentSpaceOpenEquiv (I := I4) x).symm ((NormedSpace.fromTangentSpace x.1).symm (coordVecE i))

private def openCoordBasis (U : Opens E4) (x : U) :
    Module.Basis (Fin 4) ℝ (TangentSpace I4 x) :=
  ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
    (NormedSpace.fromTangentSpace x.1).symm.toLinearEquiv).map
    (tangentSpaceOpenEquiv (I := I4) x).symm.toLinearEquiv

private lemma openCoordBasis_apply (U : Opens E4) (x : U) (i : Fin 4) :
    openCoordBasis U x i = openCoordVec U i x := by
  dsimp [openCoordBasis, openCoordVec, coordVecE]
  rw [EuclideanSpace.basisFun_apply]

private lemma openCoordVec_eq_mpullback (U : Opens E4) (i : Fin 4) :
    openCoordVec U i =
      VectorField.mpullback I4 I4 (Subtype.val : U → E4)
        (TauCeti.constVectorField (coordVecE i)) := by
  funext x
  have hiso := conformalWaveMetric.isLocalIsometry_subtype_val U
  apply (tangentSpaceOpenEquiv (I := I4) x).injective
  have hmp := hiso.mfderiv_apply_mpullback (TauCeti.constVectorField (coordVecE i)) x
  rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hmp
  rw [hmp, openCoordVec, ContinuousLinearEquiv.apply_symm_apply, TauCeti.constVectorField_apply]

private lemma contMDiff_openCoordVec (U : Opens E4) (i : Fin 4) :
    CMDiff ∞ (T% (openCoordVec U i)) := by
  rw [openCoordVec_eq_mpullback]
  have hinv : ∀ x : U, (mfderiv I4 I4 (Subtype.val : U → E4) x).IsInvertible :=
    fun x ↦ ⟨tangentSpaceOpenEquiv (I := I4) x, (mfderiv_subtype_val x).symm⟩
  exact (TauCeti.contMDiff_constVectorField (coordVecE i)).mpullback_vectorField
    contMDiff_subtype_val hinv le_rfl

private lemma mdifferentiableAt_openCoordVec (U : Opens E4) (i : Fin 4) (x : U) :
    MDiffAt (T% (openCoordVec U i)) x :=
  (contMDiff_openCoordVec U i x).mdifferentiableAt (by simp)

private lemma mlieBracket_openCoordVec (U : Opens E4) (i j : Fin 4) (x : U) :
    mlieBracket I4 (openCoordVec U i) (openCoordVec U j) x = 0 := by
  have h1 : MDiffAt (T% (openCoordVec U i)) x := mdifferentiableAt_openCoordVec U i x
  have h2 : MDiffAt (T% (openCoordVec U j)) x := mdifferentiableAt_openCoordVec U j x
  have h1' : MDiffAt (T% (TauCeti.constVectorField (coordVecE i))) x.1 :=
    (TauCeti.contMDiff_constVectorField (n := ∞) (coordVecE i) x.1).mdifferentiableAt (by simp)
  have h2' : MDiffAt (T% (TauCeti.constVectorField (coordVecE j))) x.1 :=
    (TauCeti.contMDiff_constVectorField (n := ∞) (coordVecE j) x.1).mdifferentiableAt (by simp)
  have hrel (k : Fin 4) : ∀ᶠ z in 𝓝 x,
      mfderiv I4 I4 (Subtype.val : U → E4) z (openCoordVec U k z) =
        TauCeti.constVectorField (coordVecE k) z.1 := by
    refine Filter.Eventually.of_forall fun z ↦ ?_
    rw [mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe, openCoordVec,
      ContinuousLinearEquiv.apply_symm_apply, TauCeti.constVectorField_apply]
  have hnat := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (contMDiff_subtype_val (I := I4) (U := U) x)
    (by rw [minSmoothness_of_isRCLikeNormedField])
    h1 h2 h1' h2' (hrel i) (hrel j)
  have hbr0 : mlieBracket I4 (TauCeti.constVectorField (coordVecE i))
      (TauCeti.constVectorField (coordVecE j)) x.1 = 0 := by
    rw [show TauCeti.constVectorField (coordVecE i) = fun _ : E4 ↦ coordVecE i from
        funext fun z ↦ TauCeti.constVectorField_apply _ z,
      show TauCeti.constVectorField (coordVecE j) = fun _ : E4 ↦ coordVecE j from
        funext fun z ↦ TauCeti.constVectorField_apply _ z]
    exact VectorField.mlieBracket_const_model_space _ _ x.1
  rw [hbr0, mfderiv_subtype_val] at hnat
  exact (tangentSpaceOpenEquiv (I := I4) x).injective (hnat.trans (map_zero _).symm)

private lemma section5MetricOn_coordVec (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) (i j : Fin 4) :
    section5MetricOn U hU x (openCoordVec U i x) (openCoordVec U j x) =
      match i, j with
      | 0, 0 => 1
      | 1, 1 => x.1 0 ^ 2
      | 2, 2 => x.1 1 ^ 2
      | 3, 3 => -1
      | _, _ => 0 := by
  rw [section5MetricOn_apply]
  simp only [openCoordVec, ContinuousLinearEquiv.apply_symm_apply, coordVecE, PiLp.single_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Smooth global future time orientation `∂₃` (`∂_{x⁴}`) on `(U, section5MetricOn U hU)`. -/
def section5TimeOrientationOn (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) :
    TimeOrientation (section5MetricOn U hU) where
  timeField := ⟨openCoordVec U 3, contMDiff_openCoordVec U 3⟩
  timelike x := by
    change section5MetricOn U hU x (openCoordVec U 3 x) (openCoordVec U 3 x) < 0
    rw [section5MetricOn_coordVec]
    norm_num

/-- Smooth global future time orientation on `(section5PosDomain, section5Metric)`. -/
def section5TimeOrientation : TimeOrientation section5Metric :=
  section5TimeOrientationOn section5PosDomain _

private lemma mvfderiv_comp_subtypeVal_coordVec (U : Opens E4) {f : E4 → ℝ} {L : E4 →L[ℝ] ℝ}
    {x : U} (hf : HasFDerivAt f L x.1) (k : Fin 4) :
    mvfderiv I4 (f ∘ Subtype.val) x (openCoordVec U k x) = L (coordVecE k) := by
  have hsub : MDiffAt (Subtype.val : U → E4) x :=
    (contMDiff_subtype_val (I := I4) (U := U) (n := 1) x).mdifferentiableAt one_ne_zero
  rw [mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp x hf.differentiableAt.mdifferentiableAt hsub,
    ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    openCoordVec, ContinuousLinearEquiv.apply_symm_apply,
    ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hf.fderiv]
  rfl

private lemma mvfderiv_section5_pair (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) (a b c : Fin 4) :
    mvfderiv I4 (fun y : U ↦ section5MetricOn U hU y
        (openCoordVec U a y) (openCoordVec U b y)) x (openCoordVec U c x) =
      if a = 1 ∧ b = 1 ∧ c = 0 then 2 * x.1 0
      else if a = 2 ∧ b = 2 ∧ c = 1 then 2 * x.1 1 else 0 := by
  have hfun : (fun y : U ↦ section5MetricOn U hU y
      (openCoordVec U a y) (openCoordVec U b y)) =
      if a = 1 ∧ b = 1 then (fun z : E4 ↦ z 0 ^ 2) ∘ Subtype.val
      else if a = 2 ∧ b = 2 then (fun z : E4 ↦ z 1 ^ 2) ∘ Subtype.val
      else fun _ ↦ section5MetricOn U hU x (openCoordVec U a x) (openCoordVec U b x) := by
    ext y
    simp only [section5MetricOn_coordVec]
    fin_cases a <;> fin_cases b <;> rfl
  have d1 : mvfderiv I4 ((fun z : E4 ↦ z 0 ^ 2) ∘ Subtype.val) x (openCoordVec U c x) =
      if c = 0 then 2 * x.1 0 else 0 := by
    have hd : HasFDerivAt (fun z : E4 ↦ z 0 ^ 2) ((2 * x.1 0) • projE4 0) x.1 :=
      ((hasFDerivAt_coord 0 x.1).pow 2).congr_fderiv (by ext u; simp [projE4])
    rw [mvfderiv_comp_subtypeVal_coordVec U hd c]
    simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
      PiLp.single_apply]
    fin_cases c <;> simp
  have d2 : mvfderiv I4 ((fun z : E4 ↦ z 1 ^ 2) ∘ Subtype.val) x (openCoordVec U c x) =
      if c = 1 then 2 * x.1 1 else 0 := by
    have hd : HasFDerivAt (fun z : E4 ↦ z 1 ^ 2) ((2 * x.1 1) • projE4 1) x.1 :=
      ((hasFDerivAt_coord 1 x.1).pow 2).congr_fderiv (by ext u; simp [projE4])
    rw [mvfderiv_comp_subtypeVal_coordVec U hd c]
    simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
      PiLp.single_apply]
    fin_cases c <;> simp
  rw [hfun]
  by_cases h11 : a = 1 ∧ b = 1
  · simp [h11, d1]
  · by_cases h22 : a = 2 ∧ b = 2
    · simp [h22, d2]
    · simp [h11, h22, mvfderiv_const, ← and_assoc]

private lemma eq_of_forall_openCoordVec_eq (U : Opens E4) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    {x : U} {u v : TangentSpace I4 x}
    (h : ∀ k : Fin 4,
      section5MetricOn U hU x u (openCoordVec U k x) =
        section5MetricOn U hU x v (openCoordVec U k x)) :
    u = v := by
  rw [← sub_eq_zero]
  refine (section5MetricOn U hU |>.nondegenerate x).1 _ fun w ↦ ?_
  rw [← (openCoordBasis U x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, openCoordBasis_apply, map_sub,
    LinearMap.sub_apply, ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero,
    Finset.sum_const_zero]

private def sec5ConnCoord (U : Opens E4) (x : U) (i j : Fin 4) : TangentSpace I4 x :=
  match i, j with
  | 1, 1 => (-x.1 0) • openCoordVec U 0 x
  | 0, 1 | 1, 0 => (x.1 0)⁻¹ • openCoordVec U 1 x
  | 2, 2 => (-(x.1 1 / x.1 0 ^ 2)) • openCoordVec U 1 x
  | 1, 2 | 2, 1 => (x.1 1)⁻¹ • openCoordVec U 2 x
  | _, _ => 0

private lemma leviCivitaConnection_section5_coordVec (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (i j : Fin 4) (x : U) :
    (section5MetricOn U hU).leviCivitaConnection (openCoordVec U j) x (openCoordVec U i x) =
      sec5ConnCoord U x i j := by
  refine eq_of_forall_openCoordVec_eq U hU fun k ↦ ?_
  have hkos := (section5MetricOn U hU).two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_openCoordVec U i x)
    (mdifferentiableAt_openCoordVec U j x)
    (mdifferentiableAt_openCoordVec U k x)
  rw [ContMDiffNondegenerateMetric.koszul_apply] at hkos
  simp_rw [mvfderiv_section5_pair, mlieBracket_openCoordVec, map_zero, _root_.zero_apply,
    sub_zero] at hkos
  suffices h2 :
      2 * section5MetricOn U hU x
          ((section5MetricOn U hU).leviCivitaConnection (openCoordVec U j) x
            (openCoordVec U i x))
          (openCoordVec U k x) =
        2 * section5MetricOn U hU x (sec5ConnCoord U x i j) (openCoordVec U k x) by
    linarith
  rw [hkos]
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hx1 : x.1 1 ≠ 0 := (hU x.1 x.2).2
  have ha0 : ∀ a : ℝ, a ≠ 0 → 2 * a = 2 * (a⁻¹ * a ^ 2) := fun _ _ ↦ by field_simp
  have ha1 : ∀ a b : ℝ, b ≠ 0 → 0 - 2 * a = 2 * (-(a / b ^ 2) * b ^ 2) := fun _ _ _ ↦ by
    field_simp; ring
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      sec5ConnCoord, section5MetricOn_coordVec, map_zero, map_smul, _root_.zero_apply,
      smul_apply, smul_eq_mul, and_self, and_true, and_false, ↓reduceIte,
      mul_zero, add_zero, zero_add, sub_zero]
  all_goals first
    | exact ha0 _ hx0
    | exact ha0 _ hx1
    | exact ha1 _ _ hx0
    | ring

private lemma leviCivitaConnection_section5_smul_coordVec (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (c : U → ℝ) (x : U) (hc : MDiffAt c x)
    (m i : Fin 4) :
    (section5MetricOn U hU).leviCivitaConnection
        (fun y ↦ c y • openCoordVec U m y) x (openCoordVec U i x) =
      mvfderiv I4 c x (openCoordVec U i x) • openCoordVec U m x +
        c x • sec5ConnCoord U x i m := by
  let cov := (section5MetricOn U hU).leviCivitaConnection
  have hap := congrArg (fun L ↦ L (openCoordVec U i x))
    (cov.isCovariantDerivativeOnUniv.leibniz (mdifferentiableAt_openCoordVec U m x) hc trivial)
  simp only [_root_.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hap
  change cov (c • openCoordVec U m) x (openCoordVec U i x) = _
  rw [hap, leviCivitaConnection_section5_coordVec, add_comm]

/-! ### 3. Curvature, Riemann Tensor, and `∇ Rm` on Section 5 Domain -/

private def sec5CurvCoord (U : Opens E4) (x : U) (i j k : Fin 4) : TangentSpace I4 x :=
  match i, j, k with
  | 0, 2, 1 => (-(x.1 0 * x.1 1)⁻¹) • openCoordVec U 2 x
  | 2, 0, 1 => (x.1 0 * x.1 1)⁻¹ • openCoordVec U 2 x
  | 0, 2, 2 => (x.1 1 / x.1 0 ^ 3) • openCoordVec U 1 x
  | 2, 0, 2 => (-(x.1 1 / x.1 0 ^ 3)) • openCoordVec U 1 x
  | 1, 2, 0 => (-(x.1 0 * x.1 1)⁻¹) • openCoordVec U 2 x
  | 2, 1, 0 => (x.1 0 * x.1 1)⁻¹ • openCoordVec U 2 x
  | 1, 2, 2 => (x.1 1 / x.1 0) • openCoordVec U 0 x
  | 2, 1, 2 => (-(x.1 1 / x.1 0)) • openCoordVec U 0 x
  | _, _, _ => 0

private lemma sec5_deriv_coordInv (U : Opens E4) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (k i : Fin 4) (x : U) (hk : k = 0 ∨ k = 1) :
    mvfderiv I4 (fun y : U ↦ (y.1 k)⁻¹) x (openCoordVec U i x) =
      if i = k then -(x.1 k ^ 2)⁻¹ else 0 := by
  have hxk : x.1 k ≠ 0 := by
    rcases hk with rfl | rfl
    · exact (hU x.1 x.2).1
    · exact (hU x.1 x.2).2
  have hd : HasFDerivAt (fun z : E4 ↦ (z k)⁻¹) (-(x.1 k ^ 2)⁻¹ • projE4 k) x.1 :=
    ((hasFDerivAt_inv hxk).comp x.1 (hasFDerivAt_coord k x.1)).congr_fderiv <| by
      ext u; simp [projE4, ContinuousLinearMap.toSpanSingleton_apply]; ring
  change mvfderiv I4 ((fun z : E4 ↦ (z k)⁻¹) ∘ Subtype.val) x (openCoordVec U i x) = _
  rw [mvfderiv_comp_subtypeVal_coordVec U hd i]
  simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
    PiLp.single_apply]
  by_cases hik : i = k
  · simp [hik]
  · simp [hik, Ne.symm hik]

private lemma sec5_deriv_x1_div_x0_sq (U : Opens E4) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (i : Fin 4) (x : U) :
    mvfderiv I4 (fun y : U ↦ -(y.1 1 / y.1 0 ^ 2)) x (openCoordVec U i x) =
      match i with
      | 0 => 2 * x.1 1 / x.1 0 ^ 3
      | 1 => -(x.1 0 ^ 2)⁻¹
      | _ => 0 := by
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hsq : HasFDerivAt (fun z : E4 ↦ z 0 ^ 2) ((2 * x.1 0) • projE4 0) x.1 :=
    ((hasFDerivAt_coord 0 x.1).pow 2).congr_fderiv (by ext u; simp [projE4])
  have hdiv : HasFDerivAt (fun z : E4 ↦ -(z 1 / z 0 ^ 2))
      ((-(x.1 0 ^ 2)⁻¹) • projE4 1 + (2 * x.1 1 / x.1 0 ^ 3) • projE4 0) x.1 := by
    have hq := ((hasFDerivAt_coord 1 x.1).mul
      ((hasFDerivAt_inv (pow_ne_zero 2 hx0)).comp x.1 hsq)).neg
    refine hq.congr_fderiv ?_
    ext u
    simp only [neg_apply, add_apply, smul_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, projE4,
      EuclideanSpace.coe_proj, smul_eq_mul]
    field_simp [hx0]; ring
  change mvfderiv I4 ((fun z : E4 ↦ -(z 1 / z 0 ^ 2)) ∘ Subtype.val) x (openCoordVec U i x) = _
  rw [mvfderiv_comp_subtypeVal_coordVec U hdiv i]
  simp only [add_apply, smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
    PiLp.single_apply]
  fin_cases i <;> simp

private lemma sec5_mdiff_inv (U : Opens E4) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : U) :
    MDiffAt (fun y : U ↦ (y.1 k)⁻¹) x := by
  have hxk : x.1 k ≠ 0 := by
    rcases hk with rfl | rfl
    · exact (hU x.1 x.2).1
    · exact (hU x.1 x.2).2
  have hc : MDiffAt (fun y : U ↦ y.1 k) x :=
    ((projE4 k).contDiff.contMDiff.comp (contMDiff_subtype_val (n := ∞)) x).mdifferentiableAt
      (by simp)
  exact hc.inv hxk

private lemma sec5_deriv_conn (U : Opens E4) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (i p q : Fin 4) (x : U) :
    (section5MetricOn U hU).leviCivitaConnection (fun y ↦ sec5ConnCoord U y p q) x
        (openCoordVec U i x) =
      match p, q with
      | 1, 1 =>
        (if i = 0 then (-1 : ℝ) else 0) • openCoordVec U 0 x +
          (-x.1 0) • sec5ConnCoord U x i 0
      | 0, 1 | 1, 0 =>
        (if i = 0 then -(x.1 0 ^ 2)⁻¹ else 0) • openCoordVec U 1 x +
          (x.1 0)⁻¹ • sec5ConnCoord U x i 1
      | 2, 2 =>
        (match i with | 0 => 2 * x.1 1 / x.1 0 ^ 3 | 1 => -(x.1 0 ^ 2)⁻¹ | _ => 0) •
          openCoordVec U 1 x + (-(x.1 1 / x.1 0 ^ 2)) • sec5ConnCoord U x i 1
      | 1, 2 | 2, 1 =>
        (if i = 1 then -(x.1 1 ^ 2)⁻¹ else 0) • openCoordVec U 2 x +
          (x.1 1)⁻¹ • sec5ConnCoord U x i 2
      | _, _ => 0 := by
  let cov := (section5MetricOn U hU).leviCivitaConnection
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hc0 : MDiffAt (fun y : U ↦ -y.1 0) x :=
    (((projE4 0).contDiff.neg.contMDiff.comp
      (contMDiff_subtype_val (n := ∞))) x).mdifferentiableAt (by simp)
  have hc0_d : mvfderiv I4 (fun y : U ↦ -y.1 0) x (openCoordVec U i x) =
      if i = 0 then -1 else 0 := by
    have hd : HasFDerivAt (fun z : E4 ↦ -z 0) (-projE4 0) x.1 :=
      (hasFDerivAt_coord 0 x.1).neg
    change mvfderiv I4 ((fun z : E4 ↦ -z 0) ∘ Subtype.val) x (openCoordVec U i x) = _
    rw [mvfderiv_comp_subtypeVal_coordVec U hd i]
    simp only [neg_apply, projE4, EuclideanSpace.coe_proj, coordVecE, PiLp.single_apply]
    fin_cases i <;> simp
  have h22 : MDiffAt (fun y : U ↦ -(y.1 1 / y.1 0 ^ 2)) x := by
    have h0 : MDiffAt (fun y : U ↦ y.1 0 ^ 2) x :=
      (((projE4 0).contDiff.pow 2 |>.contMDiff.comp
        (contMDiff_subtype_val (n := ∞))) x).mdifferentiableAt (by simp)
    have h1 : MDiffAt (fun y : U ↦ y.1 1) x :=
      (((projE4 1).contDiff.contMDiff.comp
        (contMDiff_subtype_val (n := ∞))) x).mdifferentiableAt (by simp)
    exact (h1.div h0 (pow_ne_zero 2 hx0)).neg
  have hzero : cov (0 : Π y : U, TangentSpace I4 y) x (openCoordVec U i x) = 0 := by
    rw [cov.zero]; rfl
  fin_cases p <;> fin_cases q <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, sec5ConnCoord]
  all_goals first
    | exact hzero
    | (rw [leviCivitaConnection_section5_smul_coordVec U hU _ x hc0 0 i, hc0_d]; rfl)
    | (rw [leviCivitaConnection_section5_smul_coordVec U hU _ x
          (sec5_mdiff_inv U hU 0 (Or.inl rfl) x) 1 i,
        sec5_deriv_coordInv U hU 0 i x (Or.inl rfl)]; rfl)
    | (rw [leviCivitaConnection_section5_smul_coordVec U hU _ x h22 1 i,
        sec5_deriv_x1_div_x0_sq U hU i x]; rfl)
    | (rw [leviCivitaConnection_section5_smul_coordVec U hU _ x
          (sec5_mdiff_inv U hU 1 (Or.inr rfl) x) 2 i,
        sec5_deriv_coordInv U hU 1 i x (Or.inr rfl)]; rfl)

private lemma curvatureTensor_section5_coordVec (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (i j k : Fin 4) (x : U) :
    (section5MetricOn U hU).leviCivitaConnection.curvatureTensor x
        (openCoordVec U i x) (openCoordVec U j x) (openCoordVec U k x) =
      sec5CurvCoord U x i j k := by
  let cov := (section5MetricOn U hU).leviCivitaConnection
  have hconn (a b : Fin 4) :
      (fun y : U ↦ cov (openCoordVec U b) y (openCoordVec U a y)) =
        fun y : U ↦ sec5ConnCoord U y a b :=
    funext fun y ↦ leviCivitaConnection_section5_coordVec U hU a b y
  rw [cov.curvatureTensor_apply x (contMDiff_openCoordVec U i) (contMDiff_openCoordVec U j)
      (contMDiff_openCoordVec U k),
    curvatureOperator_apply, mlieBracket_openCoordVec, map_zero, sub_zero,
    hconn j k, hconn i k, sec5_deriv_conn U hU i j k x, sec5_deriv_conn U hU j i k x]
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hx1 : x.1 1 ≠ 0 := (hU x.1 x.2).2
  have hs1 : (x.1 0)⁻¹ * (x.1 0)⁻¹ = (x.1 0 ^ 2)⁻¹ := by field_simp [hx0]
  have hs2 : (x.1 1)⁻¹ * (x.1 1)⁻¹ = (x.1 1 ^ 2)⁻¹ := by field_simp [hx1]
  have hs3 : (x.1 0)⁻¹ * -(x.1 0) = -1 := by field_simp [hx0]
  have hs4 : (x.1 0)⁻¹ * (x.1 1)⁻¹ = (x.1 0 * x.1 1)⁻¹ := by field_simp [hx0, hx1]
  have hs5 : -(x.1 1 / x.1 0 ^ 2) * (x.1 0)⁻¹ = -(x.1 1 / x.1 0 ^ 3) := by field_simp [hx0]
  have hs6 : -(x.1 1 / x.1 0 ^ 2) * -(x.1 0) = x.1 1 / x.1 0 := by field_simp [hx0]
  have hs7 : (x.1 1)⁻¹ * -(x.1 1 / x.1 0 ^ 2) = -(x.1 0 ^ 2)⁻¹ := by field_simp [hx0, hx1]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      sec5ConnCoord, sec5CurvCoord, smul_zero, zero_smul, add_zero, zero_add, sub_zero, zero_sub,
      sub_self, smul_smul, hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  all_goals module

private lemma riemannTensor_section5_coordVec (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) (h i j k : Fin 4) :
    (section5MetricOn U hU).riemannTensor (section5MetricOn U hU).leviCivitaConnection x
        (openCoordVec U h x) (openCoordVec U i x)
        (openCoordVec U j x) (openCoordVec U k x) =
      (x.1 1 / x.1 0) *
        match h, i, j, k with
        | 0, 2, 2, 1 => 1
        | 2, 0, 1, 2 => 1
        | 1, 2, 2, 0 => 1
        | 2, 1, 0, 2 => 1
        | 0, 2, 1, 2 => -1
        | 2, 0, 2, 1 => -1
        | 1, 2, 0, 2 => -1
        | 2, 1, 2, 0 => -1
        | _, _, _, _ => 0 := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_section5_coordVec]
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hx1 : x.1 1 ≠ 0 := (hU x.1 x.2).2
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sec5CurvCoord,
      map_zero, _root_.zero_apply, mul_zero]
  all_goals fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, map_smul, smul_apply,
      smul_eq_mul, section5MetricOn_coordVec, mul_zero]
  all_goals field_simp [hx0, hx1]

private lemma derivCurvatureTensor_section5_00221 (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) :
    section5MetricOn U hU x
        ((section5MetricOn U hU).leviCivitaConnection.derivCurvatureTensor
          (section5MetricOn U hU).leviCivitaConnection x
          (openCoordVec U 0 x) (openCoordVec U 0 x)
          (openCoordVec U 2 x) (openCoordVec U 2 x))
        (openCoordVec U 1 x) =
      -2 * x.1 1 / x.1 0 ^ 2 := by
  have hLC := (section5MetricOn U hU).isLeviCivitaConnection_leviCivitaConnection
  rw [hLC.isMetricCompatible.apply_derivCurvatureTensor
    (section5MetricOn U hU).leviCivitaConnection x
    (openCoordVec U 0 x) (contMDiff_openCoordVec U 0) (contMDiff_openCoordVec U 2)
    (contMDiff_openCoordVec U 2) (contMDiff_openCoordVec U 1)]
  simp only [leviCivitaConnection_section5_coordVec, sec5ConnCoord,
    ← ContMDiffNondegenerateMetric.riemannTensor_apply]
  have hfun : (fun y : U ↦ (section5MetricOn U hU).riemannTensor
      (section5MetricOn U hU).leviCivitaConnection y
      (openCoordVec U 0 y) (openCoordVec U 2 y) (openCoordVec U 2 y) (openCoordVec U 1 y)) =
      (fun z : E4 ↦ z 1 / z 0) ∘ Subtype.val := by
    ext y
    rw [riemannTensor_section5_coordVec]
    simp
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hd : HasFDerivAt (fun z : E4 ↦ z 1 / z 0)
      ((x.1 0)⁻¹ • projE4 1 - (x.1 1 / x.1 0 ^ 2) • projE4 0) x.1 := by
    refine ((hasFDerivAt_coord 1 x.1).mul
      ((hasFDerivAt_inv hx0).comp x.1 (hasFDerivAt_coord 0 x.1))).congr_fderiv ?_
    ext u
    simp only [sub_apply, add_apply, smul_apply, Function.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, projE4,
      EuclideanSpace.coe_proj, smul_eq_mul]
    field_simp [hx0]; ring
  rw [hfun, mvfderiv_comp_subtypeVal_coordVec U hd 0]
  simp only [sub_apply, smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul, coordVecE,
    PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one, mul_zero,
    zero_sub, map_zero, map_smul, LinearMap.zero_apply,
    riemannTensor_section5_coordVec, one_ne_zero]
  field_simp [hx0]; ring

private lemma derivCurvatureTensor_section5_10220 (U : Opens E4)
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) (x : U) :
    section5MetricOn U hU x
        ((section5MetricOn U hU).leviCivitaConnection.derivCurvatureTensor
          (section5MetricOn U hU).leviCivitaConnection x
          (openCoordVec U 1 x) (openCoordVec U 0 x)
          (openCoordVec U 2 x) (openCoordVec U 2 x))
        (openCoordVec U 0 x) =
      -2 * x.1 1 / x.1 0 ^ 2 := by
  have hLC := (section5MetricOn U hU).isLeviCivitaConnection_leviCivitaConnection
  rw [hLC.isMetricCompatible.apply_derivCurvatureTensor
    (section5MetricOn U hU).leviCivitaConnection x
    (openCoordVec U 1 x) (contMDiff_openCoordVec U 0) (contMDiff_openCoordVec U 2)
    (contMDiff_openCoordVec U 2) (contMDiff_openCoordVec U 0)]
  simp only [leviCivitaConnection_section5_coordVec, sec5ConnCoord,
    ← ContMDiffNondegenerateMetric.riemannTensor_apply]
  have hfun : (fun y : U ↦ (section5MetricOn U hU).riemannTensor
      (section5MetricOn U hU).leviCivitaConnection y
      (openCoordVec U 0 y) (openCoordVec U 2 y) (openCoordVec U 2 y) (openCoordVec U 0 y)) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    rw [riemannTensor_section5_coordVec]
    simp
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  rw [hfun, mvfderiv_const, _root_.zero_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, riemannTensor_section5_coordVec,
    mul_one, mul_zero, sub_zero, zero_sub]
  field_simp [hx0]; ring

/-! ### 4. Paper's Covector, Closedness, Complete Disproof, and Positive Existence -/

/-- The smooth `1`-form `v = -(2 / (3 x₀)) dx₀ - (1 / (3 x₁)) dx₁` specified in Section 5
(`manuscript.tex:460-466`) on any open set `U ⊆ ℝ⁴` avoiding `{x₀ = 0} ∪ {x₁ = 0}`. -/
def section5Covector (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  ((-2 / (3 * x.1 0)) • projE4 0 + (-1 / (3 * x.1 1)) • projE4 1).comp
    ((NormedSpace.fromTangentSpace x.1).toContinuousLinearMap.comp
      (tangentSpaceOpenEquiv (I := I4) x).toContinuousLinearMap)

theorem section5Covector_def (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    section5Covector U x =
      (((-2 / (3 * x.1 0)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4) +
          (-1 / (3 * x.1 1)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) : E4 →L[ℝ] ℝ).comp
        ((NormedSpace.fromTangentSpace x.1).toContinuousLinearMap.comp
          (tangentSpaceOpenEquiv (I := I4) x).toContinuousLinearMap)) := by
  rfl

@[simp, grind =]
theorem section5Covector_apply (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    section5Covector U x v =
      (-2 / (3 * x.1 0)) *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 0 +
        (-1 / (3 * x.1 1)) *
          NormedSpace.fromTangentSpace x.1 (tangentSpaceOpenEquiv (I := I4) x v) 1 := by
  simp [section5Covector_def]

/-- Smooth potential `f(x) = -(1 / 3) log (x₀²) - (1 / 6) log (x₁²)` for `section5Covector` on
any open subset `U` where `x₀ ≠ 0` and `x₁ ≠ 0`. -/
def section5Potential (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) : ℝ :=
  -(1 / 3 : ℝ) * Real.log (x.1 0 ^ 2) - (1 / 6 : ℝ) * Real.log (x.1 1 ^ 2)

theorem section5Potential_def (U : Opens (EuclideanSpace ℝ (Fin 4))) (x : U) :
    section5Potential U x =
      -(1 / 3 : ℝ) * Real.log (x.1 0 ^ 2) - (1 / 6 : ℝ) * Real.log (x.1 1 ^ 2) := by
  rfl

/-- `section5Potential` is `C^∞` on `U`. -/
theorem contMDiff_section5Potential (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ (section5Potential U) := by
  have hsub : ContMDiff I4 I4 ∞ (Subtype.val : U → E4) := contMDiff_subtype_val
  have h0 : ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ x.1 0 ^ 2) :=
    ((projE4 0).contDiff.pow 2).contMDiff.comp hsub
  have h1 : ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ x.1 1 ^ 2) :=
    ((projE4 1).contDiff.pow 2).contMDiff.comp hsub
  have hl0 : ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ Real.log (x.1 0 ^ 2)) :=
    fun x ↦ (contDiffAt_id.log (pow_ne_zero 2 (hU x.1 x.2).1)).contMDiffAt.comp x (h0 x)
  have hl1 : ContMDiff I4 𝓘(ℝ) ∞ (fun x : U ↦ Real.log (x.1 1 ^ 2)) :=
    fun x ↦ (contDiffAt_id.log (pow_ne_zero 2 (hU x.1 x.2).2)).contMDiffAt.comp x (h1 x)
  exact (contMDiff_const.mul hl0).sub (contMDiff_const.mul hl1)

/-- `section5Covector` is globally closed (irrotational) on `U` (`manuscript.tex:470-473`). -/
theorem isClosed_section5Covector (U : Opens (EuclideanSpace ℝ (Fin 4)))
    (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    {X Y : Π y : U, TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
    {x : U} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ section5Covector U y (Y y)) x (X x) -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ section5Covector U y (X y)) x (Y x) -
      section5Covector U x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X Y x) = 0 := by
  let f₀ : E4 → ℝ := fun z ↦ -(1 / 3 : ℝ) * Real.log (z 0 ^ 2) - (1 / 6 : ℝ) * Real.log (z 1 ^ 2)
  have hexact : ∀ (y : U) (v : TangentSpace I4 y),
      mvfderiv I4 (section5Potential U) y v = section5Covector U y v := by
    intro y v
    have hy0 : y.1 0 ≠ 0 := (hU y.1 y.2).1
    have hy1 : y.1 1 ≠ 0 := (hU y.1 y.2).2
    have hl0 : HasFDerivAt (fun z : E4 ↦ Real.log (z 0 ^ 2)) ((2 / y.1 0) • projE4 0) y.1 := by
      have hs : HasFDerivAt (fun z : E4 ↦ z 0 ^ 2) ((2 * y.1 0) • projE4 0) y.1 :=
        ((hasFDerivAt_coord 0 y.1).pow 2).congr_fderiv (by ext u; simp [projE4])
      refine (hs.log (pow_ne_zero 2 hy0)).congr_fderiv ?_
      ext u; simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp [hy0]
    have hl1 : HasFDerivAt (fun z : E4 ↦ Real.log (z 1 ^ 2)) ((2 / y.1 1) • projE4 1) y.1 := by
      have hs : HasFDerivAt (fun z : E4 ↦ z 1 ^ 2) ((2 * y.1 1) • projE4 1) y.1 :=
        ((hasFDerivAt_coord 1 y.1).pow 2).congr_fderiv (by ext u; simp [projE4])
      refine (hs.log (pow_ne_zero 2 hy1)).congr_fderiv ?_
      ext u; simp only [smul_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp [hy1]
    have hyf : HasFDerivAt f₀
        ((-2 / (3 * y.1 0)) • projE4 0 + (-1 / (3 * y.1 1)) • projE4 1) y.1 := by
      refine ((hl0.const_mul (-(1 / 3 : ℝ))).sub (hl1.const_mul (1 / 6 : ℝ))).congr_fderiv ?_
      ext u; simp only [sub_apply, add_apply, smul_apply, projE4, EuclideanSpace.coe_proj,
        smul_eq_mul]; ring
    have hsub : MDiffAt (Subtype.val : U → E4) y :=
      (contMDiff_subtype_val (I := I4) (U := U) (n := 1) y).mdifferentiableAt one_ne_zero
    have hpot : section5Potential U = f₀ ∘ Subtype.val := rfl
    rw [hpot, mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp y hyf.differentiableAt.mdifferentiableAt
      hsub, ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      ← mvfderiv_apply_eq_mfderiv_apply, TauCeti.mvfderiv_eq_fderiv_apply, hyf.fderiv]
    rw [section5Covector_def]
    rfl
  have : IsManifold I4 (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have hcomm := mvfderiv_mlieBracket (contMDiff_section5Potential U hU x) hn hX hY
  have hFY : (fun y ↦ section5Covector U y (Y y)) =
      fun y ↦ mvfderiv I4 (section5Potential U) y (Y y) := funext fun y ↦ (hexact y (Y y)).symm
  have hFX : (fun y ↦ section5Covector U y (X y)) =
      fun y ↦ mvfderiv I4 (section5Potential U) y (X y) := funext fun y ↦ (hexact y (X y)).symm
  rw [hFY, hFX, ← hexact x]
  linarith

/-- **Refutation of Section 5 for all covectors (`manuscript.tex:437-473`)**: on every nonempty
open subset `U ⊆ {x ∈ ℝ⁴ | x₀ ≠ 0 ∧ x₁ ≠ 0}`, **no** covector assignment `η` (even without
smoothness or closedness) satisfies Chaki pseudosymmetry `IsChakiPseudosymmetricFor` for
`section5MetricOn U hU`, because `(l, h, i, j, k) = (0, 0, 2, 2, 1)` forces `η(∂₀) = -2 / (3 x₀)`
whereas `(1, 0, 2, 2, 0)` forces `η(∂₀) = -1 / x₀`. -/
theorem not_isChakiPseudosymmetricFor_section5MetricOn
    (U : Opens (EuclideanSpace ℝ (Fin 4))) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (hUne : (U : Set (EuclideanSpace ℝ (Fin 4))).Nonempty)
    (η : (x : U) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ) :
    ¬ IsChakiPseudosymmetricFor (section5MetricOn U hU) η := by
  intro hη
  let x : U := ⟨hUne.some, hUne.some_mem⟩
  have h1 := (isChakiPseudosymmetricFor_iff _ η).mp hη x
    (openCoordVec U 0 x) (openCoordVec U 0 x) (openCoordVec U 2 x)
    (openCoordVec U 2 x) (openCoordVec U 1 x)
  have h2 := (isChakiPseudosymmetricFor_iff _ η).mp hη x
    (openCoordVec U 1 x) (openCoordVec U 0 x) (openCoordVec U 2 x)
    (openCoordVec U 2 x) (openCoordVec U 0 x)
  rw [derivCurvatureTensor_section5_00221] at h1
  rw [derivCurvatureTensor_section5_10220] at h2
  simp only [riemannTensor_section5_coordVec, mul_zero, add_zero, zero_add] at h1 h2
  have hx0 : x.1 0 ≠ 0 := (hU x.1 x.2).1
  have hx1 : x.1 1 ≠ 0 := (hU x.1 x.2).2
  have h1' : -2 * x.1 1 / x.1 0 ^ 2 =
      3 * η x (openCoordVec U 0 x) * (x.1 1 / x.1 0) := by linarith
  have h2' : -2 * x.1 1 / x.1 0 ^ 2 =
      2 * η x (openCoordVec U 0 x) * (x.1 1 / x.1 0) := by linarith
  have hdiff : η x (openCoordVec U 0 x) * (x.1 1 / x.1 0) = 0 := by linarith
  have hzero : η x (openCoordVec U 0 x) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_right (div_ne_zero hx1 hx0)
  rw [hzero, mul_zero, zero_mul] at h1'
  have hnum : (-2 : ℝ) * x.1 1 = 0 := by
    have := congrArg (fun t ↦ t * x.1 0 ^ 2) h1'
    field_simp [hx0] at this
    linarith
  have hx1_zero : x.1 1 = 0 := by linarith
  exact hx1 hx1_zero

/-- The Section 5 metric on `section5PosDomain` does not satisfy Chaki pseudosymmetry for the
paper's explicit `1`-form `section5Covector section5PosDomain`. -/
theorem not_isChakiPseudosymmetricFor_section5Covector :
    ¬ IsChakiPseudosymmetricFor section5Metric (section5Covector section5PosDomain) :=
  not_isChakiPseudosymmetricFor_section5MetricOn section5PosDomain _
    ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, by simp, by simp⟩ _

/-- On every nonempty open subset `U ⊆ {x ∈ ℝ⁴ | x₀ ≠ 0 ∧ x₁ ≠ 0}`, the Section 5 metric is
**not** Chaki pseudosymmetric `(PS)_4`. -/
theorem not_isChakiPseudosymmetric_section5MetricOn
    (U : Opens (EuclideanSpace ℝ (Fin 4))) (hU : ∀ x ∈ U, x 0 ≠ 0 ∧ x 1 ≠ 0)
    (hUne : (U : Set (EuclideanSpace ℝ (Fin 4))).Nonempty) :
    ¬ IsChakiPseudosymmetric (section5MetricOn U hU) := by
  rw [isChakiPseudosymmetric_iff]
  rintro ⟨η, hη⟩
  exact not_isChakiPseudosymmetricFor_section5MetricOn U hU hUne η
    ((isChakiPseudosymmetricCovector_iff _ _).mp hη).2.2

/-- On the connected positive orthant `section5PosDomain`, `section5Metric` is **not** Chaki
pseudosymmetric `(PS)_4`. -/
theorem not_isChakiPseudosymmetric_section5Metric :
    ¬ IsChakiPseudosymmetric section5Metric :=
  not_isChakiPseudosymmetric_section5MetricOn section5PosDomain _
    ⟨EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1, by simp, by simp⟩

/-- **Positive existence theorem replacing Section 5 (`manuscript.tex:435`)**: there exists a
connected Hausdorff four-dimensional time-oriented Lorentzian manifold `(ℝ⁴, conformalWaveMetric)`
with nowhere-zero Ricci curvature and nowhere-parallel Riemann curvature (`∇Rm ≠ 0` everywhere)
that is Chaki pseudosymmetric `(PS)_4` with a smooth everywhere-nonzero exact (hence closed)
`1`-form `η = d(x₀)`. -/
theorem exists_nonLocallySymmetric_isChakiPseudosymmetric_closed_covector :
    ∃ (η : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ),
      IsLorentzianMetric 3 conformalWaveMetric ∧
      Nonempty (TimeOrientation conformalWaveMetric) ∧
      (∀ x, conformalWaveMetric.leviCivitaConnection.ricciTensor x ≠ 0) ∧
      (∀ x, conformalWaveMetric.leviCivitaConnection.derivCurvatureTensor
        conformalWaveMetric.leviCivitaConnection x ≠ 0) ∧
      IsChakiPseudosymmetricCovector conformalWaveMetric η ∧
      (∀ x, η x ≠ 0) ∧
      (∃ f : EuclideanSpace ℝ (Fin 4) → ℝ,
        ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ f ∧
        ∀ x u, mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x u = η x u) ∧
      (∀ {X Y : Π y : EuclideanSpace ℝ (Fin 4),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
        {x : EuclideanSpace ℝ (Fin 4)},
        MDiffAt (T% X) x → MDiffAt (T% Y) x →
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ η y (Y y)) x (X x) -
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ η y (X y)) x (Y x) -
          η x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X Y x) = 0) :=
  ⟨conformalWaveCovector,
    isLorentzianMetric_conformalWaveMetric,
    ⟨conformalWaveTimeOrientation⟩,
    ricciTensor_conformalWaveMetric_ne_zero,
    derivCurvatureTensor_conformalWaveMetric_ne_zero,
    isChakiPseudosymmetricCovector_conformalWaveMetric,
    conformalWaveCovector_ne_zero,
    ⟨fun y ↦ y 0, (projE4 0).contDiff.contMDiff, isExact_conformalWaveCovector⟩,
    fun hX hY ↦ exteriorDeriv_conformalWaveCovector_eq_zero hX hY⟩

end Papers.arxiv_2105_03597

end
