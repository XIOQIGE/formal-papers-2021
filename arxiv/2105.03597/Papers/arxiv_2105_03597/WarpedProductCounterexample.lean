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

public import PaperLib.Geometry.PseudoRiemannian.Conformal.LorentzianProduct
public import Papers.arxiv_2105_03597.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Warped-Product GRW Chaki Pseudosymmetric Counterexample for `arXiv:2105.03597v1`

Constructs the concrete four-dimensional counterexample to Theorem 1 of Zhao,
De, Ünal, and De (`arXiv:2105.03597v1`, `manuscript.tex:175-178`):
$$g_0 = -dx_0^2 + dx_1^2 + (x_1^2 + 1)^2\,dx_2^2 + dx_3^2$$
on `EuclideanSpace ℝ (Fin 4)`. Under standard Lean axioms:

1. `warpedCounterMetric` is a smooth Lorentzian metric of signature `(3, 1)`
   (`isLorentzianMetric_warpedCounterMetric`) with smooth time orientation
   `warpedCounterTimeOrientation`.
2. `warpedCounterMetric` is globally isometric via `warpedCounterDiffeomorph` to the literal
   GRW warped product `warpedCounterGRWMetric` on `(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)`, hence satisfies
   `IsGRWSpacetime` (`isGRWSpacetime_warpedCounterMetric`), `AdmitsTimelikeConcircularVectorField`,
   and `AdmitsTorseFormingRicciEigenvector`.
3. `warpedCounterMetric` is Chaki pseudosymmetric `(PS)_4`
   (`isChakiPseudosymmetric_warpedCounterMetric`) with smooth nonzero closed (in fact exact, with
   potential `warpedCounterPotential`) `1`-form
   `warpedCounterCovector x u = (-x 1 / (2 * (x 1 ^ 2 + 1))) * u 1`.
4. `warpedCounterMetric` is **not** a perfect fluid spacetime
   (`not_isPerfectFluidSpacetime_warpedCounterMetric`).
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Lorentzian Manifold Module
  QuadraticMap Set TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

/-! ### 1. Smooth Lorentzian Metric, Time Orientation, and Global Pseudo-Orthonormal Frame -/

private def projE4 (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj i

private def warpedCounterBilinCLM (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  -(projE4 0).smulRight (projE4 0) +
    (projE4 1).smulRight (projE4 1) +
    ((x 1 ^ 2 + 1) ^ 2) • (projE4 2).smulRight (projE4 2) +
    (projE4 3).smulRight (projE4 3)

private lemma warpedCounterBilinCLM_apply (x u v : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterBilinCLM x u v =
      -(u 0 * v 0) + u 1 * v 1 + (x 1 ^ 2 + 1) ^ 2 * (u 2 * v 2) + u 3 * v 3 := by
  simp only [warpedCounterBilinCLM, _root_.add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, projE4, EuclideanSpace.coe_proj, smul_eq_mul]

private lemma warpedCounterBilinCLM_isSymm (x : EuclideanSpace ℝ (Fin 4)) :
    (warpedCounterBilinCLM x).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    simp only [ContinuousLinearMap.toBilinForm_apply, warpedCounterBilinCLM_apply]; ring⟩

private lemma warpedFactor_pos (x : EuclideanSpace ℝ (Fin 4)) : 0 < x 1 ^ 2 + 1 := by positivity

private lemma warpedFactor_ne_zero (x : EuclideanSpace ℝ (Fin 4)) : x 1 ^ 2 + 1 ≠ 0 :=
  (warpedFactor_pos x).ne'

private lemma hasFDerivAt_warpedFactor (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2 + 1) ((2 * x 1) • projE4 1) x :=
  ((((projE4 1).hasFDerivAt (x := x)).pow 2).add_const (1 : ℝ)).congr_fderiv <| by
    ext u; simp [projE4]

private lemma hasFDerivAt_warpedFactorInv (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (y 1 ^ 2 + 1)⁻¹)
      ((-(2 * x 1) / (x 1 ^ 2 + 1) ^ 2) • projE4 1) x :=
  ((hasFDerivAt_inv (warpedFactor_ne_zero x)).comp x
    (hasFDerivAt_warpedFactor x)).congr_fderiv <| by
    ext u; simp [projE4, ContinuousLinearMap.toSpanSingleton_apply]; ring

private lemma warpedCounterBilinCLM_nondegenerate (x : EuclideanSpace ℝ (Fin 4)) :
    (warpedCounterBilinCLM x).toBilinForm.Nondegenerate := by
  have hsep : ∀ u : EuclideanSpace ℝ (Fin 4),
      (∀ v, (warpedCounterBilinCLM x).toBilinForm u v = 0) → u = 0 := by
    intro u hu; ext i
    have hi := hu (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.toBilinForm_apply, warpedCounterBilinCLM_apply] at hi
    fin_cases i
    · have h0 : -u 0 = 0 := by simpa [PiLp.single_apply] using hi
      simpa using neg_eq_zero.mp h0
    · simpa [PiLp.single_apply] using hi
    · have h2 : (x 1 ^ 2 + 1) ^ 2 * u 2 = 0 := by simpa [PiLp.single_apply] using hi
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 (warpedFactor_ne_zero x))
    · simpa [PiLp.single_apply] using hi
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by
    rw [(warpedCounterBilinCLM_isSymm x).eq]; exact hv u⟩

private lemma contMDiff_warpedCounterBilinCLM :
    let A : (x : EuclideanSpace ℝ (Fin 4)) →
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ]
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
      fun x ↦ warpedCounterBilinCLM x
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) x (A x)) := by
  intro A
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (W := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ) A).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 4)) ℝ)
    (fun y ↦ A y (X y))).2
  intro Y hY
  let X' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := X
  let Y' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := Y
  have hXd : ContDiff ℝ ∞ X' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hYd : ContDiff ℝ ∞ Y' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hY
  have hcoordX (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ X' x i) := (projE4 i).contDiff.comp hXd
  have hcoordY (i : Fin 4) : ContDiff ℝ ∞ (fun x ↦ Y' x i) := (projE4 i).contDiff.comp hYd
  have hw2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ (x 1 ^ 2 + 1) ^ 2) :=
    ((((projE4 1).contDiff.pow 2).add contDiff_const).pow 2)
  have hf : ContDiff ℝ ∞ (fun x ↦ A x (X x) (Y x)) := by
    have heq : (fun x ↦ A x (X x) (Y x)) = fun x ↦
        -(X' x 0 * Y' x 0) + X' x 1 * Y' x 1 +
          (x 1 ^ 2 + 1) ^ 2 * (X' x 2 * Y' x 2) + X' x 3 * Y' x 3 :=
      funext fun x ↦ warpedCounterBilinCLM_apply x (X' x) (Y' x)
    rw [heq]
    exact ((((hcoordX 0).mul (hcoordY 0)).neg.add ((hcoordX 1).mul (hcoordY 1))).add
      (hw2.mul ((hcoordX 2).mul (hcoordY 2)))).add ((hcoordX 3).mul (hcoordY 3))
  intro x; rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

/-- The Theorem 1 counterexample metric
`g₀(x)(u, v) = -u₀ v₀ + u₁ v₁ + (x₁² + 1)² u₂ v₂ + u₃ v₃` on `EuclideanSpace ℝ (Fin 4)`. -/
def warpedCounterMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := EuclideanSpace ℝ (Fin 4)) where
  toContMDiffSection := ⟨fun x ↦ warpedCounterBilinCLM x, contMDiff_warpedCounterBilinCLM⟩
  symm x := warpedCounterBilinCLM_isSymm x
  nondegenerate x := warpedCounterBilinCLM_nondegenerate x

theorem warpedCounterMetric_def (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    warpedCounterMetric x u v =
      -(NormedSpace.fromTangentSpace x u 0 * NormedSpace.fromTangentSpace x v 0) +
        NormedSpace.fromTangentSpace x u 1 * NormedSpace.fromTangentSpace x v 1 +
        (x 1 ^ 2 + 1) ^ 2 *
          (NormedSpace.fromTangentSpace x u 2 * NormedSpace.fromTangentSpace x v 2) +
        NormedSpace.fromTangentSpace x u 3 * NormedSpace.fromTangentSpace x v 3 :=
  warpedCounterBilinCLM_apply x u v

@[simp, grind =]
theorem warpedCounterMetric_apply (x : EuclideanSpace ℝ (Fin 4))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    warpedCounterMetric x u v =
      -(NormedSpace.fromTangentSpace x u 0 * NormedSpace.fromTangentSpace x v 0) +
        NormedSpace.fromTangentSpace x u 1 * NormedSpace.fromTangentSpace x v 1 +
        (x 1 ^ 2 + 1) ^ 2 *
          (NormedSpace.fromTangentSpace x u 2 * NormedSpace.fromTangentSpace x v 2) +
        NormedSpace.fromTangentSpace x u 3 * NormedSpace.fromTangentSpace x v 3 :=
  warpedCounterBilinCLM_apply x u v

/-- `warpedCounterMetric` is a smooth Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_warpedCounterMetric : IsLorentzianMetric 3 warpedCounterMetric := by
  rw [isLorentzianMetric_iff]; intro x
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  let Q₀ : QuadraticForm ℝ (ℝ × ℝ × ℝ × ℝ) := (-Qsq).prod (Qsq.prod (Qsq.prod Qsq))
  let w : ℝ := x 1 ^ 2 + 1
  have hw : w ≠ 0 := warpedFactor_ne_zero x
  let φ : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] ℝ × ℝ × ℝ × ℝ :=
    { toFun := fun v ↦ (v 0, v 1, w * v 2, v 3)
      invFun := fun p ↦
        (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1, p.2.1, w⁻¹ * p.2.2.1, p.2.2.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp [hw]
      right_inv := fun ⟨a, b, c, d⟩ ↦ by simp [hw]
      map_add' := fun u v ↦ by simp [mul_add]
      map_smul' := fun c u ↦ by simp; ring }
  let e : (warpedCounterMetric x).toBilinForm.toQuadraticMap.IsometryEquiv Q₀ :=
    { toLinearEquiv := (NormedSpace.fromTangentSpace x).toLinearEquiv.trans φ
      map_app' := fun v ↦ by
        let v' : EuclideanSpace ℝ (Fin 4) := NormedSpace.fromTangentSpace x v
        change -(v' 0 * v' 0) + (v' 1 * v' 1 + ((w * v' 2) * (w * v' 2) + v' 3 * v' 3)) =
          warpedCounterMetric x v v
        rw [warpedCounterMetric_apply]
        change _ = -(v' 0 * v' 0) + v' 1 * v' 1 + w ^ 2 * (v' 2 * v' 2) + v' 3 * v' 3
        ring }
  have hpd1 : Qsq.PosDef := fun r hr ↦ by change (0 : ℝ) < r * r; exact mul_self_pos.mpr hr
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd1 : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd1).2
    have hsum1 := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd1
    rw [hneg1, Module.finrank_self] at hsum1; omega
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod,
      sigPos_neg, hpos1, hneg1]
  · rw [ContMDiffNondegenerateMetric.signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg1]

private def warpedCounterFrameVec (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  match i with
  | 0 => EuclideanSpace.single (0 : Fin 4) 1
  | 1 => EuclideanSpace.single (1 : Fin 4) 1
  | 2 => (x 1 ^ 2 + 1)⁻¹ • EuclideanSpace.single (2 : Fin 4) 1
  | 3 => EuclideanSpace.single (3 : Fin 4) 1

/-- Global smooth pseudo-orthonormal frame `(e₀, e₁, e₂, e₃)` for `warpedCounterMetric`:
`e₀ = ∂₀`, `e₁ = ∂₁`, `e₂ = (x₁² + 1)⁻¹ ∂₂`, `e₃ = ∂₃`. -/
def warpedCounterFrame (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  (NormedSpace.fromTangentSpace x).symm (warpedCounterFrameVec i x)

theorem warpedCounterFrame_def (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterFrame i x =
      (NormedSpace.fromTangentSpace x).symm
        (match i with
        | 0 => EuclideanSpace.single (0 : Fin 4) 1
        | 1 => EuclideanSpace.single (1 : Fin 4) 1
        | 2 => (x 1 ^ 2 + 1)⁻¹ • EuclideanSpace.single (2 : Fin 4) 1
        | 3 => EuclideanSpace.single (3 : Fin 4) 1) := by
  fin_cases i <;> rfl

@[simp, grind =]
theorem warpedCounterFrame_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.fromTangentSpace x (warpedCounterFrame i x) =
      match i with
      | 0 => EuclideanSpace.single (0 : Fin 4) 1
      | 1 => EuclideanSpace.single (1 : Fin 4) 1
      | 2 => (x 1 ^ 2 + 1)⁻¹ • EuclideanSpace.single (2 : Fin 4) 1
      | 3 => EuclideanSpace.single (3 : Fin 4) 1 := by
  fin_cases i <;> rfl

/-- Each frame vector field `warpedCounterFrame i` is globally `C^∞`. -/
theorem contMDiff_warpedCounterFrame (i : Fin 4) :
    CMDiff ∞ (T% (warpedCounterFrame i)) := by
  refine (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 ?_
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact ((((projE4 1).contDiff.pow 2).add contDiff_const).inv
      warpedFactor_ne_zero).smul contDiff_const
  · exact contDiff_const

/-- Each frame vector field `warpedCounterFrame i` is differentiable at every point `x`. -/
theorem mdifferentiableAt_warpedCounterFrame (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    MDiffAt (T% (warpedCounterFrame i)) x :=
  (contMDiff_warpedCounterFrame i).mdifferentiableAt (by simp)

/-- Pseudo-orthonormality of `warpedCounterFrame`:
`g₀(e_i, e_j) = if i = j then lorentzSign4 i else 0`. -/
theorem warpedCounterMetric_frame (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    warpedCounterMetric x (warpedCounterFrame i x) (warpedCounterFrame j x) =
      if i = j then lorentzSign4 i else 0 := by
  rw [warpedCounterMetric_apply]
  have hw : x 1 ^ 2 + 1 ≠ 0 := warpedFactor_ne_zero x
  fin_cases i <;> fin_cases j <;>
    simp [warpedCounterFrame_apply];
    field_simp [hw]

/-- Smooth global future-pointing time orientation `∂₀` for `warpedCounterMetric`. -/
def warpedCounterTimeOrientation : TimeOrientation warpedCounterMetric where
  timeField := ⟨warpedCounterFrame 0, contMDiff_warpedCounterFrame 0⟩
  timelike x := by
    change warpedCounterMetric x (warpedCounterFrame 0 x) (warpedCounterFrame 0 x) < 0
    rw [warpedCounterMetric_frame]; norm_num

theorem warpedCounterTimeOrientation_def (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterTimeOrientation x =
      (NormedSpace.fromTangentSpace x).symm (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) := by rfl

@[simp, grind =]
theorem warpedCounterTimeOrientation_apply (x : EuclideanSpace ℝ (Fin 4)) :
    NormedSpace.fromTangentSpace x (warpedCounterTimeOrientation x) =
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by rfl

/-- Pointwise linear independence of `warpedCounterFrame` at every `x ∈ ℝ⁴`. -/
theorem linearIndependent_warpedCounterFrame (x : EuclideanSpace ℝ (Fin 4)) :
    LinearIndependent ℝ (fun i : Fin 4 ↦ warpedCounterFrame i x) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congrArg (fun u ↦ warpedCounterMetric x u (warpedCounterFrame j x)) hc
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul,
    warpedCounterMetric_frame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    map_zero, _root_.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right (lorentzSign4_ne_zero j)

/-- Pointwise pseudo-orthonormal basis of `TangentSpace` formed by `warpedCounterFrame`. -/
def warpedCounterBasis (x : EuclideanSpace ℝ (Fin 4)) :
    Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_warpedCounterFrame x)
    (by simp [TauCeti.finrank_tangentSpace])

theorem warpedCounterBasis_def (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterBasis x =
      basisOfLinearIndependentOfCardEqFinrank (linearIndependent_warpedCounterFrame x)
        (by simp [TauCeti.finrank_tangentSpace]) := by rfl

@[simp, grind =]
theorem warpedCounterBasis_apply (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    warpedCounterBasis x i = warpedCounterFrame i x := by
  simp [warpedCounterBasis_def]

/-- Metric pairing table of `warpedCounterMetric` on `warpedCounterBasis`. -/
theorem warpedCounterMetric_basis (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    warpedCounterMetric x (warpedCounterBasis x i) (warpedCounterBasis x j) =
      if i = j then lorentzSign4 i else 0 := by
  rw [warpedCounterBasis_apply, warpedCounterBasis_apply, warpedCounterMetric_frame]

private lemma eq_of_forall_warpedCounterFrame_eq {x : EuclideanSpace ℝ (Fin 4)}
    {u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x}
    (h : ∀ k : Fin 4,
      warpedCounterMetric x u (warpedCounterFrame k x) =
        warpedCounterMetric x v (warpedCounterFrame k x)) :
    u = v := by
  rw [← sub_eq_zero]
  refine (warpedCounterMetric.nondegenerate x).1 _ fun w ↦ ?_
  rw [← (warpedCounterBasis x).sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, warpedCounterBasis_apply, map_sub, LinearMap.sub_apply,
    ContinuousLinearMap.toBilinForm_apply, h, sub_self, mul_zero, Finset.sum_const_zero]

/-! ### 2. Lie Brackets and Koszul Levi-Civita Connection -/

private def warpedCoeffA (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (2 * x 1) / (x 1 ^ 2 + 1)

private lemma fderiv_warpedCounterFrameVec (j : Fin 4) (x v : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (warpedCounterFrameVec j) x v =
      match j with
      | 2 => (-warpedCoeffA x * v 1) • warpedCounterFrameVec 2 x
      | _ => 0 := by
  fin_cases j
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) x v = 0; simp
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) x v = 0; simp
  · have hvec := (hasFDerivAt_warpedFactorInv x).smul_const
      (EuclideanSpace.single (2 : Fin 4) (1 : ℝ))
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦
      (y 1 ^ 2 + 1)⁻¹ • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) x v =
      (-warpedCoeffA x * v 1) • warpedCounterFrameVec 2 x
    rw [hvec.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, projE4,
      EuclideanSpace.coe_proj, smul_eq_mul, warpedCounterFrameVec, warpedCoeffA, smul_smul]
    congr 1
    have hw : x 1 ^ 2 + 1 ≠ 0 := warpedFactor_ne_zero x
    field_simp [hw]
  · change fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 4) ↦
      EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) x v = 0; simp

private def warpedCounterBracketTable (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j with
  | 1, 2 => (-warpedCoeffA x) • warpedCounterFrame 2 x
  | 2, 1 => warpedCoeffA x • warpedCounterFrame 2 x
  | _, _ => 0

/-- Exact manifold Lie brackets `[e_i, e_j]` of `warpedCounterFrame`. -/
@[simp]
theorem mlieBracket_warpedCounterFrame (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (warpedCounterFrame i) (warpedCounterFrame j) x =
      match i, j with
      | 1, 2 => (-((2 * x 1) / (x 1 ^ 2 + 1))) • warpedCounterFrame 2 x
      | 2, 1 => ((2 * x 1) / (x 1 ^ 2 + 1)) • warpedCounterFrame 2 x
      | _, _ => 0 := by
  change _ = warpedCounterBracketTable i j x
  apply (NormedSpace.fromTangentSpace x).injective
  have heq : NormedSpace.fromTangentSpace x
      (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (warpedCounterFrame i) (warpedCounterFrame j) x) =
      fderiv ℝ (warpedCounterFrameVec j) x (warpedCounterFrameVec i x) -
        fderiv ℝ (warpedCounterFrameVec i) x (warpedCounterFrameVec j x) := by
    rw [NormedSpace.fromTangentSpace_apply, mlieBracket_eq_lieBracket]; rfl
  rw [heq, fderiv_warpedCounterFrameVec, fderiv_warpedCounterFrameVec]
  fin_cases i <;> fin_cases j <;>
    simp [warpedCounterBracketTable, warpedCounterFrame_apply, warpedCounterFrameVec]

private def warpedCounterConnTable (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j with
  | 2, 1 => warpedCoeffA x • warpedCounterFrame 2 x
  | 2, 2 => (-warpedCoeffA x) • warpedCounterFrame 1 x
  | _, _ => 0

/-- Exact Levi-Civita connection `∇_{e_i} e_j` of `warpedCounterMetric` on `warpedCounterFrame`:
`∇_{e₂} e₁ = a • e₂`, `∇_{e₂} e₂ = -a • e₁`, and `0` for all other `14` pairs. -/
@[simp]
theorem leviCivitaConnection_warpedCounterFrame (i j : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterMetric.leviCivitaConnection
        (warpedCounterFrame j) x (warpedCounterFrame i x) =
      match i, j with
      | 2, 1 => ((2 * x 1) / (x 1 ^ 2 + 1)) • warpedCounterFrame 2 x
      | 2, 2 => (-((2 * x 1) / (x 1 ^ 2 + 1))) • warpedCounterFrame 1 x
      | _, _ => 0 := by
  change _ = warpedCounterConnTable i j x
  refine eq_of_forall_warpedCounterFrame_eq fun k ↦ ?_
  have hkos := warpedCounterMetric.two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_warpedCounterFrame i x)
    (mdifferentiableAt_warpedCounterFrame j x)
    (mdifferentiableAt_warpedCounterFrame k x)
  have hconst (p q : Fin 4) :
      (fun y ↦ warpedCounterMetric y (warpedCounterFrame p y) (warpedCounterFrame q y)) =
        fun _ ↦ if p = q then lorentzSign4 p else 0 :=
    funext fun y ↦ warpedCounterMetric_frame y p q
  rw [ContMDiffNondegenerateMetric.koszul_apply, hconst j k, hconst k i, hconst i j] at hkos
  simp only [mvfderiv_const, _root_.zero_apply, add_zero, sub_zero, zero_add,
    mlieBracket_warpedCounterFrame] at hkos
  suffices h2 :
      2 * warpedCounterMetric x
          (warpedCounterMetric.leviCivitaConnection (warpedCounterFrame j) x
            (warpedCounterFrame i x))
          (warpedCounterFrame k x) =
        2 * warpedCounterMetric x (warpedCounterConnTable i j x) (warpedCounterFrame k x) by
    linarith
  rw [hkos]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      map_smul, map_zero, smul_apply, _root_.zero_apply, smul_eq_mul, warpedCounterConnTable,
      warpedCounterMetric_frame, warpedCoeffA, lorentzSign4_one, lorentzSign4_two] <;>
    ring

/-! ### 3. Curvature, Riemann, Ricci, Scalar Curvature, and `∇ Rm` -/

private def warpedCurvK (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -2 / (x 1 ^ 2 + 1)

private lemma mvfderiv_warpedCoeffA (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCoeffA x (warpedCounterFrame i x) =
      if i = 1 then -warpedCurvK x - warpedCoeffA x ^ 2 else 0 := by
  have hnum : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * y 1)
      ((2 : ℝ) • projE4 1) x := (projE4 1).hasFDerivAt.const_mul 2
  have hd := hnum.mul (hasFDerivAt_warpedFactorInv x)
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCoeffA x (warpedCounterFrame i x) =
      fderiv ℝ warpedCoeffA x (NormedSpace.fromTangentSpace x (warpedCounterFrame i x)) := by
    rw [mvfderiv_eq_fderiv]; rfl
  have hfun : warpedCoeffA = (fun y : EuclideanSpace ℝ (Fin 4) ↦ 2 * y 1) *
      fun y ↦ (y 1 ^ 2 + 1)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [hmv, hfun, hd.fderiv]
  have hw : x 1 ^ 2 + 1 ≠ 0 := warpedFactor_ne_zero x
  fin_cases i <;>
    simp [warpedCounterFrame_apply, projE4, warpedCurvK];
    field_simp [hw]; ring

private lemma leviCivitaConnection_warpedCounterConnTable (p q i : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterMetric.leviCivitaConnection (fun y ↦ warpedCounterConnTable p q y) x
        (warpedCounterFrame i x) =
      match p, q with
      | 2, 1 =>
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCoeffA x (warpedCounterFrame i x) •
          warpedCounterFrame 2 x + warpedCoeffA x • warpedCounterConnTable i 2 x
      | 2, 2 =>
        -(mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCoeffA x (warpedCounterFrame i x)) •
          warpedCounterFrame 1 x + (-warpedCoeffA x) • warpedCounterConnTable i 1 x
      | _, _ => 0 := by
  let cov := warpedCounterMetric.leviCivitaConnection
  have ha_diff : MDiffAt warpedCoeffA x := by
    have hs : ContDiff ℝ ∞ warpedCoeffA :=
      (contDiff_const.mul (projE4 1).contDiff).div
        (((projE4 1).contDiff.pow 2).add contDiff_const) warpedFactor_ne_zero
    exact hs.contMDiff.mdifferentiableAt (by simp)
  have hleib (c : EuclideanSpace ℝ (Fin 4) → ℝ) (hc : MDiffAt c x) (m : Fin 4) :
      cov (fun y ↦ c y • warpedCounterFrame m y) x (warpedCounterFrame i x) =
        mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) c x (warpedCounterFrame i x) •
          warpedCounterFrame m x + c x • warpedCounterConnTable i m x := by
    have hl := cov.isCovariantDerivativeOnUniv.leibniz
      (mdifferentiableAt_warpedCounterFrame m x) hc trivial
    have hap := congrArg (fun L ↦ L (warpedCounterFrame i x)) hl
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hap
    change cov (c • warpedCounterFrame m) x (warpedCounterFrame i x) = _
    rw [hap, leviCivitaConnection_warpedCounterFrame, add_comm]
    rfl
  have hzero : cov (0 : Π y : EuclideanSpace ℝ (Fin 4),
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y) x (warpedCounterFrame i x) = 0 := by
    rw [cov.zero]; rfl
  fin_cases p <;> fin_cases q <;> simp only [warpedCounterConnTable]
  all_goals first
    | exact hzero
    | exact hleib warpedCoeffA ha_diff 2
    | (have hneg := hleib (fun y ↦ -warpedCoeffA y) ha_diff.neg 1
       simp only [mvfderiv_fun_neg, _root_.neg_apply, warpedCounterConnTable] at hneg
       exact hneg)

private def warpedCounterCurvTable (i j k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x :=
  match i, j, k with
  | 1, 2, 1 => (-warpedCurvK x) • warpedCounterFrame 2 x
  | 1, 2, 2 => warpedCurvK x • warpedCounterFrame 1 x
  | 2, 1, 1 => warpedCurvK x • warpedCounterFrame 2 x
  | 2, 1, 2 => (-warpedCurvK x) • warpedCounterFrame 1 x
  | _, _, _ => 0

private lemma curvatureOperator_warpedCounterFrame (i j k : Fin 4)
    (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterMetric.leviCivitaConnection.curvatureOperator
        (warpedCounterFrame i) (warpedCounterFrame j) (warpedCounterFrame k) x =
      warpedCounterCurvTable i j k x := by
  have h1 : (fun y ↦ warpedCounterMetric.leviCivitaConnection (warpedCounterFrame k) y
      (warpedCounterFrame j y)) = fun y ↦ warpedCounterConnTable j k y :=
    funext fun y ↦ leviCivitaConnection_warpedCounterFrame j k y
  have h2 : (fun y ↦ warpedCounterMetric.leviCivitaConnection (warpedCounterFrame k) y
      (warpedCounterFrame i y)) = fun y ↦ warpedCounterConnTable i k y :=
    funext fun y ↦ leviCivitaConnection_warpedCounterFrame i k y
  have hbr (a b : Fin 4) (y : EuclideanSpace ℝ (Fin 4)) :
      mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (warpedCounterFrame a) (warpedCounterFrame b) y =
        warpedCounterBracketTable a b y := by
    rw [mlieBracket_warpedCounterFrame]; rfl
  rw [curvatureOperator_apply, h1, h2, leviCivitaConnection_warpedCounterConnTable,
    leviCivitaConnection_warpedCounterConnTable, hbr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
      warpedCounterConnTable, warpedCounterCurvTable, warpedCounterBracketTable,
      mvfderiv_warpedCoeffA, ↓reduceIte, leviCivitaConnection_warpedCounterFrame,
      map_zero, map_smul, smul_zero, zero_smul, add_zero, sub_zero, zero_sub, neg_zero,
      sub_self, smul_smul]
  all_goals
    simp only [sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1; simp only [warpedCoeffA]; ring

/-- Exact `(1, 3)` curvature tensor `R(e_i, e_j) e_k` on `warpedCounterFrame`. -/
@[simp]
theorem curvatureTensor_warpedCounterFrame (i j k : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterMetric.leviCivitaConnection.curvatureTensor x
        (warpedCounterFrame i x) (warpedCounterFrame j x) (warpedCounterFrame k x) =
      match i, j, k with
      | 1, 2, 1 => (-(-2 / (x 1 ^ 2 + 1))) • warpedCounterFrame 2 x
      | 1, 2, 2 => (-2 / (x 1 ^ 2 + 1)) • warpedCounterFrame 1 x
      | 2, 1, 1 => (-2 / (x 1 ^ 2 + 1)) • warpedCounterFrame 2 x
      | 2, 1, 2 => (-(-2 / (x 1 ^ 2 + 1))) • warpedCounterFrame 1 x
      | _, _, _ => 0 := by
  rw [warpedCounterMetric.leviCivitaConnection.curvatureTensor_apply x
      (contMDiff_warpedCounterFrame i) (contMDiff_warpedCounterFrame j)
      (contMDiff_warpedCounterFrame k),
    curvatureOperator_warpedCounterFrame]
  rfl

private def constRm2 (h i : Fin 4) : ℝ :=
  match h, i with
  | 1, 2 => 1
  | 2, 1 => -1
  | _, _ => 0

private def constRm4 (h i j k : Fin 4) : ℝ :=
  -(constRm2 h i * constRm2 j k)

private lemma constRm2_antisymm (h i : Fin 4) : constRm2 i h = -constRm2 h i := by
  fin_cases h <;> fin_cases i <;> simp [constRm2]

private lemma constRm2_diag (h : Fin 4) : constRm2 h h = 0 := by
  fin_cases h <;> simp [constRm2]

private lemma constRm2_zero_left (i : Fin 4) : constRm2 0 i = 0 ∧ constRm2 3 i = 0 := by
  fin_cases i <;> simp [constRm2]

private lemma constRm2_zero_right (i : Fin 4) : constRm2 i 0 = 0 ∧ constRm2 i 3 = 0 := by
  fin_cases i <;> simp [constRm2]

private lemma constRm2_eta (l h i : Fin 4) :
    (if h = 1 then (1 : ℝ) else 0) * constRm2 l i +
        (if i = 1 then (1 : ℝ) else 0) * constRm2 h l =
      (if l = 1 then (1 : ℝ) else 0) * constRm2 h i := by
  fin_cases l <;> fin_cases h <;> fin_cases i <;> simp [constRm2]

private lemma constRm4_eta_first_pair (l h i j k : Fin 4) :
    (if h = 1 then (1 : ℝ) else 0) * constRm4 l i j k +
        (if i = 1 then (1 : ℝ) else 0) * constRm4 h l j k =
      (if l = 1 then (1 : ℝ) else 0) * constRm4 h i j k := by
  simp only [constRm4]
  have h1 := congrArg (fun t ↦ -(t * constRm2 j k)) (constRm2_eta l h i)
  linarith

private lemma constRm4_eta_second_pair (l h i j k : Fin 4) :
    (if j = 1 then (1 : ℝ) else 0) * constRm4 h i l k +
        (if k = 1 then (1 : ℝ) else 0) * constRm4 h i j l =
      (if l = 1 then (1 : ℝ) else 0) * constRm4 h i j k := by
  simp only [constRm4]
  have h1 := congrArg (fun t ↦ -(constRm2 h i * t)) (constRm2_eta l j k)
  linarith

/-- Exact lowered `(0, 4)` Riemann curvature tensor on `warpedCounterFrame`. -/
theorem riemannTensor_warpedCounterFrame (x : EuclideanSpace ℝ (Fin 4)) (h i j k : Fin 4) :
    warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterFrame h x) (warpedCounterFrame i x)
        (warpedCounterFrame j x) (warpedCounterFrame k x) =
      (-2 / (x 1 ^ 2 + 1)) *
        match h, i, j, k with
        | 1, 2, 1, 2 => -1
        | 1, 2, 2, 1 => 1
        | 2, 1, 1, 2 => 1
        | 2, 1, 2, 1 => -1
        | _, _, _, _ => 0 := by
  rw [ContMDiffNondegenerateMetric.riemannTensor_apply, curvatureTensor_warpedCounterFrame]
  fin_cases h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      map_zero, map_smul, _root_.zero_apply, smul_apply, smul_eq_mul,
      warpedCounterMetric_frame, lorentzSign4_one, lorentzSign4_two, mul_zero, mul_one, mul_neg]

private lemma riemannTensor_warpedCounterFrame_constRm4 (x : EuclideanSpace ℝ (Fin 4))
    (h i j k : Fin 4) :
    warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterFrame h x) (warpedCounterFrame i x)
        (warpedCounterFrame j x) (warpedCounterFrame k x) =
      warpedCurvK x * constRm4 h i j k := by
  rw [riemannTensor_warpedCounterFrame]
  congr 1
  fin_cases h <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [constRm4, constRm2]

/-- Exact Ricci tensor of `warpedCounterMetric` evaluated on `warpedCounterFrame`. -/
theorem ricciTensor_warpedCounterFrame (x : EuclideanSpace ℝ (Fin 4)) (i j : Fin 4) :
    warpedCounterMetric.leviCivitaConnection.ricciTensor x
        (warpedCounterFrame i x) (warpedCounterFrame j x) =
      if i = j then
        match i with
        | 1 => -2 / (x 1 ^ 2 + 1)
        | 2 => -2 / (x 1 ^ 2 + 1)
        | _ => 0
      else 0 := by
  rw [warpedCounterMetric.ricciTensor_eq_sum_pseudoOrthonormal
      warpedCounterMetric.leviCivitaConnection x (warpedCounterBasis x) lorentzSign4
      lorentzSign4_sq (warpedCounterMetric_basis x)]
  simp only [warpedCounterBasis_apply, ← ContMDiffNondegenerateMetric.riemannTensor_apply,
    riemannTensor_warpedCounterFrame, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp

/-- Scalar curvature of `warpedCounterMetric` equals `-4 / (x₁² + 1)`. -/
@[simp]
theorem scalarCurvature_warpedCounterMetric (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterMetric.scalarCurvature warpedCounterMetric.leviCivitaConnection x =
      -4 / (x 1 ^ 2 + 1) := by
  rw [warpedCounterMetric.scalarCurvature_eq_sum_pseudoOrthonormal
      warpedCounterMetric.leviCivitaConnection x (warpedCounterBasis x) lorentzSign4
      lorentzSign4_sq (warpedCounterMetric_basis x)]
  simp only [warpedCounterBasis_apply, ricciTensor_warpedCounterFrame, ↓reduceIte,
    Fin.sum_univ_four, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two, lorentzSign4_three]
  ring

private def warpedLambda (x : EuclideanSpace ℝ (Fin 4)) : ℝ := -x 1 / (2 * (x 1 ^ 2 + 1))

private lemma mvfderiv_warpedCurvK (l : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCurvK x (warpedCounterFrame l x) =
      if l = 1 then 4 * warpedLambda x * warpedCurvK x else 0 := by
  have hd := (hasFDerivAt_warpedFactorInv x).const_mul (-2 : ℝ)
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCurvK x (warpedCounterFrame l x) =
      fderiv ℝ warpedCurvK x (NormedSpace.fromTangentSpace x (warpedCounterFrame l x)) := by
    rw [mvfderiv_eq_fderiv]; rfl
  have hfun : warpedCurvK = fun y ↦ (-2 : ℝ) * (y 1 ^ 2 + 1)⁻¹ :=
    funext fun y ↦ div_eq_mul_inv _ _
  rw [hmv, hfun, hd.fderiv]
  have hw : x 1 ^ 2 + 1 ≠ 0 := warpedFactor_ne_zero x
  fin_cases l <;>
    simp [warpedCounterFrame_apply, projE4, warpedLambda];
    field_simp [hw]; ring

private lemma riemann_pair1_zero (x : EuclideanSpace ℝ (Fin 4)) (l h i j k : Fin 4) :
    warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterMetric.leviCivitaConnection (warpedCounterFrame h) x (warpedCounterFrame l x))
        (warpedCounterFrame i x) (warpedCounterFrame j x) (warpedCounterFrame k x) +
      warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterFrame h x)
        (warpedCounterMetric.leviCivitaConnection (warpedCounterFrame i) x (warpedCounterFrame l x))
        (warpedCounterFrame j x) (warpedCounterFrame k x) = 0 := by
  simp only [leviCivitaConnection_warpedCounterFrame]
  fin_cases l
  · simp
  · simp
  · fin_cases h <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        zero_mul, add_zero, zero_add,
        riemannTensor_warpedCounterFrame_constRm4, constRm4,
        (constRm2_zero_left _).1, (constRm2_zero_left _).2,
        (constRm2_zero_right _).1, (constRm2_zero_right _).2,
        constRm2_diag, constRm2_antisymm 2 1] <;> ring
  · simp

private lemma riemann_pair2_zero (x : EuclideanSpace ℝ (Fin 4)) (l h i j k : Fin 4) :
    warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterFrame h x) (warpedCounterFrame i x)
        (warpedCounterMetric.leviCivitaConnection (warpedCounterFrame j) x (warpedCounterFrame l x))
        (warpedCounterFrame k x) +
      warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
        (warpedCounterFrame h x) (warpedCounterFrame i x) (warpedCounterFrame j x)
        (warpedCounterMetric.leviCivitaConnection (warpedCounterFrame k) x
          (warpedCounterFrame l x)) = 0 := by
  simp only [leviCivitaConnection_warpedCounterFrame]
  fin_cases l
  · simp
  · simp
  · fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        map_zero, LinearMap.zero_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        mul_zero, add_zero, zero_add,
        riemannTensor_warpedCounterFrame_constRm4, constRm4,
        (constRm2_zero_left _).1, (constRm2_zero_left _).2,
        (constRm2_zero_right _).1, (constRm2_zero_right _).2,
        constRm2_diag, constRm2_antisymm 2 1] <;> ring
  · simp

private lemma derivCurvatureTensor_warpedCounterFrame (x : EuclideanSpace ℝ (Fin 4))
    (l h i j k : Fin 4) :
    warpedCounterMetric x
        (warpedCounterMetric.leviCivitaConnection.derivCurvatureTensor
          warpedCounterMetric.leviCivitaConnection x
          (warpedCounterFrame l x) (warpedCounterFrame h x)
          (warpedCounterFrame i x) (warpedCounterFrame j x))
        (warpedCounterFrame k x) =
      4 * warpedLambda x * (if l = 1 then (1 : ℝ) else 0) * warpedCurvK x * constRm4 h i j k := by
  have hLC := warpedCounterMetric.isLeviCivitaConnection_leviCivitaConnection
  have hdc := hLC.isMetricCompatible.apply_derivCurvatureTensor
    warpedCounterMetric.leviCivitaConnection x (warpedCounterFrame l x)
    (contMDiff_warpedCounterFrame h) (contMDiff_warpedCounterFrame i)
    (contMDiff_warpedCounterFrame j) (contMDiff_warpedCounterFrame k)
  have hfun : (fun y ↦ warpedCounterMetric y
      (warpedCounterMetric.leviCivitaConnection.curvatureTensor y
        (warpedCounterFrame h y) (warpedCounterFrame i y) (warpedCounterFrame j y))
      (warpedCounterFrame k y)) = fun y ↦ warpedCurvK y * constRm4 h i j k :=
    funext fun y ↦ by
      rw [← ContMDiffNondegenerateMetric.riemannTensor_apply,
        riemannTensor_warpedCounterFrame_constRm4]
  rw [hdc, hfun]
  have hkd : MDiffAt warpedCurvK x := by
    have hs : ContDiff ℝ ∞ warpedCurvK :=
      contDiff_const.div (((projE4 1).contDiff.pow 2).add contDiff_const) warpedFactor_ne_zero
    exact hs.contMDiff.mdifferentiableAt (by simp)
  have hmul : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun y ↦ warpedCurvK y * constRm4 h i j k) x (warpedCounterFrame l x) =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCurvK x (warpedCounterFrame l x) *
        constRm4 h i j k := by
    have hm := congrArg (fun L ↦ L (warpedCounterFrame l x))
      (mvfderiv_fun_mul hkd (mdifferentiableAt_const (c := constRm4 h i j k)))
    simp only [smul_apply, smul_eq_mul, mvfderiv_const, smul_zero, zero_add] at hm
    rw [mul_comm] at hm
    exact hm
  have hp1 := riemann_pair1_zero x l h i j k
  have hp2 := riemann_pair2_zero x l h i j k
  simp only [ContMDiffNondegenerateMetric.riemannTensor_apply] at hp1 hp2
  rw [hmul, mvfderiv_warpedCurvK]
  split_ifs with hl <;> linarith

/-! ### 4. Chaki Pseudosymmetry `(PS)_4`, Potential, and Closedness -/

private def warpedCounterCovectorCLM (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  warpedLambda x • projE4 1

private lemma warpedCounterCovectorCLM_apply (x u : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterCovectorCLM x u = (-x 1 / (2 * (x 1 ^ 2 + 1))) * u 1 := by
  simp [warpedCounterCovectorCLM, warpedLambda, projE4]

/-- The smooth nonzero closed Chaki `1`-form
`η_x(u) = (-x₁ / (2 (x₁² + 1))) u₁` for `warpedCounterMetric`. -/
def warpedCounterCovector (x : EuclideanSpace ℝ (Fin 4)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x →L[ℝ] ℝ :=
  (warpedCounterCovectorCLM x).comp (NormedSpace.fromTangentSpace x).toContinuousLinearMap

theorem warpedCounterCovector_def (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterCovector x =
      ((-x 1 / (2 * (x 1 ^ 2 + 1))) • EuclideanSpace.proj (1 : Fin 4)).comp
        (NormedSpace.fromTangentSpace x).toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem warpedCounterCovector_apply (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    warpedCounterCovector x u =
      (-x 1 / (2 * (x 1 ^ 2 + 1))) * NormedSpace.fromTangentSpace x u 1 :=
  warpedCounterCovectorCLM_apply x (NormedSpace.fromTangentSpace x u)

private lemma contMDiff_warpedCounterCovector :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 4)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)
        (E := fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y →L[ℝ] ℝ)
        x (warpedCounterCovector x)) := by
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (W := Bundle.Trivial (EuclideanSpace ℝ (Fin 4)) ℝ) warpedCounterCovector).2 fun X hX ↦ ?_
  let X' : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := X
  have hXd : ContDiff ℝ ∞ X' := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).1 hX
  have hlam : ContDiff ℝ ∞ warpedLambda :=
    (projE4 1).contDiff.neg.div
      (contDiff_const.mul (((projE4 1).contDiff.pow 2).add contDiff_const))
      fun x ↦ mul_ne_zero two_ne_zero (warpedFactor_ne_zero x)
  have hf : ContDiff ℝ ∞ (fun x ↦ warpedCounterCovector x (X x)) := by
    have heq : (fun x ↦ warpedCounterCovector x (X x)) =
        fun x ↦ warpedLambda x * ((projE4 1) (X' x)) := by
      funext x; rw [warpedCounterCovector_apply]; rfl
    rw [heq]
    exact hlam.mul ((projE4 1).contDiff.comp hXd)
  intro x; rw [contMDiffAt_totalSpace_iff]
  exact ⟨contMDiffAt_id, hf.contMDiff.contMDiffAt⟩

private lemma eq_zero_of_basis4_linear {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (f : V → ℝ)
    (hadd : ∀ u v, f (u + v) = f u + f v)
    (hsmul : ∀ (c : ℝ) u, f (c • u) = c * f u)
    (hb : ∀ i, f (b i) = 0) (v : V) : f v = 0 := by
  let L : V →ₗ[ℝ] ℝ := ⟨⟨f, hadd⟩, hsmul⟩
  change L v = 0
  rw [← b.sum_repr v, map_sum]
  simp [L, hb]

private lemma eq_zero_of_basis4_multilinear5 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 4) ℝ V) (f : V → V → V → V → V → ℝ)
    (a1 : ∀ l₁ l₂ h i j k, f (l₁ + l₂) h i j k = f l₁ h i j k + f l₂ h i j k)
    (s1 : ∀ (c : ℝ) l h i j k, f (c • l) h i j k = c * f l h i j k)
    (a2 : ∀ l h₁ h₂ i j k, f l (h₁ + h₂) i j k = f l h₁ i j k + f l h₂ i j k)
    (s2 : ∀ (c : ℝ) l h i j k, f l (c • h) i j k = c * f l h i j k)
    (a3 : ∀ l h i₁ i₂ j k, f l h (i₁ + i₂) j k = f l h i₁ j k + f l h i₂ j k)
    (s3 : ∀ (c : ℝ) l h i j k, f l h (c • i) j k = c * f l h i j k)
    (a4 : ∀ l h i j₁ j₂ k, f l h i (j₁ + j₂) k = f l h i j₁ k + f l h i j₂ k)
    (s4 : ∀ (c : ℝ) l h i j k, f l h i (c • j) k = c * f l h i j k)
    (a5 : ∀ l h i j k₁ k₂, f l h i j (k₁ + k₂) = f l h i j k₁ + f l h i j k₂)
    (s5 : ∀ (c : ℝ) l h i j k, f l h i j (c • k) = c * f l h i j k)
    (hb : ∀ i₁ i₂ i₃ i₄ i₅, f (b i₁) (b i₂) (b i₃) (b i₄) (b i₅) = 0)
    (l h i j k : V) : f l h i j k = 0 :=
  eq_zero_of_basis4_linear b (fun l' ↦ f l' h i j k) (fun u v ↦ a1 u v h i j k)
    (fun c u ↦ s1 c u h i j k) (fun i₁ ↦
      eq_zero_of_basis4_linear b (fun h' ↦ f (b i₁) h' i j k) (fun u v ↦ a2 _ u v i j k)
        (fun c u ↦ s2 c _ u i j k) (fun i₂ ↦
          eq_zero_of_basis4_linear b (fun i' ↦ f (b i₁) (b i₂) i' j k) (fun u v ↦ a3 _ _ u v j k)
            (fun c u ↦ s3 c _ _ u j k) (fun i₃ ↦
              eq_zero_of_basis4_linear b (fun j' ↦ f (b i₁) (b i₂) (b i₃) j' k)
                (fun u v ↦ a4 _ _ _ u v k) (fun c u ↦ s4 c _ _ _ u k) (fun i₄ ↦
                  eq_zero_of_basis4_linear b (fun k' ↦ f (b i₁) (b i₂) (b i₃) (b i₄) k')
                    (a5 _ _ _ _) (fun c u ↦ s5 c _ _ _ _ u) (hb i₁ i₂ i₃ i₄) k) j) i) h) l

private lemma warpedCounterCovector_frame (x : EuclideanSpace ℝ (Fin 4)) (m : Fin 4) :
    warpedCounterCovector x (warpedCounterFrame m x) =
      warpedLambda x * (if m = 1 then (1 : ℝ) else 0) := by
  rw [warpedCounterCovector_apply]
  fin_cases m <;> simp [warpedCounterFrame_apply, warpedLambda]

/-- `warpedCounterCovector` is a smooth nonzero Chaki pseudosymmetry `1`-form for
`warpedCounterMetric`. -/
theorem isChakiPseudosymmetricCovector_warpedCounterMetric :
    IsChakiPseudosymmetricCovector warpedCounterMetric warpedCounterCovector := by
  rw [isChakiPseudosymmetricCovector_iff, isChakiPseudosymmetricFor_iff]
  refine ⟨contMDiff_warpedCounterCovector, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single (1 : Fin 4) 1, fun h0 ↦ ?_⟩
    have hz := congrArg (fun L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) _ →L[ℝ] ℝ ↦
      L (warpedCounterFrame 1 (EuclideanSpace.single 1 1))) h0
    rw [warpedCounterCovector_frame, zero_apply] at hz
    simp [warpedLambda] at hz
  · intro x l h i j k
    let Rm := warpedCounterMetric.riemannTensor warpedCounterMetric.leviCivitaConnection x
    let dR := warpedCounterMetric.leviCivitaConnection.derivCurvatureTensor
      warpedCounterMetric.leviCivitaConnection x
    let η := warpedCounterCovector x
    let diff (l' h' i' j' k' : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) : ℝ :=
      warpedCounterMetric x (dR l' h' i' j') k' -
        (2 * η l' * Rm h' i' j' k' + η h' * Rm l' i' j' k' +
          η i' * Rm h' l' j' k' + η j' * Rm h' i' l' k' + η k' * Rm h' i' j' l')
    suffices hzero : diff l h i j k = 0 from sub_eq_zero.mp hzero
    refine eq_zero_of_basis4_multilinear5 (warpedCounterBasis x) diff
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_add, LinearMap.add_apply, _root_.add_apply]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [diff, map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_add, LinearMap.add_apply, _root_.add_apply]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [diff, map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_add, LinearMap.add_apply, _root_.add_apply]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [diff, map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_add, LinearMap.add_apply, _root_.add_apply]; ring)
      (fun _ _ _ _ _ _ ↦ by
        simp only [diff, map_smul, LinearMap.smul_apply, _root_.smul_apply, smul_eq_mul]; ring)
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_add]; ring)
      (fun _ _ _ _ _ _ ↦ by simp only [diff, map_smul, smul_eq_mul]; ring)
      (fun a₁ a₂ a₃ a₄ a₅ ↦ ?_) l h i j k
    simp only [diff, warpedCounterBasis_apply, dR, Rm, η]
    rw [derivCurvatureTensor_warpedCounterFrame]
    simp only [riemannTensor_warpedCounterFrame_constRm4, warpedCounterCovector_frame]
    have h1 := constRm4_eta_first_pair a₁ a₂ a₃ a₄ a₅
    have h2 := constRm4_eta_second_pair a₁ a₂ a₃ a₄ a₅
    linarith [show warpedLambda x * warpedCurvK x *
        (2 * (if a₁ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₄ a₅ -
          ((if a₂ = 1 then (1 : ℝ) else 0) * constRm4 a₁ a₃ a₄ a₅ +
            (if a₃ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₁ a₄ a₅ +
            ((if a₄ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₁ a₅ +
              (if a₅ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₄ a₁))) = 0 by
      have h3 : (if a₂ = 1 then (1 : ℝ) else 0) * constRm4 a₁ a₃ a₄ a₅ +
          (if a₃ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₁ a₄ a₅ +
          ((if a₄ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₁ a₅ +
            (if a₅ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₄ a₁) =
          2 * (if a₁ = 1 then (1 : ℝ) else 0) * constRm4 a₂ a₃ a₄ a₅ := by linarith
      rw [h3]; ring]

/-- `warpedCounterMetric` is a Chaki pseudosymmetric spacetime `(PS)_4`. -/
theorem isChakiPseudosymmetric_warpedCounterMetric :
    IsChakiPseudosymmetric warpedCounterMetric := by
  rw [isChakiPseudosymmetric_iff]
  exact ⟨warpedCounterCovector, isChakiPseudosymmetricCovector_warpedCounterMetric⟩

/-- Smooth potential `f(x) = -(1 / 4) log (x₁² + 1)` for `warpedCounterCovector`. -/
def warpedCounterPotential (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  -(1 / 4 : ℝ) * Real.log (x 1 ^ 2 + 1)

theorem warpedCounterPotential_def (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterPotential x = -(1 / 4 : ℝ) * Real.log (x 1 ^ 2 + 1) := by rfl

@[simp, grind =]
theorem warpedCounterPotential_apply (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterPotential x = -(1 / 4 : ℝ) * Real.log (x 1 ^ 2 + 1) := by rfl

/-- `warpedCounterPotential` is `C^∞` on `ℝ⁴`. -/
theorem contMDiff_warpedCounterPotential :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ warpedCounterPotential := by
  have hw : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 1 ^ 2 + 1) :=
    ((projE4 1).contDiff.pow 2).add contDiff_const
  exact (contDiff_const.mul (hw.log warpedFactor_ne_zero)).contMDiff

/-- `d(warpedCounterPotential)_x = warpedCounterCovector x` everywhere on `ℝ⁴`. -/
theorem mvfderiv_warpedCounterPotential (x : EuclideanSpace ℝ (Fin 4))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCounterPotential x u =
      warpedCounterCovector x u := by
  have hf : HasFDerivAt warpedCounterPotential
      ((-(1 / 4 : ℝ)) • (((x 1 ^ 2 + 1)⁻¹) • ((2 * x 1) • projE4 1))) x :=
    ((hasFDerivAt_warpedFactor x).log (warpedFactor_ne_zero x)).const_mul (-(1 / 4 : ℝ))
  have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCounterPotential x u =
      fderiv ℝ warpedCounterPotential x (NormedSpace.fromTangentSpace x u) := by
    rw [mvfderiv_eq_fderiv]; rfl
  rw [hmv, hf.fderiv, warpedCounterCovector_apply]
  simp only [smul_apply, smul_eq_mul, projE4, EuclideanSpace.coe_proj]
  have hne : x 1 ^ 2 + 1 ≠ 0 := warpedFactor_ne_zero x
  field_simp [hne]; ring

/-- `warpedCounterCovector` is exact (`η = df`) on `ℝ⁴`. -/
theorem isExact_warpedCounterCovector :
    ∃ f : EuclideanSpace ℝ (Fin 4) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ f ∧
        ∀ (x : EuclideanSpace ℝ (Fin 4))
          (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
          mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) f x u = warpedCounterCovector x u :=
  ⟨warpedCounterPotential, contMDiff_warpedCounterPotential, mvfderiv_warpedCounterPotential⟩

/-- The Chaki covector `warpedCounterCovector` is closed (`dη(X, Y) = 0`), hence irrotational
(`manuscript.tex:155`). -/
theorem isClosed_warpedCounterCovector
    {X Y : Π y : EuclideanSpace ℝ (Fin 4), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y}
    {x : EuclideanSpace ℝ (Fin 4)} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ warpedCounterCovector y (Y y)) x (X x) -
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun y ↦ warpedCounterCovector y (X y)) x (Y x) -
      warpedCounterCovector x (mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) X Y x) = 0 := by
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (minSmoothness ℝ 2)
      (EuclideanSpace ℝ (Fin 4)) := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have hcomm := mvfderiv_mlieBracket (contMDiff_warpedCounterPotential x) hn hX hY
  have hFY : (fun y ↦ warpedCounterCovector y (Y y)) =
      fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCounterPotential y (Y y) :=
    funext fun y ↦ (mvfderiv_warpedCounterPotential y (Y y)).symm
  have hFX : (fun y ↦ warpedCounterCovector y (X y)) =
      fun y ↦ mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) warpedCounterPotential y (X y) :=
    funext fun y ↦ (mvfderiv_warpedCounterPotential y (X y)).symm
  rw [hFY, hFX, ← mvfderiv_warpedCounterPotential x]
  linarith

/-! ### 5. Literal GRW Warped-Product Isometry, Concircularity, and Non-Perfect-Fluid Proof -/

/-- Three-dimensional Riemannian fiber metric `dx₁² + (x₁² + 1)² dx₂² + dx₃²` on `(ℝ × ℝ) × ℝ`. -/
def warpedCounterFiberMetric :
    ContMDiffRiemannianMetric ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ∞ ((ℝ × ℝ) × ℝ)
      (fun y : (ℝ × ℝ) × ℝ ↦
        TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) y) :=
  let gR : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
    (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
  let g12 := gR.warpedProdTangentSpace (fun t : ℝ ↦ t ^ 2 + 1)
    (((contDiff_id.pow 2).add contDiff_const).contMDiff) (fun t ↦ by positivity) gR
  g12.prodTangentSpace gR

theorem warpedCounterFiberMetric_def :
    warpedCounterFiberMetric =
      let gR : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ ↦ TangentSpace 𝓘(ℝ, ℝ) x) :=
        (riemannianMetricVectorSpace ℝ).ofLE (m := ∞) le_top
      (gR.warpedProdTangentSpace (fun t : ℝ ↦ t ^ 2 + 1)
        (((contDiff_id.pow 2).add contDiff_const).contMDiff) (fun t ↦ by positivity)
        gR).prodTangentSpace gR := by rfl

@[simp, grind =]
theorem warpedCounterFiberMetric_inner (y : (ℝ × ℝ) × ℝ)
    (u v : TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) y) :
    warpedCounterFiberMetric.inner y u v =
      (NormedSpace.fromTangentSpace y.1.1
          (tangentSpaceProdEquiv y.1 (tangentSpaceProdEquiv y u).1).1) *
        (NormedSpace.fromTangentSpace y.1.1
          (tangentSpaceProdEquiv y.1 (tangentSpaceProdEquiv y v).1).1) +
        (y.1.1 ^ 2 + 1) ^ 2 *
          ((NormedSpace.fromTangentSpace y.1.2
              (tangentSpaceProdEquiv y.1 (tangentSpaceProdEquiv y u).1).2) *
            (NormedSpace.fromTangentSpace y.1.2
              (tangentSpaceProdEquiv y.1 (tangentSpaceProdEquiv y v).1).2)) +
        (NormedSpace.fromTangentSpace y.2 (tangentSpaceProdEquiv y u).2) *
          (NormedSpace.fromTangentSpace y.2 (tangentSpaceProdEquiv y v).2) := by
  rw [warpedCounterFiberMetric_def]
  simp only [Bundle.ContMDiffRiemannianMetric.prodTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner,
    Bundle.ContMDiffRiemannianMetric.ofLE_inner]
  have hR (t : ℝ) (a b : TangentSpace 𝓘(ℝ, ℝ) t) :
      (riemannianMetricVectorSpace ℝ).inner t a b =
        NormedSpace.fromTangentSpace t a * NormedSpace.fromTangentSpace t b := by
    change inner ℝ (NormedSpace.fromTangentSpace t a) (NormedSpace.fromTangentSpace t b) = _
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [hR]

/-- Literal GRW warped-product metric `-ℝ ×₁ ((ℝ ×_{t²+1} ℝ) × ℝ)` on
`↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)`. -/
def warpedCounterGRWMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
      (M := ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) contMDiff_const (fun _ ↦ one_pos)
    warpedCounterFiberMetric

theorem warpedCounterGRWMetric_def :
    warpedCounterGRWMetric =
      grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ)) contMDiff_const (fun _ ↦ one_pos)
        warpedCounterFiberMetric := by rfl

@[simp, grind =]
theorem warpedCounterGRWMetric_apply (p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ))
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) p) :
    warpedCounterGRWMetric p u v =
      -(NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p u).1) *
        NormedSpace.fromTangentSpace p.1.1
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (tangentSpaceProdEquiv p v).1)) +
        warpedCounterFiberMetric.inner p.2
          (tangentSpaceProdEquiv p u).2 (tangentSpaceProdEquiv p v).2 := by
  rw [warpedCounterGRWMetric_def, grwWarpedMetric_apply]; ring

/-- Global `C^∞` diffeomorphism `x ↦ (⟨x₀, trivial⟩, ((x₁, x₂), x₃))` identifying `ℝ⁴` with
`↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)`. -/
def warpedCounterDiffeomorph :
    EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)),
      𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))⟯
      (↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)) where
  toFun x := (⟨x 0, trivial⟩, ((x 1, x 2), x 3))
  invFun p :=
    p.1.1 • EuclideanSpace.single (0 : Fin 4) 1 +
      p.2.1.1 • EuclideanSpace.single (1 : Fin 4) 1 +
      p.2.1.2 • EuclideanSpace.single (2 : Fin 4) 1 +
      p.2.2 • EuclideanSpace.single (3 : Fin 4) 1
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv p := by rcases p with ⟨⟨t, ht⟩, ⟨⟨a, b⟩, c⟩⟩; simp
  contMDiff_toFun := by
    have h0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞
        (fun x : EuclideanSpace ℝ (Fin 4) ↦ (⟨x 0, trivial⟩ : ↥(⊤ : Opens ℝ))) := by
      rw [← ContMDiff.subtypeVal_comp_iff]; exact (projE4 0).contDiff.contMDiff
    exact h0.prodMk ((((projE4 1).contDiff.contMDiff).prodMk
      ((projE4 2).contDiff.contMDiff)).prodMk ((projE4 3).contDiff.contMDiff))
  contMDiff_invFun := by
    have hp0 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) ↦ p.1.1) :=
      contMDiff_subtype_val.comp contMDiff_fst
    have hp1 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) ↦ p.2.1.1) :=
      contMDiff_fst.comp (contMDiff_fst.comp contMDiff_snd)
    have hp2 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) ↦ p.2.1.2) :=
      contMDiff_snd.comp (contMDiff_fst.comp contMDiff_snd)
    have hp3 : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
        (fun p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) ↦ p.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    exact (((hp0.smul contMDiff_const).add (hp1.smul contMDiff_const)).add
      (hp2.smul contMDiff_const)).add (hp3.smul contMDiff_const)

theorem warpedCounterDiffeomorph_def (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterDiffeomorph x = (⟨x 0, trivial⟩, ((x 1, x 2), x 3)) := by rfl

@[simp, grind =]
theorem warpedCounterDiffeomorph_apply (x : EuclideanSpace ℝ (Fin 4)) :
    warpedCounterDiffeomorph x = (⟨x 0, trivial⟩, ((x 1, x 2), x 3)) := by rfl

@[simp, grind =]
theorem warpedCounterDiffeomorph_symm_apply (p : ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)) :
    warpedCounterDiffeomorph.symm p =
      (EuclideanSpace.equiv (Fin 4) ℝ).symm ![p.1.1, p.2.1.1, p.2.1.2, p.2.2] := by
  rw [show warpedCounterDiffeomorph.symm p =
    p.1.1 • EuclideanSpace.single (0 : Fin 4) 1 +
      p.2.1.1 • EuclideanSpace.single (1 : Fin 4) 1 +
      p.2.1.2 • EuclideanSpace.single (2 : Fin 4) 1 +
      p.2.2 • EuclideanSpace.single (3 : Fin 4) 1 from rfl]
  ext i; fin_cases i <;> simp

private lemma mfderiv_projE4 (k : Fin 4) (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) (projE4 k) x v =
      NormedSpace.fromTangentSpace x v k := by
  rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_eq_fderiv, (projE4 k).fderiv]; rfl

private lemma mfderiv_warpedCounterDiffeomorph_coords (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    (NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).1.1
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (warpedCounterDiffeomorph x).1
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
              (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
              warpedCounterDiffeomorph x v)).1) =
        NormedSpace.fromTangentSpace x v 0) ∧
      (NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.1.1
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2.1
            (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
              (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
                  (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
                  warpedCounterDiffeomorph x v)).2).1).1 =
          NormedSpace.fromTangentSpace x v 1) ∧
      (NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.1.2
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2.1
            (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
              (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
                (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
                  (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
                  warpedCounterDiffeomorph x v)).2).1).2 =
          NormedSpace.fromTangentSpace x v 2) ∧
      (NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.2
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
            (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
                (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
                warpedCounterDiffeomorph x v)).2).2 =
          NormedSpace.fromTangentSpace x v 3) := by
  have hφd : MDiffAt (warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _) x :=
    warpedCounterDiffeomorph.contMDiff.mdifferentiableAt (by simp)
  have hsnd := mfderiv_comp_apply x mdifferentiableAt_snd hφd v
  rw [mfderiv_snd] at hsnd
  have hfst1 := mfderiv_comp_apply x mdifferentiableAt_fst (mdifferentiableAt_snd.comp x hφd) v
  rw [mfderiv_fst, hsnd] at hfst1
  have hp0 : NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).1.1
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) (warpedCounterDiffeomorph x).1
        (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
            warpedCounterDiffeomorph x v)).1) =
      NormedSpace.fromTangentSpace x v 0 := by
    have h1 := mfderiv_comp_apply x
      ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (U := ⊤)
        (warpedCounterDiffeomorph x).1).mdifferentiableAt one_ne_zero)
      (mdifferentiableAt_fst.comp x hφd) v
    have hcomp : (Subtype.val ∘ Prod.fst ∘
        (warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _)) = projE4 0 := rfl
    rw [hcomp, mfderiv_projE4, mfderiv_comp_apply x mdifferentiableAt_fst hφd v,
      mfderiv_fst, mfderiv_subtype_val] at h1
    simp only [ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply] at h1 ⊢
    exact h1.symm
  have hp1 : NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.1.1
      (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2.1
        (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
              (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
              warpedCounterDiffeomorph x v)).2).1).1 =
      NormedSpace.fromTangentSpace x v 1 := by
    have hfst2 := mfderiv_comp_apply x mdifferentiableAt_fst
      (mdifferentiableAt_fst.comp x (mdifferentiableAt_snd.comp x hφd)) v
    have hcomp : (Prod.fst ∘ Prod.fst ∘ Prod.snd ∘
        (warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _)) = projE4 1 := rfl
    rw [hcomp, mfderiv_projE4, mfderiv_fst, hfst1] at hfst2
    simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply] at hfst2 ⊢
    exact hfst2.symm
  have hp2 : NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.1.2
      (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2.1
        (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
          (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
              (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
              warpedCounterDiffeomorph x v)).2).1).2 =
      NormedSpace.fromTangentSpace x v 2 := by
    have hsnd2 := mfderiv_comp_apply x mdifferentiableAt_snd
      (mdifferentiableAt_fst.comp x (mdifferentiableAt_snd.comp x hφd)) v
    have hcomp : (Prod.snd ∘ Prod.fst ∘ Prod.snd ∘
        (warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _)) = projE4 2 := rfl
    rw [hcomp, mfderiv_projE4, mfderiv_snd, hfst1] at hsnd2
    simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply] at hsnd2 ⊢
    exact hsnd2.symm
  have hp3 : NormedSpace.fromTangentSpace (warpedCounterDiffeomorph x).2.2
      (tangentSpaceProdEquiv (warpedCounterDiffeomorph x).2
        (tangentSpaceProdEquiv (warpedCounterDiffeomorph x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
            (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)))
            warpedCounterDiffeomorph x v)).2).2 =
      NormedSpace.fromTangentSpace x v 3 := by
    have hsnd2 := mfderiv_comp_apply x mdifferentiableAt_snd (mdifferentiableAt_snd.comp x hφd) v
    have hcomp : (Prod.snd ∘ Prod.snd ∘
        (warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _)) = projE4 3 := rfl
    rw [hcomp, mfderiv_projE4, mfderiv_snd, hsnd] at hsnd2
    simp only [TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply] at hsnd2 ⊢
    exact hsnd2.symm
  exact ⟨hp0, hp1, hp2, hp3⟩

/-- `warpedCounterDiffeomorph` is a global local isometry from `warpedCounterMetric` to the
literal GRW warped-product metric `warpedCounterGRWMetric`. -/
theorem isLocalIsometry_warpedCounterMetric_grw :
    warpedCounterMetric.IsLocalIsometry warpedCounterGRWMetric warpedCounterDiffeomorph where
  contMDiff := warpedCounterDiffeomorph.contMDiff
  isInvertible_mfderiv _ := warpedCounterDiffeomorph.isInvertible_mfderiv (by simp)
  apply_mfderiv x u v := by
    obtain ⟨hu0, hu1, hu2, hu3⟩ := mfderiv_warpedCounterDiffeomorph_coords x u
    obtain ⟨hv0, hv1, hv2, hv3⟩ := mfderiv_warpedCounterDiffeomorph_coords x v
    simp only [TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
      TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply] at hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
    simp only [warpedCounterGRWMetric_apply, warpedCounterFiberMetric_inner,
      TauCeti.Manifold.tangentSpaceOpenEquiv_apply, TauCeti.Manifold.tangentSpaceProdEquiv_apply,
      NormedSpace.fromTangentSpace_apply, warpedCounterMetric_apply]
    rw [hu0, hu1, hu2, hu3, hv0, hv1, hv2, hv3]
    simp only [warpedCounterDiffeomorph_apply]
    ring

/-- `warpedCounterMetric` is a genuine generalized Robertson--Walker (`GRW`) spacetime. -/
theorem isGRWSpacetime_warpedCounterMetric : IsGRWSpacetime warpedCounterMetric := by
  rw [isGRWSpacetime_def]
  exact ⟨(⊤ : Opens ℝ), ⟨0, trivial⟩, isPreconnected_univ,
    fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos,
    (ℝ × ℝ) × ℝ, inferInstance, inferInstance, inferInstance,
    ModelProd (ModelProd ℝ ℝ) ℝ, inferInstance, (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
    (ℝ × ℝ) × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    warpedCounterFiberMetric, warpedCounterDiffeomorph, isLocalIsometry_warpedCounterMetric_grw⟩

/-- `warpedCounterMetric` admits a smooth timelike concircular vector field (`e₀ = ∂₀`, factor `0`).
-/
theorem admitsTimelikeConcircularVectorField_warpedCounterMetric :
    AdmitsTimelikeConcircularVectorField warpedCounterMetric := by
  rw [admitsTimelikeConcircularVectorField_iff]
  refine ⟨warpedCounterFrame 0, fun _ ↦ 0, ?_⟩
  rw [isTimelikeConcircularVectorField_iff, isConcircularVectorField_iff]
  refine ⟨(isTimelikeVectorField_iff _ _).mpr ⟨contMDiff_warpedCounterFrame 0, fun x ↦ ?_⟩,
    contMDiff_warpedCounterFrame 0, fun x w ↦ ?_⟩
  · rw [warpedCounterMetric_frame]; norm_num
  · rw [← (warpedCounterBasis x).sum_repr w]
    simp only [map_sum, map_smul, warpedCounterBasis_apply, leviCivitaConnection_warpedCounterFrame,
      zero_smul]
    simp

/-- `warpedCounterMetric` admits a unit timelike torse-forming Ricci eigenvector (`e₀ = ∂₀`,
`φ = 0`, `μ = 0`). -/
theorem admitsTorseFormingRicciEigenvector_warpedCounterMetric :
    AdmitsTorseFormingRicciEigenvector warpedCounterMetric := by
  rw [admitsTorseFormingRicciEigenvector_iff]
  refine ⟨warpedCounterFrame 0, fun _ ↦ 0, fun _ ↦ 0,
    contMDiff_warpedCounterFrame 0, contMDiff_const, fun x ↦ ?_, fun x w ↦ ?_, fun x w ↦ ?_⟩
  · rw [warpedCounterMetric_frame]; norm_num
  · rw [← (warpedCounterBasis x).sum_repr w]
    simp only [map_sum, map_smul, warpedCounterBasis_apply, leviCivitaConnection_warpedCounterFrame,
      zero_smul]
    simp
  · rw [← (warpedCounterBasis x).sum_repr w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      warpedCounterBasis_apply, ricciTensor_warpedCounterFrame, zero_mul]
    simp

/-- `warpedCounterMetric` is **not** a perfect fluid spacetime (`manuscript.tex:175-178`). -/
theorem not_isPerfectFluidSpacetime_warpedCounterMetric :
    ¬ IsPerfectFluidSpacetime warpedCounterMetric := by
  rw [isPerfectFluidSpacetime_iff]
  intro ⟨_, α, β, A, _, _, _, hAunit, hRic⟩
  let x : EuclideanSpace ℝ (Fin 4) := 0
  let e (i : Fin 4) : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x := warpedCounterFrame i x
  let a (i : Fin 4) : ℝ := warpedCounterMetric x (A x) (e i)
  have hArepr : A x = ∑ i : Fin 4, (lorentzSign4 i * a i) • e i := by
    refine eq_of_forall_warpedCounterFrame_eq fun k ↦ ?_
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, e,
      warpedCounterMetric_frame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, a]
    rw [mul_right_comm, ← _root_.sq, lorentzSign4_sq, one_mul]
  have hnorm : -1 = -(a 0 ^ 2) + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
    have hu := hAunit x
    rw [hArepr] at hu
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, e,
      warpedCounterMetric_frame, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hu
    simp only [Fin.sum_univ_four, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_two,
      lorentzSign4_three] at hu
    linarith
  have ha0_sq : 1 ≤ a 0 ^ 2 := by nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
  have ha0_ne : a 0 ≠ 0 := fun h ↦ by rw [h] at ha0_sq; norm_num at ha0_sq
  have h00 := hRic x (e 0) (e 0)
  have h03 := hRic x (e 0) (e 3)
  have h33 := hRic x (e 3) (e 3)
  have h11 := hRic x (e 1) (e 1)
  simp only [e, ricciTensor_warpedCounterFrame, warpedCounterMetric_frame, ↓reduceIte,
    Fin.reduceEq, lorentzSign4_zero, lorentzSign4_one, lorentzSign4_three, x] at h00 h03 h33 h11
  change 0 = α x * (-1) + β x * a 0 * a 0 at h00
  change 0 = α x * 0 + β x * a 0 * a 3 at h03
  change 0 = α x * 1 + β x * a 3 * a 3 at h33
  change -2 / ((0 : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 + 1) = α x * 1 + β x * a 1 * a 1 at h11
  have hba3 : β x * a 3 = 0 := by
    have hmul : a 0 * (β x * a 3) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left ha0_ne
  have hα : α x = 0 := by
    have : α x + (β x * a 3) * a 3 = 0 := by linarith
    rw [hba3, zero_mul, add_zero] at this
    exact this
  have hβ : β x = 0 := by
    have : β x * a 0 ^ 2 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 ha0_ne)
  rw [hα, hβ] at h11
  simp only [WithLp.ofLp_zero, Pi.zero_apply] at h11
  norm_num at h11

end Papers.arxiv_2105_03597

end
