module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Punam Gupta, "On Cosymplectic Conformal
   Connections", arXiv:2105.09231 (v1), https://arxiv.org/abs/2105.09231. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09231.CurvatureVanishing

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.Riemannian.Coercive
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Curved 7D Counterexample for Section 4 (`Theorem 4.1`)

An explicit `7`-dimensional curved cosymplectic manifold `(Section4Manifold, g7Metric, s7Structure)`
equipped with `p(x) = x₀` whose cosymplectic conformal connection
`cosymplecticConformalConnection s7Structure p` is flat (`R^D = 0`) while `λ = ‖∇p‖² = 1 ≠ 0`,
`L = 5 ≠ 0`, `β ≠ 0`, and `M ≠ 0`.

This witness simultaneously satisfies all hypotheses of `Theorem 4.1` (`m = 3 > 2`,
`cosymplecticBochnerTensor s7Structure 3 = 0`) and refutes all `11` sign/coefficient errors in
Section 4 of `main.tex` (`line 592`, `eq-ct`, `line 618`, `eq-B`,
`eq-BB`, `eq-BBB`, `eq-A`, `eq-AA`, `line 698`, `eq-LL`, and `eq-LLL`).

## Main declarations

- `Papers.arxiv_2105_09231.Section4Manifold`: `ℝ⁷` equipped with the curved `C^∞` Riemannian
  metric `g7Metric` via `TauCeti.coerciveRiemannianMetric`.
- `Papers.arxiv_2105_09231.s7Structure`: cosymplectic almost contact metric structure on
  `Section4Manifold`.
- `Papers.arxiv_2105_09231.isCosymplectic_s7Structure`: proof that `s7Structure.IsCosymplectic`.
- `Papers.arxiv_2105_09231.curvatureTensor_cosymplecticConformalConnection_s7_eq_zero`: proof
  that `cosymplecticConformalConnection s7Structure p7Fn` has identically zero curvature tensor.
- `Papers.arxiv_2105_09231.counterexample_section4_errata`: joint non-vacuity and explicit
  numerical refutation of all `11` Section 4 sign and coefficient discrepancies at the origin.
-/

public section

open Bundle CovariantDerivative TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

section ParallelFrameAndMetric

private abbrev E7 : Type := Fin 7 → ℝ

private def proj7 (i : Fin 7) : E7 →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) i

private def basis7 (i : Fin 7) : E7 := Pi.single i 1

private def alpha7 (x : E7) : E7 →L[ℝ] ℝ :=
  x 2 • proj7 3 - x 3 • proj7 2 + x 4 • proj7 5 - x 5 • proj7 4

private theorem alpha7_apply (x v : E7) :
    alpha7 x v = x 2 * v 3 - x 3 * v 2 + x 4 * v 5 - x 5 * v 4 := by
  simp [alpha7, proj7]

private def coframe7 (x : E7) : Fin 7 → E7 →L[ℝ] ℝ
  | 0 => Real.exp (2 * x 0) • proj7 0
  | 1 => Real.exp (-2 * x 0) • (proj7 1 - alpha7 x)
  | 2 => proj7 2
  | 3 => proj7 3
  | 4 => proj7 4
  | 5 => proj7 5
  | 6 => proj7 6

private def frame7 (x : E7) : Fin 7 → E7
  | 0 => Real.exp (-2 * x 0) • basis7 0
  | 1 => Real.exp (2 * x 0) • basis7 1
  | 2 => basis7 2 - x 3 • basis7 1
  | 3 => basis7 3 + x 2 • basis7 1
  | 4 => basis7 4 - x 5 • basis7 1
  | 5 => basis7 5 + x 4 • basis7 1
  | 6 => basis7 6

private theorem coframe7_frame7 (x : E7) (a b : Fin 7) :
    coframe7 x a (frame7 x b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [coframe7, frame7, proj7, basis7, alpha7_apply, Real.exp_neg]

private theorem sum_coframe7_smul_frame7 (x v : E7) :
    ∑ a : Fin 7, coframe7 x a v • frame7 x a = v := by
  ext i
  fin_cases i
  · suffices Real.exp (2 * x 0) * v 0 * Real.exp (-2 * x 0) = v 0 by
      simpa [Fin.sum_univ_seven, coframe7, frame7, proj7, basis7, alpha7_apply] using this
    rw [show (-2 * x 0 : ℝ) = -(2 * x 0) from by ring, Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
  · suffices Real.exp (-(2 * x 0)) * (v 1 - (x 2 * v 3 - x 3 * v 2 + x 4 * v 5 - x 5 * v 4)) *
        Real.exp (2 * x 0) + -(v 2 * x 3) + v 3 * x 2 + -(v 4 * x 5) + v 5 * x 4 = v 1 by
      simpa [Fin.sum_univ_seven, coframe7, frame7, proj7, basis7, alpha7_apply] using this
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos _).ne']
    ring
  all_goals simp [Fin.sum_univ_seven, coframe7, frame7, proj7, basis7, alpha7_apply]

private theorem frame7_zero (a : Fin 7) : frame7 0 a = basis7 a := by
  fin_cases a <;> simp [frame7]

private theorem contDiff_proj7_coord (i : Fin 7) : ContDiff ℝ ∞ (fun x : E7 ↦ x i) :=
  (proj7 i).contDiff

private theorem contDiff_coframe7 (a : Fin 7) : ContDiff ℝ ∞ (fun x : E7 ↦ coframe7 x a) := by
  fin_cases a
  · exact (Real.contDiff_exp.comp
      ((contDiff_const (c := (2 : ℝ))).mul (contDiff_proj7_coord 0))).smul
      (contDiff_const (c := proj7 0))
  · have h23 : ContDiff ℝ ∞ (fun x : E7 ↦ x 2 • proj7 3) :=
      (contDiff_proj7_coord 2).smul (contDiff_const (c := proj7 3))
    have h32 : ContDiff ℝ ∞ (fun x : E7 ↦ x 3 • proj7 2) :=
      (contDiff_proj7_coord 3).smul (contDiff_const (c := proj7 2))
    have h45 : ContDiff ℝ ∞ (fun x : E7 ↦ x 4 • proj7 5) :=
      (contDiff_proj7_coord 4).smul (contDiff_const (c := proj7 5))
    have h54 : ContDiff ℝ ∞ (fun x : E7 ↦ x 5 • proj7 4) :=
      (contDiff_proj7_coord 5).smul (contDiff_const (c := proj7 4))
    have hα : ContDiff ℝ ∞ alpha7 := ((h23.sub h32).add h45).sub h54
    exact (Real.contDiff_exp.comp
      ((contDiff_const (c := (-2 : ℝ))).mul (contDiff_proj7_coord 0))).smul
      ((contDiff_const (c := proj7 1)).sub hα)
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private theorem contDiff_frame7 (a : Fin 7) : ContDiff ℝ ∞ (fun x : E7 ↦ frame7 x a) := by
  fin_cases a
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj7_coord 0))).smul
      contDiff_const
  · exact (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_proj7_coord 0))).smul
      contDiff_const
  · exact contDiff_const.sub ((contDiff_proj7_coord 3).smul contDiff_const)
  · exact contDiff_const.add ((contDiff_proj7_coord 2).smul contDiff_const)
  · exact contDiff_const.sub ((contDiff_proj7_coord 5).smul contDiff_const)
  · exact contDiff_const.add ((contDiff_proj7_coord 4).smul contDiff_const)
  · exact contDiff_const

private def orthoCoframe7 (x : E7) : Fin 7 → E7 →L[ℝ] ℝ
  | 6 => coframe7 x 6
  | a => Real.exp (-x 0) • coframe7 x a

private theorem contDiff_orthoCoframe7 (a : Fin 7) :
    ContDiff ℝ ∞ (fun x : E7 ↦ orthoCoframe7 x a) := by
  have hexp : ContDiff ℝ ∞ (fun x : E7 ↦ Real.exp (-x 0)) :=
    Real.contDiff_exp.comp (contDiff_proj7_coord 0).neg
  fin_cases a
  · exact hexp.smul (contDiff_coframe7 0)
  · exact hexp.smul (contDiff_coframe7 1)
  · exact hexp.smul (contDiff_coframe7 2)
  · exact hexp.smul (contDiff_coframe7 3)
  · exact hexp.smul (contDiff_coframe7 4)
  · exact hexp.smul (contDiff_coframe7 5)
  · exact contDiff_coframe7 6

private def g7Form (x : E7) : E7 →L[ℝ] E7 →L[ℝ] ℝ :=
  ∑ a : Fin 7, (orthoCoframe7 x a).smulRight (orthoCoframe7 x a)

private theorem g7Form_apply (x u v : E7) :
    g7Form x u v = ∑ a : Fin 7, orthoCoframe7 x a u * orthoCoframe7 x a v := by
  simp [g7Form, sum_apply, ContinuousLinearMap.smulRight_apply]

private theorem g7Form_symm (x u v : E7) : g7Form x u v = g7Form x v u := by
  simp only [g7Form_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem g7Form_contDiff : ContDiff ℝ ∞ g7Form :=
  ContDiff.sum fun a _ ↦ (contDiff_orthoCoframe7 a).smulRight (contDiff_orthoCoframe7 a)

private theorem g7Form_isCoercive (x : E7) : IsCoercive (g7Form x) := by
  let M : ℝ := max (Real.exp (x 0)) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let K : ℝ := ∑ a : Fin 7, ‖frame7 x a‖ ^ 2 + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) zero_lt_one
  refine ⟨(M ^ 2 * K)⁻¹, by positivity, fun v ↦ ?_⟩
  have hcoord (a : Fin 7) : |coframe7 x a v| ≤ M * |orthoCoframe7 x a v| := by
    have hlt6 (b : Fin 7) (hb : orthoCoframe7 x b = Real.exp (-x 0) • coframe7 x b) :
        |coframe7 x b v| ≤ M * |orthoCoframe7 x b v| := by
      rw [hb, smul_apply, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg]
      calc |coframe7 x b v| = Real.exp (x 0) * ((Real.exp (x 0))⁻¹ * |coframe7 x b v|) := by
            field_simp [(Real.exp_pos (x 0)).ne']
        _ ≤ M * ((Real.exp (x 0))⁻¹ * |coframe7 x b v|) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    fin_cases a
    · exact hlt6 0 rfl
    · exact hlt6 1 rfl
    · exact hlt6 2 rfl
    · exact hlt6 3 rfl
    · exact hlt6 4 rfl
    · exact hlt6 5 rfl
    · change |coframe7 x 6 v| ≤ M * |coframe7 x 6 v|
      calc |coframe7 x 6 v| = 1 * |coframe7 x 6 v| := (one_mul _).symm
        _ ≤ M * |coframe7 x 6 v| := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  have hnorm_le : ‖v‖ ≤ M * ∑ a : Fin 7, |orthoCoframe7 x a v| * ‖frame7 x a‖ := by
    calc ‖v‖ = ‖∑ a : Fin 7, coframe7 x a v • frame7 x a‖ := by
          rw [sum_coframe7_smul_frame7]
      _ ≤ ∑ a : Fin 7, ‖coframe7 x a v • frame7 x a‖ := norm_sum_le _ _
      _ = ∑ a : Fin 7, |coframe7 x a v| * ‖frame7 x a‖ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ a : Fin 7, (M * |orthoCoframe7 x a v|) * ‖frame7 x a‖ :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right (hcoord a) (norm_nonneg _)
      _ = M * ∑ a : Fin 7, |orthoCoframe7 x a v| * ‖frame7 x a‖ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hcs : (∑ a : Fin 7, |orthoCoframe7 x a v| * ‖frame7 x a‖) ^ 2 ≤
      (∑ a : Fin 7, orthoCoframe7 x a v ^ 2) * ∑ a : Fin 7, ‖frame7 x a‖ ^ 2 := by
    simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a : Fin 7 ↦ |orthoCoframe7 x a v|) (fun a : Fin 7 ↦ ‖frame7 x a‖)
  have hsq : ‖v‖ ^ 2 ≤ M ^ 2 * K * g7Form x v v := by
    have hg : g7Form x v v = ∑ a : Fin 7, orthoCoframe7 x a v ^ 2 := by
      simp only [g7Form_apply, sq]
    calc ‖v‖ ^ 2 ≤ (M * ∑ a : Fin 7, |orthoCoframe7 x a v| * ‖frame7 x a‖) ^ 2 := by
          gcongr
      _ = M ^ 2 * (∑ a : Fin 7, |orthoCoframe7 x a v| * ‖frame7 x a‖) ^ 2 := by ring
      _ ≤ M ^ 2 * ((∑ a : Fin 7, orthoCoframe7 x a v ^ 2) * ∑ a : Fin 7, ‖frame7 x a‖ ^ 2) := by
          gcongr
      _ ≤ M ^ 2 * (g7Form x v v * K) := by
          rw [hg]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (sq_nonneg M)
          linarith
      _ = M ^ 2 * K * g7Form x v v := by ring
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity)]
  linarith

/-- Curved `7`-dimensional cosymplectic counterexample manifold (`Fin 7 → ℝ` as a type synonym so it
carries the non-flat metric `g7Metric`). -/
def Section4Manifold : Type := Fin 7 → ℝ

instance instTopologicalSpaceSection4Manifold : TopologicalSpace Section4Manifold :=
  inferInstanceAs (TopologicalSpace (Fin 7 → ℝ))

instance instT2SpaceSection4Manifold : T2Space Section4Manifold :=
  inferInstanceAs (T2Space (Fin 7 → ℝ))

instance instChartedSpaceSection4Manifold : ChartedSpace (Fin 7 → ℝ) Section4Manifold :=
  inferInstanceAs (ChartedSpace (Fin 7 → ℝ) (Fin 7 → ℝ))

instance instIsManifoldSection4Manifold : IsManifold 𝓘(ℝ, Fin 7 → ℝ) ∞ Section4Manifold :=
  inferInstanceAs (IsManifold 𝓘(ℝ, Fin 7 → ℝ) ∞ (Fin 7 → ℝ))

/-- Coordinate identification between `Section4Manifold` and `Fin 7 → ℝ`. -/
def Section4Manifold.toE7 : Section4Manifold ≃ (Fin 7 → ℝ) := Equiv.refl _

/-- Origin `0` on `Section4Manifold`. -/
def Section4Manifold.origin : Section4Manifold := Section4Manifold.toE7.symm 0

/-- Smooth Riemannian metric on `Section4Manifold` built from the globally framed metric
`e^{-2 x₀}(θ₀² + θ₁² + θ₂² + θ₃² + θ₄² + θ₅²) + θ₆²`. -/
def g7Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin 7 → ℝ) ∞ (Fin 7 → ℝ)
      (fun x : Section4Manifold ↦ TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) :=
  coerciveRiemannianMetric g7Form g7Form_contDiff g7Form_symm g7Form_isCoercive

instance instRiemannianBundleSection4Manifold :
    RiemannianBundle (fun x : Section4Manifold ↦ TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) :=
  ⟨g7Metric.toRiemannianMetric⟩

instance instIsContMDiffRiemannianBundleSection4Manifold :
    IsContMDiffRiemannianBundle 𝓘(ℝ, Fin 7 → ℝ) ∞ (Fin 7 → ℝ)
      (fun x : Section4Manifold ↦ TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x) :=
  Bundle.instIsContMDiffRiemannianBundle g7Metric

private abbrev cast7 (x : Section4Manifold) : TangentSpace 𝓘(ℝ, E7) x ≃L[ℝ] E7 :=
  tangentSpaceCastModel 𝓘(ℝ, E7) x

private def tanFrame7 (x : Section4Manifold) (a : Fin 7) : TangentSpace 𝓘(ℝ, E7) x :=
  (cast7 x).symm (frame7 x.toE7 a)

private theorem cast7_tanFrame7 (x : Section4Manifold) (a : Fin 7) :
    cast7 x (tanFrame7 x a) = frame7 x.toE7 a :=
  ContinuousLinearEquiv.apply_symm_apply _ _

private theorem cast7_toE7_tanFrame7 (y : E7) (a : Fin 7) :
    cast7 (Section4Manifold.toE7.symm y) (tanFrame7 (Section4Manifold.toE7.symm y) a) =
      frame7 y a := by
  rw [cast7_tanFrame7, Equiv.apply_symm_apply]

private theorem contDiff_tanFrame7 (a : Fin 7) :
    ContDiff ℝ ∞ (fun y : E7 ↦
      cast7 (Section4Manifold.toE7.symm y) (tanFrame7 (Section4Manifold.toE7.symm y) a)) := by
  simp_rw [cast7_toE7_tanFrame7]
  exact contDiff_frame7 a

private theorem sum_coframe7_smul_tanFrame7 (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    ∑ a : Fin 7, coframe7 x.toE7 a (cast7 x v) • tanFrame7 x a = v := by
  apply (cast7 x).injective
  simp only [map_sum, map_smul, cast7_tanFrame7]
  exact sum_coframe7_smul_frame7 x.toE7 (cast7 x v)

private theorem section4_inner_def (x : Section4Manifold)
    (v w : TangentSpace 𝓘(ℝ, E7) x) :
    ⟪v, w⟫ = g7Form x.toE7 (cast7 x v) (cast7 x w) :=
  coerciveRiemannianMetric_inner g7Form g7Form_contDiff g7Form_symm g7Form_isCoercive x.toE7 v w

private theorem g7Form_frame7 (x : E7) (a b : Fin 7) :
    g7Form x (frame7 x a) (frame7 x b) =
      if a = b then (if a.val < 6 then Real.exp (-2 * x 0) else 1) else 0 := by
  rw [g7Form_apply]
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_seven, orthoCoframe7, smul_apply, smul_eq_mul, coframe7_frame7,
      ← Real.exp_add] <;> ring

private theorem section4_inner_tanFrame7 (x : Section4Manifold) (a b : Fin 7) :
    ⟪tanFrame7 x a, tanFrame7 x b⟫ =
      if a = b then (if a.val < 6 then Real.exp (-2 * x.toE7 0) else 1) else 0 := by
  rw [section4_inner_def, cast7_tanFrame7, cast7_tanFrame7, g7Form_frame7]

private theorem cmdiff_s4M_iff {V : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x} :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent ∞ (T% V) ↔
      ContDiff ℝ ∞ (fun x : E7 ↦
        cast7 (Section4Manifold.toE7.symm x) (V (Section4Manifold.toE7.symm x))) := by
  have h := contMDiff_vectorSpace_iff_contDiff (E := E7) (n := ∞)
    (V := (V : Π x : E7, TangentSpace 𝓘(ℝ, E7) x))
  exact h

private theorem mdiffAt_s4M_iff {V : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x}
    {x : Section4Manifold} :
    MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% V) x ↔
      DifferentiableAt ℝ (fun y : E7 ↦
        cast7 (Section4Manifold.toE7.symm y) (V (Section4Manifold.toE7.symm y))) x.toE7 := by
  have h := mdifferentiableAt_vectorSpace_iff_differentiableAt (E := E7)
    (V := (V : Π y : E7, TangentSpace 𝓘(ℝ, E7) y)) (x := x.toE7)
  exact h

private theorem mlieBracket_s4M_eq
    (V W : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x) (x : Section4Manifold) :
    cast7 x (mlieBracket 𝓘(ℝ, E7) V W x) =
      fderiv ℝ (fun y : E7 ↦
          cast7 (Section4Manifold.toE7.symm y) (W (Section4Manifold.toE7.symm y)))
          x.toE7 (cast7 x (V x)) -
        fderiv ℝ (fun y : E7 ↦
          cast7 (Section4Manifold.toE7.symm y) (V (Section4Manifold.toE7.symm y)))
          x.toE7 (cast7 x (W x)) := by
  have h := VectorField.mlieBracket_eq_lieBracket (F := E7)
    (V := (V : Π y : E7, TangentSpace 𝓘(ℝ, E7) y))
    (W := (W : Π y : E7, TangentSpace 𝓘(ℝ, E7) y))
  exact congrFun h x.toE7

private theorem mvfderiv_s4M {f : Section4Manifold → ℝ} {x : Section4Manifold}
    (v : TangentSpace 𝓘(ℝ, E7) x) :
    mvfderiv 𝓘(ℝ, E7) f x v =
      fderiv ℝ (fun y : E7 ↦ f (Section4Manifold.toE7.symm y)) x.toE7 (cast7 x v) := by
  have h := TauCeti.mvfderiv_eq_fderiv_apply (F := E7) (f : E7 → ℝ) x.toE7 v
  exact h

end ParallelFrameAndMetric

section CosymplecticStructure7D

private def phi7Fun (x v : E7) : E7 :=
  coframe7 x 0 v • frame7 x 1 - coframe7 x 1 v • frame7 x 0 +
    coframe7 x 2 v • frame7 x 3 - coframe7 x 3 v • frame7 x 2 +
    coframe7 x 4 v • frame7 x 5 - coframe7 x 5 v • frame7 x 4

private def phi7LM_E7 (x : E7) : E7 →ₗ[ℝ] E7 where
  toFun v := phi7Fun x v
  map_add' u v := by
    simp only [phi7Fun, map_add, add_smul]
    module
  map_smul' c v := by
    simp only [phi7Fun, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul]
    module

private def phi7LM (x : Section4Manifold) :
    TangentSpace 𝓘(ℝ, E7) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E7) x :=
  ((cast7 x).symm.toLinearMap.comp (phi7LM_E7 x.toE7)).comp (cast7 x).toLinearMap

private theorem coframe7_phi7Fun (x v : E7) (a : Fin 7) :
    coframe7 x a (phi7Fun x v) = match a with
      | 0 => -coframe7 x 1 v
      | 1 => coframe7 x 0 v
      | 2 => -coframe7 x 3 v
      | 3 => coframe7 x 2 v
      | 4 => -coframe7 x 5 v
      | 5 => coframe7 x 4 v
      | 6 => 0 := by
  fin_cases a <;>
    simp [phi7Fun, map_add, map_sub, map_smul, smul_eq_mul, coframe7_frame7]

private theorem orthoCoframe7_phi7Fun (x v : E7) (a : Fin 7) :
    orthoCoframe7 x a (phi7Fun x v) = match a with
      | 0 => -orthoCoframe7 x 1 v
      | 1 => orthoCoframe7 x 0 v
      | 2 => -orthoCoframe7 x 3 v
      | 3 => orthoCoframe7 x 2 v
      | 4 => -orthoCoframe7 x 5 v
      | 5 => orthoCoframe7 x 4 v
      | 6 => 0 := by
  fin_cases a <;>
    simp [orthoCoframe7, coframe7_phi7Fun, smul_apply, smul_eq_mul, mul_neg]

private theorem phi7Fun_frame7 (x : E7) (a : Fin 7) :
    phi7Fun x (frame7 x a) = match a with
      | 0 => frame7 x 1
      | 1 => -frame7 x 0
      | 2 => frame7 x 3
      | 3 => -frame7 x 2
      | 4 => frame7 x 5
      | 5 => -frame7 x 4
      | 6 => 0 := by
  fin_cases a <;> simp [phi7Fun, coframe7_frame7]

private theorem phi7Fun_sq (x v : E7) :
    phi7Fun x (phi7Fun x v) = -v + coframe7 x 6 v • frame7 x 6 := by
  rw [← sum_coframe7_smul_frame7 x (phi7Fun x (phi7Fun x v))]
  conv_rhs => lhs; arg 1; rw [← sum_coframe7_smul_frame7 x v]
  simp only [Fin.sum_univ_seven, coframe7_phi7Fun, neg_smul, zero_smul, add_zero]
  module

private theorem g7Form_phi7Fun (x u v : E7) :
    g7Form x (phi7Fun x u) (phi7Fun x v) = g7Form x u v - coframe7 x 6 u * coframe7 x 6 v := by
  have h6 (w : E7) : orthoCoframe7 x 6 w = coframe7 x 6 w := rfl
  simp only [g7Form_apply, Fin.sum_univ_seven, orthoCoframe7_phi7Fun, h6]
  ring

/-- The cosymplectic almost contact metric structure `(φ, ξ, η, g7)` on `Section4Manifold`. -/
def s7Structure : AlmostContactMetricStructure 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold where
  toAlmostContact x :=
    { φ := phi7LM x
      ξ := tanFrame7 x 6
      η := (coframe7 x.toE7 6).toLinearMap.comp (cast7 x).toLinearMap
      η_ξ := by
        change coframe7 x.toE7 6 (cast7 x (tanFrame7 x 6)) = 1
        rw [cast7_tanFrame7]
        exact coframe7_frame7 x.toE7 6 6
      φ_apply_φ v := by
        apply (cast7 x).injective
        change cast7 x ((cast7 x).symm (phi7Fun x.toE7 (cast7 x
          ((cast7 x).symm (phi7Fun x.toE7 (cast7 x v)))))) =
          cast7 x (-v + ((coframe7 x.toE7 6) (cast7 x v)) • tanFrame7 x 6)
        rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
          phi7Fun_sq, map_add, map_neg, map_smul, cast7_tanFrame7] }
  contMDiff_ξ := cmdiff_s4M_iff.mpr (contDiff_tanFrame7 6)
  contMDiff_φ_apply {X} hX := by
    have hX' : ContDiff ℝ ∞ (fun x : E7 ↦
        cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))) :=
      cmdiff_s4M_iff.mp hX
    refine cmdiff_s4M_iff.mpr ?_
    have heq : (fun x : E7 ↦ cast7 (Section4Manifold.toE7.symm x)
          ((phi7LM (Section4Manifold.toE7.symm x)) (X (Section4Manifold.toE7.symm x)))) =
        fun x : E7 ↦ phi7Fun x
          (cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))) := by
      funext x
      change cast7 (Section4Manifold.toE7.symm x) ((cast7 (Section4Manifold.toE7.symm x)).symm
        (phi7Fun (Section4Manifold.toE7 (Section4Manifold.toE7.symm x))
          (cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))))) = _
      rw [ContinuousLinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [heq]
    have hc (a : Fin 7) : ContDiff ℝ ∞ (fun x : E7 ↦
        coframe7 x a (cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x)))) :=
      (contDiff_coframe7 a).clm_apply hX'
    exact ((((((hc 0).smul (contDiff_frame7 1)).sub ((hc 1).smul (contDiff_frame7 0))).add
      ((hc 2).smul (contDiff_frame7 3))).sub ((hc 3).smul (contDiff_frame7 2))).add
      ((hc 4).smul (contDiff_frame7 5))).sub ((hc 5).smul (contDiff_frame7 4))
  inner_φ_φ x u v := by
    rw [section4_inner_def, section4_inner_def]
    change g7Form x.toE7 (cast7 x ((cast7 x).symm (phi7Fun x.toE7 (cast7 x u))))
        (cast7 x ((cast7 x).symm (phi7Fun x.toE7 (cast7 x v)))) = _
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact g7Form_phi7Fun x.toE7 (cast7 x u) (cast7 x v)

private theorem s7_φ_eq_fun (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    s7Structure.φ x v = (cast7 x).symm (phi7Fun x.toE7 (cast7 x v)) := by
  rw [AlmostContactMetricStructure.φ_def]; rfl

private theorem s7_φ_tanFrame7 (x : Section4Manifold) (a : Fin 7) :
    s7Structure.φ x (tanFrame7 x a) = match a with
      | 0 => tanFrame7 x 1
      | 1 => -tanFrame7 x 0
      | 2 => tanFrame7 x 3
      | 3 => -tanFrame7 x 2
      | 4 => tanFrame7 x 5
      | 5 => -tanFrame7 x 4
      | 6 => 0 := by
  rw [s7_φ_eq_fun, cast7_tanFrame7, phi7Fun_frame7]
  fin_cases a <;> simp [tanFrame7, map_neg, map_zero]

private theorem s7_ξ_apply (x : Section4Manifold) :
    s7Structure.ξ x = tanFrame7 x 6 := by
  rw [AlmostContactMetricStructure.ξ_def]; rfl

private theorem s7_η_apply (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    s7Structure.η x v = coframe7 x.toE7 6 (cast7 x v) := by
  rw [AlmostContactMetricStructure.η_def]; rfl

end CosymplecticStructure7D

section FlatFrameConnectionAndLeviCivita

private def d7ToFun (σ : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x)
    (x : Section4Manifold) :
    TangentSpace 𝓘(ℝ, E7) x →L[ℝ] TangentSpace 𝓘(ℝ, E7) x :=
  ∑ a : Fin 7,
    ((fderiv ℝ (fun y : E7 ↦
        coframe7 y a (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))))
      x.toE7).comp (cast7 x).toContinuousLinearMap).smulRight (tanFrame7 x a)

private theorem d7ToFun_apply (σ : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x)
    (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    d7ToFun σ x v =
      ∑ a : Fin 7,
        fderiv ℝ (fun y : E7 ↦
            coframe7 y a (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))))
          x.toE7 (cast7 x v) • tanFrame7 x a := by
  rw [d7ToFun, sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

private theorem differentiableAt_coframe7_apply
    {σ : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x} {x : Section4Manifold}
    (hσ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% σ) x) (a : Fin 7) :
    DifferentiableAt ℝ (fun y : E7 ↦
        coframe7 y a (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))))
      x.toE7 :=
  ((contDiff_coframe7 a).differentiable (by simp) x.toE7).clm_apply (mdiffAt_s4M_iff.mp hσ)

private def d7Conn :
    CovariantDerivative 𝓘(ℝ, E7) E7 (TangentSpace 𝓘(ℝ, E7) : Section4Manifold → Type _) where
  toFun := d7ToFun
  isCovariantDerivativeOnUniv :=
    { add {σ σ' x} hσ hσ' _ := by
        ext1 v
        simp only [d7ToFun_apply, add_apply]
        have hsum (a : Fin 7) :
            fderiv ℝ (fun y : E7 ↦ coframe7 y a
                (cast7 (Section4Manifold.toE7.symm y) ((σ + σ') (Section4Manifold.toE7.symm y))))
                x.toE7 (cast7 x v) =
              fderiv ℝ (fun y : E7 ↦ coframe7 y a
                  (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))))
                  x.toE7 (cast7 x v) +
                fderiv ℝ (fun y : E7 ↦ coframe7 y a
                  (cast7 (Section4Manifold.toE7.symm y) (σ' (Section4Manifold.toE7.symm y))))
                  x.toE7 (cast7 x v) := by
          have heq :
              (fun y : E7 ↦ coframe7 y a
                (cast7 (Section4Manifold.toE7.symm y) ((σ + σ') (Section4Manifold.toE7.symm y)))) =
              (fun y : E7 ↦ coframe7 y a
                (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y)))) +
                (fun y : E7 ↦ coframe7 y a
                  (cast7 (Section4Manifold.toE7.symm y) (σ' (Section4Manifold.toE7.symm y)))) :=
            funext fun y ↦ by simp only [Pi.add_apply, map_add]
          rw [heq, fderiv_add (differentiableAt_coframe7_apply hσ a)
            (differentiableAt_coframe7_apply hσ' a), add_apply]
        simp_rw [hsum, add_smul, Finset.sum_add_distrib]
      leibniz {σ g x} hσ hg _ := by
        ext1 v
        have hg' : DifferentiableAt ℝ (fun y : E7 ↦ g (Section4Manifold.toE7.symm y)) x.toE7 :=
          mdifferentiableAt_iff_differentiableAt.mp hg
        have hdg : mvfderiv 𝓘(ℝ, E7) g x v =
            fderiv ℝ (fun y : E7 ↦ g (Section4Manifold.toE7.symm y)) x.toE7 (cast7 x v) :=
          mvfderiv_s4M v
        simp only [d7ToFun_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [hdg]
        have hsum (a : Fin 7) :
            fderiv ℝ (fun y : E7 ↦ coframe7 y a
                (cast7 (Section4Manifold.toE7.symm y) ((g • σ) (Section4Manifold.toE7.symm y))))
                x.toE7 (cast7 x v) =
              g x * fderiv ℝ (fun y : E7 ↦ coframe7 y a
                  (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))))
                  x.toE7 (cast7 x v) +
                fderiv ℝ (fun y : E7 ↦ g (Section4Manifold.toE7.symm y)) x.toE7 (cast7 x v) *
                  coframe7 x.toE7 a (cast7 x (σ x)) := by
          have heq :
              (fun y : E7 ↦ coframe7 y a
                (cast7 (Section4Manifold.toE7.symm y) ((g • σ) (Section4Manifold.toE7.symm y)))) =
              fun y : E7 ↦ g (Section4Manifold.toE7.symm y) *
                coframe7 y a
                  (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y))) :=
            funext fun y ↦ by simp only [Pi.smul_apply', map_smul, smul_eq_mul]
          rw [heq, fderiv_fun_mul hg' (differentiableAt_coframe7_apply hσ a), add_apply,
            smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Equiv.symm_apply_apply]
          ring
        simp_rw [hsum, add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum,
          sum_coframe7_smul_tanFrame7] }

private theorem contMDiffCovariantDerivative_d7Conn :
    ContMDiffCovariantDerivative d7Conn ∞ := by
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : ContDiff ℝ ∞ (fun x : E7 ↦
      cast7 (Section4Manifold.toE7.symm x) (σ (Section4Manifold.toE7.symm x))) :=
    cmdiff_s4M_iff.mp (contMDiffOn_univ.mp (hσ.of_le le_self_add))
  refine ((contMDiff_hom_iff (I := 𝓘(ℝ, E7)) (M := Section4Manifold) (d7Conn σ)).mpr
    fun X hX ↦ ?_).contMDiffOn
  have hX' : ContDiff ℝ ∞ (fun x : E7 ↦
      cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))) :=
    cmdiff_s4M_iff.mp hX
  refine cmdiff_s4M_iff.mpr ?_
  have heq : (fun x : E7 ↦ cast7 (Section4Manifold.toE7.symm x)
        (d7Conn σ (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x)))) =
      fun x : E7 ↦ ∑ a : Fin 7, fderiv ℝ (fun y : E7 ↦
          coframe7 y a (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y)))) x
        (cast7 (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))) • frame7 x a := by
    funext x
    change cast7 (Section4Manifold.toE7.symm x)
      (d7ToFun σ (Section4Manifold.toE7.symm x) (X (Section4Manifold.toE7.symm x))) = _
    rw [d7ToFun_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_smul, cast7_tanFrame7, Equiv.apply_symm_apply]
  rw [heq]
  refine ContDiff.sum fun a _ ↦ ?_
  have hc : ContDiff ℝ ∞ (fun y : E7 ↦
      coframe7 y a (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y)))) :=
    (contDiff_coframe7 a).clm_apply hσ'
  have hdf : ContDiff ℝ ∞
      (fderiv ℝ fun y : E7 ↦ coframe7 y a
        (cast7 (Section4Manifold.toE7.symm y) (σ (Section4Manifold.toE7.symm y)))) :=
    hc.fderiv_right (m := ∞) (by simp)
  exact (hdf.clm_apply hX').smul (contDiff_frame7 a)

private theorem d7Conn_frame7 (b : Fin 7) (x : Section4Manifold) :
    d7Conn (fun y : Section4Manifold ↦ tanFrame7 y b) x = 0 := by
  ext1 v
  change d7ToFun (fun y : Section4Manifold ↦ tanFrame7 y b) x v = 0
  rw [d7ToFun_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  have hc : (fun y : E7 ↦ coframe7 y a (cast7 (Section4Manifold.toE7.symm y)
        (tanFrame7 (Section4Manifold.toE7.symm y) b))) =
      fun _ ↦ if a = b then (1 : ℝ) else 0 := funext fun y ↦ by
    rw [cast7_tanFrame7]; exact coframe7_frame7 y a b
  rw [hc, fderiv_const_apply, zero_apply, zero_smul]

private theorem curvatureTensor_d7Conn_eq_zero (x : Section4Manifold) :
    let _ : ContMDiffCovariantDerivative d7Conn ∞ := contMDiffCovariantDerivative_d7Conn
    d7Conn.curvatureTensor x = 0 := by
  let _ : ContMDiffCovariantDerivative d7Conn ∞ := contMDiffCovariantDerivative_d7Conn
  ext1 u; ext1 v; ext1 w
  have hbasis (b : Fin 7) : d7Conn.curvatureTensor x u v (tanFrame7 x b) = 0 := by
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E7) E7 ∞ u
    obtain ⟨Y, hY, hYv⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E7) E7 ∞ v
    have hfb : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent ∞
        (T% fun y : Section4Manifold ↦ tanFrame7 y b) :=
      cmdiff_s4M_iff.mpr (contDiff_tanFrame7 b)
    rw [← hXu, ← hYv, d7Conn.curvatureTensor_apply x hX hY hfb,
      CovariantDerivative.curvatureOperator_apply]
    have h0 (Z : Π y : Section4Manifold, TangentSpace 𝓘(ℝ, E7) y) :
        (fun y ↦ d7Conn (fun z : Section4Manifold ↦ tanFrame7 z b) y (Z y)) = 0 := by
      funext y; simp [d7Conn_frame7 b y]
    rw [h0 Y, h0 X, d7Conn.zero, d7Conn_frame7 b x]
    simp
  change d7Conn.curvatureTensor x u v w = 0
  rw [← sum_coframe7_smul_tanFrame7 x w]
  simp only [map_sum, map_smul, hbasis, smul_zero, Finset.sum_const_zero]

private theorem d7Conn_phi_comm {Y : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x}
    {x : Section4Manifold} (_hY : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% Y) x)
    (u : TangentSpace 𝓘(ℝ, E7) x) :
    d7Conn (fun y ↦ s7Structure.φ y (Y y)) x u = s7Structure.φ x (d7Conn Y x u) := by
  have hphiY : (fun y : Section4Manifold ↦ s7Structure.φ y (Y y)) =
      fun y ↦ (cast7 y).symm (phi7Fun y.toE7 (cast7 y (Y y))) :=
    funext fun y ↦ s7_φ_eq_fun y (Y y)
  rw [hphiY, s7_φ_eq_fun]
  apply (cast7 x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change cast7 x (d7ToFun (fun y ↦ (cast7 y).symm (phi7Fun y.toE7 (cast7 y (Y y)))) x u) =
    phi7Fun x.toE7 (cast7 x (d7ToFun Y x u))
  rw [d7ToFun_apply, d7ToFun_apply]
  simp only [map_sum, map_smul, cast7_tanFrame7, ContinuousLinearEquiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  have hf (a : Fin 7) :
      fderiv ℝ (fun y : E7 ↦ coframe7 y a
          (phi7Fun y (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y)))))
          x.toE7 (cast7 x u) = match a with
        | 0 => -fderiv ℝ (fun y : E7 ↦ coframe7 y 1
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 1 => fderiv ℝ (fun y : E7 ↦ coframe7 y 0
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 2 => -fderiv ℝ (fun y : E7 ↦ coframe7 y 3
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 3 => fderiv ℝ (fun y : E7 ↦ coframe7 y 2
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 4 => -fderiv ℝ (fun y : E7 ↦ coframe7 y 5
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 5 => fderiv ℝ (fun y : E7 ↦ coframe7 y 4
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
            x.toE7 (cast7 x u)
        | 6 => 0 := by
    have heq : (fun y : E7 ↦ coframe7 y a
          (phi7Fun y (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))) =
        match a with
        | 0 => -(fun y : E7 ↦ coframe7 y 1
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
        | 1 => fun y : E7 ↦ coframe7 y 0
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y)))
        | 2 => -(fun y : E7 ↦ coframe7 y 3
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
        | 3 => fun y : E7 ↦ coframe7 y 2
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y)))
        | 4 => -(fun y : E7 ↦ coframe7 y 5
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y))))
        | 5 => fun y : E7 ↦ coframe7 y 4
            (cast7 (Section4Manifold.toE7.symm y) (Y (Section4Manifold.toE7.symm y)))
        | 6 => 0 := by
      funext y
      fin_cases a <;> simp [coframe7_phi7Fun]
    fin_cases a <;> rw [heq] <;> simp [fderiv_neg]
  simp_rw [hf]
  simp only [Fin.sum_univ_seven, phi7Fun, map_add, map_smul, coframe7_frame7, Fin.reduceEq,
    ↓reduceIte]
  module

private theorem fderiv_frame7_apply (a : Fin 7) (x v : E7) :
    fderiv ℝ (fun y ↦ frame7 y a) x v = match a with
      | 0 => (-2 * v 0 * Real.exp (-2 * x 0)) • basis7 0
      | 1 => (2 * v 0 * Real.exp (2 * x 0)) • basis7 1
      | 2 => (-v 3) • basis7 1
      | 3 => v 2 • basis7 1
      | 4 => (-v 5) • basis7 1
      | 5 => v 4 • basis7 1
      | 6 => 0 := by
  fin_cases a <;> dsimp
  · have hlin : HasFDerivAt (fun y : E7 ↦ -2 * y 0) ((-2 : ℝ) • proj7 0) x :=
      (proj7 0).hasFDerivAt.const_smul (-2 : ℝ)
    have hd := ((Real.hasDerivAt_exp (-2 * x 0)).comp_hasFDerivAt x hlin).smul_const (basis7 0)
    change (fderiv ℝ (fun y : E7 ↦ (Real.exp ∘ fun y ↦ -2 * y 0) y • basis7 0) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
    module
  · have hlin : HasFDerivAt (fun y : E7 ↦ 2 * y 0) ((2 : ℝ) • proj7 0) x :=
      (proj7 0).hasFDerivAt.const_smul (2 : ℝ)
    have hd := ((Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x hlin).smul_const (basis7 1)
    change (fderiv ℝ (fun y : E7 ↦ (Real.exp ∘ fun y ↦ 2 * y 0) y • basis7 1) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
    module
  · have hd := (hasFDerivAt_const (basis7 2) x).sub
        ((proj7 3).hasFDerivAt.smul_const (basis7 1))
    change (fderiv ℝ ((fun _ : E7 ↦ basis7 2) - fun y : E7 ↦ proj7 3 y • basis7 1) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
  · have hd := (hasFDerivAt_const (basis7 3) x).add
        ((proj7 2).hasFDerivAt.smul_const (basis7 1))
    change (fderiv ℝ ((fun _ : E7 ↦ basis7 3) + fun y : E7 ↦ proj7 2 y • basis7 1) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
  · have hd := (hasFDerivAt_const (basis7 4) x).sub
        ((proj7 5).hasFDerivAt.smul_const (basis7 1))
    change (fderiv ℝ ((fun _ : E7 ↦ basis7 4) - fun y : E7 ↦ proj7 5 y • basis7 1) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
  · have hd := (hasFDerivAt_const (basis7 5) x).add
        ((proj7 4).hasFDerivAt.smul_const (basis7 1))
    change (fderiv ℝ ((fun _ : E7 ↦ basis7 5) + fun y : E7 ↦ proj7 4 y • basis7 1) x) v = _
    rw [hd.fderiv]
    simp [proj7, ContinuousLinearMap.smulRight_apply]
  · simp [frame7]

private theorem fderiv_frame7_frame7 (x : E7) (a b : Fin 7) :
    fderiv ℝ (fun y ↦ frame7 y b) x (frame7 x a) -
      fderiv ℝ (fun y ↦ frame7 y a) x (frame7 x b) =
      match (a, b) with
      | (0, 1) => (2 : ℝ) • basis7 1 | (1, 0) => (-2 : ℝ) • basis7 1
      | (2, 3) => (2 : ℝ) • basis7 1 | (3, 2) => (-2 : ℝ) • basis7 1
      | (4, 5) => (2 : ℝ) • basis7 1 | (5, 4) => (-2 : ℝ) • basis7 1
      | _ => 0 := by
  have hexp : Real.exp (-(2 * x 0)) * Real.exp (2 * x 0) = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  rw [fderiv_frame7_apply, fderiv_frame7_apply]
  fin_cases a <;> fin_cases b <;>
    simp [frame7, basis7, mul_assoc, hexp, neg_smul, two_smul, sub_eq_add_neg]

private theorem g7Form_phi7Fun_frame7 (x : E7) (a b : Fin 7) :
    g7Form x (phi7Fun x (frame7 x a)) (frame7 x b) =
      match (a, b) with
      | (0, 1) => Real.exp (-2 * x 0) | (1, 0) => -Real.exp (-2 * x 0)
      | (2, 3) => Real.exp (-2 * x 0) | (3, 2) => -Real.exp (-2 * x 0)
      | (4, 5) => Real.exp (-2 * x 0) | (5, 4) => -Real.exp (-2 * x 0)
      | _ => 0 := by
  rw [phi7Fun_frame7]
  fin_cases a <;> fin_cases b <;> simp [g7Form_frame7]

private theorem mlieBracket_frame7 (x : Section4Manifold) (a b : Fin 7) :
    mlieBracket 𝓘(ℝ, E7) (fun y : Section4Manifold ↦ tanFrame7 y a)
        (fun y : Section4Manifold ↦ tanFrame7 y b) x =
      (2 * phiForm s7Structure x (tanFrame7 x a) (tanFrame7 x b)) • tanFrame7 x 1 := by
  apply (cast7 x).injective
  rw [mlieBracket_s4M_eq, map_smul, phiForm_apply, section4_inner_def,
    s7_φ_eq_fun, ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [cast7_tanFrame7, Equiv.apply_symm_apply]
  rw [fderiv_frame7_frame7, g7Form_phi7Fun_frame7]
  have hexp : Real.exp (-(2 * x.toE7 0)) * Real.exp (2 * x.toE7 0) = 1 := by
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _)]
  have hpos :
      (2 * Real.exp (-(2 * x.toE7 0))) • (Real.exp (2 * x.toE7 0) • basis7 1) =
        (2 : ℝ) • basis7 1 := by
    rw [← mul_smul, mul_assoc, hexp, mul_one]
  have hf1 : frame7 x.toE7 1 = Real.exp (2 * x.toE7 0) • basis7 1 := rfl
  rw [hf1]
  fin_cases a <;> fin_cases b <;> simp [hpos, neg_smul]

/-- Linear coordinate function `p(x) = x₀` on `Section4Manifold`. -/
def p7Fn (x : Section4Manifold) : ℝ := x.toE7 0

/-- Smoothness of `p7Fn`. -/
theorem p7Fn_contMDiff : ContMDiff 𝓘(ℝ, Fin 7 → ℝ) 𝓘(ℝ) ∞ p7Fn :=
  (contDiff_proj7_coord 0).contMDiff

private theorem mvfderiv_p7Fn (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    mvfderiv 𝓘(ℝ, E7) p7Fn x v = cast7 x v 0 := by
  rw [mvfderiv_s4M]
  change fderiv ℝ (proj7 0 : E7 →L[ℝ] ℝ) x.toE7 (cast7 x v) = cast7 x v 0
  simp [proj7]

private theorem mgradient_p7Fn (x : Section4Manifold) :
    mgradient 𝓘(ℝ, E7) p7Fn x = tanFrame7 x 0 := by
  symm
  rw [eq_mgradient_iff]
  intro v
  rw [section4_inner_def, cast7_tanFrame7, mvfderiv_p7Fn]
  rw [← sum_coframe7_smul_frame7 x.toE7 (cast7 x v)]
  simp only [map_sum, map_smul, smul_eq_mul, g7Form_frame7]
  simp [Fin.sum_univ_seven, coframe7, proj7, frame7, basis7, Real.exp_neg]

private theorem cosymplecticGradQ_p7Fn (x : Section4Manifold) :
    cosymplecticGradQ s7Structure p7Fn x = tanFrame7 x 1 := by
  rw [cosymplecticGradQ_apply, mgradient_p7Fn, s7_φ_tanFrame7]

private def lc7 :
    CovariantDerivative 𝓘(ℝ, E7) E7 (TangentSpace 𝓘(ℝ, E7) : Section4Manifold → Type _) :=
  d7Conn.addOneForm (-cosymplecticAffineOneForm s7Structure (fun x ↦ tanFrame7 x 0)
    (fun x ↦ tanFrame7 x 1))

private theorem lc7_isLeviCivitaConnection : lc7.IsLeviCivitaConnection := by
  let A := cosymplecticAffineOneForm s7Structure (fun x : Section4Manifold ↦ tanFrame7 x 0)
    (fun x : Section4Manifold ↦ tanFrame7 x 1)
  have htor : lc7.torsion = 0 := by
    ext1 x; ext1 u; ext1 v
    have hbasis (a b : Fin 7) : lc7.torsion x (tanFrame7 x a) (tanFrame7 x b) = 0 := by
      have ha : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
          (T% fun y : Section4Manifold ↦ tanFrame7 y a) x :=
        mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 a).differentiable (by simp) x.toE7)
      have hb : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
          (T% fun y : Section4Manifold ↦ tanFrame7 y b) x :=
        mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 b).differentiable (by simp) x.toE7)
      rw [lc7.torsion_apply ha hb]
      simp only [lc7, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d7Conn_frame7, zero_add, mlieBracket_frame7]
      have hA : -A x (tanFrame7 x b) (tanFrame7 x a) -
            (-A x (tanFrame7 x a) (tanFrame7 x b)) =
          (2 * phiForm s7Structure x (tanFrame7 x a) (tanFrame7 x b)) • tanFrame7 x 1 := by
        simp only [A, cosymplecticAffineOneForm_apply]
        have hhi : horizInner s7Structure x (tanFrame7 x a) (tanFrame7 x b) =
            horizInner s7Structure x (tanFrame7 x b) (tanFrame7 x a) := by
          simp [horizInner_apply, real_inner_comm, mul_comm]
        have hphi : phiForm s7Structure x (tanFrame7 x b) (tanFrame7 x a) =
            -phiForm s7Structure x (tanFrame7 x a) (tanFrame7 x b) := by
          rw [phiForm_apply, phiForm_apply, s7Structure.inner_φ_left, real_inner_comm]
        rw [hhi, hphi]
        module
      change (-A x (tanFrame7 x b) (tanFrame7 x a) -
            (-A x (tanFrame7 x a) (tanFrame7 x b))) -
          (2 * phiForm s7Structure x (tanFrame7 x a) (tanFrame7 x b)) • tanFrame7 x 1 = 0
      rw [hA, sub_self]
    change lc7.torsion x u v = 0
    rw [← sum_coframe7_smul_tanFrame7 x u, ← sum_coframe7_smul_tanFrame7 x v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  have hmet : lc7.IsMetricCompatible := by
    rw [CovariantDerivative.isMetricCompatible_iff_derivMetricTensor_eq_zero]
    ext1 x; ext1 u; ext1 v; ext1 w
    have hbasis (a b c : Fin 7) :
        lc7.derivMetricTensor x (tanFrame7 x a) (tanFrame7 x b) (tanFrame7 x c) = 0 := by
      have ha : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
          (T% fun y : Section4Manifold ↦ tanFrame7 y a) x :=
        mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 a).differentiable (by simp) x.toE7)
      have hb : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
          (T% fun y : Section4Manifold ↦ tanFrame7 y b) x :=
        mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 b).differentiable (by simp) x.toE7)
      rw [lc7.derivMetricTensor_apply x ha hb (X := fun y : Section4Manifold ↦ tanFrame7 y c)]
      simp only [lc7, CovariantDerivative.addOneForm_apply, Pi.neg_apply, neg_apply,
        d7Conn_frame7, zero_add, inner_neg_left, inner_neg_right, sub_neg_eq_add]
      have hinnerA (y₀ x₀ z : TangentSpace 𝓘(ℝ, E7) x) :
          ⟪A x y₀ x₀, z⟫ + ⟪y₀, A x z x₀⟫ =
            2 * ⟪tanFrame7 x 0, x₀⟫ * horizInner s7Structure x y₀ z := by
        rw [show ⟪y₀, A x z x₀⟫ = ⟪A x z x₀, y₀⟫ from real_inner_comm _ _]
        simp only [A, cosymplecticAffineOneForm_apply, inner_sub_left, inner_add_left,
          real_inner_smul_left, horizProj_apply, s7Structure.inner_ξ_left, horizInner_apply,
          phiForm_apply]
        have hphi : ⟪s7Structure.φ x z, y₀⟫ = -⟪s7Structure.φ x y₀, z⟫ := by
          rw [s7Structure.inner_φ_left, real_inner_comm]
        rw [hphi, real_inner_comm z y₀]
        ring
      have hm_eq :
          mvfderiv 𝓘(ℝ, E7) (fun y : Section4Manifold ↦ ⟪tanFrame7 y a, tanFrame7 y b⟫)
            x (tanFrame7 x c) =
          -2 * g7Form x.toE7 (frame7 x.toE7 0) (frame7 x.toE7 c) *
            (g7Form x.toE7 (frame7 x.toE7 a) (frame7 x.toE7 b) -
              coframe7 x.toE7 6 (frame7 x.toE7 a) * coframe7 x.toE7 6 (frame7 x.toE7 b)) := by
        rw [mvfderiv_s4M, cast7_tanFrame7]
        have hfun : (fun y : E7 ↦
              ⟪tanFrame7 (Section4Manifold.toE7.symm y) a,
                tanFrame7 (Section4Manifold.toE7.symm y) b⟫) =
            fun y ↦ if a = b then (if a.val < 6 then Real.exp (-2 * y 0) else 1) else 0 := by
          funext y
          rw [section4_inner_tanFrame7, Equiv.apply_symm_apply]
        rw [hfun]
        simp_rw [g7Form_frame7, coframe7_frame7]
        by_cases hab : a = b
        · subst hab
          by_cases ha6 : a.val < 6
          · have hfn : (fun y : E7 ↦
                  if a = a then (if a.val < 6 then Real.exp (-2 * y 0) else 1) else 0) =
                fun y : E7 ↦ Real.exp (-2 * y 0) := funext fun y ↦ by simp [ha6]
            have ha_ne6 : (6 : Fin 7) ≠ a := by
              intro h; rw [← h] at ha6; exact absurd ha6 (by decide)
            have hlin : HasFDerivAt (fun y : E7 ↦ -2 * y 0) ((-2 : ℝ) • proj7 0) x.toE7 :=
              (proj7 0).hasFDerivAt.const_smul (-2 : ℝ)
            have hd := (Real.hasDerivAt_exp (-2 * x.toE7 0)).comp_hasFDerivAt x.toE7 hlin
            rw [hfn]
            change (fderiv ℝ (Real.exp ∘ fun y : E7 ↦ -2 * y 0) x.toE7) (frame7 x.toE7 c) = _
            rw [hd.fderiv]
            simp only [ha6, ha_ne6, ↓reduceIte, mul_zero, sub_zero]
            fin_cases c
            · simp [proj7, frame7, basis7]
              ring
            all_goals simp [frame7, basis7, proj7]
          · have ha6' : a = 6 := Fin.ext (by omega)
            subst ha6'
            have hfn : (fun y : E7 ↦
                  if (6 : Fin 7) = 6 then
                    (if (6 : Fin 7).val < 6 then Real.exp (-2 * y 0) else 1)
                  else 0) =
                fun _ : E7 ↦ (1 : ℝ) := funext fun y ↦ by simp
            rw [hfn, fderiv_const_apply, zero_apply]
            simp
        · have hfn : (fun y : E7 ↦
                if a = b then (if a.val < 6 then Real.exp (-2 * y 0) else 1) else 0) =
              fun _ : E7 ↦ (0 : ℝ) := funext fun y ↦ by simp [hab]
          rw [hfn, fderiv_const_apply, zero_apply]
          by_cases ha6 : (6 : Fin 7) = a
          · simp [hab, ha6]
          · simp [hab, ha6]
      rw [hm_eq, add_assoc, hinnerA (tanFrame7 x a) (tanFrame7 x c) (tanFrame7 x b),
        section4_inner_tanFrame7, horizInner_apply, section4_inner_tanFrame7,
        s7_η_apply, s7_η_apply, cast7_tanFrame7, cast7_tanFrame7]
      simp_rw [g7Form_frame7, coframe7_frame7]
      ring
    change lc7.derivMetricTensor x u v w = 0
    rw [← sum_coframe7_smul_tanFrame7 x u, ← sum_coframe7_smul_tanFrame7 x v,
      ← sum_coframe7_smul_tanFrame7 x w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, hbasis, smul_zero, Finset.sum_const_zero]
  exact ⟨hmet, htor⟩

private theorem leviCivitaConnection_s7_eq_lc7
    {σ : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x} {x : Section4Manifold}
    (hσ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% σ) x) :
    leviCivitaConnection 𝓘(ℝ, E7) Section4Manifold σ x = lc7 σ x := by
  have hdiff := (isLeviCivitaConnection_leviCivitaConnection (I := 𝓘(ℝ, E7))
    (M := Section4Manifold)).difference_eq_zero lc7_isLeviCivitaConnection
  have h0 := congrArg (fun D ↦ D x (σ x)) hdiff
  rw [CovariantDerivative.difference_apply _ _ hσ, Pi.zero_apply, zero_apply, sub_eq_zero] at h0
  exact h0

/-- The cosymplectic structure `s7Structure` on `Section4Manifold` is cosymplectic. -/
theorem isCosymplectic_s7Structure : s7Structure.IsCosymplectic := by
  rw [AlmostContactMetricStructure.isCosymplectic_iff]
  intro X Y _ hY x
  have hφY : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
      (T% fun y ↦ s7Structure.φ y (Y y)) x :=
    s7Structure.mdifferentiableAt_φ_apply hY x
  have hYd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% Y) x :=
    hY.contMDiffAt.mdifferentiableAt (by simp)
  rw [AlmostContactMetricStructure.covDerivPhi_def,
    leviCivitaConnection_s7_eq_lc7 hφY, leviCivitaConnection_s7_eq_lc7 hYd]
  simp only [lc7, CovariantDerivative.addOneForm_apply, add_apply, Pi.neg_apply, neg_apply,
    map_add, map_neg]
  rw [d7Conn_phi_comm hYd (X x)]
  have hcomm := cosymplecticAffineOneForm_phi_comm s7Structure
    (fun y : Section4Manifold ↦ tanFrame7 y 0) (fun y : Section4Manifold ↦ tanFrame7 y 1)
    x (X x) (Y x)
  have h1 : ∀ v : TangentSpace 𝓘(ℝ, E7) x,
      ⟪tanFrame7 x 0, s7Structure.φ x v⟫ + ⟪tanFrame7 x 1, v⟫ = 0 := fun v ↦ by
    rw [s7Structure.inner_φ_right, s7_φ_tanFrame7]
    dsimp only
    rw [neg_add_cancel]
  have h2 : s7Structure.φ x (tanFrame7 x 0) - tanFrame7 x 1 = 0 := by
    rw [s7_φ_tanFrame7, sub_self]
  have h3 : ∀ v : TangentSpace 𝓘(ℝ, E7) x,
      ⟪tanFrame7 x 1, s7Structure.φ x v⟫ - ⟪tanFrame7 x 0, v⟫ = 0 := fun v ↦ by
    rw [s7Structure.inner_φ_right, s7_φ_tanFrame7]
    dsimp only
    rw [inner_neg_left, neg_neg, sub_self]
  have h4 : tanFrame7 x 0 + s7Structure.φ x (tanFrame7 x 1) = 0 := by
    rw [s7_φ_tanFrame7, add_neg_cancel]
  rw [h1 (Y x), zero_smul, h2, smul_zero, add_zero, h3 (Y x), zero_smul, zero_add, h4, smul_zero,
    add_zero] at hcomm
  have heq : cosymplecticAffineOneForm s7Structure
      (fun y : Section4Manifold ↦ tanFrame7 y 0) (fun y : Section4Manifold ↦ tanFrame7 y 1)
      x (s7Structure.φ x (Y x)) (X x) =
      s7Structure.φ x (cosymplecticAffineOneForm s7Structure
        (fun y : Section4Manifold ↦ tanFrame7 y 0)
        (fun y : Section4Manifold ↦ tanFrame7 y 1) x (Y x) (X x)) := sub_eq_zero.mp hcomm
  rw [heq]
  module

private theorem cosymplecticConformalConnection_s7_eq_d7Conn
    {σ : Π x : Section4Manifold, TangentSpace 𝓘(ℝ, E7) x} {x : Section4Manifold}
    (hσ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent (T% σ) x) :
    cosymplecticConformalConnection s7Structure p7Fn σ x = d7Conn σ x := by
  rw [cosymplecticConformalConnection_def, cosymplecticAffineConnection_def,
    CovariantDerivative.addOneForm_apply, leviCivitaConnection_s7_eq_lc7 hσ]
  have hmgrad : mgradient 𝓘(ℝ, E7) p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 0 :=
    funext mgradient_p7Fn
  have hq : cosymplecticGradQ s7Structure p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 1 :=
    funext cosymplecticGradQ_p7Fn
  rw [hmgrad, hq]
  simp only [lc7, CovariantDerivative.addOneForm_apply, Pi.neg_apply]
  ext1 v
  simp only [add_apply, neg_apply]
  module

/-- The cosymplectic conformal connection `cosymplecticConformalConnection s7Structure p7Fn`
has identically zero curvature tensor. -/
theorem curvatureTensor_cosymplecticConformalConnection_s7_eq_zero :
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection s7Structure
      p7Fn_contMDiff
    ∀ x : Section4Manifold,
      (cosymplecticConformalConnection s7Structure p7Fn).curvatureTensor x = 0 := by
  let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection s7Structure p7Fn_contMDiff
  let _ : ContMDiffCovariantDerivative d7Conn ∞ := contMDiffCovariantDerivative_d7Conn
  intro _ x
  rw [CovariantDerivative.curvatureTensor_congr
    (cov := cosymplecticConformalConnection s7Structure p7Fn) (cov' := d7Conn)
    (fun σ hσ y ↦ cosymplecticConformalConnection_s7_eq_d7Conn
      (hσ.contMDiffAt.mdifferentiableAt (by simp))) x]
  exact curvatureTensor_d7Conn_eq_zero x

end FlatFrameConnectionAndLeviCivita

section CounterexampleTheorem

private theorem lc7_tanFrame7 (b : Fin 7) (x : Section4Manifold) (v : TangentSpace 𝓘(ℝ, E7) x) :
    lc7 (fun y : Section4Manifold ↦ tanFrame7 y b) x v =
      -cosymplecticAffineOneForm s7Structure (fun y ↦ tanFrame7 y 0)
        (fun y ↦ tanFrame7 y 1) x (tanFrame7 x b) v := by
  simp only [lc7, CovariantDerivative.addOneForm_apply, Pi.neg_apply, d7Conn_frame7, zero_add,
    neg_apply]

private theorem eval_p2_zero (a b : Fin 7) :
    conformalP2 s7Structure p7Fn Section4Manifold.origin
        (tanFrame7 Section4Manifold.origin a) (tanFrame7 Section4Manifold.origin b) =
      if a = b then match a with
        | 0 => -(3 / 2 : ℝ) | 1 => -(3 / 2 : ℝ) | 2 => -(1 / 2 : ℝ)
        | 3 => -(1 / 2 : ℝ) | 4 => -(1 / 2 : ℝ) | 5 => -(1 / 2 : ℝ) | 6 => 0
      else 0 := by
  have hm : mgradient 𝓘(ℝ, E7) p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 0 :=
    funext mgradient_p7Fn
  have hq : cosymplecticGradQ s7Structure p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 1 :=
    funext cosymplecticGradQ_p7Fn
  have hd0 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
      (T% fun y : Section4Manifold ↦ tanFrame7 y 0) Section4Manifold.origin :=
    mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 0).differentiable (by simp) _)
  have horig : Section4Manifold.origin.toE7 = 0 := Equiv.apply_symm_apply _ _
  have hin (i j : Fin 7) :
      ⟪tanFrame7 Section4Manifold.origin i, tanFrame7 Section4Manifold.origin j⟫ =
        if i = j then 1 else 0 := by
    rw [section4_inner_tanFrame7, horig]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val < 6 <;> simp [hi]
    · simp [hij]
  rw [conformalP2_def, hessian_def, conformalLambda_apply, hm, hq,
    leviCivitaConnection_s7_eq_lc7 hd0, lc7_tanFrame7]
  simp_rw [cosymplecticAffineOneForm_apply, horizProj_apply, horizInner_apply, phiForm_apply,
    s7_ξ_apply, s7_η_apply, cast7_tanFrame7, coframe7_frame7, s7_φ_tanFrame7]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp only [inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_zero_left, hin, Fin.reduceEq, ↓reduceIte] <;> norm_num

private theorem eval_q2_zero (a b : Fin 7) :
    conformalQ2 s7Structure p7Fn Section4Manifold.origin
        (tanFrame7 Section4Manifold.origin a) (tanFrame7 Section4Manifold.origin b) =
      match (a, b) with
      | (0, 1) => -(3 / 2 : ℝ) | (1, 0) => (3 / 2 : ℝ)
      | (2, 3) => -(1 / 2 : ℝ) | (3, 2) => (1 / 2 : ℝ)
      | (4, 5) => -(1 / 2 : ℝ) | (5, 4) => (1 / 2 : ℝ)
      | _ => 0 := by
  have hm : mgradient 𝓘(ℝ, E7) p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 0 :=
    funext mgradient_p7Fn
  have hq : cosymplecticGradQ s7Structure p7Fn = fun y : Section4Manifold ↦ tanFrame7 y 1 :=
    funext cosymplecticGradQ_p7Fn
  have hd1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7).tangent
      (T% fun y : Section4Manifold ↦ tanFrame7 y 1) Section4Manifold.origin :=
    mdiffAt_s4M_iff.mpr ((contDiff_tanFrame7 1).differentiable (by simp) _)
  have horig : Section4Manifold.origin.toE7 = 0 := Equiv.apply_symm_apply _ _
  have hin (i j : Fin 7) :
      ⟪tanFrame7 Section4Manifold.origin i, tanFrame7 Section4Manifold.origin j⟫ =
        if i = j then 1 else 0 := by
    rw [section4_inner_tanFrame7, horig]
    by_cases hij : i = j
    · subst hij; by_cases hi : i.val < 6 <;> simp [hi]
    · simp [hij]
  rw [conformalQ2_def, conformalLambda_apply, hm, hq,
    leviCivitaConnection_s7_eq_lc7 hd1, lc7_tanFrame7]
  simp_rw [cosymplecticAffineOneForm_apply, horizProj_apply, horizInner_apply, phiForm_apply,
    s7_ξ_apply, s7_η_apply, cast7_tanFrame7, coframe7_frame7, s7_φ_tanFrame7]
  fin_cases a <;> fin_cases b <;> dsimp only <;>
    simp only [inner_neg_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      inner_zero_left, hin, Fin.reduceEq, ↓reduceIte] <;> norm_num

/-- Orthonormal frame basis of `TangentSpace 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold.origin` given by
the standard coordinate vectors at the origin. -/
noncomputable def frame7ZeroBasis :
    OrthonormalBasis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold.origin) :=
  have horth : Orthonormal ℝ (tanFrame7 Section4Manifold.origin) := by
    rw [orthonormal_iff_ite]
    intro a b
    have horig : Section4Manifold.origin.toE7 = 0 := Equiv.apply_symm_apply _ _
    rw [section4_inner_tanFrame7, horig]
    fin_cases a <;> fin_cases b <;> simp
  let bas : Module.Basis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, E7) Section4Manifold.origin) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp)
  have hbas : (bas : Fin 7 → TangentSpace 𝓘(ℝ, E7) Section4Manifold.origin) =
      tanFrame7 Section4Manifold.origin := by
    ext i; simp [bas]
  bas.toOrthonormalBasis (hbas.symm ▸ horth)

private theorem frame7ZeroBasis_apply (a : Fin 7) :
    frame7ZeroBasis a = tanFrame7 Section4Manifold.origin a := by
  dsimp only [frame7ZeroBasis]
  simp

/-- **Section 4 counterexample** (`README.md` `## Formalization Notes`, item 5): on
`Section4Manifold` (`m = 3 > 2`, `dim = 7`) with cosymplectic structure `s7Structure` and
`p(x) = x₀`, all hypotheses of `Theorem 4.1` hold (`s7Structure.IsCosymplectic`,
`IsCosymplecticConformalConnection`, `R^D ≡ 0`, and `cosymplecticBochnerTensor s7Structure 3 ≡ 0`),
while `λ(0) = 1` and `L(0) = 5` refute all `11` Section 4 sign and `(m - 2)` denominator
discrepancies (`line 592`, `eq-ct`, `line 618`, `eq-B`, `eq-BB`, `eq-BBB`, `eq-A`, `eq-AA`,
`line 698`, `eq-LL`, `eq-LLL`). -/
theorem counterexample_section4_errata :
    let S := s7Structure
    let p := p7Fn
    let _ := contMDiffCovariantDerivative_cosymplecticConformalConnection S p7Fn_contMDiff
    let cov := cosymplecticConformalConnection S p
    let x₀ := Section4Manifold.origin
    let e : Fin 7 → TangentSpace 𝓘(ℝ, Fin 7 → ℝ) x₀ :=
      fun i ↦ (tangentSpaceCastModel 𝓘(ℝ, Fin 7 → ℝ) x₀).symm (Pi.single i 1)
    let b := frame7ZeroBasis
    2 < (3 : ℕ) ∧
      Module.finrank ℝ (Fin 7 → ℝ) = 2 * 3 + 1 ∧
      S.IsCosymplectic ∧
      IsCosymplecticConformalConnection S cov ∧
      (∀ x : Section4Manifold, cov.curvatureTensor x = 0) ∧
      (∀ x : Section4Manifold, cosymplecticBochnerTensor S 3 x = 0) ∧
      conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ = 1 ∧
      cosymplecticBochnerScalarL 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold 3 x₀ = 5 ∧
      conformalAlpha S p x₀ (e 0) (e 1) = 4 ∧
      conformalAlpha S p x₀ (e 2) (e 3) = 2 ∧
      conformalBeta S p x₀ (e 0) (e 1) = 2 ∧
      conformalBeta S p x₀ (e 2) (e 3) = 0 ∧
      ((leviCivitaConnection 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold).curvatureTensor x₀
          (e 0) (e 1) (e 0) ≠
        conformalP2 S p x₀ (e 1) (e 0) • horizProj S x₀ (e 0) -
          conformalP2 S p x₀ (e 0) (e 0) • horizProj S x₀ (e 1) +
          horizInner S x₀ (e 1) (e 0) • conformalPOp S p x₀ (e 0) -
          horizInner S x₀ (e 0) (e 0) • conformalPOp S p x₀ (e 1) +
          conformalQ2 S p x₀ (e 1) (e 0) • S.φ x₀ (e 0) -
          conformalQ2 S p x₀ (e 0) (e 0) • S.φ x₀ (e 1) +
          phiForm S x₀ (e 1) (e 0) • conformalQOp S p x₀ (e 0) -
          phiForm S x₀ (e 0) (e 0) • conformalQOp S p x₀ (e 1) +
          conformalAlpha S p x₀ (e 0) (e 1) • S.φ x₀ (e 0) -
          phiForm S x₀ (e 0) (e 1) • conformalBetaOp S p x₀ (e 0)) ∧
      ((leviCivitaConnection 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold).riemannCurvatureTensor x₀
          (e 0) (e 1) (e 0) (e 1) ≠
        horizInner S x₀ (e 0) (e 1) * conformalP2 S p x₀ (e 1) (e 0) -
          horizInner S x₀ (e 1) (e 1) * conformalP2 S p x₀ (e 0) (e 0) +
          conformalP2 S p x₀ (e 0) (e 1) * horizInner S x₀ (e 1) (e 0) -
          conformalP2 S p x₀ (e 1) (e 1) * horizInner S x₀ (e 0) (e 0) +
          phiForm S x₀ (e 0) (e 1) * conformalQ2 S p x₀ (e 1) (e 0) -
          phiForm S x₀ (e 1) (e 1) * conformalQ2 S p x₀ (e 0) (e 0) +
          conformalQ2 S p x₀ (e 0) (e 1) * phiForm S x₀ (e 1) (e 0) -
          conformalQ2 S p x₀ (e 1) (e 1) * phiForm S x₀ (e 0) (e 0) +
          conformalAlpha S p x₀ (e 0) (e 1) * phiForm S x₀ (e 0) (e 1) -
          phiForm S x₀ (e 0) (e 1) * conformalBeta S p x₀ (e 0) (e 1)) ∧
      ((conformalAlpha S p x₀ (e 0) (e 1) + conformalBeta S p x₀ (e 0) (e 1)) *
          phiForm S x₀ (e 2) (e 3) ≠
        (conformalAlpha S p x₀ (e 2) (e 3) + conformalBeta S p x₀ (e 2) (e 3)) *
          phiForm S x₀ (e 0) (e 1)) ∧
      (conformalBeta S p x₀ (e 2) (e 3) ≠
        ((-∑ i, conformalP2 S p x₀ (b i) (b i) +
            2 * conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀) / (3 : ℝ)) *
            phiForm S x₀ (e 2) (e 3) +
          2 * conformalQ2 S p x₀ (e 2) (e 3)) ∧
      (((3 : ℝ) - 2) * conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ +
        ∑ i, conformalP2 S p x₀ (b i) (b i) ≠ 0) ∧
      (conformalBeta S p x₀ (e 0) (e 1) ≠
        conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ * phiForm S x₀ (e 0) (e 1) +
          2 * conformalQ2 S p x₀ (e 0) (e 1)) ∧
      (conformalBeta S p x₀ (S.φ x₀ (e 0)) (e 0) ≠
        -2 * conformalP2 S p x₀ (e 0) (e 0) -
          conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ * horizInner S x₀ (e 0) (e 0)) ∧
      (conformalAlpha S p x₀ (e 0) (S.φ x₀ (e 0)) ≠
        2 * conformalP2 S p x₀ (e 0) (e 0) -
          conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ * horizInner S x₀ (e 0) (e 0)) ∧
      (conformalLambda 𝓘(ℝ, Fin 7 → ℝ) p x₀ ≠
        cosymplecticBochnerScalarL 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold 3 x₀ / ((3 : ℝ) - 2)) ∧
      (conformalAlpha S p x₀ (e 0) (e 1) ≠
        2 * cosymplecticBochnerM S 3 x₀ (e 0) (e 1) +
          (cosymplecticBochnerScalarL 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold 3 x₀ / ((3 : ℝ) - 2)) *
            phiForm S x₀ (e 0) (e 1)) ∧
      (conformalBeta S p x₀ (e 2) (e 3) ≠
        -2 * cosymplecticBochnerM S 3 x₀ (e 2) (e 3) +
          (cosymplecticBochnerScalarL 𝓘(ℝ, Fin 7 → ℝ) Section4Manifold 3 x₀ / ((3 : ℝ) - 2)) *
            phiForm S x₀ (e 2) (e 3)) := by
  intro S p _ cov x₀ e b
  have hcos : S.IsCosymplectic := isCosymplectic_s7Structure
  have hdim : Module.finrank ℝ E7 = 2 * 3 + 1 := by simp [E7]
  have hξp : ∀ y : Section4Manifold, mvfderiv 𝓘(ℝ, E7) p y (S.ξ y) = 0 := fun y ↦ by
    rw [mvfderiv_p7Fn, s7_ξ_apply, cast7_tanFrame7]
    simp [frame7, basis7]
  have hsat :=
    cosymplecticConformalConnection_satisfiesContactConformalConditions hcos p7Fn_contMDiff hξp
  have hR0 : ∀ x : Section4Manifold, cov.curvatureTensor x = 0 :=
    curvatureTensor_cosymplecticConformalConnection_s7_eq_zero
  have hB0 : ∀ x : Section4Manifold, cosymplecticBochnerTensor S 3 x = 0 :=
    theorem_4_1 hcos hdim (by decide) hsat.2 hR0
  have hx0 : x₀.toE7 = 0 := Equiv.apply_symm_apply _ _
  have he_frame (a : Fin 7) : e a = tanFrame7 x₀ a := by
    apply (cast7 x₀).injective
    change cast7 x₀ ((cast7 x₀).symm (Pi.single a 1)) = cast7 x₀ (tanFrame7 x₀ a)
    rw [ContinuousLinearEquiv.apply_symm_apply, cast7_tanFrame7, hx0, frame7_zero]
    rfl
  have hb_frame (a : Fin 7) : b a = tanFrame7 x₀ a := frame7ZeroBasis_apply a
  have hlam : conformalLambda 𝓘(ℝ, E7) p x₀ = 1 := by
    rw [conformalLambda_apply, mgradient_p7Fn, section4_inner_tanFrame7, hx0]
    simp
  have htrP : ∑ i : Fin 7, conformalP2 S p x₀ (b i) (b i) = -5 := by
    simp_rw [hb_frame]
    dsimp only [S, p, x₀]
    simp only [eval_p2_zero, Fin.sum_univ_seven, ↓reduceIte]
    norm_num
  have hL : cosymplecticBochnerScalarL 𝓘(ℝ, E7) Section4Manifold 3 x₀ = 5 := by
    have hlam' := conformalLambda_eq_cosymplecticBochnerScalarL_div hcos hdim (by decide)
      p7Fn_contMDiff hξp (hR0 x₀)
    rw [hlam] at hlam'
    linarith
  have hphi01 : phiForm S x₀ (e 0) (e 1) = 1 := by
    rw [he_frame 0, he_frame 1, phiForm_apply, s7_φ_tanFrame7, section4_inner_tanFrame7, hx0]
    simp
  have hphi23 : phiForm S x₀ (e 2) (e 3) = 1 := by
    rw [he_frame 2, he_frame 3, phiForm_apply, s7_φ_tanFrame7, section4_inner_tanFrame7, hx0]
    simp
  have hhor00 : horizInner S x₀ (e 0) (e 0) = 1 := by
    rw [he_frame 0, horizInner_apply, section4_inner_tanFrame7, s7_η_apply, cast7_tanFrame7, hx0]
    simp [coframe7_frame7]
  have hP00 : conformalP2 S p x₀ (e 0) (e 0) = -(3 / 2 : ℝ) := by
    rw [he_frame 0, eval_p2_zero]; simp
  have hQ01 : conformalQ2 S p x₀ (e 0) (e 1) = -(3 / 2 : ℝ) := by
    rw [he_frame 0, he_frame 1, eval_q2_zero]; simp
  have hQ23 : conformalQ2 S p x₀ (e 2) (e 3) = -(1 / 2 : ℝ) := by
    rw [he_frame 2, he_frame 3, eval_q2_zero]; simp
  have hM01 : cosymplecticBochnerM S 3 x₀ (e 0) (e 1) = 3 / 2 := by
    have h := conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀) (e 0) (e 1)
    linarith
  have hM23 : cosymplecticBochnerM S 3 x₀ (e 2) (e 3) = 1 / 2 := by
    have h := conformalQ2_eq_neg_cosymplecticBochnerM hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀) (e 2) (e 3)
    linarith
  have hα01 : conformalAlpha S p x₀ (e 0) (e 1) = 4 := by
    rw [conformalAlpha_eq_of_curvatureTensor_eq_zero hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀), hM01, hL, hphi01]
    norm_num
  have hα23 : conformalAlpha S p x₀ (e 2) (e 3) = 2 := by
    rw [conformalAlpha_eq_of_curvatureTensor_eq_zero hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀), hM23, hL, hphi23]
    norm_num
  have hβ01 : conformalBeta S p x₀ (e 0) (e 1) = 2 := by
    rw [conformalBeta_eq_of_curvatureTensor_eq_zero hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀), hM01, hL, hphi01]
    norm_num
  have hβ23 : conformalBeta S p x₀ (e 2) (e 3) = 0 := by
    rw [conformalBeta_eq_of_curvatureTensor_eq_zero hcos hdim (by decide) p7Fn_contMDiff hξp
      (hR0 x₀), hM23, hL, hphi23]
    norm_num
  have hline592 :
      (leviCivitaConnection 𝓘(ℝ, E7) Section4Manifold).curvatureTensor x₀ (e 0) (e 1) (e 0) ≠
        conformalP2 S p x₀ (e 1) (e 0) • horizProj S x₀ (e 0) -
          conformalP2 S p x₀ (e 0) (e 0) • horizProj S x₀ (e 1) +
          horizInner S x₀ (e 1) (e 0) • conformalPOp S p x₀ (e 0) -
          horizInner S x₀ (e 0) (e 0) • conformalPOp S p x₀ (e 1) +
          conformalQ2 S p x₀ (e 1) (e 0) • S.φ x₀ (e 0) -
          conformalQ2 S p x₀ (e 0) (e 0) • S.φ x₀ (e 1) +
          phiForm S x₀ (e 1) (e 0) • conformalQOp S p x₀ (e 0) -
          phiForm S x₀ (e 0) (e 0) • conformalQOp S p x₀ (e 1) +
          conformalAlpha S p x₀ (e 0) (e 1) • S.φ x₀ (e 0) -
          phiForm S x₀ (e 0) (e 1) • conformalBetaOp S p x₀ (e 0) := by
    intro hbad
    have htrue := curvatureTensor_cosymplecticConformalConnection hcos p7Fn_contMDiff hξp
      x₀ (e 0) (e 1) (e 0)
    dsimp only at htrue
    rw [show (cosymplecticConformalConnection S p7Fn).curvatureTensor x₀ = 0 from hR0 x₀,
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply] at htrue
    have hdot := congrArg (⟪·, e 1⟫) htrue
    dsimp only [p] at hbad
    rw [hbad] at hdot
    simp only [inner_zero_left, inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_conformalBetaOp_left] at hdot
    rw [hphi01, hβ01] at hdot
    linarith
  have heq_ct :
      (leviCivitaConnection 𝓘(ℝ, E7) Section4Manifold).riemannCurvatureTensor x₀
          (e 0) (e 1) (e 0) (e 1) ≠
        horizInner S x₀ (e 0) (e 1) * conformalP2 S p x₀ (e 1) (e 0) -
          horizInner S x₀ (e 1) (e 1) * conformalP2 S p x₀ (e 0) (e 0) +
          conformalP2 S p x₀ (e 0) (e 1) * horizInner S x₀ (e 1) (e 0) -
          conformalP2 S p x₀ (e 1) (e 1) * horizInner S x₀ (e 0) (e 0) +
          phiForm S x₀ (e 0) (e 1) * conformalQ2 S p x₀ (e 1) (e 0) -
          phiForm S x₀ (e 1) (e 1) * conformalQ2 S p x₀ (e 0) (e 0) +
          conformalQ2 S p x₀ (e 0) (e 1) * phiForm S x₀ (e 1) (e 0) -
          conformalQ2 S p x₀ (e 1) (e 1) * phiForm S x₀ (e 0) (e 0) +
          conformalAlpha S p x₀ (e 0) (e 1) * phiForm S x₀ (e 0) (e 1) -
          phiForm S x₀ (e 0) (e 1) * conformalBeta S p x₀ (e 0) (e 1) := by
    intro hbad
    have htrue := riemannCurvatureTensor_eq_of_curvatureTensor_eq_zero hcos p7Fn_contMDiff hξp
      (hR0 x₀) (e 0) (e 1) (e 0) (e 1)
    rw [htrue, hphi01, hβ01] at hbad
    linarith
  have hβ10 : conformalBeta S p x₀ (S.φ x₀ (e 0)) (e 0) = -2 := by
    have hφ0 : S.φ x₀ (e 0) = e 1 := by
      rw [he_frame 0, he_frame 1, s7_φ_tanFrame7]
    rw [hφ0, conformalBeta_skew, hβ01]
  have hα0φ : conformalAlpha S p x₀ (e 0) (S.φ x₀ (e 0)) = 4 := by
    have hφ0 : S.φ x₀ (e 0) = e 1 := by
      rw [he_frame 0, he_frame 1, s7_φ_tanFrame7]
    rw [hφ0, hα01]
  refine ⟨by decide, hdim, hcos, hsat.2, hR0, hB0, hlam, hL, hα01, hα23, hβ01, hβ23,
    hline592, heq_ct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα01, hβ01, hphi23, hα23, hβ23, hphi01]; norm_num
  · rw [hβ23, htrP, hlam, hphi23, hQ23]; norm_num
  · rw [hlam, htrP]; norm_num
  · rw [hβ01, hlam, hphi01, hQ01]; norm_num
  · rw [hβ10, hP00, hlam, hhor00]; norm_num
  · rw [hα0φ, hP00, hlam, hhor00]; norm_num
  · rw [hlam, hL]; norm_num
  · rw [hα01, hM01, hL, hphi01]; norm_num
  · rw [hβ23, hM23, hL, hphi23]; norm_num

end CounterexampleTheorem

end Papers.arxiv_2105_09231

end
