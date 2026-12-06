module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipen Ganguly, Nirabhra Basu, Arindam
   Bhattacharyya, "Characteristics of almost conformal Ricci solitons on Sasakian manifold",
   arXiv:2104.04801 (v1), https://arxiv.org/abs/2104.04801. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Contact.Sasakian
public import TauCeti.Geometry.Manifold.Riemannian.Coercive
public import TauCeti.Geometry.Manifold.VectorField.LieBracket

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Five-Dimensional Heisenberg Sasakian Model Manifold

Explicit `5`-dimensional left-invariant Sasakian manifold `Heisenberg5` constructed on
`EuclideanSpace ℝ (Fin 5)` with analytic Riemannian metric
`g = dx₀² + dx₁² + (dx₂ / 2 - 2 x₀ dx₁ - 2 x₃ dx₄)² + dx₃² + dx₄²`, left-invariant orthonormal
frame `{e₀, e₁, e₂ = ξ, e₃, e₄}` satisfying `[e₀, e₁] = [e₃, e₄] = 2 ξ`, Levi-Civita connection
coefficients `heisCovCoeff`, Lie bracket structure constants `heisBracketCoeff`, and verification
of the Sasakian condition `isSasakian_heisenberg5Sasakian`.

## Source correspondence
- `main.tex` (`arXiv:2104.04801v1`):
  Section 3 five-dimensional example (lines 399–446, Equations 3.33 / unnumbered displays).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

section Heisenberg5Model

private abbrev E5 := EuclideanSpace ℝ (Fin 5)

/-- Corrected `5`-dimensional Heisenberg Sasakian manifold as a type synonym for
`EuclideanSpace ℝ (Fin 5)` equipped with the left-invariant Sasakian metric
`dx₀² + dx₁² + (dx₂ / 2 - 2 x₀ dx₁ - 2 x₃ dx₄)² + dx₃² + dx₄²`. -/
@[nolint defsWithUnderscore]
def Heisenberg5 : Type := EuclideanSpace ℝ (Fin 5)

/-- Canonical coordinate equivalence identifying `Heisenberg5` with `EuclideanSpace ℝ (Fin 5)`. -/
@[nolint defsWithUnderscore]
def heisenberg5ToE5 : Heisenberg5 ≃ EuclideanSpace ℝ (Fin 5) := Equiv.refl _

@[nolint defsWithUnderscore]
instance : TopologicalSpace Heisenberg5 :=
  inferInstanceAs (TopologicalSpace (EuclideanSpace ℝ (Fin 5)))

instance : T2Space Heisenberg5 :=
  inferInstanceAs (T2Space (EuclideanSpace ℝ (Fin 5)))

@[nolint defsWithUnderscore]
instance : ChartedSpace (EuclideanSpace ℝ (Fin 5)) Heisenberg5 :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 5)) (EuclideanSpace ℝ (Fin 5)))

instance : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ω Heisenberg5 :=
  inferInstanceAs (IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ω (EuclideanSpace ℝ (Fin 5)))

private def heisVec (i : Fin 5) (x : E5) : E5 :=
  match i with
  | 0 => EuclideanSpace.single 0 1
  | 1 => EuclideanSpace.single 1 1 + (4 * x 0) • EuclideanSpace.single 2 1
  | 2 => (2 : ℝ) • EuclideanSpace.single 2 1
  | 3 => EuclideanSpace.single 3 1
  | 4 => EuclideanSpace.single 4 1 + (4 * x 3) • EuclideanSpace.single 2 1

private def heisOmega (i : Fin 5) (x : E5) : E5 →L[ℝ] ℝ :=
  match i with
  | 0 => EuclideanSpace.proj 0
  | 1 => EuclideanSpace.proj 1
  | 2 => (1 / 2 : ℝ) • EuclideanSpace.proj 2 -
      (2 * x 0) • EuclideanSpace.proj 1 - (2 * x 3) • EuclideanSpace.proj 4
  | 3 => EuclideanSpace.proj 3
  | 4 => EuclideanSpace.proj 4

private theorem heisOmega_apply (i : Fin 5) (x v : E5) :
    heisOmega i x v = match i with
      | 0 => v 0
      | 1 => v 1
      | 2 => v 2 / 2 - 2 * x 0 * v 1 - 2 * x 3 * v 4
      | 3 => v 3
      | 4 => v 4 := by
  fin_cases i <;>
    simp only [heisOmega, sub_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]
  ring

private theorem heisOmega_heisVec (i j : Fin 5) (x : E5) :
    heisOmega i x (heisVec j x) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [heisOmega_apply, heisVec] <;> ring

private theorem sum_heisOmega_smul_heisVec (x v : E5) :
    ∑ i : Fin 5, heisOmega i x v • heisVec i x = v := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_five, heisOmega_apply, heisVec]
  ring

private def heisForm (x : E5) : E5 →L[ℝ] E5 →L[ℝ] ℝ :=
  ∑ i : Fin 5, (heisOmega i x).smulRight (heisOmega i x)

private theorem heisForm_apply (x u v : E5) :
    heisForm x u v = u 0 * v 0 + u 1 * v 1 +
      (u 2 / 2 - 2 * x 0 * u 1 - 2 * x 3 * u 4) * (v 2 / 2 - 2 * x 0 * v 1 - 2 * x 3 * v 4) +
      u 3 * v 3 + u 4 * v 4 := by
  simp only [heisForm, Fin.sum_univ_five]
  change (heisOmega 0 x u * heisOmega 0 x v) + (heisOmega 1 x u * heisOmega 1 x v) +
      (heisOmega 2 x u * heisOmega 2 x v) + (heisOmega 3 x u * heisOmega 3 x v) +
      (heisOmega 4 x u * heisOmega 4 x v) = _
  simp only [heisOmega_apply]

private theorem contDiff_heisOmega (i : Fin 5) : ContDiff ℝ ω (heisOmega i) := by
  have hterm (k l : Fin 5) : ContDiff ℝ ω (fun x : E5 ↦
      (2 * x k) • (EuclideanSpace.proj (𝕜 := ℝ) l : E5 →L[ℝ] ℝ)) :=
    (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).smul contDiff_const
  fin_cases i <;>
    first | exact contDiff_const | exact (contDiff_const.sub (hterm 0 1)).sub (hterm 3 4)

private theorem contDiff_heisForm : ContDiff ℝ ω heisForm := by
  change ContDiff ℝ ω (fun x : E5 ↦ ∑ i : Fin 5, (heisOmega i x).smulRight (heisOmega i x))
  exact ContDiff.sum fun i _ ↦ (contDiff_heisOmega i).smulRight (contDiff_heisOmega i)

private theorem isCoercive_heisForm (x : E5) : IsCoercive (heisForm x) := by
  refine ⟨(12 + 48 * x 0 ^ 2 + 48 * x 3 ^ 2)⁻¹, by positivity, fun v ↦ ?_⟩
  rw [mul_assoc, inv_mul_le_iff₀ (by positivity), ← sq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_five, heisForm_apply]
  set θ := v 2 / 2 - 2 * x 0 * v 1 - 2 * x 3 * v 4
  have hv2 : v 2 = 2 * θ + 4 * x 0 * v 1 + 4 * x 3 * v 4 := by simp only [θ]; ring
  have hsq : v 2 ^ 2 ≤ 12 * θ ^ 2 + 48 * (x 0 * v 1) ^ 2 + 48 * (x 3 * v 4) ^ 2 := by
    rw [hv2]
    nlinarith [sq_nonneg (2 * θ - 4 * x 0 * v 1), sq_nonneg (2 * θ - 4 * x 3 * v 4),
      sq_nonneg (4 * x 0 * v 1 - 4 * x 3 * v 4)]
  have hx0 : 0 ≤ 48 * x 0 ^ 2 := by positivity
  have hx3 : 0 ≤ 48 * x 3 ^ 2 := by positivity
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 3), sq_nonneg (v 4), sq_nonneg θ,
    mul_nonneg hx0 (sq_nonneg (v 0)), mul_nonneg hx0 (sq_nonneg θ),
    mul_nonneg hx0 (sq_nonneg (v 3)), mul_nonneg hx0 (sq_nonneg (v 4)),
    mul_nonneg hx3 (sq_nonneg (v 0)), mul_nonneg hx3 (sq_nonneg (v 1)),
    mul_nonneg hx3 (sq_nonneg θ), mul_nonneg hx3 (sq_nonneg (v 3))]

/-- The analytic left-invariant Sasakian Riemannian metric on `Heisenberg5`:
`dx₀² + dx₁² + (dx₂ / 2 - 2 x₀ dx₁ - 2 x₃ dx₄)² + dx₃² + dx₄²`. -/
@[nolint defsWithUnderscore]
def heisenberg5Metric :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ω (EuclideanSpace ℝ (Fin 5))
      (fun p : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :=
  coerciveRiemannianMetric heisForm contDiff_heisForm
    (fun x u v ↦ by rw [heisForm_apply, heisForm_apply]; ring) isCoercive_heisForm

@[nolint defsWithUnderscore]
instance : RiemannianBundle
    (fun p : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :=
  ⟨heisenberg5Metric.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) ω (EuclideanSpace ℝ (Fin 5))
    (fun p : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :=
  Bundle.instIsContMDiffRiemannianBundle heisenberg5Metric

private theorem inner_heisenberg5 (p : Heisenberg5)
    (v w : TangentSpace 𝓘(ℝ, E5) p) :
    inner ℝ v w = heisForm (heisenberg5ToE5 p) (tangentSpaceCastModel 𝓘(ℝ, E5) p v)
      (tangentSpaceCastModel 𝓘(ℝ, E5) p w) :=
  coerciveRiemannianMetric_inner heisForm contDiff_heisForm _ isCoercive_heisForm
    (heisenberg5ToE5 p) v w

/-- The left-invariant orthonormal frame `{e₀, e₁, e₂ = ξ, e₃, e₄}` on `Heisenberg5`. -/
@[nolint defsWithUnderscore]
def heisFrame (i : Fin 5) (p : Heisenberg5) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p :=
  (tangentSpaceCastModel 𝓘(ℝ, E5) p).symm (heisVec i (heisenberg5ToE5 p))

private theorem contDiff_heisVec (i : Fin 5) : ContDiff ℝ ∞ (heisVec i) := by
  have hlin (c : E5) (k : Fin 5) :
      ContDiff ℝ ∞ (fun x : E5 ↦ c + (4 * x k) • EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) :=
    contDiff_const.add ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).smul
      contDiff_const)
  fin_cases i
  · exact contDiff_const
  · exact hlin _ 0
  · exact contDiff_const
  · exact contDiff_const
  · exact hlin _ 3

/-- Each frame vector field `heisFrame i` on `Heisenberg5` is smooth (`C^∞`). -/
theorem contMDiff_heisFrame (i : Fin 5) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)).tangent ∞
      (T% (heisFrame i)) :=
  (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (n := ∞)
    (V := fun p : E5 ↦ (tangentSpaceCastModel 𝓘(ℝ, E5) p).symm (heisVec i p))).2
    (contDiff_heisVec i)

/-- Orthonormality of the left-invariant frame `{e₀, e₁, e₂, e₃, e₄}` on `Heisenberg5`. -/
@[simp]
theorem inner_heisFrame (p : Heisenberg5) (i j : Fin 5) :
    inner ℝ (heisFrame i p) (heisFrame j p) = if i = j then 1 else 0 := by
  rw [inner_heisenberg5]
  have heq : heisForm (heisenberg5ToE5 p) (heisVec i (heisenberg5ToE5 p))
      (heisVec j (heisenberg5ToE5 p)) =
      ∑ k : Fin 5, heisOmega k (heisenberg5ToE5 p) (heisVec i (heisenberg5ToE5 p)) *
        heisOmega k (heisenberg5ToE5 p) (heisVec j (heisenberg5ToE5 p)) := by
    rw [heisForm_apply, Fin.sum_univ_five]; simp only [heisOmega_apply]
  change heisForm (heisenberg5ToE5 p) (heisVec i (heisenberg5ToE5 p))
    (heisVec j (heisenberg5ToE5 p)) = _
  rw [heq]
  simp_rw [heisOmega_heisVec]
  fin_cases i <;> fin_cases j <;> simp

/-- The orthonormal basis of `TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p` formed by
`heisFrame · p`. -/
@[nolint defsWithUnderscore]
def heisBasis (p : Heisenberg5) :
    OrthonormalBasis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :=
  let horth : Orthonormal ℝ (fun i ↦ heisFrame i p) := by
    rw [orthonormal_iff_ite]; intro i j; exact inner_heisFrame p i j
  have hfin : Module.finrank ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) = 5 := by
    change Module.finrank ℝ E5 = 5
    exact finrank_euclideanSpace_fin
  let bas : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) :=
    basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
  have hbas : (bas : Fin 5 → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) p) =
      fun i ↦ heisFrame i p := by
    ext i; simp [bas]
  bas.toOrthonormalBasis (hbas.symm ▸ horth)

/-- Evaluation of `heisBasis p` on index `i : Fin 5`. -/
@[simp]
theorem heisBasis_apply (p : Heisenberg5) (i : Fin 5) :
    heisBasis p i = heisFrame i p := by
  simp [heisBasis]

private theorem heisFrame_decomp (p : Heisenberg5) (v : TangentSpace 𝓘(ℝ, E5) p) :
    v = ∑ i : Fin 5, inner ℝ v (heisFrame i p) • heisFrame i p := by
  conv_lhs => rw [← (heisBasis p).sum_repr' v]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [heisBasis_apply, real_inner_comm]

private def heisPhi (p : Heisenberg5) :
    TangentSpace 𝓘(ℝ, E5) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E5) p where
  toFun v :=
    inner ℝ v (heisFrame 0 p) • heisFrame 1 p -
      inner ℝ v (heisFrame 1 p) • heisFrame 0 p +
    inner ℝ v (heisFrame 3 p) • heisFrame 4 p -
      inner ℝ v (heisFrame 4 p) • heisFrame 3 p
  map_add' u v := by simp only [inner_add_left, add_smul]; abel
  map_smul' c u := by simp only [real_inner_smul_left, RingHom.id_apply]; module

private def heisEta (p : Heisenberg5) : Module.Dual ℝ (TangentSpace 𝓘(ℝ, E5) p) where
  toFun v := inner ℝ v (heisFrame 2 p)
  map_add' u v := inner_add_left u v (heisFrame 2 p)
  map_smul' c u := by simp [real_inner_smul_left]

private theorem heisPhi_frame (p : Heisenberg5) (i : Fin 5) :
    heisPhi p (heisFrame i p) = match i with
      | 0 => heisFrame 1 p
      | 1 => -heisFrame 0 p
      | 2 => 0
      | 3 => heisFrame 4 p
      | 4 => -heisFrame 3 p := by
  fin_cases i <;> simp only [heisPhi, LinearMap.coe_mk, AddHom.coe_mk, inner_heisFrame] <;> simp

private theorem heisEta_frame (p : Heisenberg5) (i : Fin 5) :
    heisEta p (heisFrame i p) = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp only [heisEta, LinearMap.coe_mk, AddHom.coe_mk, inner_heisFrame]

/-- The left-invariant Sasakian almost contact metric structure `(φ, ξ, η, g)` on `Heisenberg5`,
with `ξ = e₂ = 2 ∂₂`, `η = dx₂ / 2 - 2 x₀ dx₁ - 2 x₃ dx₄`, `φ e₀ = e₁`, `φ e₁ = -e₀`, `φ e₂ = 0`,
`φ e₃ = e₄`, `φ e₄ = -e₃`. -/
@[nolint defsWithUnderscore]
def heisenberg5Sasakian :
    AlmostContactMetricStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5 where
  toAlmostContact p :=
    { φ := heisPhi p
      ξ := heisFrame 2 p
      η := heisEta p
      η_ξ := by simp [heisEta_frame]
      φ_apply_φ v := by
        have hLHS : heisPhi p (heisPhi p v) =
            -(inner ℝ v (heisFrame 0 p) • heisFrame 0 p +
              inner ℝ v (heisFrame 1 p) • heisFrame 1 p +
              inner ℝ v (heisFrame 3 p) • heisFrame 3 p +
              inner ℝ v (heisFrame 4 p) • heisFrame 4 p) := by
          change heisPhi p (inner ℝ v (heisFrame 0 p) • heisFrame 1 p -
              inner ℝ v (heisFrame 1 p) • heisFrame 0 p +
            inner ℝ v (heisFrame 3 p) • heisFrame 4 p -
              inner ℝ v (heisFrame 4 p) • heisFrame 3 p) = _
          rw [map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
            heisPhi_frame, heisPhi_frame, heisPhi_frame, heisPhi_frame]
          module
        rw [hLHS, congrArg Neg.neg (heisFrame_decomp p v), Fin.sum_univ_five]
        simp only [heisEta, LinearMap.coe_mk, AddHom.coe_mk]
        module }
  contMDiff_ξ := contMDiff_heisFrame 2
  contMDiff_φ_apply X hX := by
    have hi (i : Fin 5) : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ) ∞
        (fun p : Heisenberg5 ↦ inner ℝ (X p) (heisFrame i p)) :=
      ContMDiff.inner_bundle (IB := 𝓘(ℝ, E5)) (F := E5)
        (E := fun q : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, E5) q) hX (contMDiff_heisFrame i)
    let f0 : Heisenberg5 → ℝ := fun p ↦ inner ℝ (X p) (heisFrame 0 p)
    let f1 : Heisenberg5 → ℝ := fun p ↦ inner ℝ (X p) (heisFrame 1 p)
    let f3 : Heisenberg5 → ℝ := fun p ↦ inner ℝ (X p) (heisFrame 3 p)
    let f4 : Heisenberg5 → ℝ := fun p ↦ inner ℝ (X p) (heisFrame 4 p)
    have hsum : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, E5).tangent ∞
        (T% ((f0 • heisFrame 1 - f1 • heisFrame 0) + (f3 • heisFrame 4 - f4 • heisFrame 3))) :=
      (((hi 0).smul_section (contMDiff_heisFrame 1)).sub_section
        ((hi 1).smul_section (contMDiff_heisFrame 0))).add_section
        (((hi 3).smul_section (contMDiff_heisFrame 4)).sub_section
          ((hi 4).smul_section (contMDiff_heisFrame 3)))
    refine hsum.congr fun p ↦ TotalSpace.ext rfl (heq_of_eq ?_)
    change f0 p • heisFrame 1 p - f1 p • heisFrame 0 p +
        f3 p • heisFrame 4 p - f4 p • heisFrame 3 p =
      (f0 p • heisFrame 1 p - f1 p • heisFrame 0 p) +
        (f3 p • heisFrame 4 p - f4 p • heisFrame 3 p)
    rw [add_sub_assoc]
  inner_φ_φ p u v := by
    have hLHS : inner ℝ (heisPhi p u) (heisPhi p v) =
        inner ℝ u (heisFrame 0 p) * inner ℝ v (heisFrame 0 p) +
        inner ℝ u (heisFrame 1 p) * inner ℝ v (heisFrame 1 p) +
        inner ℝ u (heisFrame 3 p) * inner ℝ v (heisFrame 3 p) +
        inner ℝ u (heisFrame 4 p) * inner ℝ v (heisFrame 4 p) := by
      simp only [heisPhi, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_add_left,
        inner_sub_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        inner_heisFrame, Fin.ext_iff]
      norm_num; ring
    have hRHS : inner ℝ u v =
        ∑ i : Fin 5, inner ℝ u (heisFrame i p) * inner ℝ v (heisFrame i p) := by
      conv_lhs => rw [heisFrame_decomp p u]
      simp_rw [Fin.sum_univ_five, inner_add_left, real_inner_smul_left, real_inner_comm _ v]
    change inner ℝ (heisPhi p u) (heisPhi p v) = inner ℝ u v - heisEta p u * heisEta p v
    rw [hLHS, hRHS, Fin.sum_univ_five]
    simp only [heisEta, LinearMap.coe_mk, AddHom.coe_mk]
    ring

private theorem heisenberg5Sasakian_φ_def (p : Heisenberg5) :
    heisenberg5Sasakian.φ p = heisPhi p := rfl

private theorem heisenberg5Sasakian_ξ_def :
    heisenberg5Sasakian.ξ = heisFrame 2 := rfl

private theorem heisenberg5Sasakian_η_def (p : Heisenberg5) :
    heisenberg5Sasakian.η p = heisEta p := rfl

private theorem differentiableAt_heisForm (x : E5) : DifferentiableAt ℝ heisForm x :=
  contDiff_heisForm.differentiable (by simp) x

private theorem fderiv_heisForm_apply (x u a b : E5) :
    fderiv ℝ heisForm x u a b =
      (-2 * u 0 * a 1 - 2 * u 3 * a 4) * heisOmega 2 x b +
        heisOmega 2 x a * (-2 * u 0 * b 1 - 2 * u 3 * b 4) := by
  have hP : HasFDerivAt (fun y : E5 ↦ heisForm y a b)
      (((-2 * a 1 * heisOmega 2 x b - 2 * b 1 * heisOmega 2 x a) •
          (EuclideanSpace.proj (𝕜 := ℝ) 0 : E5 →L[ℝ] ℝ)) +
        ((-2 * a 4 * heisOmega 2 x b - 2 * b 4 * heisOmega 2 x a) •
          (EuclideanSpace.proj (𝕜 := ℝ) 3 : E5 →L[ℝ] ℝ))) x := by
    have hω (v : E5) : HasFDerivAt (fun y : E5 ↦ heisOmega 2 y v)
        ((-2 * v 1) • (EuclideanSpace.proj (𝕜 := ℝ) 0 : E5 →L[ℝ] ℝ) +
          (-2 * v 4) • (EuclideanSpace.proj (𝕜 := ℝ) 3 : E5 →L[ℝ] ℝ)) x := by
      have h0 := ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x)).const_mul (2 * v 1)
      have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) 3).hasFDerivAt (x := x)).const_mul (2 * v 4)
      convert ((hasFDerivAt_const (v 2 / 2) x).sub h0).sub h3 using 1
      · funext y; simp only [Pi.sub_apply, heisOmega_apply, EuclideanSpace.coe_proj]; ring
      · ext w; simp [smul_eq_mul]; ring
    convert ((hω a).mul (hω b)).const_add (a 0 * b 0 + a 1 * b 1 + a 3 * b 3 + a 4 * b 4) using 1
    · funext y; rw [heisForm_apply]; simp only [Pi.mul_apply, heisOmega_apply]; ring
    · ext w; simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]; ring
  have h := TauCeti.fderiv_bilin_apply (differentiableAt_heisForm x)
    (differentiableAt_const a) (differentiableAt_const b) u
  simp only [fderiv_const_apply, map_zero, zero_apply, add_zero, hP.fderiv] at h
  rw [← h]
  simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]; ring

private def heisChristoffel (x u v : E5) : E5 :=
  let θu := heisOmega 2 x u
  let θv := heisOmega 2 x v
  let g0 := u 1 * θv + v 1 * θu
  let g1 := -(u 0 * θv + v 0 * θu)
  let g3 := u 4 * θv + v 4 * θu
  let g4 := -(u 3 * θv + v 3 * θu)
  let θg := -(u 0 * v 1 + v 0 * u 1 + u 3 * v 4 + v 3 * u 4)
  WithLp.toLp 2 ![g0, g1, 2 * θg + 4 * x 0 * g1 + 4 * x 3 * g4, g3, g4]

private theorem two_mul_heisForm_heisChristoffel (x u v w : E5) :
    2 * heisForm x (heisChristoffel x u v) w =
      fderiv ℝ heisForm x u v w + fderiv ℝ heisForm x v w u - fderiv ℝ heisForm x w u v := by
  rw [heisForm_apply, fderiv_heisForm_apply, fderiv_heisForm_apply, fderiv_heisForm_apply]
  simp only [heisChristoffel, heisOmega_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem leviCivitaConnection_heis_eq_fderiv_add (p : Heisenberg5)
    (V : Π q : Heisenberg5, TangentSpace 𝓘(ℝ, E5) q)
    (hV : DifferentiableAt ℝ
      (fun y : E5 ↦ tangentSpaceCastModel 𝓘(ℝ, E5) y (V (heisenberg5ToE5.symm y)))
      (heisenberg5ToE5 p))
    (u : E5) :
    tangentSpaceCastModel 𝓘(ℝ, E5) p
        (leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5 V p
          ((tangentSpaceCastModel 𝓘(ℝ, E5) p).symm u)) =
      fderiv ℝ (fun y : E5 ↦ tangentSpaceCastModel 𝓘(ℝ, E5) y (V (heisenberg5ToE5.symm y)))
          (heisenberg5ToE5 p) u +
        heisChristoffel (heisenberg5ToE5 p) u (tangentSpaceCastModel 𝓘(ℝ, E5) p (V p)) := by
  let _ : RiemannianBundle (fun x : E5 ↦ TangentSpace 𝓘(ℝ, E5) x) :=
    inferInstanceAs (RiemannianBundle (fun q : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, E5) q))
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E5) 1 E5 (fun x : E5 ↦ TangentSpace 𝓘(ℝ, E5) x) :=
    inferInstanceAs (IsContMDiffRiemannianBundle 𝓘(ℝ, E5) 1 E5
      (fun q : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, E5) q))
  have hg (y : E5) (a b : TangentSpace 𝓘(ℝ, E5) y) : inner ℝ a b =
      heisForm y (tangentSpaceCastModel 𝓘(ℝ, E5) y a)
        (tangentSpaceCastModel 𝓘(ℝ, E5) y b) :=
    inner_heisenberg5 (heisenberg5ToE5.symm y) a b
  exact TauCeti.Manifold.leviCivitaConnection_model_space_eq_fderiv_add
    (F := E5) (g := heisForm) (x := heisenberg5ToE5 p) (V := V) hg
    hV u
    (heisChristoffel (heisenberg5ToE5 p) u (tangentSpaceCastModel 𝓘(ℝ, E5) p (V p)))
    (two_mul_heisForm_heisChristoffel (heisenberg5ToE5 p) u _)

private def heisDeltaInt (a b : Fin 5) : ℤ :=
  if a = b then 1 else 0

/-- Integer Levi-Civita connection coefficients `Γ_{ij}^k` of `Heisenberg5` in `heisFrame`. -/
@[expose, nolint defsWithUnderscore]
def heisCovInt (i j k : Fin 5) : ℤ :=
  match i, j, k with
  | 0, 1, 2 => 1
  | 1, 0, 2 => -1
  | 0, 2, 1 => -1
  | 2, 0, 1 => -1
  | 1, 2, 0 => 1
  | 2, 1, 0 => 1
  | 3, 4, 2 => 1
  | 4, 3, 2 => -1
  | 3, 2, 4 => -1
  | 2, 3, 4 => -1
  | 4, 2, 3 => 1
  | 2, 4, 3 => 1
  | _, _, _ => 0

/-- Real Levi-Civita connection coefficients `Γ_{ij}^k` of `Heisenberg5` in `heisFrame`. -/
@[nolint defsWithUnderscore]
def heisCovCoeff (i j k : Fin 5) : ℝ :=
  (heisCovInt i j k : ℝ)

/-- Unfolding lemma for `heisCovCoeff`. -/
theorem heisCovCoeff_def (i j k : Fin 5) :
    heisCovCoeff i j k = (heisCovInt i j k : ℝ) := by
  rw [heisCovCoeff]

/-- Integer Lie bracket structure constants `c_{ij}^k` of `heisFrame` on `Heisenberg5`. -/
@[expose, nolint defsWithUnderscore]
def heisBracketInt (i j k : Fin 5) : ℤ :=
  match i, j, k with
  | 0, 1, 2 => 2
  | 1, 0, 2 => -2
  | 3, 4, 2 => 2
  | 4, 3, 2 => -2
  | _, _, _ => 0

/-- Real Lie bracket structure constants `c_{ij}^k` of `heisFrame` on `Heisenberg5`. -/
@[nolint defsWithUnderscore]
def heisBracketCoeff (i j k : Fin 5) : ℝ :=
  (heisBracketInt i j k : ℝ)

/-- Unfolding lemma for `heisBracketCoeff`. -/
theorem heisBracketCoeff_def (i j k : Fin 5) :
    heisBracketCoeff i j k = (heisBracketInt i j k : ℝ) := by
  rw [heisBracketCoeff]

private def heisPhiInt (j m : Fin 5) : ℤ :=
  match j, m with
  | 0, 1 => 1
  | 1, 0 => -1
  | 3, 4 => 1
  | 4, 3 => -1
  | _, _ => 0

private theorem heisCovInt_sub_eq_bracketInt :
    ∀ i j k : Fin 5, heisCovInt i j k - heisCovInt j i k = heisBracketInt i j k := by
  decide

private theorem heisCovDerivPhi_int :
    ∀ i j m : Fin 5,
      (∑ r : Fin 5, heisPhiInt j r * heisCovInt i r m) -
        (∑ k : Fin 5, heisCovInt i j k * heisPhiInt k m) =
        heisDeltaInt i j * heisDeltaInt m 2 - heisDeltaInt j 2 * heisDeltaInt i m := by
  decide

private theorem heisOmega_fderiv_add_heisChristoffel_int :
    ∀ i j m : Fin 5,
      (if m = 2 then
        (if j = 1 then 2 * heisDeltaInt i 0 else if j = 4 then 2 * heisDeltaInt i 3 else 0)
        else 0) +
      (match m with
        | 0 => heisDeltaInt i 1 * heisDeltaInt 2 j + heisDeltaInt j 1 * heisDeltaInt 2 i
        | 1 => -(heisDeltaInt i 0 * heisDeltaInt 2 j + heisDeltaInt j 0 * heisDeltaInt 2 i)
        | 2 => -(heisDeltaInt i 0 * heisDeltaInt j 1 + heisDeltaInt j 0 * heisDeltaInt i 1 +
                 heisDeltaInt i 3 * heisDeltaInt j 4 + heisDeltaInt j 3 * heisDeltaInt i 4)
        | 3 => heisDeltaInt i 4 * heisDeltaInt 2 j + heisDeltaInt j 4 * heisDeltaInt 2 i
        | 4 => -(heisDeltaInt i 3 * heisDeltaInt 2 j + heisDeltaInt j 3 * heisDeltaInt 2 i)) =
        heisCovInt i j m := by
  decide

private theorem fderiv_heisVec_apply (j : Fin 5) (x u : E5) :
    fderiv ℝ (heisVec j) x u = match j with
      | 0 => 0
      | 1 => (4 * u 0) • EuclideanSpace.single 2 1
      | 2 => 0
      | 3 => 0
      | 4 => (4 * u 3) • EuclideanSpace.single 2 1 := by
  have hlin (c : E5) (k0 : Fin 5) :
      fderiv ℝ (fun y : E5 ↦ c + (4 * y k0) • EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) x u =
        (4 * u k0) • EuclideanSpace.single 2 1 := by
    have hp : HasFDerivAt
        (fun y : E5 ↦ c + (4 * y k0) • EuclideanSpace.single (2 : Fin 5) (1 : ℝ))
        ((4 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) k0).smulRight
          (EuclideanSpace.single (2 : Fin 5) (1 : ℝ)))) x := by
      convert (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5) k0).hasFDerivAt.const_mul
        (4 : ℝ)).smul_const (EuclideanSpace.single (2 : Fin 5) (1 : ℝ))).const_add c using 1
      · funext y; simp [mul_smul]
      · ext w k; simp [smul_eq_mul]
    rw [hp.fderiv]; ext k; simp [smul_eq_mul]
  fin_cases j <;> dsimp only
  · change fderiv ℝ (fun _ : E5 ↦ EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) x u = 0
    rw [fderiv_const_apply, zero_apply]
  · exact hlin _ 0
  · change fderiv ℝ (fun _ : E5 ↦ (2 : ℝ) • EuclideanSpace.single (2 : Fin 5) (1 : ℝ)) x u = 0
    rw [fderiv_const_apply, zero_apply]
  · change fderiv ℝ (fun _ : E5 ↦ EuclideanSpace.single (3 : Fin 5) (1 : ℝ)) x u = 0
    rw [fderiv_const_apply, zero_apply]
  · exact hlin _ 3

private theorem heisVec_apply_of_ne_two (i k : Fin 5) (hk : k ≠ 2) (x : E5) :
    heisVec i x k = (heisDeltaInt i k : ℝ) := by
  fin_cases i <;> fin_cases k <;> first | exact absurd rfl hk | simp [heisVec, heisDeltaInt]

private theorem heisOmega_heisVec_two (i : Fin 5) (x : E5) :
    heisOmega 2 x (heisVec i x) = (heisDeltaInt 2 i : ℝ) := by
  rw [heisOmega_heisVec]; fin_cases i <;> simp [heisDeltaInt]

private theorem heisOmega_heisChristoffel (m : Fin 5) (x u v : E5) :
    heisOmega m x (heisChristoffel x u v) = match m with
      | 0 => u 1 * heisOmega 2 x v + v 1 * heisOmega 2 x u
      | 1 => -(u 0 * heisOmega 2 x v + v 0 * heisOmega 2 x u)
      | 2 => -(u 0 * v 1 + v 0 * u 1 + u 3 * v 4 + v 3 * u 4)
      | 3 => u 4 * heisOmega 2 x v + v 4 * heisOmega 2 x u
      | 4 => -(u 3 * heisOmega 2 x v + v 3 * heisOmega 2 x u) := by
  fin_cases m <;>
    simp only [heisOmega_apply, heisChristoffel, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem heisOmega_fderiv_heisVec (m j : Fin 5) (x u : E5) :
    heisOmega m x (fderiv ℝ (heisVec j) x u) =
      if m = 2 then (if j = 1 then 2 * u 0 else if j = 4 then 2 * u 3 else 0) else 0 := by
  rw [fderiv_heisVec_apply]
  fin_cases m <;> fin_cases j <;> simp [heisOmega_apply] <;> ring

private theorem heisOmega_fderiv_add_heisChristoffel (i j m : Fin 5) (x : E5) :
    heisOmega m x (fderiv ℝ (heisVec j) x (heisVec i x) +
        heisChristoffel x (heisVec i x) (heisVec j x)) =
      heisCovCoeff i j m := by
  rw [map_add, heisOmega_fderiv_heisVec, heisOmega_heisChristoffel,
    heisVec_apply_of_ne_two _ 0 (by decide), heisVec_apply_of_ne_two _ 1 (by decide),
    heisVec_apply_of_ne_two _ 3 (by decide), heisVec_apply_of_ne_two _ 4 (by decide),
    heisVec_apply_of_ne_two _ 0 (by decide), heisVec_apply_of_ne_two _ 1 (by decide),
    heisVec_apply_of_ne_two _ 3 (by decide), heisVec_apply_of_ne_two _ 4 (by decide),
    heisOmega_heisVec_two, heisOmega_heisVec_two, heisCovCoeff]
  fin_cases m <;> dsimp only <;>
    exact_mod_cast heisOmega_fderiv_add_heisChristoffel_int i j _

/-- Levi-Civita covariant derivative `∇_{e_i} e_j` of the orthonormal frame on `Heisenberg5`. -/
theorem leviCivitaConnection_heisFrame (i j : Fin 5) (p : Heisenberg5) :
    leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) Heisenberg5 (heisFrame j) p
        (heisFrame i p) =
      ∑ k : Fin 5, heisCovCoeff i j k • heisFrame k p := by
  apply (tangentSpaceCastModel 𝓘(ℝ, E5) p).injective
  have hcast : ∀ m : Fin 5,
      tangentSpaceCastModel 𝓘(ℝ, E5) p (heisFrame m p) = heisVec m (heisenberg5ToE5 p) :=
    fun _ ↦ ContinuousLinearEquiv.apply_symm_apply _ _
  have hV_eq :
      (fun y : E5 ↦ tangentSpaceCastModel 𝓘(ℝ, E5) y (heisFrame j (heisenberg5ToE5.symm y))) =
      heisVec j := funext fun y ↦ ContinuousLinearEquiv.apply_symm_apply _ _
  have h1 := leviCivitaConnection_heis_eq_fderiv_add p (heisFrame j)
    (by rw [hV_eq]; exact (contDiff_heisVec j).differentiable (by simp) (heisenberg5ToE5 p))
    (heisVec i (heisenberg5ToE5 p))
  change tangentSpaceCastModel 𝓘(ℝ, E5) p
      (leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5 (heisFrame j) p
        ((tangentSpaceCastModel 𝓘(ℝ, E5) p).symm (heisVec i (heisenberg5ToE5 p)))) = _
  rw [h1, hV_eq, hcast]
  conv_lhs =>
    rw [← sum_heisOmega_smul_heisVec (heisenberg5ToE5 p)
      (fderiv ℝ (heisVec j) (heisenberg5ToE5 p) (heisVec i (heisenberg5ToE5 p)) +
        heisChristoffel (heisenberg5ToE5 p) (heisVec i (heisenberg5ToE5 p))
          (heisVec j (heisenberg5ToE5 p)))]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [map_smul, hcast, heisOmega_fderiv_add_heisChristoffel]

/-- Lie bracket `[e_i, e_j]` of the left-invariant orthonormal frame on `Heisenberg5`. -/
theorem mlieBracket_heisFrame (i j : Fin 5) (p : Heisenberg5) :
    mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin 5)) (heisFrame i) (heisFrame j) p =
      ∑ k : Fin 5, heisBracketCoeff i j k • heisFrame k p := by
  have ht := (isTorsionFree_iff_torsion_eq_zero
    (leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5)).2
    (torsion_leviCivitaConnection_eq_zero (I := 𝓘(ℝ, E5)) (M := Heisenberg5))
  have htf := (isTorsionFree_iff (leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5)).mp ht
    ((contMDiff_heisFrame i).mdifferentiable (by simp) p)
    ((contMDiff_heisFrame j).mdifferentiable (by simp) p)
  rw [← htf, leviCivitaConnection_heisFrame, leviCivitaConnection_heisFrame,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← sub_smul]
  congr 1
  simp only [heisCovCoeff, heisBracketCoeff]
  exact_mod_cast heisCovInt_sub_eq_bracketInt i j k

private theorem heisPhi_heisFrame_sum (j : Fin 5) (p : Heisenberg5) :
    heisPhi p (heisFrame j p) = ∑ m : Fin 5, (heisPhiInt j m : ℝ) • heisFrame m p := by
  fin_cases j <;> simp [heisPhi_frame, Fin.sum_univ_five, heisPhiInt]

private def heisPhiFrameSec (j : Fin 5) (q : Heisenberg5) :
    TangentSpace 𝓘(ℝ, E5) q :=
  match j with
  | 0 => heisFrame 1 q
  | 1 => -heisFrame 0 q
  | 2 => 0
  | 3 => heisFrame 4 q
  | 4 => -heisFrame 3 q

private theorem heisPhi_heisFrame_eq (j : Fin 5) :
    (fun q ↦ heisenberg5Sasakian.φ q (heisFrame j q)) = heisPhiFrameSec j := by
  fin_cases j <;> funext q <;> exact heisPhi_frame q _

private theorem sum_heisPhiInt_mul :
    ∀ i j m : Fin 5,
      (∑ r : Fin 5, heisPhiInt j r * heisCovInt i r m) = match j with
        | 0 => heisCovInt i 1 m
        | 1 => -heisCovInt i 0 m
        | 2 => 0
        | 3 => heisCovInt i 4 m
        | 4 => -heisCovInt i 3 m := by
  decide

private theorem cov_heisPhiFrameSec (i j : Fin 5) (p : Heisenberg5) :
    leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5 (heisPhiFrameSec j) p (heisFrame i p) =
      ∑ m : Fin 5, ((∑ r : Fin 5, heisPhiInt j r * heisCovInt i r m : ℤ) : ℝ) •
        heisFrame m p := by
  have hcov := (leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5).isCovariantDerivativeOn (s := Set.univ)
  have hneg (r : Fin 5) :
      leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5 (-heisFrame r) p (heisFrame i p) =
        ∑ m : Fin 5, ((-heisCovInt i r m : ℤ) : ℝ) • heisFrame m p := by
    rw [hcov.neg ((contMDiff_heisFrame r).mdifferentiable (by simp) p) (Set.mem_univ p),
      neg_apply, leviCivitaConnection_heisFrame, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [heisCovCoeff]
  simp_rw [sum_heisPhiInt_mul]
  fin_cases j
  · exact leviCivitaConnection_heisFrame i 1 p
  · exact hneg 0
  · change leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5 0 p (heisFrame i p) = _
    rw [(leviCivitaConnection 𝓘(ℝ, E5) Heisenberg5).zero, Pi.zero_apply, zero_apply]; simp
  · exact leviCivitaConnection_heisFrame i 4 p
  · exact hneg 3

private theorem heis_covDerivPhi_frame (i j : Fin 5) (p : Heisenberg5) :
    heisenberg5Sasakian.covDerivPhi (heisFrame i) (heisFrame j) p =
      inner ℝ (heisFrame i p) (heisFrame j p) • heisenberg5Sasakian.ξ p -
        heisenberg5Sasakian.η p (heisFrame j p) • heisFrame i p := by
  rw [AlmostContactMetricStructure.covDerivPhi_def, heisPhi_heisFrame_eq j,
    cov_heisPhiFrameSec, heisenberg5Sasakian_φ_def, heisenberg5Sasakian_η_def,
    heisenberg5Sasakian_ξ_def, leviCivitaConnection_heisFrame, map_sum]
  simp_rw [map_smul, heisPhi_heisFrame_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hLHS : ∑ m : Fin 5, ((∑ r : Fin 5, heisPhiInt j r * heisCovInt i r m : ℤ) : ℝ) •
        heisFrame m p -
      ∑ m : Fin 5, ∑ k : Fin 5, (heisCovCoeff i j k * (heisPhiInt k m : ℝ)) • heisFrame m p =
      ∑ m : Fin 5, ((heisDeltaInt i j * heisDeltaInt m 2 -
        heisDeltaInt j 2 * heisDeltaInt i m : ℤ) : ℝ) • heisFrame m p := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_smul, ← sub_smul]
    congr 1
    simp only [heisCovCoeff]
    exact_mod_cast heisCovDerivPhi_int i j m
  rw [hLHS, inner_heisFrame, heisEta_frame]
  have hξ : heisFrame 2 p = ∑ m : Fin 5, (heisDeltaInt m 2 : ℝ) • heisFrame m p := by
    simp [heisDeltaInt]
  have hei : heisFrame i p = ∑ m : Fin 5, (heisDeltaInt i m : ℝ) • heisFrame m p := by
    fin_cases i <;> simp [heisDeltaInt]
  conv_rhs => arg 1; arg 2; rw [hξ]
  conv_rhs => arg 2; arg 2; rw [hei]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  have hd (a b : Fin 5) : (if a = b then (1 : ℝ) else 0) = (heisDeltaInt a b : ℝ) := by
    by_cases h : a = b <;> simp [heisDeltaInt, h]
  rw [hd i j, hd j 2]; push_cast; rfl

/-- The `5`-dimensional manifold `Heisenberg5` with `heisenberg5Sasakian` is a Sasakian
manifold. -/
theorem isSasakian_heisenberg5Sasakian : heisenberg5Sasakian.IsSasakian := by
  rw [AlmostContactMetricStructure.isSasakian_iff_covDerivPhi]
  intro X Y _ hY p
  let f : Fin 5 → Heisenberg5 → ℝ := fun j q ↦ inner ℝ (Y q) (heisFrame j q)
  have hf (j : Fin 5) : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ) ∞ (f j) :=
    ContMDiff.inner_bundle (IB := 𝓘(ℝ, E5)) (F := E5)
      (E := fun q : Heisenberg5 ↦ TangentSpace 𝓘(ℝ, E5) q) hY (contMDiff_heisFrame j)
  have hf_md (j : Fin 5) : ContMDiff 𝓘(ℝ, E5) 𝓘(ℝ, E5).tangent ∞ (T% (f j • heisFrame j)) :=
    (hf j).smul_section (contMDiff_heisFrame j)
  have hY_eq : Y = f 0 • heisFrame 0 + (f 1 • heisFrame 1 + (f 2 • heisFrame 2 +
      (f 3 • heisFrame 3 + f 4 • heisFrame 4))) := by
    funext q; rw [heisFrame_decomp q (Y q), Fin.sum_univ_five]; simp only [Pi.add_apply, f]; abel
  let c : Fin 5 → ℝ := fun i ↦ inner ℝ (X p) (heisFrame i p)
  have hXp : X p = ∑ i : Fin 5, c i • heisFrame i p := heisFrame_decomp p (X p)
  have hcov_left : ∀ Z : Π q : Heisenberg5, TangentSpace 𝓘(ℝ, E5) q,
      heisenberg5Sasakian.covDerivPhi X Z p =
        ∑ i : Fin 5, c i • heisenberg5Sasakian.covDerivPhi (heisFrame i) Z p := by
    intro Z
    rw [AlmostContactMetricStructure.covDerivPhi_def, hXp, map_sum, map_sum, map_sum]
    simp only [map_smul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← smul_sub, AlmostContactMetricStructure.covDerivPhi_def]
  have hcov_right (i : Fin 5) :
      heisenberg5Sasakian.covDerivPhi (heisFrame i) Y p =
        ∑ j : Fin 5, f j p • heisenberg5Sasakian.covDerivPhi (heisFrame i) (heisFrame j) p := by
    rw [hY_eq,
      heisenberg5Sasakian.covDerivPhi_add_right _ (hf_md 0)
        ((hf_md 1).add_section ((hf_md 2).add_section ((hf_md 3).add_section (hf_md 4)))) p,
      heisenberg5Sasakian.covDerivPhi_add_right _ (hf_md 1)
        ((hf_md 2).add_section ((hf_md 3).add_section (hf_md 4))) p,
      heisenberg5Sasakian.covDerivPhi_add_right _ (hf_md 2)
        ((hf_md 3).add_section (hf_md 4)) p,
      heisenberg5Sasakian.covDerivPhi_add_right _ (hf_md 3) (hf_md 4) p,
      heisenberg5Sasakian.covDerivPhi_smul_right _ (hf 0) (contMDiff_heisFrame 0) p,
      heisenberg5Sasakian.covDerivPhi_smul_right _ (hf 1) (contMDiff_heisFrame 1) p,
      heisenberg5Sasakian.covDerivPhi_smul_right _ (hf 2) (contMDiff_heisFrame 2) p,
      heisenberg5Sasakian.covDerivPhi_smul_right _ (hf 3) (contMDiff_heisFrame 3) p,
      heisenberg5Sasakian.covDerivPhi_smul_right _ (hf 4) (contMDiff_heisFrame 4) p,
      Fin.sum_univ_five]
    abel
  rw [hcov_left Y]
  simp_rw [hcov_right, heis_covDerivPhi_frame]
  have hR1 : inner ℝ (X p) (Y p) =
      inner ℝ (∑ i : Fin 5, c i • heisFrame i p) (∑ j : Fin 5, f j p • heisFrame j p) := by
    rw [← hXp, ← heisFrame_decomp p (Y p)]
  have hR2 : heisenberg5Sasakian.η p (Y p) • X p =
      heisenberg5Sasakian.η p (∑ j : Fin 5, f j p • heisFrame j p) •
        (∑ i : Fin 5, c i • heisFrame i p) := by
    rw [← hXp, ← heisFrame_decomp p (Y p)]
  rw [hR1, hR2]
  simp_rw [Fin.sum_univ_five]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    map_add, map_smul, smul_add, smul_sub, smul_smul]
  module

end Heisenberg5Model

end Papers.arxiv_2104_04801
