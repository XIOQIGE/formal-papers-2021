module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eftekhar Asgharzadeh, Morteza Faghfouri,
   "$\eta-$Ricci solitons on contact pseudo-metric manifolds", arXiv:2103.05052 (v1),
   https://arxiv.org/abs/2103.05052. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_05052.Defs
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.SecondCovariantDerivative

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Pseudo-Riemannian Yano Lie-Derivative Calculus

Yano's Lie-derivative commutation calculus for the Levi-Civita connection `∇` of a smooth
nondegenerate pseudo-Riemannian metric `g`, together with Lie derivatives of the Ricci operator `Q`,
scalar curvature `r`, and `2 dη`.

## Main declarations

- `lieDerivConnTensor`, `covDerivLieDerivConn`, `lieDerivCurvature`, `lieDerivRicci`.
- `derivBilinearTensor_lieDerivMetric`, `two_mul_apply_lieDerivConnTensor`,
  `lieDerivCurvature_eq_sub_covDerivLieDerivConn`, `lieDerivRicci_eq_sum_lieDerivCurvature`.
- `contMDiff_ricciOp_apply`, `lieDerivRicci_eq_apply_covDerivRicciOp`,
  `mvfderiv_scalarCurvature_eq`, `lieDeriv_twoDEta_eq_twoD_lieDerivEta`.

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Sections 2–3 (Yano Lie-derivative formulas, eq. (23)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

private theorem mdifferentiableAt_lieDerivMetric_apply {V σ τ : Π x : M, TangentSpace I x} {x : M}
    (hV : CMDiff ∞ (T% V)) (hσ : MDiffAt (T% σ) x) (hτ : MDiffAt (T% τ) x) :
    MDiffAt (fun y ↦ g.lieDerivMetric g.leviCivitaConnection V y (σ y) (τ y)) x := by
  set cov := g.leviCivitaConnection
  have hVd := (((inferInstance : ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
    hV.contMDiffOn).contMDiffAt Filter.univ_mem).mdifferentiableAt (x := x) (by simp)
  rw [show (fun y ↦ g.lieDerivMetric cov V y (σ y) (τ y)) =
      (fun y ↦ g y (cov V y (σ y)) (τ y)) + fun y ↦ g y (σ y) (cov V y (τ y)) from
        funext fun y ↦ g.lieDerivMetric_apply cov V y (σ y) (τ y)]
  exact (g.mdifferentiableAt_apply (hVd.clm_bundle_apply hσ) hτ).add
    (g.mdifferentiableAt_apply hσ (hVd.clm_bundle_apply hτ))

private theorem trace_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x) :
    LinearMap.trace ℝ (TangentSpace I x) T = ∑ i, σ i * g x (T (b i)) (b i) := by
  rw [← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b σ hσ
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]; rfl

end Pointwise

section YanoCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- Yano's **connection Lie-derivative tensor** `(𝓛_V ∇)(u, v) = ∇²V(u, v) + R(V, u) v`. -/
@[expose] def lieDerivConnTensor (V : Π x : M, TangentSpace I x) (x : M)
    (u v : TangentSpace I x) : TangentSpace I x :=
  g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u v +
    g.leviCivitaConnection.curvatureTensor x (V x) u v

/-- Unfolding lemma for `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_def (V : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v =
      g.leviCivitaConnection.secondCovariantDerivative g.leviCivitaConnection V x u v +
        g.leviCivitaConnection.curvatureTensor x (V x) u v := rfl

/-- The covariant derivative `(∇_X (𝓛_V ∇))(Y, Z)` of Yano's connection Lie-derivative tensor. -/
@[expose] def covDerivLieDerivConn (V X Y Z : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x :=
  let cov := g.leviCivitaConnection
  cov (fun y ↦ lieDerivConnTensor g V y (Y y) (Z y)) x (X x) -
    lieDerivConnTensor g V x (cov Y x (X x)) (Z x) - lieDerivConnTensor g V x (Y x) (cov Z x (X x))

/-- Unfolding lemma for `covDerivLieDerivConn`. -/
theorem covDerivLieDerivConn_def (V X Y Z : Π x : M, TangentSpace I x) (x : M) :
    covDerivLieDerivConn g V X Y Z x =
      g.leviCivitaConnection (fun y ↦ lieDerivConnTensor g V y (Y y) (Z y)) x (X x) -
        lieDerivConnTensor g V x (g.leviCivitaConnection Y x (X x)) (Z x) -
        lieDerivConnTensor g V x (Y x) (g.leviCivitaConnection Z x (X x)) := rfl

/-- The **Lie derivative of the curvature tensor** `(𝓛_V R)(X, Y) Z` along `V`. -/
@[expose] def lieDerivCurvature (V X Y Z : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  let cov := g.leviCivitaConnection
  mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) x -
    cov.curvatureTensor x (mlieBracket I V X x) (Y x) (Z x) -
    cov.curvatureTensor x (X x) (mlieBracket I V Y x) (Z x) -
    cov.curvatureTensor x (X x) (Y x) (mlieBracket I V Z x)

/-- Unfolding lemma for `lieDerivCurvature`. -/
theorem lieDerivCurvature_def (V X Y Z : Π x : M, TangentSpace I x) (x : M) :
    lieDerivCurvature g V X Y Z x =
      mlieBracket I V (fun y ↦ g.leviCivitaConnection.curvatureTensor y (X y) (Y y) (Z y)) x -
        g.leviCivitaConnection.curvatureTensor x (mlieBracket I V X x) (Y x) (Z x) -
        g.leviCivitaConnection.curvatureTensor x (X x) (mlieBracket I V Y x) (Z x) -
        g.leviCivitaConnection.curvatureTensor x (X x) (Y x) (mlieBracket I V Z x) := rfl

/-- The **Lie derivative of the Ricci tensor** `(𝓛_V Ric)(Y, Z)` along `V`. -/
@[expose] def lieDerivRicci (V Y Z : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  let cov := g.leviCivitaConnection
  mvfderiv I (fun y ↦ cov.ricciTensor y (Y y) (Z y)) x (V x) -
    cov.ricciTensor x (mlieBracket I V Y x) (Z x) - cov.ricciTensor x (Y x) (mlieBracket I V Z x)

/-- Unfolding lemma for `lieDerivRicci`. -/
theorem lieDerivRicci_def (V Y Z : Π x : M, TangentSpace I x) (x : M) :
    lieDerivRicci g V Y Z x =
      mvfderiv I (fun y ↦ g.leviCivitaConnection.ricciTensor y (Y y) (Z y)) x (V x) -
        g.leviCivitaConnection.ricciTensor x (mlieBracket I V Y x) (Z x) -
        g.leviCivitaConnection.ricciTensor x (Y x) (mlieBracket I V Z x) := rfl

/-- Additivity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp] theorem lieDerivConnTensor_add_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ v : TangentSpace I x) : lieDerivConnTensor g V x (u₁ + u₂) v =
      lieDerivConnTensor g V x u₁ v + lieDerivConnTensor g V x u₂ v := by
  simp only [lieDerivConnTensor_def, map_add, LinearMap.add_apply]; abel

/-- Scalar linearity of `lieDerivConnTensor` in its first tangent argument. -/
@[simp] theorem lieDerivConnTensor_smul_left (V : Π x : M, TangentSpace I x) (x : M) (c : ℝ)
    (u v : TangentSpace I x) : lieDerivConnTensor g V x (c • u) v =
      c • lieDerivConnTensor g V x u v := by
  simp only [lieDerivConnTensor_def, map_smul, LinearMap.smul_apply, smul_add]

/-- Zero in the first tangent argument of `lieDerivConnTensor`. -/
@[simp] theorem lieDerivConnTensor_zero_left (V : Π x : M, TangentSpace I x) (x : M)
    (v : TangentSpace I x) : lieDerivConnTensor g V x 0 v = 0 := by simp [lieDerivConnTensor_def]

/-- Subtraction in the first tangent argument of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_sub_left (V : Π x : M, TangentSpace I x) (x : M)
    (u₁ u₂ v : TangentSpace I x) : lieDerivConnTensor g V x (u₁ - u₂) v =
      lieDerivConnTensor g V x u₁ v - lieDerivConnTensor g V x u₂ v := by
  simp only [lieDerivConnTensor_def, map_sub, LinearMap.sub_apply]; abel

/-- Additivity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp] theorem lieDerivConnTensor_add_right (V : Π x : M, TangentSpace I x) (x : M)
    (u v₁ v₂ : TangentSpace I x) : lieDerivConnTensor g V x u (v₁ + v₂) =
      lieDerivConnTensor g V x u v₁ + lieDerivConnTensor g V x u v₂ := by
  simp only [lieDerivConnTensor_def, map_add]; abel

/-- Scalar linearity of `lieDerivConnTensor` in its second tangent argument. -/
@[simp] theorem lieDerivConnTensor_smul_right (V : Π x : M, TangentSpace I x) (x : M) (c : ℝ)
    (u v : TangentSpace I x) : lieDerivConnTensor g V x u (c • v) =
      c • lieDerivConnTensor g V x u v := by simp only [lieDerivConnTensor_def, map_smul, smul_add]

/-- Zero in the second tangent argument of `lieDerivConnTensor`. -/
@[simp] theorem lieDerivConnTensor_zero_right (V : Π x : M, TangentSpace I x) (x : M)
    (u : TangentSpace I x) : lieDerivConnTensor g V x u 0 = 0 := by simp [lieDerivConnTensor_def]

/-- Subtraction in the second tangent argument of `lieDerivConnTensor`. -/
theorem lieDerivConnTensor_sub_right (V : Π x : M, TangentSpace I x) (x : M)
    (u v₁ v₂ : TangentSpace I x) : lieDerivConnTensor g V x u (v₁ - v₂) =
      lieDerivConnTensor g V x u v₁ - lieDerivConnTensor g V x u v₂ := by
  simp only [lieDerivConnTensor_def, map_sub]; abel

/-- Sum linearity of `lieDerivConnTensor` in its first tangent argument. -/
theorem lieDerivConnTensor_sum_left {ι : Type*} (s : Finset ι) (V : Π x : M, TangentSpace I x)
    (x : M) (u : ι → TangentSpace I x) (v : TangentSpace I x) :
    lieDerivConnTensor g V x (∑ i ∈ s, u i) v = ∑ i ∈ s, lieDerivConnTensor g V x (u i) v :=
  map_sum ({ toFun := fun w ↦ lieDerivConnTensor g V x w v, map_add' := fun _ _ ↦ by simp,
             map_smul' := fun _ _ ↦ by simp } : TangentSpace I x →ₗ[ℝ] TangentSpace I x) u s

/-- Intrinsic Lie-bracket formula `(𝓛_V ∇)(X, Y) = [V, ∇_X Y] - ∇_X [V, Y] - ∇_{[V, X]} Y`. -/
theorem lieDerivConnTensor_eq_mlieBracket {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivConnTensor g V x (X x) (Y x) =
      mlieBracket I V (fun y ↦ g.leviCivitaConnection Y y (X y)) x -
        g.leviCivitaConnection (mlieBracket I V Y) x (X x) -
        g.leviCivitaConnection Y x (mlieBracket I V X x) := by
  set cov := g.leviCivitaConnection
  have ht : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero cov).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hXY : CMDiff ∞ (T% fun y ↦ cov Y y (X y)) := cov.contMDiff_apply hX hY
  rw [lieDerivConnTensor_def, cov.secondCovariantDerivative_apply cov hV x hY (X x),
    cov.curvatureTensor_apply x hV hX hY, curvatureOperator_apply,
    ((isTorsionFree_iff cov).1 ht (hV.mdifferentiableAt (by simp))
      (hXY.mdifferentiableAt (by simp))).symm,
    cov.covariantDerivative_mlieBracket_apply_eq_sub_of_torsion_free ht hV hY x (X x)]; abel

/-- Symmetry of `𝓛_V ∇`: `(𝓛_V ∇)(u, v) = (𝓛_V ∇)(v, u)` for every smooth vector field `V`. -/
theorem lieDerivConnTensor_comm {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    (x : M) (u v : TangentSpace I x) :
    lieDerivConnTensor g V x u v = lieDerivConnTensor g V x v u := by
  set cov := g.leviCivitaConnection
  have ht0 : cov.torsion = 0 := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hricci : cov.secondCovariantDerivative cov V x (U x) (W x) -
      cov.secondCovariantDerivative cov V x (W x) (U x) =
      cov.curvatureTensor x (U x) (W x) (V x) := by
    rw [cov.secondCovariantDerivative_apply cov hV x hW (U x),
      cov.secondCovariantDerivative_apply cov hV x hU (W x), cov.curvatureTensor_apply x hU hW hV,
      curvatureOperator_apply, ← (cov.torsion_eq_zero_iff.mp ht0)
        (hU.mdifferentiableAt (by simp)) (hW.mdifferentiableAt (by simp)), map_sub]; abel
  apply sub_eq_zero.mp
  calc lieDerivConnTensor g V x (U x) (W x) - lieDerivConnTensor g V x (W x) (U x)
      = (cov.secondCovariantDerivative cov V x (U x) (W x) -
          cov.secondCovariantDerivative cov V x (W x) (U x)) +
          cov.curvatureTensor x (V x) (U x) (W x) - cov.curvatureTensor x (V x) (W x) (U x) := by
        simp only [lieDerivConnTensor_def]; abel
    _ = cov.curvatureTensor x (U x) (W x) (V x) + cov.curvatureTensor x (W x) (V x) (U x) +
          cov.curvatureTensor x (V x) (U x) (W x) := by
        rw [hricci, cov.curvatureTensor_antisymm x (W x) (V x), LinearMap.neg_apply]; abel
    _ = 0 := cov.curvatureTensor_cyclic_eq_zero ht0 x (U x) (W x) (V x)

/-- Smoothness of `(𝓛_V ∇)(X, Y)` for smooth vector fields `V`, `X`, `Y`. -/
theorem contMDiff_lieDerivConnTensor_apply {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) :
    CMDiff ∞ (T% fun y ↦ lieDerivConnTensor g V y (X y) (Y y)) := by
  set cov := g.leviCivitaConnection
  exact (((contMDiff_mlieBracket hV (cov.contMDiff_apply hX hY)).sub_section
    (cov.contMDiff_apply hX (contMDiff_mlieBracket hV hY))).sub_section
    (cov.contMDiff_apply (contMDiff_mlieBracket hV hX) hY)).congr fun y ↦
      TotalSpace.ext rfl (heq_of_eq (lieDerivConnTensor_eq_mlieBracket g hV hX hY y))

/-- Yano metric commutation identity: for a smooth vector field `V`,
`(∇_w (𝓛_V g))(u, v) = g((𝓛_V ∇)(w, u), v) + g(u, (𝓛_V ∇)(w, v))`. -/
theorem derivBilinearTensor_lieDerivMetric {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    g.leviCivitaConnection.derivBilinearTensor
        (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x u v w =
      g x (lieDerivConnTensor g V x w u) v + g x u (lieDerivConnTensor g V x w v) := by
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hVUd := (cov.contMDiff_apply hU hV).mdifferentiableAt (x := x) (by simp)
  have hVWd := (cov.contMDiff_apply hW hV).mdifferentiableAt (x := x) (by simp)
  have hLdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ by simpa only [LinearMap.toContinuousBilinearMap_apply] using
      mdifferentiableAt_lieDerivMetric_apply g hV hσ hτ
  rw [cov.derivBilinearTensor_apply hLdiff (hU.mdifferentiableAt (by simp))
      (hW.mdifferentiableAt (by simp)) w, show
      (fun y ↦ (g.lieDerivMetric cov V y).toContinuousBilinearMap (U y) (W y)) =
        (fun y ↦ g y (cov V y (U y)) (W y)) + fun y ↦ g y (U y) (cov V y (W y)) from
          funext fun y ↦ by
            rw [LinearMap.toContinuousBilinearMap_apply, g.lieDerivMetric_apply]; rfl,
    mvfderiv_add (g.mdifferentiableAt_apply hVUd (hW.mdifferentiableAt (by simp)))
      (g.mdifferentiableAt_apply (hU.mdifferentiableAt (by simp)) hVWd),
    add_apply, hcov.isMetricCompatible.mvfderiv_eq hVUd (hW.mdifferentiableAt (by simp)) w,
    hcov.isMetricCompatible.mvfderiv_eq (hU.mdifferentiableAt (by simp)) hVWd w,
    LinearMap.toContinuousBilinearMap_apply, LinearMap.toContinuousBilinearMap_apply,
    g.lieDerivMetric_apply, g.lieDerivMetric_apply, lieDerivConnTensor_def, lieDerivConnTensor_def,
    cov.secondCovariantDerivative_apply cov hV x hU w,
    cov.secondCovariantDerivative_apply cov hV x hW w]
  simp only [cov, map_add, map_sub, add_apply, sub_apply]
  have hskew := hcov.apply_curvatureTensor_eq_neg x (V x) w (U x) (W x); linarith

/-- Yano Koszul inversion formula: for a smooth vector field `V`,
`2 * g((𝓛_V ∇)(u, v), w) = (∇_u (𝓛_V g))(v, w) + (∇_v (𝓛_V g))(w, u) - (∇_w (𝓛_V g))(u, v)`. -/
theorem two_mul_apply_lieDerivConnTensor {V : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (x : M) (u v w : TangentSpace I x) :
    2 * g x (lieDerivConnTensor g V x u v) w =
      g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x v w u +
        g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x w u v -
        g.leviCivitaConnection.derivBilinearTensor
          (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x u v w :=
  by rw [derivBilinearTensor_lieDerivMetric g hV x v w u,
    derivBilinearTensor_lieDerivMetric g hV x w u v,
    derivBilinearTensor_lieDerivMetric g hV x u v w, lieDerivConnTensor_comm g hV x v u,
    lieDerivConnTensor_comm g hV x w u, lieDerivConnTensor_comm g hV x w v,
    g.apply_comm x v, g.apply_comm x w, g.apply_comm x u]; ring

/-- Yano's Palatini curvature identity: for smooth vector fields `V`, `X`, `Y`, `Z`,
`(𝓛_V R)(X, Y) Z = (∇_X (𝓛_V ∇))(Y, Z) - (∇_Y (𝓛_V ∇))(X, Z)`. -/
theorem lieDerivCurvature_eq_sub_covDerivLieDerivConn {V X Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z))
    (x : M) : lieDerivCurvature g V X Y Z x =
      covDerivLieDerivConn g V X Y Z x - covDerivLieDerivConn g V Y X Z x := by
  set cov := g.leviCivitaConnection
  have ht : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero cov).2 g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hcovL {A B : Π y : M, TangentSpace I y} (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov (fun y ↦ lieDerivConnTensor g V y (B y) (Z y)) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConnTensor g V x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I V A x) -
          cov (fun y ↦ cov (mlieBracket I V Z) y (B y)) x (A x) -
          cov (fun y ↦ cov Z y (mlieBracket I V B y)) x (A x) := by
    have hBZ : CMDiff ∞ (T% fun y ↦ cov Z y (B y)) := cov.contMDiff_apply hB hZ
    have h1 := contMDiff_mlieBracket hV hBZ
    have h2 : CMDiff ∞ (T% fun y ↦ cov (mlieBracket I V Z) y (B y)) :=
      cov.contMDiff_apply hB (contMDiff_mlieBracket hV hZ)
    have h3 : CMDiff ∞ (T% fun y ↦ cov Z y (mlieBracket I V B y)) :=
      cov.contMDiff_apply (contMDiff_mlieBracket hV hB) hZ
    rw [show (fun y ↦ lieDerivConnTensor g V y (B y) (Z y)) =
        (mlieBracket I V (fun y ↦ cov Z y (B y)) - fun y ↦ cov (mlieBracket I V Z) y (B y)) -
        fun y ↦ cov Z y (mlieBracket I V B y) from
          funext fun y ↦ lieDerivConnTensor_eq_mlieBracket g hV hB hZ y,
      cov.isCovariantDerivativeOnUniv.sub (x := x)
        ((h1.sub_section h2).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)),
      sub_apply, cov.isCovariantDerivativeOnUniv.sub (x := x)
        (h1.mdifferentiableAt (by simp)) (h2.mdifferentiableAt (by simp)), sub_apply,
      show cov (mlieBracket I V (fun y ↦ cov Z y (B y))) x (A x) =
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (B z)) y (A y)) x -
          lieDerivConnTensor g V x (A x) (cov Z x (B x)) -
          cov (fun y ↦ cov Z y (B y)) x (mlieBracket I V A x) from by
        rw [lieDerivConnTensor_eq_mlieBracket g hV hA hBZ x]; abel]
  have hYZ : CMDiff ∞ (T% fun y ↦ cov Z y (Y y)) := cov.contMDiff_apply hY hZ
  have hXZ : CMDiff ∞ (T% fun y ↦ cov Z y (X y)) := cov.contMDiff_apply hX hZ
  have hX_YZ : CMDiff ∞ (T% fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) :=
    cov.contMDiff_apply hX hYZ
  have hY_XZ : CMDiff ∞ (T% fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) :=
    cov.contMDiff_apply hY hXZ
  have hbrXY := contMDiff_mlieBracket hX hY
  have hXY_Z : CMDiff ∞ (T% fun y ↦ cov Z y (mlieBracket I X Y y)) := cov.contMDiff_apply hbrXY hZ
  have hbrR : mlieBracket I V (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) x =
      mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) x -
        mlieBracket I V (fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) x -
        mlieBracket I V (fun y ↦ cov Z y (mlieBracket I X Y y)) x := by
    rw [show (fun y ↦ cov.curvatureTensor y (X y) (Y y) (Z y)) =
        ((fun y ↦ cov (fun z ↦ cov Z z (Y z)) y (X y)) -
          fun y ↦ cov (fun z ↦ cov Z z (X z)) y (Y y)) - fun y ↦ cov Z y (mlieBracket I X Y y)
        from funext fun y ↦ by
          rw [cov.curvatureTensor_apply y hX hY hZ, curvatureOperator_apply]; rfl,
      sub_eq_add_neg, mlieBracket_add_right ((hX_YZ.sub_section hY_XZ).mdifferentiableAt (by simp))
        (hXY_Z.neg_section.mdifferentiableAt (by simp)), mlieBracket_neg_right, sub_eq_add_neg,
      mlieBracket_add_right (hX_YZ.mdifferentiableAt (by simp))
        (hY_XZ.neg_section.mdifferentiableAt (by simp)), mlieBracket_neg_right]; abel
  have hleib : mlieBracket I V (mlieBracket I X Y) x =
      mlieBracket I (mlieBracket I V X) Y x + mlieBracket I X (mlieBracket I V Y) x := by
    let _ : IsManifold I (minSmoothness ℝ 3) M :=
      IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
    exact leibniz_identity_mlieBracket_apply
      (hV.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hX.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hY.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
  have hLbr_eq := lieDerivConnTensor_eq_mlieBracket g hV hbrXY hZ x
  rw [hleib, map_add] at hLbr_eq
  rw [lieDerivCurvature_def, covDerivLieDerivConn_def, covDerivLieDerivConn_def, hcovL hX hY,
    hcovL hY hX, hbrR, cov.curvatureTensor_apply x (contMDiff_mlieBracket hV hX) hY hZ,
    cov.curvatureTensor_apply x hX (contMDiff_mlieBracket hV hY) hZ,
    cov.curvatureTensor_apply x hX hY (contMDiff_mlieBracket hV hZ),
    curvatureOperator_apply, curvatureOperator_apply, curvatureOperator_apply,
    show lieDerivConnTensor g V x (cov Y x (X x)) (Z x) =
      lieDerivConnTensor g V x (cov X x (Y x)) (Z x) +
        lieDerivConnTensor g V x (mlieBracket I X Y x) (Z x) from by
      rw [← (isTorsionFree_iff cov).1 ht (hX.mdifferentiableAt (by simp))
        (hY.mdifferentiableAt (by simp)), lieDerivConnTensor_sub_left]; abel,
    hLbr_eq]; abel

private theorem exists_linearMap_lieDerivCurvature {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    ∃ T : TangentSpace I x →ₗ[ℝ] TangentSpace I x, ∀ {X : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% X) → lieDerivCurvature g V X Y Z x = T (X x) := by
  set cov := g.leviCivitaConnection
  let L_Z (y : M) := ({ toFun := fun u ↦ lieDerivConnTensor g V y u (Z y),
                        map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp } :
    TangentSpace I y →ₗ[ℝ] TangentSpace I y).toContinuousLinearMap
  have hLZ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (L_Z y)) := by
    rw [contMDiff_hom_iff]; intro X hX; exact contMDiff_lieDerivConnTensor_apply g hV hX hZ
  let L₁ := (cov (fun y ↦ lieDerivConnTensor g V y (Y y) (Z y)) x).toLinearMap -
    { toFun := fun u ↦ lieDerivConnTensor g V x (cov Y x u) (Z x)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp } -
    { toFun := fun u ↦ lieDerivConnTensor g V x (Y x) (cov Z x u)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  let L₂ := (cov.hom cov L_Z x (Y x)).toLinearMap -
    { toFun := fun u ↦ lieDerivConnTensor g V x u (cov Z x (Y x))
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  refine ⟨L₁ - L₂, fun {X} hX ↦ ?_⟩
  have hhom := cov.hom_apply cov ((hLZ x).mdifferentiableAt (by simp))
    (hX.mdifferentiableAt (by simp)) (Y x)
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn g hV hX hY hZ x]
  simp only [LinearMap.sub_apply, L₁, L₂, ContinuousLinearMap.coe_coe, LinearMap.coe_mk,
    AddHom.coe_mk, covDerivLieDerivConn_def, cov]
  dsimp only [cov, L_Z, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    at hhom; rw [hhom]

private theorem mvfderiv_trace_eq_trace_hom (A : (y : M) → TangentSpace I y →ₗ[ℝ] TangentSpace I y)
    (hA : ∀ {X : Π y : M, TangentSpace I y}, CMDiff ∞ (T% X) → CMDiff ∞ (T% fun y ↦ A y (X y)))
    (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y)) x v =
      LinearMap.trace ℝ (TangentSpace I x) (g.leviCivitaConnection.hom g.leviCivitaConnection
        (fun y ↦ (A y).toContinuousLinearMap) x v).toLinearMap := by
  classical
  set cov := g.leviCivitaConnection
  let e := trivializationAt E (TangentSpace I : M → Type _) x
  let fb := Module.finBasis ℝ E
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  obtain ⟨F, hF, hFeq⟩ := e.exists_contMDiff_eventuallyEq_localFrame (I := I) fb hx
  have hFx (k : Fin (Module.finrank ℝ E)) : F k x = e.localFrame fb k x := (hFeq k).self_of_nhds
  have hAF_cmd (k : Fin (Module.finrank ℝ E)) : CMDiff ∞ (T% fun y ↦ A y (F k y)) := hA (hF k)
  have htr_ev : (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y)) := by
    filter_upwards [e.open_baseSet.mem_nhds hx, Filter.eventually_all.2 hFeq] with y hy hFy
    rw [trace_eq_sum_localFrameCoeff I fb hy (A y)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hFy k]
  have hV_tr : mvfderiv I (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y)) x v =
      ∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x v := by
    have hH : HasMFDerivAt I 𝓘(ℝ) (∑ k, fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x
        (∑ k, mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x) :=
      HasMFDerivAt.sum fun k _ ↦ (mdifferentiableAt_localFrameCoeff fb hx
        ((hAF_cmd k).mdifferentiableAt (by simp)) k).hasMFDerivAt
    rw [htr_ev.mvfderiv_eq, show (fun y ↦ ∑ k, e.localFrameCoeff I fb k y (A y (F k y))) =
      ∑ k, fun y ↦ e.localFrameCoeff I fb k y (A y (F k y)) from by ext y; simp,
      mvfderiv_apply_eq_mfderiv_apply, hH.mfderiv]; exact _root_.sum_apply ..
  let A_clm (y : M) := (A y).toContinuousLinearMap
  have hAclm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A_clm y)) := by
    rw [contMDiff_hom_iff]; intro X hX; exact hA hX
  have hcov_coeff {S : Π y : M, TangentSpace I y} (hS : MDiffAt (T% S) x)
      (k : Fin (Module.finrank ℝ E)) : e.localFrameCoeff I fb k x (cov S x v) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (S y)) x v +
          ∑ j, e.localFrameCoeff I fb j x (S x) *
            e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) := by
    rw [covariantDerivative_eq_frameCovariantDerivative_add_sum fb
      (cov.isCovariantDerivativeOnUniv.mono (Set.subset_univ _)) hx hS, add_apply,
      frameCovariantDerivative_apply, sum_apply, map_add, map_sum, map_sum]
    simp only [smul_apply, map_smul, localFrameCoeff_localFrame fb hx, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, LinearMap.piApply_apply]
  have hcancel : ∑ k, ∑ j, e.localFrameCoeff I fb j x (A x (F k x)) *
      e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) =
      ∑ k, e.localFrameCoeff I fb k x (A x (cov (F k) x v)) := by
    have hFk (k : Fin (Module.finrank ℝ E)) : cov (F k) x v = cov (e.localFrame fb k) x v :=
      congrArg (· v) (cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
        ((hF k).mdifferentiableAt (by simp)) (((e.contMDiffOn_localFrame_baseSet ∞ fb k).contMDiffAt
          (e.open_baseSet.mem_nhds hx)).mdifferentiableAt (by simp)) Filter.univ_mem (hFeq k))
    have hstep (k : Fin (Module.finrank ℝ E)) : e.localFrameCoeff I fb k x (A x (cov (F k) x v)) =
        ∑ j, e.localFrameCoeff I fb j x (cov (e.localFrame fb k) x v) *
          e.localFrameCoeff I fb k x (A x (F j x)) := by
      rw [hFk k]; conv_lhs => rw [show cov (e.localFrame fb k) x v =
        ∑ j, e.localFrameCoeff I fb j x (cov (e.localFrame fb k) x v) • e.localFrame fb j x from by
          simpa only [FiberBundle.extend_apply_self] using e.eq_sum_localFrameCoeff_smul (I := I)
            (b := fb) (s := FiberBundle.extend E (cov (e.localFrame fb k) x v)) hx]
      simp only [map_sum, map_smul, smul_eq_mul, ← hFx]
    simp_rw [hstep]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hterm (k : Fin (Module.finrank ℝ E)) :
      e.localFrameCoeff I fb k x ((cov.hom cov A_clm x v).toLinearMap (e.localFrame fb k x)) =
        mvfderiv I (fun y ↦ e.localFrameCoeff I fb k y (A y (F k y))) x v +
          ∑ j, e.localFrameCoeff I fb j x (A x (F k x)) *
            e.localFrameCoeff I fb k x (cov (e.localFrame fb j) x v) -
          e.localFrameCoeff I fb k x (A x (cov (F k) x v)) := by
    rw [ContinuousLinearMap.coe_coe, ← hFx k, cov.hom_apply cov
      ((hAclm x).mdifferentiableAt (by simp)) ((hF k).mdifferentiableAt (by simp)) v, map_sub]
    exact congrArg (· - _) (hcov_coeff ((hAF_cmd k).mdifferentiableAt (by simp)) k)
  rw [trace_eq_sum_localFrameCoeff I fb hx, hV_tr, Finset.sum_congr rfl fun k _ ↦ hterm k,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hcancel]; ring

private theorem lieDerivRicci_eq_trace_lieDerivCurvature {V Y Z : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M)
    (T : TangentSpace I x →ₗ[ℝ] TangentSpace I x) (hT : ∀ {X : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% X) → lieDerivCurvature g V X Y Z x = T (X x)) :
    lieDerivRicci g V Y Z x = LinearMap.trace ℝ (TangentSpace I x) T := by
  set cov := g.leviCivitaConnection
  have ht0 := g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hVd := hV.mdifferentiableAt (x := x) (by simp)
  let A (y : M) := ((cov.curvatureTensor y).flip (Y y)).flip (Z y)
  let A_clm (y : M) := (A y).toContinuousLinearMap
  let R1 := ((cov.curvatureTensor x).flip (mlieBracket I V Y x)).flip (Z x)
  let R2 := ((cov.curvatureTensor x).flip (Y x)).flip (mlieBracket I V Z x)
  have hA {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) :
      CMDiff ∞ (T% fun y ↦ A y (X y)) :=
    (cov.contMDiff_curvatureOperator hX hY hZ).congr fun y ↦
      TotalSpace.ext rfl (heq_of_eq (cov.curvatureTensor_apply y hX hY hZ))
  have hAclm : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) y (A_clm y)) := by
    rw [contMDiff_hom_iff]; intro X hX; exact hA hX
  have hLeq : T + R1 + R2 = (cov.hom cov A_clm x (V x)).toLinearMap +
      (A x).comp (cov V x).toLinearMap - (cov V x).toLinearMap.comp (A x) := by
    ext v; obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    have hTX := hT hX; rw [lieDerivCurvature_def] at hTX
    have hXd := hX.mdifferentiableAt (x := x) (by simp)
    have hm : mlieBracket I V (fun y ↦ A y (X y)) x - A x (mlieBracket I V X x) =
        (T + R1 + R2) (X x) := by
      simp only [LinearMap.add_apply, A, R1, R2, LinearMap.flip_apply, ← hTX]; abel
    rw [← hm, ← (cov.torsion_eq_zero_iff.mp ht0) hVd ((hA hX).mdifferentiableAt (by simp)),
      ← (cov.torsion_eq_zero_iff.mp ht0) hVd hXd, map_sub]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, cov.hom_apply cov ((hAclm x).mdifferentiableAt (by simp)) hXd
      (V x), A_clm, LinearMap.coe_toContinuousLinearMap']; abel
  have htr := mvfderiv_trace_eq_trace_hom g A hA x (V x)
  have hcomm := congrArg (LinearMap.trace ℝ (TangentSpace I x)) hLeq
  have htrc : LinearMap.trace ℝ (TangentSpace I x) ((A x).comp (cov V x).toLinearMap) =
      LinearMap.trace ℝ (TangentSpace I x) ((cov V x).toLinearMap.comp (A x)) :=
    LinearMap.trace_mul_comm (f := A x) (g := (cov V x).toLinearMap)
  rw [map_add, map_add, map_sub, map_add, htrc] at hcomm
  rw [show (fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (A y)) =
      fun y ↦ cov.ricciTensor y (Y y) (Z y) from
        funext fun y ↦ (cov.ricciTensor_apply y (Y y) (Z y)).symm] at htr
  rw [lieDerivRicci_def]; dsimp only [cov] at htr hcomm R1 R2 ⊢
  rw [htr, cov.ricciTensor_apply x (mlieBracket I V Y x) (Z x),
    cov.ricciTensor_apply x (Y x) (mlieBracket I V Z x)]
  dsimp only [cov, A_clm] at hcomm R1 R2 ⊢; linarith

/-- Contraction of `𝓛_V R` equals `𝓛_V Ric`: for smooth vector fields `V`, `Y`, `Z`, any
pseudo-orthonormal basis `(b, σ)` of `T_x M` (`σ i ^ 2 = 1`, `g(b i, b j) = δ_{ij} σ i`), and
smooth extensions `F_ext i` of `b i` at `x`,
`(𝓛_V Ric)(Y, Z) = ∑ i, σ i * g((𝓛_V R)(F_ext i, Y) Z, b i)`. -/
theorem lieDerivRicci_eq_sum_lieDerivCurvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V Y Z : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (σ : ι → ℝ)
    (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (F_ext : ι → Π y : M, TangentSpace I y) (hF_ext : ∀ i, CMDiff ∞ (T% (F_ext i)))
    (hF_eq : ∀ i, F_ext i x = b i) :
    lieDerivRicci g V Y Z x = ∑ i, σ i * g x (lieDerivCurvature g V (F_ext i) Y Z x) (b i) := by
  obtain ⟨T, hT⟩ := exists_linearMap_lieDerivCurvature g hV hY hZ x
  rw [lieDerivRicci_eq_trace_lieDerivCurvature g hV hY hZ x T hT,
    trace_eq_sum_pseudoOrthonormal g x b σ hσ hb T]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hT (hF_ext i), hF_eq i]

/-- If `V` is a smooth Killing field of `g`, then `𝓛_V ∇ = 0`. -/
theorem lieDerivConnTensor_eq_zero_of_isKillingField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {V : Π x : M, TangentSpace I x}
    (hK : g.IsKillingField g.leviCivitaConnection V) (hV : CMDiff ∞ (T% V))
    (x : M) (u v : TangentSpace I x) : lieDerivConnTensor g V x u v = 0 := by
  have hzero (y : M) (a b : TangentSpace I y) :
      (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap a b = 0 := by
    rw [LinearMap.toContinuousBilinearMap_apply, (g.isKillingField_iff _ _).mp hK y]; rfl
  have hLdiff : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄, MDiffAt (T% σ) x → MDiffAt (T% τ) x →
      MDiffAt (fun y ↦
        (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap (σ y) (τ y)) x :=
    fun _ _ hσ hτ ↦ by simpa only [LinearMap.toContinuousBilinearMap_apply] using
      mdifferentiableAt_lieDerivMetric_apply g hV hσ hτ
  have hderiv (a b c : TangentSpace I x) : g.leviCivitaConnection.derivBilinearTensor
      (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap) x a b c = 0 :=
    by rw [g.leviCivitaConnection.derivBilinearTensor_apply_eq_extend hLdiff a b c,
         show (fun y ↦ (g.lieDerivMetric g.leviCivitaConnection V y).toContinuousBilinearMap
           (FiberBundle.extend E a y) (FiberBundle.extend E b y)) = fun _ ↦ 0 from
             funext fun y ↦ hzero y _ _, mvfderiv_const, zero_apply, hzero x, hzero x]; ring
  refine (g.nondegenerate x).1 _ fun w ↦ ?_
  have h2 := two_mul_apply_lieDerivConnTensor g hV x u v w
  rw [hderiv v w u, hderiv w u v, hderiv u v w] at h2
  change g x (lieDerivConnTensor g V x u v) w = 0; linarith

/-- If `V` is a smooth Killing field of `g`, then `𝓛_V R = 0`. -/
theorem lieDerivCurvature_eq_zero_of_isKillingField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {V : Π x : M, TangentSpace I x}
    (hK : g.IsKillingField g.leviCivitaConnection V) (hV : CMDiff ∞ (T% V))
    {X Y Z : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y))
    (hZ : CMDiff ∞ (T% Z)) (x : M) : lieDerivCurvature g V X Y Z x = 0 := by
  have hL0 := lieDerivConnTensor_eq_zero_of_isKillingField hK hV
  have hcovL (A B : Π y : M, TangentSpace I y) : covDerivLieDerivConn g V A B Z x = 0 := by
    rw [covDerivLieDerivConn_def, show (fun y ↦ lieDerivConnTensor g V y (B y) (Z y)) = 0 from
      funext fun y ↦ hL0 y _ _, g.leviCivitaConnection.zero]
    simp only [Pi.zero_apply, zero_apply, hL0 x]; abel
  rw [lieDerivCurvature_eq_sub_covDerivLieDerivConn g hV hX hY hZ x, hcovL X Y, hcovL Y X, sub_zero]

/-- If `V` is a smooth Killing field of `g`, then `𝓛_V Ric = 0`. -/
theorem lieDerivRicci_eq_zero_of_isKillingField
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)} {V : Π x : M, TangentSpace I x}
    (hK : g.IsKillingField g.leviCivitaConnection V) (hV : CMDiff ∞ (T% V))
    {Y Z : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    lieDerivRicci g V Y Z x = 0 := by
  obtain ⟨T, hT⟩ := exists_linearMap_lieDerivCurvature g hV hY hZ x
  rw [lieDerivRicci_eq_trace_lieDerivCurvature g hV hY hZ x T hT, show T = 0 by
    ext v; obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
    rw [← hT hX, lieDerivCurvature_eq_zero_of_isKillingField hK hV hX hY hZ x,
      LinearMap.zero_apply], map_zero]

/-- Smoothness of `y ↦ g.ricciOp g.leviCivitaConnection y (X y)` for a smooth vector field `X`. -/
theorem contMDiff_ricciOp_apply {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun y ↦ g.ricciOp g.leviCivitaConnection y (X y)) := by
  let Φ (y : M) : TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y :=
    (g.leviCivitaConnection.ricciTensor y (X y)).toContinuousLinearMap
  have hcot : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞ (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (Φ y)) := by
    rw [contMDiff_hom_iff]; intro Y hY y
    exact Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,
      by simpa [Bundle.Trivial.fiberBundle_trivializationAt', Φ] using
        g.leviCivitaConnection.contMDiffAt_ricciTensor_apply (hX y) (hY y)⟩
  refine (g.contMDiff_sharp le_rfl hcot).congr fun y ↦ TotalSpace.ext rfl (heq_of_eq (?_ :
    g.sharp y (Φ y).toLinearMap = g.ricciOp g.leviCivitaConnection y (X y)).symm)
  apply sub_eq_zero.mp; refine (g.nondegenerate y).1 _ fun w ↦ ?_
  change g y (g.sharp y (Φ y).toLinearMap - g.ricciOp g.leviCivitaConnection y (X y)) w = 0
  rw [map_sub, sub_apply, sub_eq_zero, g.apply_sharp_apply, g.apply_ricciOp_apply]; rfl

/-- Smoothness of the Ricci operator `Q` as a section of `Hom(TM, TM)`. -/
theorem contMDiff_ricciOp : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
    (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
      (g.ricciOp g.leviCivitaConnection x).toContinuousLinearMap) := by
  rw [contMDiff_hom_iff]; intro X hX; exact contMDiff_ricciOp_apply g hX

/-- Differentiability at `x` of `y ↦ g.ricciOp g.leviCivitaConnection y (X y)`. -/
theorem mdifferentiableAt_ricciOp_apply {X : Π x : M, TangentSpace I x} {x : M}
    (hX : MDiffAt (T% X) x) : MDiffAt (T% fun y ↦ g.ricciOp g.leviCivitaConnection y (X y)) x :=
  ((contMDiff_ricciOp g x).mdifferentiableAt (by simp)).clm_bundle_apply hX

/-- Lie derivative of `Ric` in terms of `∇_V Q`:
`(𝓛_V Ric)(X, Y) = g((∇_V Q) X + Q (∇_X V), Y) + g(Q X, ∇_Y V)`. -/
theorem lieDerivRicci_eq_apply_covDerivRicciOp {V X Y : Π x : M, TangentSpace I x}
    (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    lieDerivRicci g V X Y x =
      g x (covDerivRicciOp g V X x +
          g.ricciOp g.leviCivitaConnection x (g.leviCivitaConnection V x (X x))) (Y x) +
        g x (g.ricciOp g.leviCivitaConnection x (X x)) (g.leviCivitaConnection V x (Y x)) := by
  set cov := g.leviCivitaConnection
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  have hVd := hV.mdifferentiableAt (x := x) (by simp)
  have hXd := hX.mdifferentiableAt (x := x) (by simp)
  have hYd := hY.mdifferentiableAt (x := x) (by simp)
  rw [lieDerivRicci_def, show (fun y ↦ cov.ricciTensor y (X y) (Y y)) =
      fun y ↦ g y (g.ricciOp cov y (X y)) (Y y) from
        funext fun y ↦ (g.apply_ricciOp_apply cov y (X y) (Y y)).symm,
    hcov.isMetricCompatible.mvfderiv_eq (mdifferentiableAt_ricciOp_apply g hXd) hYd (V x),
    ← g.apply_ricciOp_apply cov x (mlieBracket I V X x) (Y x),
    ← g.apply_ricciOp_apply cov x (X x) (mlieBracket I V Y x),
    ← (cov.torsion_eq_zero_iff.mp hcov.torsion) hVd hXd,
    ← (cov.torsion_eq_zero_iff.mp hcov.torsion) hVd hYd]
  simp only [map_sub, sub_apply, map_add, add_apply, covDerivRicciOp_def]; ring

private theorem ricciOp_apply_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0) (i : ι) :
    g.ricciOp g.leviCivitaConnection x (b i) =
      ∑ j, (σ j * g.leviCivitaConnection.ricciTensor x (b i) (b j)) • b j := by
  apply sub_eq_zero.mp; refine (g.nondegenerate x).1 _ fun w ↦ ?_
  change g x (g.ricciOp g.leviCivitaConnection x (b i) -
    ∑ j, (σ j * g.leviCivitaConnection.ricciTensor x (b i) (b j)) • b j) w = 0
  rw [map_sub, sub_apply, sub_eq_zero, ← b.sum_repr w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, map_sum]
  simp only [map_smul, sum_apply, smul_apply, smul_eq_mul, hb, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, g.apply_ricciOp_apply]
  rw [show σ k * g.leviCivitaConnection.ricciTensor x (b i) (b k) * σ k =
    (σ k * σ k) * g.leviCivitaConnection.ricciTensor x (b i) (b k) by ring,
    show σ k * σ k = 1 by simpa [sq] using hσ k, one_mul]

/-- Lie derivative of scalar curvature `V(r)` along a smooth vector field `V`, expanded in a
pseudo-orthonormal basis `(b, σ)` at `x` with smooth extensions `F_ext i` of `b i`. -/
theorem mvfderiv_scalarCurvature_eq {V : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (σ : ι → ℝ) (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0)
    (F_ext : ι → Π y : M, TangentSpace I y) (hF_ext : ∀ i, CMDiff ∞ (T% (F_ext i)))
    (hF_eq : ∀ i, F_ext i x = b i) :
    mvfderiv I (g.scalarCurvature g.leviCivitaConnection) x (V x) =
      ∑ i, σ i * lieDerivRicci g V (F_ext i) (F_ext i) x -
        ∑ i, ∑ j, σ i * σ j * g.lieDerivMetric g.leviCivitaConnection V x (b i) (b j) *
          g.leviCivitaConnection.ricciTensor x (b i) (b j) := by
  classical
  set cov := g.leviCivitaConnection
  let Q (y : M) := (g.ricciOp cov y).toContinuousLinearMap
  let D := (cov.hom cov Q x (V x)).toLinearMap +
    (g.ricciOp cov x).comp (cov V x).toLinearMap - (cov V x).toLinearMap.comp (g.ricciOp cov x)
  have htrc : LinearMap.trace ℝ (TangentSpace I x) ((g.ricciOp cov x).comp (cov V x).toLinearMap) =
      LinearMap.trace ℝ (TangentSpace I x) ((cov V x).toLinearMap.comp (g.ricciOp cov x)) :=
    LinearMap.trace_mul_comm (f := g.ricciOp cov x) (g := (cov V x).toLinearMap)
  rw [show g.scalarCurvature cov = fun y ↦ LinearMap.trace ℝ (TangentSpace I y) (g.ricciOp cov y)
      from funext fun y ↦ g.scalarCurvature_eq_trace_ricciOp cov y,
    mvfderiv_trace_eq_trace_hom g (g.ricciOp cov) (fun hX ↦ contMDiff_ricciOp_apply g hX),
    show LinearMap.trace ℝ (TangentSpace I x) (cov.hom cov Q x (V x)).toLinearMap =
      LinearMap.trace ℝ (TangentSpace I x) D by dsimp only [D]; rw [map_sub, map_add, htrc]; ring,
    trace_eq_sum_pseudoOrthonormal g x b σ hσ hb]
  have hterm (i : ι) : g x (D (b i)) (b i) = lieDerivRicci g V (F_ext i) (F_ext i) x -
      ∑ j, σ j * g.lieDerivMetric cov V x (b i) (b j) * cov.ricciTensor x (b i) (b j) := by
    have hhom := cov.hom_apply cov ((contMDiff_ricciOp g x).mdifferentiableAt (by simp))
      ((hF_ext i).mdifferentiableAt (by simp)) (V x)
    rw [show g x (D (b i)) (b i) = lieDerivRicci g V (F_ext i) (F_ext i) x -
        g.lieDerivMetric cov V x (g.ricciOp cov x (b i)) (b i) by
      simp only [D, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe]
      rw [← hF_eq i]; dsimp only [Q, cov] at hhom ⊢
      rw [hhom, lieDerivRicci_eq_apply_covDerivRicciOp g hV (hF_ext i) (hF_ext i) x,
        g.lieDerivMetric_apply, covDerivRicciOp_def]
      dsimp only [cov, LinearMap.coe_toContinuousLinearMap']
      simp only [map_sub, map_add, sub_apply, add_apply]; ring,
      ricciOp_apply_pseudoOrthonormal g x b σ hσ hb i, map_sum]
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [g.lieDerivMetric_comm cov V x (b j) (b i)]; ring
  simp_rw [show ∀ i, σ i * g x (D (b i)) (b i) = σ i * lieDerivRicci g V (F_ext i) (F_ext i) x -
      ∑ j, σ i * (σ j * g.lieDerivMetric cov V x (b i) (b j) * cov.ricciTensor x (b i) (b j))
    from fun i ↦ by rw [hterm i, mul_sub, Finset.mul_sum], Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end YanoCalculus

section ExteriorLieDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- Commutation of `𝓛_V` and `2 d` on `η`: `(𝓛_V (2 dη))(X, Y) = 2 d(𝓛_V η)(X, Y)`. -/
theorem lieDeriv_twoDEta_eq_twoD_lieDerivEta (S : AlmostContactPseudoMetricStructure g)
    {V X Y : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) (hX : CMDiff ∞ (T% X))
    (hY : CMDiff ∞ (T% Y)) (x : M) :
    mvfderiv I (fun y ↦ S.twoDEta X Y y) x (V x) -
        S.twoDEta (mlieBracket I V X) Y x - S.twoDEta X (mlieBracket I V Y) x =
      mvfderiv I (fun y ↦ S.lieDerivEta V Y y) x (X x) -
        mvfderiv I (fun y ↦ S.lieDerivEta V X y) x (Y x) -
        S.lieDerivEta V (mlieBracket I X Y) x := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  let _ : IsManifold I (minSmoothness ℝ 3) M :=
    IsManifold.of_le (m := minSmoothness ℝ 3) (n := ∞) (by simp)
  have hηX := S.contMDiff_η_apply hX; have hηY := S.contMDiff_η_apply hY
  have hd {f : M → ℝ} {A : Π y : M, TangentSpace I y} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
      (hA : CMDiff ∞ (T% A)) : MDiffAt (fun y ↦ mvfderiv I f y (A y)) x :=
    ((hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hA).mdifferentiableAt (by simp)
  rw [show (fun y ↦ S.twoDEta X Y y) = ((fun y ↦ mvfderiv I (fun z ↦ S.η z (Y z)) y (X y)) -
      fun y ↦ mvfderiv I (fun z ↦ S.η z (X z)) y (Y y)) - fun y ↦ S.η y (mlieBracket I X Y y)
      from funext fun y ↦ S.twoDEta_def X Y y,
    show (fun y ↦ S.lieDerivEta V Y y) = (fun y ↦ mvfderiv I (fun z ↦ S.η z (Y z)) y (V y)) -
      fun y ↦ S.η y (mlieBracket I V Y y) from funext fun y ↦ S.lieDerivEta_def V Y y,
    show (fun y ↦ S.lieDerivEta V X y) = (fun y ↦ mvfderiv I (fun z ↦ S.η z (X z)) y (V y)) -
      fun y ↦ S.η y (mlieBracket I V X y) from funext fun y ↦ S.lieDerivEta_def V X y,
    mvfderiv_sub ((hd hηY hX).sub (hd hηX hY))
      ((S.contMDiff_η_apply (contMDiff_mlieBracket hX hY)).mdifferentiableAt (by simp)), sub_apply,
    mvfderiv_sub (hd hηY hX) (hd hηX hY), sub_apply, mvfderiv_sub (hd hηY hV)
      ((S.contMDiff_η_apply (contMDiff_mlieBracket hV hY)).mdifferentiableAt (by simp)), sub_apply,
    mvfderiv_sub (hd hηX hV)
      ((S.contMDiff_η_apply (contMDiff_mlieBracket hV hX)).mdifferentiableAt (by simp)), sub_apply]
  simp only [AlmostContactPseudoMetricStructure.twoDEta_def,
    AlmostContactPseudoMetricStructure.lieDerivEta_def]
  rw [mvfderiv_mlieBracket (hηY x) (by simp) (hV.mdifferentiableAt (by simp))
      (hX.mdifferentiableAt (by simp)),
    mvfderiv_mlieBracket (hηX x) (by simp) (hV.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)),
    leibniz_identity_mlieBracket_apply
      (hV.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hX.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt
      (hY.of_le (by simp [minSmoothness_of_isRCLikeNormedField])).contMDiffAt, map_add]; ring

end ExteriorLieDerivative
end
end Papers.arxiv_2103_05052
