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

public import Papers.arxiv_2105_09231.KahlerConformal

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Bianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Vanishing of the Kähler Bochner Curvature Tensor (`Theorem 1.4`)

Formalization of `Theorem 1.4` (`Section 1`, lines 188–207) of `arXiv:2105.09231v1` (*On
Cosymplectic Conformal Connections* by Punam Gupta):

- Definition of the Kähler Bochner curvature tensor `kahlerBochnerTensor` (`B_{kji}^h`), scalar
  `kahlerBochnerScalarL`, symmetric tensor `kahlerBochnerL` (`L_{ji}`), skew-symmetric tensor
  `kahlerBochnerM` (`M_{ji}`), and covariant form `kahlerBochnerCov`.
- Smoothness (`ContMDiffCovariantDerivative`) and full curvature formula
  `curvatureTensor_complexConformalConnection` for Yano's `complexConformalConnection J p`.
- `theorem_1_4` and `theorem_1_4_exists`: on any real `n`-dimensional Kähler manifold (`4 ≤ n`),
  if there exists a smooth function `p : M → ℝ` whose `complexConformalConnection J p` has zero
  curvature, then the Kähler Bochner curvature tensor vanishes identically.
- `flatKahler4_nonvacuity`: `4`-dimensional flat (`p = 0`) Kähler check on
  `EuclideanSpace ℝ (Fin 4)` (see `KahlerCurvedModel.lean` for a genuinely curved `4`-dimensional
  joint witness `curvedKahler4_theorem_1_4_witness`).

## Source correspondence

- `main.tex` (`arXiv:2105.09231v1`), Section 1 (lines 188–207),
  `Theorem 1.4`.

## Formalization notes

None for `Theorem 1.4`; proved entirely under standard Lean axioms across all real dimensions
`4 ≤ n` (including `n = 4`).
-/

public section

open Bundle CovariantDerivative Riemannian.Tensor TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2105_09231

private theorem exists_smooth_mdiff_section_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {x : M} (v : TangentSpace I x) :
    ∃ X : Π y : M, TangentSpace I y, CMDiff ∞ (T% X) ∧ MDiffAt (T% X) x ∧ X x = v := by
  obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  exact ⟨X, hX, hX.contMDiffAt.mdifferentiableAt (by simp), hXv⟩

private theorem mdifferentiableAt_inner_sections
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x : M} {σ τ : Π y : M, TangentSpace I y}
    (hσ : CMDiff ∞ (T% σ)) (hτ : CMDiff ∞ (T% τ)) :
    MDiffAt (fun y ↦ inner ℝ (σ y) (τ y)) x :=
  TauCeti.Manifold.mdifferentiableAt_inner
    (hσ.mdifferentiableAt (by simp)) (hτ.mdifferentiableAt (by simp))

/-! ### Kähler Bochner Curvature Tensor (`Theorem 1.4`, lines 193–206) -/

section KahlerBochnerScalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Scalar `L = -K / (2(n + 2))` appearing in the Kähler Bochner tensor (`Theorem 1.4`, line 201),
so that `L_{ji} = -(1/(n + 4)) (K_{ji} + L g_{ji})`. -/
def kahlerBochnerScalarL [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) : ℝ :=
  -(leviCivitaConnection I M).scalarCurvature x / (2 * ((Module.finrank ℝ E : ℝ) + 2))

theorem kahlerBochnerScalarL_def [T2Space M]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (x : M) :
    kahlerBochnerScalarL I M x =
      -(leviCivitaConnection I M).scalarCurvature x / (2 * ((Module.finrank ℝ E : ℝ) + 2)) := by
  rfl

end KahlerBochnerScalar

section KahlerBochnerDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetric `(0, 2)`-tensor `L_{ji} = -K_{ji}/(n + 4) + K g_{ji} / (2(n + 2)(n + 4))` of the
Kähler Bochner curvature tensor (`Theorem 1.4`, line 201). -/
def kahlerBochnerL (x : M) (u v : TangentSpace I x) : ℝ :=
  -(1 / ((Module.finrank ℝ E : ℝ) + 4)) *
    ((leviCivitaConnection I M).ricciTensor x u v + kahlerBochnerScalarL I M x * ⟪u, v⟫)

theorem kahlerBochnerL_def (x : M) (u v : TangentSpace I x) :
    kahlerBochnerL x u v =
      -(1 / ((Module.finrank ℝ E : ℝ) + 4)) *
        ((leviCivitaConnection I M).ricciTensor x u v + kahlerBochnerScalarL I M x * ⟪u, v⟫) := by
  rfl

/-- Metric-raised endomorphism `L_k^h = L_{kt} g^{th}` of `kahlerBochnerL` (`line 202`). -/
def kahlerBochnerLOp (x : M) (u : TangentSpace I x) : TangentSpace I x :=
  let _ : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  rieszDual (I := I) x (LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ kahlerBochnerL x u v
      map_add' := fun v₁ v₂ ↦ by simp [kahlerBochnerL, inner_add_right]; ring
      map_smul' := fun c v ↦ by simp [kahlerBochnerL, real_inner_smul_right]; ring })

theorem kahlerBochnerLOp_def (x : M) (u : TangentSpace I x) :
    kahlerBochnerLOp x u =
      let _ : FiniteDimensional ℝ (TangentSpace I x) :=
        VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
      rieszDual (I := I) x (LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ kahlerBochnerL x u v
          map_add' := fun v₁ v₂ ↦ by simp [kahlerBochnerL, inner_add_right]; ring
          map_smul' := fun c v ↦ by simp [kahlerBochnerL, real_inner_smul_right]; ring }) := by
  rfl

@[simp]
theorem inner_kahlerBochnerLOp_left (x : M) (u v : TangentSpace I x) :
    ⟪kahlerBochnerLOp x u, v⟫ = kahlerBochnerL x u v := by
  simp [kahlerBochnerLOp]

/-- Skew-symmetric tensor `M_{ji} = -L_{jt} F_i^t` of the Kähler Bochner tensor (`line 205`). -/
def kahlerBochnerM (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -kahlerBochnerL x u (J x v)

@[simp]
theorem kahlerBochnerM_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v : TangentSpace I x) :
    kahlerBochnerM J x u v = -kahlerBochnerL x u (J x v) := by rfl

/-- Metric-raised endomorphism `M_k^h = M_{kt} g^{th}` of `kahlerBochnerM` (`line 205`). -/
def kahlerBochnerMOp (J : SmoothAlmostComplexStructure I M) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  J x (kahlerBochnerLOp x u)

theorem kahlerBochnerMOp_def (J : SmoothAlmostComplexStructure I M) (x : M)
    (u : TangentSpace I x) :
    kahlerBochnerMOp J x u = J x (kahlerBochnerLOp x u) := by rfl

theorem inner_kahlerBochnerMOp_left {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    ⟪kahlerBochnerMOp J x u, v⟫ = kahlerBochnerM J x u v := by
  rw [kahlerBochnerMOp_def, hJ.inner_apply_left, inner_kahlerBochnerLOp_left,
    kahlerBochnerM_apply]

/-- The `(1, 3)` **Kähler Bochner curvature tensor** `B_{kji}^h` (`Theorem 1.4`, lines 193–197). -/
def kahlerBochnerTensor (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v w : TangentSpace I x) : TangentSpace I x :=
  (leviCivitaConnection I M).curvatureTensor x u v w +
    kahlerBochnerL x v w • u -
    kahlerBochnerL x u w • v +
    ⟪v, w⟫ • kahlerBochnerLOp x u -
    ⟪u, w⟫ • kahlerBochnerLOp x v +
    kahlerBochnerM J x v w • J x u -
    kahlerBochnerM J x u w • J x v +
    kahlerOmega J x v w • kahlerBochnerMOp J x u -
    kahlerOmega J x u w • kahlerBochnerMOp J x v -
    2 • (kahlerBochnerM J x u v • J x w + kahlerOmega J x u v • kahlerBochnerMOp J x w)

theorem kahlerBochnerTensor_def (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v w : TangentSpace I x) :
    kahlerBochnerTensor J x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w +
        kahlerBochnerL x v w • u -
        kahlerBochnerL x u w • v +
        ⟪v, w⟫ • kahlerBochnerLOp x u -
        ⟪u, w⟫ • kahlerBochnerLOp x v +
        kahlerBochnerM J x v w • J x u -
        kahlerBochnerM J x u w • J x v +
        kahlerOmega J x v w • kahlerBochnerMOp J x u -
        kahlerOmega J x u w • kahlerBochnerMOp J x v -
        2 • (kahlerBochnerM J x u v • J x w +
          kahlerOmega J x u v • kahlerBochnerMOp J x w) := by rfl

/-- The `(0, 4)` covariant **Kähler Bochner curvature tensor** `B_{kjih} = ⟪B(u, v) w, z⟫`. -/
def kahlerBochnerCov (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v w z : TangentSpace I x) : ℝ :=
  ⟪kahlerBochnerTensor J x u v w, z⟫

@[simp]
theorem kahlerBochnerCov_apply (J : SmoothAlmostComplexStructure I M) (x : M)
    (u v w z : TangentSpace I x) :
    kahlerBochnerCov J x u v w z = ⟪kahlerBochnerTensor J x u v w, z⟫ := by rfl

private theorem kahlerBochnerCov_eq {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v w z : TangentSpace I x) :
    kahlerBochnerCov J x u v w z =
      (leviCivitaConnection I M).riemannCurvatureTensor x u v w z +
        kahlerBochnerL x v w * ⟪u, z⟫ - kahlerBochnerL x u w * ⟪v, z⟫ +
        ⟪v, w⟫ * kahlerBochnerL x u z - ⟪u, w⟫ * kahlerBochnerL x v z +
        kahlerBochnerM J x v w * kahlerOmega J x u z -
        kahlerBochnerM J x u w * kahlerOmega J x v z +
        kahlerOmega J x v w * kahlerBochnerM J x u z -
        kahlerOmega J x u w * kahlerBochnerM J x v z -
        2 * (kahlerBochnerM J x u v * kahlerOmega J x w z +
          kahlerOmega J x u v * kahlerBochnerM J x w z) := by
  rw [kahlerBochnerCov_apply, kahlerBochnerTensor_def, riemannCurvatureTensor_apply]
  simp only [two_smul, inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_kahlerBochnerLOp_left, inner_kahlerBochnerMOp_left hJ, kahlerOmega_apply]
  ring

end KahlerBochnerDefs

/-! ### Kähler Form and Curvature Symmetries -/

section KahlerSymmetries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

private theorem kahlerOmega_swap {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    kahlerOmega J x u v = -kahlerOmega J x v u := by
  rw [kahlerOmega_apply, kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm]

private theorem kahlerOmega_J_right {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (x : M) (u v : TangentSpace I x) :
    kahlerOmega J x u (J x v) = ⟪u, v⟫ := by
  rw [kahlerOmega_apply, hJ.inner_apply]

private theorem kahlerOmega_J_left {J : SmoothAlmostComplexStructure I M}
    (x : M) (u v : TangentSpace I x) :
    kahlerOmega J x (J x u) v = -⟪u, v⟫ := by
  rw [kahlerOmega_apply, J.apply_apply, inner_neg_left]

variable [FiniteDimensional ℝ E] [T2Space M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem isKahler_curvatureTensor_J_right {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) (x : M) (u v w : TangentSpace I x) :
    (leviCivitaConnection I M).curvatureTensor x u v (J x w) =
      J x ((leviCivitaConnection I M).curvatureTensor x u v w) := by
  obtain ⟨X, hX, -, hXu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Y, hY, -, hYv⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨Z, hZ, -, hZw⟩ := exists_smooth_mdiff_section_eq w
  have hJZ : CMDiff ∞ (T% fun y ↦ J y (Z y)) := J.contMDiff_apply hZ
  have hpar (A B : Π y : M, TangentSpace I y) (y : M) (hBy : MDiffAt (T% B) y) :
      leviCivitaConnection I M (fun z ↦ J z (B z)) y (A y) =
        J y (leviCivitaConnection I M B y (A y)) := by
    have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := y) (by simp)
    have h0 := hK.leviCivita_hom_eq_zero y (A y) (B y)
    rwa [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hBy (A y),
      sub_eq_zero] at h0
  have h1 : (fun y ↦ leviCivitaConnection I M (fun z ↦ J z (Z z)) y (Y y)) =
      fun y ↦ J y (leviCivitaConnection I M Z y (Y y)) :=
    funext fun y ↦ hpar Y Z y (hZ.mdifferentiableAt (by simp))
  have h2 : (fun y ↦ leviCivitaConnection I M (fun z ↦ J z (Z z)) y (X y)) =
      fun y ↦ J y (leviCivitaConnection I M Z y (X y)) :=
    funext fun y ↦ hpar X Z y (hZ.mdifferentiableAt (by simp))
  have hCX := ((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ)).mdifferentiableAt
    (x := x) (by simp)
  have hCY := ((leviCivitaConnection I M).contMDiff_apply hY (by simpa using hZ)).mdifferentiableAt
    (x := x) (by simp)
  rw [← hXu, ← hYv, ← hZw,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hJZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    curvatureOperator_apply, curvatureOperator_apply, h1, h2,
    hpar X _ x hCY, hpar Y _ x hCX,
    hpar (mlieBracket I X Y) Z x (hZ.mdifferentiableAt (by simp))]
  dsimp only
  simp only [map_sub]

end KahlerSymmetries

/-! ### Curvature Tensor of the Complex Conformal Connection -/

section KahlerConformalCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

section AuxiliaryTensorDefs

variable [FiniteDimensional ℝ E]

/-- Skew-symmetric `2`-form `β_{ji} = 2(p_j q_i - p_i q_j)`. -/
def kahlerConformalBeta (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  2 * (⟪mgradient I p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ -
    ⟪mgradient I p x, v⟫ * ⟪kahlerGradQ J p x, u⟫)

@[simp]
theorem kahlerConformalBeta_apply (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    kahlerConformalBeta J p x u v =
      2 * (⟪mgradient I p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ -
        ⟪mgradient I p x, v⟫ * ⟪kahlerGradQ J p x, u⟫) := by rfl

/-- Metric-raised vector `β_k^h = 2(p_k q^h - q_k p^h)` of `kahlerConformalBeta`. -/
def kahlerConformalBetaOp (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  2 • (⟪mgradient I p x, u⟫ • kahlerGradQ J p x - ⟪kahlerGradQ J p x, u⟫ • mgradient I p x)

theorem kahlerConformalBetaOp_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    kahlerConformalBetaOp J p x u =
      2 • (⟪mgradient I p x, u⟫ • kahlerGradQ J p x -
        ⟪kahlerGradQ J p x, u⟫ • mgradient I p x) := by rfl

@[simp]
theorem inner_kahlerConformalBetaOp_left (J : SmoothAlmostComplexStructure I M) (p : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    ⟪kahlerConformalBetaOp J p x u, v⟫ = kahlerConformalBeta J p x u v := by
  rw [kahlerConformalBetaOp_def, kahlerConformalBeta_apply, two_smul, inner_add_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  ring

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Symmetric `(0, 2)`-tensor `p₂(u, v) = Hess p(u, v) - p(u) p(v) + q(u) q(v) + (1/2) λ g(u, v)`
for the curvature of `complexConformalConnection J p`. -/
def kahlerConformalP2 (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  hessian I p x u v - ⟪mgradient I p x, u⟫ * ⟪mgradient I p x, v⟫ +
    ⟪kahlerGradQ J p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ +
    (1 / 2 : ℝ) * conformalLambda I p x * ⟪u, v⟫

theorem kahlerConformalP2_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    kahlerConformalP2 J p x u v =
      hessian I p x u v - ⟪mgradient I p x, u⟫ * ⟪mgradient I p x, v⟫ +
        ⟪kahlerGradQ J p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ +
        (1 / 2 : ℝ) * conformalLambda I p x * ⟪u, v⟫ := by rfl

/-- Bilinear tensor `q₂(u, v) = ⟪∇_u q, v⟫ - p(u) q(v) - p(v) q(u) + (1/2) λ ω(u, v)` for the
curvature of `complexConformalConnection J p`. -/
def kahlerConformalQ2 (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  ⟪leviCivitaConnection I M (kahlerGradQ J p) x u, v⟫ -
    ⟪mgradient I p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ -
    ⟪mgradient I p x, v⟫ * ⟪kahlerGradQ J p x, u⟫ +
    (1 / 2 : ℝ) * conformalLambda I p x * kahlerOmega J x u v

theorem kahlerConformalQ2_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    kahlerConformalQ2 J p x u v =
      ⟪leviCivitaConnection I M (kahlerGradQ J p) x u, v⟫ -
        ⟪mgradient I p x, u⟫ * ⟪kahlerGradQ J p x, v⟫ -
        ⟪mgradient I p x, v⟫ * ⟪kahlerGradQ J p x, u⟫ +
        (1 / 2 : ℝ) * conformalLambda I p x * kahlerOmega J x u v := by rfl

/-- Metric-raised endomorphism `p_k^h = p_{kt} g^{th}` of `kahlerConformalP2`. -/
def kahlerConformalPOp (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (mgradient I p) x u -
    ⟪mgradient I p x, u⟫ • mgradient I p x +
    ⟪kahlerGradQ J p x, u⟫ • kahlerGradQ J p x +
    ((1 / 2 : ℝ) * conformalLambda I p x) • u

theorem kahlerConformalPOp_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    kahlerConformalPOp J p x u =
      leviCivitaConnection I M (mgradient I p) x u -
        ⟪mgradient I p x, u⟫ • mgradient I p x +
        ⟪kahlerGradQ J p x, u⟫ • kahlerGradQ J p x +
        ((1 / 2 : ℝ) * conformalLambda I p x) • u := by rfl

@[simp]
theorem inner_kahlerConformalPOp_left (J : SmoothAlmostComplexStructure I M) (p : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    ⟪kahlerConformalPOp J p x u, v⟫ = kahlerConformalP2 J p x u v := by
  rw [kahlerConformalPOp_def, kahlerConformalP2_def, inner_add_left, inner_add_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, hessian_def]

/-- Metric-raised endomorphism `q_k^h = q_{kt} g^{th}` of `kahlerConformalQ2`. -/
def kahlerConformalQOp (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) : TangentSpace I x :=
  leviCivitaConnection I M (kahlerGradQ J p) x u -
    ⟪mgradient I p x, u⟫ • kahlerGradQ J p x -
    ⟪kahlerGradQ J p x, u⟫ • mgradient I p x +
    ((1 / 2 : ℝ) * conformalLambda I p x) • J x u

theorem kahlerConformalQOp_def (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u : TangentSpace I x) :
    kahlerConformalQOp J p x u =
      leviCivitaConnection I M (kahlerGradQ J p) x u -
        ⟪mgradient I p x, u⟫ • kahlerGradQ J p x -
        ⟪kahlerGradQ J p x, u⟫ • mgradient I p x +
        ((1 / 2 : ℝ) * conformalLambda I p x) • J x u := by rfl

@[simp]
theorem inner_kahlerConformalQOp_left (J : SmoothAlmostComplexStructure I M) (p : M → ℝ)
    (x : M) (u v : TangentSpace I x) :
    ⟪kahlerConformalQOp J p x u, v⟫ = kahlerConformalQ2 J p x u v := by
  rw [kahlerConformalQOp_def, kahlerConformalQ2_def, inner_add_left, inner_sub_left,
    inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    kahlerOmega_apply]
  ring

/-- Skew-symmetric `2`-form `α_{ji} = -(∇_j q_i - ∇_i q_j)`. -/
def kahlerConformalAlpha (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) : ℝ :=
  -(⟪leviCivitaConnection I M (kahlerGradQ J p) x u, v⟫ -
    ⟪leviCivitaConnection I M (kahlerGradQ J p) x v, u⟫)

@[simp]
theorem kahlerConformalAlpha_apply (J : SmoothAlmostComplexStructure I M) (p : M → ℝ) (x : M)
    (u v : TangentSpace I x) :
    kahlerConformalAlpha J p x u v =
      -(⟪leviCivitaConnection I M (kahlerGradQ J p) x u, v⟫ -
        ⟪leviCivitaConnection I M (kahlerGradQ J p) x v, u⟫) := by rfl

end AuxiliaryTensorDefs

variable [FiniteDimensional ℝ E] [T2Space M]

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
private theorem contMDiffCovariantDerivative_addOneForm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [hcov : ContMDiffCovariantDerivative cov ∞]
    (A : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)
    (hA : ∀ ⦃σ X : Π x : M, TangentSpace I x⦄, CMDiff ∞ (T% σ) → CMDiff ∞ (T% X) →
      CMDiff ∞ (T% fun x ↦ A x (σ x) (X x))) :
    ContMDiffCovariantDerivative (cov.addOneForm A) ∞ := by
  rw [← CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff]
  refine ⟨fun {σ} hσ ↦ ?_⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (hσ.of_le le_self_add)
  have hcovσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (cov σ x)) :=
    contMDiffOn_univ.mp (hcov.contMDiff.contMDiff (by simpa using hσ))
  have hAσ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E) x (A x (σ x))) :=
    (contMDiff_hom_iff (I := I) (M := M) (fun x ↦ A x (σ x))).mpr fun X hX ↦ hA hσ' hX
  exact (hcovσ.add_section hAσ).contMDiffOn

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [T2Space M] in
private theorem contMDiff_kahlerGradQ (J : SmoothAlmostComplexStructure I M)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    CMDiff ∞ (T% (kahlerGradQ J p)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I p)) := contMDiff_mgradient (I := I) (hp.of_le (by simp))
  exact (J.contMDiff_apply hgrad).congr fun y ↦
    TotalSpace.ext rfl (heq_of_eq (kahlerGradQ_apply J p y))

omit [T2Space M] in
private theorem contMDiff_kahlerAffineOneForm_apply (J : SmoothAlmostComplexStructure I M)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {σ X : Π x : M, TangentSpace I x} (hσ : CMDiff ∞ (T% σ)) (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦
      kahlerAffineOneForm J (mgradient I p) (kahlerGradQ J p) x (σ x) (X x)) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  have hgrad : CMDiff ∞ (T% (mgradient I p)) := contMDiff_mgradient (I := I) (hp.of_le (by simp))
  have hq : CMDiff ∞ (T% (kahlerGradQ J p)) := contMDiff_kahlerGradQ J hp
  have hJσ : CMDiff ∞ (T% fun x ↦ J x (σ x)) := J.contMDiff_apply hσ
  have hJX : CMDiff ∞ (T% fun x ↦ J x (X x)) := J.contMDiff_apply hX
  have hinner {U W : Π x : M, TangentSpace I x} (hU : CMDiff ∞ (T% U)) (hW : CMDiff ∞ (T% W)) :
      ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (U y) (W y)) :=
    ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hU hW
  have h1 := ((hinner hgrad hσ).smul_section hX).add_section ((hinner hgrad hX).smul_section hσ)
  have h2 := h1.sub_section ((hinner hX hσ).smul_section hgrad)
  have h3 := h2.add_section ((hinner hq hσ).smul_section hJX)
  have h4 := h3.add_section ((hinner hq hX).smul_section hJσ)
  have h5 := h4.sub_section ((hinner hJX hσ).smul_section hq)
  refine h5.congr fun x ↦ ?_
  simp only [kahlerAffineOneForm_apply, kahlerOmega_apply, TotalSpace.mk', Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply']

/-- Smoothness (`ContMDiffCovariantDerivative`) of `complexConformalConnection J p`
for `C^∞` `p`. -/
theorem contMDiffCovariantDerivative_complexConformalConnection
    (J : SmoothAlmostComplexStructure I M) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) :
    ContMDiffCovariantDerivative (complexConformalConnection J p) ∞ := by
  rw [complexConformalConnection_def, kahlerAffineConnection_def]
  exact contMDiffCovariantDerivative_addOneForm (leviCivitaConnection I M) _ fun _ _ hσ hX ↦
    contMDiff_kahlerAffineOneForm_apply J hp hσ hX

omit [T2Space M] in
private theorem leviCivitaConnection_kahlerGradQ {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M)
    (a : TangentSpace I x) :
    leviCivitaConnection I M (kahlerGradQ J p) x a =
      J x (leviCivitaConnection I M (mgradient I p) x a) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  have hgradC : CMDiff ∞ (T% (mgradient I p)) := contMDiff_mgradient (I := I) (hp.of_le (by simp))
  have hgrad : MDiffAt (T% (mgradient I p)) x := hgradC.mdifferentiableAt (by simp)
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have h0 := hK.leviCivita_hom_eq_zero x a (mgradient I p x)
  have hq_eq : (fun y ↦ J.toEndomorphism y (mgradient I p y)) = kahlerGradQ J p :=
    funext fun y ↦ (kahlerGradQ_apply J p y).symm
  rw [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hgrad a,
    hq_eq, sub_eq_zero] at h0
  exact h0

omit [T2Space M] in
private theorem kahlerConformalP2_symm {J : SmoothAlmostComplexStructure I M}
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u v : TangentSpace I x) :
    kahlerConformalP2 J p x u v = kahlerConformalP2 J p x v u := by
  rw [kahlerConformalP2_def, kahlerConformalP2_def,
    hessian_symm x (hp.contMDiffAt.of_le (by simp)), real_inner_comm u v]
  ring

omit [T2Space M] in
private theorem kahlerConformalQ2_J_right {J : SmoothAlmostComplexStructure I M}
    (hK : J.IsKahlerStructure) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M)
    (u v : TangentSpace I x) :
    kahlerConformalQ2 J p x u (J x v) = kahlerConformalP2 J p x u v := by
  have hJ := hK.isRiemannianHermitian
  rw [kahlerConformalQ2_def, kahlerConformalP2_def, leviCivitaConnection_kahlerGradQ hK hp,
    hJ.inner_apply, hessian_def, kahlerGradQ_apply, hJ.inner_apply, hJ.inner_apply_right,
    kahlerOmega_J_right hJ]
  ring

omit [T2Space M] in
private theorem kahlerConformalAlpha_eq {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (p : M → ℝ) (x : M) (u v : TangentSpace I x) :
    kahlerConformalAlpha J p x u v =
      -(kahlerConformalQ2 J p x u v - kahlerConformalQ2 J p x v u) +
        conformalLambda I p x * kahlerOmega J x u v := by
  rw [kahlerConformalAlpha_apply, kahlerConformalQ2_def, kahlerConformalQ2_def,
    kahlerOmega_swap hJ x v u]
  ring

omit [T2Space M] in
private theorem leviCivitaConnection_kahlerAffineOneForm
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    {X Y Z : Π x : M, TangentSpace I x}
    (_hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    let A := kahlerAffineOneForm J (mgradient I p) (kahlerGradQ J p)
    leviCivitaConnection I M (fun y ↦ A y (Z y) (Y y)) x (X x) -
        A x (leviCivitaConnection I M Z x (X x)) (Y x) -
        A x (Z x) (leviCivitaConnection I M Y x (X x)) =
      hessian I p x (X x) (Z x) • Y x + hessian I p x (X x) (Y x) • Z x -
        ⟪Y x, Z x⟫ • leviCivitaConnection I M (mgradient I p) x (X x) +
        ⟪leviCivitaConnection I M (kahlerGradQ J p) x (X x), Z x⟫ • J x (Y x) +
        ⟪leviCivitaConnection I M (kahlerGradQ J p) x (X x), Y x⟫ • J x (Z x) -
        kahlerOmega J x (Y x) (Z x) • leviCivitaConnection I M (kahlerGradQ J p) x (X x) := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using inferInstanceAs (IsManifold I ∞ M)
  have hp1 : ContMDiff I 𝓘(ℝ) ((∞ : ℕ∞ω) + 1) p := hp.of_le (by simp)
  have hG : CMDiff ∞ (T% (mgradient I p)) := contMDiff_mgradient (I := I) hp1
  have hQ : CMDiff ∞ (T% (kahlerGradQ J p)) := contMDiff_kahlerGradQ J hp
  have hJY : CMDiff ∞ (T% fun y ↦ J y (Y y)) := J.contMDiff_apply hY
  have hJZ : CMDiff ∞ (T% fun y ↦ J y (Z y)) := J.contMDiff_apply hZ
  have hGx := hG.mdifferentiableAt (x := x) (by simp)
  have hQx := hQ.mdifferentiableAt (x := x) (by simp)
  have hYx := hY.mdifferentiableAt (x := x) (by simp)
  have hZx := hZ.mdifferentiableAt (x := x) (by simp)
  have hJYx := hJY.mdifferentiableAt (x := x) (by simp)
  have hJZx := hJZ.mdifferentiableAt (x := x) (by simp)
  have hm {U W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x) (hW : MDiffAt (T% W) x) :=
    (isMetricCompatible_leviCivitaConnection (I := I) (M := M)).mvfderiv_inner_eq X hU hW
  have hJm := J.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hpar {W : Π y : M, TangentSpace I y} (hW : MDiffAt (T% W) x) :
      leviCivitaConnection I M (fun y ↦ J y (W y)) x (X x) =
        J x (leviCivitaConnection I M W x (X x)) := by
    have h0 := hK.leviCivita_hom_eq_zero x (X x) (W x)
    rwa [(leviCivitaConnection I M).hom_apply (leviCivitaConnection I M) hJm hW (X x),
      sub_eq_zero] at h0
  let f₁ : M → ℝ := fun y ↦ ⟪mgradient I p y, Z y⟫
  let f₂ : M → ℝ := fun y ↦ ⟪mgradient I p y, Y y⟫
  let f₃ : M → ℝ := fun y ↦ -⟪Y y, Z y⟫
  let f₄ : M → ℝ := fun y ↦ ⟪kahlerGradQ J p y, Z y⟫
  let f₅ : M → ℝ := fun y ↦ ⟪kahlerGradQ J p y, Y y⟫
  let f₆ : M → ℝ := fun y ↦ -⟪J y (Y y), Z y⟫
  have hf₁ : MDiffAt f₁ x := mdifferentiableAt_inner_sections hG hZ
  have hf₂ : MDiffAt f₂ x := mdifferentiableAt_inner_sections hG hY
  have hf₃ : MDiffAt f₃ x := (mdifferentiableAt_inner_sections hY hZ).neg
  have hf₄ : MDiffAt f₄ x := mdifferentiableAt_inner_sections hQ hZ
  have hf₅ : MDiffAt f₅ x := mdifferentiableAt_inner_sections hQ hY
  have hf₆ : MDiffAt f₆ x := (mdifferentiableAt_inner_sections hJY hZ).neg
  have hfield :
      (fun y ↦ kahlerAffineOneForm J (mgradient I p) (kahlerGradQ J p) y (Z y) (Y y)) =
        f₁ • Y + f₂ • Z + f₃ • mgradient I p +
          f₄ • (fun y ↦ J y (Y y)) + f₅ • (fun y ↦ J y (Z y)) + f₆ • kahlerGradQ J p := by
    funext y
    simp only [kahlerAffineOneForm_apply, kahlerOmega_apply, Pi.add_apply, Pi.smul_apply', f₁, f₂,
      f₃, f₄, f₅, f₆, neg_smul, sub_eq_add_neg]
  have hcov := (leviCivitaConnection I M).isCovariantDerivativeOnUniv
  dsimp only
  rw [hfield,
    hcov.add (mdifferentiableAt_add_section
      (mdifferentiableAt_add_section
        (mdifferentiableAt_add_section
          (mdifferentiableAt_add_section (hf₁.smul_section hYx) (hf₂.smul_section hZx))
          (hf₃.smul_section hGx))
        (hf₄.smul_section hJYx))
      (hf₅.smul_section hJZx)) (hf₆.smul_section hQx),
    hcov.add
      (mdifferentiableAt_add_section
        (mdifferentiableAt_add_section
          (mdifferentiableAt_add_section (hf₁.smul_section hYx) (hf₂.smul_section hZx))
          (hf₃.smul_section hGx))
        (hf₄.smul_section hJYx))
      (hf₅.smul_section hJZx),
    hcov.add
      (mdifferentiableAt_add_section
        (mdifferentiableAt_add_section (hf₁.smul_section hYx) (hf₂.smul_section hZx))
        (hf₃.smul_section hGx))
      (hf₄.smul_section hJYx),
    hcov.add
      (mdifferentiableAt_add_section (hf₁.smul_section hYx) (hf₂.smul_section hZx))
      (hf₃.smul_section hGx),
    hcov.add (hf₁.smul_section hYx) (hf₂.smul_section hZx),
    hcov.leibniz hYx hf₁, hcov.leibniz hZx hf₂, hcov.leibniz hGx hf₃,
    hcov.leibniz hJYx hf₄, hcov.leibniz hJZx hf₅, hcov.leibniz hQx hf₆]
  have hd₁ : mvfderiv I f₁ x (X x) =
      ⟪leviCivitaConnection I M (mgradient I p) x (X x), Z x⟫ +
        ⟪mgradient I p x, leviCivitaConnection I M Z x (X x)⟫ := hm hGx hZx
  have hd₂ : mvfderiv I f₂ x (X x) =
      ⟪leviCivitaConnection I M (mgradient I p) x (X x), Y x⟫ +
        ⟪mgradient I p x, leviCivitaConnection I M Y x (X x)⟫ := hm hGx hYx
  have hd₃ : mvfderiv I f₃ x (X x) =
      -(⟪leviCivitaConnection I M Y x (X x), Z x⟫ +
        ⟪Y x, leviCivitaConnection I M Z x (X x)⟫) := by
    change mvfderiv I (-(fun y ↦ ⟪Y y, Z y⟫)) x (X x) = _
    rw [mvfderiv_neg, neg_apply, hm hYx hZx]
  have hd₄ : mvfderiv I f₄ x (X x) =
      ⟪leviCivitaConnection I M (kahlerGradQ J p) x (X x), Z x⟫ +
        ⟪kahlerGradQ J p x, leviCivitaConnection I M Z x (X x)⟫ := hm hQx hZx
  have hd₅ : mvfderiv I f₅ x (X x) =
      ⟪leviCivitaConnection I M (kahlerGradQ J p) x (X x), Y x⟫ +
        ⟪kahlerGradQ J p x, leviCivitaConnection I M Y x (X x)⟫ := hm hQx hYx
  have hd₆ : mvfderiv I f₆ x (X x) =
      -(⟪J x (leviCivitaConnection I M Y x (X x)), Z x⟫ +
        ⟪J x (Y x), leviCivitaConnection I M Z x (X x)⟫) := by
    change mvfderiv I (-(fun y ↦ ⟪J y (Y y), Z y⟫)) x (X x) = _
    rw [mvfderiv_neg, neg_apply, hm hJYx hZx]
    dsimp only
    rw [hpar hYx]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hd₁, hd₂, hd₃, hd₄, hd₅,
    hd₆, hpar hYx, hpar hZx, f₁, f₂, f₃, f₄, f₅, f₆, kahlerAffineOneForm_apply, kahlerOmega_apply,
    hessian_def]
  rw [real_inner_comm (leviCivitaConnection I M Z x (X x)) (Y x)]
  module

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_kahlerAffineOneForm_eval {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪kahlerAffineOneForm J P Q x y₀ x₀, z⟫ =
      ⟪P x, y₀⟫ * ⟪x₀, z⟫ + ⟪P x, x₀⟫ * ⟪y₀, z⟫ - ⟪x₀, y₀⟫ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * ⟪J x x₀, z⟫ + ⟪Q x, x₀⟫ * ⟪J x y₀, z⟫ - ⟪J x x₀, y₀⟫ * ⟪Q x, z⟫ := by
  have _ := hJ
  simp only [kahlerAffineOneForm_apply, kahlerOmega_apply, inner_sub_left, inner_add_left,
    real_inner_smul_left]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_right_kahlerAffineOneForm_eval {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (P Q : Π x : M, TangentSpace I x)
    (x : M) (z y₀ x₀ : TangentSpace I x) :
    ⟪z, kahlerAffineOneForm J P Q x y₀ x₀⟫ =
      ⟪P x, y₀⟫ * ⟪x₀, z⟫ + ⟪P x, x₀⟫ * ⟪y₀, z⟫ - ⟪x₀, y₀⟫ * ⟪P x, z⟫ +
        ⟪Q x, y₀⟫ * ⟪J x x₀, z⟫ + ⟪Q x, x₀⟫ * ⟪J x y₀, z⟫ - ⟪J x x₀, y₀⟫ * ⟪Q x, z⟫ := by
  rw [real_inner_comm, inner_kahlerAffineOneForm_eval hJ]

omit [T2Space M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem inner_J_kahlerAffineOneForm_eval {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (P Q : Π x : M, TangentSpace I x)
    (x : M) (y₀ x₀ z : TangentSpace I x) :
    ⟪J x (kahlerAffineOneForm J P Q x y₀ x₀), z⟫ =
      -(⟪P x, y₀⟫ * ⟪x₀, J x z⟫ + ⟪P x, x₀⟫ * ⟪y₀, J x z⟫ - ⟪x₀, y₀⟫ * ⟪P x, J x z⟫ +
        ⟪Q x, y₀⟫ * ⟪J x x₀, J x z⟫ + ⟪Q x, x₀⟫ * ⟪J x y₀, J x z⟫ -
        ⟪J x x₀, y₀⟫ * ⟪Q x, J x z⟫) := by
  rw [hJ.inner_apply_left, inner_kahlerAffineOneForm_eval hJ]

/-- **Curvature tensor of `complexConformalConnection J p`** on a Kähler manifold:
`R^D(u, v) w = K(u, v) w - (p₂, q₂ curvature terms) - α(u, v) • J w - ω(u, v) • βOp w`. -/
theorem curvatureTensor_complexConformalConnection
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p) (x : M) (u v w : TangentSpace I x) :
    let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
    (complexConformalConnection J p).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        (kahlerConformalP2 J p x v w • u - kahlerConformalP2 J p x u w • v +
          ⟪v, w⟫ • kahlerConformalPOp J p x u - ⟪u, w⟫ • kahlerConformalPOp J p x v +
          kahlerConformalQ2 J p x v w • J x u - kahlerConformalQ2 J p x u w • J x v +
          kahlerOmega J x v w • kahlerConformalQOp J p x u -
          kahlerOmega J x u w • kahlerConformalQOp J p x v) -
        kahlerConformalAlpha J p x u v • J x w -
        kahlerOmega J x u v • kahlerConformalBetaOp J p x w := by
  intro _
  have hJ := hK.isRiemannianHermitian
  obtain ⟨X, hX, hXd, hXu⟩ := exists_smooth_mdiff_section_eq u
  obtain ⟨Y, hY, hYd, hYv⟩ := exists_smooth_mdiff_section_eq v
  obtain ⟨Z, hZ, hZd, hZw⟩ := exists_smooth_mdiff_section_eq w
  let A := kahlerAffineOneForm J (mgradient I p) (kahlerGradQ J p)
  have hXZ : MDiffAt (T% fun y ↦ leviCivitaConnection I M Z y (X y)) x :=
    ((leviCivitaConnection I M).contMDiff_apply hX (by simpa using hZ)).mdifferentiableAt (by simp)
  have hYZ : MDiffAt (T% fun y ↦ leviCivitaConnection I M Z y (Y y)) x :=
    ((leviCivitaConnection I M).contMDiff_apply hY (by simpa using hZ)).mdifferentiableAt (by simp)
  have hAX : MDiffAt (T% fun y ↦ A y (Z y) (X y)) x :=
    (contMDiff_kahlerAffineOneForm_apply J hp hZ hX).mdifferentiableAt (by simp)
  have hAY : MDiffAt (T% fun y ↦ A y (Z y) (Y y)) x :=
    (contMDiff_kahlerAffineOneForm_apply J hp hZ hY).mdifferentiableAt (by simp)
  have hcurv := CovariantDerivative.curvatureOperator_addOneForm_of_torsion_eq_zero
    (leviCivitaConnection I M) (torsion_leviCivitaConnection_eq_zero I (M := M))
    A hXd hYd hXZ hYZ hAX hAY
  have hd1 := leviCivitaConnection_kahlerAffineOneForm hK hp hX hY hZ x
  have hd2 := leviCivitaConnection_kahlerAffineOneForm hK hp hY hX hZ x
  rw [← hXu, ← hYv, ← hZw,
    (complexConformalConnection J p).curvatureTensor_apply x hX hY hZ,
    (leviCivitaConnection I M).curvatureTensor_apply x hX hY hZ,
    complexConformalConnection_def, kahlerAffineConnection_def, hcurv]
  dsimp only [A] at hd1 hd2 ⊢
  rw [hd1, hd2, hXu, hYv, hZw]
  refine ext_inner_right ℝ fun z ↦ ?_
  have hP2_symm := hessian_symm x (hp.contMDiffAt.of_le (by simp)) u v
  rw [hessian_def, hessian_def] at hP2_symm
  have hlam : ⟪kahlerGradQ J p x, kahlerGradQ J p x⟫ = ⟪mgradient I p x, mgradient I p x⟫ := by
    rw [kahlerGradQ_apply, hJ.inner_apply]
  have hpq : ⟪mgradient I p x, kahlerGradQ J p x⟫ = 0 := by
    rw [kahlerGradQ_apply, hJ.inner_apply_right, hJ.inner_apply_self, neg_zero]
  have hqp : ⟪kahlerGradQ J p x, mgradient I p x⟫ = 0 := by
    rw [real_inner_comm, hpq]
  have hJp : J.toEndomorphism x (mgradient I p x) = kahlerGradQ J p x :=
    (kahlerGradQ_apply J p x).symm
  have hJq : J.toEndomorphism x (kahlerGradQ J p x) = -mgradient I p x := by
    rw [kahlerGradQ_apply]
    exact J.apply_apply x (mgradient I p x)
  have hJJ (a b : TangentSpace I x) :
      ⟪J.toEndomorphism x a, J.toEndomorphism x b⟫ = ⟪a, b⟫ :=
    hJ.inner_apply x a b
  have haJ (a b : TangentSpace I x) :
      ⟪a, J.toEndomorphism x b⟫ = -⟪J.toEndomorphism x a, b⟫ :=
    hJ.inner_apply_right x a b
  have hJ_p (a : TangentSpace I x) :
      ⟪J.toEndomorphism x a, mgradient I p x⟫ = -⟪kahlerGradQ J p x, a⟫ := by
    rw [real_inner_comm, haJ, hJp]
  have hJ_q (a : TangentSpace I x) :
      ⟪J.toEndomorphism x a, kahlerGradQ J p x⟫ = ⟪mgradient I p x, a⟫ := by
    rw [real_inner_comm, haJ, hJq, inner_neg_left, neg_neg]
  have hJvu : ⟪J.toEndomorphism x v, u⟫ = -⟪J.toEndomorphism x u, v⟫ := by
    rw [← haJ, real_inner_comm]
  have hJwu : ⟪J.toEndomorphism x w, u⟫ = -⟪J.toEndomorphism x u, w⟫ := by
    rw [← haJ, real_inner_comm]
  have hJwv : ⟪J.toEndomorphism x w, v⟫ = -⟪J.toEndomorphism x v, w⟫ := by
    rw [← haJ, real_inner_comm]
  have hup : ⟪u, mgradient I p x⟫ = ⟪mgradient I p x, u⟫ := real_inner_comm _ _
  have hvp : ⟪v, mgradient I p x⟫ = ⟪mgradient I p x, v⟫ := real_inner_comm _ _
  have hwp : ⟪w, mgradient I p x⟫ = ⟪mgradient I p x, w⟫ := real_inner_comm _ _
  have huq : ⟪u, kahlerGradQ J p x⟫ = ⟪kahlerGradQ J p x, u⟫ := real_inner_comm _ _
  have hvq : ⟪v, kahlerGradQ J p x⟫ = ⟪kahlerGradQ J p x, v⟫ := real_inner_comm _ _
  have hwq : ⟪w, kahlerGradQ J p x⟫ = ⟪kahlerGradQ J p x, w⟫ := real_inner_comm _ _
  have hvu : ⟪v, u⟫ = ⟪u, v⟫ := real_inner_comm _ _
  have hwu : ⟪w, u⟫ = ⟪u, w⟫ := real_inner_comm _ _
  have hwv : ⟪w, v⟫ = ⟪v, w⟫ := real_inner_comm _ _
  have hpv_u : ⟪leviCivitaConnection I M (mgradient I p) x v, u⟫ =
      ⟪leviCivitaConnection I M (mgradient I p) x u, v⟫ := hP2_symm.symm
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_kahlerConformalPOp_left, inner_kahlerConformalQOp_left, inner_kahlerConformalBetaOp_left,
    kahlerConformalP2_def, kahlerConformalQ2_def, kahlerConformalAlpha_apply,
    kahlerConformalBeta_apply, conformalLambda_apply, kahlerOmega_apply, hessian_def]
  simp only [inner_kahlerAffineOneForm_eval hJ, inner_right_kahlerAffineOneForm_eval hJ,
    inner_J_kahlerAffineOneForm_eval hJ]
  simp only [hJJ]
  simp only [haJ]
  simp only [hJp, hJq, inner_neg_left, neg_neg, hJ_p, hJ_q,
    hJvu, hJwu, hJwv, hup, hvp, hwp, huq, hvq, hwq, hvu, hwu, hwv, hlam, hpq, hqp, hpv_u]
  ring

end KahlerConformalCurvature

/-! ### Proof of `Theorem 1.4` (`4 ≤ Module.finrank ℝ E`) -/

section Theorem14

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem sum_inner_mul_linear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (F : V →ₗ[ℝ] ℝ) (a : V) :
    ∑ i, ⟪a, b i⟫ * F (b i) = F a := by
  conv_rhs => rw [← b.sum_repr' a]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul, real_inner_comm]

private def kahlerConformalQ2LinearLeft (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (x : M) (v : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun u := kahlerConformalQ2 J p x u v
  map_add' u₁ u₂ := by
    simp only [kahlerConformalQ2_def, kahlerOmega_apply, map_add, inner_add_left,
      inner_add_right]
    ring
  map_smul' c u := by
    simp only [kahlerConformalQ2_def, kahlerOmega_apply, map_smul, real_inner_smul_left,
      real_inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

private def kahlerConformalAlphaLinearRight (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (x : M) (u : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := kahlerConformalAlpha J p x u v
  map_add' v₁ v₂ := by
    simp only [kahlerConformalAlpha_apply, map_add, inner_add_right, inner_add_left]
    ring
  map_smul' c v := by
    simp only [kahlerConformalAlpha_apply, map_smul, real_inner_smul_right, real_inner_smul_left,
      smul_eq_mul, RingHom.id_apply]
    ring

private def kahlerConformalBetaLinearRight (J : SmoothAlmostComplexStructure I M)
    (p : M → ℝ) (x : M) (u : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ where
  toFun v := kahlerConformalBeta J p x u v
  map_add' v₁ v₂ := by
    simp only [kahlerConformalBeta_apply, inner_add_right]
    ring
  map_smul' c v := by
    simp only [kahlerConformalBeta_apply, real_inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

private theorem riemannCurvatureTensor_eq_of_complexConformal_eq_zero
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hcurv : let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
      (complexConformalConnection J p).curvatureTensor = 0)
    (x : M) (u v w z : TangentSpace I x) :
    (leviCivitaConnection I M).riemannCurvatureTensor x u v w z =
      kahlerConformalP2 J p x v w * ⟪u, z⟫ - kahlerConformalP2 J p x u w * ⟪v, z⟫ +
        ⟪v, w⟫ * kahlerConformalP2 J p x u z - ⟪u, w⟫ * kahlerConformalP2 J p x v z +
        kahlerConformalQ2 J p x v w * kahlerOmega J x u z -
        kahlerConformalQ2 J p x u w * kahlerOmega J x v z +
        kahlerOmega J x v w * kahlerConformalQ2 J p x u z -
        kahlerOmega J x u w * kahlerConformalQ2 J p x v z +
        kahlerConformalAlpha J p x u v * kahlerOmega J x w z +
        kahlerOmega J x u v * kahlerConformalBeta J p x w z := by
  have hJ := hK.isRiemannianHermitian
  let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
  have hcurv' : (complexConformalConnection J p).curvatureTensor = 0 := hcurv
  have hc : (complexConformalConnection J p).curvatureTensor x u v w =
      (leviCivitaConnection I M).curvatureTensor x u v w -
        (kahlerConformalP2 J p x v w • u - kahlerConformalP2 J p x u w • v +
          ⟪v, w⟫ • kahlerConformalPOp J p x u - ⟪u, w⟫ • kahlerConformalPOp J p x v +
          kahlerConformalQ2 J p x v w • J x u - kahlerConformalQ2 J p x u w • J x v +
          kahlerOmega J x v w • kahlerConformalQOp J p x u -
          kahlerOmega J x u w • kahlerConformalQOp J p x v) -
        kahlerConformalAlpha J p x u v • J x w -
        kahlerOmega J x u v • kahlerConformalBetaOp J p x w :=
    curvatureTensor_complexConformalConnection hK hp x u v w
  rw [hcurv', Pi.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply] at hc
  have hLC : (leviCivitaConnection I M).curvatureTensor x u v w =
      (kahlerConformalP2 J p x v w • u - kahlerConformalP2 J p x u w • v +
          ⟪v, w⟫ • kahlerConformalPOp J p x u - ⟪u, w⟫ • kahlerConformalPOp J p x v +
          kahlerConformalQ2 J p x v w • J x u - kahlerConformalQ2 J p x u w • J x v +
          kahlerOmega J x v w • kahlerConformalQOp J p x u -
          kahlerOmega J x u w • kahlerConformalQOp J p x v) +
        kahlerConformalAlpha J p x u v • J x w +
        kahlerOmega J x u v • kahlerConformalBetaOp J p x w := by
    rw [eq_comm, sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at hc
    rw [hc]
    module
  rw [riemannCurvatureTensor_apply, hLC]
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
    inner_kahlerConformalPOp_left, inner_kahlerConformalQOp_left, inner_kahlerConformalBetaOp_left,
    kahlerOmega_apply]

omit [T2Space M] in
private theorem trace_kahlerConformalP2_J {J : SmoothAlmostComplexStructure I M}
    (hJ : J.IsRiemannianHermitian) (p : M → ℝ) (x : M) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, kahlerConformalP2 J p x (J x (b i)) (J x (b i)) =
      ∑ i, kahlerConformalP2 J p x (b i) (b i) := by
  let pOp : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := kahlerConformalPOp J p x
      map_add' := fun u v ↦ by
        simp only [kahlerConformalPOp_def, map_add, inner_add_right]
        module
      map_smul' := fun c u ↦ by
        simp only [kahlerConformalPOp_def, map_smul, real_inner_smul_right, smul_add, smul_sub,
          smul_smul, RingHom.id_apply]
        module }
  let JLM : TangentSpace I x →ₗ[ℝ] TangentSpace I x := (J.toEndomorphism x).toLinearMap
  have htr1 : ∑ i, kahlerConformalP2 J p x (b i) (b i) =
      LinearMap.trace ℝ (TangentSpace I x) pOp := by
    rw [LinearMap.trace_eq_sum_inner pOp b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change kahlerConformalP2 J p x (b i) (b i) = ⟪b i, kahlerConformalPOp J p x (b i)⟫
    rw [real_inner_comm, inner_kahlerConformalPOp_left]
  have htr2 : ∑ i, kahlerConformalP2 J p x (J x (b i)) (J x (b i)) =
      LinearMap.trace ℝ (TangentSpace I x) (((-JLM).comp pOp).comp JLM) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, inner_neg_right, JLM,
      ContinuousLinearMap.coe_coe, pOp, LinearMap.coe_mk, AddHom.coe_mk]
    change kahlerConformalP2 J p x (J x (b i)) (J x (b i)) =
      -⟪b i, J x (kahlerConformalPOp J p x (J x (b i)))⟫
    rw [hJ.inner_apply_right, neg_neg, real_inner_comm, inner_kahlerConformalPOp_left]
  have hcomp : JLM.comp ((-JLM).comp pOp) = pOp := by
    ext v
    change J x (-(J x (kahlerConformalPOp J p x v))) = kahlerConformalPOp J p x v
    have hJ2 : J x (J x (kahlerConformalPOp J p x v)) = -kahlerConformalPOp J p x v :=
      J.apply_apply x _
    dsimp only at hJ2 ⊢
    rw [map_neg, hJ2, neg_neg]
  have htr_comm : LinearMap.trace ℝ (TangentSpace I x) (((-JLM).comp pOp).comp JLM) =
      LinearMap.trace ℝ (TangentSpace I x) (JLM.comp ((-JLM).comp pOp)) :=
    LinearMap.trace_mul_comm ℝ ((-JLM).comp pOp) JLM
  rw [htr1, htr2, htr_comm, hcomp]

private theorem kahlerConformalQ2_skew_of_curv_eq_zero
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hcurv : let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
      (complexConformalConnection J p).curvatureTensor = 0)
    (x : M) (v w : TangentSpace I x) :
    kahlerConformalQ2 J p x v w + kahlerConformalQ2 J p x w v = 0 := by
  have hJ := hK.isRiemannianHermitian
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  let S (a b : TangentSpace I x) : ℝ := kahlerConformalQ2 J p x a b + kahlerConformalQ2 J p x b a
  let D (a b : TangentSpace I x) : ℝ :=
    kahlerConformalAlpha J p x a b - kahlerConformalBeta J p x a b
  have hpair (u v' w' z : TangentSpace I x) :
      kahlerOmega J x v' w' * S u z - kahlerOmega J x u w' * S v' z +
        kahlerOmega J x u z * S v' w' - kahlerOmega J x v' z * S u w' +
        D u v' * kahlerOmega J x w' z - D w' z * kahlerOmega J x u v' = 0 := by
    have hs := hmc.riemannCurvatureTensor_swap_pairs _ htor x u v' w' z
    rw [riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv,
      riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv] at hs
    rw [kahlerConformalP2_symm hp x w' u, kahlerConformalP2_symm hp x w' v',
      kahlerConformalP2_symm hp x z u, kahlerConformalP2_symm hp x z v',
      real_inner_comm w' u, real_inner_comm z u, real_inner_comm w' v', real_inner_comm z v',
      kahlerOmega_swap hJ x w' v', kahlerOmega_swap hJ x z u, kahlerOmega_swap hJ x w' u,
      kahlerOmega_swap hJ x z v'] at hs
    dsimp only [S, D]
    linarith
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) =
      (Module.finrank ℝ E : ℝ) := by rw [Fintype.card_fin]; rfl
  have hsum := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ hpair (b i) v w (J x (b i))
  have hS_comm (a c : TangentSpace I x) : S a c = S c a := add_comm _ _
  have hs1 : ∑ i, kahlerOmega J x v w * S (b i) (J x (b i)) = 0 := by
    have htr : ∑ i, S (b i) (J x (b i)) = 0 := by
      have hsub : ∀ i, S (b i) (J x (b i)) =
          kahlerConformalP2 J p x (b i) (b i) -
            kahlerConformalP2 J p x (J x (b i)) (J x (b i)) := fun i ↦ by
        dsimp only [S]
        have h1 := kahlerConformalQ2_J_right hK hp x (b i) (b i)
        have h2 := kahlerConformalQ2_J_right hK hp x (J x (b i)) (J x (b i))
        rw [J.apply_apply,
          show kahlerConformalQ2 J p x (J x (b i)) (-b i) =
            -kahlerConformalQ2 J p x (J x (b i)) (b i) from
            by simp only [kahlerConformalQ2_def, kahlerOmega_apply, inner_neg_right]; ring] at h2
        linarith
      simp_rw [hsub, Finset.sum_sub_distrib, trace_kahlerConformalP2_J hJ p x b, sub_self]
    rw [← Finset.mul_sum, htr, mul_zero]
  let SL (a : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
    kahlerConformalQ2LinearLeft J p x a +
      { toFun := fun c ↦ kahlerConformalQ2 J p x a c
        map_add' := fun c₁ c₂ ↦ by
          simp only [kahlerConformalQ2_def, kahlerOmega_apply, inner_add_right]; ring
        map_smul' := fun k c ↦ by
          simp only [kahlerConformalQ2_def, kahlerOmega_apply, real_inner_smul_right, smul_eq_mul,
            RingHom.id_apply]; ring }
  have hSL (a c : TangentSpace I x) : SL a c = S c a := rfl
  have hs2 : ∑ i, kahlerOmega J x (b i) w * S v (J x (b i)) = S v w := by
    have ht (i) : kahlerOmega J x (b i) w * S v (J x (b i)) =
        -(⟪J x w, b i⟫ * (SL v).comp (J.toEndomorphism x).toLinearMap (b i)) := by
      rw [kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm (b i) (J x w), hS_comm v]
      dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [hSL]
      ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_linear b _ (J x w)]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hSL]
    change -S (J x (J x w)) v = S v w
    rw [J.apply_apply, show S (-w) v = -S w v from by rw [← hSL, map_neg, hSL], hS_comm w v,
      neg_neg]
  have hs3 : ∑ i, kahlerOmega J x (b i) (J x (b i)) * S v w = (Module.finrank ℝ E : ℝ) * S v w := by
    have ht (i) : kahlerOmega J x (b i) (J x (b i)) * S v w = S v w := by
      rw [kahlerOmega_J_right hJ, b.inner_eq_one, one_mul]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hs4 : ∑ i, kahlerOmega J x v (J x (b i)) * S (b i) w = S v w := by
    have ht (i) : kahlerOmega J x v (J x (b i)) * S (b i) w = ⟪v, b i⟫ * SL w (b i) := by
      rw [kahlerOmega_J_right hJ, hSL]
    simp_rw [ht, sum_inner_mul_linear b (SL w) v, hSL]
  let DL (a : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
    kahlerConformalAlphaLinearRight J p x a - kahlerConformalBetaLinearRight J p x a
  have hDL (a c : TangentSpace I x) : DL a c = D a c := rfl
  have hDL_skew (a c : TangentSpace I x) : D a c = -D c a := by
    dsimp only [D]
    simp only [kahlerConformalAlpha_apply, kahlerConformalBeta_apply]
    ring
  have hs5 : ∑ i, D (b i) v * kahlerOmega J x w (J x (b i)) = -D v w := by
    have ht (i) : D (b i) v * kahlerOmega J x w (J x (b i)) = -(⟪w, b i⟫ * DL v (b i)) := by
      rw [kahlerOmega_J_right hJ, hDL, hDL_skew]; ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_linear b (DL v) w, hDL]
  have hs6 : ∑ i, D w (J x (b i)) * kahlerOmega J x (b i) v = D w v := by
    have ht (i) : D w (J x (b i)) * kahlerOmega J x (b i) v =
        -(⟪J x v, b i⟫ * (DL w).comp (J.toEndomorphism x).toLinearMap (b i)) := by
      rw [kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm (b i) (J x v)]
      dsimp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      rw [hDL]
      ring
    simp_rw [ht, Finset.sum_neg_distrib, sum_inner_mul_linear b _ (J x v)]
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hDL]
    change -(D w (J x (J x v))) = D w v
    rw [J.apply_apply, show D w (-v) = -D w v from by rw [← hDL, map_neg, hDL], neg_neg]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hDL_skew v w, neg_neg] at hsum
  have hn2 : (Module.finrank ℝ E : ℝ) - 2 ≠ 0 := by
    have : (4 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hdim
    linarith
  have hmul : ((Module.finrank ℝ E : ℝ) - 2) * S v w = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hn2

private theorem kahlerConformalBeta_of_curv_eq_zero
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hcurv : let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
      (complexConformalConnection J p).curvatureTensor = 0)
    (x : M) (u v : TangentSpace I x) :
    kahlerConformalBeta J p x u v =
      -2 * kahlerConformalQ2 J p x u v - conformalLambda I p x * kahlerOmega J x u v := by
  have hJ := hK.isRiemannianHermitian
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have htor := torsion_leviCivitaConnection_eq_zero I (M := M)
  have hQ_skew : ∀ a c, kahlerConformalQ2 J p x a c = -kahlerConformalQ2 J p x c a := fun a c ↦ by
    linarith [kahlerConformalQ2_skew_of_curv_eq_zero hK hdim hp hcurv x a c]
  have halpha_eq (a c : TangentSpace I x) :
      kahlerConformalAlpha J p x a c =
        -2 * kahlerConformalQ2 J p x a c + conformalLambda I p x * kahlerOmega J x a c := by
    rw [kahlerConformalAlpha_eq hJ, hQ_skew c a]
    ring
  let D (a c : TangentSpace I x) : ℝ :=
    kahlerConformalAlpha J p x a c - kahlerConformalBeta J p x a c
  have hD_prop (u' v' w z : TangentSpace I x) :
      D u' v' * kahlerOmega J x w z = D w z * kahlerOmega J x u' v' := by
    have hs := hmc.riemannCurvatureTensor_swap_pairs _ htor x u' v' w z
    rw [riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv,
      riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv] at hs
    rw [kahlerConformalP2_symm hp x w u', kahlerConformalP2_symm hp x w v',
      kahlerConformalP2_symm hp x z u', kahlerConformalP2_symm hp x z v',
      real_inner_comm w u', real_inner_comm z u', real_inner_comm w v', real_inner_comm z v',
      kahlerOmega_swap hJ x w v', kahlerOmega_swap hJ x z u', kahlerOmega_swap hJ x w u',
      kahlerOmega_swap hJ x z v', hQ_skew z u', hQ_skew z v', hQ_skew w v', hQ_skew w u'] at hs
    dsimp only [D]
    linarith
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hn_pos : (4 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hn0 : n ≠ 0 := by dsimp only [n]; linarith
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) = n := by
    rw [Fintype.card_fin]; rfl
  let trP : ℝ := ∑ i, kahlerConformalP2 J p x (b i) (b i)
  have hD_tr : ∑ i, D (b i) (J x (b i)) = -2 * trP + (n - 4) * conformalLambda I p x := by
    have hA : ∑ i, kahlerConformalAlpha J p x (b i) (J x (b i)) =
        -2 * trP + n * conformalLambda I p x := by
      have h1 (i) : kahlerConformalAlpha J p x (b i) (J x (b i)) =
          -2 * kahlerConformalP2 J p x (b i) (b i) + conformalLambda I p x := by
        rw [halpha_eq, kahlerConformalQ2_J_right hK hp, kahlerOmega_J_right hJ, b.inner_eq_one,
          mul_one]
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hcard]
      rfl
    have hB : ∑ i, kahlerConformalBeta J p x (b i) (J x (b i)) = 4 * conformalLambda I p x := by
      have h1 (i) : kahlerConformalBeta J p x (b i) (J x (b i)) =
          2 * (⟪mgradient I p x, b i⟫ * ⟪b i, mgradient I p x⟫ +
            ⟪kahlerGradQ J p x, b i⟫ * ⟪b i, kahlerGradQ J p x⟫) := by
        rw [kahlerConformalBeta_apply, kahlerGradQ_apply, hJ.inner_apply,
          hJ.inner_apply_right, real_inner_comm (b i) (mgradient I p x)]
        dsimp only
        rw [real_inner_comm (b i) (J x (mgradient I p x))]
        ring
      simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, b.sum_inner_mul_inner,
        ← conformalLambda_apply, kahlerGradQ_apply, hJ.inner_apply, ← conformalLambda_apply]
      ring
    simp only [D, Finset.sum_sub_distrib, hA, hB]
    ring
  have hD_eq (a c : TangentSpace I x) :
      D a c = ((-2 * trP + (n - 4) * conformalLambda I p x) / n) * kahlerOmega J x a c := by
    have hs := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hD_prop a c (b i) (J x (b i))
    have hLHS : ∑ i, D a c * kahlerOmega J x (b i) (J x (b i)) = n * D a c := by
      have h1 (i) : D a c * kahlerOmega J x (b i) (J x (b i)) = D a c := by
        rw [kahlerOmega_J_right hJ, b.inner_eq_one, mul_one]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    rw [hLHS, ← Finset.sum_mul, hD_tr] at hs
    field_simp [hn0]
    linarith
  let c' : ℝ := (2 * trP + 4 * conformalLambda I p x) / n
  have hbeta_c' (a c : TangentSpace I x) :
      kahlerConformalBeta J p x a c =
        -2 * kahlerConformalQ2 J p x a c + c' * kahlerOmega J x a c := by
    have hd : kahlerConformalBeta J p x a c = kahlerConformalAlpha J p x a c - D a c := by
      dsimp only [D]; ring
    rw [hd, halpha_eq, hD_eq]
    dsimp only [c']
    field_simp [hn0]
    ring
  have hbianchi (u' v' w z : TangentSpace I x) :
      (conformalLambda I p x + c') *
        (kahlerOmega J x u' v' * kahlerOmega J x w z +
          kahlerOmega J x v' w * kahlerOmega J x u' z +
          kahlerOmega J x w u' * kahlerOmega J x v' z) = 0 := by
    have hcy := (leviCivitaConnection I M).riemannCurvatureTensor_cyclic_eq_zero htor x u' v' w z
    rw [riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv,
      riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv,
      riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv,
      kahlerConformalP2_symm hp x v' u', kahlerConformalP2_symm hp x w v',
      kahlerConformalP2_symm hp x u' w, real_inner_comm v' u', real_inner_comm w v',
      real_inner_comm u' w, hQ_skew v' u', hQ_skew w v', hQ_skew u' w,
      kahlerOmega_swap hJ x v' u', kahlerOmega_swap hJ x w v', kahlerOmega_swap hJ x u' w,
      halpha_eq u' v', halpha_eq v' w, halpha_eq w u', hbeta_c' w z, hbeta_c' u' z, hbeta_c' v' z]
      at hcy
    linarith
  let w₀ : TangentSpace I x := b ⟨0, by
    rw [TauCeti.finrank_tangentSpace]; omega⟩
  have hcontr := Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦
    hbianchi (b i) (J x w₀) w₀ (J x (b i))
  have h1 : ∑ i, kahlerOmega J x (b i) (J x w₀) * kahlerOmega J x w₀ (J x (b i)) =
      -kahlerOmega J x (J x w₀) w₀ := by
    have ht (i) : kahlerOmega J x (b i) (J x w₀) * kahlerOmega J x w₀ (J x (b i)) =
        ⟪w₀, b i⟫ * ⟪b i, w₀⟫ := by
      rw [kahlerOmega_J_right hJ, kahlerOmega_J_right hJ, real_inner_comm (b i) w₀]
    simp_rw [ht, b.sum_inner_mul_inner, kahlerOmega_J_left, neg_neg]
  have h2 : ∑ i, kahlerOmega J x (J x w₀) w₀ * kahlerOmega J x (b i) (J x (b i)) =
      n * kahlerOmega J x (J x w₀) w₀ := by
    have ht (i) : kahlerOmega J x (J x w₀) w₀ * kahlerOmega J x (b i) (J x (b i)) =
        kahlerOmega J x (J x w₀) w₀ := by
      rw [kahlerOmega_J_right hJ, b.inner_eq_one, mul_one]
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have h3 : ∑ i, kahlerOmega J x w₀ (b i) * kahlerOmega J x (J x w₀) (J x (b i)) =
      -kahlerOmega J x (J x w₀) w₀ := by
    have ht (i) : kahlerOmega J x w₀ (b i) * kahlerOmega J x (J x w₀) (J x (b i)) =
        ⟪J x w₀, b i⟫ * ⟪b i, J x w₀⟫ := by
      rw [kahlerOmega_apply, kahlerOmega_J_right hJ, real_inner_comm (J x w₀) (b i)]
    simp_rw [ht, b.sum_inner_mul_inner, hJ.inner_apply, kahlerOmega_J_left, neg_neg]
  simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hcontr
  rw [h1, h2, h3, kahlerOmega_J_left, b.inner_eq_one] at hcontr
  have hc'_neg : c' = -conformalLambda I p x := by
    have hmul : (conformalLambda I p x + c') * (-(n - 2)) = 0 := by linarith
    have hn2 : -(n - 2) ≠ 0 := by dsimp only [n]; linarith
    linarith [(mul_eq_zero.mp hmul).resolve_right hn2]
  rw [hbeta_c' u v, hc'_neg]
  ring

/-- **Theorem 1.4 (`lines 188–207`)**: on a real `n`-dimensional Kähler manifold `(M, J, g)` with
`4 ≤ n`, if a smooth function `p : M → ℝ` produces a complex conformal connection of zero
curvature, then the Kähler Bochner curvature tensor `kahlerBochnerTensor J` vanishes identically. -/
theorem theorem_1_4
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E) {p : M → ℝ} (hp : ContMDiff I 𝓘(ℝ) ∞ p)
    (hcurv : let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
      (complexConformalConnection J p).curvatureTensor = 0)
    (x : M) (u v w : TangentSpace I x) :
    kahlerBochnerTensor J x u v w = 0 := by
  have hJ := hK.isRiemannianHermitian
  have hQ_skew : ∀ a c, kahlerConformalQ2 J p x a c = -kahlerConformalQ2 J p x c a := fun a c ↦ by
    linarith [kahlerConformalQ2_skew_of_curv_eq_zero hK hdim hp hcurv x a c]
  have hbeta (a c : TangentSpace I x) :
      kahlerConformalBeta J p x a c =
        -2 * kahlerConformalQ2 J p x a c - conformalLambda I p x * kahlerOmega J x a c :=
    kahlerConformalBeta_of_curv_eq_zero hK hdim hp hcurv x a c
  have halpha (a c : TangentSpace I x) :
      kahlerConformalAlpha J p x a c =
        -2 * kahlerConformalQ2 J p x a c + conformalLambda I p x * kahlerOmega J x a c := by
    rw [kahlerConformalAlpha_eq hJ, hQ_skew c a]
    ring
  have hRm_sim (a c d e : TangentSpace I x) :
      (leviCivitaConnection I M).riemannCurvatureTensor x a c d e =
        kahlerConformalP2 J p x c d * ⟪a, e⟫ - kahlerConformalP2 J p x a d * ⟪c, e⟫ +
          ⟪c, d⟫ * kahlerConformalP2 J p x a e - ⟪a, d⟫ * kahlerConformalP2 J p x c e +
          kahlerConformalQ2 J p x c d * kahlerOmega J x a e -
          kahlerConformalQ2 J p x a d * kahlerOmega J x c e +
          kahlerOmega J x c d * kahlerConformalQ2 J p x a e -
          kahlerOmega J x a d * kahlerConformalQ2 J p x c e -
          2 * (kahlerConformalQ2 J p x a c * kahlerOmega J x d e +
            kahlerOmega J x a c * kahlerConformalQ2 J p x d e) := by
    rw [riemannCurvatureTensor_eq_of_complexConformal_eq_zero hK hp hcurv, halpha a c, hbeta d e]
    ring
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  let n : ℝ := (Module.finrank ℝ E : ℝ)
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) : ℝ) = n := by
    rw [Fintype.card_fin]; rfl
  let trP : ℝ := ∑ i, kahlerConformalP2 J p x (b i) (b i)
  let pOpLM (a : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ kahlerConformalP2 J p x a c
      map_add' := fun c₁ c₂ ↦ by
        rw [← inner_kahlerConformalPOp_left, ← inner_kahlerConformalPOp_left,
          ← inner_kahlerConformalPOp_left, inner_add_right]
      map_smul' := fun k c ↦ by
        rw [← inner_kahlerConformalPOp_left, ← inner_kahlerConformalPOp_left,
          real_inner_smul_right, smul_eq_mul]; rfl }
  have hpOpLM (a c : TangentSpace I x) : pOpLM a c = kahlerConformalP2 J p x a c := rfl
  let q2LM (a : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ := kahlerConformalQ2LinearLeft J p x a
  have hq2LM (a c : TangentSpace I x) : q2LM a c = kahlerConformalQ2 J p x c a := rfl
  have hRic (a c : TangentSpace I x) :
      (leviCivitaConnection I M).ricciTensor x a c =
        (n + 4) * kahlerConformalP2 J p x a c + trP * ⟪a, c⟫ := by
    rw [ricciTensor_eq_sum_riemannCurvatureTensor _ x b]
    simp_rw [hRm_sim]
    have h1 : ∑ i, kahlerConformalP2 J p x a c * ⟪b i, b i⟫ =
        n * kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerConformalP2 J p x a c * ⟪b i, b i⟫ = kahlerConformalP2 J p x a c := by
        rw [b.inner_eq_one, mul_one]
      simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    have h2 : ∑ i, kahlerConformalP2 J p x (b i) c * ⟪a, b i⟫ = kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerConformalP2 J p x (b i) c * ⟪a, b i⟫ =
          ⟪a, b i⟫ * pOpLM c (b i) := by
        rw [kahlerConformalP2_symm hp x (b i) c, hpOpLM, mul_comm]
      simp_rw [ht, sum_inner_mul_linear b (pOpLM c) a, hpOpLM, kahlerConformalP2_symm hp x c a]
    have h3 : ∑ i, ⟪a, c⟫ * kahlerConformalP2 J p x (b i) (b i) = trP * ⟪a, c⟫ := by
      rw [← Finset.mul_sum]; ring
    have h4 : ∑ i, ⟪b i, c⟫ * kahlerConformalP2 J p x a (b i) = kahlerConformalP2 J p x a c := by
      have ht (i) : ⟪b i, c⟫ * kahlerConformalP2 J p x a (b i) = ⟪c, b i⟫ * pOpLM a (b i) := by
        rw [real_inner_comm (b i) c, hpOpLM]
      simp_rw [ht, sum_inner_mul_linear b (pOpLM a) c, hpOpLM]
    have h5 : ∑ i, kahlerConformalQ2 J p x a c * kahlerOmega J x (b i) (b i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [kahlerOmega_apply, hJ.inner_apply_self, mul_zero]
    have h6 : ∑ i, kahlerConformalQ2 J p x (b i) c * kahlerOmega J x a (b i) =
        -kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerConformalQ2 J p x (b i) c * kahlerOmega J x a (b i) =
          ⟪J x a, b i⟫ * q2LM c (b i) := by
        rw [kahlerOmega_apply, hq2LM]; ring
      simp_rw [ht, sum_inner_mul_linear b (q2LM c) (J x a), hq2LM, hQ_skew (J x a) c,
        kahlerConformalQ2_J_right hK hp, kahlerConformalP2_symm hp x c a]
    have h7 : ∑ i, kahlerOmega J x a c * kahlerConformalQ2 J p x (b i) (b i) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : kahlerConformalQ2 J p x (b i) (b i) = 0 := by
        linarith [hQ_skew (b i) (b i)]
      rw [h0, mul_zero]
    have h8 : ∑ i, kahlerOmega J x (b i) c * kahlerConformalQ2 J p x a (b i) =
        -kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerOmega J x (b i) c * kahlerConformalQ2 J p x a (b i) =
          ⟪J x c, b i⟫ * q2LM a (b i) := by
        rw [kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm (b i) (J x c), hq2LM,
          hQ_skew a (b i)]
        ring
      simp_rw [ht, sum_inner_mul_linear b (q2LM a) (J x c), hq2LM, hQ_skew (J x c) a,
        kahlerConformalQ2_J_right hK hp]
    have h9 : ∑ i, kahlerConformalQ2 J p x (b i) a * kahlerOmega J x c (b i) =
        -kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerConformalQ2 J p x (b i) a * kahlerOmega J x c (b i) =
          ⟪J x c, b i⟫ * q2LM a (b i) := by
        rw [kahlerOmega_apply, hq2LM]; ring
      simp_rw [ht, sum_inner_mul_linear b (q2LM a) (J x c), hq2LM, hQ_skew (J x c) a,
        kahlerConformalQ2_J_right hK hp]
    have h10 : ∑ i, kahlerOmega J x (b i) a * kahlerConformalQ2 J p x c (b i) =
        -kahlerConformalP2 J p x a c := by
      have ht (i) : kahlerOmega J x (b i) a * kahlerConformalQ2 J p x c (b i) =
          ⟪J x a, b i⟫ * q2LM c (b i) := by
        rw [kahlerOmega_apply, hJ.inner_apply_left, real_inner_comm (b i) (J x a), hq2LM,
          hQ_skew c (b i)]
        ring
      simp_rw [ht, sum_inner_mul_linear b (q2LM c) (J x a), hq2LM, hQ_skew (J x a) c,
        kahlerConformalQ2_J_right hK hp, kahlerConformalP2_symm hp x c a]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, ← Finset.mul_sum, Finset.sum_add_distrib, h9, h10]
    ring
  have hScal : (leviCivitaConnection I M).scalarCurvature x = 2 * (n + 2) * trP := by
    rw [scalarCurvature_eq_sum _ x b]
    simp_rw [hRic, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum1 : ∑ i, ⟪b i, b i⟫ = n := by
      simp_rw [b.inner_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    rw [hsum1]
    change (n + 4) * trP + trP * n = _
    ring
  have hn_pos : (4 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by exact_mod_cast hdim
  have hn2 : 2 * (n + 2) ≠ 0 := by dsimp only [n]; linarith
  have hn4 : n + 4 ≠ 0 := by dsimp only [n]; linarith
  have htr_L : trP = -kahlerBochnerScalarL I M x := by
    rw [kahlerBochnerScalarL_def, hScal]
    dsimp only [n]
    field_simp [hn2]
  have hP2_eq_L (a c : TangentSpace I x) : kahlerConformalP2 J p x a c = -kahlerBochnerL x a c := by
    have hr := hRic a c
    rw [htr_L] at hr
    rw [kahlerBochnerL_def, hr]
    dsimp only [n]
    field_simp [hn4]
    ring
  have hQ2_eq_M (a c : TangentSpace I x) :
      kahlerConformalQ2 J p x a c = -kahlerBochnerM J x a c := by
    have h0 := kahlerConformalQ2_J_right hK hp x a (J x c)
    rw [J.apply_apply,
      show kahlerConformalQ2 J p x a (-c) = -kahlerConformalQ2 J p x a c from
        by simp only [kahlerConformalQ2_def, kahlerOmega_apply, inner_neg_right]; ring,
      hP2_eq_L] at h0
    dsimp only at h0
    rw [← kahlerBochnerM_apply J x a c] at h0
    linarith
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [inner_zero_left, ← kahlerBochnerCov_apply, kahlerBochnerCov_eq hJ, hRm_sim u v w z,
    hP2_eq_L v w, hP2_eq_L u w, hP2_eq_L u z, hP2_eq_L v z,
    hQ2_eq_M v w, hQ2_eq_M u w, hQ2_eq_M u z, hQ2_eq_M v z, hQ2_eq_M u v, hQ2_eq_M w z]
  ring

/-- Existential form of `Theorem 1.4` (`lines 189–198`): if on a real `n`-dimensional (`4 ≤ n`)
Kähler manifold `(M, J, g)` there exists a smooth `p : M → ℝ` whose `complexConformalConnection`
has zero curvature, then `kahlerBochnerTensor J` vanishes identically. -/
theorem theorem_1_4_exists
    {J : SmoothAlmostComplexStructure I M} (hK : J.IsKahlerStructure)
    (hdim : 4 ≤ Module.finrank ℝ E)
    (hex : ∃ (p : M → ℝ) (hp : ContMDiff I 𝓘(ℝ) ∞ p),
      let _ := contMDiffCovariantDerivative_complexConformalConnection J hp
      (complexConformalConnection J p).curvatureTensor = 0)
    (x : M) (u v w : TangentSpace I x) :
    kahlerBochnerTensor J x u v w = 0 := by
  rcases hex with ⟨p, hp, hcurv⟩
  exact theorem_1_4 hK hdim hp hcurv x u v w

end Theorem14

/-! ### 4-Dimensional Flat Kähler (`p = 0`) Check -/

section FlatKahler4DWitness

private def rot4CLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearMap.toContinuousLinearMap
    { toFun v := WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2]
      map_add' u v := by
        ext i
        fin_cases i
        · simp; ring
        · simp
        · simp; ring
        · simp
      map_smul' c v := by
        ext i
        fin_cases i <;> simp }

private theorem rot4CLM_apply (v : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) :
    rot4CLM v i = match i with | 0 => -v 1 | 1 => v 0 | 2 => -v 3 | 3 => v 2 := by
  fin_cases i <;> rfl

private theorem rot4CLM_sq (v : EuclideanSpace ℝ (Fin 4)) : rot4CLM (rot4CLM v) = -v := by
  ext i
  fin_cases i <;> simp [rot4CLM_apply]

private theorem inner_rot4CLM (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (rot4CLM u) (rot4CLM v) = inner ℝ u v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four,
    rot4CLM_apply, star_trivial]
  ring

/-- Standard flat Kähler almost complex structure `J(v₀, v₁, v₂, v₃) = (-v₁, v₀, -v₃, v₂)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def flatKahler4 : SmoothAlmostComplexStructure 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    (EuclideanSpace ℝ (Fin 4)) :=
  SmoothAlmostComplexStructure.const rot4CLM rot4CLM_sq

private theorem flatKahler4_apply (x : EuclideanSpace ℝ (Fin 4))
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) :
    flatKahler4 x v = rot4CLM v :=
  SmoothAlmostComplexStructure.const_apply rot4CLM rot4CLM_sq x v

private theorem isKahlerStructure_flatKahler4 : flatKahler4.IsKahlerStructure := by
  rw [SmoothAlmostComplexStructure.isKahlerStructure_iff]
  refine ⟨fun x u v ↦ ?_, fun x u v ↦ ?_⟩
  · rw [flatKahler4_apply, flatKahler4_apply]
    exact inner_rot4CLM u v
  · let a : EuclideanSpace ℝ (Fin 4) := v
    let V : Π y : EuclideanSpace ℝ (Fin 4),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y := fun _ ↦ a
    have hV : MDiffAt (T% V) x :=
      ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := V)).2
        contDiff_const).mdifferentiableAt (by simp)
    have hJm := flatKahler4.toEndomorphism.contMDiff.mdifferentiableAt (x := x) (by simp)
    have h1 := (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))).hom_apply
      (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4))) hJm hV u
    have hV0 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) V x u = 0 := by
      rw [TauCeti.Manifold.leviCivitaConnection_const_model_space a x, zero_apply]
    have hJV_eq : (fun y ↦ flatKahler4.toEndomorphism y (V y)) =
        fun _ ↦ rot4CLM a := funext fun y ↦ flatKahler4_apply y a
    have hJV0 : leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4)) (fun y ↦ flatKahler4.toEndomorphism y (V y)) x u = 0 := by
      rw [hJV_eq, TauCeti.Manifold.leviCivitaConnection_const_model_space (rot4CLM a) x,
        zero_apply]
    rw [hV0, hJV0, map_zero, sub_self] at h1
    exact h1

/-- **Flat `4`-dimensional check for `Theorem 1.4`**: on `EuclideanSpace ℝ (Fin 4)` with
`flatKahler4` and constant `p = 0`, all hypotheses of `Theorem 1.4` hold and `kahlerBochnerTensor`
vanishes (see `curvedKahler4_theorem_1_4_witness` in `KahlerCurvedModel.lean` for the genuinely
curved `4`-dimensional joint witness). -/
theorem flatKahler4_nonvacuity :
    4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) ∧
      flatKahler4.IsKahlerStructure ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞
        (fun _ : EuclideanSpace ℝ (Fin 4) ↦ (0 : ℝ)) ∧
      (let _ := contMDiffCovariantDerivative_complexConformalConnection flatKahler4
        (contMDiff_const : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ (fun _ ↦ (0 : ℝ)))
       (complexConformalConnection flatKahler4 (fun _ ↦ 0)).curvatureTensor = 0) ∧
      ∀ (x : EuclideanSpace ℝ (Fin 4))
        (u v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x),
        kahlerBochnerTensor flatKahler4 x u v w = 0 := by
  have hdim : 4 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hK : flatKahler4.IsKahlerStructure := isKahlerStructure_flatKahler4
  let p₀ : EuclideanSpace ℝ (Fin 4) → ℝ := fun _ ↦ 0
  have hp0 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ p₀ := contMDiff_const
  let _ := contMDiffCovariantDerivative_complexConformalConnection flatKahler4 hp0
  have hcurv0 : (complexConformalConnection flatKahler4 p₀).curvatureTensor = 0 := by
    ext x u v w
    rw [curvatureTensor_complexConformalConnection hK hp0 x u v w]
    have hgrad0 : mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p₀ = 0 := mgradient_const (0 : ℝ)
    have hq0 : kahlerGradQ flatKahler4 p₀ = 0 := by
      funext y
      rw [kahlerGradQ_apply, hgrad0, Pi.zero_apply]
      dsimp only
      exact (flatKahler4.toEndomorphism y).map_zero
    have hlam0 : conformalLambda 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) p₀ x = 0 := by
      rw [conformalLambda_apply, hgrad0, Pi.zero_apply, inner_zero_left]
    have hLC0 : (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))).curvatureTensor x u v w = 0 := by
      rw [TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]; simp
    have hP0 (a b) : kahlerConformalP2 flatKahler4 p₀ x a b = 0 := by
      rw [kahlerConformalP2_def, hessian_const 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), hgrad0, hq0, hlam0]
      simp
    have hPOp0 (a) : kahlerConformalPOp flatKahler4 p₀ x a = 0 := by
      rw [kahlerConformalPOp_def, hgrad0, hq0, hlam0, CovariantDerivative.zero]; simp
    have hQ0 (a b) : kahlerConformalQ2 flatKahler4 p₀ x a b = 0 := by
      rw [kahlerConformalQ2_def, hgrad0, hq0, hlam0, CovariantDerivative.zero]; simp
    have hQOp0 (a) : kahlerConformalQOp flatKahler4 p₀ x a = 0 := by
      rw [kahlerConformalQOp_def, hgrad0, hq0, hlam0, CovariantDerivative.zero]; simp
    have hA0 : kahlerConformalAlpha flatKahler4 p₀ x u v = 0 := by
      rw [kahlerConformalAlpha_apply, hq0, CovariantDerivative.zero]; simp
    have hBOp0 : kahlerConformalBetaOp flatKahler4 p₀ x w = 0 := by
      rw [kahlerConformalBetaOp_def, hgrad0, hq0]; simp
    rw [hLC0, hP0, hP0, hPOp0, hPOp0, hQ0, hQ0, hQOp0, hQOp0, hA0, hBOp0]
    simp
  exact ⟨hdim, hK, hp0, hcurv0, theorem_1_4 hK hdim hp0 hcurv0⟩

end FlatKahler4DWitness

end Papers.arxiv_2105_09231

end
