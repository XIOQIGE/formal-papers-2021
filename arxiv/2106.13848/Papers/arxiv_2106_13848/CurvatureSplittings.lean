module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.DoubleForm.Splitting
public import Papers.arxiv_2106_13848.CurvatureObjects
public import TauCeti.Analysis.InnerProductSpace.Orientation
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature

import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Curvature Splittings and Witnesses for the Generalized Thorpe Inequality

Lean 4 formalization (under standard Lean axioms) of Section 2.3 ("Star Operators") of Brian
Klatt, *A Generalization of Thorpe's Inequality* (`main.tex`,
`arXiv:2106.13848v1`, lines 116–134), together with Parseval / `evalRight` lemmas for
Section 3.1 and intended-domain witnesses on flat `ℝ⁴` and the round `4k`-sphere `S^{4k}`.

## Main declarations

* `Papers.arxiv_2106_13848.finrank_tangentSpace_four_mul`, `finrank_fiber_eq`,
  `finrank_fiber_four_mul`: middle-degree dimension identities for `4k`-manifolds and rank-`4k`
  vector bundles.
* `Papers.arxiv_2106_13848.curvaturePowerPosLeft`, `curvaturePowerNegLeft`,
  `curvaturePower_two_way_decomp`, `curvaturePower_norm_sq_eq_add_posNegLeft`: two-way left
  self-dual / anti-self-dual splitting of `R^k` on a `4k`-manifold.
* `Papers.arxiv_2106_13848.curvaturePowerPosPos`, `curvaturePowerPosNeg`,
  `curvaturePowerNegPos`, `curvaturePowerNegNeg`, `curvaturePower_four_way_decomp`,
  `curvaturePower_norm_sq_eq_four_way`, `curvaturePower_volumeEquiv_wedge_self`,
  `curvaturePower_hodgeStar_eq_self_iff`: four-way splitting of `R^k` when the bundle also has
  oriented rank `4k`.
* `Papers.arxiv_2106_13848.curvaturePowerPosLeft_evalRight_eq`,
  `curvaturePowerNegLeft_evalRight_eq`, `curvaturePower_evalRight_volumeEquiv_wedge_self`,
  `curvaturePower_evalRightForm_wedge_self_apply`,
  `curvaturePowerPosLeft_norm_sq_eq_sum_evalRight`,
  `curvaturePowerNegLeft_norm_sq_eq_sum_evalRight`,
  `curvaturePower_sum_volumeEquiv_wedge_evalRight`: right-evaluation and Parseval identities
  over an orthonormal fiber basis.
* `Papers.arxiv_2106_13848.curvatureBiForm_euclideanSpace_four_eq_zero`,
  `curvatureBiForm_sphere_eval`, `curvatureBiForm_sphere_isCurvatureStructure`: flat `ℝ⁴` and
  round `S^{4k}` curvature witnesses.

## Source correspondence

Corresponds to `main.tex`, Section 2.3 (`lines 116–134`,
Eq. `\eqref{wedgesquare2}`):
* Dimension helpers: `finrank_tangentSpace_four_mul`, `finrank_fiber_eq`,
  `finrank_fiber_four_mul`.
* Two-way and four-way splittings: `curvaturePowerPosLeft`, `curvaturePowerNegLeft`,
  `curvaturePower_two_way_decomp`, `curvaturePower_norm_sq_eq_add_posNegLeft`,
  `curvaturePowerPosPos`, `curvaturePowerPosNeg`, `curvaturePowerNegPos`, `curvaturePowerNegNeg`,
  `curvaturePower_four_way_decomp`, `curvaturePower_norm_sq_posLeft_eq_add`,
  `curvaturePower_norm_sq_negLeft_eq_add`, `curvaturePower_norm_sq_eq_four_way`,
  `curvaturePower_volumeEquiv_wedge_self`, `curvaturePower_hodgeStar_eq_self_iff`.
* Fiber Parseval and `evalRight` bridges: `curvaturePowerPosLeft_evalRight_eq`,
  `curvaturePowerNegLeft_evalRight_eq`, `curvaturePower_evalRight_volumeEquiv_wedge_self`,
  `curvaturePower_evalRightForm_wedge_self_apply`, `curvaturePower_norm_sq_eq_sum_evalRight`,
  `curvaturePowerPosLeft_norm_sq_eq_sum_evalRight`,
  `curvaturePowerNegLeft_norm_sq_eq_sum_evalRight`,
  `curvaturePower_sum_volumeEquiv_wedge_evalRight`.
* Witnesses: `curvatureBiForm_euclideanSpace_four_eq_zero`, `curvatureBiForm_sphere_eval`,
  `curvatureBiForm_sphere_isCurvatureStructure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

/-! ### Section 2.3: Star Operators and Dimension Helpers -/

section DimensionHelpers

/-- Dimension helper for a `4k`-manifold:
`2 * k + 2 * k = Module.finrank ℝ (TangentSpace I x)`. -/
theorem finrank_tangentSpace_four_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    2 * k + 2 * k = Module.finrank ℝ (TangentSpace I x) := by
  rw [oM.finrank_tangentSpace_eq x, Fintype.card_fin]
  omega

/-- Fiber dimension helper: `Module.finrank ℝ (ξ x) = Module.finrank ℝ F`. -/
theorem finrank_fiber_eq {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : B → Type*} [TopologicalSpace (TotalSpace F ξ)]
    [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
    [FiberBundle F ξ] [VectorBundle ℝ F ξ] (x : B) :
    Module.finrank ℝ (ξ x) = Module.finrank ℝ F :=
  VectorBundle.finrank_eq ℝ F ξ x

/-- Dimension helper for a rank-`4k` vector bundle:
`2 * k + 2 * k = Module.finrank ℝ (ξ x)`. -/
theorem finrank_fiber_four_mul {B : Type*} [TopologicalSpace B]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ξ : B → Type*} [TopologicalSpace (TotalSpace F ξ)]
    [∀ x, TopologicalSpace (ξ x)] [∀ x, AddCommGroup (ξ x)] [∀ x, Module ℝ (ξ x)]
    [FiberBundle F ξ] [VectorBundle ℝ F ξ] {k : ℕ}
    (hdimF : Module.finrank ℝ F = 4 * k) (x : B) :
    2 * k + 2 * k = Module.finrank ℝ (ξ x) := by
  rw [finrank_fiber_eq (F := F) x, hdimF]
  omega

end DimensionHelpers

section StarOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- Left self-dual part `(R^k)⁺` of `curvaturePower cov hcov k x` with respect to an orientation
`oM` of the `4k`-manifold `M` (available for arbitrary fiber rank `l`). -/
def curvaturePowerPosLeft (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  BiForm.posLeftPart (oM.orientationAt x) (finrank_tangentSpace_four_mul oM x)
    (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerPosLeft`. -/
theorem curvaturePowerPosLeft_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    curvaturePowerPosLeft cov hcov oM x =
      BiForm.posLeftPart (oM.orientationAt x) (finrank_tangentSpace_four_mul oM x)
        (curvaturePower cov hcov k x) := by rfl

/-- Left anti-self-dual part `(R^k)⁻` of `curvaturePower cov hcov k x` with respect to an
orientation `oM` of the `4k`-manifold `M` (available for arbitrary fiber rank `l`). -/
def curvaturePowerNegLeft (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  BiForm.negLeftPart (oM.orientationAt x) (finrank_tangentSpace_four_mul oM x)
    (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerNegLeft`. -/
theorem curvaturePowerNegLeft_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    curvaturePowerNegLeft cov hcov oM x =
      BiForm.negLeftPart (oM.orientationAt x) (finrank_tangentSpace_four_mul oM x)
        (curvaturePower cov hcov k x) := by rfl

/-- Two-way orthogonal decomposition `R^k = (R^k)⁺ + (R^k)⁻` on a `4k`-manifold. -/
theorem curvaturePower_two_way_decomp (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    curvaturePower cov hcov k x =
      curvaturePowerPosLeft cov hcov oM x + curvaturePowerNegLeft cov hcov oM x := by
  let _ := oM.fact_finrank_tangentSpace x
  exact (BiForm.posLeftPart_add_negLeftPart (oM.orientationAt x)
    (finrank_tangentSpace_four_mul oM x) (curvaturePower cov hcov k x)).symm

/-- Two-way norm-squared decomposition `‖R^k‖^2 = ‖(R^k)⁺‖^2 + ‖(R^k)⁻‖^2`. -/
theorem curvaturePower_norm_sq_eq_add_posNegLeft (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePower cov hcov k x‖ ^ 2 =
      ‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2 + ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2 := by
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  exact BiForm.norm_sq_eq_add_posNegLeft (oM.orientationAt x)
    (finrank_tangentSpace_four_mul oM x) (even_two_mul k) (curvaturePower cov hcov k x)

/-- The `(+, +)` component `(R^k)⁺₊` in the four-way splitting of `R^k`. -/
def curvaturePowerPosPos (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.posPosPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
    (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerPosPos`. -/
theorem curvaturePowerPosPos_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    curvaturePowerPosPos cov hcov oM oξ hdimF x =
      BiForm.posPosPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
        (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x) := by rfl

/-- The `(+, -)` component `(R^k)⁺₋` in the four-way splitting of `R^k`. -/
def curvaturePowerPosNeg (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.posNegPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
    (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerPosNeg`. -/
theorem curvaturePowerPosNeg_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    curvaturePowerPosNeg cov hcov oM oξ hdimF x =
      BiForm.posNegPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
        (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x) := by rfl

/-- The `(-, +)` component `(R^k)⁻₊` in the four-way splitting of `R^k`. -/
def curvaturePowerNegPos (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.negPosPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
    (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerNegPos`. -/
theorem curvaturePowerNegPos_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    curvaturePowerNegPos cov hcov oM oξ hdimF x =
      BiForm.negPosPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
        (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x) := by rfl

/-- The `(-, -)` component `(R^k)⁻₋` in the four-way splitting of `R^k`. -/
def curvaturePowerNegNeg (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    BiForm ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.negNegPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
    (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x)

/-- Definitional unfolding of `curvaturePowerNegNeg`. -/
theorem curvaturePowerNegNeg_def (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    curvaturePowerNegNeg cov hcov oM oξ hdimF x =
      BiForm.negNegPart (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
        (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x) := by rfl

/-- Four-way orthogonal decomposition `R^k = (R^k)⁺₊ + (R^k)⁺₋ + (R^k)⁻₊ + (R^k)⁻₋`. -/
theorem curvaturePower_four_way_decomp (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    curvaturePower cov hcov k x =
      curvaturePowerPosPos cov hcov oM oξ hdimF x +
        curvaturePowerPosNeg cov hcov oM oξ hdimF x +
        curvaturePowerNegPos cov hcov oM oξ hdimF x +
        curvaturePowerNegNeg cov hcov oM oξ hdimF x :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  (BiForm.posPosPart_add_posNegPart_add_negPosPart_add_negNegPart (oM.orientationAt x)
    (oξ x) (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x)
    (curvaturePower cov hcov k x)).symm

/-- Norm-squared decomposition of the left self-dual part:
`‖(R^k)⁺‖^2 = ‖(R^k)⁺₊‖^2 + ‖(R^k)⁺₋‖^2`. -/
theorem curvaturePower_norm_sq_posLeft_eq_add (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2 =
      ‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerPosNeg cov hcov oM oξ hdimF x‖ ^ 2 :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.norm_sq_posLeftPart_eq_add (oM.orientationAt x) (oξ x)
    (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x) (even_two_mul k)
    (curvaturePower cov hcov k x)

/-- Norm-squared decomposition of the left anti-self-dual part:
`‖(R^k)⁻‖^2 = ‖(R^k)⁻₊‖^2 + ‖(R^k)⁻₋‖^2`. -/
theorem curvaturePower_norm_sq_negLeft_eq_add (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2 =
      ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2 :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.norm_sq_negLeftPart_eq_add (oM.orientationAt x) (oξ x)
    (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x) (even_two_mul k)
    (curvaturePower cov hcov k x)

/-- Four-way norm-squared decomposition
`‖R^k‖^2 = ‖(R^k)⁺₊‖^2 + ‖(R^k)⁺₋‖^2 + ‖(R^k)⁻₊‖^2 + ‖(R^k)⁻₋‖^2`. -/
theorem curvaturePower_norm_sq_eq_four_way (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePower cov hcov k x‖ ^ 2 =
      ‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerPosNeg cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2 := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  have h1 := curvaturePower_norm_sq_eq_add_posNegLeft cov hcov oM x
  have h2 := curvaturePower_norm_sq_posLeft_eq_add cov hcov oM oξ hdimF x
  have h3 := curvaturePower_norm_sq_negLeft_eq_add cov hcov oM oξ hdimF x
  dsimp only at h1 h2 h3 ⊢
  linarith

/-- Wedge-square identity for `R^k` on a rank-`4k` oriented bundle over an oriented
`4k`-manifold: `vol ((R^k) ∧ (R^k)) = ‖(R^k)⁺₊‖^2 - ‖(R^k)⁺₋‖^2 - ‖(R^k)⁻₊‖^2 + ‖(R^k)⁻₋‖^2`. -/
theorem curvaturePower_volumeEquiv_wedge_self (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    BiForm.volumeEquiv (oM.orientationAt x) (oξ x)
        (BiForm.ofEq (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x)
          (BiForm.wedge ℝ (TangentSpace I x) (ξ x) (2 * k) (2 * k) (2 * k) (2 * k)
            (curvaturePower cov hcov k x) (curvaturePower cov hcov k x))) =
      ‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 -
        ‖curvaturePowerPosNeg cov hcov oM oξ hdimF x‖ ^ 2 -
        ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2 +
        ‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2 :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.volumeEquiv_wedge_self (oM.orientationAt x) (oξ x)
    (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x) (even_two_mul k)
    (even_two_mul k) (curvaturePower cov hcov k x)

/-- Self-duality criterion for `R^k`: `⋆(R^k) = R^k ↔ (R^k)⁺₋ = 0 ∧ (R^k)⁻₊ = 0`. -/
theorem curvaturePower_hodgeStar_eq_self_iff (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k)))
    (oξ : TauCeti.VectorBundleOrientation F ξ (Fin (4 * k)))
    (hdimF : Module.finrank ℝ F = 4 * k) (x : M) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
    BiForm.hodgeStar (oM.orientationAt x) (oξ x)
        (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x)
        (curvaturePower cov hcov k x) = curvaturePower cov hcov k x ↔
      curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0 ∧
        curvaturePowerNegPos cov hcov oM oξ hdimF x = 0 :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (Module.finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  BiForm.hodgeStar_eq_self_iff (oM.orientationAt x) (oξ x)
    (finrank_tangentSpace_four_mul oM x) (finrank_fiber_four_mul hdimF x) (even_two_mul k)
    (even_two_mul k) (curvaturePower cov hcov k x)

/-- Right evaluation commutes with the left self-dual splitting of `curvaturePower`:
`((R^k)⁺).evalRight w = (R^k.evalRight w)⁺`. -/
theorem curvaturePowerPosLeft_evalRight_eq (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (w : Fin (2 * k) → ξ x) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (curvaturePowerPosLeft cov hcov oM x).evalRight w =
      (oM.orientationAt x).selfDualPart (finrank_tangentSpace_four_mul oM x)
        ((curvaturePower cov hcov k x).evalRight w) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  BiForm.evalRight_posLeftPart (oM.orientationAt x)
    (finrank_tangentSpace_four_mul oM x) (curvaturePower cov hcov k x) w

/-- Right evaluation commutes with the left anti-self-dual splitting of `curvaturePower`:
`((R^k)⁻).evalRight w = (R^k.evalRight w)⁻`. -/
theorem curvaturePowerNegLeft_evalRight_eq (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (w : Fin (2 * k) → ξ x) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (curvaturePowerNegLeft cov hcov oM x).evalRight w =
      (oM.orientationAt x).antiSelfDualPart (finrank_tangentSpace_four_mul oM x)
        ((curvaturePower cov hcov k x).evalRight w) :=
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  BiForm.evalRight_negLeftPart (oM.orientationAt x)
    (finrank_tangentSpace_four_mul oM x) (curvaturePower cov hcov k x) w

/-- Pointwise wedge-square identity for `R^k` evaluated at `w : Fin (2 * k) → ξ x`:
`vol (R^k(w) ∧ R^k(w)) = ‖((R^k)⁺)(w)‖^2 - ‖((R^k)⁻)(w)‖^2`. -/
theorem curvaturePower_evalRight_volumeEquiv_wedge_self
    (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (w : Fin (2 * k) → ξ x) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (oM.orientationAt x).volumeEquiv
        (LinearEquiv.ofEq (⋀[ℝ]^(2 * k + 2 * k) (TangentSpace I x))
          (⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x))
          (congrArg (fun d ↦ ⋀[ℝ]^d (TangentSpace I x))
            (finrank_tangentSpace_four_mul oM x))
          (exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k)
            ((curvaturePower cov hcov k x).evalRight w)
            ((curvaturePower cov hcov k x).evalRight w))) =
      ‖(curvaturePowerPosLeft cov hcov oM x).evalRight w‖ ^ 2 -
        ‖(curvaturePowerNegLeft cov hcov oM x).evalRight w‖ ^ 2 := by
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  dsimp only
  rw [(oM.orientationAt x).volumeEquiv_wedge_self (finrank_tangentSpace_four_mul oM x)
      (even_two_mul k)]
  have hpos := curvaturePowerPosLeft_evalRight_eq cov hcov oM x w
  have hneg := curvaturePowerNegLeft_evalRight_eq cov hcov oM x w
  dsimp only at hpos hneg
  rw [hpos, hneg]

/-- Form-level wedge-square identity for `R^k` evaluated at `w : Fin (2 * k) → ξ x`:
`((R^k).evalRightForm w ∧ (R^k).evalRightForm w) (v ∘ Fin.cast _) =`
`(‖((R^k)⁺)(w)‖^2 - ‖((R^k)⁻)(w)‖^2) * vol_M v`. -/
theorem curvaturePower_evalRightForm_wedge_self_apply
    (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (w : Fin (2 * k) → ξ x) (v : Fin (4 * k) → TangentSpace I x) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ((curvaturePower cov hcov k x).evalRightForm w).wedge
        ((curvaturePower cov hcov k x).evalRightForm w) (v ∘ Fin.cast (by omega)) =
      (‖(curvaturePowerPosLeft cov hcov oM x).evalRight w‖ ^ 2 -
        ‖(curvaturePowerNegLeft cov hcov oM x).evalRight w‖ ^ 2) *
        (oM.orientationAt x).volumeFormL v := by
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  dsimp only
  have hrr := finrank_tangentSpace_four_mul oM x
  have hstar :
      ((curvaturePower cov hcov k x).evalRightForm w).wedge
          ((curvaturePower cov hcov k x).evalRightForm w) (v ∘ Fin.cast (by omega)) =
        ((curvaturePower cov hcov k x).evalRightForm w).wedge
          ((oM.orientationAt x).formHodgeStar hrr ((oM.orientationAt x).formHodgeStar hrr
            ((curvaturePower cov hcov k x).evalRightForm w))) (v ∘ Fin.cast (by omega)) := by
    rw [Orientation.formHodgeStar_formHodgeStar_of_even _ (even_two_mul k) hrr]
  rw [hstar, Orientation.wedge_formHodgeStar_apply]
  have hcast :
      (v ∘ Fin.cast (by omega)) ∘
          ⇑(finCongr (hrr.trans (oM.fact_finrank_tangentSpace x).out).symm) =
        v := by
    ext i
    rfl
  rw [hcast, ← Orientation.volumeFormL_apply]
  congr 1
  rw [BiForm.evalRightForm_def, Orientation.formHodgeStar_alternatingFormEquiv,
    TauCeti.alternatingFormInner_alternatingFormEquiv,
    real_inner_comm, Orientation.inner_hodgeStar_apply]
  have hvol := curvaturePower_evalRight_volumeEquiv_wedge_self cov hcov oM x w
  dsimp only at hvol
  rw [← Orientation.volumeEquiv_ofEq_wedge (oM.orientationAt x) hrr, hvol]

/-- Parseval identity for `curvaturePower` over an orthonormal fiber basis `s` of `ξ x`. -/
theorem curvaturePower_norm_sq_eq_sum_evalRight (hcov : cov.IsMetricCompatible) {k : ℕ} (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (s : OrthonormalBasis ι ℝ (ξ x)) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePower cov hcov k x‖ ^ 2 =
      ∑ a : Set.powersetCard ι (2 * k),
        ‖(curvaturePower cov hcov k x).evalRight
          (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  calc ‖curvaturePower cov hcov k x‖ ^ 2
      = ⟪curvaturePower cov hcov k x, curvaturePower cov hcov k x⟫ :=
        (real_inner_self_eq_norm_sq (curvaturePower cov hcov k x)).symm
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ⟪(curvaturePower cov hcov k x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a),
            (curvaturePower cov hcov k x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)⟫ :=
        BiForm.inner_eq_sum_inner_evalRight s
          (curvaturePower cov hcov k x) (curvaturePower cov hcov k x)
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ‖(curvaturePower cov hcov k x).evalRight
            (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Parseval identity for `curvaturePowerPosLeft` over an orthonormal fiber basis `s` of
`ξ x`. -/
theorem curvaturePowerPosLeft_norm_sq_eq_sum_evalRight (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (s : OrthonormalBasis ι ℝ (ξ x)) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2 =
      ∑ a : Set.powersetCard ι (2 * k),
        ‖(curvaturePowerPosLeft cov hcov oM x).evalRight
          (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  calc ‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2
      = ⟪curvaturePowerPosLeft cov hcov oM x, curvaturePowerPosLeft cov hcov oM x⟫ :=
        (real_inner_self_eq_norm_sq (curvaturePowerPosLeft cov hcov oM x)).symm
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ⟪(curvaturePowerPosLeft cov hcov oM x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a),
            (curvaturePowerPosLeft cov hcov oM x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)⟫ :=
        BiForm.inner_eq_sum_inner_evalRight s
          (curvaturePowerPosLeft cov hcov oM x) (curvaturePowerPosLeft cov hcov oM x)
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ‖(curvaturePowerPosLeft cov hcov oM x).evalRight
            (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Parseval identity for `curvaturePowerNegLeft` over an orthonormal fiber basis `s` of
`ξ x`. -/
theorem curvaturePowerNegLeft_norm_sq_eq_sum_evalRight (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (s : OrthonormalBasis ι ℝ (ξ x)) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2 =
      ∑ a : Set.powersetCard ι (2 * k),
        ‖(curvaturePowerNegLeft cov hcov oM x).evalRight
          (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  calc ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2
      = ⟪curvaturePowerNegLeft cov hcov oM x, curvaturePowerNegLeft cov hcov oM x⟫ :=
        (real_inner_self_eq_norm_sq (curvaturePowerNegLeft cov hcov oM x)).symm
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ⟪(curvaturePowerNegLeft cov hcov oM x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a),
            (curvaturePowerNegLeft cov hcov oM x).evalRight
              (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)⟫ :=
        BiForm.inner_eq_sum_inner_evalRight s
          (curvaturePowerNegLeft cov hcov oM x) (curvaturePowerNegLeft cov hcov oM x)
    _ = ∑ a : Set.powersetCard ι (2 * k),
          ‖(curvaturePowerNegLeft cov hcov oM x).evalRight
            (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ real_inner_self_eq_norm_sq _

/-- Parseval wedge-square identity for `curvaturePower` over an orthonormal fiber basis `s` of
`ξ x`: `∑ a, vol (R^k(s_a) ∧ R^k(s_a)) = ‖(R^k)⁺‖^2 - ‖(R^k)⁻‖^2`. -/
theorem curvaturePower_sum_volumeEquiv_wedge_evalRight
    (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : TauCeti.Manifold.Orientation I M (Fin (4 * k))) (x : M)
    {ι : Type*} [Fintype ι] [LinearOrder ι] (s : OrthonormalBasis ι ℝ (ξ x)) :
    let _ := oM.fact_finrank_tangentSpace x
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    ∑ a : Set.powersetCard ι (2 * k),
        (oM.orientationAt x).volumeEquiv
          (LinearEquiv.ofEq (⋀[ℝ]^(2 * k + 2 * k) (TangentSpace I x))
            (⋀[ℝ]^(Module.finrank ℝ (TangentSpace I x)) (TangentSpace I x))
            (congrArg (fun d ↦ ⋀[ℝ]^d (TangentSpace I x))
              (finrank_tangentSpace_four_mul oM x))
            (exteriorPower.wedge ℝ (TangentSpace I x) (2 * k) (2 * k)
              ((curvaturePower cov hcov k x).evalRight
                (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a))
              ((curvaturePower cov hcov k x).evalRight
                (s ∘ Set.powersetCard.ofFinEmbEquiv.symm a)))) =
      ‖curvaturePowerPosLeft cov hcov oM x‖ ^ 2 -
        ‖curvaturePowerNegLeft cov hcov oM x‖ ^ 2 := by
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  exact BiForm.sum_volumeEquiv_wedge_evalRight (oM.orientationAt x)
    (finrank_tangentSpace_four_mul oM x) s (even_two_mul k) (curvaturePower cov hcov k x)

end StarOperators

/-! ### Intended-Domain Witnesses -/

section Witnesses

/-- Sanity check on flat Euclidean `4`-space: `curvatureBiForm` of the Levi-Civita connection
vanishes identically at every point. -/
theorem curvatureBiForm_euclideanSpace_four_eq_zero (x : EuclideanSpace ℝ (Fin 4)) :
    curvatureBiForm (ξ := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
          (EuclideanSpace ℝ (Fin 4)))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection
          𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x = 0 := by
  refine BiForm.ext_eval fun u w ↦ ?_
  rw [curvatureBiForm_eval, TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
  simp

/-- Sanity check on the round `4k`-sphere `Metric.sphere (0 : E) 1`: `curvatureBiForm` of the
Levi-Civita connection evaluates on `(u, w)` to `⟪ιMulti ℝ 2 u, ιMulti ℝ 2 w⟫`. -/
theorem curvatureBiForm_sphere_eval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} [Fact (Module.finrank ℝ E = 4 * k + 1)] (p : Metric.sphere (0 : E) 1)
    (u w : Fin 2 → TangentSpace (𝓡 (4 * k)) p) :
    (curvatureBiForm (ξ := TangentSpace (𝓡 (4 * k)))
        (CovariantDerivative.leviCivitaConnection (𝓡 (4 * k)) (Metric.sphere (0 : E) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * k))) p).eval u w =
      ⟪ιMulti ℝ 2 u, ιMulti ℝ 2 w⟫ := by
  rw [curvatureBiForm_eval, TauCeti.curvatureTensor_sphere, inner_sub_left, real_inner_smul_left,
    real_inner_smul_left, exteriorPower.inner_ιMulti_ιMulti, Matrix.det_fin_two]
  simp only [Matrix.of_apply]
  ring

/-- On the round `4k`-sphere, `curvatureBiForm` is a `(2, 2)`-curvature structure at every
point. -/
theorem curvatureBiForm_sphere_isCurvatureStructure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} [Fact (Module.finrank ℝ E = 4 * k + 1)]
    (p : Metric.sphere (0 : E) 1) :
    DoubleForm.IsCurvatureStructure
      (curvatureBiForm (ξ := TangentSpace (𝓡 (4 * k)))
        (CovariantDerivative.leviCivitaConnection (𝓡 (4 * k)) (Metric.sphere (0 : E) 1))
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 (4 * k))) p) :=
  curvatureBiForm_isCurvatureStructure p

end Witnesses

end Papers.arxiv_2106_13848
