module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumendu Roy, Santu Dey, Arindam
   Bhattacharyya, "Conformal Yamabe soliton and $*$-Yamabe soliton with torse forming potential
   vector field", arXiv:2105.13885v1, https://arxiv.org/abs/2105.13885. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.TransSasakianCurvature
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.AddOneForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Conformal and $*$-Yamabe Solitons, Torse-Forming Fields, and Semi-Symmetric Connections

This module formalizes Sections 1 and 2 of Roy–Dey–Bhattacharyya (`arXiv:2105.13885v1`) on smooth
Riemannian or pseudo-Riemannian manifolds modeled by
`TauCeti.Manifold.ContMDiffNondegenerateMetric`:

- **Solitons**: conformal Yamabe solitons (`IsConformalYamabeSoliton`), conformal gradient Yamabe
  solitons (`IsConformalGradientYamabeSoliton`), expanding/steady/shrinking classification, the
  intrinsic `$*$-Ricci` tensor (`starRicciTensor`) and `$*$-scalar` curvature
  (`starScalarCurvature`), `$*$-Yamabe` solitons (`IsStarYamabeSoliton`), and `$*$-gradient`
  Yamabe solitons (`IsStarGradientYamabeSoliton`).
- **Torse-forming vector fields**: `IsTorseForming`, together with the concircular
  (`IsConcircular`), concurrent (`IsConcurrent`), recurrent (`IsRecurrent`), parallel
  (`IsParallel`), and torqued (`IsTorqued`) specializations.
- **Semi-symmetric metric connection $\bar{\nabla}$**: `semiSymmetricOneForm`,
  `semiSymmetricMetricConn`, smoothness, curvature tensor, Ricci tensor, and scalar curvature
  identities.
- **Projective semi-symmetric connection $\tilde{\nabla}$**: `projSemiSymmetricOneForm`,
  `projSemiSymmetricConn`, smoothness, the exact curvature and Ricci tensor formulas, the trace
  identity for scalar curvature $\tilde{r} = r + \mathrm{Tr}(\theta) - (n - 1)\mathrm{Tr}(\omega)$,
  and a counterexample on $\mathbb{R}^3$ with a non-closed $1$-form showing where the paper's
  transcribed formulas for $\tilde{R}$ and $\tilde{S}$ deviate from $\tilde{\nabla}$.

## Main declarations

- `Papers.«arxiv-2105.13885».IsConformalYamabeSoliton`,
  `Papers.«arxiv-2105.13885».IsConformalGradientYamabeSoliton`,
  `Papers.«arxiv-2105.13885».SolitonConstClassification`,
  `Papers.«arxiv-2105.13885».starRicciTensor`,
  `Papers.«arxiv-2105.13885».starScalarCurvature`,
  `Papers.«arxiv-2105.13885».IsStarYamabeSoliton`,
  `Papers.«arxiv-2105.13885».IsStarGradientYamabeSoliton`.
- `Papers.«arxiv-2105.13885».IsTorseForming`, `IsConcircular`, `IsConcurrent`, `IsRecurrent`,
  `IsParallel`, `IsTorqued`.
- `Papers.«arxiv-2105.13885».semiSymmetricMetricConn`,
  `Papers.«arxiv-2105.13885».curvatureTensor_semiSymmetricMetricConn`,
  `Papers.«arxiv-2105.13885».ricciTensor_semiSymmetricMetricConn`,
  `Papers.«arxiv-2105.13885».scalarCurvature_semiSymmetricMetricConn`.
- `Papers.«arxiv-2105.13885».projSemiSymmetricConn`,
  `Papers.«arxiv-2105.13885».curvatureTensor_projSemiSymmetricConn`,
  `Papers.«arxiv-2105.13885».ricciTensor_projSemiSymmetricConn`,
  `Papers.«arxiv-2105.13885».scalarCurvature_projSemiSymmetricConn`,
  `Papers.«arxiv-2105.13885».projSemiSymmetric_transcribed_curvature_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2105.13885v1`), Definitions 1.1–1.2,
  `\eqref{1.4}`–`\eqref{1.7}`, and Section 2, `\eqref{2.1}`–`\eqref{2.7}`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2105_13885

/-! ### 1. Soliton Definitions and $*$-Ricci Curvature -/

/-- Soliton classification by the sign of the soliton constant `λ`: expanding (`λ > 0`), steady
(`λ = 0`), or shrinking (`λ < 0`). -/
inductive SolitonType : Type
  | expanding
  | steady
  | shrinking
  deriving DecidableEq, Repr

/-- Predicate characterizing whether a soliton constant `lam : ℝ` has the given `SolitonType`. -/
@[expose]
def HasSolitonType (lam : ℝ) : SolitonType → Prop
  | .expanding => 0 < lam
  | .steady => lam = 0
  | .shrinking => lam < 0

/-- Definitional unfolding of `HasSolitonType`. -/
@[simp, grind =]
theorem hasSolitonType_expanding (lam : ℝ) : HasSolitonType lam .expanding ↔ 0 < lam := Iff.rfl

/-- Definitional unfolding of `HasSolitonType` at `.steady`. -/
@[simp, grind =]
theorem hasSolitonType_steady (lam : ℝ) : HasSolitonType lam .steady ↔ lam = 0 := Iff.rfl

/-- Definitional unfolding of `HasSolitonType` at `.shrinking`. -/
@[simp, grind =]
theorem hasSolitonType_shrinking (lam : ℝ) : HasSolitonType lam .shrinking ↔ lam < 0 := Iff.rfl

/-- Classification predicate asserting that `lam` equals `F x` pointwise, `F` is constant on `M`,
and `HasSolitonType lam` matches the sign of `F x`. -/
@[expose]
def SolitonConstClassification {M : Type*} (lam : ℝ) (F : M → ℝ) : Prop :=
  (∀ x : M, lam = F x) ∧ (∀ x y : M, F x = F y) ∧
    (∀ x : M,
      (HasSolitonType lam .expanding ↔ 0 < F x) ∧
        (HasSolitonType lam .steady ↔ F x = 0) ∧
        (HasSolitonType lam .shrinking ↔ F x < 0))

/-- Unpacked characterization of `SolitonConstClassification`. -/
theorem solitonConstClassification_iff {M : Type*} (lam : ℝ) (F : M → ℝ) :
    SolitonConstClassification lam F ↔
      (∀ x : M, lam = F x) ∧ (∀ x y : M, F x = F y) ∧
        (∀ x : M,
          (HasSolitonType lam .expanding ↔ 0 < F x) ∧
            (HasSolitonType lam .steady ↔ F x = 0) ∧
            (HasSolitonType lam .shrinking ↔ F x < 0)) :=
  Iff.rfl

section SolitonDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The `g`-gradient vector field `grad_g(f)` of a scalar function `f : M → ℝ`, defined via the
sharp musical isomorphism of a smooth nondegenerate metric `g`. -/
def metricGradient (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ) (x : M) :
    TangentSpace I x :=
  g.sharp x (mfderiv I 𝓘(ℝ) f x).toLinearMap

/-- Definitional unfolding of `metricGradient`. -/
theorem metricGradient_def (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (x : M) :
    metricGradient g f x = g.sharp x (mfderiv I 𝓘(ℝ) f x).toLinearMap := by
  rfl

/-- Pairing `metricGradient g f` with a tangent vector `v` recovers `df(v)`. -/
@[simp, grind =]
theorem apply_metricGradient (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (f : M → ℝ)
    (x : M) (v : TangentSpace I x) :
    g x (metricGradient g f x) v = mfderiv I 𝓘(ℝ) f x v := by
  rw [metricGradient_def]
  exact g.apply_sharp_apply x (mfderiv I 𝓘(ℝ) f x).toLinearMap v

section

variable [T2Space M]

/-- A **conformal Yamabe soliton** `(g, V, λ)` with respect to a smooth connection `cov` and
scalar non-dynamical field `p : M → ℝ`:
`𝓛_V g + (2 λ - 2 r_cov - (p + 2 / n)) g = 0`, where `𝓛_V g` is the covariant metric Lie
derivative with respect to `cov` and `r_cov` is `g.scalarCurvature cov`. -/
structure IsConformalYamabeSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (V : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise conformal Yamabe soliton equation. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric cov V x u v +
      (2 * lam - 2 * g.scalarCurvature cov x -
        (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v = 0

/-- Unpacked characterization of `IsConformalYamabeSoliton`. -/
theorem isConformalYamabeSoliton_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {V : Π x : M, TangentSpace I x} {lam : ℝ} {p : M → ℝ} :
    IsConformalYamabeSoliton g cov V lam p ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric cov V x u v +
          (2 * lam - 2 * g.scalarCurvature cov x -
            (p x + 2 / (Module.finrank ℝ E : ℝ))) * g x u v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **conformal gradient Yamabe soliton** with potential function `f : M → ℝ`:
`IsConformalYamabeSoliton g cov (metricGradient g f) lam p` for smooth `f`. -/
structure IsConformalGradientYamabeSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (f : M → ℝ) (lam : ℝ) (p : M → ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff_potential : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The gradient field `grad_g(f)` solves the conformal Yamabe soliton equation. -/
  soliton : IsConformalYamabeSoliton g cov (metricGradient g f) lam p

/-- Unpacked characterization of `IsConformalGradientYamabeSoliton`. -/
theorem isConformalGradientYamabeSoliton_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {f : M → ℝ} {lam : ℝ} {p : M → ℝ} :
    IsConformalGradientYamabeSoliton g cov f lam p ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ IsConformalYamabeSoliton g cov (metricGradient g f) lam p :=
  ⟨fun h ↦ ⟨h.contMDiff_potential, h.soliton⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end

section StarRicci

variable [T2Space M]

/-- The **$*$-Ricci bilinear form** associated to a smooth connection `cov` and `(1, 1)`-tensor
field `φ`: `S*(u, v) = (1 / 2) Tr(z ↦ φ(R(u, φ v) z))`. -/
def starRicciBilinForm
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
      ((φ x).comp (cov.curvatureTensor x u (φ x v))))
    (fun u₁ u₂ v ↦ by
      have hcomp :
          (φ x).comp (cov.curvatureTensor x (u₁ + u₂) (φ x v)) =
            (φ x).comp (cov.curvatureTensor x u₁ (φ x v)) +
              (φ x).comp (cov.curvatureTensor x u₂ (φ x v)) := by
        ext z; simp [LinearMap.comp_apply]
      rw [hcomp, map_add, mul_add])
    (fun c u v ↦ by
      have hcomp :
          (φ x).comp (cov.curvatureTensor x (c • u) (φ x v)) =
            c • ((φ x).comp (cov.curvatureTensor x u (φ x v))) := by
        ext z; simp [LinearMap.comp_apply]
      rw [hcomp, LinearMap.map_smul, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by
      have hcomp :
          (φ x).comp (cov.curvatureTensor x u (φ x (v₁ + v₂))) =
            (φ x).comp (cov.curvatureTensor x u (φ x v₁)) +
              (φ x).comp (cov.curvatureTensor x u (φ x v₂)) := by
        ext z; simp [LinearMap.comp_apply]
      rw [hcomp, map_add, mul_add])
    (fun c u v ↦ by
      have hcomp :
          (φ x).comp (cov.curvatureTensor x u (φ x (c • v))) =
            c • ((φ x).comp (cov.curvatureTensor x u (φ x v))) := by
        ext z; simp [LinearMap.comp_apply]
      rw [hcomp, LinearMap.map_smul, smul_eq_mul]; ring)

/-- Pointwise evaluation of `starRicciBilinForm`:
`S*(u, v) = (1 / 2) Tr(z ↦ φ(R(u, φ v) z))`. -/
theorem starRicciBilinForm_apply
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    starRicciBilinForm cov φ x u v =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
        ((φ x).comp (cov.curvatureTensor x u (φ x v))) := by
  rfl

/-- The **$*$-Ricci tensor** `S*(u, v) = (1 / 2) Tr(z ↦ φ(R(u, φ v) z))`. -/
def starRicciTensor
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) : ℝ :=
  starRicciBilinForm cov φ x u v

/-- Definitional evaluation formula for `starRicciTensor`. -/
theorem starRicciTensor_def
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (x : M) (u v : TangentSpace I x) :
    starRicciTensor cov φ x u v =
      (1 / 2 : ℝ) * LinearMap.trace ℝ (TangentSpace I x)
        ((φ x).comp (cov.curvatureTensor x u (φ x v))) := by
  rfl

/-- On an almost contact metric manifold, `starRicciTensor` for the Levi-Civita connection
coincides with `TauCeti.Manifold.AlmostContactMetricStructure.starRicciTensor`. -/
theorem starRicciTensor_eq_almostContactMetric
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) (u v : TangentSpace I x) :
    starRicciTensor (leviCivitaConnection I M) S.φ x u v = S.starRicciTensor x u v := by
  rw [starRicciTensor_def, AlmostContactMetricStructure.starRicciTensor_def]

/-- The **$*$-scalar curvature** `r* = Tr_g(S*)` with respect to a nondegenerate metric `g`. -/
def starScalarCurvature
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (starRicciBilinForm cov φ x)

/-- Definitional unfolding of `starScalarCurvature`. -/
theorem starScalarCurvature_def
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x) (x : M) :
    starScalarCurvature g cov φ x =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (starRicciBilinForm cov φ x) := by
  rfl

/-- A **$*$-Yamabe soliton** `(g, V, λ)` with respect to a smooth connection `cov` and `(1, 1)`
tensor field `φ`: `(1 / 2) 𝓛_V g = (r* - λ) g`. -/
structure IsStarYamabeSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (V : Π x : M, TangentSpace I x) (lam : ℝ) : Prop where
  /-- The potential vector field `V` is smooth. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise `$*$-Yamabe` soliton equation `(1 / 2) 𝓛_V g = (r* - λ) g`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    (1 / 2 : ℝ) * g.lieDerivMetric cov V x u v =
      (starScalarCurvature g cov φ x - lam) * g x u v

/-- Unpacked characterization of `IsStarYamabeSoliton`. -/
theorem isStarYamabeSoliton_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {V : Π x : M, TangentSpace I x} {lam : ℝ} :
    IsStarYamabeSoliton g cov φ V lam ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        (1 / 2 : ℝ) * g.lieDerivMetric cov V x u v =
          (starScalarCurvature g cov φ x - lam) * g x u v :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **$*$-gradient Yamabe soliton** with potential function `f : M → ℝ`. -/
structure IsStarGradientYamabeSoliton
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    (φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (f : M → ℝ) (lam : ℝ) : Prop where
  /-- The potential function `f` is smooth. -/
  contMDiff_potential : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The gradient field `grad_g(f)` solves the `$*$-Yamabe` soliton equation. -/
  soliton : IsStarYamabeSoliton g cov φ (metricGradient g f) lam

/-- Unpacked characterization of `IsStarGradientYamabeSoliton`. -/
theorem isStarGradientYamabeSoliton_iff
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞]
    {φ : Π x : M, TangentSpace I x →ₗ[ℝ] TangentSpace I x}
    {f : M → ℝ} {lam : ℝ} :
    IsStarGradientYamabeSoliton g cov φ f lam ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ IsStarYamabeSoliton g cov φ (metricGradient g f) lam :=
  ⟨fun h ↦ ⟨h.contMDiff_potential, h.soliton⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end StarRicci

end SolitonDefs

/-! ### 2. Torse-Forming Vector Fields and Specializations -/

section TorseForming

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A vector field `τ` is **torse-forming** with respect to `cov`, scalar function `φ : M → ℝ`,
and `1`-form `α` if `τ` is nowhere vanishing and `∇_u τ = φ(x) u + α_x(u) τ(x)` everywhere. -/
structure IsTorseForming
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x) (φ : M → ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- `τ` is nowhere vanishing on `M`. -/
  nowhere_vanishing : ∀ x : M, τ x ≠ 0
  /-- Torse-forming covariant derivative identity `∇_u τ = φ(x) u + α_x(u) τ(x)`. -/
  cov_eq : ∀ (x : M) (u : TangentSpace I x), cov τ x u = φ x • u + α x u • τ x

/-- Unpacked characterization of `IsTorseForming`. -/
theorem isTorseForming_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} :
    IsTorseForming cov τ φ α ↔
      (∀ x : M, τ x ≠ 0) ∧
        ∀ (x : M) (u : TangentSpace I x), cov τ x u = φ x • u + α x u • τ x :=
  ⟨fun h ↦ ⟨h.nowhere_vanishing, h.cov_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A nowhere vanishing vector field `τ` is **concircular** with factor `φ` if
`∇_u τ = φ(x) u` everywhere (the `α = 0` specialization of torse-forming). -/
@[expose]
def IsConcircular
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x) (φ : M → ℝ) : Prop :=
  IsTorseForming cov τ φ 0

/-- Unpacked characterization of `IsConcircular`. -/
theorem isConcircular_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ} :
    IsConcircular cov τ φ ↔
      (∀ x : M, τ x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x), cov τ x u = φ x • u := by
  simp [IsConcircular, isTorseForming_iff]

/-- A nowhere vanishing vector field `τ` is **concurrent** if `∇_u τ = u` everywhere
(the `α = 0`, `φ = 1` specialization of torse-forming). -/
@[expose]
def IsConcurrent
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x) : Prop :=
  IsTorseForming cov τ (fun _ ↦ 1) 0

/-- Unpacked characterization of `IsConcurrent`. -/
theorem isConcurrent_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x} :
    IsConcurrent cov τ ↔
      (∀ x : M, τ x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x), cov τ x u = u := by
  simp [IsConcurrent, isTorseForming_iff]

/-- A nowhere vanishing vector field `τ` is **recurrent** with `1`-form `α` if
`∇_u τ = α_x(u) τ(x)` everywhere (the `φ = 0` specialization of torse-forming). -/
@[expose]
def IsRecurrent
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop :=
  IsTorseForming cov τ 0 α

/-- Unpacked characterization of `IsRecurrent`. -/
theorem isRecurrent_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} :
    IsRecurrent cov τ α ↔
      (∀ x : M, τ x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x), cov τ x u = α x u • τ x := by
  simp [IsRecurrent, isTorseForming_iff]

/-- A nowhere vanishing vector field `τ` is **parallel** if `∇_u τ = 0` everywhere
(the `φ = 0`, `α = 0` specialization of torse-forming). -/
@[expose]
def IsParallel
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x) : Prop :=
  IsTorseForming cov τ 0 0

/-- Unpacked characterization of `IsParallel`. -/
theorem isParallel_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x} :
    IsParallel cov τ ↔
      (∀ x : M, τ x ≠ 0) ∧ ∀ (x : M) (u : TangentSpace I x), cov τ x u = 0 := by
  simp [IsParallel, isTorseForming_iff]

/-- A nowhere vanishing vector field `τ` is **torqued** with torqued function `φ` and torqued
form `α` if it is torse-forming with `α(τ) = 0` everywhere. -/
structure IsTorqued
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (τ : Π x : M, TangentSpace I x) (φ : M → ℝ)
    (α : Π x : M, TangentSpace I x →L[ℝ] ℝ) : Prop where
  /-- `τ` is torse-forming with `(φ, α)`. -/
  torseForming : IsTorseForming cov τ φ α
  /-- Orthogonality condition `α_x(τ(x)) = 0` everywhere. -/
  apply_self_eq_zero : ∀ x : M, α x (τ x) = 0

/-- Unpacked characterization of `IsTorqued`. -/
theorem isTorqued_iff
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    {τ : Π x : M, TangentSpace I x} {φ : M → ℝ}
    {α : Π x : M, TangentSpace I x →L[ℝ] ℝ} :
    IsTorqued cov τ φ α ↔ IsTorseForming cov τ φ α ∧ ∀ x : M, α x (τ x) = 0 :=
  ⟨fun h ↦ ⟨h.torseForming, h.apply_self_eq_zero⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

end TorseForming

/-! ### 3. Semi-Symmetric Metric Connection on Nondegenerate Metrics -/

section SemiSymmetricMetricConn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Endomorphism-valued `1`-form `A(y₀, x₀) = g(y₀, ρ) x₀ - g(x₀, y₀) ρ` perturbing a connection
to the semi-symmetric metric connection generated by `ρ`. -/
def semiSymmetricOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
  let L : TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    { toFun := fun y₀ ↦
        g x y₀ (ρ x) • ContinuousLinearMap.id ℝ (TangentSpace I x) -
          (g x y₀).smulRight (ρ x)
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_add, add_apply, add_smul]
        module
      map_smul' := fun c u ↦ by
        ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub,
          smul_smul] }
  ⟨L, ((L.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp e.continuous).congr
    fun _ ↦ by simp⟩

/-- Pointwise evaluation of `semiSymmetricOneForm`:
`A(y₀, x₀) = g(y₀, ρ) x₀ - g(x₀, y₀) ρ`. -/
@[simp, grind =]
theorem semiSymmetricOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) (y₀ x₀ : TangentSpace I x) :
    semiSymmetricOneForm g ρ x y₀ x₀ =
      g x y₀ (ρ x) • x₀ - g x x₀ y₀ • ρ x := by
  simp only [semiSymmetricOneForm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    sub_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply]
  rw [g.apply_comm x y₀ x₀]

/-- The **semi-symmetric metric connection** `∇̄` associated to a smooth nondegenerate metric `g`,
connection `cov`, and generator vector field `ρ`:
`∇̄_X Y = ∇_X Y + g(Y, ρ) X - g(X, Y) ρ`. -/
def semiSymmetricMetricConn
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (semiSymmetricOneForm g ρ)

/-- Pointwise evaluation of `semiSymmetricMetricConn`:
`∇̄_v Y = ∇_v Y + g(Y, ρ) v - g(v, Y) ρ`. -/
@[simp, grind =]
theorem semiSymmetricMetricConn_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    semiSymmetricMetricConn g cov ρ Y x v =
      cov Y x v + g x (Y x) (ρ x) • v - g x v (Y x) • ρ x := by
  simp only [semiSymmetricMetricConn, addOneForm_apply, add_apply,
    semiSymmetricOneForm_apply, add_sub_assoc]

/-- Smoothness of `semiSymmetricMetricConn g cov ρ` when `cov` and `ρ` are smooth. -/
theorem contMDiffCovariantDerivative_semiSymmetricMetricConn [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ)) :
    ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ semiSymmetricMetricConn g cov ρ σ x)).2 fun X hX ↦ ?_
  have hcovX : CMDiff ∞ (T% (fun x ↦ cov σ x (X x))) := cov.contMDiff_apply hX hσ'
  have hσρ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (σ x) (ρ x)) := by
    intro x
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hσ' x) (hρ x))).2
  have hXσ : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (X x) (σ x)) := by
    intro x
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hX x) (hσ' x))).2
  refine ((hcovX.add_section (hσρ.smul_section hX)).sub_section (hXσ.smul_section hρ)).congr
    fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1; simp [semiSymmetricMetricConn_apply]

/-- Auxiliary `(0, 2)` tensor field
`P(u, v) = g(∇_u ρ, v) - g(u, ρ) g(v, ρ) + (1/2) g(ρ, ρ) g(u, v)`
for the curvature formulas of a semi-symmetric metric connection. -/
def ssmcTensorP
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (g x).toBilinForm.compLeft (cov ρ x).toLinearMap -
    ((g x).toBilinForm (ρ x)).smulRight ((g x).toBilinForm (ρ x)) +
    ((1 / 2 : ℝ) * g x (ρ x) (ρ x)) • (g x).toBilinForm

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `ssmcTensorP`:
`P(u, v) = g(∇_u ρ, v) - g(u, ρ) g(v, ρ) + (1 / 2) g(ρ, ρ) g(u, v)`. -/
@[simp, grind =]
theorem ssmcTensorP_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    ssmcTensorP g cov ρ x u v =
      g x (cov ρ x u) v - g x u (ρ x) * g x v (ρ x) +
        (1 / 2 : ℝ) * g x (ρ x) (ρ x) * g x u v := by
  simp only [ssmcTensorP, LinearMap.BilinForm.add_apply, LinearMap.BilinForm.sub_apply,
    LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
  change g x (cov ρ x u) v - g x (ρ x) u * g x (ρ x) v + _ = _
  rw [g.apply_comm x (ρ x) u, g.apply_comm x (ρ x) v]

/-- The `(1, 1)` operator `L` associated to `P` by `g(L u, v) = P(u, v)`. -/
def ssmcOpL
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (g x).toBilinForm.metricOp (g.nondegenerate x) (ssmcTensorP g cov ρ x)

/-- Explicit formula for `ssmcOpL`:
`L u = ∇_u ρ - g(u, ρ) ρ + (1 / 2) g(ρ, ρ) u`. -/
theorem ssmcOpL_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) :
    ssmcOpL g cov ρ x u =
      cov ρ x u - g x u (ρ x) • ρ x + ((1 / 2 : ℝ) * g x (ρ x) (ρ x)) • u := by
  rw [← sub_eq_zero]
  refine (g.nondegenerate x).1 _ fun v ↦ ?_
  change (g x).toBilinForm (ssmcOpL g cov ρ x u -
      (cov ρ x u - g x u (ρ x) • ρ x + ((1 / 2 : ℝ) * g x (ρ x) (ρ x)) • u)) v = 0
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  change g x (ssmcOpL g cov ρ x u) v =
    g x (cov ρ x u - g x u (ρ x) • ρ x + ((1 / 2 : ℝ) * g x (ρ x) (ρ x)) • u) v
  have h1 : g x (ssmcOpL g cov ρ x u) v = ssmcTensorP g cov ρ x u v :=
    LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
      (ssmcTensorP g cov ρ x) u v
  rw [h1, ssmcTensorP_apply, map_add, map_sub, map_smul, map_smul]
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [g.apply_comm x (ρ x) v]

/-- Metric trace `a = Tr_g(P)` appearing in the Ricci and scalar curvature formulas of `∇̄`. -/
def ssmcScalarA
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  (g x).toBilinForm.metricTrace (g.nondegenerate x) (ssmcTensorP g cov ρ x)

/-- Evaluation of `ssmcScalarA`:
`a = div_cov ρ + ((n / 2 : ℝ) - 1) * g(ρ, ρ)`. -/
theorem ssmcScalarA_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    ssmcScalarA g cov ρ x =
      divVec cov ρ x + (((Module.finrank ℝ E : ℝ) / 2 : ℝ) - 1) * g x (ρ x) (ρ x) := by
  rw [ssmcScalarA, ssmcTensorP, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_compLeft,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_self,
    TauCeti.finrank_tangentSpace,
    LinearMap.BilinForm.metricTrace_smulRight]
  have hsharp :
      (g x).toBilinForm.metricSharp (g.nondegenerate x) ((g x).toBilinForm (ρ x)) = ρ x := by
    symm
    rw [LinearMap.BilinForm.eq_metricSharp_iff]
    intro w
    change g x (ρ x) w = g x (ρ x) w
    rfl
  rw [hsharp, ContinuousLinearMap.toBilinForm_apply, divVec_def]
  change LinearMap.trace ℝ (TangentSpace I x) (cov ρ x).toLinearMap - g x (ρ x) (ρ x) +
      (1 / 2 : ℝ) * g x (ρ x) (ρ x) * (Module.finrank ℝ E : ℝ) = _
  ring

private theorem cov_semiSymmetricOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {ρ X Y Z : Π x : M, TangentSpace I x}
    (hρ : CMDiff ∞ (T% ρ)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    cov (fun y ↦ semiSymmetricOneForm g ρ y (Z y) (Y y)) x (X x) -
        semiSymmetricOneForm g ρ x (cov Z x (X x)) (Y x) -
        semiSymmetricOneForm g ρ x (Z x) (cov Y x (X x)) =
      g x (Z x) (cov ρ x (X x)) • Y x - g x (Y x) (Z x) • cov ρ x (X x) := by
  have hρd : MDiffAt (T% ρ) x := hρ.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  have hf1 : MDiffAt (fun y ↦ g y (Z y) (ρ y)) x := g.mdifferentiableAt_apply hZd hρd
  have hf2 : MDiffAt (fun y ↦ g y (Y y) (Z y)) x := g.mdifferentiableAt_apply hYd hZd
  have hfun : (fun y ↦ semiSymmetricOneForm g ρ y (Z y) (Y y)) =
      (fun y ↦ g y (Z y) (ρ y)) • Y - (fun y ↦ g y (Y y) (Z y)) • ρ := by
    funext y; simp [semiSymmetricOneForm_apply]
  rw [hfun]
  change cov ((fun y ↦ g y (Z y) (ρ y)) • Y - (fun y ↦ g y (Y y) (Z y)) • ρ) x (X x) - _ - _ = _
  rw [cov.isCovariantDerivativeOnUniv.sub (hf1.smul_section hYd) (hf2.smul_section hρd),
    sub_apply,
    cov.covariantDerivative_smul_section_apply hf1 hYd (X x),
    cov.covariantDerivative_smul_section_apply hf2 hρd (X x),
    hcov.mvfderiv_eq hZd hρd (X x), hcov.mvfderiv_eq hYd hZd (X x)]
  simp only [semiSymmetricOneForm_apply, add_smul]
  rw [g.apply_comm x (cov Y x (X x)) (Z x)]
  module

/-- **Curvature tensor of a semi-symmetric metric connection** (`\eqref{2.2new}`):
`R̄(u, v) w = R(u, v) w - P(v, w) u + P(u, w) v - g(v, w) L u + g(u, w) L v`. -/
theorem curvatureTensor_semiSymmetricMetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (semiSymmetricMetricConn g cov ρ).curvatureTensor x u v w =
      cov.curvatureTensor x u v w -
        ssmcTensorP g cov ρ x v w • u + ssmcTensorP g cov ρ x u w • v -
        g x v w • ssmcOpL g cov ρ x u + g x u w • ssmcOpL g cov ρ x v := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ semiSymmetricOneForm g ρ y (Z y) (U y))) x := by
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (Z y) (ρ y)) := fun y ↦ by
      simpa using
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hZ y) (hρ y))).2
    have h2 : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (U y) (Z y)) := fun y ↦ by
      simpa using
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hU y) (hZ y))).2
    exact (((h1.smul_section hU).sub_section (h2.smul_section hρ)).congr fun y ↦ by
      change TotalSpace.mk' E y _ = TotalSpace.mk' E y _
      congr 1; simp [semiSymmetricOneForm_apply]).mdifferentiableAt (by simp)
  have hXZ : MDiffAt (T% (fun y ↦ cov Z y (X y))) x :=
    (cov.contMDiff_apply hX hZ).mdifferentiableAt (by simp)
  have hYZ : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x :=
    (cov.contMDiff_apply hY hZ).mdifferentiableAt (by simp)
  rw [(semiSymmetricMetricConn g cov ρ).curvatureTensor_apply x hX hY hZ,
    cov.curvatureTensor_apply x hX hY hZ, semiSymmetricMetricConn,
    curvatureOperator_addOneForm_of_torsion_eq_zero cov hcov.torsion
      (semiSymmetricOneForm g ρ) (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) hXZ hYZ (hA hX) (hA hY),
    cov_semiSymmetricOneForm hcov.isMetricCompatible hρ hY hZ x,
    cov_semiSymmetricOneForm hcov.isMetricCompatible hρ hX hZ x]
  simp only [semiSymmetricOneForm_apply, ssmcTensorP_apply, ssmcOpL_apply,
    map_sub, map_smul, sub_apply, smul_apply]
  simp only [g.apply_comm x (Z x) (cov ρ x (X x)), g.apply_comm x (Z x) (cov ρ x (Y x)),
    g.apply_comm x (Y x) (X x)]
  module

/-- **Ricci tensor of a semi-symmetric metric connection** (`\eqref{2.3}`):
`S̄(v, w) = S(v, w) - (n - 2) P(v, w) - a g(v, w)`. -/
theorem ricciTensor_semiSymmetricMetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞]
    (x : M) (v w : TangentSpace I x) :
    (semiSymmetricMetricConn g cov ρ).ricciTensor x v w =
      cov.ricciTensor x v w -
        ((Module.finrank ℝ E : ℝ) - 2) * ssmcTensorP g cov ρ x v w -
        ssmcScalarA g cov ρ x * g x v w := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(semiSymmetricMetricConn g cov ρ).ricciTensor_eq_sum x b, cov.ricciTensor_eq_sum x b]
  have hsum_L :
      ∑ i, (b.repr (g x (b i) w • ssmcOpL g cov ρ x v)) i = ssmcTensorP g cov ρ x v w := by
    have hl : (∑ i, (b.repr (g x (b i) w • ssmcOpL g cov ρ x v)) i) =
        ∑ i, g x (b i) w * (b.repr (ssmcOpL g cov ρ x v)) i := by
      refine Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
    rw [hl]
    have hr : ∑ i, g x (b i) w * (b.repr (ssmcOpL g cov ρ x v)) i =
        g x (∑ i, (b.repr (ssmcOpL g cov ρ x v)) i • b i) w := by
      simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hr, b.sum_repr (ssmcOpL g cov ρ x v)]
    exact LinearMap.BilinForm.apply_metricOp_apply (g x).toBilinForm (g.nondegenerate x)
      (ssmcTensorP g cov ρ x) v w
  have hsum_gL :
      ∑ i, (b.repr (g x v w • ssmcOpL g cov ρ x (b i))) i =
        ssmcScalarA g cov ρ x * g x v w := by
    have hl : (∑ i, (b.repr (g x v w • ssmcOpL g cov ρ x (b i))) i) =
        g x v w * ∑ i, (b.repr (ssmcOpL g cov ρ x (b i))) i := by
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    have htr : ∑ i, (b.repr (ssmcOpL g cov ρ x (b i))) i =
        LinearMap.trace ℝ (TangentSpace I x) (ssmcOpL g cov ρ x) := by
      rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [LinearMap.toMatrix_apply]
    have hscal : LinearMap.trace ℝ (TangentSpace I x) (ssmcOpL g cov ρ x) =
        ssmcScalarA g cov ρ x := by
      rw [ssmcOpL, ← LinearMap.BilinForm.metricTrace_def, ssmcScalarA]
    rw [hl, htr, hscal, mul_comm]
  simp only [curvatureTensor_semiSymmetricMetricConn hcov hρ x, map_add, map_sub,
    Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hP1 :
      ∑ i, (b.repr (ssmcTensorP g cov ρ x v w • b i)) i =
        (Module.finrank ℝ E : ℝ) * ssmcTensorP g cov ρ x v w := by
    have hrep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        (b.repr (ssmcTensorP g cov ρ x v w • b i)) i = ssmcTensorP g cov ρ x v w := by
      simp [Module.Basis.repr_self]
    simp_rw [hrep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      TauCeti.finrank_tangentSpace]
  have hP2 :
      ∑ i, (b.repr (ssmcTensorP g cov ρ x (b i) w • v)) i = ssmcTensorP g cov ρ x v w := by
    have hl : (∑ i, (b.repr (ssmcTensorP g cov ρ x (b i) w • v)) i) =
        ssmcTensorP g cov ρ x (∑ i, (b.repr v) i • b i) w := by
      simp only [map_sum, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hl, b.sum_repr v]
  rw [hP1, hP2, hsum_gL, hsum_L]
  ring

/-- **Scalar curvature of a semi-symmetric metric connection** (`\eqref{2.4}`):
`r̄ = r - 2 (n - 1) a`. -/
theorem scalarCurvature_semiSymmetricMetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (semiSymmetricMetricConn g cov ρ) ∞] (x : M) :
    g.scalarCurvature (semiSymmetricMetricConn g cov ρ) x =
      g.scalarCurvature cov x - 2 * ((Module.finrank ℝ E : ℝ) - 1) * ssmcScalarA g cov ρ x := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  let d := (g x).toBilinForm.dualBasis (g.nondegenerate x) b
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  have hsub :
      ∑ i, (semiSymmetricMetricConn g cov ρ).ricciTensor x (d i) (b i) =
        ∑ i, cov.ricciTensor x (d i) (b i) -
          ((Module.finrank ℝ E : ℝ) - 2) * ∑ i, ssmcTensorP g cov ρ x (d i) (b i) -
          ssmcScalarA g cov ρ x * ∑ i, g x (d i) (b i) := by
    simp_rw [ricciTensor_semiSymmetricMetricConn hcov hρ x, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  have hP : ∑ i, ssmcTensorP g cov ρ x (d i) (b i) = ssmcScalarA g cov ρ x := by
    rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b, ssmcScalarA]
  have hg : ∑ i, g x (d i) (b i) = (Module.finrank ℝ E : ℝ) := by
    change ∑ i, (g x).toBilinForm (d i) (b i) = _
    rw [← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
      LinearMap.BilinForm.metricTrace_self, TauCeti.finrank_tangentSpace]
  rw [hsub, hP, hg]
  ring

end SemiSymmetricMetricConn

/-! ### 4. Projective Semi-Symmetric Connection on Nondegenerate Metrics -/

section ProjSemiSymmetricConn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Coefficient `1`-form `ψ(u) = ((n - 1) / (2 (n + 1))) g(u, ρ)` of a projective semi-symmetric
connection. -/
def projPsi (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) : ℝ :=
  (((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * g x u (ρ x)

/-- Coefficient `1`-form `μ(u) = (1 / 2) g(u, ρ)` of a projective semi-symmetric connection. -/
def projMu (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u : TangentSpace I x) : ℝ :=
  (1 / 2 : ℝ) * g x u (ρ x)

/-- Endomorphism-valued `1`-form
`A(y₀, x₀) = (n / (n + 1)) g(y₀, ρ) x₀ - (1 / (n + 1)) g(x₀, ρ) y₀`
perturbing a connection to the projective semi-symmetric connection generated by `ρ`. -/
def projSemiSymmetricOneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x :=
  let e : TangentSpace I x ≃L[ℝ] E :=
    (trivializationAt E (TangentSpace I : M → Type _) x).continuousLinearEquivAt ℝ x
      (FiberBundle.mem_baseSet_trivializationAt' x)
  let n : ℝ := Module.finrank ℝ E
  let L : TangentSpace I x →ₗ[ℝ] (TangentSpace I x →L[ℝ] TangentSpace I x) :=
    { toFun := fun y₀ ↦
        ((n / (n + 1)) * g x y₀ (ρ x)) • ContinuousLinearMap.id ℝ (TangentSpace I x) -
          ((1 / (n + 1)) • g x (ρ x)).smulRight y₀
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_add, add_apply, mul_add, add_smul, smul_eq_mul]
        module
      map_smul' := fun c u ↦ by
        ext v
        simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, RingHom.id_apply, smul_sub,
          smul_smul]
        module }
  ⟨L, ((L.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp e.continuous).congr
    fun _ ↦ by simp⟩

/-- Pointwise evaluation of `projSemiSymmetricOneForm`:
`A(y₀, x₀) = (n / (n + 1)) g(y₀, ρ) x₀ - (1 / (n + 1)) g(x₀, ρ) y₀`. -/
@[simp, grind =]
theorem projSemiSymmetricOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (ρ : Π x : M, TangentSpace I x) (x : M) (y₀ x₀ : TangentSpace I x) :
    projSemiSymmetricOneForm g ρ x y₀ x₀ =
      (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x y₀ (ρ x)) • x₀ -
        ((1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x x₀ (ρ x)) • y₀ := by
  simp only [projSemiSymmetricOneForm, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
    AddHom.coe_mk, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [g.apply_comm x (ρ x) x₀]

/-- The **projective semi-symmetric connection** `∇̃` associated to a smooth nondegenerate
metric `g`, connection `cov`, and generator vector field `ρ`:
`∇̃_X Y = ∇_X Y + ψ(Y) X + ψ(X) Y + μ(Y) X - μ(X) Y`. -/
def projSemiSymmetricConn
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) :
    CovariantDerivative I E (TangentSpace I : M → Type _) :=
  cov.addOneForm (projSemiSymmetricOneForm g ρ)

/-- Pointwise evaluation of `projSemiSymmetricConn` in simplified form:
`∇̃_v Y = ∇_v Y + (n / (n + 1)) g(Y, ρ) v - (1 / (n + 1)) g(v, ρ) Y`. -/
@[simp, grind =]
theorem projSemiSymmetricConn_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    projSemiSymmetricConn g cov ρ Y x v =
      cov Y x v +
        (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (Y x) (ρ x)) • v -
        ((1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x v (ρ x)) • Y x := by
  simp only [projSemiSymmetricConn, addOneForm_apply, add_apply,
    projSemiSymmetricOneForm_apply, add_sub_assoc]

/-- Pointwise evaluation of `projSemiSymmetricConn` in the paper's `(ψ, μ)` decomposition
(`\eqref{2.5}`): `∇̃_v Y = ∇_v Y + ψ(Y) v + ψ(v) Y + μ(Y) v - μ(v) Y`. -/
theorem projSemiSymmetricConn_apply_psi_mu
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    projSemiSymmetricConn g cov ρ Y x v =
      cov Y x v + projPsi g ρ x (Y x) • v + projPsi g ρ x v • Y x +
        projMu g ρ x (Y x) • v - projMu g ρ x v • Y x := by
  have hn : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  rw [projSemiSymmetricConn_apply]
  have hc1 :
      (((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
          g x (Y x) (ρ x) +
        (1 / 2 : ℝ) * g x (Y x) (ρ x) =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (Y x) (ρ x) := by
    field_simp [hn]; ring
  have hc2 :
      (((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) * g x v (ρ x) -
        (1 / 2 : ℝ) * g x v (ρ x) =
      -(1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x v (ρ x) := by
    field_simp [hn]; ring
  rw [show cov Y x v + projPsi g ρ x (Y x) • v + projPsi g ρ x v • Y x +
      projMu g ρ x (Y x) • v - projMu g ρ x v • Y x =
      cov Y x v +
        (((((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
            g x (Y x) (ρ x) +
          (1 / 2 : ℝ) * g x (Y x) (ρ x)) • v) +
        (((((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
            g x v (ρ x) -
          (1 / 2 : ℝ) * g x v (ρ x)) • Y x) by
      simp only [projPsi, projMu]; module]
  rw [hc1, hc2, neg_mul, neg_smul, ← sub_eq_add_neg]

/-- Smoothness of `projSemiSymmetricConn g cov ρ` when `cov` and `ρ` are smooth. -/
theorem contMDiffCovariantDerivative_projSemiSymmetricConn [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ)) :
    ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞ := by
  refine ⟨⟨fun {σ} hσ ↦ ?_⟩⟩
  have hσ' : CMDiff ∞ (T% σ) := contMDiffOn_univ.mp (by simpa using hσ)
  rw [contMDiffOn_univ]
  refine (TauCeti.Manifold.contMDiff_hom_iff
    (fun x ↦ projSemiSymmetricConn g cov ρ σ x)).2 fun X hX ↦ ?_
  have hcovX : CMDiff ∞ (T% (fun x ↦ cov σ x (X x))) := cov.contMDiff_apply hX hσ'
  have hσρ : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (σ x) (ρ x)) :=
    contMDiff_const.mul fun x ↦ by
      simpa using
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hσ' x) (hρ x))).2
  have hXρ : ContMDiff I 𝓘(ℝ) ∞
      (fun x ↦ (1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x (X x) (ρ x)) :=
    contMDiff_const.mul fun x ↦ by
      simpa using
        (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hX x) (hρ x))).2
  refine ((hcovX.add_section (hσρ.smul_section hX)).sub_section (hXρ.smul_section hσ')).congr
    fun x ↦ ?_
  change TotalSpace.mk' E x _ = TotalSpace.mk' E x _
  congr 1; simp [projSemiSymmetricConn_apply]

/-- Skew-symmetric `(0, 2)` bilinear form `θ` from `\eqref{2.7}`:
`θ(u, v) = (1 / 2) (g(∇_v ρ, u) - g(∇_u ρ, v))`. -/
def projTheta
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  (1 / 2 : ℝ) •
    ((g x).toBilinForm.compRight (cov ρ x).toLinearMap -
      (g x).toBilinForm.compLeft (cov ρ x).toLinearMap)

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `projTheta`:
`θ(u, v) = (1 / 2) (g(∇_v ρ, u) - g(∇_u ρ, v))`. -/
@[simp, grind =]
theorem projTheta_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    projTheta g cov ρ x u v =
      (1 / 2 : ℝ) * (g x (cov ρ x v) u - g x (cov ρ x u) v) := by
  simp only [projTheta, LinearMap.smul_apply, LinearMap.BilinForm.sub_apply,
    LinearMap.BilinForm.compRight_apply, LinearMap.BilinForm.compLeft_apply,
    ContinuousLinearMap.toBilinForm_apply, smul_eq_mul]
  change (1 / 2 : ℝ) * (g x u (cov ρ x v) - g x (cov ρ x u) v) = _
  rw [g.apply_comm x u (cov ρ x v)]

/-- The metric trace of `projTheta` vanishes identically (`Tr_g(θ) = 0`) because `θ` is
skew-symmetric and `g` is symmetric. -/
@[simp]
theorem metricTrace_projTheta
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) = 0 := by
  rw [projTheta, LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_sub,
    LinearMap.BilinForm.metricTrace_compRight (g.symm x),
    LinearMap.BilinForm.metricTrace_compLeft, sub_self, mul_zero]

/-- Auxiliary `(0, 2)` bilinear form `ω` from `\eqref{2.7}`:
`ω(u, v) = ((n - 1) / (2 (n + 1))) g(∇_u ρ, v) + (1 / 2) g(∇_v ρ, u)`
`- (n² / (n + 1)²) g(u, ρ) g(v, ρ)`. -/
def projOmega
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := Module.finrank ℝ E
  ((n - 1) / (2 * (n + 1))) • (g x).toBilinForm.compLeft (cov ρ x).toLinearMap +
    (1 / 2 : ℝ) • (g x).toBilinForm.compRight (cov ρ x).toLinearMap -
    (n ^ 2 / (n + 1) ^ 2) •
      (((g x).toBilinForm (ρ x)).smulRight ((g x).toBilinForm (ρ x)))

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `projOmega`. -/
@[simp, grind =]
theorem projOmega_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    projOmega g cov ρ x u v =
      (((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) *
          g x (cov ρ x u) v +
        (1 / 2 : ℝ) * g x (cov ρ x v) u -
        ((Module.finrank ℝ E : ℝ) ^ 2 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) *
          (g x u (ρ x) * g x v (ρ x)) := by
  simp only [projOmega, LinearMap.BilinForm.sub_apply, LinearMap.BilinForm.add_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.compLeft_apply,
    LinearMap.BilinForm.compRight_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.smulRight_apply, smul_eq_mul]
  change _ * g x (cov ρ x u) v + _ * g x u (cov ρ x v) -
      _ * (g x (ρ x) u * g x (ρ x) v) = _
  rw [g.apply_comm x u (cov ρ x v), g.apply_comm x (ρ x) u, g.apply_comm x (ρ x) v]

/-- Exact `(0, 2)` tensor `ω̃(u, v) = (n / (n + 1)) g(∇_u ρ, v) - (n² / (n + 1)²) g(u, ρ) g(v, ρ)`
governing the true curvature and Ricci tensors of `projSemiSymmetricConn`. -/
def projOmegaTrue
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    LinearMap.BilinForm ℝ (TangentSpace I x) :=
  let n : ℝ := Module.finrank ℝ E
  (n / (n + 1)) • (g x).toBilinForm.compLeft (cov ρ x).toLinearMap -
    (n ^ 2 / (n + 1) ^ 2) •
      (((g x).toBilinForm (ρ x)).smulRight ((g x).toBilinForm (ρ x)))

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `projOmegaTrue`. -/
@[simp, grind =]
theorem projOmegaTrue_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) (u v : TangentSpace I x) :
    projOmegaTrue g cov ρ x u v =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) * g x (cov ρ x u) v -
        ((Module.finrank ℝ E : ℝ) ^ 2 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2) *
          (g x u (ρ x) * g x v (ρ x)) := by
  simp only [projOmegaTrue, LinearMap.BilinForm.sub_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.compLeft_apply, ContinuousLinearMap.toBilinForm_apply,
    LinearMap.smulRight_apply, smul_eq_mul]
  change _ * g x (cov ρ x u) v - _ * (g x (ρ x) u * g x (ρ x) v) = _
  rw [g.apply_comm x (ρ x) u, g.apply_comm x (ρ x) v]

/-- The metric traces of `projOmega` and `projOmegaTrue` are identical. -/
theorem metricTrace_projOmega_eq_projOmegaTrue
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (ρ : Π x : M, TangentSpace I x) (x : M) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) =
      (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmegaTrue g cov ρ x) := by
  have hn : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  rw [projOmega, projOmegaTrue,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_add,
    LinearMap.BilinForm.metricTrace_smul, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_sub, LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_smul,
    LinearMap.BilinForm.metricTrace_compRight (g.symm x),
    LinearMap.BilinForm.metricTrace_compLeft]
  have hc :
      (((Module.finrank ℝ E : ℝ) - 1) / (2 * ((Module.finrank ℝ E : ℝ) + 1))) + (1 / 2 : ℝ) =
        (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1) := by
    field_simp [hn]; ring
  linear_combination
    LinearMap.trace ℝ (TangentSpace I x) (cov ρ x).toLinearMap * hc

private theorem cov_projSemiSymmetricOneForm
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {ρ X Y Z : Π x : M, TangentSpace I x}
    (hρ : CMDiff ∞ (T% ρ)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    cov (fun y ↦ projSemiSymmetricOneForm g ρ y (Z y) (Y y)) x (X x) -
        projSemiSymmetricOneForm g ρ x (cov Z x (X x)) (Y x) -
        projSemiSymmetricOneForm g ρ x (Z x) (cov Y x (X x)) =
      (((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          g x (Z x) (cov ρ x (X x))) • Y x -
        ((1 / ((Module.finrank ℝ E : ℝ) + 1)) * g x (Y x) (cov ρ x (X x))) • Z x := by
  have hρd : MDiffAt (T% ρ) x := hρ.mdifferentiableAt (by simp)
  have hYd : MDiffAt (T% Y) x := hY.mdifferentiableAt (by simp)
  have hZd : MDiffAt (T% Z) x := hZ.mdifferentiableAt (by simp)
  let c1 : ℝ := (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)
  let c2 : ℝ := 1 / ((Module.finrank ℝ E : ℝ) + 1)
  have hf1 : MDiffAt (fun y ↦ c1 * g y (Z y) (ρ y)) x :=
    (mdifferentiableAt_const (c := c1)).mul (g.mdifferentiableAt_apply hZd hρd)
  have hf2 : MDiffAt (fun y ↦ c2 * g y (Y y) (ρ y)) x :=
    (mdifferentiableAt_const (c := c2)).mul (g.mdifferentiableAt_apply hYd hρd)
  have hfun : (fun y ↦ projSemiSymmetricOneForm g ρ y (Z y) (Y y)) =
      (fun y ↦ c1 * g y (Z y) (ρ y)) • Y - (fun y ↦ c2 * g y (Y y) (ρ y)) • Z := by
    funext y; simp [c1, c2]
  rw [hfun]
  change cov ((fun y ↦ c1 * g y (Z y) (ρ y)) • Y -
      (fun y ↦ c2 * g y (Y y) (ρ y)) • Z) x (X x) - _ - _ = _
  rw [cov.isCovariantDerivativeOnUniv.sub (hf1.smul_section hYd) (hf2.smul_section hZd),
    sub_apply,
    cov.covariantDerivative_smul_section_apply hf1 hYd (X x),
    cov.covariantDerivative_smul_section_apply hf2 hZd (X x)]
  have hd1 : mvfderiv I (fun y ↦ c1 * g y (Z y) (ρ y)) x (X x) =
      c1 * (g x (cov Z x (X x)) (ρ x) + g x (Z x) (cov ρ x (X x))) := by
    change mvfderiv I (fun y ↦ c1 • g y (Z y) (ρ y)) x (X x) = _
    rw [TauCeti.mvfderiv_const_smul (g.mdifferentiableAt_apply hZd hρd),
      smul_apply, smul_eq_mul, hcov.mvfderiv_eq hZd hρd (X x)]
  have hd2 : mvfderiv I (fun y ↦ c2 * g y (Y y) (ρ y)) x (X x) =
      c2 * (g x (cov Y x (X x)) (ρ x) + g x (Y x) (cov ρ x (X x))) := by
    change mvfderiv I (fun y ↦ c2 • g y (Y y) (ρ y)) x (X x) = _
    rw [TauCeti.mvfderiv_const_smul (g.mdifferentiableAt_apply hYd hρd),
      smul_apply, smul_eq_mul, hcov.mvfderiv_eq hYd hρd (X x)]
  rw [hd1, hd2]
  dsimp only [c1, c2]
  simp only [projSemiSymmetricOneForm_apply]
  rw [mul_add, mul_add, add_smul, add_smul]
  module

/-- **Exact curvature tensor of the projective semi-symmetric connection** `∇̃`:
`R̃(u, v) w = R(u, v) w + (1 / (n + 1)) (g(∇_v ρ, u) - g(∇_u ρ, v)) w + ω̃(u, w) v - ω̃(v, w) u`. -/
theorem curvatureTensor_projSemiSymmetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    (x : M) (u v w : TangentSpace I x) :
    (projSemiSymmetricConn g cov ρ).curvatureTensor x u v w =
      cov.curvatureTensor x u v w +
        ((1 / ((Module.finrank ℝ E : ℝ) + 1)) *
          (g x (cov ρ x v) u - g x (cov ρ x u) v)) • w +
        projOmegaTrue g cov ρ x u w • v - projOmegaTrue g cov ρ x v w • u := by
  have hn : ((Module.finrank ℝ E : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hA {U : Π y : M, TangentSpace I y} (hU : CMDiff ∞ (T% U)) :
      MDiffAt (T% (fun y ↦ projSemiSymmetricOneForm g ρ y (Z y) (U y))) x := by
    have h1 : ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) *
          g y (Z y) (ρ y)) :=
      contMDiff_const.mul fun y ↦ by
        simpa using
          (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hZ y) (hρ y))).2
    have h2 : ContMDiff I 𝓘(ℝ) ∞
        (fun y ↦ (1 / ((Module.finrank ℝ E : ℝ) + 1)) * g y (U y) (ρ y)) :=
      contMDiff_const.mul fun y ↦ by
        simpa using
          (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hU y) (hρ y))).2
    exact (((h1.smul_section hU).sub_section (h2.smul_section hZ)).congr fun y ↦ by
      change TotalSpace.mk' E y _ = TotalSpace.mk' E y _
      congr 1; simp [projSemiSymmetricOneForm_apply]).mdifferentiableAt (by simp)
  have hXZ : MDiffAt (T% (fun y ↦ cov Z y (X y))) x :=
    (cov.contMDiff_apply hX hZ).mdifferentiableAt (by simp)
  have hYZ : MDiffAt (T% (fun y ↦ cov Z y (Y y))) x :=
    (cov.contMDiff_apply hY hZ).mdifferentiableAt (by simp)
  rw [(projSemiSymmetricConn g cov ρ).curvatureTensor_apply x hX hY hZ,
    cov.curvatureTensor_apply x hX hY hZ, projSemiSymmetricConn,
    curvatureOperator_addOneForm_of_torsion_eq_zero cov hcov.torsion
      (projSemiSymmetricOneForm g ρ) (hX.mdifferentiableAt (by simp))
      (hY.mdifferentiableAt (by simp)) hXZ hYZ (hA hX) (hA hY),
    cov_projSemiSymmetricOneForm hcov.isMetricCompatible hρ hY hZ x,
    cov_projSemiSymmetricOneForm hcov.isMetricCompatible hρ hX hZ x]
  simp only [projSemiSymmetricOneForm_apply, projOmegaTrue_apply, map_sub, map_smul,
    sub_apply, smul_apply, smul_sub, sub_smul, smul_smul]
  simp only [g.apply_comm x (Z x) (cov ρ x (Y x)), g.apply_comm x (Z x) (cov ρ x (X x)),
    g.apply_comm x (Y x) (cov ρ x (X x)), g.apply_comm x (X x) (cov ρ x (Y x)),
    g.apply_comm x (Z x) (ρ x), g.apply_comm x (X x) (ρ x), g.apply_comm x (Y x) (ρ x)]
  let n : ℝ := Module.finrank ℝ E
  let c1 : ℝ := n / (n + 1)
  let c2 : ℝ := 1 / (n + 1)
  have hcA : n ^ 2 / (n + 1) ^ 2 = c1 * c1 + c1 * c2 - c2 * c1 := by
    dsimp only [c1, c2]; field_simp [hn]; ring
  rw [show (Module.finrank ℝ E : ℝ) ^ 2 / ((Module.finrank ℝ E : ℝ) + 1) ^ 2 =
      c1 * c1 + c1 * c2 - c2 * c1 from hcA]
  dsimp only [c1, c2, n]
  module

/-- **Exact Ricci tensor of the projective semi-symmetric connection** `∇̃`:
`S̃(v, w) = S(v, w) + (1 / (n + 1)) (g(∇_v ρ, w) - g(∇_w ρ, v)) - (n - 1) ω̃(v, w)`. -/
theorem ricciTensor_projSemiSymmetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞]
    (x : M) (v w : TangentSpace I x) :
    (projSemiSymmetricConn g cov ρ).ricciTensor x v w =
      cov.ricciTensor x v w +
        (1 / ((Module.finrank ℝ E : ℝ) + 1)) *
          (g x (cov ρ x v) w - g x (cov ρ x w) v) -
        ((Module.finrank ℝ E : ℝ) - 1) * projOmegaTrue g cov ρ x v w := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [(projSemiSymmetricConn g cov ρ).ricciTensor_eq_sum x b, cov.ricciTensor_eq_sum x b]
  simp only [curvatureTensor_projSemiSymmetricConn hcov hρ x, map_add, map_sub,
    Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have h1 :
      ∑ i, (b.repr (((1 / ((Module.finrank ℝ E : ℝ) + 1)) *
            (g x (cov ρ x v) (b i) - g x (cov ρ x (b i)) v)) • w)) i =
        (1 / ((Module.finrank ℝ E : ℝ) + 1)) * (g x (cov ρ x v) w - g x (cov ρ x w) v) := by
    have hl :
        (∑ i, (b.repr (((1 / ((Module.finrank ℝ E : ℝ) + 1)) *
            (g x (cov ρ x v) (b i) - g x (cov ρ x (b i)) v)) • w)) i) =
          (1 / ((Module.finrank ℝ E : ℝ) + 1)) *
            (g x (cov ρ x v) (∑ i, (b.repr w) i • b i) -
              g x (cov ρ x (∑ i, (b.repr w) i • b i)) v) := by
      simp only [map_sum, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        sum_apply, smul_apply]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hl, b.sum_repr w]
  have h2 :
      ∑ i, (b.repr (projOmegaTrue g cov ρ x (b i) w • v)) i =
        projOmegaTrue g cov ρ x v w := by
    have hl : (∑ i, (b.repr (projOmegaTrue g cov ρ x (b i) w • v)) i) =
        projOmegaTrue g cov ρ x (∑ i, (b.repr v) i • b i) w := by
      simp only [map_sum, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        LinearMap.sum_apply, LinearMap.smul_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hl, b.sum_repr v]
  have h3 :
      ∑ i, (b.repr (projOmegaTrue g cov ρ x v w • b i)) i =
        (Module.finrank ℝ E : ℝ) * projOmegaTrue g cov ρ x v w := by
    have hrep (i : Fin (Module.finrank ℝ (TangentSpace I x))) :
        (b.repr (projOmegaTrue g cov ρ x v w • b i)) i = projOmegaTrue g cov ρ x v w := by
      simp [Module.Basis.repr_self]
    simp_rw [hrep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      TauCeti.finrank_tangentSpace]
  rw [h1, h2, h3]
  ring

/-- **Scalar curvature of the projective semi-symmetric connection** (`\eqref{2.7}`):
`r̃ = r + Tr_g(θ) - (n - 1) Tr_g(ω)`. -/
theorem scalarCurvature_projSemiSymmetricConn [T2Space M]
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsLeviCivitaConnection cov) [ContMDiffCovariantDerivative cov ∞]
    {ρ : Π x : M, TangentSpace I x} (hρ : CMDiff ∞ (T% ρ))
    [ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞] (x : M) :
    g.scalarCurvature (projSemiSymmetricConn g cov ρ) x =
      g.scalarCurvature cov x +
        (g x).toBilinForm.metricTrace (g.nondegenerate x) (projTheta g cov ρ x) -
        ((Module.finrank ℝ E : ℝ) - 1) *
          (g x).toBilinForm.metricTrace (g.nondegenerate x) (projOmega g cov ρ x) := by
  let b := Module.finBasis ℝ (TangentSpace I x)
  rw [ContMDiffNondegenerateMetric.scalarCurvature_def,
    ContMDiffNondegenerateMetric.scalarCurvature_def,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
  simp_rw [ricciTensor_projSemiSymmetricConn hcov hρ x, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlhs :
      ∑ i, g x (cov ρ x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)) (b i) =
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          ((g x).toBilinForm.compLeft (cov ρ x).toLinearMap) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]; rfl
  have hrhs :
      ∑ i, g x (cov ρ x (b i)) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
        (g x).toBilinForm.metricTrace (g.nondegenerate x)
          ((g x).toBilinForm.compRight (cov ρ x).toLinearMap) := by
    rw [LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change g x (cov ρ x (b i)) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) =
      g x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i) (cov ρ x (b i))
    exact g.apply_comm x _ _
  have hskew :
      ∑ i, (g x (cov ρ x ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)) (b i) -
          g x (cov ρ x (b i)) ((g x).toBilinForm.dualBasis (g.nondegenerate x) b i)) = 0 := by
    rw [Finset.sum_sub_distrib, hlhs, hrhs,
      LinearMap.BilinForm.metricTrace_compRight (g.symm x),
      LinearMap.BilinForm.metricTrace_compLeft, sub_self]
  rw [hskew, mul_zero, add_zero,
    ← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    ← LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ (g.nondegenerate x) _ b,
    metricTrace_projTheta, metricTrace_projOmega_eq_projOmegaTrue, add_zero]

/-- **Errata disproof for Section 2 (`\eqref{2.5new}` and `\eqref{2.6}`)**: on flat
`EuclideanSpace ℝ (Fin 3)` with the non-closed `1`-form `π = y dx` (generated by
`ρ(x, y, z) = (y, 0, 0)`), the transcribed formulas `\eqref{2.5new}` and `\eqref{2.6}` in
`main.tex` fail to match the curvature tensor and Ricci tensor of `projSemiSymmetricConn`. -/
theorem projSemiSymmetric_transcribed_curvature_counterexample :
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let cov := CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let ρ : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y :=
      fun y ↦ (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm
        (y 1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let x0 : EuclideanSpace ℝ (Fin 3) := 0
    let e0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0).symm
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    let e1 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 :=
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0).symm
        (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    let _ : ContMDiffCovariantDerivative (projSemiSymmetricConn g cov ρ) ∞ := by
      have hρ : CMDiff ∞ (T% ρ) := by
        rw [contMDiff_vectorSpace_iff_contDiff]
        exact ((EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiff
      exact contMDiffCovariantDerivative_projSemiSymmetricConn g cov hρ
    (projSemiSymmetricConn g cov ρ).curvatureTensor x0 e0 e1 e0 ≠
      cov.curvatureTensor x0 e0 e1 e0 +
        projTheta g cov ρ x0 e0 e1 • e0 +
        projOmega g cov ρ x0 e0 e0 • e1 -
        projOmega g cov ρ x0 e1 e0 • e0 ∧
    (projSemiSymmetricConn g cov ρ).ricciTensor x0 e1 e0 ≠
      cov.ricciTensor x0 e1 e0 +
        projTheta g cov ρ x0 e1 e0 -
        ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) *
          projOmega g cov ρ x0 e1 e0 := by
  intro g cov ρ x0 e0 e1 _
  have hcov : g.IsLeviCivitaConnection cov :=
    ContMDiffNondegenerateMetric.isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
  have hρ : CMDiff ∞ (T% ρ) := by
    rw [contMDiff_vectorSpace_iff_contDiff]
    exact ((EuclideanSpace.proj (1 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiff
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have hA : HasFDerivAt (ρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) A x0 :=
    A.hasFDerivAt
  have hρ0 : ρ x0 = 0 := by simp [ρ, x0]
  have hcov_e0 : cov ρ x0 e0 = 0 := by
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := ρ)
      hA.differentiableAt (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 e0)
    rw [hA.fderiv] at h
    simpa [A, e0] using h
  have hcov_e1 : cov ρ x0 e1 = e0 := by
    have h := TauCeti.Manifold.leviCivitaConnection_eq_fderiv_model_space (V := ρ)
      hA.differentiableAt (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 e1)
    rw [hA.fderiv] at h
    have h' := congrArg (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0).symm h
    simpa [A, e0, e1] using h'
  have hg0 (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0) : g x0 u v = inner ℝ u v := by
    simp [g]
  have hg00 : g x0 e0 e0 = 1 := by
    rw [hg0]
    change inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 1
    rw [EuclideanSpace.inner_single_left]; simp
  have hg10 : g x0 e1 e0 = 0 := by
    rw [hg0]
    change inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0
    rw [EuclideanSpace.inner_single_left]; simp
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  constructor
  · intro heq
    have htrue := curvatureTensor_projSemiSymmetricConn hcov hρ x0 e0 e1 e0
    rw [htrue, curvatureTensor_leviCivitaConnection_model_space x0, LinearMap.zero_apply,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_add] at heq
    have hcoeff := congrArg (fun w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x0 ↦
      g x0 w e0) heq
    simp only [projOmegaTrue_apply, projTheta_apply, projOmega_apply, map_sub, map_add, map_smul,
      sub_apply, add_apply, smul_apply, smul_eq_mul, hcov_e0, hcov_e1, hρ0, map_zero,
      zero_apply, hg00, hg10, hdim] at hcoeff
    norm_num at hcoeff
  · intro heq
    have htrue := ricciTensor_projSemiSymmetricConn hcov hρ x0 e1 e0
    rw [htrue, ricciTensor_leviCivitaConnection_model_space x0, LinearMap.zero_apply,
      LinearMap.zero_apply, zero_add, zero_add] at heq
    simp only [projOmegaTrue_apply, projTheta_apply, projOmega_apply, hcov_e0, hcov_e1, hρ0,
      map_zero, zero_apply, hg00, hdim] at heq
    norm_num at heq

end ProjSemiSymmetricConn

end Papers.arxiv_2105_13885

