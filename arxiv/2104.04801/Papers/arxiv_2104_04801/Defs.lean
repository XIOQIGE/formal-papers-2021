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

public import PaperLib.Geometry.Contact.SasakianCurvature
public import PaperLib.Geometry.Contact.SmoothAlmostContact
public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.DifferentialGeometry.RicciSolitonCalculus
public import PaperLib.Geometry.Riemannian.ConformalRicciSoliton
public import PaperLib.Geometry.TorseForming.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

/-!
# Core Definitions and Canonical Carriers for `arXiv:2104.04801`

Transparent paper-namespace aliases (`public abbrev`) recalling the canonical structures and
predicates of `arXiv:2104.04801` from `PaperLib`:

- `SolitonRegime`, `solitonRegimeOfReal` (Section 1 / Section 3 soliton qualitative regime).
- `IsConcurrentVectorField` (Definition 3.1, Eq. 3.25), instantiated directly via the canonical
  `Bundle.ContMDiffRiemannianMetric.IsConcurrent` predicate from
  `PaperLib.Geometry.TorseForming.Basic`.
- `IsAlmostConformalRicciSoliton`, `IsConformalRicciSoliton`,
  `IsAlmostConformalGradientRicciSoliton`, `IsConformalGradientRicciSoliton` (Section 1,
  Equations 1.7–1.8).
- `SmoothAlmostContactStructure`, `ContactDistribution` (Section 2, Equations 2.1–2.2, 2.5).
- `covDerivRicciOperator` (Section 3, Lemma 3.1 covariant derivative `(∇_u Q) v` of the Ricci
  operator).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_04801

open Bundle CovariantDerivative Metric TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

/-- Qualitative classification of a Ricci soliton as shrinking (`λ > 0`), steady (`λ = 0`), or
expanding (`λ < 0`). -/
@[nolint defsWithUnderscore]
abbrev SolitonRegime : Type := RiemannianGeometry.SolitonRegime

/-- The `SolitonRegime` determined by a scalar parameter `lam : ℝ`. -/
@[nolint defsWithUnderscore]
abbrev solitonRegimeOfReal : ℝ → SolitonRegime := RiemannianGeometry.solitonRegimeOfReal

section ContactDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A smooth **almost contact structure** `(φ, ξ, η)` on a smooth manifold `M`, without a pre-fixed
Riemannian metric (Section 2, Equations 2.1–2.2). -/
@[nolint defsWithUnderscore]
abbrev SmoothAlmostContactStructure
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  ContactGeometry.SmoothAlmostContactStructure I M

/-- The contact distribution `D = ker η ⊂ TM` of an almost contact metric manifold
(Section 2, Equation 2.5). -/
@[nolint defsWithUnderscore]
abbrev ContactDistribution
    {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (S : AlmostContactMetricStructure I M) (x : M) :
    Submodule ℝ (TangentSpace I x) :=
  ContactGeometry.contactDistribution S x

end ContactDefinitions

section SolitonDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- A **concurrent vector field** on a smooth Riemannian manifold (Definition 3.1, Equation 3.25),
recalled directly from `Bundle.ContMDiffRiemannianMetric.IsConcurrent`. -/
@[nolint defsWithUnderscore]
abbrev IsConcurrentVectorField (V : Π x : M, TangentSpace I x) : Prop :=
  (Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)).IsConcurrent V

variable [T2Space M]

/-- An **almost conformal Ricci soliton** `(V, λ)` with non-dynamical scalar pressure field `p`:
`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g` (Section 1, Equation 1.8). -/
@[nolint defsWithUnderscore]
abbrev IsAlmostConformalRicciSoliton
    (V : Π x : M, TangentSpace I x) (lam p : M → ℝ) : Prop :=
  RiemannianGeometry.IsAlmostConformalRicciSoliton I V lam p

/-- A **conformal Ricci soliton** `(V, λ)` with constant parameter `λ : ℝ`:
`𝓛_V g + 2 Ric = (2 λ - (p + 2 / dim M)) g` (Section 1, Equation 1.7). -/
@[nolint defsWithUnderscore]
abbrev IsConformalRicciSoliton
    (V : Π x : M, TangentSpace I x) (lam : ℝ) (p : M → ℝ) : Prop :=
  RiemannianGeometry.IsConformalRicciSoliton I V lam p

/-- An **almost conformal gradient Ricci soliton** with smooth potential `f : M → ℝ`, smooth
soliton function `λ : M → ℝ`, and pressure field `p : M → ℝ`, satisfying
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g` (Section 1, Equation 1.8). -/
@[nolint defsWithUnderscore]
abbrev IsAlmostConformalGradientRicciSoliton (f lam p : M → ℝ) : Prop :=
  RiemannianGeometry.IsAlmostConformalGradientRicciSoliton I f lam p

/-- A **conformal gradient Ricci soliton** with constant parameter `λ : ℝ`:
`Hess f + Ric = (λ - (p / 2 + 1 / dim M)) g`. -/
@[nolint defsWithUnderscore]
abbrev IsConformalGradientRicciSoliton (f : M → ℝ) (lam : ℝ) (p : M → ℝ) : Prop :=
  RiemannianGeometry.IsConformalGradientRicciSoliton I f lam p

/-- The covariant derivative `(∇_u Q) v` of the Ricci operator `Q`, characterized by metric
duality `⟪(∇_u Q) v, w⟫ = (∇_u Ric)(v, w)`. -/
@[nolint defsWithUnderscore]
abbrev covDerivRicciOperator (x : M) (u v : TangentSpace I x) : TangentSpace I x :=
  RiemannianGeometry.covDerivRicciOperator I x u v

end SolitonDefinitions

end Papers.arxiv_2104_04801
