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

public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import
  TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity

import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Core Definitions for Contact Pseudo-Metric Manifolds and $\eta$-Ricci Solitons

Smooth almost contact pseudo-metric structures `(φ, ξ, η, g)` with causal sign `ε ∈ {±1}`,
fundamental `2`-form `Φ`, contact pseudo-metric structures (`dη = Φ`), normality
(`[φ, φ] + 2 dη ⊗ ξ`), covariant derivatives `∇φ`, `∇η`, and `∇h`,
structure operator `h = (1/2) 𝓛_ξ φ`, `K`-contact and Sasakian pseudo-metric structures,
`(κ, μ)`-contact pseudo-metric manifolds, pseudo-Riemannian gradients and Hessians, and
`η`-Ricci / gradient `η`-Ricci solitons.

## Main declarations

- `AlmostContactPseudoMetricStructure`: smooth `(φ, ξ, η)` compatible with a nondegenerate metric
  `g` and causal sign `ε` satisfying `ε² = 1`.
- `AlmostContactPseudoMetricStructure.IsContactPseudoMetric`, `IsNormal`,
  `IsKContactPseudoMetric`, `IsSasakianPseudoMetric`: contact, normal, `K`-contact, and Sasakian
  pseudo-metric predicates.
- `AlmostContactPseudoMetricStructure.lieDerivPhi`, `lieDerivEta`, `hOp`, `covDerivHOp`: Lie
  derivatives of `φ`, `η` and the structure tensor `h = (1/2) 𝓛_ξ φ` with its covariant derivative.
- `AlmostContactPseudoMetricStructure.IsEtaEinstein`, `IsEtaEinsteinConst`,
  `IsDHomotheticallyFixed`, `IsKappaMuContactPseudoMetric`: curvature classes from Sections 2 and 4.
- `mgradient`, `hessian`, `ricciNormSq`, `covDerivRicciOp`, and
  `AlmostContactPseudoMetricStructure.IsEtaRicciSoliton`, `IsGradientEtaRicciSoliton`: gradient,
  Hessian, squared Ricci norm `Ric^{ij} Ric_{ij}`, covariant derivative of `Q`, and soliton
  equations (1) and (2).

## Source correspondence

- Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric
  manifolds*, `arXiv:2103.05052v1`, Sections 1 (eqs. (1)–(2)), 2 (eqs. (3)–(5), Definition 1), and
  4 (eq. (43)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_05052

open Bundle CovariantDerivative FiberBundle TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

/-- Scoped smoothness instance for the Levi-Civita connection of a smooth nondegenerate metric. -/
scoped instance instContMDiffCovariantDerivativeLeviCivita
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- Smoothness of the Levi-Civita connection of `g` in the native `ContMDiffCovariantDerivative`
class. -/
theorem contMDiffCovariantDerivative_leviCivita
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
  g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-! ### 1. Almost Contact Pseudo-Metric Structures -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth **almost contact pseudo-metric structure** `(φ, ξ, η, g)` on a manifold `M` with a
smooth nondegenerate metric `g` assigns to each `x : M` a pointwise
`TauCeti.AlmostContactStructure (TangentSpace I x)` together with a sign `eps ∈ {±1}`
(`eps ^ 2 = 1`) such that `ξ` is smooth, `φ` preserves smooth vector fields, and
`g(φ u, φ v) = g(u, v) - eps * η(u) * η(v)`. -/
structure AlmostContactPseudoMetricStructure
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) where
  /-- The underlying pointwise almost contact structure at each point. -/
  toAlmostContact : ∀ x : M, TauCeti.AlmostContactStructure (TangentSpace I x)
  /-- The causal sign `ε = g(ξ, ξ) ∈ {±1}`. -/
  eps : ℝ
  /-- Algebraic characterization `ε² = 1` of `ε ∈ {±1}`. -/
  eps_sq : eps ^ 2 = 1
  /-- Smoothness of the characteristic (Reeb) vector field `ξ`. -/
  contMDiff_ξ : CMDiff ∞ (T% fun x : M ↦ (toAlmostContact x).ξ)
  /-- Smoothness of the `(1, 1)`-tensor field `φ` acting on smooth vector fields. -/
  contMDiff_φ_apply : ∀ ⦃X : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% fun x ↦ (toAlmostContact x).φ (X x))
  /-- Metric compatibility `g(φ u, φ v) = g(u, v) - ε η(u) η(v)`. -/
  metric_φ_φ : ∀ (x : M) (u v : TangentSpace I x),
    g x ((toAlmostContact x).φ u) ((toAlmostContact x).φ v) =
      g x u v - eps * (toAlmostContact x).η u * (toAlmostContact x).η v

end Definition

namespace AlmostContactPseudoMetricStructure

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- The `(1, 1)`-tensor field `φ` at `x : M`. -/
@[expose] def φ (S : AlmostContactPseudoMetricStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x := (S.toAlmostContact x).φ

/-- The characteristic (Reeb) vector field `ξ` at `x : M`. -/
@[expose] def ξ (S : AlmostContactPseudoMetricStructure g) (x : M) : TangentSpace I x :=
  (S.toAlmostContact x).ξ

/-- The `1`-form `η` at `x : M`. -/
@[expose] def η (S : AlmostContactPseudoMetricStructure g) (x : M) :
    Module.Dual ℝ (TangentSpace I x) :=
  (S.toAlmostContact x).η

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.φ`. -/
theorem φ_def (S : AlmostContactPseudoMetricStructure g) (x : M) :
    S.φ x = (S.toAlmostContact x).φ := rfl

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.ξ`. -/
theorem ξ_def (S : AlmostContactPseudoMetricStructure g) (x : M) :
    S.ξ x = (S.toAlmostContact x).ξ := rfl

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.η`. -/
theorem η_def (S : AlmostContactPseudoMetricStructure g) (x : M) :
    S.η x = (S.toAlmostContact x).η := rfl

/-- Two almost contact pseudo-metric structures with the same `(φ, ξ, η)` and `eps` are equal. -/
@[ext]
theorem ext {S₁ S₂ : AlmostContactPseudoMetricStructure g}
    (heps : S₁.eps = S₂.eps)
    (hφ : ∀ x u, S₁.φ x u = S₂.φ x u) (hξ : ∀ x, S₁.ξ x = S₂.ξ x)
    (hη : ∀ x u, S₁.η x u = S₂.η x u) : S₁ = S₂ := by
  cases S₁; cases S₂; simp only [mk.injEq]
  refine ⟨?_, heps⟩
  funext x; exact TauCeti.AlmostContactStructure.ext (hφ x) (hξ x) (hη x)

/-- Either `ε = 1` or `ε = -1`. -/
theorem eps_eq_one_or_neg_one (S : AlmostContactPseudoMetricStructure g) :
    S.eps = 1 ∨ S.eps = -1 :=
  sq_eq_one_iff.mp S.eps_sq

/-- The causal sign `ε` is nonzero. -/
@[simp]
theorem eps_ne_zero (S : AlmostContactPseudoMetricStructure g) : S.eps ≠ 0 := by
  intro h; have := S.eps_sq; simp [h] at this

/-- Multiplying `ε` by itself gives `1`: `ε * ε = 1`. -/
@[simp, grind =]
theorem eps_mul_eps (S : AlmostContactPseudoMetricStructure g) : S.eps * S.eps = 1 := by
  simpa only [sq] using S.eps_sq

/-- Defining almost contact identity `φ(φ u) = -u + η(u) • ξ`. -/
@[simp, grind =]
theorem φ_apply_φ (S : AlmostContactPseudoMetricStructure g) (x : M) (u : TangentSpace I x) :
    S.φ x (S.φ x u) = -u + S.η x u • S.ξ x := (S.toAlmostContact x).φ_apply_φ u

/-- Normalization `η(ξ) = 1`. -/
@[simp, grind =]
theorem η_ξ (S : AlmostContactPseudoMetricStructure g) (x : M) : S.η x (S.ξ x) = 1 :=
  (S.toAlmostContact x).η_ξ

/-- Metric compatibility `g(φ u, φ v) = g(u, v) - ε η(u) η(v)`. -/
theorem metric_φ_φ' (S : AlmostContactPseudoMetricStructure g) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x u) (S.φ x v) = g x u v - S.eps * S.η x u * S.η x v := S.metric_φ_φ x u v

/-- The endomorphism `φ` annihilates `ξ`: `φ ξ = 0`. -/
@[simp, grind =]
theorem φ_ξ (S : AlmostContactPseudoMetricStructure g) (x : M) : S.φ x (S.ξ x) = 0 :=
  (S.toAlmostContact x).φ_ξ

/-- The `1`-form `η` annihilates the image of `φ`: `η(φ u) = 0`. -/
@[simp, grind =]
theorem η_φ (S : AlmostContactPseudoMetricStructure g) (x : M) (u : TangentSpace I x) :
    S.η x (S.φ x u) = 0 := (S.toAlmostContact x).η_φ u

/-- Metric duality `g(u, ξ) = ε η(u)`. -/
@[simp, grind =]
theorem metric_ξ_right (S : AlmostContactPseudoMetricStructure g) (x : M) (u : TangentSpace I x) :
    g x u (S.ξ x) = S.eps * S.η x u := by
  have h := S.metric_φ_φ' x u (S.ξ x)
  rw [S.φ_ξ, map_zero, S.η_ξ, mul_one] at h; linarith

/-- Metric duality `g(ξ, u) = ε η(u)`. -/
@[simp, grind =]
theorem metric_ξ_left (S : AlmostContactPseudoMetricStructure g) (x : M) (u : TangentSpace I x) :
    g x (S.ξ x) u = S.eps * S.η x u := by
  rw [g.apply_comm, S.metric_ξ_right]

/-- Recovering `η` from `g(ξ, ·)`: `η(u) = ε g(ξ, u)`. -/
theorem η_eq_eps_mul_metric_ξ (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u : TangentSpace I x) : S.η x u = S.eps * g x (S.ξ x) u := by
  rw [S.metric_ξ_left, ← mul_assoc, S.eps_mul_eps, one_mul]

/-- Causal length of `ξ`: `g(ξ, ξ) = ε`. -/
@[grind =]
theorem metric_ξ_ξ (S : AlmostContactPseudoMetricStructure g) (x : M) :
    g x (S.ξ x) (S.ξ x) = S.eps := by
  rw [S.metric_ξ_right, S.η_ξ, mul_one]

/-- Skew-adjointness of `φ` with respect to `g`: `g(φ u, v) = -g(u, φ v)`. -/
theorem metric_φ_left (S : AlmostContactPseudoMetricStructure g) (x : M) (u v : TangentSpace I x) :
    g x (S.φ x u) v = -g x u (S.φ x v) := by
  have h := S.metric_φ_φ' x u (S.φ x v)
  rw [S.φ_apply_φ, S.η_φ, mul_zero, sub_zero, map_add, map_neg, map_smul, smul_eq_mul,
    S.metric_ξ_right, S.η_φ, mul_zero, mul_zero, add_zero] at h
  linarith

/-- Skew-adjointness of `φ` in the right slot: `g(u, φ v) = -g(φ u, v)`. -/
theorem metric_φ_right (S : AlmostContactPseudoMetricStructure g) (x : M) (u v : TangentSpace I x) :
    g x u (S.φ x v) = -g x (S.φ x u) v := by
  rw [S.metric_φ_left, neg_neg]

/-- Every tangent vector `u` is `g`-orthogonal to `φ u`: `g(φ u, u) = 0`. -/
@[simp, grind =]
theorem metric_φ_self (S : AlmostContactPseudoMetricStructure g) (x : M) (u : TangentSpace I x) :
    g x (S.φ x u) u = 0 := by
  have h := S.metric_φ_left x u u; rw [g.apply_comm] at h ⊢; linarith

/-- `ξ` is spacelike at `x` if and only if `ε = 1`. -/
theorem isSpacelikeAt_ξ_iff (S : AlmostContactPseudoMetricStructure g) (x : M) :
    g.IsSpacelikeAt x (S.ξ x) ↔ S.eps = 1 := by
  rw [ContMDiffNondegenerateMetric.isSpacelikeAt_iff, S.metric_ξ_ξ]
  rcases S.eps_eq_one_or_neg_one with h | h <;> simp only [h] <;> norm_num

/-- `ξ` is timelike at `x` if and only if `ε = -1`. -/
theorem isTimelikeAt_ξ_iff (S : AlmostContactPseudoMetricStructure g) (x : M) :
    g.IsTimelikeAt x (S.ξ x) ↔ S.eps = -1 := by
  rw [ContMDiffNondegenerateMetric.isTimelikeAt_iff, S.metric_ξ_ξ]
  rcases S.eps_eq_one_or_neg_one with h | h <;> simp only [h] <;> norm_num

/-- Smoothness of `x ↦ η_x (X x)` for any smooth vector field `X`. -/
theorem contMDiff_η_apply (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ S.η x (X x)) := by
  have hfun : (fun x ↦ S.η x (X x)) = fun x ↦ S.eps * g x (S.ξ x) (X x) :=
    funext fun x ↦ S.η_eq_eps_mul_metric_ξ x (X x)
  rw [hfun]
  have hp : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ g x (S.ξ x) (X x)) := fun x ↦ by
    simpa [-metric_ξ_left, ξ_def] using (contMDiffAt_totalSpace_iff.mp
      ((g.contMDiff x).clm_bundle_apply₂ (S.contMDiff_ξ x) (hX x))).2
  exact contMDiff_const.mul hp

/-- Differentiability at `x` of `y ↦ φ_y (X y)`. -/
theorem mdifferentiableAt_φ_apply (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (T% fun y ↦ S.φ y (X y)) x :=
  (S.contMDiff_φ_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of `y ↦ η_y (X y)`. -/
theorem mdifferentiableAt_η_apply (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    MDiffAt (fun y ↦ S.η y (X y)) x :=
  (S.contMDiff_η_apply hX).contMDiffAt.mdifferentiableAt (by simp)

/-- Differentiability at `x` of `ξ`. -/
theorem mdifferentiableAt_ξ (S : AlmostContactPseudoMetricStructure g) (x : M) :
    MDiffAt (T% S.ξ) x :=
  S.contMDiff_ξ.contMDiffAt.mdifferentiableAt (by simp)

/-! ### 2. Fundamental `2`-Form, Contact Condition, Normality, and Lie Derivatives -/

/-- The fundamental `2`-form `Φ(u, v) = g(u, φ v)`. -/
@[expose] def fundamentalForm (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u v : TangentSpace I x) : ℝ := g x u (S.φ x v)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.fundamentalForm`. -/
theorem fundamentalForm_def (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = g x u (S.φ x v) := rfl

/-- Skew-symmetry of the fundamental `2`-form: `Φ(u, v) = -Φ(v, u)`. -/
theorem fundamentalForm_swap (S : AlmostContactPseudoMetricStructure g) (x : M)
    (u v : TangentSpace I x) : S.fundamentalForm x u v = -S.fundamentalForm x v u := by
  rw [fundamentalForm_def, fundamentalForm_def, S.metric_φ_right, g.apply_comm]

/-- Twice the exterior derivative `2 dη(X, Y) = X(η Y) - Y(η X) - η([X, Y])`. -/
@[expose] def twoDEta (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
    mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.twoDEta`. -/
theorem twoDEta_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.twoDEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      mvfderiv I (fun y ↦ S.η y (X y)) x (Y x) - S.η x (mlieBracket I X Y x) := rfl

/-- The exterior derivative `dη(X, Y) = (1 / 2) * (X(η Y) - Y(η X) - η([X, Y]))`. -/
@[expose] def extDerivEta (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ := (1 / 2 : ℝ) * S.twoDEta X Y x

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.extDerivEta`. -/
theorem extDerivEta_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.extDerivEta X Y x = (1 / 2 : ℝ) * S.twoDEta X Y x := rfl

/-- Doubling `extDerivEta` recovers `twoDEta`: `2 * dη(X, Y) = 2 dη(X, Y)`. -/
@[simp, grind =]
theorem two_mul_extDerivEta (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    2 * S.extDerivEta X Y x = S.twoDEta X Y x := by
  rw [extDerivEta_def]; ring

/-- A smooth almost contact pseudo-metric structure `(φ, ξ, η, g)` is a **contact pseudo-metric
structure** if `dη(X, Y) = Φ(X, Y) = g(X, φ Y)` for all smooth vector fields `X, Y`. -/
@[expose] def IsContactPseudoMetric (S : AlmostContactPseudoMetricStructure g) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.extDerivEta X Y x = S.fundamentalForm x (X x) (Y x)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsContactPseudoMetric`. -/
theorem isContactPseudoMetric_def (S : AlmostContactPseudoMetricStructure g) :
    S.IsContactPseudoMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.extDerivEta X Y x = S.fundamentalForm x (X x) (Y x) := Iff.rfl

/-- Characterization of `IsContactPseudoMetric` in terms of `twoDEta`:
`2 dη(X, Y) = 2 g(X, φ Y)`. -/
theorem isContactPseudoMetric_iff_twoDEta (S : AlmostContactPseudoMetricStructure g) :
    S.IsContactPseudoMetric ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
        S.twoDEta X Y x = 2 * g x (X x) (S.φ x (Y x)) := by
  refine ⟨fun h X Y hX hY x ↦ ?_, fun h X Y hX hY x ↦ ?_⟩
  · have hx := h hX hY x; rw [extDerivEta_def, fundamentalForm_def] at hx; linarith
  · have hx := h hX hY x; rw [extDerivEta_def, fundamentalForm_def]; linarith

/-- The Nijenhuis torsion `[φ, φ](X, Y)` of `φ`. -/
@[expose] def nijenhuisTorsion (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
    S.φ x (S.φ x (mlieBracket I X Y x)) -
    S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
    S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.nijenhuisTorsion`. -/
theorem nijenhuisTorsion_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.nijenhuisTorsion X Y x =
      mlieBracket I (fun y ↦ S.φ y (X y)) (fun y ↦ S.φ y (Y y)) x +
        S.φ x (S.φ x (mlieBracket I X Y x)) -
        S.φ x (mlieBracket I (fun y ↦ S.φ y (X y)) Y x) -
        S.φ x (mlieBracket I X (fun y ↦ S.φ y (Y y)) x) := rfl

/-- The normality tensor `N^(1)(X, Y) = [φ, φ](X, Y) + 2 dη(X, Y) • ξ`. -/
@[expose] def normalityTensor (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.normalityTensor`. -/
theorem normalityTensor_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.normalityTensor X Y x = S.nijenhuisTorsion X Y x + S.twoDEta X Y x • S.ξ x := rfl

/-- An almost contact pseudo-metric structure is **normal** if `[φ, φ] + 2 dη ⊗ ξ = 0`. -/
@[expose] def IsNormal (S : AlmostContactPseudoMetricStructure g) : Prop :=
  ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
    CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsNormal`. -/
theorem isNormal_def (S : AlmostContactPseudoMetricStructure g) :
    S.IsNormal ↔ ∀ ⦃X Y : Π x : M, TangentSpace I x⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M, S.normalityTensor X Y x = 0 := Iff.rfl

/-- A normal contact pseudo-metric manifold is a **Sasakian pseudo-metric manifold**. -/
@[expose] def IsSasakianPseudoMetric (S : AlmostContactPseudoMetricStructure g) : Prop :=
  S.IsContactPseudoMetric ∧ S.IsNormal

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsSasakianPseudoMetric`. -/
theorem isSasakianPseudoMetric_def (S : AlmostContactPseudoMetricStructure g) :
    S.IsSasakianPseudoMetric ↔ S.IsContactPseudoMetric ∧ S.IsNormal := Iff.rfl

/-- The Lie derivative `(𝓛_V φ)(X) = [V, φ X] - φ [V, X]` of `φ` along a vector field `V`. -/
@[expose] def lieDerivPhi (S : AlmostContactPseudoMetricStructure g)
    (V X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  mlieBracket I V (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I V X x)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.lieDerivPhi`. -/
theorem lieDerivPhi_def (S : AlmostContactPseudoMetricStructure g)
    (V X : Π x : M, TangentSpace I x) (x : M) :
    S.lieDerivPhi V X x =
      mlieBracket I V (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I V X x) := rfl

/-- The Lie derivative `(𝓛_V η)(X) = V(η X) - η([V, X])` of `η` along a vector field `V`. -/
@[expose] def lieDerivEta (S : AlmostContactPseudoMetricStructure g)
    (V X : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (X y)) x (V x) - S.η x (mlieBracket I V X x)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.lieDerivEta`. -/
theorem lieDerivEta_def (S : AlmostContactPseudoMetricStructure g)
    (V X : Π x : M, TangentSpace I x) (x : M) :
    S.lieDerivEta V X x =
      mvfderiv I (fun y ↦ S.η y (X y)) x (V x) - S.η x (mlieBracket I V X x) := rfl

/-- The Lie derivative `(𝓛_ξ φ)(X) = [ξ, φ X] - φ [ξ, X]`. -/
@[expose] def lieDerivXiPhi (S : AlmostContactPseudoMetricStructure g)
    (X : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  S.lieDerivPhi S.ξ X x

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.lieDerivXiPhi`. -/
theorem lieDerivXiPhi_def (S : AlmostContactPseudoMetricStructure g)
    (X : Π x : M, TangentSpace I x) (x : M) :
    S.lieDerivXiPhi X x =
      mlieBracket I S.ξ (fun y ↦ S.φ y (X y)) x - S.φ x (mlieBracket I S.ξ X x) := rfl

/-! ### 3. Covariant Derivatives, Structure Operator `h`, and Curvature Classes -/

section Covariant

variable [FiniteDimensional ℝ E]

/-- The covariant derivative `(∇_X φ)(Y) = ∇_X (φ Y) - φ (∇_X Y)` under the Levi-Civita
connection `∇` of `g`. -/
@[expose] def covDerivPhi (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x (X x) -
    S.φ x (g.leviCivitaConnection Y x (X x))

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.covDerivPhi`. -/
theorem covDerivPhi_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivPhi X Y x = g.leviCivitaConnection (fun y ↦ S.φ y (Y y)) x (X x) -
      S.φ x (g.leviCivitaConnection Y x (X x)) := rfl

/-- The covariant derivative `(∇_X η)(Y) = X(η Y) - η(∇_X Y)` under the Levi-Civita
connection `∇` of `g`. -/
@[expose] def covDerivEta (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : ℝ :=
  mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) - S.η x (g.leviCivitaConnection Y x (X x))

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.covDerivEta`. -/
theorem covDerivEta_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivEta X Y x = mvfderiv I (fun y ↦ S.η y (Y y)) x (X x) -
      S.η x (g.leviCivitaConnection Y x (X x)) := rfl

/-- A contact pseudo-metric manifold `(M, φ, ξ, η, g)` is **`K`-contact** if `ξ` is a Killing
vector field of `g`. -/
@[expose] def IsKContactPseudoMetric (S : AlmostContactPseudoMetricStructure g) : Prop :=
  S.IsContactPseudoMetric ∧ g.IsKillingField g.leviCivitaConnection S.ξ

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsKContactPseudoMetric`. -/
theorem isKContactPseudoMetric_def (S : AlmostContactPseudoMetricStructure g) :
    S.IsKContactPseudoMetric ↔
      S.IsContactPseudoMetric ∧ g.IsKillingField g.leviCivitaConnection S.ξ := Iff.rfl

section Hausdorff

variable [T2Space M]

/-- Smoothness of `φ` as a section of the endomorphism bundle `Hom(TM, TM)`. -/
theorem contMDiff_φ (S : AlmostContactPseudoMetricStructure g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (S.φ x).toContinuousLinearMap) := by
  rw [contMDiff_hom_iff]
  intro X hX
  exact S.contMDiff_φ_apply hX

/-- Differentiability at `x` of `y ↦ φ_y (X y)` for any vector field `X` differentiable at `x`. -/
theorem mdifferentiableAt_φ_apply' (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ S.φ y (X y)) x :=
  ((S.contMDiff_φ x).mdifferentiableAt (by simp)).clm_bundle_apply hX

private theorem tensorialAt_hOpAux (S : AlmostContactPseudoMetricStructure g) (x : M) :
    TensorialAt I E (fun X : Π y : M, TangentSpace I y ↦
      S.covDerivPhi S.ξ X x - g.leviCivitaConnection S.ξ x (S.φ x (X x)) +
        S.φ x (g.leviCivitaConnection S.ξ x (X x))) x where
  smul {f X} hf hX := by
    have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
    have hφ_smul : (fun y ↦ S.φ y ((f • X) y)) = f • (fun y ↦ S.φ y (X y)) := by
      funext y; simp only [Pi.smul_apply', map_smul]
    have h1 : S.covDerivPhi S.ξ (f • X) x = f x • S.covDerivPhi S.ξ X x := by
      rw [covDerivPhi_def, hφ_smul,
        hcov.leibniz (S.mdifferentiableAt_φ_apply' hX) hf (Set.mem_univ x),
        hcov.leibniz hX hf (Set.mem_univ x)]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
        covDerivPhi_def]
      module
    rw [h1]
    simp only [Pi.smul_apply', map_smul]
    module
  add {X Y} hX hY := by
    have hcov := g.leviCivitaConnection.isCovariantDerivativeOn (s := Set.univ)
    have hφ_add : (fun y ↦ S.φ y ((X + Y) y)) =
        (fun y ↦ S.φ y (X y)) + (fun y ↦ S.φ y (Y y)) := by
      funext y; simp only [Pi.add_apply, map_add]
    have h1 : S.covDerivPhi S.ξ (X + Y) x =
        S.covDerivPhi S.ξ X x + S.covDerivPhi S.ξ Y x := by
      rw [covDerivPhi_def, hφ_add,
        hcov.add (S.mdifferentiableAt_φ_apply' hX) (S.mdifferentiableAt_φ_apply' hY)
          (Set.mem_univ x),
        hcov.add hX hY (Set.mem_univ x)]
      simp only [add_apply, map_add, covDerivPhi_def]
      module
    rw [h1]
    simp only [Pi.add_apply, map_add]
    module

/-- The structural `(1, 1)`-tensor field `h = (1 / 2) 𝓛_ξ φ` on a contact pseudo-metric manifold,
constructed pointwise as a linear endomorphism `T_x M →ₗ[ℝ] T_x M`. -/
def hOp (S : AlmostContactPseudoMetricStructure g) (x : M) :
    TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  (1 / 2 : ℝ) • (TensorialAt.mkHom (fun X ↦
    S.covDerivPhi S.ξ X x - g.leviCivitaConnection S.ξ x (S.φ x (X x)) +
      S.φ x (g.leviCivitaConnection S.ξ x (X x))) x (S.tensorialAt_hOpAux x)).toLinearMap

/-- Covariant-derivative evaluation formula for `hOp` on any vector field differentiable at `x`. -/
theorem hOp_apply_eq_covDeriv (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    S.hOp x (X x) = (1 / 2 : ℝ) • (S.covDerivPhi S.ξ X x -
      g.leviCivitaConnection S.ξ x (S.φ x (X x)) +
      S.φ x (g.leviCivitaConnection S.ξ x (X x))) := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  dsimp only [hOp, LinearMap.smul_apply, ContinuousLinearMap.coe_coe]
  exact congrArg ((1 / 2 : ℝ) • ·) (TensorialAt.mkHom_apply (S.tensorialAt_hOpAux x) hX)

/-- Evaluation of `hOp` on any smooth vector field `X` coincides with `(1 / 2) • 𝓛_ξ φ (X)`. -/
theorem hOp_apply_eq (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.hOp x (X x) = (1 / 2 : ℝ) • S.lieDerivXiPhi X x := by
  have ht : ∀ {U V : Π y : M, TangentSpace I y},
      MDiffAt (T% U) x → MDiffAt (T% V) x →
      g.leviCivitaConnection V x (U x) - g.leviCivitaConnection U x (V x) =
        mlieBracket I U V x := fun hU hV ↦
    (g.leviCivitaConnection.torsion_eq_zero_iff.mp
      g.isLeviCivitaConnection_leviCivitaConnection.torsion) hU hV
  rw [S.hOp_apply_eq_covDeriv (hX.mdifferentiableAt (by simp)), lieDerivXiPhi_def, covDerivPhi_def,
    ← ht (S.mdifferentiableAt_ξ x) (S.mdifferentiableAt_φ_apply hX x),
    ← ht (S.mdifferentiableAt_ξ x) (hX.mdifferentiableAt (by simp)), map_sub]
  congr 1; abel

/-- Applying `hOp` preserves smooth vector fields. -/
theorem contMDiff_hOp_apply (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} (hX : CMDiff ∞ (T% X)) :
    CMDiff ∞ (T% fun x ↦ S.hOp x (X x)) := by
  have hbr1 : CMDiff ∞ (T% (mlieBracket I S.ξ (fun y ↦ S.φ y (X y)))) :=
    VectorField.contMDiff_mlieBracket S.contMDiff_ξ (S.contMDiff_φ_apply hX)
  have hbr2 : CMDiff ∞ (T% (mlieBracket I S.ξ X)) :=
    VectorField.contMDiff_mlieBracket S.contMDiff_ξ hX
  have hsm := (contMDiff_const (c := (1 / 2 : ℝ))).smul_section
    (hbr1.sub_section (S.contMDiff_φ_apply hbr2))
  exact hsm.congr fun x ↦ TotalSpace.ext rfl (heq_of_eq (S.hOp_apply_eq hX x))

/-- Smoothness of `hOp` as a section of the endomorphism bundle `Hom(TM, TM)`. -/
theorem contMDiff_hOp (S : AlmostContactPseudoMetricStructure g) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) x
        (S.hOp x).toContinuousLinearMap) := by
  rw [contMDiff_hom_iff]
  intro X hX
  exact S.contMDiff_hOp_apply hX

/-- Differentiability at `x` of `y ↦ h_y (X y)` for any vector field `X` differentiable at `x`. -/
theorem mdifferentiableAt_hOp_apply (S : AlmostContactPseudoMetricStructure g)
    {X : Π x : M, TangentSpace I x} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (T% fun y ↦ S.hOp y (X y)) x :=
  ((S.contMDiff_hOp x).mdifferentiableAt (by simp)).clm_bundle_apply hX

/-- The covariant derivative `(∇_X h)(Y) = ∇_X (h Y) - h (∇_X Y)` of the structure tensor `h`. -/
@[expose] def covDerivHOp (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  g.leviCivitaConnection (fun y ↦ S.hOp y (Y y)) x (X x) -
    S.hOp x (g.leviCivitaConnection Y x (X x))

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.covDerivHOp`. -/
theorem covDerivHOp_def (S : AlmostContactPseudoMetricStructure g)
    (X Y : Π x : M, TangentSpace I x) (x : M) :
    S.covDerivHOp X Y x = g.leviCivitaConnection (fun y ↦ S.hOp y (Y y)) x (X x) -
      S.hOp x (g.leviCivitaConnection Y x (X x)) := rfl

/-- An almost contact pseudo-metric manifold is **`η`-Einstein** with smooth functions
`a, b : M → ℝ` if `a` and `b` are smooth and `Ric(u, v) = a(x) g(u, v) + b(x) η(u) η(v)`. -/
@[expose] def IsEtaEinstein (S : AlmostContactPseudoMetricStructure g) (a b : M → ℝ) : Prop :=
  ContMDiff I 𝓘(ℝ) ∞ a ∧ ContMDiff I 𝓘(ℝ) ∞ b ∧
    ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x u v = a x * g x u v + b x * S.η x u * S.η x v

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsEtaEinstein`. -/
theorem isEtaEinstein_def (S : AlmostContactPseudoMetricStructure g) (a b : M → ℝ) :
    S.IsEtaEinstein a b ↔
      ContMDiff I 𝓘(ℝ) ∞ a ∧ ContMDiff I 𝓘(ℝ) ∞ b ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.ricciTensor x u v =
            a x * g x u v + b x * S.η x u * S.η x v := Iff.rfl

/-- Constant-coefficient **`η`-Einstein** condition for scalars `a, b : ℝ`:
`Ric(u, v) = a g(u, v) + b η(u) η(v)` everywhere on `M`. -/
@[expose] def IsEtaEinsteinConst (S : AlmostContactPseudoMetricStructure g) (a b : ℝ) : Prop :=
  ∀ (x : M) (u v : TangentSpace I x),
    g.leviCivitaConnection.ricciTensor x u v = a * g x u v + b * S.η x u * S.η x v

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsEtaEinsteinConst`. -/
theorem isEtaEinsteinConst_def (S : AlmostContactPseudoMetricStructure g) (a b : ℝ) :
    S.IsEtaEinsteinConst a b ↔ ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.ricciTensor x u v = a * g x u v + b * S.η x u * S.η x v := Iff.rfl

/-- A constant-coefficient `η`-Einstein structure is `η`-Einstein with constant smooth functions. -/
theorem IsEtaEinsteinConst.isEtaEinstein {S : AlmostContactPseudoMetricStructure g} {a b : ℝ}
    (h : S.IsEtaEinsteinConst a b) : S.IsEtaEinstein (fun _ ↦ a) (fun _ ↦ b) :=
  ⟨contMDiff_const, contMDiff_const, h⟩

/-- Equivalence between `IsEtaEinsteinConst` and `IsEtaEinstein` for constant functions. -/
theorem isEtaEinsteinConst_iff_isEtaEinstein (S : AlmostContactPseudoMetricStructure g) (a b : ℝ) :
    S.IsEtaEinsteinConst a b ↔ S.IsEtaEinstein (fun _ ↦ a) (fun _ ↦ b) :=
  ⟨IsEtaEinsteinConst.isEtaEinstein, fun h ↦ h.2.2⟩

/-- An `η`-Einstein `K`-contact pseudo-metric manifold with `a = -2ε` is
**`𝒟`-homothetically fixed**. -/
@[expose] def IsDHomotheticallyFixed (S : AlmostContactPseudoMetricStructure g) : Prop :=
  S.IsKContactPseudoMetric ∧ ∃ b : ℝ, S.IsEtaEinsteinConst (-2 * S.eps) b

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsDHomotheticallyFixed`. -/
theorem isDHomotheticallyFixed_def (S : AlmostContactPseudoMetricStructure g) :
    S.IsDHomotheticallyFixed ↔
      S.IsKContactPseudoMetric ∧ ∃ b : ℝ, S.IsEtaEinsteinConst (-2 * S.eps) b := Iff.rfl

/-- A contact pseudo-metric manifold is a **`(κ, μ)`-contact pseudo-metric manifold** for constants
`κ, μ : ℝ` if `R(X, Y)ξ = εκ(η(Y)X - η(X)Y) + εμ(η(Y)hX - η(X)hY)`. -/
@[expose] def IsKappaMuContactPseudoMetric (S : AlmostContactPseudoMetricStructure g)
    (κ μ : ℝ) : Prop :=
  S.IsContactPseudoMetric ∧
    ∀ (x : M) (u v : TangentSpace I x),
      g.leviCivitaConnection.curvatureTensor x u v (S.ξ x) =
        (S.eps * κ) • (S.η x v • u - S.η x u • v) +
          (S.eps * μ) • (S.η x v • S.hOp x u - S.η x u • S.hOp x v)

/-- Unfolding lemma for `AlmostContactPseudoMetricStructure.IsKappaMuContactPseudoMetric`. -/
theorem isKappaMuContactPseudoMetric_def (S : AlmostContactPseudoMetricStructure g)
    (κ μ : ℝ) :
    S.IsKappaMuContactPseudoMetric κ μ ↔
      S.IsContactPseudoMetric ∧
        ∀ (x : M) (u v : TangentSpace I x),
          g.leviCivitaConnection.curvatureTensor x u v (S.ξ x) =
            (S.eps * κ) • (S.η x v • u - S.η x u • v) +
              (S.eps * μ) • (S.η x v • S.hOp x u - S.η x u • S.hOp x v) := Iff.rfl

end Hausdorff

end Covariant

end Pointwise

end AlmostContactPseudoMetricStructure

/-! ### 4. Pseudo-Riemannian Gradient, Hessian, Ricci Norm, and `η`-Ricci Solitons -/

section GradientHessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- The **pseudo-Riemannian gradient** `Df = g♯(df)` of a function `f : M → ℝ`, characterized by
`g(Df, u) = df(u)`. -/
@[expose] def mgradient (f : M → ℝ) (x : M) : TangentSpace I x :=
  g.sharp x (mvfderiv I f x).toLinearMap

/-- Unfolding lemma for `mgradient`. -/
theorem mgradient_def (f : M → ℝ) (x : M) :
    mgradient g f x = g.sharp x (mvfderiv I f x).toLinearMap := rfl

/-- Fundamental duality `g(Df, u) = df(u)` of the pseudo-Riemannian gradient. -/
@[simp, grind =]
theorem apply_mgradient (f : M → ℝ) (x : M) (u : TangentSpace I x) :
    g x (mgradient g f x) u = mvfderiv I f x u := by
  rw [mgradient_def, g.apply_sharp_apply]; rfl

/-- Symmetry form `g(u, Df) = df(u)` of the pseudo-Riemannian gradient. -/
@[simp, grind =]
theorem apply_right_mgradient (f : M → ℝ) (x : M) (u : TangentSpace I x) :
    g x u (mgradient g f x) = mvfderiv I f x u := by
  rw [g.apply_comm, apply_mgradient]

/-- Smoothness of `Df` for any smooth function `f : M → ℝ`. -/
theorem contMDiff_mgradient [T2Space M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    CMDiff ∞ (T% (mgradient g f)) := by
  have hcot : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) x (mvfderiv I f x)) := by
    rw [contMDiff_hom_iff]
    intro X hX
    have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ mvfderiv I f x (X x)) :=
      (hf.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX
    intro x
    exact Bundle.contMDiffAt_totalSpace_iff.mpr
      ⟨contMDiffAt_id, by simpa [Bundle.Trivial.fiberBundle_trivializationAt'] using h1 x⟩
  exact g.contMDiff_sharp le_rfl hcot

/-- The **pseudo-Riemannian Hessian** `(Hess f)(u, v) = g(∇_u Df, v)` of a function `f : M → ℝ`
with respect to the Levi-Civita connection `∇` of `g`. -/
@[expose] def hessian (f : M → ℝ) (x : M) (u v : TangentSpace I x) : ℝ :=
  g x (g.leviCivitaConnection (mgradient g f) x u) v

/-- Unfolding lemma for `hessian`. -/
theorem hessian_def (f : M → ℝ) (x : M) (u v : TangentSpace I x) :
    hessian g f x u v = g x (g.leviCivitaConnection (mgradient g f) x u) v := rfl

/-- Symmetry of the pseudo-Riemannian Hessian `(Hess f)(u, v) = (Hess f)(v, u)` for smooth `f`. -/
theorem hessian_comm [T2Space M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (x : M) (u v : TangentSpace I x) :
    hessian g f x u v = hessian g f x v u := by
  let _ : IsManifold I (minSmoothness ℝ 2) M :=
    IsManifold.of_le (m := minSmoothness ℝ 2) (n := ∞) (by simp)
  have hcov := g.isLeviCivitaConnection_leviCivitaConnection
  obtain ⟨U, hU, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  have hUd : MDiffAt (T% U) x := hU.mdifferentiableAt (by simp)
  have hVd : MDiffAt (T% V) x := hV.mdifferentiableAt (by simp)
  have hDf : CMDiff ∞ (T% (mgradient g f)) := contMDiff_mgradient g hf
  have hDfd : MDiffAt (T% (mgradient g f)) x := hDf.mdifferentiableAt (by simp)
  have hmU := hcov.isMetricCompatible.mvfderiv_eq hDfd hVd (U x)
  have hmV := hcov.isMetricCompatible.mvfderiv_eq hDfd hUd (V x)
  have ht := (g.leviCivitaConnection.torsion_eq_zero_iff.mp hcov.torsion) hUd hVd
  have hfunU : (fun y ↦ g y (mgradient g f y) (V y)) = fun y ↦ mvfderiv I f y (V y) :=
    funext fun y ↦ apply_mgradient g f y (V y)
  have hfunV : (fun y ↦ g y (mgradient g f y) (U y)) = fun y ↦ mvfderiv I f y (U y) :=
    funext fun y ↦ apply_mgradient g f y (U y)
  rw [hfunU, apply_mgradient] at hmU
  rw [hfunV, apply_mgradient] at hmV
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.of_le (by simp)
  have hcomm := mvfderiv_mlieBracket hf2.contMDiffAt (by simp) hUd hVd
  rw [← ht, map_sub] at hcomm
  rw [hessian_def, hessian_def]
  linarith

/-- Lie derivative of `g` along the gradient `Df` equals twice the Hessian:
`(𝓛_{Df} g)(u, v) = 2 (Hess f)(u, v)`. -/
theorem lieDerivMetric_mgradient_eq_two_mul_hessian [T2Space M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (u v : TangentSpace I x) :
    g.lieDerivMetric g.leviCivitaConnection (mgradient g f) x u v = 2 * hessian g f x u v := by
  rw [ContMDiffNondegenerateMetric.lieDerivMetric_apply, ← hessian_def, g.apply_comm x u,
    ← hessian_def, hessian_comm g hf x v u]
  ring

section HausdorffCurvature

variable [T2Space M]

/-- The **squared norm of the Ricci tensor** `Ric^{ij} Ric_{ij} = tr(Q²)` with respect to `g`,
where `Q` is the Ricci operator `g.ricciOp g.leviCivitaConnection`. -/
@[expose] def ricciNormSq (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    ((g.ricciOp g.leviCivitaConnection x).comp (g.ricciOp g.leviCivitaConnection x))

/-- Unfolding lemma for `ricciNormSq`. -/
theorem ricciNormSq_def (x : M) :
    ricciNormSq g x = LinearMap.trace ℝ (TangentSpace I x)
      ((g.ricciOp g.leviCivitaConnection x).comp (g.ricciOp g.leviCivitaConnection x)) := rfl

/-- Pseudo-orthonormal basis expansion `Ric^{ij} Ric_{ij} = ∑ i, ∑ j, σ i * σ j * Ric(b i, b j)²`
for the Levi-Civita Ricci tensor of `g`. -/
theorem ricciNormSq_eq_sum_pseudoOrthonormal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : M) (b : Module.Basis ι ℝ (TangentSpace I x)) (σ : ι → ℝ)
    (hσ : ∀ i, σ i ^ 2 = 1) (hb : ∀ i j, g x (b i) (b j) = if i = j then σ i else 0) :
    ricciNormSq g x =
      ∑ i, ∑ j, σ i * σ j * (g.leviCivitaConnection.ricciTensor x (b i) (b j)) ^ 2 := by
  let Q := g.ricciOp g.leviCivitaConnection x
  rw [ricciNormSq_def, ← LinearMap.BilinForm.metricTrace_compLeft (g x).toBilinForm
      (g.nondegenerate x),
    LinearMap.BilinForm.metricTrace_eq_sum_pseudoOrthonormal _ (g.nondegenerate x) _ b σ hσ
      (fun i j ↦ by simpa only [ContinuousLinearMap.toBilinForm_apply] using hb i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQ_exp : Q (b i) =
      ∑ j, (σ j * g.leviCivitaConnection.ricciTensor x (b i) (b j)) • b j := by
    apply sub_eq_zero.mp
    apply (g.nondegenerate x).1
    intro w
    change g x (Q (b i) - ∑ j, (σ j * g.leviCivitaConnection.ricciTensor x (b i) (b j)) • b j) w =
      0
    rw [map_sub, sub_apply, sub_eq_zero, ← b.sum_repr w, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, map_sum]
    simp only [map_smul, sum_apply, smul_apply, smul_eq_mul, hb, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp only [Q]
    rw [g.apply_ricciOp_apply]
    have hσk : σ k * σ k = 1 := by simpa [sq] using hσ k
    have hmul : σ k * g.leviCivitaConnection.ricciTensor x (b i) (b k) * σ k =
        (σ k * σ k) * g.leviCivitaConnection.ricciTensor x (b i) (b k) := by ring
    rw [hmul, hσk, one_mul]
  have hself : g x (Q (Q (b i))) (b i) = g x (Q (b i)) (Q (b i)) :=
    g.isLeviCivitaConnection_leviCivitaConnection.apply_ricciOp_comm x (Q (b i)) (b i)
  change σ i * g x (Q (Q (b i))) (b i) = _
  rw [hself]
  conv_lhs => arg 2; arg 2; rw [hQ_exp]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  dsimp only [Q]
  rw [g.apply_ricciOp_apply]
  ring

/-- The **covariant derivative of the Ricci operator** `(∇_X Q)(Y) = ∇_X(QY) - Q(∇_X Y)`. -/
@[expose] def covDerivRicciOp (X Y : Π x : M, TangentSpace I x) (x : M) : TangentSpace I x :=
  g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (Y y)) x (X x) -
    g.ricciOp g.leviCivitaConnection x (g.leviCivitaConnection Y x (X x))

/-- Unfolding lemma for `covDerivRicciOp`. -/
theorem covDerivRicciOp_def (X Y : Π x : M, TangentSpace I x) (x : M) :
    covDerivRicciOp g X Y x =
      g.leviCivitaConnection (fun y ↦ g.ricciOp g.leviCivitaConnection y (Y y)) x (X x) -
        g.ricciOp g.leviCivitaConnection x (g.leviCivitaConnection Y x (X x)) := rfl

end HausdorffCurvature

end GradientHessian

namespace AlmostContactPseudoMetricStructure

section Solitons

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-- An **`η`-Ricci soliton** `(g, V, λ, μ)` on `(M, φ, ξ, η, g)`: a smooth vector field `V` and
constants `λ, μ : ℝ` satisfying `𝓛_V g + 2 Ric + 2 λ g + 2 μ η ⊗ η = 0`. -/
structure IsEtaRicciSoliton (S : AlmostContactPseudoMetricStructure g)
    (V : Π x : M, TangentSpace I x) (lam mu : ℝ) : Prop where
  /-- Smoothness of the potential vector field `V`. -/
  contMDiff : CMDiff ∞ (T% V)
  /-- Pointwise `η`-Ricci soliton equation `𝓛_V g + 2 Ric + 2 λ g + 2 μ η ⊗ η = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    g.lieDerivMetric g.leviCivitaConnection V x u v +
      2 * g.leviCivitaConnection.ricciTensor x u v +
      2 * lam * g x u v + 2 * mu * S.η x u * S.η x v = 0

/-- Unpacked characterization of `IsEtaRicciSoliton`. -/
@[simp, grind =]
theorem isEtaRicciSoliton_iff (S : AlmostContactPseudoMetricStructure g)
    {V : Π x : M, TangentSpace I x} {lam mu : ℝ} :
    S.IsEtaRicciSoliton V lam mu ↔
      CMDiff ∞ (T% V) ∧ ∀ (x : M) (u v : TangentSpace I x),
        g.lieDerivMetric g.leviCivitaConnection V x u v +
          2 * g.leviCivitaConnection.ricciTensor x u v +
          2 * lam * g x u v + 2 * mu * S.η x u * S.η x v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- A **gradient `η`-Ricci soliton** `(g, Df, λ, μ)` on `(M, φ, ξ, η, g)`: a smooth potential
function `f : M → ℝ` and constants `λ, μ : ℝ` satisfying `Hess f + Ric + λ g + μ η ⊗ η = 0`. -/
structure IsGradientEtaRicciSoliton (S : AlmostContactPseudoMetricStructure g)
    (f : M → ℝ) (lam mu : ℝ) : Prop where
  /-- Smoothness of the potential function `f`. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- Pointwise gradient `η`-Ricci soliton equation `Hess f + Ric + λ g + μ η ⊗ η = 0`. -/
  soliton_eq : ∀ (x : M) (u v : TangentSpace I x),
    hessian g f x u v + g.leviCivitaConnection.ricciTensor x u v +
      lam * g x u v + mu * S.η x u * S.η x v = 0

/-- Unpacked characterization of `IsGradientEtaRicciSoliton`. -/
@[simp, grind =]
theorem isGradientEtaRicciSoliton_iff (S : AlmostContactPseudoMetricStructure g)
    {f : M → ℝ} {lam mu : ℝ} :
    S.IsGradientEtaRicciSoliton f lam mu ↔
      ContMDiff I 𝓘(ℝ) ∞ f ∧ ∀ (x : M) (u v : TangentSpace I x),
        hessian g f x u v + g.leviCivitaConnection.ricciTensor x u v +
          lam * g x u v + mu * S.η x u * S.η x v = 0 :=
  ⟨fun h ↦ ⟨h.contMDiff, h.soliton_eq⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Every gradient `η`-Ricci soliton `(g, Df, λ, μ)` is an `η`-Ricci soliton with `V = Df`. -/
theorem IsGradientEtaRicciSoliton.isEtaRicciSoliton
    {S : AlmostContactPseudoMetricStructure g} {f : M → ℝ} {lam mu : ℝ}
    (h : S.IsGradientEtaRicciSoliton f lam mu) :
    S.IsEtaRicciSoliton (mgradient g f) lam mu where
  contMDiff := contMDiff_mgradient g h.contMDiff
  soliton_eq x u v := by
    rw [lieDerivMetric_mgradient_eq_two_mul_hessian g h.contMDiff x u v]
    have hsol := h.soliton_eq x u v
    linarith

end Solitons

end AlmostContactPseudoMetricStructure

end

end Papers.arxiv_2103_05052
