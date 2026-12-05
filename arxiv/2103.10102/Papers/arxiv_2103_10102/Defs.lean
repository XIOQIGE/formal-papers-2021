module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiji Marugame, "The Bonnet theorem for
   statistical manifolds", arXiv:2103.10102 (v1), https://arxiv.org/abs/2103.10102. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_2103_10102.Connections
public import Papers.arxiv_2103_10102.OpenRestriction
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Definitions for Statistical Embeddings and Affine Embeddings

Core definitions and basic APIs for Sections 2.1–2.5 of `arXiv:2103.10102v1`.

## Source correspondence

- §2.1–2.2: `IsFlatStatisticalStructure` and its preservation under dualization, open
  restriction, and `α`-connections (`contMDiffCovariantDerivative_alphaConnection`).
- §2.3: `IsStatisticalEmbedding`, `IsLocallyEmbeddableToFlat`.
- §2.4: `dualEvalEquiv`, `IsLauritzenEmbedding`, `IsLocallyLauritzenEmbeddable`, and
  `IsLauritzenEmbedding.dual`.
- §2.5: `IsCodimOneAffineEmbedding`, `IsLocallyCodimOneAffineEmbeddable`,
  `IsCodimTwoAffineEmbedding`, `IsLocallyCodimTwoAffineEmbeddable`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

universe v w

section FlatAndAlpha

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

/-- A statistical structure `(g, cov)` is **flat** (or dually flat) when `cov` is a statistical
connection for `g` whose curvature tensor vanishes identically (§2.2). -/
def IsFlatStatisticalStructure
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] : Prop :=
  g.toNondegenerateMetric.IsStatisticalConnection cov ∧ ∀ x : M, cov.curvatureTensor x = 0

/-- Definitional characterization of `IsFlatStatisticalStructure`. -/
theorem isFlatStatisticalStructure_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    IsFlatStatisticalStructure g cov ↔
      g.toNondegenerateMetric.IsStatisticalConnection cov ∧ ∀ x : M, cov.curvatureTensor x = 0 :=
  Iff.rfl

/-- Simp characterization of `IsFlatStatisticalStructure`. -/
@[simp]
theorem isFlatStatisticalStructure_iff
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    IsFlatStatisticalStructure g cov ↔
      g.toNondegenerateMetric.IsStatisticalConnection cov ∧ ∀ x : M, cov.curvatureTensor x = 0 :=
  Iff.rfl

/-- Underlying statistical connection property of a flat statistical structure. -/
theorem IsFlatStatisticalStructure.isStatisticalConnection
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsFlatStatisticalStructure g cov) :
    g.toNondegenerateMetric.IsStatisticalConnection cov :=
  h.1

/-- Vanishing curvature tensor of a flat statistical structure. -/
theorem IsFlatStatisticalStructure.curvatureTensor_eq_zero
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsFlatStatisticalStructure g cov) (x : M) :
    cov.curvatureTensor x = 0 :=
  h.2 x

/-- Dual flatness (§2.2, `(2.1)`): if `(g, cov)` is a flat statistical structure,
then its dual `(g, covDual)` is also a flat statistical structure. -/
theorem IsFlatStatisticalStructure.dual
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsFlatStatisticalStructure g cov) :
    IsFlatStatisticalStructure g (g.toNondegenerateMetric.conjugateConnection cov) := by
  refine ⟨(g.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff cov).mpr h.1, ?_⟩
  exact ((g.toNondegenerateMetric.areConjugateConnections_conjugateConnection
    cov).forall_curvatureTensor_eq_zero_iff).mp h.2

/-- Smoothness of Amari's `α`-connection for a smooth connection on a Hausdorff manifold. -/
theorem contMDiffCovariantDerivative_alphaConnection
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (α : ℝ) :
    ContMDiffCovariantDerivative (g.toNondegenerateMetric.alphaConnection cov α) ∞ := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_def]
  exact CovariantDerivative.ContMDiffCovariantDerivative.affineCombination cov
    (g.toNondegenerateMetric.conjugateConnection cov) contMDiff_const inferInstance inferInstance

/-- Open restriction of a flat statistical structure is flat on `U : Opens M`. -/
theorem IsFlatStatisticalStructure.restrictOpen
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    [ContMDiffCovariantDerivative cov ∞] (h : IsFlatStatisticalStructure g cov)
    (U : Opens M) :
    IsFlatStatisticalStructure (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U) := by
  have hgU : (g.restrictOpenTangentSpace U).toNondegenerateMetric =
      g.toNondegenerateMetric.restrictOpenTangentSpace U := by
    ext x v w
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      g.restrictOpenTangentSpace_inner,
      g.toNondegenerateMetric.restrictOpenTangentSpace_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [hgU]
    exact isStatisticalConnection_restrictOpen h.1 U
  · ext u v w
    rw [curvatureTensor_restrictOpen cov U x u v w, h.2 (x : M),
      LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
    rfl

end FlatAndAlpha

section StatisticalEmbedding

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

/-- A smooth embedding `f : M → S` is a **statistical embedding** (§2.3) from `(M, g, cov)` into
`(S, G, D)` when `g = f^* G` and `cov` agrees with the orthogonal-projection connection of `D`. -/
def IsStatisticalEmbedding
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : M → S) : Prop :=
  Manifold.IsSmoothEmbedding I J ∞ f ∧
    (∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = G.inner (f x) (mfderiv I J f x u) (mfderiv I J f x v)) ∧
    (∀ (fC : C^∞⟮I, M; J, S⟯), (fC : M → S) = f →
      ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
      ∀ (v z : TangentSpace I x),
        g.inner x (cov Y x v) z =
          G.inner (f x) (D.pullback I fC (fun y ↦ mfderiv I J fC y (Y y)) x v)
            (mfderiv I J f x z))

/-- Definitional characterization of `IsStatisticalEmbedding`. -/
theorem isStatisticalEmbedding_def
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (f : M → S) :
    IsStatisticalEmbedding g cov G D f ↔
      Manifold.IsSmoothEmbedding I J ∞ f ∧
        (∀ (x : M) (u v : TangentSpace I x),
          g.inner x u v = G.inner (f x) (mfderiv I J f x u) (mfderiv I J f x v)) ∧
        (∀ (fC : C^∞⟮I, M; J, S⟯), (fC : M → S) = f →
          ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
          ∀ (v z : TangentSpace I x),
            g.inner x (cov Y x v) z =
              G.inner (f x) (D.pullback I fC (fun y ↦ mfderiv I J fC y (Y y)) x v)
                (mfderiv I J f x z)) :=
  Iff.rfl

/-- Extract the bundled `C^∞` map from a statistical embedding. -/
def IsStatisticalEmbedding.contMDiffMap
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (h : IsStatisticalEmbedding g cov G D f) :
    C^∞⟮I, M; J, S⟯ :=
  ⟨f, h.1.contMDiff⟩

/-- Coercion of `IsStatisticalEmbedding.contMDiffMap` agrees with the underlying map `f`. -/
@[simp]
theorem IsStatisticalEmbedding.coe_contMDiffMap
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (h : IsStatisticalEmbedding g cov G D f) :
    (h.contMDiffMap : M → S) = f := by
  rw [IsStatisticalEmbedding.contMDiffMap]
  rfl

/-- Differential injectivity of a statistical embedding. -/
theorem IsStatisticalEmbedding.injective_mfderiv
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (h : IsStatisticalEmbedding g cov G D f) (x : M) :
    Function.Injective (mfderiv I J f x) :=
  h.1.isImmersion.mfderiv_injective (by simp) x

/-- Pointwise agreement of `cov` with `inducedSubmanifoldConnection` on differentiable sections
along a statistical embedding. -/
theorem IsStatisticalEmbedding.cov_eq_inducedSubmanifoldConnection
    [FiniteDimensional ℝ EM]
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (h : IsStatisticalEmbedding g cov G D f)
    {Y : Π x : M, TangentSpace I x} {x : M} (hY : MDiffAt (T% Y) x) :
    cov Y x =
      inducedSubmanifoldConnection G D h.contMDiffMap
        (fun y ↦ by rw [h.coe_contMDiffMap]; exact h.injective_mfderiv y) Y x := by
  have hinj : ∀ y : M, Function.Injective (mfderiv I J h.contMDiffMap y) := fun y ↦ by
    rw [h.coe_contMDiffMap]
    exact h.injective_mfderiv y
  ext v
  apply sub_eq_zero.mp
  apply (g.toNondegenerateMetric.nondegenerate x).1
  intro z
  rw [ContinuousLinearMap.toBilinForm_apply,
    Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, map_sub,
    sub_apply, sub_eq_zero]
  rw [h.2.2 h.contMDiffMap h.coe_contMDiffMap Y x hY v z]
  have hinner : g.inner x (inducedSubmanifoldConnection G D h.contMDiffMap hinj Y x v) z =
      (G.pullback h.contMDiffMap (by simpa using h.contMDiffMap.contMDiff) hinj).inner x
        (inducedSubmanifoldConnection G D h.contMDiffMap hinj Y x v) z := by
    rw [Bundle.ContMDiffRiemannianMetric.pullback_inner, h.coe_contMDiffMap, h.2.1 x]
  rw [hinner, inducedSubmanifoldConnection_inner]
  rfl

/-- Constructor for `IsStatisticalEmbedding` from a `C^∞` smooth embedding and the defining
inner-product and covariant-derivative identities. -/
theorem isStatisticalEmbedding_of_induced
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (hf : Manifold.IsSmoothEmbedding I J ∞ f)
    (hg : ∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = G.inner (f x) (mfderiv I J f x u) (mfderiv I J f x v))
    (hcov : ∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
      ∀ v z : TangentSpace I x, g.inner x (cov Y x v) z =
        G.inner (f x) (D.pullback (K := C^∞⟮I, M; J, S⟯) I ⟨f, hf.contMDiff⟩
          (fun y ↦ mfderiv I J f y (Y y)) x v) (mfderiv I J f x z)) :
    IsStatisticalEmbedding g cov G D f := by
  refine ⟨hf, hg, fun fC hfC Y x hY v z ↦ ?_⟩
  have hfC_eq : fC = (⟨f, hf.contMDiff⟩ : C^∞⟮I, M; J, S⟯) := ContMDiffMap.coe_injective hfC
  subst hfC_eq
  exact hcov Y x hY v z

/-- `(M, g, cov)` is **locally embeddable to an `N`-dimensional flat statistical manifold** (§2.3)
when every point `x₀ : M` has an open neighborhood `U` admitting a statistical embedding into a
boundaryless Hausdorff `N`-dimensional flat statistical manifold `(S, G, D)` in universe `v`. -/
def IsLocallyEmbeddableToFlat
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (N : ℕ) : Prop :=
  ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
    ∃ (EN : Type v) (_ : NormedAddCommGroup EN) (_ : NormedSpace ℝ EN)
      (_ : FiniteDimensional ℝ EN)
      (HN : Type v) (_ : TopologicalSpace HN) (J : ModelWithCorners ℝ EN HN)
      (S : Type v) (_ : TopologicalSpace S) (_ : ChartedSpace HN S)
      (_ : T2Space S) (_ : IsManifold J ∞ S) (_ : J.Boundaryless)
      (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
      (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
      (_ : ContMDiffCovariantDerivative D ∞)
      (f : U → S),
      Module.finrank ℝ EN = N ∧
      IsFlatStatisticalStructure G D ∧
      IsStatisticalEmbedding (g.restrictOpenTangentSpace U)
        (restrictOpenCovariantDerivative cov U) G D f

/-- Definitional characterization of `IsLocallyEmbeddableToFlat`. -/
theorem isLocallyEmbeddableToFlat_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (N : ℕ) :
    IsLocallyEmbeddableToFlat.{v} g cov N ↔
      ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
        ∃ (EN : Type v) (_ : NormedAddCommGroup EN) (_ : NormedSpace ℝ EN)
          (_ : FiniteDimensional ℝ EN)
          (HN : Type v) (_ : TopologicalSpace HN) (J : ModelWithCorners ℝ EN HN)
          (S : Type v) (_ : TopologicalSpace S) (_ : ChartedSpace HN S)
          (_ : T2Space S) (_ : IsManifold J ∞ S) (_ : J.Boundaryless)
          (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
          (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
          (_ : ContMDiffCovariantDerivative D ∞)
          (f : U → S),
          Module.finrank ℝ EN = N ∧
          IsFlatStatisticalStructure G D ∧
          IsStatisticalEmbedding (g.restrictOpenTangentSpace U)
            (restrictOpenCovariantDerivative cov U) G D f :=
  Iff.rfl

end StatisticalEmbedding

section Lauritzen

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private lemma mvfderiv_clm_apply_fun {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {A : M → F₁ →L[ℝ] F₂} {b : M → F₁} {x : M}
    (hA : MDiffAt A x) (hb : MDiffAt b x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ A y (b y)) x v =
      mvfderiv I A x v (b x) + A x (mvfderiv I b x v) := by
  let ev : (F₁ →L[ℝ] F₂) × F₁ → F₂ := fun p ↦ p.1 p.2
  have hev := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F₁) (F := F₂)).hasFDerivAt (A x, b x)
  have hcomp : (fun y ↦ A y (b y)) = ev ∘ fun y ↦ (A y, b y) := rfl
  have hprod : mvfderiv I (fun y ↦ (A y, b y)) x v =
      (mvfderiv I A x v, mvfderiv I b x v) := by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
    · exact ((ContinuousLinearMap.snd ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
  rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y ↦ (A y, b y))
    hev.differentiableAt (hA.prodMk_space hb) v, hprod, hev.fderiv]
  simp [add_comm]

/-- Canonical continuous linear isomorphism `V ≃L[ℝ] ((V →L[ℝ] ℝ) →L[ℝ] ℝ)` identifying a
finite-dimensional real normed space with its double dual. -/
def dualEvalEquiv (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    V ≃L[ℝ] StrongDual ℝ (StrongDual ℝ V) :=
  let e : V ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ V) :=
    { toFun := fun x ↦ ContinuousLinearMap.apply ℝ ℝ x
      map_add' := fun x y ↦ by ext φ; simp
      map_smul' := fun c x ↦ by ext φ; simp
      invFun := fun L ↦ (Module.evalEquiv ℝ V).symm
        ((L : StrongDual ℝ V →ₗ[ℝ] ℝ).comp
          (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V).toLinearMap)
      left_inv := fun x ↦ by
        apply (Module.evalEquiv ℝ V).injective
        ext f
        simp
      right_inv := fun L ↦ by
        ext φ
        let Llin : Module.Dual ℝ (Module.Dual ℝ V) :=
          (L : StrongDual ℝ V →ₗ[ℝ] ℝ).comp
            (LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ V).toLinearMap
        change (Module.evalEquiv ℝ V ((Module.evalEquiv ℝ V).symm Llin)) (φ : V →ₗ[ℝ] ℝ) = L φ
        rw [LinearEquiv.apply_symm_apply]
        rfl }
  e.toContinuousLinearEquiv

/-- Evaluation formula for the double-dual identification `dualEvalEquiv`. -/
@[simp]
theorem dualEvalEquiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (x : V) (φ : StrongDual ℝ V) :
    dualEvalEquiv V x φ = φ x := by
  rw [dualEvalEquiv]
  rfl

omit [IsManifold I ∞ M] in
private lemma isImmersion_clmEquiv_comp
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {f : M → V} (hf : Manifold.IsImmersion I 𝓘(ℝ, V) ∞ f) :
    Manifold.IsImmersion I 𝓘(ℝ, W) ∞ (e ∘ f) := by
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hf.complement) fun x ↦ ?_
  have hx := hf.isImmersionOfComplement_complement x
  let ψ : OpenPartialHomeomorph W W :=
    (e.symm.toHomeomorph.transOpenPartialHomeomorph hx.codChart).transHomeomorph e.toHomeomorph
  have hcod := hx.codChart_mem_maximalAtlas
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hcod
  refine Manifold.IsImmersionAtOfComplement.mk_of_charts
    (hx.equiv.trans e) hx.domChart ψ hx.mem_domChart_source ?_
    hx.domChart_mem_maximalAtlas ?_ ?_ fun u hu ↦ ?_
  · simpa [ψ] using hx.mem_codChart_source
  · rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
    refine ⟨?_, ?_⟩
    · exact e.contDiff.contMDiff.comp_contMDiffOn
        (hcod.1.comp e.symm.contDiff.contMDiff.contMDiffOn fun _ hy ↦ hy)
    · exact e.contDiff.contMDiff.comp_contMDiffOn
        (hcod.2.comp e.symm.contDiff.contMDiff.contMDiffOn fun _ hy ↦ hy)
  · intro y hy
    simpa [ψ] using hx.source_subset_preimage_source hy
  · change e (hx.codChart (e.symm (e (f ((hx.domChart.extend I).symm u))))) =
      (hx.equiv.trans e) (u, 0)
    rw [e.symm_apply_apply]
    exact congrArg e (hx.writtenInCharts hu)

/-- A pair of smooth embeddings `(f, φ) : M → V × V^*` is a **Lauritzen statistical embedding**
(§2.4, `Definition 2.1`, `(2.2)`) for `(M, g, cov)` when `g(X, Y) = ⟨f_* X, φ_* Y⟩` and
`g(∇_X Y, Z) = ⟨X · f_* Y, φ_* Z⟩`. -/
def IsLauritzenEmbedding
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f : M → V) (φ : M → StrongDual ℝ V) : Prop :=
  Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f ∧
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V) ∞ φ ∧
    (∀ (x : M) (u v : TangentSpace I x),
      g.inner x u v = (mvfderiv I φ x v) (mvfderiv I f x u)) ∧
    (∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
      ∀ (v z : TangentSpace I x),
        g.inner x (cov Y x v) z =
          (mvfderiv I φ x z) (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v))

/-- Definitional characterization of `IsLauritzenEmbedding`. -/
theorem isLauritzenEmbedding_def
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f : M → V) (φ : M → StrongDual ℝ V) :
    IsLauritzenEmbedding g cov f φ ↔
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f ∧
        Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V) ∞ φ ∧
        (∀ (x : M) (u v : TangentSpace I x),
          g.inner x u v = (mvfderiv I φ x v) (mvfderiv I f x u)) ∧
        (∀ (Y : Π x : M, TangentSpace I x) (x : M), MDiffAt (T% Y) x →
          ∀ (v z : TangentSpace I x),
            g.inner x (cov Y x v) z =
              (mvfderiv I φ x z) (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v)) :=
  Iff.rfl

/-- Dual Lauritzen embedding (§2.4): if `(f, φ) : M → V × V^*` is a Lauritzen embedding for
`(g, cov)`, then `(φ, dualEvalEquiv V ∘ f) : M → V^* × V^{**}` is a Lauritzen embedding for the
dual statistical structure `(g, g.toNondegenerateMetric.conjugateConnection cov)`. -/
theorem IsLauritzenEmbedding.dual [FiniteDimensional ℝ EM]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {f : M → V} {φ : M → StrongDual ℝ V} (h : IsLauritzenEmbedding g cov f φ) :
    IsLauritzenEmbedding g (g.toNondegenerateMetric.conjugateConnection cov) φ
      (dualEvalEquiv V ∘ f) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hcomp_def : dualEvalEquiv V ∘ f = (dualEvalEquiv V).toContinuousLinearMap ∘ f := rfl
  refine ⟨h.2.1, ⟨isImmersion_clmEquiv_comp (dualEvalEquiv V) h.1.isImmersion,
      (dualEvalEquiv V).toHomeomorph.isEmbedding.comp h.1.isEmbedding⟩, ?_, ?_⟩
  · intro x u v
    rw [g.symm x u v, h.2.2.1 x v u]
    have hf : MDifferentiableAt I 𝓘(ℝ, V) f x :=
      (h.1.contMDiff x).mdifferentiableAt (by simp)
    rw [hcomp_def, (dualEvalEquiv V).toContinuousLinearMap.mvfderiv_comp_apply hf v,
      ContinuousLinearEquiv.coe_coe, dualEvalEquiv_apply]
  · intro Y x hY v z
    have hZ : MDiffAt (T% (extend EM z)) x := mdifferentiableAt_extend I EM z
    have hconj := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      g.toNondegenerateMetric cov (g.toNondegenerateMetric.conjugateConnection cov)).mp
      (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov) hZ hY v
    simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      extend_apply_self] at hconj
    have hpair : (fun y ↦ g.inner y (extend EM z y) (Y y)) =
        fun y ↦ (mvfderiv I φ y (Y y)) (mvfderiv I f y (extend EM z y)) :=
      funext fun y ↦ h.2.2.1 y (extend EM z y) (Y y)
    have h_fZ : MDifferentiableAt I 𝓘(ℝ, V) (fun y ↦ mvfderiv I f y (extend EM z y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (h.1.contMDiff x) (by simp) hZ
    have h_φY : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) (fun y ↦ mvfderiv I φ y (Y y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (h.2.1.contMDiff x) (by simp) hY
    have hmvf : mvfderiv I (fun y ↦ g.inner y (extend EM z y) (Y y)) x v =
        mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v (mvfderiv I f x z) +
          (mvfderiv I φ x (Y x)) (mvfderiv I (fun y ↦ mvfderiv I f y (extend EM z y)) x v) := by
      rw [hpair, mvfderiv_clm_apply_fun h_φY h_fZ v, extend_apply_self]
    have hcov_z := h.2.2.2 (extend EM z) x hZ v (Y x)
    have hf : MDifferentiableAt I 𝓘(ℝ, V) f x :=
      (h.1.contMDiff x).mdifferentiableAt (by simp)
    rw [g.symm x _ z, hcomp_def,
      (dualEvalEquiv V).toContinuousLinearMap.mvfderiv_comp_apply hf z,
      ContinuousLinearEquiv.coe_coe, dualEvalEquiv_apply]
    linarith [hconj, hmvf, hcov_z]

/-- `(M, g, cov)` is **locally embeddable in the sense of Lauritzen** (§2.4) into an
`N`-dimensional vector space and its dual when every `x₀ : M` has an open neighborhood `U`
admitting a Lauritzen embedding into `V × V^*` for an `N`-dimensional real vector space `V` in
universe `w`. -/
def IsLocallyLauritzenEmbeddable
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (N : ℕ) : Prop :=
  ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V)
      (f : U → V) (φ : U → StrongDual ℝ V),
      Module.finrank ℝ V = N ∧
      IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
        (restrictOpenCovariantDerivative cov U) f φ

/-- Definitional characterization of `IsLocallyLauritzenEmbeddable`. -/
theorem isLocallyLauritzenEmbeddable_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (N : ℕ) :
    IsLocallyLauritzenEmbeddable.{w} g cov N ↔
      ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
        ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
          (_ : FiniteDimensional ℝ V)
          (f : U → V) (φ : U → StrongDual ℝ V),
          Module.finrank ℝ V = N ∧
          IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
            (restrictOpenCovariantDerivative cov U) f φ :=
  Iff.rfl

end Lauritzen

section AffineEmbeddings

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

/-- An **equiaffine embedding of codimension `1`** (§2.5) of a statistical manifold `(M, g, cov)`
into `ℝ^{n+1}` with transverse vector field `ξ`: `D_X (f_* Y) = f_*(∇_X Y) - g(X, Y) ξ` and
`D_X ξ ∈ f_* TM` (`τ = 0`). -/
def IsCodimOneAffineEmbedding
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f ξ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) : Prop :=
  Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) ∞ f ∧
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) ∞ ξ ∧
    (∀ x : M, ξ x ∉ LinearMap.range (mvfderiv I f x).toLinearMap) ∧
    (∀ (Y : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% Y) x →
      ∀ v : TangentSpace I x,
        mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v =
          mvfderiv I f x (cov Y x v) - g.inner x v (Y x) • ξ x) ∧
    (∀ (x : M) (v : TangentSpace I x),
      mvfderiv I ξ x v ∈ LinearMap.range (mvfderiv I f x).toLinearMap)

/-- Definitional characterization of `IsCodimOneAffineEmbedding`. -/
theorem isCodimOneAffineEmbedding_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f ξ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) :
    IsCodimOneAffineEmbedding g cov f ξ ↔
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) ∞ f ∧
        ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))) ∞ ξ ∧
        (∀ x : M, ξ x ∉ LinearMap.range (mvfderiv I f x).toLinearMap) ∧
        (∀ (Y : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% Y) x →
          ∀ v : TangentSpace I x,
            mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v =
              mvfderiv I f x (cov Y x v) - g.inner x v (Y x) • ξ x) ∧
        (∀ (x : M) (v : TangentSpace I x),
          mvfderiv I ξ x v ∈ LinearMap.range (mvfderiv I f x).toLinearMap) :=
  Iff.rfl

/-- `(M, g, cov)` admits a **local affine embedding of codimension `1`** (§2.5). -/
def IsLocallyCodimOneAffineEmbeddable
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) : Prop :=
  ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
    ∃ f ξ : U → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1)),
      IsCodimOneAffineEmbedding (g.restrictOpenTangentSpace U)
        (restrictOpenCovariantDerivative cov U) f ξ

/-- Definitional characterization of `IsLocallyCodimOneAffineEmbeddable`. -/
theorem isLocallyCodimOneAffineEmbeddable_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) :
    IsLocallyCodimOneAffineEmbeddable g cov ↔
      ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
        ∃ f ξ : U → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1)),
          IsCodimOneAffineEmbedding (g.restrictOpenTangentSpace U)
            (restrictOpenCovariantDerivative cov U) f ξ :=
  Iff.rfl

/-- An **equiaffine embedding of codimension `2`** (§2.5) of `(M, g, cov)` into `ℝ^{n+2}` using
transverse fields `(ξ, η)` with `η = f` (the position vector field) and `τ = 0`:
`D_X (f_* Y) = f_*(∇_X Y) - g(X, Y) ξ - k(X, Y) f` and `D_X ξ ∈ f_* TM ⊕ ℝ f`. -/
def IsCodimTwoAffineEmbedding
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f ξ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) : Prop :=
  Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ f ∧
    ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ ξ ∧
    (∀ x : M, LinearIndependent ℝ ![ξ x, f x] ∧
      Disjoint (LinearMap.range (mvfderiv I f x).toLinearMap)
        (Submodule.span ℝ
          ({ξ x, f x} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)))))) ∧
    (∃ k : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
      ∀ (Y : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v =
            mvfderiv I f x (cov Y x v) - g.inner x v (Y x) • ξ x - k x v (Y x) • f x) ∧
    (∀ (x : M) (v : TangentSpace I x),
      mvfderiv I ξ x v ∈
        LinearMap.range (mvfderiv I f x).toLinearMap ⊔
          Submodule.span ℝ ({f x} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)))))

/-- Definitional characterization of `IsCodimTwoAffineEmbedding`. -/
theorem isCodimTwoAffineEmbedding_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (f ξ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) :
    IsCodimTwoAffineEmbedding g cov f ξ ↔
      Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ f ∧
        ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ ξ ∧
        (∀ x : M, LinearIndependent ℝ ![ξ x, f x] ∧
          Disjoint (LinearMap.range (mvfderiv I f x).toLinearMap)
            (Submodule.span ℝ
              ({ξ x, f x} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)))))) ∧
        (∃ k : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
          ∀ (Y : Π y : M, TangentSpace I y) (x : M), MDiffAt (T% Y) x →
            ∀ v : TangentSpace I x,
              mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v =
                mvfderiv I f x (cov Y x v) - g.inner x v (Y x) • ξ x - k x v (Y x) • f x) ∧
        (∀ (x : M) (v : TangentSpace I x),
          mvfderiv I ξ x v ∈
            LinearMap.range (mvfderiv I f x).toLinearMap ⊔
              Submodule.span ℝ
                ({f x} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))))) :=
  Iff.rfl

/-- `(M, g, cov)` admits a **local affine embedding of codimension `2`** (§2.5). -/
def IsLocallyCodimTwoAffineEmbeddable
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) : Prop :=
  ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
    ∃ f ξ : U → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)),
      IsCodimTwoAffineEmbedding (g.restrictOpenTangentSpace U)
        (restrictOpenCovariantDerivative cov U) f ξ

/-- Definitional characterization of `IsLocallyCodimTwoAffineEmbeddable`. -/
theorem isLocallyCodimTwoAffineEmbeddable_def
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) :
    IsLocallyCodimTwoAffineEmbeddable g cov ↔
      ∀ x₀ : M, ∃ (U : Opens M), x₀ ∈ U ∧
        ∃ f ξ : U → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)),
          IsCodimTwoAffineEmbedding (g.restrictOpenTangentSpace U)
            (restrictOpenCovariantDerivative cov U) f ξ :=
  Iff.rfl

end AffineEmbeddings

end Papers.arxiv_2103_10102
