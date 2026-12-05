module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Alexandrov, "A note on the
   first-order flexes of smooth surfaces which are tangent to the set of all nonrigid surfaces",
   arXiv:2109.03503, https://arxiv.org/abs/2109.03503, DOI:
   https://doi.org/10.1007/s00022-021-00607-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Basic
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Parametric
public import PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.Rigidity

/-!
# First-Order Flexes Tangent to the Set of Nonrigid Smooth Surfaces

This module formalizes Section 2 (*Definitions and notation*) of Victor Alexandrov,
*A note on the first-order flexes of smooth surfaces which are tangent to the set of all nonrigid
surfaces* (`arXiv:2109.03503v1`, *J. Geom.* **112**, Paper No. 41, 2021), building on the general
Rembs--Efimov higher-order flex and Euclidean rigidity theory in `Manifold`:

1. **First-order flexes tangent to the set of all nonrigid smooth surfaces**
   (`Papers.arxiv_2109_03503.IsTangentToNonrigidSurfaces`, Definition 2, ``,
   ``): for a boundaryless smooth surface $S$ with position vector
   $x : S \to \mathbb{R}^3$ and velocity field $\xi_1 : S \to \mathbb{R}^3$, existence of jointly
   $C^\infty$ one-parameter families $X, 2\Xi : (-1, 1) \times S \to \mathbb{R}^3$ such that each
   slice $X_r$ ($r \in (-1, 1)$) is a first-order nonrigid smooth immersion with $X_0 = x$, each
   $\Xi_r$ is a first-order flex of $X_r$ with $\Xi_0 = \xi_1$, and
   $\left.\frac{d}{dr}\right|_{r=0} X_r(p) = 2\Xi_0(p)$ for all $p \in S$, together with its
   embedded-surface counterpart `Papers.arxiv_2109_03503.IsTangentToNonrigidEmbeddedSurfaces`
   and parameter-velocity reformulation
   `Papers.arxiv_2109_03503.isTangentToNonrigidSurfaces_iff_paramVelocity`.
2. **Isometric deformation criterion and Euclidean rigid-motion invariance**:
   any smooth metric-preserving one-parameter deformation through first-order nonrigid immersed or
   embedded surfaces generates a first-order flex tangent to the set of all nonrigid surfaces via
   its half-velocity at $r = 0$
   (`isTangentToNonrigidSurfaces_half_paramVelocity_of_isometricFamily`,
   `isTangentToNonrigidEmbeddedSurfaces_half_paramVelocity_of_isometricFamily`), and tangency to the
   set of nonrigid surfaces is invariant under ambient Euclidean rigid motions
   (`IsTangentToNonrigidSurfaces.comp_affineIsometryEquiv`,
   `IsTangentToNonrigidEmbeddedSurfaces.comp_affineIsometryEquiv`).

## Main declarations

* `IsTangentToNonrigidSurfaces`, `isTangentToNonrigidSurfaces_def`,
  `isTangentToNonrigidSurfaces_iff`, `IsTangentToNonrigidSurfaces.isImmersion`,
  `IsTangentToNonrigidSurfaces.isFirstOrderNonrigid`,
  `IsTangentToNonrigidSurfaces.isFirstOrderFlex`,
  `isTangentToNonrigidSurfaces_iff_paramVelocity`.
* `IsTangentToNonrigidEmbeddedSurfaces`, `isTangentToNonrigidEmbeddedSurfaces_def`,
  `isTangentToNonrigidEmbeddedSurfaces_iff`,
  `IsTangentToNonrigidEmbeddedSurfaces.isSmoothEmbedding`,
  `IsTangentToNonrigidEmbeddedSurfaces.isTangentToNonrigidSurfaces`,
  `IsTangentToNonrigidEmbeddedSurfaces.isImmersion`,
  `IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderNonrigid`,
  `IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderFlex`.
* `isTangentToNonrigidSurfaces_half_paramVelocity_of_isometricFamily`,
  `isTangentToNonrigidEmbeddedSurfaces_half_paramVelocity_of_isometricFamily`,
  `IsTangentToNonrigidSurfaces.comp_affineIsometryEquiv`,
  `IsTangentToNonrigidEmbeddedSurfaces.comp_affineIsometryEquiv`.

## Source correspondence

Corresponds to `alex_nfof.tex` (`arXiv:2109.03503v1`), Section 2
(``):
* ``, ``--`` (imported from
  `PaperLib.Geometry.DifferentialGeometry.SurfaceFlex.{Basic,Rigidity}`):
  `Manifold.polyDeformation`, `Manifold.IsNthOrderFlex`, `Manifold.isNthOrderFlex_iff_diffEq`,
  `Manifold.IsFirstOrderFlex`, `Manifold.isFirstOrderFlex_iff_coordPDE`,
  `Manifold.IsTrivialFirstOrderFlex`, `Manifold.IsFirstOrderRigid`, `Manifold.IsFirstOrderNonrigid`,
  `Manifold.IsSecondOrderFlex`, `Manifold.ExtendsToSecondOrderFlex`.
* ``, `` (lines 128--150):
  `IsTangentToNonrigidSurfaces`, `isTangentToNonrigidSurfaces_def`,
  `isTangentToNonrigidSurfaces_iff`, `IsTangentToNonrigidSurfaces.isImmersion`,
  `IsTangentToNonrigidSurfaces.isFirstOrderNonrigid`,
  `IsTangentToNonrigidSurfaces.isFirstOrderFlex`,
  `isTangentToNonrigidSurfaces_iff_paramVelocity`, `IsTangentToNonrigidEmbeddedSurfaces`,
  `isTangentToNonrigidEmbeddedSurfaces_def`, `isTangentToNonrigidEmbeddedSurfaces_iff`,
  `IsTangentToNonrigidEmbeddedSurfaces.isSmoothEmbedding`,
  `IsTangentToNonrigidEmbeddedSurfaces.isTangentToNonrigidSurfaces`,
  `IsTangentToNonrigidEmbeddedSurfaces.isImmersion`,
  `IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderNonrigid`,
  `IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderFlex`,
  `isTangentToNonrigidSurfaces_half_paramVelocity_of_isometricFamily`,
  `isTangentToNonrigidEmbeddedSurfaces_half_paramVelocity_of_isometricFamily`,
  `IsTangentToNonrigidSurfaces.comp_affineIsometryEquiv`,
  `IsTangentToNonrigidEmbeddedSurfaces.comp_affineIsometryEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_03503

open Function Manifold Set
open scoped Bundle ContDiff InnerProductSpace Manifold

/-! ### First-order flexes tangent to the set of nonrigid smooth surfaces -/

section ChartedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- A first-order flex $x + 2 t \xi_1$ of a boundaryless smooth surface $S$ in $\mathbb{R}^3$ is
**tangent to the set of all nonrigid smooth surfaces** if there exist smooth one-parameter families
$\{X_r\}_{r \in (-1, 1)}$ of first-order nonrigid smooth immersions with $X_0 = x$ and
$\{2\Xi_r\}_{r \in (-1, 1)}$ of first-order flexes $\Xi_r$ of $X_r$ with $\Xi_0 = \xi_1$ such that
$\left.\frac{d}{dr}\right|_{r=0} X_r(p) = 2\Xi_0(p)$ for all $p \in S$. -/
def IsTangentToNonrigidSurfaces
    (x ξ₁ : S → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
      IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
    X 0 = x ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
    (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
    Ξ 0 = ξ₁

/-- Definitional unfolding of `Papers.arxiv_2109_03503.IsTangentToNonrigidSurfaces`. -/
theorem isTangentToNonrigidSurfaces_def (x ξ₁ : S → EuclideanSpace ℝ (Fin 3)) :
    IsTangentToNonrigidSurfaces x ξ₁ =
      ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
          IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
        X 0 = x ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
        (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
        Ξ 0 = ξ₁ :=
  rfl

@[simp, grind =]
theorem isTangentToNonrigidSurfaces_iff {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} :
    IsTangentToNonrigidSurfaces x ξ₁ ↔
      ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
          IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
        X 0 = x ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
        (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
        Ξ 0 = ξ₁ :=
  Iff.rfl

/-- Evaluating the witnessing family at $r = 0 \in (-1, 1)$ shows `x` is a smooth immersion. -/
theorem IsTangentToNonrigidSurfaces.isImmersion {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidSurfaces x ξ₁) :
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x := by
  obtain ⟨X, _, _, hX_imm, rfl, _, _, _, _⟩ := h
  exact (hX_imm 0 (by norm_num)).1

/-- Evaluating the witnessing family at $r = 0 \in (-1, 1)$ shows `x` is first-order nonrigid. -/
theorem IsTangentToNonrigidSurfaces.isFirstOrderNonrigid {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidSurfaces x ξ₁) :
    IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x := by
  obtain ⟨X, _, _, hX_imm, rfl, _, _, _, _⟩ := h
  exact (hX_imm 0 (by norm_num)).2

/-- Evaluating the witnessing flex family at $r = 0 \in (-1, 1)$ shows `ξ₁` is a first-order flex
of `x`. -/
theorem IsTangentToNonrigidSurfaces.isFirstOrderFlex {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidSurfaces x ξ₁) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ := by
  obtain ⟨X, Ξ, _, _, rfl, _, hΞ_flex, _, rfl⟩ := h
  exact hΞ_flex 0 (by norm_num)

/-- Embedded-surface variant of `Papers.arxiv_2109_03503.IsTangentToNonrigidSurfaces`, requiring
each surface slice $X_r$ ($r \in (-1, 1)$) to be a smooth embedding
$S \hookrightarrow \mathbb{R}^3$. -/
def IsTangentToNonrigidEmbeddedSurfaces
    (x ξ₁ : S → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
      IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
    X 0 = x ∧
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
    (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
    (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
    Ξ 0 = ξ₁

/-- Definitional unfolding of `Papers.arxiv_2109_03503.IsTangentToNonrigidEmbeddedSurfaces`. -/
theorem isTangentToNonrigidEmbeddedSurfaces_def (x ξ₁ : S → EuclideanSpace ℝ (Fin 3)) :
    IsTangentToNonrigidEmbeddedSurfaces x ξ₁ =
      ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
          IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
        X 0 = x ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
        (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
        Ξ 0 = ξ₁ :=
  rfl

@[simp, grind =]
theorem isTangentToNonrigidEmbeddedSurfaces_iff {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} :
    IsTangentToNonrigidEmbeddedSurfaces x ξ₁ ↔
      ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
          IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
        X 0 = x ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
        (∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0) ∧
        Ξ 0 = ξ₁ :=
  Iff.rfl

/-- Evaluating the embedded witnessing family at $r = 0 \in (-1, 1)$ shows `x` is a smooth
embedding. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.isSmoothEmbedding
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x := by
  obtain ⟨X, _, _, hX_emb, rfl, _, _, _, _⟩ := h
  exact (hX_emb 0 (by norm_num)).1

/-- Every first-order flex tangent to the set of nonrigid embedded surfaces is tangent to the set
of nonrigid immersed surfaces. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.isTangentToNonrigidSurfaces
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    IsTangentToNonrigidSurfaces x ξ₁ := by
  obtain ⟨X, Ξ, hX, hX_emb, hx0, hΞ, hΞ_flex, hderiv, hξ0⟩ := h
  exact ⟨X, Ξ, hX, fun r hr ↦ ⟨(hX_emb r hr).1.isImmersion, (hX_emb r hr).2⟩,
    hx0, hΞ, hΞ_flex, hderiv, hξ0⟩

/-- Evaluating the embedded witnessing family at $r = 0 \in (-1, 1)$ shows `x` is a smooth
immersion. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.isImmersion
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x :=
  h.isTangentToNonrigidSurfaces.isImmersion

/-- Evaluating the embedded witnessing family at $r = 0 \in (-1, 1)$ shows `x` is first-order
nonrigid. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderNonrigid
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x :=
  h.isTangentToNonrigidSurfaces.isFirstOrderNonrigid

/-- Evaluating the embedded witnessing flex family at $r = 0 \in (-1, 1)$ shows `ξ₁` is a
first-order flex of `x`. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.isFirstOrderFlex
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ :=
  h.isTangentToNonrigidSurfaces.isFirstOrderFlex

/-- Equivalence reformulating `Papers.arxiv_2109_03503.IsTangentToNonrigidSurfaces` via unscaled
joint smoothness of `Ξ` and `Manifold.paramVelocity X 0 p = (2 : ℝ) • Ξ 0 p`. -/
theorem isTangentToNonrigidSurfaces_iff_paramVelocity {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} :
    IsTangentToNonrigidSurfaces x ξ₁ ↔
      ∃ X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3),
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
          IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r)) ∧
        X 0 = x ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry Ξ)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) ∧
        (∀ r ∈ Set.Ioo (-1 : ℝ) 1,
          IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r)) ∧
        (∀ p : S, paramVelocity X 0 p = (2 : ℝ) • Ξ 0 p) ∧
        Ξ 0 = ξ₁ := by
  rw [isTangentToNonrigidSurfaces_iff]
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  refine exists_congr fun X ↦ exists_congr fun Ξ ↦ and_congr_right fun hX ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [contMDiffOn_uncurry_const_smul_iff two_ne_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun p ↦ ⟨fun hd ↦ ?_, fun hvel ↦ ?_⟩
  · exact (hasDerivAt_paramVelocity isOpen_Ioo h0 hX p).unique hd
  · exact hvel ▸ hasDerivAt_paramVelocity isOpen_Ioo h0 hX p

private lemma isImmersion_comp_affineIsometryEquiv
    {y : S → EuclideanSpace ℝ (Fin 3)}
    (hy : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Φ ∘ y) := by
  have heq : ⇑Φ.toRiemannianIsometry.toDiffeomorph = ⇑Φ := by
    rw [TauCeti.RiemannianIsometry.coe_toDiffeomorph, AffineIsometryEquiv.coe_toRiemannianIsometry]
  have h := hy.comp_diffeomorph Φ.toRiemannianIsometry.toDiffeomorph
  rwa [heq] at h

end ChartedSurface

/-! ### Smooth isometric deformations and Euclidean rigid-motion invariance -/

section SmoothSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]

/-- Smoothness of the parameter-velocity family `(r, p) ↦ paramVelocity X r p` on `U ×ˢ Set.univ`
when `X` is jointly $C^\infty$ on `U ×ˢ Set.univ` with `U` open. -/
private lemma contMDiffOn_uncurry_paramVelocity {U : Set ℝ} (hU : IsOpen U)
    {X : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X) (U ×ˢ Set.univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ paramVelocity X r p) (U ×ˢ Set.univ) := by
  intro ⟨r₀, p₀⟩ ⟨hr₀, _⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  let φ := extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p₀
  let ψ : OpenPartialHomeomorph (ℝ × S) (ModelProd ℝ (EuclideanSpace ℝ (Fin 2))) :=
    (OpenPartialHomeomorph.refl ℝ).prod (chartAt (EuclideanSpace ℝ (Fin 2)) p₀)
  have hψ_mem : ψ ∈ IsManifold.maximalAtlas
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) ∞ (ℝ × S) :=
    IsManifold.mem_maximalAtlas_prod
      (IsManifold.subset_maximalAtlas (chartedSpaceSelf_atlas.mpr rfl))
      (IsManifold.chart_mem_maximalAtlas p₀)
  have hp₀_src : (r₀, p₀) ∈ ψ.source := ⟨mem_univ r₀, mem_chart_source _ p₀⟩
  rw [contMDiffAt_iff_of_mem_maximalAtlas hψ_mem
      (IsManifold.subset_maximalAtlas (chartedSpaceSelf_atlas.mpr rfl)) hp₀_src (mem_univ _),
    ModelWithCorners.range_eq_univ, contDiffWithinAt_univ]
  have hφ_open : IsOpen φ.target := isOpen_extChartAt_target p₀
  have hφ_mem : φ p₀ ∈ φ.target := mem_extChartAt_target p₀
  have hG_on : ContDiffOn ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ X z.1 (φ.symm z.2)) (U ×ˢ φ.target) := by
    intro ⟨r, u⟩ ⟨hr, hu⟩
    have hφ_at : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        φ.symm u :=
      (contMDiffOn_extChartAt_symm p₀).contMDiffAt (hφ_open.mem_nhds hu)
    have hfst : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞ Prod.fst (r, u) :=
      contDiff_fst.contMDiff.contMDiffAt
    have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ φ.symm z.2) (r, u) :=
      hφ_at.comp (r, u) contDiff_snd.contMDiff.contMDiffAt
    have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Function.uncurry X (z.1, φ.symm z.2)) (r, u) :=
      (contMDiffAt_uncurry_of_mem hU hX hr (φ.symm u)).comp₂ hfst hsnd
    exact hcomp.contDiffAt.contDiffWithinAt
  have hG_at : ContDiffAt ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ X z.1 (φ.symm z.2)) (r₀, φ p₀) :=
    hG_on.contDiffAt ((hU.prod hφ_open).mem_nhds ⟨hr₀, hφ_mem⟩)
  have hvel_at : ContDiffAt ℝ ∞
      (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ paramVelocity X z.1 (φ.symm z.2)) (r₀, φ p₀) := by
    have hd : ContDiffAt ℝ ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
          fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦ X w.1 (φ.symm w.2)) z (1, 0))
        (r₀, φ p₀) :=
      (hG_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [(hU.prod hφ_open).mem_nhds ⟨hr₀, hφ_mem⟩] with ⟨r, u⟩ ⟨hr, hu⟩
    have hdiff : DifferentiableAt ℝ
        (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦ X w.1 (φ.symm w.2)) (r, u) :=
      (hG_on.contDiffAt ((hU.prod hφ_open).mem_nhds ⟨hr, hu⟩)).differentiableAt (by simp)
    have hcurve : HasDerivAt (fun s : ℝ ↦ X s (φ.symm u))
        (fderiv ℝ (fun w : ℝ × EuclideanSpace ℝ (Fin 2) ↦ X w.1 (φ.symm w.2)) (r, u) (1, 0)) r := by
      simpa only [Function.comp_def, ContinuousLinearMap.inl_apply] using
        hdiff.hasFDerivAt.comp_hasDerivAt r (hasFDerivAt_prodMk_left r u).hasDerivAt
    exact hcurve.deriv
  refine ⟨?_, hvel_at⟩
  have heq_chart : (fun q : ℝ × S ↦ paramVelocity X q.1 (φ.symm (φ q.2))) =ᶠ[nhds (r₀, p₀)]
      Function.uncurry fun r p ↦ paramVelocity X r p := by
    filter_upwards [(isOpen_univ.prod
      (isOpen_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀)).mem_nhds
      ⟨mem_univ r₀, mem_extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀⟩]
      with ⟨r, q⟩ ⟨_, hq⟩
    change paramVelocity X r (φ.symm (φ q)) = paramVelocity X r q
    rw [φ.left_inv hq]
  have hφ_cont : ContinuousAt φ p₀ :=
    continuousAt_extChartAt (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) p₀
  have hmap_cont : ContinuousAt (fun q : ℝ × S ↦ (q.1, φ q.2)) (r₀, p₀) :=
    continuousAt_fst.prodMk (ContinuousAt.comp (x := (r₀, p₀)) hφ_cont continuousAt_snd)
  have hcont_comp : ContinuousAt
      ((fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ paramVelocity X z.1 (φ.symm z.2)) ∘
        fun q : ℝ × S ↦ (q.1, φ q.2)) (r₀, p₀) :=
    ContinuousAt.comp hvel_at.continuousAt hmap_cont
  exact hcont_comp.congr heq_chart

/-- **Smooth isometric deformations through nonrigid surfaces**: if
`X : ℝ → S → EuclideanSpace ℝ (Fin 3)` is jointly $C^\infty$ on `(-1, 1) × S`, each slice `X r`
is a first-order nonrigid smooth immersion preserving the induced metric of `X 0`, then the
half-velocity `(1 / 2 : ℝ) • paramVelocity X 0` is a first-order flex of `X 0` tangent to the set
of all nonrigid smooth surfaces. -/
theorem isTangentToNonrigidSurfaces_half_paramVelocity_of_isometricFamily
    {X : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hnonrigid : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
      IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r))
    (hiso : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      ∀ (p : S) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p v‖ =
          ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X 0) p v‖) :
    IsTangentToNonrigidSurfaces (X 0) (fun p ↦ (1 / 2 : ℝ) • paramVelocity X 0 p) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  let Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3) := fun r p ↦ (1 / 2 : ℝ) • paramVelocity X r p
  have h2Ξ : (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p) =
      Function.uncurry fun r p ↦ paramVelocity X r p :=
    funext fun ⟨r, p⟩ ↦ by dsimp [Ξ]; rw [smul_smul]; norm_num
  refine ⟨X, Ξ, hX, hnonrigid, rfl, ?_, fun r hr ↦ ?_, fun p ↦ ?_, rfl⟩
  · rw [h2Ξ]
    exact contMDiffOn_uncurry_paramVelocity isOpen_Ioo hX
  · exact isFirstOrderFlex_half_paramVelocity_of_isometricFamily isOpen_Ioo h0 hr hX
      (hnonrigid r hr).1 hiso
  · have h2 : (2 : ℝ) • Ξ 0 p = paramVelocity X 0 p := by dsimp [Ξ]; rw [smul_smul]; norm_num
    rw [h2]
    exact hasDerivAt_paramVelocity isOpen_Ioo h0 hX p

/-- Embedded-surface counterpart of
`Papers.arxiv_2109_03503.isTangentToNonrigidSurfaces_half_paramVelocity_of_isometricFamily`. -/
theorem isTangentToNonrigidEmbeddedSurfaces_half_paramVelocity_of_isometricFamily
    {X : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hnonrigid : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r) ∧
      IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r))
    (hiso : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      ∀ (p : S) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p),
        ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p v‖ =
          ‖mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X 0) p v‖) :
    IsTangentToNonrigidEmbeddedSurfaces (X 0) (fun p ↦ (1 / 2 : ℝ) • paramVelocity X 0 p) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  let Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3) := fun r p ↦ (1 / 2 : ℝ) • paramVelocity X r p
  have h2Ξ : (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p) =
      Function.uncurry fun r p ↦ paramVelocity X r p :=
    funext fun ⟨r, p⟩ ↦ by dsimp [Ξ]; rw [smul_smul]; norm_num
  refine ⟨X, Ξ, hX, hnonrigid, rfl, ?_, fun r hr ↦ ?_, fun p ↦ ?_, rfl⟩
  · rw [h2Ξ]
    exact contMDiffOn_uncurry_paramVelocity isOpen_Ioo hX
  · exact isFirstOrderFlex_half_paramVelocity_of_isometricFamily isOpen_Ioo h0 hr hX
      (hnonrigid r hr).1.isImmersion hiso
  · have h2 : (2 : ℝ) • Ξ 0 p = paramVelocity X 0 p := by dsimp [Ξ]; rw [smul_smul]; norm_num
    rw [h2]
    exact hasDerivAt_paramVelocity isOpen_Ioo h0 hX p

private lemma hasFDerivAt_affineIsometryEquiv
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt Φ (Φ.linearIsometryEquiv.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) y := by
  convert Φ.toAffineIsometry.toContinuousAffineMap.hasFDerivAt (x := y) using 1
  · ext u; simp
  · apply ContinuousLinearMap.ext
    intro u
    simpa using (Φ.map_vsub u 0).trans
      (Φ.toAffineIsometry.toContinuousAffineMap.contLinear_apply_vsub u 0).symm

private lemma isFirstOrderFlex_comp_affineIsometryEquiv
    {y η : S → EuclideanSpace ℝ (Fin 3)}
    (hy : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y)
    (hη : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y η)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (Φ ∘ y) (Φ.linearIsometryEquiv ∘ η) := by
  have hΦ_imm := isImmersion_comp_affineIsometryEquiv hy Φ
  rw [isFirstOrderFlex_iff_inner_mfderiv_eq_zero hy] at hη
  rw [isFirstOrderFlex_iff_inner_mfderiv_eq_zero hΦ_imm]
  let L := Φ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨L.contMDiff.comp hη.1, fun p v ↦ ?_⟩
  have hy_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y p := (hy.contMDiff p).mdifferentiableAt (by simp)
  have hη_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) η p := (hη.1 p).mdifferentiableAt (by simp)
  let uy : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y p v
  let uη : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) η p v
  have hm1 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Φ ∘ y) p v : EuclideanSpace ℝ (Fin 3)) = Φ.linearIsometryEquiv uy :=
    DFunLike.congr_fun
      (((hasFDerivAt_affineIsometryEquiv Φ (y p)).hasMFDerivAt).comp p hy_md.hasMFDerivAt).mfderiv v
  have hm2 : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Φ.linearIsometryEquiv ∘ η) p v : EuclideanSpace ℝ (Fin 3)) = Φ.linearIsometryEquiv uη :=
    DFunLike.congr_fun ((L.hasFDerivAt.hasMFDerivAt).comp p hη_md.hasMFDerivAt).mfderiv v
  change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Φ ∘ y) p v)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (Φ.linearIsometryEquiv ∘ η) p v) = 0
  rw [hm1, hm2, Φ.linearIsometryEquiv.inner_map_map]
  exact hη.2 p v

private lemma isFirstOrderNonrigid_comp_affineIsometryEquiv
    {y : S → EuclideanSpace ℝ (Fin 3)}
    (hy : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ y)
    (hnon : IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) y)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (Φ ∘ y) := by
  rw [isFirstOrderNonrigid_iff] at hnon ⊢
  obtain ⟨η, hη_flex, hη_ntriv⟩ := hnon
  refine ⟨Φ.linearIsometryEquiv ∘ η, isFirstOrderFlex_comp_affineIsometryEquiv hy hη_flex Φ, ?_⟩
  intro htriv
  apply hη_ntriv
  obtain ⟨v, hv, hξη⟩ := htriv.exists_infinitesimalRigidMotion
  rw [isTrivialFirstOrderFlex_iff_exists_infinitesimalRigidMotion hy]
  refine ⟨fun z ↦ Φ.linearIsometryEquiv.symm (v (Φ z)), fun z₁ z₂ ↦ ?_, fun p ↦ ?_⟩
  · have hsub : Φ.linearIsometryEquiv.symm (v (Φ z₁)) - Φ.linearIsometryEquiv.symm (v (Φ z₂)) =
        Φ.linearIsometryEquiv.symm (v (Φ z₁) - v (Φ z₂)) :=
      (map_sub Φ.linearIsometryEquiv.symm _ _).symm
    have hz : z₁ - z₂ = Φ.linearIsometryEquiv.symm (Φ z₁ - Φ z₂) := by
      apply Φ.linearIsometryEquiv.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      simpa only [vsub_eq_sub] using Φ.map_vsub z₁ z₂
    rw [hsub, hz, Φ.linearIsometryEquiv.symm.inner_map_map]
    exact hv (Φ z₁) (Φ z₂)
  · apply Φ.linearIsometryEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hξη p

/-- **Euclidean rigid-motion invariance**: postcomposing `x` with an ambient Euclidean rigid motion
`Φ` and `ξ₁` with its orthogonal linear part `Φ.linearIsometryEquiv` preserves
`Papers.arxiv_2109_03503.IsTangentToNonrigidSurfaces`. -/
theorem IsTangentToNonrigidSurfaces.comp_affineIsometryEquiv
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidSurfaces x ξ₁)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsTangentToNonrigidSurfaces (Φ ∘ x) (Φ.linearIsometryEquiv ∘ ξ₁) := by
  obtain ⟨X, Ξ, hX, hX_nr, rfl, h2Ξ, hΞ_flex, hderiv, rfl⟩ := h
  have hΦ_md : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ :=
    Φ.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  let L := Φ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun r ↦ Φ ∘ X r, fun r ↦ Φ.linearIsometryEquiv ∘ Ξ r,
    hΦ_md.comp_contMDiffOn hX, fun r hr ↦ ?_, rfl, ?_, fun r hr ↦ ?_, fun p ↦ ?_, rfl⟩
  · exact ⟨isImmersion_comp_affineIsometryEquiv (hX_nr r hr).1 Φ,
      isFirstOrderNonrigid_comp_affineIsometryEquiv (hX_nr r hr).1 (hX_nr r hr).2 Φ⟩
  · have heq : (Function.uncurry fun r p ↦ (2 : ℝ) • (Φ.linearIsometryEquiv ∘ Ξ r) p) =
        L ∘ Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p := by
      ext ⟨r, p⟩; simp [L]
    rw [heq]
    exact L.contMDiff.comp_contMDiffOn h2Ξ
  · exact isFirstOrderFlex_comp_affineIsometryEquiv (hX_nr r hr).1 (hΞ_flex r hr) Φ
  · have hd := (hasFDerivAt_affineIsometryEquiv Φ (X 0 p)).comp_hasDerivAt 0 (hderiv p)
    simpa only [Function.comp_def, map_smul, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hd

/-- **Euclidean rigid-motion invariance for embedded surfaces**: postcomposing `x` with an ambient
Euclidean rigid motion `Φ` and `ξ₁` with `Φ.linearIsometryEquiv` preserves
`Papers.arxiv_2109_03503.IsTangentToNonrigidEmbeddedSurfaces`. -/
theorem IsTangentToNonrigidEmbeddedSurfaces.comp_affineIsometryEquiv
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (h : IsTangentToNonrigidEmbeddedSurfaces x ξ₁)
    (Φ : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    IsTangentToNonrigidEmbeddedSurfaces (Φ ∘ x) (Φ.linearIsometryEquiv ∘ ξ₁) := by
  obtain ⟨X, Ξ, hX, hX_nr, rfl, h2Ξ, hΞ_flex, hderiv, rfl⟩ := h
  have hΦ_md : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ :=
    Φ.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff
  let L := Φ.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun r ↦ Φ ∘ X r, fun r ↦ Φ.linearIsometryEquiv ∘ Ξ r,
    hΦ_md.comp_contMDiffOn hX, fun r hr ↦ ?_, rfl, ?_, fun r hr ↦ ?_, fun p ↦ ?_, rfl⟩
  · refine ⟨⟨isImmersion_comp_affineIsometryEquiv (hX_nr r hr).1.isImmersion Φ,
      Φ.toHomeomorph.isEmbedding.comp (hX_nr r hr).1.isEmbedding⟩,
      isFirstOrderNonrigid_comp_affineIsometryEquiv (hX_nr r hr).1.isImmersion (hX_nr r hr).2 Φ⟩
  · have heq : (Function.uncurry fun r p ↦ (2 : ℝ) • (Φ.linearIsometryEquiv ∘ Ξ r) p) =
        L ∘ Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p := by
      ext ⟨r, p⟩; simp [L]
    rw [heq]
    exact L.contMDiff.comp_contMDiffOn h2Ξ
  · exact isFirstOrderFlex_comp_affineIsometryEquiv (hX_nr r hr).1.isImmersion (hΞ_flex r hr) Φ
  · have hd := (hasFDerivAt_affineIsometryEquiv Φ (X 0 p)).comp_hasDerivAt 0 (hderiv p)
    simpa only [Function.comp_def, map_smul, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using hd

end SmoothSurface

end Papers.arxiv_2109_03503
