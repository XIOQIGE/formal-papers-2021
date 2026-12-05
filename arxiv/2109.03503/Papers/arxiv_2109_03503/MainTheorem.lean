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
public import Papers.arxiv_2109_03503.Defs

import TauCeti.Geometry.Manifold.Immersion.Differential

/-!
# Main Theorem: Second-Order Extendability of Tangent First-Order Flexes

This module formalizes Section 3 (*Main result*) of Victor Alexandrov,
*A note on the first-order flexes of smooth surfaces which are tangent to the set of all nonrigid
surfaces* (`arXiv:2109.03503v1`, *J. Geom.* **112**, Paper No. 41, 2021):

1. **Parametric differentiation of the first-order Rembs equation (Equation (7),
   ``)**: given smooth families $\{X_r\}_{r \in (-1, 1)}$ and
   $\{2\Xi_r\}_{r \in (-1, 1)}$ witnessing tangency to the set of nonrigid smooth surfaces, setting
   $2\xi_2 := \left.\frac{d}{dr}\right|_{r=0} \Xi_r$ yields a smooth companion field
   (`Papers.arxiv_2109_03503.contMDiff_half_paramVelocity`), differentiates
   $\langle d(X_r)_p v, d(\Xi_r)_p v \rangle = 0$ at $r = 0$ to
   $2(\langle d\xi_{1, p} v, d\xi_{1, p} v \rangle + \langle dx_p v, d\xi_{2, p} v \rangle)$
   (`Papers.arxiv_2109_03503.hasDerivAt_inner_mfderiv_tangentFamily`), and deduces Rembs's
   second-order equation (`Papers.arxiv_2109_03503.inner_mfderiv_half_paramVelocity_eq_zero`,
   `Papers.arxiv_2109_03503.isSecondOrderFlex_half_paramVelocity`).
2. **Alexandrov's Theorem 1 (``) and embedded corollary**: every first-order flex of a
   smooth boundaryless surface in $\mathbb{R}^3$ tangent to the set of all nonrigid smooth surfaces
   extends to a second-order flex
   (`Papers.arxiv_2109_03503.extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces`,
   `Papers.arxiv_2109_03503.extendsToSecondOrderFlex_of_isTangentToNonrigidEmbeddedSurfaces`).
3. **Intended-domain non-vacuity and sharpness benchmarks**:
   * **Positive non-vacuity witness**: on the Euclidean plane `Manifold.planarSurface`, the
     cylindrical first-order flex `Manifold.cylindricalFlex₁` is nontrivial and tangent to the set
     of nonrigid embedded (and immersed) surfaces via the smooth parabolic-cylinder deformation
     $X_r(u, v) = (u, v, r u^2)$ and $\Xi_r(u, v) = (-\frac{2}{3} r u^3, 0, \frac{1}{2} u^2)$
     (`isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁`,
     `isTangentToNonrigidSurfaces_planarSurface_cylindricalFlex₁`,
     `exists_nontrivial_firstOrderFlex_isTangentToNonrigidSurfaces`).
   * **Negative sharpness obstruction**: non-extendability to second order obstructs tangency to
     the set of nonrigid smooth surfaces
     (`not_isTangentToNonrigidSurfaces_of_not_extendsToSecondOrderFlex`);
     in particular, the nontrivial paraboloidal first-order flex `Manifold.paraboloidFlex` of
     `Manifold.planarSurface` is not tangent to the set of nonrigid smooth surfaces
     (`not_isTangentToNonrigidSurfaces_planarSurface_paraboloidFlex`,
     `exists_nontrivial_firstOrderFlex_not_isTangentToNonrigidSurfaces`).

## Main declarations

* `contMDiff_half_paramVelocity`, `hasDerivAt_inner_mfderiv_tangentFamily`,
  `inner_mfderiv_half_paramVelocity_eq_zero`, `isSecondOrderFlex_half_paramVelocity`.
* `extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces`,
  `extendsToSecondOrderFlex_of_isTangentToNonrigidEmbeddedSurfaces`.
* `not_isTangentToNonrigidSurfaces_of_not_extendsToSecondOrderFlex`,
  `not_isTangentToNonrigidEmbeddedSurfaces_of_not_extendsToSecondOrderFlex`.
* `isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁`,
  `isTangentToNonrigidSurfaces_planarSurface_cylindricalFlex₁`,
  `exists_nontrivial_firstOrderFlex_isTangentToNonrigidSurfaces`,
  `not_isTangentToNonrigidSurfaces_planarSurface_paraboloidFlex`,
  `not_isTangentToNonrigidEmbeddedSurfaces_planarSurface_paraboloidFlex`,
  `exists_nontrivial_firstOrderFlex_not_isTangentToNonrigidSurfaces`.

## Source correspondence

Corresponds to `alex_nfof.tex` (`arXiv:2109.03503v1`), Section 3
(``):
* `` (lines 167--183):
  `contMDiff_half_paramVelocity`, `hasDerivAt_inner_mfderiv_tangentFamily`,
  `inner_mfderiv_half_paramVelocity_eq_zero`, `isSecondOrderFlex_half_paramVelocity`.
* `` (lines 153--159, 185--187):
  `extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces`,
  `extendsToSecondOrderFlex_of_isTangentToNonrigidEmbeddedSurfaces`,
  `not_isTangentToNonrigidSurfaces_of_not_extendsToSecondOrderFlex`,
  `not_isTangentToNonrigidEmbeddedSurfaces_of_not_extendsToSecondOrderFlex`,
  `isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁`,
  `isTangentToNonrigidSurfaces_planarSurface_cylindricalFlex₁`,
  `exists_nontrivial_firstOrderFlex_isTangentToNonrigidSurfaces`,
  `not_isTangentToNonrigidSurfaces_planarSurface_paraboloidFlex`,
  `not_isTangentToNonrigidEmbeddedSurfaces_planarSurface_paraboloidFlex`,
  `exists_nontrivial_firstOrderFlex_not_isTangentToNonrigidSurfaces`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_03503

open Function Manifold Set WithLp
open scoped Bundle ContDiff InnerProductSpace Manifold

/-! ### Equation (7) and construction of the second-order companion field -/

section EquationSeven

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]

/-- For a family `Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3)` whose doubled family `(r, p) ↦ 2 • Ξ r p`
is jointly $C^\infty$ on `(-1, 1) × S`, the companion field
$\xi_2(p) := \frac{1}{2} \left.\frac{d}{dr}\right|_{r=0} \Xi_r(p)$ is $C^\infty$ on $S$. -/
theorem contMDiff_half_paramVelocity {Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (fun p ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 p) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hΞ_unscaled : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry Ξ)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
    (contMDiffOn_uncurry_const_smul_iff two_ne_zero).mp hΞ
  let Lhalf : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)
  exact Lhalf.contMDiff.comp (contMDiff_paramVelocity isOpen_Ioo h0 hΞ_unscaled)

/-- **Equation (7) (``)**: differentiating the inner product
$\langle d(X_r)_p v, d(\Xi_r)_p v \rangle$ at $r = 0$ along smooth families satisfying
$X_0 = x$, $\Xi_0 = \xi_1$, and $\left.\frac{d}{dr}\right|_{r=0} X_r(p) = 2\Xi_0(p)$ yields
$2\bigl(\langle d\xi_{1, p} v, d\xi_{1, p} v \rangle + \langle dx_p v, d\xi_{2, p} v \rangle\bigr)$
with $\xi_2 = \frac{1}{2} \left.\frac{d}{dr}\right|_{r=0} \Xi_r$. -/
theorem hasDerivAt_inner_mfderiv_tangentFamily
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} {X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hX0 : X 0 = x)
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hvel : ∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0)
    (hΞ0 : Ξ 0 = ξ₁)
    (p : S) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    HasDerivAt
      (fun r ↦ ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p v,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Ξ r) p v⟫_ℝ)
      (2 * (⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p v,
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p v⟫_ℝ +
        ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x p v,
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun q ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 q) p v⟫_ℝ)) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hΞ_unscaled : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry Ξ)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ) :=
    (contMDiffOn_uncurry_const_smul_iff two_ne_zero).mp hΞ
  have hleib := hasDerivAt_inner_mfderiv isOpen_Ioo h0 hX hΞ_unscaled p v v
  have hvelX : paramVelocity X 0 = fun q ↦ (2 : ℝ) • ξ₁ q := funext fun q ↦ by
    have hq := (hasDerivAt_paramVelocity isOpen_Ioo h0 hX q).unique (hvel q)
    rwa [hΞ0] at hq
  have hξ₁_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p := by
    have h0_smooth := contMDiff_slice_of_contMDiffOn_uncurry isOpen_Ioo hΞ_unscaled h0
    rw [hΞ0] at h0_smooth
    exact (h0_smooth p).mdifferentiableAt (by simp)
  have hvelΞ_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (paramVelocity Ξ 0) p :=
    (contMDiff_paramVelocity isOpen_Ioo h0 hΞ_unscaled p).mdifferentiableAt (by simp)
  let L2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.lsmul ℝ ℝ (2 : ℝ)
  let Lhalf : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearMap.lsmul ℝ ℝ (1 / 2 : ℝ)
  let ux : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x p v
  let uξ₁ : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p v
  let uvelΞ : EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (paramVelocity Ξ 0) p v
  have hmfd_2ξ₁ : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q ↦ (2 : ℝ) • ξ₁ q) p v : EuclideanSpace ℝ (Fin 3)) = (2 : ℝ) • uξ₁ :=
    DFunLike.congr_fun ((L2.hasFDerivAt.hasMFDerivAt).comp p hξ₁_md.hasMFDerivAt).mfderiv v
  have hmfd_half : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun q ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 q) p v : EuclideanSpace ℝ (Fin 3)) =
      (1 / 2 : ℝ) • uvelΞ :=
    DFunLike.congr_fun ((Lhalf.hasFDerivAt.hasMFDerivAt).comp p hvelΞ_md.hasMFDerivAt).mfderiv v
  refine hleib.congr_deriv ?_
  rw [hvelX, hX0, hΞ0]
  change @inner ℝ (EuclideanSpace ℝ (Fin 3)) _
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun q ↦ (2 : ℝ) • ξ₁ q) p v) uξ₁ +
    @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ ux uvelΞ =
    2 * (@inner ℝ (EuclideanSpace ℝ (Fin 3)) _ uξ₁ uξ₁ +
      @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ ux
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun q ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 q) p v))
  rw [hmfd_2ξ₁, hmfd_half, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Vanishing of Rembs's second-order quadratic form for
$\xi_2(p) := \frac{1}{2} \left.\frac{d}{dr}\right|_{r=0} \Xi_r(p)$ along smooth families of
immersed surfaces and first-order flexes satisfying Equation (6) (``). -/
theorem inner_mfderiv_half_paramVelocity_eq_zero
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} {X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hX_imm : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r))
    (hX0 : X 0 = x)
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hΞ_flex : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r))
    (hvel : ∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0)
    (hΞ0 : Ξ 0 = ξ₁)
    (p : S) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) p) :
    ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x p v,
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun q ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 q) p v⟫_ℝ +
      ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p v,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ξ₁ p v⟫_ℝ = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hd := hasDerivAt_inner_mfderiv_tangentFamily hX hX0 hΞ hvel hΞ0 p v
  have hzero : HasDerivAt
      (fun r ↦ ⟪mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (X r) p v,
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (Ξ r) p v⟫_ℝ)
      0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds h0] with r hr
    exact ((isFirstOrderFlex_iff_inner_mfderiv_eq_zero (hX_imm r hr)).mp (hΞ_flex r hr)).2 p v
  have huniq := hd.unique hzero
  linarith

/-- Explicit second-order flex construction from smooth families `(X, Ξ)` satisfying the
conditions of Definition 2: `(ξ₁, fun p ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 p)` is a second-order
infinitesimal flex of `x`. -/
theorem isSecondOrderFlex_half_paramVelocity
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)} {X Ξ : ℝ → S → EuclideanSpace ℝ (Fin 3)}
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (Function.uncurry X)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hX_imm : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (X r))
    (hX0 : X 0 = x)
    (hΞ : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • Ξ r p)
      (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ))
    (hΞ_flex : ∀ r ∈ Set.Ioo (-1 : ℝ) 1,
      IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (X r) (Ξ r))
    (hvel : ∀ p : S, HasDerivAt (fun r ↦ X r p) ((2 : ℝ) • Ξ 0 p) 0)
    (hΞ0 : Ξ 0 = ξ₁) :
    IsSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁
      (fun p ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 p) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have hx : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x :=
    hX0 ▸ hX_imm 0 h0
  have hflex0 : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ := by
    simpa only [hX0, hΞ0] using hΞ_flex 0 h0
  obtain ⟨hξ₁_smooth, hξ₁_eq⟩ := (isFirstOrderFlex_iff_inner_mfderiv_eq_zero hx).mp hflex0
  rw [isSecondOrderFlex_iff_inner_mfderiv_eq_zero hx]
  exact ⟨hξ₁_smooth, contMDiff_half_paramVelocity hΞ, fun p v ↦
    ⟨hξ₁_eq p v, inner_mfderiv_half_paramVelocity_eq_zero hX hX_imm hX0 hΞ hΞ_flex hvel hΞ0 p v⟩⟩

end EquationSeven

/-! ### Alexandrov's Theorem 1, embedded corollary, and non-vacuity / sharpness benchmarks -/

section MainTheoremAndSharpness

/-- **Theorem 1 (``, Alexandrov 2021)**: let $S$ be a smooth boundaryless surface in
$\mathbb{R}^3$ with position vector $x$, and let $x + 2 t \xi_1$ be a first-order flex of $S$ that
is tangent to the set of all nonrigid smooth surfaces. Then $x + 2 t \xi_1$ extends to a
second-order flex of $S$. -/
theorem extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (hx : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x)
    (hflex : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁)
    (htan : IsTangentToNonrigidSurfaces x ξ₁) :
    ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ := by
  obtain ⟨hξ₁_smooth, hξ₁_eq⟩ := (isFirstOrderFlex_iff_inner_mfderiv_eq_zero hx).mp hflex
  obtain ⟨X, Ξ, hX, hX_nr, hX0, hΞ, hΞ_flex, hvel, hΞ0⟩ := htan
  refine ⟨fun p ↦ (1 / 2 : ℝ) • paramVelocity Ξ 0 p, ?_⟩
  rw [isSecondOrderFlex_iff_inner_mfderiv_eq_zero hx]
  exact ⟨hξ₁_smooth, contMDiff_half_paramVelocity hΞ, fun p v ↦
    ⟨hξ₁_eq p v,
      inner_mfderiv_half_paramVelocity_eq_zero hX (fun r hr ↦ (hX_nr r hr).1) hX0 hΞ hΞ_flex
        hvel hΞ0 p v⟩⟩

/-- Embedded-surface corollary of
`Papers.arxiv_2109_03503.extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces`: every
first-order flex of a smoothly embedded boundaryless surface in $\mathbb{R}^3$ tangent to the set
of nonrigid embedded surfaces extends to a second-order flex. -/
theorem extendsToSecondOrderFlex_of_isTangentToNonrigidEmbeddedSurfaces
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (hx : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x)
    (hflex : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁)
    (htan : IsTangentToNonrigidEmbeddedSurfaces x ξ₁) :
    ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ :=
  extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces hx.isImmersion hflex
    htan.isTangentToNonrigidSurfaces

/-- Contrapositive tangency obstruction: if a first-order flex `ξ₁` of a smooth immersed surface
`x` does not extend to any second-order flex, then `ξ₁` cannot be tangent to the set of all
nonrigid smooth surfaces. -/
theorem not_isTangentToNonrigidSurfaces_of_not_extendsToSecondOrderFlex
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (hx : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x)
    (hflex : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁)
    (hno : ¬ ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁) :
    ¬ IsTangentToNonrigidSurfaces x ξ₁ :=
  fun htan ↦ hno (extendsToSecondOrderFlex_of_isTangentToNonrigidSurfaces hx hflex htan)

/-- Embedded-surface contrapositive tangency obstruction: if a first-order flex `ξ₁` of a smoothly
embedded surface `x` does not extend to any second-order flex, then `ξ₁` is not tangent to the set
of nonrigid embedded surfaces. -/
theorem not_isTangentToNonrigidEmbeddedSurfaces_of_not_extendsToSecondOrderFlex
    {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ S]
    {x ξ₁ : S → EuclideanSpace ℝ (Fin 3)}
    (hx : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x)
    (hflex : IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁)
    (hno : ¬ ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁) :
    ¬ IsTangentToNonrigidEmbeddedSurfaces x ξ₁ :=
  fun htan ↦ hno (extendsToSecondOrderFlex_of_isTangentToNonrigidEmbeddedSurfaces hx hflex htan)

/-! ### Positive non-vacuity witness: cylindrical flex of the Euclidean plane -/

private noncomputable def parabolicCylinderFamily
    (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![p (0 : Fin 2), p (1 : Fin 2), r * p (0 : Fin 2) ^ 2]

private noncomputable def parabolicCylinderFlexFamily
    (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  toLp 2 ![-(2 / 3 : ℝ) * r * p (0 : Fin 2) ^ 3, 0, p (0 : Fin 2) ^ 2 / 2]

private lemma isSmoothEmbedding_parabolicCylinderFamily (r : ℝ) :
    IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (parabolicCylinderFamily r) := by
  let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let b₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let proj2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) 1) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) 1)
  have heq : parabolicCylinderFamily r = fun q : EuclideanSpace ℝ (Fin 2) ↦
      q 0 • b₀ + q 1 • b₁ + (r * q 0 ^ 2) • b₂ := by
    ext q i; fin_cases i <;> simp [parabolicCylinderFamily, b₀, b₁, b₂]
  have hp0 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hcd : ContDiff ℝ ∞ (parabolicCylinderFamily r) :=
    heq ▸ ((hp0.smul contDiff_const).add (hp1.smul contDiff_const)).add
      ((contDiff_const.mul (hp0.pow 2)).smul contDiff_const)
  have hsmooth : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (parabolicCylinderFamily r) := hcd.contMDiff
  have hleft : LeftInverse proj2 (parabolicCylinderFamily r) := fun q ↦ by
    ext i; fin_cases i <;> simp [proj2, parabolicCylinderFamily]
  have himm : IsImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (parabolicCylinderFamily r) :=
    hsmooth.isImmersion_of_leftInverse (g := proj2) (by simp)
      (fun p ↦ (proj2.contMDiff (n := ∞) (parabolicCylinderFamily r p)).mdifferentiableAt (by simp))
      hleft
  refine ⟨himm,
    Topology.IsEmbedding.of_comp himm.contMDiff.continuous proj2.continuous ?_⟩
  simpa only [show proj2 ∘ parabolicCylinderFamily r = id from funext hleft] using
    Topology.IsEmbedding.id

private lemma isFirstOrderFlex_parabolicCylinderFamily (r : ℝ) :
    IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (parabolicCylinderFamily r) (parabolicCylinderFlexFamily r) := by
  have himm := (isSmoothEmbedding_parabolicCylinderFamily r).isImmersion
  rw [isFirstOrderFlex_iff_coordPDE himm]
  let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let b₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have hX_eq : parabolicCylinderFamily r = fun q : EuclideanSpace ℝ (Fin 2) ↦
      q 0 • b₀ + q 1 • b₁ + (r * q 0 ^ 2) • b₂ := by
    ext q i; fin_cases i <;> simp [parabolicCylinderFamily, b₀, b₁, b₂]
  have hΞ_eq : parabolicCylinderFlexFamily r = fun q : EuclideanSpace ℝ (Fin 2) ↦
      (-(2 / 3 : ℝ) * r * q 0 ^ 3) • b₀ + (q 0 ^ 2 / 2) • b₂ := by
    ext q i; fin_cases i <;> simp [parabolicCylinderFlexFamily, b₀, b₂]
  have hΞ_cd : ContDiff ℝ ∞ (parabolicCylinderFlexFamily r) :=
    hΞ_eq ▸ ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 3)).smul
      contDiff_const).add
      ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).div_const 2).smul
        contDiff_const)
  refine ⟨hΞ_cd, fun q ↦ ?_⟩
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := q)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := q)
  have hfdX : HasFDerivAt (parabolicCylinderFamily r)
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₀ +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight b₁ +
        ((r * (2 • q 0 ^ (2 - 1))) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₂) q := by
    rw [hX_eq]
    exact (((hp0.smul_const b₀).fun_add (hp1.smul_const b₁)).fun_add
      (((hp0.pow 2).const_mul r).smul_const b₂)).congr_fderiv (by ext u i; simp [mul_assoc])
  have hfdΞ : HasFDerivAt (parabolicCylinderFlexFamily r)
      (((-(2 / 3 : ℝ) * r * (3 • q 0 ^ (3 - 1))) •
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₀ +
        (((2⁻¹ : ℝ) • (2 • q 0 ^ (2 - 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight b₂) q := by
    rw [hΞ_eq]
    have hs2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 / 2)
        ((2⁻¹ : ℝ) • (2 • q 0 ^ (2 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) q := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2 / 2) =
          fun y ↦ (2⁻¹ : ℝ) * y 0 ^ 2 from funext fun _ ↦ by ring]
      exact (hp0.pow 2).const_mul (2⁻¹ : ℝ)
    exact ((((hp0.pow 3).const_mul (-(2 / 3 : ℝ) * r)).smul_const b₀).fun_add
      (hs2.smul_const b₂)).congr_fderiv (by ext u i; simp [mul_assoc])
  have hXu : fderiv ℝ (parabolicCylinderFamily r) q e₀ = b₀ + (2 * r * q 0) • b₂ := by
    rw [hfdX.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, e₀]; ring
  have hXv : fderiv ℝ (parabolicCylinderFamily r) q e₁ = b₁ := by
    rw [hfdX.fderiv]; ext i; fin_cases i <;> simp [b₀, b₁, b₂, e₁]
  have hΞu : fderiv ℝ (parabolicCylinderFlexFamily r) q e₀ =
      (-2 * r * q 0 ^ 2) • b₀ + q 0 • b₂ := by
    rw [hfdΞ.fderiv]; ext i; fin_cases i <;> simp [b₀, b₂, e₀]; ring
  have hΞv : fderiv ℝ (parabolicCylinderFlexFamily r) q e₁ = 0 := by
    rw [hfdΞ.fderiv]; ext i; fin_cases i <;> simp [b₀, b₂, e₁]
  refine ⟨?_, ?_, ?_⟩
  · rw [hXu, hΞu, PiLp.inner_apply, Fin.sum_univ_three]; simp [b₀, b₂]; ring
  · rw [hXu, hXv, hΞu, hΞv, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [b₀, b₁, b₂]
  · rw [hXv, hΞv, PiLp.inner_apply, Fin.sum_univ_three]; simp [b₁]

private lemma isFirstOrderNonrigid_parabolicCylinderFamily (r : ℝ) :
    IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (parabolicCylinderFamily r) := by
  have himm := (isSmoothEmbedding_parabolicCylinderFamily r).isImmersion
  rw [isFirstOrderNonrigid_iff]
  refine ⟨parabolicCylinderFlexFamily r, isFirstOrderFlex_parabolicCylinderFamily r, ?_⟩
  intro htriv
  obtain ⟨A, c, hskew, hξ⟩ := (isTrivialFirstOrderFlex_iff_exists_skewSymmetric himm).mp htriv
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have hA22 : (A b₂) (2 : Fin 3) = 0 := by
    have h0 := hskew b₂ b₂
    have hsymm : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ b₂ (A b₂) =
        @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (A b₂) b₂ := real_inner_comm _ _
    have hinner : @inner ℝ (EuclideanSpace ℝ (Fin 3)) _ (A b₂) b₂ = (A b₂) (2 : Fin 3) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [b₂]
    linarith
  have hX0 : parabolicCylinderFamily r 0 = 0 := by
    ext i; fin_cases i <;> simp [parabolicCylinderFamily]
  have hXp : parabolicCylinderFamily r e₀ =
      EuclideanSpace.single (0 : Fin 3) 1 + r • b₂ := by
    ext i; fin_cases i <;> simp [parabolicCylinderFamily, b₂, e₀]
  have hXn : parabolicCylinderFamily r (-e₀) =
      -EuclideanSpace.single (0 : Fin 3) 1 + r • b₂ := by
    ext i; fin_cases i <;> simp [parabolicCylinderFamily, b₂, e₀]
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ 0)
  have hpos := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ e₀)
  have hneg := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w (2 : Fin 3)) (hξ (-e₀))
  rw [hX0, map_zero, zero_add] at h0
  rw [hXp, map_add, map_smul] at hpos
  rw [hXn, map_add, map_neg, map_smul] at hneg
  simp only [parabolicCylinderFlexFamily, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    PiLp.zero_apply, smul_eq_mul, hA22, mul_zero, show e₀ (0 : Fin 2) = 1 by simp [e₀]]
    at h0 hpos hneg
  norm_num at h0 hpos hneg
  linarith

/-- **Intended-domain non-vacuity witness**: on the Euclidean plane `Manifold.planarSurface`, the
nontrivial cylindrical first-order flex `Manifold.cylindricalFlex₁` is tangent to the set of
nonrigid embedded surfaces via the parabolic-cylinder deformation $X_r(u, v) = (u, v, r u^2)$ and
$\Xi_r(u, v) = (-\frac{2}{3} r u^3, 0, \frac{1}{2} u^2)$. -/
theorem isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁ :
    IsTangentToNonrigidEmbeddedSurfaces planarSurface cylindricalFlex₁ := by
  let b₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
  let b₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
  let b₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) 1
  have hid : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (@id (ℝ × EuclideanSpace ℝ (Fin 2))) := by
    rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
    exact contMDiff_id
  have hq0 : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hq1 : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦ z.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hX_eq : Function.uncurry parabolicCylinderFamily =
      fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        z.2 0 • b₀ + z.2 1 • b₁ + (z.1 * z.2 0 ^ 2) • b₂ := by
    ext ⟨r, q⟩ i; fin_cases i <;> simp [parabolicCylinderFamily, b₀, b₁, b₂]
  have h2Ξ_eq : (Function.uncurry fun r p ↦ (2 : ℝ) • parabolicCylinderFlexFamily r p) =
      fun z : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (-(4 / 3 : ℝ) * z.1 * z.2 0 ^ 3) • b₀ + (z.2 0 ^ 2) • b₂ := by
    ext ⟨r, q⟩ i; fin_cases i <;> simp [parabolicCylinderFlexFamily, b₀, b₂] <;> ring
  have hX_cd : ContDiff ℝ ∞ (Function.uncurry parabolicCylinderFamily) :=
    hX_eq ▸ ((hq0.smul contDiff_const).add (hq1.smul contDiff_const)).add
      ((contDiff_fst.mul (hq0.pow 2)).smul contDiff_const)
  have h2Ξ_cd : ContDiff ℝ ∞
      (Function.uncurry fun r p ↦ (2 : ℝ) • parabolicCylinderFlexFamily r p) :=
    h2Ξ_eq ▸ (((contDiff_const.mul contDiff_fst).mul (hq0.pow 3)).smul contDiff_const).add
      ((hq0.pow 2).smul contDiff_const)
  refine ⟨parabolicCylinderFamily, parabolicCylinderFlexFamily,
    (hX_cd.contMDiff.comp hid).contMDiffOn,
    fun r _ ↦ ⟨isSmoothEmbedding_parabolicCylinderFamily r,
      isFirstOrderNonrigid_parabolicCylinderFamily r⟩,
    ?_, (h2Ξ_cd.contMDiff.comp hid).contMDiffOn,
    fun r _ ↦ isFirstOrderFlex_parabolicCylinderFamily r, fun q ↦ ?_, ?_⟩
  · ext q i; fin_cases i <;> simp [parabolicCylinderFamily, planarSurface_def]
  · have hcurve : (fun r : ℝ ↦ parabolicCylinderFamily r q) =
        fun r : ℝ ↦ q 0 • b₀ + q 1 • b₁ + (r * q 0 ^ 2) • b₂ := by
      ext r i; fin_cases i <;> simp [parabolicCylinderFamily, b₀, b₁, b₂]
    have hval : (2 : ℝ) • parabolicCylinderFlexFamily 0 q = (q 0 ^ 2) • b₂ := by
      ext i; fin_cases i <;> simp [parabolicCylinderFlexFamily, b₂]; ring
    rw [hcurve, hval]
    have hd : HasDerivAt (fun r : ℝ ↦ (r * q 0 ^ 2) • b₂) ((1 * q 0 ^ 2) • b₂) 0 :=
      ((hasDerivAt_id (0 : ℝ)).mul_const (q 0 ^ 2)).smul_const b₂
    simpa only [one_mul, zero_add] using
      (hasDerivAt_const (0 : ℝ) (q 0 • b₀ + q 1 • b₁)).fun_add hd
  · ext q i; fin_cases i <;> simp [parabolicCylinderFlexFamily, cylindricalFlex₁_def]

/-- `Manifold.cylindricalFlex₁` is tangent to the set of nonrigid smooth immersed surfaces at
`Manifold.planarSurface`. -/
theorem isTangentToNonrigidSurfaces_planarSurface_cylindricalFlex₁ :
    IsTangentToNonrigidSurfaces planarSurface cylindricalFlex₁ :=
  isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁.isTangentToNonrigidSurfaces

/-- **Joint intended-domain non-vacuity of Theorem 1**: there exist a smoothly embedded
first-order nonrigid surface $x : \mathbb{R}^2 \to \mathbb{R}^3$ and a nontrivial first-order flex
$\xi_1$ of $x$ that is tangent to the set of all nonrigid embedded (and immersed) smooth surfaces
and extends to a second-order flex. -/
theorem exists_nontrivial_firstOrderFlex_isTangentToNonrigidSurfaces :
    ∃ x ξ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x ∧
        IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ∧
        IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ ∧
        ¬ IsTrivialFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ ∧
        IsTangentToNonrigidEmbeddedSurfaces x ξ₁ ∧
        IsTangentToNonrigidSurfaces x ξ₁ ∧
        ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ :=
  ⟨planarSurface, cylindricalFlex₁, isSmoothEmbedding_planarSurface,
    isFirstOrderNonrigid_planarSurface,
    isSecondOrderFlex_planarSurface_cylindricalFlex.isFirstOrderFlex isImmersion_planarSurface,
    not_isTrivialFirstOrderFlex_planarSurface_cylindricalFlex₁,
    isTangentToNonrigidEmbeddedSurfaces_planarSurface_cylindricalFlex₁,
    isTangentToNonrigidSurfaces_planarSurface_cylindricalFlex₁,
    extendsToSecondOrderFlex_planarSurface_cylindricalFlex₁⟩

/-! ### Negative sharpness witness: paraboloidal flex obstruction -/

/-- On the Euclidean plane `Manifold.planarSurface` (which is itself first-order nonrigid), the
Rembs--Efimov paraboloidal first-order flex `Manifold.paraboloidFlex` is **not** tangent to the set
of all nonrigid smooth surfaces. -/
theorem not_isTangentToNonrigidSurfaces_planarSurface_paraboloidFlex :
    ¬ IsTangentToNonrigidSurfaces planarSurface paraboloidFlex :=
  not_isTangentToNonrigidSurfaces_of_not_extendsToSecondOrderFlex
    isImmersion_planarSurface isFirstOrderFlex_planarSurface_paraboloidFlex
    not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex

/-- On the Euclidean plane `Manifold.planarSurface`, `Manifold.paraboloidFlex` is **not** tangent
to the set of nonrigid embedded surfaces. -/
theorem not_isTangentToNonrigidEmbeddedSurfaces_planarSurface_paraboloidFlex :
    ¬ IsTangentToNonrigidEmbeddedSurfaces planarSurface paraboloidFlex :=
  not_isTangentToNonrigidEmbeddedSurfaces_of_not_extendsToSecondOrderFlex
    isSmoothEmbedding_planarSurface isFirstOrderFlex_planarSurface_paraboloidFlex
    not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex

/-- **Sharpness of the tangency hypothesis in Theorem 1**: there exist a smoothly embedded
first-order nonrigid surface $x : \mathbb{R}^2 \to \mathbb{R}^3$ and a nontrivial first-order flex
$\xi_1$ of $x$ that fails to be tangent to the set of all nonrigid smooth surfaces and admits no
second-order flex extension. -/
theorem exists_nontrivial_firstOrderFlex_not_isTangentToNonrigidSurfaces :
    ∃ x ξ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ x ∧
        IsFirstOrderNonrigid 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ∧
        IsFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ ∧
        ¬ IsTrivialFirstOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ ∧
        ¬ IsTangentToNonrigidSurfaces x ξ₁ ∧
        ¬ ExtendsToSecondOrderFlex 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x ξ₁ :=
  ⟨planarSurface, paraboloidFlex, isSmoothEmbedding_planarSurface,
    isFirstOrderNonrigid_planarSurface, isFirstOrderFlex_planarSurface_paraboloidFlex,
    not_isTrivialFirstOrderFlex_planarSurface_paraboloidFlex,
    not_isTangentToNonrigidSurfaces_planarSurface_paraboloidFlex,
    not_extendsToSecondOrderFlex_planarSurface_paraboloidFlex⟩

end MainTheoremAndSharpness

end Papers.arxiv_2109_03503
