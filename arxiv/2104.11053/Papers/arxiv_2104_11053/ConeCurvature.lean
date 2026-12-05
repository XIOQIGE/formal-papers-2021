module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mancho Manev, Veselina Tavkova, "Almost
   paracontact almost paracomplex Riemannian manifolds as extensions of 2-dimensional
   space-forms", arXiv:2104.11053, https://arxiv.org/abs/2104.11053. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11053.ConeExtension
public import Papers.arxiv_2104_11053.Models2D

import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Curvature of the Cone Extension over a 2-Dimensional Space-Form (Section 2)

This module formalizes the second half of Section 2 of Manev–Tavkova (`arXiv:2104.11053`):
when `(𝒩, P, h)` is a 2-dimensional almost paracomplex Riemannian space-form of pointwise constant
sectional curvature `k' : N → ℝ`, we establish:

- the Levi-Civita metric inner-product identities (`\eqref{C-n-g}`) and adapted `φ`-frame
  covariant derivative identities (`\eqref{C-nnij}`);
- the adapted `φ`-basis components of `F`, Lee forms `θ, θ^*, ω`, and 11-class decomposition
  `F = F^1 + F^5` (`\eqref{C-Fijk}`, `\eqref{ta-12}`, `\eqref{Fijk15}`);
- the `(1, 3)`- and `(0, 4)`-curvature tensor formulas on `𝒞(𝒩)` (`\eqref{C-Rxyz}`,
  `\eqref{C-Rxyzw}`);
- the adapted `φ`-basis curvature components `R_{1212} = -(1/t²)(k' - 1)` (`\eqref{C-Rijkl}`);
- **Theorem 2.3**: `(𝒞(𝒩), φ, ξ, η, g)` is flat if and only if `k' = 1`;
- the basic sectional curvatures `k_{12} = (1/t²)(k' - 1)`, `k_{01} = k_{02} = 0` (`\eqref{C-kij}`);
- the Ricci, `$*$`-Ricci, scalar, and `$*$`-scalar curvature components (`\eqref{C-rhotau}`);
- **Theorem 2.4**: vanishing of `ξ`-sectional curvatures, `$*$`-scalar flatness `τ^* = 0`,
  `τ < 0 ↔ k' < 1`, and `τ > 0 ↔ k' > 1`;
- explicit instantiations on the flat `𝒲₀` model (`flatParacomplex2D`) and the conformal flat
  `𝒲₁ \ 𝒲₀` model (`conformalParacomplex2D`), verifying joint non-vacuity of Theorems 2.2–2.4.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff InnerProductSpace Manifold TauCeti Topology

noncomputable section

namespace Papers.arxiv_2104_11053

section ConeCurv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]

/-! ### Directional Derivatives on `𝒞(𝒩)` -/

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem contMDiff_tCoord_cone {Q : AlmostParacomplexMetricStructure J N} :
    ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1) :=
  (contMDiff_tCoord.comp contMDiff_fst).comp TauCeti.WithMetric.contMDiff_ofWithMetric

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem contMDiff_inv_tCoord_cone {Q : AlmostParacomplexMetricStructure J N} :
    ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ) ∞ (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) := by
  simpa only [one_div] using contMDiff_tCoord_cone.inv₀ fun q ↦ tCoord_ne_zero q.ofWithMetric.1

omit [FiniteDimensional ℝ F] [T2Space N] in
private lemma mvfderiv_mul_cone {Q : AlmostParacomplexMetricStructure J N}
    {f g : ConeManifold Q → ℝ} {p : ConeManifold Q}
    (hf : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) f p)
    (hg : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) g p)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J) (fun q ↦ f q * g q) p v =
      f p * mvfderiv (𝓘(ℝ).prod J) g p v + g p * mvfderiv (𝓘(ℝ).prod J) f p v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v

omit [FiniteDimensional ℝ F] [T2Space N] in
private lemma mdifferentiableAt_cone_t_inner {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦
        tCoord q.ofWithMetric.1 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2)) p := by
  have hf1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1) p :=
    contMDiff_tCoord_cone.mdifferentiableAt (by simp)
  have hf2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2)) p :=
    ((TauCeti.Manifold.mdifferentiableAt_inner
      (hX'.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp))).comp
      p.ofWithMetric mdifferentiableAt_snd).comp
      p ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := ConeMetric Q)).mdifferentiableAt
        one_ne_zero)
  exact hf1.mul hf2

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_tCoord_cone_apply {Q : AlmostParacomplexMetricStructure J N}
    (p : ConeManifold Q) (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J) (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1) p v =
      (toCone v).1 := by
  change mvfderiv (𝓘(ℝ).prod J) ((tCoord ∘ Prod.fst) ∘ TauCeti.WithMetric.ofWithMetric) p v = _
  have h1 := TauCeti.mvfderiv_comp_fst_apply (I := 𝓘(ℝ)) (J := J) tCoord p.ofWithMetric
    (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
  have h2 := mvfderiv_tCoord_apply p.ofWithMetric.1
    ((mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v).1)
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  exact (h1.trans h2).trans (congrArg (toRealTan ∘ Prod.fst)
    (TauCeti.Manifold.tangentSpaceProdEquiv_apply p.ofWithMetric _).symm)

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_inv_tCoord_cone_apply {Q : AlmostParacomplexMetricStructure J N}
    (p : ConeManifold Q) (v : TangentSpace (𝓘(ℝ).prod J) p) :
    mvfderiv (𝓘(ℝ).prod J) (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) p v =
      -(1 / tCoord p.ofWithMetric.1 ^ 2) * (toCone v).1 := by
  have ht : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1) p :=
    contMDiff_tCoord_cone.mdifferentiableAt (by simp)
  have hne : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  have hinv := (ht.hasMFDerivAt.inv hne).mfderiv
  have hfun : (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) =
      (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1)⁻¹ :=
    funext fun q ↦ one_div _
  rw [hfun]
  have hval := DFunLike.congr_fun hinv v
  change mvfderiv (𝓘(ℝ).prod J) (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1)⁻¹ p v =
    -(tCoord p.ofWithMetric.1 ^ 2)⁻¹ *
      mvfderiv (𝓘(ℝ).prod J) (fun q : ConeManifold Q ↦ tCoord q.ofWithMetric.1) p v at hval
  rw [hval, mvfderiv_tCoord_cone_apply]
  ring

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_t_inner_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' Z' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : ConeManifold Q ↦
          tCoord q.ofWithMetric.1 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2))
        p (coneHorLift Z' p) =
      tCoord p.ofWithMetric.1 *
        mvfderiv J (fun y : N ↦ inner ℝ (X' y) (Y' y)) p.ofWithMetric.2 (Z' p.ofWithMetric.2) := by
  let g : RPos × N → ℝ := fun q ↦ tCoord q.1 * inner ℝ (X' q.2) (Y' q.2)
  change mvfderiv (𝓘(ℝ).prod J) (g ∘ TauCeti.WithMetric.ofWithMetric) p (coneHorLift Z' p) = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (coneHorLift (Q := Q) Z' p) =
      TauCeti.Manifold.prodVectorField (0 : Π t : RPos, TangentSpace 𝓘(ℝ) t) Z'
        p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := congrArg Prod.fst (toCone_coneHorLift (Q := Q) Z' p)
      rw [toCone_def] at h1
      dsimp only at h1
      rw [toRealTan_def] at h1
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
        (h1.trans (map_zero _).symm)
    · have h2 := congrArg Prod.snd (toCone_coneHorLift (Q := Q) Z' p)
      rw [toCone_def] at h2
      dsimp only at h2
      exact h2
  rw [hv]
  have ht : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) tCoord p.ofWithMetric.1 :=
    contMDiff_tCoord.mdifferentiableAt (by simp)
  have hXY : MDifferentiableAt J 𝓘(ℝ) (fun y : N ↦ inner ℝ (X' y) (Y' y)) p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hX'.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp))
  rw [TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J) ht hXY]
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, map_zero]
  ring

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_t_inner_coneXi {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : ConeManifold Q ↦
          tCoord q.ofWithMetric.1 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2))
        p (coneXi p) =
      inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) := by
  let g : RPos × N → ℝ := fun q ↦ tCoord q.1 * inner ℝ (X' q.2) (Y' q.2)
  change mvfderiv (𝓘(ℝ).prod J) (g ∘ TauCeti.WithMetric.ofWithMetric) p (coneXi p) = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (coneXi (Q := Q) p) =
      TauCeti.Manifold.prodVectorField ddtField (0 : Π y : N, TangentSpace J y)
        p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := congrArg Prod.fst (toCone_coneXi (Q := Q) p)
      rw [toCone_def] at h1
      dsimp only at h1
      rw [ddtField_def]
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
      rw [← toRealTan_def, ← toRealTan_def, toRealTan_ofRealTan]
      exact h1
    · have h2 := congrArg Prod.snd (toCone_coneXi (Q := Q) p)
      rw [toCone_def] at h2
      dsimp only at h2
      exact h2
  rw [hv]
  have ht : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) tCoord p.ofWithMetric.1 :=
    contMDiff_tCoord.mdifferentiableAt (by simp)
  have hXY : MDifferentiableAt J 𝓘(ℝ) (fun y : N ↦ inner ℝ (X' y) (Y' y)) p.ofWithMetric.2 :=
    TauCeti.Manifold.mdifferentiableAt_inner
      (hX'.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp))
  rw [TauCeti.mvfderiv_comp_fst_mul_comp_snd_apply (I := 𝓘(ℝ)) (J := J) ht hXY]
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, map_zero, mvfderiv_tCoord_apply, ddtField_def, toRealTan_ofRealTan]
  ring

/-! ### Curvature Tensor Formulas (`\eqref{C-Rxyz}`, `\eqref{C-Rxyzw}`) -/

omit [T2Space N] in
private theorem contMDiff_leviCivita_apply {X Y : Π y : N, TangentSpace J y}
    (hX : ContMDiff J J.tangent ∞ (T% X)) (hY : ContMDiff J J.tangent ∞ (T% Y)) :
    ContMDiff J J.tangent ∞ (T% (fun y : N ↦ leviCivitaConnection J N Y y (X y))) :=
  fun y ↦ (((TauCeti.contMDiff_hom_bundle_iff (fun z : N ↦ leviCivitaConnection J N Y z)).1
    (contMDiffOn_univ.mp ((ContMDiffCovariantDerivative.contMDiff
      (cov := leviCivitaConnection J N) (k := ∞)).contMDiff
      (by simpa using hY.contMDiffOn)))) (X y)).comp y (hX y)

/-- Formula `\eqref{C-Rxyz}` (eq. 1):
`R(x', y') z' = (1/t²)(k' - 1) π₁(x', y') z'` on the cone over a 2D space-form. -/
theorem cone_curvature_hor_hor_hor (Q : AlmostParacomplexMetricStructure J N)
    {k' : N → ℝ} (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : ConeManifold Q) (u' v' w' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
        (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) =
      ((1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)) •
        pi1 p (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) := by
  obtain ⟨X', hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u'
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  obtain ⟨Z', hZ', hZ'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ w'
  have hU : coneHorLift (Q := Q) X' p = ofCone p (0, u') := by
    apply cone_ext_tan <;> simp [hX'p]
  have hV : coneHorLift (Q := Q) Y' p = ofCone p (0, v') := by
    apply cone_ext_tan <;> simp [hY'p]
  have hW : coneHorLift (Q := Q) Z' p = ofCone p (0, w') := by
    apply cone_ext_tan <;> simp [hZ'p]
  rw [← hU, ← hV, ← hW]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_apply p
    (contMDiff_coneHorLift hX') (contMDiff_coneHorLift hY') (contMDiff_coneHorLift hZ')
  rw [hcurv, CovariantDerivative.curvatureOperator_apply,
    mlieBracket_coneHorLift_coneHorLift hX' hY']
  -- Expand `∇_Y Z` and `∇_X Z` via `cone_leviCivita_hor_hor`
  let fYZ : ConeManifold Q → ℝ :=
    fun q ↦ tCoord q.ofWithMetric.1 * inner ℝ (Y' q.ofWithMetric.2) (Z' q.ofWithMetric.2)
  let fXZ : ConeManifold Q → ℝ :=
    fun q ↦ tCoord q.ofWithMetric.1 * inner ℝ (X' q.ofWithMetric.2) (Z' q.ofWithMetric.2)
  have hfYZ_eq : ∀ q : ConeManifold Q,
      (1 / tCoord q.ofWithMetric.1) *
        inner ℝ (coneHorLift (Q := Q) Y' q) (coneHorLift (Q := Q) Z' q) = fYZ q := by
    intro q
    have ht : tCoord q.ofWithMetric.1 ≠ 0 := tCoord_ne_zero q.ofWithMetric.1
    simp only [coneManifold_inner, toCone_coneHorLift, zero_mul, zero_add, fYZ]
    field_simp [ht]
  have hfXZ_eq : ∀ q : ConeManifold Q,
      (1 / tCoord q.ofWithMetric.1) *
        inner ℝ (coneHorLift (Q := Q) X' q) (coneHorLift (Q := Q) Z' q) = fXZ q := by
    intro q
    have ht : tCoord q.ofWithMetric.1 ≠ 0 := tCoord_ne_zero q.ofWithMetric.1
    simp only [coneManifold_inner, toCone_coneHorLift, zero_mul, zero_add, fXZ]
    field_simp [ht]
  have hNablaYZ : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Z') q (coneHorLift Y' q)) =
      coneHorLift (fun y ↦ leviCivitaConnection J N Z' y (Y' y)) - fYZ • coneXi := by
    funext q
    rw [cone_leviCivita_hor_hor hY' hZ', hfYZ_eq]
    rfl
  have hNablaXZ : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Z') q (coneHorLift X' q)) =
      coneHorLift (fun y ↦ leviCivitaConnection J N Z' y (X' y)) - fXZ • coneXi := by
    funext q
    rw [cone_leviCivita_hor_hor hX' hZ', hfXZ_eq]
    rfl
  have hNabla'YZ : ContMDiff J J.tangent ∞ (T% (fun y ↦ leviCivitaConnection J N Z' y (Y' y))) :=
    contMDiff_leviCivita_apply hY' hZ'
  have hNabla'XZ : ContMDiff J J.tangent ∞ (T% (fun y ↦ leviCivitaConnection J N Z' y (X' y))) :=
    contMDiff_leviCivita_apply hX' hZ'
  have hbrXY : ContMDiff J J.tangent ∞ (T% (mlieBracket J X' Y')) :=
    VectorField.contMDiff_mlieBracket hX' hY'
  have hfYZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) fYZ p :=
    mdifferentiableAt_cone_t_inner hY' hZ' p
  have hfXZ_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) fXZ p :=
    mdifferentiableAt_cone_t_inner hX' hZ' p
  have hXi_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have hc := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).isCovariantDerivativeOnUniv
  rw [hNablaYZ, hNablaXZ,
    hc.sub ((contMDiff_coneHorLift hNabla'YZ).mdifferentiableAt (by simp))
      (hfYZ_md.smul_section hXi_md) (Set.mem_univ p),
    hc.sub ((contMDiff_coneHorLift hNabla'XZ).mdifferentiableAt (by simp))
      (hfXZ_md.smul_section hXi_md) (Set.mem_univ p),
    sub_apply, sub_apply,
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hfYZ_md hXi_md (coneHorLift X' p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hfXZ_md hXi_md (coneHorLift Y' p),
    cone_leviCivita_hor_hor hX' hNabla'YZ, cone_leviCivita_hor_hor hY' hNabla'XZ,
    cone_leviCivita_hor_hor hbrXY hZ', cone_leviCivita_hor_xi hX', cone_leviCivita_hor_xi hY',
    mvfderiv_t_inner_coneHorLift hY' hZ', mvfderiv_t_inner_coneHorLift hX' hZ']
  -- Metric compatibility and torsion-freeness on `N`
  have hmcN := isMetricCompatible_leviCivitaConnection (I := J) (M := N)
  have hdYZ := hmcN.mvfderiv_inner_eq X'
    (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hZ'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have hdXZ := hmcN.mvfderiv_inner_eq Y'
    (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hZ'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have htorsN := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
    (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  have hcurvN := (leviCivitaConnection J N).curvatureTensor_apply p.ofWithMetric.2 hX' hY' hZ'
  rw [CovariantDerivative.curvatureOperator_apply] at hcurvN
  have hsf := hk'.2 p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2)
    (Z' p.ofWithMetric.2)
  rw [hcurvN] at hsf
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  apply cone_ext_tan
  · -- `ξ`-component vanishes identically
    simp only [toCone_sub, toCone_add, toCone_smul, toCone_coneHorLift, toCone_coneXi,
      coneManifold_inner, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
      fYZ, fXZ]
    have hpi1_fst :
        (toCone (pi1 p (coneHorLift (Q := Q) X' p) (coneHorLift (Q := Q) Y' p)
          (coneHorLift (Q := Q) Z' p))).1 = 0 := by simp [pi1_def]
    dsimp only at hdYZ hdXZ
    have hbr_eq : mlieBracket J X' Y' p.ofWithMetric.2 =
        leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2) -
          leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2) :=
      htorsN.symm
    rw [hpi1_fst, hdYZ, hdXZ]
    field_simp [ht]
    rw [hbr_eq, inner_sub_left]
    ring
  · -- Horizontal component equals `(1/t²)(k' - 1) π₁(x', y') z'`
    simp only [toCone_sub, toCone_add, toCone_smul, toCone_coneHorLift, toCone_coneXi,
      coneManifold_inner, pi1_def, Prod.snd_sub, Prod.snd_add, Prod.smul_snd,
      zero_mul, zero_add, smul_zero, sub_zero, add_zero, fYZ, fXZ]
    have hhor_curv :
        leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (Y' y))
            p.ofWithMetric.2 (X' p.ofWithMetric.2) -
          leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (X' y))
            p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
          leviCivitaConnection J N Z' p.ofWithMetric.2 (mlieBracket J X' Y' p.ofWithMetric.2) =
        k' p.ofWithMetric.2 •
          (inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) • X' p.ofWithMetric.2 -
            inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) • Y' p.ofWithMetric.2) := hsf
    calc leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (Y' y))
            p.ofWithMetric.2 (X' p.ofWithMetric.2) -
          (tCoord p.ofWithMetric.1 * inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) •
            ((1 / tCoord p.ofWithMetric.1) • X' p.ofWithMetric.2) -
          (leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (X' y))
              p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
            (tCoord p.ofWithMetric.1 * inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) •
              ((1 / tCoord p.ofWithMetric.1) • Y' p.ofWithMetric.2)) -
          leviCivitaConnection J N Z' p.ofWithMetric.2 (mlieBracket J X' Y' p.ofWithMetric.2)
        = (leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (Y' y))
              p.ofWithMetric.2 (X' p.ofWithMetric.2) -
            leviCivitaConnection J N (fun y ↦ leviCivitaConnection J N Z' y (X' y))
              p.ofWithMetric.2 (Y' p.ofWithMetric.2) -
            leviCivitaConnection J N Z' p.ofWithMetric.2 (mlieBracket J X' Y' p.ofWithMetric.2)) -
          ((tCoord p.ofWithMetric.1 * (1 / tCoord p.ofWithMetric.1)) *
            inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) • X' p.ofWithMetric.2 +
          ((tCoord p.ofWithMetric.1 * (1 / tCoord p.ofWithMetric.1)) *
            inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) • Y' p.ofWithMetric.2 := by
          simp only [smul_smul]; module
      _ = ((1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)) •
            ((tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) •
              X' p.ofWithMetric.2 -
            (tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) •
              Y' p.ofWithMetric.2) := by
          rw [hhor_curv, mul_one_div_cancel ht, one_mul]
          simp only [smul_sub, smul_smul]
          have h1 : (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) *
              (tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) =
              k' p.ofWithMetric.2 * inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) -
              inner ℝ (Y' p.ofWithMetric.2) (Z' p.ofWithMetric.2) := by
            field_simp [ht]
          have h2 : (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) *
              (tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2)) =
              k' p.ofWithMetric.2 * inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) -
              inner ℝ (X' p.ofWithMetric.2) (Z' p.ofWithMetric.2) := by
            field_simp [ht]
          rw [h1, h2]
          module

/-- Formula `\eqref{C-Rxyz}` (eq. 2): `R(x', y') ξ = 0` on `𝒞(𝒩)`. -/
theorem cone_curvature_hor_hor_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (u' v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
      (ofCone p (0, u')) (ofCone p (0, v')) (coneXi p) = 0 := by
  obtain ⟨X', hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u'
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  have hU : coneHorLift (Q := Q) X' p = ofCone p (0, u') := by
    apply cone_ext_tan <;> simp [hX'p]
  have hV : coneHorLift (Q := Q) Y' p = ofCone p (0, v') := by
    apply cone_ext_tan <;> simp [hY'p]
  rw [← hU, ← hV]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_apply p
    (contMDiff_coneHorLift hX') (contMDiff_coneHorLift hY') (contMDiff_coneXi (Q := Q))
  rw [hcurv, CovariantDerivative.curvatureOperator_apply,
    mlieBracket_coneHorLift_coneHorLift hX' hY']
  have hNablaYxi : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) q (coneHorLift Y' q)) =
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) • coneHorLift Y' :=
    funext fun q ↦ cone_leviCivita_hor_xi hY' q
  have hNablaXxi : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) q (coneHorLift X' q)) =
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) • coneHorLift X' :=
    funext fun q ↦ cone_leviCivita_hor_xi hX' q
  have hinv_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) p :=
    contMDiff_inv_tCoord_cone.mdifferentiableAt (by simp)
  have hbrXY : ContMDiff J J.tangent ∞ (T% (mlieBracket J X' Y')) :=
    VectorField.contMDiff_mlieBracket hX' hY'
  have htorsN := (CovariantDerivative.torsion_eq_zero_iff (leviCivitaConnection J N)).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (I := J) (M := N)).torsion
    (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
  rw [hNablaYxi, hNablaXxi,
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hinv_md ((contMDiff_coneHorLift hY').mdifferentiableAt (by simp)) (coneHorLift X' p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hinv_md ((contMDiff_coneHorLift hX').mdifferentiableAt (by simp)) (coneHorLift Y' p),
    cone_leviCivita_hor_hor hX' hY', cone_leviCivita_hor_hor hY' hX',
    cone_leviCivita_hor_xi hbrXY, mvfderiv_inv_tCoord_cone_apply, mvfderiv_inv_tCoord_cone_apply,
    toCone_coneHorLift, toCone_coneHorLift]
  have hbr_eq : mlieBracket J X' Y' p.ofWithMetric.2 =
      leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2) -
        leviCivitaConnection J N X' p.ofWithMetric.2 (Y' p.ofWithMetric.2) :=
    htorsN.symm
  apply cone_ext_tan
  · simp [coneManifold_inner, real_inner_comm (Y' p.ofWithMetric.2) (X' p.ofWithMetric.2)]
  · simp only [toCone_sub, toCone_add, toCone_smul, toCone_zero, toCone_coneHorLift,
      toCone_coneXi, Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_zero, sub_zero, hbr_eq]
    module

/-- Formula `\eqref{C-Rxyz}` (eq. 3): `R(ξ, x') y' = 0` on `𝒞(𝒩)`. -/
theorem cone_curvature_xi_hor_hor (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (u' v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
      (coneXi p) (ofCone p (0, u')) (ofCone p (0, v')) = 0 := by
  obtain ⟨X', hX', hX'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u'
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  have hU : coneHorLift (Q := Q) X' p = ofCone p (0, u') := by
    apply cone_ext_tan <;> simp [hX'p]
  have hV : coneHorLift (Q := Q) Y' p = ofCone p (0, v') := by
    apply cone_ext_tan <;> simp [hY'p]
  rw [← hU, ← hV]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_apply p
    (contMDiff_coneXi (Q := Q)) (contMDiff_coneHorLift hX') (contMDiff_coneHorLift hY')
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, mlieBracket_coneXi_coneHorLift hX']
  let fXY : ConeManifold Q → ℝ :=
    fun q ↦ tCoord q.ofWithMetric.1 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2)
  have hfXY_eq : ∀ q : ConeManifold Q,
      (1 / tCoord q.ofWithMetric.1) *
        inner ℝ (coneHorLift (Q := Q) X' q) (coneHorLift (Q := Q) Y' q) = fXY q := by
    intro q
    have ht : tCoord q.ofWithMetric.1 ≠ 0 := tCoord_ne_zero q.ofWithMetric.1
    simp only [coneManifold_inner, toCone_coneHorLift, zero_mul, zero_add, fXY]
    field_simp [ht]
  have hNablaXY : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') q (coneHorLift X' q)) =
      coneHorLift (fun y ↦ leviCivitaConnection J N Y' y (X' y)) - fXY • coneXi := by
    funext q
    rw [cone_leviCivita_hor_hor hX' hY', hfXY_eq]
    rfl
  have hNablaXiY : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') q (coneXi q)) =
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) • coneHorLift Y' :=
    funext fun q ↦ cone_leviCivita_xi_hor hY' q
  have hNabla'XY : ContMDiff J J.tangent ∞ (T% (fun y ↦ leviCivitaConnection J N Y' y (X' y))) :=
    contMDiff_leviCivita_apply hX' hY'
  have hfXY_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) fXY p :=
    mdifferentiableAt_cone_t_inner hX' hY' p
  have hinv_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) p :=
    contMDiff_inv_tCoord_cone.mdifferentiableAt (by simp)
  have hXi_md : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have hc := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).isCovariantDerivativeOnUniv
  rw [hNablaXY, hNablaXiY,
    hc.sub ((contMDiff_coneHorLift hNabla'XY).mdifferentiableAt (by simp))
      (hfXY_md.smul_section hXi_md) (Set.mem_univ p),
    sub_apply,
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hfXY_md hXi_md (coneXi p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hinv_md ((contMDiff_coneHorLift hY').mdifferentiableAt (by simp)) (coneHorLift X' p),
    cone_leviCivita_xi_hor hNabla'XY, cone_leviCivita_xi_xi, cone_leviCivita_hor_hor hX' hY',
    mvfderiv_t_inner_coneXi hX' hY', mvfderiv_inv_tCoord_cone_apply, toCone_coneHorLift,
    hfXY_eq]
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  apply cone_ext_tan
  · simp only [toCone_sub, toCone_add, toCone_smul, toCone_zero, toCone_coneHorLift,
      toCone_coneXi, map_zero, Prod.fst_sub, Prod.fst_add, Prod.smul_fst,
      smul_eq_mul, mul_zero, sub_zero]
    dsimp only [fXY]
    field_simp [ht]
    ring
  · simp only [toCone_sub, toCone_smul, toCone_zero, toCone_coneHorLift,
      toCone_coneXi, map_zero, Prod.snd_sub, Prod.smul_snd,
      mul_zero, zero_smul, smul_zero, sub_zero, zero_add, add_zero]
    exact sub_self _

/-- Formula `\eqref{C-Rxyz}` (eq. 4): `R(x', ξ) y' = 0` on `𝒞(𝒩)`. -/
theorem cone_curvature_hor_xi_hor (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (u' v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
      (ofCone p (0, u')) (coneXi p) (ofCone p (0, v')) = 0 := by
  rw [(leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_antisymm,
    LinearMap.neg_apply, cone_curvature_xi_hor_hor, neg_zero]

/-- Formula `\eqref{C-Rxyz}` (eq. 5): `R(ξ, y') ξ = 0` on `𝒞(𝒩)`. -/
theorem cone_curvature_xi_hor_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (v' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
      (coneXi p) (ofCone p (0, v')) (coneXi p) = 0 := by
  obtain ⟨Y', hY', hY'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ v'
  have hV : coneHorLift (Q := Q) Y' p = ofCone p (0, v') := by
    apply cone_ext_tan <;> simp [hY'p]
  rw [← hV]
  have hcurv := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_apply p
    (contMDiff_coneXi (Q := Q)) (contMDiff_coneHorLift hY') (contMDiff_coneXi (Q := Q))
  rw [hcurv, CovariantDerivative.curvatureOperator_apply, mlieBracket_coneXi_coneHorLift hY']
  have hNablaYxi : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) q (coneHorLift Y' q)) =
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) • coneHorLift Y' :=
    funext fun q ↦ cone_leviCivita_hor_xi hY' q
  have hNablaXiXi : (fun q : ConeManifold Q ↦
      leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) q (coneXi q)) = 0 :=
    funext fun q ↦ cone_leviCivita_xi_xi q
  have hinv_md : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : ConeManifold Q ↦ 1 / tCoord q.ofWithMetric.1) p :=
    contMDiff_inv_tCoord_cone.mdifferentiableAt (by simp)
  rw [hNablaYxi, hNablaXiXi,
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).covariantDerivative_smul_section_apply
      hinv_md ((contMDiff_coneHorLift hY').mdifferentiableAt (by simp)) (coneXi p),
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).isCovariantDerivativeOnUniv.zero
      (Set.mem_univ p),
    zero_apply, map_zero, cone_leviCivita_xi_hor hY', mvfderiv_inv_tCoord_cone_apply,
    toCone_coneXi, smul_smul, ← add_smul]
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  have hzero : 1 / tCoord p.ofWithMetric.1 * (1 / tCoord p.ofWithMetric.1) +
      -(1 / tCoord p.ofWithMetric.1 ^ 2) * 1 = 0 := by field_simp [ht]; ring
  rw [hzero, zero_smul]
  simp

/-- Formula `\eqref{C-Rxyz}` (eq. 6): `R(x', ξ) ξ = 0` on `𝒞(𝒩)`. -/
theorem cone_curvature_hor_xi_xi (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (u' : TangentSpace J p.ofWithMetric.2) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
      (ofCone p (0, u')) (coneXi p) (coneXi p) = 0 := by
  rw [(leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_antisymm,
    LinearMap.neg_apply, cone_curvature_xi_hor_xi, neg_zero]

/-- Formula `\eqref{C-Rxyzw}`: `(0, 4)`-curvature tensor identities on `𝒞(𝒩)` over a
2-dimensional paracomplex space-form `(𝒩, P, h)` of sectional curvature `k'`. -/
theorem cone_riemannCurvatureTensor_eq (Q : AlmostParacomplexMetricStructure J N)
    {k' : N → ℝ} (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : ConeManifold Q) (u' v' w' z' : TangentSpace J p.ofWithMetric.2) :
    let R4 := (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
    R4 (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) (ofCone p (0, z')) =
      (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) *
        pi1Bilin p (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) (ofCone p (0, z')) ∧
    R4 (coneXi p) (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) = 0 ∧
    R4 (ofCone p (0, u')) (coneXi p) (ofCone p (0, v')) (ofCone p (0, w')) = 0 ∧
    R4 (ofCone p (0, u')) (ofCone p (0, v')) (coneXi p) (ofCone p (0, w')) = 0 ∧
    R4 (ofCone p (0, u')) (ofCone p (0, v')) (ofCone p (0, w')) (coneXi p) = 0 ∧
    R4 (ofCone p (0, v')) (coneXi p) (coneXi p) (ofCone p (0, w')) = 0 ∧
    R4 (coneXi p) (ofCone p (0, v')) (ofCone p (0, w')) (coneXi p) = 0 := by
  dsimp only
  have hmc := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := ConeManifold Q)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_hor_hor_hor Q hk',
      real_inner_smul_left, pi1Bilin_def]
  · simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_xi_hor_hor Q]
  · simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_hor_xi_hor Q]
  · simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_hor_hor_xi Q]
  · rw [hmc.riemannCurvatureTensor_antisymm_last
      (cov := leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q))]
    simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_hor_hor_xi Q]
  · simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_hor_xi_xi Q]
  · rw [hmc.riemannCurvatureTensor_antisymm_last
      (cov := leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q))]
    simp [CovariantDerivative.riemannCurvatureTensor_apply, cone_curvature_xi_hor_xi Q]

/-! ### Adapted `φ`-Basis Components (`\eqref{C-Rijkl}`), Theorem 2.3, and Theorem 2.4 -/

/-- Formula `\eqref{C-Rijkl}`: the basic curvature components `R_{ijkℓ} = R(e_i, e_j, e_k, e_ℓ)`
in any adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒞(𝒩)` are determined by
`R_{1212} = -(1/t²)(k' - 1)` and the symmetries of `R`. -/
theorem cone_riemannCurvatureTensor_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    {k' : N → ℝ} (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) (i j l m : Fin 3) :
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
        (B.e i) (B.e j) (B.e l) (B.e m) =
      if (i, j, l, m) = (1, 2, 1, 2) ∨ (i, j, l, m) = (2, 1, 2, 1) then
        -(1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
      else if (i, j, l, m) = (1, 2, 2, 1) ∨ (i, j, l, m) = (2, 1, 1, 2) then
        (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
      else 0 := by
  have hBe0 : B.e 0 = coneXi p := B.e0_eq_ξ.trans (coneApapR_ξ Q p)
  have hη1 : (toCone (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [coneApapR_η] at h
  have hη2 : (toCone (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [coneApapR_η] at h
  have hB_hor : ∀ a : Fin 3, a ≠ 0 →
      B.e a = ofCone p (0, (toCone (B.e a)).2) := by
    intro a ha
    apply cone_ext_tan
    · fin_cases a
      · exact absurd rfl ha
      · exact hη1.trans (congrArg Prod.fst (toCone_ofCone p (0, (toCone (B.e 1)).2))).symm
      · exact hη2.trans (congrArg Prod.fst (toCone_ofCone p (0, (toCone (B.e 2)).2))).symm
    · exact (congrArg Prod.snd (toCone_ofCone p (0, (toCone (B.e a)).2))).symm
  have hR := cone_riemannCurvatureTensor_eq Q hk' p
  by_cases hhor : i ≠ 0 ∧ j ≠ 0 ∧ l ≠ 0 ∧ m ≠ 0
  · rw [hB_hor i hhor.1, hB_hor j hhor.2.1, hB_hor l hhor.2.2.1, hB_hor m hhor.2.2.2,
      (hR _ _ _ _).1, pi1Bilin_apply,
      ← hB_hor i hhor.1, ← hB_hor j hhor.2.1, ← hB_hor l hhor.2.2.1, ← hB_hor m hhor.2.2.2]
    have h12 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
    have h21 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m
    all_goals
      first
      | exact absurd rfl hhor.1
      | exact absurd rfl hhor.2.1
      | exact absurd rfl hhor.2.2.1
      | exact absurd rfl hhor.2.2.2
      | (simp only [Prod.mk.injEq, Fin.mk_one, Fin.reduceFinMk,
           Fin.reduceEq, and_false, or_self, ↓reduceIte,
           and_true, true_or, or_true, B.inner_self, h12, h21]
         ring)
  · have hif : (if (i, j, l, m) = (1, 2, 1, 2) ∨ (i, j, l, m) = (2, 1, 2, 1) then
        -(1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
      else if (i, j, l, m) = (1, 2, 2, 1) ∨ (i, j, l, m) = (2, 1, 1, 2) then
        (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
      else 0) = 0 := by
      split_ifs with h1 h2
      · exfalso; apply hhor
        rcases h1 with h1 | h1 <;> simp only [Prod.mk.injEq] at h1 <;>
          rcases h1 with ⟨rfl, rfl, rfl, rfl⟩ <;> decide
      · exfalso; apply hhor
        rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2 <;>
          rcases h2 with ⟨rfl, rfl, rfl, rfl⟩ <;> decide
      · rfl
    rw [hif]
    have hSelfL : ∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
        (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
          u u v w = 0 := fun u v w ↦ by
      simp [CovariantDerivative.riemannCurvatureTensor_apply,
        (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor_self]
    have hSelfR : ∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
        (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
          u v w w = 0 := fun u v w ↦ by
      have hmc := isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ).prod J) (M := ConeManifold Q)
      linarith [hmc.riemannCurvatureTensor_antisymm_last
        (cov := leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)) p u v w w]
    simp only [CovariantDerivative.riemannCurvatureTensor_apply] at hSelfL hSelfR ⊢
    by_cases hi : i = 0
    · subst hi; rw [hBe0]
      by_cases hj : j = 0
      · subst hj; rw [hBe0]; exact hSelfL _ _ _
      · rw [hB_hor j hj]
        by_cases hl : l = 0
        · subst hl; rw [hBe0]
          exact (congrArg (fun v ↦ inner ℝ v (B.e m))
            (cone_curvature_xi_hor_xi Q p (toCone (B.e j)).2)).trans (inner_zero_left _)
        · rw [hB_hor l hl]
          exact (congrArg (fun v ↦ inner ℝ v (B.e m))
            (cone_curvature_xi_hor_hor Q p (toCone (B.e j)).2 (toCone (B.e l)).2)).trans
            (inner_zero_left _)
    · rw [hB_hor i hi]
      by_cases hj : j = 0
      · subst hj; rw [hBe0]
        by_cases hl : l = 0
        · subst hl; rw [hBe0]
          exact (congrArg (fun v ↦ inner ℝ v (B.e m))
            (cone_curvature_hor_xi_xi Q p (toCone (B.e i)).2)).trans (inner_zero_left _)
        · rw [hB_hor l hl]
          exact (congrArg (fun v ↦ inner ℝ v (B.e m))
            (cone_curvature_hor_xi_hor Q p (toCone (B.e i)).2 (toCone (B.e l)).2)).trans
            (inner_zero_left _)
      · rw [hB_hor j hj]
        by_cases hl : l = 0
        · subst hl; rw [hBe0]
          exact (congrArg (fun v ↦ inner ℝ v (B.e m))
            (cone_curvature_hor_hor_xi Q p (toCone (B.e i)).2 (toCone (B.e j)).2)).trans
            (inner_zero_left _)
        · rw [hB_hor l hl]
          have hm : m = 0 := by
            by_contra hm; exact hhor ⟨hi, hj, hl, hm⟩
          subst hm; rw [hBe0, ← CovariantDerivative.riemannCurvatureTensor_apply]
          exact (hR (toCone (B.e i)).2 (toCone (B.e j)).2 (toCone (B.e l)).2
            (toCone (B.e l)).2).2.2.2.2.1

/-- **Theorem 2.3**: The 3-dimensional apapR cone `(𝒞(𝒩), φ, ξ, η, g)` over a 2-dimensional
paracomplex space-form `(𝒩, P, h)` of sectional curvature `k'` is flat if and only if
`k' = 1` everywhere. -/
theorem cone_isFlat_iff (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k') :
    (∀ (p : ConeManifold Q) (u v w : TangentSpace (𝓘(ℝ).prod J) p),
      (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p u v w = 0) ↔
    ∀ y : N, k' y = 1 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  constructor
  · intro hflat y
    let t₀ : RPos := ⟨1, zero_lt_one⟩
    let p : ConeManifold Q := TauCeti.WithMetric.toWithMetric (ConeMetric Q) (t₀, y)
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 y
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hR0 : (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
        (B.e 1) (B.e 2) (B.e 1) (B.e 2) = 0 := by
      rw [CovariantDerivative.riemannCurvatureTensor_apply, hflat, inner_zero_left]
    rw [cone_riemannCurvatureTensor_phiBasis Q hk' p B 1 2 1 2] at hR0
    simp only [true_or, ↓reduceIte, tCoord_def] at hR0
    norm_num at hR0
    linarith
  · intro hk1 p u v w
    have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    let ob := B.toOrthonormalBasis hdim3
    have hcurv0 : ∀ a b c : Fin 3,
        (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).curvatureTensor p
          (B.e a) (B.e b) (B.e c) = 0 := by
      intro a b c
      refine ext_inner_right ℝ fun z ↦ ?_
      rw [← ob.sum_repr' z, inner_sum, inner_zero_left]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [inner_smul_right]
      simp only [ob, PhiBasis3.toOrthonormalBasis_apply]
      have hd : (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).riemannCurvatureTensor p
          (B.e a) (B.e b) (B.e c) (B.e d) = 0 := by
        rw [cone_riemannCurvatureTensor_phiBasis Q hk' p B a b c d, hk1 p.ofWithMetric.2]
        simp
      rw [CovariantDerivative.riemannCurvatureTensor_apply] at hd
      rw [hd, mul_zero]
    rw [← ob.sum_repr' u, ← ob.sum_repr' v, ← ob.sum_repr' w]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      ob, PhiBasis3.toOrthonormalBasis_apply, hcurv0, smul_zero, Finset.sum_const_zero]

/-- Formula `\eqref{C-kij}`: the basic sectional curvatures `k_{ij} = k(e_i, e_j)` in any
adapted `φ`-basis `{e₀, e₁, e₂}` on `𝒞(𝒩)` satisfy
`k_{12} = (1/t²)(k' - 1)` and `k_{01} = k_{02} = 0`. -/
theorem cone_sectionalCurv_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    {k' : N → ℝ} (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) :
    sectionalCurv p (B.e 1) (B.e 2) =
      (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) ∧
    sectionalCurv p (B.e 0) (B.e 1) = 0 ∧
    sectionalCurv p (B.e 0) (B.e 2) = 0 := by
  simp only [sectionalCurv_def, cone_riemannCurvatureTensor_phiBasis Q hk' p B,
    pi1Bilin_apply, B.inner_self, B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
    B.inner_ne (by decide : (2 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 1),
    B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
    B.inner_ne (by decide : (2 : Fin 3) ≠ 0)]
  norm_num

/-- Formula `\eqref{C-rhotau}`: the Ricci components `ρ_{jk}`, `$*$`-Ricci components `ρ^*_{jk}`,
scalar curvature `τ`, and `$*$`-scalar curvature `τ^*` in any adapted `φ`-basis `{e₀, e₁, e₂}`
on `𝒞(𝒩)` satisfy
`ρ_{11} = ρ_{22} = -ρ^*_{12} = -ρ^*_{21} = (1/2) τ = (1/t²)(k' - 1)` and `τ^* = 0`. -/
theorem cone_ricci_starRicci_scalar (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k')
    (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) :
    let c := (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
    (∀ j l : Fin 3, ricci p (B.e j) (B.e l) =
      if (j, l) = (1, 1) ∨ (j, l) = (2, 2) then c else 0) ∧
    (∀ j l : Fin 3, starRicci (coneApapR Q) p (B.e j) (B.e l) =
      if (j, l) = (1, 2) ∨ (j, l) = (2, 1) then -c else 0) ∧
    scalarCurv (I := 𝓘(ℝ).prod J) p = 2 * c ∧
    starScalarCurv (coneApapR Q) p = 0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  let ob := B.toOrthonormalBasis hdim3
  dsimp only
  have hric : ∀ j l : Fin 3, ricci p (B.e j) (B.e l) =
      if (j, l) = (1, 1) ∨ (j, l) = (2, 2) then
        (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1)
      else 0 := by
    intro j l
    rw [ricci_def,
      (leviCivitaConnection (𝓘(ℝ).prod J)
        (ConeManifold Q)).ricciTensor_eq_sum_riemannCurvatureTensor p ob,
      Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply,
      cone_riemannCurvatureTensor_phiBasis Q hk' p B]
    fin_cases j <;> fin_cases l <;> norm_num
  have hsric : ∀ j l : Fin 3, starRicci (coneApapR Q) p (B.e j) (B.e l) =
      if (j, l) = (1, 2) ∨ (j, l) = (2, 1) then
        -((1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1))
      else 0 := by
    intro j l
    rw [starRicci_eq_sum_of_orthonormalBasis (coneApapR Q) p ob, Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, B.φ_e0, B.φ_e1, B.φ_e2, map_zero,
      cone_riemannCurvatureTensor_phiBasis Q hk' p B]
    fin_cases j <;> fin_cases l <;> norm_num
  refine ⟨hric, hsric, ?_, ?_⟩
  · rw [scalarCurv_def,
      (leviCivitaConnection (𝓘(ℝ).prod J)
        (ConeManifold Q)).scalarCurvature_eq_sum_riemannCurvatureTensor p ob,
      Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, Fin.sum_univ_three,
      cone_riemannCurvatureTensor_phiBasis Q hk' p B]
    norm_num
    ring
  · rw [starScalarCurv_eq_sum_of_orthonormalBasis (coneApapR Q) p ob, Fin.sum_univ_three]
    simp only [ob, PhiBasis3.toOrthonormalBasis_apply, hsric]
    norm_num

/-- **Theorem 2.4**: The cone `(𝒞(𝒩), φ, ξ, η, g)` over a 2-dimensional paracomplex space-form
`(𝒩, P, h)` of sectional curvature `k'` has the properties:
1. its sectional curvatures of `ξ`-sections vanish;
2. it is `$*$`-scalar flat (`τ^* = 0`);
3. `τ < 0` if and only if `k' < 1`;
4. `τ > 0` if and only if `k' > 1`. -/
theorem cone_curvature_properties (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] {k' : N → ℝ}
    (hk' : AlmostParacomplexMetricStructure.IsSpaceForm2D J N k') :
    (∀ (p : ConeManifold Q) (u : TangentSpace (𝓘(ℝ).prod J) p),
      u ≠ 0 → inner ℝ (coneXi p) u = 0 → sectionalCurv p (coneXi p) u = 0) ∧
    (∀ p : ConeManifold Q, starScalarCurv (coneApapR Q) p = 0) ∧
    (∀ p : ConeManifold Q, scalarCurv (I := 𝓘(ℝ).prod J) p < 0 ↔ k' p.ofWithMetric.2 < 1) ∧
    (∀ p : ConeManifold Q, 0 < scalarCurv (I := 𝓘(ℝ).prod J) p ↔ 1 < k' p.ofWithMetric.2) := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p u _hu hξu
    have hu1 : (toCone u).1 = 0 := by
      simpa [coneManifold_inner] using hξu
    have hu_eq : u = ofCone p (0, (toCone u).2) := by
      apply cone_ext_tan <;> simp [hu1]
    rw [sectionalCurv_def, CovariantDerivative.riemannCurvatureTensor_apply, hu_eq,
      cone_curvature_xi_hor_hor, inner_zero_left, zero_div]
  · intro p
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    exact (cone_ricci_starRicci_scalar Q hk' p B).2.2.2
  · intro p
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    rw [(cone_ricci_starRicci_scalar Q hk' p B).2.2.1]
    have hpos : 0 < 2 * (1 / tCoord p.ofWithMetric.1 ^ 2) := by
      have ht : 0 < tCoord p.ofWithMetric.1 := tCoord_pos p.ofWithMetric.1
      positivity
    constructor
    · intro htau
      have hmul : 2 * (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) < 0 := by
        linarith
      have hneg := neg_of_mul_neg_right hmul hpos.le
      linarith
    · intro hk1
      have hsub : k' p.ofWithMetric.2 - 1 < 0 := by linarith
      have hmul := mul_neg_of_pos_of_neg hpos hsub
      linarith
  · intro p
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 p.ofWithMetric.2
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    rw [(cone_ricci_starRicci_scalar Q hk' p B).2.2.1]
    have hpos : 0 < 2 * (1 / tCoord p.ofWithMetric.1 ^ 2) := by
      have ht : 0 < tCoord p.ofWithMetric.1 := tCoord_pos p.ofWithMetric.1
      positivity
    constructor
    · intro htau
      have hmul : 0 < 2 * (1 / tCoord p.ofWithMetric.1 ^ 2) * (k' p.ofWithMetric.2 - 1) := by
        linarith
      have hpos' := pos_of_mul_pos_right hmul hpos.le
      linarith
    · intro hk1
      have hsub : 0 < k' p.ofWithMetric.2 - 1 := by linarith
      have hmul := mul_pos hpos hsub
      linarith

/-! ### Additional Cone Connection and `φ`-Basis Exports
(`\eqref{C-n-g}`, `\eqref{C-nnij}`, `\eqref{C-Fijk}`, `\eqref{ta-12}`, `\eqref{Fijk15}`) -/

/-- Formula `\eqref{C-n-g}`: metric inner-product identities for the Levi-Civita connection `∇`
on `𝒞(𝒩)`:
`g(∇_{x'} y', z') = t² h(∇'_{x'} y', z')`, `g(∇_ξ y', z') = t h(y', z')`,
`g(∇_{x'} y', ξ) = -t h(x', y')`, and `g(∇_{x'} ξ, z') = t h(x', z')`. -/
theorem cone_leviCivita_inner_eq {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) (z' : TangentSpace J p.ofWithMetric.2) :
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') p (coneHorLift X' p)) (ofCone p (0, z')) =
      tCoord p.ofWithMetric.1 ^ 2 *
        inner ℝ (leviCivitaConnection J N Y' p.ofWithMetric.2 (X' p.ofWithMetric.2)) z' ∧
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') p (coneXi p)) (ofCone p (0, z')) =
      tCoord p.ofWithMetric.1 * inner ℝ (Y' p.ofWithMetric.2) z' ∧
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') p (coneHorLift X' p)) (coneXi p) =
      -tCoord p.ofWithMetric.1 * inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) ∧
    inner ℝ (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) p (coneHorLift X' p)) (ofCone p (0, z')) =
      tCoord p.ofWithMetric.1 * inner ℝ (X' p.ofWithMetric.2) z' := by
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cone_leviCivita_hor_hor hX' hY' p, inner_sub_left, real_inner_smul_left]
    simp only [coneManifold_inner, toCone_coneHorLift, toCone_ofCone, toCone_coneXi,
      inner_zero_left, mul_zero, zero_add, sub_zero]
  · rw [cone_leviCivita_xi_hor hY' p, real_inner_smul_left, coneManifold_inner]
    simp only [toCone_coneHorLift, toCone_ofCone, zero_mul, zero_add]
    field_simp [ht]
  · rw [cone_leviCivita_hor_hor hX' hY' p, inner_sub_left, real_inner_smul_left]
    simp only [coneManifold_inner, toCone_coneHorLift, toCone_coneXi, inner_zero_right,
      mul_zero, zero_mul, one_mul, zero_add, add_zero, zero_sub]
    field_simp [ht]
  · rw [cone_leviCivita_hor_xi hX' p, real_inner_smul_left, coneManifold_inner]
    simp only [toCone_coneHorLift, toCone_ofCone, zero_mul, zero_add]
    field_simp [ht]

/-- Formula `\eqref{C-nnij}`: Levi-Civita connection identities on `𝒞(𝒩)` for the horizontal
lifts of a local smooth `h`-orthonormal `P`-frame `{E'₁, E'₂}` scaled at `t = tCoord p.1`:
`e₀ = ξ`, `e₁ = (1/t) E'₁`, `e₂ = (1/t) E'₂`:
- `∇_{e₁} e₁ = ∇'_{e₁} e₁ - (1/t) e₀` and `∇_{e₂} e₂ = ∇'_{e₂} e₂ - (1/t) e₀`,
- `∇_{e₁} e₂ = ∇'_{e₁} e₂` and `∇_{e₂} e₁ = ∇'_{e₂} e₁`,
- `∇_{e₀} e₁ = ∇_{e₁} e₀ = (1/t) e₁`, `∇_{e₀} e₂ = ∇_{e₂} e₀ = (1/t) e₂`, `∇_{e₀} e₀ = 0`. -/
theorem cone_leviCivita_phiBasis (Q : AlmostParacomplexMetricStructure J N)
    (p : ConeManifold Q) (E'₁ E'₂ : Π y : N, TangentSpace J y)
    (hE'₁ : ContMDiff J J.tangent ∞ (T% E'₁)) (hE'₂ : ContMDiff J J.tangent ∞ (T% E'₂))
    (hPe₁ : Q.P p.ofWithMetric.2 (E'₁ p.ofWithMetric.2) = E'₂ p.ofWithMetric.2)
    (hPe₂ : Q.P p.ofWithMetric.2 (E'₂ p.ofWithMetric.2) = E'₁ p.ofWithMetric.2)
    (he₁₁ : inner ℝ (E'₁ p.ofWithMetric.2) (E'₁ p.ofWithMetric.2) = 1)
    (he₂₂ : inner ℝ (E'₂ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2) = 1)
    (he₁₂ : inner ℝ (E'₁ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2) = 0) :
    let t := tCoord p.ofWithMetric.1
    let X₁ : Π y : N, TangentSpace J y := fun y ↦ (1 / t) • E'₁ y
    let X₂ : Π y : N, TangentSpace J y := fun y ↦ (1 / t) • E'₂ y
    let e₀ := coneXi (Q := Q)
    let e₁ := coneHorLift (Q := Q) X₁
    let e₂ := coneHorLift (Q := Q) X₂
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₁ p (e₁ p) =
      coneHorLift (fun y ↦ leviCivitaConnection J N X₁ y (X₁ y)) p - (1 / t) • e₀ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₂ p (e₁ p) =
      coneHorLift (fun y ↦ leviCivitaConnection J N X₂ y (X₁ y)) p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₀ p (e₁ p) = (1 / t) • e₁ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₁ p (e₂ p) =
      coneHorLift (fun y ↦ leviCivitaConnection J N X₁ y (X₂ y)) p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₂ p (e₂ p) =
      coneHorLift (fun y ↦ leviCivitaConnection J N X₂ y (X₂ y)) p - (1 / t) • e₀ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₀ p (e₂ p) = (1 / t) • e₂ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₁ p (e₀ p) = (1 / t) • e₁ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₂ p (e₀ p) = (1 / t) • e₂ p) ∧
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q) e₀ p (e₀ p) = 0) := by
  dsimp only
  let t := tCoord p.ofWithMetric.1
  let B := conePhiBasis p (E'₁ p.ofWithMetric.2) (E'₂ p.ofWithMetric.2)
    hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hX₁ : ContMDiff J J.tangent ∞ (T% (fun y : N ↦ (1 / t) • E'₁ y)) :=
    (contMDiff_const (c := 1 / t)).smul_section hE'₁
  have hX₂ : ContMDiff J J.tangent ∞ (T% (fun y : N ↦ (1 / t) • E'₂ y)) :=
    (contMDiff_const (c := 1 / t)).smul_section hE'₂
  have hBe1 : coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₁ y) p = B.e 1 := by
    apply cone_ext_tan
    · have h := B.η_e1
      rw [coneApapR_η, coneEta_apply] at h
      simp [h]
    · dsimp only [B]
      rw [toCone_coneHorLift, toCone_conePhiBasis_e1]
  have hBe2 : coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₂ y) p = B.e 2 := by
    apply cone_ext_tan
    · have h := B.η_e2
      rw [coneApapR_η, coneEta_apply] at h
      simp [h]
    · dsimp only [B]
      rw [toCone_coneHorLift, toCone_conePhiBasis_e2]
  have h11 : inner ℝ (coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₁ y) p)
      (coneHorLift (fun y : N ↦ (1 / t) • E'₁ y) p) = 1 := by
    rw [hBe1]; exact B.inner_self 1
  have h22 : inner ℝ (coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₂ y) p)
      (coneHorLift (fun y : N ↦ (1 / t) • E'₂ y) p) = 1 := by
    rw [hBe2]; exact B.inner_self 2
  have h12 : inner ℝ (coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₁ y) p)
      (coneHorLift (fun y : N ↦ (1 / t) • E'₂ y) p) = 0 := by
    rw [hBe1, hBe2]; exact B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
  have h21 : inner ℝ (coneHorLift (Q := Q) (fun y : N ↦ (1 / t) • E'₂ y) p)
      (coneHorLift (fun y : N ↦ (1 / t) • E'₁ y) p) = 0 := by
    rw [hBe2, hBe1]; exact B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cone_leviCivita_hor_hor hX₁ hX₁ p, h11, mul_one]
  · rw [cone_leviCivita_hor_hor hX₁ hX₂ p, h12, mul_zero, zero_smul, sub_zero]
  · exact cone_leviCivita_hor_xi hX₁ p
  · rw [cone_leviCivita_hor_hor hX₂ hX₁ p, h21, mul_zero, zero_smul, sub_zero]
  · rw [cone_leviCivita_hor_hor hX₂ hX₂ p, h22, mul_one]
  · exact cone_leviCivita_hor_xi hX₂ p
  · exact cone_leviCivita_xi_hor hX₁ p
  · exact cone_leviCivita_xi_hor hX₂ p
  · exact cone_leviCivita_xi_xi p

/-- Formulas `\eqref{C-Fijk}` and `\eqref{ta-12}`: in any adapted `φ`-basis `{e₀, e₁, e₂}` on
`𝒞(𝒩)`, the non-zero components of `F` are `F_{111} = -F_{122} = θ'(e₁)`,
`F_{222} = -F_{211} = θ'(e₂)`, `F_{120} = F_{102} = F_{210} = F_{201} = -1/t`, and the Lee form
components are `θ₀ = 0`, `θ₁ = -θ^*_2 = θ'(e₁)`, `θ₂ = -θ^*_1 = θ'(e₂)`, `θ^*_0 = -2/t`, and
`ω₀ = ω₁ = ω₂ = 0`. -/
theorem cone_fComp_and_leeForms (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) :
    let t := tCoord p.ofWithMetric.1
    (∀ i j k : Fin 3,
      fComp (coneApapR Q) B i j k =
        (if (i, j, k) = (1, 1, 1) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (1, 2, 2) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (2, 2, 2) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (2, 1, 1) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (1, 0, 2) ∨
            (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (2, 0, 1) then -(1 / t)
        else 0)) ∧
    leeFormTheta3 (coneApapR Q) p (B.e 0) = 0 ∧
    leeFormTheta3 (coneApapR Q) p (B.e 1) = Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2 ∧
    leeFormTheta3 (coneApapR Q) p (B.e 2) = Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2 ∧
    leeFormThetaStar3 (coneApapR Q) p (B.e 0) = -(2 / t) ∧
    leeFormThetaStar3 (coneApapR Q) p (B.e 1) =
      -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2 ∧
    leeFormThetaStar3 (coneApapR Q) p (B.e 2) =
      -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2 ∧
    leeFormOmega (coneApapR Q) p (B.e 0) = 0 ∧
    leeFormOmega (coneApapR Q) p (B.e 1) = 0 ∧
    leeFormOmega (coneApapR Q) p (B.e 2) = 0 := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  dsimp only
  have hf : ∀ i j k : Fin 3,
      fComp (coneApapR Q) B i j k =
        (if (i, j, k) = (1, 1, 1) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (1, 2, 2) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (2, 2, 2) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (2, 1, 1) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (1, 0, 2) ∨
            (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (2, 0, 1) then -(1 / tCoord p.ofWithMetric.1)
        else 0) := by
    let t := tCoord p.ofWithMetric.1
    have ht : t ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
    let u₁ : TangentSpace J p.ofWithMetric.2 := (toCone (B.e 1)).2
    let u₂ : TangentSpace J p.ofWithMetric.2 := (toCone (B.e 2)).2
    have hBe0 : B.e 0 = coneXi p := B.e0_eq_ξ.trans (coneApapR_ξ Q p)
    have hη1 : (toCone (B.e 1)).1 = 0 := by have h := B.η_e1; rwa [coneApapR_η] at h
    have hη2 : (toCone (B.e 2)).1 = 0 := by have h := B.η_e2; rwa [coneApapR_η] at h
    have hBe1 : B.e 1 = ofCone p (0, u₁) :=
      cone_ext_tan (hη1.trans (congrArg Prod.fst (toCone_ofCone p (0, u₁))).symm)
        (congrArg Prod.snd (toCone_ofCone p (0, u₁))).symm
    have hBe2 : B.e 2 = ofCone p (0, u₂) :=
      cone_ext_tan (hη2.trans (congrArg Prod.fst (toCone_ofCone p (0, u₂))).symm)
        (congrArg Prod.snd (toCone_ofCone p (0, u₂))).symm
    have hPu₁ : Q.P p.ofWithMetric.2 u₁ = u₂ := by
      have h1 := congrArg (fun v ↦ (toCone v).2) B.φ_e1
      rw [coneApapR_φ] at h1; simpa [u₁, u₂] using h1
    have hPu₂ : Q.P p.ofWithMetric.2 u₂ = u₁ := by
      have h2 := congrArg (fun v ↦ (toCone v).2) B.φ_e2
      rw [coneApapR_φ] at h2; simpa [u₁, u₂] using h2
    have hu₁₁ : inner ℝ u₁ u₁ = 1 / t ^ 2 := by
      have hg := B.inner_self 1
      rw [coneManifold_inner, hη1] at hg; simp only [zero_mul, zero_add] at hg
      exact eq_div_of_mul_eq (pow_ne_zero 2 ht) (by simpa [t, u₁, mul_comm] using hg)
    have hu₂₂ : inner ℝ u₂ u₂ = 1 / t ^ 2 := by
      have hg := B.inner_self 2
      rw [coneManifold_inner, hη2] at hg; simp only [zero_mul, zero_add] at hg
      exact eq_div_of_mul_eq (pow_ne_zero 2 ht) (by simpa [t, u₂, mul_comm] using hg)
    have hu₁₂ : inner ℝ u₁ u₂ = 0 := by
      have hg := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
      rw [coneManifold_inner, hη1, hη2] at hg
      simp only [zero_mul, zero_add, mul_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hg
      exact hg.resolve_left ht
    have hu₂₁ : inner ℝ u₂ u₁ = 0 := by rw [real_inner_comm]; exact hu₁₂
    have hW1 := Q.tensorF_eq_W1_of_dim_two hdim2 p.ofWithMetric.2
    obtain ⟨X₁, hX₁, hX₁p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₁
    obtain ⟨X₂, hX₂, hX₂p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₂
    have hLift1 : coneHorLift X₁ p = B.e 1 := by
      rw [hBe1]; apply cone_ext_tan <;> simp [hX₁p]
    have hLift2 : coneHorLift X₂ p = B.e 2 := by
      rw [hBe2]; apply cone_ext_tan <;> simp [hX₂p]
    have hL1 : coneHorLift X₁ p = ofCone p (0, u₁) := hLift1.trans hBe1
    have hL2 : coneHorLift X₂ p = ofCone p (0, u₂) := hLift2.trans hBe2
    have c11 := cone_tensorF_components hX₁ hX₁ p
    have c12 := cone_tensorF_components hX₁ hX₂ p
    have c21 := cone_tensorF_components hX₂ hX₁ p
    have c22 := cone_tensorF_components hX₂ hX₂ p
    have h001 : fComp (coneApapR Q) B 0 0 1 = 0 := by
      rw [fComp_def, hBe0, ← hLift1, tensorFPt_eq_tensorF _ _ (contMDiff_coneXi (Q := Q)) p,
        hL1]
      exact (c11 u₁).2.2.2.2.1
    have h002 : fComp (coneApapR Q) B 0 0 2 = 0 := by
      rw [fComp_def, hBe0, ← hLift2, tensorFPt_eq_tensorF _ _ (contMDiff_coneXi (Q := Q)) p,
        hL2]
      exact (c11 u₂).2.2.2.2.1
    have h010 : fComp (coneApapR Q) B 0 1 0 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 0) (B.e 1) (B.e 0)).trans h001
    have h020 : fComp (coneApapR Q) B 0 2 0 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 0) (B.e 2) (B.e 0)).trans h002
    have h011 : fComp (coneApapR Q) B 0 1 1 = 0 := by
      rw [fComp_def, hBe0, ← hLift1,
        tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₁) p, hL1]
      exact (c11 u₁).2.2.2.1
    have h022 : fComp (coneApapR Q) B 0 2 2 = 0 := by
      rw [fComp_022_eq_neg_011, h011, neg_zero]
    have h021 : fComp (coneApapR Q) B 0 2 1 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 0) (B.e 2) (B.e 1)).trans (fComp_012_eq_zero _ B)
    have h110 : fComp (coneApapR Q) B 1 1 0 = 0 := by
      rw [fComp_def, hBe0, ← hLift1,
        tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₁) p,
        (c11 0).2.1, hLift1, ← coneApapR_φ, B.φ_e1, B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    have h101 : fComp (coneApapR Q) B 1 0 1 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 1) (B.e 0) (B.e 1)).trans h110
    have h220 : fComp (coneApapR Q) B 2 2 0 = 0 := by
      rw [fComp_def, hBe0, ← hLift2,
        tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₂) p,
        (c22 0).2.1, hLift2, ← coneApapR_φ, B.φ_e2, B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    have h202 : fComp (coneApapR Q) B 2 0 2 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 2) (B.e 0) (B.e 2)).trans h220
    have h120 : fComp (coneApapR Q) B 1 2 0 = -(1 / t) := by
      rw [fComp_def, hBe0, ← hLift1, ← hLift2,
        tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₂) p,
        (c12 0).2.1, hLift1, hLift2, ← coneApapR_φ, B.φ_e2, B.inner_self 1]
      ring
    have h102 : fComp (coneApapR Q) B 1 0 2 = -(1 / t) :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 1) (B.e 0) (B.e 2)).trans h120
    have h210 : fComp (coneApapR Q) B 2 1 0 = -(1 / t) := by
      rw [fComp_def, hBe0, ← hLift1, ← hLift2,
        tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₁) p,
        (c21 0).2.1, hLift2, hLift1, ← coneApapR_φ, B.φ_e1, B.inner_self 2]
      ring
    have h201 : fComp (coneApapR Q) B 2 0 1 = -(1 / t) :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 2) (B.e 0) (B.e 1)).trans h210
    have h111 : fComp (coneApapR Q) B 1 1 1 = Q.leeFormTheta p.ofWithMetric.2 u₁ := by
      rw [fComp_def, ← hLift1, tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₁) p,
        hL1, (c11 u₁).1, hX₁p]
      simp only [hW1, hu₁₁, hu₁₂, hPu₁, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      dsimp only [t] at ht ⊢
      field_simp [ht]; ring
    have h222 : fComp (coneApapR Q) B 2 2 2 = Q.leeFormTheta p.ofWithMetric.2 u₂ := by
      rw [fComp_def, ← hLift2, tensorFPt_eq_tensorF _ _ (contMDiff_coneHorLift hX₂) p,
        hL2, (c22 u₂).1, hX₂p]
      simp only [hW1, hu₂₂, hu₂₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      dsimp only [t] at ht ⊢
      field_simp [ht]; ring
    have h122 : fComp (coneApapR Q) B 1 2 2 = -Q.leeFormTheta p.ofWithMetric.2 u₁ := by
      rw [fComp_112_eq_neg_111, h111]
    have h211 : fComp (coneApapR Q) B 2 1 1 = -Q.leeFormTheta p.ofWithMetric.2 u₂ := by
      rw [fComp_211_eq_neg_222, h222]
    have h121 : fComp (coneApapR Q) B 1 2 1 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 1) (B.e 2) (B.e 1)).trans (fComp_112_eq_zero _ B)
    have h221 : fComp (coneApapR Q) B 2 2 1 = 0 :=
      (tensorFPt_symm_right (coneApapR Q) p (B.e 2) (B.e 2) (B.e 1)).trans (fComp_212_eq_zero _ B)
    intro i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Prod.mk.injEq,
        zero_ne_one, one_ne_zero, Fin.reduceEq, and_false, or_self, ↓reduceIte,
        and_true, true_or, or_true]
    · exact fComp_000 _ B
    · exact h001
    · exact h002
    · exact h010
    · exact h011
    · exact fComp_012_eq_zero _ B
    · exact h020
    · exact h021
    · exact h022
    · exact fComp_100 _ B
    · exact h101
    · exact h102
    · exact h110
    · exact h111
    · exact fComp_112_eq_zero _ B
    · exact h120
    · exact h121
    · exact h122
    · exact fComp_200 _ B
    · exact h201
    · exact h202
    · exact h210
    · exact h211
    · exact fComp_212_eq_zero _ B
    · exact h220
    · exact h221
    · exact h222
  have hl := leeForms_phiBasis3 (coneApapR Q) hdim3 B
  refine ⟨hf, ?_, ?_, ?_, ?_, ?_, ?_, hl.2.2.2.2.2.2.1, ?_, ?_⟩
  · rw [hl.1]; simp [hf]
  · rw [hl.2.1]; simp [hf]
  · rw [hl.2.2.1]; simp [hf]
  · rw [hl.2.2.2.1]; simp [hf]; ring
  · rw [hl.2.2.2.2.1, hl.2.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.1, hl.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.2.2.1]; simp [hf]
  · rw [hl.2.2.2.2.2.2.2.2]; simp [hf]

/-- Formulas `\eqref{C-F1+F5}` and `\eqref{Fijk15}`: on `(𝒞(𝒩), φ, ξ, η, g)`, the fundamental
tensor decomposes as `F = F^1 + F^5`, with non-zero basis components
`F^1_{111} = -F^1_{122} = θ₁`, `F^1_{222} = -F^1_{211} = θ₂`,
`F^5_{120} = F^5_{102} = F^5_{210} = F^5_{201} = (1/2) θ^*_0`, and `F^s = 0` for all
`s ∉ {1, 5}`. -/
theorem cone_gmgComponents_F1_F5 (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) :
    (∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
      tensorFPt (coneApapR Q) p u v w =
        gmgComponent3D (coneApapR Q) B 0 u v w +
          gmgComponent3D (coneApapR Q) B 4 u v w) ∧
    (∀ i j k : Fin 3,
      gmgComponent3D (coneApapR Q) B 0 (B.e i) (B.e j) (B.e k) =
        if (i, j, k) = (1, 1, 1) then leeFormTheta3 (coneApapR Q) p (B.e 1)
        else if (i, j, k) = (1, 2, 2) then -leeFormTheta3 (coneApapR Q) p (B.e 1)
        else if (i, j, k) = (2, 2, 2) then leeFormTheta3 (coneApapR Q) p (B.e 2)
        else if (i, j, k) = (2, 1, 1) then -leeFormTheta3 (coneApapR Q) p (B.e 2)
        else 0) ∧
    (∀ i j k : Fin 3,
      gmgComponent3D (coneApapR Q) B 4 (B.e i) (B.e j) (B.e k) =
        if (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (1, 0, 2) ∨
            (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (2, 0, 1) then
          (1 / 2 : ℝ) * leeFormThetaStar3 (coneApapR Q) p (B.e 0)
        else 0) ∧
    (∀ s : Fin 11, s ≠ 0 → s ≠ 4 →
      ∀ u v w : TangentSpace (𝓘(ℝ).prod J) p,
        gmgComponent3D (coneApapR Q) B s u v w = 0) := by
  have : Nonempty N := ⟨p.ofWithMetric.2⟩
  have hF15 := (cone_classification_F1_F5 Q).1 p B
  have hf := cone_fComp_and_leeForms Q p B
  refine ⟨fun u v w ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_, fun s hs0 hs4 u v w ↦ ?_⟩
  · simpa using hF15 u v w
  · simp only [gmgComponent3D_def, PhiBasis3.coord_def, hf.1, hf.2.2.1, hf.2.2.2.1]
    have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
    have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
    have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [h01, h02, h12, h21]
  · simp only [gmgComponent3D_def, PhiBasis3.coord_def, hf.1, hf.2.2.2.2.1]
    have h01 : inner ℝ (B.e 0) (B.e 1) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 1)
    have h02 : inner ℝ (B.e 0) (B.e 2) = 0 := B.inner_ne (by decide : (0 : Fin 3) ≠ 2)
    have h10 : inner ℝ (B.e 1) (B.e 0) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 0)
    have h12 : inner ℝ (B.e 1) (B.e 2) = 0 := B.inner_ne (by decide : (1 : Fin 3) ≠ 2)
    have h20 : inner ℝ (B.e 2) (B.e 0) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 0)
    have h21 : inner ℝ (B.e 2) (B.e 1) = 0 := B.inner_ne (by decide : (2 : Fin 3) ≠ 1)
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [h01, h02, h10, h12, h20, h21] <;> ring
  · have h110 : fComp (coneApapR Q) B 1 1 0 = 0 := by rw [hf.1]; simp
    have h220 : fComp (coneApapR Q) B 2 2 0 = 0 := by rw [hf.1]; simp
    have h120 : fComp (coneApapR Q) B 1 2 0 = -(1 / tCoord p.ofWithMetric.1) := by
      rw [hf.1]; simp
    have h210 : fComp (coneApapR Q) B 2 1 0 = -(1 / tCoord p.ofWithMetric.1) := by
      rw [hf.1]; simp
    have h011 : fComp (coneApapR Q) B 0 1 1 = 0 := by rw [hf.1]; simp
    have h001 : fComp (coneApapR Q) B 0 0 1 = 0 := by rw [hf.1]; simp
    have h002 : fComp (coneApapR Q) B 0 0 2 = 0 := by rw [hf.1]; simp
    fin_cases s
    · exact absurd rfl hs0
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def, h110, h220]
    · exact absurd rfl hs4
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def]
    · simp [gmgComponent3D_def, h110, h220]
    · simp [gmgComponent3D_def, h120, h210]
    · simp [gmgComponent3D_def, h011]
    · simp [gmgComponent3D_def, h001, h002]

end ConeCurv

/-! ### Concrete Instantiations on Model A and Model B -/

/-- The cone over the flat `𝒲₀` model (`flatParacomplex2D`, `k' = 0`) belongs strictly to `ℱ₅`
and has strictly negative scalar curvature `τ(p) = -2 / t² < 0`. -/
theorem cone_flatParacomplex2D_instance :
    IsInClassSet (coneApapR flatParacomplex2D) {4} ∧
    ¬ IsInClassSet (coneApapR flatParacomplex2D) {0} ∧
    ∀ p : ConeManifold flatParacomplex2D,
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p = -2 / tCoord p.ofWithMetric.1 ^ 2 ∧
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p < 0 ∧
      starScalarCurv (coneApapR flatParacomplex2D) p = 0 := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  have hcls := cone_classification_F1_F5 flatParacomplex2D
  have hcurv := cone_curvature_properties flatParacomplex2D flatParacomplex2D_isSpaceForm2D
  refine ⟨hcls.2.1.mpr flatParacomplex2D_isW0, hcls.2.2, fun p ↦ ?_⟩
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    flatParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
  let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hric := (cone_ricci_starRicci_scalar flatParacomplex2D
    flatParacomplex2D_isSpaceForm2D p B).2.2.1
  refine ⟨?_, (hcurv.2.2.1 p).mpr (by norm_num), hcurv.2.1 p⟩
  rw [hric]
  ring

/-- The cone over the conformal flat `𝒲₁ \ 𝒲₀` model (`conformalParacomplex2D`, `k' = 0`)
belongs strictly to `(ℱ₁ ⊕ ℱ₅) \ (ℱ₁ ∪ ℱ₅)` and has strictly negative scalar curvature
`τ(p) = -2 / t² < 0`. -/
theorem cone_conformalParacomplex2D_instance :
    IsInClassSet (coneApapR conformalParacomplex2D) {0, 4} ∧
    ¬ IsInClassSet (coneApapR conformalParacomplex2D) {4} ∧
    ¬ IsInClassSet (coneApapR conformalParacomplex2D) {0} ∧
    ∀ p : ConeManifold conformalParacomplex2D,
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p = -2 / tCoord p.ofWithMetric.1 ^ 2 ∧
      scalarCurv (I := 𝓘(ℝ).prod 𝓘(ℝ, E2)) p < 0 ∧
      starScalarCurv (coneApapR conformalParacomplex2D) p = 0 := by
  have : Fact (Module.finrank ℝ E2 = 2) := ⟨E2_dim⟩
  have : Nonempty ConformalModel2D :=
    ⟨TauCeti.WithMetric.toWithMetric conformalMetric2D 0⟩
  have hcls := cone_classification_F1_F5 conformalParacomplex2D
  have hcurv := cone_curvature_properties conformalParacomplex2D
    conformalParacomplex2D_isSpaceForm2D
  refine ⟨hcls.1, fun hF5 ↦ conformalParacomplex2D_not_isW0 (hcls.2.1.mp hF5),
    hcls.2.2, fun p ↦ ?_⟩
  obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
    conformalParacomplex2D.exists_orthonormalPBasis_of_dim_two E2_dim p.ofWithMetric.2
  let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
  have hric := (cone_ricci_starRicci_scalar conformalParacomplex2D
    conformalParacomplex2D_isSpaceForm2D p B).2.2.1
  refine ⟨?_, (hcurv.2.2.1 p).mpr (by norm_num), hcurv.2.1 p⟩
  rw [hric]
  ring

end Papers.arxiv_2104_11053
