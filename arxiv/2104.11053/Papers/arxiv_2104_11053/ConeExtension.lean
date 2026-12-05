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

public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WarpedProd
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorField.Prod
public import Papers.arxiv_2104_11053.Preliminaries
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Cone Extension over a 2-Dimensional Almost Paracomplex Riemannian Manifold (Section 2)

This module formalizes the first part of Section 2 of Manev–Tavkova (`arXiv:2104.11053`):
the warped-product cone `𝒞(𝒩) = ℝ⁺ ×_t 𝒩` over a 2-dimensional almost paracomplex Riemannian
manifold `(𝒩, P, h)` with metric `g = dt² + t² h` (`\eqref{C-g}`), the induced almost paracontact
almost paracomplex structure `(φ, ξ, η)` (`\eqref{C-str}`), Proposition 2.1 (showing `(𝒞(𝒩), φ, ξ,
η, g)` is a 3-dimensional apapR manifold), the Levi-Civita connection (`\eqref{C-n-g}`,
`\eqref{C-n}`), the adapted `φ`-basis components (`\eqref{C-hijgij}`–`\eqref{Fijk15}`), and
Theorem 2.2 (classifying `𝒞(𝒩)` in `ℱ₁ ⊕ ℱ₅`, in `ℱ₅` iff `(𝒩, P, h)` is a `𝒲₀`-manifold, and
never in `ℱ₁`).
-/

public section
open Bundle CovariantDerivative FiberBundle Manifold Set TopologicalSpace VectorField
open scoped Bundle ContDiff Manifold TauCeti Topology
noncomputable section
namespace Papers.arxiv_2104_11053
/-! ### Open Ray `ℝ⁺ = (0, ∞)` and Coordinate `t` -/
/-- The positive real ray `ℝ⁺ = (0, ∞)` as an open submanifold of `ℝ`. -/
abbrev RPos : Opens ℝ := ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

/-- Radial coordinate `t : ℝ⁺ → ℝ`. -/
@[expose] def tCoord (t : RPos) : ℝ := t.1
theorem tCoord_def (t : RPos) : tCoord t = t.1 := rfl
theorem tCoord_pos (t : RPos) : 0 < tCoord t := t.2
theorem tCoord_ne_zero (t : RPos) : tCoord t ≠ 0 := (tCoord_pos t).ne'
theorem contMDiff_tCoord : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ tCoord := contMDiff_subtype_val
/-- Read a tangent vector to `ℝ⁺` at `t` as a real scalar. -/
@[expose] def toRealTan {t : RPos} (v : TangentSpace 𝓘(ℝ) t) : ℝ :=
  TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t v
theorem toRealTan_def {t : RPos} (v : TangentSpace 𝓘(ℝ) t) :
    toRealTan v = TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t v := rfl
/-- View a real scalar as a tangent vector to `ℝ⁺` at `t`. -/
@[expose] def ofRealTan (t : RPos) (a : ℝ) : TangentSpace 𝓘(ℝ) t :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm a
theorem ofRealTan_def (t : RPos) (a : ℝ) :
    ofRealTan t a = (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm a := rfl
@[simp] theorem toRealTan_ofRealTan (t : RPos) (a : ℝ) : toRealTan (ofRealTan t a) = a :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).apply_symm_apply a
@[simp] theorem ofRealTan_toRealTan {t : RPos} (v : TangentSpace 𝓘(ℝ) t) :
    ofRealTan t (toRealTan v) = v :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).symm_apply_apply v

@[simp] theorem toRealTan_zero (t : RPos) : toRealTan (0 : TangentSpace 𝓘(ℝ) t) = 0 :=
  map_zero _
@[simp] theorem toRealTan_add {t : RPos} (u v : TangentSpace 𝓘(ℝ) t) :
    toRealTan (u + v) = toRealTan u + toRealTan v := map_add _ u v
@[simp] theorem toRealTan_sub {t : RPos} (u v : TangentSpace 𝓘(ℝ) t) :
    toRealTan (u - v) = toRealTan u - toRealTan v := map_sub _ u v
@[simp] theorem toRealTan_neg {t : RPos} (u : TangentSpace 𝓘(ℝ) t) :
    toRealTan (-u) = -toRealTan u := map_neg _ u
@[simp] theorem toRealTan_smul {t : RPos} (c : ℝ) (u : TangentSpace 𝓘(ℝ) t) :
    toRealTan (c • u) = c * toRealTan u := map_smul _ c u
theorem rpos_inner_eq (t : RPos) (u v : TangentSpace 𝓘(ℝ) t) :
    inner ℝ u v = toRealTan u * toRealTan v := by
  change (RiemannianBundle.g (E := fun x : RPos ↦ TangentSpace 𝓘(ℝ) x)).inner t u v =
    toRealTan u * toRealTan v
  rw [TauCeti.Manifold.riemannianBundleOpen_g,
    Bundle.RiemannianMetric.restrictOpenTangentSpace_inner]
  change inner ℝ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t u)
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t v) = toRealTan u * toRealTan v
  simp only [toRealTan]; exact mul_comm _ _
private lemma triv_snd_symmL {B F : Type*} {Z : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F Z)]
    [∀ x, AddCommGroup (Z x)] [∀ x, Module ℝ (Z x)] [∀ x, TopologicalSpace (Z x)]
    [FiberBundle F Z] (e : Trivialization F (TotalSpace.proj : TotalSpace F Z → B)) [e.IsLinear ℝ]
    {x : B} (hx : x ∈ e.baseSet) (v : F) : (e ⟨x, e.symmL ℝ x v⟩).2 = v := by
  rw [Trivialization.symmL_apply _ hx, e.apply_mk_symm hx v]
private lemma triv_symmL_snd {B F : Type*} {Z : B → Type*} [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace (TotalSpace F Z)]
    [∀ x, AddCommGroup (Z x)] [∀ x, Module ℝ (Z x)] [∀ x, TopologicalSpace (Z x)]
    [FiberBundle F Z] (e : Trivialization F (TotalSpace.proj : TotalSpace F Z → B)) [e.IsLinear ℝ]
    {x : B} (hx : x ∈ e.baseSet) (w : Z x) : e.symmL ℝ x (e ⟨x, w⟩).2 = w := by
  rw [Trivialization.symmL_apply _ hx, e.symm_apply_apply_mk hx w]
/-- Canonical unit radial vector field `∂/∂t` on `ℝ⁺`. -/
@[expose] def ddtField (t : RPos) : TangentSpace 𝓘(ℝ) t := ofRealTan t 1
theorem ddtField_def (t : RPos) : ddtField t = ofRealTan t 1 := rfl
@[simp] theorem toRealTan_ddtField (t : RPos) : toRealTan (ddtField t) = 1 :=
  toRealTan_ofRealTan t 1
theorem contMDiff_ddtField : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% ddtField) := by
  intro t₀
  rw [contMDiffAt_section_iff (E := TangentSpace 𝓘(ℝ))]
  have hev : (fun t : RPos ↦
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t₀ ⟨t, ddtField t⟩).2) =ᶠ[𝓝 t₀]
        fun _ : RPos ↦ (1 : ℝ) := by
    filter_upwards [
      (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t₀).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t₀),
      TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
        (I := 𝓘(ℝ)) t₀] with t ht hsymm
    have h1 := hsymm 1
    rw [TangentBundle.symmL_model_space] at h1
    have hddt : ddtField t =
        (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) t₀).symmL ℝ t 1 := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) t).injective
      rw [h1]
      exact toRealTan_ofRealTan t 1
    rw [hddt]
    exact triv_snd_symmL _ ht 1
  exact contMDiffAt_const.congr_of_eventuallyEq hev
theorem mvfderiv_tCoord_apply (t : RPos) (u : TangentSpace 𝓘(ℝ) t) :
    mvfderiv 𝓘(ℝ) tCoord t u = toRealTan u := by
  change mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : RPos → ℝ) t u = toRealTan u
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  rfl
/-! ### Cone Manifold `𝒞(𝒩) = ℝ⁺ ×_t 𝒩` and Warped Metric (`\eqref{C-g}`) -/
section Cone
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
/-- Warped-product Riemannian metric `g = dt² + t² h` on `ℝ⁺ × N` (`\eqref{C-g}`). -/
@[expose] def ConeMetric (_Q : AlmostParacomplexMetricStructure J N) :
    ContMDiffRiemannianMetric (𝓘(ℝ).prod J) ∞ (ℝ × F)
      (fun p : RPos × N ↦ TangentSpace (𝓘(ℝ).prod J) p) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun t : RPos ↦ TangentSpace 𝓘(ℝ) t)).warpedProdTangentSpace
    tCoord contMDiff_tCoord tCoord_ne_zero
    (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y))
/-- The cone manifold `𝒞(𝒩) = ℝ⁺ ×_t 𝒩` carrying the warped metric `g = dt² + t² h`. -/
abbrev ConeManifold (Q : AlmostParacomplexMetricStructure J N) :=
  TauCeti.WithMetric (ConeMetric Q)

instance (Q : AlmostParacomplexMetricStructure J N) : T2Space (ConeManifold Q) where
  t2 p q h := by
    obtain ⟨U, V, hU, hV, hp, hq, hUV⟩ :=
      t2_separation (TauCeti.WithMetric.ofWithMetric_injective.ne h)
    exact ⟨TauCeti.WithMetric.ofWithMetric ⁻¹' U, TauCeti.WithMetric.ofWithMetric ⁻¹' V,
      hU.preimage TauCeti.WithMetric.continuous_ofWithMetric,
      hV.preimage TauCeti.WithMetric.continuous_ofWithMetric, hp, hq,
      hUV.preimage TauCeti.WithMetric.ofWithMetric⟩

/-- Split a tangent vector of `ConeManifold Q` at `p = (t, y)` into `(a, x') ∈ ℝ × T_y 𝒩`. -/
@[expose] def toCone {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) : ℝ × TangentSpace J p.ofWithMetric.2 :=
  let w := TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric
    (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
  (toRealTan w.1, w.2)
omit [FiniteDimensional ℝ F] [T2Space N] in
theorem toCone_def {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone v =
      let w := TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric
        (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)
      (toRealTan w.1, w.2) := rfl
/-- Assemble `(a, x') ∈ ℝ × T_y 𝒩` into a tangent vector of `ConeManifold Q` at `p = (t, y)`. -/
@[expose] def ofCone {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) : TangentSpace (𝓘(ℝ).prod J) p :=
  mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J)
    (TauCeti.WithMetric.toWithMetric (ConeMetric Q)) p.ofWithMetric
    ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
      (ofRealTan p.ofWithMetric.1 v.1, v.2))
omit [FiniteDimensional ℝ F] [T2Space N] in
theorem ofCone_def {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofCone p v =
      mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J)
        (TauCeti.WithMetric.toWithMetric (ConeMetric Q)) p.ofWithMetric
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
          (ofRealTan p.ofWithMetric.1 v.1, v.2)) := rfl
omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem toCone_ofCone {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (v : ℝ × TangentSpace J p.ofWithMetric.2) : toCone (ofCone p v) = v := by
  rcases v with ⟨a, x'⟩
  simp only [toCone, ofCone]
  have hmf : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) (TauCeti.WithMetric.toWithMetric (ConeMetric Q))
        p.ofWithMetric
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
          (ofRealTan p.ofWithMetric.1 a, x'))) =
      (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).symm
        (ofRealTan p.ofWithMetric.1 a, x') := by
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
    exact TauCeti.WithMetric.mfderiv_toWithMetric_apply p.ofWithMetric _
  rw [hmf, ContinuousLinearEquiv.apply_symm_apply, toRealTan_ofRealTan]
omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem ofCone_toCone {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (v : TangentSpace (𝓘(ℝ).prod J) p) : ofCone p (toCone v) = v := by
  simp only [ofCone, toCone, ofRealTan_toRealTan, Prod.mk.eta,
    ContinuousLinearEquiv.symm_apply_apply]
  rw [TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  exact TauCeti.WithMetric.mfderiv_ofWithMetric_apply p v
section
omit [FiniteDimensional ℝ F] [T2Space N]
theorem cone_ext_tan {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    {u v : TangentSpace (𝓘(ℝ).prod J) p} (h1 : (toCone u).1 = (toCone v).1)
    (h2 : (toCone u).2 = (toCone v).2) : u = v := by
  rw [← ofCone_toCone u, ← ofCone_toCone v, Prod.ext h1 h2]
@[simp] theorem toCone_zero {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q) :
    toCone (0 : TangentSpace (𝓘(ℝ).prod J) p) = (0, 0) :=
  Prod.ext (by simp only [toCone, toRealTan, map_zero]; exact map_zero _)
    (by simp only [toCone, map_zero]; rfl)
@[simp] theorem toCone_add {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone (u + v) = (toCone u + toCone v) :=
  Prod.ext (by simp only [toCone, toRealTan, map_add]; exact map_add _ _ _)
    (by simp only [toCone, map_add]; rfl)
@[simp] theorem toCone_sub {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone (u - v) = (toCone u - toCone v) :=
  Prod.ext (by simp only [toCone, toRealTan, map_sub]; exact map_sub _ _ _)
    (by simp only [toCone, map_sub]; rfl)
@[simp] theorem toCone_neg {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (u : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone (-u) = -toCone u :=
  Prod.ext (by simp only [toCone, toRealTan, map_neg]; exact map_neg _ _)
    (by simp only [toCone, map_neg]; rfl)
@[simp] theorem toCone_smul {Q : AlmostParacomplexMetricStructure J N} {p : ConeManifold Q}
    (c : ℝ) (u : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone (c • u) = c • toCone u :=
  Prod.ext (by simp only [toCone, toRealTan, map_smul]; exact map_smul _ _ _)
    (by simp only [toCone, map_smul]; rfl)
theorem ofCone_add {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (u v : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofCone p (u + v) = ofCone p u + ofCone p v := by
  apply cone_ext_tan <;> simp
theorem ofCone_smul {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (c : ℝ) (u : ℝ × TangentSpace J p.ofWithMetric.2) :
    ofCone p (c • u) = c • ofCone p u := by
  apply cone_ext_tan <;> simp
end

omit [T2Space N] in
/-- Formula `\eqref{C-g}`: `g((x', a ∂/∂t), (y', b ∂/∂t)) = a b + t² h(x', y')`. -/
theorem coneManifold_inner {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (u v : TangentSpace (𝓘(ℝ).prod J) p) :
    inner ℝ u v = (toCone u).1 * (toCone v).1 +
      tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (toCone u).2 (toCone v).2 := by
  rw [TauCeti.WithMetric.inner_def]
  exact (Bundle.ContMDiffRiemannianMetric.warpedProdTangentSpace_inner
    (g₁ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ) (V := fun t : RPos ↦ TangentSpace 𝓘(ℝ) t))
    (g₂ := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
      (IB := J) (n := ∞) (F := F) (V := fun y : N ↦ TangentSpace J y))
    tCoord contMDiff_tCoord tCoord_ne_zero p.ofWithMetric _ _).trans (by
    rw [Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner,
      Bundle.ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
    change inner ℝ
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric)
          (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p u)).1
        ((TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric)
          (mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p v)).1 +
      tCoord p.ofWithMetric.1 ^ 2 * inner ℝ (toCone u).2 (toCone v).2 = _
    rw [rpos_inner_eq]
    simp only [toCone, toRealTan])

/-! ### Induced ApapR Structure (`\eqref{C-str}` & Proposition 2.1) -/

/-- Reeb vector field `ξ = ∂/∂t` on `𝒞(𝒩)` (`\eqref{C-str}`). -/
@[expose] def coneXi {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  ofCone p (1, 0)
/-- Contact 1-form `η = dt` on `𝒞(𝒩)` (`\eqref{C-str}`). -/
@[expose] def coneEta {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p →ₗ[ℝ] ℝ where
  toFun v := (toCone v).1
  map_add' u v := by simp
  map_smul' c u := by simp
/-- Structural endomorphism `φ` on `𝒞(𝒩)` defined by `φ|_ℋ = P` and `φ ξ = 0` (`\eqref{C-str}`). -/
@[expose] def conePhi {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p →ₗ[ℝ] TangentSpace (𝓘(ℝ).prod J) p where
  toFun v := ofCone p (0, Q.P p.ofWithMetric.2 (toCone v).2)
  map_add' u v := by
    rw [← ofCone_add]
    congr 1
    apply Prod.ext <;> simp
  map_smul' c u := by
    rw [← ofCone_smul]
    congr 1
    apply Prod.ext <;> simp
omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem toCone_coneXi {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q) :
    toCone (coneXi p) = (1, 0) := toCone_ofCone p (1, 0)
omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem coneEta_apply {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    coneEta p v = (toCone v).1 := rfl
omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem toCone_conePhi {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (v : TangentSpace (𝓘(ℝ).prod J) p) :
    toCone (conePhi p v) = (0, Q.P p.ofWithMetric.2 (toCone v).2) := by
  dsimp only [conePhi]
  exact toCone_ofCone p _

/-- Horizontal lift of a vector field `Y'` on `𝒩` to `𝒞(𝒩)`. -/
@[expose] def coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    (Y' : Π y : N, TangentSpace J y) (p : ConeManifold Q) :
    TangentSpace (𝓘(ℝ).prod J) p :=
  ofCone p (0, Y' p.ofWithMetric.2)

omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem toCone_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    (Y' : Π y : N, TangentSpace J y) (p : ConeManifold Q) :
    toCone (coneHorLift Y' p) = (0, Y' p.ofWithMetric.2) :=
  toCone_ofCone p (0, Y' p.ofWithMetric.2)

/-- Product field `(W₁, W₂)` lifted to `ConeManifold Q`. -/
@[expose] def coneProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : ConeManifold Q) : TangentSpace (𝓘(ℝ).prod J) p :=
  ofCone p (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2)

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem coneProdField_def {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : ConeManifold Q) :
    coneProdField W₁ W₂ p = ofCone p (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2) := rfl

omit [FiniteDimensional ℝ F] [T2Space N] in
@[simp] theorem toCone_coneProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : ConeManifold Q) :
    toCone (coneProdField W₁ W₂ p) = (toRealTan (W₁ p.ofWithMetric.1), W₂ p.ofWithMetric.2) :=
  toCone_ofCone p _

omit [FiniteDimensional ℝ F] [T2Space N] in
private lemma mfderiv_ofWithMetric_coneProdField {Q : AlmostParacomplexMetricStructure J N}
    (W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (W₂ : Π y : N, TangentSpace J y)
    (p : ConeManifold Q) :
    mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (coneProdField (Q := Q) W₁ W₂ p) =
    TauCeti.Manifold.prodVectorField W₁ W₂ p.ofWithMetric := by
  simp only [coneProdField, ofCone, ofRealTan_toRealTan]
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_toWithMetric_apply]
  apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
  rw [ContinuousLinearEquiv.apply_symm_apply,
    TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem mdifferentiableAt_coneProdField {Q : AlmostParacomplexMetricStructure J N}
    {W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {W₂ : Π y : N, TangentSpace J y}
    {p₀ : ConeManifold Q}
    (hW₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% W₁) p₀.ofWithMetric.1)
    (hW₂ : MDifferentiableAt J J.tangent (T% W₂) p₀.ofWithMetric.2) :
    MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneProdField (Q := Q) W₁ W₂)) p₀ := by
  rw [mdifferentiableAt_section (E := TangentSpace (𝓘(ℝ).prod J))]
  have hp := (mdifferentiableAt_section (IB := 𝓘(ℝ).prod J)
    (E := TangentSpace (𝓘(ℝ).prod J))
    (s := TauCeti.Manifold.prodVectorField W₁ W₂)).mp
    (TauCeti.Manifold.mdifferentiableAt_prodVectorField hW₁ hW₂)
  have hcomp : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F)
      (fun q : ConeManifold Q ↦
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
          ⟨q.ofWithMetric, TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric⟩).2) p₀ :=
    hp.comp p₀ ((TauCeti.WithMetric.contMDiff_ofWithMetric (g := ConeMetric Q)).mdifferentiableAt
      one_ne_zero)
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with q
  simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
  have harg : (coneProdField (Q := Q) W₁ W₂ q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
      TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric := by
    have h := mfderiv_ofWithMetric_coneProdField W₁ W₂ q
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h
  rw [harg]

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem contMDiff_coneProdField {Q : AlmostParacomplexMetricStructure J N}
    {W₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {W₂ : Π y : N, TangentSpace J y}
    (hW₁ : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ (T% W₁))
    (hW₂ : ContMDiff J J.tangent ∞ (T% W₂)) :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞
      (T% (coneProdField (Q := Q) W₁ W₂)) := by
  intro p₀
  rw [contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J))]
  have hp := (contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).mp
    (TauCeti.Manifold.contMDiff_prodVectorField hW₁ hW₂ p₀.ofWithMetric)
  have hcomp : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
      (fun q : ConeManifold Q ↦
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
          ⟨q.ofWithMetric, TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric⟩).2) p₀ :=
    hp.comp p₀ (TauCeti.WithMetric.contMDiff_ofWithMetric (g := ConeMetric Q)).contMDiffAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards with q
  simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
  have harg : (coneProdField (Q := Q) W₁ W₂ q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
      TauCeti.Manifold.prodVectorField W₁ W₂ q.ofWithMetric := by
    have h := mfderiv_ofWithMetric_coneProdField W₁ W₂ q
    rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply] at h
    exact h
  rw [harg]

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem contMDiff_coneXi {Q : AlmostParacomplexMetricStructure J N} :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞ (T% (coneXi (Q := Q))) := by
  have heq : (coneXi (Q := Q)) = coneProdField (Q := Q) ddtField 0 := by
    funext p; apply cone_ext_tan <;> simp [coneXi, coneProdField, ddtField]
  rw [heq]
  exact contMDiff_coneProdField contMDiff_ddtField (contMDiff_zeroSection ℝ (TangentSpace J))

omit [FiniteDimensional ℝ F] [T2Space N] in
theorem contMDiff_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y')) :
    ContMDiff (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent ∞ (T% (coneHorLift (Q := Q) Y')) := by
  have heq : (coneHorLift (Q := Q) Y') = coneProdField (Q := Q) 0 Y' := by
    funext p; apply cone_ext_tan
    · simp [coneHorLift, coneProdField, toRealTan, map_zero]; rfl
    · simp only [toCone_coneHorLift, coneProdField, toCone_ofCone]
  rw [heq]
  exact contMDiff_coneProdField (contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ))) hY'

/-- **Proposition 2.1**: `(𝒞(𝒩), φ, ξ, η, g)` is an almost paracontact metric manifold. -/
@[expose] def coneApapR (Q : AlmostParacomplexMetricStructure J N) :
    TauCeti.Manifold.AlmostParacontactMetricStructure (𝓘(ℝ).prod J) (ConeManifold Q) where
  toParacontact p :=
    { φ := conePhi p
      ξ := coneXi p
      η := coneEta p
      φ_apply_φ v := by
        apply cone_ext_tan
        · simp
        · simp [Q.P_apply_P]
      η_ξ := by simp }
  contMDiff_ξ := contMDiff_coneXi
  contMDiff_φ_apply {s} hs := by
    intro p₀
    rw [contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J))]
    have hq_chart : ∀ᶠ q : ConeManifold Q in 𝓝 p₀,
        q.ofWithMetric ∈ (chartAt (ModelProd ℝ G) p₀.ofWithMetric).source :=
      TauCeti.WithMetric.continuous_ofWithMetric.continuousAt.eventually
        ((chartAt (ModelProd ℝ G) p₀.ofWithMetric).open_source.mem_nhds
          (mem_chart_source (ModelProd ℝ G) p₀.ofWithMetric))
    have hq_sec : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
        (fun q : ConeManifold Q ↦
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2) p₀ :=
      (contMDiffAt_section_iff (E := TangentSpace (𝓘(ℝ).prod J)) p₀).mp (hs p₀)
    have hq_snd : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : ConeManifold Q ↦
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2.2) p₀ :=
      (ContinuousLinearMap.snd ℝ ℝ F).contMDiff.contMDiffAt.comp p₀ hq_sec
    have hq_N : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : ConeManifold Q ↦
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, (toCone (s q)).2⟩).2) p₀ := by
      refine hq_snd.congr_of_eventuallyEq ?_
      filter_upwards [hq_chart] with q hqmem
      have hqmem₂ : q.ofWithMetric.2 ∈ (chartAt G p₀.ofWithMetric.2).source := hqmem.2
      have hqbase₂ : q.ofWithMetric.2 ∈
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hqmem₂
      set c := (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀ ⟨q, s q⟩).2
      have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
        (I := 𝓘(ℝ)) (J := J) hqmem c
      have hsq : (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
          (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).symmL
            ℝ q.ofWithMetric c := by
        have hqbase : q.ofWithMetric ∈
            (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).baseSet := by
          simpa [TangentBundle.trivializationAt_baseSet] using hqmem
        have hc : c = (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric
            ⟨q.ofWithMetric, (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)⟩).2 := by
          simp [c, TauCeti.WithMetric.trivializationAt_apply_snd]
        rw [hc]
        exact (triv_symmL_snd _ hqbase (s q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).symm
      have hs₂ : (toCone (s q)).2 =
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).symmL
            ℝ q.ofWithMetric.2 c.2 := by
        have h2 := congrArg Prod.snd hsymm
        dsimp only at h2
        rw [← h2, ← hsq]
        simp only [toCone, TauCeti.WithMetric.mfderiv_ofWithMetric_apply]
      rw [hs₂]
      exact triv_snd_symmL _ hqbase₂ c.2
    let f₂ : ConeManifold Q → TangentBundle J N := fun q ↦ ⟨q.ofWithMetric.2, (toCone (s q)).2⟩
    have hf₂ : ContMDiffAt (𝓘(ℝ).prod J) J.tangent ∞ f₂ p₀ := by
      rw [Bundle.contMDiffAt_totalSpace_iff]
      exact ⟨contMDiffAt_snd.comp p₀ TauCeti.WithMetric.contMDiff_ofWithMetric.contMDiffAt, hq_N⟩
    have hPf₂ : ContMDiffAt (𝓘(ℝ).prod J) J.tangent ∞
        (fun q : ConeManifold Q ↦
          TotalSpace.mk' F q.ofWithMetric.2 (Q.P q.ofWithMetric.2 (toCone (s q)).2)) p₀ :=
      ContMDiffAt.comp (I' := J.tangent) p₀
        (((TauCeti.contMDiff_hom_bundle_iff Q.PCont).1 Q.contMDiff_PCont) (f₂ p₀)) hf₂
    have hPf₂_at : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, F) ∞
        (fun q : ConeManifold Q ↦
          (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toCone (s q)).2⟩).2) p₀ :=
      (Bundle.contMDiffAt_totalSpace_iff.mp hPf₂).2
    have hpair : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ, ℝ × F) ∞
        (fun q : ConeManifold Q ↦
          ((0 : ℝ), (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
            ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toCone (s q)).2⟩).2)) p₀ :=
      (ContinuousLinearMap.inr ℝ ℝ F).contMDiff.contMDiffAt.comp p₀ hPf₂_at
    refine hpair.congr_of_eventuallyEq ?_
    filter_upwards [hq_chart] with q hqmem
    have hqmem₂ : q.ofWithMetric.2 ∈ (chartAt G p₀.ofWithMetric.2).source := hqmem.2
    have hqbase : q.ofWithMetric ∈
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hqmem
    have hqbase₂ : q.ofWithMetric.2 ∈
        (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2).baseSet := by
      simpa [TangentBundle.trivializationAt_baseSet] using hqmem₂
    set z := (trivializationAt F (TangentSpace J) p₀.ofWithMetric.2
      ⟨q.ofWithMetric.2, Q.P q.ofWithMetric.2 (toCone (s q)).2⟩).2
    have hsymm := TauCeti.Manifold.tangentSpaceProdEquiv_symmL_trivializationAt
      (I := 𝓘(ℝ)) (J := J) hqmem (0, z)
    let v_q : TangentSpace (𝓘(ℝ).prod J) q := conePhi q (s q)
    have hphi_eq : (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric) =
        (trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric).symmL
          ℝ q.ofWithMetric (0, z) := by
      apply (TauCeti.Manifold.tangentSpaceProdEquiv q.ofWithMetric).injective
      rw [hsymm]
      ext
      · simp only [map_zero]
        have h1 : (toCone v_q).1 = 0 := congrArg Prod.fst (toCone_conePhi q (s q))
        have h1' : toRealTan
            ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) q.ofWithMetric)
              (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).1 = 0 := by
          simpa [toCone, TauCeti.WithMetric.mfderiv_ofWithMetric_apply] using h1
        exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) (U := RPos)
          q.ofWithMetric.1).injective (h1'.trans (map_zero _).symm)
      · have h2 : ((TauCeti.Manifold.tangentSpaceProdEquiv (I := 𝓘(ℝ)) (J := J) q.ofWithMetric)
            (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)).2 =
            Q.P q.ofWithMetric.2 (toCone (s q)).2 := by
          have h2' := congrArg Prod.snd (toCone_conePhi q (s q))
          simpa [toCone, TauCeti.WithMetric.mfderiv_ofWithMetric_apply] using h2'
        rw [h2]
        exact (triv_symmL_snd _ hqbase₂ (Q.P q.ofWithMetric.2 (toCone (s q)).2)).symm
    simp only [TauCeti.WithMetric.trivializationAt_apply_snd]
    change ((trivializationAt (ℝ × F) (TangentSpace (𝓘(ℝ).prod J)) p₀.ofWithMetric)
      ⟨q.ofWithMetric, (v_q : TangentSpace (𝓘(ℝ).prod J) q.ofWithMetric)⟩).2 = (0, z)
    rw [hphi_eq]
    exact triv_snd_symmL _ hqbase (0, z)
  inner_φ_φ p u v := by
    rw [coneManifold_inner, coneManifold_inner]
    simp [Q.inner_P_P]
@[simp] theorem coneApapR_ξ (Q : AlmostParacomplexMetricStructure J N) (p : ConeManifold Q) :
    (coneApapR Q).ξ p = coneXi p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.ξ_def]; simp [coneApapR]
@[simp] theorem coneApapR_φ (Q : AlmostParacomplexMetricStructure J N) (p : ConeManifold Q) :
    (coneApapR Q).φ p = conePhi p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.φ_def]; simp [coneApapR]
@[simp] theorem coneApapR_η (Q : AlmostParacomplexMetricStructure J N) (p : ConeManifold Q) :
    (coneApapR Q).η p = coneEta p := by
  rw [TauCeti.Manifold.AlmostParacontactMetricStructure.η_def]; simp [coneApapR]
/-- **Proposition 2.1**: `(𝒞(𝒩), φ, ξ, η, g)` is a 3-dimensional apapR manifold when `dim 𝒩 = 2`. -/
theorem coneApapR3 (Q : AlmostParacomplexMetricStructure J N)
    [Fact (Module.finrank ℝ F = 2)] :
    IsApapR3 (coneApapR Q) := by
  refine ⟨by simp [Module.finrank_prod, Fact.out (p := Module.finrank ℝ F = 2)], fun p ↦ ?_⟩
  have htr := Q.trace_P p.ofWithMetric.2
  let e : TangentSpace (𝓘(ℝ).prod J) p ≃ₗ[ℝ] ℝ × TangentSpace J p.ofWithMetric.2 :=
    { toFun := toCone
      map_add' := toCone_add
      map_smul' := toCone_smul
      invFun := ofCone p
      left_inv := ofCone_toCone
      right_inv := toCone_ofCone p }
  let L : (ℝ × TangentSpace J p.ofWithMetric.2) →ₗ[ℝ]
      (ℝ × TangentSpace J p.ofWithMetric.2) :=
    (0 : ℝ →ₗ[ℝ] ℝ).prodMap (Q.P p.ofWithMetric.2)
  have hconj : conePhi p = e.symm.comp (L.comp e.toLinearMap) := LinearMap.ext fun v ↦ by
    dsimp only [conePhi, e, L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rfl
  rw [coneApapR_φ]
  change LinearMap.trace ℝ (TangentSpace (𝓘(ℝ).prod J) p) (conePhi p) = 0
  rw [hconj]
  have hcomm := LinearMap.congr_fun (LinearMap.congr_fun
    (LinearMap.trace_comp_comm ℝ (TangentSpace (𝓘(ℝ).prod J) p)
      (ℝ × TangentSpace J p.ofWithMetric.2)) e.symm.toLinearMap) (L.comp e.toLinearMap)
  simp only [LinearMap.compr₂_apply, LinearMap.llcomp_apply', LinearMap.flip_apply] at hcomm
  rw [hcomm, LinearMap.comp_assoc]
  have heid : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    ext v <;> simp [e]
  rw [heid, LinearMap.comp_id]
  have htrp := LinearMap.congr_fun
    (LinearMap.trace_prodMap ℝ ℝ (TangentSpace J p.ofWithMetric.2))
    ((0 : ℝ →ₗ[ℝ] ℝ), Q.P p.ofWithMetric.2)
  simpa [htr] using htrp
/-! ### Lie Brackets & Levi-Civita Connection of `𝒞(𝒩)` (`\eqref{C-n-g}`, `\eqref{C-n}`) -/
omit [T2Space N] in
theorem coneProdField_mlieBracket {Q : AlmostParacomplexMetricStructure J N}
    {X₁ Y₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t} {X₂ Y₂ : Π y : N, TangentSpace J y}
    (p : ConeManifold Q)
    (hX₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% X₁) p.ofWithMetric.1)
    (hY₁ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ).tangent (T% Y₁) p.ofWithMetric.1)
    (hX₂ : MDifferentiableAt J J.tangent (T% X₂) p.ofWithMetric.2)
    (hY₂ : MDifferentiableAt J J.tangent (T% Y₂) p.ofWithMetric.2) :
    mlieBracket (𝓘(ℝ).prod J)
        (coneProdField (Q := Q) X₁ X₂) (coneProdField (Q := Q) Y₁ Y₂) p =
      coneProdField (Q := Q) (mlieBracket 𝓘(ℝ) X₁ Y₁) (mlieBracket J X₂ Y₂) p := by
  have hle : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; simp
  have : IsManifold 𝓘(ℝ) (minSmoothness ℝ 2) RPos := IsManifold.of_le (n := ∞) hle
  have : IsManifold J (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) hle
  have : IsManifold (𝓘(ℝ).prod J) (minSmoothness ℝ 2) (RPos × N) := IsManifold.of_le (n := ∞) hle
  have : IsManifold (𝓘(ℝ).prod J) (minSmoothness ℝ 2) (ConeManifold Q) :=
    IsManifold.of_le (n := ∞) hle
  let φ := extChartAt (𝓘(ℝ).prod J) p
  let ψ := extChartAt (𝓘(ℝ).prod J) p.ofWithMetric
  have hφψ : (φ : ConeManifold Q → ℝ × F) = ψ ∘ TauCeti.WithMetric.ofWithMetric :=
    funext fun q ↦ TauCeti.WithMetric.extChartAt_apply p q
  have hdir (V₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (V₂ : Π y : N, TangentSpace J y)
      (q : ConeManifold Q) :
      mvfderiv (𝓘(ℝ).prod J) φ q (coneProdField (Q := Q) V₁ V₂ q) =
        mvfderiv (𝓘(ℝ).prod J) ψ q.ofWithMetric
          (TauCeti.Manifold.prodVectorField V₁ V₂ q.ofWithMetric) := by
    rw [hφψ, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      mfderiv_ofWithMetric_coneProdField]
  have hcomm (U₁ V₁ : Π t : RPos, TangentSpace 𝓘(ℝ) t) (U₂ V₂ : Π y : N, TangentSpace J y) :
      mvfderiv (𝓘(ℝ).prod J)
          (fun q ↦ mvfderiv (𝓘(ℝ).prod J) φ q (coneProdField (Q := Q) V₁ V₂ q))
          p (coneProdField (Q := Q) U₁ U₂ p) =
        mvfderiv (𝓘(ℝ).prod J)
          (fun y ↦ mvfderiv (𝓘(ℝ).prod J) ψ y (TauCeti.Manifold.prodVectorField V₁ V₂ y))
          p.ofWithMetric (TauCeti.Manifold.prodVectorField U₁ U₂ p.ofWithMetric) := by
    have hfun : (fun q ↦ mvfderiv (𝓘(ℝ).prod J) φ q (coneProdField (Q := Q) V₁ V₂ q)) =
        (fun y ↦ mvfderiv (𝓘(ℝ).prod J) ψ y (TauCeti.Manifold.prodVectorField V₁ V₂ y)) ∘
          TauCeti.WithMetric.ofWithMetric :=
      funext fun q ↦ hdir V₁ V₂ q
    rw [hfun, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
      mfderiv_ofWithMetric_coneProdField]
  refine (TauCeti.eq_mlieBracket_of_mvfderiv_extChartAt
    (mdifferentiableAt_coneProdField hX₁ hX₂)
    (mdifferentiableAt_coneProdField hY₁ hY₂) ?_).symm
  rw [hdir (mlieBracket 𝓘(ℝ) X₁ Y₁) (mlieBracket J X₂ Y₂) p,
    ← TauCeti.Manifold.mlieBracket_prodVectorField hX₁ hY₁ hX₂ hY₂,
    mvfderiv_mlieBracket contMDiffAt_extChartAt le_rfl
      (TauCeti.Manifold.mdifferentiableAt_prodVectorField hX₁ hX₂)
      (TauCeti.Manifold.mdifferentiableAt_prodVectorField hY₁ hY₂),
    hcomm X₁ Y₁ X₂ Y₂, hcomm Y₁ X₁ Y₂ X₂]
omit [T2Space N] in
theorem mlieBracket_coneXi_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (coneXi (Q := Q)) (coneHorLift (Q := Q) Y') p = 0 := by
  have h1 : (coneXi (Q := Q)) = coneProdField (Q := Q) ddtField 0 := by
    funext q; apply cone_ext_tan <;> simp [coneXi, coneProdField, ddtField]
  have h2 : coneHorLift (Q := Q) Y' = coneProdField (Q := Q) 0 Y' := by
    funext q; apply cone_ext_tan
    · simp [coneHorLift, coneProdField, toRealTan, map_zero]; rfl
    · simp only [toCone_coneHorLift, coneProdField, toCone_ofCone]
  rw [h1, h2, coneProdField_mlieBracket (X₁ := ddtField) (Y₁ := 0) (X₂ := 0) (Y₂ := Y') p
    (contMDiff_ddtField.mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace J)).mdifferentiableAt (by simp))
    (hY'.mdifferentiableAt (by simp))]
  apply cone_ext_tan
  · simp [coneProdField, toRealTan, VectorField.mlieBracket_zero_right, map_zero]; rfl
  · simp [coneProdField, VectorField.mlieBracket_zero_left]
omit [T2Space N] in
theorem mlieBracket_coneHorLift_coneXi {Q : AlmostParacomplexMetricStructure J N}
    {X' : Π y : N, TangentSpace J y} (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (p : ConeManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (coneHorLift (Q := Q) X') (coneXi (Q := Q)) p = 0 := by
  have h1 : coneHorLift (Q := Q) X' = coneProdField (Q := Q) 0 X' := by
    funext q; apply cone_ext_tan
    · simp [coneHorLift, coneProdField, toRealTan, map_zero]; rfl
    · simp only [toCone_coneHorLift, coneProdField, toCone_ofCone]
  have h2 : (coneXi (Q := Q)) = coneProdField (Q := Q) ddtField 0 := by
    funext q; apply cone_ext_tan <;> simp [coneXi, coneProdField, ddtField]
  rw [h1, h2, coneProdField_mlieBracket (X₁ := 0) (Y₁ := ddtField) (X₂ := X') (Y₂ := 0) p
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    (contMDiff_ddtField.mdifferentiableAt (by simp))
    (hX'.mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace J)).mdifferentiableAt (by simp))]
  apply cone_ext_tan
  · simp [coneProdField, toRealTan, VectorField.mlieBracket_zero_left, map_zero]; rfl
  · simp [coneProdField, VectorField.mlieBracket_zero_right]
omit [T2Space N] in
theorem mlieBracket_coneHorLift_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mlieBracket (𝓘(ℝ).prod J) (coneHorLift (Q := Q) X') (coneHorLift (Q := Q) Y') p =
      coneHorLift (Q := Q) (mlieBracket J X' Y') p := by
  have h1 : coneHorLift (Q := Q) X' = coneProdField (Q := Q) 0 X' := by
    funext q; apply cone_ext_tan
    · simp [coneHorLift, coneProdField, toRealTan, map_zero]; rfl
    · simp only [toCone_coneHorLift, coneProdField, toCone_ofCone]
  have h2 : coneHorLift (Q := Q) Y' = coneProdField (Q := Q) 0 Y' := by
    funext q; apply cone_ext_tan
    · simp [coneHorLift, coneProdField, toRealTan, map_zero]; rfl
    · simp only [toCone_coneHorLift, coneProdField, toCone_ofCone]
  rw [h1, h2, coneProdField_mlieBracket (X₁ := 0) (Y₁ := 0) (X₂ := X') (Y₂ := Y') p
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    ((contMDiff_zeroSection (n := ∞) ℝ (TangentSpace 𝓘(ℝ))).mdifferentiableAt (by simp))
    (hX'.mdifferentiableAt (by simp))
    (hY'.mdifferentiableAt (by simp))]
  apply cone_ext_tan
  · simp [coneProdField, toRealTan, map_zero]; rfl
  · simp [coneProdField, coneHorLift]

private lemma mvfderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (hg : MDifferentiableAt I 𝓘(ℝ) g x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ f y * g y) x v =
      f x * mvfderiv I g x v + g x * mvfderiv I f x v :=
  DFunLike.congr_fun (hf.hasMFDerivAt.mul hg.hasMFDerivAt).mfderiv v

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_cone_tSq_inner_coneXi {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : ConeManifold Q ↦
          tCoord q.ofWithMetric.1 ^ 2 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2))
        p (coneXi p) =
      2 * tCoord p.ofWithMetric.1 * inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) := by
  let f : RPos × N → ℝ := fun q ↦ tCoord q.1 ^ 2 * inner ℝ (X' q.2) (Y' q.2)
  change mvfderiv (𝓘(ℝ).prod J) (f ∘ TauCeti.WithMetric.ofWithMetric) p (coneXi p) = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hf1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) (fun q : RPos × N ↦ tCoord q.1 ^ 2)
      p.ofWithMetric :=
    ((contMDiff_tCoord.pow 2).mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst
  have hf2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ inner ℝ (X' q.2) (Y' q.2)) p.ofWithMetric :=
    (TauCeti.Manifold.mdifferentiableAt_inner
      (hX'.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp))).comp
      p.ofWithMetric mdifferentiableAt_snd
  have hsq : mvfderiv 𝓘(ℝ) (fun t : RPos ↦ tCoord t ^ 2) p.ofWithMetric.1
      (ddtField p.ofWithMetric.1) = 2 * tCoord p.ofWithMetric.1 := by
    have ht := contMDiff_tCoord.mdifferentiableAt (x := p.ofWithMetric.1) (by simp)
    simp only [pow_two, mvfderiv_mul_apply ht ht, mvfderiv_tCoord_apply,
      ddtField, toRealTan_ofRealTan]
    ring
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p (coneXi p) =
      TauCeti.Manifold.prodVectorField ddtField (0 : Π y : N, TangentSpace J y) p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := (toCone_coneXi p)
      simp only [toCone, Prod.mk.injEq] at h1
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
        (h1.1.trans (toRealTan_ofRealTan p.ofWithMetric.1 1).symm)
    · have h2 := (toCone_coneXi p)
      simp only [toCone, Prod.mk.injEq] at h2
      exact h2.2
  dsimp only [f]
  rw [hv, mvfderiv_mul_apply hf1 hf2]
  change tCoord p.ofWithMetric.1 ^ 2 *
      mvfderiv (𝓘(ℝ).prod J) ((fun y : N ↦ inner ℝ (X' y) (Y' y)) ∘ Prod.snd) p.ofWithMetric
        (TauCeti.Manifold.prodVectorField ddtField (0 : Π y : N, TangentSpace J y)
          p.ofWithMetric) +
    inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
      mvfderiv (𝓘(ℝ).prod J) ((fun t : RPos ↦ tCoord t ^ 2) ∘ Prod.fst) p.ofWithMetric
        (TauCeti.Manifold.prodVectorField ddtField (0 : Π y : N, TangentSpace J y)
          p.ofWithMetric) = _
  rw [TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, map_zero, mul_zero, zero_add, hsq]
  ring

omit [FiniteDimensional ℝ F] [T2Space N] in
private theorem mvfderiv_cone_tSq_inner_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' Z' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    mvfderiv (𝓘(ℝ).prod J)
        (fun q : ConeManifold Q ↦
          tCoord q.ofWithMetric.1 ^ 2 * inner ℝ (X' q.ofWithMetric.2) (Y' q.ofWithMetric.2))
        p (coneHorLift Z' p) =
      tCoord p.ofWithMetric.1 ^ 2 *
        mvfderiv J (fun y : N ↦ inner ℝ (X' y) (Y' y)) p.ofWithMetric.2 (Z' p.ofWithMetric.2) := by
  let f : RPos × N → ℝ := fun q ↦ tCoord q.1 ^ 2 * inner ℝ (X' q.2) (Y' q.2)
  change mvfderiv (𝓘(ℝ).prod J) (f ∘ TauCeti.WithMetric.ofWithMetric) p (coneHorLift Z' p) = _
  rw [TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]
  have hf1 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ) (fun q : RPos × N ↦ tCoord q.1 ^ 2)
      p.ofWithMetric :=
    ((contMDiff_tCoord.pow 2).mdifferentiableAt (by simp)).comp p.ofWithMetric mdifferentiableAt_fst
  have hf2 : MDifferentiableAt (𝓘(ℝ).prod J) 𝓘(ℝ)
      (fun q : RPos × N ↦ inner ℝ (X' q.2) (Y' q.2)) p.ofWithMetric :=
    (TauCeti.Manifold.mdifferentiableAt_inner
      (hX'.mdifferentiableAt (by simp)) (hY'.mdifferentiableAt (by simp))).comp
      p.ofWithMetric mdifferentiableAt_snd
  have hv : mfderiv (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) TauCeti.WithMetric.ofWithMetric p
      (coneHorLift Z' p) =
      TauCeti.Manifold.prodVectorField (0 : Π t : RPos, TangentSpace 𝓘(ℝ) t) Z' p.ofWithMetric := by
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p.ofWithMetric).injective
    rw [TauCeti.Manifold.tangentSpaceProdEquiv_prodVectorField]
    ext
    · have h1 := (toCone_coneHorLift Z' p)
      simp only [toCone, Prod.mk.injEq] at h1
      exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ)) p.ofWithMetric.1).injective
        (h1.1.trans (map_zero _).symm)
    · have h2 := (toCone_coneHorLift Z' p)
      simp only [toCone, Prod.mk.injEq] at h2
      exact h2.2
  dsimp only [f]
  rw [hv, mvfderiv_mul_apply hf1 hf2]
  change tCoord p.ofWithMetric.1 ^ 2 *
      mvfderiv (𝓘(ℝ).prod J) ((fun y : N ↦ inner ℝ (X' y) (Y' y)) ∘ Prod.snd) p.ofWithMetric
        (TauCeti.Manifold.prodVectorField (0 : Π t : RPos, TangentSpace 𝓘(ℝ) t) Z'
          p.ofWithMetric) +
    inner ℝ (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) *
      mvfderiv (𝓘(ℝ).prod J) ((fun t : RPos ↦ tCoord t ^ 2) ∘ Prod.fst) p.ofWithMetric
        (TauCeti.Manifold.prodVectorField (0 : Π t : RPos, TangentSpace 𝓘(ℝ) t) Z'
          p.ofWithMetric) = _
  rw [TauCeti.mvfderiv_comp_fst_apply, TauCeti.mvfderiv_comp_snd_apply]
  simp only [TauCeti.Manifold.prodVectorField_fst, TauCeti.Manifold.prodVectorField_snd,
    Pi.zero_apply, map_zero]
  ring

omit [FiniteDimensional ℝ F] [T2Space N] in
private lemma mdifferentiableAt_coneHorLift {Q : AlmostParacomplexMetricStructure J N}
    {X' : Π y : N, TangentSpace J y} (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (p : ConeManifold Q) :
    MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent (T% (coneHorLift X')) p :=
  (contMDiff_coneHorLift hX').mdifferentiableAt (by simp)

private theorem cone_ext_tan_inner {Q : AlmostParacomplexMetricStructure J N}
    {p : ConeManifold Q} {u v : TangentSpace (𝓘(ℝ).prod J) p}
    (hxi : inner ℝ u (coneXi p) = inner ℝ v (coneXi p))
    (hhor : ∀ (Z' : Π y : N, TangentSpace J y), ContMDiff J J.tangent ∞ (T% Z') →
      inner ℝ u (coneHorLift Z' p) = inner ℝ v (coneHorLift Z' p)) :
    u = v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  obtain ⟨Z', hZ', hZ'p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ (toCone w).2
  have hw : w = (toCone w).1 • coneXi p + coneHorLift Z' p := by
    apply cone_ext_tan <;> simp [hZ'p]
  rw [hw, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hxi, hhor Z' hZ']

/-- Formula `\eqref{C-n}` (eq. 1):
`∇_{x'} y' = ∇'_{x'} y' - (1/t) g(x', y') ξ` for horizontal lifts on `𝒞(𝒩)`. -/
theorem cone_leviCivita_hor_hor {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') p (coneHorLift X' p) =
      coneHorLift (fun y ↦ leviCivitaConnection J N Y' y (X' y)) p -
        ((1 / tCoord p.ofWithMetric.1) *
          inner ℝ (coneHorLift X' p) (coneHorLift Y' p)) • coneXi p := by
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have hinner_hor : ∀ (A' B' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneHorLift A' q) (coneHorLift B' q)) =
      fun q : ConeManifold Q ↦
        tCoord q.ofWithMetric.1 ^ 2 * inner ℝ (A' q.ofWithMetric.2) (B' q.ofWithMetric.2) :=
    fun A' B' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xi : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneHorLift A' q) (coneXi q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xi' : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneXi q) (coneHorLift A' q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  apply cone_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q)
      (mdifferentiableAt_coneHorLift hX' p) (mdifferentiableAt_coneHorLift hY' p) hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_coneHorLift_coneHorLift hX' hY',
      mlieBracket_coneHorLift_coneXi hX', mlieBracket_coneHorLift_coneXi hY',
      hinner_hor X' Y', hinner_xi Y', hinner_xi' X',
      mvfderiv_cone_tSq_inner_coneXi hX' hY'] at hkXi
    simp only [mvfderiv_const, zero_apply, coneManifold_inner,
      toCone_coneHorLift, toCone_coneXi, zero_mul, mul_zero,
      inner_zero_left, inner_zero_right, add_zero, zero_sub] at hkXi
    simp only [inner_sub_left, inner_smul_left, coneManifold_inner,
      toCone_coneHorLift, toCone_coneXi, zero_mul, one_mul, mul_zero,
      inner_zero_right, add_zero, starRingEnd_apply, star_trivial]
    field_simp [ht]
    have hkXi' := congrArg (fun r ↦ r * tCoord p.ofWithMetric.1) hkXi
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q)
      (mdifferentiableAt_coneHorLift hX' p) (mdifferentiableAt_coneHorLift hY' p)
      (mdifferentiableAt_coneHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_coneHorLift_coneHorLift hX' hY',
      mlieBracket_coneHorLift_coneHorLift hX' hZ',
      mlieBracket_coneHorLift_coneHorLift hY' hZ',
      hinner_hor Y' Z', hinner_hor Z' X', hinner_hor X' Y',
      mvfderiv_cone_tSq_inner_coneHorLift hY' hZ',
      mvfderiv_cone_tSq_inner_coneHorLift hZ' hX',
      mvfderiv_cone_tSq_inner_coneHorLift hX' hY'] at hkZ
    simp only [coneManifold_inner, toCone_coneHorLift, zero_mul, zero_add] at hkZ
    have hkN := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := J) (M := N) (hX'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
      (hY'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
      (hZ'.mdifferentiableAt (x := p.ofWithMetric.2) (by simp))
    rw [TauCeti.Manifold.koszul_apply] at hkN
    have hkN' := congrArg (fun r ↦ tCoord p.ofWithMetric.1 ^ 2 * r) hkN
    simp only [inner_sub_left, inner_smul_left, coneManifold_inner,
      toCone_coneHorLift, toCone_coneXi, mul_zero, zero_add,
      inner_zero_left, sub_zero]
    linarith

/-- Formula `\eqref{C-n}` (eq. 2): `∇_ξ y' = (1/t) y'` on `𝒞(𝒩)`. -/
theorem cone_leviCivita_xi_hor {Q : AlmostParacomplexMetricStructure J N}
    {Y' : Π y : N, TangentSpace J y} (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneHorLift Y') p (coneXi p) =
      (1 / tCoord p.ofWithMetric.1) • coneHorLift Y' p := by
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have hinner_hor : ∀ (A' B' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneHorLift A' q) (coneHorLift B' q)) =
      fun q : ConeManifold Q ↦
        tCoord q.ofWithMetric.1 ^ 2 * inner ℝ (A' q.ofWithMetric.2) (B' q.ofWithMetric.2) :=
    fun A' B' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xi : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneHorLift A' q) (coneXi q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xi' : ∀ (A' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneXi q) (coneHorLift A' q)) = fun _ ↦ 0 :=
    fun A' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xixi : (fun q : ConeManifold Q ↦ inner ℝ (coneXi q) (coneXi q)) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [coneManifold_inner]; simp
  have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
  apply cone_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q) hXi (mdifferentiableAt_coneHorLift hY' p) hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self,
      mlieBracket_coneXi_coneHorLift hY', hinner_xi Y', hinner_xi' Y', hinner_xixi] at hkXi
    simp only [mvfderiv_const, zero_apply, coneManifold_inner, Pi.zero_apply,
      toCone_coneXi, mul_one, mul_zero,
      inner_zero_left, inner_zero_right, add_zero, sub_zero] at hkXi
    have hbr : (toCone (mlieBracket (𝓘(ℝ).prod J) (coneHorLift Y') coneXi p)).1 = 0 := by
      rw [mlieBracket_coneHorLift_coneXi hY', toCone_zero]
    rw [hbr] at hkXi
    simp only [inner_smul_left, coneManifold_inner, toCone_coneHorLift, toCone_coneXi,
      zero_mul, mul_zero, zero_add, inner_zero_right]
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q) hXi (mdifferentiableAt_coneHorLift hY' p)
      (mdifferentiableAt_coneHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_coneXi_coneHorLift hY',
      mlieBracket_coneXi_coneHorLift hZ',
      mlieBracket_coneHorLift_coneHorLift hY' hZ',
      hinner_hor Y' Z', hinner_xi' Y', hinner_xi Z',
      mvfderiv_cone_tSq_inner_coneXi hY' hZ'] at hkZ
    simp only [coneManifold_inner, toCone_coneHorLift, toCone_coneXi,
      mvfderiv_const, zero_apply, zero_mul, mul_zero,
      inner_zero_left, inner_zero_right, zero_add, add_zero, sub_zero] at hkZ
    simp only [inner_smul_left, coneManifold_inner, toCone_coneHorLift,
      zero_mul, zero_add, starRingEnd_apply, star_trivial]
    field_simp [ht]
    linarith

/-- Formula `\eqref{C-n}` (eq. 3): `∇_{x'} ξ = (1/t) x'` on `𝒞(𝒩)`. -/
theorem cone_leviCivita_hor_xi {Q : AlmostParacomplexMetricStructure J N}
    {X' : Π y : N, TangentSpace J y} (hX' : ContMDiff J J.tangent ∞ (T% X'))
    (p : ConeManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
        (coneXi (Q := Q)) p (coneHorLift X' p) =
      (1 / tCoord p.ofWithMetric.1) • coneHorLift X' p := by
  have h2 : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have htors := (CovariantDerivative.torsion_eq_zero_iff
    (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q))).mp
    (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q)).torsion (mdifferentiableAt_coneHorLift hX' p) h2
  rw [mlieBracket_coneHorLift_coneXi hX'] at htors
  exact (sub_eq_zero.mp htors).trans (cone_leviCivita_xi_hor hX' p)

/-- Radial geodesic property `∇_ξ ξ = 0` on `𝒞(𝒩)`. -/
theorem cone_leviCivita_xi_xi {Q : AlmostParacomplexMetricStructure J N}
    (p : ConeManifold Q) :
    leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)
      (coneXi (Q := Q)) p (coneXi p) = 0 := by
  have hXi : MDifferentiableAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J).tangent
      (T% (coneXi (Q := Q))) p := contMDiff_coneXi.mdifferentiableAt (by simp)
  have hinner_xi : ∀ (Z' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneHorLift Z' q) (coneXi q)) = fun _ ↦ 0 :=
    fun Z' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xi' : ∀ (Z' : Π y : N, TangentSpace J y),
      (fun q : ConeManifold Q ↦ inner ℝ (coneXi q) (coneHorLift Z' q)) = fun _ ↦ 0 :=
    fun Z' ↦ funext fun q ↦ by simp [coneManifold_inner]
  have hinner_xixi : (fun q : ConeManifold Q ↦ inner ℝ (coneXi q) (coneXi q)) = fun _ ↦ 1 :=
    funext fun q ↦ by rw [coneManifold_inner]; simp
  apply cone_ext_tan_inner
  · have hkXi := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q) hXi hXi hXi
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self, hinner_xixi] at hkXi
    simp only [mvfderiv_const, zero_apply, Pi.zero_apply, add_zero, sub_self,
      inner_zero_left] at hkXi ⊢
    linarith
  · intro Z' hZ'
    have hkZ := CovariantDerivative.two_inner_leviCivitaConnection_eq_koszul
      (I := 𝓘(ℝ).prod J) (M := ConeManifold Q) hXi hXi (mdifferentiableAt_coneHorLift hZ' p)
    rw [TauCeti.Manifold.koszul_apply, mlieBracket_self,
      mlieBracket_coneXi_coneHorLift hZ', hinner_xi Z', hinner_xi' Z', hinner_xixi] at hkZ
    simp only [mvfderiv_const, zero_apply, Pi.zero_apply,
      inner_zero_left, add_zero, sub_self] at hkZ ⊢
    linarith

/-! ### Adapted `φ`-Basis Components (`\eqref{C-hijgij}`–`\eqref{Fijk15}`) & Theorem 2.2 -/

/-- Construct the adapted `φ`-basis `{e₀, e₁, e₂}` at `p = (t, y) ∈ 𝒞(𝒩)` from an `h`-orthonormal
`P`-basis `{e'₁, e'₂}` of `T_y 𝒩` (`\eqref{C-hijgij}`):
`e₀ = ξ = ∂/∂t`, `e₁ = (1/t) e'₁`, `e₂ = (1/t) e'₂`. -/
@[expose] def conePhiBasis {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    PhiBasis3 (coneApapR Q) p where
  e
    | 0 => coneXi p
    | 1 => (1 / tCoord p.ofWithMetric.1) • ofCone p (0, e'₁)
    | 2 => (1 / tCoord p.ofWithMetric.1) • ofCone p (0, e'₂)
  e0_eq_ξ := (coneApapR_ξ Q p).symm
  φ_e1 := by
    dsimp only
    rw [coneApapR_φ]
    apply cone_ext_tan <;> simp [hPe₁]
  φ_e2 := by
    dsimp only
    rw [coneApapR_φ]
    apply cone_ext_tan <;> simp [hPe₂]
  orthonormal := by
    have ht : tCoord p.ofWithMetric.1 ≠ 0 := tCoord_ne_zero p.ofWithMetric.1
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [↓reduceIte, coneManifold_inner, real_inner_smul_left, real_inner_smul_right,
        toCone_coneXi, toCone_ofCone, mul_zero, zero_add, add_zero,
        inner_zero_left, inner_zero_right, he₁₁, he₂₂, he₁₂, mul_one]
    · simp
    · simp
    · simp
    · rw [one_div]; ring_nf; simp [ht]
    · simp
    · simp
    · rw [real_inner_comm, he₁₂]; simp
    · rw [one_div]; ring_nf; simp [ht]

/-- Formula `\eqref{C-hijgij}`: `h(e₁, e₁) = h(e₂, e₂) = 1/t²` for the base metric `h`
evaluated on the horizontal components of `conePhiBasis`. -/
theorem conePhiBasis_h_components {Q : AlmostParacomplexMetricStructure J N} (p : ConeManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    inner ℝ (toCone (B.e 1)).2 (toCone (B.e 1)).2 = 1 / tCoord p.ofWithMetric.1 ^ 2 ∧
    inner ℝ (toCone (B.e 2)).2 (toCone (B.e 2)).2 = 1 / tCoord p.ofWithMetric.1 ^ 2 ∧
    inner ℝ (toCone (B.e 1)).2 (toCone (B.e 2)).2 = 0 := by
  dsimp only
  simp only [conePhiBasis, toCone_smul, toCone_ofCone, Prod.smul_snd,
    real_inner_smul_left, real_inner_smul_right, he₁₁, he₂₂, he₁₂, mul_one]
  refine ⟨?_, ?_, by ring⟩ <;> ring

@[simp] theorem toCone_conePhiBasis_e1 {Q : AlmostParacomplexMetricStructure J N}
    (p : ConeManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (toCone ((conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 1)).2 =
      (1 / tCoord p.ofWithMetric.1) • e'₁ := by
  simp [conePhiBasis]

@[simp] theorem toCone_conePhiBasis_e2 {Q : AlmostParacomplexMetricStructure J N}
    (p : ConeManifold Q)
    (e'₁ e'₂ : TangentSpace J p.ofWithMetric.2)
    (hPe₁ : Q.P p.ofWithMetric.2 e'₁ = e'₂) (hPe₂ : Q.P p.ofWithMetric.2 e'₂ = e'₁)
    (he₁₁ : inner ℝ e'₁ e'₁ = 1) (he₂₂ : inner ℝ e'₂ e'₂ = 1)
    (he₁₂ : inner ℝ e'₁ e'₂ = 0) :
    (toCone ((conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂).e 2)).2 =
      (1 / tCoord p.ofWithMetric.1) • e'₂ := by
  simp [conePhiBasis]

/-- Formula `\eqref{C-Fijk}`: the components `F_{ijk}` of the fundamental tensor `F` of `𝒞(𝒩)`
in any adapted `φ`-basis `{e₀, e₁, e₂}` satisfy
`F_{111} = -F_{122} = θ'(e₁)`, `F_{222} = -F_{211} = θ'(e₂)`,
`F_{120} = F_{102} = F_{210} = F_{201} = -1/t`, and all other components vanish. -/
theorem cone_tensorF_components {Q : AlmostParacomplexMetricStructure J N}
    {X' Y' : Π y : N, TangentSpace J y}
    (hX' : ContMDiff J J.tangent ∞ (T% X')) (hY' : ContMDiff J J.tangent ∞ (T% Y'))
    (p : ConeManifold Q) (z' : TangentSpace J p.ofWithMetric.2) :
    let M3 := coneApapR Q
    tensorF M3 (coneHorLift X') (coneHorLift Y') p (ofCone p (0, z')) =
      tCoord p.ofWithMetric.1 ^ 2 *
        Q.tensorF p.ofWithMetric.2 (X' p.ofWithMetric.2) (Y' p.ofWithMetric.2) z' ∧
    tensorF M3 (coneHorLift X') (coneHorLift Y') p (coneXi p) =
      -(1 / tCoord p.ofWithMetric.1) *
        inner ℝ (coneHorLift X' p) (conePhi p (coneHorLift Y' p)) ∧
    tensorF M3 (coneHorLift X') (coneXi (Q := Q)) p (ofCone p (0, z')) =
      -(1 / tCoord p.ofWithMetric.1) *
        inner ℝ (conePhi p (coneHorLift X' p)) (ofCone p (0, z')) ∧
    tensorF M3 (coneXi (Q := Q)) (coneHorLift Y') p (ofCone p (0, z')) = 0 ∧
    tensorF M3 (coneXi (Q := Q)) (coneXi (Q := Q)) p (ofCone p (0, z')) = 0 ∧
    tensorF M3 (coneHorLift X') (coneXi (Q := Q)) p (coneXi p) = 0 ∧
    tensorF M3 (coneXi (Q := Q)) (coneHorLift Y') p (coneXi p) = 0 ∧
    tensorF M3 (coneXi (Q := Q)) (coneXi (Q := Q)) p (coneXi p) = 0 := by
  dsimp only
  have hPY' : ContMDiff J J.tangent ∞ (T% (fun y : N ↦ Q.P y (Y' y))) :=
    Q.contMDiff_P_apply hY'
  have hφY : (fun q : ConeManifold Q ↦ (coneApapR Q).φ q (coneHorLift Y' q)) =
      coneHorLift (fun y : N ↦ Q.P y (Y' y)) := by
    funext q; rw [coneApapR_φ]; apply cone_ext_tan <;> simp
  have hφXi : (fun q : ConeManifold Q ↦ (coneApapR Q).φ q (coneXi q)) = 0 := by
    funext q; rw [coneApapR_φ]; apply cone_ext_tan <;> simp
  have hcov_hor_hor :
      (coneApapR Q).covDerivPhi (coneHorLift X') (coneHorLift Y') p =
        coneHorLift (fun y ↦ Q.covDerivPOp y (X' y) (Y' y)) p -
          ((1 / tCoord p.ofWithMetric.1) *
            inner ℝ (coneHorLift X' p) (conePhi p (coneHorLift Y' p))) • coneXi p := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφY,
      cone_leviCivita_hor_hor hX' hPY', cone_leviCivita_hor_hor hX' hY',
      map_sub, map_smul]
    have hφξ : (coneApapR Q).φ p (coneXi p) = 0 := by
      rw [← coneApapR_ξ]
      exact (coneApapR Q).φ_ξ p
    rw [hφξ, smul_zero, sub_zero]
    have hφ_lift : (coneApapR Q).φ p
        (coneHorLift (fun y ↦ leviCivitaConnection J N Y' y (X' y)) p) =
        coneHorLift (fun y ↦ Q.P y (leviCivitaConnection J N Y' y (X' y))) p := by
      rw [coneApapR_φ]; apply cone_ext_tan <;> simp
    rw [hφ_lift]
    have hinner_eq : inner ℝ (coneHorLift X' p) (coneHorLift (fun y ↦ Q.P y (Y' y)) p) =
        inner ℝ (coneHorLift X' p) (conePhi p (coneHorLift Y' p)) := by
      simp only [coneManifold_inner, toCone_coneHorLift, toCone_conePhi]
    rw [hinner_eq, sub_right_comm]
    congr 1
    apply cone_ext_tan
    · simp
    · simp [Q.covDerivPOp_eq_covDerivP X' hY', AlmostParacomplexMetricStructure.covDerivP_def]
  have hcov_hor_xi :
      (coneApapR Q).covDerivPhi (coneHorLift X') (coneXi (Q := Q)) p =
        -(1 / tCoord p.ofWithMetric.1) • conePhi p (coneHorLift X' p) := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφXi,
      (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).isCovariantDerivativeOnUniv.zero,
      cone_leviCivita_hor_xi hX', map_smul, coneApapR_φ]
    change (0 : TangentSpace (𝓘(ℝ).prod J) p) -
      (1 / tCoord p.ofWithMetric.1) • conePhi p (coneHorLift X' p) = _
    rw [zero_sub, neg_smul]
  have hcov_xi_hor :
      (coneApapR Q).covDerivPhi (coneXi (Q := Q)) (coneHorLift Y') p = 0 := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφY,
      cone_leviCivita_xi_hor hPY', cone_leviCivita_xi_hor hY', map_smul]
    have heq : (coneApapR Q).φ p (coneHorLift Y' p) = coneHorLift (fun y ↦ Q.P y (Y' y)) p := by
      rw [coneApapR_φ]; apply cone_ext_tan <;> simp
    rw [heq, sub_self]
  have hcov_xi_xi :
      (coneApapR Q).covDerivPhi (coneXi (Q := Q)) (coneXi (Q := Q)) p = 0 := by
    rw [TauCeti.Manifold.AlmostParacontactMetricStructure.covDerivPhi_def, hφXi,
      (leviCivitaConnection (𝓘(ℝ).prod J) (ConeManifold Q)).isCovariantDerivativeOnUniv.zero,
      cone_leviCivita_xi_xi, map_zero]
    change (0 : TangentSpace (𝓘(ℝ).prod J) p) - 0 = 0
    exact sub_self 0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tensorF_def, hcov_hor_hor, inner_sub_left, inner_smul_left]
    simp only [coneManifold_inner, toCone_coneHorLift, toCone_coneXi, toCone_ofCone, zero_mul,
      zero_add, inner_zero_left, starRingEnd_apply, star_trivial,
      AlmostParacomplexMetricStructure.tensorF_def]
    ring
  · rw [tensorF_def, hcov_hor_hor, inner_sub_left, inner_smul_left]
    simp only [coneManifold_inner, toCone_coneHorLift, toCone_coneXi, toCone_conePhi,
      zero_mul, mul_zero, zero_add, one_mul, inner_zero_right, starRingEnd_apply, star_trivial]
    ring
  · rw [tensorF_def, hcov_hor_xi, inner_smul_left]
    rfl
  · rw [tensorF_def, hcov_xi_hor, inner_zero_left]
  · rw [tensorF_def, hcov_xi_xi, inner_zero_left]
  · rw [tensorF_def, hcov_hor_xi, inner_smul_left]
    simp only [coneManifold_inner, toCone_conePhi, toCone_coneXi, zero_mul,
      inner_zero_right, starRingEnd_apply, star_trivial]
    ring
  · rw [tensorF_def, hcov_xi_hor, inner_zero_left]
  · rw [tensorF_def, hcov_xi_xi, inner_zero_left]

/-- **Theorem 2.2**: For the cone `𝒞(𝒩)` over a 2-dimensional almost paracomplex Riemannian
manifold `(𝒩, P, h)`:
1. `(𝒞(𝒩), φ, ξ, η, g)` belongs to the class `ℱ₁ ⊕ ℱ₅` (`IsInClassSet ... {0, 4}`);
2. `(𝒞(𝒩), φ, ξ, η, g)` belongs to `ℱ₅` (`IsInClassSet ... {4}`) if and only if `(𝒩, P, h)` is a
   `𝒲₀`-manifold (`Q.IsW0`);
3. `(𝒞(𝒩), φ, ξ, η, g)` cannot belong to `ℱ₁` (`¬ IsInClassSet ... {0}`). -/
theorem cone_classification_F1_F5 (Q : AlmostParacomplexMetricStructure J N)
    [Nonempty N] [Fact (Module.finrank ℝ F = 2)] :
    IsInClassSet (coneApapR Q) {0, 4} ∧
      (IsInClassSet (coneApapR Q) {4} ↔ Q.IsW0) ∧
      ¬ IsInClassSet (coneApapR Q) {0} := by
  have hdim2 : Module.finrank ℝ F = 2 := Fact.out
  have hdim3 : Module.finrank ℝ (ℝ × F) = 3 := by simp [Module.finrank_prod, hdim2]
  -- Compute `F_{ijk}` (`\eqref{C-Fijk}`) in any adapted `φ`-basis `B` at `p : ConeManifold Q`
  have hcomp : ∀ (p : ConeManifold Q) (B : PhiBasis3 (coneApapR Q) p) (i j k : Fin 3),
      let t := tCoord p.ofWithMetric.1
      fComp (coneApapR Q) B i j k =
        (if (i, j, k) = (1, 1, 1) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (1, 2, 2) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2
        else if (i, j, k) = (2, 2, 2) then Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (2, 1, 1) then -Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2
        else if (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (1, 0, 2) ∨
            (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (2, 0, 1) then -(1 / t)
        else 0) := by
    intro p B i j k
    rw [fComp_def]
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
    have hF'111 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₁ u₁ u₁ =
        Q.leeFormTheta p.ofWithMetric.2 u₁ := by
      simp only [hW1, hu₁₁, hu₁₂, hPu₁, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      field_simp [ht]; ring
    have hF'122 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₁ u₂ u₂ =
        -Q.leeFormTheta p.ofWithMetric.2 u₁ := by
      simp only [hW1, hu₁₁, hu₁₂, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      field_simp [ht]; ring
    have hF'222 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₂ u₂ u₂ =
        Q.leeFormTheta p.ofWithMetric.2 u₂ := by
      simp only [hW1, hu₂₂, hu₂₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      field_simp [ht]; ring
    have hF'211 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₂ u₁ u₁ =
        -Q.leeFormTheta p.ofWithMetric.2 u₂ := by
      simp only [hW1, hu₂₂, hu₂₁, hPu₁, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      field_simp [ht]; ring
    have hF'112 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₁ u₁ u₂ = 0 := by
      simp only [hW1, hu₁₁, hu₁₂, hPu₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    have hF'121 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₁ u₂ u₁ = 0 := by
      simp only [hW1, hu₁₁, hu₁₂, hPu₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    have hF'212 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₂ u₁ u₂ = 0 := by
      simp only [hW1, hu₂₂, hu₂₁, hPu₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    have hF'221 : t ^ 2 * Q.tensorF p.ofWithMetric.2 u₂ u₂ u₁ = 0 := by
      simp only [hW1, hu₂₂, hu₂₁, hPu₁, hPu₂, Q.leeFormThetaStar_eq_neg_leeFormTheta_P]
      ring
    obtain ⟨X₁, hX₁, hX₁p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₁
    obtain ⟨X₂, hX₂, hX₂p⟩ := FiberBundle.exists_contMDiff_section_eq J F ∞ u₂
    have hLift1 : coneHorLift X₁ p = B.e 1 := by
      rw [hBe1]; apply cone_ext_tan <;> simp [hX₁p]
    have hLift2 : coneHorLift X₂ p = B.e 2 := by
      rw [hBe2]; apply cone_ext_tan <;> simp [hX₂p]
    have c11 := cone_tensorF_components hX₁ hX₁ p
    have c12 := cone_tensorF_components hX₁ hX₂ p
    have c21 := cone_tensorF_components hX₂ hX₁ p
    have c22 := cone_tensorF_components hX₂ hX₂ p
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals
      simp only [Prod.mk.injEq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        zero_ne_one, one_ne_zero, Fin.reduceEq, and_false, or_self, ↓reduceIte,
        and_true, true_or, or_true]
      conv_lhs =>
        try rw [hBe0]
        try rw [← hLift1]
        try rw [← hLift2]
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      exact (c11 0).2.2.2.2.2.2.2
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c11 u₁).2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c11 u₂).2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      exact (c11 0).2.2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c11 u₁).2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c11 u₂).2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      exact (c22 0).2.2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      exact (c22 u₁).2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      exact (c22 u₂).2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      exact (c11 0).2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c11 u₁).2.2.1, hLift1, ← hBe1, ← coneApapR_φ, B.φ_e1,
        B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c11 u₂).2.2.1, hLift1, ← hBe2, ← coneApapR_φ, B.φ_e1, B.inner_self 2]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p,
        (c11 0).2.1, hLift1, ← coneApapR_φ, B.φ_e1, B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c11 u₁).1, hX₁p]
      dsimp only [u₁]
      exact hF'111
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c11 u₂).1, hX₁p]
      exact hF'112
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p,
        (c12 0).2.1, hLift1, hLift2, ← coneApapR_φ, B.φ_e2, B.inner_self 1]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c12 u₁).1, hX₁p, hX₂p]
      exact hF'121
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c12 u₂).1, hX₁p, hX₂p]
      dsimp only [u₁]
      exact hF'122
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      exact (c22 0).2.2.2.2.2.1
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c22 u₁).2.2.1, hLift2, ← hBe1, ← coneApapR_φ, B.φ_e2, B.inner_self 1]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneXi (Q := Q)) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c22 u₂).2.2.1, hLift2, ← hBe2, ← coneApapR_φ, B.φ_e2,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 2)]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p,
        (c21 0).2.1, hLift2, hLift1, ← coneApapR_φ, B.φ_e1, B.inner_self 2]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c21 u₁).1, hX₂p, hX₁p]
      dsimp only [u₂]
      exact hF'211
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₁) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c21 u₂).1, hX₂p, hX₁p]
      exact hF'212
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p,
        (c22 0).2.1, hLift2, ← coneApapR_φ, B.φ_e2, B.inner_ne (by decide : (2 : Fin 3) ≠ 1)]
      ring
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift1, hBe1]
      rw [(c22 u₁).1, hX₂p]
      exact hF'221
    · rw [tensorFPt_eq_tensorF (coneApapR Q) _ (contMDiff_coneHorLift hX₂) p]
      conv_lhs => arg 5; rw [hLift2, hBe2]
      rw [(c22 u₂).1, hX₂p]
      dsimp only [t, u₂] at hF'222
      exact hF'222
  have huniv11 : (Finset.univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by
    decide
  -- Part 1: `𝒞(𝒩) ∈ ℱ₁ ⊕ ℱ₅` (`F = F^1 + F^5` at every `p` in any adapted `φ`-basis `B`)
  have hF15 : IsInClassSet (coneApapR Q) {0, 4} := by
    intro p B u v w
    rw [← sum_gmgComponent3D_eq_tensorF (coneApapR Q) hdim3 B u v w, huniv11]
    simp [gmgComponent3D_def, hcomp p B]
  -- Part 2: `𝒞(𝒩) ∈ ℱ₅ ↔ (𝒩, P, h)` is `𝒲₀`
  have hF5_iff : IsInClassSet (coneApapR Q) {4} ↔ Q.IsW0 := by
    constructor
    · intro hF5
      rw [Q.isW0_iff_tensorF_eq_zero]
      intro y u v w
      let t₀ : RPos := ⟨1, zero_lt_one⟩
      let p : ConeManifold Q := TauCeti.WithMetric.toWithMetric (ConeMetric Q) (t₀, y)
      obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
        Q.exists_orthonormalPBasis_of_dim_two hdim2 y
      let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
      have hc1 := hF5 p B (B.e 1) (B.e 1) (B.e 1)
      have hc2 := hF5 p B (B.e 2) (B.e 2) (B.e 2)
      have h111 : tensorFPt (coneApapR Q) p (B.e 1) (B.e 1) (B.e 1) =
          Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 1)).2 := by
        simpa [fComp_def] using hcomp p B 1 1 1
      have h222 : tensorFPt (coneApapR Q) p (B.e 2) (B.e 2) (B.e 2) =
          Q.leeFormTheta p.ofWithMetric.2 (toCone (B.e 2)).2 := by
        simpa [fComp_def] using hcomp p B 2 2 2
      simp only [Finset.sum_singleton, gmgComponent3D_def, PhiBasis3.coord_def, B.inner_self,
        B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
        B.inner_ne (by decide : (2 : Fin 3) ≠ 0), B.inner_ne (by decide : (2 : Fin 3) ≠ 1),
        zero_mul, mul_zero, add_zero] at hc1 hc2
      rw [h111] at hc1; rw [h222] at hc2
      have hBe1_snd : (toCone (B.e 1)).2 = e'₁ := by
        dsimp only [B, p, t₀]; rw [toCone_conePhiBasis_e1, tCoord_def]; simp
      have hBe2_snd : (toCone (B.e 2)).2 = e'₂ := by
        dsimp only [B, p, t₀]; rw [toCone_conePhiBasis_e2, tCoord_def]; simp
      have hth_e1 : Q.leeFormTheta y e'₁ = 0 := by rwa [hBe1_snd] at hc1
      have hth_e2 : Q.leeFormTheta y e'₂ = 0 := by rwa [hBe2_snd] at hc2
      have hθ_zero : ∀ z : TangentSpace J y, Q.leeFormTheta y z = 0 := by
        intro z
        let bVec : Fin 2 → TangentSpace J y := ![e'₁, e'₂]
        have horth : Orthonormal ℝ bVec := by
          rw [orthonormal_iff_ite]
          intro a b
          fin_cases a <;> fin_cases b <;>
            simp only [Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ↓reduceIte, bVec,
              Matrix.cons_val_zero, Matrix.cons_val_one, he₁₁, he₂₂, he₁₂]
          rw [real_inner_comm]
          exact he₁₂
        have htop : ⊤ ≤ Submodule.span ℝ (Set.range bVec) := by
          rw [← top_le_iff.mp (le_top : (⊤ : Submodule ℝ (TangentSpace J y)) ≤ ⊤)]
          exact le_of_eq (horth.linearIndependent.span_eq_top_of_card_eq_finrank (by
            rw [Fintype.card_fin]; exact hdim2.symm)).symm
        let b : OrthonormalBasis (Fin 2) ℝ (TangentSpace J y) := OrthonormalBasis.mk horth htop
        rw [← b.sum_repr z, Fin.sum_univ_two, Q.leeFormTheta_add, Q.leeFormTheta_smul,
          Q.leeFormTheta_smul]
        simp [b, bVec, hth_e1, hth_e2]
      rw [Q.tensorF_eq_W1_of_dim_two hdim2 y, hθ_zero, hθ_zero,
        Q.leeFormThetaStar_eq_neg_leeFormTheta_P, Q.leeFormThetaStar_eq_neg_leeFormTheta_P,
        hθ_zero, hθ_zero]
      ring
    · intro hW0 p B u v w
      have hth_zero : ∀ z : TangentSpace J p.ofWithMetric.2,
          Q.leeFormTheta p.ofWithMetric.2 z = 0 := by
        intro z
        let b₀ := stdOrthonormalBasis ℝ (TangentSpace J p.ofWithMetric.2)
        rw [Q.leeFormTheta_eq_sum_of_orthonormalBasis p.ofWithMetric.2 b₀ z]
        simp [(Q.isW0_iff_tensorF_eq_zero.mp hW0)]
      rw [← sum_gmgComponent3D_eq_tensorF (coneApapR Q) hdim3 B u v w, huniv11]
      simp [gmgComponent3D_def, hcomp p B, hth_zero]
  -- Part 3: `𝒞(𝒩)` cannot belong to `ℱ₁` (`F_{120} = -1/t ≠ 0` whereas `F^1_{120} = 0`)
  have hnotF1 : ¬ IsInClassSet (coneApapR Q) {0} := by
    intro hF1
    let y₀ : N := Classical.arbitrary N
    let t₀ : RPos := ⟨1, zero_lt_one⟩
    let p : ConeManifold Q := TauCeti.WithMetric.toWithMetric (ConeMetric Q) (t₀, y₀)
    obtain ⟨e'₁, e'₂, hPe₁, hPe₂, he₁₁, he₂₂, he₁₂⟩ :=
      Q.exists_orthonormalPBasis_of_dim_two hdim2 y₀
    let B := conePhiBasis p e'₁ e'₂ hPe₁ hPe₂ he₁₁ he₂₂ he₁₂
    have hc := hF1 p B (B.e 1) (B.e 2) (B.e 0)
    have h120 : tensorFPt (coneApapR Q) p (B.e 1) (B.e 2) (B.e 0) = -1 := by
      have h := hcomp p B 1 2 0
      rw [fComp_def] at h
      simp only [tCoord_def] at h
      exact h.trans (by norm_num)
    simp only [Finset.sum_singleton, h120, gmgComponent3D_def, PhiBasis3.coord_def, B.inner_self,
      B.inner_ne (by decide : (1 : Fin 3) ≠ 0), B.inner_ne (by decide : (1 : Fin 3) ≠ 2),
      B.inner_ne (by decide : (2 : Fin 3) ≠ 0), B.inner_ne (by decide : (2 : Fin 3) ≠ 1),
      B.inner_ne (by decide : (0 : Fin 3) ≠ 1), B.inner_ne (by decide : (0 : Fin 3) ≠ 2),
      zero_mul, mul_zero, add_zero, sub_self] at hc
    norm_num at hc
  exact ⟨hF15, hF5_iff, hnotF1⟩
end Cone
end Papers.arxiv_2104_11053
