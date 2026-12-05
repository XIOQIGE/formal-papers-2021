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

public import Papers.arxiv_2103_10102.LauritzenEquivalence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Affine Embeddings of Codimension 1 and 2 Imply Flat Statistical Embeddability

Formalization of Section 2.5 (`Theorem 1.2`) of `arXiv:2103.10102v1`.

## Source correspondence

- `affine_codim_one` (§2.5): a local equiaffine embedding of codimension `1` yields a local
  statistical embedding into a flat statistical manifold of dimension `n + 1` via its conormal
  (dual) embedding `φ` and `Theorem 2.2`.
- `affine_codim_two` (§2.5): a local equiaffine embedding of codimension `2` with transverse
  position vector field yields a local statistical embedding into a flat statistical manifold of
  dimension `n + 2` via its conormal embedding `φ` and `Theorem 2.2`.
- `affine` (§2.5): unified statement of `Theorem 1.2` for `r = 1, 2`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

universe v

section Helpers

private lemma isInvertible_of_injective_of_finrank_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F) {A : E →L[ℝ] F}
    (hinj : Function.Injective A) : A.IsInvertible := by
  have hsj : Function.Surjective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  let e : E ≃L[ℝ] F :=
    (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsj⟩).toContinuousLinearEquiv
  exact ⟨e, by ext x; rfl⟩

private lemma subOpen_mvfderiv_apply_eq
    {EM HM M V : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {f : U₁ → V} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    let inc : U → U₁ := fun y ↦ ⟨y.1, hsub y.2⟩
    mvfderiv I (fun y : U ↦ mvfderiv I (f ∘ inc) y (Y y)) x v =
      mvfderiv I (fun w : U₁ ↦ mvfderiv I f w (subOpenExtendTangent U U₁ Y w))
        (inc x) (mfderiv I I inc x v) := by
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
  let inc : U → U₁ := fun y ↦ ⟨y.1, hsub y.2⟩
  let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U U₁ Y
  have hinc_cd : ContMDiff I I ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc).mp contMDiff_subtype_val
  have hY₁ : MDiffAt (T% Y₁) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
  have hcomp_deriv : (fun y : U ↦ mvfderiv I (f ∘ inc) y (Y y)) =ᶠ[𝓝 x]
      (fun w : U₁ ↦ mvfderiv I f w (Y₁ w)) ∘ inc := by
    filter_upwards with y
    have hfy_md : MDiffAt f (inc y) := (hf (inc y)).mdifferentiableAt (by simp)
    have hincy_md : MDiffAt inc y := (hinc_cd y).mdifferentiableAt (by simp)
    rw [Function.comp_apply, mvfderiv_comp_apply y hfy_md hincy_md (Y y)]
    have hsub_eq := subOpenExtendTangent_inc hsub Y y
    change Y₁ (inc y) = _ at hsub_eq
    rw [hsub_eq]
    have hY₁y : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc y)).symm
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y)) =
        mfderiv I I inc y (Y y) := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc y)).injective
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub y (Y y)).symm
    rw [hY₁y]
  have hfY₁_md : MDiffAt (fun w : U₁ ↦ mvfderiv I f w (Y₁ w)) (inc x) :=
    TauCeti.mdifferentiableAt_mvfderiv_apply (hf (inc x)) (by simp) hY₁
  have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
  change mvfderiv I (fun y : U ↦ mvfderiv I (f ∘ inc) y (Y y)) x v =
    mvfderiv I (fun w : U₁ ↦ mvfderiv I f w (Y₁ w)) (inc x) (mfderiv I I inc x v)
  rw [hcomp_deriv.mvfderiv_eq, mvfderiv_comp_apply x hfY₁_md hinc_md v]

private lemma subOpen_inner_cov_eq
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) :
    let inc : U → U₁ := fun y ↦ ⟨y.1, hsub y.2⟩
    let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U U₁ Y
    (g.restrictOpenTangentSpace U₁).inner (inc x) (mfderiv I I inc x v) (Y₁ (inc x)) =
        (g.restrictOpenTangentSpace U).inner x v (Y x) ∧
      mfderiv I I inc x (restrictOpenCovariantDerivative cov U Y x v) =
        restrictOpenCovariantDerivative cov U₁ Y₁ (inc x) (mfderiv I I inc x v) := by
  let inc : U → U₁ := fun y ↦ ⟨y.1, hsub y.2⟩
  let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U U₁ Y
  have hY₁x : Y₁ (inc x) = mfderiv I I inc x (Y x) := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc x)).injective
    have hsub_eq := subOpenExtendTangent_inc hsub Y x
    change Y₁ (inc x) = _ at hsub_eq
    rw [hsub_eq, ContinuousLinearEquiv.apply_symm_apply,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x (Y x)]
  refine ⟨?_, ?_⟩
  · change (g.restrictOpenTangentSpace U₁).inner (inc x) (mfderiv I I inc x v) (Y₁ (inc x)) =
      (g.restrictOpenTangentSpace U).inner x v (Y x)
    rw [hY₁x, g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x (Y x)]
  · change mfderiv I I inc x (restrictOpenCovariantDerivative cov U Y x v) =
      restrictOpenCovariantDerivative cov U₁ Y₁ (inc x) (mfderiv I I inc x v)
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc x)).injective
    rw [tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x]
    exact restrictOpenCovariantDerivative_subOpen_eq cov hsub hY v

private lemma exists_open_lauritzen_of_contMDiff
    {EM HM M V : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {U₂ : Opens M} {x₀ : M} (hx₀ : x₀ ∈ U₂)
    {f₂ : U₂ → V} {φ₂ : U₂ → StrongDual ℝ V}
    (hf₂ : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f₂)
    (hφ₂ : ContMDiff I 𝓘(ℝ, StrongDual ℝ V) ∞ φ₂)
    (hg : ∀ (x : U₂) (u v : TangentSpace I x),
      (g.restrictOpenTangentSpace U₂).inner x u v =
        (mvfderiv I φ₂ x v) (mvfderiv I f₂ x u))
    (hcov : ∀ (Y : Π x : U₂, TangentSpace I x) (x : U₂), MDiffAt (T% Y) x →
      ∀ (v z : TangentSpace I x),
        (g.restrictOpenTangentSpace U₂).inner x (restrictOpenCovariantDerivative cov U₂ Y x v) z =
          (mvfderiv I φ₂ x z) (mvfderiv I (fun y ↦ mvfderiv I f₂ y (Y y)) x v)) :
    ∃ (U : Opens M), x₀ ∈ U ∧ ∃ (f : U → V) (φ : U → StrongDual ℝ V),
      IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
        (restrictOpenCovariantDerivative cov U) f φ := by
  have : IsManifold I (minSmoothness ℝ 2) U₂ := IsManifold.of_le (n := ∞) (by simp)
  let x₀₂ : U₂ := ⟨x₀, hx₀⟩
  have hinj_φ : Function.Injective (mfderiv I 𝓘(ℝ, StrongDual ℝ V) φ₂ x₀₂) := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    apply ((g.restrictOpenTangentSpace U₂).toNondegenerateMetric.nondegenerate x₀₂).1
    intro w
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      (g.restrictOpenTangentSpace U₂).symm x₀₂ (u₁ - u₂) w, hg x₀₂ w (u₁ - u₂),
      mvfderiv_apply_eq_mfderiv_apply, map_sub, hu, sub_self]
    change (0 : StrongDual ℝ V) (mvfderiv I f₂ x₀₂ w) = 0
    rw [zero_apply]
  obtain ⟨U₃, hx₀_U₃, _, hφ₃_emb⟩ := exists_open_isSmoothEmbedding_of_isImmersionAt
    (I := I) (J := 𝓘(ℝ, StrongDual ℝ V)) (U₀ := (⊤ : Opens U₂)) (x₀ := x₀₂) trivial
    hφ₂.contMDiffOn hinj_φ
  let U_set : Set M := (Subtype.val : U₂ → M) '' (U₃ : Set U₂)
  have hU_open : IsOpen U_set := U₂.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U₃.isOpen
  let U : Opens M := ⟨U_set, hU_open⟩
  have hx₀_U : x₀ ∈ U := ⟨x₀₂, hx₀_U₃, rfl⟩
  have hsub : (U : Set M) ⊆ U₂ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let inc : U → U₂ := fun y ↦ ⟨y.1, hsub y.2⟩
  have hinc_cd : ContMDiff I I ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff U₂ inc).mp contMDiff_subtype_val
  have hinc_mem (y : U) : inc y ∈ U₃ := by
    obtain ⟨z, hz, hyz⟩ := y.2
    have hinc_eq : inc y = z := Subtype.ext hyz.symm
    rwa [hinc_eq]
  let inc₃ : U → U₃ := fun y ↦ ⟨inc y, hinc_mem y⟩
  have hinc₃_cd : ContMDiff I I ∞ inc₃ :=
    (ContMDiff.subtypeVal_comp_iff U₃ inc₃).mp hinc_cd
  have hinv₃_cd : ContMDiff I I ∞
      (fun z : U₃ ↦ (⟨z.1.1, (⟨z.1, z.2, rfl⟩ : z.1.1 ∈ U)⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U _).mp
      ((contMDiff_subtype_val (I := I) (U := U₂)).comp (contMDiff_subtype_val (I := I) (U := U₃)))
  let eU : U ≃ₘ^∞⟮I, I⟯ U₃ :=
    { toFun := inc₃
      invFun := fun z ↦ ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := hinc₃_cd
      contMDiff_invFun := hinv₃_cd }
  let f : U → V := f₂ ∘ inc
  let φ : U → StrongDual ℝ V := φ₂ ∘ inc
  have hf_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f := isSmoothEmbedding_subOpen hsub hf₂
  have hφ_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V) ∞ φ := by
    change Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V) ∞
      ((φ₂ ∘ (Subtype.val : U₃ → U₂)) ∘ eU)
    exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph eU.isLocalDiffeomorph
      eU.toHomeomorph.isEmbedding hφ₃_emb
  refine ⟨U, hx₀_U, f, φ, ?_⟩
  rw [isLauritzenEmbedding_def]
  refine ⟨hf_emb, hφ_emb, ?_, ?_⟩
  · intro x u v
    have hf_md : MDifferentiableAt I 𝓘(ℝ, V) f₂ (inc x) :=
      (hf₂.contMDiff (inc x)).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ₂ (inc x) :=
      (hφ₂ (inc x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
    change (g.restrictOpenTangentSpace U).inner x u v =
      (mvfderiv I (φ₂ ∘ inc) x v) (mvfderiv I (f₂ ∘ inc) x u)
    rw [mvfderiv_comp_apply x hφ_md hinc_md v, mvfderiv_comp_apply x hf_md hinc_md u,
      ← hg (inc x) (mfderiv I I inc x u) (mfderiv I I inc x v),
      g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x u,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v]
  · intro Y x hY v z
    let Y₂ : Π w : U₂, TangentSpace I w := subOpenExtendTangent U U₂ Y
    have hY₂ : MDiffAt (T% Y₂) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
    have hcov_sub := restrictOpenCovariantDerivative_subOpen_eq cov hsub hY v
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ₂ (inc x) :=
      (hφ₂ (inc x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
    change (g.restrictOpenTangentSpace U).inner x (restrictOpenCovariantDerivative cov U Y x v) z =
      (mvfderiv I (φ₂ ∘ inc) x z) (mvfderiv I (fun y ↦ mvfderiv I (f₂ ∘ inc) y (Y y)) x v)
    rw [subOpen_mvfderiv_apply_eq hsub hf₂.contMDiff hY v,
      mvfderiv_comp_apply x hφ_md hinc_md z,
      ← hcov Y₂ (inc x) hY₂ (mfderiv I I inc x v) (mfderiv I I inc x z),
      g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner, hcov_sub,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x z]

end Helpers

section AffineTheorems

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

/-- Codimension-1 case of `Theorem 1.2` (§2.5 of `arXiv:2103.10102`): a statistical
manifold admitting a local equiaffine embedding into `ℝ^{n+1}` is locally embeddable into a flat
statistical manifold of dimension `n + 1`. -/
theorem affine_codim_one
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (h : IsLocallyCodimOneAffineEmbeddable g cov) :
    IsLocallyEmbeddableToFlat.{v} g cov (Module.finrank ℝ EM + 1) := by
  refine (equivalence g cov (Module.finrank ℝ EM + 1)).mpr ?_
  rw [isLocallyLauritzenEmbeddable_def]
  intro x₀
  obtain ⟨U₁, hx₀_U₁, f, ξ, hAff⟩ := (isLocallyCodimOneAffineEmbeddable_def g cov).mp h x₀
  obtain ⟨hf_emb, hξ_cd, hξ_trans, haff_D, hξ_tan⟩ :=
    (isCodimOneAffineEmbedding_def (g.restrictOpenTangentSpace U₁)
      (restrictOpenCovariantDerivative cov U₁) f ξ).mp hAff
  let E₁ := EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 1))
  let x₀' : U₁ := ⟨x₀, hx₀_U₁⟩
  let eT := trivializationAt EM (TangentSpace I : U₁ → Type _) x₀'
  let U₂_set : Set M := (Subtype.val : U₁ → M) '' eT.baseSet
  have hU₂_open : IsOpen U₂_set := U₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ eT.open_baseSet
  let U₂ : Opens M := ⟨U₂_set, hU₂_open⟩
  have hx₀_U₂ : x₀ ∈ U₂ :=
    ⟨x₀', FiberBundle.mem_baseSet_trivializationAt EM (TangentSpace I : U₁ → Type _) x₀', rfl⟩
  have hsub₂ : (U₂ : Set M) ⊆ U₁ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let inc₂ : U₂ → U₁ := fun y ↦ ⟨y.1, hsub₂ y.2⟩
  have hinc₂_cd : ContMDiff I I ∞ inc₂ :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc₂).mp contMDiff_subtype_val
  have hinc₂_mem (y : U₂) : inc₂ y ∈ eT.baseSet := by
    obtain ⟨z, hz, hyz⟩ := y.2
    have hinc_eq : inc₂ y = z := Subtype.ext hyz.symm
    rwa [hinc_eq]
  let f₂ : U₂ → E₁ := f ∘ inc₂
  let ξ₂ : U₂ → E₁ := ξ ∘ inc₂
  let g₂ := g.restrictOpenTangentSpace U₂
  let cov₂ := restrictOpenCovariantDerivative cov U₂
  have hf₂_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E₁) ∞ f₂ :=
    isSmoothEmbedding_subOpen hsub₂ hf_emb
  have hξ₂_cd : ContMDiff I 𝓘(ℝ, E₁) ∞ ξ₂ := hξ_cd.comp hinc₂_cd
  let b := Module.finBasis ℝ EM
  let coordFst (i : Fin (Module.finrank ℝ EM)) : (EM × ℝ) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.fst ℝ EM ℝ)
  let coordSnd : (EM × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ EM ℝ
  let A (y : U₂) : (EM × ℝ) →L[ℝ] E₁ :=
    (∑ i, (coordFst i).smulRight (mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y)))) +
      coordSnd.smulRight (ξ₂ y)
  have hA_apply (y : U₂) (u : EM) (t : ℝ) :
      A y (u, t) = mvfderiv I f (inc₂ y) (eT.symmL ℝ (inc₂ y) u) + t • ξ₂ y := by
    have hfr : eT.symmL ℝ (inc₂ y) u = ∑ i, b.coord i u • eT.localFrame b i (inc₂ y) := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b (hinc₂_mem y),
        Basis.coord_apply]
    simp only [A, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', coordFst, coordSnd]
    rw [hfr, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
  have hA_cd : ContMDiff I 𝓘(ℝ, (EM × ℝ) →L[ℝ] E₁) ∞ A := by
    have hterm (i : Fin (Module.finrank ℝ EM)) :
        ContMDiff I 𝓘(ℝ, (EM × ℝ) →L[ℝ] E₁) ∞
          (fun y : U₂ ↦
            (coordFst i).smulRight (mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y)))) := by
      have hloc : ContMDiff I I.tangent ∞
          (fun y : U₂ ↦ TotalSpace.mk' EM (inc₂ y) (eT.localFrame b i (inc₂ y))) := by
        intro y
        have hloc_on : ContMDiffWithinAt I I.tangent ∞
            (fun w : U₁ ↦ TotalSpace.mk' EM w (eT.localFrame b i w)) eT.baseSet (inc₂ y) :=
          eT.contMDiffOn_localFrame_baseSet ∞ b i (inc₂ y) (hinc₂_mem y)
        exact (hloc_on.contMDiffAt (eT.open_baseSet.mem_nhds (hinc₂_mem y))).comp y (hinc₂_cd y)
      have hmvf : ContMDiff I 𝓘(ℝ, E₁) ∞
          (fun y : U₂ ↦ mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y))) :=
        (hf_emb.contMDiff.contMDiff_mvfderiv_apply (by simp)).comp hloc
      exact (ContinuousLinearMap.smulRightL ℝ (EM × ℝ) E₁ (coordFst i)).contDiff.contMDiff.comp hmvf
    exact (ContMDiff.sum fun i _ ↦ hterm i).add
      ((ContinuousLinearMap.smulRightL ℝ (EM × ℝ) E₁ coordSnd).contDiff.contMDiff.comp hξ₂_cd)
  have hA_inv (y : U₂) : (A y).IsInvertible := by
    have hdim : Module.finrank ℝ (EM × ℝ) = Module.finrank ℝ E₁ := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    refine isInvertible_of_injective_of_finrank_eq hdim ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, t⟩ hut
    rw [hA_apply] at hut
    have ht0 : t = 0 := by
      by_contra htnz
      have hmem : ξ₂ y ∈ LinearMap.range (mvfderiv I f (inc₂ y)).toLinearMap := by
        refine ⟨(-t⁻¹) • eT.symmL ℝ (inc₂ y) u, ?_⟩
        change mvfderiv I f (inc₂ y) ((-t⁻¹) • eT.symmL ℝ (inc₂ y) u) = ξ₂ y
        rw [map_smul]
        have h1 : mvfderiv I f (inc₂ y) (eT.symmL ℝ (inc₂ y) u) = -(t • ξ₂ y) :=
          eq_neg_of_add_eq_zero_left hut
        rw [h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ htnz, one_smul]
      exact hξ_trans (inc₂ y) hmem
    rw [ht0, zero_smul, add_zero] at hut
    have hinj_f : Function.Injective (mvfderiv I f (inc₂ y)) :=
      (tangentSpaceCastModel _ _).injective.comp
        (hf_emb.isImmersion.mfderiv_injective (by simp) (inc₂ y))
    have hu_tan : eT.symmL ℝ (inc₂ y) u = 0 := hinj_f (hut.trans (map_zero _).symm)
    have hu0 : u = 0 := by
      have h0 := congrArg (eT.continuousLinearMapAt ℝ (inc₂ y)) hu_tan
      rwa [eT.continuousLinearMapAt_symmL (hinc₂_mem y), map_zero] at h0
    exact Prod.ext hu0 ht0
  let φ₂ : U₂ → StrongDual ℝ E₁ := fun y ↦ coordSnd.comp (ContinuousLinearMap.inverse (A y))
  have hφ₂_cd : ContMDiff I 𝓘(ℝ, StrongDual ℝ E₁) ∞ φ₂ := fun y ↦ by
    have hinv_at : ContMDiff I 𝓘(ℝ, E₁ →L[ℝ] EM × ℝ) ∞
        (fun z : U₂ ↦ ContinuousLinearMap.inverse (A z)) := fun z ↦
      ((hA_inv z).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp z (hA_cd z)
    exact ((ContinuousLinearMap.compL ℝ E₁ (EM × ℝ) ℝ coordSnd).contDiff.contMDiff.comp hinv_at) y
  have hφ₂_f (y : U₂) (w : TangentSpace I (inc₂ y)) : φ₂ y (mvfderiv I f (inc₂ y) w) = 0 := by
    have hw : w = eT.symmL ℝ (inc₂ y) (eT.continuousLinearMapAt ℝ (inc₂ y) w) :=
      (eT.symmL_continuousLinearMapAt (hinc₂_mem y) w).symm
    have hAw : mvfderiv I f (inc₂ y) w = A y (eT.continuousLinearMapAt ℝ (inc₂ y) w, 0) := by
      rw [hA_apply, zero_smul, add_zero, ← hw]
    have hinv := DFunLike.congr_fun (hA_inv y).inverse_comp_self
      (eT.continuousLinearMapAt ℝ (inc₂ y) w, 0)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    simp only [φ₂, ContinuousLinearMap.comp_apply, hAw, hinv]
    rfl
  have hφ₂_f₂ (y : U₂) (u : TangentSpace I y) : φ₂ y (mvfderiv I f₂ y u) = 0 := by
    have hf_md : MDiffAt f (inc₂ y) := (hf_emb.contMDiff (inc₂ y)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc₂ y := (hinc₂_cd y).mdifferentiableAt (by simp)
    change φ₂ y (mvfderiv I (f ∘ inc₂) y u) = 0
    rw [mvfderiv_comp_apply y hf_md hinc_md u]
    exact hφ₂_f y (mfderiv I I inc₂ y u)
  have hφ₂_ξ (y : U₂) : φ₂ y (ξ₂ y) = 1 := by
    have hAξ : ξ₂ y = A y (0, 1) := by
      rw [hA_apply, map_zero, map_zero, zero_add, one_smul]
    have hinv := DFunLike.congr_fun (hA_inv y).inverse_comp_self (0, 1)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    simp only [φ₂, ContinuousLinearMap.comp_apply, hAξ, hinv]
    rfl
  have hξ₂_tan (x : U₂) (v : TangentSpace I x) :
      mvfderiv I ξ₂ x v ∈ LinearMap.range (mvfderiv I f₂ x).toLinearMap := by
    have hξ_md : MDiffAt ξ (inc₂ x) := (hξ_cd (inc₂ x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc₂ x := (hinc₂_cd x).mdifferentiableAt (by simp)
    obtain ⟨w₁, hw₁⟩ := hξ_tan (inc₂ x) (mfderiv I I inc₂ x v)
    let w : TangentSpace I x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc₂ x) w₁)
    refine ⟨w, ?_⟩
    have hf_md : MDiffAt f (inc₂ x) := (hf_emb.contMDiff (inc₂ x)).mdifferentiableAt (by simp)
    have hw_eq : mfderiv I I inc₂ x w = w₁ := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc₂ x)).injective
      rw [tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub₂ x w,
        ContinuousLinearEquiv.apply_symm_apply]
    change mvfderiv I (f ∘ inc₂) x w = mvfderiv I (ξ ∘ inc₂) x v
    rw [mvfderiv_comp_apply x hf_md hinc_md w, mvfderiv_comp_apply x hξ_md hinc_md v, hw_eq]
    exact hw₁
  have hφ₂_ξ_deriv (x : U₂) (z : TangentSpace I x) : mvfderiv I φ₂ x z (ξ₂ x) = 0 := by
    have hconst : (fun y : U₂ ↦ φ₂ y (ξ₂ y)) = fun _ ↦ (1 : ℝ) := funext hφ₂_ξ
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E₁) φ₂ x :=
      (hφ₂_cd x).mdifferentiableAt (by simp)
    have hξ_md : MDifferentiableAt I 𝓘(ℝ, E₁) ξ₂ x := (hξ₂_cd x).mdifferentiableAt (by simp)
    have hd := mvfderiv_eval_clm_eq hφ_md hξ_md z
    rw [hconst, mvfderiv_const, zero_apply] at hd
    obtain ⟨w, hw⟩ := hξ₂_tan x z
    change mvfderiv I f₂ x w = mvfderiv I ξ₂ x z at hw
    rw [← hw, hφ₂_f₂ x w, add_zero] at hd
    exact hd.symm
  have haff₂ (Y : Π y : U₂, TangentSpace I y) (x : U₂) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ mvfderiv I f₂ y (Y y)) x v =
        mvfderiv I f₂ x (cov₂ Y x v) - g₂.inner x v (Y x) • ξ₂ x := by
    have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
    let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U₂ U₁ Y
    have hY₁ : MDiffAt (T% Y₁) (inc₂ x) := subOpenExtendTangent_mdiffAt hsub₂ hY
    have hinc_md : MDiffAt inc₂ x := (hinc₂_cd x).mdifferentiableAt (by simp)
    have hf_md : MDiffAt f (inc₂ x) := (hf_emb.contMDiff (inc₂ x)).mdifferentiableAt (by simp)
    obtain ⟨hg_eq, hcov_sub⟩ := subOpen_inner_cov_eq g cov hsub₂ hY v
    change mvfderiv I (fun y ↦ mvfderiv I (f ∘ inc₂) y (Y y)) x v = _
    rw [subOpen_mvfderiv_apply_eq hsub₂ hf_emb.contMDiff hY v,
      haff_D Y₁ (inc₂ x) hY₁ (mfderiv I I inc₂ x v), hg_eq, ← hcov_sub]
    change _ = mvfderiv I (f ∘ inc₂) x (cov₂ Y x v) - g₂.inner x v (Y x) • ξ (inc₂ x)
    rw [mvfderiv_comp_apply x hf_md hinc_md (cov₂ Y x v)]
  have hg₂_eq (x : U₂) (u v : TangentSpace I x) :
      g₂.inner x u v = (mvfderiv I φ₂ x v) (mvfderiv I f₂ x u) := by
    have : IsManifold I (minSmoothness ℝ 2) U₂ := IsManifold.of_le (n := ∞) (by simp)
    let U_sec : Π y : U₂, TangentSpace I y := extend EM u
    have hU_md : MDiffAt (T% U_sec) x := mdifferentiableAt_extend I EM u
    have hzero : (fun y : U₂ ↦ φ₂ y (mvfderiv I f₂ y (U_sec y))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hφ₂_f₂ y (U_sec y)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E₁) φ₂ x :=
      (hφ₂_cd x).mdifferentiableAt (by simp)
    have hfU_md : MDifferentiableAt I 𝓘(ℝ, E₁) (fun y : U₂ ↦ mvfderiv I f₂ y (U_sec y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf₂_emb.contMDiff x) (by simp) hU_md
    have hd := mvfderiv_eval_clm_eq hφ_md hfU_md v
    rw [hzero, mvfderiv_const, zero_apply, haff₂ U_sec x hU_md v, map_sub, map_smul,
      smul_eq_mul, hφ₂_f₂ x (cov₂ U_sec x v), hφ₂_ξ x, mul_one, zero_sub] at hd
    dsimp only [U_sec] at hd
    rw [extend_apply_self, g₂.symm x v u] at hd
    linarith
  have hcov₂_eq (Y : Π x : U₂, TangentSpace I x) (x : U₂) (hY : MDiffAt (T% Y) x)
      (v z : TangentSpace I x) :
      g₂.inner x (cov₂ Y x v) z =
        (mvfderiv I φ₂ x z) (mvfderiv I (fun y ↦ mvfderiv I f₂ y (Y y)) x v) := by
    rw [haff₂ Y x hY v, map_sub, map_smul, smul_eq_mul, hφ₂_ξ_deriv x z, mul_zero, sub_zero,
      ← hg₂_eq x (cov₂ Y x v) z]
  obtain ⟨U, hx₀_U, fU, φU, hLaur⟩ :=
    exists_open_lauritzen_of_contMDiff hx₀_U₂ hf₂_emb hφ₂_cd hg₂_eq hcov₂_eq
  exact ⟨U, hx₀_U, E₁, inferInstance, inferInstance, inferInstance, fU, φU,
    finrank_euclideanSpace_fin, hLaur⟩

omit [I.Boundaryless] [T2Space M] in
private lemma exists_codimTwo_conormal
    {U₁ : Opens M} {x₀ : M} (hx₀_U₁ : x₀ ∈ U₁)
    {f ξ : U₁ → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))}
    (hf_emb : Manifold.IsSmoothEmbedding I
      𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ f)
    (hξ_cd : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))) ∞ ξ)
    (h_trans : ∀ x : U₁, LinearIndependent ℝ ![ξ x, f x] ∧
      Disjoint (LinearMap.range (mvfderiv I f x).toLinearMap)
        (Submodule.span ℝ
          ({ξ x, f x} : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)))))) :
    ∃ (U₂ : Opens M), x₀ ∈ U₂ ∧ ∃ hsub₂ : (U₂ : Set M) ⊆ U₁,
      ∃ φ₂ : U₂ → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))),
        ContMDiff I 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2)))) ∞ φ₂ ∧
        (∀ (y : U₂) (u : TangentSpace I y),
          φ₂ y (mvfderiv I (f ∘ fun z : U₂ ↦ ⟨z.1, hsub₂ z.2⟩) y u) = 0) ∧
        (∀ y : U₂, φ₂ y (ξ ⟨y.1, hsub₂ y.2⟩) = 1) ∧
        (∀ y : U₂, φ₂ y (f ⟨y.1, hsub₂ y.2⟩) = 0) := by
  let E₂ := EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))
  let x₀' : U₁ := ⟨x₀, hx₀_U₁⟩
  let eT := trivializationAt EM (TangentSpace I : U₁ → Type _) x₀'
  let U₂_set : Set M := (Subtype.val : U₁ → M) '' eT.baseSet
  have hU₂_open : IsOpen U₂_set := U₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ eT.open_baseSet
  let U₂ : Opens M := ⟨U₂_set, hU₂_open⟩
  have hx₀_U₂ : x₀ ∈ U₂ :=
    ⟨x₀', FiberBundle.mem_baseSet_trivializationAt EM (TangentSpace I : U₁ → Type _) x₀', rfl⟩
  have hsub₂ : (U₂ : Set M) ⊆ U₁ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let inc₂ : U₂ → U₁ := fun y ↦ ⟨y.1, hsub₂ y.2⟩
  have hinc₂_cd : ContMDiff I I ∞ inc₂ :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc₂).mp contMDiff_subtype_val
  have hinc₂_mem (y : U₂) : inc₂ y ∈ eT.baseSet := by
    obtain ⟨z, hz, hyz⟩ := y.2
    have hinc_eq : inc₂ y = z := Subtype.ext hyz.symm
    rwa [hinc_eq]
  let f₂ : U₂ → E₂ := f ∘ inc₂
  let ξ₂ : U₂ → E₂ := ξ ∘ inc₂
  have hf₂_cd : ContMDiff I 𝓘(ℝ, E₂) ∞ f₂ := hf_emb.contMDiff.comp hinc₂_cd
  have hξ₂_cd : ContMDiff I 𝓘(ℝ, E₂) ∞ ξ₂ := hξ_cd.comp hinc₂_cd
  let b := Module.finBasis ℝ EM
  let coordFst (i : Fin (Module.finrank ℝ EM)) : (EM × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp (ContinuousLinearMap.fst ℝ EM (ℝ × ℝ))
  let coordT1 : (EM × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ EM (ℝ × ℝ))
  let coordT2 : (EM × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ EM (ℝ × ℝ))
  let A (y : U₂) : (EM × (ℝ × ℝ)) →L[ℝ] E₂ :=
    (∑ i, (coordFst i).smulRight (mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y)))) +
      coordT1.smulRight (ξ₂ y) + coordT2.smulRight (f₂ y)
  have hA_apply (y : U₂) (u : EM) (t₁ t₂ : ℝ) :
      A y (u, (t₁, t₂)) = mvfderiv I f (inc₂ y) (eT.symmL ℝ (inc₂ y) u) +
        t₁ • ξ₂ y + t₂ • f₂ y := by
    have hfr : eT.symmL ℝ (inc₂ y) u = ∑ i, b.coord i u • eT.localFrame b i (inc₂ y) := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum, map_smul, TauCeti.Manifold.symmL_basis_eq_localFrame b (hinc₂_mem y),
        Basis.coord_apply]
    simp only [A, add_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      LinearMap.coe_toContinuousLinearMap', coordFst, coordT1, coordT2]
    rw [hfr, map_sum]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ ((mvfderiv I f (inc₂ y)).map_smul _ _).symm
  have hA_cd : ContMDiff I 𝓘(ℝ, (EM × (ℝ × ℝ)) →L[ℝ] E₂) ∞ A := by
    have hterm (i : Fin (Module.finrank ℝ EM)) :
        ContMDiff I 𝓘(ℝ, (EM × (ℝ × ℝ)) →L[ℝ] E₂) ∞
          (fun y : U₂ ↦
            (coordFst i).smulRight (mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y)))) := by
      have hloc : ContMDiff I I.tangent ∞
          (fun y : U₂ ↦ TotalSpace.mk' EM (inc₂ y) (eT.localFrame b i (inc₂ y))) := by
        intro y
        have hloc_on : ContMDiffWithinAt I I.tangent ∞
            (fun w : U₁ ↦ TotalSpace.mk' EM w (eT.localFrame b i w)) eT.baseSet (inc₂ y) :=
          eT.contMDiffOn_localFrame_baseSet ∞ b i (inc₂ y) (hinc₂_mem y)
        exact (hloc_on.contMDiffAt (eT.open_baseSet.mem_nhds (hinc₂_mem y))).comp y (hinc₂_cd y)
      have hmvf : ContMDiff I 𝓘(ℝ, E₂) ∞
          (fun y : U₂ ↦ mvfderiv I f (inc₂ y) (eT.localFrame b i (inc₂ y))) :=
        (hf_emb.contMDiff.contMDiff_mvfderiv_apply (by simp)).comp hloc
      exact (ContinuousLinearMap.smulRightL ℝ (EM × (ℝ × ℝ)) E₂
        (coordFst i)).contDiff.contMDiff.comp hmvf
    have hT1 :=
      (ContinuousLinearMap.smulRightL ℝ (EM × (ℝ × ℝ)) E₂ coordT1).contDiff.contMDiff.comp hξ₂_cd
    have hT2 :=
      (ContinuousLinearMap.smulRightL ℝ (EM × (ℝ × ℝ)) E₂ coordT2).contDiff.contMDiff.comp hf₂_cd
    exact ((ContMDiff.sum fun i _ ↦ hterm i).add hT1).add hT2
  have hA_inv (y : U₂) : (A y).IsInvertible := by
    have hdim : Module.finrank ℝ (EM × (ℝ × ℝ)) = Module.finrank ℝ E₂ := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    refine isInvertible_of_injective_of_finrank_eq hdim ?_
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, ⟨t₁, t₂⟩⟩ hut
    rw [hA_apply] at hut
    obtain ⟨hli, hdisj⟩ := h_trans (inc₂ y)
    let w := mvfderiv I f (inc₂ y) (eT.symmL ℝ (inc₂ y) u)
    have hw_eq : w = (-t₁) • ξ (inc₂ y) + (-t₂) • f (inc₂ y) := by
      change w = (-t₁) • ξ₂ y + (-t₂) • f₂ y
      rw [neg_smul, neg_smul, ← neg_add]
      exact eq_neg_of_add_eq_zero_left (by simpa only [w, add_assoc] using hut)
    have hw_range : w ∈ LinearMap.range (mvfderiv I f (inc₂ y)).toLinearMap := ⟨_, rfl⟩
    have hw_span : w ∈ Submodule.span ℝ ({ξ (inc₂ y), f (inc₂ y)} : Set E₂) := by
      rw [hw_eq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hw0 : w = 0 := Submodule.disjoint_def.mp hdisj w hw_range hw_span
    have hinj_f : Function.Injective (mvfderiv I f (inc₂ y)) :=
      (tangentSpaceCastModel _ _).injective.comp
        (hf_emb.isImmersion.mfderiv_injective (by simp) (inc₂ y))
    have hu_tan : eT.symmL ℝ (inc₂ y) u = 0 := hinj_f (hw0.trans (map_zero _).symm)
    have hu0 : u = 0 := by
      have h0 := congrArg (eT.continuousLinearMapAt ℝ (inc₂ y)) hu_tan
      rwa [eT.continuousLinearMapAt_symmL (hinc₂_mem y), map_zero] at h0
    have hsum0 : ∑ i : Fin 2, ![-t₁, -t₂] i • ![ξ (inc₂ y), f (inc₂ y)] i = 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact hw_eq.symm.trans hw0
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![-t₁, -t₂] hsum0
    have ht1 : t₁ = 0 := neg_eq_zero.mp (hcoeff 0)
    have ht2 : t₂ = 0 := neg_eq_zero.mp (hcoeff 1)
    exact Prod.ext hu0 (Prod.ext ht1 ht2)
  let φ₂ : U₂ → StrongDual ℝ E₂ := fun y ↦ coordT1.comp (ContinuousLinearMap.inverse (A y))
  have hφ₂_cd : ContMDiff I 𝓘(ℝ, StrongDual ℝ E₂) ∞ φ₂ := fun y ↦ by
    have hinv_at : ContMDiff I 𝓘(ℝ, E₂ →L[ℝ] EM × (ℝ × ℝ)) ∞
        (fun z : U₂ ↦ ContinuousLinearMap.inverse (A z)) := fun z ↦
      ((hA_inv z).contDiffAt_map_inverse (n := ∞)).contMDiffAt.comp z (hA_cd z)
    exact ((ContinuousLinearMap.compL ℝ E₂ (EM × (ℝ × ℝ)) ℝ coordT1).contDiff.contMDiff.comp
      hinv_at) y
  have hφ₂_f (y : U₂) (w : TangentSpace I (inc₂ y)) : φ₂ y (mvfderiv I f (inc₂ y) w) = 0 := by
    have hw : w = eT.symmL ℝ (inc₂ y) (eT.continuousLinearMapAt ℝ (inc₂ y) w) :=
      (eT.symmL_continuousLinearMapAt (hinc₂_mem y) w).symm
    have hAw : mvfderiv I f (inc₂ y) w = A y (eT.continuousLinearMapAt ℝ (inc₂ y) w, (0, 0)) := by
      rw [hA_apply, zero_smul, zero_smul, add_zero, add_zero, ← hw]
    have hinv := DFunLike.congr_fun (hA_inv y).inverse_comp_self
      (eT.continuousLinearMapAt ℝ (inc₂ y) w, (0, 0))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    simp only [φ₂, ContinuousLinearMap.comp_apply, hAw, hinv]
    rfl
  refine ⟨U₂, hx₀_U₂, hsub₂, φ₂, hφ₂_cd, ?_, ?_, ?_⟩
  · intro y u
    have hf_md : MDiffAt f (inc₂ y) := (hf_emb.contMDiff (inc₂ y)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc₂ y := (hinc₂_cd y).mdifferentiableAt (by simp)
    change φ₂ y (mvfderiv I (f ∘ inc₂) y u) = 0
    rw [mvfderiv_comp_apply y hf_md hinc_md u]
    exact hφ₂_f y (mfderiv I I inc₂ y u)
  · intro y
    change φ₂ y (ξ₂ y) = 1
    have hAξ : ξ₂ y = A y (0, (1, 0)) := by
      rw [hA_apply, map_zero, map_zero, zero_add, one_smul, zero_smul, add_zero]
    have hinv := DFunLike.congr_fun (hA_inv y).inverse_comp_self (0, (1, 0))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    simp only [φ₂, ContinuousLinearMap.comp_apply, hAξ, hinv]
    rfl
  · intro y
    change φ₂ y (f₂ y) = 0
    have hAf : f₂ y = A y (0, (0, 1)) := by
      rw [hA_apply, map_zero, map_zero, zero_smul, zero_add, zero_add, one_smul]
    have hinv := DFunLike.congr_fun (hA_inv y).inverse_comp_self (0, (0, 1))
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hinv
    simp only [φ₂, ContinuousLinearMap.comp_apply, hAf, hinv]
    rfl

/-- Codimension-2 case of `Theorem 1.2` (§2.5 of `arXiv:2103.10102`): a statistical
manifold admitting a local equiaffine embedding into `ℝ^{n+2}` (with transverse position vector
field) is locally embeddable into a flat statistical manifold of dimension `n + 2`. -/
theorem affine_codim_two
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (h : IsLocallyCodimTwoAffineEmbeddable g cov) :
    IsLocallyEmbeddableToFlat.{v} g cov (Module.finrank ℝ EM + 2) := by
  refine (equivalence g cov (Module.finrank ℝ EM + 2)).mpr ?_
  rw [isLocallyLauritzenEmbeddable_def]
  intro x₀
  obtain ⟨U₁, hx₀_U₁, f, ξ, hAff⟩ := (isLocallyCodimTwoAffineEmbeddable_def g cov).mp h x₀
  obtain ⟨hf_emb, hξ_cd, h_trans, ⟨k, haff_D⟩, hξ_tan⟩ :=
    (isCodimTwoAffineEmbedding_def (g.restrictOpenTangentSpace U₁)
      (restrictOpenCovariantDerivative cov U₁) f ξ).mp hAff
  let E₂ := EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + 2))
  obtain ⟨U₂, hx₀_U₂, hsub₂, φ₂, hφ₂_cd, hφ₂_f₂_raw, hφ₂_ξ_raw, hφ₂_pos_raw⟩ :=
    exists_codimTwo_conormal hx₀_U₁ hf_emb hξ_cd h_trans
  let inc₂ : U₂ → U₁ := fun y ↦ ⟨y.1, hsub₂ y.2⟩
  have hinc₂_cd : ContMDiff I I ∞ inc₂ :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc₂).mp contMDiff_subtype_val
  let f₂ : U₂ → E₂ := f ∘ inc₂
  let ξ₂ : U₂ → E₂ := ξ ∘ inc₂
  let g₂ := g.restrictOpenTangentSpace U₂
  let cov₂ := restrictOpenCovariantDerivative cov U₂
  have hφ₂_f₂ (y : U₂) (u : TangentSpace I y) : φ₂ y (mvfderiv I f₂ y u) = 0 :=
    hφ₂_f₂_raw y u
  have hφ₂_ξ (y : U₂) : φ₂ y (ξ₂ y) = 1 := hφ₂_ξ_raw y
  have hφ₂_pos (y : U₂) : φ₂ y (f₂ y) = 0 := hφ₂_pos_raw y
  have hf₂_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E₂) ∞ f₂ :=
    isSmoothEmbedding_subOpen hsub₂ hf_emb
  have hξ₂_cd : ContMDiff I 𝓘(ℝ, E₂) ∞ ξ₂ := hξ_cd.comp hinc₂_cd
  have hφ₂_pos_deriv (x : U₂) (z : TangentSpace I x) : mvfderiv I φ₂ x z (f₂ x) = 0 := by
    have hzero : (fun y : U₂ ↦ φ₂ y (f₂ y)) = fun _ ↦ (0 : ℝ) := funext hφ₂_pos
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E₂) φ₂ x :=
      (hφ₂_cd x).mdifferentiableAt (by simp)
    have hf_md : MDifferentiableAt I 𝓘(ℝ, E₂) f₂ x :=
      (hf₂_emb.contMDiff x).mdifferentiableAt (by simp)
    have hd := mvfderiv_eval_clm_eq hφ_md hf_md z
    rw [hzero, mvfderiv_const, zero_apply, hφ₂_f₂ x z, add_zero] at hd
    exact hd.symm
  have hξ₂_tan (x : U₂) (v : TangentSpace I x) :
      mvfderiv I ξ₂ x v ∈
        LinearMap.range (mvfderiv I f₂ x).toLinearMap ⊔ Submodule.span ℝ ({f₂ x} : Set E₂) := by
    have hξ_md : MDiffAt ξ (inc₂ x) := (hξ_cd (inc₂ x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc₂ x := (hinc₂_cd x).mdifferentiableAt (by simp)
    have hmem := hξ_tan (inc₂ x) (mfderiv I I inc₂ x v)
    obtain ⟨a, ha, b₀, hb₀, hab⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨w₁, hw₁⟩ := ha
    let w : TangentSpace I x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc₂ x) w₁)
    have hf_md : MDiffAt f (inc₂ x) := (hf_emb.contMDiff (inc₂ x)).mdifferentiableAt (by simp)
    have hw_eq : mfderiv I I inc₂ x w = w₁ := by
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc₂ x)).injective
      rw [tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub₂ x w,
        ContinuousLinearEquiv.apply_symm_apply]
    have ha' : a = mvfderiv I f₂ x w := by
      change a = mvfderiv I (f ∘ inc₂) x w
      rw [mvfderiv_comp_apply x hf_md hinc_md w, hw_eq]
      exact hw₁.symm
    change mvfderiv I (ξ ∘ inc₂) x v ∈ _
    rw [mvfderiv_comp_apply x hξ_md hinc_md v, ← hab, ha']
    exact Submodule.add_mem_sup ⟨w, rfl⟩ hb₀
  have hφ₂_ξ_deriv (x : U₂) (z : TangentSpace I x) : mvfderiv I φ₂ x z (ξ₂ x) = 0 := by
    have hconst : (fun y : U₂ ↦ φ₂ y (ξ₂ y)) = fun _ ↦ (1 : ℝ) := funext hφ₂_ξ
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E₂) φ₂ x :=
      (hφ₂_cd x).mdifferentiableAt (by simp)
    have hξ_md : MDifferentiableAt I 𝓘(ℝ, E₂) ξ₂ x := (hξ₂_cd x).mdifferentiableAt (by simp)
    have hd := mvfderiv_eval_clm_eq hφ_md hξ_md z
    rw [hconst, mvfderiv_const, zero_apply] at hd
    obtain ⟨a, ha, b₀, hb₀, hab⟩ := Submodule.mem_sup.mp (hξ₂_tan x z)
    obtain ⟨w, hw⟩ := ha
    change mvfderiv I f₂ x w = a at hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb₀
    have hval : φ₂ x (mvfderiv I ξ₂ x z) = 0 := by
      rw [← hab, map_add, ← hw, hφ₂_f₂ x w, map_smul, hφ₂_pos x, smul_zero, add_zero]
    rw [hval, add_zero] at hd
    exact hd.symm
  have haff₂ (Y : Π y : U₂, TangentSpace I y) (x : U₂) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      ∃ c : ℝ, mvfderiv I (fun y ↦ mvfderiv I f₂ y (Y y)) x v =
        mvfderiv I f₂ x (cov₂ Y x v) - g₂.inner x v (Y x) • ξ₂ x - c • f₂ x := by
    have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
    let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U₂ U₁ Y
    have hY₁ : MDiffAt (T% Y₁) (inc₂ x) := subOpenExtendTangent_mdiffAt hsub₂ hY
    have hinc_md : MDiffAt inc₂ x := (hinc₂_cd x).mdifferentiableAt (by simp)
    have hf_md : MDiffAt f (inc₂ x) := (hf_emb.contMDiff (inc₂ x)).mdifferentiableAt (by simp)
    obtain ⟨hg_eq, hcov_sub⟩ := subOpen_inner_cov_eq g cov hsub₂ hY v
    refine ⟨k (inc₂ x) (mfderiv I I inc₂ x v) (Y₁ (inc₂ x)), ?_⟩
    change mvfderiv I (fun y ↦ mvfderiv I (f ∘ inc₂) y (Y y)) x v = _
    rw [subOpen_mvfderiv_apply_eq hsub₂ hf_emb.contMDiff hY v,
      haff_D Y₁ (inc₂ x) hY₁ (mfderiv I I inc₂ x v),
      hg_eq, ← hcov_sub]
    change _ = mvfderiv I (f ∘ inc₂) x (cov₂ Y x v) - g₂.inner x v (Y x) • ξ (inc₂ x) -
      _ • f (inc₂ x)
    rw [mvfderiv_comp_apply x hf_md hinc_md (cov₂ Y x v)]
  have hg₂_eq (x : U₂) (u v : TangentSpace I x) :
      g₂.inner x u v = (mvfderiv I φ₂ x v) (mvfderiv I f₂ x u) := by
    have : IsManifold I (minSmoothness ℝ 2) U₂ := IsManifold.of_le (n := ∞) (by simp)
    let U_sec : Π y : U₂, TangentSpace I y := extend EM u
    have hU_md : MDiffAt (T% U_sec) x := mdifferentiableAt_extend I EM u
    have hzero : (fun y : U₂ ↦ φ₂ y (mvfderiv I f₂ y (U_sec y))) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ hφ₂_f₂ y (U_sec y)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ E₂) φ₂ x :=
      (hφ₂_cd x).mdifferentiableAt (by simp)
    have hfU_md : MDifferentiableAt I 𝓘(ℝ, E₂) (fun y : U₂ ↦ mvfderiv I f₂ y (U_sec y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf₂_emb.contMDiff x) (by simp) hU_md
    obtain ⟨c, hc⟩ := haff₂ U_sec x hU_md v
    have hd := mvfderiv_eval_clm_eq hφ_md hfU_md v
    rw [hzero, mvfderiv_const, zero_apply, hc, map_sub, map_sub, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, hφ₂_f₂ x (cov₂ U_sec x v), hφ₂_ξ x, hφ₂_pos x,
      mul_one, mul_zero, sub_zero, zero_sub] at hd
    dsimp only [U_sec] at hd
    rw [extend_apply_self, g₂.symm x v u] at hd
    linarith
  have hcov₂_eq (Y : Π x : U₂, TangentSpace I x) (x : U₂) (hY : MDiffAt (T% Y) x)
      (v z : TangentSpace I x) :
      g₂.inner x (cov₂ Y x v) z =
        (mvfderiv I φ₂ x z) (mvfderiv I (fun y ↦ mvfderiv I f₂ y (Y y)) x v) := by
    obtain ⟨c, hc⟩ := haff₂ Y x hY v
    rw [hc, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      hφ₂_ξ_deriv x z, hφ₂_pos_deriv x z, mul_zero, mul_zero, sub_zero, sub_zero,
      ← hg₂_eq x (cov₂ Y x v) z]
  obtain ⟨U, hx₀_U, fU, φU, hLaur⟩ :=
    exists_open_lauritzen_of_contMDiff hx₀_U₂ hf₂_emb hφ₂_cd hg₂_eq hcov₂_eq
  exact ⟨U, hx₀_U, E₂, inferInstance, inferInstance, inferInstance, fU, φU,
    finrank_euclideanSpace_fin, hLaur⟩

/-- Equiaffine embeddings of codimension `1` or `2` induce local statistical embeddings into flat
statistical manifolds of the same ambient dimension (`Theorem 1.2`, §2.5 of
`arXiv:2103.10102`). -/
theorem affine
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    (h : (r = 1 ∧ IsLocallyCodimOneAffineEmbeddable g cov) ∨
      (r = 2 ∧ IsLocallyCodimTwoAffineEmbeddable g cov)) :
    IsLocallyEmbeddableToFlat.{v} g cov (Module.finrank ℝ EM + r) := by
  rcases h with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · exact affine_codim_one g cov h1
  · exact affine_codim_two g cov h2

end AffineTheorems

end Papers.arxiv_2103_10102
