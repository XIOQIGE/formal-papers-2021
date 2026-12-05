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

public import Papers.arxiv_2103_10102.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction

/-!
# Transport and Open Restriction for Lauritzen Embeddings

Infrastructure for transporting `IsLauritzenEmbedding` across continuous linear equivalences and
restricting smooth and Lauritzen embeddings to open subsets of `M` (`arXiv:2103.10102v1`, §2.4).

## Source correspondence

- `dualLinearEquiv`, `prodDualEquiv`: canonical dual and product-dual continuous linear
  equivalences.
- `isSmoothEmbedding_clmEquiv_comp`, `isSmoothEmbedding_subOpen`: composition with a continuous
  linear equivalence and open-subset restriction for `C^∞` smooth embeddings.
- `isLauritzenEmbedding_clmEquiv_comp`, `isLauritzenEmbedding_subOpen`: transport across
  `V ≃L[ℝ] W` and open-subset restriction on `U ⊆ U₁` for `IsLauritzenEmbedding` (§2.4).
- `subOpenExtendTangent`, `restrictOpenCovariantDerivative_subOpen_eq`: tangent-section extension
  and open-restriction covariant derivative comparison between nested opens `U ⊆ U₁`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section LinearEquivs

/-- Canonical continuous linear equivalence `V^* ≃L[ℝ] W^*` contravariantly induced by
`e : V ≃L[ℝ] W`. -/
def dualLinearEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) :
    StrongDual ℝ V ≃L[ℝ] StrongDual ℝ W where
  toLinearEquiv :=
    { toFun := fun φ ↦ φ.comp e.symm.toContinuousLinearMap
      map_add' := fun φ₁ φ₂ ↦ by ext w; simp
      map_smul' := fun c φ ↦ by ext w; simp
      invFun := fun ψ ↦ ψ.comp e.toContinuousLinearMap
      left_inv := fun φ ↦ by ext v; simp
      right_inv := fun ψ ↦ by ext w; simp }
  continuous_toFun :=
    (ContinuousLinearMap.precomp ℝ (e.symm : W →L[ℝ] V) :
      StrongDual ℝ V →L[ℝ] StrongDual ℝ W).continuous
  continuous_invFun :=
    (ContinuousLinearMap.precomp ℝ (e : V →L[ℝ] W) :
      StrongDual ℝ W →L[ℝ] StrongDual ℝ V).continuous

/-- Evaluation formula for `dualLinearEquiv`. -/
@[simp]
theorem dualLinearEquiv_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) (φ : StrongDual ℝ V) (w : W) :
    dualLinearEquiv e φ w = φ (e.symm w) := by
  rw [dualLinearEquiv]
  rfl

/-- Canonical continuous linear equivalence `(V₁^* × V₂^*) ≃L[ℝ] (V₁ × V₂)^*`. -/
def prodDualEquiv (V₁ V₂ : Type*) [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] :
    (StrongDual ℝ V₁ × StrongDual ℝ V₂) ≃L[ℝ] StrongDual ℝ (V₁ × V₂) :=
  let toMap : (StrongDual ℝ V₁ × StrongDual ℝ V₂) →L[ℝ] StrongDual ℝ (V₁ × V₂) :=
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.fst ℝ V₁ V₂) :
      StrongDual ℝ V₁ →L[ℝ] StrongDual ℝ (V₁ × V₂)).comp
        (ContinuousLinearMap.fst ℝ (StrongDual ℝ V₁) (StrongDual ℝ V₂))) +
    ((ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.snd ℝ V₁ V₂) :
      StrongDual ℝ V₂ →L[ℝ] StrongDual ℝ (V₁ × V₂)).comp
        (ContinuousLinearMap.snd ℝ (StrongDual ℝ V₁) (StrongDual ℝ V₂)))
  let invMap : StrongDual ℝ (V₁ × V₂) →L[ℝ] (StrongDual ℝ V₁ × StrongDual ℝ V₂) :=
    (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ V₁ V₂) :
      StrongDual ℝ (V₁ × V₂) →L[ℝ] StrongDual ℝ V₁).prod
      (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ V₁ V₂) :
        StrongDual ℝ (V₁ × V₂) →L[ℝ] StrongDual ℝ V₂)
  { toFun := toMap
    map_add' := fun x y ↦ toMap.map_add x y
    map_smul' := fun c x ↦ toMap.map_smul c x
    invFun := invMap
    left_inv := fun l ↦ by
      refine Prod.ext ?_ ?_
      · ext v
        change l.1 (v, 0).1 + l.2 (v, 0).2 = l.1 v
        simp
      · ext w
        change l.1 (0, w).1 + l.2 (0, w).2 = l.2 w
        simp
    right_inv := fun L ↦ by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rcases v with ⟨v₁, v₂⟩
      change L (v₁, 0) + L (0, v₂) = L (v₁, v₂)
      rw [← L.map_add, Prod.mk_add_mk, add_zero, zero_add]
    continuous_toFun := toMap.continuous
    continuous_invFun := invMap.continuous }

/-- Evaluation formula for `prodDualEquiv`. -/
@[simp]
theorem prodDualEquiv_apply {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂]
    (l : StrongDual ℝ V₁ × StrongDual ℝ V₂) (v : V₁ × V₂) :
    prodDualEquiv V₁ V₂ l v = l.1 v.1 + l.2 v.2 := by
  rw [prodDualEquiv]
  rfl

end LinearEquivs

section EmbeddingAndTransport

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- Composing a `C^∞` smooth embedding `M → V` with a continuous linear equivalence `e : V ≃L[ℝ] W`
yields a `C^∞` smooth embedding `M → W`. -/
theorem isSmoothEmbedding_clmEquiv_comp
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (e : V ≃L[ℝ] W) {f : M → V} (hf : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ f) :
    Manifold.IsSmoothEmbedding I 𝓘(ℝ, W) ∞ (e ∘ f) := by
  refine ⟨?_, e.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := hf.isImmersion.complement) fun x ↦ ?_
  have hx := hf.isImmersion.isImmersionOfComplement_complement x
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

/-- Transporting a Lauritzen statistical embedding `(f, φ) : M → V × V^*` across a continuous
linear equivalence `e : V ≃L[ℝ] W` preserves `IsLauritzenEmbedding`. -/
theorem isLauritzenEmbedding_clmEquiv_comp
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {f : M → V} {φ : M → StrongDual ℝ V} (h : IsLauritzenEmbedding g cov f φ)
    (e : V ≃L[ℝ] W) :
    IsLauritzenEmbedding g cov (e ∘ f) (dualLinearEquiv e ∘ φ) := by
  obtain ⟨hf_emb, hφ_emb, hg_eq, hcov_eq⟩ := (isLauritzenEmbedding_def g cov f φ).mp h
  rw [isLauritzenEmbedding_def]
  refine ⟨isSmoothEmbedding_clmEquiv_comp e hf_emb,
    isSmoothEmbedding_clmEquiv_comp (dualLinearEquiv e) hφ_emb, ?_, ?_⟩
  · intro x u v
    have hf_md : MDifferentiableAt I 𝓘(ℝ, V) f x :=
      (hf_emb.contMDiff x).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ x :=
      (hφ_emb.contMDiff x).mdifferentiableAt (by simp)
    rw [show (e ∘ f) = (e : V →L[ℝ] W) ∘ f from rfl,
      show (dualLinearEquiv e ∘ φ) =
        (dualLinearEquiv e : StrongDual ℝ V →L[ℝ] StrongDual ℝ W) ∘ φ from rfl,
      (e : V →L[ℝ] W).mvfderiv_comp_apply hf_md u,
      (dualLinearEquiv e : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).mvfderiv_comp_apply hφ_md v]
    change g.inner x u v =
      dualLinearEquiv e (mvfderiv I φ x v) (e (mvfderiv I f x u))
    rw [dualLinearEquiv_apply, e.symm_apply_apply]
    exact hg_eq x u v
  · intro Y x hY v z
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ x :=
      (hφ_emb.contMDiff x).mdifferentiableAt (by simp)
    have hfY_md : MDifferentiableAt I 𝓘(ℝ, V) (fun y ↦ mvfderiv I f y (Y y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf_emb.contMDiff x) (by simp) hY
    have hev : (fun y ↦ mvfderiv I (e ∘ f) y (Y y)) =
        fun y ↦ e (mvfderiv I f y (Y y)) := funext fun y ↦ by
      have hfy : MDifferentiableAt I 𝓘(ℝ, V) f y :=
        (hf_emb.contMDiff y).mdifferentiableAt (by simp)
      exact (e : V →L[ℝ] W).mvfderiv_comp_apply hfy (Y y)
    rw [hev, show (fun y ↦ e (mvfderiv I f y (Y y))) = (e : V →L[ℝ] W) ∘
        fun y ↦ mvfderiv I f y (Y y) from rfl,
      (e : V →L[ℝ] W).mvfderiv_comp_apply hfY_md v,
      show (dualLinearEquiv e ∘ φ) =
        (dualLinearEquiv e : StrongDual ℝ V →L[ℝ] StrongDual ℝ W) ∘ φ from rfl,
      (dualLinearEquiv e : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).mvfderiv_comp_apply hφ_md z]
    change g.inner x (cov Y x v) z =
      dualLinearEquiv e (mvfderiv I φ x z) (e (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v))
    rw [dualLinearEquiv_apply, e.symm_apply_apply]
    exact hcov_eq Y x hY v z

end EmbeddingAndTransport

section SubOpenLauritzen

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

/-- Restricting a `C^∞` smooth embedding `f : U₁ → S` from an open subset `U₁ : Opens M` to a
smaller open subset `U ⊆ U₁` yields a `C^∞` smooth embedding `U → S`. -/
theorem isSmoothEmbedding_subOpen
    {EN HN S : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
    [TopologicalSpace S] [ChartedSpace HN S]
    {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {f : U₁ → S} (hf : Manifold.IsSmoothEmbedding I J ∞ f) :
    Manifold.IsSmoothEmbedding I J ∞ (fun x : U ↦ f ⟨(x : M), hsub x.2⟩) := by
  let U' : Opens U₁ := ⟨(Subtype.val : U₁ → M) ⁻¹' (U : Set M),
    U.isOpen.preimage continuous_subtype_val⟩
  have hinc_cd : ContMDiff I I ∞ (fun x : U ↦ (⟨⟨x.1, hsub x.2⟩, x.2⟩ : U')) :=
    (ContMDiff.subtypeVal_comp_iff U' (fun x : U ↦ (⟨⟨x.1, hsub x.2⟩, x.2⟩ : U'))).mp
      ((ContMDiff.subtypeVal_comp_iff U₁ (fun x : U ↦ (⟨x.1, hsub x.2⟩ : U₁))).mp
        contMDiff_subtype_val)
  have hinv_cd : ContMDiff I I ∞ (fun y : U' ↦ (⟨y.1.1, y.2⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff U (fun y : U' ↦ (⟨y.1.1, y.2⟩ : U))).mp
      ((contMDiff_subtype_val (I := I) (U := U₁)).comp (contMDiff_subtype_val (I := I) (U := U')))
  let e : U ≃ₘ^∞⟮I, I⟯ U' :=
    { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      contMDiff_toFun := hinc_cd
      contMDiff_invFun := hinv_cd }
  change Manifold.IsSmoothEmbedding I J ∞ ((f ∘ (Subtype.val : U' → U₁)) ∘ e)
  exact TauCeti.isSmoothEmbedding_comp_isLocalDiffeomorph e.isLocalDiffeomorph
    e.toHomeomorph.isEmbedding (hf.comp_subtypeVal U')

omit [IsManifold I ∞ M] in
/-- Tangent-space compatibility for the inclusion `inc : U → U₁` of nested open subsets
`U ⊆ U₁ : Opens M`. -/
theorem tangentSpaceOpenEquiv_subOpen_inc_mfderiv {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    (x : U) (v : TangentSpace I x) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (⟨x.1, hsub x.2⟩ : U₁)
        (mfderiv I I (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x v) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v := by
  have hinc_cd : ContMDiff I I ∞ (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) :=
    (ContMDiff.subtypeVal_comp_iff U₁ (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁))).mp
      contMDiff_subtype_val
  have hsub₁ : MDiffAt (Subtype.val : U₁ → M) (⟨x.1, hsub x.2⟩ : U₁) :=
    contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have hinc_md : MDiffAt (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x :=
    (hinc_cd x).mdifferentiableAt (by simp)
  calc
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (⟨x.1, hsub x.2⟩ : U₁)
        (mfderiv I I (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x v)
      = mfderiv I I (Subtype.val : U₁ → M) (⟨x.1, hsub x.2⟩ : U₁)
          (mfderiv I I (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x v) := by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        rfl
    _ = mfderiv I I ((Subtype.val : U₁ → M) ∘ fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x v :=
        (mfderiv_comp_apply x hsub₁ hinc_md v).symm
    _ = mfderiv I I (Subtype.val : U → M) x v := rfl
    _ = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v := by
        rw [TauCeti.Manifold.mfderiv_subtype_val]
        rfl

/-- Zero-extension of a tangent vector field on `U : Opens M` to a larger open subset
`U₁ : Opens M` (`U ⊆ U₁`) via `TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
def subOpenExtendTangent (U U₁ : Opens M) (σ : Π x : U, TangentSpace I x) :
    Π w : U₁, TangentSpace I w := fun w ↦ by
  classical
  exact if h : (w : M) ∈ U then
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w).symm
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, h⟩ (σ ⟨w.1, h⟩))
  else 0

omit [IsManifold I ∞ M] in
/-- On `x : U` (with `(U : Set M) ⊆ U₁`), `subOpenExtendTangent U U₁ σ` equals the pushforward
along `inc : U → U₁`. -/
theorem subOpenExtendTangent_inc {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    (σ : Π x : U, TangentSpace I x) (x : U) :
    subOpenExtendTangent U U₁ σ ⟨x.1, hsub x.2⟩ =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (⟨x.1, hsub x.2⟩ : U₁)).symm
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (σ x)) := by
  classical
  dsimp only [subOpenExtendTangent]
  split_ifs with h
  · rfl
  · exact absurd x.2 h

/-- `subOpenExtendTangent U U₁ σ` is differentiable at `⟨x.1, hsub x.2⟩` whenever `σ` is
differentiable at `x : U`. -/
theorem subOpenExtendTangent_mdiffAt {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {σ : Π y : U, TangentSpace I y} {x : U} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (subOpenExtendTangent U U₁ σ)) (⟨x.1, hsub x.2⟩ : U₁) := by
  let x₁ : U₁ := ⟨x.1, hsub x.2⟩
  let eU := trivializationAt EM (TangentSpace I : U → Type _) x
  let eU₁ := trivializationAt EM (TangentSpace I : U₁ → Type _) x₁
  have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x
  have hxU₁ : x₁ ∈ eU₁.baseSet :=
    mem_baseSet_trivializationAt EM (TangentSpace I : U₁ → Type _) x₁
  let invInc_fun : U₁ → U := fun w ↦ by
    classical exact if h : w.1 ∈ U then ⟨w.1, h⟩ else x
  have hinv_md : MDiffAt invInc_fun x₁ := by
    refine (TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff (I := I) (J := I)
      (f := invInc_fun) (x := x₁)).mp ?_
    have hev_U₁ : (Subtype.val : U₁ → M) ⁻¹' (U : Set M) ∈ 𝓝 x₁ :=
      (U.isOpen.preimage continuous_subtype_val).mem_nhds x.2
    refine contMDiff_subtype_val.contMDiffAt.mdifferentiableAt one_ne_zero
      |>.congr_of_eventuallyEq ?_
    filter_upwards [hev_U₁] with w hw
    classical
    change (if h : w.1 ∈ U then (⟨w.1, h⟩ : U) else x).1 = w.1
    split_ifs with h
    · rfl
    · exact absurd hw h
  rw [eU₁.mdifferentiableAt_section_iff I (subOpenExtendTangent U U₁ σ) hxU₁]
  rw [eU.mdifferentiableAt_section_iff I σ hxU] at hσ
  have hU_ev : (fun y : U ↦ (eU ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y) :=
    Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
      (eU.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)).symm
  have hU₁_ev : (fun w : U₁ ↦ (eU₁ ⟨w, subOpenExtendTangent U U₁ σ w⟩).2) =ᶠ[𝓝 x₁]
      fun w : U₁ ↦ eU₁.continuousLinearMapAt ℝ w (subOpenExtendTangent U U₁ σ w) :=
    Filter.eventually_of_mem (eU₁.open_baseSet.mem_nhds hxU₁) fun w hw ↦
      (eU₁.continuousLinearMapAt_apply_of_mem ℝ hw (subOpenExtendTangent U U₁ σ w)).symm
  have hclm_U : MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    hσ.congr_of_eventuallyEq hU_ev.symm
  have hinv_x₁ : invInc_fun x₁ = x := by
    classical
    refine Subtype.ext ?_
    dsimp [invInc_fun]
    split_ifs with h
    · rfl
    · exact absurd x.2 h
  have hclm_U_inv : MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) (invInc_fun x₁) := by
    rwa [hinv_x₁]
  have hcomp_md : MDiffAt (fun w : U₁ ↦ eU.continuousLinearMapAt ℝ (invInc_fun w)
      (σ (invInc_fun w))) x₁ :=
    hclm_U_inv.comp x₁ hinv_md
  have hev_clm :
      (fun w : U₁ ↦ eU₁.continuousLinearMapAt ℝ w (subOpenExtendTangent U U₁ σ w)) =ᶠ[𝓝 x₁]
        fun w : U₁ ↦ eU.continuousLinearMapAt ℝ (invInc_fun w) (σ (invInc_fun w)) := by
    let eM := trivializationAt EM (TangentSpace I : M → Type _) x.1
    have hxM : x.1 ∈ eM.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x.1
    have hev_U : (Subtype.val : U₁ → M) ⁻¹' (U : Set M) ∈ 𝓝 x₁ :=
      (U.isOpen.preimage continuous_subtype_val).mem_nhds x.2
    have hcont_inv : Filter.Tendsto invInc_fun (𝓝 x₁) (𝓝 x) :=
      hinv_x₁ ▸ hinv_md.continuousAt
    have hev_eqU := hcont_inv.eventually
      (TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq (I := I) x)
    have hev_baseU := hcont_inv.eventually (eU.open_baseSet.mem_nhds hxU)
    have hev_eqU₁ := TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x₁
    have hev_baseU₁ := eU₁.open_baseSet.mem_nhds hxU₁
    have hev_baseM := (continuousAt_subtype_val : ContinuousAt (Subtype.val : U₁ → M) x₁).eventually
      (eM.open_baseSet.mem_nhds hxM)
    filter_upwards [hev_U, hev_eqU, hev_baseU, hev_eqU₁, hev_baseU₁, hev_baseM]
      with w hw hsU hyU hsU₁ hyU₁ hyM
    have hinv_w : invInc_fun w = ⟨w.1, hw⟩ := by
      classical
      refine Subtype.ext ?_
      dsimp [invInc_fun]
      split_ifs with h
      · rfl
      · exact absurd hw h
    let z : EM := eU₁.continuousLinearMapAt ℝ w (subOpenExtendTangent U U₁ σ w)
    have hzM : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w (eU₁.symmL ℝ w z) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, hw⟩ (σ ⟨w.1, hw⟩) := by
      rw [eU₁.symmL_continuousLinearMapAt hyU₁]
      classical
      dsimp only [subOpenExtendTangent]
      split_ifs with h
      · exact ContinuousLinearEquiv.apply_symm_apply _ _
      · exact absurd hw h
    have hinv_eq_U : (invInc_fun w : M) = w.1 := by rw [hinv_w]
    have hsymm_eM₁ : eM.symmL ℝ w.1 z =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w (eU₁.symmL ℝ w z) :=
      (hsU₁ z).symm
    have hsymm_eM₂ : eM.symmL ℝ (invInc_fun w).1 z =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (invInc_fun w)
          (eU.symmL ℝ (invInc_fun w) z) :=
      (hsU z).symm
    have hsame : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (invInc_fun w)
        (eU.symmL ℝ (invInc_fun w) z) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, hw⟩ (σ ⟨w.1, hw⟩) := by
      rw [← hsymm_eM₂, hinv_eq_U, hsymm_eM₁, hzM]
    have hsame' : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, hw⟩
        (eU.symmL ℝ ⟨w.1, hw⟩ z) =
        TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, hw⟩ (σ ⟨w.1, hw⟩) :=
      (congrArg (fun u : U ↦ TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) u (eU.symmL ℝ u z))
        hinv_w).symm.trans hsame
    have hσ_eq : eU.symmL ℝ ⟨w.1, hw⟩ z = σ ⟨w.1, hw⟩ :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨w.1, hw⟩).injective hsame'
    rw [hinv_w]
    exact (eU.continuousLinearMapAt_symmL (hinv_w ▸ hyU) z).symm.trans
      (congrArg (eU.continuousLinearMapAt ℝ ⟨w.1, hw⟩) hσ_eq)
  exact (hcomp_md.congr_of_eventuallyEq hev_clm).congr_of_eventuallyEq hU₁_ev

/-- Comparison of `restrictOpenCovariantDerivative cov U` and
`restrictOpenCovariantDerivative cov U₁` along `subOpenExtendTangent U U₁ Y` for nested open
subsets `U ⊆ U₁`. -/
theorem restrictOpenCovariantDerivative_subOpen_eq
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {Y : Π y : U, TangentSpace I y} {x : U} (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
        (restrictOpenCovariantDerivative cov U Y x v) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (⟨x.1, hsub x.2⟩ : U₁)
        (restrictOpenCovariantDerivative cov U₁ (subOpenExtendTangent U U₁ Y)
          ⟨x.1, hsub x.2⟩ (mfderiv I I (fun y : U ↦ (⟨y.1, hsub y.2⟩ : U₁)) x v)) := by
  let inc : U → U₁ := fun y ↦ ⟨y.1, hsub y.2⟩
  let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U U₁ Y
  have hY₁ : MDiffAt (T% Y₁) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
  let Y_M : Π z : M, TangentSpace I z := fun z ↦ by
    classical
    exact if hz : z ∈ U then TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (Y ⟨z, hz⟩)
      else 0
  have hev_Y : ∀ᶠ y in 𝓝 x,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y) = Y_M (y : M) :=
    Filter.Eventually.of_forall fun y ↦ by
      classical
      dsimp only [Y_M]
      split_ifs with h
      · rfl
      · exact absurd y.2 h
  have hev_Y₁ : ∀ᶠ w in 𝓝 (inc x),
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) w (Y₁ w) = Y_M (w : M) := by
    filter_upwards [(U.isOpen.preimage continuous_subtype_val).mem_nhds x.2] with w hw
    classical
    dsimp only [Y₁, subOpenExtendTangent, Y_M]
    split_ifs with h
    · exact ContinuousLinearEquiv.apply_symm_apply _ _
    · exact absurd hw h
  have hYM_md : MDiffAt (T% Y_M) (x : M) := by
    let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
    let eU := trivializationAt EM (TangentSpace I : U → Type _) x
    have hxM : (x : M) ∈ eM.baseSet :=
      mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M)
    have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x
    rw [eM.mdifferentiableAt_section_iff I Y_M hxM]
    rw [eU.mdifferentiableAt_section_iff I Y hxU] at hY
    have hM_ev : (fun z : M ↦ (eM ⟨z, Y_M z⟩).2) =ᶠ[𝓝 (x : M)]
        fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y_M z) :=
      Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
        (eM.continuousLinearMapAt_apply_of_mem ℝ hz (Y_M z)).symm
    have hU_ev : (fun y : U ↦ (eU ⟨y, Y y⟩).2) =ᶠ[𝓝 x]
        fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) :=
      Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
        (eU.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)).symm
    have hclm_U : MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y)) x :=
      hY.congr_of_eventuallyEq hU_ev.symm
    have hev_clm : (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (Y_M (y : M))) =ᶠ[𝓝 x]
        fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) := by
      filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := I) x,
        eU.open_baseSet.mem_nhds hxU,
        continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds hxM)] with y hs hyU hyM
      let a : EM := eM.continuousLinearMapAt ℝ (y : M) (Y_M (y : M))
      have ha : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y a) =
          TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y) := by
        rw [hs, eM.symmL_continuousLinearMapAt hyM]
        classical
        dsimp only [Y_M]
        split_ifs with h
        · rfl
        · exact absurd y.2 h
      have hsymm := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective ha
      exact (eU.continuousLinearMapAt_symmL hyU a).symm.trans
        (congrArg (eU.continuousLinearMapAt ℝ y) hsymm)
    have hclm_M : MDiffAt (fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y_M z)) (x : M) := by
      have hev_clm' : ((fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y_M z)) ∘
          (Subtype.val : U → M)) =ᶠ[𝓝 x] fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) :=
        hev_clm
      exact ((differentiableWithinAt_localInvariantProp (I := I)
        (I' := 𝓘(ℝ, EM))).liftPropAt_iff_comp_subtype_val (U := U)
        (fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y_M z)) x).mpr
        (hclm_U.congr_of_eventuallyEq hev_clm')
    exact hclm_M.congr_of_eventuallyEq hM_ev
  rw [tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hY hYM_md hev_Y v,
    tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U₁ hY₁ hYM_md hev_Y₁
      (mfderiv I I inc x v), tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v]

/-- Restricting a Lauritzen embedding `(f, φ)` on `U₁ : Opens M` to an open subset `U ⊆ U₁`
yields a Lauritzen embedding on `U`. -/
theorem isLauritzenEmbedding_subOpen
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {U U₁ : Opens M} (hsub : (U : Set M) ⊆ U₁)
    {f : U₁ → V} {φ : U₁ → StrongDual ℝ V}
    (h : IsLauritzenEmbedding (g.restrictOpenTangentSpace U₁)
      (restrictOpenCovariantDerivative cov U₁) f φ) :
    IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U)
      (fun x : U ↦ f ⟨(x : M), hsub x.2⟩) (fun x : U ↦ φ ⟨(x : M), hsub x.2⟩) := by
  have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hf_emb, hφ_emb, hg_eq, hcov_eq⟩ := (isLauritzenEmbedding_def
    (g.restrictOpenTangentSpace U₁) (restrictOpenCovariantDerivative cov U₁) f φ).mp h
  let inc : U → U₁ := fun x ↦ ⟨(x : M), hsub x.2⟩
  have hinc_cd : ContMDiff I I ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc).mp contMDiff_subtype_val
  rw [isLauritzenEmbedding_def]
  refine ⟨isSmoothEmbedding_subOpen hsub hf_emb, isSmoothEmbedding_subOpen hsub hφ_emb, ?_, ?_⟩
  · intro x u v
    have hf_md : MDifferentiableAt I 𝓘(ℝ, V) f (inc x) :=
      (hf_emb.contMDiff (inc x)).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ (inc x) :=
      (hφ_emb.contMDiff (inc x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
    change (g.restrictOpenTangentSpace U).inner x u v =
      (mvfderiv I (φ ∘ inc) x v) (mvfderiv I (f ∘ inc) x u)
    rw [mvfderiv_comp_apply x hφ_md hinc_md v, mvfderiv_comp_apply x hf_md hinc_md u,
      ← hg_eq (inc x) (mfderiv I I inc x u) (mfderiv I I inc x v),
      g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x u,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v]
  · intro Y x hY v z
    let Y₁ : Π w : U₁, TangentSpace I w := subOpenExtendTangent U U₁ Y
    have hY₁ : MDiffAt (T% Y₁) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
    have hcov_sub := restrictOpenCovariantDerivative_subOpen_eq cov hsub hY v
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ (inc x) :=
      (hφ_emb.contMDiff (inc x)).mdifferentiableAt (by simp)
    have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
    have hcomp_deriv : (fun y : U ↦ mvfderiv I (f ∘ inc) y (Y y)) =ᶠ[𝓝 x]
        (fun w : U₁ ↦ mvfderiv I f w (Y₁ w)) ∘ inc := by
      filter_upwards with y
      have hfy_md : MDifferentiableAt I 𝓘(ℝ, V) f (inc y) :=
        (hf_emb.contMDiff (inc y)).mdifferentiableAt (by simp)
      have hincy_md : MDiffAt inc y := (hinc_cd y).mdifferentiableAt (by simp)
      rw [Function.comp_apply, mvfderiv_comp_apply y hfy_md hincy_md (Y y)]
      have hsub_eq := subOpenExtendTangent_inc hsub Y y
      change Y₁ (inc y) = _ at hsub_eq
      rw [hsub_eq]
      have hY₁y : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc y)).symm
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y)) = mfderiv I I inc y (Y y) := by
        apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc y)).injective
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub y (Y y)).symm
      rw [hY₁y]
    have hfY₁_md : MDifferentiableAt I 𝓘(ℝ, V) (fun w : U₁ ↦ mvfderiv I f w (Y₁ w)) (inc x) :=
      TauCeti.mdifferentiableAt_mvfderiv_apply (hf_emb.contMDiff (inc x)) (by simp) hY₁
    change (g.restrictOpenTangentSpace U).inner x (restrictOpenCovariantDerivative cov U Y x v) z =
      (mvfderiv I (φ ∘ inc) x z) (mvfderiv I (fun y ↦ mvfderiv I (f ∘ inc) y (Y y)) x v)
    rw [hcomp_deriv.mvfderiv_eq, mvfderiv_comp_apply x hfY₁_md hinc_md v,
      mvfderiv_comp_apply x hφ_md hinc_md z,
      ← hcov_eq Y₁ (inc x) hY₁ (mfderiv I I inc x v) (mfderiv I I inc x z),
      g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner, hcov_sub,
      tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x z]

end SubOpenLauritzen

end Papers.arxiv_2103_10102
