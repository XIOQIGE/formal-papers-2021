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
public import Papers.arxiv_2103_10102.FlatBundleFrames

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Flat Statistical Structures, Affine Coordinates, and Hesse Potentials

Formalization of Sections 2.1–2.2 of `arXiv:2103.10102v1`.

## Source correspondence

- §2.1: Conjugate curvature skew-relation `inner_curvatureTensor_eq_neg_conjugate`
  (`(2.1)`) and Amari `α`-connection duality
  (`isStatisticalConnection_alphaConnection_and_dual`).
- Local immersion and inverse-function shrinking helpers
  (`exists_open_isSmoothEmbedding_of_isImmersionAt`,
  `exists_open_diffeomorph_of_bijective_mfderiv`, `restrictOpensDiffeomorph`).
- §2.2: Open-Hessian flat statistical structures (`hessianRiemannianMetric`,
  `flatOpenConnection`, `isFlatStatisticalStructure_hessianRiemannianMetric`), and the local
  Hessian converse (`isFlatStatisticalStructure_of_local_hessian`).

## Formalization notes

None (see `HessePotential.lean` and `ErrataCounterexamples.lean` for `main.tex:152`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section CurvatureAndAlpha

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

/-- Conjugate curvature skew-relation (`(2.1)`, §2.1):
`g(R(u, v)z, w) = -g(R^*(u, v)w, z)` for conjugate connections `cov` and `covDual`. -/
theorem inner_curvatureTensor_eq_neg_conjugate
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (x : M) (u v z w : TangentSpace I x) :
    g.inner x (cov.curvatureTensor x u v z) w =
      -g.inner x ((g.toNondegenerateMetric.conjugateConnection cov).curvatureTensor x u v w) z := by
  have h := (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection
    cov).apply_curvatureTensor_add_eq_zero x u v z w
  simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at h
  rw [g.symm x z _] at h
  linarith

omit [T2Space M] in
/-- Statisticality and dual symmetry of Amari's `α`-connection (§2.1): `(∇^{(α)})^* = ∇^{(-α)}`
and `(g, ∇^{(α)})` is statistical whenever `(g, ∇)` is statistical. -/
theorem isStatisticalConnection_alphaConnection_and_dual
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov) (α : ℝ) :
    g.toNondegenerateMetric.IsStatisticalConnection
        (g.toNondegenerateMetric.alphaConnection cov α) ∧
      g.toNondegenerateMetric.conjugateConnection (g.toNondegenerateMetric.alphaConnection cov α) =
        g.toNondegenerateMetric.alphaConnection cov (-α) :=
  ⟨hstat.alphaConnection α, g.toNondegenerateMetric.conjugateConnection_alphaConnection cov α⟩

end CurvatureAndAlpha

section LocalEmbeddingAndIFT

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [J.Boundaryless]
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] in
/-- Any `C^∞` map whose differential at `x₀ ∈ U₀` is injective restricts to a `C^∞` smooth
embedding on an open neighborhood `U ⊆ U₀` of `x₀`. -/
theorem exists_open_isSmoothEmbedding_of_isImmersionAt
    {f : M → S} {U₀ : Opens M} {x₀ : M} (hx₀ : x₀ ∈ U₀)
    (hf : ContMDiffOn I J ∞ f U₀) (hinj : Function.Injective (mfderiv I J f x₀)) :
    ∃ U : Opens M, x₀ ∈ U ∧ (U : Set M) ⊆ U₀ ∧
      Manifold.IsSmoothEmbedding I J ∞ (f ∘ (Subtype.val : U → M)) := by
  have hat : Manifold.IsImmersionAt I J ∞ f x₀ :=
    (hf.isImmersionAt_iff_injective_mfderiv U₀.isOpen hx₀ (by simp)).mpr hinj
  let h := hat.isImmersionAtOfComplement_complement
  let V_set : Set M := h.domChart.source ∩ (U₀ ∩ f ⁻¹' h.codChart.source)
  have hV_open : IsOpen V_set :=
    h.domChart.open_source.inter
      (hf.continuousOn.isOpen_inter_preimage U₀.isOpen h.codChart.open_source)
  let U : Opens M := ⟨V_set, hV_open⟩
  have hx₀_U : x₀ ∈ U := ⟨h.mem_domChart_source, ⟨hx₀, h.mem_codChart_source⟩⟩
  refine ⟨U, hx₀_U, fun _ hx ↦ hx.2.1, ?_, ?_⟩
  · rw [TauCeti.isImmersion_comp_subtypeVal_iff]
    intro y hy
    let domV := h.domChart.restr V_set
    have hdomV_src : domV.source = V_set := by
      simp only [domV, OpenPartialHomeomorph.restr_source, hV_open.interior_eq]
      exact inter_eq_self_of_subset_right inter_subset_left
    have hy_dom : y ∈ domV.source := by rwa [hdomV_src]
    have hfy_cod : f y ∈ h.codChart.source := hy.2.2
    have hdomV_atlas := restr_mem_maximalAtlas _ h.domChart_mem_maximalAtlas hV_open
    have hsub : domV.source ⊆ f ⁻¹' h.codChart.source := by
      rw [hdomV_src]
      exact fun _ hz ↦ hz.2.2
    have hwritten : EqOn ((h.codChart.extend J) ∘ f ∘ (domV.extend I).symm)
        (h.equiv ∘ (·, 0)) (domV.extend I).target := by
      intro u hu
      have hu' : u ∈ (h.domChart.extend I).target := by
        rw [OpenPartialHomeomorph.extend_target] at hu ⊢
        refine ⟨?_, hu.2⟩
        have hsub_t : domV.target ⊆ h.domChart.target := by
          simp only [domV, OpenPartialHomeomorph.restr_target]
          exact inter_subset_left
        exact hsub_t hu.1
      exact h.writtenInCharts hu'
    exact (Manifold.IsImmersionAtOfComplement.mk_of_charts h.equiv domV h.codChart
      hy_dom hfy_cod hdomV_atlas h.codChart_mem_maximalAtlas hsub hwritten).isImmersionAt
  · let f_sub : U → h.codChart.source := fun y ↦ ⟨f (y : M), y.2.2.2⟩
    have hf_sub_cont : Continuous f_sub := by
      refine Continuous.subtype_mk ?_ _
      exact (hf.continuousOn.comp_continuous continuous_subtype_val fun y ↦ y.2.2.1)
    let g_emb : h.codChart.source → EM := fun z ↦ (h.equiv.symm (h.codChart.extend J z.1)).1
    have hg_cont : Continuous g_emb := by
      have hcod_cont : Continuous (fun z : h.codChart.source ↦ h.codChart z.1) :=
        continuousOn_iff_continuous_domRestrict.mp h.codChart.continuousOn
      exact continuous_fst.comp (h.equiv.symm.continuous.comp
        (J.toHomeomorph.continuous.comp hcod_cont))
    let inc_dom : U → h.domChart.source := fun y ↦ ⟨(y : M), y.2.1⟩
    have hinc_emb : Topology.IsEmbedding inc_dom :=
      (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp Topology.IsEmbedding.subtypeVal
    let embMap : U → EM := fun y ↦ (h.domChart.extend I) (y : M)
    have hembMap_eq : embMap =
        fun y ↦ I (h.domChart.toHomeomorphSourceTarget (inc_dom y)).1 := funext fun _ ↦ rfl
    have h_emb : Topology.IsEmbedding embMap := by
      rw [hembMap_eq]
      exact I.toHomeomorph.isEmbedding.comp
        (Topology.IsEmbedding.subtypeVal.comp
          (h.domChart.toHomeomorphSourceTarget.isEmbedding.comp hinc_emb))
    have hcomp_eq : g_emb ∘ f_sub = embMap := by
      funext y
      have hy_src : (y : M) ∈ (h.domChart.extend I).source := by
        rw [OpenPartialHomeomorph.extend_source]
        exact y.2.1
      have hy_ext : (h.domChart.extend I) (y : M) ∈ (h.domChart.extend I).target :=
        (h.domChart.extend I).map_source hy_src
      have hw := h.writtenInCharts hy_ext
      rw [Function.comp_apply, Function.comp_apply, (h.domChart.extend I).left_inv hy_src] at hw
      simp only [Function.comp_apply, g_emb, f_sub, embMap]
      change (h.equiv.symm ((h.codChart.extend J) (f (y : M)))).1 = (h.domChart.extend I) (y : M)
      rw [hw]
      change (h.equiv.symm (h.equiv ((h.domChart.extend I) (y : M), 0))).1 =
        (h.domChart.extend I) (y : M)
      rw [ContinuousLinearEquiv.symm_apply_apply]
    have hf_sub_emb : Topology.IsEmbedding f_sub :=
      ⟨Topology.IsInducing.of_comp hf_sub_cont hg_cont (hcomp_eq ▸ h_emb.isInducing),
        fun a b hab ↦ h_emb.injective (by simpa [← hcomp_eq] using congrArg g_emb hab)⟩
    exact Topology.IsEmbedding.subtypeVal.comp hf_sub_emb

omit [FiniteDimensional ℝ EM] in
/-- Inverse function theorem on manifolds: any `C^∞` map between equidimensional boundaryless
manifolds whose differential at `x₀ ∈ U₀` is injective restricts to a `C^∞` diffeomorphism
`Φ : U ≃ₘ^∞⟮I, J⟯ V` between open neighborhoods `U ⊆ U₀` of `x₀` and `V` of `f x₀`. -/
theorem exists_open_diffeomorph_of_bijective_mfderiv
    {f : M → S} {U₀ : Opens M} {x₀ : M} (hx₀ : x₀ ∈ U₀)
    (hf : ContMDiffOn I J ∞ f U₀) (hinj : Function.Injective (mfderiv I J f x₀))
    (hdim : Module.finrank ℝ EM = Module.finrank ℝ EN) :
    ∃ (U : Opens M) (V : Opens S), x₀ ∈ U ∧ (U : Set M) ⊆ U₀ ∧
      ∃ Φ : U ≃ₘ^∞⟮I, J⟯ V, ∀ x : U, (Φ x : S) = f (x : M) := by
  have : FiniteDimensional ℝ EM :=
    FiniteDimensional.of_injective (mfderiv I J f x₀).toLinearMap hinj
  obtain ⟨U, hx₀_U, hU_sub, hemb⟩ :=
    exists_open_isSmoothEmbedding_of_isImmersionAt hx₀ hf hinj
  have : Nonempty U := ⟨⟨x₀, hx₀_U⟩⟩
  have hloc : IsLocalDiffeomorph I J ∞ (f ∘ (Subtype.val : U → M)) :=
    hemb.isImmersion.isLocalDiffeomorph hdim (by norm_num)
  let Φ_part : PartialDiffeomorph I J U S ∞ :=
    (hloc.isLocalDiffeomorphOn univ).partialDiffeomorphOfInjOn isOpen_univ
      hemb.isEmbedding.injective.injOn
  let srcOp : Opens U := ⟨Φ_part.source, Φ_part.open_source⟩
  let V : Opens S := ⟨Φ_part.target, Φ_part.open_target⟩
  have hsrc_top : srcOp = ⊤ := by
    ext x
    simp [srcOp, Φ_part]
  let Φ : U ≃ₘ^∞⟮I, J⟯ V :=
    (Diffeomorph.ofTop srcOp hsrc_top).symm.trans Φ_part.toDiffeomorphSourceTarget
  refine ⟨U, V, hx₀_U, hU_sub, Φ, fun x ↦ ?_⟩
  change (Φ_part.toDiffeomorphSourceTarget ((Diffeomorph.ofTop srcOp hsrc_top).symm x) : S) =
    f (x : M)
  rw [PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe]
  change (Φ_part ((Diffeomorph.ofTop srcOp hsrc_top).symm x) : S) = f (x : M)
  rw [IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn]
  exact congrArg f (congrArg Subtype.val (Diffeomorph.coe_ofTop_symm_apply (I := I) (n := ∞)
    (U := srcOp) (hU := hsrc_top) x))

omit [FiniteDimensional ℝ EM] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ EN] [J.Boundaryless] [IsManifold J ∞ S] in
/-- Restricting a diffeomorphism `Φ : U₂ ≃ₘ^∞⟮I, J⟯ V₂` between open submanifolds to an open
subset `U₁ ⊆ U₂` yields a diffeomorphism `U₁ ≃ₘ^∞⟮I, J⟯ V₁` onto an open subset `V₁ ⊆ V₂`. -/
theorem restrictOpensDiffeomorph {U₁ U₂ : Opens M} (hsub : (U₁ : Set M) ⊆ U₂)
    {V₂ : Opens S} (Φ : U₂ ≃ₘ^∞⟮I, J⟯ V₂) :
    ∃ (V₁ : Opens S), (V₁ : Set S) ⊆ V₂ ∧
      ∃ Φ₁ : U₁ ≃ₘ^∞⟮I, J⟯ V₁, ∀ x : U₁, (Φ₁ x : S) = (Φ ⟨(x : M), hsub x.2⟩ : S) := by
  let inc : U₁ → U₂ := fun x ↦ ⟨x.1, hsub x.2⟩
  let W_in_V₂ : Set V₂ := Φ '' Set.range inc
  have hinc_range : Set.range inc = (Subtype.val : U₂ → M) ⁻¹' (U₁ : Set M) := by
    ext ⟨y, hy₂⟩
    refine ⟨?_, fun hy₁ ↦ ⟨⟨y, hy₁⟩, rfl⟩⟩
    rintro ⟨⟨z, hz₁⟩, hzeq⟩
    have : z = y := congrArg Subtype.val hzeq
    subst this
    exact hz₁
  have hrange_open : IsOpen (Set.range inc) := by
    rw [hinc_range]
    exact U₁.isOpen.preimage continuous_subtype_val
  have hW_open : IsOpen W_in_V₂ := Φ.toHomeomorph.isOpenMap _ hrange_open
  let V₁_set : Set S := Subtype.val '' W_in_V₂
  have hV₁_open : IsOpen V₁_set :=
    V₂.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hW_open
  let V₁ : Opens S := ⟨V₁_set, hV₁_open⟩
  have hV₁_sub : (V₁ : Set S) ⊆ V₂ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hΦ_mem (x : U₁) : (Φ (inc x) : S) ∈ V₁ := ⟨Φ (inc x), ⟨inc x, ⟨x, rfl⟩, rfl⟩, rfl⟩
  let toFun : U₁ → V₁ := fun x ↦ ⟨(Φ (inc x) : S), hΦ_mem x⟩
  have hmem_pre (y : V₁) : (Φ.symm ⟨y.1, hV₁_sub y.2⟩ : M) ∈ U₁ := by
    obtain ⟨w, ⟨u, ⟨x, rfl⟩, rfl⟩, hy⟩ := y.2
    have hw : (⟨y.1, hV₁_sub y.2⟩ : V₂) = Φ (inc x) := Subtype.ext hy.symm
    rw [hw, Φ.symm_apply_apply]
    exact x.2
  let invFun : V₁ → U₁ := fun y ↦ ⟨(Φ.symm ⟨y.1, hV₁_sub y.2⟩ : M), hmem_pre y⟩
  have h_left : Function.LeftInverse invFun toFun := fun x ↦ by
    apply Subtype.ext
    have h1 : (⟨(Φ (inc x) : S), hV₁_sub (hΦ_mem x)⟩ : V₂) = Φ (inc x) := Subtype.ext rfl
    change (Φ.symm ⟨(Φ (inc x) : S), hV₁_sub (hΦ_mem x)⟩ : M) = (inc x : M)
    rw [h1, Φ.symm_apply_apply]
  have h_right : Function.RightInverse invFun toFun := fun y ↦ by
    apply Subtype.ext
    change (Φ (inc ⟨(Φ.symm ⟨y.1, hV₁_sub y.2⟩ : M), hmem_pre y⟩) : S) = y.1
    have hinc_eq : inc ⟨(Φ.symm ⟨y.1, hV₁_sub y.2⟩ : M), hmem_pre y⟩ =
        Φ.symm ⟨y.1, hV₁_sub y.2⟩ := Subtype.ext rfl
    rw [hinc_eq, Φ.apply_symm_apply]
  have h_to_cd : ContMDiff I J ∞ toFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff V₁ toFun).mp ?_
    have hinc_cd : ContMDiff I I ∞ inc :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff U₂ inc).mp contMDiff_subtype_val
    exact (contMDiff_subtype_val.comp Φ.contMDiff).comp hinc_cd
  have h_inv_cd : ContMDiff J I ∞ invFun := by
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff U₁ invFun).mp ?_
    let in_V₂ : V₁ → V₂ := fun y ↦ ⟨y.1, hV₁_sub y.2⟩
    have hin_V₂ : ContMDiff J J ∞ in_V₂ :=
      (TauCeti.ContMDiff.subtypeVal_comp_iff V₂ in_V₂).mp contMDiff_subtype_val
    exact (contMDiff_subtype_val.comp Φ.symm.contMDiff).comp hin_V₂
  refine ⟨V₁, hV₁_sub,
    { toFun := toFun
      invFun := invFun
      left_inv := h_left
      right_inv := h_right
      contMDiff_toFun := h_to_cd
      contMDiff_invFun := h_inv_cd }, fun x ↦ rfl⟩

end LocalEmbeddingAndIFT

section OpenHessian

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pointwise bilinear Hessian form `D²ψ(x)` transported to `TangentSpace 𝓘(ℝ, F) x` on an open
subset `U : Opens F`. -/
def hessianBilinearForm (U : Opens F) (ψ : F → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, F) x →L[ℝ] TangentSpace 𝓘(ℝ, F) x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x)).comp
    ((fderiv ℝ (fderiv ℝ ψ) (x : F)).comp
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x))

omit [FiniteDimensional ℝ F] in
/-- Evaluation formula for `hessianBilinearForm` in terms of second Fréchet derivatives. -/
@[simp]
theorem hessianBilinearForm_apply (U : Opens F) (ψ : F → ℝ) (x : U)
    (u v : TangentSpace 𝓘(ℝ, F) x) :
    hessianBilinearForm U ψ x u v =
      fderiv ℝ (fderiv ℝ ψ) (x : F)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x u)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x v) := by
  unfold hessianBilinearForm
  rfl

private lemma contMDiff_hessianBilinearForm {U : Opens F} {ψ : F → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ U) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun x : U ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun y : U ↦ TangentSpace 𝓘(ℝ, F) y →L[ℝ] TangentSpace 𝓘(ℝ, F) y →L[ℝ] ℝ)
        x (hessianBilinearForm U ψ x)) := by
  have hhess : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ ψ)) U :=
    ((hψ.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).fderiv_of_isOpen U.isOpen (m := ∞)
      (by simp))
  have hhess_m : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ) ∞
      (fun x : U ↦ fderiv ℝ (fderiv ℝ ψ) (x : F)) :=
    fun x ↦ ((hhess.contDiffAt (U.isOpen.mem_nhds x.2)).contMDiffAt).comp x
      contMDiff_subtype_val.contMDiffAt
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro X hX
  rw [TauCeti.Manifold.contMDiff_hom_iff]
  intro Y hY
  have hsub_t : ContMDiff 𝓘(ℝ, F).tangent 𝓘(ℝ, F).tangent ∞
      (tangentMap 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F)) :=
    (contMDiff_subtype_val (I := 𝓘(ℝ, F)) (n := ∞) (U := U)).contMDiff_tangentMap (m := ∞)
      (by simp)
  have hX' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞
      (fun x : U ↦ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x (X x) : F)) :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp (hsub_t.comp hX)
  have hY' : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞
      (fun x : U ↦ (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x (Y x) : F)) :=
    (contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp (hsub_t.comp hY)
  have hev : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℝ) ∞
      (fun x : U ↦ fderiv ℝ (fderiv ℝ ψ) (x : F)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x (X x))
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x (Y x))) :=
    (hhess_m.clm_apply hX').clm_apply hY'
  intro x
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply,
    hessianBilinearForm_apply]
  exact hev x

/-- The Riemannian Hessian metric `g = D²ψ` on an open subset `U : Opens F` for a `C^∞` strictly
convex function `ψ` (§2.2). -/
def hessianRiemannianMetric (U : Opens F) (ψ : F → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U, ∀ u : F, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) x u u) :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : U ↦ TangentSpace 𝓘(ℝ, F) x) :=
  Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ⟨hessianBilinearForm U ψ, contMDiff_hessianBilinearForm hψ⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).mpr
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).mpr fun x u v ↦ by
          have hsym := ((hψ.contDiffAt (U.isOpen.mem_nhds x.2)).isSymmSndFDerivAt
            (by simp)).eq
          exact hsym _ _,
        fun x u hu ↦ by
          have hinj : Function.Injective (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x) :=
            TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓘(ℝ, F)) x
          have hne : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x u ≠ 0 := fun hz ↦
            hu (hinj (hz.trans (map_zero _).symm))
          exact hpos (x : F) x.2 _ hne⟩)

/-- Inner product of `hessianRiemannianMetric U ψ` evaluated via the second Fréchet derivative of
`ψ`. -/
@[simp]
theorem hessianRiemannianMetric_inner (U : Opens F) (ψ : F → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U, ∀ u : F, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) x u u)
    (x : U) (u v : TangentSpace 𝓘(ℝ, F) x) :
    (hessianRiemannianMetric U ψ hψ hpos).inner x u v =
      fderiv ℝ (fderiv ℝ ψ) (x : F)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x u)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x v) :=
  (Bundle.ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x u v).trans
    (hessianBilinearForm_apply U ψ x u v)

/-- Canonical flat connection on an open subset `U : Opens F`, obtained by restricting the flat
directional connection on `F`. -/
@[expose] def flatOpenConnection (U : Opens F) :
    CovariantDerivative 𝓘(ℝ, F) F (TangentSpace 𝓘(ℝ, F) : U → Type _) :=
  restrictOpenCovariantDerivative (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) U

/-- Definitional characterization of `flatOpenConnection`. -/
theorem flatOpenConnection_def (U : Opens F) :
    flatOpenConnection U =
      restrictOpenCovariantDerivative (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) U :=
  rfl

/-- Smoothness of `flatOpenConnection` on any open subset `U : Opens F`. -/
instance instContMDiffCovariantDerivativeFlatOpenConnection (U : Opens F) :
    ContMDiffCovariantDerivative (flatOpenConnection U) ∞ :=
  instContMDiffCovariantDerivativeRestrictOpen
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) U

/-- Any Hessian metric on an open set `U : Opens F` equipped with `flatOpenConnection U` is a
flat statistical structure (§2.2). -/
theorem isFlatStatisticalStructure_hessianRiemannianMetric
    (U : Opens F) (ψ : F → ℝ) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hpos : ∀ x ∈ U, ∀ u : F, u ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ) x u u) :
    IsFlatStatisticalStructure (hessianRiemannianMetric U ψ hψ hpos)
      (flatOpenConnection U) := by
  let cov := flatOpenConnection U
  let g := hessianRiemannianMetric U ψ hψ hpos
  have htf_amb : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F).IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, F)).torsion
  have htf : cov.IsTorsionFree := IsTorsionFree.restrictOpen htf_amb U
  have hcurv : ∀ x : U, cov.curvatureTensor x = 0 := fun x ↦ by
    ext u v w
    dsimp only [cov, flatOpenConnection]
    rw [curvatureTensor_restrictOpen (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) U x,
      TauCeti.Manifold.curvatureTensor_leviCivitaConnection_model_space]
    simp only [LinearMap.zero_apply, map_zero]
  rw [isFlatStatisticalStructure_def]
  refine ⟨(g.toNondegenerateMetric.isStatisticalConnection_iff cov).mpr ⟨htf, ?_⟩, hcurv⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isCodazziPair_iff]
  intro x u v w
  let u₀ : F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x u
  let v₀ : F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x v
  let w₀ : F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) x w
  let constAmb (a : F) (z : F) : TangentSpace 𝓘(ℝ, F) z :=
    (tangentSpaceCastModel 𝓘(ℝ, F) z).symm a
  let constSec (a : F) (y : U) : TangentSpace 𝓘(ℝ, F) y :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).symm (constAmb a (y : F))
  have hAmb_par (a : F) (z : F) :
      CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F (constAmb a) z = 0 :=
    TauCeti.Manifold.leviCivitaConnection_const_model_space a z
  have hAmb_md (a : F) (z : F) : MDiffAt (T% (constAmb a)) z := by
    have hc : CMDiff ∞ (T% (constAmb a)) :=
      (contMDiff_vectorSpace_iff_contDiff (n := ∞)).mpr contDiff_const
    exact (hc z).mdifferentiableAt (by simp)
  have hSec_par (a : F) (y : U) : cov (constSec a) y = 0 := by
    ext d
    have hp := tangentSpaceOpenEquiv_restrictOpenCovariantDerivative
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, F) F) U (Y := constAmb a)
      (hAmb_md a (y : F)) d
    have hconst : (fun q : U ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) q).symm
        (constAmb a (q : F))) = constSec a := rfl
    rw [hconst, hAmb_par a (y : F), zero_apply] at hp
    exact (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).injective
      (hp.trans (map_zero _).symm)
  have hSec_md (a : F) (y : U) : MDiffAt (T% (constSec a)) y := by
    let eU := trivializationAt F (TangentSpace 𝓘(ℝ, F) : U → Type _) y
    have hev : constSec a =ᶠ[𝓝 y] fun q ↦ eU.symm q a := by
      filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := 𝓘(ℝ, F)) y,
        eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F _ y)] with q hq hqb
      apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) q).injective
      rw [ContinuousLinearEquiv.apply_symm_apply, ← eU.symmL_apply (R := ℝ) hqb]
      dsimp only [eU]
      rw [hq, TangentBundle.symmL_model_space]
      rfl
    have htriv : MDiffAt (fun q : U ↦ (⟨q, eU.symm q a⟩ : TangentBundle 𝓘(ℝ, F) U)) y :=
      TangentBundle.mdifferentiableAt_trivializationAt_symm_apply y a
    exact htriv.congr_of_eventuallyEq (hev.mono fun q hq ↦ by dsimp only; rw [hq])
  have hconst_val (a : F) (y : U) :
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) y (constSec a y) = a := by
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    change tangentSpaceCastModel 𝓘(ℝ, F) (y : F)
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y (constSec a y)) = a
    simp only [constSec, ContinuousLinearEquiv.apply_symm_apply, constAmb]
  have hconst_at (y : U) (z : TangentSpace 𝓘(ℝ, F) y) :
      constSec (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (Subtype.val : U → F) y z) y = z := by
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, F)) y).injective
    simp only [constSec, ContinuousLinearEquiv.apply_symm_apply, constAmb]
    rw [TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  have hderiv_const (a b c : F) :
      cov.derivBilinearTensor g.toNondegenerateMetric x (constSec a x) (constSec b x)
          (constSec c x) =
        fderiv ℝ (fun z : F ↦ fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q b) z a) (x : F) c := by
    have hb_md : ∀ ⦃σ τ : Π y : U, TangentSpace 𝓘(ℝ, F) y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y : U ↦ g.toNondegenerateMetric y (σ y) (τ y)) x :=
      fun _ _ ↦ g.toNondegenerateMetric.mdifferentiableAt_apply
    rw [cov.derivBilinearTensor_apply hb_md (hSec_md a x) (hSec_md b x) (constSec c x),
      hSec_par a x, hSec_par b x, zero_apply, map_zero, zero_apply, map_zero,
      sub_zero, sub_zero]
    have hfun : (fun y : U ↦ g.toNondegenerateMetric y (constSec a y) (constSec b y)) =
        (fun z : F ↦ fderiv ℝ (fderiv ℝ ψ) z a b) ∘ (Subtype.val : U → F) := by
      funext y
      rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
        hessianRiemannianMetric_inner, hconst_val a y, hconst_val b y]
      rfl
    have hinner_eq : (fun z : F ↦ fderiv ℝ (fderiv ℝ ψ) z a b) =ᶠ[𝓝 (x : F)]
        fun z : F ↦ fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q b) z a := by
      filter_upwards [U.isOpen.mem_nhds x.2] with z hz
      have hψ_at : ContDiffAt ℝ ∞ ψ z := hψ.contDiffAt (U.isOpen.mem_nhds hz)
      have hp := congrArg (fun L : F →L[ℝ] ℝ ↦ L a)
        (hψ_at.hasFDerivAt_fderiv_apply (by simp) b).fderiv
      rw [ContinuousLinearMap.flip_apply] at hp
      exact hp.symm
    have hcd2 : ContDiffAt ℝ ∞ (fun z : F ↦ fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q b) z a) (x : F) := by
      have h1 : ContDiffOn ℝ ∞ (fun q : F ↦ fderiv ℝ ψ q b) U :=
        (hψ.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const
      exact ((h1.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).contDiffAt
        (U.isOpen.mem_nhds x.2)).clm_apply contDiffAt_const
    have hmd_amb : MDiffAt (fun z : F ↦ fderiv ℝ (fderiv ℝ ψ) z a b) (x : F) :=
      (hcd2.differentiableAt (by simp)).mdifferentiableAt.congr_of_eventuallyEq hinner_eq
    rw [hfun, mvfderiv_comp_apply x hmd_amb (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      TauCeti.mvfderiv_eq_fderiv_apply, hconst_val c x, hinner_eq.fderiv_eq]
  have h1 : constSec v₀ x = v := hconst_at x v
  have h2 : constSec w₀ x = w := hconst_at x w
  have h3 : constSec u₀ x = u := hconst_at x u
  rw [← h1, ← h2, ← h3, hderiv_const v₀ w₀ u₀, hderiv_const u₀ w₀ v₀]
  have hψw : ContDiffAt ℝ ∞ (fun q : F ↦ fderiv ℝ ψ q w₀) (x : F) :=
    ((hψ.fderiv_of_isOpen U.isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const).contDiffAt
      (U.isOpen.mem_nhds x.2)
  have hsym := (hψw.isSymmSndFDerivAt (by simp)).eq
  have hhas1 :
      fderiv ℝ (fun z : F ↦ fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q w₀) z v₀) (x : F) u₀ =
        fderiv ℝ (fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q w₀)) (x : F) u₀ v₀ := by
    have hp := congrArg (fun L : F →L[ℝ] ℝ ↦ L u₀)
      (hψw.hasFDerivAt_fderiv_apply (by simp) v₀).fderiv
    rw [ContinuousLinearMap.flip_apply] at hp
    exact hp
  have hhas2 :
      fderiv ℝ (fun z : F ↦ fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q w₀) z u₀) (x : F) v₀ =
        fderiv ℝ (fderiv ℝ (fun q : F ↦ fderiv ℝ ψ q w₀)) (x : F) v₀ u₀ := by
    have hp := congrArg (fun L : F →L[ℝ] ℝ ↦ L v₀)
      (hψw.hasFDerivAt_fderiv_apply (by simp) u₀).fderiv
    rw [ContinuousLinearMap.flip_apply] at hp
    exact hp
  rw [hhas1, hhas2]
  exact hsym u₀ v₀

end OpenHessian

section HessianConverse

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

/-- Converse Hessian characterization (§2.2): if `cov` is torsion-free and flat and `g` is
locally the covariant Hessian `∇²ψ` of a smooth function `ψ`, then `(g, cov)` is a flat
statistical structure. -/
theorem isFlatStatisticalStructure_of_local_hessian
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (htf : cov.IsTorsionFree) (hflat : ∀ x : M, cov.curvatureTensor x = 0)
    (hhess : ∀ x₀ : M, ∃ (U : Opens M) (ψ : M → ℝ), x₀ ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U ∧
      ∀ (Y : Π y : M, TangentSpace I y) (x : M), x ∈ U → MDiffAt (T% Y) x →
        ∀ u : TangentSpace I x,
          g.inner x u (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψ y (Y y)) x u - mvfderiv I ψ x (cov Y x u)) :
    IsFlatStatisticalStructure g cov := by
  rw [isFlatStatisticalStructure_def]
  refine ⟨(g.toNondegenerateMetric.isStatisticalConnection_iff cov).mpr ⟨htf, ?_⟩, hflat⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isCodazziPair_iff]
  intro x u v w
  obtain ⟨U, ψ, hxU, hψ, hψ_g⟩ := hhess x
  obtain ⟨S_u, hSu, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ u
  obtain ⟨S_v, hSv, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ v
  obtain ⟨S_w, hSw, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ w
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hSu_md : MDiffAt (T% S_u) x := (hSu x).mdifferentiableAt (by simp)
  have hSv_md : MDiffAt (T% S_v) x := (hSv x).mdifferentiableAt (by simp)
  have hSw_md : MDiffAt (T% S_w) x := (hSw x).mdifferentiableAt (by simp)
  have hψ_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x := hψ.contMDiffAt (U.isOpen.mem_nhds hxU)
  let fw : M → ℝ := fun y ↦ mvfderiv I ψ y (S_w y)
  have hfw_cd : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ fw x :=
    (hψ_at.contMDiffAt_mvfderiv_apply (p := (⟨x, S_w x⟩ : TangentBundle I M))
      (m := ∞) (by simp)).comp x (hSw x)
  have hderiv_pair (A B : Π y : M, TangentSpace I y)
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      cov.derivBilinearTensor g.toNondegenerateMetric x (A x) (S_w x) (B x) =
        mvfderiv I (fun y ↦ mvfderiv I fw y (A y)) x (B x) -
          mvfderiv I (fun y ↦ mvfderiv I ψ y (cov S_w y (A y))) x (B x) -
          (mvfderiv I fw x (cov A x (B x)) -
            mvfderiv I ψ x (cov S_w x (cov A x (B x)))) -
          (mvfderiv I (fun y ↦ mvfderiv I ψ y (cov S_w y (B y))) x (A x) -
            mvfderiv I ψ x (cov (fun y ↦ cov S_w y (B y)) x (A x))) := by
    have hb_md : ∀ ⦃σ τ : Π y : M, TangentSpace I y⦄,
        MDiffAt (T% σ) x → MDiffAt (T% τ) x →
        MDiffAt (fun y : M ↦ g.toNondegenerateMetric y (σ y) (τ y)) x :=
      fun _ _ ↦ g.toNondegenerateMetric.mdifferentiableAt_apply
    have hA_md : MDiffAt (T% A) x := (hA x).mdifferentiableAt (by simp)
    have hB_md : MDiffAt (T% B) x := (hB x).mdifferentiableAt (by simp)
    have hcovWB_md : MDiffAt (T% (fun y ↦ cov S_w y (B y))) x :=
      ((cov.contMDiff_apply hB hSw) x).mdifferentiableAt (by simp)
    have hcovWA_md : MDiffAt (T% (fun y ↦ cov S_w y (A y))) x :=
      ((cov.contMDiff_apply hA hSw) x).mdifferentiableAt (by simp)
    rw [cov.derivBilinearTensor_apply hb_md hA_md hSw_md (B x)]
    have hev : (fun y : M ↦ g.toNondegenerateMetric y (A y) (S_w y)) =ᶠ[𝓝 x]
        (fun y : M ↦ mvfderiv I fw y (A y)) -
          fun y : M ↦ mvfderiv I ψ y (cov S_w y (A y)) := by
      filter_upwards [U.isOpen.mem_nhds hxU] with y hy
      simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, Pi.sub_apply] using
        hψ_g S_w y hy ((hSw y).mdifferentiableAt (by simp)) (A y)
    have ht1 : MDiffAt (fun y : M ↦ mvfderiv I fw y (A y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hfw_cd (by simp) hA_md
    have ht2 : MDiffAt (fun y : M ↦ mvfderiv I ψ y (cov S_w y (A y))) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply hψ_at (by simp) hcovWA_md
    rw [hev.mvfderiv_eq, mvfderiv_sub ht1 ht2, sub_apply]
    have hg1 : g.toNondegenerateMetric x (cov A x (B x)) (S_w x) =
        mvfderiv I fw x (cov A x (B x)) - mvfderiv I ψ x (cov S_w x (cov A x (B x))) := by
      simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        hψ_g S_w x hxU hSw_md (cov A x (B x))
    have hg2 : g.toNondegenerateMetric x (A x) (cov S_w x (B x)) =
        mvfderiv I (fun y ↦ mvfderiv I ψ y (cov S_w y (B y))) x (A x) -
          mvfderiv I ψ x (cov (fun y ↦ cov S_w y (B y)) x (A x)) := by
      simpa only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] using
        hψ_g (fun y ↦ cov S_w y (B y)) x hxU hcovWB_md (A x)
    rw [hg1, hg2]
  have hcomm := mvfderiv_mlieBracket hfw_cd (by simp) hSu_md hSv_md
  have htor : mlieBracket I S_u S_v x = cov S_v x (S_u x) - cov S_u x (S_v x) :=
    ((CovariantDerivative.isTorsionFree_iff cov).mp htf hSu_md hSv_md).symm
  have hcurv : cov.curvatureTensor x (S_u x) (S_v x) (S_w x) = 0 := by
    rw [hflat x]; rfl
  rw [cov.curvatureTensor_apply x hSu hSv hSw, CovariantDerivative.curvatureOperator_apply]
    at hcurv
  have hcurv_eq :
      cov (fun y ↦ cov S_w y (S_v y)) x (S_u x) - cov (fun y ↦ cov S_w y (S_u y)) x (S_v x) =
        cov S_w x (cov S_v x (S_u x)) - cov S_w x (cov S_u x (S_v x)) := by
    rw [← map_sub, ← htor]
    exact sub_eq_zero.mp hcurv
  have hpsi_curv := congrArg (mvfderiv I ψ x) hcurv_eq
  simp only [map_sub] at hpsi_curv
  have hfw_tor : mvfderiv I fw x (cov S_v x (S_u x)) - mvfderiv I fw x (cov S_u x (S_v x)) =
      mvfderiv I (fun y ↦ mvfderiv I fw y (S_v y)) x (S_u x) -
        mvfderiv I (fun y ↦ mvfderiv I fw y (S_u y)) x (S_v x) := by
    rw [← map_sub, ← htor, hcomm]
  rw [hderiv_pair S_v S_u hSv hSu, hderiv_pair S_u S_v hSu hSv]
  linarith [hpsi_curv, hfw_tor]

end HessianConverse

end Papers.arxiv_2103_10102
