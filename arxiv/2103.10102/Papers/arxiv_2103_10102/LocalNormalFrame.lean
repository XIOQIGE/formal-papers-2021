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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2103_10102.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Local Orthonormal Normal Frames and Restricted Statistical Embeddings

Submanifold restriction and orthonormal normal-frame infrastructure for Section 3.1 of
`arXiv:2103.10102v1`.

## Source correspondence

- `isStatisticalEmbedding_restrictOpen` (§3.1): restricting a statistical embedding to an open
  subset `U : Opens M` yields a statistical embedding for `(g|_U, cov|_U)`.
- `exists_localOrthonormalNormalFrame` (§3.1): every statistical embedding into a Riemannian
  manifold of codimension `r` admits a smooth local `G`-orthonormal normal frame `(ν_a)` on an
  open neighborhood `U` of any point `x₀ : M`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold TauCeti Topology
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

noncomputable section

namespace Papers.arxiv_2103_10102

section OpenExtendHelpers

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M]

private noncomputable def openExtendSectionTangent (U : Opens M)
    (σ : Π x : U, TangentSpace I x) : Π z : M, TangentSpace I z := fun z ↦ by
  classical
  exact if h : z ∈ U then
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, h⟩ (σ ⟨z, h⟩) else 0

private lemma openExtendSectionTangent_coe (U : Opens M) (σ : Π x : U, TangentSpace I x)
    (x : U) :
    openExtendSectionTangent U σ (x : M) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (σ x) := by
  classical
  dsimp only [openExtendSectionTangent]
  split_ifs with h
  · rfl
  · exact absurd x.property h

end OpenExtendHelpers

section OpenSubmanifoldHelpers

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_pullback_mfderiv_sec (f : C^∞⟮I, M; J, S⟯)
    {W : Π y : M, TangentSpace I y} {x : M} (hW : MDiffAt (T% W) x) :
    MDiffAt (fun y : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) y
      ((mfderiv I J f y (W y) : TangentSpace J (f y)))) x := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f x)
  have hx_chart : f x ∈ (chartAt HN (f x)).source := mem_chart_source HN (f x)
  have hx_base : f x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f x)
  let ψ : M → EN := extChartAt J (f x) ∘ f
  have hψ : ContMDiffAt I 𝓘(ℝ, EN) ∞ ψ x :=
    (contMDiffAt_extChartAt' (I := J) (n := ∞) hx_chart).comp x (f.contMDiff x)
  let sec : Π y : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) y :=
    fun y ↦ mfderiv I J f y (W y)
  rw [mdifferentiableAt_section (IB := I) (F := EN)
    (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := sec)]
  refine (TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hW).congr_of_eventuallyEq ?_
  filter_upwards [(f.contMDiff x).continuousAt.preimage_mem_nhds
    ((chartAt HN (f x)).open_source.mem_nhds hx_chart),
    (f.contMDiff x).continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hx_base)]
    with y hy hyb
  change (e ⟨f y, sec y⟩).2 = mvfderiv I ψ y (W y)
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ hyb,
    TangentBundle.continuousLinearMapAt_trivializationAt hy]
  exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hy)
    ((f.contMDiff y).mdifferentiableAt (by simp)) (W y)).symm

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma eventually_clmAt_openExtend (U : Opens M)
    (σ : Π y : U, TangentSpace I y) (x : U) :
    (fun y : U ↦
        (trivializationAt EM (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt ℝ
          (y : M) (openExtendSectionTangent U σ (y : M))) =ᶠ[𝓝 x]
      (fun y : U ↦
        (trivializationAt EM (TangentSpace I : U → Type _) x).continuousLinearMapAt ℝ
          y (σ y)) := by
  let eU := trivializationAt EM (TangentSpace I : U → Type _) x
  let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x,
    eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M)))]
    with y hs hyU hyM
  let z : EM := eM.continuousLinearMapAt ℝ (y : M) (openExtendSectionTangent U σ (y : M))
  have hz : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) := by
    rw [hs, eM.symmL_continuousLinearMapAt hyM, openExtendSectionTangent_coe]
  have hsymm : eU.symmL ℝ y z = σ y :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective hz
  calc
    z = eU.continuousLinearMapAt ℝ y (eU.symmL ℝ y z) := (eU.continuousLinearMapAt_symmL hyU z).symm
    _ = eU.continuousLinearMapAt ℝ y (σ y) := congrArg (eU.continuousLinearMapAt ℝ y) hsymm

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] in
private lemma mdifferentiableAt_openExtendSectionTangent {U : Opens M}
    {σ : Π y : U, TangentSpace I y} {x : U} (hσ : MDiffAt (T% σ) x) :
    MDiffAt (T% (openExtendSectionTangent U σ)) (x : M) := by
  let eU := trivializationAt EM (TangentSpace I : U → Type _) x
  let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x
  have hxM : (x : M) ∈ eM.baseSet :=
    mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  rw [eM.mdifferentiableAt_section_iff I (openExtendSectionTangent U σ) hxM]
  rw [eU.mdifferentiableAt_section_iff I σ hxU] at hσ
  have hM_ev : (fun z : M ↦ (eM ⟨z, openExtendSectionTangent U σ z⟩).2) =ᶠ[𝓝 (x : M)]
      fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSectionTangent U σ z) :=
    Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
      (eM.continuousLinearMapAt_apply_of_mem ℝ hz (openExtendSectionTangent U σ z)).symm
  have hU_ev : (fun y : U ↦ (eU ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y) :=
    Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
      (eU.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)).symm
  have hclmU : MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    hσ.congr_of_eventuallyEq hU_ev.symm
  have hcomp : MDiffAt (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M)
      (openExtendSectionTangent U σ (y : M))) x :=
    hclmU.congr_of_eventuallyEq (eventually_clmAt_openExtend U σ x)
  have hclmM : MDiffAt (fun z : M ↦
      eM.continuousLinearMapAt ℝ z (openExtendSectionTangent U σ z)) (x : M) :=
    ((differentiableWithinAt_localInvariantProp (I := I)
      (I' := 𝓘(ℝ, EM))).liftPropAt_iff_comp_subtype_val (U := U)
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSectionTangent U σ z)) x).mpr hcomp
  exact hclmM.congr_of_eventuallyEq hM_ev

omit [FiniteDimensional ℝ EM] [FiniteDimensional ℝ EN] [IsManifold I ∞ M] [IsManifold J ∞ S] in
private abbrev openRestrictMap (U : Opens M) (f : C^∞⟮I, M; J, S⟯) : C^∞⟮I, U; J, S⟯ :=
  ⟨f ∘ (Subtype.val : U → M), f.contMDiff.comp contMDiff_subtype_val⟩

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma pullback_open_restriction_apply
    (D : CovariantDerivative J EN (TangentSpace J : S → Type _))
    (U : Opens M) (f : C^∞⟮I, M; J, S⟯)
    {sU : Π y : U,
      (((openRestrictMap U f : C^∞⟮I, U; J, S⟯) : U → S) *ᵖ
        (TangentSpace J : S → Type _)) y}
    {sM : Π z : M, ((f : M → S) *ᵖ (TangentSpace J : S → Type _)) z}
    {y : U}
    (hsM : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun z : M ↦ TotalSpace.mk' EN
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) z (sM z)) (y : M))
    (hmatch : ∀ w : U, (sU w : TangentSpace J (f (w : M))) = sM (w : M))
    (v : TangentSpace I y) :
    (D.pullback I (openRestrictMap U f) sU y v : TangentSpace J (f (y : M))) =
      D.pullback I f sM (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v) := by
  let fU : C^∞⟮I, U; J, S⟯ := openRestrictMap U f
  let e := trivializationAt EN (TangentSpace J : S → Type _) (f (y : M))
  have hy_base : f (y : M) ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (f (y : M))
  have hyU_base : fU y ∈ e.baseSet := hy_base
  have hf_at : MDifferentiableAt I J f (y : M) := (f.contMDiff (y : M)).mdifferentiableAt (by simp)
  have hsub_at : MDifferentiableAt I I (Subtype.val : U → M) y :=
    contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have hfU_at : MDifferentiableAt I J fU y := (fU.contMDiff y).mdifferentiableAt (by simp)
  have hsU : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun w : U ↦ TotalSpace.mk' EN
      (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) w (sU w)) y := by
    rw [mdifferentiableAt_section (IB := I) (F := EN)
      (E := (fU : U → S) *ᵖ (TangentSpace J : S → Type _)) (s := sU)]
    have hM_sec := (mdifferentiableAt_section (IB := I) (F := EN)
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := sM)).mp hsM
    have h_ev : (fun w : U ↦ (e ⟨fU w, sU w⟩).2) =ᶠ[𝓝 y]
        fun w : U ↦ (e ⟨f (w : M), sM (w : M)⟩).2 :=
      Filter.Eventually.of_forall fun w ↦ by
        have htot : (⟨fU w, sU w⟩ : TotalSpace EN (TangentSpace J)) =
            ⟨f (w : M), sM (w : M)⟩ := by
          change TotalSpace.mk' EN (f (w : M)) (sU w) = TotalSpace.mk' EN (f (w : M)) (sM (w : M))
          rw [hmatch w]
        exact congrArg (fun p ↦ (e p).2) htot
    exact (hM_sec.comp y hsub_at).congr_of_eventuallyEq h_ev
  have hL := CovariantDerivative.pullback_eq_of_mem_baseSet D fU e hyU_base hfU_at hsU
  have hR := CovariantDerivative.pullback_eq_of_mem_baseSet D f e hy_base hf_at hsM
  have hclmM : MDifferentiableAt I 𝓘(ℝ, EN)
      (fun z ↦ e.continuousLinearMapAt ℝ (f z) (sM z)) (y : M) := by
    refine ((mdifferentiableAt_section (IB := I) (F := EN)
      (E := (f : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := sM)).mp hsM).congr_of_eventuallyEq
      ?_
    filter_upwards [(f.contMDiff (y : M)).continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hy_base)] with z hz
    exact e.continuousLinearMapAt_apply_of_mem ℝ hz (sM z : TangentSpace J (f z))
  have hcomp_clm : (fun w : U ↦ e.continuousLinearMapAt ℝ (fU w) (sU w)) =
      (fun z : M ↦ e.continuousLinearMapAt ℝ (f z) (sM z)) ∘ (Subtype.val : U → M) :=
    funext fun w ↦ by
      change e.continuousLinearMapAt ℝ (f (w : M)) (sU w) = _
      exact congrArg (e.continuousLinearMapAt ℝ (f (w : M))) (hmatch w)
  have hmv : mvfderiv I (fun w : U ↦ e.continuousLinearMapAt ℝ (fU w) (sU w)) y v =
      mvfderiv I (fun z : M ↦ e.continuousLinearMapAt ℝ (f z) (sM z)) (y : M)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v) := by
    rw [hcomp_clm, mvfderiv_comp_apply y hclmM hsub_at v,
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  have hmf : mfderiv I J fU y v =
      mfderiv I J f (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v) := by
    have hcomp_f : (fU : U → S) = (f : M → S) ∘ (Subtype.val : U → M) := rfl
    change mfderiv I J (fU : U → S) y v = _
    rw [hcomp_f, mfderiv_comp_apply y hf_at hsub_at v,
      TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
  have hs_eq : (sU y : TangentSpace J (f (y : M))) = sM (y : M) := hmatch y
  change (D.pullback I fU sU y v : TangentSpace J (f (y : M))) = _
  rw [hL, hR]
  change e.symmL ℝ (f (y : M))
        (mvfderiv I (fun w ↦ e.continuousLinearMapAt ℝ (fU w) (sU w)) y v) +
      TauCeti.Manifold.christoffelForm (Module.finBasis ℝ EN)
        (D.isCovariantDerivativeOn (s := e.baseSet)) (f (y : M)) (sU y) (mfderiv I J fU y v) =
    e.symmL ℝ (f (y : M))
        (mvfderiv I (fun z ↦ e.continuousLinearMapAt ℝ (f z) (sM z)) (y : M)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v)) +
      TauCeti.Manifold.christoffelForm (Module.finBasis ℝ EN)
        (D.isCovariantDerivativeOn (s := e.baseSet)) (f (y : M)) (sM (y : M))
        (mfderiv I J f (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v))
  congr 1
  · exact congrArg (e.symmL ℝ (f (y : M))) hmv
  · rw [hmf]
    exact congrArg (fun (ξ : TangentSpace J (f (y : M))) ↦
      TauCeti.Manifold.christoffelForm (Module.finBasis ℝ EN)
        (D.isCovariantDerivativeOn (s := e.baseSet)) (f (y : M)) ξ
        (mfderiv I J f (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v))) hs_eq

omit [FiniteDimensional ℝ EM] in
/-- Restriction of a statistical embedding `f : M → S` to an open subset `U : Opens M` is again
a statistical embedding for the restricted statistical structure `(g|_U, cov|_U)`. -/
theorem isStatisticalEmbedding_restrictOpen
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (hf : IsStatisticalEmbedding g cov G D f) (U : Opens M) :
    IsStatisticalEmbedding (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U) G D (f ∘ (Subtype.val : U → M)) := by
  obtain ⟨hf_emb, hf_g, hf_cov⟩ := (isStatisticalEmbedding_def g cov G D f).mp hf
  have hsm_emb : Manifold.IsSmoothEmbedding I J ∞ (f ∘ (Subtype.val : U → M)) :=
    hf_emb.comp_subtypeVal U
  let f₀ : C^∞⟮I, M; J, S⟯ := ⟨f, hf_emb.contMDiff⟩
  let fU : C^∞⟮I, U; J, S⟯ := openRestrictMap U f₀
  refine isStatisticalEmbedding_of_induced hsm_emb ?_ ?_
  · intro y u v
    rw [g.restrictOpenTangentSpace_inner,
      mfderiv_comp y ((hf_emb.contMDiff (y : M)).mdifferentiableAt (by simp))
        (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    exact hf_g (y : M) _ _
  · intro Y y hY v z
    let Y_M : Π w : M, TangentSpace I w := openExtendSectionTangent U Y
    have hY_M : MDiffAt (T% Y_M) (y : M) := mdifferentiableAt_openExtendSectionTangent hY
    have hcovU : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y
        (restrictOpenCovariantDerivative cov U Y y v) =
        cov Y_M (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v) :=
      tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hY hY_M
        (Filter.Eventually.of_forall fun w ↦ (openExtendSectionTangent_coe U Y w).symm) v
    have hsec_match : ∀ w : U, (mfderiv I J (f ∘ (Subtype.val : U → M)) w (Y w) :
          TangentSpace J (f (w : M))) =
        mfderiv I J (f₀ : M → S) (w : M) (Y_M (w : M)) := fun w ↦ by
      change mfderiv I J (f ∘ Subtype.val) w (Y w) =
        mfderiv I J f (w : M) (openExtendSectionTangent U Y (w : M))
      rw [mfderiv_comp w ((hf_emb.contMDiff (w : M)).mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe, openExtendSectionTangent_coe]
    have hD_eq := pullback_open_restriction_apply D U f₀
      (sU := fun w : U ↦ mfderiv I J (fU : U → S) w (Y w))
      (sM := fun z : M ↦ mfderiv I J f₀ z (Y_M z))
      (mdifferentiableAt_pullback_mfderiv_sec f₀ hY_M) hsec_match v
    have hz_eq : mfderiv I J (f ∘ (Subtype.val : U → M)) y z =
        mfderiv I J f (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y z) := by
      rw [mfderiv_comp y ((hf_emb.contMDiff (y : M)).mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        ContinuousLinearMap.comp_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe]
    rw [g.restrictOpenTangentSpace_inner, hcovU,
      hf_cov f₀ rfl Y_M (y : M) hY_M
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y z), hz_eq]
    exact congrArg (fun a ↦ G.inner (f (y : M)) a _) hD_eq.symm

end OpenSubmanifoldHelpers

section SmoothGramSchmidt

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
private lemma contMDiffOn_pullback_inner
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {f : M → S} (hf : ContMDiff I J ∞ f) {U : Set M} (hU_open : IsOpen U)
    {σ₁ σ₂ : Π y : M, TangentSpace J (f y)}
    (hσ₁ : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞ (fun y ↦ TotalSpace.mk' EN (f y) (σ₁ y)) U)
    (hσ₂ : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞ (fun y ↦ TotalSpace.mk' EN (f y) (σ₂ y)) U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ G.inner (f y) (σ₁ y) (σ₂ y)) U := by
  intro y hy
  have hG : ContMDiffAt I (J.prod 𝓘(ℝ, EN →L[ℝ] EN →L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (EN →L[ℝ] EN →L[ℝ] ℝ)
        (E := fun w : S ↦ TangentSpace J w →L[ℝ] TangentSpace J w →L[ℝ] ℝ)
        (f z) (G.inner (f z))) y :=
    (G.contMDiff (f y)).comp y (hf y)
  have hσ₁_at := (hσ₁ y hy).contMDiffAt (hU_open.mem_nhds hy)
  have hσ₂_at := (hσ₂ y hy).contMDiffAt (hU_open.mem_nhds hy)
  have hG_y := hG.clm_bundle_apply
    (E₂ := fun w : S ↦ TangentSpace J w →L[ℝ] ℝ) hσ₁_at
  have hp := ContMDiffAt.clm_bundle_apply (E₂ := Bundle.Trivial S ℝ) hG_y hσ₂_at
  have h2 := (Bundle.contMDiffAt_totalSpace_iff.mp hp).2
  simp only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] at h2
  exact h2.contMDiffWithinAt

private def gsVec
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : M → S) {N : ℕ} (Z : Fin N → Π y : M, TangentSpace J (f y)) :
    ℕ → Π y : M, TangentSpace J (f y)
  | k => fun y ↦
    if hk : k < N then
      let u := Z ⟨k, hk⟩ y - ∑ i : Fin k,
        G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y
      (Real.sqrt (G.inner (f y) u u))⁻¹ • u
    else 0

omit [FiniteDimensional ℝ EM] [TopologicalSpace M] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
private lemma gsVec_eq
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    (f : M → S) {N : ℕ} (Z : Fin N → Π y : M, TangentSpace J (f y))
    {k : ℕ} (hk : k < N) (y : M) :
    let u := Z ⟨k, hk⟩ y - ∑ i : Fin k,
      G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y
    gsVec G f Z k y = (Real.sqrt (G.inner (f y) u u))⁻¹ • u := by
  rw [gsVec]
  simp [hk]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [FiniteDimensional ℝ EN] in
private lemma gsVec_properties
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {f : M → S} (hf : ContMDiff I J ∞ f) {N : ℕ}
    {Z : Fin N → Π y : M, TangentSpace J (f y)}
    (hZ : ∀ k, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞ (fun y ↦ TotalSpace.mk' EN (f y) (Z k y)))
    {U : Set M} (hU_open : IsOpen U) (hli : ∀ y ∈ U, LinearIndependent ℝ (fun k ↦ Z k y)) :
    ∀ (k : ℕ) (hkN : k ≤ N),
      (∀ y ∈ U, ∀ i j : Fin k, G.inner (f y) (gsVec G f Z i.1 y) (gsVec G f Z j.1 y) =
        if i = j then 1 else 0) ∧
      (∀ y ∈ U, Submodule.span ℝ (Set.range (fun i : Fin k ↦ gsVec G f Z i.1 y)) =
        Submodule.span ℝ (Set.range (fun i : Fin k ↦ Z ⟨i.1, lt_of_lt_of_le i.2 hkN⟩ y))) ∧
      (∀ i : Fin k, ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (f y) (gsVec G f Z i.1 y)) U) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ _ i ↦ Fin.elim0 i, fun _ _ ↦ by simp, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hk1
    have hk : k < N := hk1
    obtain ⟨ih_orth, ih_span, ih_cd⟩ := ih hk.le
    let rawU : Π y : M, TangentSpace J (f y) := fun y ↦
      Z ⟨k, hk⟩ y - ∑ i : Fin k,
        G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y
    have hraw_orth (y : M) (hy : y ∈ U) (j : Fin k) :
        G.inner (f y) (gsVec G f Z j.1 y) (rawU y) = 0 := by
      dsimp only [rawU]
      rw [map_sub, map_sum,
        Finset.sum_eq_single j (fun i _ hij ↦ by
          rw [map_smul, smul_eq_mul, ih_orth y hy j i]
          simp [hij.symm])
          (fun hmem ↦ absurd (Finset.mem_univ j) hmem),
        map_smul, smul_eq_mul, ih_orth y hy j j]
      simp
    have hraw_ne (y : M) (hy : y ∈ U) : rawU y ≠ 0 := by
      intro h0
      have hZk : Z ⟨k, hk⟩ y = ∑ i : Fin k,
          G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y :=
        sub_eq_zero.mp h0
      have hmem_span : Z ⟨k, hk⟩ y ∈
          Submodule.span ℝ (Set.range (fun i : Fin k ↦ gsVec G f Z i.1 y)) := by
        rw [hZk]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      rw [ih_span y hy, Finsupp.mem_span_range_iff_exists_finsupp] at hmem_span
      obtain ⟨c, hc⟩ := hmem_span
      let cN : Fin N → ℝ := fun m ↦
        if hm : m.1 < k then c ⟨m.1, hm⟩ else if m.1 = k then -1 else 0
      have hcN : ∑ m : Fin N, cN m • Z m y = 0 := by
        have hsplit : (∑ m : Fin N, cN m • Z m y) =
            (∑ i : Fin k, c i • Z ⟨i.1, lt_trans i.2 hk⟩ y) + (-1 : ℝ) • Z ⟨k, hk⟩ y := by
          have hsub : Finset.univ =
              Finset.image (fun i : Fin k ↦ (⟨i.1, lt_trans i.2 hk⟩ : Fin N)) Finset.univ ∪
              ({⟨k, hk⟩} ∪ Finset.filter (fun m : Fin N ↦ k < m.1) Finset.univ) := by
            ext m
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_singleton,
              Finset.mem_filter, true_and]
            refine ⟨fun _ ↦ ?_, fun _ ↦ trivial⟩
            rcases lt_trichotomy m.1 k with hlt | heq | hgt
            · exact Or.inl ⟨⟨m.1, hlt⟩, Fin.ext rfl⟩
            · exact Or.inr (Or.inl (Fin.ext heq))
            · exact Or.inr (Or.inr hgt)
          rw [hsub, Finset.sum_union, Finset.sum_union]
          · have h1 : ∑ m ∈ Finset.image (fun i : Fin k ↦ (⟨i.1, lt_trans i.2 hk⟩ : Fin N))
                Finset.univ, cN m • Z m y = ∑ i : Fin k, c i • Z ⟨i.1, lt_trans i.2 hk⟩ y := by
              rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [cN, i.2]
              · intro a _ b _ hab
                exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) hab)
            have h2 : ∑ m ∈ ({⟨k, hk⟩} : Finset (Fin N)), cN m • Z m y =
                (-1 : ℝ) • Z ⟨k, hk⟩ y := by
              simp [cN]
            have h3 : ∑ m ∈ Finset.filter (fun m : Fin N ↦ k < m.1) Finset.univ,
                cN m • Z m y = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                have hgt : k < m.1 := (Finset.mem_filter.mp hm).2
                simp [cN, hgt.not_gt, hgt.ne']
            rw [h1, h2, h3, add_zero]
          · simp only [Finset.disjoint_left, Finset.mem_singleton, Finset.mem_filter,
              Finset.mem_univ, true_and]
            rintro m rfl hgt
            exact hgt.ne rfl
          · simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and,
              Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, not_or]
            rintro m ⟨i, rfl⟩
            exact ⟨fun h ↦ i.2.ne (congrArg Fin.val h), not_lt_of_gt i.2⟩
        rw [hsplit]
        have hsumc : ∑ i : Fin k, c i • Z ⟨i.1, lt_trans i.2 hk⟩ y =
            c.sum fun i r ↦ r • Z ⟨i.1, lt_trans i.2 hk⟩ y := by
          rw [Finsupp.sum_fintype]
          intro _; exact zero_smul _ _
        rw [hsumc, hc, neg_one_smul, add_neg_cancel]
      have h0k := (Fintype.linearIndependent_iff.mp (hli y hy) cN hcN) ⟨k, hk⟩
      simp [cN] at h0k
    have hraw_pos (y : M) (hy : y ∈ U) : 0 < G.inner (f y) (rawU y) (rawU y) :=
      G.pos (f y) (rawU y) (hraw_ne y hy)
    have hraw_cd : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (f y) (rawU y)) U := by
      have hZ_on : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞
          (fun y ↦ TotalSpace.mk' EN (f y) (Z ⟨k, hk⟩ y)) U :=
        (hZ ⟨k, hk⟩).contMDiffOn
      have hsum_on : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞
          (fun y ↦ TotalSpace.mk' EN (f y) (∑ i : Fin k,
            G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y)) U :=
        ContMDiffOn.sum_sectionAlong (Finset.univ : Finset (Fin k))
          (fun i y ↦ G.inner (f y) (gsVec G f Z i.1 y) (Z ⟨k, hk⟩ y) • gsVec G f Z i.1 y)
          hf.contMDiffOn fun i _ ↦
            (contMDiffOn_pullback_inner G hf hU_open (ih_cd i) hZ_on).smul_totalSpace (ih_cd i)
      exact hZ_on.sub_sectionAlong hsum_on
    have hgs_k_cd : ContMDiffOn I (J.prod 𝓘(ℝ, EN)) ∞
        (fun y ↦ TotalSpace.mk' EN (f y) (gsVec G f Z k y)) U := by
      have hg_on : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ G.inner (f y) (rawU y) (rawU y)) U :=
        contMDiffOn_pullback_inner G hf hU_open hraw_cd hraw_cd
      have hinv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
          (fun y ↦ (Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹) U := by
        intro y hy
        have hr : ContDiffAt ℝ ∞ Real.sqrt (G.inner (f y) (rawU y) (rawU y)) :=
          Real.contDiffAt_sqrt (hraw_pos y hy).ne'
        exact ((hr.contMDiffAt.comp_contMDiffWithinAt y (hg_on y hy)).inv₀
          (Real.sqrt_ne_zero'.mpr (hraw_pos y hy)))
      refine (hinv.smul_totalSpace hraw_cd).congr fun y _ ↦ ?_
      rw [gsVec_eq G f Z hk y]
    have hgs_k_orth (y : M) (hy : y ∈ U) (j : Fin k) :
        G.inner (f y) (gsVec G f Z j.1 y) (gsVec G f Z k y) = 0 := by
      rw [gsVec_eq G f Z hk y, map_smul, smul_eq_mul, hraw_orth y hy j, mul_zero]
    have hgs_k_norm (y : M) (hy : y ∈ U) :
        G.inner (f y) (gsVec G f Z k y) (gsVec G f Z k y) = 1 := by
      rw [gsVec_eq G f Z hk y]
      change G.inner (f y) ((Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ • rawU y)
        ((Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ • rawU y) = 1
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hs : Real.sqrt (G.inner (f y) (rawU y) (rawU y)) *
          Real.sqrt (G.inner (f y) (rawU y) (rawU y)) = G.inner (f y) (rawU y) (rawU y) :=
        Real.mul_self_sqrt (hraw_pos y hy).le
      have hne : Real.sqrt (G.inner (f y) (rawU y) (rawU y)) ≠ 0 :=
        Real.sqrt_ne_zero'.mpr (hraw_pos y hy)
      calc
        (Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ *
            ((Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ *
              G.inner (f y) (rawU y) (rawU y))
          = (Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ *
              ((Real.sqrt (G.inner (f y) (rawU y) (rawU y)))⁻¹ *
                (Real.sqrt (G.inner (f y) (rawU y) (rawU y)) *
                  Real.sqrt (G.inner (f y) (rawU y) (rawU y)))) := by rw [hs]
        _ = 1 := by field_simp [hne]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy i j
      rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj_eq
      · simpa only [Fin.ext_iff] using ih_orth y hy ⟨i, hi'⟩ ⟨j, hj'⟩
      · subst hj_eq
        simp only [Fin.ext_iff, hi'.ne, ↓reduceIte]
        exact hgs_k_orth y hy ⟨i, hi'⟩
      · subst hi_eq
        simp only [Fin.ext_iff, hj'.ne.symm, ↓reduceIte]
        rw [G.symm]
        exact hgs_k_orth y hy ⟨j, hj'⟩
      · subst hi_eq; subst hj_eq
        simp [hgs_k_norm y hy]
    · intro y hy
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rcases i with ⟨i, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
        · have hm : gsVec G f Z i y ∈
              Submodule.span ℝ (Set.range (fun j : Fin k ↦ gsVec G f Z j.1 y)) :=
            Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩
          rw [ih_span y hy] at hm
          exact Submodule.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩) hm
        · subst hi_eq
          change gsVec G f Z i y ∈ _
          rw [gsVec_eq G f Z hk y]
          refine Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩)
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_))
          have hm : gsVec G f Z j.1 y ∈
              Submodule.span ℝ (Set.range (fun m : Fin i ↦ gsVec G f Z m.1 y)) :=
            Submodule.subset_span ⟨j, rfl⟩
          rw [ih_span y hy] at hm
          exact Submodule.span_mono (by
            rintro _ ⟨m, rfl⟩
            exact ⟨⟨m.1, Nat.lt_succ_of_lt m.2⟩, rfl⟩) hm
      · rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        rcases i with ⟨i, hi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
        · have hm : Z ⟨i, lt_trans hi' hk1⟩ y ∈
              Submodule.span ℝ (Set.range (fun j : Fin k ↦ Z ⟨j.1, lt_of_lt_of_le j.2 hk.le⟩ y)) :=
            Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩
          rw [← ih_span y hy] at hm
          exact Submodule.span_mono (by
            rintro _ ⟨j, rfl⟩
            exact ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩) hm
        · subst hi_eq
          have hZk : Z ⟨i, hk1⟩ y = rawU y + ∑ j : Fin i,
              G.inner (f y) (gsVec G f Z j.1 y) (Z ⟨i, hk1⟩ y) • gsVec G f Z j.1 y :=
            (sub_add_cancel _ _).symm
          have hraw_eq : rawU y =
              Real.sqrt (G.inner (f y) (rawU y) (rawU y)) • gsVec G f Z i y := by
            rw [gsVec_eq G f Z hk y, smul_smul,
              mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hraw_pos y hy)), one_smul]
          change Z ⟨i, hk1⟩ y ∈ _
          rw [hZk, hraw_eq]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _
            (Submodule.subset_span ⟨⟨i, Nat.lt_succ_self i⟩, rfl⟩))
            (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
              (Submodule.subset_span ⟨⟨j.1, Nat.lt_succ_of_lt j.2⟩, rfl⟩))
    · intro i
      rcases i with ⟨i, hi⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi_eq
      · exact ih_cd ⟨i, hi'⟩
      · have hval : (⟨i, hi⟩ : Fin (k + 1)).1 = k := hi_eq
        rw [hval]
        exact hgs_k_cd

end SmoothGramSchmidt

section LocalNormalFrame

variable {EM HM M EN HN S : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN}
  [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]

omit [FiniteDimensional ℝ EM] [TopologicalSpace HM] [TopologicalSpace M]
  [ChartedSpace HM M] [IsManifold I ∞ M] in
private lemma exists_local_orthonormal_complement_basis
    (G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y))
    {n r : ℕ} (hdim : Module.finrank ℝ EN = n + r)
    {y₀ : S} {T : Submodule ℝ (TangentSpace J y₀)}
    (hTdim : Module.finrank ℝ T = n) :
    ∃ w : Fin r → TangentSpace J y₀,
      LinearIndependent ℝ w ∧
      (∀ a (u : TangentSpace J y₀), u ∈ T → G.inner y₀ (w a) u = 0) ∧
      (∀ a b, G.inner y₀ (w a) (w b) = if a = b then 1 else 0) := by
  let _ : RiemannianBundle (TangentSpace J : S → Type _) := ⟨G.toRiemannianMetric⟩
  let _ : NormedAddCommGroup (TangentSpace J y₀) := inferInstance
  let _ : InnerProductSpace ℝ (TangentSpace J y₀) := inferInstance
  have hfin_tot : Module.finrank ℝ (TangentSpace J y₀) = n + r := hdim
  have hsum := T.finrank_add_finrank_orthogonal
  have hTorth : Module.finrank ℝ Tᗮ = r := by linarith
  let b := stdOrthonormalBasis ℝ (Tᗮ)
  let e : Fin r ≃ Fin (Module.finrank ℝ Tᗮ) := finCongr hTorth.symm
  let w : Fin r → TangentSpace J y₀ := fun a ↦ (b (e a) : TangentSpace J y₀)
  refine ⟨w, ?_, ?_, ?_⟩
  · have hli := b.toBasis.linearIndependent.comp e e.injective
    exact LinearIndependent.map' hli Tᗮ.subtype (Submodule.ker_subtype Tᗮ)
  · intro a u hu
    have hmem : (b (e a) : TangentSpace J y₀) ∈ Tᗮ := (b (e a)).2
    have h0 := (T.mem_orthogonal (b (e a) : TangentSpace J y₀)).mp hmem u hu
    change G.inner y₀ (b (e a) : TangentSpace J y₀) u = 0
    rw [G.symm, ← G.inner_riemannianBundle y₀]
    exact h0
  · intro a b'
    change G.inner y₀ (b (e a) : TangentSpace J y₀) (b (e b') : TangentSpace J y₀) = _
    rw [← G.inner_riemannianBundle y₀]
    change ⟪b (e a), b (e b')⟫_ℝ = _
    simp only [(orthonormal_iff_ite.mp b.orthonormal) (e a) (e b'), e.injective.eq_iff]

omit [FiniteDimensional ℝ EM] in
/-- Along any statistical embedding `f : M → S` into an ambient statistical manifold of codimension
`r`, every point `x₀ : M` has an open neighborhood `U : Opens M` carrying a smooth `G`-orthonormal
normal frame `ν : Fin r → Π y : U, TangentSpace J (f (y : M))` whose values are pointwise
`G`-orthogonal to `range (mfderiv I J f y)` and together with `range (mfderiv I J f y)` span
`TangentSpace J (f y)` (§3.1). -/
theorem exists_localOrthonormalNormalFrame [T2Space M] [T2Space S]
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    {G : Bundle.ContMDiffRiemannianMetric J ∞ EN (fun y : S ↦ TangentSpace J y)}
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {f : M → S} (hf : IsStatisticalEmbedding g cov G D f)
    {r : ℕ} (hdim : Module.finrank ℝ EN = Module.finrank ℝ EM + r) (x₀ : M) :
    ∃ (U : Opens M), x₀ ∈ U ∧
      ∃ ν : Fin r → Π y : U, TangentSpace J (f (y : M)),
        (∀ a, ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞
          (fun y : U ↦ TotalSpace.mk' EN (E := TangentSpace J) (f (y : M)) (ν a y))) ∧
        (∀ y : U, ∀ a b : Fin r, G.inner (f (y : M)) (ν a y) (ν b y) = if a = b then 1 else 0) ∧
        (∀ y : U, ∀ a : Fin r, ∀ z : TangentSpace I y,
          G.inner (f (y : M)) (ν a y)
            (mfderiv I J (f ∘ (Subtype.val : U → M)) y z) = 0) ∧
        (∀ y : U,
          LinearMap.range (mfderiv I J (f ∘ (Subtype.val : U → M)) y).toLinearMap ⊔
            Submodule.span ℝ (Set.range (fun a : Fin r ↦ ν a y)) = ⊤) := by
  classical
  have hf_cd : ContMDiff I J ∞ f := ((isStatisticalEmbedding_def g cov G D f).mp hf).1.contMDiff
  let _ : FiniteDimensional ℝ EM :=
    Module.Finite.of_injective (mfderiv I J f x₀).toLinearMap (hf.injective_mfderiv x₀)
  let n : ℕ := Module.finrank ℝ EM
  let bT : Module.Basis (Fin n) ℝ (TangentSpace I x₀) := Module.finBasis ℝ (TangentSpace I x₀)
  have hX := fun i : Fin n ↦ FiberBundle.exists_contMDiff_section_eq I EM ∞ (bT i)
  choose X hX_cd hX_eq using hX
  let T₀ : Submodule ℝ (TangentSpace J (f x₀)) :=
    LinearMap.range (mfderiv I J f x₀).toLinearMap
  have hT₀_dim : Module.finrank ℝ T₀ = n := by
    have hinj := hf.injective_mfderiv x₀
    have h0 : Module.finrank ℝ (TangentSpace I x₀) = n := rfl
    rw [← h0]
    exact LinearMap.finrank_range_of_inj hinj
  obtain ⟨w₀, hw₀_li, hw₀_orth, -⟩ := exists_local_orthonormal_complement_basis G hdim hT₀_dim
  have hW := fun a : Fin r ↦ FiberBundle.exists_contMDiff_section_eq J EN ∞ (w₀ a)
  choose W hW_cd hW_eq using hW
  let Z : Fin (n + r) → Π y : M, TangentSpace J (f y) := fun k y ↦
    if hk : k.1 < n then mfderiv I J f y (X ⟨k.1, hk⟩ y)
    else W ⟨k.1 - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hk) k.2⟩ (f y)
  have hZ_cd (k : Fin (n + r)) :
      ContMDiff I (J.prod 𝓘(ℝ, EN)) ∞ (fun y ↦ TotalSpace.mk' EN (f y) (Z k y)) := by
    rcases lt_or_ge k.1 n with hlt | hge
    · have hfn : (fun y ↦ TotalSpace.mk' EN (f y) (Z k y)) =
          fun y ↦ TotalSpace.mk' EN (f y) (mfderiv I J f y (X ⟨k.1, hlt⟩ y)) :=
        funext fun y ↦ by simp [Z, hlt]
      rw [hfn]
      exact (hf_cd.contMDiff_tangentMap (m := ∞) (by simp)).comp (hX_cd ⟨k.1, hlt⟩)
    · have hlt_r : k.1 - n < r := Nat.sub_lt_left_of_lt_add hge k.2
      have hfn : (fun y ↦ TotalSpace.mk' EN (f y) (Z k y)) =
          fun y ↦ TotalSpace.mk' EN (f y) (W ⟨k.1 - n, hlt_r⟩ (f y)) :=
        funext fun y ↦ by simp [Z, hge.not_gt]
      rw [hfn]
      exact (hW_cd ⟨k.1 - n, hlt_r⟩).comp hf_cd
  let eJ := trivializationAt EN (TangentSpace J : S → Type _) (f x₀)
  have hx₀J : f x₀ ∈ eJ.baseSet := FiberBundle.mem_baseSet_trivializationAt' (f x₀)
  have hZ₀_li : LinearIndependent ℝ (fun k : Fin (n + r) ↦ Z k x₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsplit : (∑ k : Fin (n + r), c k • Z k x₀) =
        mfderiv I J f x₀ (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i) +
          ∑ a : Fin r, c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ • w₀ a := by
      have h1 : (∑ k : Fin (n + r), c k • Z k x₀) =
          (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ •
            mfderiv I J f x₀ (bT i)) +
          (∑ a : Fin r, c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ • w₀ a) := by
        rw [Fin.sum_univ_add]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          change c ⟨i.1, Nat.lt_add_right r i.2⟩ • Z ⟨i.1, Nat.lt_add_right r i.2⟩ x₀ = _
          simp only [Z, i.2, ↓reduceDIte, hX_eq]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          change c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ •
              Z ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ x₀ = _
          have hnot : ¬ (n + a.1 < n) := by omega
          simp only [Z, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hW_eq]
      rw [h1, map_sum]
      simp_rw [map_smul]
    rw [hsplit] at hc
    have hw_zero : ∀ a : Fin r, c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ = 0 := by
      rw [Fintype.linearIndependent_iff] at hw₀_li
      refine hw₀_li (fun a ↦ c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩) ?_
      let wsum : TangentSpace J (f x₀) :=
        ∑ a : Fin r, c ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ • w₀ a
      have hwsum_eq : wsum = -mfderiv I J f x₀
          (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i) :=
        eq_neg_of_add_eq_zero_right hc
      have horth : G.inner (f x₀) wsum wsum = 0 := by
        have h1 : G.inner (f x₀) wsum (mfderiv I J f x₀
            (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i)) = 0 := by
          dsimp only [wsum]
          rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun a _ ↦ ?_
          rw [map_smul, smul_apply, smul_eq_mul]
          exact mul_eq_zero_of_right _ (hw₀_orth a _ (LinearMap.mem_range.mpr ⟨_, rfl⟩))
        calc
          G.inner (f x₀) wsum wsum
            = G.inner (f x₀) wsum (-mfderiv I J f x₀
                (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i)) := by rw [hwsum_eq]
          _ = -G.inner (f x₀) wsum (mfderiv I J f x₀
                (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i)) := map_neg _ _
          _ = 0 := by rw [h1, neg_zero]
      by_contra hne
      exact (G.pos (f x₀) wsum hne).ne' horth
    have htan_zero : mfderiv I J f x₀
        (∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i) = 0 := by
      simpa [hw_zero] using hc
    have hsum_i : ∑ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ • bT i = 0 :=
      hf.injective_mfderiv x₀ (htan_zero.trans (map_zero _).symm)
    have hi_zero : ∀ i : Fin n, c ⟨i.1, Nat.lt_add_right r i.2⟩ = 0 :=
      Fintype.linearIndependent_iff.mp bT.linearIndependent _ hsum_i
    intro k
    rcases lt_or_ge k.1 n with hlt | hge
    · exact hi_zero ⟨k.1, hlt⟩
    · have hk_eq : k = ⟨n + (k.1 - n), Nat.add_lt_add_left
          (Nat.sub_lt_left_of_lt_add hge k.2) n⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hk_eq]
      exact hw_zero ⟨k.1 - n, Nat.sub_lt_left_of_lt_add hge k.2⟩
  let bEN : Module.Basis (Fin (n + r)) ℝ EN := by
    have hcard : Fintype.card (Fin (n + r)) = Module.finrank ℝ EN := by
      simp [Fintype.card_fin, hdim, n]
    have hZ_eJ : LinearIndependent ℝ (fun k ↦ (eJ ⟨f x₀, Z k x₀⟩).2) := by
      have hZ_eq (k : Fin (n + r)) : (eJ ⟨f x₀, Z k x₀⟩).2 =
          eJ.continuousLinearMapAt ℝ (f x₀) (Z k x₀) :=
        (eJ.continuousLinearMapAt_apply_of_mem ℝ hx₀J (Z k x₀)).symm
      rw [show (fun k ↦ (eJ ⟨f x₀, Z k x₀⟩).2) =
          (eJ.continuousLinearMapAt ℝ (f x₀) : TangentSpace J (f x₀) →ₗ[ℝ] EN) ∘
            (fun k ↦ Z k x₀) from funext hZ_eq]
      have hinj_clm : Function.Injective
          (eJ.continuousLinearMapAt ℝ (f x₀) : TangentSpace J (f x₀) →ₗ[ℝ] EN) := by
        intro u₁ u₂ hu
        change eJ.continuousLinearMapAt ℝ (f x₀) u₁ = eJ.continuousLinearMapAt ℝ (f x₀) u₂ at hu
        rw [← eJ.coe_continuousLinearEquivAt_eq hx₀J] at hu
        exact (eJ.continuousLinearEquivAt ℝ (f x₀) hx₀J).injective hu
      exact hZ₀_li.map' _ (LinearMap.ker_eq_bot.mpr hinj_clm)
    exact basisOfLinearIndependentOfCardEqFinrank' (fun k ↦ (eJ ⟨f x₀, Z k x₀⟩).2) hZ_eJ hcard
  let U₁_set : Set M := f ⁻¹' eJ.baseSet
  have hU₁_open : IsOpen U₁_set := hf_cd.continuous.isOpen_preimage _ eJ.open_baseSet
  let term (k : Fin (n + r)) (y : M) : EN →L[ℝ] EN :=
    (LinearMap.toContinuousLinearMap (bEN.coord k)).smulRight (eJ ⟨f y, Z k y⟩).2
  let T (y : M) : EN →L[ℝ] EN := ∑ k : Fin (n + r), term k y
  have hT_apply (y : M) (v : EN) : T y v = ∑ k, bEN.coord k v • (eJ ⟨f y, Z k y⟩).2 := by
    simp only [T, term, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hT_x₀ : T x₀ = ContinuousLinearMap.id ℝ EN := by
    ext v
    rw [hT_apply, ContinuousLinearMap.id_apply]
    have hcoord (k : Fin (n + r)) : (eJ ⟨f x₀, Z k x₀⟩).2 = bEN k := by
      simp [bEN, coe_basisOfLinearIndependentOfCardEqFinrank']
    simp_rw [hcoord, Module.Basis.coord_apply]
    exact bEN.sum_repr v
  have hT_cont : ContinuousAt T x₀ := by
    refine ContinuousOn.continuousAt ?_ (hU₁_open.mem_nhds hx₀J)
    have hterm (k : Fin (n + r)) : ContinuousOn (term k) U₁_set := by
      have hZk_cont : ContinuousOn (fun y ↦ (eJ ⟨f y, Z k y⟩).2) U₁_set := by
        intro y hy
        have h1 : ContinuousAt (fun z : M ↦ TotalSpace.mk' EN (f z) (Z k z)) y :=
          (hZ_cd k y).continuousAt
        have hmem : TotalSpace.mk' EN (f y) (Z k y) ∈ eJ.source := by
          rw [eJ.mem_source]
          exact hy
        have h2 : ContinuousAt (fun z : M ↦ eJ (TotalSpace.mk' EN (f z) (Z k z))) y :=
          Filter.Tendsto.comp (eJ.continuousAt hmem) h1
        exact (continuousAt_snd.comp h2).continuousWithinAt
      exact (ContinuousLinearMap.smulRightL ℝ EN EN
        (LinearMap.toContinuousLinearMap (bEN.coord k))).continuous.comp_continuousOn hZk_cont
    change ContinuousOn (fun y ↦ ∑ k ∈ (Finset.univ : Finset (Fin (n + r))), term k y) U₁_set
    refine Finset.induction_on (Finset.univ : Finset (Fin (n + r))) ?_ fun k S hkS hS ↦ ?_
    · simpa using continuousOn_const
    · exact ((hterm k).add hS).congr fun _ _ ↦ Finset.sum_insert hkS
  have hT_inv : (T x₀).IsInvertible := by rw [hT_x₀]; exact ⟨ContinuousLinearEquiv.refl ℝ EN, rfl⟩
  obtain ⟨U₂, hU₂_sub, hU₂_open, hx₀_U₂⟩ :=
    mem_nhds_iff.mp (hT_cont.eventually hT_inv.eventually_nhds)
  let U : Opens M := ⟨U₁_set ∩ U₂, hU₁_open.inter hU₂_open⟩
  have hx₀_U : x₀ ∈ U := ⟨hx₀J, hx₀_U₂⟩
  have hli_U : ∀ y ∈ (U : Set M), LinearIndependent ℝ (fun k ↦ Z k y) := by
    intro y hy
    have hy_base : f y ∈ eJ.baseSet := hy.1
    have hTy_inv : (T y).IsInvertible := hU₂_sub hy.2
    let eqTy : EN ≃L[ℝ] EN := hTy_inv.choose
    have heqTy : (eqTy : EN →L[ℝ] EN) = T y := hTy_inv.choose_spec
    have hBk (k : Fin (n + r)) : (eJ ⟨f y, Z k y⟩).2 = eqTy (bEN k) := by
      change (eJ ⟨f y, Z k y⟩).2 = (eqTy : EN →L[ℝ] EN) (bEN k)
      rw [heqTy, hT_apply]
      simp [Module.Basis.coord_apply, Finsupp.single_apply]
    have hli_EN : LinearIndependent ℝ (fun k ↦ (eJ ⟨f y, Z k y⟩).2) := by
      convert bEN.linearIndependent.map' (eqTy : EN →ₗ[ℝ] EN) eqTy.ker using 1
      exact funext hBk
    have heq_V (k : Fin (n + r)) : Z k y = eJ.symmL ℝ (f y) (eJ ⟨f y, Z k y⟩).2 := by
      rw [← eJ.continuousLinearMapAt_apply_of_mem ℝ hy_base, eJ.symmL_continuousLinearMapAt hy_base]
    have hker : LinearMap.ker (eJ.symmL ℝ (f y)).toLinearMap = ⊥ :=
      LinearMap.ker_eq_bot.mpr fun a b hab ↦ by
        have h' := congrArg (eJ.continuousLinearMapAt ℝ (f y)) hab
        simpa only [ContinuousLinearMap.coe_coe, eJ.continuousLinearMapAt_symmL hy_base] using h'
    convert hli_EN.map' (eJ.symmL ℝ (f y)).toLinearMap hker using 1
    exact funext heq_V
  obtain ⟨horth_nr, hspan_nr, hcd_nr⟩ :=
    gsVec_properties G hf_cd hZ_cd U.isOpen hli_U (n + r) le_rfl
  obtain ⟨horth_n, hspan_n, _⟩ :=
    gsVec_properties G hf_cd hZ_cd U.isOpen hli_U n (Nat.le_add_right n r)
  let ν : Fin r → Π y : U, TangentSpace J (f (y : M)) :=
    fun a y ↦ gsVec G f Z (n + a.1) (y : M)
  refine ⟨U, hx₀_U, ν, ?_, ?_, ?_, ?_⟩
  · intro a
    have hcd_k := hcd_nr ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩
    exact hcd_k.comp_contMDiff contMDiff_subtype_val fun y ↦ y.property
  · intro y a b
    have h := horth_nr (y : M) y.property
      ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩ ⟨n + b.1, Nat.add_lt_add_left b.2 n⟩
    simpa only [ν, Fin.ext_iff, Nat.add_left_cancel_iff] using h
  · intro y a z
    have hXz : mfderiv I J (f ∘ (Subtype.val : U → M)) y z ∈
        Submodule.span ℝ (Set.range (fun i : Fin n ↦ Z ⟨i.1, Nat.lt_add_right r i.2⟩ (y : M))) := by
      have htan_span : Submodule.span ℝ (Set.range (fun i : Fin n ↦ X i (y : M))) = ⊤ := by
        have hsub := hli_U (y : M) y.property
        have hli_X : LinearIndependent ℝ (fun i : Fin n ↦ X i (y : M)) := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          let c' : Fin (n + r) → ℝ := fun k ↦ if hk : k.1 < n then c ⟨k.1, hk⟩ else 0
          have hc' : ∑ k : Fin (n + r), c' k • Z k (y : M) = 0 := by
            rw [Fin.sum_univ_add]
            have hleft : ∑ i : Fin n,
                c' (Fin.castAdd r i) • Z (Fin.castAdd r i) (y : M) =
                mfderiv I J f (y : M) (∑ i : Fin n, c i • X i (y : M)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp [c', Z, i.2, map_smul]
            have hright : ∑ a : Fin r,
                (if hk : (Fin.natAdd n a).1 < n then c ⟨(Fin.natAdd n a).1, hk⟩ else 0) •
                  Z (Fin.natAdd n a) (y : M) = 0 :=
              Finset.sum_eq_zero fun a _ ↦ by simp [show ¬ n + a.1 < n by omega]
            rw [hleft, hright, hc, map_zero, add_zero]
          have h0 := Fintype.linearIndependent_iff.mp hsub _ hc'
          intro i
          simpa [c', i.2] using h0 ⟨i.1, Nat.lt_add_right r i.2⟩
        apply hli_X.span_eq_top_of_card_eq_finrank'
        rw [Fintype.card_fin]
        rfl
      have hmem : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y z ∈
          Submodule.span ℝ (Set.range (fun i : Fin n ↦ X i (y : M))) := by
        rw [htan_span]; exact Submodule.mem_top
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      have hcomp : mfderiv I J (f ∘ (Subtype.val : U → M)) y z =
          mfderiv I J f (y : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y z) := by
        rw [mfderiv_comp_apply y ((hf_cd (y : M)).mdifferentiableAt (by simp))
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) z,
          TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      have hc' : ∑ i : Fin n, c i • X i (y : M) =
          TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y z := by
        rw [← hc]
        exact (Finsupp.sum_fintype c (fun i r ↦ r • X i (y : M))
          (fun _ ↦ zero_smul ℝ _)).symm
      rw [hcomp, ← hc', map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simp [Z, i.2]⟩)
    rw [← hspan_n (y : M) y.property, Finsupp.mem_span_range_iff_exists_finsupp] at hXz
    obtain ⟨c, hc⟩ := hXz
    have hc' : ∑ i : Fin n, c i • gsVec G f Z i.1 (y : M) =
        mfderiv I J (f ∘ (Subtype.val : U → M)) y z := by
      rw [← hc]
      exact (Finsupp.sum_fintype c (fun i r ↦ r • gsVec G f Z i.1 (y : M))
        (fun _ ↦ zero_smul ℝ _)).symm
    rw [← hc', map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, horth_nr (y : M) y.property ⟨n + a.1, Nat.add_lt_add_left a.2 n⟩
      ⟨i.1, Nat.lt_add_right r i.2⟩]
    simp [Fin.ext_iff, show n + a.1 ≠ i.1 by omega]
  · intro y
    have hli_all := hli_U (y : M) y.property
    have hspan_Z : Submodule.span ℝ (Set.range (fun k : Fin (n + r) ↦ Z k (y : M))) = ⊤ := by
      apply hli_all.span_eq_top_of_card_eq_finrank'
      rw [Fintype.card_fin]
      exact hdim.symm
    rw [← hspan_nr (y : M) y.property] at hspan_Z
    apply le_antisymm le_top
    rw [← hspan_Z, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rcases lt_or_ge k.1 n with hlt | hge
    · have hk_mem : gsVec G f Z k.1 (y : M) ∈
          Submodule.span ℝ (Set.range (fun i : Fin n ↦ gsVec G f Z i.1 (y : M))) :=
        Submodule.subset_span ⟨⟨k.1, hlt⟩, rfl⟩
      rw [hspan_n (y : M) y.property] at hk_mem
      refine Submodule.mem_sup_left ?_
      have h_im : Submodule.span ℝ (Set.range (fun i : Fin n ↦ Z ⟨i.1, Nat.lt_add_right r i.2⟩
            (y : M))) ≤
          LinearMap.range (mfderiv I J (f ∘ (Subtype.val : U → M)) y).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨(TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (X i (y : M)), ?_⟩
        change mfderiv I J (f ∘ (Subtype.val : U → M)) y
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (X i (y : M))) = _
        rw [mfderiv_comp_apply y ((hf_cd (y : M)).mdifferentiableAt (by simp))
            (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
          TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.apply_symm_apply]
        simp [Z, i.2]
      exact h_im (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩) hk_mem)
    · refine Submodule.mem_sup_right (Submodule.subset_span ⟨⟨k.1 - n,
        Nat.sub_lt_left_of_lt_add hge k.2⟩, ?_⟩)
      dsimp only [ν]
      congr 2
      omega

end LocalNormalFrame

end Papers.arxiv_2103_10102
