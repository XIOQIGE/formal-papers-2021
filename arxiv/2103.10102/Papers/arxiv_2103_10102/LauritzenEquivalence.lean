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

public import Papers.arxiv_2103_10102.HessianExtension

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Equivalence Between Flat Statistical Embeddings and Lauritzen Embeddings

Formalization of Section 2.4 of `arXiv:2103.10102v1`.

## Source correspondence

- `isLocallyLauritzenEmbeddable_of_isLocallyEmbeddableToFlat` (§2.4): `(i) ⇒ (ii)` of
  `Theorem \ref{equivalence}` via local affine and dual coordinates `(ξ, η)`.
- `isLocallyEmbeddableToFlat_of_isLocallyLauritzenEmbeddable` (§2.4): `(ii) ⇒ (i)` of
  `Theorem \ref{equivalence}` via `exists_hessian_extension_of_lauritzen` and open Hessian
  flat statistical manifolds.
- `equivalence` (§2.4): `Theorem \ref{equivalence}` (local equivalence of flat statistical
  embedding and Lauritzen embedding).
- `alpha` (§2.4): `Proposition \ref{alpha}` (an `N`-dimensional local flat statistical embedding
  yields a `2N`-dimensional local flat statistical embedding for every `α`-connection
  `(g, ∇^{(α)})`).

## Formalization notes

None (uses corrected dual Hesse potential `ψ^*` via
`exists_local_affine_coordinates_and_hesse_potential`; see `ErrataCounterexamples.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

universe v w

section Helpers

private lemma mvfderiv_prodMk_space {EM HM M E₁ E₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {f : M → E₁} {g : M → E₂} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, E₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, E₂) g x)
    (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ (f y, g y)) x v = (mvfderiv I f x v, mvfderiv I g x v) := by
  refine Prod.ext ?_ ?_
  · exact ((ContinuousLinearMap.fst ℝ E₁ E₂).mvfderiv_comp_apply (hf.prodMk_space hg) v).symm
  · exact ((ContinuousLinearMap.snd ℝ E₁ E₂).mvfderiv_comp_apply (hf.prodMk_space hg) v).symm

private lemma isImmersion_prodMk_fst {EM HM M E₁ E₂ : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {f : M → E₁} {g : M → E₂} (hf : Manifold.IsImmersion I 𝓘(ℝ, E₁) ∞ f)
    (hf_cd : ContMDiff I 𝓘(ℝ, E₁) ∞ f) (hg_cd : ContMDiff I 𝓘(ℝ, E₂) ∞ g) :
    Manifold.IsImmersion I 𝓘(ℝ, E₁ × E₂) ∞ (fun x ↦ (f x, g x)) := by
  refine (hf_cd.prodMk_space hg_cd).isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_
  rw [← TauCeti.injective_mvfderiv_iff]
  intro u₁ u₂ hu
  have hf_md : MDifferentiableAt I 𝓘(ℝ, E₁) f x := (hf_cd x).mdifferentiableAt (by simp)
  have hg_md : MDifferentiableAt I 𝓘(ℝ, E₂) g x := (hg_cd x).mdifferentiableAt (by simp)
  have hfst : mvfderiv I f x u₁ = mvfderiv I f x u₂ := by
    rw [show f = (ContinuousLinearMap.fst ℝ E₁ E₂) ∘ fun y ↦ (f y, g y) from rfl,
      (ContinuousLinearMap.fst ℝ E₁ E₂).mvfderiv_comp_apply (hf_md.prodMk_space hg_md) u₁,
      (ContinuousLinearMap.fst ℝ E₁ E₂).mvfderiv_comp_apply (hf_md.prodMk_space hg_md) u₂, hu]
  exact (TauCeti.injective_mvfderiv_iff.mpr (hf.mfderiv_injective (by simp) x)) hfst

private lemma pullback_mvfderiv_affine_coord {EM HM M EN HN S : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN] [TopologicalSpace HN]
    {J : ModelWithCorners ℝ EN HN} [TopologicalSpace S] [ChartedSpace HN S] [IsManifold J ∞ S]
    {D : CovariantDerivative J EN (TangentSpace J : S → Type _)}
    {F : C^∞⟮I, M; J, S⟯} {W : Opens S} {ξ : S → EN}
    (hξ_cd : ContMDiffOn J 𝓘(ℝ, EN) ∞ ξ W)
    (hξ_aff : ∀ y ∈ W, ∀ (Z : Π z : S, TangentSpace J z), MDiffAt (T% Z) y →
      ∀ v : TangentSpace J y, mvfderiv J (fun z ↦ mvfderiv J ξ z (Z z)) y v =
        mvfderiv J ξ y (D Z y v))
    {σ : Π x : M, ((F : M → S) *ᵖ (TangentSpace J : S → Type _)) x} {x : M}
    (hxW : F x ∈ W)
    (hσ : MDiffAt (fun y ↦ TotalSpace.mk' EN
      (E := (F : M → S) *ᵖ (TangentSpace J : S → Type _)) y (σ y)) x)
    (v : TangentSpace I x) :
    mvfderiv J ξ (F x) (D.pullback I F σ x v) =
      mvfderiv I (fun y ↦ mvfderiv J ξ (F y) (σ y)) x v := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  let b := Module.finBasis ℝ EN
  let e := trivializationAt EN (TangentSpace J : S → Type _) (F x)
  have hxS : F x ∈ e.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt EN (TangentSpace J : S → Type _) (F x)
  have hF_md : MDifferentiableAt I J F x := (F.contMDiff x).mdifferentiableAt (by simp)
  let cs : Fin (Module.finrank ℝ EN) → M → ℝ :=
    fun i y ↦ b.coord i (e.continuousLinearMapAt ℝ (F y) (σ y))
  let fr : Fin (Module.finrank ℝ EN) → Π z : S, TangentSpace J z := fun i ↦ e.localFrame b i
  let fr_pb (i : Fin (Module.finrank ℝ EN)) :
      Π y : M, ((F : M → S) *ᵖ (TangentSpace J : S → Type _)) y := fun y ↦ fr i (F y)
  have hσ_clm : MDifferentiableAt I 𝓘(ℝ, EN)
      (fun y ↦ e.continuousLinearMapAt ℝ (F y) (σ y)) x := by
    have h0 := (mdifferentiableAt_section (IB := I) (F := EN)
      (E := (F : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := σ)).mp hσ
    exact h0.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (F.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hxS)) fun y hy ↦ by
          change e.continuousLinearMapAt ℝ (F y) (σ y) = (e ⟨F y, σ y⟩).2
          exact e.continuousLinearMapAt_apply_of_mem ℝ hy (σ y : TangentSpace J (F y))
  have hcs (i : Fin (Module.finrank ℝ EN)) : MDiffAt (cs i) x :=
    (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hσ_clm
  have hfr (i : Fin (Module.finrank ℝ EN)) : MDiffAt (T% (fr i)) (F x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hxS)
  have hfr_pb (i : Fin (Module.finrank ℝ EN)) :
      MDiffAt (fun y : M ↦ TotalSpace.mk' EN
        (E := (F : M → S) *ᵖ (TangentSpace J : S → Type _)) y (fr_pb i y)) x := by
    rw [mdifferentiableAt_section (IB := I) (F := EN)
      (E := (F : M → S) *ᵖ (TangentSpace J : S → Type _)) (s := fr_pb i)]
    exact ((mdifferentiableAt_section (IB := J) (F := EN) (s := fr i)).mp (hfr i)).comp x hF_md
  have hσ_ev : ∀ᶠ y in 𝓝 x, σ y = (∑ i, cs i • fr_pb i) y := by
    filter_upwards [F.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hxS)] with y hy
    have hrep : (σ y : TangentSpace J (F y)) = ∑ i, cs i y • e.localFrame b i (F y) := by
      dsimp only [cs]
      simp_rw [Module.Basis.coord_apply]
      exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy
        (σ y : TangentSpace J (F y))
    have hsum : (∑ i, cs i • fr_pb i) y = (∑ i, cs i y • e.localFrame b i (F y) :
        TangentSpace J (F y)) := by
      simp only [Finset.sum_apply]
      rfl
    exact hrep.trans hsum.symm
  have hsum_mdiff : MDiffAt (fun y ↦ TotalSpace.mk' EN
      (E := (F : M → S) *ᵖ (TangentSpace J : S → Type _)) y ((∑ i, cs i • fr_pb i) y)) x := by
    simpa [Finset.sum_apply] using
      MDifferentiableAt.sum_section (s := Finset.univ) (t := fun i y ↦ (cs i • fr_pb i) y)
        fun i _ ↦ (hcs i).smul_section (hfr_pb i)
  have hD_sum : (D.pullback I F σ x v : TangentSpace J (F x)) =
      ∑ i, (cs i x • D (fr i) (F x) (mfderiv I J F x v) +
        mvfderiv I (cs i) x v • fr i (F x)) := by
    rw [(D.pullback I F).isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsum_mdiff
        Filter.univ_mem hσ_ev,
      TauCeti.Manifold.covariantDerivative_sum (D.pullback I F).isCovariantDerivativeOnUniv
        (Set.mem_univ x) fun i _ ↦ (hcs i).smul_section (hfr_pb i)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(D.pullback I F).isCovariantDerivativeOnUniv.leibniz (hfr_pb i) (hcs i)]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    rw [CovariantDerivative.pullback_comp_apply D F hF_md (hfr i) v]
    rfl
  have hξ_at : ContMDiffAt J 𝓘(ℝ, EN) ∞ ξ (F x) := hξ_cd.contMDiffAt (W.isOpen.mem_nhds hxW)
  have hξ_fr (i : Fin (Module.finrank ℝ EN)) :
      MDiffAt (fun z : S ↦ mvfderiv J ξ z (fr i z)) (F x) :=
    TauCeti.mdifferentiableAt_mvfderiv_apply hξ_at (by simp) (hfr i)
  have hLHS : mvfderiv J ξ (F x) (D.pullback I F σ x v) =
      ∑ i, (cs i x • mvfderiv J (fun z ↦ mvfderiv J ξ z (fr i z)) (F x) (mfderiv I J F x v) +
        mvfderiv I (cs i) x v • mvfderiv J ξ (F x) (fr i (F x))) := by
    rw [hD_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_add, map_smul, map_smul, hξ_aff (F x) hxW (fr i) (hfr i) (mfderiv I J F x v)]
  have hRHS_ev : (fun y ↦ mvfderiv J ξ (F y) (σ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, cs i y • mvfderiv J ξ (F y) (fr i (F y)) := by
    filter_upwards [hσ_ev] with y hy
    have hy' : (σ y : TangentSpace J (F y)) = ∑ i, cs i y • fr i (F y) := by
      rw [hy]
      simp only [Finset.sum_apply]
      rfl
    rw [hy', map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
  have hRHS_term (i : Fin (Module.finrank ℝ EN)) :
      MDiffAt (fun y ↦ cs i y • mvfderiv J ξ (F y) (fr i (F y))) x :=
    (hcs i).smul ((hξ_fr i).comp x hF_md)
  have hRHS : mvfderiv I (fun y ↦ mvfderiv J ξ (F y) (σ y)) x v =
      ∑ i, (cs i x • mvfderiv J (fun z ↦ mvfderiv J ξ z (fr i z)) (F x) (mfderiv I J F x v) +
        mvfderiv I (cs i) x v • mvfderiv J ξ (F x) (fr i (F x))) := by
    rw [hRHS_ev.mvfderiv_eq,
      TauCeti.mvfderiv_fun_sum (u := Finset.univ)
        (f := fun i y ↦ cs i y • mvfderiv J ξ (F y) (fr i (F y))) fun i _ ↦ hRHS_term i,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change mvfderiv I ((cs i) • ((fun z ↦ mvfderiv J ξ z (fr i z)) ∘ F)) x v = _
    rw [mvfderiv_smul (hcs i) ((hξ_fr i).comp x hF_md), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, mvfderiv_comp_apply x (hξ_fr i) hF_md v]
    rfl
  exact hLHS.trans hRHS.symm

private lemma restrictOpen_alphaConnection_apply {EM HM M : Type*}
    [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (U : Opens M) (α : ℝ) {Y : Π y : U, TangentSpace I y} {x : U}
    (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    restrictOpenCovariantDerivative (g.toNondegenerateMetric.alphaConnection cov α) U Y x v =
      (g.restrictOpenTangentSpace U).toNondegenerateMetric.alphaConnection
        (restrictOpenCovariantDerivative cov U) α Y x v := by
  let gU := g.restrictOpenTangentSpace U
  have hgU : gU.toNondegenerateMetric = g.toNondegenerateMetric.restrictOpenTangentSpace U := by
    ext y u w
    rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      g.restrictOpenTangentSpace_inner,
      g.toNondegenerateMetric.restrictOpenTangentSpace_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
  have hconj := areConjugateConnections_restrictOpen
    (g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov) U
  have hconjU : (g.toNondegenerateMetric.restrictOpenTangentSpace U).AreConjugateConnections
      (restrictOpenCovariantDerivative cov U)
      (gU.toNondegenerateMetric.conjugateConnection (restrictOpenCovariantDerivative cov U)) := by
    rw [← hgU]
    exact gU.toNondegenerateMetric.areConjugateConnections_conjugateConnection _
  let YM : Π z : M, TangentSpace I z := fun z ↦ by
    classical
    exact if hz : z ∈ U then TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (Y ⟨z, hz⟩)
      else 0
  have hev_YM : ∀ᶠ y in 𝓝 x,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y) = YM (y : M) :=
    Filter.Eventually.of_forall fun y ↦ by
      classical
      dsimp only [YM]
      split_ifs with h
      · rfl
      · exact absurd y.2 h
  have hYM_md : MDiffAt (T% YM) (x : M) := by
    let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
    let eU := trivializationAt EM (TangentSpace I : U → Type _) x
    have hxM : (x : M) ∈ eM.baseSet :=
      mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M)
    have hxU : x ∈ eU.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x
    rw [eM.mdifferentiableAt_section_iff I YM hxM]
    rw [eU.mdifferentiableAt_section_iff I Y hxU] at hY
    have hM_ev : (fun z : M ↦ (eM ⟨z, YM z⟩).2) =ᶠ[𝓝 (x : M)]
        fun z : M ↦ eM.continuousLinearMapAt ℝ z (YM z) :=
      Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
        (eM.continuousLinearMapAt_apply_of_mem ℝ hz (YM z)).symm
    have hU_ev : (fun y : U ↦ (eU ⟨y, Y y⟩).2) =ᶠ[𝓝 x]
        fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) :=
      Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
        (eU.continuousLinearMapAt_apply_of_mem ℝ hy (Y y)).symm
    have hclm_U : MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y)) x :=
      hY.congr_of_eventuallyEq hU_ev.symm
    have hev_clm : (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (YM (y : M))) =ᶠ[𝓝 x]
        fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) := by
      filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
          (I := I) x,
        eU.open_baseSet.mem_nhds hxU,
        continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds hxM)] with y hs hyU hyM
      let a : EM := eM.continuousLinearMapAt ℝ (y : M) (YM (y : M))
      have ha : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y a) =
          TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (Y y) := by
        rw [hs, eM.symmL_continuousLinearMapAt hyM]
        classical
        dsimp only [YM]
        split_ifs with h
        · rfl
        · exact absurd y.2 h
      have hsymm := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective ha
      exact (eU.continuousLinearMapAt_symmL hyU a).symm.trans
        (congrArg (eU.continuousLinearMapAt ℝ y) hsymm)
    have hclm_M : MDiffAt (fun z : M ↦ eM.continuousLinearMapAt ℝ z (YM z)) (x : M) := by
      have hev_clm' : ((fun z : M ↦ eM.continuousLinearMapAt ℝ z (YM z)) ∘
          (Subtype.val : U → M)) =ᶠ[𝓝 x] fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) :=
        hev_clm
      exact ((differentiableWithinAt_localInvariantProp (I := I)
        (I' := 𝓘(ℝ, EM))).liftPropAt_iff_comp_subtype_val (U := U)
        (fun z : M ↦ eM.continuousLinearMapAt ℝ z (YM z)) x).mpr
        (hclm_U.congr_of_eventuallyEq hev_clm')
    exact hclm_M.congr_of_eventuallyEq hM_ev
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_apply _ _ α Y x v]
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
  rw [tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq
      (g.toNondegenerateMetric.alphaConnection cov α) U hY hYM_md hev_YM v,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_apply _ _ α
      YM (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v),
    map_add, map_smul, map_smul]
  have h1 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
      (restrictOpenCovariantDerivative cov U Y x v) =
      cov YM (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v) :=
    tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hY hYM_md hev_YM v
  have h2 : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
      (gU.toNondegenerateMetric.conjugateConnection
        (restrictOpenCovariantDerivative cov U) Y x v) =
      g.toNondegenerateMetric.conjugateConnection cov YM (x : M)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v) := by
    rw [hconjU.apply_eq_conjugateConnection hY v, ← hconj.apply_eq_conjugateConnection hY v]
    exact tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq
      (g.toNondegenerateMetric.conjugateConnection cov) U hY hYM_md hev_YM v
  rw [← h1, ← h2]

end Helpers

section MainEquivalence

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

/-- Forward direction `(i) ⇒ (ii)` of `Theorem \ref{equivalence}` (§2.4): any statistical manifold
locally embeddable into an `N`-dimensional flat statistical manifold is locally Lauritzen-embeddable
into `V × V^*` for an `N`-dimensional real vector space `V`. -/
theorem isLocallyLauritzenEmbeddable_of_isLocallyEmbeddableToFlat
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    (N : ℕ) (h : IsLocallyEmbeddableToFlat.{v} g cov N) :
    IsLocallyLauritzenEmbeddable.{w} g cov N := by
  rw [isLocallyLauritzenEmbeddable_def]
  intro x₀
  obtain ⟨U₁, hx₀_U₁, EN, _, _, _, HN, _, J, S, _, _, _, _, _, G, D, _, F₁, hdim, hDflat, hF₁⟩ :=
    (isLocallyEmbeddableToFlat_def g cov N).mp h x₀
  have hF₁' := (isStatisticalEmbedding_def (g.restrictOpenTangentSpace U₁)
    (restrictOpenCovariantDerivative cov U₁) G D F₁).mp hF₁
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J (minSmoothness ℝ 2) S := IsManifold.of_le (n := ∞) (by simp)
  let x₀' : U₁ := ⟨x₀, hx₀_U₁⟩
  obtain ⟨W, ξ, η, _, _, V_ξ, V_η, ξ_diff, η_diff, _, _, _, _, hy₀_W, hξ_cd, hη_cd, _, _,
    _, _, _, _, hξ_diff', hη_diff', _, _, _, _, _, _, _, _, _, hG_dξdη, hξ_aff, _⟩ :=
    exists_local_affine_coordinates_and_hesse_potential G D hDflat (F₁ x₀')
  let U_in_U₁ : Opens U₁ := ⟨F₁ ⁻¹' (W : Set S), W.isOpen.preimage hF₁'.1.contMDiff.continuous⟩
  let U_set : Set M := (Subtype.val : U₁ → M) '' (U_in_U₁ : Set U₁)
  have hU_open : IsOpen U_set := U₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U_in_U₁.isOpen
  let U : Opens M := ⟨U_set, hU_open⟩
  have hx₀_U : x₀ ∈ U := ⟨x₀', hy₀_W, rfl⟩
  have hsub : (U : Set M) ⊆ U₁ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let inc : U → U₁ := fun x ↦ ⟨(x : M), hsub x.2⟩
  have hinc_cd : ContMDiff I I ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc).mp contMDiff_subtype_val
  have hinc_mem (x : U) : F₁ (inc x) ∈ W := by
    obtain ⟨y, hyW, hxy⟩ := x.2
    have hinc_eq : inc x = y := Subtype.ext hxy.symm
    rwa [hinc_eq]
  let F_W : U → W := fun x ↦ ⟨F₁ (inc x), hinc_mem x⟩
  have hF_W_emb : Manifold.IsSmoothEmbedding I J ∞ F_W :=
    (isSmoothEmbedding_subOpen hsub hF₁'.1).codRestrict W hinc_mem
  let f₀ : U → EN := fun x ↦ ξ (F₁ (inc x))
  let φ₀ : U → StrongDual ℝ EN := fun x ↦ η (F₁ (inc x))
  have hf₀_eq : f₀ = (Subtype.val : V_ξ → EN) ∘ ξ_diff ∘ F_W := funext fun x ↦ by
    simp only [Function.comp_apply, f₀]
    exact (hξ_diff' (F_W x)).symm
  have hφ₀_eq : φ₀ = (Subtype.val : V_η → StrongDual ℝ EN) ∘ η_diff ∘ F_W := funext fun x ↦ by
    simp only [Function.comp_apply, φ₀]
    exact (hη_diff' (F_W x)).symm
  have hf₀_cd : ContMDiff I 𝓘(ℝ, EN) ∞ f₀ := by
    rw [hf₀_eq]
    exact contMDiff_subtype_val.comp (ξ_diff.contMDiff.comp hF_W_emb.contMDiff)
  have hφ₀_cd : ContMDiff I 𝓘(ℝ, StrongDual ℝ EN) ∞ φ₀ := by
    rw [hφ₀_eq]
    exact contMDiff_subtype_val.comp (η_diff.contMDiff.comp hF_W_emb.contMDiff)
  have hf₀_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EN) ∞ f₀ := by
    refine ⟨hf₀_cd.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_, ?_⟩
    · have hinj1 : Function.Injective (mfderiv I J F_W x) :=
        hF_W_emb.isImmersion.mfderiv_injective (by simp) x
      have hinj2 : Function.Injective (mfderiv J 𝓘(ℝ, EN) ξ_diff (F_W x)) := by
        rw [← ξ_diff.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (ξ_diff.mfderivToContinuousLinearEquiv (by simp) (F_W x)).injective
      have hinj3 : Function.Injective
          (mfderiv 𝓘(ℝ, EN) 𝓘(ℝ, EN) (Subtype.val : V_ξ → EN) (ξ_diff (F_W x))) :=
        TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓘(ℝ, EN)) (ξ_diff (F_W x))
      have hsub_md : MDifferentiableAt 𝓘(ℝ, EN) 𝓘(ℝ, EN)
          (Subtype.val : V_ξ → EN) (ξ_diff (F_W x)) :=
        contMDiff_subtype_val.mdifferentiableAt one_ne_zero
      have hξd_md : MDifferentiableAt J 𝓘(ℝ, EN) ξ_diff (F_W x) :=
        (ξ_diff.contMDiff (F_W x)).mdifferentiableAt (by simp)
      have hFW_md : MDiffAt F_W x := (hF_W_emb.contMDiff x).mdifferentiableAt (by simp)
      rw [hf₀_eq, mfderiv_comp x hsub_md (hξd_md.comp x hFW_md),
        mfderiv_comp x hξd_md hFW_md]
      exact hinj3.comp (hinj2.comp hinj1)
    · rw [hf₀_eq]
      exact Topology.IsEmbedding.subtypeVal.comp
        (ξ_diff.toHomeomorph.isEmbedding.comp hF_W_emb.isEmbedding)
  have hφ₀_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ EN) ∞ φ₀ := by
    refine ⟨hφ₀_cd.isImmersion_of_injective_mfderiv (by simp) fun x ↦ ?_, ?_⟩
    · have hinj1 : Function.Injective (mfderiv I J F_W x) :=
        hF_W_emb.isImmersion.mfderiv_injective (by simp) x
      have hinj2 : Function.Injective (mfderiv J 𝓘(ℝ, StrongDual ℝ EN) η_diff (F_W x)) := by
        rw [← η_diff.mfderivToContinuousLinearEquiv_coe (by simp)]
        exact (η_diff.mfderivToContinuousLinearEquiv (by simp) (F_W x)).injective
      have hinj3 : Function.Injective (mfderiv 𝓘(ℝ, StrongDual ℝ EN) 𝓘(ℝ, StrongDual ℝ EN)
          (Subtype.val : V_η → StrongDual ℝ EN) (η_diff (F_W x))) :=
        TauCeti.Manifold.mfderiv_subtype_val_injective (I := 𝓘(ℝ, StrongDual ℝ EN)) (η_diff (F_W x))
      have hsub_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EN) 𝓘(ℝ, StrongDual ℝ EN)
          (Subtype.val : V_η → StrongDual ℝ EN) (η_diff (F_W x)) :=
        contMDiff_subtype_val.mdifferentiableAt one_ne_zero
      have hηd_md : MDifferentiableAt J 𝓘(ℝ, StrongDual ℝ EN) η_diff (F_W x) :=
        (η_diff.contMDiff (F_W x)).mdifferentiableAt (by simp)
      have hFW_md : MDiffAt F_W x := (hF_W_emb.contMDiff x).mdifferentiableAt (by simp)
      rw [hφ₀_eq, mfderiv_comp x hsub_md (hηd_md.comp x hFW_md),
        mfderiv_comp x hηd_md hFW_md]
      exact hinj3.comp (hinj2.comp hinj1)
    · rw [hφ₀_eq]
      exact Topology.IsEmbedding.subtypeVal.comp
        (η_diff.toHomeomorph.isEmbedding.comp hF_W_emb.isEmbedding)
  have hEmb₀ : IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U) f₀ φ₀ := by
    have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
    rw [isLauritzenEmbedding_def]
    refine ⟨hf₀_emb, hφ₀_emb, ?_, ?_⟩
    · intro x u v
      have hξ_md : MDifferentiableAt J 𝓘(ℝ, EN) ξ (F₁ (inc x)) :=
        (hξ_cd.contMDiffAt (W.isOpen.mem_nhds (hinc_mem x))).mdifferentiableAt (by simp)
      have hη_md : MDifferentiableAt J 𝓘(ℝ, StrongDual ℝ EN) η (F₁ (inc x)) :=
        (hη_cd.contMDiffAt (W.isOpen.mem_nhds (hinc_mem x))).mdifferentiableAt (by simp)
      have hF_md : MDifferentiableAt I J F₁ (inc x) :=
        (hF₁'.1.contMDiff (inc x)).mdifferentiableAt (by simp)
      have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
      change (g.restrictOpenTangentSpace U).inner x u v =
        (mvfderiv I (η ∘ F₁ ∘ inc) x v) (mvfderiv I (ξ ∘ F₁ ∘ inc) x u)
      rw [mvfderiv_comp_apply x hη_md (hF_md.comp x hinc_md) v,
        mfderiv_comp_apply x hF_md hinc_md v,
        mvfderiv_comp_apply x hξ_md (hF_md.comp x hinc_md) u,
        mfderiv_comp_apply x hF_md hinc_md u]
      dsimp only [Function.comp_apply]
      rw [← hG_dξdη (F₁ (inc x)) (hinc_mem x) _ _,
        ← hF₁'.2.1 (inc x) (mfderiv I I inc x u) (mfderiv I I inc x v),
        g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner,
        tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x u,
        tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v]
    · intro Y x hY v z
      let Y₁ := subOpenExtendTangent U U₁ Y
      have hY₁ : MDiffAt (T% Y₁) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
      let F₁C : C^∞⟮I, U₁; J, S⟯ := hF₁.contMDiffMap
      let σ : Π w : U₁, ((F₁C : U₁ → S) *ᵖ (TangentSpace J : S → Type _)) w :=
        fun w ↦ mfderiv I J F₁C w (Y₁ w)
      have hcov_shift : ∀ (f' : U₁ → S) (_ : (F₁C : U₁ → S) = f'),
          G.inner (f' (inc x))
            (D.pullback I F₁C (fun y ↦ mfderiv I J F₁C y (Y₁ y)) (inc x) (mfderiv I I inc x v))
            (mfderiv I J f' (inc x) (mfderiv I I inc x z)) =
          G.inner (F₁C (inc x)) (D.pullback I F₁C σ (inc x) (mfderiv I I inc x v))
            (mfderiv I J F₁C (inc x) (mfderiv I I inc x z)) := by
        rintro _ rfl
        rfl
      have hcov_eq :=
        (hF₁'.2.2 F₁C hF₁.coe_contMDiffMap Y₁ (inc x) hY₁
          (mfderiv I I inc x v) (mfderiv I I inc x z)).trans
          (hcov_shift F₁ hF₁.coe_contMDiffMap)
      have hcov_sub := restrictOpenCovariantDerivative_subOpen_eq cov hsub hY v
      have hξ_at (y : U) : ContMDiffAt J 𝓘(ℝ, EN) ∞ ξ (F₁C (inc y)) := by
        rw [hF₁.coe_contMDiffMap]
        exact hξ_cd.contMDiffAt (W.isOpen.mem_nhds (hinc_mem y))
      have hη_md : MDifferentiableAt J 𝓘(ℝ, StrongDual ℝ EN) η (F₁C (inc x)) := by
        rw [hF₁.coe_contMDiffMap]
        exact (hη_cd.contMDiffAt (W.isOpen.mem_nhds (hinc_mem x))).mdifferentiableAt (by simp)
      have hFC_md : MDifferentiableAt I J F₁C (inc x) :=
        (F₁C.contMDiff (inc x)).mdifferentiableAt (by simp)
      have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
      have htan : MDiffAt (tangentMap I J F₁C ∘ (T% Y₁)) (inc x) :=
        ((F₁C.contMDiff (inc x)).contMDiffAt_tangentMap (m := ∞) (by simp)).mdifferentiableAt
          (by simp) |>.comp (inc x) hY₁
      have hσ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, EN)) (fun w ↦ TotalSpace.mk' EN
          (E := (F₁C : U₁ → S) *ᵖ (TangentSpace J : S → Type _)) w (σ w)) (inc x) := by
        rw [mdifferentiableAt_section (IB := I) (F := EN)
          (E := (F₁C : U₁ → S) *ᵖ (TangentSpace J : S → Type _)) (s := σ)]
        rw [mdifferentiableAt_totalSpace] at htan
        exact htan.2
      have hinc_mem' : F₁C (inc x) ∈ W := by
        simpa only [F₁C, hF₁.coe_contMDiffMap] using hinc_mem x
      have hpb := pullback_mvfderiv_affine_coord hξ_cd hξ_aff hinc_mem' hσ_md
        (mfderiv I I inc x v)
      have hF₁Y₁_md : MDifferentiableAt I 𝓘(ℝ, EN) (fun w : U₁ ↦ mvfderiv J ξ (F₁C w) (σ w))
          (inc x) := by
        have hcomp_md : MDifferentiableAt J.tangent 𝓘(ℝ, EN)
            (fun q : TangentBundle J S ↦ mvfderiv J ξ q.1 q.2) ⟨F₁C (inc x), σ (inc x)⟩ :=
          ((hξ_at x).contMDiffAt_mvfderiv_apply (p := ⟨F₁C (inc x), σ (inc x)⟩)
            (m := ∞) (by simp)).mdifferentiableAt (by simp)
        exact hcomp_md.comp (inc x) htan
      have hf₀_y_eq : (fun y : U ↦ mvfderiv I f₀ y (Y y)) =
          (fun w : U₁ ↦ mvfderiv J ξ (F₁C w) (σ w)) ∘ inc := funext fun y ↦ by
        have hξy : MDifferentiableAt J 𝓘(ℝ, EN) ξ (F₁C (inc y)) :=
          (hξ_at y).mdifferentiableAt (by simp)
        have hFy : MDifferentiableAt I J F₁C (inc y) :=
          (F₁C.contMDiff (inc y)).mdifferentiableAt (by simp)
        have hincy : MDiffAt inc y := (hinc_cd y).mdifferentiableAt (by simp)
        have hY₁y : Y₁ (inc y) = mfderiv I I inc y (Y y) := by
          apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) (inc y)).injective
          have hs := subOpenExtendTangent_inc hsub Y y
          change Y₁ (inc y) = _ at hs
          rw [hs, ContinuousLinearEquiv.apply_symm_apply,
            tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub y (Y y)]
        have hf₀_eq_comp : f₀ = ξ ∘ F₁C ∘ inc := by
          ext q
          simp [f₀, F₁C, hF₁.coe_contMDiffMap]
        rw [hf₀_eq_comp]
        change mvfderiv I (ξ ∘ F₁C ∘ inc) y (Y y) = _
        rw [mvfderiv_comp_apply y hξy (hFy.comp y hincy) (Y y),
          mfderiv_comp_apply y hFy hincy (Y y), ← hY₁y]
        rfl
      have hφ_z : mvfderiv I φ₀ x z =
          mvfderiv J η (F₁C (inc x)) (mfderiv I J F₁C (inc x) (mfderiv I I inc x z)) := by
        have hφ₀_eq_comp : φ₀ = η ∘ F₁C ∘ inc := by
          ext q
          simp [φ₀, F₁C, hF₁.coe_contMDiffMap]
        rw [hφ₀_eq_comp]
        change mvfderiv I (η ∘ F₁C ∘ inc) x z = _
        rw [mvfderiv_comp_apply x hη_md (hFC_md.comp x hinc_md) z,
          mfderiv_comp_apply x hFC_md hinc_md z]
        rfl
      have hf_v : mvfderiv I (fun y ↦ mvfderiv I f₀ y (Y y)) x v =
          mvfderiv J ξ (F₁C (inc x))
            (D.pullback I F₁C σ (inc x) (mfderiv I I inc x v)) := by
        rw [hf₀_y_eq, mvfderiv_comp_apply x hF₁Y₁_md hinc_md v, ← hpb]
      have hgU : (g.restrictOpenTangentSpace U).inner x
            (restrictOpenCovariantDerivative cov U Y x v) z =
          (g.restrictOpenTangentSpace U₁).inner (inc x)
            (restrictOpenCovariantDerivative cov U₁ Y₁ (inc x) (mfderiv I I inc x v))
            (mfderiv I I inc x z) := by
        rw [g.restrictOpenTangentSpace_inner, g.restrictOpenTangentSpace_inner,
          hcov_sub, tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x z]
      have hG_step :
          G.inner (F₁C (inc x)) (D.pullback I F₁C σ (inc x) (mfderiv I I inc x v))
            (mfderiv I J F₁C (inc x) (mfderiv I I inc x z)) =
          mvfderiv J η (F₁C (inc x)) (mfderiv I J F₁C (inc x) (mfderiv I I inc x z))
            (mvfderiv J ξ (F₁C (inc x))
              (D.pullback I F₁C σ (inc x) (mfderiv I I inc x v))) :=
        hG_dξdη (F₁C (inc x)) hinc_mem' _ _
      exact ((hgU.trans hcov_eq).trans hG_step).trans
        (congrArg₂ (fun (A : StrongDual ℝ EN) (u : EN) ↦ A u) hφ_z.symm hf_v.symm)
  let V := EuclideanSpace ℝ (ULift.{w} (Fin N))
  have hdimV : Module.finrank ℝ V = N := finrank_euclideanSpace.trans (by simp)
  let eV : EN ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (hdim.trans hdimV.symm)
  exact ⟨U, hx₀_U, V, inferInstance, inferInstance, inferInstance, eV ∘ f₀, dualLinearEquiv eV ∘ φ₀,
    hdimV, isLauritzenEmbedding_clmEquiv_comp hEmb₀ eV⟩

variable [FiniteDimensional ℝ EM] [T2Space M]

/-- Backward direction `(ii) ⇒ (i)` of `Theorem \ref{equivalence}` (§2.4): any statistical manifold
locally Lauritzen-embeddable into `V × V^*` (`dim V = N`) is locally embeddable into an
`N`-dimensional flat statistical manifold (an open Hessian manifold in `ℝ^N`). -/
theorem isLocallyEmbeddableToFlat_of_isLocallyLauritzenEmbeddable
    {g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)}
    {cov : CovariantDerivative I EM (TangentSpace I : M → Type _)}
    (N : ℕ) (h : IsLocallyLauritzenEmbeddable.{w} g cov N) :
    IsLocallyEmbeddableToFlat.{v} g cov N := by
  rw [isLocallyEmbeddableToFlat_def]
  intro x₀
  obtain ⟨U₁, hx₀_U₁, V, _, _, _, fV, φV, hdimV, hEmbV⟩ :=
    (isLocallyLauritzenEmbeddable_def g cov N).mp h x₀
  let EV := EuclideanSpace ℝ (ULift.{v} (Fin N))
  have hdimEV : Module.finrank ℝ EV = N := finrank_euclideanSpace.trans (by simp)
  let eV : V ≃L[ℝ] EV := ContinuousLinearEquiv.ofFinrankEq (hdimV.trans hdimEV.symm)
  let f₁ : U₁ → EV := eV ∘ fV
  let φ₁ : U₁ → StrongDual ℝ EV := dualLinearEquiv eV ∘ φV
  let g₁ := g.restrictOpenTangentSpace U₁
  let cov₁ := restrictOpenCovariantDerivative cov U₁
  have hEmb₁_pack : IsLauritzenEmbedding g₁ cov₁ f₁ φ₁ :=
    isLauritzenEmbedding_clmEquiv_comp hEmbV eV
  have hEmb₁ := (isLauritzenEmbedding_def g₁ cov₁ f₁ φ₁).mp hEmb₁_pack
  have : IsManifold I (minSmoothness ℝ 2) U₁ := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨U₂, Ω, ψ, hx₀_U₂, h_in_Ω, hψ_cd, hpos, hψ_grad, hψ_hess⟩ :=
    exists_hessian_extension_of_lauritzen hEmb₁_pack ⟨x₀, hx₀_U₁⟩
  let G := hessianRiemannianMetric Ω ψ hψ_cd hpos
  let D := flatOpenConnection Ω
  have hGD_flat : IsFlatStatisticalStructure G D :=
    isFlatStatisticalStructure_hessianRiemannianMetric Ω ψ hψ_cd hpos
  let U_set : Set M := (Subtype.val : U₁ → M) '' (U₂ : Set U₁)
  have hU_open : IsOpen U_set := U₁.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U₂.isOpen
  let U : Opens M := ⟨U_set, hU_open⟩
  have hx₀_U : x₀ ∈ U := ⟨⟨x₀, hx₀_U₁⟩, hx₀_U₂, rfl⟩
  have hsub : (U : Set M) ⊆ U₁ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let inc : U → U₁ := fun x ↦ ⟨(x : M), hsub x.2⟩
  have hinc_cd : ContMDiff I I ∞ inc :=
    (ContMDiff.subtypeVal_comp_iff U₁ inc).mp contMDiff_subtype_val
  have hinc_mem (x : U) : inc x ∈ U₂ := by
    obtain ⟨y, hy, hxy⟩ := x.2
    have hinc_eq : inc x = y := Subtype.ext hxy.symm
    rwa [hinc_eq]
  let fOut : U → Ω := fun x ↦ ⟨f₁ (inc x), h_in_Ω (inc x) (hinc_mem x)⟩
  have hfOut_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EV) ∞ fOut :=
    (isSmoothEmbedding_subOpen hsub hEmb₁.1).codRestrict Ω (fun x ↦ h_in_Ω (inc x) (hinc_mem x))
  have hStat : IsStatisticalEmbedding (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U) G D fOut := by
    refine isStatisticalEmbedding_of_induced hfOut_emb ?_ ?_
    · intro x u v
      have hsub_md : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOut x) :=
        contMDiff_subtype_val.mdifferentiableAt one_ne_zero
      have hfOut_md : MDifferentiableAt I 𝓘(ℝ, EV) fOut x :=
        (hfOut_emb.contMDiff x).mdifferentiableAt (by simp)
      have hf₁_md : MDifferentiableAt I 𝓘(ℝ, EV) f₁ (inc x) :=
        (hEmb₁.1.contMDiff (inc x)).mdifferentiableAt (by simp)
      have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
      rw [hessianRiemannianMetric_inner,
        ← mfderiv_comp_apply (I'' := 𝓘(ℝ, EV)) x hsub_md hfOut_md u,
        ← mfderiv_comp_apply (I'' := 𝓘(ℝ, EV)) x hsub_md hfOut_md v,
        show mfderiv I 𝓘(ℝ, EV) ((Subtype.val : Ω → EV) ∘ fOut) x =
          mfderiv I 𝓘(ℝ, EV) (f₁ ∘ inc) x from rfl,
        mfderiv_comp x hf₁_md hinc_md, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply]
      change _ = fderiv ℝ (fderiv ℝ ψ) (f₁ (inc x)) (mvfderiv I f₁ (inc x) (mfderiv I I inc x u))
        (mvfderiv I f₁ (inc x) (mfderiv I I inc x v))
      rw [hψ_hess (inc x) (hinc_mem x) (mfderiv I I inc x u) (mfderiv I I inc x v),
        g.restrictOpenTangentSpace_inner]
      dsimp only [g₁]
      rw [g.restrictOpenTangentSpace_inner,
        ← tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x u,
        ← tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x v]
    · intro Y x hY v z
      let fOutC : C^∞⟮I, U; 𝓘(ℝ, EV), Ω⟯ := ⟨fOut, hfOut_emb.contMDiff⟩
      let Y₁ := subOpenExtendTangent U U₁ Y
      have hY₁ : MDiffAt (T% Y₁) (inc x) := subOpenExtendTangent_mdiffAt hsub hY
      let σ : Π y : U, ((fOutC : U → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) y :=
        fun y ↦ mfderiv I 𝓘(ℝ, EV) fOutC y (Y y)
      have htan_U : MDiffAt (tangentMap I 𝓘(ℝ, EV) fOutC ∘ (T% Y)) x :=
        ((fOutC.contMDiff x).contMDiffAt_tangentMap (m := ∞) (by simp)).mdifferentiableAt
          (by simp) |>.comp x hY
      have hσ_md : MDifferentiableAt I (I.prod 𝓘(ℝ, EV)) (fun y ↦ TotalSpace.mk' EV
          (E := (fOutC : U → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) y (σ y)) x := by
        rw [mdifferentiableAt_section (IB := I) (F := EV)
          (E := (fOutC : U → Ω) *ᵖ (TangentSpace 𝓘(ℝ, EV) : Ω → Type _)) (s := σ)]
        rw [mdifferentiableAt_totalSpace] at htan_U
        exact htan_U.2
      have hD_pull := flatOpenConnection_pullback_eq hσ_md v
      have hσ_val : (fun y : U ↦ mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC y) (σ y)) =
          fun y : U ↦ mvfderiv I (f₁ ∘ inc) y (Y y) := funext fun y ↦ by
        have hsub_y : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC y) :=
          contMDiff_subtype_val.mdifferentiableAt one_ne_zero
        have hf_y : MDifferentiableAt I 𝓘(ℝ, EV) fOutC y :=
          (fOutC.contMDiff y).mdifferentiableAt (by simp)
        change (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC y))
            (mfderiv I 𝓘(ℝ, EV) fOutC y (Y y)) = _
        rw [← mfderiv_comp_apply (I'' := 𝓘(ℝ, EV)) y hsub_y hf_y (Y y)]
        rfl
      rw [hσ_val] at hD_pull
      have hsub_md : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC x) :=
        contMDiff_subtype_val.mdifferentiableAt one_ne_zero
      have hfOut_md : MDifferentiableAt I 𝓘(ℝ, EV) fOutC x :=
        (fOutC.contMDiff x).mdifferentiableAt (by simp)
      have hf₁_md : MDifferentiableAt I 𝓘(ℝ, EV) f₁ (inc x) :=
        (hEmb₁.1.contMDiff (inc x)).mdifferentiableAt (by simp)
      have hinc_md : MDiffAt inc x := (hinc_cd x).mdifferentiableAt (by simp)
      have hz_val : mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC x)
          (mfderiv I 𝓘(ℝ, EV) fOutC x z) = mvfderiv I f₁ (inc x) (mfderiv I I inc x z) := by
        rw [← mfderiv_comp_apply (I'' := 𝓘(ℝ, EV)) x hsub_md hfOut_md z,
          show (Subtype.val : Ω → EV) ∘ fOutC = f₁ ∘ inc from rfl,
          mfderiv_comp_apply x hf₁_md hinc_md z]
        rfl
      have h_hess_dφ (a : EV) :
          fderiv ℝ (fderiv ℝ ψ) (f₁ (inc x)) a (mvfderiv I f₁ (inc x) (mfderiv I I inc x z)) =
            mvfderiv I φ₁ (inc x) (mfderiv I I inc x z) a := by
        have h_symm : IsSymmSndFDerivAt ℝ ψ (f₁ (inc x)) :=
          (hψ_cd.contDiffAt (Ω.isOpen.mem_nhds (h_in_Ω (inc x) (hinc_mem x)))).isSymmSndFDerivAt
            (by simp)
        have hev : (fun q ↦ fderiv ℝ ψ (f₁ q)) =ᶠ[𝓝 (inc x)] φ₁ := by
          filter_upwards [U₂.isOpen.mem_nhds (hinc_mem x)] with q hq
          exact hψ_grad q hq
        have hfd_at : ContDiffAt ℝ ∞ (fderiv ℝ ψ) (f₁ (inc x)) :=
          (hψ_cd.contDiffAt (Ω.isOpen.mem_nhds (h_in_Ω (inc x) (hinc_mem x)))).fderiv_right
            (m := ∞) (by simp)
        have hfd_md : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV →L[ℝ] ℝ)
            (fderiv ℝ ψ) (f₁ (inc x)) :=
          (hfd_at.differentiableAt (by simp)).mdifferentiableAt
        have hcomp : mvfderiv I (fun q ↦ fderiv ℝ ψ (f₁ q)) (inc x) (mfderiv I I inc x z) =
            fderiv ℝ (fderiv ℝ ψ) (f₁ (inc x))
              (mvfderiv I f₁ (inc x) (mfderiv I I inc x z)) := by
          change mvfderiv I ((fderiv ℝ ψ) ∘ f₁) (inc x) (mfderiv I I inc x z) = _
          rw [mvfderiv_comp_apply (inc x) hfd_md hf₁_md _, TauCeti.mvfderiv_eq_fderiv_apply,
            mvfderiv_apply_eq_mfderiv_apply]
        have h_eq :
            (mvfderiv I (fun q ↦ fderiv ℝ ψ (f₁ q)) (inc x) (mfderiv I I inc x z)) a =
              (mvfderiv I φ₁ (inc x) (mfderiv I I inc x z)) a :=
          DFunLike.congr_fun (DFunLike.congr_fun hev.mvfderiv_eq (mfderiv I I inc x z)) a
        rw [hcomp] at h_eq
        exact (h_symm.eq a (mvfderiv I f₁ (inc x) (mfderiv I I inc x z))).trans h_eq
      have hcomp_Y : (fun y : U ↦ mvfderiv I (f₁ ∘ inc) y (Y y)) =ᶠ[𝓝 x]
          (fun w : U₁ ↦ mvfderiv I f₁ w (Y₁ w)) ∘ inc := by
        filter_upwards with y
        have hfy_md : MDifferentiableAt I 𝓘(ℝ, EV) f₁ (inc y) :=
          (hEmb₁.1.contMDiff (inc y)).mdifferentiableAt (by simp)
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
      have hfY₁_md : MDifferentiableAt I 𝓘(ℝ, EV) (fun w : U₁ ↦ mvfderiv I f₁ w (Y₁ w)) (inc x) :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hEmb₁.1.contMDiff (inc x)) (by simp) hY₁
      have h_inn :
          G.inner (fOutC x) (D.pullback I fOutC σ x v) (mfderiv I 𝓘(ℝ, EV) fOutC x z) =
            fderiv ℝ (fderiv ℝ ψ) (f₁ (inc x))
              (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC x)
                (D.pullback I fOutC σ x v))
              (mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (Subtype.val : Ω → EV) (fOutC x)
                (mfderiv I 𝓘(ℝ, EV) fOutC x z)) :=
        hessianRiemannianMetric_inner Ω ψ hψ_cd hpos (fOutC x)
          (D.pullback I fOutC σ x v) (mfderiv I 𝓘(ℝ, EV) fOutC x z)
      have h_lhs :
          G.inner (fOutC x) (D.pullback I fOutC σ x v) (mfderiv I 𝓘(ℝ, EV) fOutC x z) =
            (mvfderiv I φ₁ (inc x) (mfderiv I I inc x z))
              (mvfderiv I (fun w ↦ mvfderiv I f₁ w (Y₁ w)) (inc x) (mfderiv I I inc x v)) := by
        rw [h_inn, hD_pull, hz_val, h_hess_dφ, hcomp_Y.mvfderiv_eq,
          mvfderiv_comp_apply x hfY₁_md hinc_md v]
      have hgU : (g.restrictOpenTangentSpace U).inner x
            (restrictOpenCovariantDerivative cov U Y x v) z =
          g₁.inner (inc x) (cov₁ Y₁ (inc x) (mfderiv I I inc x v)) (mfderiv I I inc x z) := by
        rw [g.restrictOpenTangentSpace_inner]
        dsimp only [g₁, cov₁]
        rw [g.restrictOpenTangentSpace_inner,
          restrictOpenCovariantDerivative_subOpen_eq cov hsub hY v,
          tangentSpaceOpenEquiv_subOpen_inc_mfderiv hsub x z]
      rw [hgU, hEmb₁.2.2.2 Y₁ (inc x) hY₁ (mfderiv I I inc x v) (mfderiv I I inc x z)]
      exact h_lhs.symm
  exact ⟨U, hx₀_U, EV, inferInstance, inferInstance, inferInstance, EV, inferInstance,
    𝓘(ℝ, EV), Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G, D, inferInstance, fOut, hdimEV, hGD_flat, hStat⟩

/-- Local equivalence of flat statistical embeddings and Lauritzen embeddings
(`Theorem \ref{equivalence}`, §2.4 of `arXiv:2103.10102`): `(M, g, cov)` is locally embeddable to an
`N`-dimensional flat statistical manifold if and only if it is locally Lauritzen-embeddable into
`V × V^*` with `dim V = N`. -/
theorem equivalence
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) (N : ℕ) :
    IsLocallyEmbeddableToFlat.{v} g cov N ↔ IsLocallyLauritzenEmbeddable.{w} g cov N :=
  ⟨isLocallyLauritzenEmbeddable_of_isLocallyEmbeddableToFlat N,
   isLocallyEmbeddableToFlat_of_isLocallyLauritzenEmbeddable N⟩

/-- Amari `α`-connection embedding (`Proposition \ref{alpha}`, §2.4 of `arXiv:2103.10102`): if
`(M, g, cov)` is locally embeddable to an `N`-dimensional flat statistical manifold, then for any
`α : ℝ`, `(M, g, g.toNondegenerateMetric.alphaConnection cov α)` is locally embeddable to a flat
statistical manifold of dimension `2 * N`. -/
theorem alpha
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {N : ℕ} (α : ℝ)
    (h : IsLocallyEmbeddableToFlat.{v} g cov N) :
    IsLocallyEmbeddableToFlat.{v} g (g.toNondegenerateMetric.alphaConnection cov α) (2 * N) := by
  have hL : IsLocallyLauritzenEmbeddable.{v} g cov N := (equivalence g cov N).mp h
  refine (equivalence g (g.toNondegenerateMetric.alphaConnection cov α) (2 * N)).mpr ?_
  rw [isLocallyLauritzenEmbeddable_def]
  intro x₀
  obtain ⟨U, hx₀_U, V, _, _, _, f, φ, hdim, hEmb⟩ :=
    (isLocallyLauritzenEmbeddable_def g cov N).mp hL x₀
  have hEmb_dual := hEmb.dual
  rw [isLauritzenEmbedding_def] at hEmb hEmb_dual
  let gU := g.restrictOpenTangentSpace U
  let covU := restrictOpenCovariantDerivative cov U
  let V' := V × StrongDual ℝ V
  have hdimV' : Module.finrank ℝ V' = 2 * N := by
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, hdim, two_mul]
  let c₁ : ℝ := (1 + α) / 2
  let c₂ : ℝ := (1 - α) / 2
  let F : U → V' := fun x ↦ (f x, c₂ • φ x)
  let Φ₀ : U → StrongDual ℝ V × StrongDual ℝ (StrongDual ℝ V) :=
    fun x ↦ (c₁ • φ x, dualEvalEquiv V (f x))
  let Φ : U → StrongDual ℝ V' := prodDualEquiv V (StrongDual ℝ V) ∘ Φ₀
  let eProd : (StrongDual ℝ V × StrongDual ℝ (StrongDual ℝ V)) →L[ℝ] StrongDual ℝ V' :=
    (prodDualEquiv V (StrongDual ℝ V) : _)
  let eEval : V →L[ℝ] StrongDual ℝ (StrongDual ℝ V) := (dualEvalEquiv V : _)
  let sc₁ : StrongDual ℝ V →L[ℝ] StrongDual ℝ V := c₁ • ContinuousLinearMap.id ℝ (StrongDual ℝ V)
  let sc₂ : StrongDual ℝ V →L[ℝ] StrongDual ℝ V := c₂ • ContinuousLinearMap.id ℝ (StrongDual ℝ V)
  have hF_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V') ∞ F := by
    refine ⟨isImmersion_prodMk_fst hEmb.1.isImmersion hEmb.1.contMDiff
        (sc₂.contDiff.contMDiff.comp hEmb.2.1.contMDiff), ?_⟩
    have hcont : Continuous F := hEmb.1.contMDiff.continuous.prodMk
      (sc₂.continuous.comp hEmb.2.1.contMDiff.continuous)
    exact ⟨Topology.IsInducing.of_comp hcont continuous_fst hEmb.1.isEmbedding.isInducing,
      fun a b hab ↦ hEmb.1.isEmbedding.injective (congrArg Prod.fst hab)⟩
  have hΦ₀_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V × StrongDual ℝ (StrongDual ℝ V))
      ∞ Φ₀ := by
    let Φ₁ : U → StrongDual ℝ (StrongDual ℝ V) × StrongDual ℝ V :=
      fun x ↦ (dualEvalEquiv V (f x), c₁ • φ x)
    have h_ev_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ (StrongDual ℝ V)) ∞
        (dualEvalEquiv V ∘ f) :=
      isSmoothEmbedding_clmEquiv_comp (dualEvalEquiv V) hEmb.1
    have hΦ₁_emb : Manifold.IsSmoothEmbedding I
        𝓘(ℝ, StrongDual ℝ (StrongDual ℝ V) × StrongDual ℝ V) ∞ Φ₁ := by
      refine ⟨isImmersion_prodMk_fst h_ev_emb.isImmersion h_ev_emb.contMDiff
          (sc₁.contDiff.contMDiff.comp hEmb.2.1.contMDiff), ?_⟩
      have hcont : Continuous Φ₁ := h_ev_emb.contMDiff.continuous.prodMk
        (sc₁.continuous.comp hEmb.2.1.contMDiff.continuous)
      exact ⟨Topology.IsInducing.of_comp hcont continuous_fst h_ev_emb.isEmbedding.isInducing,
        fun a b hab ↦ h_ev_emb.isEmbedding.injective (congrArg Prod.fst hab)⟩
    let sw := ContinuousLinearEquiv.prodComm ℝ (StrongDual ℝ (StrongDual ℝ V)) (StrongDual ℝ V)
    exact isSmoothEmbedding_clmEquiv_comp sw hΦ₁_emb
  have hΦ_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V') ∞ Φ :=
    isSmoothEmbedding_clmEquiv_comp (prodDualEquiv V (StrongDual ℝ V)) hΦ₀_emb
  have hEmb_α : IsLauritzenEmbedding gU
      (restrictOpenCovariantDerivative (g.toNondegenerateMetric.alphaConnection cov α) U) F Φ := by
    have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
    rw [isLauritzenEmbedding_def]
    refine ⟨hF_emb, hΦ_emb, ?_, ?_⟩
    · intro x u v
      have hf_md : MDifferentiableAt I 𝓘(ℝ, V) f x :=
        (hEmb.1.contMDiff x).mdifferentiableAt (by simp)
      have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ x :=
        (hEmb.2.1.contMDiff x).mdifferentiableAt (by simp)
      have hΦ₀_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V × StrongDual ℝ (StrongDual ℝ V)) Φ₀ x :=
        (hΦ₀_emb.contMDiff x).mdifferentiableAt (by simp)
      have hsc₁_φ : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) (fun y ↦ c₁ • φ y) x :=
        sc₁.mdifferentiableAt.comp x hφ_md
      have hsc₂_φ : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) (fun y ↦ c₂ • φ y) x :=
        sc₂.mdifferentiableAt.comp x hφ_md
      have hev_f_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ (StrongDual ℝ V))
          (fun y ↦ dualEvalEquiv V (f y)) x := eEval.mdifferentiableAt.comp x hf_md
      have hF_d : mvfderiv I F x u = (mvfderiv I f x u, c₂ • mvfderiv I φ x u) := by
        have hsm : mvfderiv I (fun y ↦ c₂ • φ y) x u = c₂ • mvfderiv I φ x u :=
          sc₂.mvfderiv_comp_apply hφ_md u
        exact (mvfderiv_prodMk_space hf_md hsc₂_φ u).trans (Prod.ext rfl hsm)
      have hΦ_d : mvfderiv I Φ x v =
          eProd (c₁ • mvfderiv I φ x v, dualEvalEquiv V (mvfderiv I f x v)) := by
        change mvfderiv I (eProd ∘ Φ₀) x v = _
        rw [eProd.mvfderiv_comp_apply hΦ₀_md v]
        refine congrArg eProd ?_
        have hsm : mvfderiv I (fun y ↦ c₁ • φ y) x v = c₁ • mvfderiv I φ x v :=
          sc₁.mvfderiv_comp_apply hφ_md v
        have hev : mvfderiv I (fun y ↦ dualEvalEquiv V (f y)) x v =
            dualEvalEquiv V (mvfderiv I f x v) :=
          eEval.mvfderiv_comp_apply hf_md v
        rw [show Φ₀ = fun y ↦ ((fun q ↦ c₁ • φ q) y, (fun q ↦ dualEvalEquiv V (f q)) y) from rfl,
          mvfderiv_prodMk_space hsc₁_φ hev_f_md v, hsm, hev]
      dsimp only [gU]
      rw [hF_d, hΦ_d]
      change _ = prodDualEquiv V (StrongDual ℝ V)
        (c₁ • mvfderiv I φ x v, dualEvalEquiv V (mvfderiv I f x v))
        (mvfderiv I f x u, c₂ • mvfderiv I φ x u)
      rw [prodDualEquiv_apply]
      dsimp only
      rw [dualEvalEquiv_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← hEmb.2.2.1 x u v,
        ← hEmb.2.2.1 x v u, (g.restrictOpenTangentSpace U).symm x v u]
      dsimp only [c₁, c₂]
      ring
    · intro Y x hY v z
      rw [restrictOpen_alphaConnection_apply g cov U α hY v]
      have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ x :=
        (hEmb.2.1.contMDiff x).mdifferentiableAt (by simp)
      have hf_md : MDifferentiableAt I 𝓘(ℝ, V) f x :=
        (hEmb.1.contMDiff x).mdifferentiableAt (by simp)
      have hsc₁_φ : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) (fun y ↦ c₁ • φ y) x :=
        sc₁.mdifferentiableAt.comp x hφ_md
      have hev_f_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ (StrongDual ℝ V))
          (fun y ↦ dualEvalEquiv V (f y)) x := eEval.mdifferentiableAt.comp x hf_md
      have hfY_md : MDifferentiableAt I 𝓘(ℝ, V) (fun y ↦ mvfderiv I f y (Y y)) x :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hEmb.1.contMDiff x) (by simp) hY
      have hφY_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V)
          (fun y ↦ mvfderiv I φ y (Y y)) x :=
        TauCeti.mdifferentiableAt_mvfderiv_apply (hEmb.2.1.contMDiff x) (by simp) hY
      have hsc₂_φY : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V)
          (fun y ↦ c₂ • mvfderiv I φ y (Y y)) x := sc₂.mdifferentiableAt.comp x hφY_md
      have hΦ₀_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V × StrongDual ℝ (StrongDual ℝ V)) Φ₀ x :=
        (hΦ₀_emb.contMDiff x).mdifferentiableAt (by simp)
      have hFY_eq : (fun y ↦ mvfderiv I F y (Y y)) =
          fun y ↦ (mvfderiv I f y (Y y), c₂ • mvfderiv I φ y (Y y)) := funext fun y ↦ by
        have hfy : MDifferentiableAt I 𝓘(ℝ, V) f y :=
          (hEmb.1.contMDiff y).mdifferentiableAt (by simp)
        have hφy : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ y :=
          (hEmb.2.1.contMDiff y).mdifferentiableAt (by simp)
        have hsm : mvfderiv I (fun q ↦ c₂ • φ q) y (Y y) = c₂ • mvfderiv I φ y (Y y) :=
          sc₂.mvfderiv_comp_apply hφy (Y y)
        exact (mvfderiv_prodMk_space hfy (sc₂.mdifferentiableAt.comp y hφy) (Y y)).trans
          (Prod.ext rfl hsm)
      have hFY_d : mvfderiv I (fun y ↦ mvfderiv I F y (Y y)) x v =
          (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v,
            c₂ • mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v) := by
        have hsm : mvfderiv I (fun y ↦ c₂ • mvfderiv I φ y (Y y)) x v =
            c₂ • mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v :=
          sc₂.mvfderiv_comp_apply hφY_md v
        rw [hFY_eq]
        exact (mvfderiv_prodMk_space hfY_md hsc₂_φY v).trans (Prod.ext rfl hsm)
      have hΦ_d : mvfderiv I Φ x z =
          eProd (c₁ • mvfderiv I φ x z, mvfderiv I (dualEvalEquiv V ∘ f) x z) := by
        change mvfderiv I (eProd ∘ Φ₀) x z = _
        rw [eProd.mvfderiv_comp_apply hΦ₀_md z]
        refine congrArg eProd ?_
        have hsm : mvfderiv I (fun y ↦ c₁ • φ y) x z = c₁ • mvfderiv I φ x z :=
          sc₁.mvfderiv_comp_apply hφ_md z
        rw [show Φ₀ = fun y ↦ ((fun q ↦ c₁ • φ q) y, (fun q ↦ dualEvalEquiv V (f q)) y) from rfl,
          mvfderiv_prodMk_space hsc₁_φ hev_f_md z, hsm]
        rfl
      dsimp only [gU, covU]
      rw [hFY_d, hΦ_d]
      change _ = prodDualEquiv V (StrongDual ℝ V)
        (c₁ • mvfderiv I φ x z, mvfderiv I (dualEvalEquiv V ∘ f) x z)
        (mvfderiv I (fun y ↦ mvfderiv I f y (Y y)) x v,
          c₂ • mvfderiv I (fun y ↦ mvfderiv I φ y (Y y)) x v)
      rw [prodDualEquiv_apply]
      dsimp only
      rw [smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
        ← hEmb.2.2.2 Y x hY v z, ← hEmb_dual.2.2.2 Y x hY v z,
        TauCeti.Manifold.ContMDiffNondegenerateMetric.alphaConnection_apply _ _ α Y x v,
        map_add, add_apply, map_smul, smul_apply, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨U, hx₀_U, V', inferInstance, inferInstance, inferInstance, F, Φ, hdimV', hEmb_α⟩

end MainEquivalence

end Papers.arxiv_2103_10102
