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

public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related

/-!
# Open Restrictions of Statistical Connections

Restriction of a tangent-bundle covariant derivative to an open submanifold `U : Opens M`
supporting the local statistical constructions of `arXiv:2103.10102v1`.

## Source correspondence

- §2.1–2.4: open-subset restriction `restrictOpenCovariantDerivative` via
  `TauCeti.Manifold.tangentSpaceOpenEquiv`, preserving `ContMDiffCovariantDerivative`,
  `IsTorsionFree`, `AreConjugateConnections`, `IsStatisticalConnection`, and `curvatureTensor`.

## Formalization notes

None.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section OpenRestriction

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Zero-extended pushforward of a tangent section on `U : Opens M` to `M`. -/
private def openExtendSection (U : Opens M) (σ : Π x : U, TangentSpace I x) :
    Π z : M, TangentSpace I z := fun z ↦ by
  classical
  exact if h : z ∈ U then TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, h⟩ (σ ⟨z, h⟩) else 0

private lemma openExtendSection_coe (U : Opens M) (σ : Π x : U, TangentSpace I x) (x : U) :
    openExtendSection U σ (x : M) = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (σ x) := by
  classical
  dsimp only [openExtendSection]
  split_ifs with h
  · rfl
  · exact absurd x.property h

private lemma openExtendSection_apply_mem (U : Opens M) (σ : Π x : U, TangentSpace I x)
    {z : M} (hz : z ∈ U) :
    openExtendSection U σ z =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, hz⟩ (σ ⟨z, hz⟩) :=
  openExtendSection_coe U σ ⟨z, hz⟩

private lemma openExtendSection_add (U : Opens M) (σ τ : Π x : U, TangentSpace I x) :
    openExtendSection U (σ + τ) = openExtendSection U σ + openExtendSection U τ := by
  classical
  ext z
  by_cases hz : z ∈ U <;> simp [openExtendSection, hz]

private lemma openExtendSection_smul (U : Opens M) (g : U → ℝ)
    (σ : Π x : U, TangentSpace I x) :
    openExtendSection U (g • σ) =
      (fun z ↦ by classical exact if h : z ∈ U then g ⟨z, h⟩ else (0 : ℝ)) •
        openExtendSection U σ := by
  classical
  ext z
  by_cases hz : z ∈ U <;> simp [openExtendSection, hz]

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private lemma eventually_clmAt_open_eq {U : Opens M}
    {σ : Π y : U, TangentSpace I y} {Y : Π z : M, TangentSpace I z} {x : U}
    (hev : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M)) :
    (fun y : U ↦
        (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt ℝ
          (y : M) (Y (y : M))) =ᶠ[𝓝 x]
      (fun y : U ↦
        (trivializationAt E (TangentSpace I : U → Type _) x).continuousLinearMapAt ℝ y (σ y)) := by
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x,
    eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M))), hev]
    with y hs hyU hyM hy
  let z : E := eM.continuousLinearMapAt ℝ (y : M) (Y (y : M))
  have hz : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) := by
    rw [hs, hy]
    exact eM.symmL_continuousLinearMapAt hyM (Y (y : M))
  have hsymm : eU.symmL ℝ y z = σ y :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective hz
  calc
    z = eU.continuousLinearMapAt ℝ y (eU.symmL ℝ y z) := (eU.continuousLinearMapAt_symmL hyU z).symm
    _ = eU.continuousLinearMapAt ℝ y (σ y) := congrArg (eU.continuousLinearMapAt ℝ y) hsymm

private lemma mdifferentiableAt_open_iff {U : Opens M}
    {σ : Π y : U, TangentSpace I y} {Y : Π z : M, TangentSpace I z} {x : U}
    (hev : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M)) :
    MDiffAt (T% Y) (x : M) ↔ MDiffAt (T% σ) x := by
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hxU : x ∈ eU.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x
  have hxM : (x : M) ∈ eM.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M)
  rw [eM.mdifferentiableAt_section_iff I Y hxM, eU.mdifferentiableAt_section_iff I σ hxU]
  have hM_ev : (fun z : M ↦ (eM ⟨z, Y z⟩).2) =ᶠ[𝓝 (x : M)]
      fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y z) :=
    Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
      (eM.continuousLinearMapAt_apply_of_mem ℝ hz (Y z)).symm
  have hU_ev : (fun y : U ↦ (eU ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y) :=
    Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
      (eU.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)).symm
  have h1 : MDiffAt (fun z : M ↦ (eM ⟨z, Y z⟩).2) (x : M) ↔
      MDiffAt (fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y z)) (x : M) :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hM_ev.symm, fun h ↦ h.congr_of_eventuallyEq hM_ev⟩
  have h2 : MDiffAt (fun y : U ↦ (eU ⟨y, σ y⟩).2) x ↔
      MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hU_ev.symm, fun h ↦ h.congr_of_eventuallyEq hU_ev⟩
  have h3 : MDiffAt (fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y z)) (x : M) ↔
      MDiffAt (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (Y (y : M))) x :=
    (differentiableWithinAt_localInvariantProp (I := I)
      (I' := 𝓘(ℝ, E))).liftPropAt_iff_comp_subtype_val (U := U)
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (Y z)) x
  have h4 : MDiffAt (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (Y (y : M))) x ↔
      MDiffAt (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq (eventually_clmAt_open_eq hev).symm,
     fun h ↦ h.congr_of_eventuallyEq (eventually_clmAt_open_eq hev)⟩
  exact h1.trans (h3.trans (h4.trans h2.symm))

private lemma mdifferentiableAt_openExtendSection_iff {U : Opens M}
    {σ : Π x : U, TangentSpace I x} {x : U} :
    MDiffAt (T% (openExtendSection U σ)) (x : M) ↔ MDiffAt (T% σ) x :=
  mdifferentiableAt_open_iff
    (Filter.Eventually.of_forall fun y ↦ (openExtendSection_coe U σ y).symm)

private lemma contMDiffAt_openExtendSection_iff {U : Opens M}
    {σ : Π x : U, TangentSpace I x} {x : U} :
    CMDiffAt ∞ (T% (openExtendSection U σ)) (x : M) ↔ CMDiffAt ∞ (T% σ) x := by
  let eU := trivializationAt E (TangentSpace I : U → Type _) x
  let eM := trivializationAt E (TangentSpace I : M → Type _) (x : M)
  have hxU : x ∈ eU.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x
  have hxM : (x : M) ∈ eM.baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) (x : M)
  rw [eM.contMDiffAt_section_iff hxM, eU.contMDiffAt_section_iff hxU]
  have hM_ev : (fun z : M ↦ (eM ⟨z, openExtendSection U σ z⟩).2) =ᶠ[𝓝 (x : M)]
      fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSection U σ z) :=
    Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
      (eM.continuousLinearMapAt_apply_of_mem ℝ hz (openExtendSection U σ z)).symm
  have hU_ev : (fun y : U ↦ (eU ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y) :=
    Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
      (eU.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)).symm
  have h1 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun z : M ↦ (eM ⟨z, openExtendSection U σ z⟩).2) (x : M) ↔
      ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSection U σ z)) (x : M) :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hM_ev.symm, fun h ↦ h.congr_of_eventuallyEq hM_ev⟩
  have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : U ↦ (eU ⟨y, σ y⟩).2) x ↔
      ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hU_ev.symm, fun h ↦ h.congr_of_eventuallyEq hU_ev⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSection U σ z)) (x : M) ↔
      ContMDiffAt I 𝓘(ℝ, E) ∞
        (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (openExtendSection U σ (y : M))) x :=
    (contDiffWithinAt_localInvariantProp (I := I)
      (I' := 𝓘(ℝ, E)) ∞).liftPropAt_iff_comp_subtype_val (U := U)
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (openExtendSection U σ z)) x
  have hclm := eventually_clmAt_open_eq (x := x)
    (Filter.Eventually.of_forall fun y ↦ (openExtendSection_coe U σ y).symm)
  have h4 : ContMDiffAt I 𝓘(ℝ, E) ∞
      (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (openExtendSection U σ (y : M))) x ↔
      ContMDiffAt I 𝓘(ℝ, E) ∞ (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hclm.symm, fun h ↦ h.congr_of_eventuallyEq hclm⟩
  exact h1.trans (h3.trans (h4.trans h2.symm))

/-- Restriction of a tangent-bundle covariant derivative `cov` on `M` to an open submanifold
`U : Opens M`, conjugated by `TauCeti.Manifold.tangentSpaceOpenEquiv`. -/
def restrictOpenCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M) :
    CovariantDerivative I E (TangentSpace I : U → Type _) where
  toFun σ x :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm.toContinuousLinearMap.comp
      ((cov (openExtendSection U σ) (x : M)).comp
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap)
  isCovariantDerivativeOnUniv :=
    { add := by
        intro σ σ' x hσ hσ' _
        have hσM : MDiffAt (T% (openExtendSection U σ)) (x : M) :=
          mdifferentiableAt_openExtendSection_iff.mpr hσ
        have hσ'M : MDiffAt (T% (openExtendSection U σ')) (x : M) :=
          mdifferentiableAt_openExtendSection_iff.mpr hσ'
        ext v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, add_apply]
        rw [openExtendSection_add, cov.isCovariantDerivativeOnUniv.add hσM hσ'M, add_apply, map_add]
      leibniz := by
        classical
        intro σ g x hσ hg _
        let gExt : M → ℝ := fun z ↦ if h : z ∈ U then g ⟨z, h⟩ else 0
        have hg_comp : gExt ∘ (Subtype.val : U → M) = g := funext fun y ↦ by
          dsimp only [Function.comp_def, gExt]
          split_ifs with h
          · rfl
          · exact absurd y.property h
        have hg' : MDiffAt (gExt ∘ (Subtype.val : U → M)) x := by rwa [hg_comp]
        have hgExt : MDiffAt gExt (x : M) :=
          ((differentiableWithinAt_localInvariantProp (I := I)
            (I' := 𝓘(ℝ, ℝ))).liftPropAt_iff_comp_subtype_val (U := U) gExt x).mpr hg'
        have hx_gExt : gExt (x : M) = g x := by
          dsimp only [gExt]
          split_ifs with h
          · rfl
          · exact absurd x.property h
        have hdg : (mvfderiv I gExt (x : M)).comp
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap =
            mvfderiv I g x := by
          ext v
          have hm : (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x) v =
              mfderiv I I (Subtype.val : U → M) x v := by
            rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hm,
            ← mvfderiv_comp_apply x hgExt (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v,
            hg_comp]
        have hσM : MDiffAt (T% (openExtendSection U σ)) (x : M) :=
          mdifferentiableAt_openExtendSection_iff.mpr hσ
        have hsmul : openExtendSection U (g • σ) = gExt • openExtendSection U σ :=
          openExtendSection_smul U g σ
        ext v
        have hdgv : mvfderiv I gExt (x : M)
            (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v) = mvfderiv I g x v :=
          DFunLike.congr_fun hdg v
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
        rw [hsmul, cov.isCovariantDerivativeOnUniv.leibniz hσM hgExt]
        simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
        rw [map_add, map_smul, map_smul, openExtendSection_coe,
          ContinuousLinearEquiv.symm_apply_apply, hx_gExt, hdgv]
        rfl }

private lemma restrictOpenCovariantDerivative_apply
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    (σ : Π x : U, TangentSpace I x) (x : U) (v : TangentSpace I x) :
    restrictOpenCovariantDerivative cov U σ x v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov (openExtendSection U σ) (x : M)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)) := rfl

/-- Pointwise comparison between `restrictOpenCovariantDerivative cov U` on `σ` and `cov` on any
locally matching differentiable ambient vector field `Y`. -/
theorem tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    {σ : Π y : U, TangentSpace I y} {Y : Π z : M, TangentSpace I z} {x : U}
    (hσ : MDiffAt (T% σ) x) (hY : MDiffAt (T% Y) (x : M))
    (hev : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M))
    (v : TangentSpace I x) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
        (restrictOpenCovariantDerivative cov U σ x v) =
      cov Y (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v) := by
  rw [restrictOpenCovariantDerivative_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [Filter.Eventually, nhds_subtype, Filter.mem_comap] at hev
  obtain ⟨t, ht, hsub⟩ := hev
  have hevM : openExtendSection U σ =ᶠ[𝓝 (x : M)] Y := by
    filter_upwards [ht, U.isOpen.mem_nhds x.property] with z hzt hzU
    rw [openExtendSection_apply_mem U σ hzU]
    exact hsub hzt
  have hcov_eq := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (mdifferentiableAt_openExtendSection_iff.mpr hσ) hY Filter.univ_mem hevM
  exact DFunLike.congr_fun hcov_eq _

/-- Pointwise formula for `restrictOpenCovariantDerivative cov U` in terms of any locally matching
differentiable ambient vector field `Y`. -/
theorem restrictOpenCovariantDerivative_eq_symm
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    {σ : Π y : U, TangentSpace I y} {Y : Π z : M, TangentSpace I z} {x : U}
    (hσ : MDiffAt (T% σ) x) (hY : MDiffAt (T% Y) (x : M))
    (hev : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M))
    (v : TangentSpace I x) :
    restrictOpenCovariantDerivative cov U σ x v =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov Y (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)) := by
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hσ hY hev v

/-- On an open submanifold `U`, `restrictOpenCovariantDerivative cov U` agrees on restricted ambient
sections `y ↦ (tangentSpaceOpenEquiv y).symm (Y y)` with `cov Y`. -/
theorem tangentSpaceOpenEquiv_restrictOpenCovariantDerivative
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _)) (U : Opens M)
    {Y : Π z : M, TangentSpace I z} {x : U} (hY : MDiffAt (T% Y) (x : M))
    (v : TangentSpace I x) :
    TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x
        (restrictOpenCovariantDerivative cov U
          (fun y : U ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (Y (y : M)))
          x v) =
      cov Y (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v) := by
  let σ : Π y : U, TangentSpace I y :=
    fun y ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm (Y (y : M))
  have hev : ∀ᶠ y in 𝓝 x,
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M) :=
    Filter.Eventually.of_forall fun y ↦
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).apply_symm_apply (Y (y : M))
  have hσU : MDiffAt (T% σ) x := (mdifferentiableAt_open_iff hev).mp hY
  exact tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hσU hY hev v

/-- Open restriction of a `C^∞` connection is `C^∞` on `U`. -/
instance instContMDiffCovariantDerivativeRestrictOpen [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (U : Opens M) :
    ContMDiffCovariantDerivative (restrictOpenCovariantDerivative cov U) ∞ where
  contMDiff.contMDiff {σ} hσ := by
    rw [contMDiffOn_univ] at hσ ⊢
    have hσM : CMDiff[(U : Set M)] (↑(⊤ : ℕ∞) + 1) (T% (openExtendSection U σ)) := fun z hz ↦
      (contMDiffAt_openExtendSection_iff.mpr
        ((hσ ⟨z, hz⟩).of_le (by simp))).contMDiffWithinAt.of_le (by simp)
    have hcovU := (cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) U.isOpen).contMDiff hσM
    intro x
    have hcov_at : ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E)) (⊤ : ℕ∞)
        (fun z : M ↦ TotalSpace.mk' (E →L[ℝ] E)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] TangentSpace I z) z
          (cov (openExtendSection U σ) z)) (x : M) :=
      (hcovU (x : M) x.property).contMDiffAt (U.isOpen.mem_nhds x.property)
    have ha := (contMDiffAt_hom_bundle _).mp
      (hcov_at.comp x (contMDiff_subtype_val (I := I) (U := U)).contMDiffAt)
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ha.2.congr_of_eventuallyEq ?_⟩
    filter_upwards [(continuousAt_id.prodMk continuousAt_id).eventually
        (TauCeti.Manifold.eventually_inCoordinates_openTangentSpaceHom_eq
          (I := I) (I' := I) x x)] with y he
    exact he (cov (openExtendSection U σ) (y : M))

/-- Open restriction preserves torsion-freeness of a tangent-bundle connection. -/
theorem IsTorsionFree.restrictOpen [CompleteSpace E]
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (ht : cov.IsTorsionFree) (U : Opens M) :
    (restrictOpenCovariantDerivative cov U).IsTorsionFree := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  rw [CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have hXM : MDiffAt (T% (openExtendSection U X)) (x : M) :=
    mdifferentiableAt_openExtendSection_iff.mpr hX
  have hYM : MDiffAt (T% (openExtendSection U Y)) (x : M) :=
    mdifferentiableAt_openExtendSection_iff.mpr hY
  have hM := (CovariantDerivative.isTorsionFree_iff cov).mp ht hXM hYM
  rw [openExtendSection_coe, openExtendSection_coe] at hM
  apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).injective
  rw [map_sub, restrictOpenCovariantDerivative_apply, restrictOpenCovariantDerivative_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, hM]
  have hlie := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := (Subtype.val : U → M)) (V := X) (W := Y)
    (V' := openExtendSection U X) (W' := openExtendSection U Y)
    (contMDiff_subtype_val.contMDiffAt (n := ∞)) (by simp) hX hY hXM hYM
    (Filter.Eventually.of_forall fun y ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        openExtendSection_coe])
    (Filter.Eventually.of_forall fun y ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        openExtendSection_coe])
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hlie
  exact hlie.symm

/-- Open restriction preserves conjugacy of connections with respect to a smooth nondegenerate
metric. -/
theorem areConjugateConnections_restrictOpen
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : g.AreConjugateConnections cov covDual) (U : Opens M) :
    (g.restrictOpenTangentSpace U).AreConjugateConnections
      (restrictOpenCovariantDerivative cov U) (restrictOpenCovariantDerivative covDual U) := by
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff] at h ⊢
  intro x Y Z hY hZ v
  have hYM : MDiffAt (T% (openExtendSection U Y)) (x : M) :=
    mdifferentiableAt_openExtendSection_iff.mpr hY
  have hZM : MDiffAt (T% (openExtendSection U Z)) (x : M) :=
    mdifferentiableAt_openExtendSection_iff.mpr hZ
  have hgU (y : U) (w₁ w₂ : TangentSpace I y) :
      (g.restrictOpenTangentSpace U).toContMDiffSection y w₁ w₂ =
        g.toContMDiffSection (y : M)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y w₁)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y w₂) :=
    g.restrictOpenTangentSpace_apply U y w₁ w₂
  have hcomp : (fun y : U ↦ (g.restrictOpenTangentSpace U) y (Y y) (Z y)) =
      (fun z : M ↦ g z (openExtendSection U Y z) (openExtendSection U Z z)) ∘
        (Subtype.val : U → M) := funext fun y ↦ by
    change (g.restrictOpenTangentSpace U).toContMDiffSection y (Y y) (Z y) = _
    simp [hgU, openExtendSection_coe]
  have hdiff : MDiffAt (fun z : M ↦ g z (openExtendSection U Y z) (openExtendSection U Z z))
      (x : M) :=
    g.mdifferentiableAt_apply hYM hZM
  rw [hcomp, mvfderiv_comp_apply x hdiff (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) v,
    TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
    h hYM hZM (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)]
  change _ =
    (g.restrictOpenTangentSpace U).toContMDiffSection x
      (restrictOpenCovariantDerivative cov U Y x v) (Z x) +
    (g.restrictOpenTangentSpace U).toContMDiffSection x
      (Y x) (restrictOpenCovariantDerivative covDual U Z x v)
  rw [hgU x (restrictOpenCovariantDerivative cov U Y x v) (Z x),
    hgU x (Y x) (restrictOpenCovariantDerivative covDual U Z x v),
    restrictOpenCovariantDerivative_apply, restrictOpenCovariantDerivative_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    openExtendSection_coe, openExtendSection_coe]

/-- Open restriction preserves statisticality of a connection with respect to a smooth nondegenerate
metric. -/
theorem isStatisticalConnection_restrictOpen [FiniteDimensional ℝ E]
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    (h : g.IsStatisticalConnection cov) (U : Opens M) :
    (g.restrictOpenTangentSpace U).IsStatisticalConnection
      (restrictOpenCovariantDerivative cov U) := by
  refine ((g.restrictOpenTangentSpace U).isStatisticalConnection_iff _).mpr ?_
  have ht := IsTorsionFree.restrictOpen
    ((g.isStatisticalConnection_iff cov).mp h).1 U
  refine ⟨ht, ?_⟩
  rw [← (g.restrictOpenTangentSpace U).isTorsionFree_conjugateConnection_iff_isCodazziPair ht,
    CovariantDerivative.isTorsionFree_iff]
  intro X Y x hX hY
  have hDualStat := (g.isStatisticalConnection_conjugateConnection_iff cov).mpr h
  have hconj := areConjugateConnections_restrictOpen
    (g.areConjugateConnections_conjugateConnection cov) U
  rw [← hconj.apply_eq_conjugateConnection hY (X x),
    ← hconj.apply_eq_conjugateConnection hX (Y x)]
  exact (CovariantDerivative.isTorsionFree_iff _).mp
    (IsTorsionFree.restrictOpen ((g.isStatisticalConnection_iff _).mp hDualStat).1 U) hX hY

/-- Curvature tensor of `restrictOpenCovariantDerivative` equals the restricted ambient curvature
tensor. -/
theorem curvatureTensor_restrictOpen [FiniteDimensional ℝ E] [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (U : Opens M) (x : U)
    (u v w : TangentSpace I x) :
    (restrictOpenCovariantDerivative cov U).curvatureTensor x u v w =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm
        (cov.curvatureTensor (x : M)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x u)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
          (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x w)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  rw [← hXx, ← hYx, ← hZx,
    (restrictOpenCovariantDerivative cov U).curvatureTensor_apply x hX hY hZ]
  have hXM : CMDiff[(U : Set M)] ∞ (T% (openExtendSection U X)) := fun z hz ↦
    (contMDiffAt_openExtendSection_iff.mpr (hX ⟨z, hz⟩)).contMDiffWithinAt
  have hYM : CMDiff[(U : Set M)] ∞ (T% (openExtendSection U Y)) := fun z hz ↦
    (contMDiffAt_openExtendSection_iff.mpr (hY ⟨z, hz⟩)).contMDiffWithinAt
  have hZM : CMDiff[(U : Set M)] ∞ (T% (openExtendSection U Z)) := fun z hz ↦
    (contMDiffAt_openExtendSection_iff.mpr (hZ ⟨z, hz⟩)).contMDiffWithinAt
  have hcurvM := cov.curvatureTensor_apply_of_contMDiffOn (x : M) U.isOpen x.property hXM hYM hZM
  rw [openExtendSection_coe, openExtendSection_coe, openExtendSection_coe] at hcurvM
  rw [hcurvM, CovariantDerivative.curvatureOperator_apply,
    CovariantDerivative.curvatureOperator_apply]
  have hYZ_eq :
      openExtendSection U (fun y ↦ restrictOpenCovariantDerivative cov U Z y (Y y)) =ᶠ[𝓝 (x : M)]
        fun z ↦ cov (openExtendSection U Z) z (openExtendSection U Y z) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    rw [openExtendSection_apply_mem U _ hz, restrictOpenCovariantDerivative_apply,
      ContinuousLinearEquiv.apply_symm_apply, openExtendSection_apply_mem U _ hz]
  have hXZ_eq :
      openExtendSection U (fun y ↦ restrictOpenCovariantDerivative cov U Z y (X y)) =ᶠ[𝓝 (x : M)]
        fun z ↦ cov (openExtendSection U Z) z (openExtendSection U X z) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    rw [openExtendSection_apply_mem U _ hz, restrictOpenCovariantDerivative_apply,
      ContinuousLinearEquiv.apply_symm_apply, openExtendSection_apply_mem U _ hz]
  have hcovU := (cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) U.isOpen).contMDiff
    (hZM.of_le (by simp))
  have hYZ_M : MDiffAt (T% (fun z ↦ cov (openExtendSection U Z) z (openExtendSection U Y z)))
      (x : M) :=
    ((hcovU.clm_bundle_apply (hYM.of_le (by simp))).contMDiffAt
      (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp)
  have hXZ_M : MDiffAt (T% (fun z ↦ cov (openExtendSection U Z) z (openExtendSection U X z)))
      (x : M) :=
    ((hcovU.clm_bundle_apply (hXM.of_le (by simp))).contMDiffAt
      (U.isOpen.mem_nhds x.property)).mdifferentiableAt (by simp)
  have hYZ_U : MDiffAt (T% (fun y ↦ restrictOpenCovariantDerivative cov U Z y (Y y))) x :=
    (((restrictOpenCovariantDerivative cov U).contMDiff_apply hY hZ).mdifferentiable
      (by simp) x)
  have hXZ_U : MDiffAt (T% (fun y ↦ restrictOpenCovariantDerivative cov U Z y (X y))) x :=
    (((restrictOpenCovariantDerivative cov U).contMDiff_apply hX hZ).mdifferentiable
      (by simp) x)
  have h1 : cov (openExtendSection U (fun y ↦ restrictOpenCovariantDerivative cov U Z y (Y y)))
      (x : M) = cov (fun z ↦ cov (openExtendSection U Z) z (openExtendSection U Y z)) (x : M) :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_openExtendSection_iff.mpr hYZ_U) hYZ_M Filter.univ_mem hYZ_eq
  have h2 : cov (openExtendSection U (fun y ↦ restrictOpenCovariantDerivative cov U Z y (X y)))
      (x : M) = cov (fun z ↦ cov (openExtendSection U Z) z (openExtendSection U X z)) (x : M) :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (mdifferentiableAt_openExtendSection_iff.mpr hXZ_U) hXZ_M Filter.univ_mem hXZ_eq
  have hlie := TauCeti.mfderiv_mlieBracket_of_eventually_related
    (f := (Subtype.val : U → M)) (V := X) (W := Y)
    (V' := openExtendSection U X) (W' := openExtendSection U Y)
    (contMDiff_subtype_val.contMDiffAt (n := ∞)) (by simp)
    (hX.mdifferentiable (by simp) x) (hY.mdifferentiable (by simp) x)
    ((hXM (x : M) x.property).contMDiffAt (U.isOpen.mem_nhds x.property) |>.mdifferentiableAt
      (by simp))
    ((hYM (x : M) x.property).contMDiffAt (U.isOpen.mem_nhds x.property) |>.mdifferentiableAt
      (by simp))
    (Filter.Eventually.of_forall fun y ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        openExtendSection_coe])
    (Filter.Eventually.of_forall fun y ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        openExtendSection_coe])
  rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hlie
  rw [map_sub, map_sub, restrictOpenCovariantDerivative_apply,
    restrictOpenCovariantDerivative_apply, restrictOpenCovariantDerivative_apply,
    h1, h2, ← hlie, openExtendSection_coe, openExtendSection_coe]

end OpenRestriction

end Papers.arxiv_2103_10102
