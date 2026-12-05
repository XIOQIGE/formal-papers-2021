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

public import Papers.arxiv_2103_10102.FlatCoordinates

import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Related
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Local Poincaré Lemma on Opens and Affine Coordinates / Hesse Potentials

Formalization of the local affine coordinates, dual coordinates, Hesse potential, and Legendre
transform properties for flat statistical manifolds (§2.2 of `arXiv:2103.10102v1`).

## Source correspondence

- `exists_local_primitive_of_isClosed_on`: Poincaré lemma for closed `C^∞` `1`-forms on open subsets
  `U₀ : Opens M` with values in a Banach space `F`.
- `exists_local_affine_coordinates_and_hesse_potential`: existence of local `cov`-affine
  coordinates `ξ`, `cov^*`-affine dual coordinates `η`, Hesse potentials `ψ` (`g = ∇²ψ`) and
  `ψDual` (`g = ∇^*²ψDual`), coordinate Hessians, and inverse-Hessian relation (`main.tex:144–159`).
- `exists_local_hessian_potential`: standalone local Hessian potential `g = ∇²ψ` for any flat
  statistical structure (`main.tex:138–143`).

## Formalization notes

- `main.tex:152`: the source prints `ψ` instead of the Legendre conjugate `ψ^*` as Hesse
  potential for `g` with respect to `∇^*`. Formalized with `ψDual = η(ξ) - ψ` in
  `exists_local_affine_coordinates_and_hesse_potential`, with compiling Lean counterexample
  `erratum1_exp_hesse_potential_counterexample` (`ErrataCounterexamples.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff Manifold TauCeti TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

section OpenPoincare

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

private def hpOpenExtendSection (U : Opens M) (σ : Π x : U, TangentSpace I x) :
    Π z : M, TangentSpace I z := fun z ↦ by
  classical
  exact if h : z ∈ U then TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨z, h⟩ (σ ⟨z, h⟩) else 0

omit [IsManifold I ∞ M] in
private lemma hpOpenExtendSection_coe (U : Opens M) (σ : Π x : U, TangentSpace I x) (x : U) :
    hpOpenExtendSection U σ (x : M) = TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x (σ x) := by
  classical
  dsimp only [hpOpenExtendSection]
  split_ifs with h
  · rfl
  · exact absurd x.property h

private lemma hpEventually_clmAt_open_eq {U : Opens M}
    {σ : Π y : U, TangentSpace I y} {Y : Π z : M, TangentSpace I z} {x : U}
    (hev : ∀ᶠ y in 𝓝 x, TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) = Y (y : M)) :
    (fun y : U ↦
        (trivializationAt EM (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt ℝ
          (y : M) (Y (y : M))) =ᶠ[𝓝 x]
      (fun y : U ↦
        (trivializationAt EM (TangentSpace I : U → Type _) x).continuousLinearMapAt ℝ y (σ y)) := by
  let eU := trivializationAt EM (TangentSpace I : U → Type _) x
  let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  filter_upwards [TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := I) x,
    eU.open_baseSet.mem_nhds (mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x),
    continuousAt_subtype_val.eventually (eM.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M))), hev]
    with y hs hyU hyM hy
  let z : EM := eM.continuousLinearMapAt ℝ (y : M) (Y (y : M))
  have hz : TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (eU.symmL ℝ y z) =
      TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y (σ y) := by
    rw [hs, hy]
    exact eM.symmL_continuousLinearMapAt hyM (Y (y : M))
  have hsymm : eU.symmL ℝ y z = σ y :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).injective hz
  calc
    z = eU.continuousLinearMapAt ℝ y (eU.symmL ℝ y z) := (eU.continuousLinearMapAt_symmL hyU z).symm
    _ = eU.continuousLinearMapAt ℝ y (σ y) := congrArg (eU.continuousLinearMapAt ℝ y) hsymm

private lemma contMDiffAt_hpOpenExtendSection_iff {U : Opens M}
    {σ : Π x : U, TangentSpace I x} {x : U} :
    CMDiffAt ∞ (T% (hpOpenExtendSection U σ)) (x : M) ↔ CMDiffAt ∞ (T% σ) x := by
  let eU := trivializationAt EM (TangentSpace I : U → Type _) x
  let eM := trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  have hxU : x ∈ eU.baseSet :=
    mem_baseSet_trivializationAt EM (TangentSpace I : U → Type _) x
  have hxM : (x : M) ∈ eM.baseSet :=
    mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) (x : M)
  rw [eM.contMDiffAt_section_iff hxM, eU.contMDiffAt_section_iff hxU]
  have hM_ev : (fun z : M ↦ (eM ⟨z, hpOpenExtendSection U σ z⟩).2) =ᶠ[𝓝 (x : M)]
      fun z : M ↦ eM.continuousLinearMapAt ℝ z (hpOpenExtendSection U σ z) :=
    Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun z hz ↦
      (eM.continuousLinearMapAt_apply_of_mem ℝ hz (hpOpenExtendSection U σ z)).symm
  have hU_ev : (fun y : U ↦ (eU ⟨y, σ y⟩).2) =ᶠ[𝓝 x]
      fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y) :=
    Filter.eventually_of_mem (eU.open_baseSet.mem_nhds hxU) fun y hy ↦
      (eU.continuousLinearMapAt_apply_of_mem ℝ hy (σ y)).symm
  have h1 : ContMDiffAt I 𝓘(ℝ, EM) ∞ (fun z : M ↦ (eM ⟨z, hpOpenExtendSection U σ z⟩).2) (x : M) ↔
      ContMDiffAt I 𝓘(ℝ, EM) ∞
        (fun z : M ↦ eM.continuousLinearMapAt ℝ z (hpOpenExtendSection U σ z)) (x : M) :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hM_ev.symm, fun h ↦ h.congr_of_eventuallyEq hM_ev⟩
  have h2 : ContMDiffAt I 𝓘(ℝ, EM) ∞ (fun y : U ↦ (eU ⟨y, σ y⟩).2) x ↔
      ContMDiffAt I 𝓘(ℝ, EM) ∞ (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hU_ev.symm, fun h ↦ h.congr_of_eventuallyEq hU_ev⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, EM) ∞
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (hpOpenExtendSection U σ z)) (x : M) ↔
      ContMDiffAt I 𝓘(ℝ, EM) ∞
        (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (hpOpenExtendSection U σ (y : M))) x :=
    (contDiffWithinAt_localInvariantProp (I := I)
      (I' := 𝓘(ℝ, EM)) ∞).liftPropAt_iff_comp_subtype_val (U := U)
      (fun z : M ↦ eM.continuousLinearMapAt ℝ z (hpOpenExtendSection U σ z)) x
  have hclm := hpEventually_clmAt_open_eq (x := x)
    (Filter.Eventually.of_forall fun y ↦ (hpOpenExtendSection_coe U σ y).symm)
  have h4 : ContMDiffAt I 𝓘(ℝ, EM) ∞
      (fun y : U ↦ eM.continuousLinearMapAt ℝ (y : M) (hpOpenExtendSection U σ (y : M))) x ↔
      ContMDiffAt I 𝓘(ℝ, EM) ∞ (fun y : U ↦ eU.continuousLinearMapAt ℝ y (σ y)) x :=
    ⟨fun h ↦ h.congr_of_eventuallyEq hclm.symm, fun h ↦ h.congr_of_eventuallyEq hclm⟩
  exact h1.trans (h3.trans (h4.trans h2.symm))

omit [IsManifold I ∞ M] in
private lemma contMDiffAt_trivial_snd_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : M → F} {x : M} :
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞
      (fun z : M ↦ TotalSpace.mk' F (E := Bundle.Trivial M F) z (f z)) x ↔
      ContMDiffAt I 𝓘(ℝ, F) ∞ f x := by
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨contMDiffAt_id, ?_⟩⟩
  · simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using h.2
  · simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using h

/-- Local Poincaré lemma on an open subset `U₀ : Opens M` of a boundaryless manifold: every closed
`C^∞` `1`-form `θ` on `U₀` with values in a Banach space `F` admits a local `C^∞` primitive `f`
on an open neighborhood `U ⊆ U₀` of `x₀`. -/
theorem exists_local_primitive_of_isClosed_on
    [FiniteDimensional ℝ EM] [I.Boundaryless] [T2Space M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {U₀ : Opens M} {x₀ : M} (hx₀ : x₀ ∈ U₀)
    (θ : Π x : M, TangentSpace I x →L[ℝ] F)
    (hθ : CMDiff[(U₀ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y) x (θ x)))
    (hclosed : ∀ (X Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₀ →
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y ↦ θ y (Y y)) x (X x) - mvfderiv I (fun y ↦ θ y (X y)) x (Y x) =
        θ x (mlieBracket I X Y x)) :
    ∃ (U : Opens M), x₀ ∈ U ∧ (U : Set M) ⊆ U₀ ∧
      ∃ f : M → F, ContMDiffOn I 𝓘(ℝ, F) ∞ f U ∧
        ∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I f x v = θ x v := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I (minSmoothness ℝ 2) U₀ := IsManifold.of_le (n := ∞) (by simp)
  let θ_U : Π y : U₀, TangentSpace I y →L[ℝ] Bundle.Trivial U₀ F y := fun y ↦
    (θ (y : M)).comp (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).toContinuousLinearMap
  have hθ_U_sm : ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] F)) ∞
      (fun y : U₀ ↦ TotalSpace.mk' (EM →L[ℝ] F)
        (E := fun z : U₀ ↦ TangentSpace I z →L[ℝ] Bundle.Trivial U₀ F z) y (θ_U y)) := by
    rw [TauCeti.Manifold.contMDiff_hom_iff]
    intro s hs x
    have hsExt : CMDiffAt ∞ (T% (hpOpenExtendSection U₀ s)) (x : M) :=
      contMDiffAt_hpOpenExtendSection_iff.mpr (hs x)
    have hθ_at : ContMDiffAt I (I.prod 𝓘(ℝ, EM →L[ℝ] F)) ∞
        (fun z : M ↦ TotalSpace.mk' (EM →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y) z (θ z)) (x : M) :=
      (hθ (x : M) x.2).contMDiffAt (U₀.isOpen.mem_nhds x.2)
    have happ := hθ_at.clm_bundle_apply hsExt
    have hval : ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun z : M ↦ θ z (hpOpenExtendSection U₀ s z)) (x : M) :=
      contMDiffAt_trivial_snd_iff.mp happ
    have hcomp : ContMDiffAt I 𝓘(ℝ, F) ∞ (fun y : U₀ ↦ θ_U y (s y)) x := by
      have hsub := hval.comp x (contMDiff_subtype_val (I := I) (U := U₀)).contMDiffAt
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
      simp only [Function.comp_apply, θ_U, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, hpOpenExtendSection_coe]
    exact contMDiffAt_trivial_snd_iff.mpr hcomp
  let θ_sec : ContMDiffSection I (EM →L[ℝ] F) ∞
      (fun y : U₀ ↦ TangentSpace I y →L[ℝ] Bundle.Trivial U₀ F y) := ⟨θ_U, hθ_U_sm⟩
  let eta_U : TauCeti.SmoothForm I U₀ F 1 := TauCeti.SmoothForm.degreeOneEquiv.symm θ_sec
  have heta_closed : eta_U.IsClosed := by
    rw [TauCeti.SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero]
    intro x
    ext w
    have hw : w = ![w 0, w 1] := by
      ext i
      fin_cases i <;> rfl
    rw [hw]
    obtain ⟨X_U, hX_U, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ (w 0)
    obtain ⟨Y_U, hY_U, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ (w 1)
    rw [← hXx, ← hYx, TauCeti.SmoothForm.mextDeriv_apply_one
      ((hX_U x).mdifferentiableAt (by simp)) ((hY_U x).mdifferentiableAt (by simp))]
    let X := hpOpenExtendSection U₀ X_U
    let Y := hpOpenExtendSection U₀ Y_U
    have hX_at : ContMDiffAt I I.tangent ∞ (T% X) (x : M) :=
      contMDiffAt_hpOpenExtendSection_iff.mpr (hX_U x)
    have hY_at : ContMDiffAt I I.tangent ∞ (T% Y) (x : M) :=
      contMDiffAt_hpOpenExtendSection_iff.mpr (hY_U x)
    have hX_md : MDiffAt (T% X) (x : M) := hX_at.mdifferentiableAt (by simp)
    have hY_md : MDiffAt (T% Y) (x : M) := hY_at.mdifferentiableAt (by simp)
    have hθ_at : ContMDiffAt I (I.prod 𝓘(ℝ, EM →L[ℝ] F)) ∞
        (fun z : M ↦ TotalSpace.mk' (EM →L[ℝ] F)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y) z (θ z)) (x : M) :=
      (hθ (x : M) x.2).contMDiffAt (U₀.isOpen.mem_nhds x.2)
    have hθY_md : MDiffAt (fun z : M ↦ θ z (Y z)) (x : M) :=
      (contMDiffAt_trivial_snd_iff.mp (hθ_at.clm_bundle_apply hY_at)).mdifferentiableAt (by simp)
    have hθX_md : MDiffAt (fun z : M ↦ θ z (X z)) (x : M) :=
      (contMDiffAt_trivial_snd_iff.mp (hθ_at.clm_bundle_apply hX_at)).mdifferentiableAt (by simp)
    have hcmpY : (fun y : U₀ ↦ eta_U.1 y ![Y_U y]) =
        (fun z : M ↦ θ z (Y z)) ∘ (Subtype.val : U₀ → M) := funext fun y ↦ by
      simp only [eta_U, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
        Function.comp_apply, Matrix.cons_val_zero]
      exact congrArg (θ (y : M)) (hpOpenExtendSection_coe U₀ Y_U y).symm
    have hcmpX : (fun y : U₀ ↦ eta_U.1 y ![X_U y]) =
        (fun z : M ↦ θ z (X z)) ∘ (Subtype.val : U₀ → M) := funext fun y ↦ by
      simp only [eta_U, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
        Function.comp_apply, Matrix.cons_val_zero]
      exact congrArg (θ (y : M)) (hpOpenExtendSection_coe U₀ X_U y).symm
    have hm_sub : MDiffAt (Subtype.val : U₀ → M) x :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have h1 : mvfderiv I (fun y : U₀ ↦ eta_U.1 y ![Y_U y]) x (X_U x) =
        mvfderiv I (fun z : M ↦ θ z (Y z)) (x : M) (X (x : M)) := by
      rw [hcmpY, mvfderiv_comp_apply x hθY_md hm_sub (X_U x),
        TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      exact congrArg (mvfderiv I (fun z : M ↦ θ z (Y z)) (x : M))
        (hpOpenExtendSection_coe U₀ X_U x).symm
    have h2 : mvfderiv I (fun y : U₀ ↦ eta_U.1 y ![X_U y]) x (Y_U x) =
        mvfderiv I (fun z : M ↦ θ z (X z)) (x : M) (Y (x : M)) := by
      rw [hcmpX, mvfderiv_comp_apply x hθX_md hm_sub (Y_U x),
        TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      exact congrArg (mvfderiv I (fun z : M ↦ θ z (X z)) (x : M))
        (hpOpenExtendSection_coe U₀ Y_U x).symm
    have hlie := TauCeti.mfderiv_mlieBracket_of_eventually_related
      (f := (Subtype.val : U₀ → M)) (V := X_U) (W := Y_U) (V' := X) (W' := Y)
      (contMDiff_subtype_val.contMDiffAt (n := ∞)) (by simp)
      ((hX_U x).mdifferentiableAt (by simp)) ((hY_U x).mdifferentiableAt (by simp))
      hX_md hY_md
      (Filter.Eventually.of_forall fun y ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
        exact (hpOpenExtendSection_coe U₀ X_U y).symm)
      (Filter.Eventually.of_forall fun y ↦ by
        rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
        exact (hpOpenExtendSection_coe U₀ Y_U y).symm)
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe] at hlie
    have h3 : eta_U.1 x ![mlieBracket I X_U Y_U x] = θ (x : M) (mlieBracket I X Y (x : M)) := by
      simp only [eta_U, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
        Matrix.cons_val_zero]
      exact congrArg (θ (x : M)) hlie
    rw [h1, h2, h3, hclosed X Y (x : M) x.2 hX_md hY_md, sub_self]
    rfl
  obtain ⟨U₁, hx₀_U₁, f_U, hf_U_cd, hf_U_deriv⟩ :=
    exists_local_primitive_of_isClosed eta_U heta_closed ⟨x₀, hx₀⟩
  let U_set : Set M := Subtype.val '' (U₁ : Set U₀)
  have hU_open : IsOpen U_set := U₀.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ U₁.isOpen
  let U : Opens M := ⟨U_set, hU_open⟩
  have hx₀_U : x₀ ∈ U := ⟨⟨x₀, hx₀⟩, hx₀_U₁, rfl⟩
  have hU_sub : (U : Set M) ⊆ U₀ := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  let f : M → F := fun z ↦ by classical exact if h : z ∈ U₀ then f_U ⟨z, h⟩ else 0
  have hf_comp : f ∘ (Subtype.val : U₀ → M) = f_U := funext fun y ↦ by
    classical
    dsimp only [Function.comp_def, f]
    split_ifs with h
    · rfl
    · exact absurd y.2 h
  refine ⟨U, hx₀_U, hU_sub, f, ?_, ?_⟩
  · rintro _ ⟨y, hy₁, rfl⟩
    have hf_U_at : ContMDiffAt I 𝓘(ℝ, F) ∞ (f ∘ (Subtype.val : U₀ → M)) y := by
      rw [hf_comp]
      exact hf_U_cd.contMDiffAt (U₁.isOpen.mem_nhds hy₁)
    have hf_at : ContMDiffAt I 𝓘(ℝ, F) ∞ f (y : M) :=
      ((contDiffWithinAt_localInvariantProp (I := I)
        (I' := 𝓘(ℝ, F)) ∞).liftPropAt_iff_comp_subtype_val (U := U₀) f y).mpr hf_U_at
    exact hf_at.contMDiffWithinAt
  · rintro _ ⟨y, hy₁, rfl⟩ v
    have hf_U_md : MDiffAt f_U y :=
      (hf_U_cd.contMDiffAt (U₁.isOpen.mem_nhds hy₁)).mdifferentiableAt (by simp)
    have hf_at : MDiffAt f (y : M) :=
      ((differentiableWithinAt_localInvariantProp (I := I)
        (I' := 𝓘(ℝ, F))).liftPropAt_iff_comp_subtype_val (U := U₀) f y).mpr
        (by rw [hf_comp]; exact hf_U_md)
    let vU : TangentSpace I y := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) y).symm v
    have hvU : mfderiv I I (Subtype.val : U₀ → M) y vU = v := by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    calc
      mvfderiv I f (y : M) v =
          mvfderiv I f (y : M) (mfderiv I I (Subtype.val : U₀ → M) y vU) := by rw [hvU]
      _ = mvfderiv I (f ∘ (Subtype.val : U₀ → M)) y vU :=
          (mvfderiv_comp_apply y hf_at
            (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) vU).symm
      _ = mvfderiv I f_U y vU := by rw [hf_comp]
      _ = eta_U.1 y ![vU] := hf_U_deriv y hy₁ vU
      _ = θ (y : M) v := by
          simp only [eta_U, TauCeti.SmoothForm.degreeOneEquiv_symm_apply_apply,
            Matrix.cons_val_zero]
          change θ_U y vU = θ (y : M) v
          simp only [θ_U, vU, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.apply_symm_apply]

end OpenPoincare

section HessePotentialAndLegendre

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
  [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ EM] [IsManifold I ∞ M] in
private lemma mvfderiv_eval_clm {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {A : M → F₁ →L[ℝ] F₂} {b : M → F₁} {x : M}
    (hA : MDiffAt A x) (hb : MDiffAt b x) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ A y (b y)) x v =
      mvfderiv I A x v (b x) + A x (mvfderiv I b x v) := by
  let ev : (F₁ →L[ℝ] F₂) × F₁ → F₂ := fun p ↦ p.1 p.2
  have hev := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := F₁) (F := F₂)).hasFDerivAt (A x, b x)
  have hcomp : (fun y ↦ A y (b y)) = ev ∘ fun y ↦ (A y, b y) := rfl
  have hprod : mvfderiv I (fun y ↦ (A y, b y)) x v =
      (mvfderiv I A x v, mvfderiv I b x v) := by
    refine Prod.ext ?_ ?_
    · exact ((ContinuousLinearMap.fst ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
    · exact ((ContinuousLinearMap.snd ℝ (F₁ →L[ℝ] F₂) F₁).mvfderiv_comp_apply
        (hA.prodMk_space hb) v).symm
  rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt (g := fun y ↦ (A y, b y))
    hev.differentiableAt (hA.prodMk_space hb) v, hprod, hev.fderiv]
  simp [add_comm]

private lemma contDiffOn_of_contMDiff_comp_subtype_val {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {V : Opens F} {f : F → G}
    (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ (f ∘ (Subtype.val : V → F))) :
    ContDiffOn ℝ ∞ f V := fun u hu ↦ by
  have hat : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ f u :=
    ((contDiffWithinAt_localInvariantProp (I := 𝓘(ℝ, F))
      (I' := 𝓘(ℝ, G)) ∞).liftPropAt_iff_comp_subtype_val (U := V) f ⟨u, hu⟩).mpr (hf ⟨u, hu⟩)
  exact (contMDiffAt_iff_contDiffAt.mp hat).contDiffWithinAt

omit [FiniteDimensional ℝ EM] in
private lemma contMDiff_hom_eval_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens M}
    {θ : Π x : M, TangentSpace I x →L[ℝ] F}
    (hθ : CMDiff[(U : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] F)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y) x (θ x)))
    {W : Π y : M, TangentSpace I y} {x : M} (hx : x ∈ U) (hW : MDiffAt (T% W) x) :
    MDiffAt (fun y : M ↦ θ y (W y)) x := by
  have hθ_at : MDiffAt (fun z : M ↦ TotalSpace.mk' (EM →L[ℝ] F)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M F y) z (θ z)) x :=
    ((hθ x hx).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hbt := hθ_at.clm_bundle_apply hW
  have h2 := (mdifferentiableAt_section (IB := I) (F := F)
    (E := Bundle.Trivial M F) (fun y ↦ (θ y (W y) : Bundle.Trivial M F y))).mp hbt
  simpa only [Bundle.Trivial.eq_trivialization, Bundle.Trivial.trivialization_apply] using h2

private lemma exists_local_flat_frame_and_affine_ξ
    [I.Boundaryless] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hg : IsFlatStatisticalStructure g cov) (x₀ : M) :
    ∃ (U₁ U₂ : Opens M) (s : Fin (Module.finrank ℝ EM) → Π x : M, TangentSpace I x)
      (Φ : Π x : M, EM →L[ℝ] TangentSpace I x)
      (θ : Π x : M, TangentSpace I x →L[ℝ] EM)
      (ξ : M → EM),
      x₀ ∈ U₂ ∧ (U₂ : Set M) ⊆ U₁ ∧
      (∀ i, CMDiff[(U₁ : Set M)] ∞ (T% (s i))) ∧
      (∀ i x, x ∈ U₁ → cov (s i) x = 0) ∧
      (∀ x a, Φ x a = ∑ i, (Module.finBasis ℝ EM).coord i a • s i x) ∧
      (∀ x ∈ U₁, (Φ x).IsInvertible) ∧
      (∀ x ∈ U₁, ∀ a : EM, θ x (Φ x a) = a) ∧
      (∀ x ∈ U₁, ∀ v : TangentSpace I x, Φ x (θ x v) = v) ∧
      CMDiff[(U₁ : Set M)] ∞
        (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
          (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M EM y) x (θ x)) ∧
      (∀ (Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₁ → MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y : M ↦ θ y (Y y)) x v = θ x (cov Y x v)) ∧
      ContMDiffOn I 𝓘(ℝ, EM) ∞ ξ U₂ ∧
      (∀ x ∈ U₂, ∀ v : TangentSpace I x, mvfderiv I ξ x v = θ x v) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let B_EM := Module.finBasis ℝ EM
  let e₀ := trivializationAt EM (TangentSpace I : M → Type _) x₀
  have hx₀_base : x₀ ∈ e₀.baseSet :=
    mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x₀
  let v₀ : Module.Basis (Fin (Module.finrank ℝ EM)) ℝ (TangentSpace I x₀) :=
    B_EM.map (e₀.linearEquivAt ℝ x₀ hx₀_base).symm
  obtain ⟨U₁, hx₀_U₁, _, s, hs_sm, _, hs_li, hs_sp, hs_par⟩ :=
    exists_local_parallel_frame cov hg.curvatureTensor_eq_zero x₀ v₀
  let Φ (x : M) : EM →L[ℝ] TangentSpace I x :=
    ∑ i, (LinearMap.toContinuousLinearMap (B_EM.coord i)).smulRight (s i x)
  have hΦ_apply (x : M) (a : EM) : Φ x a = ∑ i, B_EM.coord i a • s i x := by
    simp only [Φ, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hΦ_basis (x : M) (i : Fin (Module.finrank ℝ EM)) : Φ x (B_EM i) = s i x := by
    rw [hΦ_apply]
    simp [Basis.coord_apply, Finsupp.single_apply]
  have hΦ_inv (x : M) (hx : x ∈ U₁) : (Φ x).IsInvertible := by
    have hinj : Function.Injective (Φ x).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have ha_eq : (Finsupp.linearCombination ℝ fun i ↦ s i x) (B_EM.repr a) = 0 := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum_fintype, hΦ_apply,
          Basis.coord_apply] using ha
      have hli := (linearIndependent_iff.mp (hs_li x hx)) (B_EM.repr a) ha_eq
      rw [← B_EM.sum_repr a]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have := Finsupp.ext_iff.mp hli i
        simpa using congrArg (· • B_EM i) this
    have hsurj : Function.Surjective (Φ x).toLinearMap := by
      intro w
      have hw : w ∈ Submodule.span ℝ (Set.range (fun i ↦ s i x)) := by
        rw [hs_sp x hx]; exact Submodule.mem_top
      obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hw
      refine ⟨∑ i, c i • B_EM i, ?_⟩
      change Φ x (∑ i, c i • B_EM i) = _
      simp only [map_sum, map_smul, hΦ_basis]
      exact (Finsupp.sum_fintype c (fun i r ↦ r • s i x) (fun _ ↦ zero_smul ℝ _)).symm
    let eqΦ := (LinearEquiv.ofBijective (Φ x).toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
    exact ⟨eqΦ, rfl⟩
  have hΦ_sm : CMDiff[(U₁ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ Bundle.Trivial M EM y →L[ℝ] TangentSpace I y) x (Φ x)) := by
    intro x hx
    let eT := trivializationAt EM (TangentSpace I : M → Type _) x
    let eTr := trivializationAt EM (Bundle.Trivial M EM) x
    have hx_eT : x ∈ eT.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x
    have hmaps : Set.MapsTo id ((U₁ : Set M) ∩ eT.baseSet) (eTr.baseSet ∩ eT.baseSet) :=
      fun _ hy ↦ ⟨_root_.trivial, hy.2⟩
    have hon : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] EM)) ∞
        (fun y : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
          (E := fun z : M ↦ Bundle.Trivial M EM z →L[ℝ] TangentSpace I z) y (Φ y))
        ((U₁ : Set M) ∩ eT.baseSet) :=
      TauCeti.Manifold.contMDiffOn_hom_of_localFrame (𝕜 := ℝ) (I := I) (J := I)
        (e := eTr) (e' := eT) B_EM (n := ∞) (f := id) (u := (U₁ : Set M) ∩ eT.baseSet)
        contMDiffOn_id hmaps (A := Φ) (fun j ↦ by
          have hloc : (fun y : M ↦ TotalSpace.mk' EM y (Φ y (eTr.localFrame B_EM j y))) =
              fun y ↦ TotalSpace.mk' EM y (s j y) := funext fun y ↦ by
            have hlf : eTr.localFrame B_EM j y = B_EM j := by
              rw [← TauCeti.Manifold.symmL_basis_eq_localFrame B_EM _root_.trivial j,
                eTr.symmL_apply (R := ℝ) _root_.trivial]
              simp [eTr, Bundle.Trivial.eq_trivialization]
            rw [hlf, hΦ_basis y j]
          change ContMDiffOn I (I.prod 𝓘(ℝ, EM)) ∞
            (fun y : M ↦ TotalSpace.mk' EM y (Φ y (eTr.localFrame B_EM j y)))
            ((U₁ : Set M) ∩ eT.baseSet)
          rw [hloc]
          exact (hs_sm j).mono inter_subset_left)
    exact (hon.contMDiffAt
      ((U₁.isOpen.inter eT.open_baseSet).mem_nhds ⟨hx, hx_eT⟩)).contMDiffWithinAt
  let θ (x : M) : TangentSpace I x →L[ℝ] EM := (Φ x).inverse
  have hθ_sm : CMDiff[(U₁ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M EM y) x (θ x)) :=
    hΦ_sm.clm_bundle_inverse hΦ_inv
  have hθ_Φ (x : M) (hx : x ∈ U₁) (a : EM) : θ x (Φ x a) = a :=
    (hΦ_inv x hx).inverse_apply_self a
  have hΦ_θ (x : M) (hx : x ∈ U₁) (v : TangentSpace I x) : Φ x (θ x v) = v :=
    ((hΦ_inv x hx).inverse_apply_eq.mp rfl).symm
  have hθ_s {x : M} (hx : x ∈ U₁) (i : Fin (Module.finrank ℝ EM)) : θ x (s i x) = B_EM i := by
    rw [← hΦ_basis x i, hθ_Φ x hx]
  have hθ_aff (Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ U₁) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      mvfderiv I (fun y : M ↦ θ y (Y y)) x v = θ x (cov Y x v) := by
    have hθY_md : MDiffAt (fun y : M ↦ θ y (Y y)) x :=
      contMDiff_hom_eval_apply hθ_sm hx hY
    let c (i : Fin (Module.finrank ℝ EM)) (y : M) : ℝ := B_EM.coord i (θ y (Y y))
    have hc_md (i : Fin (Module.finrank ℝ EM)) : MDiffAt (c i) x :=
      ((LinearMap.toContinuousLinearMap (B_EM.coord i)).mdifferentiableAt).comp x hθY_md
    have hc_sum : (fun y ↦ ∑ i, c i y • s i y) =ᶠ[𝓝 x] Y := by
      filter_upwards [U₁.isOpen.mem_nhds hx] with y hy
      rw [← hΦ_θ y hy (Y y)]
      have hrepr : θ y (Y y) = ∑ i, c i y • B_EM i := (B_EM.sum_repr (θ y (Y y))).symm
      conv_rhs => rw [hrepr]
      simp only [map_sum, map_smul, hΦ_basis]
      rfl
    have hθ_sum : (fun y : M ↦ θ y (Y y)) =ᶠ[𝓝 x] fun y ↦ ∑ i, c i y • B_EM i := by
      filter_upwards [U₁.isOpen.mem_nhds hx] with y _
      exact (B_EM.sum_repr (θ y (Y y))).symm
    have hcov_eq : cov Y x = cov (fun y ↦ ∑ i, c i y • s i y) x := by
      have hs_md (i : Fin (Module.finrank ℝ EM)) : MDiffAt (T% (s i)) x :=
        ((hs_sm i x hx).contMDiffAt (U₁.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
      have hsum_md : MDiffAt (T% (fun y ↦ ∑ i, c i y • s i y)) x :=
        MDifferentiableAt.sum_section fun i _ ↦ (hc_md i).smul_section (hs_md i)
      exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hY hsum_md Filter.univ_mem
        hc_sum.symm
    have hcov_sum : cov (fun y ↦ ∑ i, c i y • s i y) x v =
        ∑ i, mvfderiv I (c i) x v • s i x := by
      have hs_md (i : Fin (Module.finrank ℝ EM)) : MDiffAt (T% (s i)) x :=
        ((hs_sm i x hx).contMDiffAt (U₁.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
      rw [show (fun y ↦ ∑ i, c i y • s i y) =
            ∑ i : Fin (Module.finrank ℝ EM), (c i • s i) from
          funext fun y ↦ (Finset.sum_apply y Finset.univ fun i ↦ (c i • s i)).symm,
        TauCeti.Manifold.covariantDerivative_sum
          cov.isCovariantDerivativeOnUniv (Set.mem_univ x)
          (fun i _ ↦ (hc_md i).smul_section (hs_md i)),
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cov.isCovariantDerivativeOnUniv.leibniz (hs_md i) (hc_md i)]
      simp only [ContinuousLinearMap.smulRight_apply, hs_par i x hx, smul_zero, zero_add]
    have hmv_sum : mvfderiv I (fun y : M ↦ θ y (Y y)) x v =
        ∑ i, mvfderiv I (c i) x v • B_EM i := by
      rw [hθ_sum.mvfderiv_eq,
        TauCeti.mvfderiv_fun_sum (u := Finset.univ) (f := fun i y ↦ c i y • B_EM i)
          (fun i _ ↦ (hc_md i).smul mdifferentiableAt_const),
        FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let L : ℝ →L[ℝ] EM := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (B_EM i)
      change mvfderiv I (L ∘ c i) x v = L (mvfderiv I (c i) x v)
      exact L.mvfderiv_comp_apply (hc_md i) v
    rw [hmv_sum, hcov_eq, hcov_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hθ_s hx i]
  have hθ_closed : ∀ (X Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₁ →
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y : M ↦ θ y (Y y)) x (X x) -
          mvfderiv I (fun y : M ↦ θ y (X y)) x (Y x) =
        θ x (mlieBracket I X Y x) := by
    intro X Y x hx hX hY
    have htf := (g.toNondegenerateMetric.isStatisticalConnection_iff
      cov).mp hg.isStatisticalConnection |>.1
    have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
      (CovariantDerivative.isTorsionFree_iff cov).mp htf hX hY
    rw [hθ_aff Y x hx hY (X x), hθ_aff X x hx hX (Y x), ← map_sub, htor]
  obtain ⟨U₂, hx₀_U₂, hU₂_U₁, ξ, hξ_cd, hξ_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_U₁ θ hθ_sm hθ_closed
  exact ⟨U₁, U₂, s, Φ, θ, ξ, hx₀_U₂, hU₂_U₁, hs_sm, hs_par, hΦ_apply, hΦ_inv,
    hθ_Φ, hΦ_θ, hθ_sm, hθ_aff, hξ_cd, hξ_deriv⟩

private lemma exists_local_dual_coordinates_η
    [I.Boundaryless] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hg : IsFlatStatisticalStructure g cov) {x₀ : M}
    {U₁ U₂ : Opens M} (hx₀_U₂ : x₀ ∈ U₂) (hU₂_U₁ : (U₂ : Set M) ⊆ U₁)
    {s : Fin (Module.finrank ℝ EM) → Π x : M, TangentSpace I x}
    {Φ : Π x : M, EM →L[ℝ] TangentSpace I x}
    {θ : Π x : M, TangentSpace I x →L[ℝ] EM}
    {ξ : M → EM}
    (hs_sm : ∀ i, CMDiff[(U₁ : Set M)] ∞ (T% (s i)))
    (hs_par : ∀ i x, x ∈ U₁ → cov (s i) x = 0)
    (hΦ_apply : ∀ x a, Φ x a = ∑ i, (Module.finBasis ℝ EM).coord i a • s i x)
    (hθ_Φ : ∀ x ∈ U₁, ∀ a : EM, θ x (Φ x a) = a)
    (hΦ_θ : ∀ x ∈ U₁, ∀ v : TangentSpace I x, Φ x (θ x v) = v)
    (hθ_sm : CMDiff[(U₁ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M EM y) x (θ x)))
    (hθ_aff : ∀ (Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₁ → MDiffAt (T% Y) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y ↦ θ y (Y y)) x v = θ x (cov Y x v))
    (hξ_deriv : ∀ x ∈ U₂, ∀ v : TangentSpace I x, mvfderiv I ξ x v = θ x v) :
    ∃ (U₄ : Opens M) (η : M → StrongDual ℝ EM),
      x₀ ∈ U₄ ∧ (U₄ : Set M) ⊆ U₂ ∧
      ContMDiffOn I 𝓘(ℝ, StrongDual ℝ EM) ∞ η U₄ ∧
      Function.Injective (mfderiv I 𝓘(ℝ, StrongDual ℝ EM) η x₀) ∧
      (∀ x ∈ U₄, ∀ u v : TangentSpace I x, g.inner x u v = (mvfderiv I η x v) (mvfderiv I ξ x u)) ∧
      (∀ x ∈ U₄, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ mvfderiv I ξ y (Y y)) x v = mvfderiv I ξ x (cov Y x v)) ∧
      (∀ x ∈ U₄, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ mvfderiv I η y (Y y)) x v =
            mvfderiv I η x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let B_EM := Module.finBasis ℝ EM
  let covDual := g.toNondegenerateMetric.conjugateConnection cov
  have hconj := g.toNondegenerateMetric.areConjugateConnections_conjugateConnection cov
  have hstat_p := (g.toNondegenerateMetric.isStatisticalConnection_iff cov).mp
    hg.isStatisticalConnection
  have hcovDual_tf : covDual.IsTorsionFree :=
    (g.toNondegenerateMetric.isTorsionFree_conjugateConnection_iff_isCodazziPair hstat_p.1).mpr
      hstat_p.2
  let ω_η' (x : M) : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ g.inner x v (s i x))
        map_add' := fun v₁ v₂ ↦ by ext i; simp
        map_smul' := fun c v ↦ by ext i; simp }
  have hω_η'_apply (x : M) (v : TangentSpace I x) (i : Fin (Module.finrank ℝ EM)) :
      ω_η' x v i = g.inner x v (s i x) := rfl
  have hω_η'_sm : CMDiff[(U₁ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)))
        (E := fun y : M ↦
          TangentSpace I y →L[ℝ] Bundle.Trivial M (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM))) y)
        x (ω_η' x)) := by
    intro x hx
    let d := Module.finrank ℝ EM
    let eT := trivializationAt EM (TangentSpace I : M → Type _) x
    let eTr := trivializationAt (EuclideanSpace ℝ (Fin d))
      (Bundle.Trivial M (EuclideanSpace ℝ (Fin d))) x
    have hx_eT : x ∈ eT.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x
    have hmaps : Set.MapsTo id ((U₁ : Set M) ∩ eT.baseSet) (eT.baseSet ∩ eTr.baseSet) :=
      fun _ hy ↦ ⟨hy.2, _root_.trivial⟩
    have hopen : IsOpen ((U₁ : Set M) ∩ eT.baseSet) := U₁.isOpen.inter eT.open_baseSet
    have hon : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] EuclideanSpace ℝ (Fin d))) ∞
        (fun y : M ↦ TotalSpace.mk' (EM →L[ℝ] EuclideanSpace ℝ (Fin d))
          (E := fun z : M ↦
            TangentSpace I z →L[ℝ] Bundle.Trivial M (EuclideanSpace ℝ (Fin d)) z)
          y (ω_η' y)) ((U₁ : Set M) ∩ eT.baseSet) :=
      TauCeti.Manifold.contMDiffOn_hom_of_localFrame (𝕜 := ℝ) (I := I) (J := I)
        (e := eT) (e' := eTr) B_EM (n := ∞) (f := id) (u := (U₁ : Set M) ∩ eT.baseSet)
        contMDiffOn_id hmaps (A := ω_η') (fun j ↦ by
          have hloc_f : CMDiff[(U₁ : Set M) ∩ eT.baseSet] ∞
              (T% (fun y ↦ eT.localFrame B_EM j y)) :=
            (eT.contMDiffOn_localFrame_baseSet ∞ B_EM j).mono inter_subset_right
          intro z hz
          refine (contMDiffAt_trivial_snd_iff.mpr ?_).contMDiffWithinAt
          have heq : (fun y ↦ ω_η' y (eT.localFrame B_EM j y)) =
              fun y ↦ ∑ i : Fin d, g.inner y (eT.localFrame B_EM j y) (s i y) •
                EuclideanSpace.single i (1 : ℝ) := by
            funext y
            ext i
            simp [hω_η'_apply, Pi.single_apply]
          dsimp only [id_eq]
          rw [heq]
          refine ContMDiffAt.sum fun i _ ↦ ?_
          have hg_at := g.contMDiff z
          have hloc_at := (hloc_f z hz).contMDiffAt (hopen.mem_nhds hz)
          have hsi_at := (hs_sm i z hz.1).contMDiffAt (U₁.isOpen.mem_nhds hz.1)
          have hgs : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
              (fun y ↦ g.inner y (eT.localFrame B_EM j y) (s i y)) z :=
            contMDiffAt_trivial_snd_iff.mp (hg_at.clm_bundle_apply₂ hloc_at hsi_at)
          exact hgs.smul (contMDiffAt_const (c := EuclideanSpace.single i (1 : ℝ))))
    exact (hon.contMDiffAt (hopen.mem_nhds ⟨hx, hx_eT⟩)).contMDiffWithinAt
  have hω_η'_closed : ∀ (X Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₁ →
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y : M ↦ ω_η' y (Y y)) x (X x) -
          mvfderiv I (fun y : M ↦ ω_η' y (X y)) x (Y x) =
        ω_η' x (mlieBracket I X Y x) := by
    intro X Y x hx hX hY
    ext i
    simp only [PiLp.sub_apply]
    have hs_md : MDiffAt (T% (s i)) x :=
      ((hs_sm i x hx).contMDiffAt (U₁.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    have hω_Y_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)))
        (fun y : M ↦ ω_η' y (Y y)) x :=
      contMDiff_hom_eval_apply hω_η'_sm hx hY
    have hω_X_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)))
        (fun y : M ↦ ω_η' y (X y)) x :=
      contMDiff_hom_eval_apply hω_η'_sm hx hX
    let pri : EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)) →L[ℝ] ℝ :=
      EuclideanSpace.proj (𝕜 := ℝ) i
    have hev_Y : mvfderiv I (fun y : M ↦ ω_η' y (Y y)) x (X x) i =
        mvfderiv I (fun y ↦ g.inner y (s i y) (Y y)) x (X x) := by
      change pri (mvfderiv I (fun y : M ↦ ω_η' y (Y y)) x (X x)) = _
      have hfn : pri ∘ (fun y ↦ ω_η' y (Y y)) = fun y ↦ g.inner y (s i y) (Y y) :=
        funext fun y ↦ g.symm y (Y y) (s i y)
      rw [← pri.mvfderiv_comp_apply hω_Y_md (X x), hfn]
    have hev_X : mvfderiv I (fun y : M ↦ ω_η' y (X y)) x (Y x) i =
        mvfderiv I (fun y ↦ g.inner y (s i y) (X y)) x (Y x) := by
      change pri (mvfderiv I (fun y : M ↦ ω_η' y (X y)) x (Y x)) = _
      have hfn : pri ∘ (fun y ↦ ω_η' y (X y)) = fun y ↦ g.inner y (s i y) (X y) :=
        funext fun y ↦ g.symm y (X y) (s i y)
      rw [← pri.mvfderiv_comp_apply hω_X_md (Y x), hfn]
    have hcY := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      g.toNondegenerateMetric cov covDual).mp hconj hs_md hY (X x)
    have hcX := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      g.toNondegenerateMetric cov covDual).mp hconj hs_md hX (Y x)
    simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hs_par i x hx,
      zero_apply, map_zero, zero_add] at hcY hcX
    rw [hev_Y, hev_X, hcY, hcX, ← map_sub,
      (CovariantDerivative.isTorsionFree_iff covDual).mp hcovDual_tf hX hY,
      g.symm, hω_η'_apply]
  obtain ⟨U₄, hx₀_U₄, hU₄_U₂, η', hη'_cd, hη'_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_U₂ ω_η' (hω_η'_sm.mono hU₂_U₁)
      fun X Y x hx hX hY ↦ hω_η'_closed X Y x (hU₂_U₁ hx) hX hY
  let toDualMap : EuclideanSpace ℝ (Fin (Module.finrank ℝ EM)) →L[ℝ] StrongDual ℝ EM :=
    ∑ i : Fin (Module.finrank ℝ EM),
      (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight
        (LinearMap.toContinuousLinearMap (B_EM.coord i))
  have htoDualMap_apply (z : EuclideanSpace ℝ (Fin (Module.finrank ℝ EM))) (a : EM) :
      toDualMap z a = ∑ i, B_EM.coord i a * z i := by
    simp only [toDualMap, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact mul_comm (z i) (B_EM.coord i a)
  let η : M → StrongDual ℝ EM := toDualMap ∘ η'
  have hη_cd : ContMDiffOn I 𝓘(ℝ, StrongDual ℝ EM) ∞ η U₄ :=
    toDualMap.contDiff.contMDiff.comp_contMDiffOn hη'_cd
  have hη_deriv_apply {x : M} (hx : x ∈ U₄) (v : TangentSpace I x) (a : EM) :
      mvfderiv I η x v a = g.inner x v (Φ x a) := by
    have hη'_md : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM))) η' x :=
      ((hη'_cd x hx).contMDiffAt (U₄.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    rw [show η = toDualMap ∘ η' from rfl, toDualMap.mvfderiv_comp_apply hη'_md v,
      hη'_deriv x hx v, htoDualMap_apply, hΦ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hω_η'_apply]
  have hη_inj : Function.Injective (mfderiv I 𝓘(ℝ, StrongDual ℝ EM) η x₀) := by
    intro a b hab
    apply sub_eq_zero.mp
    apply (g.toNondegenerateMetric.nondegenerate x₀).1
    intro w
    have h0 : (mvfderiv I η x₀ (a - b)) (θ x₀ w) = 0 := by
      have hab' : mvfderiv I η x₀ a = mvfderiv I η x₀ b := hab
      rw [map_sub, sub_eq_zero.mpr hab', zero_apply]
    rw [hη_deriv_apply hx₀_U₄ (a - b) (θ x₀ w), hΦ_θ x₀ (hU₂_U₁ hx₀_U₂) w] at h0
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact h0
  have hg_dξdη {x : M} (hx : x ∈ U₄) (u v : TangentSpace I x) :
      g.inner x u v = (mvfderiv I η x v) (mvfderiv I ξ x u) := by
    rw [hη_deriv_apply hx v (mvfderiv I ξ x u), hξ_deriv x (hU₄_U₂ hx) u,
      hΦ_θ x (hU₂_U₁ (hU₄_U₂ hx)) u, g.symm x u v]
  have hξ_aff {x : M} (hx : x ∈ U₄) (Y : Π y : M, TangentSpace I y) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ mvfderiv I ξ y (Y y)) x v = mvfderiv I ξ x (cov Y x v) := by
    have hev : (fun y ↦ mvfderiv I ξ y (Y y)) =ᶠ[𝓝 x] fun y : M ↦ θ y (Y y) := by
      filter_upwards [U₄.isOpen.mem_nhds hx] with y hy
      rw [hξ_deriv y (hU₄_U₂ hy)]
    rw [hev.mvfderiv_eq, hθ_aff Y x (hU₂_U₁ (hU₄_U₂ hx)) hY v, hξ_deriv x (hU₄_U₂ hx)]
  have hη_aff {x : M} (hx : x ∈ U₄) (Y : Π y : M, TangentSpace I y) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      mvfderiv I (fun y ↦ mvfderiv I η y (Y y)) x v = mvfderiv I η x (covDual Y x v) := by
    ext a
    obtain ⟨w, rfl⟩ : ∃ w : TangentSpace I x, mvfderiv I ξ x w = a :=
      ⟨Φ x a, by rw [hξ_deriv x (hU₄_U₂ hx), hθ_Φ x (hU₂_U₁ (hU₄_U₂ hx))]⟩
    obtain ⟨W, hW_sm, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I EM ∞ w
    have hW_md : MDiffAt (T% W) x := (hW_sm x).mdifferentiableAt (by simp)
    have hξW_md : MDiffAt (fun y ↦ mvfderiv I ξ y (W y)) x := by
      have hev : (fun y ↦ θ y (W y)) =ᶠ[𝓝 x] fun y : M ↦ mvfderiv I ξ y (W y) := by
        filter_upwards [U₄.isOpen.mem_nhds hx] with y hy
        exact (hξ_deriv y (hU₄_U₂ hy) (W y)).symm
      exact (contMDiff_hom_eval_apply hθ_sm (hU₂_U₁ (hU₄_U₂ hx)) hW_md).congr_of_eventuallyEq
        hev.symm
    have hηY_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM)
        (fun y ↦ mvfderiv I η y (Y y)) x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply
        ((hη_cd x hx).contMDiffAt (U₄.isOpen.mem_nhds hx)) (by simp) hY
    have hpair_eq : (fun y ↦ g.inner y (W y) (Y y)) =ᶠ[𝓝 x]
        fun y ↦ (mvfderiv I η y (Y y)) (mvfderiv I ξ y (W y)) := by
      filter_upwards [U₄.isOpen.mem_nhds hx] with y hy
      exact hg_dξdη hy (W y) (Y y)
    have hc := (TauCeti.Manifold.ContMDiffNondegenerateMetric.areConjugateConnections_iff
      g.toNondegenerateMetric cov covDual).mp hconj hW_md hY v
    simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply] at hc
    have hprod := mvfderiv_eval_clm (F₁ := EM) (F₂ := ℝ)
      (A := fun y ↦ mvfderiv I η y (Y y)) (b := fun y ↦ mvfderiv I ξ y (W y)) hηY_md hξW_md v
    rw [hpair_eq.mvfderiv_eq, hprod, hWx, hξ_aff hx W hW_md v,
      ← hg_dξdη hx (cov W x v) (Y x), hg_dξdη hx w (covDual Y x v)] at hc
    linarith
  exact ⟨U₄, η, hx₀_U₄, hU₄_U₂, hη_cd, hη_inj,
    fun x hx ↦ hg_dξdη hx, fun x hx ↦ hξ_aff hx, fun x hx ↦ hη_aff hx⟩

private lemma exists_local_hesse_potentials_ψ
    [I.Boundaryless] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hg : IsFlatStatisticalStructure g cov) {x₀ : M}
    {U₁ U₂ U₄ U₅ : Opens M} (hx₀_U₅ : x₀ ∈ U₅)
    (hU₅_U₄ : (U₅ : Set M) ⊆ U₄) (hU₄_U₂ : (U₄ : Set M) ⊆ U₂) (hU₂_U₁ : (U₂ : Set M) ⊆ U₁)
    {θ : Π x : M, TangentSpace I x →L[ℝ] EM}
    {ξ : M → EM} {η : M → StrongDual ℝ EM}
    (hθ_sm : CMDiff[(U₁ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] EM)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M EM y) x (θ x)))
    (hθ_aff : ∀ (Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₁ → MDiffAt (T% Y) x →
      ∀ v : TangentSpace I x, mvfderiv I (fun y : M ↦ θ y (Y y)) x v = θ x (cov Y x v))
    (hξ_cd : ContMDiffOn I 𝓘(ℝ, EM) ∞ ξ U₂)
    (hξ_deriv : ∀ x ∈ U₂, ∀ v : TangentSpace I x, mvfderiv I ξ x v = θ x v)
    (hη_cd : ContMDiffOn I 𝓘(ℝ, StrongDual ℝ EM) ∞ η U₄)
    (hg_dξdη : ∀ x ∈ U₄, ∀ u v : TangentSpace I x,
      g.inner x u v = (mvfderiv I η x v) (mvfderiv I ξ x u))
    (hξ_aff : ∀ x ∈ U₄, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
      ∀ v : TangentSpace I x,
        mvfderiv I (fun y ↦ mvfderiv I ξ y (Y y)) x v = mvfderiv I ξ x (cov Y x v))
    (hη_aff : ∀ x ∈ U₄, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
      ∀ v : TangentSpace I x,
        mvfderiv I (fun y ↦ mvfderiv I η y (Y y)) x v =
          mvfderiv I η x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)) :
    ∃ (U : Opens M) (ψ ψDual : M → ℝ),
      x₀ ∈ U ∧ (U : Set M) ⊆ U₅ ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψDual U ∧
      (∀ x ∈ U, ψDual x = η x (ξ x) - ψ x) ∧
      (∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I ψ x v = η x (mvfderiv I ξ x v)) ∧
      (∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I ψDual x v = (mvfderiv I η x v) (ξ x)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          g.inner x v (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψ y (Y y)) x v - mvfderiv I ψ x (cov Y x v)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          g.inner x v (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψDual y (Y y)) x v -
              mvfderiv I ψDual x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let B_EM := Module.finBasis ℝ EM
  let ω_ψ (x : M) : TangentSpace I x →L[ℝ] ℝ := (η x).comp (θ x)
  have hU₅_U₁ : (U₅ : Set M) ⊆ U₁ := hU₅_U₄.trans (hU₄_U₂.trans hU₂_U₁)
  have hω_ψ_sm : CMDiff[(U₅ : Set M)] ∞
      (fun x : M ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y) x (ω_ψ x)) := by
    intro x hx
    let eT := trivializationAt EM (TangentSpace I : M → Type _) x
    let eTr := trivializationAt ℝ (Bundle.Trivial M ℝ) x
    have hx_eT : x ∈ eT.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I : M → Type _) x
    have hopen : IsOpen ((U₅ : Set M) ∩ eT.baseSet) := U₅.isOpen.inter eT.open_baseSet
    have hmaps : Set.MapsTo id ((U₅ : Set M) ∩ eT.baseSet) (eT.baseSet ∩ eTr.baseSet) :=
      fun _ hy ↦ ⟨hy.2, _root_.trivial⟩
    have hon : ContMDiffOn I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
        (fun y : M ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
          (E := fun z : M ↦ TangentSpace I z →L[ℝ] Bundle.Trivial M ℝ z) y (ω_ψ y))
        ((U₅ : Set M) ∩ eT.baseSet) :=
      TauCeti.Manifold.contMDiffOn_hom_of_localFrame (𝕜 := ℝ) (I := I) (J := I)
        (e := eT) (e' := eTr) B_EM (n := ∞) (f := id) (u := (U₅ : Set M) ∩ eT.baseSet)
        contMDiffOn_id hmaps (A := ω_ψ) (fun j ↦ by
          have hloc_f : CMDiff[(U₅ : Set M) ∩ eT.baseSet] ∞
              (T% (fun y ↦ eT.localFrame B_EM j y)) :=
            (eT.contMDiffOn_localFrame_baseSet ∞ B_EM j).mono inter_subset_right
          intro z hz
          have hθ_at := (hθ_sm z (hU₅_U₁ hz.1)).contMDiffAt (U₁.isOpen.mem_nhds (hU₅_U₁ hz.1))
          have hloc_at := (hloc_f z hz).contMDiffAt (hopen.mem_nhds hz)
          have hθloc := contMDiffAt_trivial_snd_iff.mp (hθ_at.clm_bundle_apply hloc_at)
          have hη_at := (hη_cd z (hU₅_U₄ hz.1)).contMDiffAt (U₄.isOpen.mem_nhds (hU₅_U₄ hz.1))
          exact (contMDiffAt_trivial_snd_iff.mpr (hη_at.clm_apply hθloc)).contMDiffWithinAt)
    exact (hon.contMDiffAt (hopen.mem_nhds ⟨hx, hx_eT⟩)).contMDiffWithinAt
  have hω_ψ_closed : ∀ (X Y : Π y : M, TangentSpace I y) (x : M), x ∈ U₅ →
      MDiffAt (T% X) x → MDiffAt (T% Y) x →
      mvfderiv I (fun y : M ↦ ω_ψ y (Y y)) x (X x) -
          mvfderiv I (fun y : M ↦ ω_ψ y (X y)) x (Y x) =
        ω_ψ x (mlieBracket I X Y x) := by
    intro X Y x hx hX hY
    have hx₁ : x ∈ U₁ := hU₅_U₁ hx
    have hx₄ : x ∈ U₄ := hU₅_U₄ hx
    have hη_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η x :=
      ((hη_cd x hx₄).contMDiffAt (U₄.isOpen.mem_nhds hx₄)).mdifferentiableAt (by simp)
    have hθY_md : MDiffAt (fun y : M ↦ θ y (Y y)) x := contMDiff_hom_eval_apply hθ_sm hx₁ hY
    have hθX_md : MDiffAt (fun y : M ↦ θ y (X y)) x := contMDiff_hom_eval_apply hθ_sm hx₁ hX
    have h1 : mvfderiv I (fun y : M ↦ ω_ψ y (Y y)) x (X x) =
        g.inner x (X x) (Y x) + ω_ψ x (cov Y x (X x)) := by
      change mvfderiv I (fun y ↦ η y (θ y (Y y))) x (X x) = _
      rw [mvfderiv_eval_clm hη_md hθY_md (X x), ← hξ_deriv x (hU₄_U₂ hx₄) (Y x),
        ← hg_dξdη x hx₄ (Y x) (X x), g.symm x (Y x) (X x), hθ_aff Y x hx₁ hY (X x)]
      rfl
    have h2 : mvfderiv I (fun y : M ↦ ω_ψ y (X y)) x (Y x) =
        g.inner x (Y x) (X x) + ω_ψ x (cov X x (Y x)) := by
      change mvfderiv I (fun y ↦ η y (θ y (X y))) x (Y x) = _
      rw [mvfderiv_eval_clm hη_md hθX_md (Y x), ← hξ_deriv x (hU₄_U₂ hx₄) (X x),
        ← hg_dξdη x hx₄ (X x) (Y x), g.symm x (X x) (Y x), hθ_aff X x hx₁ hX (Y x)]
      rfl
    have htf := (g.toNondegenerateMetric.isStatisticalConnection_iff
      cov).mp hg.isStatisticalConnection |>.1
    rw [h1, h2, g.symm x (Y x) (X x)]
    linarith [(CovariantDerivative.isTorsionFree_iff cov).mp htf hX hY ▸
      map_sub (ω_ψ x) (cov Y x (X x)) (cov X x (Y x))]
  obtain ⟨U, hx₀_U, hU_U₅, ψ, hψ_cd, hψ_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_U₅ ω_ψ hω_ψ_sm hω_ψ_closed
  have hU_U₄ : (U : Set M) ⊆ U₄ := hU_U₅.trans hU₅_U₄
  have hU_U₂ : (U : Set M) ⊆ U₂ := hU_U₄.trans hU₄_U₂
  have hU_U₁ : (U : Set M) ⊆ U₁ := hU_U₂.trans hU₂_U₁
  let ψDual : M → ℝ := fun x ↦ η x (ξ x) - ψ x
  have hψDual_cd : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψDual U :=
    ((hη_cd.mono hU_U₄).clm_apply (hξ_cd.mono hU_U₂)).sub hψ_cd
  have hψ_d {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
      mvfderiv I ψ x v = η x (mvfderiv I ξ x v) := by
    rw [hψ_deriv x hx v, hξ_deriv x (hU_U₂ hx) v]
    rfl
  have hψDual_d {x : M} (hx : x ∈ U) (v : TangentSpace I x) :
      mvfderiv I ψDual x v = (mvfderiv I η x v) (ξ x) := by
    have hη_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η x :=
      ((hη_cd x (hU_U₄ hx)).contMDiffAt (U₄.isOpen.mem_nhds (hU_U₄ hx))).mdifferentiableAt (by simp)
    have hξ_md : MDiffAt ξ x :=
      ((hξ_cd x (hU_U₂ hx)).contMDiffAt (U₂.isOpen.mem_nhds (hU_U₂ hx))).mdifferentiableAt (by simp)
    have hψ_md : MDiffAt ψ x :=
      ((hψ_cd x hx).contMDiffAt (U.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    dsimp only [ψDual]
    rw [show (fun x ↦ η x (ξ x) - ψ x) = (fun x ↦ η x (ξ x)) - ψ from rfl,
      mvfderiv_sub (hη_md.clm_apply hξ_md) hψ_md, sub_apply,
      mvfderiv_eval_clm hη_md hξ_md v, hψ_d hx v, add_sub_cancel_right]
  have hψ_hess {x : M} (hx : x ∈ U) (Y : Π y : M, TangentSpace I y) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      g.inner x v (Y x) =
        mvfderiv I (fun y ↦ mvfderiv I ψ y (Y y)) x v - mvfderiv I ψ x (cov Y x v) := by
    have hη_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η x :=
      ((hη_cd x (hU_U₄ hx)).contMDiffAt (U₄.isOpen.mem_nhds (hU_U₄ hx))).mdifferentiableAt (by simp)
    have hξY_md : MDiffAt (fun y ↦ mvfderiv I ξ y (Y y)) x := by
      have hev : (fun y : M ↦ θ y (Y y)) =ᶠ[𝓝 x] fun y ↦ mvfderiv I ξ y (Y y) := by
        filter_upwards [U.isOpen.mem_nhds hx] with y hy
        exact (hξ_deriv y (hU_U₂ hy) (Y y)).symm
      exact (contMDiff_hom_eval_apply hθ_sm (hU_U₁ hx) hY).congr_of_eventuallyEq hev.symm
    have hev : (fun y ↦ mvfderiv I ψ y (Y y)) =ᶠ[𝓝 x] fun y ↦ η y (mvfderiv I ξ y (Y y)) := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy; exact hψ_d hy (Y y)
    rw [hev.mvfderiv_eq, mvfderiv_eval_clm hη_md hξY_md v, hξ_aff x (hU_U₄ hx) Y hY v,
      hψ_d hx (cov Y x v), add_sub_cancel_right, ← hg_dξdη x (hU_U₄ hx) (Y x) v, g.symm]
  have hψDual_hess {x : M} (hx : x ∈ U) (Y : Π y : M, TangentSpace I y) (hY : MDiffAt (T% Y) x)
      (v : TangentSpace I x) :
      g.inner x v (Y x) =
        mvfderiv I (fun y ↦ mvfderiv I ψDual y (Y y)) x v -
          mvfderiv I ψDual x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v) := by
    have hξ_md : MDiffAt ξ x :=
      ((hξ_cd x (hU_U₂ hx)).contMDiffAt (U₂.isOpen.mem_nhds (hU_U₂ hx))).mdifferentiableAt (by simp)
    let fηY : M → StrongDual ℝ EM := fun y ↦ mvfderiv I η y (Y y)
    have hηY_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) fηY x :=
      TauCeti.mdifferentiableAt_mvfderiv_apply
        ((hη_cd x (hU_U₄ hx)).contMDiffAt (U₄.isOpen.mem_nhds (hU_U₄ hx))) (by simp) hY
    have hev : (fun y ↦ mvfderiv I ψDual y (Y y)) =ᶠ[𝓝 x] fun y ↦ fηY y (ξ y) := by
      filter_upwards [U.isOpen.mem_nhds hx] with y hy; exact hψDual_d hy (Y y)
    have hprod := mvfderiv_eval_clm (F₁ := EM) (F₂ := ℝ) (A := fηY) (b := ξ) hηY_md hξ_md v
    have h1 : mvfderiv I fηY x v (ξ x) =
        mvfderiv I ψDual x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v) := by
      change mvfderiv I (fun y ↦ mvfderiv I η y (Y y)) x v (ξ x) = _
      rw [hη_aff x (hU_U₄ hx) Y hY v,
        ← hψDual_d hx ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)]
    have h2 : fηY x (mvfderiv I ξ x v) = g.inner x v (Y x) := by
      change (mvfderiv I η x (Y x)) (mvfderiv I ξ x v) = _
      rw [← hg_dξdη x (hU_U₄ hx) v (Y x)]
    rw [hev.mvfderiv_eq, hprod, h1, h2]
    ring
  exact ⟨U, ψ, ψDual, hx₀_U, hU_U₅, hψ_cd, hψDual_cd, fun _ _ ↦ rfl,
    fun _ hx ↦ hψ_d hx, fun _ hx ↦ hψDual_d hx, fun _ hx ↦ hψ_hess hx, fun _ hx ↦ hψDual_hess hx⟩

/-- Local affine coordinates, dual coordinates, Hesse potentials, and Legendre transform
relations for any flat statistical manifold `(M, g, cov)` (§2.2 of `arXiv:2103.10102`).
Note that the dual Hesse potential for `g` with respect to `cov^*` is the Legendre conjugate
`ψDual = η(ξ) - ψ` (correcting a typographical `ψ` on line 152 of `main.tex`). -/
theorem exists_local_affine_coordinates_and_hesse_potential
    [I.Boundaryless] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hg : IsFlatStatisticalStructure g cov) (x₀ : M) :
    ∃ (U : Opens M) (ξ : M → EM) (η : M → StrongDual ℝ EM) (ψ ψDual : M → ℝ)
      (V_ξ : Opens EM) (V_η : Opens (StrongDual ℝ EM))
      (ξ_diff : U ≃ₘ^∞⟮I, 𝓘(ℝ, EM)⟯ V_ξ)
      (η_diff : U ≃ₘ^∞⟮I, 𝓘(ℝ, StrongDual ℝ EM)⟯ V_η)
      (ψ_ξ : EM → ℝ) (ψDual_η : StrongDual ℝ EM → ℝ)
      (η_ξ : EM → StrongDual ℝ EM) (ξ_η : StrongDual ℝ EM → EM),
      x₀ ∈ U ∧
      ContMDiffOn I 𝓘(ℝ, EM) ∞ ξ U ∧ ContMDiffOn I 𝓘(ℝ, StrongDual ℝ EM) ∞ η U ∧
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψDual U ∧
      ContDiffOn ℝ ∞ ψ_ξ V_ξ ∧ ContDiffOn ℝ ∞ ψDual_η V_η ∧
      ContDiffOn ℝ ∞ η_ξ V_ξ ∧ ContDiffOn ℝ ∞ ξ_η V_η ∧
      (∀ x : U, (ξ_diff x : EM) = ξ (x : M)) ∧
      (∀ x : U, (η_diff x : StrongDual ℝ EM) = η (x : M)) ∧
      (∀ x ∈ U, ψDual x = η x (ξ x) - ψ x) ∧
      (∀ u : V_ξ, ψ_ξ (u : EM) = ψ (ξ_diff.symm u : M)) ∧
      (∀ u : V_ξ, η_ξ (u : EM) = η (ξ_diff.symm u : M)) ∧
      (∀ l : V_η, ψDual_η (l : StrongDual ℝ EM) = ψDual (η_diff.symm l : M)) ∧
      (∀ l : V_η, ξ_η (l : StrongDual ℝ EM) = ξ (η_diff.symm l : M)) ∧
      (∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I ψ x v = η x (mvfderiv I ξ x v)) ∧
      (∀ u ∈ V_ξ, fderiv ℝ ψ_ξ u = η_ξ u) ∧
      (∀ x ∈ U, ∀ v : TangentSpace I x, mvfderiv I ψDual x v = (mvfderiv I η x v) (ξ x)) ∧
      (∀ l ∈ V_η, ∀ w : StrongDual ℝ EM, fderiv ℝ ψDual_η l w = w (ξ_η l)) ∧
      (∀ x ∈ U, ∀ u v : TangentSpace I x,
        g.inner x u v = (mvfderiv I η x v) (mvfderiv I ξ x u)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ mvfderiv I ξ y (Y y)) x v = mvfderiv I ξ x (cov Y x v)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          mvfderiv I (fun y ↦ mvfderiv I η y (Y y)) x v =
            mvfderiv I η x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          g.inner x v (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψ y (Y y)) x v - mvfderiv I ψ x (cov Y x v)) ∧
      (∀ x ∈ U, ∀ (Y : Π y : M, TangentSpace I y), MDiffAt (T% Y) x →
        ∀ v : TangentSpace I x,
          g.inner x v (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψDual y (Y y)) x v -
              mvfderiv I ψDual x ((g.toNondegenerateMetric.conjugateConnection cov) Y x v)) ∧
      (∀ x ∈ U, ∀ u v : TangentSpace I x,
        g.inner x u v =
          fderiv ℝ (fderiv ℝ ψ_ξ) (ξ x) (mvfderiv I ξ x u) (mvfderiv I ξ x v)) ∧
      (∀ x ∈ U, ∀ u v : TangentSpace I x,
        g.inner x u v =
          fderiv ℝ (fderiv ℝ ψDual_η) (η x) (mvfderiv I η x u) (mvfderiv I η x v)) ∧
      (∀ u ∈ V_ξ, ∀ a : EM, a ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψ_ξ) u a a) ∧
      (∀ l ∈ V_η, ∀ α : StrongDual ℝ EM, α ≠ 0 → 0 < fderiv ℝ (fderiv ℝ ψDual_η) l α α) ∧
      (∀ u ∈ V_ξ,
        ((fderiv ℝ (fderiv ℝ ψ_ξ) u : EM →L[ℝ] StrongDual ℝ EM)).comp (fderiv ℝ ξ_η (η_ξ u)) =
          ContinuousLinearMap.id ℝ (StrongDual ℝ EM) ∧
        (fderiv ℝ ξ_η (η_ξ u)).comp ((fderiv ℝ (fderiv ℝ ψ_ξ) u : EM →L[ℝ] StrongDual ℝ EM)) =
          ContinuousLinearMap.id ℝ EM ∧
        ∀ α β : StrongDual ℝ EM,
          fderiv ℝ (fderiv ℝ ψDual_η) (η_ξ u) α β = β (fderiv ℝ ξ_η (η_ξ u) α)) := by
  obtain ⟨U₁, U₂, _, Φ, θ, ξ, hx₀_U₂, hU₂_U₁, hs_sm, hs_par, hΦ_apply, _, hθ_Φ, hΦ_θ,
    hθ_sm, hθ_aff, hξ_cd, hξ_deriv⟩ :=
    exists_local_flat_frame_and_affine_ξ g cov hg x₀
  have hξ_inj : Function.Injective (mfderiv I 𝓘(ℝ, EM) ξ x₀) := by
    have heq : mvfderiv I ξ x₀ = θ x₀ := by ext v; exact hξ_deriv x₀ hx₀_U₂ v
    intro a b hab
    change (mvfderiv I ξ x₀ a : EM) = mvfderiv I ξ x₀ b at hab
    rw [heq] at hab
    have h := congrArg (Φ x₀) hab
    rwa [hΦ_θ x₀ (hU₂_U₁ hx₀_U₂), hΦ_θ x₀ (hU₂_U₁ hx₀_U₂)] at h
  obtain ⟨U₃, _, hx₀_U₃, hU₃_U₂, ξ_diff3, hξ_diff3⟩ :=
    exists_open_diffeomorph_of_bijective_mfderiv hx₀_U₂ hξ_cd hξ_inj rfl
  obtain ⟨U₄, η, hx₀_U₄, hU₄_U₃, hη_cd, hη_inj, hg_dξdη, hξ_aff, hη_aff⟩ :=
    exists_local_dual_coordinates_η g cov hg hx₀_U₃ (hU₃_U₂.trans hU₂_U₁) hs_sm hs_par hΦ_apply
      hθ_Φ hΦ_θ hθ_sm hθ_aff (fun x hx ↦ hξ_deriv x (hU₃_U₂ hx))
  obtain ⟨U₅, _, hx₀_U₅, hU₅_U₄, η_diff5, hη_diff5⟩ :=
    exists_open_diffeomorph_of_bijective_mfderiv hx₀_U₄ hη_cd hη_inj
      (ContinuousLinearMap.dual_finrank_eq (𝕜 := ℝ) (E := EM)).symm
  obtain ⟨U, ψ, ψDual, hx₀_U, hU_U₅, hψ_cd, hψDual_cd, hψDual_eq, hψ_d, hψDual_d, hψ_hess,
    hψDual_hess⟩ :=
    exists_local_hesse_potentials_ψ g cov hg hx₀_U₅ hU₅_U₄ (hU₄_U₃.trans hU₃_U₂) hU₂_U₁
      hθ_sm hθ_aff hξ_cd hξ_deriv hη_cd hg_dξdη hξ_aff hη_aff
  have hU_U₄ : (U : Set M) ⊆ U₄ := hU_U₅.trans hU₅_U₄
  have hU_U₃ : (U : Set M) ⊆ U₃ := hU_U₄.trans hU₄_U₃
  have hU_U₂ : (U : Set M) ⊆ U₂ := hU_U₃.trans hU₃_U₂
  have hU_U₁ : (U : Set M) ⊆ U₁ := hU_U₂.trans hU₂_U₁
  obtain ⟨V_ξ, _, ξ_diff, hξ_diff⟩ := restrictOpensDiffeomorph hU_U₃ ξ_diff3
  obtain ⟨V_η, _, η_diff, hη_diff⟩ := restrictOpensDiffeomorph hU_U₅ η_diff5
  let ψ_ξ : EM → ℝ := fun u ↦ by
    classical exact if h : u ∈ V_ξ then ψ (ξ_diff.symm ⟨u, h⟩ : M) else 0
  let ψDual_η : StrongDual ℝ EM → ℝ := fun l ↦ by
    classical exact if h : l ∈ V_η then ψDual (η_diff.symm ⟨l, h⟩ : M) else 0
  let η_ξ : EM → StrongDual ℝ EM := fun u ↦ by
    classical exact if h : u ∈ V_ξ then η (ξ_diff.symm ⟨u, h⟩ : M) else 0
  let ξ_η : StrongDual ℝ EM → EM := fun l ↦ by
    classical exact if h : l ∈ V_η then ξ (η_diff.symm ⟨l, h⟩ : M) else 0
  have hξ_cd_U : ContMDiffOn I 𝓘(ℝ, EM) ∞ ξ U := hξ_cd.mono hU_U₂
  have hη_cd_U : ContMDiffOn I 𝓘(ℝ, StrongDual ℝ EM) ∞ η U := hη_cd.mono hU_U₄
  have hinvξ_cd : ContMDiff 𝓘(ℝ, EM) I ∞ (fun u : V_ξ ↦ (ξ_diff.symm u : M)) :=
    contMDiff_subtype_val.comp ξ_diff.symm.contMDiff
  have hinvη_cd : ContMDiff 𝓘(ℝ, StrongDual ℝ EM) I ∞ (fun l : V_η ↦ (η_diff.symm l : M)) :=
    contMDiff_subtype_val.comp η_diff.symm.contMDiff
  have hψ_ξ_eq (u : V_ξ) : ψ_ξ (u : EM) = ψ (ξ_diff.symm u : M) := by
    classical
    dsimp only [ψ_ξ]
    split_ifs with h
    · rfl
    · exact absurd u.2 h
  have hη_ξ_eq (u : V_ξ) : η_ξ (u : EM) = η (ξ_diff.symm u : M) := by
    classical
    dsimp only [η_ξ]
    split_ifs with h
    · rfl
    · exact absurd u.2 h
  have hψDual_η_eq (l : V_η) : ψDual_η (l : StrongDual ℝ EM) = ψDual (η_diff.symm l : M) := by
    classical
    dsimp only [ψDual_η]
    split_ifs with h
    · rfl
    · exact absurd l.2 h
  have hξ_η_eq (l : V_η) : ξ_η (l : StrongDual ℝ EM) = ξ (η_diff.symm l : M) := by
    classical
    dsimp only [ξ_η]
    split_ifs with h
    · rfl
    · exact absurd l.2 h
  have hψ_ξ_cd : ContDiffOn ℝ ∞ ψ_ξ V_ξ := contDiffOn_of_contMDiff_comp_subtype_val <| by
    rw [show (ψ_ξ ∘ (Subtype.val : V_ξ → EM)) = fun u : V_ξ ↦ ψ (ξ_diff.symm u : M) from
      funext hψ_ξ_eq]
    exact hψ_cd.comp_contMDiff hinvξ_cd fun u ↦ (ξ_diff.symm u).2
  have hη_ξ_cd : ContDiffOn ℝ ∞ η_ξ V_ξ := contDiffOn_of_contMDiff_comp_subtype_val <| by
    rw [show (η_ξ ∘ (Subtype.val : V_ξ → EM)) = fun u : V_ξ ↦ η (ξ_diff.symm u : M) from
      funext hη_ξ_eq]
    exact hη_cd_U.comp_contMDiff hinvξ_cd fun u ↦ (ξ_diff.symm u).2
  have hψDual_η_cd : ContDiffOn ℝ ∞ ψDual_η V_η := contDiffOn_of_contMDiff_comp_subtype_val <| by
    rw [show (ψDual_η ∘ (Subtype.val : V_η → StrongDual ℝ EM)) =
        fun l : V_η ↦ ψDual (η_diff.symm l : M) from funext hψDual_η_eq]
    exact hψDual_cd.comp_contMDiff hinvη_cd fun l ↦ (η_diff.symm l).2
  have hξ_η_cd : ContDiffOn ℝ ∞ ξ_η V_η := contDiffOn_of_contMDiff_comp_subtype_val <| by
    rw [show (ξ_η ∘ (Subtype.val : V_η → StrongDual ℝ EM)) =
        fun l : V_η ↦ ξ (η_diff.symm l : M) from funext hξ_η_eq]
    exact hξ_cd_U.comp_contMDiff hinvη_cd fun l ↦ (η_diff.symm l).2
  have hξ_diff' (x : U) : (ξ_diff x : EM) = ξ (x : M) := by
    rw [hξ_diff x]; exact hξ_diff3 ⟨(x : M), hU_U₃ x.2⟩
  have hη_diff' (x : U) : (η_diff x : StrongDual ℝ EM) = η (x : M) := by
    rw [hη_diff x]; exact hη_diff5 ⟨(x : M), hU_U₅ x.2⟩
  have h_invξ_d (u : V_ξ) (a : EM) :
      mvfderiv I ξ (ξ_diff.symm u : M)
        (mfderiv 𝓘(ℝ, EM) I (fun q : V_ξ ↦ (ξ_diff.symm q : M)) u
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) u).symm a)) = a := by
    let a₀ : TangentSpace 𝓘(ℝ, EM) u :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) u).symm a
    have hcmp : ξ ∘ (fun q : V_ξ ↦ (ξ_diff.symm q : M)) = (Subtype.val : V_ξ → EM) :=
      funext fun q ↦ by
        dsimp only [Function.comp_def]
        rw [← hξ_diff' (ξ_diff.symm q), ξ_diff.apply_symm_apply]
    have hξ_md : MDiffAt ξ (ξ_diff.symm u : M) :=
      ((hξ_cd_U _ (ξ_diff.symm u).2).contMDiffAt
        (U.isOpen.mem_nhds (ξ_diff.symm u).2)).mdifferentiableAt (by simp)
    have hinv_md : MDiffAt (fun q : V_ξ ↦ (ξ_diff.symm q : M)) u :=
      (hinvξ_cd u).mdifferentiableAt (by simp)
    rw [← mvfderiv_comp_apply u hξ_md hinv_md a₀, hcmp]
    change mfderiv 𝓘(ℝ, EM) 𝓘(ℝ, EM) (Subtype.val : V_ξ → EM) u a₀ = a
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact ContinuousLinearEquiv.apply_symm_apply _ (a : TangentSpace 𝓘(ℝ, EM) (u : EM))
  have h_invξ_ξ (x : U) (v : TangentSpace I (x : M)) :
      mfderiv 𝓘(ℝ, EM) I (fun q : V_ξ ↦ (ξ_diff.symm q : M)) (ξ_diff x)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) (ξ_diff x)).symm
          (mvfderiv I ξ (x : M) v)) = v := by
    have hcmp : (fun q : V_ξ ↦ (ξ_diff.symm q : M)) ∘ ξ_diff = (Subtype.val : U → M) :=
      funext fun y ↦ by simp
    have hinv_md : MDiffAt (fun q : V_ξ ↦ (ξ_diff.symm q : M)) (ξ_diff x) :=
      (hinvξ_cd (ξ_diff x)).mdifferentiableAt (by simp)
    have hξd_md : MDiffAt ξ_diff x := (ξ_diff.contMDiff x).mdifferentiableAt (by simp)
    have hξU_eq : (Subtype.val : V_ξ → EM) ∘ ξ_diff = ξ ∘ (Subtype.val : U → M) := funext hξ_diff'
    have hξ_md : MDiffAt ξ (x : M) :=
      ((hξ_cd_U (x : M) x.2).contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
    let vU : TangentSpace I x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm v
    have hvU : mfderiv I I (Subtype.val : U → M) x vU = v := by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have hsub_md : MDiffAt (Subtype.val : V_ξ → EM) (ξ_diff x) :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have hmv_eq : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) (ξ_diff x)
        (mfderiv I 𝓘(ℝ, EM) ξ_diff x vU) = mvfderiv I ξ (x : M) v := by
      have hL : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) (ξ_diff x)
          (mfderiv I 𝓘(ℝ, EM) ξ_diff x vU) =
          mfderiv I 𝓘(ℝ, EM) ((Subtype.val : V_ξ → EM) ∘ ξ_diff) x vU := by
        rw [mfderiv_comp x hsub_md hξd_md, ContinuousLinearMap.comp_apply,
          TauCeti.Manifold.mfderiv_subtype_val]
        rfl
      have hR : mvfderiv I ξ (x : M) v =
          mfderiv I 𝓘(ℝ, EM) (ξ ∘ (Subtype.val : U → M)) x vU := by
        rw [mfderiv_comp x hξ_md (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
          ContinuousLinearMap.comp_apply, hvU]
        rfl
      rw [hL, hξU_eq, ← hR]
    have hmv : mfderiv I 𝓘(ℝ, EM) ξ_diff x vU =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) (ξ_diff x)).symm
          (mvfderiv I ξ (x : M) v) := by
      have hs := congrArg
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) (ξ_diff x)).symm hmv_eq
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hs
    rw [← hmv, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hinv_md hξd_md, hcmp]
    exact hvU
  have h_invη_d (l : V_η) (α : StrongDual ℝ EM) :
      mvfderiv I η (η_diff.symm l : M)
        (mfderiv 𝓘(ℝ, StrongDual ℝ EM) I (fun q : V_η ↦ (η_diff.symm q : M)) l
          ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l).symm α)) =
        α := by
    let α₀ : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) l :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l).symm α
    have hcmp : η ∘ (fun q : V_η ↦ (η_diff.symm q : M)) = (Subtype.val : V_η → StrongDual ℝ EM) :=
      funext fun q ↦ by
        dsimp only [Function.comp_def]
        rw [← hη_diff' (η_diff.symm q), η_diff.apply_symm_apply]
    have hη_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η (η_diff.symm l : M) :=
      ((hη_cd_U _ (η_diff.symm l).2).contMDiffAt
        (U.isOpen.mem_nhds (η_diff.symm l).2)).mdifferentiableAt (by simp)
    have hinv_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EM) I
        (fun q : V_η ↦ (η_diff.symm q : M)) l :=
      (hinvη_cd l).mdifferentiableAt (by simp)
    rw [← mvfderiv_comp_apply l hη_md hinv_md α₀, hcmp]
    change mfderiv 𝓘(ℝ, StrongDual ℝ EM) 𝓘(ℝ, StrongDual ℝ EM)
      (Subtype.val : V_η → StrongDual ℝ EM) l α₀ = α
    rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
    exact ContinuousLinearEquiv.apply_symm_apply _
      (α : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) (l : StrongDual ℝ EM))
  have h_invη_η (x : U) (v : TangentSpace I (x : M)) :
      mfderiv 𝓘(ℝ, StrongDual ℝ EM) I (fun q : V_η ↦ (η_diff.symm q : M)) (η_diff x)
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) (η_diff x)).symm
          (mvfderiv I η (x : M) v)) = v := by
    have hcmp : (fun q : V_η ↦ (η_diff.symm q : M)) ∘ η_diff = (Subtype.val : U → M) :=
      funext fun y ↦ by simp
    have hinv_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EM) I
        (fun q : V_η ↦ (η_diff.symm q : M)) (η_diff x) :=
      (hinvη_cd (η_diff x)).mdifferentiableAt (by simp)
    have hηd_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η_diff x :=
      (η_diff.contMDiff x).mdifferentiableAt (by simp)
    have hηU_eq : (Subtype.val : V_η → StrongDual ℝ EM) ∘ η_diff = η ∘ (Subtype.val : U → M) :=
      funext hη_diff'
    have hη_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η (x : M) :=
      ((hη_cd_U (x : M) x.2).contMDiffAt (U.isOpen.mem_nhds x.2)).mdifferentiableAt (by simp)
    let vU : TangentSpace I x := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x).symm v
    have hvU : mfderiv I I (Subtype.val : U → M) x vU = v := by
      rw [TauCeti.Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
    have hsub_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EM) 𝓘(ℝ, StrongDual ℝ EM)
        (Subtype.val : V_η → StrongDual ℝ EM) (η_diff x) :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have hmv_eq : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) (η_diff x)
        (mfderiv I 𝓘(ℝ, StrongDual ℝ EM) η_diff x vU) = mvfderiv I η (x : M) v := by
      have hL : TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) (η_diff x)
          (mfderiv I 𝓘(ℝ, StrongDual ℝ EM) η_diff x vU) =
          mfderiv I 𝓘(ℝ, StrongDual ℝ EM)
            ((Subtype.val : V_η → StrongDual ℝ EM) ∘ η_diff) x vU := by
        rw [mfderiv_comp x hsub_md hηd_md, ContinuousLinearMap.comp_apply,
          TauCeti.Manifold.mfderiv_subtype_val]
        rfl
      have hR : mvfderiv I η (x : M) v =
          mfderiv I 𝓘(ℝ, StrongDual ℝ EM) (η ∘ (Subtype.val : U → M)) x vU := by
        rw [mfderiv_comp x hη_md (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
          ContinuousLinearMap.comp_apply, hvU]
        rfl
      rw [hL, hηU_eq, ← hR]
    have hmv : mfderiv I 𝓘(ℝ, StrongDual ℝ EM) η_diff x vU =
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) (η_diff x)).symm
          (mvfderiv I η (x : M) v) := by
      have hs := congrArg
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) (η_diff x)).symm
        hmv_eq
      rwa [ContinuousLinearEquiv.symm_apply_apply] at hs
    rw [← hmv, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hinv_md hηd_md, hcmp]
    exact hvU
  have hψ_ξ_d (u : EM) (hu : u ∈ V_ξ) : fderiv ℝ ψ_ξ u = η_ξ u := by
    ext a
    let u₀ : V_ξ := ⟨u, hu⟩
    let a₀ : TangentSpace 𝓘(ℝ, EM) u₀ :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) u₀).symm a
    have hψ_ξ_at : ContDiffAt ℝ ∞ ψ_ξ u := hψ_ξ_cd.contDiffAt (V_ξ.isOpen.mem_nhds hu)
    have hψ_at : MDiffAt ψ (ξ_diff.symm u₀ : M) :=
      ((hψ_cd _ (ξ_diff.symm u₀).2).contMDiffAt
        (U.isOpen.mem_nhds (ξ_diff.symm u₀).2)).mdifferentiableAt (by simp)
    have hinv_md : MDiffAt (fun q : V_ξ ↦ (ξ_diff.symm q : M)) u₀ :=
      (hinvξ_cd u₀).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ ψ_ξ u a = mvfderiv 𝓘(ℝ, EM) (ψ_ξ ∘ (Subtype.val : V_ξ → EM)) u₀ a₀ := by
      rw [mvfderiv_comp_apply u₀ ((hψ_ξ_at.differentiableAt (by simp)).mdifferentiableAt)
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ ψ_ξ u)
        (ContinuousLinearEquiv.apply_symm_apply _ (a : TangentSpace 𝓘(ℝ, EM) (u₀ : EM))).symm
    have hcmp : (ψ_ξ ∘ (Subtype.val : V_ξ → EM)) = ψ ∘ fun q : V_ξ ↦ (ξ_diff.symm q : M) :=
      funext hψ_ξ_eq
    rw [h1, hcmp, mvfderiv_comp_apply u₀ hψ_at hinv_md a₀, hψ_d _ (ξ_diff.symm u₀).2 _,
      h_invξ_d u₀ a, hη_ξ_eq u₀]
  have hψDual_η_d (l : StrongDual ℝ EM) (hl : l ∈ V_η) (w : StrongDual ℝ EM) :
      fderiv ℝ ψDual_η l w = w (ξ_η l) := by
    let l₀ : V_η := ⟨l, hl⟩
    let w₀ : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) l₀ :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l₀).symm w
    have hψDual_η_at : ContDiffAt ℝ ∞ ψDual_η l := hψDual_η_cd.contDiffAt (V_η.isOpen.mem_nhds hl)
    have hψD_at : MDiffAt ψDual (η_diff.symm l₀ : M) :=
      ((hψDual_cd _ (η_diff.symm l₀).2).contMDiffAt
        (U.isOpen.mem_nhds (η_diff.symm l₀).2)).mdifferentiableAt (by simp)
    have hinv_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EM) I
        (fun q : V_η ↦ (η_diff.symm q : M)) l₀ :=
      (hinvη_cd l₀).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ ψDual_η l w =
        mvfderiv 𝓘(ℝ, StrongDual ℝ EM) (ψDual_η ∘ (Subtype.val : V_η → StrongDual ℝ EM))
          l₀ w₀ := by
      rw [mvfderiv_comp_apply l₀ ((hψDual_η_at.differentiableAt (by simp)).mdifferentiableAt)
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ ψDual_η l)
        (ContinuousLinearEquiv.apply_symm_apply _
          (w : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) (l₀ : StrongDual ℝ EM))).symm
    have hcmp : (ψDual_η ∘ (Subtype.val : V_η → StrongDual ℝ EM)) =
        ψDual ∘ fun q : V_η ↦ (η_diff.symm q : M) := funext hψDual_η_eq
    rw [h1, hcmp, mvfderiv_comp_apply l₀ hψD_at hinv_md w₀, hψDual_d _ (η_diff.symm l₀).2 _,
      h_invη_d l₀ w, hξ_η_eq l₀]
  have hη_ξ_deriv (u : V_ξ) (a : EM) :
      fderiv ℝ η_ξ (u : EM) a =
        mvfderiv I η (ξ_diff.symm u : M)
          (mfderiv 𝓘(ℝ, EM) I (fun q : V_ξ ↦ (ξ_diff.symm q : M)) u
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) u).symm a)) := by
    let a₀ : TangentSpace 𝓘(ℝ, EM) u :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, EM)) u).symm a
    have hη_ξ_at : ContDiffAt ℝ ∞ η_ξ (u : EM) := hη_ξ_cd.contDiffAt (V_ξ.isOpen.mem_nhds u.2)
    have hη_at : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ EM) η (ξ_diff.symm u : M) :=
      ((hη_cd_U _ (ξ_diff.symm u).2).contMDiffAt
        (U.isOpen.mem_nhds (ξ_diff.symm u).2)).mdifferentiableAt (by simp)
    have hinv_md : MDiffAt (fun q : V_ξ ↦ (ξ_diff.symm q : M)) u :=
      (hinvξ_cd u).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ η_ξ (u : EM) a =
        mvfderiv 𝓘(ℝ, EM) (η_ξ ∘ (Subtype.val : V_ξ → EM)) u a₀ := by
      rw [mvfderiv_comp_apply u ((hη_ξ_at.differentiableAt (by simp)).mdifferentiableAt)
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ η_ξ (u : EM))
        (ContinuousLinearEquiv.apply_symm_apply _ (a : TangentSpace 𝓘(ℝ, EM) (u : EM))).symm
    have hcmp : (η_ξ ∘ (Subtype.val : V_ξ → EM)) = η ∘ fun q : V_ξ ↦ (ξ_diff.symm q : M) :=
      funext hη_ξ_eq
    rw [h1, hcmp, mvfderiv_comp_apply u hη_at hinv_md a₀]
  have hξ_η_deriv (l : V_η) (α : StrongDual ℝ EM) :
      fderiv ℝ ξ_η (l : StrongDual ℝ EM) α =
        mvfderiv I ξ (η_diff.symm l : M)
          (mfderiv 𝓘(ℝ, StrongDual ℝ EM) I (fun q : V_η ↦ (η_diff.symm q : M)) l
            ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l).symm α)) := by
    let α₀ : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) l :=
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l).symm α
    have hξ_η_at : ContDiffAt ℝ ∞ ξ_η (l : StrongDual ℝ EM) :=
      hξ_η_cd.contDiffAt (V_η.isOpen.mem_nhds l.2)
    have hξ_at : MDiffAt ξ (η_diff.symm l : M) :=
      ((hξ_cd_U _ (η_diff.symm l).2).contMDiffAt
        (U.isOpen.mem_nhds (η_diff.symm l).2)).mdifferentiableAt (by simp)
    have hinv_md : MDifferentiableAt 𝓘(ℝ, StrongDual ℝ EM) I
        (fun q : V_η ↦ (η_diff.symm q : M)) l :=
      (hinvη_cd l).mdifferentiableAt (by simp)
    have h1 : fderiv ℝ ξ_η (l : StrongDual ℝ EM) α =
        mvfderiv 𝓘(ℝ, StrongDual ℝ EM) (ξ_η ∘ (Subtype.val : V_η → StrongDual ℝ EM)) l α₀ := by
      rw [mvfderiv_comp_apply l ((hξ_η_at.differentiableAt (by simp)).mdifferentiableAt)
          (contMDiff_subtype_val.mdifferentiableAt one_ne_zero),
        TauCeti.mvfderiv_eq_fderiv_apply, TauCeti.Manifold.mfderiv_subtype_val,
        ContinuousLinearEquiv.coe_coe]
      exact congrArg (fderiv ℝ ξ_η (l : StrongDual ℝ EM))
        (ContinuousLinearEquiv.apply_symm_apply _
          (α : TangentSpace 𝓘(ℝ, StrongDual ℝ EM) (l : StrongDual ℝ EM))).symm
    have hcmp : (ξ_η ∘ (Subtype.val : V_η → StrongDual ℝ EM)) =
        ξ ∘ fun q : V_η ↦ (η_diff.symm q : M) := funext hξ_η_eq
    rw [h1, hcmp, mvfderiv_comp_apply l hξ_at hinv_md α₀]
  have hhess_ψ_ξ (u : EM) (hu : u ∈ V_ξ) :
      fderiv ℝ (fderiv ℝ ψ_ξ) u = fderiv ℝ η_ξ u :=
    Filter.EventuallyEq.fderiv_eq <| by
      filter_upwards [V_ξ.isOpen.mem_nhds hu] with q hq
      exact hψ_ξ_d q hq
  have hg_ψ_ξ (x : M) (hx : x ∈ U) (u v : TangentSpace I x) :
      g.inner x u v =
        fderiv ℝ (fderiv ℝ ψ_ξ) (ξ x) (mvfderiv I ξ x u) (mvfderiv I ξ x v) := by
    let xU : U := ⟨x, hx⟩
    have hmem : ξ x ∈ V_ξ := by rw [← hξ_diff' xU]; exact (ξ_diff xU).2
    let ux : V_ξ := ⟨ξ x, hmem⟩
    have hux : ux = ξ_diff xU := Subtype.ext (hξ_diff' xU).symm
    rw [hhess_ψ_ξ _ hmem]
    have hη_eq : fderiv ℝ η_ξ (ξ x) (mvfderiv I ξ x u) = mvfderiv I η x u := by
      have hder := hη_ξ_deriv ux (mvfderiv I ξ x u)
      rw [hux, hξ_diff' xU] at hder
      have hdep {y : M} (hy : y = x) (w : TangentSpace I y) (hw : HEq w u) :
          mvfderiv I η y w = mvfderiv I η x u := by
        subst hy; rw [eq_of_heq hw]
      exact hder.trans <|
        hdep (congrArg Subtype.val (ξ_diff.symm_apply_apply xU)) _ (heq_of_eq (h_invξ_ξ xU u))
    rw [hη_eq, ← hg_dξdη _ (hU_U₄ hx) v u, g.symm]
  have hg_ψDual_η (x : M) (hx : x ∈ U) (u v : TangentSpace I x) :
      g.inner x u v =
        fderiv ℝ (fderiv ℝ ψDual_η) (η x)
          (mvfderiv I η x u) (mvfderiv I η x v) := by
    let xU : U := ⟨x, hx⟩
    have hmem : η x ∈ V_η := by rw [← hη_diff' xU]; exact (η_diff xU).2
    let lx : V_η := ⟨η x, hmem⟩
    have hlx : lx = η_diff xU := Subtype.ext (hη_diff' xU).symm
    have hfd_eq : fderiv ℝ (fderiv ℝ ψDual_η) (η x) =
        ((dualEvalEquiv EM) : EM →L[ℝ] StrongDual ℝ (StrongDual ℝ EM)).comp
          (fderiv ℝ ξ_η (η x)) := by
      have hev : fderiv ℝ ψDual_η =ᶠ[𝓝 (η x)] fun q ↦ dualEvalEquiv EM (ξ_η q) := by
        filter_upwards [V_η.isOpen.mem_nhds hmem] with q hq
        ext w
        rw [dualEvalEquiv_apply]
        exact hψDual_η_d q hq w
      rw [hev.fderiv_eq]
      exact (dualEvalEquiv EM).comp_fderiv
    rw [hfd_eq, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      dualEvalEquiv_apply]
    have hξ_eq : fderiv ℝ ξ_η (η x) (mvfderiv I η x u) = mvfderiv I ξ x u := by
      have hder := hξ_η_deriv lx (mvfderiv I η x u)
      rw [hlx, hη_diff' xU] at hder
      have hdep {y : M} (hy : y = x) (w : TangentSpace I y) (hw : HEq w u) :
          mvfderiv I ξ y w = mvfderiv I ξ x u := by
        subst hy; rw [eq_of_heq hw]
      exact hder.trans <|
        hdep (congrArg Subtype.val (η_diff.symm_apply_apply xU)) _ (heq_of_eq (h_invη_η xU u))
    rw [hξ_eq, ← hg_dξdη _ (hU_U₄ hx) u v]
  refine ⟨U, ξ, η, ψ, ψDual, V_ξ, V_η, ξ_diff, η_diff, ψ_ξ, ψDual_η, η_ξ, ξ_η, hx₀_U,
    hξ_cd_U, hη_cd_U, hψ_cd, hψDual_cd, hψ_ξ_cd, hψDual_η_cd, hη_ξ_cd, hξ_η_cd,
    hξ_diff', hη_diff', hψDual_eq, hψ_ξ_eq, hη_ξ_eq, hψDual_η_eq, hξ_η_eq,
    hψ_d, hψ_ξ_d, hψDual_d, hψDual_η_d, fun x hx ↦ hg_dξdη x (hU_U₄ hx),
    fun x hx ↦ hξ_aff x (hU_U₄ hx), fun x hx ↦ hη_aff x (hU_U₄ hx),
    hψ_hess, hψDual_hess, hg_ψ_ξ, hg_ψDual_η, ?_, ?_, ?_⟩
  · intro u hu a ha
    let u₀ : V_ξ := ⟨u, hu⟩
    let x : U := ξ_diff.symm u₀
    have hu_eq : ξ (x : M) = u := by rw [← hξ_diff' x, ξ_diff.apply_symm_apply]
    let v : TangentSpace I (x : M) := Φ (x : M) a
    have hv_ne : v ≠ 0 := fun hv0 ↦ ha <| by
      rw [← hθ_Φ (x : M) (hU_U₁ x.2) a]
      change θ (x : M) v = 0
      rw [hv0, map_zero]
    have hmv : mvfderiv I ξ (x : M) v = a := by
      rw [hξ_deriv (x : M) (hU_U₂ x.2) v]; exact hθ_Φ (x : M) (hU_U₁ x.2) a
    have hpos := g.pos (x : M) v hv_ne
    rw [hg_ψ_ξ (x : M) x.2 v v, hu_eq, hmv] at hpos
    exact hpos
  · intro l hl α hα
    let l₀ : V_η := ⟨l, hl⟩
    let x : U := η_diff.symm l₀
    have hl_eq : η (x : M) = l := by rw [← hη_diff' x, η_diff.apply_symm_apply]
    let v : TangentSpace I (x : M) :=
      mfderiv 𝓘(ℝ, StrongDual ℝ EM) I (fun q : V_η ↦ (η_diff.symm q : M)) l₀
        ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, StrongDual ℝ EM)) l₀).symm α)
    have hmv : mvfderiv I η (x : M) v = α := h_invη_d l₀ α
    have hv_ne : v ≠ 0 := fun hv0 ↦ hα <| by rw [← hmv, hv0, map_zero]
    have hpos := g.pos (x : M) v hv_ne
    rw [hg_ψDual_η (x : M) x.2 v v, hl_eq, hmv] at hpos
    exact hpos
  · intro u hu
    let u₀ : V_ξ := ⟨u, hu⟩
    let x : U := ξ_diff.symm u₀
    have hl_mem : η_ξ u ∈ V_η := by rw [hη_ξ_eq u₀, ← hη_diff' x]; exact (η_diff x).2
    have hev_ηξ : (ξ_η ∘ η_ξ) =ᶠ[𝓝 u] id := by
      filter_upwards [V_ξ.isOpen.mem_nhds hu] with q hq
      let q₀ : V_ξ := ⟨q, hq⟩
      let xq : U := ξ_diff.symm q₀
      have hql : η_ξ q ∈ V_η := by rw [hη_ξ_eq q₀, ← hη_diff' xq]; exact (η_diff xq).2
      let lq : V_η := ⟨η_ξ q, hql⟩
      have hlq : η_diff.symm lq = xq := η_diff.injective <| Subtype.ext <| by
        change (η_diff (η_diff.symm lq) : StrongDual ℝ EM) = (η_diff xq : StrongDual ℝ EM)
        rw [η_diff.apply_symm_apply, hη_diff' xq, ← hη_ξ_eq q₀]
      dsimp only [Function.comp_apply, id_eq]
      rw [hξ_η_eq lq, hlq, ← hξ_diff' xq, ξ_diff.apply_symm_apply]
    have hev_ξη : (η_ξ ∘ ξ_η) =ᶠ[𝓝 (η_ξ u)] id := by
      filter_upwards [V_η.isOpen.mem_nhds hl_mem] with l hl
      let l' : V_η := ⟨l, hl⟩
      let xl : U := η_diff.symm l'
      have hlq : ξ_η l ∈ V_ξ := by rw [hξ_η_eq l', ← hξ_diff' xl]; exact (ξ_diff xl).2
      let ql : V_ξ := ⟨ξ_η l, hlq⟩
      have hql : ξ_diff.symm ql = xl := ξ_diff.injective <| Subtype.ext <| by
        change (ξ_diff (ξ_diff.symm ql) : EM) = (ξ_diff xl : EM)
        rw [ξ_diff.apply_symm_apply, hξ_diff' xl, ← hξ_η_eq l']
      dsimp only [Function.comp_apply, id_eq]
      rw [hη_ξ_eq ql, hql, ← hη_diff' xl, η_diff.apply_symm_apply]
    have h_ηξ_diff : DifferentiableAt ℝ η_ξ u :=
      (hη_ξ_cd.contDiffAt (V_ξ.isOpen.mem_nhds hu)).differentiableAt (by simp)
    have h_ξη_diff : DifferentiableAt ℝ ξ_η (η_ξ u) :=
      (hξ_η_cd.contDiffAt (V_η.isOpen.mem_nhds hl_mem)).differentiableAt (by simp)
    have hξη_u : ξ_η (η_ξ u) = u := by
      let lx : V_η := ⟨η_ξ u, hl_mem⟩
      have hlx : η_diff.symm lx = x := η_diff.injective <| Subtype.ext <| by
        change (η_diff (η_diff.symm lx) : StrongDual ℝ EM) = (η_diff x : StrongDual ℝ EM)
        rw [η_diff.apply_symm_apply, hη_diff' x, ← hη_ξ_eq u₀]
      change ξ_η (lx : StrongDual ℝ EM) = u
      rw [hξ_η_eq lx, hlx, ← hξ_diff' x, ξ_diff.apply_symm_apply]
    have h_ηξ_diff' : DifferentiableAt ℝ η_ξ (ξ_η (η_ξ u)) := by
      rwa [hξη_u]
    refine ⟨?_, ?_, ?_⟩
    · have hc := fderiv_comp (η_ξ u) h_ηξ_diff' h_ξη_diff
      rw [hξη_u] at hc
      rw [hhess_ψ_ξ u hu, ← hc]
      change fderiv ℝ (η_ξ ∘ ξ_η) (η_ξ u) = ContinuousLinearMap.id ℝ (StrongDual ℝ EM)
      rw [hev_ξη.fderiv_eq, fderiv_id]
    · rw [hhess_ψ_ξ u hu, ← fderiv_comp u h_ξη_diff h_ηξ_diff]
      change fderiv ℝ (ξ_η ∘ η_ξ) u = ContinuousLinearMap.id ℝ EM
      rw [hev_ηξ.fderiv_eq, fderiv_id]
    · intro α β
      have hev : fderiv ℝ ψDual_η =ᶠ[𝓝 (η_ξ u)] fun q ↦ dualEvalEquiv EM (ξ_η q) := by
        filter_upwards [V_η.isOpen.mem_nhds hl_mem] with q hq
        ext w
        rw [dualEvalEquiv_apply]
        exact hψDual_η_d q hq w
      rw [hev.fderiv_eq]
      change ((fderiv ℝ ((dualEvalEquiv EM) ∘ ξ_η) (η_ξ u)) α) β = _
      rw [(dualEvalEquiv EM).comp_fderiv]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dualEvalEquiv_apply]

/-- Forward local Hessian potential representation (§2.2): any flat statistical structure `(g, cov)`
is locally the covariant Hessian `g = ∇²ψ` of a smooth function `ψ`. -/
theorem exists_local_hessian_potential
    [I.Boundaryless] [T2Space M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] (hg : IsFlatStatisticalStructure g cov) (x₀ : M) :
    ∃ (U : Opens M) (ψ : M → ℝ), x₀ ∈ U ∧ ContMDiffOn I 𝓘(ℝ, ℝ) ∞ ψ U ∧
      ∀ (Y : Π y : M, TangentSpace I y) (x : M), x ∈ U → MDiffAt (T% Y) x →
        ∀ u : TangentSpace I x,
          g.inner x u (Y x) =
            mvfderiv I (fun y ↦ mvfderiv I ψ y (Y y)) x u - mvfderiv I ψ x (cov Y x u) := by
  obtain ⟨U, _, _, ψ, _, _, _, _, _, _, _, _, _, hx₀, _, _, hψ, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hhess, _, _, _, _, _, _⟩ :=
    exists_local_affine_coordinates_and_hesse_potential g cov hg x₀
  exact ⟨U, ψ, hx₀, hψ, fun Y x hx hY u ↦ hhess x hx Y hY u⟩

end HessePotentialAndLegendre

end Papers.arxiv_2103_10102
