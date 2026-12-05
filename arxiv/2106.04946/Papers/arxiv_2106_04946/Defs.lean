/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Payel Karmakar, "CR-submanifolds of Some
   Lorentzian Manifolds and K-manifolds", arXiv:2106.04946, https://arxiv.org/abs/2106.04946.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.LorentzianParacontact
public import Papers.arxiv_2106_04946.SubmanifoldDefs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Lorentzian Almost Paracontact CR-Submanifolds for `arXiv:2106.04946`

Formalizes `LorentzianCRSubmanifold` (orthogonal splitting `TM = D ⊕ D^⊥`, `ξ ∈ TM`,
`φ(D) ⊆ D`, `φ(D^⊥) ⊆ T^⊥ M`), the projections `projH`/`projV` `(1.28)` and
`tanPhi`/`normPhi`/`tanPhiN`/`normPhiN` `(1.30)`–`(1.31)`, covariant derivative decompositions
`(1.38)`–`(1.39)` and `(2.14)`, and the structural dichotomy `ξ_tan ∈ D ∨ ξ_tan ∈ D^⊥`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

section LorentzianCR

variable
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]

/-- Projection CLM onto `D₁` along `D₂` from `IsCompl D₁ D₂`. -/
@[expose] def clmProjOfIsCompl {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {D₁ D₂ : Submodule ℝ V} (h : IsCompl D₁ D₂) : V →L[ℝ] V :=
  (D₁.projection D₂ h).toContinuousLinearMap

theorem clmProjOfIsCompl_mem {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {D₁ D₂ : Submodule ℝ V} (h : IsCompl D₁ D₂) (v : V) :
    clmProjOfIsCompl h v ∈ D₁ :=
  Submodule.projection_apply_mem h v

@[simp]
theorem clmProjOfIsCompl_of_left {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {D₁ D₂ : Submodule ℝ V} (h : IsCompl D₁ D₂) {v : V} (hv : v ∈ D₁) :
    clmProjOfIsCompl h v = v :=
  Submodule.projection_apply_of_mem_left h hv

@[simp]
theorem clmProjOfIsCompl_of_right {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    {D₁ D₂ : Submodule ℝ V} (h : IsCompl D₁ D₂) {v : V} (hv : v ∈ D₂) :
    clmProjOfIsCompl h v = 0 :=
  Submodule.projection_apply_of_mem_right h hv

/-- A **CR-submanifold** of a Lorentzian almost paracontact metric manifold `(N, φ, ξ, η, g_N)`:
- `ι : (M, g_M) → (N, g_N)` is a pseudo-Riemannian isometric immersion,
- `ξ` is tangent to `M` everywhere (`ξ_{ι x} ∈ range(dι_x)`),
- `TM` splits orthogonally into smooth complementary distributions `D` (`horiz`) and
  `D^⊥` (`vert`),
- `φ(dι_x(D_x)) ⊆ dι_x(D_x)` (`horiz` is `φ`-invariant),
- `φ(dι_x(D^⊥_x)) ⊆ T^⊥_x M` (`vert` is anti-invariant / totally real). -/
structure LorentzianCRSubmanifold
    (S : LorentzianAlmostParacontactMetricStructure I_N N)
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)) (ι : M → N) where
  isImmersion : IsPseudoRiemannianImmersion g_M S.metric ι
  ξ_mem_range : ∀ x : M, S.ξ (ι x) ∈ LinearMap.range (mfderiv I_M I_N ι x).toLinearMap
  /-- The `φ`-invariant horizontal distribution `D_x ⊆ T_x M`. -/
  horiz : ∀ x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The anti-invariant vertical distribution `D^⊥_x ⊆ T_x M`. -/
  vert : ∀ x : M, Submodule ℝ (TangentSpace I_M x)
  isCompl : ∀ x : M, IsCompl (horiz x) (vert x)
  orthogonal : ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ horiz x → v ∈ vert x → g_M x u v = 0
  contMDiff_projH : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
    (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) x
      (clmProjOfIsCompl (isCompl x)))
  φ_horiz : ∀ (x : M) {u : TangentSpace I_M x}, u ∈ horiz x →
    ∃ v ∈ horiz x, mfderiv I_M I_N ι x v = S.φ (ι x) (mfderiv I_M I_N ι x u)
  φ_vert : ∀ (x : M) {u : TangentSpace I_M x}, u ∈ vert x →
    S.φ (ι x) (mfderiv I_M I_N ι x u) ∈ normalSpace (I_M := I_M) S.metric ι x

namespace LorentzianCRSubmanifold

variable {S : LorentzianAlmostParacontactMetricStructure I_N N}
  {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)} {ι : M → N}
  (C : LorentzianCRSubmanifold S g_M ι)

/-- The tangential characteristic vector field `ξ_tan` on `M` with `dι_x(ξ_tan x) = S.ξ (ι x)`. -/
@[expose] def ξ_tan (x : M) : TangentSpace I_M x :=
  tangentRetract g_M S.metric (immersionMap C.isImmersion) x
    (S.ξ (immersionMap C.isImmersion x))

@[simp]
theorem mfderiv_ξ_tan (x : M) : mfderiv I_M I_N ι x (C.ξ_tan x) = S.ξ (ι x) := by
  rw [ξ_tan, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def]
  exact tangentProj_apply_of_mem_range C.isImmersion (C.ξ_mem_range x)

@[simp]
theorem metric_ξ_tan_ξ_tan (x : M) : g_M x (C.ξ_tan x) (C.ξ_tan x) = -1 := by
  rw [← C.isImmersion.apply_mfderiv, C.mfderiv_ξ_tan, S.metric_ξ_ξ]

@[simp]
theorem ξ_tan_ne_zero (x : M) : C.ξ_tan x ≠ 0 := by
  intro h
  have hm := C.metric_ξ_tan_ξ_tan x
  rw [h, map_zero] at hm
  norm_num at hm

theorem contMDiff_ξ_tan : CMDiff ∞ (T% C.ξ_tan) := by
  let ιc := immersionMap C.isImmersion
  have hs : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (S.ξ (ιc x))) := fun x ↦
    ((Bundle.Pullback.contMDiffAt_iff ιc (ιc.contMDiff x)).2
      ⟨contMDiffAt_id, (S.contMDiff_ξ (ιc x)).comp x (ιc.contMDiff x)⟩)
  exact contMDiffOn_univ.mp
    (contMDiffOn_tangentRetract_apply g_M S.metric ιc isOpen_univ hs.contMDiffOn)

theorem mdifferentiableAt_ξ_tan (x : M) : MDiffAt (T% C.ξ_tan) x :=
  (C.contMDiff_ξ_tan x).mdifferentiableAt (by simp)

/-- The tangential dual `1`-form `η_tan x u = g_M x (ξ_tan x) u = S.η (ι x) (dι_x u)`. -/
@[expose] def η_tan (x : M) (u : TangentSpace I_M x) : ℝ := g_M x (C.ξ_tan x) u

@[simp]
theorem η_tan_eq_η (x : M) (u : TangentSpace I_M x) :
    C.η_tan x u = S.η (ι x) (mfderiv I_M I_N ι x u) := by
  rw [η_tan, ← C.isImmersion.apply_mfderiv, C.mfderiv_ξ_tan, S.metric_ξ_left]

theorem η_tan_ξ_tan (x : M) : C.η_tan x (C.ξ_tan x) = -1 := by
  rw [η_tan_eq_η, mfderiv_ξ_tan, S.η_ξ]

/-- Orthogonal projection onto `horiz x` along `vert x` (`P` in `(1.28)`). -/
@[expose] def projH (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  clmProjOfIsCompl (C.isCompl x)

/-- Orthogonal projection onto `vert x` along `horiz x` (`Q` in `(1.28)`). -/
@[expose] def projV (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  ContinuousLinearMap.id ℝ (TangentSpace I_M x) - C.projH x

theorem projH_mem (x : M) (u : TangentSpace I_M x) : C.projH x u ∈ C.horiz x :=
  clmProjOfIsCompl_mem (C.isCompl x) u

theorem projV_mem (x : M) (u : TangentSpace I_M x) : C.projV x u ∈ C.vert x := by
  have hsum := Submodule.projection_add_projection_eq_self (C.isCompl x) u
  have hsub : C.projV x u = (C.vert x).projection (C.horiz x) (C.isCompl x).symm u := by
    rw [projV, sub_apply, ContinuousLinearMap.id_apply, projH]
    exact (eq_sub_of_add_eq' hsum).symm
  rw [hsub]
  exact Submodule.projection_apply_mem (C.isCompl x).symm u

@[simp]
theorem projH_add_projV (x : M) (u : TangentSpace I_M x) : C.projH x u + C.projV x u = u := by
  simp [projV]

@[simp]
theorem projH_of_mem {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.projH x u = u := clmProjOfIsCompl_of_left (C.isCompl x) hu

@[simp]
theorem projH_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.projH x u = 0 := clmProjOfIsCompl_of_right (C.isCompl x) hu

@[simp]
theorem projV_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.projV x u = u := by simp [projV, hu]

@[simp]
theorem projV_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.projV x u = 0 := by simp [projV, hu]

@[simp]
theorem projH_idem (x : M) (u : TangentSpace I_M x) : C.projH x (C.projH x u) = C.projH x u :=
  C.projH_of_mem (C.projH_mem x u)

@[simp]
theorem projV_idem (x : M) (u : TangentSpace I_M x) : C.projV x (C.projV x u) = C.projV x u :=
  C.projV_of_mem_vert (C.projV_mem x u)

@[simp]
theorem projH_projV (x : M) (u : TangentSpace I_M x) : C.projH x (C.projV x u) = 0 :=
  C.projH_of_mem_vert (C.projV_mem x u)

@[simp]
theorem projV_projH (x : M) (u : TangentSpace I_M x) : C.projV x (C.projH x u) = 0 :=
  C.projV_of_mem_horiz (C.projH_mem x u)

theorem metric_projH_projV (x : M) (u v : TangentSpace I_M x) :
    g_M x (C.projH x u) (C.projV x v) = 0 :=
  C.orthogonal x (C.projH_mem x u) (C.projV_mem x v)

theorem nondegenerate_horiz (x : M) :
    ((g_M x).toBilinForm.restrict (C.horiz x)).Nondegenerate := by
  refine ⟨fun ⟨u, hu⟩ h ↦ Subtype.ext ?_, fun ⟨v, hv⟩ h ↦ Subtype.ext ?_⟩
  · refine (g_M.nondegenerate x).1 u fun w ↦ ?_
    rw [← C.projH_add_projV x w, map_add]
    have h1 : g_M x u (C.projH x w) = 0 := h ⟨C.projH x w, C.projH_mem x w⟩
    have h2 : g_M x u (C.projV x w) = 0 := C.orthogonal x hu (C.projV_mem x w)
    change g_M x u (C.projH x w) + g_M x u (C.projV x w) = 0; rw [h1, h2, add_zero]
  · refine (g_M.nondegenerate x).2 v fun w ↦ ?_
    rw [← C.projH_add_projV x w, map_add, LinearMap.add_apply]
    have h1 : g_M x (C.projH x w) v = 0 := h ⟨C.projH x w, C.projH_mem x w⟩
    have h2 : g_M x (C.projV x w) v = 0 := by
      rw [g_M.apply_comm]; exact C.orthogonal x hv (C.projV_mem x w)
    change g_M x (C.projH x w) v + g_M x (C.projV x w) v = 0; rw [h1, h2, add_zero]

theorem nondegenerate_vert (x : M) :
    ((g_M x).toBilinForm.restrict (C.vert x)).Nondegenerate := by
  refine ⟨fun ⟨u, hu⟩ h ↦ Subtype.ext ?_, fun ⟨v, hv⟩ h ↦ Subtype.ext ?_⟩
  · refine (g_M.nondegenerate x).1 u fun w ↦ ?_
    rw [← C.projH_add_projV x w, map_add]
    have h1 : g_M x u (C.projH x w) = 0 := by
      rw [g_M.apply_comm]; exact C.orthogonal x (C.projH_mem x w) hu
    have h2 : g_M x u (C.projV x w) = 0 := h ⟨C.projV x w, C.projV_mem x w⟩
    change g_M x u (C.projH x w) + g_M x u (C.projV x w) = 0; rw [h1, h2, add_zero]
  · refine (g_M.nondegenerate x).2 v fun w ↦ ?_
    rw [← C.projH_add_projV x w, map_add, LinearMap.add_apply]
    have h1 : g_M x (C.projH x w) v = 0 := C.orthogonal x (C.projH_mem x w) hv
    have h2 : g_M x (C.projV x w) v = 0 := h ⟨C.projV x w, C.projV_mem x w⟩
    change g_M x (C.projH x w) v + g_M x (C.projV x w) v = 0; rw [h1, h2, add_zero]

theorem mem_horiz_iff_forall_vert {x : M} (u : TangentSpace I_M x) :
    u ∈ C.horiz x ↔ ∀ v ∈ C.vert x, g_M x u v = 0 := by
  refine ⟨fun hu _ hv ↦ C.orthogonal x hu hv, fun h ↦ ?_⟩
  have hzero : C.projV x u = 0 := congrArg Subtype.val
    ((C.nondegenerate_vert x).1 ⟨C.projV x u, C.projV_mem x u⟩ fun ⟨v, hv⟩ ↦ by
      have hu0 : g_M x (C.projH x u) v = 0 := C.orthogonal x (C.projH_mem x u) hv
      have huv : g_M x u v = 0 := h v hv
      change g_M x (u - C.projH x u) v = 0
      rw [map_sub, sub_apply, huv, hu0, sub_zero])
  rw [← C.projH_add_projV x u, hzero, add_zero]; exact C.projH_mem x u

theorem mem_vert_iff_forall_horiz {x : M} (v : TangentSpace I_M x) :
    v ∈ C.vert x ↔ ∀ u ∈ C.horiz x, g_M x u v = 0 := by
  refine ⟨fun hv _ hu ↦ C.orthogonal x hu hv, fun h ↦ ?_⟩
  have hzero : C.projH x v = 0 := congrArg Subtype.val
    ((C.nondegenerate_horiz x).2 ⟨C.projH x v, C.projH_mem x v⟩ fun ⟨u, hu⟩ ↦ by
      have hv0 : g_M x u (C.projV x v) = 0 := C.orthogonal x hu (C.projV_mem x v)
      have huv : g_M x u v = 0 := h u hu
      have hsub : C.projH x v = v - C.projV x v := eq_sub_of_add_eq (C.projH_add_projV x v)
      change g_M x u (C.projH x v) = 0
      rw [hsub, map_sub, huv, hv0, sub_zero])
  rw [← C.projH_add_projV x v, hzero, zero_add]; exact C.projV_mem x v

theorem exists_contMDiffOn_horiz {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.horiz x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Π y : M, TangentSpace I_M y,
      CMDiff[U] ∞ (T% V) ∧ (∀ y ∈ U, V y ∈ C.horiz y) ∧ V x = v :=
  exists_contMDiffOn_section_of_proj C.projH C.contMDiff_projH C.projH_mem
    (fun _ _ h ↦ C.projH_of_mem h) hv

theorem exists_contMDiffOn_vert {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Π y : M, TangentSpace I_M y,
      CMDiff[U] ∞ (T% V) ∧ (∀ y ∈ U, V y ∈ C.vert y) ∧ V x = v := by
  let e := trivializationAt E_M (TangentSpace I_M) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b := Module.finBasis ℝ E_M
  let v₀ : E_M := e.continuousLinearMapAt ℝ x v
  let V₀ : Π y : M, TangentSpace I_M y := fun y ↦ ∑ i, b.repr v₀ i • e.localFrame b i y
  have hV₀ : CMDiff[e.baseSet] ∞ (T% V₀) := ContMDiffOn.sum_section fun i _ ↦
    contMDiffOn_const.smul_section (e.contMDiffOn_localFrame_baseSet ∞ b i)
  let V : Π y : M, TangentSpace I_M y := fun y ↦ C.projV y (V₀ y)
  have hVeq : V = V₀ - fun y ↦ C.projH y (V₀ y) := funext fun _ ↦ rfl
  refine ⟨e.baseSet, e.open_baseSet, hx, V, ?_, fun y _ ↦ C.projV_mem y (V₀ y), ?_⟩
  · rw [hVeq]
    exact hV₀.sub_section (C.contMDiff_projH.contMDiffOn.clm_bundle_apply hV₀)
  · have hV₀x : V₀ x = v := by
      simp only [V₀, v₀]
      exact (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx v).symm
    dsimp only [V]
    rw [hV₀x]
    exact C.projV_of_mem_vert hv

/-- Tangential component `P_φ u = tanRetract(φ(dι_x u))` of `φ(dι_x u)` (`(1.30)`). -/
@[expose] def tanPhi (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  (tangentRetract g_M S.metric (immersionMap C.isImmersion) x).comp
    ((S.φCLM (immersionMap C.isImmersion x)).comp (mfderiv I_M I_N ι x))

/-- Normal component `Q_φ u = normalProj(φ(dι_x u))` of `φ(dι_x u)` (`(1.30)`). -/
@[expose] def normPhi (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_N (ι x) :=
  (normalProj g_M S.metric (immersionMap C.isImmersion) x).comp
    ((S.φCLM (immersionMap C.isImmersion x)).comp (mfderiv I_M I_N ι x))

/-- Tangential component `B N = tanRetract(φ N)` of `φ N` (`(1.31)`). -/
@[expose] def tanPhiN (x : M) : TangentSpace I_N (ι x) →L[ℝ] TangentSpace I_M x :=
  (tangentRetract g_M S.metric (immersionMap C.isImmersion) x).comp
    (S.φCLM (immersionMap C.isImmersion x))

/-- Normal component `C N = normalProj(φ N)` of `φ N` (`(1.31)`). -/
@[expose] def normPhiN (x : M) : TangentSpace I_N (ι x) →L[ℝ] TangentSpace I_N (ι x) :=
  (normalProj g_M S.metric (immersionMap C.isImmersion) x).comp
    (S.φCLM (immersionMap C.isImmersion x))

@[simp]
theorem mfderiv_tanPhi_add_normPhi (x : M) (u : TangentSpace I_M x) :
    mfderiv I_M I_N ι x (C.tanPhi x u) + C.normPhi x u = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  rw [tanPhi, normPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def, S.φCLM_apply]
  exact tangentProj_add_normalProj x (S.φ (ι x) (mfderiv I_M I_N ι x u))

@[simp]
theorem mfderiv_tanPhiN_add_normPhiN (x : M) (Nvec : TangentSpace I_N (ι x)) :
    mfderiv I_M I_N ι x (C.tanPhiN x Nvec) + C.normPhiN x Nvec = S.φ (ι x) Nvec := by
  rw [tanPhiN, normPhiN, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def, S.φCLM_apply]
  exact tangentProj_add_normalProj x (S.φ (ι x) Nvec)

theorem tanPhi_mem_horiz (x : M) (u : TangentSpace I_M x) : C.tanPhi x u ∈ C.horiz x := by
  rw [← C.projH_add_projV x u, map_add]
  obtain ⟨v, hv, hfv⟩ := C.φ_horiz x (C.projH_mem x u)
  have h1 : C.tanPhi x (C.projH x u) = v := by
    rw [tanPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply,
      ← hfv, tangentRetract_mfderiv C.isImmersion]
  have h2 : C.tanPhi x (C.projV x u) = 0 := by
    rw [tanPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply]
    exact tangentRetract_apply_of_mem_normalSpace g_M x (C.φ_vert x (C.projV_mem x u))
  rw [h1, h2, add_zero]; exact hv

@[simp]
theorem mfderiv_tanPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    mfderiv I_M I_N ι x (C.tanPhi x u) = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  obtain ⟨v, _, hfv⟩ := C.φ_horiz x hu
  rw [tanPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def,
    S.φCLM_apply, ← hfv, tangentProj_apply_mfderiv C.isImmersion]

@[simp]
theorem normPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.normPhi x u = 0 := by
  obtain ⟨v, _, hfv⟩ := C.φ_horiz x hu
  rw [normPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply,
    ← hfv, normalProj_apply_mfderiv C.isImmersion]

@[simp]
theorem tanPhi_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.tanPhi x u = 0 := by
  rw [tanPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply]
  exact tangentRetract_apply_of_mem_normalSpace g_M x (C.φ_vert x hu)

@[simp]
theorem normPhi_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.normPhi x u = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  rw [normPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S.φCLM_apply]
  exact normalProj_apply_of_mem_normalSpace g_M x (C.φ_vert x hu)

theorem normPhi_mem_normalSpace (x : M) (u : TangentSpace I_M x) :
    C.normPhi x u ∈ normalSpace (I_M := I_M) S.metric ι x :=
  normalProj_mem_normalSpace C.isImmersion x _

theorem normPhiN_mem_normalSpace (x : M) (Nvec : TangentSpace I_N (ι x)) :
    C.normPhiN x Nvec ∈ normalSpace (I_M := I_M) S.metric ι x :=
  normalProj_mem_normalSpace C.isImmersion x _

theorem tanPhiN_mem_vert {x : M} {Nvec : TangentSpace I_N (ι x)}
    (hN : Nvec ∈ normalSpace (I_M := I_M) S.metric ι x) :
    C.tanPhiN x Nvec ∈ C.vert x := by
  rw [C.mem_vert_iff_forall_horiz]
  intro u hu
  rw [tanPhiN, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, S.φCLM_apply, apply_tangentRetract_right,
    S.metric_φ_right, ← C.mfderiv_tanPhi_of_mem_horiz hu]
  exact (mem_normalSpace_iff S.metric ι x Nvec).mp hN (C.tanPhi x u)

theorem metric_tanPhi_left (x : M) (u v : TangentSpace I_M x) :
    g_M x (C.tanPhi x u) v = g_M x u (C.tanPhi x v) := by
  simp only [tanPhi, ContinuousLinearMap.comp_apply, S.φCLM_apply]
  have hι : (immersionMap C.isImmersion : M → N) = ι := rfl
  rw [hι, apply_tangentRetract, apply_tangentRetract_right, S.metric_φ_right]

/-- Structural dichotomy: in any Lorentzian almost paracontact CR-submanifold,
`ξ_tan x ∈ D_x` or `ξ_tan x ∈ D^⊥_x` at every point `x : M`. -/
theorem ξ_tan_mem_horiz_or_vert (x : M) : C.ξ_tan x ∈ C.horiz x ∨ C.ξ_tan x ∈ C.vert x := by
  have hsum := C.projH_add_projV x (C.ξ_tan x)
  have hφ0 : S.φ (ι x) (mfderiv I_M I_N ι x (C.ξ_tan x)) = 0 := by
    rw [C.mfderiv_ξ_tan, S.φ_ξ]
  have hsplit : mfderiv I_M I_N ι x (C.tanPhi x (C.projH x (C.ξ_tan x))) +
      C.normPhi x (C.projV x (C.ξ_tan x)) = 0 := by
    rw [C.mfderiv_tanPhi_of_mem_horiz (C.projH_mem x _),
      C.normPhi_of_mem_vert (C.projV_mem x _), ← map_add, ← map_add, hsum, hφ0]
  have hnorm0 : C.normPhi x (C.projV x (C.ξ_tan x)) = 0 := by
    have hp := congrArg (normalProj g_M S.metric ι x) hsplit
    rw [map_add, map_zero, normalProj_apply_mfderiv C.isImmersion, zero_add,
      normalProj_apply_of_mem_normalSpace g_M x (C.normPhi_mem_normalSpace x _)] at hp
    exact hp
  rw [C.normPhi_of_mem_vert (C.projV_mem x _)] at hnorm0
  have hφ2 := congrArg (S.φ (ι x)) hnorm0
  rw [S.φ_apply_φ, map_zero, ← C.η_tan_eq_η, ← C.mfderiv_ξ_tan, ← map_smul, ← map_add] at hφ2
  have hv_span : C.projV x (C.ξ_tan x) =
      -(C.η_tan x (C.projV x (C.ξ_tan x))) • C.ξ_tan x := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left
      (C.isImmersion.mfderiv_injective x (hφ2.trans (map_zero _).symm))
  set c : ℝ := -(C.η_tan x (C.projV x (C.ξ_tan x)))
  have hh_span : C.projH x (C.ξ_tan x) = (1 - c) • C.ξ_tan x := by
    rw [sub_smul, one_smul]; exact eq_sub_of_add_eq (hv_span ▸ hsum)
  have horth := C.orthogonal x (C.projH_mem x (C.ξ_tan x)) (C.projV_mem x (C.ξ_tan x))
  simp only [hh_span, hv_span, map_smul, smul_apply, smul_eq_mul,
    C.metric_ξ_tan_ξ_tan] at horth
  have hmul : (1 - c) * c = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hc1 | hc0
  · right; have hc : c = 1 := by linarith
    rw [hc, one_smul] at hv_span; rw [← hv_span]; exact C.projV_mem x _
  · left; have h1c : 1 - c = 1 := by linarith
    rw [h1c, one_smul] at hh_span; rw [← hh_span]; exact C.projH_mem x _

private lemma ambientTangentInsts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] :
    IsManifold I (∞ + 1) X ∧
      ContMDiffVectorBundle ∞ E (TangentSpace I : X → Type _) I ∧
      ContMDiffVectorBundle 1 E (TangentSpace I : X → Type _) I := by
  have : IsManifold I (∞ + 1) X := by simpa using ‹IsManifold I ∞ X›
  have : ContMDiffVectorBundle ∞ E (TangentSpace I : X → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  exact ⟨‹_›, ‹_›, ContMDiffVectorBundle.of_le (n := ∞) (by simp)⟩

/-- Differentiability of `y ↦ φ(dι_y (Y y))` in `(immersionMap C.isImmersion) *ᵖ TN`. -/
theorem mdifferentiableAt_φ_mfderiv_pullback {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    PullbackMDiffAt C.isImmersion (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x := by
  obtain ⟨_, _, _⟩ := ambientTangentInsts I_N N
  have : ContMDiffVectorBundle ∞ E_N
      ((immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M
      (immersionMap C.isImmersion)
  have hY' := mdifferentiableAt_mfderiv_pullback C.isImmersion hY
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  let b_N := Module.finBasis ℝ E_N
  have hxN : ι x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b_N.coord i (e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y (Y y)))
  have hc (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (c i) x := by
    have hclm : MDiffAt
        (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y (Y y))) x := by
      let s : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) y := fun y ↦ mfderiv I_M I_N ι y (Y y)
      refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) (s := s)).mp hY').congr_of_eventuallyEq ?_
      filter_upwards [C.isImmersion.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e_N.open_baseSet.mem_nhds hxN)] with y hy
      exact e_N.continuousLinearMapAt_apply_of_mem ℝ hy (s y : TangentSpace I_N (ι y))
    exact (LinearMap.toContinuousLinearMap (b_N.coord i)).mdifferentiableAt.comp x hclm
  have hfrN (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (e_N.localFrame b_N i)) (ι x) :=
    ((e_N.contMDiffOn_localFrame_baseSet 1 b_N i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e_N.open_baseSet.mem_nhds hxN)
  have hfrN_φ (i : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (T% fun z ↦ S.φ z (e_N.localFrame b_N i z)) (ι x) :=
    S.mdifferentiableAt_φ_apply (hfrN i)
  let frφ : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ S.φ (ι y) (e_N.localFrame b_N i (ι y))
  have hfrM_φ (i : Fin (Module.finrank ℝ E_N)) : PullbackMDiffAt C.isImmersion (frφ i) x := by
    let frφ' : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ frφ i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (frφ' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := frφ')]
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := fun z ↦ S.φ z (e_N.localFrame b_N i z))).mp (hfrN_φ i)).comp x
      (C.isImmersion.mdifferentiableAt x)
  have hevφ : ∀ᶠ y in 𝓝 x,
      S.φ (ι y) (mfderiv I_M I_N ι y (Y y)) = ∑ i, c i y • frφ i y := by
    filter_upwards [C.isImmersion.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e_N.open_baseSet.mem_nhds hxN)] with y hy
    have hs := b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hy
      (mfderiv I_M I_N ι y (Y y))
    conv_lhs => rw [hs]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]; rfl
  have hsum : PullbackMDiffAt C.isImmersion (fun y ↦ ∑ i, c i y • frφ i y) x :=
    MDifferentiableAt.sum_section (I := I_M) (F := E_N)
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
      fun i _ ↦ (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM_φ i)
  exact hsum.congr_of_eventuallyEq (hevφ.mono fun y hy ↦ congrArg (TotalSpace.mk' E_N y) hy)

theorem mdifferentiableAt_tanPhi_apply {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% fun y ↦ C.tanPhi y (Y y)) x :=
  mdifferentiableAt_tangentRetract_apply C.isImmersion
    (C.mdifferentiableAt_φ_mfderiv_pullback hY)

theorem mdifferentiableAt_normPhi_apply {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    PullbackMDiffAt C.isImmersion (fun y ↦ C.normPhi y (Y y)) x := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N
      ((immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M
      (immersionMap C.isImmersion)
  have h1 := C.mdifferentiableAt_φ_mfderiv_pullback hY
  have h2 := mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_tanPhi_apply hY)
  refine (mdifferentiableAt_sub_section h1 h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' E_N
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)
      (sub_eq_of_eq_add' (C.mfderiv_tanPhi_add_normPhi y (Y y)).symm).symm)

/-- Covariant derivative `(∇̄_X P) Y = ∇_X (P Y) - P (∇_X Y)` (`(1.38)`). -/
@[expose] def covDerivTanPhi (Y : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_M x :=
  g_M.leviCivitaConnection (fun y ↦ C.tanPhi y (Y y)) x u -
    C.tanPhi x (g_M.leviCivitaConnection Y x u)

/-- Covariant derivative `(∇̄_X Q) Y = ∇^⊥_X (Q Y) - Q (∇_X Y)` (`(1.39)`). -/
@[expose] def covDerivNormPhi (Y : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_N (ι x) :=
  normalCov C.isImmersion (fun y ↦ C.normPhi y (Y y)) x u -
    C.normPhi x (g_M.leviCivitaConnection Y x u)

/-- Local-frame expansion relating `ambientCov (φ(dι Y)) - φ(ambientCov (dι Y))` to
`S.covDerivPhi` on smooth ambient local frames without `[T2Space N]`. -/
theorem ambientCov_φ_sub_eq_sum_covDerivPhi
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
    let b_N := Module.finBasis ℝ E_N
    let s : Π y : M, TangentSpace I_N (ι y) := fun y ↦ mfderiv I_M I_N ι y (Y y)
    ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x u -
      S.φ (ι x) (ambientCov C.isImmersion s x u) =
        ∑ i, b_N.coord i (e_N.continuousLinearMapAt ℝ (ι x) (s x)) •
          S.covDerivPhi (e_N.localFrame b_N i) (ι x) (mfderiv I_M I_N ι x u) := by
  obtain ⟨_, _, _⟩ := ambientTangentInsts I_N N
  intro e_N b_N s
  have hx : ι x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ι x)
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b_N.coord i (e_N.continuousLinearMapAt ℝ (ι y) (s y))
  have hsY : PullbackMDiffAt C.isImmersion s x :=
    mdifferentiableAt_mfderiv_pullback C.isImmersion hY
  have hc (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (s y)) x := by
      let s' : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) y := fun y ↦ s y
      refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (s := s')).mp hsY).congr_of_eventuallyEq ?_
      filter_upwards [C.isImmersion.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e_N.open_baseSet.mem_nhds hx)] with y hy
      exact e_N.continuousLinearMapAt_apply_of_mem ℝ hy (s y)
    exact (LinearMap.toContinuousLinearMap (b_N.coord i)).mdifferentiableAt.comp x hclm
  have hfrN (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (e_N.localFrame b_N i)) (ι x) :=
    ((e_N.contMDiffOn_localFrame_baseSet 1 b_N i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e_N.open_baseSet.mem_nhds hx)
  have hfrN_φ (i : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (T% fun z ↦ S.φ z (e_N.localFrame b_N i z)) (ι x) :=
    S.mdifferentiableAt_φ_apply (hfrN i)
  let fr : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ e_N.localFrame b_N i (ι y)
  let frφ : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ S.φ (ι y) (e_N.localFrame b_N i (ι y))
  have hfrM (i) : PullbackMDiffAt C.isImmersion (fr i) x := by
    let fr' : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ fr i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (fr' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := fr')]
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := e_N.localFrame b_N i)).mp (hfrN i)).comp x (C.isImmersion.mdifferentiableAt x)
  have hfrM_φ (i) : PullbackMDiffAt C.isImmersion (frφ i) x := by
    let frφ' : Π y : M, ((immersionMap C.isImmersion : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ frφ i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (frφ' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := frφ')]
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := fun z ↦ S.φ z (e_N.localFrame b_N i z))).mp (hfrN_φ i)).comp x
      (C.isImmersion.mdifferentiableAt x)
  have hev : ∀ᶠ y in 𝓝 x, s y = ∑ i, c i y • fr i y := by
    filter_upwards [C.isImmersion.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e_N.open_baseSet.mem_nhds hx)] with y hy
    exact b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hy (s y)
  have hevφ : ∀ᶠ y in 𝓝 x, S.φ (ι y) (s y) = ∑ i, c i y • frφ i y := by
    filter_upwards [hev] with y hy
    rw [hy, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
  have hcov_s : ambientCov C.isImmersion s x u =
      ∑ i, (c i x • ambientCov C.isImmersion (fr i) x u +
        mvfderiv I_M (c i) x u • fr i x) := by
    have hterm (i) : PullbackMDiffAt C.isImmersion (fun y ↦ c i y • fr i y) x :=
      (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM i)
    have hsum : PullbackMDiffAt C.isImmersion (fun y ↦ ∑ i, c i y • fr i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm i
    rw [ambientCov_congr_of_eventuallyEq C.isImmersion hsY hsum hev,
      ambientCov_sum C.isImmersion (fun i _ ↦ hterm i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section C.isImmersion (hc i) (hfrM i),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hcov_sφ : ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (s y)) x u =
      ∑ i, (c i x • ambientCov C.isImmersion (frφ i) x u +
        mvfderiv I_M (c i) x u • frφ i x) := by
    have hterm (i) : PullbackMDiffAt C.isImmersion (fun y ↦ c i y • frφ i y) x :=
      (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM_φ i)
    have hsum : PullbackMDiffAt C.isImmersion (fun y ↦ ∑ i, c i y • frφ i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap C.isImmersion : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm i
    rw [ambientCov_congr_of_eventuallyEq C.isImmersion
        (C.mdifferentiableAt_φ_mfderiv_pullback hY) hsum hevφ,
      ambientCov_sum C.isImmersion (fun i _ ↦ hterm i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section C.isImmersion (hc i) (hfrM_φ i),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hcov_sφ, hcov_s, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, show S.φ (ι x) (fr i x) = frφ i x from rfl,
    add_sub_add_right_eq_sub, ← smul_sub, S.covDerivPhi_def, S.cov_def]
  congr 1
  have h1 := ambientCov_comp_apply C.isImmersion (hfrN_φ i) u
  have h2 := ambientCov_comp_apply C.isImmersion (hfrN i) u
  rw [h1, h2]

/-- Decomposition `(2.14)`: Gauss/Weingarten decomposition of `(∇̄_u φ)(dι Y)`. -/
theorem ambientCov_φ_sub_eq_decomp
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
      S.φ (ι x) (ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u) =
      mfderiv I_M I_N ι x (C.covDerivTanPhi Y x u -
          shapeOp C.isImmersion x (C.normPhi x (Y x)) u -
          C.tanPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x))) +
        (C.covDerivNormPhi Y x u +
          sff g_M S.metric ι C.isImmersion x u (C.tanPhi x (Y x)) -
          C.normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x))) := by
  have h1 := mdifferentiableAt_mfderiv_pullback C.isImmersion (C.mdifferentiableAt_tanPhi_apply hY)
  have h2 := C.mdifferentiableAt_normPhi_apply hY
  have h12 : PullbackMDiffAt C.isImmersion
      (fun y ↦ mfderiv I_M I_N ι y (C.tanPhi y (Y y)) + C.normPhi y (Y y)) x :=
    mdifferentiableAt_add_section h1 h2
  have hcongr := ambientCov_congr_of_eventuallyEq C.isImmersion
    (C.mdifferentiableAt_φ_mfderiv_pullback hY) h12
    (Filter.Eventually.of_forall fun y ↦ (C.mfderiv_tanPhi_add_normPhi y (Y y)).symm)
  have hadd := ambientCov_add C.isImmersion h1 h2
  rw [congrArg (fun L ↦ L u) hcongr, congrArg (fun L ↦ L u) hadd, add_apply,
    ambientCov_mfderiv_eq_add_sff C.isImmersion (C.mdifferentiableAt_tanPhi_apply hY) u,
    ambientCov_normal_eq C.isImmersion h2
      (Filter.Eventually.of_forall fun y ↦ C.normPhi_mem_normalSpace y (Y y)) u,
    ambientCov_mfderiv_eq_add_sff C.isImmersion hY u, map_add,
    ← C.mfderiv_tanPhi_add_normPhi x (g_M.leviCivitaConnection Y x u),
    ← C.mfderiv_tanPhiN_add_normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)),
    map_sub, map_sub]
  simp only [covDerivTanPhi, covDerivNormPhi, map_sub]
  abel

/-- Tangential projection of `(2.14)`. -/
theorem tangentRetract_covDerivPhi_eq
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    tangentRetract g_M S.metric ι x
      (ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
        S.φ (ι x) (ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u)) =
      C.covDerivTanPhi Y x u - shapeOp C.isImmersion x (C.normPhi x (Y x)) u -
        C.tanPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) := by
  rw [C.ambientCov_φ_sub_eq_decomp hY u, map_add, tangentRetract_mfderiv C.isImmersion]
  have hnorm : C.covDerivNormPhi Y x u + sff g_M S.metric ι C.isImmersion x u (C.tanPhi x (Y x)) -
      C.normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) ∈
      normalSpace (I_M := I_M) S.metric ι x :=
    (normalSpace (I_M := I_M) S.metric ι x).sub_mem
      ((normalSpace (I_M := I_M) S.metric ι x).add_mem
        ((normalSpace (I_M := I_M) S.metric ι x).sub_mem
          (normalCov_mem_normalSpace C.isImmersion _ x u) (C.normPhi_mem_normalSpace x _))
        (sff_mem_normalSpace C.isImmersion x _ _))
      (C.normPhiN_mem_normalSpace x _)
  rw [tangentRetract_apply_of_mem_normalSpace g_M x hnorm, add_zero]

/-- Normal projection of `(2.14)`. -/
theorem normalProj_covDerivPhi_eq
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    normalProj g_M S.metric ι x
      (ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
        S.φ (ι x) (ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u)) =
      C.covDerivNormPhi Y x u + sff g_M S.metric ι C.isImmersion x u (C.tanPhi x (Y x)) -
        C.normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) := by
  rw [C.ambientCov_φ_sub_eq_decomp hY u, map_add, normalProj_apply_mfderiv C.isImmersion, zero_add]
  have hnorm : C.covDerivNormPhi Y x u + sff g_M S.metric ι C.isImmersion x u (C.tanPhi x (Y x)) -
      C.normPhiN x (sff g_M S.metric ι C.isImmersion x u (Y x)) ∈
      normalSpace (I_M := I_M) S.metric ι x :=
    (normalSpace (I_M := I_M) S.metric ι x).sub_mem
      ((normalSpace (I_M := I_M) S.metric ι x).add_mem
        ((normalSpace (I_M := I_M) S.metric ι x).sub_mem
          (normalCov_mem_normalSpace C.isImmersion _ x u) (C.normPhi_mem_normalSpace x _))
        (sff_mem_normalSpace C.isImmersion x _ _))
      (C.normPhiN_mem_normalSpace x _)
  exact normalProj_apply_of_mem_normalSpace g_M x hnorm

/-- A CR-submanifold is **`ξ`-horizontal** if `ξ_tan x ∈ horiz x` everywhere. -/
@[expose] def IsXiHorizontal : Prop := ∀ x : M, C.ξ_tan x ∈ C.horiz x

/-- A CR-submanifold is **`ξ`-vertical** if `ξ_tan x ∈ vert x` everywhere. -/
@[expose] def IsXiVertical : Prop := ∀ x : M, C.ξ_tan x ∈ C.vert x

@[simp]
theorem tanPhi_ξ_tan (x : M) : C.tanPhi x (C.ξ_tan x) = 0 := by
  rcases C.ξ_tan_mem_horiz_or_vert x with h | h
  · apply C.isImmersion.mfderiv_injective x
    rw [C.mfderiv_tanPhi_of_mem_horiz h, C.mfderiv_ξ_tan, S.φ_ξ, map_zero]
  · exact C.tanPhi_of_mem_vert h

@[simp]
theorem normPhi_ξ_tan (x : M) : C.normPhi x (C.ξ_tan x) = 0 := by
  rw [normPhi, show (immersionMap C.isImmersion : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    S.φCLM_apply, C.mfderiv_ξ_tan, S.φ_ξ, map_zero]

theorem η_tan_tanPhi (x : M) (u : TangentSpace I_M x) :
    C.η_tan x (C.tanPhi x u) = 0 := by
  rw [η_tan, g_M.apply_comm, C.metric_tanPhi_left, C.tanPhi_ξ_tan, map_zero]

theorem IsXiHorizontal.η_tan_of_mem_vert {C : LorentzianCRSubmanifold S g_M ι}
    (hξ : C.IsXiHorizontal) {x : M} {v : TangentSpace I_M x} (hv : v ∈ C.vert x) :
    C.η_tan x v = 0 :=
  C.orthogonal x (hξ x) hv

theorem IsXiVertical.η_tan_of_mem_horiz {C : LorentzianCRSubmanifold S g_M ι}
    (hξ : C.IsXiVertical) {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.η_tan x u = 0 := by
  rw [η_tan, g_M.apply_comm]; exact C.orthogonal x hu (hξ x)

theorem tanPhi_tanPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.tanPhi x (C.tanPhi x u) = u + C.η_tan x u • C.ξ_tan x := by
  apply C.isImmersion.mfderiv_injective x
  rw [C.mfderiv_tanPhi_of_mem_horiz (C.tanPhi_mem_horiz x u),
    C.mfderiv_tanPhi_of_mem_horiz hu, S.φ_apply_φ, map_add, map_smul,
    C.mfderiv_ξ_tan, C.η_tan_eq_η]

theorem IsXiVertical.tanPhi_tanPhi_of_mem_horiz {C : LorentzianCRSubmanifold S g_M ι}
    (hξ : C.IsXiVertical) {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.tanPhi x (C.tanPhi x u) = u := by
  rw [C.tanPhi_tanPhi_of_mem_horiz hu, hξ.η_tan_of_mem_horiz hu, zero_smul, add_zero]

/-- Evaluation of `ambientCov (φ(dι Y)) - φ(ambientCov (dι Y))` when `S.covDerivPhi` acts as
a pointwise `ℝ`-linear operator `F` on `Z (ι x)`. -/
theorem ambientCov_φ_sub_eq_of_covDerivPhi_tensor
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x)
    (F : TangentSpace I_N (ι x) →ₗ[ℝ] TangentSpace I_N (ι x))
    (hF : ∀ Z : Π z : N, TangentSpace I_N z, MDiffAt (T% Z) (ι x) →
      S.covDerivPhi Z (ι x) (mfderiv I_M I_N ι x u) = F (Z (ι x))) :
    ambientCov C.isImmersion (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
      S.φ (ι x) (ambientCov C.isImmersion (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u) =
      F (mfderiv I_M I_N ι x (Y x)) := by
  obtain ⟨_, _, _⟩ := ambientTangentInsts I_N N
  rw [C.ambientCov_φ_sub_eq_sum_covDerivPhi hY u]
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  let b_N := Module.finBasis ℝ E_N
  have hx : ι x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ι x)
  have hfrN (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (e_N.localFrame b_N i)) (ι x) :=
    ((e_N.contMDiffOn_localFrame_baseSet 1 b_N i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e_N.open_baseSet.mem_nhds hx)
  dsimp only
  calc ∑ i, b_N.coord i (e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I_M I_N ι x (Y x))) •
        S.covDerivPhi (e_N.localFrame b_N i) (ι x) (mfderiv I_M I_N ι x u)
      = ∑ i, b_N.repr (e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I_M I_N ι x (Y x))) i •
          F (e_N.localFrame b_N i (ι x)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hF _ (hfrN i)]; rfl
    _ = F (∑ i, b_N.repr (e_N.continuousLinearMapAt ℝ (ι x) (mfderiv I_M I_N ι x (Y x))) i •
          e_N.localFrame b_N i (ι x)) := by
        rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    _ = F (mfderiv I_M I_N ι x (Y x)) := by
        rw [← b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hx
          (mfderiv I_M I_N ι x (Y x))]

end LorentzianCRSubmanifold

end LorentzianCR

end Papers.arxiv_2106_04946

end
