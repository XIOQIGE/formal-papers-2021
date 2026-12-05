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

public import PaperLib.Geometry.Contact.FramedMetric
public import Papers.arxiv_2106_04946.Defs

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Framed Metric CR-Submanifolds for `arXiv:2106.04946`

Formalizes `FramedCRSubmanifold` for `S`-manifolds and Kenmotsu `S`-manifolds (GKM manifolds),
bridging Riemannian isometric immersions to `SubmanifoldDefs`, defining `tanPhi`/`normPhi`/
`tanPhiN`/`normPhiN`, proving the `(2.14)` decomposition via `S.covDerivPhi`, and providing
`IsAllXiSplit` and characteristic connection bridges.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

section FramedCR

/-- A **CR-submanifold** of a globally framed metric `φ`-manifold `(N, φ, ξ_α, η_α, g_N)`:
- `ι : M → N` is a smooth Riemannian isometric immersion,
- every structure vector field `ξ_α` is tangent to `M` everywhere,
- `TM` splits orthogonally into smooth complementary distributions `D` (`horiz`) and
  `D^⊥` (`vert`),
- `φ(dι_x(D_x)) ⊆ dι_x(D_x)` (`horiz` is `φ`-invariant),
- `φ(dι_x(D^⊥_x)) ⊆ T^⊥_x M` (`vert` is anti-invariant). -/
structure FramedCRSubmanifold
    {s : ℕ}
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
    {H_M : Type*} [TopologicalSpace H_M] (I_M : ModelWithCorners ℝ E_M H_M)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
    [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
    (S : FramedMetricPhiStructure s I_N N) (ι : M → N) where
  isImmersion : TauCeti.IsIsometricImmersion I_M I_N ∞ ι
  ξ_mem_range :
    ∀ (x : M) (α : Fin s), S.ξ (ι x) α ∈ LinearMap.range (mfderiv I_M I_N ι x).toLinearMap
  /-- The `φ`-invariant horizontal distribution `D_x ⊆ T_x M`. -/
  horiz : ∀ x : M, Submodule ℝ (TangentSpace I_M x)
  /-- The anti-invariant vertical distribution `D^⊥_x ⊆ T_x M`. -/
  vert : ∀ x : M, Submodule ℝ (TangentSpace I_M x)
  isCompl : ∀ x : M, IsCompl (horiz x) (vert x)
  orthogonal : ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ horiz x → v ∈ vert x → inner ℝ u v = 0
  contMDiff_projH : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
    (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
      (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) x
      (clmProjOfIsCompl (isCompl x)))
  φ_horiz : ∀ (x : M) {u : TangentSpace I_M x}, u ∈ horiz x →
    ∃ v ∈ horiz x, mfderiv I_M I_N ι x v = S.φ (ι x) (mfderiv I_M I_N ι x u)
  φ_vert : ∀ (x : M) {u : TangentSpace I_M x}, u ∈ vert x →
    S.φ (ι x) (mfderiv I_M I_N ι x u) ∈
      normalSpace (I_M := I_M) (ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N) ι x

namespace FramedCRSubmanifold

variable
  {s : ℕ}
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι)

/-- Canonical `ContMDiffNondegenerateMetric` view of the Riemannian metric on `M`. -/
abbrev metricM (_C : FramedCRSubmanifold I_M S ι) :
    ContMDiffNondegenerateMetric (I := I_M) (M := M) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle I_M M

/-- Canonical `ContMDiffNondegenerateMetric` view of the Riemannian metric on `N`. -/
abbrev metricN (_C : FramedCRSubmanifold I_M S ι) :
    ContMDiffNondegenerateMetric (I := I_N) (M := N) :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N

/-- Pseudo-Riemannian isometric immersion induced by `C.isImmersion`. -/
theorem pseudoImm : IsPseudoRiemannianImmersion C.metricM C.metricN ι :=
  isPseudoRiemannianImmersion_ofRiemannianBundle C.isImmersion

theorem metricM_apply (x : M) (u v : TangentSpace I_M x) :
    C.metricM x u v = inner ℝ u v :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I_M M x u v

theorem metricN_apply (y : N) (u v : TangentSpace I_N y) :
    C.metricN y u v = inner ℝ u v :=
  ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I_N N y u v

/-- The tangential characteristic vector field `ξ_tan x α` satisfying
`dι_x (ξ_tan x α) = S.ξ (ι x) α`. -/
@[expose] def ξ_tan (x : M) (α : Fin s) : TangentSpace I_M x :=
  tangentRetract C.metricM C.metricN (immersionMap C.pseudoImm) x
    (S.ξ (immersionMap C.pseudoImm x) α)

@[simp]
theorem mfderiv_ξ_tan (x : M) (α : Fin s) :
    mfderiv I_M I_N ι x (C.ξ_tan x α) = S.ξ (ι x) α := by
  rw [ξ_tan, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def]
  exact tangentProj_apply_of_mem_range C.pseudoImm (C.ξ_mem_range x α)

@[simp]
theorem inner_ξ_tan_ξ_tan (x : M) (α β : Fin s) :
    inner ℝ (C.ξ_tan x α) (C.ξ_tan x β) = if α = β then 1 else 0 := by
  rw [← C.isImmersion.inner_mfderiv, C.mfderiv_ξ_tan, C.mfderiv_ξ_tan, S.inner_ξ_ξ]

theorem contMDiff_ξ_tan (α : Fin s) : CMDiff ∞ (T% fun x ↦ C.ξ_tan x α) := by
  let ιc := immersionMap C.pseudoImm
  have hs : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
      (fun x ↦ TotalSpace.mk' E_N (E := (ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) x
        (S.ξ (ιc x) α)) := fun x ↦
    ((Bundle.Pullback.contMDiffAt_iff ιc (ιc.contMDiff x)).2
      ⟨contMDiffAt_id, (S.contMDiff_ξ α (ιc x)).comp x (ιc.contMDiff x)⟩)
  exact contMDiffOn_univ.mp
    (contMDiffOn_tangentRetract_apply C.metricM C.metricN ιc isOpen_univ hs.contMDiffOn)

theorem mdifferentiableAt_ξ_tan (α : Fin s) (x : M) :
    MDiffAt (T% fun y ↦ C.ξ_tan y α) x :=
  (C.contMDiff_ξ_tan α x).mdifferentiableAt (by simp)

/-- The tangential dual `1`-form `η_tan x α u = ⟪ξ_tan x α, u⟫ = S.η (ι x) α (dι_x u)`. -/
@[expose] def η_tan (x : M) (α : Fin s) (u : TangentSpace I_M x) : ℝ :=
  inner ℝ (C.ξ_tan x α) u

@[simp]
theorem η_tan_eq_η (x : M) (α : Fin s) (u : TangentSpace I_M x) :
    C.η_tan x α u = S.η (ι x) α (mfderiv I_M I_N ι x u) := by
  rw [η_tan, ← C.isImmersion.inner_mfderiv, C.mfderiv_ξ_tan, S.inner_ξ_left]

theorem η_tan_ξ_tan (x : M) (α β : Fin s) :
    C.η_tan x α (C.ξ_tan x β) = if α = β then 1 else 0 := by
  rw [η_tan_eq_η, mfderiv_ξ_tan, S.η_ξ]

/-- Orthogonal projection onto `horiz x` along `vert x`. -/
@[expose] def projH (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_M x :=
  clmProjOfIsCompl (C.isCompl x)

/-- Orthogonal projection onto `vert x` along `horiz x`. -/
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

theorem inner_projH_projV (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (C.projH x u) (C.projV x v) = 0 :=
  C.orthogonal x (C.projH_mem x u) (C.projV_mem x v)

theorem mem_horiz_iff_forall_vert {x : M} (u : TangentSpace I_M x) :
    u ∈ C.horiz x ↔ ∀ v ∈ C.vert x, inner ℝ u v = 0 := by
  refine ⟨fun hu _ hv ↦ C.orthogonal x hu hv, fun h ↦ ?_⟩
  have hnorm0 : inner ℝ (C.projV x u) (C.projV x u) = 0 := by
    have h1 : inner ℝ (C.projH x u + C.projV x u) (C.projV x u) = 0 := by
      rw [C.projH_add_projV]; exact h (C.projV x u) (C.projV_mem x u)
    have h2 := C.orthogonal x (C.projH_mem x u) (C.projV_mem x u)
    rw [inner_add_left] at h1
    linarith
  have hv0 : C.projV x u = 0 := inner_self_eq_zero.mp hnorm0
  rw [← C.projH_add_projV x u, hv0, add_zero]
  exact C.projH_mem x u

theorem mem_vert_iff_forall_horiz {x : M} (v : TangentSpace I_M x) :
    v ∈ C.vert x ↔ ∀ u ∈ C.horiz x, inner ℝ u v = 0 := by
  refine ⟨fun hv _ hu ↦ C.orthogonal x hu hv, fun h ↦ ?_⟩
  have hnorm0 : inner ℝ (C.projH x v) (C.projH x v) = 0 := by
    have h1 : inner ℝ (C.projH x v) (C.projH x v + C.projV x v) = 0 := by
      rw [C.projH_add_projV]; exact h (C.projH x v) (C.projH_mem x v)
    have h2 := C.orthogonal x (C.projH_mem x v) (C.projV_mem x v)
    rw [inner_add_right] at h1
    linarith
  have hh0 : C.projH x v = 0 := inner_self_eq_zero.mp hnorm0
  rw [← C.projH_add_projV x v, hh0, zero_add]
  exact C.projV_mem x v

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
  (tangentRetract C.metricM C.metricN (immersionMap C.pseudoImm) x).comp
    ((S.φ (ι x)).toContinuousLinearMap.comp (mfderiv I_M I_N ι x))

/-- Normal component `Q_φ u = normalProj(φ(dι_x u))` of `φ(dι_x u)` (`(1.30)`). -/
@[expose] def normPhi (x : M) : TangentSpace I_M x →L[ℝ] TangentSpace I_N (ι x) :=
  (normalProj C.metricM C.metricN (immersionMap C.pseudoImm) x).comp
    ((S.φ (ι x)).toContinuousLinearMap.comp (mfderiv I_M I_N ι x))

/-- Tangential component `B N = tanRetract(φ N)` of `φ N` (`(1.31)`). -/
@[expose] def tanPhiN (x : M) : TangentSpace I_N (ι x) →L[ℝ] TangentSpace I_M x :=
  (tangentRetract C.metricM C.metricN (immersionMap C.pseudoImm) x).comp
    (S.φ (ι x)).toContinuousLinearMap

/-- Normal component `C N = normalProj(φ N)` of `φ N` (`(1.31)`). -/
@[expose] def normPhiN (x : M) : TangentSpace I_N (ι x) →L[ℝ] TangentSpace I_N (ι x) :=
  (normalProj C.metricM C.metricN (immersionMap C.pseudoImm) x).comp
    (S.φ (ι x)).toContinuousLinearMap

@[simp]
theorem mfderiv_tanPhi_add_normPhi (x : M) (u : TangentSpace I_M x) :
    mfderiv I_M I_N ι x (C.tanPhi x u) + C.normPhi x u = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  rw [tanPhi, normPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def,
    LinearMap.coe_toContinuousLinearMap']
  exact tangentProj_add_normalProj x (S.φ (ι x) (mfderiv I_M I_N ι x u))

@[simp]
theorem mfderiv_tanPhiN_add_normPhiN (x : M) (Nvec : TangentSpace I_N (ι x)) :
    mfderiv I_M I_N ι x (C.tanPhiN x Nvec) + C.normPhiN x Nvec = S.φ (ι x) Nvec := by
  rw [tanPhiN, normPhiN, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def,
    LinearMap.coe_toContinuousLinearMap']
  exact tangentProj_add_normalProj x (S.φ (ι x) Nvec)

theorem tanPhi_mem_horiz (x : M) (u : TangentSpace I_M x) : C.tanPhi x u ∈ C.horiz x := by
  rw [← C.projH_add_projV x u, map_add]
  obtain ⟨v, hv, hfv⟩ := C.φ_horiz x (C.projH_mem x u)
  have h1 : C.tanPhi x (C.projH x u) = v := by
    rw [tanPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', ← hfv, tangentRetract_mfderiv C.pseudoImm]
  have h2 : C.tanPhi x (C.projV x u) = 0 := by
    rw [tanPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap']
    exact tangentRetract_apply_of_mem_normalSpace C.metricM x (C.φ_vert x (C.projV_mem x u))
  rw [h1, h2, add_zero]; exact hv

@[simp]
theorem mfderiv_tanPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    mfderiv I_M I_N ι x (C.tanPhi x u) = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  obtain ⟨v, _, hfv⟩ := C.φ_horiz x hu
  rw [tanPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.comp_apply (g := mfderiv I_M I_N ι x), ← tangentProj_def,
    LinearMap.coe_toContinuousLinearMap', ← hfv, tangentProj_apply_mfderiv C.pseudoImm]

@[simp]
theorem normPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.normPhi x u = 0 := by
  obtain ⟨v, _, hfv⟩ := C.φ_horiz x hu
  rw [normPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ← hfv, normalProj_apply_mfderiv C.pseudoImm]

@[simp]
theorem tanPhi_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.tanPhi x u = 0 := by
  rw [tanPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  exact tangentRetract_apply_of_mem_normalSpace C.metricM x (C.φ_vert x hu)

@[simp]
theorem normPhi_of_mem_vert {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.vert x) :
    C.normPhi x u = S.φ (ι x) (mfderiv I_M I_N ι x u) := by
  rw [normPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap']
  exact normalProj_apply_of_mem_normalSpace C.metricM x (C.φ_vert x hu)

theorem normPhi_mem_normalSpace (x : M) (u : TangentSpace I_M x) :
    C.normPhi x u ∈ normalSpace (I_M := I_M) C.metricN ι x :=
  normalProj_mem_normalSpace C.pseudoImm x _

theorem normPhiN_mem_normalSpace (x : M) (Nvec : TangentSpace I_N (ι x)) :
    C.normPhiN x Nvec ∈ normalSpace (I_M := I_M) C.metricN ι x :=
  normalProj_mem_normalSpace C.pseudoImm x _

theorem tanPhiN_mem_vert {x : M} {Nvec : TangentSpace I_N (ι x)}
    (hN : Nvec ∈ normalSpace (I_M := I_M) C.metricN ι x) :
    C.tanPhiN x Nvec ∈ C.vert x := by
  rw [C.mem_vert_iff_forall_horiz]
  intro u hu
  rw [tanPhiN, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    ← C.metricM_apply, apply_tangentRetract_right, C.metricN_apply, S.inner_φ_right,
    ← C.mfderiv_tanPhi_of_mem_horiz hu, neg_eq_zero, ← C.metricN_apply]
  exact (mem_normalSpace_iff C.metricN ι x Nvec).mp hN (C.tanPhi x u)

theorem inner_tanPhi_left (x : M) (u v : TangentSpace I_M x) :
    inner ℝ (C.tanPhi x u) v = -inner ℝ u (C.tanPhi x v) := by
  simp only [tanPhi, ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
  have hι : (immersionMap C.pseudoImm : M → N) = ι := rfl
  rw [hι, ← C.metricM_apply, apply_tangentRetract, ← C.metricM_apply, apply_tangentRetract_right,
    C.metricN_apply, C.metricN_apply, S.inner_φ_left]

theorem inner_tanPhi_right (x : M) (u v : TangentSpace I_M x) :
    inner ℝ u (C.tanPhi x v) = -inner ℝ (C.tanPhi x u) v := by
  rw [C.inner_tanPhi_left, neg_neg]

@[simp]
theorem tanPhi_ξ_tan (x : M) (α : Fin s) : C.tanPhi x (C.ξ_tan x α) = 0 := by
  rw [tanPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', C.mfderiv_ξ_tan, S.φ_ξ, map_zero]

@[simp]
theorem normPhi_ξ_tan (x : M) (α : Fin s) : C.normPhi x (C.ξ_tan x α) = 0 := by
  rw [normPhi, show (immersionMap C.pseudoImm : M → N) = ι from rfl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', C.mfderiv_ξ_tan, S.φ_ξ, map_zero]

theorem η_tan_tanPhi (x : M) (α : Fin s) (u : TangentSpace I_M x) :
    C.η_tan x α (C.tanPhi x u) = 0 := by
  rw [η_tan, C.inner_tanPhi_right, C.tanPhi_ξ_tan, inner_zero_left, neg_zero]

theorem tanPhi_tanPhi_of_mem_horiz {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.tanPhi x (C.tanPhi x u) = -u + ∑ α : Fin s, C.η_tan x α u • C.ξ_tan x α := by
  apply C.pseudoImm.mfderiv_injective x
  rw [C.mfderiv_tanPhi_of_mem_horiz (C.tanPhi_mem_horiz x u),
    C.mfderiv_tanPhi_of_mem_horiz hu, S.φ_apply_φ, map_add, map_neg, map_sum]
  congr 1; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, C.mfderiv_ξ_tan, C.η_tan_eq_η]

/-- All characteristic vector fields `ξ_α` lie in `horiz` everywhere. -/
@[expose] def IsAllXiHorizontal : Prop := ∀ (x : M) (α : Fin s), C.ξ_tan x α ∈ C.horiz x

/-- All characteristic vector fields `ξ_α` lie in `vert` everywhere. -/
@[expose] def IsAllXiVert : Prop := ∀ (x : M) (α : Fin s), C.ξ_tan x α ∈ C.vert x

/-- Every characteristic vector field `ξ_α` splits purely into `horiz` or `vert` pointwise. -/
@[expose] def IsAllXiSplit : Prop :=
  ∀ (x : M) (α : Fin s), C.ξ_tan x α ∈ C.horiz x ∨ C.ξ_tan x α ∈ C.vert x

theorem isAllXiSplit_of_isAllXiHorizontal {C : FramedCRSubmanifold I_M S ι}
    (h : C.IsAllXiHorizontal) : C.IsAllXiSplit :=
  fun x α ↦ Or.inl (h x α)

theorem isAllXiSplit_of_isAllXiVert {C : FramedCRSubmanifold I_M S ι}
    (h : C.IsAllXiVert) : C.IsAllXiSplit :=
  fun x α ↦ Or.inr (h x α)

/-- Unconditional splitting when `s ≤ 1`: `ξ_tan x 0 ∈ horiz x ∨ ξ_tan x 0 ∈ vert x`. -/
theorem isAllXiSplit_of_le_one (hs : s ≤ 1) : C.IsAllXiSplit := by
  intro x α
  let _ : Unique (Fin s) := ⟨⟨α⟩, fun b ↦ Fin.ext (by omega)⟩
  have hsum := C.projH_add_projV x (C.ξ_tan x α)
  have hφ0 : S.φ (ι x) (mfderiv I_M I_N ι x (C.ξ_tan x α)) = 0 := by
    rw [C.mfderiv_ξ_tan, S.φ_ξ]
  have hsplit : mfderiv I_M I_N ι x (C.tanPhi x (C.projH x (C.ξ_tan x α))) +
      C.normPhi x (C.projV x (C.ξ_tan x α)) = 0 := by
    rw [C.mfderiv_tanPhi_of_mem_horiz (C.projH_mem x _),
      C.normPhi_of_mem_vert (C.projV_mem x _), ← map_add, ← map_add, hsum, hφ0]
  have hnorm0 : C.normPhi x (C.projV x (C.ξ_tan x α)) = 0 := by
    have hp := congrArg (normalProj C.metricM C.metricN ι x) hsplit
    rw [map_add, map_zero, normalProj_apply_mfderiv C.pseudoImm, zero_add,
      normalProj_apply_of_mem_normalSpace C.metricM x (C.normPhi_mem_normalSpace x _)] at hp
    exact hp
  rw [C.normPhi_of_mem_vert (C.projV_mem x _)] at hnorm0
  have hφ2 := congrArg (S.φ (ι x)) hnorm0
  rw [S.φ_apply_φ, map_zero, Fintype.sum_unique, show (default : Fin s) = α from rfl,
    ← C.η_tan_eq_η, ← C.mfderiv_ξ_tan, ← map_smul, ← map_neg, ← map_add] at hφ2
  have hv_span : C.projV x (C.ξ_tan x α) =
      C.η_tan x α (C.projV x (C.ξ_tan x α)) • C.ξ_tan x α := by
    have h0 := C.pseudoImm.mfderiv_injective x (hφ2.trans (map_zero _).symm)
    exact eq_of_neg_add_eq_zero h0
  set c : ℝ := C.η_tan x α (C.projV x (C.ξ_tan x α))
  have hh_span : C.projH x (C.ξ_tan x α) = (1 - c) • C.ξ_tan x α := by
    rw [sub_smul, one_smul]; exact eq_sub_of_add_eq (hv_span ▸ hsum)
  have horth := C.orthogonal x (C.projH_mem x (C.ξ_tan x α)) (C.projV_mem x (C.ξ_tan x α))
  simp only [hh_span, hv_span, real_inner_smul_left, real_inner_smul_right,
    C.inner_ξ_tan_ξ_tan, ite_true, mul_one] at horth
  have hmul : (1 - c) * c = 0 := by linarith
  rcases mul_eq_zero.mp hmul with hc1 | hc0
  · right; have hc : c = 1 := by linarith
    rw [hc, one_smul] at hv_span; rw [← hv_span]; exact C.projV_mem x _
  · left; have h1c : 1 - c = 1 := by linarith
    rw [h1c, one_smul] at hh_span; rw [← hh_span]; exact C.projH_mem x _

theorem IsAllXiHorizontal.η_tan_of_mem_vert {C : FramedCRSubmanifold I_M S ι}
    (hξ : C.IsAllXiHorizontal) {x : M} (α : Fin s)
    {v : TangentSpace I_M x} (hv : v ∈ C.vert x) : C.η_tan x α v = 0 :=
  C.orthogonal x (hξ x α) hv

theorem IsAllXiVert.η_tan_of_mem_horiz {C : FramedCRSubmanifold I_M S ι}
    (hξ : C.IsAllXiVert) {x : M} (α : Fin s)
    {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) : C.η_tan x α u = 0 := by
  rw [η_tan, real_inner_comm]; exact C.orthogonal x hu (hξ x α)

theorem IsAllXiVert.tanPhi_tanPhi_of_mem_horiz {C : FramedCRSubmanifold I_M S ι}
    (hξ : C.IsAllXiVert) {x : M} {u : TangentSpace I_M x} (hu : u ∈ C.horiz x) :
    C.tanPhi x (C.tanPhi x u) = -u := by
  rw [C.tanPhi_tanPhi_of_mem_horiz hu]
  simp only [hξ.η_tan_of_mem_horiz _ hu, zero_smul, Finset.sum_const_zero, add_zero]

/-- Covariant derivative `(∇̄_X P_φ) Y = ∇_X (P_φ Y) - P_φ (∇_X Y)` (`(1.38)`). -/
@[expose] def covDerivTanPhi (Y : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_M x :=
  C.metricM.leviCivitaConnection (fun y ↦ C.tanPhi y (Y y)) x u -
    C.tanPhi x (C.metricM.leviCivitaConnection Y x u)

/-- Covariant derivative `(∇̄_X Q_φ) Y = ∇^⊥_X (Q_φ Y) - Q_φ (∇_X Y)` (`(1.39)`). -/
@[expose] def covDerivNormPhi (Y : Π y : M, TangentSpace I_M y) (x : M)
    (u : TangentSpace I_M x) : TangentSpace I_N (ι x) :=
  normalCov C.pseudoImm (fun y ↦ C.normPhi y (Y y)) x u -
    C.normPhi x (C.metricM.leviCivitaConnection Y x u)

section HausdorffAmbient

variable [T2Space N]

private lemma framedAmbientInsts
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

/-- Differentiability of `y ↦ φ(dι_y (Y y))` in `(immersionMap C.pseudoImm) *ᵖ TN`. -/
theorem mdifferentiableAt_φ_mfderiv_pullback {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    PullbackMDiffAt C.pseudoImm (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x := by
  obtain ⟨_, _, _⟩ := framedAmbientInsts I_N N
  have : ContMDiffVectorBundle ∞ E_N
      ((immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M
      (immersionMap C.pseudoImm)
  have hY' := mdifferentiableAt_mfderiv_pullback C.pseudoImm hY
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  let b_N := Module.finBasis ℝ E_N
  have hxN : ι x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
  obtain ⟨F, hF, hFeq⟩ := e_N.exists_contMDiff_eventuallyEq_localFrame (I := I_N) b_N hxN
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b_N.coord i (e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y (Y y)))
  have hc (i) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦
        e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y (Y y))) x := by
      let s : Π y : M, ((immersionMap C.pseudoImm : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) y := fun y ↦ mfderiv I_M I_N ι y (Y y)
      refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) (s := s)).mp hY').congr_of_eventuallyEq ?_
      filter_upwards [C.pseudoImm.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e_N.open_baseSet.mem_nhds hxN)] with y hy
      exact e_N.continuousLinearMapAt_apply_of_mem ℝ hy (s y : TangentSpace I_N (ι y))
    exact (LinearMap.toContinuousLinearMap (b_N.coord i)).mdifferentiableAt.comp x hclm
  let frφ : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ S.φ (ι y) (F i (ι y))
  have hfrM_φ (i) : PullbackMDiffAt C.pseudoImm (frφ i) x := by
    let frφ' : Π y : M, ((immersionMap C.pseudoImm : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ frφ i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (frφ' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := frφ')]
    have hsm := ((S.contMDiff_φ_apply (hF i)) (ι x)).mdifferentiableAt (by simp)
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := fun z ↦ S.φ z (F i z))).mp hsm).comp x (C.pseudoImm.mdifferentiableAt x)
  have hev : ∀ᶠ y in 𝓝 x, S.φ (ι y) (mfderiv I_M I_N ι y (Y y)) =
      ∑ i, c i y • frφ i y := by
    have hF_all : ∀ᶠ z in 𝓝 (ι x), ∀ i, F i z = e_N.localFrame b_N i z :=
      Filter.eventually_all.mpr hFeq
    filter_upwards [C.pseudoImm.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e_N.open_baseSet.mem_nhds hxN),
      C.pseudoImm.contMDiff.continuous.continuousAt.preimage_mem_nhds hF_all] with y hy hFy
    have hdecomp := b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hy
      (mfderiv I_M I_N ι y (Y y))
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← hFy i]
    rfl
  have hsum : PullbackMDiffAt C.pseudoImm (fun y ↦ ∑ i, c i y • frφ i y) x :=
    MDifferentiableAt.sum_section (I := I_M) (F := E_N)
      (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
      fun i _ ↦ (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM_φ i)
  exact hsum.congr_of_eventuallyEq (hev.mono fun y hy ↦ congrArg (TotalSpace.mk' E_N y) hy)

theorem mdifferentiableAt_tanPhi_apply {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    MDiffAt (T% fun y ↦ C.tanPhi y (Y y)) x :=
  mdifferentiableAt_tangentRetract_apply C.pseudoImm
    (C.mdifferentiableAt_φ_mfderiv_pullback hY)

theorem mdifferentiableAt_normPhi_apply {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    PullbackMDiffAt C.pseudoImm (fun y ↦ C.normPhi y (Y y)) x := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N
      ((immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M
      (immersionMap C.pseudoImm)
  have h1 := C.mdifferentiableAt_φ_mfderiv_pullback hY
  have h2 := mdifferentiableAt_mfderiv_pullback C.pseudoImm (C.mdifferentiableAt_tanPhi_apply hY)
  refine (mdifferentiableAt_sub_section h1 h2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ congrArg (TotalSpace.mk' E_N
      (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y)
      (sub_eq_of_eq_add' (C.mfderiv_tanPhi_add_normPhi y (Y y)).symm).symm)

/-- Local-frame expansion relating `ambientCov (φ(dι Y)) - φ(ambientCov (dι Y))` to
`S.covDerivPhi` on smooth ambient local frames. -/
theorem ambientCov_φ_sub_eq_sum_covDerivPhi
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
    let b_N := Module.finBasis ℝ E_N
    let s : Π y : M, TangentSpace I_N (ι y) := fun y ↦ mfderiv I_M I_N ι y (Y y)
    ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (s y)) x u -
      S.φ (ι x) (ambientCov C.pseudoImm s x u) =
        ∑ i, b_N.coord i (e_N.continuousLinearMapAt ℝ (ι x) (s x)) •
          S.covDerivPhi (e_N.localFrame b_N i) (ι x) (mfderiv I_M I_N ι x u) := by
  obtain ⟨_, _, _⟩ := framedAmbientInsts I_N N
  intro e_N b_N s
  have hx : ι x ∈ e_N.baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ι x)
  let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b_N.coord i (e_N.continuousLinearMapAt ℝ (ι y) (s y))
  have hsY : PullbackMDiffAt C.pseudoImm s x :=
    mdifferentiableAt_mfderiv_pullback C.pseudoImm hY
  have hc (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (c i) x := by
    have hclm : MDiffAt (fun y ↦ e_N.continuousLinearMapAt ℝ (ι y) (s y)) x := by
      let s' : Π y : M, ((immersionMap C.pseudoImm : M → N) *ᵖ
          (TangentSpace I_N : N → Type _)) y := fun y ↦ s y
      refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (s := s')).mp hsY).congr_of_eventuallyEq ?_
      filter_upwards [C.pseudoImm.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e_N.open_baseSet.mem_nhds hx)] with y hy
      exact e_N.continuousLinearMapAt_apply_of_mem ℝ hy (s y : TangentSpace I_N (ι y))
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
  have hfrM (i) : PullbackMDiffAt C.pseudoImm (fr i) x := by
    let fr' : Π y : M, ((immersionMap C.pseudoImm : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ fr i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (fr' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := fr')]
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := e_N.localFrame b_N i)).mp (hfrN i)).comp x (C.pseudoImm.mdifferentiableAt x)
  have hfrM_φ (i) : PullbackMDiffAt C.pseudoImm (frφ i) x := by
    let frφ' : Π y : M, ((immersionMap C.pseudoImm : M → N) *ᵖ
        (TangentSpace I_N : N → Type _)) y := fun y ↦ frφ i y
    change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
      (fun y ↦ TotalSpace.mk' E_N
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
        (frφ' y)) x
    rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
      (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := frφ')]
    exact ((mdifferentiableAt_section (IB := I_N) (F := E_N)
      (s := fun z ↦ S.φ z (e_N.localFrame b_N i z))).mp (hfrN_φ i)).comp x
      (C.pseudoImm.mdifferentiableAt x)
  have hev : ∀ᶠ y in 𝓝 x, s y = ∑ i, c i y • fr i y := by
    filter_upwards [C.pseudoImm.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e_N.open_baseSet.mem_nhds hx)] with y hy
    exact b_N.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e_N) hy (s y)
  have hevφ : ∀ᶠ y in 𝓝 x, S.φ (ι y) (s y) = ∑ i, c i y • frφ i y := by
    filter_upwards [hev] with y hy
    rw [hy, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul]
  have hcov_s : ambientCov C.pseudoImm s x u =
      ∑ i, (c i x • ambientCov C.pseudoImm (fr i) x u +
        mvfderiv I_M (c i) x u • fr i x) := by
    have hterm (i) : PullbackMDiffAt C.pseudoImm (fun y ↦ c i y • fr i y) x :=
      (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM i)
    have hsum : PullbackMDiffAt C.pseudoImm (fun y ↦ ∑ i, c i y • fr i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm i
    rw [ambientCov_congr_of_eventuallyEq C.pseudoImm hsY hsum hev,
      ambientCov_sum C.pseudoImm (fun i _ ↦ hterm i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section C.pseudoImm (hc i) (hfrM i),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  have hcov_sφ : ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (s y)) x u =
      ∑ i, (c i x • ambientCov C.pseudoImm (frφ i) x u +
        mvfderiv I_M (c i) x u • frφ i x) := by
    have hterm (i) : PullbackMDiffAt C.pseudoImm (fun y ↦ c i y • frφ i y) x :=
      (hc i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (hfrM_φ i)
    have hsum : PullbackMDiffAt C.pseudoImm (fun y ↦ ∑ i, c i y • frφ i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap C.pseudoImm : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm i
    rw [ambientCov_congr_of_eventuallyEq C.pseudoImm
        (C.mdifferentiableAt_φ_mfderiv_pullback hY) hsum hevφ,
      ambientCov_sum C.pseudoImm (fun i _ ↦ hterm i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section C.pseudoImm (hc i) (hfrM_φ i),
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hcov_sφ, hcov_s, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_add, map_smul, map_smul, show S.φ (ι x) (fr i x) = frφ i x from rfl,
    add_sub_add_right_eq_sub, ← smul_sub, S.covDerivPhi_def]
  congr 1
  have h1 := ambientCov_comp_apply C.pseudoImm (hfrN_φ i) u
  have h2 := ambientCov_comp_apply C.pseudoImm (hfrN i) u
  rw [h1, h2, leviCivitaConnection_ofRiemannianBundle_eq (hfrN_φ i),
    leviCivitaConnection_ofRiemannianBundle_eq (hfrN i)]

/-- Evaluation of `ambientCov (φ(dι Y)) - φ(ambientCov (dι Y))` when `S.covDerivPhi` acts as
a pointwise `ℝ`-linear operator `F` on `Z (ι x)`. -/
theorem ambientCov_φ_sub_eq_of_covDerivPhi_tensor
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x)
    (F : TangentSpace I_N (ι x) →ₗ[ℝ] TangentSpace I_N (ι x))
    (hF : ∀ Z : Π z : N, TangentSpace I_N z, MDiffAt (T% Z) (ι x) →
      S.covDerivPhi Z (ι x) (mfderiv I_M I_N ι x u) = F (Z (ι x))) :
    ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
      S.φ (ι x) (ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u) =
      F (mfderiv I_M I_N ι x (Y x)) := by
  obtain ⟨_, _, _⟩ := framedAmbientInsts I_N N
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

/-- Decomposition `(2.14)`: Gauss/Weingarten decomposition of `(∇̄_u φ)(dι Y)`. -/
theorem ambientCov_φ_sub_eq_decomp
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
      S.φ (ι x) (ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u) =
      mfderiv I_M I_N ι x (C.covDerivTanPhi Y x u -
          shapeOp C.pseudoImm x (C.normPhi x (Y x)) u -
          C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x))) +
        (C.covDerivNormPhi Y x u +
          sff C.metricM C.metricN ι C.pseudoImm x u (C.tanPhi x (Y x)) -
          C.normPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x))) := by
  have h1 := mdifferentiableAt_mfderiv_pullback C.pseudoImm (C.mdifferentiableAt_tanPhi_apply hY)
  have h2 := C.mdifferentiableAt_normPhi_apply hY
  have h12 : PullbackMDiffAt C.pseudoImm
      (fun y ↦ mfderiv I_M I_N ι y (C.tanPhi y (Y y)) + C.normPhi y (Y y)) x :=
    mdifferentiableAt_add_section h1 h2
  have hcongr := ambientCov_congr_of_eventuallyEq C.pseudoImm
    (C.mdifferentiableAt_φ_mfderiv_pullback hY) h12
    (Filter.Eventually.of_forall fun y ↦ (C.mfderiv_tanPhi_add_normPhi y (Y y)).symm)
  have hadd := ambientCov_add C.pseudoImm h1 h2
  rw [congrArg (fun L ↦ L u) hcongr, congrArg (fun L ↦ L u) hadd, add_apply,
    ambientCov_mfderiv_eq_add_sff C.pseudoImm (C.mdifferentiableAt_tanPhi_apply hY) u,
    ambientCov_normal_eq C.pseudoImm h2
      (Filter.Eventually.of_forall fun y ↦ C.normPhi_mem_normalSpace y (Y y)) u,
    ambientCov_mfderiv_eq_add_sff C.pseudoImm hY u, map_add,
    ← C.mfderiv_tanPhi_add_normPhi x (C.metricM.leviCivitaConnection Y x u),
    ← C.mfderiv_tanPhiN_add_normPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)),
    map_sub, map_sub]
  simp only [covDerivTanPhi, covDerivNormPhi, map_sub]
  abel

/-- Tangential projection of `(2.14)`. -/
theorem tangentRetract_covDerivPhi_eq
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    tangentRetract C.metricM C.metricN ι x
      (ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
        S.φ (ι x) (ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u)) =
      C.covDerivTanPhi Y x u - shapeOp C.pseudoImm x (C.normPhi x (Y x)) u -
        C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) := by
  rw [C.ambientCov_φ_sub_eq_decomp hY u, map_add, tangentRetract_mfderiv C.pseudoImm]
  have hnorm : C.covDerivNormPhi Y x u +
      sff C.metricM C.metricN ι C.pseudoImm x u (C.tanPhi x (Y x)) -
      C.normPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) ∈
      normalSpace (I_M := I_M) C.metricN ι x :=
    (normalSpace (I_M := I_M) C.metricN ι x).sub_mem
      ((normalSpace (I_M := I_M) C.metricN ι x).add_mem
        ((normalSpace (I_M := I_M) C.metricN ι x).sub_mem
          (normalCov_mem_normalSpace C.pseudoImm _ x u) (C.normPhi_mem_normalSpace x _))
        (sff_mem_normalSpace C.pseudoImm x _ _))
      (C.normPhiN_mem_normalSpace x _)
  rw [tangentRetract_apply_of_mem_normalSpace C.metricM x hnorm, add_zero]

/-- Normal projection of `(2.14)`. -/
theorem normalProj_covDerivPhi_eq
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    normalProj C.metricM C.metricN ι x
      (ambientCov C.pseudoImm (fun y ↦ S.φ (ι y) (mfderiv I_M I_N ι y (Y y))) x u -
        S.φ (ι x) (ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (Y y)) x u)) =
      C.covDerivNormPhi Y x u + sff C.metricM C.metricN ι C.pseudoImm x u (C.tanPhi x (Y x)) -
        C.normPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) := by
  rw [C.ambientCov_φ_sub_eq_decomp hY u, map_add, normalProj_apply_mfderiv C.pseudoImm, zero_add]
  have hnorm : C.covDerivNormPhi Y x u +
      sff C.metricM C.metricN ι C.pseudoImm x u (C.tanPhi x (Y x)) -
      C.normPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) ∈
      normalSpace (I_M := I_M) C.metricN ι x :=
    (normalSpace (I_M := I_M) C.metricN ι x).sub_mem
      ((normalSpace (I_M := I_M) C.metricN ι x).add_mem
        ((normalSpace (I_M := I_M) C.metricN ι x).sub_mem
          (normalCov_mem_normalSpace C.pseudoImm _ x u) (C.normPhi_mem_normalSpace x _))
        (sff_mem_normalSpace C.pseudoImm x _ _))
      (C.normPhiN_mem_normalSpace x _)
  exact normalProj_apply_of_mem_normalSpace C.metricM x hnorm

end HausdorffAmbient

/-- Gauss relation for `ξ_tan α`: `∇_u (ξ_tan α) = tanRetract (∇̄_{dι u} ξ_α)`. -/
theorem leviCivitaConnection_ξ_tan_eq_tangentRetract_cov_ξ
    (α : Fin s) (x : M) (u : TangentSpace I_M x) :
    CovariantDerivative.leviCivitaConnection I_M M (fun y ↦ C.ξ_tan y α) x u =
      tangentRetract C.metricM C.metricN ι x
        (CovariantDerivative.leviCivitaConnection I_N N (fun z ↦ S.ξ z α) (ι x)
          (mfderiv I_M I_N ι x u)) := by
  have hξm := C.mdifferentiableAt_ξ_tan α x
  have hξn := S.mdifferentiableAt_ξ α (ι x)
  have hcomp := ambientCov_comp_apply C.pseudoImm hξn u
  have hgauss := ambientCov_mfderiv_eq_add_sff C.pseudoImm hξm u
  have hcongr : ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y α)) x u =
      ambientCov C.pseudoImm (fun y ↦ S.ξ (ι y) α) x u :=
    congrArg (fun f ↦ ambientCov C.pseudoImm f x u) (funext fun y ↦ C.mfderiv_ξ_tan y α)
  rw [hcongr, hcomp, leviCivitaConnection_ofRiemannianBundle_eq hξn,
    leviCivitaConnection_ofRiemannianBundle_eq hξm] at hgauss
  have htr := congrArg (tangentRetract C.metricM C.metricN ι x) hgauss
  rw [map_add, tangentRetract_mfderiv C.pseudoImm,
    tangentRetract_apply_of_mem_normalSpace C.metricM x (sff_mem_normalSpace C.pseudoImm x _ _),
    add_zero] at htr
  exact htr.symm

/-- Normal part for `ξ_tan α`: `h(u, ξ_tan α) = normalProj (∇̄_{dι u} ξ_α)`. -/
theorem sff_ξ_tan_eq_normalProj_cov_ξ
    (α : Fin s) (x : M) (u : TangentSpace I_M x) :
    sff C.metricM C.metricN ι C.pseudoImm x u (C.ξ_tan x α) =
      normalProj C.metricM C.metricN ι x
        (CovariantDerivative.leviCivitaConnection I_N N (fun z ↦ S.ξ z α) (ι x)
          (mfderiv I_M I_N ι x u)) := by
  have hξm := C.mdifferentiableAt_ξ_tan α x
  have hξn := S.mdifferentiableAt_ξ α (ι x)
  have hcomp := ambientCov_comp_apply C.pseudoImm hξn u
  have hgauss := ambientCov_mfderiv_eq_add_sff C.pseudoImm hξm u
  have hcongr : ambientCov C.pseudoImm (fun y ↦ mfderiv I_M I_N ι y (C.ξ_tan y α)) x u =
      ambientCov C.pseudoImm (fun y ↦ S.ξ (ι y) α) x u :=
    congrArg (fun f ↦ ambientCov C.pseudoImm f x u) (funext fun y ↦ C.mfderiv_ξ_tan y α)
  rw [hcongr, hcomp, leviCivitaConnection_ofRiemannianBundle_eq hξn] at hgauss
  have hnp := congrArg (normalProj C.metricM C.metricN ι x) hgauss
  rw [map_add, normalProj_apply_mfderiv C.pseudoImm, zero_add,
    normalProj_apply_of_mem_normalSpace C.metricM x (sff_mem_normalSpace C.pseudoImm x _ _)]
    at hnp
  exact hnp.symm

end FramedCRSubmanifold

end FramedCR

end Papers.arxiv_2106_04946

end
