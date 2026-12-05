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

public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Submanifold
public import PaperLib.Geometry.Riemannian.IsometricEmbedding
public import PaperLib.Geometry.Riemannian.PullbackConnection
public import TauCeti.Geometry.Manifold.Distribution

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Pseudo-Riemannian & Riemannian Submanifold Calculus for `arXiv:2106.04946`

Constructs the pseudo-Riemannian Gauss and Weingarten formulas `(1.32)`–`(1.34)`, Gauss equation
`(1.35)`, second fundamental form `sff`, shape operator `shapeOp`, normal connection `normalCov`,
mean curvature `(1.36)`, distribution umbilicity and total geodesicity predicates `(1.40)`–`(1.43)`,
the Riemannian isometric-immersion bridge, and local smooth extension helpers inside distributions.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold PseudoRiemannianGeometry

/-! ### 1. Normal Space, Pullback Connection, Gauss & Weingarten Calculus -/

section SubmanifoldBasic

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N]

/-- The normal subspace `(dι_x(T_x M))ᗮ` inside `T_{ι x} N`. -/
@[expose] def normalSpace [IsManifold I_N ∞ N]
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N))
    (ι : M → N) (x : M) : Submodule ℝ (TangentSpace I_N (ι x)) :=
  (g_N (ι x)).toBilinForm.orthogonal (LinearMap.range (mfderiv I_M I_N ι x).toLinearMap)

theorem normalSpace_def [IsManifold I_N ∞ N]
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N) (x : M) :
    normalSpace (I_M := I_M) g_N ι x =
      (g_N (ι x)).toBilinForm.orthogonal (LinearMap.range (mfderiv I_M I_N ι x).toLinearMap) :=
  rfl

@[simp]
theorem mem_normalSpace_iff [IsManifold I_N ∞ N]
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N) (x : M)
    (w : TangentSpace I_N (ι x)) :
    w ∈ normalSpace (I_M := I_M) g_N ι x ↔
      ∀ u : TangentSpace I_M x, g_N (ι x) (mfderiv I_M I_N ι x u) w = 0 := by
  simp only [normalSpace_def, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.mem_range,
    ContinuousLinearMap.coe_coe, forall_exists_index, forall_apply_eq_imp_iff,
    ContinuousLinearMap.toBilinForm_apply]

section NondegNormal

variable [FiniteDimensional ℝ E_M] [IsManifold I_M ∞ M]
  [FiniteDimensional ℝ E_N] [IsManifold I_N ∞ N]

omit [FiniteDimensional ℝ E_M] in
theorem normalSpace_nondegenerate
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    ((g_N (ι x)).toBilinForm.restrict (normalSpace (I_M := I_M) g_N ι x)).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_restrict_orthogonal (g_N.symm (ι x)) (g_N.nondegenerate (ι x))
    _ (hι.nondegenerate_restrict_range x)

omit [FiniteDimensional ℝ E_M] in
theorem isCompl_range_normalSpace
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    IsCompl (LinearMap.range (mfderiv I_M I_N ι x).toLinearMap)
      (normalSpace (I_M := I_M) g_N ι x) :=
  (g_N (ι x)).toBilinForm.isCompl_orthogonal_of_restrict_nondegenerate (g_N.symm (ι x)).isRefl
    (hι.nondegenerate_restrict_range x)

omit [FiniteDimensional ℝ E_N] in
theorem normalProj_mem_normalSpace
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (w : TangentSpace I_N (ι x)) :
    normalProj g_M g_N ι x w ∈ normalSpace (I_M := I_M) g_N ι x :=
  normalProj_mem_orthogonal hι x w

omit [FiniteDimensional ℝ E_N] in
@[simp]
theorem normalProj_apply_of_mem_normalSpace
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (x : M) {w : TangentSpace I_N (ι x)} (hw : w ∈ normalSpace (I_M := I_M) g_N ι x) :
    normalProj g_M g_N ι x w = w :=
  normalProj_apply_of_mem_orthogonal x hw

omit [FiniteDimensional ℝ E_N] in
@[simp]
theorem tangentProj_apply_of_mem_normalSpace
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (x : M) {w : TangentSpace I_N (ι x)} (hw : w ∈ normalSpace (I_M := I_M) g_N ι x) :
    tangentProj g_M g_N ι x w = 0 :=
  tangentProj_apply_of_mem_orthogonal x hw

omit [FiniteDimensional ℝ E_N] in
@[simp]
theorem tangentRetract_apply_of_mem_normalSpace
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (x : M) {w : TangentSpace I_N (ι x)} (hw : w ∈ normalSpace (I_M := I_M) g_N ι x) :
    tangentRetract g_M g_N ι x w = 0 :=
  tangentRetract_apply_of_mem_orthogonal x hw

omit [FiniteDimensional ℝ E_M] in
theorem eq_zero_of_mem_normalSpace_of_forall_apply_eq_zero
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M)
    {w : TangentSpace I_N (ι x)} (hw : w ∈ normalSpace (I_M := I_M) g_N ι x)
    (hpair : ∀ η ∈ normalSpace (I_M := I_M) g_N ι x, g_N (ι x) w η = 0) : w = 0 :=
  congrArg Subtype.val ((normalSpace_nondegenerate hι x).1 ⟨w, hw⟩ fun ⟨η, hη⟩ ↦ hpair η hη)

/-- Smooth map packaging an immersion `ι : M → N`. -/
abbrev immersionMap {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) : C^∞⟮I_M, M; I_N, N⟯ :=
  ⟨ι, hι.contMDiff⟩

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] in
@[simp]
theorem immersionMap_apply {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    immersionMap hι x = ι x := rfl

end NondegNormal

end SubmanifoldBasic

section SubmanifoldGeom

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]

/-- Differentiability at `x` of a section `s : Π y : M, T_{ι y} N` along `ι`. -/
abbrev PullbackMDiffAt
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (s : Π y : M, TangentSpace I_N (ι y)) (x : M) : Prop :=
  MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
    (fun y ↦ TotalSpace.mk' E_N
      (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (s y)) x

/-- The pullback Levi-Civita connection `(ι^* ∇̄)_u s` on sections `s : Π y : M, T_{ι y} N`. -/
@[expose] def ambientCov {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (s : Π y : M, TangentSpace I_N (ι y)) (x : M) :
    TangentSpace I_M x →L[ℝ] TangentSpace I_N (ι x) :=
  g_N.leviCivitaConnection.pullback I_M (immersionMap hι) s x

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_def {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (s : Π y : M, TangentSpace I_N (ι y)) (x : M) (u : TangentSpace I_M x) :
    ambientCov hι s x u =
      (g_N.leviCivitaConnection.pullback I_M (immersionMap hι) s x u : TangentSpace I_N (ι x)) :=
  rfl

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_congr_of_eventuallyEq
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {s₁ s₂ : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs₁ : PullbackMDiffAt hι s₁ x) (hs₂ : PullbackMDiffAt hι s₂ x) (heq : s₁ =ᶠ[𝓝 x] s₂) :
    ambientCov hι s₁ x = ambientCov hι s₂ x :=
  (g_N.leviCivitaConnection.pullback I_M
    (immersionMap hι)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hs₁ hs₂ Filter.univ_mem heq

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_add
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {s₁ s₂ : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs₁ : PullbackMDiffAt hι s₁ x) (hs₂ : PullbackMDiffAt hι s₂ x) :
    ambientCov hι (fun y ↦ s₁ y + s₂ y) x = ambientCov hι s₁ x + ambientCov hι s₂ x :=
  (g_N.leviCivitaConnection.pullback I_M
    (immersionMap hι)).isCovariantDerivativeOnUniv.add hs₁ hs₂ (Set.mem_univ x)

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_smul_section
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {c : M → ℝ} {s : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hc : MDiffAt c x) (hs : PullbackMDiffAt hι s x) :
    ambientCov hι (fun y ↦ c y • s y) x =
      c x • ambientCov hι s x + (mvfderiv I_M c x).smulRight (s x) :=
  (g_N.leviCivitaConnection.pullback I_M
    (immersionMap hι)).isCovariantDerivativeOnUniv.leibniz hs hc (Set.mem_univ x)

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_sum
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {κ : Type*} {t : Finset κ}
    {s : κ → Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs : ∀ i ∈ t, PullbackMDiffAt hι (s i) x) :
    ambientCov hι (fun y ↦ ∑ i ∈ t, s i y) x = ∑ i ∈ t, ambientCov hι (s i) x := by
  let cov := g_N.leviCivitaConnection.pullback I_M (immersionMap hι)
  let s' : κ → Π y : M, ((immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun i y ↦ s i y
  have heq : (fun y ↦ ∑ i ∈ t, s' i y) = ∑ i ∈ t, s' i :=
    funext fun y ↦ (Finset.sum_apply y t s').symm
  change cov (fun y ↦ ∑ i ∈ t, s' i y) x = ∑ i ∈ t, cov (s' i) x
  rw [heq]
  exact TauCeti.Manifold.covariantDerivative_sum cov.isCovariantDerivativeOnUniv
    (Set.mem_univ x) hs

private lemma mvfderiv_sum {𝕜₀ E₀ H₀ M₀ F₀ κ : Type*} [NontriviallyNormedField 𝕜₀]
    [NormedAddCommGroup E₀] [NormedSpace 𝕜₀ E₀] [TopologicalSpace H₀]
    {I₀ : ModelWithCorners 𝕜₀ E₀ H₀} [TopologicalSpace M₀] [ChartedSpace H₀ M₀]
    [NormedAddCommGroup F₀] [NormedSpace 𝕜₀ F₀]
    {t : Finset κ} {f : κ → M₀ → F₀} {x : M₀} (hf : ∀ i ∈ t, MDiffAt (f i) x) :
    mvfderiv I₀ (fun y ↦ ∑ i ∈ t, f i y) x = ∑ i ∈ t, mvfderiv I₀ (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert i s hi ih =>
    have hfi : MDiffAt (f i) x := hf i (Finset.mem_insert_self i s)
    have hfs : MDiffAt (fun y ↦ ∑ j ∈ s, f j y) x :=
      (MDifferentiableAt.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (Finset.sum_apply y s f).symm)
    have hfn : (fun y ↦ ∑ j ∈ insert i s, f j y) = f i + fun y ↦ ∑ j ∈ s, f j y :=
      funext fun y ↦ Finset.sum_insert hi
    rw [hfn, mvfderiv_add hfi hfs, Finset.sum_insert hi,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

omit [FiniteDimensional ℝ E_M] in
/-- On a pulled-back ambient vector field `σ ∘ ι`, `ambientCov` satisfies
`(ι^* ∇̄)_u (σ ∘ ι) = ∇̄_{dι_x u} σ`. -/
theorem ambientCov_comp_apply {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {σ : Π z : N, TangentSpace I_N z} {x : M}
    (hσ : MDiffAt (T% σ) (ι x)) (u : TangentSpace I_M x) :
    ambientCov hι (fun y ↦ σ (ι y)) x u =
      g_N.leviCivitaConnection σ (ι x) (mfderiv I_M I_N ι x u) :=
  CovariantDerivative.pullback_comp_apply g_N.leviCivitaConnection (immersionMap hι)
    (hι.mdifferentiableAt x) hσ u

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] in
private lemma mdifferentiableAt_pullback_from_target
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {σ : Π z : N, TangentSpace I_N z} {x : M}
    (hσ : MDiffAt (T% σ) (ι x)) :
    PullbackMDiffAt hι (fun y ↦ σ (ι y)) x := by
  let s : Π y : M, ((immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ σ (ι y)
  change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
    (fun y ↦ TotalSpace.mk' E_N
      (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (s y)) x
  rw [mdifferentiableAt_section (IB := I_M) (F := E_N)
    (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (s := s)]
  exact ((mdifferentiableAt_section (IB := I_N) (F := E_N) (s := σ)).mp hσ).comp x
    (hι.mdifferentiableAt x)

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] in
/-- Differentiability of a pushed-forward tangent vector field `y ↦ dι_y (Y y)` along `ι`. -/
theorem mdifferentiableAt_mfderiv_pullback
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) :
    PullbackMDiffAt hι (fun y ↦ mfderiv I_M I_N ι y (Y y)) x := by
  have hman : IsManifold I_M (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hmanN : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  let ψ : M → E_N := extChartAt I_N (ι x) ∘ ι
  have hmem_chart : ι x ∈ (chartAt H_N (ι x)).source := mem_chart_source H_N (ι x)
  have hmem_base : ι x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
  have hι2 : ContMDiffAt I_M I_N 2 ι x := (hι.contMDiff x).of_le (by simp)
  have hψ : ContMDiffAt I_M 𝓘(ℝ, E_N) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem_chart).comp x hι2
  have h_eq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I_M y,
      e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y w) = mvfderiv I_M ψ y w := by
    filter_upwards [hι2.continuousAt.preimage_mem_nhds
        ((chartAt H_N (ι x)).open_source.mem_nhds hmem_chart)] with y hyc w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hyc) (hι.mdifferentiableAt y) w).symm
  have hψY := TauCeti.mdifferentiableAt_mvfderiv_apply hψ (by simp) hY
  let s : Π y : M, ((immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N ι y (Y y)
  change MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
    (fun y ↦ TotalSpace.mk' E_N
      (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (s y)) x
  rw [mdifferentiableAt_section]
  refine hψY.congr_of_eventuallyEq ?_
  filter_upwards [h_eq, hι2.continuousAt.preimage_mem_nhds
    (e_N.open_baseSet.mem_nhds hmem_base)] with y hy hyb
  change (e_N ⟨ι y, mfderiv I_M I_N ι y (Y y)⟩).2 = mvfderiv I_M ψ y (Y y)
  rw [← e_N.continuousLinearMapAt_apply_of_mem ℝ hyb, hy (Y y)]

omit [FiniteDimensional ℝ E_M] in
/-- Metric compatibility of `ambientCov hι` with `g_N` on differentiable pullback sections. -/
theorem ambientCov_metric_mvfderiv
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {s₁ s₂ : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs₁ : PullbackMDiffAt hι s₁ x) (hs₂ : PullbackMDiffAt hι s₂ x)
    (u : TangentSpace I_M x) :
    mvfderiv I_M (fun y ↦ g_N (ι y) (s₁ y) (s₂ y)) x u =
      g_N (ι x) (ambientCov hι s₁ x u) (s₂ x) + g_N (ι x) (s₁ x) (ambientCov hι s₂ x u) := by
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let e := trivializationAt E_N (TangentSpace I_N) (ι x)
  let b := Module.finBasis ℝ E_N
  have hx : ι x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N (TangentSpace I_N) (ι x)
  have hc (s : Π y : M, TangentSpace I_N (ι y)) (hs : PullbackMDiffAt hι s x)
      (i : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun y ↦ b.repr (e.continuousLinearMapAt ℝ (ι y) (s y)) i) x := by
    have hclm : MDiffAt (fun y ↦ e.continuousLinearMapAt ℝ (ι y) (s y)) x := by
      refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
        (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        (s := s)).mp hs).congr_of_eventuallyEq ?_
      filter_upwards [hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hx)] with y hy
      exact e.continuousLinearMapAt_apply_of_mem ℝ hy (s y)
    have hcoord : (fun y ↦ b.repr (e.continuousLinearMapAt ℝ (ι y) (s y)) i) =
        fun y ↦ b.coord i (e.continuousLinearMapAt ℝ (ι y) (s y)) := rfl
    rw [hcoord]
    exact (LinearMap.toContinuousLinearMap (b.coord i)).mdifferentiableAt.comp x hclm
  have hfrN (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (e.localFrame b i)) (ι x) :=
    ((e.contMDiffOn_localFrame_baseSet 1 b i).mdifferentiableOn one_ne_zero).mdifferentiableAt
      (e.open_baseSet.mem_nhds hx)
  let fr : Fin (Module.finrank ℝ E_N) → Π y : M, TangentSpace I_N (ι y) :=
    fun i y ↦ e.localFrame b i (ι y)
  have hfrM (i : Fin (Module.finrank ℝ E_N)) : PullbackMDiffAt hι (fr i) x :=
    mdifferentiableAt_pullback_from_target hι (hfrN i)
  let c₁ (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b.repr (e.continuousLinearMapAt ℝ (ι y) (s₁ y)) i
  let c₂ (j : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
    b.repr (e.continuousLinearMapAt ℝ (ι y) (s₂ y)) j
  have hsum (s : Π y : M, TangentSpace I_N (ι y)) :
      ∀ᶠ y in 𝓝 x, s y = ∑ i, b.repr (e.continuousLinearMapAt ℝ (ι y) (s y)) i • fr i y := by
    filter_upwards [hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (e.open_baseSet.mem_nhds hx)] with y hy
    dsimp only [fr]
    exact b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hy (s y)
  have hev₁ := hsum s₁; have hev₂ := hsum s₂
  have hmetric := g_N.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  have hgfr (i j : Fin (Module.finrank ℝ E_N)) :
      mvfderiv I_M (fun y ↦ g_N (ι y) (fr i y) (fr j y)) x u =
        g_N (ι x) (ambientCov hι (fr i) x u) (fr j x) +
          g_N (ι x) (fr i x) (ambientCov hι (fr j) x u) := by
    have hcomp := mvfderiv_comp_apply x
      (g_N.mdifferentiableAt_apply (hfrN i) (hfrN j)) (hι.mdifferentiableAt x) u
    rw [ambientCov_comp_apply hι (hfrN i) u, ambientCov_comp_apply hι (hfrN j) u]
    exact hcomp.trans (hmetric.mvfderiv_eq (hfrN i) (hfrN j) (mfderiv I_M I_N ι x u))
  have hcov_expand (s : Π y : M, TangentSpace I_N (ι y)) (hs : PullbackMDiffAt hι s x) :
      ambientCov hι s x u =
        ∑ i, (b.repr (e.continuousLinearMapAt ℝ (ι x) (s x)) i • ambientCov hι (fr i) x u +
          mvfderiv I_M (fun y ↦ b.repr (e.continuousLinearMapAt ℝ (ι y) (s y)) i) x u •
            fr i x) := by
    let c (i : Fin (Module.finrank ℝ E_N)) (y : M) : ℝ :=
      b.repr (e.continuousLinearMapAt ℝ (ι y) (s y)) i
    have hterm_md (i : Fin (Module.finrank ℝ E_N)) :
        PullbackMDiffAt hι (fun y ↦ c i y • fr i y) x :=
      (hc s hs i).smul_section (I := I_M) (F := E_N)
        (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) (hfrM i)
    have hsum_md : PullbackMDiffAt hι (fun y ↦ ∑ i, c i y • fr i y) x :=
      MDifferentiableAt.sum_section (I := I_M) (F := E_N)
        (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _))
        fun i _ ↦ hterm_md i
    rw [ambientCov_congr_of_eventuallyEq hι hs hsum_md (hsum s),
      ambientCov_sum hι (fun i _ ↦ hterm_md i), sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ambientCov_smul_section hι (hc s hs i) (hfrM i), add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply]
  have hf_eq : (fun y ↦ g_N (ι y) (s₁ y) (s₂ y)) =ᶠ[𝓝 x]
      fun y ↦ ∑ i, ∑ j, (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y) := by
    filter_upwards [hev₁, hev₂] with y hy₁ hy₂
    conv_lhs => rw [hy₁, hy₂]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
      map_smul, smul_apply, smul_eq_mul, Finset.mul_sum, c₁, c₂]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm_diff (i j : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun y ↦ (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x :=
    ((hc s₁ hs₁ i).mul (hc s₂ hs₂ j)).mul
      ((g_N.mdifferentiableAt_apply (hfrN i) (hfrN j)).comp x (hι.mdifferentiableAt x))
  have hinner_diff (i : Fin (Module.finrank ℝ E_N)) :
      MDiffAt (fun y ↦ ∑ j, (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x := by
    let g_fn : Fin (Module.finrank ℝ E_N) → M → ℝ :=
      fun j y ↦ (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)
    exact (MDifferentiableAt.sum fun j _ ↦ hterm_diff i j).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ (Finset.sum_apply y Finset.univ g_fn).symm)
  rw [hf_eq.mvfderiv_eq, mvfderiv_sum fun i _ ↦ hinner_diff i, sum_apply]
  have hcov₁' : ambientCov hι s₁ x u =
      ∑ i, (c₁ i x • ambientCov hι (fr i) x u + mvfderiv I_M (c₁ i) x u • fr i x) :=
    hcov_expand s₁ hs₁
  have hcov₂' : ambientCov hι s₂ x u =
      ∑ j, (c₂ j x • ambientCov hι (fr j) x u + mvfderiv I_M (c₂ j) x u • fr j x) :=
    hcov_expand s₂ hs₂
  have hs₁x : s₁ x = ∑ i, c₁ i x • fr i x := hev₁.self_of_nhds
  have hs₂x : s₂ x = ∑ j, c₂ j x • fr j x := hev₂.self_of_nhds
  rw [hcov₁', hcov₂']
  conv_rhs => rw [hs₁x, hs₂x]
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_add, add_apply, map_smul, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  have hsub_sum : ∀ i,
      mvfderiv I_M (fun y ↦ ∑ j, (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x u =
        ∑ j, mvfderiv I_M (fun y ↦ (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x u :=
    fun i ↦ by rw [mvfderiv_sum fun j _ ↦ hterm_diff i j, sum_apply]
  simp_rw [hsub_sum]
  have hterm (i j : Fin (Module.finrank ℝ E_N)) :
      mvfderiv I_M (fun y ↦ (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x u =
        (c₁ i x * mvfderiv I_M (c₂ j) x u + mvfderiv I_M (c₁ i) x u * c₂ j x) *
          g_N (ι x) (fr i x) (fr j x) +
        c₁ i x * c₂ j x * (g_N (ι x) (ambientCov hι (fr i) x u) (fr j x) +
          g_N (ι x) (fr i x) (ambientCov hι (fr j) x u)) := by
    have hc₁ : MDiffAt (c₁ i) x := hc s₁ hs₁ i
    have hc₂ : MDiffAt (c₂ j) x := hc s₂ hs₂ j
    have hcc := hc₁.hasMFDerivAt.mul hc₂.hasMFDerivAt
    have hg_md : MDiffAt (fun y ↦ g_N (ι y) (fr i y) (fr j y)) x :=
      (g_N.mdifferentiableAt_apply (hfrN i) (hfrN j)).comp x (hι.mdifferentiableAt x)
    have hmul := hcc.mul hg_md.hasMFDerivAt
    have hmf : mvfderiv I_M (fun y ↦ (c₁ i y * c₂ j y) * g_N (ι y) (fr i y) (fr j y)) x u =
        (mfderiv I_M 𝓘(ℝ, ℝ) (c₁ i * c₂ j * fun y ↦ g_N (ι y) (fr i y) (fr j y)) x) u := rfl
    rw [hmf, hmul.mfderiv]
    simp only [Pi.mul_apply]
    change (c₁ i x * c₂ j x) * mvfderiv I_M (fun y ↦ g_N (ι y) (fr i y) (fr j y)) x u +
        g_N (ι x) (fr i x) (fr j x) *
          (c₁ i x * mvfderiv I_M (c₂ j) x u + c₂ j x * mvfderiv I_M (c₁ i) x u) = _
    rw [hgfr i j]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Torsion symmetry of `ambientCov` on pushed-forward tangent fields:
`ambientCov (dι Y) x (X x) - ambientCov (dι X) x (Y x) = dι_x ([X, Y]_x)`. -/
theorem ambientCov_sub_comm
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {X Y : Π y : M, TangentSpace I_M y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (Y y)) x (X x) -
      ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (X y)) x (Y x) =
      mfderiv I_M I_N ι x (mlieBracket I_M X Y x) := by
  have : IsManifold I_M 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N 2 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_M (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N (minSmoothness ℝ 2) N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let e_N := trivializationAt E_N (TangentSpace I_N) (ι x)
  have hmem_chart : ι x ∈ (chartAt H_N (ι x)).source := mem_chart_source H_N (ι x)
  have hmem_base : ι x ∈ e_N.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
  have hmem_ext : ι x ∈ (extChartAt I_N (ι x)).source := by rwa [extChartAt_source]
  let ψ : M → E_N := extChartAt I_N (ι x) ∘ ι
  have hι2 : ContMDiffAt I_M I_N 2 ι x := (hι.contMDiff x).of_le (by simp)
  have hψ : ContMDiffAt I_M 𝓘(ℝ, E_N) 2 ψ x :=
    (contMDiffAt_extChartAt' (I := I_N) (n := 2) hmem_chart).comp x hι2
  have h_eq : ∀ᶠ y in 𝓝 x, ∀ w : TangentSpace I_M y,
      e_N.continuousLinearMapAt ℝ (ι y) (mfderiv I_M I_N ι y w) = mvfderiv I_M ψ y w := by
    filter_upwards [hι2.continuousAt.preimage_mem_nhds
        ((chartAt H_N (ι x)).open_source.mem_nhds hmem_chart)] with y hyc w
    rw [TangentBundle.continuousLinearMapAt_trivializationAt hyc]
    exact (mfderiv_comp_apply y (mdifferentiableAt_extChartAt hyc) (hι.mdifferentiableAt y) w).symm
  have hlie := mvfderiv_mlieBracket hψ (by simp) hX hY
  have htor : g_N.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g_N.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hcomm := christoffelMap_comm htor (Module.finBasis ℝ E_N) (ι x) hmem_ext
    (mvfderiv I_M ψ x (Y x)) (mvfderiv I_M ψ x (X x))
  have hcomp : e_N.continuousLinearMapAt ℝ (ι x)
      (mfderiv I_M I_N ι x (mlieBracket I_M X Y x)) = mvfderiv I_M ψ x (mlieBracket I_M X Y x) :=
    h_eq.self_of_nhds _
  let dX : Π y : M, ((immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N ι y (X y)
  let dY : Π y : M, ((immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun y ↦ mfderiv I_M I_N ι y (Y y)
  have hsX : PullbackMDiffAt hι dX x := mdifferentiableAt_mfderiv_pullback hι hX
  have hsY : PullbackMDiffAt hι dY x := mdifferentiableAt_mfderiv_pullback hι hY
  apply (e_N.continuousLinearEquivAt ℝ (ι x) hmem_base).injective
  rw [Bundle.Trivialization.coe_continuousLinearEquivAt_eq _ hmem_base, map_sub]
  change e_N.continuousLinearMapAt ℝ (immersionMap hι x)
      (g_N.leviCivitaConnection.pullback I_M (immersionMap hι) dY x (X x)) -
    e_N.continuousLinearMapAt ℝ (immersionMap hι x)
      (g_N.leviCivitaConnection.pullback I_M (immersionMap hι) dX x (Y x)) = _
  have heqY : (fun y ↦ e_N.continuousLinearMapAt ℝ (immersionMap hι y)
        (mfderiv I_M I_N ι y (Y y))) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I_M ψ y (Y y) := h_eq.mono fun y hy ↦ hy (Y y)
  have heqX : (fun y ↦ e_N.continuousLinearMapAt ℝ (immersionMap hι y)
        (mfderiv I_M I_N ι y (X y))) =ᶠ[𝓝 x]
      fun y ↦ mvfderiv I_M ψ y (X y) := h_eq.mono fun y hy ↦ hy (X y)
  have hsxY : e_N.continuousLinearMapAt ℝ (immersionMap hι x) (mfderiv I_M I_N ι x (Y x)) =
      mvfderiv I_M ψ x (Y x) := h_eq.self_of_nhds (Y x)
  have hsxX : e_N.continuousLinearMapAt ℝ (immersionMap hι x) (mfderiv I_M I_N ι x (X x)) =
      mvfderiv I_M ψ x (X x) := h_eq.self_of_nhds (X x)
  have hsxX' : e_N.continuousLinearMapAt ℝ (immersionMap hι x)
        (mfderiv I_M I_N (⇑(immersionMap hι)) x (X x)) =
      mvfderiv I_M ψ x (X x) := h_eq.self_of_nhds (X x)
  have hsxY' : e_N.continuousLinearMapAt ℝ (immersionMap hι x)
        (mfderiv I_M I_N (⇑(immersionMap hι)) x (Y x)) =
      mvfderiv I_M ψ x (Y x) := h_eq.self_of_nhds (Y x)
  rw [CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply
      g_N.leviCivitaConnection (immersionMap hι) e_N hmem_base (hι.mdifferentiableAt x) hsY (X x),
    CovariantDerivative.continuousLinearMapAt_pullback_tangentSpace_apply
      g_N.leviCivitaConnection (immersionMap hι) e_N hmem_base (hι.mdifferentiableAt x) hsX (Y x)]
  dsimp only [dX, dY]
  rw [heqY.mvfderiv_eq, heqX.mvfderiv_eq, hsxY, hsxX, hsxX', hsxY']
  simp only [immersionMap_apply]
  rw [hcomm, hcomp, hlie]
  abel

/-- Pointwise differentiability of `tangentRetract` on a differentiable pullback section. -/
theorem mdifferentiableAt_tangentRetract_apply
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs : PullbackMDiffAt hι s x) :
    MDiffAt (T% fun y ↦ tangentRetract g_M g_N ι y (s y)) x := by
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle 1 E_M (TangentSpace I_M : M → Type _) I_M :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle 1 E_N (TangentSpace I_N : N → Type _) I_N :=
    ContMDiffVectorBundle.of_le (n := ∞) (by simp)
  let Φ : Π y : M, TangentSpace I_M y →L[ℝ] ℝ :=
    fun y ↦ (g_N (ι y) (s y)).comp (mfderiv I_M I_N ι y)
  have hΦ : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] ℝ))
      (fun y ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] ℝ) y (Φ y)) x := by
    let eM := trivializationAt E_M (TangentSpace I_M : M → Type _) x
    let eR := trivializationAt ℝ (Trivial M ℝ) x
    let eh := eM.continuousLinearMap (RingHom.id ℝ) eR
    have hxM : x ∈ eM.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hxR : x ∈ eR.baseSet := mem_univ x
    have hxh : TotalSpace.mk' (E_M →L[ℝ] ℝ)
        (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] Trivial M ℝ z) x (Φ x) ∈ eh.source :=
      eh.mem_source.mpr ⟨hxM, hxR⟩
    rw [eh.mdifferentiableAt_totalSpace_iff I_M (f := fun y ↦ TotalSpace.mk' (E_M →L[ℝ] ℝ)
      (E := fun z : M ↦ TangentSpace I_M z →L[ℝ] Trivial M ℝ z) y (Φ y)) hxh]
    refine ⟨mdifferentiableAt_id, ?_⟩
    let bM := Module.finBasis ℝ E_M
    let eN := trivializationAt E_N (TangentSpace I_N) (ι x)
    let bN := Module.finBasis ℝ E_N
    have hxN : ι x ∈ eN.baseSet := FiberBundle.mem_baseSet_trivializationAt E_N _ (ι x)
    have hfrN (i : Fin (Module.finrank ℝ E_N)) : MDiffAt (T% (eN.localFrame bN i)) (ι x) :=
      ((eN.contMDiffOn_localFrame_baseSet 1 bN i).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (eN.open_baseSet.mem_nhds hxN)
    have hfrM (j : Fin (Module.finrank ℝ E_M)) : MDiffAt (T% (eM.localFrame bM j)) x :=
      ((eM.contMDiffOn_localFrame_baseSet 1 bM j).mdifferentiableOn one_ne_zero).mdifferentiableAt
        (eM.open_baseSet.mem_nhds hxM)
    have hc (i : Fin (Module.finrank ℝ E_N)) :
        MDiffAt (fun y ↦ bN.repr (eN.continuousLinearMapAt ℝ (ι y) (s y)) i) x := by
      have hclm : MDiffAt (fun y ↦ eN.continuousLinearMapAt ℝ (ι y) (s y)) x := by
        refine ((mdifferentiableAt_section (IB := I_M) (F := E_N)
          (E := (immersionMap hι : M → N) *ᵖ (TangentSpace I_N : N → Type _))
          (s := s)).mp hs).congr_of_eventuallyEq ?_
        filter_upwards [hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
          (eN.open_baseSet.mem_nhds hxN)] with y hy
        exact eN.continuousLinearMapAt_apply_of_mem ℝ hy (s y : TangentSpace I_N (ι y))
      have hcoord : (fun y ↦ bN.repr (eN.continuousLinearMapAt ℝ (ι y) (s y)) i) =
          fun y ↦ bN.coord i (eN.continuousLinearMapAt ℝ (ι y) (s y)) := rfl
      rw [hcoord]
      exact (LinearMap.toContinuousLinearMap (bN.coord i)).mdifferentiableAt.comp x hclm
    have hιM : ∀ j, MDifferentiableAt I_M I_N.tangent
        (fun y ↦ TotalSpace.mk' E_N (E := TangentSpace I_N) (ι y)
          (mfderiv I_M I_N ι y (eM.localFrame bM j y))) x :=
      fun j ↦ ((hι.contMDiff.contMDiff_tangentMap
        (show (1 : ℕ∞ω) + 1 ≤ ∞ by simp)).mdifferentiable one_ne_zero _).comp x (hfrM j)
    have hgN_d : MDiffAt (fun y ↦ TotalSpace.mk' (E_N →L[ℝ] E_N →L[ℝ] ℝ)
        (E := fun z : N ↦ TangentSpace I_N z →L[ℝ] TangentSpace I_N z →L[ℝ]
          Bundle.Trivial N ℝ z)
        (ι y) (g_N (ι y))) x :=
      (g_N.contMDiff.mdifferentiable (by simp) (ι x)).comp x (hι.mdifferentiableAt x)
    have hpair (i : Fin (Module.finrank ℝ E_N)) (j : Fin (Module.finrank ℝ E_M)) :
        MDiffAt (fun y ↦ g_N (ι y) (eN.localFrame bN i (ι y))
          (mfderiv I_M I_N ι y (eM.localFrame bM j y))) x := by
      have hsec := hgN_d.clm_bundle_apply₂ (F₃ := ℝ) (E₃ := Bundle.Trivial N ℝ)
        ((hfrN i).comp x (hι.mdifferentiableAt x)) (hιM j)
      exact ((mdifferentiableAt_totalSpace I_N (IM := I_M) _).1 hsec).2
    have hcoord (j : Fin (Module.finrank ℝ E_M)) :
        MDiffAt (fun y ↦ (eh ⟨y, Φ y⟩).2 (bM j)) x := by
      let p_fn : Fin (Module.finrank ℝ E_N) → M → ℝ := fun i y ↦
        bN.repr (eN.continuousLinearMapAt ℝ (ι y) (s y)) i *
          g_N (ι y) (eN.localFrame bN i (ι y)) (mfderiv I_M I_N ι y (eM.localFrame bM j y))
      have hsum_p : MDiffAt (fun y ↦ ∑ i, p_fn i y) x :=
        (MDifferentiableAt.sum (t := Finset.univ) fun i _ ↦
          (hc i).mul (hpair i j)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (Finset.sum_apply y Finset.univ p_fn).symm)
      refine hsum_p.congr_of_eventuallyEq ?_
      filter_upwards [eM.open_baseSet.mem_nhds hxM,
        hι.contMDiff.continuous.continuousAt.preimage_mem_nhds
          (eN.open_baseSet.mem_nhds hxN)] with y hyM hyN
      have hsy : s y = ∑ i, bN.repr (eN.continuousLinearMapAt ℝ (ι y) (s y)) i •
          eN.localFrame bN i (ι y) :=
        bN.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := eN) hyN (s y)
      change (eh ⟨y, Φ y⟩).2 (bM j) =
        ∑ i, bN.repr (eN.continuousLinearMapAt ℝ (ι y) (s y)) i *
          g_N (ι y) (eN.localFrame bN i (ι y)) (mfderiv I_M I_N ι y (eM.localFrame bM j y))
      simp only [eh, Bundle.Trivialization.continuousLinearMap_apply,
        TauCeti.Manifold.symmL_basis_eq_localFrame bM hyM, Φ, ContinuousLinearMap.comp_apply]
      rw [eR.continuousLinearMapAt_apply_of_mem ℝ (mem_univ y)]
      change g_N (ι y) (s y) (mfderiv I_M I_N ι y (eM.localFrame bM j y)) = _
      conv_lhs => rw [hsy]
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply,
        map_smul, smul_apply, smul_eq_mul]
    let term : Fin (Module.finrank ℝ E_M) → M → (E_M →L[ℝ] ℝ) :=
      fun j y ↦ (LinearMap.toContinuousLinearMap (bM.coord j)).smulRight ((eh ⟨y, Φ y⟩).2 (bM j))
    have hsum : MDiffAt (fun y ↦ ∑ j, term j y) x :=
      (MDifferentiableAt.sum fun j _ ↦
        (ContinuousLinearMap.smulRightL ℝ E_M ℝ
          (LinearMap.toContinuousLinearMap (bM.coord j))).mdifferentiableAt.comp x
          (hcoord j)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ (Finset.sum_apply y Finset.univ term).symm)
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [eM.open_baseSet.mem_nhds hxM] with y _
    refine ContinuousLinearMap.coe_injective (bM.ext fun j ↦ ?_)
    simp [term, Finsupp.single_apply]
  have hinv : MDiffAt (fun y ↦ TotalSpace.mk' ((E_M →L[ℝ] ℝ) →L[ℝ] E_M)
      (E := fun z : M ↦ (TangentSpace I_M z →L[ℝ] ℝ) →L[ℝ] TangentSpace I_M z) y
      (g_M y).inverse) x :=
    g_M.contMDiff_inverse.mdifferentiable (by simp) x
  exact (hinv.clm_bundle_apply hΦ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
    congrArg (TotalSpace.mk' E_M y) (by rw [tangentRetract_def]; rfl))

/-- The bilinear **second fundamental form** `h(x)(u, v) ∈ normalSpace g_N ι x` of a
pseudo-Riemannian isometric immersion `ι : (M, g_M) → (N, g_N)`. -/
def sff (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N)
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v : TangentSpace I_M x) :
    TangentSpace I_N (ι x) :=
  normalProj g_M g_N ι x
    (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (FiberBundle.extend E_M v y)) x u)

omit [FiniteDimensional ℝ E_M] in
theorem sff_def (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N)
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v : TangentSpace I_M x) :
    sff g_M g_N ι hι x u v =
      normalProj g_M g_N ι x
        (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (FiberBundle.extend E_M v y)) x u) := by
  rfl

theorem sff_mem_normalSpace {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v : TangentSpace I_M x) :
    sff g_M g_N ι hι x u v ∈ normalSpace (I_M := I_M) g_N ι x :=
  normalProj_mem_normalSpace hι x _

@[simp]
theorem apply_mfderiv_sff_eq_zero {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v w : TangentSpace I_M x) :
    g_N (ι x) (mfderiv I_M I_N ι x w) (sff g_M g_N ι hι x u v) = 0 :=
  (mem_normalSpace_iff g_N ι x _).mp (sff_mem_normalSpace hι x u v) w

@[simp]
theorem apply_sff_mfderiv_eq_zero {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v w : TangentSpace I_M x) :
    g_N (ι x) (sff g_M g_N ι hι x u v) (mfderiv I_M I_N ι x w) = 0 := by
  rw [g_N.apply_comm, apply_mfderiv_sff_eq_zero]

theorem sff_eq_normalProj_of_section
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) (u : TangentSpace I_M x) :
    sff g_M g_N ι hι x u (V x) =
      normalProj g_M g_N ι x (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u) := by
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  let W : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M (V x)
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I_M E_M (V x)
  have h1 := ambientCov_sub_comm hι hU hW
  have h2 := ambientCov_sub_comm hι hU hV
  simp only [U, W, FiberBundle.extend_apply_self] at h1 h2
  have hdiff : ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (W y)) x u -
      ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u =
      mfderiv I_M I_N ι x (mlieBracket I_M U W x - mlieBracket I_M U V x) := by
    rw [map_sub, ← h1, ← h2]; abel
  have hproj : normalProj g_M g_N ι x
      (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (W y)) x u -
        ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u) = 0 := by
    rw [hdiff, normalProj_apply_mfderiv hι]
  rw [map_sub, sub_eq_zero] at hproj
  exact hproj

theorem sff_symm {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v : TangentSpace I_M x) :
    sff g_M g_N ι hι x u v = sff g_M g_N ι hι x v u := by
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M v
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
  have hsub := ambientCov_sub_comm hι hU hV
  simp only [U, V, FiberBundle.extend_apply_self] at hsub
  have hproj := congrArg (normalProj g_M g_N ι x) hsub
  rw [map_sub, normalProj_apply_mfderiv hι, sub_eq_zero] at hproj
  exact hproj

/-- **Gauss formula (1.32)** for pseudo-Riemannian isometric immersions:
`∇̄_u (dι V) = dι_x (∇_u V) + h(x)(u, V x)`. -/
theorem ambientCov_mfderiv_eq_add_sff
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) {x : M}
    {V : Π y : M, TangentSpace I_M y} (hV : MDiffAt (T% V) x) (u : TangentSpace I_M x) :
    ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u =
      mfderiv I_M I_N ι x (g_M.leviCivitaConnection V x u) + sff g_M g_N ι hι x u (V x) := by
  let U : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M u
  have hU : MDiffAt (T% U) x := FiberBundle.mdifferentiableAt_extend I_M E_M u
  have htan : tangentRetract g_M g_N ι x
      (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u) =
      g_M.leviCivitaConnection V x u := by
    refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun w ↦ ?_)
    change g_M x (tangentRetract g_M g_N ι x
      (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u) -
      g_M.leviCivitaConnection V x u) w = 0
    let W : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M w
    have hW : MDiffAt (T% W) x := FiberBundle.mdifferentiableAt_extend I_M E_M w
    have hk := g_M.two_apply_leviCivitaConnection_eq_koszul hU hV hW
    rw [g_M.koszul_apply] at hk
    have hm (A B : Π y : M, TangentSpace I_M y) (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x)
        (v : TangentSpace I_M x) :
        mvfderiv I_M (fun y ↦ g_M y (A y) (B y)) x v =
          g_N (ι x) (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (A y)) x v)
              (mfderiv I_M I_N ι x (B x)) +
            g_N (ι x) (mfderiv I_M I_N ι x (A x))
              (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (B y)) x v) := by
      have heq : (fun y ↦ g_M y (A y) (B y)) =
          fun y ↦ g_N (ι y) (mfderiv I_M I_N ι y (A y)) (mfderiv I_M I_N ι y (B y)) :=
        funext fun y ↦ (hι.apply_mfderiv y (A y) (B y)).symm
      rw [heq]
      exact ambientCov_metric_mvfderiv hι
        (mdifferentiableAt_mfderiv_pullback hι hA) (mdifferentiableAt_mfderiv_pullback hι hB) v
    have hbr (A B C : Π y : M, TangentSpace I_M y)
        (hA : MDiffAt (T% A) x) (hB : MDiffAt (T% B) x) :
        g_M x (mlieBracket I_M A B x) (C x) =
          g_N (ι x) (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (B y)) x (A x))
              (mfderiv I_M I_N ι x (C x)) -
            g_N (ι x) (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (A y)) x (B x))
              (mfderiv I_M I_N ι x (C x)) := by
      rw [← hι.apply_mfderiv x, ← ambientCov_sub_comm hι hA hB, map_sub, sub_apply]
    rw [hm V W hV hW (U x), hm W U hW hU (V x), hm U V hU hV (W x),
      hbr U V W hU hV, hbr U W V hU hW, hbr V W U hV hW] at hk
    simp only [U, W, FiberBundle.extend_apply_self, g_N.apply_comm (ι x) (mfderiv I_M I_N ι x _)]
      at hk
    rw [map_sub, sub_apply, apply_tangentRetract, sub_eq_zero]
    linarith
  have hsum := (tangentProj_add_normalProj (g_M := g_M) (g_N := g_N) (f := ι) x
    (ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (V y)) x u)).symm
  rwa [tangentProj_def, ContinuousLinearMap.comp_apply, htan,
    ← sff_eq_normalProj_of_section hι hV u] at hsum

/-- The bilinear second fundamental form `sffBilin g_M g_N ι hι x`. -/
def sffBilin (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N)
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x →ₗ[ℝ] TangentSpace I_N (ι x) where
  toFun u :=
    { toFun := fun v ↦ sff g_M g_N ι hι x u v
      map_add' := fun v₁ v₂ ↦ by
        rw [sff_symm hι x u (v₁ + v₂), sff_symm hι x u v₁, sff_symm hι x u v₂,
          sff_def, sff_def, sff_def, map_add, map_add]
      map_smul' := fun r v ↦ by
        rw [sff_symm hι x u (r • v), sff_symm hι x u v, sff_def, sff_def, map_smul, map_smul]
        rfl }
  map_add' u₁ u₂ := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, sff_def, map_add]
  map_smul' r u := by
    ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
      sff_def, map_smul]

@[simp]
theorem sffBilin_apply (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)) (ι : M → N)
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (u v : TangentSpace I_M x) :
    sffBilin g_M g_N ι hι x u v = sff g_M g_N ι hι x u v := by rfl

/-- The **shape operator** (Weingarten endomorphism) `A_η : T_x M →ₗ[ℝ] T_x M` associated with
`η : T_{ι x} N`, defined by `g_M x (A_η u) v = g_N (ι x) (h(x)(u, v)) η`. -/
def shapeOp {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (η : TangentSpace I_N (ι x)) :
    TangentSpace I_M x →ₗ[ℝ] TangentSpace I_M x where
  toFun u := (g_M x).toBilinForm.metricSharp (g_M.nondegenerate x)
    ((g_N (ι x)).toBilinForm.flip η ∘ₗ sffBilin g_M g_N ι hι x u)
  map_add' u₁ u₂ := by simp only [map_add, LinearMap.comp_add]
  map_smul' r u := by simp only [map_smul, RingHom.id_apply, LinearMap.comp_smul]

/-- Defining duality **(1.34)**: `g_M(A_η u, v) = g_N(h(u, v), η)`. -/
@[simp]
theorem apply_shapeOp_apply {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (η : TangentSpace I_N (ι x))
    (u v : TangentSpace I_M x) :
    g_M x (shapeOp hι x η u) v = g_N (ι x) (sff g_M g_N ι hι x u v) η := by
  change (g_M x).toBilinForm ((g_M x).toBilinForm.metricSharp (g_M.nondegenerate x)
    ((g_N (ι x)).toBilinForm.flip η ∘ₗ sffBilin g_M g_N ι hι x u)) v = _
  rw [LinearMap.BilinForm.apply_metricSharp_apply, LinearMap.comp_apply]
  rfl

theorem apply_shapeOp_right {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (η : TangentSpace I_N (ι x))
    (u v : TangentSpace I_M x) :
    g_M x u (shapeOp hι x η v) = g_N (ι x) (sff g_M g_N ι hι x u v) η := by
  rw [g_M.apply_comm, apply_shapeOp_apply, sff_symm]

theorem apply_shapeOp_comm {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (η : TangentSpace I_N (ι x))
    (u v : TangentSpace I_M x) :
    g_M x (shapeOp hι x η u) v = g_M x u (shapeOp hι x η v) := by
  rw [apply_shapeOp_apply, apply_shapeOp_right]

@[simp]
theorem shapeOp_zero {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    shapeOp hι x 0 = 0 := by
  ext u; refine (g_M.nondegenerate x).1 _ fun v ↦ ?_
  change g_M x (shapeOp hι x 0 u) v = 0
  rw [apply_shapeOp_apply, map_zero]

@[simp]
theorem shapeOp_normalProj {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) (η : TangentSpace I_N (ι x)) :
    shapeOp hι x (normalProj g_M g_N ι x η) = shapeOp hι x η := by
  ext u; refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun v ↦ ?_)
  change g_M x (shapeOp hι x (normalProj g_M g_N ι x η) u - shapeOp hι x η u) v = 0
  have hdec := (tangentProj_add_normalProj (g_M := g_M) (g_N := g_N) (f := ι) x η).symm
  rw [tangentProj_def, ContinuousLinearMap.comp_apply] at hdec
  rw [map_sub, sub_apply, apply_shapeOp_apply, apply_shapeOp_apply]
  nth_rw 2 [hdec]
  rw [map_add, apply_sff_mfderiv_eq_zero, zero_add, sub_self]

/-- The **normal connection** `∇^⊥_u N = π^⊥ (∇̄_u N)` on normal fields along `ι`. -/
def normalCov {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (Nvec : Π y : M, TangentSpace I_N (ι y)) (x : M) (u : TangentSpace I_M x) :
    TangentSpace I_N (ι x) :=
  normalProj g_M g_N ι x (ambientCov hι Nvec x u)

omit [FiniteDimensional ℝ E_M] in
theorem normalCov_def {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (Nvec : Π y : M, TangentSpace I_N (ι y)) (x : M) (u : TangentSpace I_M x) :
    normalCov hι Nvec x u = normalProj g_M g_N ι x (ambientCov hι Nvec x u) := by rfl

theorem normalCov_mem_normalSpace {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (Nvec : Π y : M, TangentSpace I_N (ι y)) (x : M) (u : TangentSpace I_M x) :
    normalCov hι Nvec x u ∈ normalSpace (I_M := I_M) g_N ι x :=
  normalProj_mem_normalSpace hι x _

/-- **Weingarten formula (1.33)**: for a differentiable normal vector field `Nvec`,
`∇̄_u Nvec = -dι_x (A_{Nvec x} u) + ∇^⊥_u Nvec`. -/
theorem ambientCov_normal_eq {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    {Nvec : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hN : PullbackMDiffAt hι Nvec x)
    (hN_orth : ∀ᶠ y in 𝓝 x, Nvec y ∈ normalSpace (I_M := I_M) g_N ι y)
    (u : TangentSpace I_M x) :
    ambientCov hι Nvec x u =
      -(mfderiv I_M I_N ι x (shapeOp hι x (Nvec x) u)) + normalCov hι Nvec x u := by
  have htan : tangentRetract g_M g_N ι x (ambientCov hι Nvec x u) =
      -(shapeOp hι x (Nvec x) u) := by
    refine sub_eq_zero.mp ((g_M.nondegenerate x).1 _ fun v ↦ ?_)
    change g_M x (tangentRetract g_M g_N ι x (ambientCov hι Nvec x u) -
      -(shapeOp hι x (Nvec x) u)) v = 0
    let V : Π y : M, TangentSpace I_M y := FiberBundle.extend E_M v
    have hV : MDiffAt (T% V) x := FiberBundle.mdifferentiableAt_extend I_M E_M v
    have h0 : (fun y ↦ g_N (ι y) (Nvec y) (mfderiv I_M I_N ι y (V y))) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hN_orth] with y hy
      rw [Pi.zero_apply, g_N.apply_comm]
      exact (mem_normalSpace_iff g_N ι y (Nvec y)).mp hy (V y)
    have hd := ambientCov_metric_mvfderiv hι hN (mdifferentiableAt_mfderiv_pullback hι hV) u
    have h1 : g_N (ι x) (Nvec x)
        (mfderiv I_M I_N ι x (g_M.leviCivitaConnection V x u)) = 0 := by
      rw [g_N.apply_comm]; exact (mem_normalSpace_iff g_N ι x _).mp hN_orth.self_of_nhds _
    rw [h0.mvfderiv_eq, mvfderiv_zero, zero_apply,
      ambientCov_mfderiv_eq_add_sff hι hV u, map_add,
      show V x = v from FiberBundle.extend_apply_self E_M v,
      h1, zero_add, g_N.apply_comm (ι x) (Nvec x),
      ← apply_shapeOp_apply hι x (Nvec x) u v] at hd
    rw [sub_neg_eq_add, map_add, add_apply, apply_tangentRetract]
    linarith [hd]
  have hsum := (tangentProj_add_normalProj (g_M := g_M) (g_N := g_N) (f := ι) x
    (ambientCov hι Nvec x u)).symm
  rwa [tangentProj_def, ContinuousLinearMap.comp_apply, htan, map_neg, ← normalCov_def] at hsum

/-- **Gauss equation (1.35)** for pseudo-Riemannian isometric immersions:
`g_N (R̄(dι u, dι v)(dι w), dι z) =`
`g_M (R(u, v) w, z) + g_N(h(u, w), h(v, z)) - g_N(h(u, z), h(v, w))`. -/
theorem gauss_equation [T2Space M] [T2Space N]
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M)
    (u v w z : TangentSpace I_M x) :
    let _ : ContMDiffCovariantDerivative g_M.leviCivitaConnection ∞ :=
      g_M.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    let _ : ContMDiffCovariantDerivative g_N.leviCivitaConnection ∞ :=
      g_N.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g_N (ι x) (g_N.leviCivitaConnection.curvatureTensor (ι x)
        (mfderiv I_M I_N ι x u) (mfderiv I_M I_N ι x v) (mfderiv I_M I_N ι x w))
        (mfderiv I_M I_N ι x z) =
      g_M x (g_M.leviCivitaConnection.curvatureTensor x u v w) z +
        g_N (ι x) (sff g_M g_N ι hι x u w) (sff g_M g_N ι hι x v z) -
        g_N (ι x) (sff g_M g_N ι hι x u z) (sff g_M g_N ι hι x v w) := by
  intro _ _
  have : IsManifold I_M (∞ + 1) M := by simpa using ‹IsManifold I_M ∞ M›
  have : IsManifold I_N (∞ + 1) N := by simpa using ‹IsManifold I_N ∞ N›
  have : ContMDiffVectorBundle ∞ E_M (TangentSpace I_M : M → Type _) I_M :=
    TangentBundle.contMDiffVectorBundle
  have : ContMDiffVectorBundle ∞ E_N (TangentSpace I_N : N → Type _) I_N :=
    TangentBundle.contMDiffVectorBundle
  let ιc : C^∞⟮I_M, M; I_N, N⟯ := immersionMap hι
  have : ContMDiffVectorBundle ∞ E_N
      ((ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) I_M :=
    ContMDiffVectorBundle.pullback E_N (TangentSpace I_N : N → Type _) I_M ιc
  let covN' := g_N.leviCivitaConnection.pullback I_M ιc
  obtain ⟨X, hX, hXx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ u
  obtain ⟨Y, hY, hYx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ v
  obtain ⟨W, hW, hWx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ w
  obtain ⟨Z, hZ, hZx⟩ := FiberBundle.exists_contMDiff_section_eq I_M E_M ∞ z
  let push : (Π y : M, TangentSpace I_M y) →
      Π y : M, ((ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
    fun A y ↦ mfderiv I_M I_N ι y (A y)
  have hpush {A : Π y : M, TangentSpace I_M y} (hA : CMDiff ∞ (T% A)) :
      ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y (push A y)) := fun y ↦
    ((Bundle.Pullback.contMDiffAt_iff ιc (ιc.contMDiff y)).2
      ⟨contMDiffAt_id,
        ((ιc.contMDiff.contMDiff_tangentMap le_rfl).comp hA y).contMDiffAt Filter.univ_mem⟩)
      |>.contMDiffWithinAt
  have hterm {A B : Π y : M, TangentSpace I_M y}
      (hA : CMDiff ∞ (T% A)) (hB : CMDiff ∞ (T% B)) :
      g_N (ι x) (covN' (fun y ↦ covN' (push W) y (B y)) x (A x))
          (mfderiv I_M I_N ι x (Z x)) =
        g_M x (g_M.leviCivitaConnection (fun y ↦ g_M.leviCivitaConnection W y (B y)) x (A x))
            (Z x) -
          g_N (ι x) (sff g_M g_N ι hι x (B x) (W x)) (sff g_M g_N ι hι x (A x) (Z x)) := by
    let BW : Π y : M, TangentSpace I_M y := fun y ↦ g_M.leviCivitaConnection W y (B y)
    have hBW : CMDiff ∞ (T% BW) := by
      simpa using g_M.leviCivitaConnection.contMDiff_apply hB (by simpa using hW)
    let Nsec : Π y : M, ((ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y :=
      fun y ↦ sff g_M g_N ι hι y (B y) (W y)
    have hNsec_eq : Nsec = fun y ↦ covN' (push W) y (B y) - push BW y := funext fun y ↦ by
      have hg := ambientCov_mfderiv_eq_add_sff hι ((hW y).mdifferentiableAt (by simp)) (B y)
      exact eq_sub_of_add_eq' hg.symm
    have hcovW_md : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_N)) ∞
        (fun y ↦ TotalSpace.mk' E_N
          (E := (ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
          (covN' (push W) y (B y))) := by
      simpa using covN'.contMDiff_apply hB (by simpa using hpush hW)
    have hNsec_md : PullbackMDiffAt hι Nsec x := by
      have hs : MDifferentiableAt I_M (I_M.prod 𝓘(ℝ, E_N))
          (fun y ↦ TotalSpace.mk' E_N
            (E := (ιc : M → N) *ᵖ (TangentSpace I_N : N → Type _)) y
            (covN' (push W) y (B y) - push BW y)) x :=
        mdifferentiableAt_sub_section ((hcovW_md x).mdifferentiableAt (by simp))
          ((hpush hBW x).mdifferentiableAt (by simp))
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
        congrArg (TotalSpace.mk' E_N y) (congrFun hNsec_eq y))
    have hZ_md : PullbackMDiffAt hι (push Z) x :=
      mdifferentiableAt_mfderiv_pullback hι ((hZ x).mdifferentiableAt (by simp))
    have hmet := ambientCov_metric_mvfderiv hι hNsec_md hZ_md (A x)
    have hzero : (fun y ↦ g_N (ι y) (Nsec y) (mfderiv I_M I_N ι y (Z y))) = fun _ ↦ 0 :=
      funext fun y ↦ apply_sff_mfderiv_eq_zero hι y (B y) (W y) (Z y)
    rw [hzero, mvfderiv_const, zero_apply] at hmet
    have hZ_cov : ambientCov hι (push Z) x (A x) =
        mfderiv I_M I_N ι x (g_M.leviCivitaConnection Z x (A x)) +
          sff g_M g_N ι hι x (A x) (Z x) :=
      ambientCov_mfderiv_eq_add_sff hι ((hZ x).mdifferentiableAt (by simp)) (A x)
    have hN_pair : g_N (ι x) (Nsec x) (ambientCov hι (push Z) x (A x)) =
        g_N (ι x) (sff g_M g_N ι hι x (B x) (W x)) (sff g_M g_N ι hι x (A x) (Z x)) := by
      rw [hZ_cov, map_add, apply_sff_mfderiv_eq_zero, zero_add]
    have hBW_md : PullbackMDiffAt hι (push BW) x :=
      mdifferentiableAt_mfderiv_pullback hι ((hBW x).mdifferentiableAt (by simp))
    have hsum_eq : (fun y ↦ covN' (push W) y (B y)) = fun y ↦ push BW y + Nsec y :=
      funext fun y ↦ ambientCov_mfderiv_eq_add_sff hι ((hW y).mdifferentiableAt (by simp)) (B y)
    have hadd_md : PullbackMDiffAt hι (fun y ↦ push BW y + Nsec y) x :=
      mdifferentiableAt_add_section hBW_md hNsec_md
    have hcongr := ambientCov_congr_of_eventuallyEq hι
      ((hcovW_md x).mdifferentiableAt (by simp)) hadd_md
      (Filter.Eventually.of_forall fun y ↦ congrFun hsum_eq y)
    have hadd := ambientCov_add hι hBW_md hNsec_md
    have hBW_cov := ambientCov_mfderiv_eq_add_sff hι ((hBW x).mdifferentiableAt (by simp)) (A x)
    have hLHS :
        ambientCov hι (fun y ↦ covN' (push W) y (B y)) x (A x) =
          ambientCov hι (push BW) x (A x) + ambientCov hι Nsec x (A x) := by
      simpa only [add_apply] using congrArg (fun L ↦ L (A x)) (hcongr.trans hadd)
    change g_N (ι x) (ambientCov hι (fun y ↦ covN' (push W) y (B y)) x (A x))
        (mfderiv I_M I_N ι x (Z x)) = _
    rw [hLHS, map_add, add_apply,
      show ambientCov hι (push BW) x (A x) =
        ambientCov hι (fun y ↦ mfderiv I_M I_N ι y (BW y)) x (A x) from rfl,
      hBW_cov, map_add, add_apply, hι.apply_mfderiv, apply_sff_mfderiv_eq_zero, add_zero]
    linarith [hmet, hN_pair]
  have hlie := ambientCov_mfderiv_eq_add_sff hι ((hW x).mdifferentiableAt (by simp))
    (mlieBracket I_M X Y x)
  have hlie_pair : g_N (ι x) (covN' (push W) x (mlieBracket I_M X Y x))
      (mfderiv I_M I_N ι x (Z x)) =
      g_M x (g_M.leviCivitaConnection W x (mlieBracket I_M X Y x)) (Z x) := by
    change g_N (ι x) (ambientCov hι (push W) x (mlieBracket I_M X Y x))
        (mfderiv I_M I_N ι x (Z x)) = _
    rw [hlie, map_add, add_apply, hι.apply_mfderiv, apply_sff_mfderiv_eq_zero, add_zero]
  have hR :
      g_N.leviCivitaConnection.curvatureTensor (ι x)
          (mfderiv I_M I_N ι x (X x)) (mfderiv I_M I_N ι x (Y x)) (mfderiv I_M I_N ι x (W x)) =
        covN'.curvatureTensor x (X x) (Y x) (push W x) :=
    (curvatureTensor_pullback_apply g_N.leviCivitaConnection ιc x (X x) (Y x) (push W x)).symm
  let T1 : TangentSpace I_N (ι x) := covN' (fun y ↦ covN' (push W) y (Y y)) x (X x)
  let T2 : TangentSpace I_N (ι x) := covN' (fun y ↦ covN' (push W) y (X y)) x (Y x)
  let T3 : TangentSpace I_N (ι x) := covN' (push W) x (mlieBracket I_M X Y x)
  have hcurvN :
      g_N.leviCivitaConnection.curvatureTensor (ι x)
          (mfderiv I_M I_N ι x (X x)) (mfderiv I_M I_N ι x (Y x)) (mfderiv I_M I_N ι x (W x)) =
        T1 - T2 - T3 := by
    rw [hR, covN'.curvatureTensor_apply x hX hY (hpush hW), curvatureOperator_apply]
    rfl
  rw [← hXx, ← hYx, ← hWx, ← hZx, hcurvN,
    g_M.leviCivitaConnection.curvatureTensor_apply x hX hY hW, curvatureOperator_apply]
  simp only [map_sub, sub_apply]
  rw [hterm hX hY, hterm hY hX, hlie_pair, hXx, hYx, hWx, hZx,
    g_N.apply_comm (ι x) (sff g_M g_N ι hι x v w) (sff g_M g_N ι hι x u z),
    sff_symm hι x u w, sff_symm hι x v z]
  ring

/-- Trace mean curvature vector `(1.36)` `H(x) = ∑ ε_i h(e_i, e_i)` via `metricContract`. -/
def meanCurvature {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) : TangentSpace I_N (ι x) :=
  (g_M x).toBilinForm.metricContract (g_M.nondegenerate x) (sffBilin g_M g_N ι hι x)

theorem meanCurvature_mem_normalSpace {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (x : M) :
    meanCurvature hι x ∈ normalSpace (I_M := I_M) g_N ι x := by
  rw [meanCurvature, LinearMap.BilinForm.metricContract_eq_sum_dualBasis _ _ _
    (Module.finBasis ℝ (TangentSpace I_M x))]
  exact Submodule.sum_mem _ fun i _ ↦ sff_mem_normalSpace hι x _ _

/-- **Totally geodesic** submanifold (`h = 0` everywhere). -/
@[expose] def IsTotallyGeodesic {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) : Prop :=
  ∀ (x : M) (u v : TangentSpace I_M x), sff g_M g_N ι hι x u v = 0

/-- **Totally umbilical** submanifold `(1.36)`:
`∀ x, ∃ H ∈ normalSpace, ∀ u v, h(u, v) = g(u, v) H`. -/
@[expose] def IsTotallyUmbilical {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) : Prop :=
  ∀ x : M, ∃ H ∈ normalSpace (I_M := I_M) g_N ι x,
    ∀ u v : TangentSpace I_M x, sff g_M g_N ι hι x u v = g_M x u v • H

/-- **Minimal** submanifold: `meanCurvature hι x = 0` everywhere. -/
@[expose] def IsMinimal {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) : Prop :=
  ∀ x : M, meanCurvature hι x = 0

/-- A distribution `D` is **`D`-totally geodesic (1.40)** if `h(u, v) = 0` for all `u, v ∈ D`. -/
@[expose] def IsDistribTotallyGeodesic {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ D x → v ∈ D x → sff g_M g_N ι hι x u v = 0

/-- A distribution `D` is **`D`-umbilic (1.41)** if
`∃ L ∈ T^⊥ M, ∀ u, v ∈ D, h(u, v) = g(u, v) L`. -/
@[expose] def IsDistribUmbilic {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ x : M, ∃ L ∈ normalSpace (I_M := I_M) g_N ι x,
    ∀ {u v : TangentSpace I_M x}, u ∈ D x → v ∈ D x → sff g_M g_N ι hι x u v = g_M x u v • L

/-- **Mixed totally geodesic (1.42)**: `h(u, v) = 0` for all `u ∈ D_1` and `v ∈ D_2`. -/
@[expose] def IsMixedTotallyGeodesic {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι)
    (D₁ D₂ : ∀ x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ (x : M) {u v : TangentSpace I_M x}, u ∈ D₁ x → v ∈ D₂ x → sff g_M g_N ι hι x u v = 0

omit [FiniteDimensional ℝ E_M] in
/-- The leaf of distribution `D` is **totally geodesic in `M`** if `∇_X Y ∈ D` for all
differentiable local sections `X, Y ∈ D`. -/
@[expose] def IsDistribLeafTotallyGeodesic
    (g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M))
    (D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)) : Prop :=
  ∀ ⦃U : Set M⦄, IsOpen U → ∀ ⦃X Y : Π y : M, TangentSpace I_M y⦄,
    MDiff[U] (T% X) → MDiff[U] (T% Y) →
    (∀ y ∈ U, X y ∈ D y) → (∀ y ∈ U, Y y ∈ D y) →
    ∀ y ∈ U, g_M.leviCivitaConnection Y y (X y) ∈ D y

theorem IsDistribLeafTotallyGeodesic.isInvolutiveDistribution
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)}
    (hD : IsDistribLeafTotallyGeodesic g_M D) :
    TauCeti.IsInvolutiveDistribution I_M D := by
  rw [TauCeti.isInvolutiveDistribution_iff]
  intro U hU V W hV hW hVD hWD x hx
  have htor := g_M.isLeviCivitaConnection_leviCivitaConnection.torsion
  rw [CovariantDerivative.torsion_eq_zero_iff] at htor
  have htor_x := htor (hV x hx |>.mdifferentiableAt (hU.mem_nhds hx))
    (hW x hx |>.mdifferentiableAt (hU.mem_nhds hx))
  rw [← htor_x]
  exact (D x).sub_mem (hD hU hV hW hVD hWD x hx) (hD hU hW hV hWD hVD x hx)

omit [FiniteDimensional ℝ E_M] in
theorem IsTotallyGeodesic.isTotallyUmbilical
    {g_M : ContMDiffNondegenerateMetric (I := I_M) (M := M)}
    {g_N : ContMDiffNondegenerateMetric (I := I_N) (M := N)} {ι : M → N}
    (hι : IsPseudoRiemannianImmersion g_M g_N ι) (htg : IsTotallyGeodesic hι) :
    IsTotallyUmbilical hι :=
  fun x ↦ ⟨0, (normalSpace (I_M := I_M) g_N ι x).zero_mem, fun u v ↦ by simp [htg x u v]⟩

end SubmanifoldGeom

/-! ### 2. Riemannian-to-Pseudo-Riemannian Immersion Bridge -/

section RiemannianBridge

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [FiniteDimensional ℝ E_M] [FiniteDimensional ℝ E_N] in
theorem isPseudoRiemannianImmersion_ofRiemannianBundle {ι : M → N}
    (hι : TauCeti.IsIsometricImmersion I_M I_N ∞ ι) :
    IsPseudoRiemannianImmersion
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I_M M)
      (ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N) ι where
  contMDiff := hι.contMDiff
  apply_mfderiv x u v := by
    simp only [ContMDiffNondegenerateMetric.ofRiemannianBundle_apply]
    exact hι.inner_mfderiv x u v

theorem leviCivitaConnection_ofRiemannianBundle_eq
    {Y : Π y : M, TangentSpace I_M y} {x : M} (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    (ContMDiffNondegenerateMetric.ofRiemannianBundle I_M M).leviCivitaConnection Y x u =
      CovariantDerivative.leviCivitaConnection I_M M Y x u :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I_M M)
    |>.leviCivitaConnection_apply_eq_of_apply_eq_inner
      (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I_M) (M := M)) hY u

omit [FiniteDimensional ℝ E_M] in
theorem ambientCov_ofRiemannianBundle_eq
    {ι : M → N} (hι : TauCeti.IsIsometricImmersion I_M I_N ∞ ι)
    {s : Π y : M, TangentSpace I_N (ι y)} {x : M}
    (hs : PullbackMDiffAt (isPseudoRiemannianImmersion_ofRiemannianBundle hι) s x)
    (u : TangentSpace I_M x) :
    ambientCov (isPseudoRiemannianImmersion_ofRiemannianBundle hι) s x u =
      (CovariantDerivative.leviCivitaConnection I_N N).pullback I_M
        (immersionMap (isPseudoRiemannianImmersion_ofRiemannianBundle hι)) s x u := by
  let himm := isPseudoRiemannianImmersion_ofRiemannianBundle hι
  have heq := CovariantDerivative.eq_pullback_of_comp_eq
    (CovariantDerivative.leviCivitaConnection I_N N) (immersionMap himm)
    (cov' := (ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N).leviCivitaConnection.pullback
      I_M (immersionMap himm))
    (hι.mdifferentiableAt (by simp) x) (fun σ hσ ↦ by
      ext v
      exact (CovariantDerivative.pullback_comp_apply
        (ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N).leviCivitaConnection
        (immersionMap himm) (hι.mdifferentiableAt (by simp) x) hσ v).trans
        ((ContMDiffNondegenerateMetric.ofRiemannianBundle I_N N)
          |>.leviCivitaConnection_apply_eq_of_apply_eq_inner
            (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I_N) (M := N))
            hσ (mfderiv I_M I_N ι x v))) hs
  exact congrArg (fun L ↦ (L u : TangentSpace I_N (ι x))) heq

end RiemannianBridge

/-! ### 3. Local Smooth Extension Helper Inside Distributions -/

section SmoothExtension

variable
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]

/-- Locally smooth projection-based tangent extension without `[T2Space M]`. -/
theorem exists_contMDiffOn_section_of_proj
    (P : ∀ x : M, TangentSpace I_M x →L[ℝ] TangentSpace I_M x)
    (hP : ContMDiff I_M (I_M.prod 𝓘(ℝ, E_M →L[ℝ] E_M)) ∞
      (fun x ↦ TotalSpace.mk' (E_M →L[ℝ] E_M)
        (E := fun y : M ↦ TangentSpace I_M y →L[ℝ] TangentSpace I_M y) x (P x)))
    {D : ∀ x : M, Submodule ℝ (TangentSpace I_M x)}
    (hP_mem : ∀ x v, P x v ∈ D x)
    (hP_self : ∀ x {v}, v ∈ D x → P x v = v)
    {x : M} {v : TangentSpace I_M x} (hv : v ∈ D x) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ V : Π y : M, TangentSpace I_M y,
      CMDiff[U] ∞ (T% V) ∧ (∀ y ∈ U, V y ∈ D y) ∧ V x = v := by
  let e := trivializationAt E_M (TangentSpace I_M) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let b := Module.finBasis ℝ E_M
  let v₀ : E_M := e.continuousLinearMapAt ℝ x v
  let V₀ : Π y : M, TangentSpace I_M y := fun y ↦ ∑ i, b.repr v₀ i • e.localFrame b i y
  have hV₀ : CMDiff[e.baseSet] ∞ (T% V₀) := ContMDiffOn.sum_section fun i _ ↦
    contMDiffOn_const.smul_section (e.contMDiffOn_localFrame_baseSet ∞ b i)
  let V : Π y : M, TangentSpace I_M y := fun y ↦ P y (V₀ y)
  refine ⟨e.baseSet, e.open_baseSet, hx, V, (hP.contMDiffOn).clm_bundle_apply hV₀,
    fun y _ ↦ hP_mem y (V₀ y), ?_⟩
  have hV₀x : V₀ x = v := by
    simp only [V₀, v₀]
    exact (b.eq_sum_repr_continuousLinearMapAt_smul_localFrame (e := e) hx v).symm
  dsimp only [V]
  rw [hV₀x]
  exact hP_self x hv

end SmoothExtension

end Papers.arxiv_2106_04946

end
