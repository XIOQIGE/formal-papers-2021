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

public import Papers.arxiv_2103_10102.GaussCodazziRicci
public import Papers.arxiv_2103_10102.HessePotential
public import Papers.arxiv_2103_10102.LauritzenEquivalence
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The Statistical Bonnet Theorem

Formalization of Section 3.2 (`Theorem 1.1`) of `arXiv:2103.10102v1`, together with a
concrete geometric realization on the round `2`-sphere `S² ⊂ ℝ³`.

## Source correspondence

- `bonnet` (§3.2): if `(M, g, cov)` is an `n`-dimensional statistical manifold and smooth symmetric
  bilinear tensors `h`, `hDual` together with a smooth normal connection form `τ` of rank `r`
  satisfy `IsGaussCodazziRicci` (`(3.3)`), then `(M, g, cov)` is locally embeddable into a
  flat statistical manifold of dimension `n + r` (generalizing `0 < r` to all `r : ℕ`).
- `sphereRoundMetric_isLocallyEmbeddableToFlat`: concrete non-vacuity realization on the unit
  round `2`-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` (`r = 1`).

## Formalization notes

None (uses the corrected Gauss–Codazzi–Ricci predicate `IsGaussCodazziRicci` from
`DirectSumBundle.lean`; see `ErrataCounterexamples.lean`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Module Set TopologicalSpace VectorField
open scoped ContDiff InnerProductSpace Manifold TauCeti
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric Topology

noncomputable section

namespace Papers.arxiv_2103_10102

universe v

section Helpers

private lemma mdifferentiableAt_directSumMetric_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    {s₁ s₂ : Π x : M, DirectSumBundle I M r x} {x : M}
    (hs₁ : MDiffAt (fun y : M ↦ (⟨y, s₁ y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x)
    (hs₂ : MDiffAt (fun y : M ↦ (⟨y, s₂ y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x) :
    MDiffAt (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) x := by
  have hs₁1 : MDiffAt (T% (fun y ↦ (s₁ y).1)) x := by
    rw [mdifferentiableAt_section] at hs₁ ⊢
    simp only [FiberBundle.prod_trivializationAt'] at hs₁
    exact (ContinuousLinearMap.fst ℝ EM (EuclideanSpace ℝ (Fin r))).mdifferentiableAt.comp x hs₁
  have hs₁2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (fun y ↦ (s₁ y).2) x := by
    rw [mdifferentiableAt_section] at hs₁
    simp only [FiberBundle.prod_trivializationAt'] at hs₁
    change MDifferentiableAt I 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
      (fun b ↦ ((trivializationAt EM (TangentSpace I) x ⟨b, (s₁ b).1⟩).2, (s₁ b).2)) x at hs₁
    have hsnd : MDifferentiableAt 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
        𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r)))
        ((trivializationAt EM (TangentSpace I) x ⟨x, (s₁ x).1⟩).2, (s₁ x).2) :=
      (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r))).hasFDerivAt.differentiableAt
        |>.mdifferentiableAt
    exact hsnd.comp x hs₁
  have hs₂1 : MDiffAt (T% (fun y ↦ (s₂ y).1)) x := by
    rw [mdifferentiableAt_section] at hs₂ ⊢
    simp only [FiberBundle.prod_trivializationAt'] at hs₂
    exact (ContinuousLinearMap.fst ℝ EM (EuclideanSpace ℝ (Fin r))).mdifferentiableAt.comp x hs₂
  have hs₂2 : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (fun y ↦ (s₂ y).2) x := by
    rw [mdifferentiableAt_section] at hs₂
    simp only [FiberBundle.prod_trivializationAt'] at hs₂
    change MDifferentiableAt I 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
      (fun b ↦ ((trivializationAt EM (TangentSpace I) x ⟨b, (s₂ b).1⟩).2, (s₂ b).2)) x at hs₂
    have hsnd : MDifferentiableAt 𝓘(ℝ, EM × EuclideanSpace ℝ (Fin r))
        𝓘(ℝ, EuclideanSpace ℝ (Fin r)) (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r)))
        ((trivializationAt EM (TangentSpace I) x ⟨x, (s₂ x).1⟩).2, (s₂ x).2) :=
      (ContinuousLinearMap.snd ℝ EM (EuclideanSpace ℝ (Fin r))).hasFDerivAt.differentiableAt
        |>.mdifferentiableAt
    exact hsnd.comp x hs₂
  have hg12 : MDiffAt (fun y ↦ g.inner y (s₁ y).1 (s₂ y).1) x := by
    simp_rw [← Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply]
    exact g.toNondegenerateMetric.mdifferentiableAt_apply hs₁1 hs₂1
  have hi12 : MDiffAt (fun y ↦ ⟪(s₁ y).2, (s₂ y).2⟫_ℝ) x := by
    let fInner : EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r) → ℝ := fun p ↦ ⟪p.1, p.2⟫_ℝ
    have hinner : MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℝ) fInner
        ((s₁ x).2, (s₂ x).2) :=
      (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin r))).hasFDerivAt
        ((s₁ x).2, (s₂ x).2) |>.differentiableAt.mdifferentiableAt
    rw [show (fun y ↦ ⟪(s₁ y).2, (s₂ y).2⟫_ℝ) = fInner ∘ fun y ↦ ((s₁ y).2, (s₂ y).2) from rfl]
    exact hinner.comp x (hs₁2.prodMk_space hs₂2)
  have hfun : (fun y ↦ directSumMetric g r y (s₁ y) (s₂ y)) =
      (fun y ↦ g.inner y (s₁ y).1 (s₂ y).1) + fun y ↦ ⟪(s₁ y).2, (s₂ y).2⟫_ℝ :=
    funext fun y ↦ directSumMetric_apply g r y (s₁ y) (s₂ y)
  rw [hfun]
  exact hg12.add hi12

private lemma contMDiffOn_finsetSum
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (t : Finset ι) {f : ι → M → F} {s : Set M}
    (hf : ∀ i ∈ t, ContMDiffOn I 𝓘(ℝ, F) ∞ (f i) s) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (fun x ↦ ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [contMDiffOn_const]
  | @insert a t ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a t, f i x) = fun x ↦ f a x + ∑ i ∈ t, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma mdifferentiableAt_finsetSum
    {EM HM M F : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (t : Finset ι) {f : ι → M → F} {x : M}
    (hf : ∀ i ∈ t, MDifferentiableAt I 𝓘(ℝ, F) (f i) x) :
    MDifferentiableAt I 𝓘(ℝ, F) (fun y ↦ ∑ i ∈ t, f i y) x := by
  have hsum : (fun y ↦ ∑ i ∈ t, f i y) = ∑ i ∈ t, f i :=
    funext fun y ↦ (Finset.sum_apply y t f).symm
  rw [hsum]
  exact MDifferentiableAt.sum hf

private lemma euclideanSpace_sum_single_apply {N : ℕ} (c : Fin N → ℝ) (B : Fin N) :
    (∑ A : Fin N, c A • EuclideanSpace.single A (1 : ℝ)) B = c B := by
  simp [Pi.single_apply]

private lemma euclideanSpace_toDual_apply {N : ℕ} (v w : EuclideanSpace ℝ (Fin N)) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))) v w = ∑ A : Fin N, v A * w A := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private lemma contMDiffOn_directSum_mk_zero
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] {r : ℕ}
    {s : Set M} {X : Π y : M, TangentSpace I y} (hX : CMDiff[s] ∞ (T% X)) :
    CMDiff[s] ∞ (fun y : M ↦ (⟨y, (X y, (0 : EuclideanSpace ℝ (Fin r)))⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) := fun y hy ↦ by
  have hX' := hX y hy
  rw [Bundle.contMDiffWithinAt_totalSpace_iff] at hX' ⊢
  refine ⟨hX'.1, ?_⟩
  simp only [FiberBundle.prod_trivializationAt', Bundle.Trivial.fiberBundle_trivializationAt']
  exact hX'.2.prodMk_space contMDiffWithinAt_const

private lemma mdifferentiableAt_directSum_mk_zero
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] {r : ℕ}
    {X : Π y : M, TangentSpace I y} {x : M} (hX : MDiffAt (T% X) x) :
    MDiffAt (fun y : M ↦ (⟨y, (X y, (0 : EuclideanSpace ℝ (Fin r)))⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x := by
  rw [mdifferentiableAt_totalSpace] at hX ⊢
  refine ⟨hX.1, ?_⟩
  simp only [FiberBundle.prod_trivializationAt', Bundle.Trivial.fiberBundle_trivializationAt']
  exact hX.2.prodMk_space mdifferentiableAt_const

private lemma exists_biorthogonal_parallel_frames
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u)
    (hGCR : IsGaussCodazziRicci g cov h hDual τ) (x₀ : M) :
    ∃ (U₀ : Opens M), x₀ ∈ U₀ ∧
      ∃ (e₁ eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x),
        (∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, e₁ A y⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) ∧
        (∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual A y⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) ∧
        (∀ A, ∀ x ∈ U₀, directSumConnection g cov h hDual τ (e₁ A) x = 0) ∧
        (∀ A, ∀ x ∈ U₀, directSumDualConnection g cov h hDual τ (eDual A) x = 0) ∧
        (∀ x ∈ U₀, ∀ (w₁ w₂ : DirectSumBundle I M r x),
          ∑ A : Fin (Module.finrank ℝ EM + r),
            directSumMetric g r x w₁ (eDual A x) * directSumMetric g r x (e₁ A x) w₂ =
            directSumMetric g r x w₁ w₂) := by
  let _ := contMDiffCovariantDerivative_directSumConnection g cov hh hhDual hτ
  let _ := contMDiffCovariantDerivative_directSumDualConnection g cov hh hhDual hτ
  let covE := directSumConnection g cov h hDual τ
  let covEDual := directSumDualConnection g cov h hDual τ
  have hflatE : ∀ x : M, covE.curvatureTensor x = 0 :=
    (curvatureTensor_directSumConnection_eq_zero_iff g cov hstat hh hhDual hτ).mpr hGCR
  have hflatEDual : ∀ x : M, covEDual.curvatureTensor x = 0 :=
    (curvatureTensor_directSumDualConnection_eq_zero_iff g cov hstat hh hhDual hτ
      hh_sym hhDual_sym).mpr hGCR
  let N := Module.finrank ℝ EM + r
  have hfin_T : Module.finrank ℝ (TangentSpace I x₀) = Module.finrank ℝ EM :=
    (tangentSpaceCastModel I x₀).toLinearEquiv.finrank_eq
  have hfin_E : Module.finrank ℝ (DirectSumBundle I M r x₀) = N := by
    change Module.finrank ℝ (TangentSpace I x₀ × EuclideanSpace ℝ (Fin r)) = N
    rw [Module.finrank_prod, hfin_T, finrank_euclideanSpace_fin]
  let v₀ : Module.Basis (Fin N) ℝ (DirectSumBundle I M r x₀) :=
    (Module.finBasis ℝ (DirectSumBundle I M r x₀)).reindex (finCongr hfin_E)
  obtain ⟨U₁, hx₀_U₁, _, s₁, hs₁_sm, _, _, hs₁_span, hs₁_par⟩ :=
    exists_local_parallel_frame covE hflatE x₀ v₀
  obtain ⟨U₂, hx₀_U₂, _, s₂_raw, hs₂_sm, _, hs₂_li, _, hs₂_par⟩ :=
    exists_local_parallel_frame covEDual hflatEDual x₀ v₀
  obtain ⟨U₀, hx₀_U₀, hU₀_sub, hU₀_conn⟩ :=
    exists_connected_open_subset_of_mem (I := I) (U₁ ⊓ U₂) ⟨hx₀_U₁, hx₀_U₂⟩
  have hU₀_sub₁ : (U₀ : Set M) ⊆ U₁ := fun x hx ↦ (hU₀_sub hx).1
  have hU₀_sub₂ : (U₀ : Set M) ⊆ U₂ := fun x hx ↦ (hU₀_sub hx).2
  let C : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun A B ↦ directSumMetric g r x₀ (s₁ A x₀) (s₂_raw B x₀)
  have hC_det : C.det ≠ 0 := by
    intro hdet
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let w : DirectSumBundle I M r x₀ := ∑ B : Fin N, v B • s₂_raw B x₀
    have hw_orth (u : DirectSumBundle I M r x₀) : directSumMetric g r x₀ u w = 0 := by
      have hu_span : u ∈ Submodule.span ℝ (Set.range fun A : Fin N ↦ s₁ A x₀) := by
        rw [hs₁_span x₀ hx₀_U₁]; exact Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu_span
      · rintro _ ⟨A, rfl⟩
        have hrow := congrFun hv_eq A
        simp only [C, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
        simp only [w, map_sum, map_smul, smul_eq_mul]
        simpa only [mul_comm] using hrow
      · simp [map_zero]
      · intro a b _ _ ha hb; simp only [map_add, add_apply, ha, hb, add_zero]
      · intro c a _ ha; simp only [map_smul, smul_apply, smul_eq_mul, ha, mul_zero]
    have hw0 : w = 0 := directSumMetric_eq_zero_of_forall g r x₀ fun u ↦ by
      rw [directSumMetric_symm]; exact hw_orth u
    have hv0 : v = 0 := funext fun B ↦ (Fintype.linearIndependent_iff.mp (hs₂_li x₀ hx₀_U₂)) v hw0 B
    exact hv_ne hv0
  have hC_unit : IsUnit C.det := hC_det.isUnit
  let M_mat : Matrix (Fin N) (Fin N) ℝ := C⁻¹
  let eDual (B : Fin N) (y : M) : DirectSumBundle I M r y := ∑ K : Fin N, M_mat K B • s₂_raw K y
  have heDual_sm (B : Fin N) : CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual B y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) := by
    have hsum : ∀ (S : Finset (Fin N)),
        CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, ∑ K ∈ S, M_mat K B • s₂_raw K y⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        exact (contMDiff_zeroSection ℝ (DirectSumBundle I M r)).contMDiffOn.congr
          fun y _ ↦ by simp only [Finset.sum_empty]; rfl
      | @insert K S hKS ih =>
        have hK : CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, M_mat K B • s₂_raw K y⟩ :
            TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) :=
          contMDiffOn_const.smul_section ((hs₂_sm K).mono hU₀_sub₂)
        exact ((ContMDiffOn.add_section hK ih).congr
          fun y _ ↦ by simp only [Finset.sum_insert hKS, Pi.add_apply])
    exact hsum Finset.univ
  have heDual_par (B : Fin N) (x : M) (hx : x ∈ U₀) : covEDual (eDual B) x = 0 := by
    have hK_md (K : Fin N) : MDiffAt (fun y : M ↦ (⟨y, s₂_raw K y⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
      ((hs₂_sm K x (hU₀_sub₂ hx)).contMDiffAt (U₂.isOpen.mem_nhds (hU₀_sub₂ hx))).mdifferentiableAt
        (by simp)
    have hsec : eDual B = ∑ K : Fin N, (fun _ : M ↦ M_mat K B) • s₂_raw K := funext fun y ↦ by
      simp only [eDual, Finset.sum_apply]; rfl
    rw [hsec, TauCeti.Manifold.covariantDerivative_sum (s := Finset.univ)
      covEDual.isCovariantDerivativeOnUniv (Set.mem_univ x)
      fun K _ ↦ mdifferentiableAt_const.smul_section (hK_md K)]
    refine Finset.sum_eq_zero fun K _ ↦ ?_
    rw [covEDual.isCovariantDerivativeOnUniv.leibniz (hK_md K)
        (mdifferentiableAt_const (c := M_mat K B)) (Set.mem_univ x),
      hs₂_par K x (hU₀_sub₂ hx), mvfderiv_const]
    exact ContinuousLinearMap.ext fun v ↦ by simp
  have hpair_C (A K : Fin N) (x : M) (hx : x ∈ U₀) :
      directSumMetric g r x (s₁ A x) (s₂_raw K x) = C A K := by
    have hdiff : ∀ y ∈ U₀, MDiffAt (fun z ↦ directSumMetric g r z (s₁ A z) (s₂_raw K z)) y := by
      intro y hy
      have hs₁_md : MDiffAt (fun z : M ↦ (⟨z, s₁ A z⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
        ((hs₁_sm A y (hU₀_sub₁ hy)).contMDiffAt
          (U₁.isOpen.mem_nhds (hU₀_sub₁ hy))).mdifferentiableAt (by simp)
      have hs₂_md : MDiffAt (fun z : M ↦ (⟨z, s₂_raw K z⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
        ((hs₂_sm K y (hU₀_sub₂ hy)).contMDiffAt
          (U₂.isOpen.mem_nhds (hU₀_sub₂ hy))).mdifferentiableAt (by simp)
      exact mdifferentiableAt_directSumMetric_apply g hs₁_md hs₂_md
    have hconj : ∀ y ∈ U₀, ∀ v : TangentSpace I y,
        mvfderiv I (fun z ↦ directSumMetric g r z (s₁ A z) (s₂_raw K z)) y v =
          directSumMetric g r y (covE (s₁ A) y v) (s₂_raw K y) +
            directSumMetric g r y (s₁ A y) (covEDual (s₂_raw K) y v) := by
      intro y hy v
      have hs₁_md : MDiffAt (fun z : M ↦ (⟨z, s₁ A z⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
        ((hs₁_sm A y (hU₀_sub₁ hy)).contMDiffAt
          (U₁.isOpen.mem_nhds (hU₀_sub₁ hy))).mdifferentiableAt (by simp)
      have hs₂_md : MDiffAt (fun z : M ↦ (⟨z, s₂_raw K z⟩ :
          TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) y :=
        ((hs₂_sm K y (hU₀_sub₂ hy)).contMDiffAt
          (U₂.isOpen.mem_nhds (hU₀_sub₂ hy))).mdifferentiableAt (by simp)
      exact directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym hs₁_md hs₂_md v
    exact pairing_const_of_parallel (fun y ↦ directSumMetric g r y) covE covEDual
      hU₀_conn.isPreconnected hx₀_U₀ hx hdiff hconj
      (fun y hy ↦ hs₁_par A y (hU₀_sub₁ hy)) (fun y hy ↦ hs₂_par K y (hU₀_sub₂ hy))
  have hbiorth (A B : Fin N) (x : M) (hx : x ∈ U₀) :
      directSumMetric g r x (s₁ A x) (eDual B x) = if A = B then 1 else 0 := by
    simp only [eDual, map_sum, map_smul, smul_eq_mul, hpair_C A _ x hx]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv C hC_unit) A) B
    simpa only [Matrix.mul_apply, Matrix.one_apply, M_mat, mul_comm] using hmul
  refine ⟨U₀, hx₀_U₀, s₁, eDual, fun A ↦ (hs₁_sm A).mono hU₀_sub₁, heDual_sm,
    fun A x hx ↦ hs₁_par A x (hU₀_sub₁ hx), heDual_par, fun x hx w₁ w₂ ↦ ?_⟩
  have hw₁_span : w₁ ∈ Submodule.span ℝ (Set.range fun B : Fin N ↦ s₁ B x) := by
    rw [hs₁_span x (hU₀_sub₁ hx)]; exact Submodule.mem_top
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw₁_span
  · rintro _ ⟨B, rfl⟩
    simp only [hbiorth B _ x hx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  · simp [map_zero, zero_mul, Finset.sum_const_zero]
  · intro a b _ _ ha hb
    simp only [map_add, add_apply, add_mul, Finset.sum_add_distrib, ha, hb]
  · intro c a _ ha
    simp only [map_smul, smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ha]

private def thetaForm
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)) :=
  ∑ A : Fin (Module.finrank ℝ EM + r),
    ((directSumMetric g r x (eDual A x)).comp
      (ContinuousLinearMap.inl ℝ (TangentSpace I x) (EuclideanSpace ℝ (Fin r)))).smulRight
      (EuclideanSpace.single A (1 : ℝ))

private def thetaDualVec
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) : TangentSpace I x →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)) :=
  ∑ A : Fin (Module.finrank ℝ EM + r),
    ((directSumMetric g r x (e₁ A x)).comp
      (ContinuousLinearMap.inl ℝ (TangentSpace I x) (EuclideanSpace ℝ (Fin r)))).smulRight
      (EuclideanSpace.single A (1 : ℝ))

private def thetaDualForm
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) :
    TangentSpace I x →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))
    ).toContinuousLinearEquiv.toContinuousLinearMap.comp (thetaDualVec g e₁ x)

private lemma thetaForm_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) (u : TangentSpace I x) (B : Fin (Module.finrank ℝ EM + r)) :
    thetaForm g eDual x u B = directSumMetric g r x (u, 0) (eDual B x) := by
  simp only [thetaForm, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [euclideanSpace_sum_single_apply, directSumMetric_symm]

private lemma thetaDualVec_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) (v : TangentSpace I x) (B : Fin (Module.finrank ℝ EM + r)) :
    thetaDualVec g e₁ x v B = directSumMetric g r x (e₁ B x) (v, 0) := by
  simp only [thetaDualVec, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [euclideanSpace_sum_single_apply]

private lemma thetaDualForm_apply
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (x : M) (v : TangentSpace I x) (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))) :
    thetaDualForm g e₁ x v w =
      ∑ A : Fin (Module.finrank ℝ EM + r), directSumMetric g r x (e₁ A x) (v, 0) * w A := by
  dsimp only [thetaDualForm]
  rw [ContinuousLinearMap.comp_apply]
  change (InnerProductSpace.toDual ℝ _) (thetaDualVec g e₁ x v) w = _
  rw [euclideanSpace_toDual_apply]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [thetaDualVec_apply]

private lemma thetaForm_eq_sum
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (y : M) (u : TangentSpace I y) :
    thetaForm g eDual y u = ∑ A : Fin (Module.finrank ℝ EM + r),
      directSumMetric g r y (u, 0) (eDual A y) • EuclideanSpace.single A (1 : ℝ) := by
  ext B
  rw [thetaForm_apply, euclideanSpace_sum_single_apply]

private lemma thetaDualVec_eq_sum
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x)) {r : ℕ}
    (e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x)
    (y : M) (u : TangentSpace I y) :
    thetaDualVec g e₁ y u = ∑ A : Fin (Module.finrank ℝ EM + r),
      directSumMetric g r y (e₁ A y) (u, 0) • EuclideanSpace.single A (1 : ℝ) := by
  ext B
  rw [thetaDualVec_apply, euclideanSpace_sum_single_apply]

private lemma contMDiffOn_thetaForm
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} {U₀ : Opens M}
    {eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (heDual_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
    CMDiff[(U₀ : Set M)] ∞ (fun x : M ↦
      TotalSpace.mk' (EM →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          Bundle.Trivial M (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))) y)
        x (thetaForm g eDual x)) := by
  let N := Module.finrank ℝ EM + r
  let E_N := EuclideanSpace ℝ (Fin N)
  intro x hx
  let eT := trivializationAt EM (TangentSpace I : M → Type _) x
  let eTriv := trivializationAt E_N (Bundle.Trivial M E_N) x
  let b := Module.finBasis ℝ EM
  let s := (U₀ : Set M) ∩ eT.baseSet
  have hs_open : IsOpen s := U₀.isOpen.inter eT.open_baseSet
  have hxs : x ∈ s := ⟨hx, FiberBundle.mem_baseSet_trivializationAt EM _ x⟩
  have hmaps : Set.MapsTo id s (eT.baseSet ∩ eTriv.baseSet) := fun y hy ↦
    ⟨hy.2, FiberBundle.mem_baseSet_trivializationAt E_N _ y⟩
  have hOn := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (e := eT) (e' := eTriv) b contMDiffOn_id hmaps (A := thetaForm g eDual) fun j ↦ by
    refine fun y hy ↦ Bundle.contMDiffWithinAt_totalSpace_iff.mpr ⟨contMDiffWithinAt_id, ?_⟩
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
      id_eq]
    have hX_on : CMDiff[s] ∞ (T% (eT.localFrame b j)) :=
      (eT.contMDiffOn_localFrame_baseSet ∞ b j).mono inter_subset_right
    have hcoord (A : Fin N) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ directSumMetric g r z (eT.localFrame b j z, 0) (eDual A z)) s := by
      intro z hz
      have hg0 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun q ↦ g.inner q (eT.localFrame b j q) (eDual A q).1) z := by
        have he1 : CMDiffAt ∞ (T% (fun q ↦ (eDual A q).1)) z := by
          have hz_at := (heDual_sm A z hz.1).contMDiffAt (U₀.isOpen.mem_nhds hz.1)
          exact (Bundle.contMDiffAt_totalSpace_prod_iff.mp hz_at).1
        have hx_at := (hX_on z hz).contMDiffAt (hs_open.mem_nhds hz)
        exact (Bundle.contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff z).clm_bundle_apply₂ hx_at he1)).2
      have hi0 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun q ↦ ⟪(0 : EuclideanSpace ℝ (Fin r)), (eDual A q).2⟫_ℝ) z := by
        simp only [inner_zero_left]
        exact contMDiffAt_const
      have hadd : (fun q ↦ directSumMetric g r q (eT.localFrame b j q, 0) (eDual A q)) =
          (fun q ↦ g.inner q (eT.localFrame b j q) (eDual A q).1) +
            fun q ↦ ⟪(0 : EuclideanSpace ℝ (Fin r)), (eDual A q).2⟫_ℝ :=
        funext fun q ↦ directSumMetric_apply g r q _ _
      exact hadd ▸ (hg0.add hi0).contMDiffWithinAt
    have hsum_fn : (fun z ↦ thetaForm g eDual z (eT.localFrame b j z)) =
        fun z ↦ ∑ A : Fin N, directSumMetric g r z (eT.localFrame b j z, 0) (eDual A z) •
          EuclideanSpace.single A (1 : ℝ) := funext fun z ↦ thetaForm_eq_sum g eDual z _
    rw [hsum_fn]
    exact contMDiffOn_finsetSum Finset.univ (fun A _ ↦ (hcoord A).smul contMDiffOn_const) y hy
  exact ((hOn x hxs).contMDiffAt (hs_open.mem_nhds hxs)).contMDiffWithinAt

private lemma contMDiffOn_thetaDualVec
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    {r : ℕ} {U₀ : Opens M}
    {e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (he₁_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, e₁ A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r)))) :
    CMDiff[(U₀ : Set M)] ∞ (fun x : M ↦
      TotalSpace.mk' (EM →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))
        (E := fun y : M ↦ TangentSpace I y →L[ℝ]
          Bundle.Trivial M (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))) y)
        x (thetaDualVec g e₁ x)) := by
  let N := Module.finrank ℝ EM + r
  let E_N := EuclideanSpace ℝ (Fin N)
  intro x hx
  let eT := trivializationAt EM (TangentSpace I : M → Type _) x
  let eTriv := trivializationAt E_N (Bundle.Trivial M E_N) x
  let b := Module.finBasis ℝ EM
  let s := (U₀ : Set M) ∩ eT.baseSet
  have hs_open : IsOpen s := U₀.isOpen.inter eT.open_baseSet
  have hxs : x ∈ s := ⟨hx, FiberBundle.mem_baseSet_trivializationAt EM _ x⟩
  have hmaps : Set.MapsTo id s (eT.baseSet ∩ eTriv.baseSet) := fun y hy ↦
    ⟨hy.2, FiberBundle.mem_baseSet_trivializationAt E_N _ y⟩
  have hOn := TauCeti.Manifold.contMDiffOn_hom_of_localFrame (I := I) (J := I) (n := ∞)
    (e := eT) (e' := eTriv) b contMDiffOn_id hmaps (A := thetaDualVec g e₁) fun j ↦ by
    refine fun y hy ↦ Bundle.contMDiffWithinAt_totalSpace_iff.mpr ⟨contMDiffWithinAt_id, ?_⟩
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply,
      id_eq]
    have hX_on : CMDiff[s] ∞ (T% (eT.localFrame b j)) :=
      (eT.contMDiffOn_localFrame_baseSet ∞ b j).mono inter_subset_right
    have hcoord (A : Fin N) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
        (fun z ↦ directSumMetric g r z (e₁ A z) (eT.localFrame b j z, 0)) s := by
      intro z hz
      have hg0 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun q ↦ g.inner q (e₁ A q).1 (eT.localFrame b j q)) z := by
        have he1 : CMDiffAt ∞ (T% (fun q ↦ (e₁ A q).1)) z := by
          have hz_at := (he₁_sm A z hz.1).contMDiffAt (U₀.isOpen.mem_nhds hz.1)
          exact (Bundle.contMDiffAt_totalSpace_prod_iff.mp hz_at).1
        have hx_at := (hX_on z hz).contMDiffAt (hs_open.mem_nhds hz)
        exact (Bundle.contMDiffAt_totalSpace_iff.mp
          ((g.contMDiff z).clm_bundle_apply₂ he1 hx_at)).2
      have hi0 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun q ↦ ⟪(e₁ A q).2, (0 : EuclideanSpace ℝ (Fin r))⟫_ℝ) z := by
        simp only [inner_zero_right]
        exact contMDiffAt_const
      have hadd : (fun q ↦ directSumMetric g r q (e₁ A q) (eT.localFrame b j q, 0)) =
          (fun q ↦ g.inner q (e₁ A q).1 (eT.localFrame b j q)) +
            fun q ↦ ⟪(e₁ A q).2, (0 : EuclideanSpace ℝ (Fin r))⟫_ℝ :=
        funext fun q ↦ directSumMetric_apply g r q _ _
      exact hadd ▸ (hg0.add hi0).contMDiffWithinAt
    have hsum_fn : (fun z ↦ thetaDualVec g e₁ z (eT.localFrame b j z)) =
        fun z ↦ ∑ A : Fin N, directSumMetric g r z (e₁ A z) (eT.localFrame b j z, 0) •
          EuclideanSpace.single A (1 : ℝ) := funext fun z ↦ thetaDualVec_eq_sum g e₁ z _
    rw [hsum_fn]
    exact contMDiffOn_finsetSum Finset.univ (fun A _ ↦ (hcoord A).smul contMDiffOn_const) y hy
  exact ((hOn x hxs).contMDiffAt (hs_open.mem_nhds hxs)).contMDiffWithinAt

private lemma thetaForm_deriv_Y
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) {U₀ : Opens M}
    {eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (heDual_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (heDual_par : ∀ A, ∀ x ∈ U₀, directSumDualConnection g cov h hDual τ (eDual A) x = 0)
    {Y : Π y : M, TangentSpace I y} {x : M} (hx : x ∈ U₀) (hY : MDiffAt (T% Y) x)
    (v : TangentSpace I x) (A : Fin (Module.finrank ℝ EM + r)) :
    mvfderiv I (fun y ↦ thetaForm g eDual y (Y y)) x v A =
      directSumMetric g r x
        (cov Y x v, WithLp.toLp 2 (fun a ↦ -h a x v (Y x))) (eDual A x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let N := Module.finrank ℝ EM + r
  let E_N := EuclideanSpace ℝ (Fin N)
  have heA : MDiffAt (fun y : M ↦ (⟨y, eDual A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
    ((heDual_sm A x hx).contMDiffAt (U₀.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hY_sum : (fun y ↦ thetaForm g eDual y (Y y)) =
      fun y ↦ ∑ B : Fin N, directSumMetric g r y (Y y, 0) (eDual B y) •
        EuclideanSpace.single B (1 : ℝ) := funext fun y ↦ thetaForm_eq_sum g eDual y (Y y)
  have hθY_md : MDifferentiableAt I 𝓘(ℝ, E_N) (fun y ↦ thetaForm g eDual y (Y y)) x := by
    rw [hY_sum]
    refine mdifferentiableAt_finsetSum Finset.univ fun B _ ↦ ?_
    have heB : MDiffAt (fun y : M ↦ (⟨y, eDual B y⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
      ((heDual_sm B x hx).contMDiffAt (U₀.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_directSumMetric_apply g
      (mdifferentiableAt_directSum_mk_zero hY) heB).smul mdifferentiableAt_const
  have hproj := (EuclideanSpace.proj A (𝕜 := ℝ) (ι := Fin N)).mvfderiv_comp_apply hθY_md v
  change mvfderiv I (fun y ↦ thetaForm g eDual y (Y y) A) x v =
    mvfderiv I (fun y ↦ thetaForm g eDual y (Y y)) x v A at hproj
  rw [← hproj, show (fun y ↦ thetaForm g eDual y (Y y) A) =
      fun y ↦ directSumMetric g r y (Y y, 0) (eDual A y) from
        funext fun y ↦ thetaForm_apply g eDual y (Y y) A,
    directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym
      (mdifferentiableAt_directSum_mk_zero hY) heA v,
    heDual_par A x hx, zero_apply, map_zero, add_zero]
  have hsec_eq : directSumConnection g cov h hDual τ (fun y ↦ (Y y, 0)) x v =
      (cov Y x v, WithLp.toLp 2 (fun a ↦ -h a x v (Y x))) := by
    ext
    · simp [directSumConnection_apply_fst]
    · dsimp only [PiLp.toLp_apply]
      rw [directSumConnection_apply_snd,
        show (fun _ : M ↦ (0 : EuclideanSpace ℝ (Fin r))) = 0 from rfl, mvfderiv_zero, zero_apply]
      simp
  rw [hsec_eq]

private lemma thetaForm_isClosed
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov) {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) {U₀ : Opens M}
    {eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (heDual_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (heDual_par : ∀ A, ∀ x ∈ U₀, directSumDualConnection g cov h hDual τ (eDual A) x = 0)
    (X Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ U₀)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ thetaForm g eDual y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ thetaForm g eDual y (X y)) x (Y x) =
      thetaForm g eDual x (mlieBracket I X Y x) := by
  ext A
  rw [PiLp.sub_apply,
    thetaForm_deriv_Y g cov hh_sym hhDual_sym heDual_sm heDual_par hx hY (X x) A,
    thetaForm_deriv_Y g cov hh_sym hhDual_sym heDual_sm heDual_par hx hX (Y x) A,
    thetaForm_apply]
  have heq_norm : WithLp.toLp 2 (fun a ↦ -h a x (X x) (Y x)) =
      WithLp.toLp 2 (fun a ↦ -h a x (Y x) (X x)) := by
    ext a; dsimp only; rw [hh_sym a x (X x) (Y x)]
  have htor : cov Y x (X x) - cov X x (Y x) = mlieBracket I X Y x :=
    (CovariantDerivative.isTorsionFree_iff cov).mp hstat.isTorsionFree hX hY
  have hsub_pair :
      (cov Y x (X x), WithLp.toLp 2 (fun a ↦ -h a x (X x) (Y x))) -
        (cov X x (Y x), WithLp.toLp 2 (fun a ↦ -h a x (Y x) (X x))) =
      (mlieBracket I X Y x, 0) :=
    Prod.ext htor (by simp [heq_norm])
  rw [← sub_apply, ← map_sub, hsub_pair]

private lemma thetaDualVec_deriv_Z
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) {U₀ : Opens M}
    {e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (he₁_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, e₁ A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (he₁_par : ∀ A, ∀ x ∈ U₀, directSumConnection g cov h hDual τ (e₁ A) x = 0)
    {Z : Π y : M, TangentSpace I y} {x : M} (hx : x ∈ U₀) (hZ : MDiffAt (T% Z) x)
    (v : TangentSpace I x) (A : Fin (Module.finrank ℝ EM + r)) :
    mvfderiv I (fun y ↦ thetaDualVec g e₁ y (Z y)) x v A =
      directSumMetric g r x (e₁ A x)
        (g.toNondegenerateMetric.conjugateConnection cov Z x v,
          WithLp.toLp 2 (fun a ↦ -hDual a x v (Z x))) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let N := Module.finrank ℝ EM + r
  let E_N := EuclideanSpace ℝ (Fin N)
  have heA : MDiffAt (fun y : M ↦ (⟨y, e₁ A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
    ((he₁_sm A x hx).contMDiffAt (U₀.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZ_sum : (fun y ↦ thetaDualVec g e₁ y (Z y)) =
      fun y ↦ ∑ B : Fin N, directSumMetric g r y (e₁ B y) (Z y, 0) •
        EuclideanSpace.single B (1 : ℝ) := funext fun y ↦ thetaDualVec_eq_sum g e₁ y (Z y)
  have hθZ_md : MDifferentiableAt I 𝓘(ℝ, E_N) (fun y ↦ thetaDualVec g e₁ y (Z y)) x := by
    rw [hZ_sum]
    refine mdifferentiableAt_finsetSum Finset.univ fun B _ ↦ ?_
    have heB : MDiffAt (fun y : M ↦ (⟨y, e₁ B y⟩ :
        TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))) x :=
      ((he₁_sm B x hx).contMDiffAt (U₀.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    exact (mdifferentiableAt_directSumMetric_apply g heB
      (mdifferentiableAt_directSum_mk_zero hZ)).smul mdifferentiableAt_const
  have hproj := (EuclideanSpace.proj A (𝕜 := ℝ) (ι := Fin N)).mvfderiv_comp_apply hθZ_md v
  change mvfderiv I (fun y ↦ thetaDualVec g e₁ y (Z y) A) x v =
    mvfderiv I (fun y ↦ thetaDualVec g e₁ y (Z y)) x v A at hproj
  rw [← hproj, show (fun y ↦ thetaDualVec g e₁ y (Z y) A) =
      fun y ↦ directSumMetric g r y (e₁ A y) (Z y, 0) from
        funext fun y ↦ thetaDualVec_apply g e₁ y (Z y) A,
    directSumMetric_conjugate g cov h hDual τ hh_sym hhDual_sym
      heA (mdifferentiableAt_directSum_mk_zero hZ) v,
    he₁_par A x hx, zero_apply, map_zero, zero_apply, zero_add]
  have hsec_eq : directSumDualConnection g cov h hDual τ (fun y ↦ (Z y, 0)) x v =
      (g.toNondegenerateMetric.conjugateConnection cov Z x v,
        WithLp.toLp 2 (fun a ↦ -hDual a x v (Z x))) := by
    ext
    · simp [directSumDualConnection_apply_fst]
    · dsimp only [PiLp.toLp_apply]
      rw [directSumDualConnection_apply_snd,
        show (fun _ : M ↦ (0 : EuclideanSpace ℝ (Fin r))) = 0 from rfl, mvfderiv_zero, zero_apply]
      simp
  rw [hsec_eq]

private lemma thetaDualVec_isClosed
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov) {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u) {U₀ : Opens M}
    {e₁ : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (he₁_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, e₁ A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (he₁_par : ∀ A, ∀ x ∈ U₀, directSumConnection g cov h hDual τ (e₁ A) x = 0)
    (X Y : Π y : M, TangentSpace I y) (x : M) (hx : x ∈ U₀)
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mvfderiv I (fun y ↦ thetaDualVec g e₁ y (Y y)) x (X x) -
        mvfderiv I (fun y ↦ thetaDualVec g e₁ y (X y)) x (Y x) =
      thetaDualVec g e₁ x (mlieBracket I X Y x) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hDualStat :=
    (g.toNondegenerateMetric.isStatisticalConnection_conjugateConnection_iff cov).mpr hstat
  ext A
  rw [PiLp.sub_apply,
    thetaDualVec_deriv_Z g cov hh_sym hhDual_sym he₁_sm he₁_par hx hY (X x) A,
    thetaDualVec_deriv_Z g cov hh_sym hhDual_sym he₁_sm he₁_par hx hX (Y x) A,
    thetaDualVec_apply]
  have heq_norm : WithLp.toLp 2 (fun a ↦ -hDual a x (X x) (Y x)) =
      WithLp.toLp 2 (fun a ↦ -hDual a x (Y x) (X x)) := by
    ext a; dsimp only; rw [hhDual_sym a x (X x) (Y x)]
  have htor : g.toNondegenerateMetric.conjugateConnection cov Y x (X x) -
      g.toNondegenerateMetric.conjugateConnection cov X x (Y x) = mlieBracket I X Y x :=
    (CovariantDerivative.isTorsionFree_iff _).mp hDualStat.isTorsionFree hX hY
  have hsub_pair :
      (g.toNondegenerateMetric.conjugateConnection cov Y x (X x),
          WithLp.toLp 2 (fun a ↦ -hDual a x (X x) (Y x))) -
        (g.toNondegenerateMetric.conjugateConnection cov X x (Y x),
          WithLp.toLp 2 (fun a ↦ -hDual a x (Y x) (X x))) =
      (mlieBracket I X Y x, 0) :=
    Prod.ext htor (by simp [heq_norm])
  rw [← map_sub, hsub_pair]

private lemma isLauritzenEmbedding_restrictOpen_of_primitives
    {EM HM M V : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    {U₃ U₄ U : Opens M} (hU₄_sub : (U₄ : Set M) ⊆ U₃) (hU_sub : (U : Set M) ⊆ U₄)
    {f₀ : M → V} {φ₀ : M → StrongDual ℝ V}
    (hf₀_cd : ContMDiffOn I 𝓘(ℝ, V) ∞ f₀ U₃)
    (hφ₀_cd : ContMDiffOn I 𝓘(ℝ, StrongDual ℝ V) ∞ φ₀ U₄)
    (hf_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, V) ∞ (f₀ ∘ (Subtype.val : U → M)))
    (hφ_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, StrongDual ℝ V) ∞
      (φ₀ ∘ (Subtype.val : U → M)))
    (hg₀ : ∀ {x : M}, x ∈ U₄ → ∀ (u v : TangentSpace I x),
      g.inner x u v = (mvfderiv I φ₀ x v) (mvfderiv I f₀ x u))
    (hcov₀ : ∀ (Y : Π y : M, TangentSpace I y) {x : M}, x ∈ U₄ → MDiffAt (T% Y) x →
      ∀ (v z : TangentSpace I x),
        g.inner x (cov Y x v) z =
          (mvfderiv I φ₀ x z) (mvfderiv I (fun y ↦ mvfderiv I f₀ y (Y y)) x v)) :
    IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
      (restrictOpenCovariantDerivative cov U)
      (f₀ ∘ (Subtype.val : U → M)) (φ₀ ∘ (Subtype.val : U → M)) := by
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  rw [isLauritzenEmbedding_def]
  refine ⟨hf_emb, hφ_emb, ?_, ?_⟩
  · intro x u v
    have hx₄ : (x : M) ∈ U₄ := hU_sub x.2
    have hf_md : MDiffAt f₀ (x : M) :=
      (hf₀_cd.contMDiffAt (U₃.isOpen.mem_nhds (hU₄_sub hx₄))).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ₀ (x : M) :=
      (hφ₀_cd.contMDiffAt (U₄.isOpen.mem_nhds hx₄)).mdifferentiableAt (by simp)
    have hsub_md : MDiffAt (Subtype.val : U → M) x :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    rw [g.restrictOpenTangentSpace_inner, hg₀ hx₄]
    rw [mvfderiv_comp_apply x hφ_md hsub_md v, mvfderiv_comp_apply x hf_md hsub_md u,
      TauCeti.Manifold.mfderiv_subtype_val]
    rfl
  · intro Y x hY v z
    have hx₄ : (x : M) ∈ U₄ := hU_sub x.2
    let YM : Π y : M, TangentSpace I y := fun y ↦ by
      classical
      exact if hy : y ∈ U then TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) ⟨y, hy⟩ (Y ⟨y, hy⟩)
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
      have hM_ev : (fun q : M ↦ (eM ⟨q, YM q⟩).2) =ᶠ[𝓝 (x : M)]
          fun q : M ↦ eM.continuousLinearMapAt ℝ q (YM q) :=
        Filter.eventually_of_mem (eM.open_baseSet.mem_nhds hxM) fun q hq ↦
          (eM.continuousLinearMapAt_apply_of_mem ℝ hq (YM q)).symm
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
      have hclm_M : MDiffAt (fun q : M ↦ eM.continuousLinearMapAt ℝ q (YM q)) (x : M) := by
        have hev_clm' : ((fun q : M ↦ eM.continuousLinearMapAt ℝ q (YM q)) ∘
            (Subtype.val : U → M)) =ᶠ[𝓝 x] fun y : U ↦ eU.continuousLinearMapAt ℝ y (Y y) :=
          hev_clm
        exact ((differentiableWithinAt_localInvariantProp (I := I)
          (I' := 𝓘(ℝ, EM))).liftPropAt_iff_comp_subtype_val (U := U)
          (fun q : M ↦ eM.continuousLinearMapAt ℝ q (YM q)) x).mpr
          (hclm_U.congr_of_eventuallyEq hev_clm')
      exact hclm_M.congr_of_eventuallyEq hM_ev
    have hφ_md : MDifferentiableAt I 𝓘(ℝ, StrongDual ℝ V) φ₀ (x : M) :=
      (hφ₀_cd.contMDiffAt (U₄.isOpen.mem_nhds hx₄)).mdifferentiableAt (by simp)
    have hsub_md : MDiffAt (Subtype.val : U → M) x :=
      contMDiff_subtype_val.mdifferentiableAt one_ne_zero
    have hfY : (fun y : U ↦ mvfderiv I (f₀ ∘ (Subtype.val : U → M)) y (Y y)) =
        (fun q : M ↦ mvfderiv I f₀ q (YM q)) ∘ (Subtype.val : U → M) := funext fun y ↦ by
      have hy₄ : (y : M) ∈ U₄ := hU_sub y.2
      have hfy_md : MDiffAt f₀ (y : M) :=
        (hf₀_cd.contMDiffAt (U₃.isOpen.mem_nhds (hU₄_sub hy₄))).mdifferentiableAt (by simp)
      have hsuby_md : MDiffAt (Subtype.val : U → M) y :=
        contMDiff_subtype_val.mdifferentiableAt one_ne_zero
      change mvfderiv I (f₀ ∘ (Subtype.val : U → M)) y (Y y) = mvfderiv I f₀ (y : M) (YM (y : M))
      rw [mvfderiv_comp_apply y hfy_md hsuby_md (Y y), TauCeti.Manifold.mfderiv_subtype_val]
      classical
      dsimp only [YM]
      split_ifs with h
      · rfl
      · exact absurd y.2 h
    have hfYM_md : MDiffAt (fun q : M ↦ mvfderiv I f₀ q (YM q)) (x : M) := by
      have hf₀_at : ContMDiffAt I 𝓘(ℝ, V) ∞ f₀ (x : M) :=
        hf₀_cd.contMDiffAt (U₃.isOpen.mem_nhds (hU₄_sub hx₄))
      exact TauCeti.mdifferentiableAt_mvfderiv_apply hf₀_at (by simp) hYM_md
    rw [g.restrictOpenTangentSpace_inner,
      tangentSpaceOpenEquiv_restrictOpenCovariantDerivative_eq cov U hY hYM_md hev_YM v,
      hcov₀ YM hx₄ hYM_md (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x v)
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x z)]
    change (mvfderiv I φ₀ (x : M) (TauCeti.Manifold.tangentSpaceOpenEquiv (I := I) x z)) _ =
      (mvfderiv I (φ₀ ∘ Subtype.val) x z)
        (mvfderiv I (fun y ↦ mvfderiv I (f₀ ∘ Subtype.val) y (Y y)) x v)
    rw [mvfderiv_comp_apply x hφ_md hsub_md z, hfY,
      mvfderiv_comp_apply x hfYM_md hsub_md v, TauCeti.Manifold.mfderiv_subtype_val]
    rfl

private lemma isLauritzenEmbedding_of_biorthogonal_primitives
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _)) {r : ℕ}
    {h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    {τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ}
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u)
    {U₀ : Opens M} {x₀ : M}
    {e₁ eDual : Fin (Module.finrank ℝ EM + r) → Π x : M, DirectSumBundle I M r x}
    (heDual_sm : ∀ A, CMDiff[(U₀ : Set M)] ∞ (fun y : M ↦ (⟨y, eDual A y⟩ :
      TotalSpace (EM × EuclideanSpace ℝ (Fin r)) (DirectSumBundle I M r))))
    (heDual_par : ∀ A, ∀ x ∈ U₀, directSumDualConnection g cov h hDual τ (eDual A) x = 0)
    (hexpand : ∀ x ∈ U₀, ∀ (w₁ w₂ : DirectSumBundle I M r x),
      ∑ A : Fin (Module.finrank ℝ EM + r),
        directSumMetric g r x w₁ (eDual A x) * directSumMetric g r x (e₁ A x) w₂ =
        directSumMetric g r x w₁ w₂)
    {U₃ U₄ : Opens M} (hx₀_U₄ : x₀ ∈ U₄) (hU₃_sub : (U₃ : Set M) ⊆ U₀)
    (hU₄_sub : (U₄ : Set M) ⊆ U₃)
    {f₀ : M → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))}
    {φ₀ : M → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))}
    (hf₀_cd : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))) ∞ f₀ U₃)
    (hφ₀_cd : ContMDiffOn I
      𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))) ∞ φ₀ U₄)
    (hf₀_deriv : ∀ x ∈ U₃, ∀ u : TangentSpace I x, mvfderiv I f₀ x u = thetaForm g eDual x u)
    (hφ₀_deriv : ∀ x ∈ U₄, ∀ v : TangentSpace I x, mvfderiv I φ₀ x v = thetaDualForm g e₁ x v) :
    ∃ (U : Opens M), x₀ ∈ U ∧
      ∃ (f : U → EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))
        (φ : U → StrongDual ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r)))),
        IsLauritzenEmbedding (g.restrictOpenTangentSpace U)
          (restrictOpenCovariantDerivative cov U) f φ := by
  let N := Module.finrank ℝ EM + r
  let E_N := EuclideanSpace ℝ (Fin N)
  have hg₀ {x : M} (hx : x ∈ U₄) (u v : TangentSpace I x) :
      g.inner x u v = (mvfderiv I φ₀ x v) (mvfderiv I f₀ x u) := by
    rw [hφ₀_deriv x hx v, hf₀_deriv x (hU₄_sub hx) u, thetaDualForm_apply]
    have hcongr : (∑ A : Fin N, directSumMetric g r x (e₁ A x) (v, 0) * thetaForm g eDual x u A) =
        ∑ A : Fin N, directSumMetric g r x (u, 0) (eDual A x) *
          directSumMetric g r x (e₁ A x) (v, 0) :=
      Finset.sum_congr rfl fun A _ ↦ by
        rw [thetaForm_apply g eDual x u A, mul_comm]
    rw [hcongr]
    have hsum := hexpand x (hU₃_sub (hU₄_sub hx)) (u, 0) (v, 0)
    rw [directSumMetric_apply, inner_zero_right, add_zero] at hsum
    exact hsum.symm
  have hcov₀ (Y : Π y : M, TangentSpace I y) {x : M} (hx : x ∈ U₄) (hY : MDiffAt (T% Y) x)
      (v z : TangentSpace I x) :
      g.inner x (cov Y x v) z =
        (mvfderiv I φ₀ x z) (mvfderiv I (fun y ↦ mvfderiv I f₀ y (Y y)) x v) := by
    have hev : (fun y ↦ mvfderiv I f₀ y (Y y)) =ᶠ[𝓝 x] fun y ↦ thetaForm g eDual y (Y y) := by
      filter_upwards [U₃.isOpen.mem_nhds (hU₄_sub hx)] with y hy
      exact hf₀_deriv y hy (Y y)
    rw [hev.mvfderiv_eq, hφ₀_deriv x hx z, thetaDualForm_apply]
    have hcongr :
        (∑ A : Fin N, directSumMetric g r x (e₁ A x) (z, 0) *
          mvfderiv I (fun y ↦ thetaForm g eDual y (Y y)) x v A) =
        ∑ A : Fin N, directSumMetric g r x
          (cov Y x v, WithLp.toLp 2 (fun a ↦ -h a x v (Y x))) (eDual A x) *
          directSumMetric g r x (e₁ A x) (z, 0) :=
      Finset.sum_congr rfl fun A _ ↦ by
        rw [thetaForm_deriv_Y g cov hh_sym hhDual_sym heDual_sm heDual_par
          (hU₃_sub (hU₄_sub hx)) hY v A, mul_comm]
    rw [hcongr]
    have hsum := hexpand x (hU₃_sub (hU₄_sub hx))
      (cov Y x v, WithLp.toLp 2 (fun a ↦ -h a x v (Y x))) (z, 0)
    rw [directSumMetric_apply, inner_zero_right, add_zero] at hsum
    exact hsum.symm
  have hinj_f₀ : Function.Injective (mfderiv I 𝓘(ℝ, E_N) f₀ x₀) := by
    intro u₁ u₂ hu
    rw [← sub_eq_zero]
    apply (g.toNondegenerateMetric.nondegenerate x₀).1
    intro v
    have h0 : mvfderiv I f₀ x₀ (u₁ - u₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hu
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hg₀ hx₀_U₄ (u₁ - u₂) v,
      h0, map_zero]
  have hinj_φ₀ : Function.Injective (mfderiv I 𝓘(ℝ, StrongDual ℝ E_N) φ₀ x₀) := by
    intro v₁ v₂ hv
    rw [← sub_eq_zero]
    apply (g.toNondegenerateMetric.nondegenerate x₀).1
    intro u
    have h0 : mvfderiv I φ₀ x₀ (v₁ - v₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hv
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, g.symm x₀ (v₁ - v₂) u,
      hg₀ hx₀_U₄ u (v₁ - v₂), h0, zero_apply]
  obtain ⟨U₅, hx₀_U₅, hU₅_sub, hf₅_emb⟩ := exists_open_isSmoothEmbedding_of_isImmersionAt
    (I := I) (J := 𝓘(ℝ, E_N)) hx₀_U₄ (hf₀_cd.mono hU₄_sub) hinj_f₀
  obtain ⟨U, hx₀_U, hU_sub, hφ_emb⟩ := exists_open_isSmoothEmbedding_of_isImmersionAt
    (I := I) (J := 𝓘(ℝ, StrongDual ℝ E_N)) hx₀_U₅ (hφ₀_cd.mono hU₅_sub) hinj_φ₀
  have hf_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, E_N) ∞ (f₀ ∘ (Subtype.val : U → M)) :=
    isSmoothEmbedding_subOpen hU_sub hf₅_emb
  exact ⟨U, hx₀_U, f₀ ∘ (Subtype.val : U → M), φ₀ ∘ (Subtype.val : U → M),
    isLauritzenEmbedding_restrictOpen_of_primitives g cov hU₄_sub (hU_sub.trans hU₅_sub)
      hf₀_cd hφ₀_cd hf_emb hφ_emb hg₀ hcov₀⟩

end Helpers

section MainBonnet

variable {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]

/-- **The Bonnet theorem for statistical manifolds** (`Theorem 1.1`, §3.2 of
`arXiv:2103.10102`): if `(M, g, cov)` is a statistical manifold admitting smooth symmetric tensors
`h`, `hDual` and normal connection form `τ` of rank `r` satisfying `IsGaussCodazziRicci`
(`(3.3)`), then `(M, g, cov)` is locally embeddable to a flat statistical manifold of
dimension `dim M + r` (stated for all `r : ℕ`, generalizing `0 < r`). -/
theorem bonnet
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    (hstat : g.toNondegenerateMetric.IsStatisticalConnection cov)
    [ContMDiffCovariantDerivative cov ∞] {r : ℕ}
    (h hDual : Fin r → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (τ : Fin r → Fin r → Π x : M, TangentSpace I x →L[ℝ] ℝ)
    (hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)))
    (hhDual : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (hDual a x)))
    (hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)))
    (hh_sym : ∀ a x u w, h a x u w = h a x w u)
    (hhDual_sym : ∀ a x u w, hDual a x u w = hDual a x w u)
    (hGCR : IsGaussCodazziRicci g cov h hDual τ) :
    IsLocallyEmbeddableToFlat.{v} g cov (Module.finrank ℝ EM + r) := by
  suffices hL : IsLocallyLauritzenEmbeddable.{0} g cov (Module.finrank ℝ EM + r) from
    (equivalence g cov (Module.finrank ℝ EM + r)).mpr hL
  rw [isLocallyLauritzenEmbeddable_def]
  intro x₀
  obtain ⟨U₀, hx₀_U₀, e₁, eDual, he₁_sm, heDual_sm, he₁_par, heDual_par, hexpand⟩ :=
    exists_biorthogonal_parallel_frames g cov hstat hh hhDual hτ hh_sym hhDual_sym hGCR x₀
  obtain ⟨U₃, hx₀_U₃, hU₃_sub, f₀, hf₀_cd, hf₀_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_U₀ (thetaForm g eDual)
      (contMDiffOn_thetaForm g heDual_sm)
      (thetaForm_isClosed g cov hstat hh_sym hhDual_sym heDual_sm heDual_par)
  obtain ⟨U₄, hx₀_U₄, hU₄_sub, ψ₀, hψ₀_cd, hψ₀_deriv⟩ :=
    exists_local_primitive_of_isClosed_on hx₀_U₃ (thetaDualVec g e₁)
      ((contMDiffOn_thetaDualVec g he₁_sm).mono hU₃_sub)
      (fun X Y x hx ↦ thetaDualVec_isClosed g cov hstat hh_sym hhDual_sym he₁_sm he₁_par
        X Y x (hU₃_sub hx))
  let E_N := EuclideanSpace ℝ (Fin (Module.finrank ℝ EM + r))
  let toDual : E_N →L[ℝ] StrongDual ℝ E_N :=
    (InnerProductSpace.toDual ℝ E_N).toContinuousLinearEquiv.toContinuousLinearMap
  let φ₀ : M → StrongDual ℝ E_N := toDual ∘ ψ₀
  have hφ₀_cd : ContMDiffOn I 𝓘(ℝ, StrongDual ℝ E_N) ∞ φ₀ U₄ :=
    toDual.contDiff.contMDiff.comp_contMDiffOn hψ₀_cd
  have hφ₀_deriv : ∀ x ∈ U₄, ∀ v : TangentSpace I x,
      mvfderiv I φ₀ x v = thetaDualForm g e₁ x v := fun x hx v ↦ by
    have hψ_md : MDifferentiableAt I 𝓘(ℝ, E_N) ψ₀ x :=
      (hψ₀_cd.contMDiffAt (U₄.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
    change mvfderiv I (toDual ∘ ψ₀) x v = toDual (thetaDualVec g e₁ x v)
    rw [toDual.mvfderiv_comp_apply hψ_md v, hψ₀_deriv x hx v]
  obtain ⟨U, hx₀_U, f, φ, hEmb⟩ :=
    isLauritzenEmbedding_of_biorthogonal_primitives g cov hh_sym hhDual_sym heDual_sm heDual_par
      hexpand hx₀_U₄ hU₃_sub hU₄_sub hf₀_cd hφ₀_cd hf₀_deriv hφ₀_deriv
  exact ⟨U, hx₀_U, E_N, inferInstance, inferInstance, inferInstance, f, φ,
    finrank_euclideanSpace_fin, hEmb⟩

end MainBonnet

section NonVacuity

private lemma isGaussCodazziRicci_of_constantCurvatureOne
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ EM (fun x : M ↦ TangentSpace I x))
    (cov : CovariantDerivative I EM (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (hderiv0 : ∀ x : M, cov.derivBilinearTensor g.toNondegenerateMetric x = 0)
    (hcurv : ∀ (x : M) (u v z : TangentSpace I x),
      cov.curvatureTensor x u v z = g.inner x v z • u - g.inner x u z • v) :
    IsGaussCodazziRicci g cov (fun (_ : Fin 1) x ↦ g.inner x) (fun (_ : Fin 1) x ↦ g.inner x)
      (fun (_ _ : Fin 1) _ ↦ 0) := by
  let h : Fin 1 → Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun _ x ↦ g.inner x
  let τ : Fin 1 → Fin 1 → Π x : M, TangentSpace I x →L[ℝ] ℝ := fun _ _ _ ↦ 0
  have hh : ∀ a, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) x (h a x)) :=
    fun _ ↦ g.contMDiff
  have hτ : ∀ a b, ContMDiff I (I.prod 𝓘(ℝ, EM →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EM →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (τ a b x)) :=
    fun _ _ ↦ contMDiff_zeroSection ℝ (fun y : M ↦ TangentSpace I y →L[ℝ] ℝ)
  have hS_id (a : Fin 1) (x : M) :
      shapeOperator g h a x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by
    ext u
    apply sub_eq_zero.mp
    apply (g.toNondegenerateMetric.nondegenerate x).1
    intro w
    rw [ContinuousLinearMap.toBilinForm_apply,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
      map_sub (g.inner x), sub_apply, sub_eq_zero, inner_shapeOperator]
    rfl
  have hS_deriv (a : Fin 1) (x : M) (u v : TangentSpace I x) :
      covDerivEnd cov (shapeOperator g h a) x u v = 0 := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let Y : Π y : M, TangentSpace I y := extend EM v
    have hY := mdifferentiableAt_extend I EM v (x := x)
    have hS := ((contMDiff_shapeOperator g hh a) x).mdifferentiableAt (by simp)
    have hSY : (fun y ↦ shapeOperator g h a y (Y y)) = Y := funext fun y ↦ by
      rw [hS_id a y, ContinuousLinearMap.id_apply]
    have hcov := covDerivEnd_apply cov hS hY u
    rw [extend_apply_self] at hcov
    rw [hcov, hSY, hS_id a x, ContinuousLinearMap.id_apply, sub_self]
  have hτ_deriv (a b : Fin 1) (x : M) (u v : TangentSpace I x) :
      covDerivOneForm cov (τ a b) x u v = 0 := by
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    let Y : Π y : M, TangentSpace I y := extend EM v
    have hY := mdifferentiableAt_extend I EM v (x := x)
    have hτα := (hτ a b x).mdifferentiableAt (by simp)
    have h0 : (fun y ↦ τ a b y (Y y)) = 0 := rfl
    have hc := covDerivOneForm_apply cov hτα hY u
    rw [extend_apply_self, h0, mvfderiv_zero, zero_apply] at hc
    simpa only [τ, zero_apply, sub_zero] using hc
  have hinner_eq : (g.inner : Π y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) =
      g.toNondegenerateMetric := funext fun y ↦ ContinuousLinearMap.ext fun u ↦
    ContinuousLinearMap.ext fun w ↦ (g.toNondegenerateMetric_apply y u w).symm
  rw [isGaussCodazziRicci_def]
  refine ⟨fun x u v z w ↦ ?_, fun a x u v z ↦ ?_, fun a x u v ↦ ?_, fun a b x u v ↦ ?_⟩
  · rw [hcurv x u v z, map_sub (g.inner x), sub_apply, map_smul (g.inner x), smul_apply,
      smul_eq_mul, map_smul (g.inner x), smul_apply, smul_eq_mul, Fin.sum_univ_one]
    ring
  · have hd0 : cov.derivBilinearTensor (g.inner) x = 0 := by
      rw [hinner_eq]; exact hderiv0 x
    change cov.derivBilinearTensor (h a) x v z u - cov.derivBilinearTensor (h a) x u z v +
      ∑ b : Fin 1, (τ a b x u * h b x v z - τ a b x v * h b x u z) = 0
    simp only [h, τ, zero_apply, zero_mul, sub_self, Finset.sum_const_zero, add_zero, hd0]
  · change covDerivEnd cov (shapeOperator g h a) x u v -
      covDerivEnd cov (shapeOperator g h a) x v u +
      ∑ b : Fin 1, (τ b a x v • shapeOperator g h b x u -
        τ b a x u • shapeOperator g h b x v) = 0
    simp only [hS_deriv, τ, zero_apply, zero_smul, sub_self, Finset.sum_const_zero, add_zero]
  · change covDerivOneForm cov (τ a b) x u v - covDerivOneForm cov (τ a b) x v u +
      ∑ c : Fin 1, (τ a c x u * τ c b x v - τ a c x v * τ c b x u) -
      (h a x u (shapeOperator g h b x v) - h a x v (shapeOperator g h b x u)) = 0
    rw [hτ_deriv a b x u v, hτ_deriv a b x v u, hS_id b x, ContinuousLinearMap.id_apply]
    simp only [τ, h, zero_apply, zero_mul, sub_self, Finset.sum_const_zero, add_zero, zero_sub,
      neg_eq_zero]
    exact sub_eq_zero.mpr (g.symm x u v)

local instance instFactFinrankFin3 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- Non-vacuity check: the unit round `2`-sphere `(S², g_round, ∇^{LC})` in `ℝ³` satisfies all
hypotheses of `bonnet` with `r = 1`, `h = hDual = g_round`, `τ = 0`, and hence is locally embeddable
into a flat `3`-dimensional statistical manifold. -/
theorem sphereRoundMetric_isLocallyEmbeddableToFlat :
    IsLocallyEmbeddableToFlat.{v}
      ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top)
      (CovariantDerivative.leviCivitaConnection (𝓡 2)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1) := by
  let g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) x) :=
    (TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE le_top
  let cov := CovariantDerivative.leviCivitaConnection (𝓡 2)
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  have hg_inner (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (u w : TangentSpace (𝓡 2) x) : g.inner x u w = inner ℝ u w := by
    dsimp only [g]
    rw [Bundle.ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
      TauCeti.inner_tangentSpace_sphere]
  have hmc : cov.IsMetricCompatible :=
    CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 2)
  have hderiv0 (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
      cov.derivBilinearTensor g.toNondegenerateMetric x = 0 :=
    (CovariantDerivative.isMetricCompatible_iff_derivBilinearTensor_eq_zero
      (b := g.toNondegenerateMetric) (cov := cov) fun y u w ↦ by
        rw [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hg_inner]).mp hmc x
  have htf : cov.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero cov).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 2)).torsion
  have hstat : g.toNondegenerateMetric.IsStatisticalConnection cov := by
    refine (g.toNondegenerateMetric.isStatisticalConnection_iff cov).mpr ⟨htf, ?_⟩
    rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.isCodazziPair_iff]
    intro x u w z
    rw [hderiv0 x]
    simp
  have hcurv (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (u v z : TangentSpace (𝓡 2) x) :
      cov.curvatureTensor x u v z = g.inner x v z • u - g.inner x u z • v := by
    rw [TauCeti.curvatureTensor_sphere x u v z, hg_inner x v z, hg_inner x u z]
  have hGCR := isGaussCodazziRicci_of_constantCurvatureOne g cov hderiv0 hcurv
  let h : Fin 1 → Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TangentSpace (𝓡 2) x →L[ℝ] TangentSpace (𝓡 2) x →L[ℝ] ℝ :=
    fun _ x ↦ g.inner x
  let τ : Fin 1 → Fin 1 → Π x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      TangentSpace (𝓡 2) x →L[ℝ] ℝ := fun _ _ _ ↦ 0
  have hh : ∀ a, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) y →L[ℝ] ℝ) x (h a x)) :=
    fun _ ↦ g.contMDiff
  have hτ : ∀ a b, ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        (E := fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          TangentSpace (𝓡 2) y →L[ℝ] ℝ) x (τ a b x)) :=
    fun _ _ ↦ contMDiff_zeroSection ℝ
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ TangentSpace (𝓡 2) y →L[ℝ] ℝ)
  exact bonnet g cov hstat h h τ hh hh hτ
    (fun _ x u w ↦ g.symm x u w) (fun _ x u w ↦ g.symm x u w) hGCR

end NonVacuity

end Papers.arxiv_2103_10102
