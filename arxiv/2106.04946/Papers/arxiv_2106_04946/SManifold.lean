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
public import Papers.arxiv_2106_04946.FramedDefs

import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# CR-Submanifolds of S-Manifolds for `arXiv:2106.04946` (§2.3)

Formalizes §2.3 (`L602–L646`) of `main.tex`:
- Totally geodesic `dim D^⊥ = 0` witnesses `idHorizCR` and `stdSphere3IdCR`
  (`stdSphere3IdCR_witness` on `id : S³ → S³` with `stdSphere3FramedPhi`, `s = 1`).
- Proper CR-submanifold `stdSphere3SplitCR` (`D = ker η₀`, `dim D = 2`; `D^⊥ = ℝ ∙ ξ₀`,
  `dim D^⊥ = 1`) on `S³`, the identity `(∇̄_{ξ_β} φ) W = 0` on `S`-manifolds, and the refutation
  `cor_2_3_1_false` of Corollary 2.3.1 on `stdSphere3SplitCR` over `stdSphere3FramedPhi`.
- Sharp positive Theorem 2.3.1 (`thm_2_3_1_of_s_eq_one`: for `s = 1`, totally umbilical +
  `D^⊥ ≠ ⊥` implies `dim D^⊥ = 1`; the `s ≥ 2` refutation `thm_2_3_1_false` lives in
  `SManifoldCounterexample.lean`).
- The sharp repaired characterization `thm_2_3_2_repaired` of totally geodesic vertical leaves
  under `IsAllXiSplit`, and the unconditional `s ≤ 1` (`s = 1`) corollaries `thm_2_3_2_of_le_one`
  and `thm_2_3_2_of_s_eq_one` via `isAllXiSplit_of_le_one`.
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Module Set VectorField
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2106_04946

open TauCeti.Manifold ContactGeometry PseudoRiemannianGeometry

/-! ### 1. Identity CR-Submanifolds on `S³` and Corollary 2.3.1 -/

section IdHorizWitness

variable
  {s : ℕ}
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]

omit [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)] in
private theorem contMDiff_id_tangentEndo :
    ContMDiff I_N (I_N.prod 𝓘(ℝ, E_N →L[ℝ] E_N)) ∞
      (fun x ↦ TotalSpace.mk' (E_N →L[ℝ] E_N)
        (E := fun y : N ↦ TangentSpace I_N y →L[ℝ] TangentSpace I_N y) x
        (ContinuousLinearMap.id ℝ (TangentSpace I_N x))) := by
  intro x
  refine (TauCeti.contMDiffAt_hom_bundle_iff
    (fun y : N ↦ ContinuousLinearMap.id ℝ (TangentSpace I_N y)) x).2 fun v ↦ ?_
  exact (contMDiffAt_id : ContMDiffAt I_N.tangent I_N.tangent ∞ id
    (TotalSpace.mk x v : TangentBundle I_N N))

private theorem idCR_isTotallyGeodesic {S : FramedMetricPhiStructure s I_N N}
    (C : FramedCRSubmanifold I_N S (id : N → N)) :
    IsTotallyGeodesic C.pseudoImm := by
  intro x u v
  have hs := sff_mem_normalSpace C.pseudoImm x u v
  have hm := (mem_normalSpace_iff C.metricN id x _).mp hs
    (sff C.metricM C.metricN id C.pseudoImm x u v)
  rw [mfderiv_id, ContinuousLinearMap.id_apply, FramedCRSubmanifold.metricN_apply] at hm
  exact inner_self_eq_zero.mp hm

/-- Any framed metric `φ`-manifold `N` viewed as a CR-submanifold of itself via `id : N → N`
with `D = TM` and `D^⊥ = 0`. -/
@[expose] def idHorizCR (S : FramedMetricPhiStructure s I_N N) :
    FramedCRSubmanifold I_N S (id : N → N) where
  isImmersion := TauCeti.IsIsometricImmersion.id I_N N ∞
  ξ_mem_range x α := ⟨S.ξ x α, by simp [mfderiv_id]⟩
  horiz _ := ⊤
  vert _ := ⊥
  isCompl _ := isCompl_top_bot
  orthogonal _ _ _ _ hv := by
    rw [Submodule.mem_bot] at hv
    simp [hv]
  contMDiff_projH := by
    have hpt : ∀ x : N, clmProjOfIsCompl
          (isCompl_top_bot : IsCompl (⊤ : Submodule ℝ (TangentSpace I_N x)) ⊥) =
        ContinuousLinearMap.id ℝ (TangentSpace I_N x) := fun x ↦ by
      ext u; exact clmProjOfIsCompl_of_left isCompl_top_bot trivial
    simp_rw [hpt]
    exact contMDiff_id_tangentEndo (I_N := I_N) (N := N)
  φ_horiz x u _ := ⟨S.φ x u, trivial, by simp [mfderiv_id]⟩
  φ_vert x u hu := by
    rw [Submodule.mem_bot] at hu
    simp [hu]

@[simp]
theorem idHorizCR_horiz (S : FramedMetricPhiStructure s I_N N) (x : N) :
    (idHorizCR S).horiz x = ⊤ := rfl

@[simp]
theorem idHorizCR_vert (S : FramedMetricPhiStructure s I_N N) (x : N) :
    (idHorizCR S).vert x = ⊥ := rfl

theorem idHorizCR_isTotallyGeodesic (S : FramedMetricPhiStructure s I_N N) :
    IsTotallyGeodesic (idHorizCR S).pseudoImm :=
  idCR_isTotallyGeodesic (idHorizCR S)

theorem idHorizCR_isTotallyUmbilical (S : FramedMetricPhiStructure s I_N N) :
    IsTotallyUmbilical (idHorizCR S).pseudoImm :=
  (idHorizCR_isTotallyGeodesic S).isTotallyUmbilical

theorem idHorizCR_finrank_vert (S : FramedMetricPhiStructure s I_N N) (x : N) :
    Module.finrank ℝ ((idHorizCR S).vert x) = 0 := by
  rw [idHorizCR_vert]
  exact finrank_bot ℝ (TangentSpace I_N x)

end IdHorizWitness

section Sphere3WitnessAndCor231

/-- Canonical `1`-framed `S`-manifold `S³` viewed as a `D = TM`, `D^⊥ = 0` CR-submanifold of
itself via `id : S³ → S³`. -/
@[expose] def stdSphere3IdCR :
    FramedCRSubmanifold (𝓡 3) stdSphere3FramedPhi
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  idHorizCR stdSphere3FramedPhi

/-- Positive non-vacuity and totally geodesic `dim D^⊥ = 0` boundary witness on `S³` (`s = 1`). -/
theorem stdSphere3IdCR_witness :
    stdSphere3FramedPhi.IsSManifold ∧
      (∃ (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u : TangentSpace (𝓡 3) p),
        stdSphere3FramedPhi.φ p u ≠ 0) ∧
      IsTotallyGeodesic stdSphere3IdCR.pseudoImm ∧
      IsTotallyUmbilical stdSphere3IdCR.pseudoImm ∧
      ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        Module.finrank ℝ (stdSphere3IdCR.vert p) = 0 :=
  ⟨isSManifold_stdSphere3FramedPhi, exists_φ_ne_zero_stdSphere3FramedPhi,
    idHorizCR_isTotallyGeodesic stdSphere3FramedPhi,
    idHorizCR_isTotallyUmbilical stdSphere3FramedPhi,
    idHorizCR_finrank_vert stdSphere3FramedPhi⟩

private theorem isCompl_stdSphere3Split
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsCompl (LinearMap.ker (stdSphere3FramedPhi.η p 0))
      (ℝ ∙ stdSphere3FramedPhi.ξ p 0) := by
  rw [isCompl_iff]
  refine ⟨disjoint_iff.2 ((Submodule.eq_bot_iff _).2 fun u ⟨huH, huV⟩ ↦ ?_),
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun u ↦ ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp huV
    have h0 : stdSphere3FramedPhi.η p 0 (c • stdSphere3FramedPhi.ξ p 0) = 0 := huH
    rw [map_smul, smul_eq_mul, stdSphere3FramedPhi.η_ξ_self, mul_one] at h0
    simp [h0]
  · have hH : -stdSphere3FramedPhi.φ p (stdSphere3FramedPhi.φ p u) ∈
        LinearMap.ker (stdSphere3FramedPhi.η p 0) := by
      rw [LinearMap.mem_ker, map_neg, stdSphere3FramedPhi.η_φ, neg_zero]
    have hV : stdSphere3FramedPhi.η p 0 u • stdSphere3FramedPhi.ξ p 0 ∈
        ℝ ∙ stdSphere3FramedPhi.ξ p 0 :=
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hsum : -stdSphere3FramedPhi.φ p (stdSphere3FramedPhi.φ p u) +
        stdSphere3FramedPhi.η p 0 u • stdSphere3FramedPhi.ξ p 0 = u := by
      rw [stdSphere3FramedPhi.φ_apply_φ]; simp
    rw [← hsum]
    exact Submodule.add_mem_sup hH hV

private theorem stdSphere3Split_clmProj_apply
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u : TangentSpace (𝓡 3) p) :
    clmProjOfIsCompl (isCompl_stdSphere3Split p) u =
      -stdSphere3FramedPhi.φ p (stdSphere3FramedPhi.φ p u) := by
  have hH : -stdSphere3FramedPhi.φ p (stdSphere3FramedPhi.φ p u) ∈
      LinearMap.ker (stdSphere3FramedPhi.η p 0) := by
    rw [LinearMap.mem_ker, map_neg, stdSphere3FramedPhi.η_φ, neg_zero]
  have hV : stdSphere3FramedPhi.η p 0 u • stdSphere3FramedPhi.ξ p 0 ∈
      ℝ ∙ stdSphere3FramedPhi.ξ p 0 :=
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hsum : -stdSphere3FramedPhi.φ p (stdSphere3FramedPhi.φ p u) +
      stdSphere3FramedPhi.η p 0 u • stdSphere3FramedPhi.ξ p 0 = u := by
    rw [stdSphere3FramedPhi.φ_apply_φ]; simp
  nth_rw 1 [← hsum]
  rw [map_add, clmProjOfIsCompl_of_left _ hH, clmProjOfIsCompl_of_right _ hV, add_zero]

/-- Proper CR-submanifold `id : S³ → S³` of `stdSphere3FramedPhi` (`s = 1`) with
`D = ker η₀` (`dim = 2`) and `D^⊥ = ℝ ∙ ξ₀` (`dim = 1`). -/
@[expose] def stdSphere3SplitCR :
    FramedCRSubmanifold (𝓡 3) stdSphere3FramedPhi
      (id : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  isImmersion := TauCeti.IsIsometricImmersion.id (𝓡 3) _ ∞
  ξ_mem_range p α := ⟨stdSphere3FramedPhi.ξ p α, by simp [mfderiv_id]⟩
  horiz p := LinearMap.ker (stdSphere3FramedPhi.η p 0)
  vert p := ℝ ∙ stdSphere3FramedPhi.ξ p 0
  isCompl := fun p ↦ by exact isCompl_stdSphere3Split p
  orthogonal p _ _ hu hv := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [real_inner_smul_right, stdSphere3FramedPhi.inner_ξ_right, LinearMap.mem_ker.mp hu,
      mul_zero]
  contMDiff_projH := by
    exact (TauCeti.Manifold.contMDiff_hom_iff _).2 fun s hs ↦
      ((stdSphere3FramedPhi.contMDiff_φ_apply
        (stdSphere3FramedPhi.contMDiff_φ_apply hs)).neg_section).congr fun p ↦
        congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) p)
          (stdSphere3Split_clmProj_apply p (s p))
  φ_horiz p u _ := ⟨stdSphere3FramedPhi.φ p u, by
    rw [LinearMap.mem_ker, stdSphere3FramedPhi.η_φ], by simp [mfderiv_id]⟩
  φ_vert p u hu := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    simp [mfderiv_id]

@[simp]
theorem stdSphere3SplitCR_horiz (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stdSphere3SplitCR.horiz p = LinearMap.ker (stdSphere3FramedPhi.η p 0) := rfl

@[simp]
theorem stdSphere3SplitCR_vert (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stdSphere3SplitCR.vert p = ℝ ∙ stdSphere3FramedPhi.ξ p 0 := rfl

theorem stdSphere3SplitCR_finrank_vert (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Module.finrank ℝ (stdSphere3SplitCR.vert p) = 1 := by
  rw [stdSphere3SplitCR_vert, finrank_span_singleton (stdSphere3FramedPhi.ξ_ne_zero p 0)]

theorem stdSphere3SplitCR_finrank_horiz (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Module.finrank ℝ (stdSphere3SplitCR.horiz p) = 2 := by
  have hadd := Submodule.finrank_add_eq_of_isCompl (stdSphere3SplitCR.isCompl p)
  have hts : Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3
    rw [finrank_euclideanSpace_fin]
  rw [stdSphere3SplitCR_finrank_vert, hts] at hadd
  omega

theorem stdSphere3SplitCR_horiz_ne_bot (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stdSphere3SplitCR.horiz p ≠ ⊥ := by
  intro h; have hf := stdSphere3SplitCR_finrank_horiz p; rw [h, finrank_bot] at hf; omega

theorem stdSphere3SplitCR_vert_ne_bot (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    stdSphere3SplitCR.vert p ≠ ⊥ := by
  intro h; have hf := stdSphere3SplitCR_finrank_vert p; rw [h, finrank_bot] at hf; omega

theorem stdSphere3SplitCR_isTotallyGeodesic :
    IsTotallyGeodesic stdSphere3SplitCR.pseudoImm :=
  idCR_isTotallyGeodesic stdSphere3SplitCR

/-- On every `S`-manifold, `(∇̄_{ξ_β} φ) W = 0` holds for every differentiable vector field
`W` (and therefore `⟪(∇̄_{ξ_β} φ) W, ξ_β⟫ = 0`). -/
theorem covDerivPhi_ξ_eq_zero_of_isSManifold
    {s : ℕ}
    {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
    {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
    [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
    {S : FramedMetricPhiStructure s I_N N} (hS : S.IsSManifold)
    (β : Fin s) {W : Π y : N, TangentSpace I_N y} {x : N} (hW : MDiffAt (T% W) x) :
    S.covDerivPhi W x (S.ξ x β) = 0 := by
  rw [hS.covDerivPhi_eq x (S.ξ x β) hW]
  simp [S.φ_ξ]

/-- Verification of `(2.31')` in `main.tex` (`L625–L627`) on `stdSphere3FramedPhi`:
`⟪(∇̄_{ξ₀} φ) W, ξ₀⟫ = 0` for all differentiable `W`. -/
theorem cor_2_3_1_stdSphere3_inner_covDerivPhi_ξ
    {W : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hW : MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% W) x) :
    inner ℝ (stdSphere3FramedPhi.covDerivPhi W x (stdSphere3FramedPhi.ξ x 0))
      (stdSphere3FramedPhi.ξ x 0) = 0 := by
  rw [covDerivPhi_ξ_eq_zero_of_isSManifold isSManifold_stdSphere3FramedPhi 0 hW,
    inner_zero_left]

/-- **Refutation of Corollary 2.3.1** (`L620`): although `stdSphere3FramedPhi` is an `S`-manifold
with proper (`D ≠ ⊥`, `D^⊥ ≠ ⊥`) totally geodesic CR-submanifold `stdSphere3SplitCR` and
`⟪(∇̄_{ξ₀} φ) W, ξ₀⟫ = 0` holds everywhere, neither `stdSphere3FramedPhi` nor `stdSphere3SplitCR`
is cosymplectic (`∇̄ φ ≠ 0`, `∇̄ ξ₀ ≠ 0`, `∇̄ P ≠ 0`, `∇ ξ_tan ≠ 0`, and
`¬ (stdSphereSasakianStructure 1).IsCosymplectic`). -/
theorem cor_2_3_1_false :
    stdSphere3FramedPhi.IsSManifold ∧
      (∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        stdSphere3SplitCR.horiz p ≠ ⊥ ∧ stdSphere3SplitCR.vert p ≠ ⊥) ∧
      (∀ {W : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
        {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
          MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% W) x →
          inner ℝ (stdSphere3FramedPhi.covDerivPhi W x (stdSphere3FramedPhi.ξ x 0))
            (stdSphere3FramedPhi.ξ x 0) = 0) ∧
      (¬ ∀ (Y : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u : TangentSpace (𝓡 3) x),
          MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% Y) x →
            stdSphere3FramedPhi.covDerivPhi Y x u = 0) ∧
      (¬ ∀ (α : Fin 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (u : TangentSpace (𝓡 3) x),
          CovariantDerivative.leviCivitaConnection (𝓡 3)
            (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
            (fun y ↦ stdSphere3FramedPhi.ξ y α) x u = 0) ∧
      (¬ ∀ (Y : Π y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
          (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (u : TangentSpace (𝓡 3) x),
          MDifferentiableAt (𝓡 3) (𝓡 3).tangent (T% Y) x →
            stdSphere3SplitCR.covDerivTanPhi Y x u = 0) ∧
      (¬ ∀ (α : Fin 1) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (u : TangentSpace (𝓡 3) x),
          stdSphere3SplitCR.metricM.leviCivitaConnection
            (fun y ↦ stdSphere3SplitCR.ξ_tan y α) x u = 0) ∧
      ¬ (stdSphereSasakianStructure 1).IsCosymplectic := by
  obtain ⟨p, u, hu⟩ := exists_φ_ne_zero_stdSphere3FramedPhi
  let u' : TangentSpace (𝓡 3) p := stdSphere3SplitCR.projH p u
  have hu'H : u' ∈ stdSphere3SplitCR.horiz p := stdSphere3SplitCR.projH_mem p u
  have hφu' : stdSphere3FramedPhi.φ p u' = stdSphere3FramedPhi.φ p u := by
    change stdSphere3FramedPhi.φ p (clmProjOfIsCompl (isCompl_stdSphere3Split p) u) = _
    rw [stdSphere3Split_clmProj_apply, map_neg, stdSphere3FramedPhi.φ_φ_φ, neg_neg]
  have hφu'_ne : stdSphere3FramedPhi.φ p u' ≠ 0 := hφu' ▸ hu
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hφu'_ne (by rw [h0, map_zero])
  have hcovφ : stdSphere3FramedPhi.covDerivPhi
      (fun y ↦ stdSphere3FramedPhi.ξ y 0) p u' ≠ 0 := by
    rw [stdSphere3FramedPhi.covDerivPhi_ξ 0 p u',
      isSManifold_stdSphere3FramedPhi.cov_ξ_eq 0 p u', map_neg, neg_neg]
    intro h2
    have h3 := congrArg (stdSphere3FramedPhi.φ p) h2
    rw [stdSphere3FramedPhi.φ_φ_φ, map_zero, neg_eq_zero] at h3
    exact hφu'_ne h3
  have hcovξ : CovariantDerivative.leviCivitaConnection (𝓡 3)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (fun y ↦ stdSphere3FramedPhi.ξ y 0) p u' ≠ 0 := by
    rw [isSManifold_stdSphere3FramedPhi.cov_ξ_eq 0 p u', neg_ne_zero]
    exact hφu'_ne
  have htan : ∀ (y) (v), stdSphere3SplitCR.tanPhi y v = stdSphere3FramedPhi.φ y v := fun y v ↦ by
    rw [← stdSphere3SplitCR.projH_add_projV y v, map_add, map_add,
      stdSphere3SplitCR.tanPhi_of_mem_vert (stdSphere3SplitCR.projV_mem y v)]
    have h1 : stdSphere3SplitCR.tanPhi y (stdSphere3SplitCR.projH y v) =
        stdSphere3FramedPhi.φ y (stdSphere3SplitCR.projH y v) := by
      simpa [mfderiv_id] using
        stdSphere3SplitCR.mfderiv_tanPhi_of_mem_horiz (stdSphere3SplitCR.projH_mem y v)
    have h2 : stdSphere3FramedPhi.φ y (stdSphere3SplitCR.projV y v) = 0 := by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (stdSphere3SplitCR_vert y ▸ stdSphere3SplitCR.projV_mem y v)
      rw [← hc, map_smul, stdSphere3FramedPhi.φ_ξ, smul_zero]
    rw [h1, h2]
  have hξpt : ∀ y, stdSphere3SplitCR.ξ_tan y 0 = stdSphere3FramedPhi.ξ y 0 := fun y ↦ by
    simpa [mfderiv_id] using stdSphere3SplitCR.mfderiv_ξ_tan y 0
  have hcovTanξ_eq : stdSphere3SplitCR.metricM.leviCivitaConnection
      (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) p u' = -stdSphere3FramedPhi.φ p u' := by
    rw [leviCivitaConnection_ofRiemannianBundle_eq (stdSphere3SplitCR.mdifferentiableAt_ξ_tan 0 p),
      show (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) = fun y ↦ stdSphere3FramedPhi.ξ y 0 from
        funext hξpt,
      isSManifold_stdSphere3FramedPhi.cov_ξ_eq 0 p u']
  have hcovTanφ_eq : stdSphere3SplitCR.covDerivTanPhi
      (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) p u' = -u' := by
    change stdSphere3SplitCR.metricM.leviCivitaConnection
        (fun y ↦ stdSphere3SplitCR.tanPhi y (stdSphere3SplitCR.ξ_tan y 0)) p u' -
      stdSphere3SplitCR.tanPhi p (stdSphere3SplitCR.metricM.leviCivitaConnection
        (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) p u') = -u'
    rw [show (fun y ↦ stdSphere3SplitCR.tanPhi y (stdSphere3SplitCR.ξ_tan y 0)) = 0 from
        funext fun y ↦ stdSphere3SplitCR.tanPhi_ξ_tan y 0,
      stdSphere3SplitCR.metricM.leviCivitaConnection.isCovariantDerivativeOnUniv.zero
        (Set.mem_univ p), zero_apply, zero_sub, hcovTanξ_eq, htan, map_neg, neg_neg,
      stdSphere3FramedPhi.φ_apply_φ, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, LinearMap.mem_ker.mp hu'H, zero_smul, add_zero]
  have hcovTanφ : stdSphere3SplitCR.covDerivTanPhi
      (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) p u' ≠ 0 := by
    rw [hcovTanφ_eq, neg_ne_zero]; exact hu'_ne
  have hcovTanξ : stdSphere3SplitCR.metricM.leviCivitaConnection
      (fun y ↦ stdSphere3SplitCR.ξ_tan y 0) p u' ≠ 0 := by
    rw [hcovTanξ_eq, neg_ne_zero]; exact hφu'_ne
  have hnotCosymp : ¬ (stdSphereSasakianStructure 1).IsCosymplectic := by
    intro hc
    obtain ⟨X, hX, hXp⟩ :=
      FiberBundle.exists_contMDiff_section_eq (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ u'
    have h0 := (AlmostContactMetricStructure.isCosymplectic_iff _).mp hc hX
      (stdSphereSasakianStructure 1).contMDiff_ξ p
    rw [← FramedMetricPhiStructure.ofAlmostContactMetric_covDerivPhi, hXp] at h0
    exact hcovφ h0
  refine ⟨isSManifold_stdSphere3FramedPhi,
    fun q ↦ ⟨stdSphere3SplitCR_horiz_ne_bot q, stdSphere3SplitCR_vert_ne_bot q⟩,
    fun hW ↦ cor_2_3_1_stdSphere3_inner_covDerivPhi_ξ hW,
    fun h ↦ hcovφ (h _ p u' (stdSphere3FramedPhi.mdifferentiableAt_ξ 0 p)),
    fun h ↦ hcovξ (h 0 p u'),
    fun h ↦ hcovTanφ (h _ p u' (stdSphere3SplitCR.mdifferentiableAt_ξ_tan 0 p)),
    fun h ↦ hcovTanξ (h 0 p u'), hnotCosymp⟩

end Sphere3WitnessAndCor231

/-! ### 2. Sharp Theorem 2.3.1 (`s = 1`), Repaired Theorem 2.3.2 (`IsAllXiSplit`), and `s ≤ 1` -/

namespace FramedCRSubmanifold

section Thm231OfSEqOne

variable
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
  {S : FramedMetricPhiStructure 1 I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι)

/-- **Sharp positive Theorem 2.3.1 for `s = 1`**: on a totally umbilical CR-submanifold of a
`1`-framed `S`-manifold with `D^⊥_x ≠ ⊥` everywhere, `ξ_tan x 0 ∈ D^⊥_x` and
`D^⊥_x = ℝ ∙ ξ_tan x 0`, hence `dim D^⊥_x = 1` at every point `x`. -/
theorem thm_2_3_1_of_s_eq_one (hS : S.IsSManifold)
    (humb : IsTotallyUmbilical C.pseudoImm) (hvert : ∀ x : M, C.vert x ≠ ⊥)
    (x : M) : Module.finrank ℝ (C.vert x) = 1 := by
  obtain ⟨H, _, hH⟩ := humb x
  have hker : ∀ v ∈ C.vert x, C.η_tan x 0 v = 0 → v = 0 := by
    intro v hv hη
    have hsff1 : sff C.metricM C.metricN ι C.pseudoImm x v (C.ξ_tan x 0) = 0 := by
      rw [hH v (C.ξ_tan x 0), C.metricM_apply, real_inner_comm]
      change C.η_tan x 0 v • H = 0
      rw [hη, zero_smul]
    have hsff2 : sff C.metricM C.metricN ι C.pseudoImm x v (C.ξ_tan x 0) =
        -S.φ (ι x) (mfderiv I_M I_N ι x v) := by
      rw [C.sff_ξ_tan_eq_normalProj_cov_ξ 0 x v, hS.cov_ξ_eq 0 (ι x) (mfderiv I_M I_N ι x v)]
      exact normalProj_apply_of_mem_normalSpace C.metricM x
        ((normalSpace (I_M := I_M) C.metricN ι x).neg_mem (C.φ_vert x hv))
    have hφ0 : S.φ (ι x) (mfderiv I_M I_N ι x v) = 0 := by
      rw [hsff1] at hsff2
      exact neg_eq_zero.mp hsff2.symm
    have hφ2 := congrArg (S.φ (ι x)) hφ0
    rw [S.φ_apply_φ, map_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      ← C.η_tan_eq_η, hη, zero_smul, add_zero, neg_eq_zero] at hφ2
    exact C.pseudoImm.mfderiv_injective x (hφ2.trans (map_zero _).symm)
  rcases C.isAllXiSplit_of_le_one (le_refl 1) x 0 with hξH | hξV
  · exfalso
    apply hvert x
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact hker v hv (C.orthogonal x hξH hv)
  · have hle : C.vert x ≤ ℝ ∙ C.ξ_tan x 0 := by
      intro v hv
      have hv₀ : v - C.η_tan x 0 v • C.ξ_tan x 0 ∈ C.vert x :=
        (C.vert x).sub_mem hv ((C.vert x).smul_mem _ hξV)
      have hη₀ : C.η_tan x 0 (v - C.η_tan x 0 v • C.ξ_tan x 0) = 0 := by
        change inner ℝ (C.ξ_tan x 0) (v - C.η_tan x 0 v • C.ξ_tan x 0) = 0
        rw [inner_sub_right, real_inner_smul_right, C.inner_ξ_tan_ξ_tan,
          ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), mul_one]
        change C.η_tan x 0 v - C.η_tan x 0 v = 0
        ring
      have h0 := sub_eq_zero.mp (hker _ hv₀ hη₀)
      rw [h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have hge : ℝ ∙ C.ξ_tan x 0 ≤ C.vert x :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hξV)
    have heq : C.vert x = ℝ ∙ C.ξ_tan x 0 := le_antisymm hle hge
    have hne : C.ξ_tan x 0 ≠ 0 := fun h0 ↦ by
      have hi := C.inner_ξ_tan_ξ_tan x 0 0
      rw [h0, inner_zero_left, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hi
      norm_num at hi
    rw [heq, finrank_span_singleton hne]

end Thm231OfSEqOne

section RepairedThm232

variable
  {s : ℕ}
  {E_N : Type*} [NormedAddCommGroup E_N] [NormedSpace ℝ E_N] [FiniteDimensional ℝ E_N]
  {H_N : Type*} [TopologicalSpace H_N] {I_N : ModelWithCorners ℝ E_N H_N}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H_N N] [IsManifold I_N ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I_N y)]
  [IsContMDiffRiemannianBundle I_N ∞ E_N (fun y : N ↦ TangentSpace I_N y)]
  {E_M : Type*} [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M]
  {H_M : Type*} [TopologicalSpace H_M] {I_M : ModelWithCorners ℝ E_M H_M}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H_M M] [IsManifold I_M ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I_M x)]
  [IsContMDiffRiemannianBundle I_M ∞ E_M (fun x : M ↦ TangentSpace I_M x)]
  {S : FramedMetricPhiStructure s I_N N} {ι : M → N} (C : FramedCRSubmanifold I_M S ι)

/-- Tangential `(2.14)` identity specialized to an `S`-manifold (`(1.24)`). -/
theorem tangentRetract_covDerivPhi_eq_of_isSManifold
    (hS : S.IsSManifold) {Y : Π y : M, TangentSpace I_M y} {x : M}
    (hY : MDiffAt (T% Y) x) (u : TangentSpace I_M x) :
    C.covDerivTanPhi Y x u - shapeOp C.pseudoImm x (C.normPhi x (Y x)) u -
      C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x u (Y x)) =
      ∑ α : Fin s, (inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x u))
          (S.φ (ι x) (mfderiv I_M I_N ι x (Y x))) • C.ξ_tan x α +
        C.η_tan x α (Y x) • (-u + ∑ β : Fin s, C.η_tan x β u • C.ξ_tan x β)) := by
  let dιu : TangentSpace I_N (ι x) := mfderiv I_M I_N ι x u
  let F : TangentSpace I_N (ι x) →ₗ[ℝ] TangentSpace I_N (ι x) :=
    { toFun := fun v ↦ ∑ α : Fin s, (inner ℝ (S.φ (ι x) dιu) (S.φ (ι x) v) • S.ξ (ι x) α +
        S.η (ι x) α v • S.φ (ι x) (S.φ (ι x) dιu))
      map_add' := fun v₁ v₂ ↦ by
        simp only [map_add, inner_add_right, add_smul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ by abel
      map_smul' := fun r v ↦ by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul, smul_smul,
          Finset.smul_sum, smul_add] }
  have hF : ∀ Z : Π z : N, TangentSpace I_N z, MDiffAt (T% Z) (ι x) →
      S.covDerivPhi Z (ι x) dιu = F (Z (ι x)) := fun Z hZ ↦ hS.covDerivPhi_eq (ι x) dιu hZ
  have hdecomp := C.tangentRetract_covDerivPhi_eq hY u
  rw [C.ambientCov_φ_sub_eq_of_covDerivPhi_tensor hY u F hF] at hdecomp
  rw [← hdecomp]
  change tangentRetract C.metricM C.metricN ι x
      (∑ α : Fin s, (inner ℝ (S.φ (ι x) dιu) (S.φ (ι x) (mfderiv I_M I_N ι x (Y x))) •
          S.ξ (ι x) α +
        S.η (ι x) α (mfderiv I_M I_N ι x (Y x)) • S.φ (ι x) (S.φ (ι x) dιu))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_add, map_smul, map_smul, C.η_tan_eq_η, ← C.mfderiv_ξ_tan x α,
    tangentRetract_mfderiv C.pseudoImm, S.φ_apply_φ (ι x) dιu, map_add, map_neg, map_sum,
    tangentRetract_mfderiv C.pseudoImm]
  have hsum_inner :
      ∑ β : Fin s, (tangentRetract C.metricM C.metricN ι x)
          (S.η (ι x) β dιu • S.ξ (ι x) β) =
        ∑ β : Fin s, C.η_tan x β u • C.ξ_tan x β :=
    Finset.sum_congr rfl fun β _ ↦ by
      rw [map_smul, ← C.η_tan_eq_η x β u, ← C.mfderiv_ξ_tan x β,
        tangentRetract_mfderiv C.pseudoImm]
  rw [hsum_inner]

/-- Inner product of `∇_W Z̃` with `tanPhi x Y` for a local vertical section `Z̃` and
`W ∈ D^⊥ x`, `Y ∈ D x`, under `IsAllXiSplit`. -/
theorem inner_leviCivitaConnection_tanPhi_of_isSManifold
    (hS : S.IsSManifold) (hsplit : C.IsAllXiSplit)
    {U : Set M} (hU : IsOpen U) {Z : Π y : M, TangentSpace I_M y}
    (hZ : MDiff[U] (T% Z)) (hZU : ∀ y ∈ U, Z y ∈ C.vert y)
    {x : M} (hx : x ∈ U) {W Y : TangentSpace I_M x} (hW : W ∈ C.vert x) (hY : Y ∈ C.horiz x) :
    inner ℝ (C.metricM.leviCivitaConnection Z x W) (C.tanPhi x Y) =
      inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
          (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) +
        inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
          (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) *
          ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) := by
  have hZ_md : MDiffAt (T% Z) x := (hZ x hx).mdifferentiableAt (hU.mem_nhds hx)
  have htanZ_ev : (fun y ↦ C.tanPhi y (Z y)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact C.tanPhi_of_mem_vert (hZU y hy)
  have htanZ_md : MDiffAt (T% fun y ↦ C.tanPhi y (Z y)) x := C.mdifferentiableAt_tanPhi_apply hZ_md
  have hzero_md : MDiffAt (T% (0 : Π y : M, TangentSpace I_M y)) x :=
    (Bundle.contMDiff_zeroSection (n := ∞) (B := M) (F := E_M) (IB := I_M) ℝ
      (TangentSpace I_M) x).mdifferentiableAt (by simp)
  have hcov_zero : C.metricM.leviCivitaConnection (fun y ↦ C.tanPhi y (Z y)) x W = 0 := by
    rw [leviCivitaConnection_ofRiemannianBundle_eq htanZ_md]
    have hcongr := ((CovariantDerivative.leviCivitaConnection I_M M).isCovariantDerivativeOn
      (s := Set.univ)).congr_of_eventuallyEq htanZ_md hzero_md Filter.univ_mem htanZ_ev
    rw [congrArg (fun L ↦ L W) hcongr,
      ((CovariantDerivative.leviCivitaConnection I_M M).isCovariantDerivativeOn
        (s := Set.univ)).zero (Set.mem_univ x), zero_apply]
  have hcov_tan : C.covDerivTanPhi Z x W = -C.tanPhi x (C.metricM.leviCivitaConnection Z x W) := by
    change C.metricM.leviCivitaConnection (fun y ↦ C.tanPhi y (Z y)) x W -
      C.tanPhi x (C.metricM.leviCivitaConnection Z x W) = _
    rw [hcov_zero, zero_sub]
  have heq := congrArg (fun v ↦ inner ℝ v Y)
    (C.tangentRetract_covDerivPhi_eq_of_isSManifold hS hZ_md W)
  rw [inner_sub_left, inner_sub_left, hcov_tan, inner_neg_left,
    C.inner_tanPhi_left, neg_neg] at heq
  have hshape : inner ℝ (shapeOp C.pseudoImm x (C.normPhi x (Z x)) W) Y =
      inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) := by
    rw [← C.metricM_apply, apply_shapeOp_apply, C.metricN_apply,
      C.normPhi_of_mem_vert (hZU x hx)]
  have htanPhiN :
      inner ℝ (C.tanPhiN x (sff C.metricM C.metricN ι C.pseudoImm x W (Z x))) Y = 0 := by
    rw [real_inner_comm]
    exact C.orthogonal x hY (C.tanPhiN_mem_vert (sff_mem_normalSpace C.pseudoImm x W (Z x)))
  have hrhs : inner ℝ (∑ α : Fin s, (inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
          (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) • C.ξ_tan x α +
        C.η_tan x α (Z x) • (-W + ∑ β : Fin s, C.η_tan x β W • C.ξ_tan x β))) Y =
      inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
        (S.φ (ι x) (mfderiv I_M I_N ι x (Z x))) *
        ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) := by
    have hη_inner (γ : Fin s) (u : TangentSpace I_M x) :
        C.η_tan x γ u = inner ℝ (C.ξ_tan x γ) u := rfl
    rw [sum_inner]
    simp only [inner_add_left, real_inner_smul_left, ← C.η_tan_eq_η, hη_inner,
      inner_neg_left, sum_inner]
    have hWY : inner ℝ W Y = 0 := by rw [real_inner_comm]; exact C.orthogonal x hY hW
    have hkill : ∀ β : Fin s, inner ℝ (C.ξ_tan x β) W * inner ℝ (C.ξ_tan x β) Y = 0 := by
      intro β
      rcases hsplit x β with hξH | hξV
      · have h0 : inner ℝ (C.ξ_tan x β) W = 0 := C.orthogonal x hξH hW
        rw [h0, zero_mul]
      · have h0 : inner ℝ (C.ξ_tan x β) Y = 0 := by
          rw [real_inner_comm]; exact C.orthogonal x hY hξV
        rw [h0, mul_zero]
    simp only [hWY, neg_zero, hkill, Finset.sum_const_zero, add_zero, mul_zero,
      Finset.mul_sum]
  rw [hshape, htanPhiN, sub_zero, hrhs] at heq
  linarith

omit [T2Space N] in
/-- Under `IsAllXiSplit`, any characteristic vector `ξ_tan x α ∈ D x` stays in `D y` near `x`,
so `⟪∇_W Z̃, ξ_tan x α⟫ = 0` for local vertical sections `Z̃`. -/
theorem inner_leviCivitaConnection_ξ_tan_eq_zero_of_isSManifold
    (hS : S.IsSManifold) (hsplit : C.IsAllXiSplit)
    {U : Set M} (hU : IsOpen U) {Z : Π y : M, TangentSpace I_M y}
    (hZ : MDiff[U] (T% Z)) (hZU : ∀ y ∈ U, Z y ∈ C.vert y)
    {x : M} (hx : x ∈ U) {W : TangentSpace I_M x} (hW : W ∈ C.vert x)
    {α : Fin s} (hξH : C.ξ_tan x α ∈ C.horiz x) :
    inner ℝ (C.metricM.leviCivitaConnection Z x W) (C.ξ_tan x α) = 0 := by
  have hZ_md : MDiffAt (T% Z) x := (hZ x hx).mdifferentiableAt (hU.mem_nhds hx)
  let pξ : Π y : M, TangentSpace I_M y := fun y ↦ C.projH y (C.ξ_tan y α)
  have hpξ_sm : CMDiff ∞ (T% pξ) := C.contMDiff_projH.clm_bundle_apply (C.contMDiff_ξ_tan α)
  let f : M → ℝ := fun y ↦ inner ℝ (pξ y) (pξ y)
  have hf_sm : ContMDiff I_M 𝓘(ℝ) ∞ f := by
    refine ContMDiff.inner_bundle (IB := I_M) (F := E_M) (E := fun y : M ↦ TangentSpace I_M y)
      (hpξ_sm) (hpξ_sm)
  have hf_cont : ContinuousAt f x := hf_sm.continuous.continuousAt
  have hfx : 0 < f x := by
    have hpx : pξ x = C.ξ_tan x α := C.projH_of_mem hξH
    change 0 < inner ℝ (pξ x) (pξ x)
    rw [hpx, C.inner_ξ_tan_ξ_tan, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    norm_num
  have hev_H : ∀ᶠ y in 𝓝 x, C.ξ_tan y α ∈ C.horiz y := by
    filter_upwards [hf_cont.preimage_mem_nhds (Ioi_mem_nhds hfx)] with y hy
    have hy' : 0 < f y := hy
    have hp0 : pξ y ≠ 0 := fun h0 ↦ by
      have hy0 : f y = 0 := by simp [f, h0]
      linarith
    rcases hsplit y α with hH | hV
    · exact hH
    · exfalso; exact hp0 (C.projH_of_mem_vert hV)
  have h0_ev : (fun y ↦ inner ℝ (Z y) (C.ξ_tan y α)) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx, hev_H] with y hyU hyH
    rw [Pi.zero_apply, real_inner_comm]
    exact C.orthogonal y hyH (hZU y hyU)
  have hder := (isMetricCompatible_leviCivitaConnection (I := I_M) (M := M)).mvfderiv_inner_eq
    (FiberBundle.extend E_M W) hZ_md (C.mdifferentiableAt_ξ_tan α x)
  dsimp only at hder
  rw [h0_ev.mvfderiv_eq, mvfderiv_zero, zero_apply, FiberBundle.extend_apply_self,
    ← leviCivitaConnection_ofRiemannianBundle_eq hZ_md,
    C.leviCivitaConnection_ξ_tan_eq_tangentRetract_cov_ξ α x W,
    hS.cov_ξ_eq α (ι x) (mfderiv I_M I_N ι x W), map_neg] at hder
  have htanW : tangentRetract C.metricM C.metricN ι x
      (S.φ (ι x) (mfderiv I_M I_N ι x W)) = 0 :=
    tangentRetract_apply_of_mem_normalSpace C.metricM x (C.φ_vert x hW)
  rw [htanW, neg_zero, inner_zero_right, add_zero] at hder
  exact hder.symm

/-- **Sharp repaired Theorem 2.3.2**: under `IsAllXiSplit`, the leaves of `D^⊥` are totally
geodesic in `M` if and only if
`⟪h(W, Y), φ(dι Z)⟫ + ⟪φ(dι W), φ(dι Z)⟫ * ∑ α, η_α(dι Y) = 0` for all `Y ∈ D` and
`W, Z ∈ D^⊥`. -/
theorem thm_2_3_2_repaired (hS : S.IsSManifold) (hsplit : C.IsAllXiSplit) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      ∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
            inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) *
              ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0 := by
  classical
  constructor
  · intro hTG x Y W Z hY hW hZ
    obtain ⟨U_W, hU_W, hxW, Wsec, hWsec_sm, hWsec_V, hWsec_x⟩ := C.exists_contMDiffOn_vert hW
    obtain ⟨U_Z, hU_Z, hxZ, Zsec, hZsec_sm, hZsec_V, hZsec_x⟩ := C.exists_contMDiffOn_vert hZ
    let U := U_W ∩ U_Z
    have hU : IsOpen U := hU_W.inter hU_Z
    have hx : x ∈ U := ⟨hxW, hxZ⟩
    have hWmd : MDiff[U] (T% Wsec) :=
      (hWsec_sm.mdifferentiableOn (by simp)).mono inter_subset_left
    have hZmd : MDiff[U] (T% Zsec) :=
      (hZsec_sm.mdifferentiableOn (by simp)).mono inter_subset_right
    have hTGx : C.metricM.leviCivitaConnection Zsec x (Wsec x) ∈ C.vert x :=
      hTG hU hWmd hZmd (fun y hy ↦ hWsec_V y hy.1) (fun y hy ↦ hZsec_V y hy.2) x hx
    rw [hWsec_x] at hTGx
    have horth : inner ℝ (C.metricM.leviCivitaConnection Zsec x W) (C.tanPhi x Y) = 0 := by
      rw [real_inner_comm]
      exact C.orthogonal x (C.tanPhi_mem_horiz x Y) hTGx
    have hid := C.inner_leviCivitaConnection_tanPhi_of_isSManifold hS hsplit hU hZmd
      (fun y hy ↦ hZsec_V y hy.2) hx hW hY
    rw [hZsec_x, horth] at hid
    exact hid.symm
  · intro hRHS U hU X Z hX hZ hXU hZU x hx
    rw [C.mem_vert_iff_forall_horiz]
    intro Y hY
    rw [real_inner_comm]
    let SH : Finset (Fin s) := Finset.univ.filter fun α ↦ C.ξ_tan x α ∈ C.horiz x
    let Y₀ : TangentSpace I_M x := Y - ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α
    have hsum_H : ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α ∈ C.horiz x :=
      (C.horiz x).sum_mem fun α hα ↦
        (C.horiz x).smul_mem _ (Finset.mem_filter.mp hα).2
    have hY₀_H : Y₀ ∈ C.horiz x := (C.horiz x).sub_mem hY hsum_H
    have hη₀ : ∀ β : Fin s, C.η_tan x β Y₀ = 0 := by
      intro β
      have hη_inner (γ : Fin s) (u : TangentSpace I_M x) :
          C.η_tan x γ u = inner ℝ (C.ξ_tan x γ) u := rfl
      dsimp only [Y₀]
      simp only [hη_inner, inner_sub_right, inner_sum, real_inner_smul_right]
      by_cases hβ : C.ξ_tan x β ∈ C.horiz x
      · have hβS : β ∈ SH := Finset.mem_filter.mpr ⟨Finset.mem_univ β, hβ⟩
        have hsum : ∑ α ∈ SH, inner ℝ (C.ξ_tan x α) Y *
            inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = inner ℝ (C.ξ_tan x β) Y := by
          simp only [C.inner_ξ_tan_ξ_tan, mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq SH β (fun α ↦ inner ℝ (C.ξ_tan x α) Y),
            ite_eq_left_iff.mpr (fun h ↦ (h hβS).elim)]
        rw [hsum, sub_self]
      · have hβV : C.ξ_tan x β ∈ C.vert x := (hsplit x β).resolve_left hβ
        have h1 : inner ℝ (C.ξ_tan x β) Y = 0 := by
          rw [real_inner_comm]; exact C.orthogonal x hY hβV
        have h2 : ∑ α ∈ SH, inner ℝ (C.ξ_tan x α) Y *
            inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = 0 := by
          refine Finset.sum_eq_zero fun α hα ↦ ?_
          have hαH : C.ξ_tan x α ∈ C.horiz x := (Finset.mem_filter.mp hα).2
          have hor : inner ℝ (C.ξ_tan x β) (C.ξ_tan x α) = 0 := by
            rw [real_inner_comm]; exact C.orthogonal x hαH hβV
          rw [hor, mul_zero]
        rw [h1, h2, sub_zero]
    have htan_sq : C.tanPhi x (-C.tanPhi x Y₀) = Y₀ := by
      rw [map_neg, C.tanPhi_tanPhi_of_mem_horiz hY₀_H]
      simp only [hη₀, zero_smul, Finset.sum_const_zero, add_zero, neg_neg]
    have hY₀_eq : Y = C.tanPhi x (-C.tanPhi x Y₀) + ∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α := by
      rw [htan_sq]; dsimp only [Y₀]; abel
    have hpart1 : inner ℝ (C.metricM.leviCivitaConnection Z x (X x))
        (C.tanPhi x (-C.tanPhi x Y₀)) = 0 := by
      have hid := C.inner_leviCivitaConnection_tanPhi_of_isSManifold hS hsplit hU hZ hZU hx
        (hXU x hx) ((C.horiz x).neg_mem (C.tanPhi_mem_horiz x Y₀))
      rw [hid]
      exact hRHS x ((C.horiz x).neg_mem (C.tanPhi_mem_horiz x Y₀)) (hXU x hx) (hZU x hx)
    have hpart2 : inner ℝ (C.metricM.leviCivitaConnection Z x (X x))
        (∑ α ∈ SH, C.η_tan x α Y • C.ξ_tan x α) = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      rw [real_inner_smul_right,
        C.inner_leviCivitaConnection_ξ_tan_eq_zero_of_isSManifold hS hsplit hU hZ hZU hx
          (hXU x hx) (Finset.mem_filter.mp hα).2, mul_zero]
    rw [hY₀_eq, inner_add_right, hpart1, hpart2, add_zero]

/-- **Unconditional Theorem 2.3.2 when `s ≤ 1`** (covering `s = 1`, where `IsAllXiSplit`
holds automatically via `isAllXiSplit_of_le_one`). -/
theorem thm_2_3_2_of_le_one (hS : S.IsSManifold) (hs : s ≤ 1) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      ∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
            inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) *
              ∑ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0 :=
  C.thm_2_3_2_repaired hS (C.isAllXiSplit_of_le_one hs)

/-- **Unconditional Theorem 2.3.2 for `s = 1`**. -/
theorem thm_2_3_2_of_s_eq_one {S : FramedMetricPhiStructure 1 I_N N}
    (C : FramedCRSubmanifold I_M S ι) (hS : S.IsSManifold) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      ∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) +
            inner ℝ (S.φ (ι x) (mfderiv I_M I_N ι x W))
              (S.φ (ι x) (mfderiv I_M I_N ι x Z)) *
              S.η (ι x) 0 (mfderiv I_M I_N ι x Y) = 0 := by
  simpa using C.thm_2_3_2_of_le_one hS (le_refl 1)

/-- Corollary of repaired Theorem 2.3.2 when all characteristic vector fields are vertical
(`IsAllXiVert`): `D^⊥`-leaves are totally geodesic iff `⟪h(D^⊥, D), φ D^⊥⟫ = 0`. -/
theorem thm_2_3_2_of_isAllXiVert (hS : S.IsSManifold) (hξ : C.IsAllXiVert) :
    IsDistribLeafTotallyGeodesic C.metricM C.vert ↔
      ∀ (x : M) {Y W Z : TangentSpace I_M x},
        Y ∈ C.horiz x → W ∈ C.vert x → Z ∈ C.vert x →
          inner ℝ (sff C.metricM C.metricN ι C.pseudoImm x W Y)
            (S.φ (ι x) (mfderiv I_M I_N ι x Z)) = 0 := by
  rw [C.thm_2_3_2_repaired hS (isAllXiSplit_of_isAllXiVert hξ)]
  refine ⟨fun h x Y W Z hY hW hZ ↦ ?_, fun h x Y W Z hY hW hZ ↦ ?_⟩
  · have hx := h x hY hW hZ
    have hη : ∀ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0 := fun α ↦ by
      rw [← C.η_tan_eq_η]; exact hξ.η_tan_of_mem_horiz α hY
    simpa [hη] using hx
  · have hη : ∀ α : Fin s, S.η (ι x) α (mfderiv I_M I_N ι x Y) = 0 := fun α ↦ by
      rw [← C.η_tan_eq_η]; exact hξ.η_tan_of_mem_horiz α hY
    simpa [hη] using h x hY hW hZ

end RepairedThm232

end FramedCRSubmanifold

end Papers.arxiv_2106_04946

end
