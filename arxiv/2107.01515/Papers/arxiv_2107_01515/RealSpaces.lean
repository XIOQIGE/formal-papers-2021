/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamu Hatori, "The Mazur–Ulam property for
   uniform algebras", arXiv:2107.01515, https://arxiv.org/abs/2107.01515, DOI:
   https://doi.org/10.4064/sm210703-11-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01515.Defs

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.ExtremePoints
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Real Banach Spaces, Arens–Kelley Theory, and Condition (r)

This module develops the Section 5 real-space machinery from Osamu Hatori's
*The Mazur–Ulam property for uniform algebras* (`arXiv:2107.01515`, `main.tex:874-1071`),
establishing the Arens–Kelley extreme-point and Choquet-boundary representative-set theory
for subspaces `E ⊆ C_0(Y, \mathbb{R})`, the Bauer/Choquet-`(r)` characterization
`M_{p, \alpha} = F_{p, \alpha}`, and condition `(r)` for `C_0(Y, \mathbb{R})`.

## Main declarations

* `Papers.arxiv_2107_01515.mem_extremePoints_subspace_dual_closedBall_one_iff`,
  `Papers.arxiv_2107_01515.norm_eq_sup_choquetBoundary`,
  `Papers.arxiv_2107_01515.subspaceEvalDual_realFaceAt_mem_maximalConvexSphereSubsets`,
  `Papers.arxiv_2107_01515.realExtremeDuals_subspace_eq`,
  `Papers.arxiv_2107_01515.isRealRepSet_subspaceEvalDual_choquetBoundary`:
  Arens–Kelley dual extreme-point and Choquet-boundary representative-set theory for subspaces
  `E \subseteq C_0(Y, \mathbb{R})`.
* `Papers.arxiv_2107_01515.subspace_realMSet_eq_faceAt`,
  `Papers.arxiv_2107_01515.subspace_realMSet_eq_faceAt_of_conditionR`: the equality
  `M_{\delta_y, \alpha} = F_{\delta_y, \alpha}` for `y \in \mathrm{Ch}(E)` and
  `\alpha \in [-1, 1]` under `SatisfiesChoquetConditionR E` and `SatisfiesConditionR E`.
* `Papers.arxiv_2107_01515.zeroAtInfty_satisfiesConditionR`,
  `Papers.arxiv_2107_01515.zeroAtInfty_subspaceSeparatesPoints`: `C_0(Y, \mathbb{R})`
  separates points and satisfies condition `(r)`.

## Source correspondence

* Section 5 (`main.tex:938-1071`):
  - Arens–Kelley / Choquet boundary (`main.tex:975`):
    `mem_extremePoints_subspace_dual_closedBall_one_iff`, `norm_eq_sup_choquetBoundary`,
    `subspaceEvalDual_realFaceAt_mem_maximalConvexSphereSubsets`, `realExtremeDuals_subspace_eq`,
    `isRealRepSet_subspaceEvalDual_choquetBoundary`.
  - Proof of `Corollary \ref{cor2.3}` core (`main.tex:974-1071`):
    `subspace_realMSet_eq_faceAt`, `subspace_realMSet_eq_faceAt_of_conditionR`,
    `zeroAtInfty_satisfiesConditionR`, `zeroAtInfty_subspaceSeparatesPoints`.
-/

public section

open Set Metric Topology
open scoped ZeroAtInfty ENNReal

namespace Papers.arxiv_2107_01515

open scoped Pointwise

section ArensKelley

variable {Y : Type*} [TopologicalSpace Y] (E : Submodule ℝ C₀(Y, ℝ))

/-- A nontrivial subspace `E ⊆ C₀(Y, ℝ)` forces `Y` to be nonempty. -/
theorem nonempty_of_nontrivial_subspace [Nontrivial E] : Nonempty Y := by
  by_contra hempty
  rw [not_nonempty_iff] at hempty
  have hsub : Subsingleton E := by
    refine ⟨fun f g ↦ Subtype.ext (ZeroAtInftyContinuousMap.ext fun y ↦ ?_)⟩
    exact (IsEmpty.false y).elim
  exact false_of_nontrivial_of_subsingleton E

variable [LocallyCompactSpace Y] [T2Space Y]

/-- A scaling linear isometry on a normed space over `ℝ` by `γ ∈ sphere (0 : ℝ) 1`. -/
private noncomputable def sphereScaleDual (γ : sphere (0 : ℝ) 1) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toFun φ := γ.1 • φ
  invFun φ := γ.1⁻¹ • φ
  left_inv φ := inv_smul_smul₀ (by
    have h := mem_sphere_zero_iff_norm.mp γ.2
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)) φ
  right_inv φ := smul_inv_smul₀ (by
    have h := mem_sphere_zero_iff_norm.mp γ.2
    exact norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)) φ
  map_add' φ₁ φ₂ := smul_add γ.1 φ₁ φ₂
  map_smul' r φ := by rw [RingHom.id_apply, smul_comm γ.1 r φ]
  norm_map' φ := by
    change ‖γ.1 • φ‖ = ‖φ‖
    rw [norm_smul, mem_sphere_zero_iff_norm.mp γ.2, one_mul]

/-- Characterization of the real extreme points of the closed unit ball of `E^*` for any
nontrivial subspace `E ⊆ C₀(Y, ℝ)`. -/
theorem mem_extremePoints_subspace_dual_closedBall_one_iff [Nontrivial E]
    {p : StrongDual ℝ E} :
    p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1) ↔
      ∃ y ∈ choquetBoundarySubspace E, ∃ γ : sphere (0 : ℝ) 1,
        p = γ.1 • subspaceEvalDual E y := by
  have _ : Nonempty Y := nonempty_of_nontrivial_subspace E
  constructor
  · intro hp
    have _ : LocallyConvexSpace ℝ (WeakDual ℝ C₀(Y, ℝ)) := WeakBilin.locallyConvexSpace
    let K : Set (WeakDual ℝ C₀(Y, ℝ)) :=
      {ψ | WeakDual.toStrongDual ψ ∈ closedBall (0 : StrongDual ℝ C₀(Y, ℝ)) 1 ∧
        ∀ f : E, ψ f.1 = p f}
    have htoWeak : ∀ (g : StrongDual ℝ C₀(Y, ℝ)) (f : C₀(Y, ℝ)),
        (WeakDual.toStrongDual.symm g) f = g f := fun g f ↦ by
      rw [← WeakDual.toStrongDual_apply, LinearEquiv.apply_symm_apply]
    obtain ⟨g₀, hg₀_ext, hg₀_norm⟩ := exists_extension_norm_eq E p
    have hg₀_ball : g₀ ∈ closedBall (0 : StrongDual ℝ C₀(Y, ℝ)) 1 := by
      rw [mem_closedBall_zero_iff, hg₀_norm]
      exact mem_closedBall_zero_iff.mp hp.1
    have hK_ne : K.Nonempty := ⟨WeakDual.toStrongDual.symm g₀, by
      refine ⟨by simpa using hg₀_ball, fun f ↦ ?_⟩
      rw [htoWeak]
      exact hg₀_ext f⟩
    have hK_comp : IsCompact K := by
      have hclosed : IsClosed {ψ : WeakDual ℝ C₀(Y, ℝ) | ∀ f : E, ψ f.1 = p f} := by
        have heq : {ψ : WeakDual ℝ C₀(Y, ℝ) | ∀ f : E, ψ f.1 = p f} =
            ⋂ f : E, {ψ : WeakDual ℝ C₀(Y, ℝ) | ψ f.1 = p f} := by
          ext ψ; simp
        rw [heq]
        exact isClosed_iInter fun f ↦ isClosed_eq (WeakDual.eval_continuous f.1) continuous_const
      have hball : IsCompact
          (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ C₀(Y, ℝ)) 1) :=
        WeakDual.isCompact_closedBall (0 : StrongDual ℝ C₀(Y, ℝ)) 1
      exact hball.of_isClosed_subset (hball.isClosed.inter hclosed) fun _ h ↦ h.1
    obtain ⟨ψ, hψ_ext⟩ := hK_comp.extremePoints_nonempty hK_ne
    let q : StrongDual ℝ C₀(Y, ℝ) := WeakDual.toStrongDual ψ
    have hq_ext : q ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ C₀(Y, ℝ)) 1) := by
      refine ⟨hψ_ext.1.1, fun q₁ hq₁ q₂ hq₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      let r₁ : StrongDual ℝ E := q₁.comp E.subtypeL
      let r₂ : StrongDual ℝ E := q₂.comp E.subtypeL
      have hr₁_ball : r₁ ∈ closedBall (0 : StrongDual ℝ E) 1 := by
        rw [mem_closedBall_zero_iff]
        refine ContinuousLinearMap.opNorm_le_bound r₁ zero_le_one fun f ↦ ?_
        rw [one_mul]
        have hq₁_le : ‖q₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hq₁
        exact (q₁.le_opNorm f.1).trans (mul_le_of_le_one_left (norm_nonneg _) hq₁_le)
      have hr₂_ball : r₂ ∈ closedBall (0 : StrongDual ℝ E) 1 := by
        rw [mem_closedBall_zero_iff]
        refine ContinuousLinearMap.opNorm_le_bound r₂ zero_le_one fun f ↦ ?_
        rw [one_mul]
        have hq₂_le : ‖q₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hq₂
        exact (q₂.le_opNorm f.1).trans (mul_le_of_le_one_left (norm_nonneg _) hq₂_le)
      have hp_seg : p ∈ openSegment ℝ r₁ r₂ := by
        refine ⟨a, b, ha, hb, hab, ContinuousLinearMap.ext fun f ↦ ?_⟩
        have hf := DFunLike.congr_fun hcomb f.1
        change a * q₁ f.1 + b * q₂ f.1 = p f
        have hqf : q f.1 = p f := hψ_ext.1.2 f
        rw [← hqf]
        exact hf
      have hr₁_eq : r₁ = p := hp.2 hr₁_ball hr₂_ball hp_seg
      have hr₂_eq : r₂ = p := by
        have hseg' : p ∈ openSegment ℝ r₂ r₁ := by
          rw [openSegment_symm]
          exact hp_seg
        exact hp.2 hr₂_ball hr₁_ball hseg'
      have hψ₁K : WeakDual.toStrongDual.symm q₁ ∈ K := ⟨by simpa using hq₁, fun f ↦ by
        rw [htoWeak]
        exact DFunLike.congr_fun hr₁_eq f⟩
      have hψ₂K : WeakDual.toStrongDual.symm q₂ ∈ K := ⟨by simpa using hq₂, fun f ↦ by
        rw [htoWeak]
        exact DFunLike.congr_fun hr₂_eq f⟩
      have hseg_ψ : ψ ∈ openSegment ℝ (WeakDual.toStrongDual.symm q₁)
          (WeakDual.toStrongDual.symm q₂) :=
        ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective (by
          simpa only [map_add, map_smul, LinearEquiv.apply_symm_apply] using hcomb)⟩
      have heqψ := hψ_ext.2 hψ₁K hψ₂K hseg_ψ
      exact WeakDual.toStrongDual.symm.injective heqψ
    rw [ZeroAtInftyContinuousMap.mem_extremePoints_dual_closedBall_one_iff] at hq_ext
    obtain ⟨y, γ, hγ, hq_eq⟩ := hq_ext
    have hp_eq : p = γ • subspaceEvalDual E y := by
      ext f
      have hf1 : p f = q f.1 := (hψ_ext.1.2 f).symm
      rw [hf1, hq_eq]
      simp [subspaceEvalDual_apply]
    have hγ_sph : γ ∈ sphere (0 : ℝ) 1 := mem_sphere_zero_iff_norm.mpr hγ
    have hy : y ∈ choquetBoundarySubspace E := by
      rw [mem_choquetBoundarySubspace_iff]
      have hne : γ ≠ 0 := norm_ne_zero_iff.mp (by rw [hγ]; exact one_ne_zero)
      have hsub_eq : subspaceEvalDual E y =
          (sphereScaleDual E ⟨γ, hγ_sph⟩).symm p := by
        ext f
        rw [subspaceEvalDual_apply]
        change f.1 y = γ⁻¹ * p f
        rw [hp_eq]
        simp only [FunLike.coe_smul, Pi.smul_apply, subspaceEvalDual_apply, smul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
      rw [hsub_eq]
      exact (sphereScaleDual E ⟨γ, hγ_sph⟩).symm.mem_extremePoints_closedBall_iff.mpr hp
    exact ⟨y, hy, ⟨γ, hγ_sph⟩, hp_eq⟩
  · rintro ⟨y, hy, γ, rfl⟩
    rw [mem_choquetBoundarySubspace_iff] at hy
    exact (sphereScaleDual E γ).mem_extremePoints_closedBall_iff.mpr hy

/-- The Choquet boundary of a nontrivial subspace `E ⊆ C₀(Y, ℝ)` is nonempty. -/
theorem choquetBoundarySubspace_nonempty [Nontrivial E] :
    (choquetBoundarySubspace E).Nonempty := by
  have _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
  have hball : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1) :=
    WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
  have hne : (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1).Nonempty :=
    ⟨0, by simp⟩
  obtain ⟨ψ, hψ_ext⟩ := hball.extremePoints_nonempty hne
  let p : StrongDual ℝ E := WeakDual.toStrongDual ψ
  have hp_ext : p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1) := by
    refine ⟨hψ_ext.1, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    have hψ₁ : WeakDual.toStrongDual.symm p₁ ∈
        WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 := by simpa using hp₁
    have hψ₂ : WeakDual.toStrongDual.symm p₂ ∈
        WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 := by simpa using hp₂
    have hseg : ψ ∈ openSegment ℝ (WeakDual.toStrongDual.symm p₁)
        (WeakDual.toStrongDual.symm p₂) :=
      ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective (by
        simpa only [map_add, map_smul, LinearEquiv.apply_symm_apply] using hcomb)⟩
    exact WeakDual.toStrongDual.symm.injective (hψ_ext.2 hψ₁ hψ₂ hseg)
  obtain ⟨y, hy, -, -⟩ := (mem_extremePoints_subspace_dual_closedBall_one_iff E).mp hp_ext
  exact ⟨y, hy⟩

/-- **Norm attainment on the Choquet boundary**: every `f : E` attains `|f y| = ‖f‖` at some
point `y ∈ choquetBoundarySubspace E`. -/
theorem norm_eq_sup_choquetBoundary [Nontrivial E] (f : E) :
    ∃ y ∈ choquetBoundarySubspace E, |f.1 y| = ‖f‖ := by
  by_cases hf : ‖f‖ = 0
  · obtain ⟨y, hy⟩ := choquetBoundarySubspace_nonempty E
    rw [norm_eq_zero.mp hf]
    exact ⟨y, hy, by simp⟩
  · have _ : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace
    obtain ⟨φ₀, hφ₀_norm, hφ₀_val⟩ := exists_dual_vector ℝ f hf
    let K : Set (WeakDual ℝ E) :=
      {ψ | WeakDual.toStrongDual ψ ∈ closedBall (0 : StrongDual ℝ E) 1 ∧ ψ f = ‖f‖}
    have htoWeak : ∀ (g : StrongDual ℝ E) (x : E),
        (WeakDual.toStrongDual.symm g) x = g x := fun g x ↦ by
      rw [← WeakDual.toStrongDual_apply, LinearEquiv.apply_symm_apply]
    have hK_ne : K.Nonempty := ⟨WeakDual.toStrongDual.symm φ₀, by
      refine ⟨by simpa [mem_closedBall_zero_iff] using hφ₀_norm.le, ?_⟩
      rw [htoWeak]
      exact hφ₀_val⟩
    have hK_comp : IsCompact K := by
      have hclosed : IsClosed {ψ : WeakDual ℝ E | ψ f = ‖f‖} :=
        isClosed_eq (WeakDual.eval_continuous f) continuous_const
      have hball : IsCompact (WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1) :=
        WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) 1
      exact hball.of_isClosed_subset (hball.isClosed.inter hclosed) fun _ h ↦ h.1
    obtain ⟨ψ, hψ_ext⟩ := hK_comp.extremePoints_nonempty hK_ne
    let p : StrongDual ℝ E := WeakDual.toStrongDual ψ
    have hp_val : p f = ‖f‖ := hψ_ext.1.2
    have hp_ext : p ∈ Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ E) 1) := by
      refine ⟨hψ_ext.1.1, fun p₁ hp₁ p₂ hp₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      have hp₁_le : p₁ f ≤ ‖f‖ := (Real.le_norm_self _).trans ((p₁.le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hp₁)))
      have hp₂_le : p₂ f ≤ ‖f‖ := (Real.le_norm_self _).trans ((p₂.le_opNorm f).trans
        (mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hp₂)))
      have hsum : a * p₁ f + b * p₂ f = ‖f‖ := by
        have h := DFunLike.congr_fun hcomb f
        simpa [hp_val] using h
      have hsum0 : a * (‖f‖ - p₁ f) + b * (‖f‖ - p₂ f) = 0 := by
        calc
          a * (‖f‖ - p₁ f) + b * (‖f‖ - p₂ f)
              = (a + b) * ‖f‖ - (a * p₁ f + b * p₂ f) := by ring
          _ = 1 * ‖f‖ - ‖f‖ := by rw [hab, hsum]
          _ = 0 := by ring
      have ha_nonneg : 0 ≤ a * (‖f‖ - p₁ f) := mul_nonneg ha.le (sub_nonneg.mpr hp₁_le)
      have hb_nonneg : 0 ≤ b * (‖f‖ - p₂ f) := mul_nonneg hb.le (sub_nonneg.mpr hp₂_le)
      have hp₁_eq : p₁ f = ‖f‖ :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left ha.ne')
      have hp₂_eq : p₂ f = ‖f‖ :=
        sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_left hb.ne')
      have hψ₁K : WeakDual.toStrongDual.symm p₁ ∈ K :=
        ⟨by simpa using hp₁, by rw [htoWeak]; exact hp₁_eq⟩
      have hψ₂K : WeakDual.toStrongDual.symm p₂ ∈ K :=
        ⟨by simpa using hp₂, by rw [htoWeak]; exact hp₂_eq⟩
      have hseg : ψ ∈ openSegment ℝ (WeakDual.toStrongDual.symm p₁)
          (WeakDual.toStrongDual.symm p₂) :=
        ⟨a, b, ha, hb, hab, WeakDual.toStrongDual.injective (by
          simpa only [map_add, map_smul, LinearEquiv.apply_symm_apply] using hcomb)⟩
      exact WeakDual.toStrongDual.symm.injective (hψ_ext.2 hψ₁K hψ₂K hseg)
    obtain ⟨y, hy, γ, hp_eq⟩ := (mem_extremePoints_subspace_dual_closedBall_one_iff E).mp hp_ext
    refine ⟨y, hy, ?_⟩
    have hval : γ.1 * f.1 y = ‖f‖ := by
      have h := DFunLike.congr_fun hp_eq f
      simpa [hp_val] using h.symm
    have hγ_abs : |γ.1| = 1 := by
      rw [← Real.norm_eq_abs]
      exact mem_sphere_zero_iff_norm.mp γ.2
    calc
      |f.1 y| = |γ.1| * |f.1 y| := by rw [hγ_abs, one_mul]
      _ = |γ.1 * f.1 y| := (abs_mul γ.1 (f.1 y)).symm
      _ = |‖f‖| := by rw [hval]
      _ = ‖f‖ := abs_of_nonneg (norm_nonneg f)

omit [LocallyCompactSpace Y] [T2Space Y] in
/-- Helper: norm of an element `f : E` equals its `C₀(Y, ℝ)` norm, so `|f.1 z| ≤ ‖f‖`. -/
private lemma abs_coe_le_norm (f : E) (z : Y) : |f.1 z| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using (f.1.toBCF.norm_coe_le_norm z).trans_eq f.1.norm_toBCF_eq_norm

/-- Under `SatisfiesChoquetConditionR E`, every `y ∈ choquetBoundarySubspace E` produces a maximal
convex subset `realFaceAt (subspaceEvalDual E y) 1` of the unit sphere of `E`. -/
theorem subspaceEvalDual_realFaceAt_mem_maximalConvexSphereSubsets [Nontrivial E]
    (hChoq : SatisfiesChoquetConditionR E) {y : Y} (hy : y ∈ choquetBoundarySubspace E) :
    realFaceAt (subspaceEvalDual E y) 1 ∈ NormedSpace.maximalConvexSphereSubsets E := by
  rw [NormedSpace.mem_maximalConvexSphereSubsets_iff]
  refine ⟨?_, fun _ hx ↦ (mem_realFaceAt_iff.mp hx).1, fun G hG_conv hG_sph hFG ↦ ?_⟩
  · rw [realFaceAt_def]
    exact NormedSpace.convex_sphere_inter_dual_eq_one_real (norm_subspaceEvalDual_le_one E y)
  refine subset_antisymm ?_ hFG
  intro g hgG
  refine mem_realFaceAt_iff.mpr ⟨hG_sph hgG, ?_⟩
  rw [subspaceEvalDual_apply]
  by_contra hgy_ne
  have hg_norm : ‖g‖ = 1 := mem_sphere_zero_iff_norm.mp (hG_sph hgG)
  have hgy_le : g.1 y ≤ 1 := (le_abs_self _).trans ((abs_coe_le_norm E g y).trans hg_norm.le)
  have hgy_lt : g.1 y < 1 := lt_of_le_of_ne hgy_le hgy_ne
  let V : Set Y := {z : Y | g.1 z < (1 + g.1 y) / 2}
  have hV_open : IsOpen V := isOpen_lt (map_continuous g.1) continuous_const
  have hyV : y ∈ V := by
    change g.1 y < (1 + g.1 y) / 2
    linarith
  obtain ⟨u, huE, huy, hu01, huV⟩ := (satisfiesChoquetConditionR_iff E).mp hChoq y hy V
    (hV_open.mem_nhds hyV) (1 / 2) (by norm_num)
  let uE : E := ⟨u, huE⟩
  have hu_norm : ‖uE‖ = 1 := by
    have hle : ‖uE‖ ≤ 1 := by
      change ‖u‖ ≤ 1
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le
        zero_le_one]
      intro z
      rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (hu01 z).1]
      exact (hu01 z).2
    have hge : 1 ≤ ‖uE‖ := by
      have h := abs_coe_le_norm E uE y
      simpa [uE, huy] using h
    exact le_antisymm hle hge
  have huF : uE ∈ realFaceAt (subspaceEvalDual E y) 1 :=
    mem_realFaceAt_iff.mpr ⟨mem_sphere_zero_iff_norm.mpr hu_norm, by
      rw [subspaceEvalDual_apply]; exact huy⟩
  let m : E := (2⁻¹ : ℝ) • uE + (2⁻¹ : ℝ) • g
  have hmG : m ∈ G := hG_conv (hFG huF) hgG (by norm_num) (by norm_num) (by norm_num)
  have hm_norm : ‖m‖ = 1 := mem_sphere_zero_iff_norm.mp (hG_sph hmG)
  obtain ⟨z, hz_choq, hmz⟩ := norm_eq_sup_choquetBoundary E m
  rw [hm_norm] at hmz
  have hmz_val : m.1 z = (u z + g.1 z) / 2 := by
    change (2⁻¹ : ℝ) * u z + (2⁻¹ : ℝ) * g.1 z = (u z + g.1 z) / 2
    ring
  have hgz_abs : |g.1 z| ≤ 1 := (abs_coe_le_norm E g z).trans hg_norm.le
  have hgz_ge : -1 ≤ g.1 z := (abs_le.mp hgz_abs).1
  have hgz_le : g.1 z ≤ 1 := (abs_le.mp hgz_abs).2
  have hlt1 : |m.1 z| < 1 := by
    rw [hmz_val, abs_lt]
    by_cases hzV : z ∈ V
    · have hgz_lt : g.1 z < (1 + g.1 y) / 2 := hzV
      constructor <;> linarith [(hu01 z).1, (hu01 z).2]
    · have huz_le : u z ≤ 1 / 2 := huV z ⟨hz_choq, hzV⟩
      constructor <;> linarith [(hu01 z).1]
  linarith

/-- Under `SatisfiesChoquetConditionR E`, the set `realExtremeDuals E` coincides with
`{γ • subspaceEvalDual E y | y ∈ choquetBoundarySubspace E, γ ∈ sphere (0 : ℝ) 1}`. -/
theorem realExtremeDuals_subspace_eq [Nontrivial E] (hChoq : SatisfiesChoquetConditionR E) :
    realExtremeDuals E = {p : StrongDual ℝ E | ∃ y ∈ choquetBoundarySubspace E,
      ∃ γ : sphere (0 : ℝ) 1, p = γ.1 • subspaceEvalDual E y} := by
  ext p
  rw [mem_realExtremeDuals_iff]
  constructor
  · rintro ⟨hp_ext, -⟩
    exact (mem_extremePoints_subspace_dual_closedBall_one_iff E).mp hp_ext
  · rintro ⟨y, hy, γ, rfl⟩
    refine ⟨(mem_extremePoints_subspace_dual_closedBall_one_iff E).mpr
      ⟨y, hy, γ, rfl⟩, ?_⟩
    have hface_y := subspaceEvalDual_realFaceAt_mem_maximalConvexSphereSubsets E hChoq hy
    have hγ_cases : γ.1 = 1 ∨ γ.1 = -1 := by
      have h := mem_sphere_zero_iff_norm.mp γ.2
      rw [Real.norm_eq_abs] at h
      exact abs_eq zero_le_one |>.mp h
    rcases hγ_cases with h1 | hm1
    · rw [h1, one_smul]
      exact hface_y
    · have heq : realFaceAt (γ.1 • subspaceEvalDual E y) 1 =
          -realFaceAt (subspaceEvalDual E y) 1 := by
        ext f
        rw [mem_realFaceAt_iff, mem_neg, mem_realFaceAt_iff, mem_sphere_zero_iff_norm,
          mem_sphere_zero_iff_norm, norm_neg]
        refine and_congr_right fun _ ↦ ?_
        simp [hm1]
      rw [heq]
      exact NormedSpace.neg_mem_maximalConvexSphereSubsets_iff.mpr hface_y

omit [LocallyCompactSpace Y] [T2Space Y] in
/-- Point evaluation `subspaceEvalDual E` is injective on `Y` whenever `E` separates points. -/
theorem subspaceEvalDual_injective (hE_sep : subspaceSeparatesPoints E) :
    Function.Injective (subspaceEvalDual E) := by
  intro y₁ y₂ heq
  by_contra hne
  obtain ⟨e, heE, he_ne⟩ := (subspaceSeparatesPoints_iff E).mp hE_sep y₁ y₂ hne
  have h1 := DFunLike.congr_fun heq ⟨e, heE⟩
  rw [subspaceEvalDual_apply, subspaceEvalDual_apply] at h1
  exact he_ne h1

/-- Under `SatisfiesChoquetConditionR E`, the Choquet-boundary evaluation functionals form a
set of representatives `IsRealRepSet (subspaceEvalDual E '' choquetBoundarySubspace E)`. -/
theorem isRealRepSet_subspaceEvalDual_choquetBoundary [Nontrivial E]
    (hChoq : SatisfiesChoquetConditionR E) :
    IsRealRepSet (subspaceEvalDual E '' choquetBoundarySubspace E) := by
  rw [isRealRepSet_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [realExtremeDuals_subspace_eq E hChoq]
    exact ⟨y, hy, ⟨1, by simp⟩, by simp⟩
  · intro q hq
    rw [realExtremeDuals_subspace_eq E hChoq] at hq
    obtain ⟨y, hy, γ, rfl⟩ := hq
    refine ⟨⟨subspaceEvalDual E y, ⟨y, hy, rfl⟩⟩, ?_, ?_⟩
    · exact realFaceEquiv_iff.mpr ⟨γ, rfl⟩
    · rintro ⟨p', y', hy', rfl⟩ hfe
      obtain ⟨γ', hface_eq⟩ := realFaceEquiv_iff.mp hfe
      apply Subtype.ext
      dsimp only
      obtain ⟨u, huE, huy, hu01, -⟩ :=
        (satisfiesChoquetConditionR_iff E).mp hChoq y hy univ Filter.univ_mem 1 one_pos
      let uE : E := ⟨u, huE⟩
      have hu_norm : ‖uE‖ = 1 := by
        have hle : ‖uE‖ ≤ 1 := by
          change ‖u‖ ≤ 1
          rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
            BoundedContinuousFunction.norm_le zero_le_one]
          intro z
          rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (hu01 z).1]
          exact (hu01 z).2
        have hge : 1 ≤ ‖uE‖ := by simpa [uE, huy] using abs_coe_le_norm E uE y
        exact le_antisymm hle hge
      have hγ_sph : γ.1 = 1 ∨ γ.1 = -1 := by
        simpa [Real.norm_eq_abs] using abs_eq zero_le_one |>.mp (mem_sphere_zero_iff_norm.mp γ.2)
      have hγ'_sph : γ'.1 = 1 ∨ γ'.1 = -1 := by
        simpa [Real.norm_eq_abs] using abs_eq zero_le_one |>.mp (mem_sphere_zero_iff_norm.mp γ'.2)
      let s : ℝ := γ.1 * γ'.1
      have hs_eq1 : s = 1 := by
        have hu_mem : (γ.1 • uE) ∈ realFaceAt (γ.1 • subspaceEvalDual E y) 1 := by
          refine mem_realFaceAt_iff.mpr ⟨by rw [mem_sphere_zero_iff_norm, norm_smul,
            mem_sphere_zero_iff_norm.mp γ.2, one_mul, hu_norm], ?_⟩
          simp only [FunLike.coe_smul, Pi.smul_apply, subspaceEvalDual_apply, smul_eq_mul]
          rcases hγ_sph with h | h <;> simp [h, uE, huy]
        rw [hface_eq] at hu_mem
        have hu_val : (γ'.1 • subspaceEvalDual E y') (γ.1 • uE) = 1 :=
          (mem_realFaceAt_iff.mp hu_mem).2
        have hprod : s * u y' = 1 := by
          simpa [s, subspaceEvalDual_apply, uE, mul_assoc, mul_left_comm, mul_comm] using hu_val
        rcases hγ_sph with h1 | h1 <;> rcases hγ'_sph with h2 | h2
        · simp [s, h1, h2]
        · have : u y' = -1 := by simp [s, h1, h2] at hprod; linarith
          linarith [(hu01 y').1]
        · have : u y' = -1 := by simp [s, h1, h2] at hprod; linarith
          linarith [(hu01 y').1]
        · simp [s, h1, h2]
      have hγ_eq : γ.1 = γ'.1 := by
        rcases hγ_sph with h1 | h1 <;> rcases hγ'_sph with h2 | h2 <;> simp_all [s]
      have hface_yy' : realFaceAt (subspaceEvalDual E y) 1 =
          realFaceAt (subspaceEvalDual E y') 1 := by
        ext f
        have h := Set.ext_iff.mp hface_eq (γ.1 • f)
        rw [mem_realFaceAt_iff, mem_realFaceAt_iff] at h
        have hnorm : ‖γ.1 • f‖ = ‖f‖ := by
          rw [norm_smul, mem_sphere_zero_iff_norm.mp γ.2, one_mul]
        have h1 : (γ.1 • subspaceEvalDual E y) (γ.1 • f) = f.1 y := by
          simp only [FunLike.coe_smul, Pi.smul_apply, subspaceEvalDual_apply, smul_eq_mul]
          rcases hγ_sph with hγ1 | hγ1 <;> simp [hγ1]
        have h2 : (γ'.1 • subspaceEvalDual E y') (γ.1 • f) = f.1 y' := by
          simp only [FunLike.coe_smul, Pi.smul_apply, subspaceEvalDual_apply, smul_eq_mul]
          rw [← hγ_eq]
          rcases hγ_sph with hγ1 | hγ1 <;> simp [hγ1]
        simpa [mem_realFaceAt_iff, mem_sphere_zero_iff_norm, hnorm, h1, h2] using h
      have hy_eq : y = y' := by
        by_contra hne
        obtain ⟨v, hvE, hvy, hv01, hvV⟩ := (satisfiesChoquetConditionR_iff E).mp hChoq y hy {y'}ᶜ
          (isOpen_compl_singleton.mem_nhds hne) (1 / 2) (by norm_num)
        let vE : E := ⟨v, hvE⟩
        have hv_norm : ‖vE‖ = 1 := by
          have hle : ‖vE‖ ≤ 1 := by
            change ‖v‖ ≤ 1
            rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
              BoundedContinuousFunction.norm_le zero_le_one]
            intro z
            rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (hv01 z).1]
            exact (hv01 z).2
          have hge : 1 ≤ ‖vE‖ := by simpa [vE, hvy] using abs_coe_le_norm E vE y
          exact le_antisymm hle hge
        have hv_mem : vE ∈ realFaceAt (subspaceEvalDual E y) 1 :=
          mem_realFaceAt_iff.mpr ⟨mem_sphere_zero_iff_norm.mpr hv_norm, by
            rw [subspaceEvalDual_apply]; exact hvy⟩
        rw [hface_yy'] at hv_mem
        have hvy' : v y' = 1 := by
          simpa [subspaceEvalDual_apply, vE] using (mem_realFaceAt_iff.mp hv_mem).2
        have hvy'_le : v y' ≤ 1 / 2 := hvV y' ⟨hy', not_notMem.mpr rfl⟩
        linarith
      subst hy_eq
      rfl

end ArensKelley

section RealMSetEqFaceAt

variable {Y : Type*} [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y]
  (E : Submodule ℝ C₀(Y, ℝ))

/-- Helper: `realUnitDir α` is `1` or `-1`, and `α = ‖α‖ * realUnitDir α`. -/
private lemma realUnitDir_cases (α : ℝ) :
    (realUnitDir α = 1 ∨ realUnitDir α = -1) ∧ α = ‖α‖ * realUnitDir α := by
  by_cases hα : α = 0
  · subst hα
    simp
  · rw [realUnitDir_of_ne_zero hα, Real.norm_eq_abs]
    have hmul : α = |α| * (α / |α|) := (mul_div_cancel₀ _ (abs_ne_zero.mpr hα)).symm
    rcases lt_or_gt_of_ne hα with hneg | hpos
    · have hdiv : α / |α| = -1 := by
        rw [abs_of_neg hneg, div_neg_eq_neg_div, div_self hneg.ne]
      exact ⟨Or.inr hdiv, hmul⟩
    · have hdiv : α / |α| = 1 := by
        rw [abs_of_pos hpos, div_self hpos.ne']
      exact ⟨Or.inl hdiv, hmul⟩

omit [LocallyCompactSpace Y] [T2Space Y] in
/-- Helper: for `y ∈ choquetBoundarySubspace E` under `SatisfiesChoquetConditionR E`, both
`realFaceAt (subspaceEvalDual E y) 1` and `realFaceAt (subspaceEvalDual E y) (-1)` are nonempty. -/
private lemma realFaceAt_nonempty_pm_one
    (hChoq : SatisfiesChoquetConditionR E) {y : Y} (hy : y ∈ choquetBoundarySubspace E)
    {θ : ℝ} (hθ : θ = 1 ∨ θ = -1) :
    (realFaceAt (subspaceEvalDual E y) θ).Nonempty := by
  obtain ⟨u, huE, huy, hu01, -⟩ :=
    (satisfiesChoquetConditionR_iff E).mp hChoq y hy univ Filter.univ_mem 1 one_pos
  let uE : E := ⟨u, huE⟩
  have hu_norm : ‖uE‖ = 1 := by
    have hle : ‖uE‖ ≤ 1 := by
      change ‖u‖ ≤ 1
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le zero_le_one]
      intro z
      rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (hu01 z).1]
      exact (hu01 z).2
    have hge : 1 ≤ ‖uE‖ := by simpa [uE, huy] using abs_coe_le_norm E uE y
    exact le_antisymm hle hge
  rcases hθ with rfl | rfl
  · exact ⟨uE, mem_realFaceAt_iff.mpr ⟨mem_sphere_zero_iff_norm.mpr hu_norm, by
      rw [subspaceEvalDual_apply]; exact huy⟩⟩
  · exact ⟨-uE, mem_realFaceAt_iff.mpr ⟨by rw [mem_sphere_zero_iff_norm, norm_neg, hu_norm], by
      simp [subspaceEvalDual_apply, uE, huy]⟩⟩

/-- Finite prefix sum of `(2 : ℝ)⁻¹ ^ (k + 1)` over `range n` equals `1 - (2 : ℝ)⁻¹ ^ n`. -/
private lemma sum_range_inv_two_pow (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) = 1 - (2 : ℝ)⁻¹ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Infinite tail sum `∑' k, (2 : ℝ)⁻¹ ^ (k + n + 1)` equals `(2 : ℝ)⁻¹ ^ n`. -/
private lemma tsum_shift_inv_two_pow (n : ℕ) :
    ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) = (2 : ℝ)⁻¹ ^ n := by
  have hterm : ∀ k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) = (2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ)⁻¹ ^ k := by
    intro k
    rw [← pow_add]
    ring_nf
  simp_rw [hterm]
  have h2 : ∑' x : ℕ, (2 : ℝ)⁻¹ ^ x = 2 := by simpa [one_div] using tsum_geometric_two
  rw [tsum_mul_left, h2]
  ring

omit [LocallyCompactSpace Y] [T2Space Y] in
/-- Helper: given a shrinking sequence of neighborhoods `V n` of `y ∈ choquetBoundarySubspace E`
and `0 < η`, under `SatisfiesChoquetConditionR E` and closedness of `E` we can sum
`2⁻¹ ^ (n + 1) • uN n` in `E` to obtain `u : E` with `u y = 1`, `0 ≤ u ≤ 1`, `‖u‖ ≤ 1`, and
geometric decay outside `V n`. -/
private lemma exists_approx_unit_of_lt_one (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    (hChoq : SatisfiesChoquetConditionR E)
    {y : Y} (hy : y ∈ choquetBoundarySubspace E) {V : ℕ → Set Y} (hV_nhds : ∀ n, V n ∈ 𝓝 y)
    {η : ℝ} (hη_pos : 0 < η) :
    ∃ u : E, u.1 y = 1 ∧ (∀ z : Y, 0 ≤ u.1 z ∧ u.1 z ≤ 1) ∧ ‖u‖ ≤ 1 ∧
      (∀ (n : ℕ) {z : Y}, z ∈ choquetBoundarySubspace E →
        (∀ k ≥ n, z ∉ V k) → u.1 z ≤ 1 - (1 - η / 4) * (2 : ℝ)⁻¹ ^ n) := by
  have _ : CompleteSpace E := hE_closed.completeSpace_coe
  have hchoose : ∀ n : ℕ, ∃ u : E, u.1 y = 1 ∧ (∀ z : Y, 0 ≤ u.1 z ∧ u.1 z ≤ 1) ∧
      (∀ z ∈ choquetBoundarySubspace E \ V n, u.1 z ≤ η / 4) := fun n ↦ by
    obtain ⟨u, huE, huy, hu01, huV⟩ :=
      (satisfiesChoquetConditionR_iff E).mp hChoq y hy (V n) (hV_nhds n) (η / 4) (by linarith)
    exact ⟨⟨u, huE⟩, huy, hu01, huV⟩
  choose uN huN_y huN_01 huN_V using hchoose
  have huN_norm : ∀ n, ‖uN n‖ ≤ 1 := fun n ↦ by
    change ‖(uN n).1‖ ≤ 1
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro z
    rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (huN_01 n z).1]
    exact (huN_01 n z).2
  have hsum1_summable : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1)) :=
    (summable_geometric_two.mul_left (2 : ℝ)⁻¹).congr fun n ↦ by ring
  have hsum_u : Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) • uN n) := by
    refine Summable.of_norm_bounded hsum1_summable fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (huN_norm n)
  let u : E := ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) • uN n
  have hu_eval : ∀ z : Y, u.1 z = ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (uN n).1 z := fun z ↦ by
    have h := (subspaceEvalDual E z).map_tsum hsum_u
    rw [subspaceEvalDual_apply] at h
    refine h.trans (tsum_congr fun n ↦ ?_)
    rw [subspaceEvalDual_apply]
    rfl
  have hu_sum_term : ∀ z : Y, Summable (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ (n + 1) * (uN n).1 z) :=
    fun z ↦ ((subspaceEvalDual E z).summable hsum_u).congr fun n ↦ by
      rw [subspaceEvalDual_apply]
      rfl
  have hsum1 : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) = 1 := by
    simpa only [add_zero, pow_zero] using tsum_shift_inv_two_pow 0
  have hu_y : u.1 y = 1 := by
    rw [hu_eval y]
    have hterm : ∀ n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (uN n).1 y = (2 : ℝ)⁻¹ ^ (n + 1) :=
      fun n ↦ by rw [huN_y n, mul_one]
    simp_rw [hterm]
    exact hsum1
  have hu_01 : ∀ z : Y, 0 ≤ u.1 z ∧ u.1 z ≤ 1 := fun z ↦ by
    rw [hu_eval z]
    have hnonneg : 0 ≤ ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (uN n).1 z :=
      tsum_nonneg fun n ↦ mul_nonneg (by positivity) (huN_01 n z).1
    have hle1 : ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) * (uN n).1 z ≤
        ∑' n : ℕ, (2 : ℝ)⁻¹ ^ (n + 1) :=
      (hu_sum_term z).tsum_le_tsum (fun n ↦
        mul_le_of_le_one_right (by positivity) (huN_01 n z).2) hsum1_summable
    exact ⟨hnonneg, hle1.trans_eq hsum1⟩
  have hu_norm : ‖u‖ ≤ 1 := by
    change ‖u.1‖ ≤ 1
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le zero_le_one]
    intro z
    rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs, abs_of_nonneg (hu_01 z).1]
    exact (hu_01 z).2
  refine ⟨u, hu_y, hu_01, hu_norm, fun n z hz_choq hnotV ↦ ?_⟩
  rw [hu_eval z]
  have hsplit := (hu_sum_term z).sum_add_tsum_nat_add n
  rw [← hsplit]
  have hpref : ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) * (uN k).1 z ≤
      ∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (by positivity) (huN_01 k z).2
  rw [sum_range_inv_two_pow n] at hpref
  have hshift_sum : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) * (uN (k + n)).1 z) :=
    (summable_nat_add_iff n).mpr (hu_sum_term z)
  have hshift_top : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + n + 1) * (η / 4)) :=
    ((summable_nat_add_iff n).mpr hsum1_summable).mul_right (η / 4)
  have htail : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) * (uN (k + n)).1 z ≤
      ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) * (η / 4) :=
    hshift_sum.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
      (huN_V (k + n) z ⟨hz_choq, hnotV (k + n) (Nat.le_add_left n k)⟩)
      (by positivity)) hshift_top
  have htail_val : ∑' k : ℕ, (2 : ℝ)⁻¹ ^ (k + n + 1) * (η / 4) =
      (2 : ℝ)⁻¹ ^ n * (η / 4) := by
    rw [tsum_mul_right, tsum_shift_inv_two_pow n]
  have hbound : (∑ k ∈ Finset.range n, (2 : ℝ)⁻¹ ^ (k + 1) * (uN k).1 z) +
      (∑' i : ℕ, (2 : ℝ)⁻¹ ^ (i + n + 1) * (uN (i + n)).1 z) ≤
      (1 - (2 : ℝ)⁻¹ ^ n) + (2 : ℝ)⁻¹ ^ n * (η / 4) :=
    add_le_add hpref (htail.trans_eq htail_val)
  have : (1 - (2 : ℝ)⁻¹ ^ n) + (2 : ℝ)⁻¹ ^ n * (η / 4) =
      1 - (1 - η / 4) * (2 : ℝ)⁻¹ ^ n := by ring
  linarith

/-- Helper: for `|α| < 1`, the convex-perturbation candidate
`(1 - η) • a + (lam - (1 - η) * α) • u` lies on the face `realFaceAt (subspaceEvalDual E y) lam`. -/
private lemma cand_mem_realFaceAt_of_lt_one [Nontrivial E]
    {y : Y} {α : ℝ} (hα_lt : |α| < 1) {a : E} (ha_norm : ‖a‖ = 1)
    (hay : a.1 y = α) {η : ℝ} (hη_pos : 0 < η) (hη_le_half : η ≤ 1 / 2)
    {r : ℕ → ℝ} (hr_def : ∀ n, r n = (1 - |α|) * (2 : ℝ)⁻¹ ^ (n + 2))
    {V : ℕ → Set Y} (hV_def : ∀ n, V n = {z : Y | |a.1 z - α| < r n})
    (hV_mono : ∀ ⦃k m : ℕ⦄, k ≤ m → V m ⊆ V k)
    {u : E} (hu_y : u.1 y = 1) (hu_01 : ∀ z : Y, 0 ≤ u.1 z ∧ u.1 z ≤ 1)
    (htail_bound : ∀ (n : ℕ) {z : Y}, z ∈ choquetBoundarySubspace E →
      (∀ k ≥ n, z ∉ V k) → u.1 z ≤ 1 - (1 - η / 4) * (2 : ℝ)⁻¹ ^ n)
    {lam : ℝ} (hlam_abs : |lam| = 1) :
    (1 - η) • a + (lam - (1 - η) * α) • u ∈ realFaceAt (subspaceEvalDual E y) lam := by
  let g : E := (1 - η) • a + (lam - (1 - η) * α) • u
  have h1α_pos : 0 < 1 - |α| := sub_pos.mpr hα_lt
  have hgy : g.1 y = lam := by
    change (1 - η) * a.1 y + (lam - (1 - η) * α) * u.1 y = lam
    rw [hay, hu_y]
    ring
  have hcoeff_bd : |lam - (1 - η) * α| ≤ 2 := by
    calc
      |lam - (1 - η) * α| ≤ |lam| + |(1 - η) * α| := abs_sub _ _
      _ = 1 + (1 - η) * |α| := by
        rw [hlam_abs, abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        linarith
      _ = 2 := by norm_num
  have hg_norm_le : ‖g‖ ≤ 1 := by
    obtain ⟨z, hz_choq, hgz⟩ := norm_eq_sup_choquetBoundary E g
    rw [← hgz]
    have hgz_eq : g.1 z = (1 - η) * a.1 z + (lam - (1 - η) * α) * u.1 z := rfl
    rw [hgz_eq]
    by_cases hz0 : z ∈ V 0
    · by_cases hall : ∀ m : ℕ, z ∈ V m
      · have haz : a.1 z = α := by
          have h0 : |a.1 z - α| ≤ 0 := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            rw [zero_add]
            obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (1 - |α|))
              (by norm_num : (2 : ℝ)⁻¹ < 1)
            have hzN : |a.1 z - α| < r N := by
              have hmem := hall N
              rw [hV_def N] at hmem
              exact hmem
            have hrN_le : r N ≤ ε := by
              rw [hr_def N]
              have hpow_le : (2 : ℝ)⁻¹ ^ (N + 2) ≤ (2 : ℝ)⁻¹ ^ N :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_right N 2)
              have hlt' : (1 - |α|) * (2 : ℝ)⁻¹ ^ N < ε := (lt_div_iff₀' h1α_pos).mp hN
              have hle' : (1 - |α|) * (2 : ℝ)⁻¹ ^ (N + 2) ≤ (1 - |α|) * (2 : ℝ)⁻¹ ^ N :=
                mul_le_mul_of_nonneg_left hpow_le h1α_pos.le
              linarith
            linarith
          linarith [abs_nonneg (a.1 z - α), abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)),
            sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _)))]
        have hrewrite : (1 - η) * a.1 z + (lam - (1 - η) * α) * u.1 z =
            (1 - u.1 z) * ((1 - η) * α) + u.1 z * lam := by
          rw [haz]; ring
        rw [hrewrite]
        calc
          |(1 - u.1 z) * ((1 - η) * α) + u.1 z * lam|
              ≤ |(1 - u.1 z) * ((1 - η) * α)| + |u.1 z * lam| := abs_add_le _ _
          _ = (1 - u.1 z) * ((1 - η) * |α|) + u.1 z * 1 := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [(hu_01 z).2]),
              abs_of_nonneg (by linarith), abs_of_nonneg (hu_01 z).1, hlam_abs]
          _ ≤ (1 - u.1 z) * 1 + u.1 z * 1 := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by linarith [(hu_01 z).2])) le_rfl
            exact (mul_le_of_le_one_left (abs_nonneg α) (by linarith)).trans hα_lt.le
          _ = 1 := by ring
      · classical
        push Not at hall
        let m := Nat.find hall
        have hm_not : z ∉ V m := Nat.find_spec hall
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with hm0 | hmp
          · exfalso; exact hm_not (hm0 ▸ hz0)
          · exact hmp
        obtain ⟨n, hn_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hzn : z ∈ V n := by
          by_contra hc
          have hn_lt : n < Nat.find hall := by
            change n < m
            rw [hn_eq]
            exact Nat.lt_succ_self n
          exact Nat.find_min hall hn_lt hc
        have haz_lt : |a.1 z - α| < r n := by
          rw [hV_def n] at hzn
          exact hzn
        have hnotV : ∀ k ≥ n + 1, z ∉ V k := fun k hk hzk ↦
          hm_not (by rw [hn_eq]; exact hV_mono hk hzk)
        have huz_bd : u.1 z ≤ 1 - (1 - η / 4) * (2 : ℝ)⁻¹ ^ (n + 1) :=
          htail_bound (n + 1) hz_choq hnotV
        have h1u_ge : (1 - η / 4) * (2 : ℝ)⁻¹ ^ (n + 1) ≤ 1 - u.1 z := by linarith
        have h34 : (3 / 4 : ℝ) ≤ 1 - η / 4 := by linarith
        have hrewrite : (1 - η) * a.1 z + (lam - (1 - η) * α) * u.1 z =
            (1 - η) * (a.1 z - α) + ((1 - u.1 z) * ((1 - η) * α) + u.1 z * lam) := by
          ring
        rw [hrewrite]
        have htri1 : |(1 - η) * (a.1 z - α)| ≤ r n := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans haz_lt.le
        have htri2 : |(1 - u.1 z) * ((1 - η) * α) + u.1 z * lam| ≤
            1 - (1 - (1 - η) * |α|) * (1 - u.1 z) := by
          calc
            |(1 - u.1 z) * ((1 - η) * α) + u.1 z * lam|
                ≤ |(1 - u.1 z) * ((1 - η) * α)| + |u.1 z * lam| := abs_add_le _ _
            _ = (1 - u.1 z) * ((1 - η) * |α|) + u.1 z * 1 := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith [(hu_01 z).2]),
                abs_of_nonneg (by linarith), abs_of_nonneg (hu_01 z).1, hlam_abs]
            _ = 1 - (1 - (1 - η) * |α|) * (1 - u.1 z) := by ring
        have hcoeff_ge : 1 - |α| ≤ 1 - (1 - η) * |α| := by nlinarith [abs_nonneg α]
        have hprod_ge : (1 - |α|) * ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) ≤
            (1 - (1 - η) * |α|) * (1 - u.1 z) := by
          refine mul_le_mul hcoeff_ge ?_ (by positivity) (by linarith)
          exact le_trans (mul_le_mul_of_nonneg_right h34 (by positivity)) h1u_ge
        have hr_eq : r n = (1 - |α|) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := by
          rw [hr_def n, pow_succ']
          ring
        calc
          |(1 - η) * (a.1 z - α) + ((1 - u.1 z) * ((1 - η) * α) + u.1 z * lam)|
              ≤ |(1 - η) * (a.1 z - α)| +
                |(1 - u.1 z) * ((1 - η) * α) + u.1 z * lam| := abs_add_le _ _
          _ ≤ r n + (1 - (1 - (1 - η) * |α|) * (1 - u.1 z)) := add_le_add htri1 htri2
          _ ≤ (1 - |α|) * ((1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) +
              (1 - (1 - |α|) * ((3 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1))) := by
            rw [hr_eq]; linarith
          _ = 1 - (1 - |α|) * ((1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) := by ring
          _ ≤ 1 := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) (n + 1)]
    · have hnotV : ∀ k ≥ 0, z ∉ V k := fun k _ hzk ↦ hz0 (hV_mono (Nat.zero_le k) hzk)
      have huz_bd : u.1 z ≤ 1 - (1 - η / 4) * (2 : ℝ)⁻¹ ^ 0 := htail_bound 0 hz_choq hnotV
      have huz_le : u.1 z ≤ η / 4 := by
        rw [pow_zero, mul_one] at huz_bd
        linarith
      have haz_le : |a.1 z| ≤ 1 := (abs_coe_le_norm E a z).trans ha_norm.le
      calc
        |(1 - η) * a.1 z + (lam - (1 - η) * α) * u.1 z|
            ≤ |(1 - η) * a.1 z| + |(lam - (1 - η) * α) * u.1 z| := abs_add_le _ _
        _ = (1 - η) * |a.1 z| + |lam - (1 - η) * α| * u.1 z := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg (hu_01 z).1]
        _ ≤ (1 - η) * 1 + 2 * (η / 4) :=
          add_le_add (mul_le_mul_of_nonneg_left haz_le (by linarith))
            (mul_le_mul hcoeff_bd huz_le (hu_01 z).1 (by norm_num))
        _ = 1 - η / 2 := by ring
        _ ≤ 1 := by linarith
  have hg_norm : ‖g‖ = 1 := le_antisymm hg_norm_le <| by
    have h := abs_coe_le_norm E g y
    rw [hgy, hlam_abs] at h
    exact h
  exact mem_realFaceAt_iff.mpr ⟨mem_sphere_zero_iff_norm.mpr hg_norm, by
    rw [subspaceEvalDual_apply]; exact hgy⟩

/-- Helper: when `|α| < 1` and `E` is closed, every element of `realFaceAt (subspaceEvalDual E y) α`
belongs to `realMSet (subspaceEvalDual E y) α`. -/
private lemma mem_subspace_realMSet_of_lt_one (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    [Nontrivial E] (hChoq : SatisfiesChoquetConditionR E)
    {y : Y} (hy : y ∈ choquetBoundarySubspace E) {α : ℝ} (hα_lt : |α| < 1)
    {a : E} (ha : a ∈ realFaceAt (subspaceEvalDual E y) α) :
    a ∈ realMSet (subspaceEvalDual E y) α := by
  let p : StrongDual ℝ E := subspaceEvalDual E y
  obtain ⟨ha_sph, hpa⟩ := mem_realFaceAt_iff.mp ha
  have hay : a.1 y = α := by simpa [p, subspaceEvalDual_apply] using hpa
  refine mem_realMSet_iff.mpr ⟨ha_sph, ?_⟩
  have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha_sph
  obtain ⟨hθ_cases, hα_eq⟩ := realUnitDir_cases α
  set θ : ℝ := realUnitDir α
  have h1α_pos : 0 < 1 - |α| := sub_pos.mpr hα_lt
  have _ : CompleteSpace E := hE_closed.completeSpace_coe
  have h_approx : ∀ δ : ℝ, 0 < δ →
      (∃ g ∈ realFaceAt p θ, dist a g ≤ (1 - ‖α‖) + δ) ∧
      (∃ g ∈ realFaceAt p (-θ), dist a g ≤ (1 + ‖α‖) + δ) := by
    intro δ hδ
    let η : ℝ := min (1 / 2) (δ / 3)
    have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
    have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
    have hη_le_δ3 : η ≤ δ / 3 := min_le_right _ _
    let r : ℕ → ℝ := fun n ↦ (1 - |α|) * (2 : ℝ)⁻¹ ^ (n + 2)
    have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
    let V : ℕ → Set Y := fun n ↦ {z : Y | |a.1 z - α| < r n}
    have hV_nhds : ∀ n, V n ∈ 𝓝 y := fun n ↦ by
      refine (isOpen_lt (map_continuous a.1 |>.sub continuous_const |>.abs)
        continuous_const).mem_nhds ?_
      change |a.1 y - α| < r n
      rw [hay, sub_self, abs_zero]
      exact hr_pos n
    have hV_mono : ∀ ⦃k m : ℕ⦄, k ≤ m → V m ⊆ V k := fun k m hkm z hz ↦ by
      change |a.1 z - α| < r k
      refine lt_of_lt_of_le (show |a.1 z - α| < r m from hz) ?_
      refine mul_le_mul_of_nonneg_left ?_ h1α_pos.le
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.add_le_add_right hkm 2)
    obtain ⟨u, hu_y, hu_01, hu_norm, htail_bound⟩ :=
      exists_approx_unit_of_lt_one E hE_closed hChoq hy hV_nhds hη_pos
    have hθ_abs : |θ| = 1 := by rcases hθ_cases with h | h <;> simp [h]
    have hnegθ_abs : |-θ| = 1 := by rcases hθ_cases with h | h <;> simp [h]
    let g_pos : E := (1 - η) • a + (θ - (1 - η) * α) • u
    let g_neg : E := (1 - η) • a + (-θ - (1 - η) * α) • u
    have hg_pos_mem : g_pos ∈ realFaceAt p θ :=
      cand_mem_realFaceAt_of_lt_one E hα_lt ha_norm hay hη_pos hη_le_half (fun _ ↦ rfl)
        (fun _ ↦ rfl) hV_mono hu_y hu_01 htail_bound hθ_abs
    have hg_neg_mem : g_neg ∈ realFaceAt p (-θ) :=
      cand_mem_realFaceAt_of_lt_one E hα_lt ha_norm hay hη_pos hη_le_half (fun _ ↦ rfl)
        (fun _ ↦ rfl) hV_mono hu_y hu_01 htail_bound hnegθ_abs
    have hd_pos : dist a g_pos ≤ (1 - ‖α‖) + δ := by
      rw [dist_eq_norm]
      have hdiff : a - g_pos = η • a - (θ - (1 - η) * α) • u := by
        ext z
        change a.1 z - ((1 - η) * a.1 z + (θ - (1 - η) * α) * u.1 z) =
          η * a.1 z - (θ - (1 - η) * α) * u.1 z
        ring
      rw [hdiff]
      have hnn : 0 ≤ 1 - (1 - η) * |α| := by nlinarith [abs_nonneg α]
      have hcoef : |θ - (1 - η) * α| = 1 - (1 - η) * |α| := by
        have heq : θ - (1 - η) * α = θ * (1 - (1 - η) * |α|) := by
          conv_lhs => rw [hα_eq]
          rw [Real.norm_eq_abs]
          ring
        rw [heq, abs_mul, hθ_abs, one_mul, abs_of_nonneg hnn]
      calc
        ‖η • a - (θ - (1 - η) * α) • u‖
            ≤ ‖η • a‖ + ‖(θ - (1 - η) * α) • u‖ := norm_sub_le _ _
        _ = η * ‖a‖ + |θ - (1 - η) * α| * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le, Real.norm_eq_abs]
        _ ≤ η * 1 + (1 - (1 - η) * |α|) * 1 := by
          rw [ha_norm, hcoef]
          gcongr
        _ = (1 - |α|) + η * (1 + |α|) := by ring
        _ ≤ (1 - ‖α‖) + η * 2 := by
          rw [Real.norm_eq_abs]
          gcongr
          linarith [hα_lt]
        _ ≤ (1 - ‖α‖) + δ := by linarith
    have hd_neg : dist a g_neg ≤ (1 + ‖α‖) + δ := by
      rw [dist_eq_norm]
      have hdiff : a - g_neg = η • a - (-θ - (1 - η) * α) • u := by
        ext z
        change a.1 z - ((1 - η) * a.1 z + (-θ - (1 - η) * α) * u.1 z) =
          η * a.1 z - (-θ - (1 - η) * α) * u.1 z
        ring
      rw [hdiff]
      have hcoef : |-θ - (1 - η) * α| ≤ 1 + |α| := by
        calc
          |-θ - (1 - η) * α| ≤ |-θ| + |(1 - η) * α| := abs_sub _ _
          _ = 1 + (1 - η) * |α| := by
            rw [hnegθ_abs, abs_mul, abs_of_nonneg (by linarith)]
          _ ≤ 1 + 1 * |α| := by gcongr; linarith
          _ = 1 + |α| := by ring
      calc
        ‖η • a - (-θ - (1 - η) * α) • u‖
            ≤ ‖η • a‖ + ‖(-θ - (1 - η) * α) • u‖ := norm_sub_le _ _
        _ = η * ‖a‖ + |-θ - (1 - η) * α| * ‖u‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hη_pos.le, Real.norm_eq_abs]
        _ ≤ η * 1 + (1 + |α|) * 1 := by
          rw [ha_norm]
          gcongr
        _ = (1 + ‖α‖) + η := by rw [Real.norm_eq_abs]; ring
        _ ≤ (1 + ‖α‖) + δ := by linarith
    exact ⟨⟨g_pos, hg_pos_mem, hd_pos⟩, ⟨g_neg, hg_neg_mem, hd_neg⟩⟩
  constructor
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨⟨g, hg, hd⟩, -⟩ := h_approx δ hδ
    exact (Metric.infDist_le_dist_of_mem hg).trans hd
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨-, ⟨g, hg, hd⟩⟩ := h_approx δ hδ
    exact (Metric.infDist_le_dist_of_mem hg).trans hd

/-- **Bauer / Choquet-`(r)` `M_{p, \alpha} = F_{p, \alpha}` identity**: under
`SatisfiesChoquetConditionR E` and closedness of `E`, for every `y ∈ choquetBoundarySubspace E`
and `\alpha \in [-1, 1]`,
`realMSet (subspaceEvalDual E y) \alpha = realFaceAt (subspaceEvalDual E y) \alpha`. -/
theorem subspace_realMSet_eq_faceAt (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    [Nontrivial E] (hChoq : SatisfiesChoquetConditionR E)
    {y : Y} (hy : y ∈ choquetBoundarySubspace E) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    realMSet (subspaceEvalDual E y) α = realFaceAt (subspaceEvalDual E y) α := by
  let p : StrongDual ℝ E := subspaceEvalDual E y
  obtain ⟨hθ_cases, hα_eq⟩ := realUnitDir_cases α
  set θ : ℝ := realUnitDir α
  have hp_norm : ‖p‖ ≤ 1 := norm_subspaceEvalDual_le_one E y
  have hne_pos : (realFaceAt p θ).Nonempty := realFaceAt_nonempty_pm_one E hChoq hy hθ_cases
  have hθ_neg_cases : -θ = 1 ∨ -θ = -1 := by
    rcases hθ_cases with h | h <;> rw [h] <;> norm_num
  have hne_neg : (realFaceAt p (-θ)).Nonempty := realFaceAt_nonempty_pm_one E hChoq hy hθ_neg_cases
  refine subset_antisymm ?_ ?_
  · intro a ha
    obtain ⟨ha_sph, hd1, hd2⟩ := mem_realMSet_iff.mp ha
    refine mem_realFaceAt_iff.mpr ⟨ha_sph, ?_⟩
    have _ : Nonempty (realFaceAt p θ) := hne_pos.to_subtype
    have _ : Nonempty (realFaceAt p (-θ)) := hne_neg.to_subtype
    have hbd1 : |p a - θ| ≤ 1 - ‖α‖ := by
      refine le_trans ?_ hd1
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun b ↦ ?_
      have hb_eq : p b.1 = θ := (mem_realFaceAt_iff.mp b.2).2
      calc
        |p a - θ| = |p (a - b.1)| := by rw [map_sub, hb_eq]
        _ ≤ ‖p‖ * ‖a - b.1‖ := by simpa [Real.norm_eq_abs] using p.le_opNorm (a - b.1)
        _ ≤ 1 * dist a b.1 := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
        _ = dist a b.1 := one_mul _
    have hbd2 : |p a + θ| ≤ 1 + ‖α‖ := by
      refine le_trans ?_ hd2
      rw [Metric.infDist_eq_iInf]
      refine le_ciInf fun b ↦ ?_
      have hb_eq : p b.1 = -θ := (mem_realFaceAt_iff.mp b.2).2
      calc
        |p a + θ| = |p (a - b.1)| := by rw [map_sub, hb_eq, sub_neg_eq_add]
        _ ≤ ‖p‖ * ‖a - b.1‖ := by simpa [Real.norm_eq_abs] using p.le_opNorm (a - b.1)
        _ ≤ 1 * dist a b.1 := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right hp_norm (norm_nonneg _)
        _ = dist a b.1 := one_mul _
    rcases abs_le.mp hbd1 with ⟨h1l, h1r⟩
    rcases abs_le.mp hbd2 with ⟨h2l, h2r⟩
    rcases hθ_cases with hθ1 | hθm1
    · have hpa : p a = ‖α‖ := by
        rw [hθ1] at h1l h1r h2l h2r
        linarith
      calc
        p a = ‖α‖ := hpa
        _ = ‖α‖ * 1 := (mul_one _).symm
        _ = ‖α‖ * θ := by rw [hθ1]
        _ = α := hα_eq.symm
    · have hpa : p a = -‖α‖ := by
        rw [hθm1] at h1l h1r h2l h2r
        linarith
      calc
        p a = -‖α‖ := hpa
        _ = ‖α‖ * (-1) := by ring
        _ = ‖α‖ * θ := by rw [hθm1]
        _ = α := hα_eq.symm
  · intro a ha
    by_cases hα_abs : |α| = 1
    · obtain ⟨ha_sph, hpa⟩ := mem_realFaceAt_iff.mp ha
      refine mem_realMSet_iff.mpr ⟨ha_sph, ?_⟩
      have ha_norm : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp ha_sph
      have hα_cases : α = 1 ∨ α = -1 := abs_eq zero_le_one |>.mp hα_abs
      have hα_θ : α = θ := by
        rcases hα_cases with rfl | rfl
        · simp [θ, realUnitDir_of_ne_zero one_ne_zero]
        · simp [θ, realUnitDir_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0)]
      have ha_pos : a ∈ realFaceAt p θ := mem_realFaceAt_iff.mpr ⟨ha_sph, hpa.trans hα_θ⟩
      have ha_neg : -a ∈ realFaceAt p (-θ) := mem_realFaceAt_iff.mpr
        ⟨by rw [mem_sphere_zero_iff_norm, norm_neg, ha_norm], by rw [map_neg, hpa, hα_θ]⟩
      have hd1 : infDist a (realFaceAt p θ) = 0 := Metric.infDist_zero_of_mem ha_pos
      have hd2 : infDist a (realFaceAt p (-θ)) ≤ 2 := by
        calc
          infDist a (realFaceAt p (-θ)) ≤ dist a (-a) := Metric.infDist_le_dist_of_mem ha_neg
          _ = ‖a - (-a)‖ := dist_eq_norm a (-a)
          _ = ‖(2 : ℝ) • a‖ := by rw [sub_neg_eq_add, ← two_smul ℝ a]
          _ = 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num), ha_norm, mul_one]
      have hnorm_α : ‖α‖ = 1 := by simpa [Real.norm_eq_abs] using hα_abs
      exact ⟨by linarith, by linarith⟩
    · exact mem_subspace_realMSet_of_lt_one E hE_closed hChoq hy
        (lt_of_le_of_ne (abs_le.mpr ⟨hα.1, hα.2⟩) hα_abs) ha

/-- Special case of `subspace_realMSet_eq_faceAt` under literal condition `(r)`. -/
theorem subspace_realMSet_eq_faceAt_of_conditionR (hE_closed : IsClosed (E : Set C₀(Y, ℝ)))
    [Nontrivial E] (hR : SatisfiesConditionR E)
    {y : Y} (hy : y ∈ choquetBoundarySubspace E) {α : ℝ} (hα : α ∈ Icc (-1 : ℝ) 1) :
    realMSet (subspaceEvalDual E y) α = realFaceAt (subspaceEvalDual E y) α :=
  subspace_realMSet_eq_faceAt E hE_closed hR.toChoquet hy hα

end RealMSetEqFaceAt

section ZeroAtInftyProps

/-- For any locally compact Hausdorff space `Y`, the full space `C₀(Y, ℝ)` satisfies literal
condition `(r)` (`main.tex:954`). -/
theorem zeroAtInfty_satisfiesConditionR {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] :
    SatisfiesConditionR (⊤ : Submodule ℝ C₀(Y, ℝ)) := by
  rw [satisfiesConditionR_iff]
  intro y _ V hV ε hε
  obtain ⟨U, hUV, hU_open, hyU⟩ := mem_nhds_iff.mp hV
  obtain ⟨u, huy, huU, hu01⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hU_open hyU
  refine ⟨u, Submodule.mem_top, huy, fun z ↦ hu01 z, fun z hzV ↦ ?_⟩
  rw [huU z fun hzU ↦ hzV (hUV hzU)]
  exact hε.le

/-- For any locally compact Hausdorff space `Y`, the full space `C₀(Y, ℝ)` separates points
(`main.tex:967`). -/
theorem zeroAtInfty_subspaceSeparatesPoints {Y : Type*} [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] :
    subspaceSeparatesPoints (⊤ : Submodule ℝ C₀(Y, ℝ)) := by
  rw [subspaceSeparatesPoints_iff]
  intro y₁ y₂ hne
  obtain ⟨v, hv1, hv2⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_apply_eq_zero (𝕜 := ℝ) hne
  exact ⟨v, Submodule.mem_top, by rw [hv1, hv2]; exact one_ne_zero⟩

end ZeroAtInftyProps

end Papers.arxiv_2107_01515
