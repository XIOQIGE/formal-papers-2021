module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas E. Gilsdorf, "Inductive limits of
   quasi locally Baire spaces", arXiv:2105.06358, https://arxiv.org/abs/2105.06358. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.LocallyConvex.Barrelled
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2105_06358.Defs

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Distinguishing Examples and Normed Space Characterizations for `arxiv-2105.06358`

This module formalizes the normed-space characterizations of local completeness and local
Baireness together with Examples 1 and 3 from Section 3 of Thomas E. Gilsdorf, *Inductive limits
of quasi locally Baire spaces* (`arXiv:2105.06358`, `main.tex:58, 98-101, 112-114`), under
standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2105_06358.normed_isLocallyComplete_iff_completeSpace`,
  `Papers.arxiv_2105_06358.normed_isLocallyBaire_iff_baireSpace`,
  `Papers.arxiv_2105_06358.normed_not_isBaireDisk_closedBall_of_not_baireSpace`:
  normed-space characterizations of local completeness, local Baireness, and closed unit ball
  Baire disks.
- `Papers.arxiv_2105_06358.coreTopology`, `Papers.arxiv_2105_06358.coreTopology_def`,
  `Papers.arxiv_2105_06358.example1_of_infiniteDimensional_banach`,
  `Papers.arxiv_2105_06358.example1_lp_two`:
  Example 1 (`main.tex:98-101`): on every infinite-dimensional Banach space (instantiated on
  $\ell^2(\mathbb{N}; \mathbb{K})$), the Hamel-basis $\ell^1$-norm yields a strictly finer
  non-barrelled normed topology that is quasi-locally complete and quasi-locally Baire, yet not
  Baire, not locally Baire, and whose closed unit ball is not a Baire disk.
- `Papers.arxiv_2105_06358.example3_weakSpace_of_infiniteDimensional_banach`,
  `Papers.arxiv_2105_06358.example3_weakSpace_lp_two`:
  Example 3 (`main.tex:112-114`): every infinite-dimensional Banach space with its weak topology
  $\sigma(E, E')$ (instantiated on $\ell^2(\mathbb{N}; \mathbb{K})$) is Hausdorff, locally convex,
  strictly webbed, locally complete, locally Baire, and quasi-locally Baire, yet neither barrelled
  nor Baire.
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2105_06358

section NormedCharacterizations

private lemma span_eq_top_of_closedBall_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} {r : ℝ} (hr : 0 < r) (hsub : Metric.closedBall (0 : E) r ⊆ B) :
    Submodule.span ℝ B = ⊤ :=
  ((absorbent_nhds_zero (Metric.closedBall_mem_nhds (0 : E) hr)).mono
    (hsub.trans Submodule.subset_span)).submodule_eq_top

private noncomputable def diskSpanCLEOfClosedBallSubset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E} [IsBoundedDisk B] {r : ℝ} (hr : 0 < r)
    (hsub : Metric.closedBall (0 : E) r ⊆ B) :
    DiskSpan B ≃L[ℝ] E := by
  have hspan : Submodule.span ℝ B = ⊤ := span_eq_top_of_closedBall_subset hr hsub
  let invFun : E → DiskSpan B := fun y ↦ DiskSpan.ofMem B (x := y) (by simp [hspan])
  let invLin : E →ₗ[ℝ] DiskSpan B :=
    { toFun := invFun
      map_add' := fun x y ↦ DiskSpan.ext (by simp [invFun])
      map_smul' := fun c x ↦ DiskSpan.ext (by simp [invFun]) }
  let invCLM : E →L[ℝ] DiskSpan B :=
    LinearMap.mkContinuous invLin r⁻¹ fun y ↦ by
      by_cases hy : y = 0
      · simp [invLin, invFun, hy]
      · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
        have hmem_ball : (r / ‖y‖) • y ∈ Metric.closedBall (0 : E) r := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy_pos.ne']
        have hmem_smul : ((invLin y : DiskSpan B) : E) ∈ (r⁻¹ * ‖y‖) • B := by
          refine ⟨(r / ‖y‖) • y, hsub hmem_ball, ?_⟩
          simp only [invLin, invFun, LinearMap.coe_mk, AddHom.coe_mk, DiskSpan.coe_ofMem, smul_smul]
          rw [div_eq_mul_inv, show r⁻¹ * ‖y‖ * (r * ‖y‖⁻¹) = (r⁻¹ * r) * (‖y‖ * ‖y‖⁻¹) by ring,
            inv_mul_cancel₀ hr.ne', mul_inv_cancel₀ hy_pos.ne', one_mul, one_smul]
        exact DiskSpan.norm_le_of_mem_smul (by positivity) hmem_smul
  exact
    { toLinearEquiv :=
        { toFun := fun x ↦ (x : E)
          invFun := invCLM
          map_add' := fun x y ↦ DiskSpan.coe_add B x y
          map_smul' := fun c x ↦ DiskSpan.coe_smul B c x
          left_inv := fun x ↦ DiskSpan.ext rfl
          right_inv := fun y ↦ rfl }
      continuous_toFun := (diskSpanInclusion B).continuous
      continuous_invFun := invCLM.continuous }

private lemma closedBall_isBoundedKDisk {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) :
    IsBoundedKDisk 𝕜 (Metric.closedBall (0 : E) R) := by
  rw [isBoundedKDisk_iff]
  exact ⟨⟨Metric.mem_closedBall_self hR, balanced_closedBall_zero, convex_closedBall 0 R⟩,
    NormedSpace.isVonNBounded_closedBall 𝕜 E R⟩

/-- A normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally complete if and
only if it is complete. -/
theorem normed_isLocallyComplete_iff_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    IsLocallyComplete 𝕜 E ↔ CompleteSpace E := by
  rw [isLocallyComplete_iff]
  constructor
  · intro hloc
    obtain ⟨B, hB, hsub⟩ :=
      hloc (Metric.closedBall (0 : E) 1) (NormedSpace.isVonNBounded_closedBall 𝕜 E 1)
    rw [isKBanachDisk_iff] at hB
    let _ : IsBoundedDisk B := hB.1.toIsBoundedDisk
    have _ : CompleteSpace (DiskSpan B) := hB.2.completeSpace
    let e : DiskSpan B ≃L[ℝ] E := diskSpanCLEOfClosedBallSubset one_pos hsub
    let eu : DiskSpan B ≃ᵤ E :=
      { toEquiv := e.toEquiv
        uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
        uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
    exact eu.completeSpace_iff.mp inferInstance
  · intro hcomp A hA
    obtain ⟨R, hR_pos, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).mp hA).exists_pos_norm_le
    refine ⟨Metric.closedBall (0 : E) R, ?_, fun x hx ↦ ?_⟩
    · rw [isKBanachDisk_iff]
      have hbd : IsBoundedKDisk 𝕜 (Metric.closedBall (0 : E) R) :=
        closedBall_isBoundedKDisk hR_pos.le
      have hcbd : IsClosedBoundedDisk (Metric.closedBall (0 : E) R) :=
        { toIsBoundedDisk := hbd.toIsBoundedDisk
          isClosed := Metric.isClosed_closedBall }
      exact ⟨hbd, CompleteSpace.convenientSpace.isBanachDisk_of_isClosedBoundedDisk hcbd⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx

/-- A normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally Baire if and only
if it is a Baire space. -/
theorem normed_isLocallyBaire_iff_baireSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    IsLocallyBaire 𝕜 E ↔ BaireSpace E := by
  rw [isLocallyBaire_iff]
  constructor
  · intro hloc
    obtain ⟨B, hB, hsub⟩ :=
      hloc (Metric.closedBall (0 : E) 1) (NormedSpace.isVonNBounded_closedBall 𝕜 E 1)
    rw [isBaireDisk_iff] at hB
    obtain ⟨hB_bd, hB_baire⟩ := hB
    let _ : IsBoundedDisk B := hB_bd.toIsBoundedDisk
    have _ : BaireSpace (DiskSpan B) := hB_baire
    exact (diskSpanCLEOfClosedBallSubset one_pos hsub).toHomeomorph.baireSpace
  · intro hbaire A hA
    obtain ⟨R, hR_pos, hR⟩ := ((NormedSpace.isVonNBounded_iff 𝕜).mp hA).exists_pos_norm_le
    have hbd : IsBoundedKDisk 𝕜 (Metric.closedBall (0 : E) R) :=
      closedBall_isBoundedKDisk hR_pos.le
    refine ⟨Metric.closedBall (0 : E) R, ?_, fun x hx ↦ ?_⟩
    · rw [isBaireDisk_iff]
      refine ⟨hbd, ?_⟩
      let _ : IsBoundedDisk (Metric.closedBall (0 : E) R) := hbd.toIsBoundedDisk
      exact (diskSpanCLEOfClosedBallSubset hR_pos Subset.rfl).symm.toHomeomorph.baireSpace
    · simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx

/-- If a normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is not a Baire space, then
its closed unit ball is not a $\mathbb{K}$-Baire disk. -/
theorem normed_not_isBaireDisk_closedBall_of_not_baireSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    (hnb : ¬ BaireSpace E) :
    ¬ IsBaireDisk 𝕜 (Metric.closedBall (0 : E) 1) := by
  intro h
  rw [isBaireDisk_iff] at h
  obtain ⟨hbd, hbaire⟩ := h
  let _ : IsBoundedDisk (Metric.closedBall (0 : E) 1) := hbd.toIsBoundedDisk
  have _ : BaireSpace (DiskSpan (Metric.closedBall (0 : E) 1)) := hbaire
  exact hnb (diskSpanCLEOfClosedBallSubset one_pos Subset.rfl).toHomeomorph.baireSpace

end NormedCharacterizations

section Example1

/-- The norm topology on a vector space `E` induced by a `NormedSpace.Core 𝕜 E`. -/
@[instance_reducible]
noncomputable def coreTopology {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (norm_r : Norm E) (core : @NormedSpace.Core 𝕜 E _ _ _ norm_r) : TopologicalSpace E :=
  (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ norm_r core).toUniformSpace.toTopologicalSpace

/-- Definitional unfolding of `coreTopology`. -/
theorem coreTopology_def {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (norm_r : Norm E) (core : @NormedSpace.Core 𝕜 E _ _ _ norm_r) :
    coreTopology norm_r core =
      (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ norm_r core).toUniformSpace.toTopologicalSpace := by
  exact id rfl

section WeightedL1Norm

variable {𝕜 E I : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

private noncomputable def weightedL1Norm (b : Module.Basis I 𝕜 E) (w : I → ℝ) (x : E) : ℝ :=
  ∑ i ∈ (b.repr x).support, ‖(b.repr x) i‖ * w i

private lemma weightedL1Norm_eq_sum_of_subset (b : Module.Basis I 𝕜 E) (w : I → ℝ) (x : E)
    {s : Finset I} (hs : (b.repr x).support ⊆ s) :
    weightedL1Norm b w x = ∑ i ∈ s, ‖(b.repr x) i‖ * w i := by
  refine Finset.sum_subset hs fun i _ hi ↦ ?_
  rw [Finsupp.mem_support_iff, not_not] at hi
  simp [hi]

private lemma weightedL1Norm_nonneg (b : Module.Basis I 𝕜 E) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (x : E) : 0 ≤ weightedL1Norm b w x :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hw i).le

private lemma weightedL1Norm_eq_zero_iff (b : Module.Basis I 𝕜 E) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (x : E) : weightedL1Norm b w x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hall : ∀ i ∈ (b.repr x).support, ‖(b.repr x) i‖ * w i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (hw i).le).mp h
    have hzero : b.repr x = 0 := by
      ext i
      by_contra hi
      have hmem : i ∈ (b.repr x).support := Finsupp.mem_support_iff.mpr hi
      have hci : ‖(b.repr x) i‖ = 0 := (mul_eq_zero.mp (hall i hmem)).resolve_right (hw i).ne'
      exact hi (norm_eq_zero.mp hci)
    exact b.repr.injective (by simpa using hzero)
  · rintro rfl
    simp [weightedL1Norm]

private lemma weightedL1Norm_add_le (b : Module.Basis I 𝕜 E) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (x y : E) :
    weightedL1Norm b w (x + y) ≤ weightedL1Norm b w x + weightedL1Norm b w y := by
  classical
  let s : Finset I := (b.repr x).support ∪ (b.repr y).support
  have hxy_sub : (b.repr (x + y)).support ⊆ s := by
    rw [map_add]
    exact Finsupp.support_add
  rw [weightedL1Norm_eq_sum_of_subset b w (x + y) hxy_sub,
    weightedL1Norm_eq_sum_of_subset b w x Finset.subset_union_left,
    weightedL1Norm_eq_sum_of_subset b w y Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [map_add, Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (hw i).le

private lemma weightedL1Norm_smul (b : Module.Basis I 𝕜 E) (w : I → ℝ) (c : 𝕜) (x : E) :
    weightedL1Norm b w (c • x) = ‖c‖ * weightedL1Norm b w x := by
  have hsub : (b.repr (c • x)).support ⊆ (b.repr x).support := by
    rw [map_smul]
    exact Finsupp.support_smul
  rw [weightedL1Norm_eq_sum_of_subset b w (c • x) hsub, weightedL1Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

private lemma weightedL1Norm_basis (b : Module.Basis I 𝕜 E) (w : I → ℝ) (i : I) :
    weightedL1Norm b w (b i) = w i := by
  rw [weightedL1Norm, b.repr_self, Finsupp.support_single]
  · simp
  · exact one_ne_zero

private lemma coord_norm_mul_le_weightedL1Norm (b : Module.Basis I 𝕜 E) {w : I → ℝ}
    (hw : ∀ i, 0 < w i) (i : I) (x : E) :
    ‖(b.repr x) i‖ * w i ≤ weightedL1Norm b w x := by
  by_cases hi : i ∈ (b.repr x).support
  · exact Finset.single_le_sum (f := fun j ↦ ‖(b.repr x) j‖ * w j)
      (fun j _ ↦ mul_nonneg (norm_nonneg _) (hw j).le) hi
  · rw [Finsupp.mem_support_iff, not_not] at hi
    rw [hi, norm_zero, zero_mul]
    exact weightedL1Norm_nonneg b hw x

private lemma weightedL1NormCore (b : Module.Basis I 𝕜 E) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    let _ : Norm E := ⟨weightedL1Norm b w⟩
    NormedSpace.Core 𝕜 E := by
  let _ : Norm E := ⟨weightedL1Norm b w⟩
  exact
    { norm_nonneg := weightedL1Norm_nonneg b hw
      norm_smul := weightedL1Norm_smul b w
      norm_triangle := weightedL1Norm_add_le b hw
      norm_eq_zero_iff := weightedL1Norm_eq_zero_iff b hw }

private lemma weightedL1NormCore_real [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (b : Module.Basis I 𝕜 E) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    let _ : Norm E := ⟨weightedL1Norm b w⟩
    NormedSpace.Core ℝ E := by
  let _ : Norm E := ⟨weightedL1Norm b w⟩
  exact
    { norm_nonneg := weightedL1Norm_nonneg b hw
      norm_smul := fun r x ↦ by
        change weightedL1Norm b w (r • x) = ‖r‖ * weightedL1Norm b w x
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), weightedL1Norm_smul, RCLike.norm_ofReal,
          Real.norm_eq_abs]
      norm_triangle := weightedL1Norm_add_le b hw
      norm_eq_zero_iff := weightedL1Norm_eq_zero_iff b hw }

private lemma weightedL1_properties [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (b : Module.Basis I 𝕜 E) {w : I → ℝ} (hw : ∀ i, 0 < w i) (hinf : ¬ Module.Finite 𝕜 E) :
    let norm_r : Norm E := ⟨weightedL1Norm b w⟩
    let core : @NormedSpace.Core 𝕜 E _ _ _ norm_r := weightedL1NormCore b hw
    @IsTopologicalAddGroup E (coreTopology norm_r core) _ ∧
      @ContinuousSMul 𝕜 E _ _ (coreTopology norm_r core) ∧
      @LocallyConvexSpace 𝕜 E _ _ _ _ (coreTopology norm_r core) ∧
      @T2Space E (coreTopology norm_r core) ∧
      ¬ @BarrelledSpace 𝕜 E _ _ _ (coreTopology norm_r core) ∧
      ¬ @BaireSpace E (coreTopology norm_r core) ∧
      ¬ @IsLocallyBaire 𝕜 E _ _ _ _ _ (coreTopology norm_r core) ∧
      ¬ @IsBaireDisk 𝕜 _ E _ _ _ _ (coreTopology norm_r core)
        (@Metric.closedBall E
          (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ norm_r core).toPseudoMetricSpace 0 1) := by
  dsimp only
  let norm_r : Norm E := ⟨weightedL1Norm b w⟩
  let coreK : @NormedSpace.Core 𝕜 E _ _ _ norm_r := weightedL1NormCore b hw
  let _ : NormedAddCommGroup E := @NormedAddCommGroup.ofCore 𝕜 E _ _ _ norm_r coreK
  let _ : NormedSpace 𝕜 E := { norm_smul_le := fun c x ↦ (weightedL1Norm_smul b w c x).le }
  let _ : NormedSpace ℝ E :=
    { norm_smul_le := fun r x ↦ by
        change weightedL1Norm b w (r • x) ≤ ‖r‖ * weightedL1Norm b w x
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), weightedL1Norm_smul, RCLike.norm_ofReal,
          Real.norm_eq_abs] }
  have hnot_bar : ¬ BarrelledSpace 𝕜 E := by
    intro hbar
    have hinf_I : Infinite I := by
      rw [← not_finite_iff_infinite]
      intro hfin
      exact hinf (Module.Finite.of_basis b)
    let ι : ℕ ↪ I := Infinite.natEmbedding I
    let p : ℕ → Seminorm 𝕜 E := fun n ↦
      (((((n : ℝ) + 1) * w (ι n) : ℝ) : 𝕜) • b.coord (ι n)).toSeminorm
    have hp_apply : ∀ n x, p n x = ((n : ℝ) + 1) * (‖(b.repr x) (ι n)‖ * w (ι n)) := fun n x ↦ by
      simp only [p, LinearMap.toSeminorm_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) (hw (ι n)).le)]
      ring
    have hp_cont : ∀ n, Continuous (p n) := fun n ↦ by
      let qn : Seminorm 𝕜 E :=
        (normSeminorm 𝕜 E).comp ((((n : ℝ) + 1 : ℝ) : 𝕜) • LinearMap.id)
      have hqn_cont : Continuous qn :=
        continuous_norm.comp (continuous_const_smul (((n : ℝ) + 1 : ℝ) : 𝕜))
      have hle : p n ≤ qn := fun x ↦ by
        rw [hp_apply]
        change ((n : ℝ) + 1) * (‖(b.repr x) (ι n)‖ * w (ι n)) ≤
          weightedL1Norm b w ((((n : ℝ) + 1 : ℝ) : 𝕜) • x)
        rw [weightedL1Norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (coord_norm_mul_le_weightedL1Norm b hw (ι n) x)
          (by positivity)
      exact Seminorm.continuous_of_le hqn_cont hle
    have hp_bdd : BddAbove (range p) := by
      rw [Seminorm.bddAbove_range_iff]
      intro x
      have hfin_pre : {n : ℕ | ι n ∈ (b.repr x).support}.Finite :=
        (b.repr x).support.finite_toSet.preimage ι.injective.injOn
      have hsub : range (fun n ↦ p n x) ⊆
          insert (0 : ℝ) ((fun n ↦ p n x) '' {n : ℕ | ι n ∈ (b.repr x).support}) := by
        rintro _ ⟨n, rfl⟩
        by_cases hn : ι n ∈ (b.repr x).support
        · exact Or.inr ⟨n, hn, rfl⟩
        · rw [Finsupp.mem_support_iff, not_not] at hn
          left
          dsimp only
          rw [hp_apply, hn, norm_zero, zero_mul, mul_zero]
      exact (Set.Finite.insert 0 (hfin_pre.image _)).bddAbove.mono hsub
    let qsup : Seminorm 𝕜 E := ⨆ n, p n
    have hsup_cont : Continuous qsup := by
      change Continuous ⇑(⨆ n, p n)
      rw [Seminorm.coe_iSup_eq hp_bdd]
      exact Seminorm.continuous_iSup p hp_cont hp_bdd
    have hball_mem : qsup.ball 0 1 ∈ 𝓝 (0 : E) := Seminorm.ball_mem_nhds hsup_cont one_pos
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp hball_mem
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hwi_pos : 0 < w (ι N) := hw (ι N)
    let xN : E := ((δ / (2 * w (ι N)) : ℝ) : 𝕜) • b (ι N)
    have hxN_ball : xN ∈ Metric.ball (0 : E) δ := by
      rw [Metric.mem_ball, dist_zero_right]
      change weightedL1Norm b w xN < δ
      rw [weightedL1Norm_smul, weightedL1Norm_basis, RCLike.norm_ofReal,
        abs_of_nonneg (by positivity), div_mul_eq_mul_div, mul_div_mul_right _ _ hwi_pos.ne']
      linarith
    have hlt_one : qsup xN < 1 := by
      simpa [Seminorm.mem_ball_zero] using hδ_sub hxN_ball
    have hle_sup : p N xN ≤ qsup xN := by
      change p N xN ≤ (⨆ n, p n) xN
      rw [Seminorm.iSup_apply hp_bdd]
      exact le_ciSup ((Seminorm.bddAbove_range_iff.mp hp_bdd) xN) N
    have hpN_val : p N xN = ((N : ℝ) + 1) * (δ / 2) := by
      rw [hp_apply]
      have hcoord : (b.repr xN) (ι N) = ((δ / (2 * w (ι N)) : ℝ) : 𝕜) := by
        rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      rw [hcoord, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
        div_mul_eq_mul_div, mul_div_mul_right _ _ hwi_pos.ne']
    have h1 : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    nlinarith
  have hnot_baire : ¬ BaireSpace E := fun hbaire ↦ hnot_bar inferInstance
  have hnot_lb : ¬ IsLocallyBaire 𝕜 E := normed_isLocallyBaire_iff_baireSpace.not.mpr hnot_baire
  have hnot_bd : ¬ IsBaireDisk 𝕜 (Metric.closedBall (0 : E) 1) :=
    normed_not_isBaireDisk_closedBall_of_not_baireSpace hnot_baire
  exact ⟨inferInstance, inferInstance, LocallyConvexSpace.of_real, inferInstance,
    hnot_bar, hnot_baire, hnot_lb, hnot_bd⟩

end WeightedL1Norm

private lemma norm_le_weightedL1Norm_norm {𝕜 E I : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (b : Module.Basis I 𝕜 E) (x : E) :
    ‖x‖ ≤ weightedL1Norm b (fun i ↦ ‖b i‖) x := by
  have hrepr : ∑ i ∈ (b.repr x).support, (b.repr x) i • b i = x := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr x
  calc ‖x‖ = ‖∑ i ∈ (b.repr x).support, (b.repr x) i • b i‖ := by rw [hrepr]
    _ ≤ ∑ i ∈ (b.repr x).support, ‖(b.repr x) i • b i‖ := norm_sum_le _ _
    _ = weightedL1Norm b (fun i ↦ ‖b i‖) x := by
      refine Finset.sum_congr rfl fun i _ ↦ norm_smul _ _

private lemma not_finite_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Module.Finite 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) := by
  intro hfin
  let d : ℕ := Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)
  have hli := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := 𝕜) (p := 2)).comp
    (Fin.val : Fin (d + 1) → ℕ) Fin.val_injective
  have hle : Fintype.card (Fin (d + 1)) ≤ Module.finrank 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

/-- Every infinite-dimensional Banach space $(E, \|\cdot\|)$ over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ admits a strictly finer norm $\|\cdot\|_r$ such that
$(E, \|\cdot\|_r)$ is a Hausdorff locally convex normed space that is not barrelled, not a Baire
space, not locally Baire, whose closed unit ball is not a Baire disk, yet is quasi-locally
complete and hence quasi-locally Baire. -/
theorem example1_of_infiniteDimensional_banach {𝕜 E : Type*} [RCLike 𝕜]
    [nE : NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (hinf : ¬ Module.Finite 𝕜 E) :
    ∃ (norm_r : Norm E) (core : @NormedSpace.Core 𝕜 E _ _ _ norm_r),
      (∀ x : E, @norm E nE.toNorm x ≤ @norm E norm_r x) ∧
      coreTopology norm_r core < nE.toUniformSpace.toTopologicalSpace ∧
      @NormedSpace.Core ℝ E _ _ _ norm_r ∧
      @IsTopologicalAddGroup E (coreTopology norm_r core) _ ∧
      @ContinuousSMul 𝕜 E _ _ (coreTopology norm_r core) ∧
      @LocallyConvexSpace 𝕜 E _ _ _ _ (coreTopology norm_r core) ∧
      @T2Space E (coreTopology norm_r core) ∧
      ¬ @BarrelledSpace 𝕜 E _ _ _ (coreTopology norm_r core) ∧
      ¬ @BaireSpace E (coreTopology norm_r core) ∧
      @IsQuasiLocallyComplete 𝕜 E _ _ _ _ (coreTopology norm_r core) ∧
      @IsQuasiLocallyBaire 𝕜 E _ _ _ _ _ (coreTopology norm_r core) ∧
      ¬ @IsLocallyBaire 𝕜 E _ _ _ _ _ (coreTopology norm_r core) ∧
      ¬ @IsBaireDisk 𝕜 _ E _ _ _ _ (coreTopology norm_r core)
        (@Metric.closedBall E
          (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ norm_r core).toPseudoMetricSpace 0 1) := by
  let b := Module.Basis.ofVectorSpace 𝕜 E
  let w : Module.Basis.ofVectorSpaceIndex 𝕜 E → ℝ := fun i ↦ ‖b i‖
  have hw : ∀ i, 0 < w i := fun i ↦ norm_pos_iff.mpr (b.ne_zero i)
  let fnorm : E → ℝ := weightedL1Norm b w
  have hcore : @NormedSpace.Core 𝕜 E _ _ _ ⟨fnorm⟩ := weightedL1NormCore b hw
  have hdom : ∀ x : E, @norm E nE.toNorm x ≤ @norm E ⟨fnorm⟩ x := norm_le_weightedL1Norm_norm b
  have hcoreR : @NormedSpace.Core ℝ E _ _ _ ⟨fnorm⟩ := weightedL1NormCore_real b hw
  obtain ⟨hadd, hsmul, hlc, ht2, hnot_bar, hnot_baire, hnot_lb, hnot_bd⟩ :=
    weightedL1_properties b hw hinf
  have hτ_le : coreTopology ⟨fnorm⟩ hcore ≤ nE.toUniformSpace.toTopologicalSpace := by
    rw [coreTopology_def, ← continuous_id_iff_le]
    refine (@Metric.continuous_iff E E
      (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ ⟨fnorm⟩ hcore).toPseudoMetricSpace
      nE.toPseudoMetricSpace id).mpr ?_
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    change @dist E nE.toDist y x < ε
    change @dist E (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ ⟨fnorm⟩ hcore).toDist y x < ε at hy
    rw [@dist_eq_norm E nE.toSeminormedAddCommGroup]
    rw [@dist_eq_norm E
      (@NormedAddCommGroup.ofCore 𝕜 E _ _ _ ⟨fnorm⟩ hcore).toSeminormedAddCommGroup] at hy
    exact (hdom (y - x)).trans_lt hy
  have hτ_lt : coreTopology ⟨fnorm⟩ hcore < nE.toUniformSpace.toTopologicalSpace := by
    refine lt_of_le_of_ne hτ_le fun heq ↦ hnot_baire ?_
    rw [heq]
    exact inferInstance
  have hqlc : @IsQuasiLocallyComplete 𝕜 E _ _ _ _ (coreTopology ⟨fnorm⟩ hcore) := by
    rw [@isQuasiLocallyComplete_iff 𝕜 E _ _ _ _ (coreTopology ⟨fnorm⟩ hcore)]
    intro A hA
    have hA_orig : IsVonNBounded 𝕜 A := fun V hV ↦
      hA ((@nhds_mono E (coreTopology ⟨fnorm⟩ hcore)
        nE.toUniformSpace.toTopologicalSpace 0 hτ_le) hV)
    obtain ⟨B, hB, hAB⟩ :=
      (isLocallyComplete_iff.mp (normed_isLocallyComplete_iff_completeSpace.mpr inferInstance))
        A hA_orig
    exact ⟨nE.toUniformSpace.toTopologicalSpace, hτ_le, inferInstance, inferInstance,
      LocallyConvexSpace.of_real, inferInstance, B, hB, hAB⟩
  have hqlb : @IsQuasiLocallyBaire 𝕜 E _ _ _ _ _ (coreTopology ⟨fnorm⟩ hcore) :=
    @IsQuasiLocallyComplete.isQuasiLocallyBaire 𝕜 E _ _ _ _ _ (coreTopology ⟨fnorm⟩ hcore) hqlc
  exact ⟨⟨fnorm⟩, hcore, hdom, hτ_lt, hcoreR, hadd, hsmul, hlc, ht2,
    hnot_bar, hnot_baire, hqlc, hqlb, hnot_lb, hnot_bd⟩

/-- Concrete instantiation of the Hamel-basis $\ell^1$-norm construction on the infinite-dimensional
Banach space $\ell^2(\mathbb{N}; \mathbb{K})$ for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem example1_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (norm_r : Norm (lp (fun _ : ℕ ↦ 𝕜) 2))
      (core : @NormedSpace.Core 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ norm_r),
      (∀ x : lp (fun _ : ℕ ↦ 𝕜) 2,
        @norm (lp (fun _ : ℕ ↦ 𝕜) 2)
          (inferInstance : NormedAddCommGroup (lp (fun _ : ℕ ↦ 𝕜) 2)).toNorm x ≤
          @norm (lp (fun _ : ℕ ↦ 𝕜) 2) norm_r x) ∧
      coreTopology norm_r core <
        (inferInstance :
          NormedAddCommGroup (lp (fun _ : ℕ ↦ 𝕜) 2)).toUniformSpace.toTopologicalSpace ∧
      @NormedSpace.Core ℝ (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ norm_r ∧
      @IsTopologicalAddGroup (lp (fun _ : ℕ ↦ 𝕜) 2) (coreTopology norm_r core) _ ∧
      @ContinuousSMul 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ (coreTopology norm_r core) ∧
      @LocallyConvexSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ _ (coreTopology norm_r core) ∧
      @T2Space (lp (fun _ : ℕ ↦ 𝕜) 2) (coreTopology norm_r core) ∧
      ¬ @BarrelledSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ (coreTopology norm_r core) ∧
      ¬ @BaireSpace (lp (fun _ : ℕ ↦ 𝕜) 2) (coreTopology norm_r core) ∧
      @IsQuasiLocallyComplete 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ _ (coreTopology norm_r core) ∧
      @IsQuasiLocallyBaire 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ _ _ (coreTopology norm_r core) ∧
      ¬ @IsLocallyBaire 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ _ _ (coreTopology norm_r core) ∧
      ¬ @IsBaireDisk 𝕜 _ (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ _ (coreTopology norm_r core)
        (@Metric.closedBall (lp (fun _ : ℕ ↦ 𝕜) 2)
          (@NormedAddCommGroup.ofCore 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2) _ _ _ norm_r
            core).toPseudoMetricSpace 0 1) :=
  example1_of_infiniteDimensional_banach (not_finite_lp_two 𝕜)

end Example1

section Example3

private lemma isKBanachDisk_image_of_continuous_injective {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    {B : Set E} (hB : IsKBanachDisk 𝕜 B) (T : E →ₗ[𝕜] F)
    (hT_cont : Continuous T) (hT_inj : Injective T) :
    IsKBanachDisk 𝕜 (T '' B) := by
  rw [isKBanachDisk_iff] at hB ⊢
  obtain ⟨hB_bd, hB_ban⟩ := hB
  have hB_bd' := isBoundedKDisk_iff.mp hB_bd
  have hTB_bd : IsBoundedKDisk 𝕜 (T '' B) := by
    rw [isBoundedKDisk_iff]
    refine ⟨⟨⟨0, hB_bd'.1.1, map_zero T⟩, ?_, hB_bd'.1.2.2.linear_image (T.restrictScalars ℝ)⟩,
      hB_bd'.2.image (ContinuousLinearMap.mk T hT_cont)⟩
    rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, hB_bd'.1.2.1.smul_mem hc hx, by simp [map_smul]⟩
  refine ⟨hTB_bd, ?_⟩
  let _ : IsBoundedDisk B := hB_bd.toIsBoundedDisk
  let _ : IsBoundedDisk (T '' B) := hTB_bd.toIsBoundedDisk
  have hsub : T.restrictScalars ℝ '' B ⊆ (1 : ℝ) • (T '' B) := by simp
  let f : DiskSpan B →L[ℝ] DiskSpan (T '' B) :=
    diskSpanMap (T.restrictScalars ℝ) zero_le_one hsub
  have hf_norm : ∀ x : DiskSpan B, ‖f x‖ = ‖x‖ := fun x ↦ by
    refine le_antisymm ?_ ?_
    · have hle : ‖f‖ ≤ 1 := norm_diskSpanMap_le (T.restrictScalars ℝ) zero_le_one hsub
      exact (f.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right hle (norm_nonneg x))
    · rw [DiskSpan.norm_def, DiskSpan.norm_def, coe_diskSpanMap, LinearMap.coe_restrictScalars]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlt : ‖f x‖ < gauge (T '' B) (T (x : E)) + ε := by
        rw [DiskSpan.norm_def, coe_diskSpanMap, LinearMap.coe_restrictScalars]; linarith
      obtain ⟨_, ⟨b, hbB, rfl⟩, hxb⟩ := DiskSpan.norm_lt_imp_mem_smul hlt
      dsimp only at hxb
      rw [coe_diskSpanMap, LinearMap.coe_restrictScalars] at hxb
      have hT_smul : (gauge (T '' B) (T (x : E)) + ε) • T b =
          T ((gauge (T '' B) (T (x : E)) + ε) • b) := by
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
          T.map_smul]
      rw [hT_smul] at hxb
      have hxeq : (gauge (T '' B) (T (x : E)) + ε) • b = (x : E) := hT_inj hxb
      exact DiskSpan.norm_le_of_mem_smul (add_nonneg (gauge_nonneg _) hε.le) ⟨b, hbB, hxeq⟩
  have hf_inj : Injective f := fun x y hxy ↦
    DiskSpan.ext (hT_inj (by
      have h := congrArg (fun z : DiskSpan (T '' B) ↦ (z : F)) hxy
      simpa [f, coe_diskSpanMap] using h))
  have hf_surj : Surjective f := by
    intro y
    have hy : (y : F) ∈ Submodule.map (T.restrictScalars ℝ) (Submodule.span ℝ B) := by
      rw [Submodule.map_span]; exact y.coe_mem
    obtain ⟨x, hx_span, hTx⟩ := hy
    refine ⟨DiskSpan.ofMem B hx_span, DiskSpan.ext ?_⟩
    simpa [f, coe_diskSpanMap, DiskSpan.coe_ofMem] using hTx
  let e : DiskSpan B ≃ₗᵢ[ℝ] DiskSpan (T '' B) :=
    { toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap ⟨hf_inj, hf_surj⟩
      norm_map' := hf_norm }
  have _ : CompleteSpace (DiskSpan B) := hB_ban.completeSpace
  exact ⟨e.toIsometryEquiv.completeSpace_iff.mp inferInstance⟩

private lemma not_barrelledSpace_weakSpace_of_not_finite {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hinf : ¬ Module.Finite 𝕜 E) :
    ¬ BarrelledSpace 𝕜 (WeakSpace 𝕜 E) := by
  intro hbar
  let I := {φ : StrongDual 𝕜 E // ‖φ‖ ≤ 1}
  let p : I → Seminorm 𝕜 (WeakSpace 𝕜 E) := fun φ ↦
    (φ.1.toLinearMap.comp (toWeakSpace 𝕜 E).symm.toLinearMap).toSeminorm
  have hp_cont : ∀ φ : I, Continuous (p φ) := fun φ ↦
    continuous_norm.comp (WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip φ.1)
  have hp_bdd : BddAbove (range p) := by
    rw [Seminorm.bddAbove_range_iff]
    intro x
    refine ⟨‖(toWeakSpace 𝕜 E).symm x‖, ?_⟩
    rintro _ ⟨φ, rfl⟩
    change ‖φ.1 ((toWeakSpace 𝕜 E).symm x)‖ ≤ ‖(toWeakSpace 𝕜 E).symm x‖
    calc ‖φ.1 ((toWeakSpace 𝕜 E).symm x)‖
        ≤ ‖φ.1‖ * ‖(toWeakSpace 𝕜 E).symm x‖ := φ.1.le_opNorm _
      _ ≤ 1 * ‖(toWeakSpace 𝕜 E).symm x‖ :=
        mul_le_mul_of_nonneg_right φ.2 (norm_nonneg _)
      _ = ‖(toWeakSpace 𝕜 E).symm x‖ := one_mul _
  let qsup : Seminorm 𝕜 (WeakSpace 𝕜 E) := ⨆ φ : I, p φ
  have hsup_cont : Continuous qsup := by
    change Continuous ⇑(⨆ φ : I, p φ)
    rw [Seminorm.coe_iSup_eq hp_bdd]
    exact Seminorm.continuous_iSup p hp_cont hp_bdd
  have hball_mem : qsup.ball 0 1 ∈ 𝓝 (0 : WeakSpace 𝕜 E) :=
    Seminorm.ball_mem_nhds hsup_cont one_pos
  let q : StrongDual 𝕜 E → Seminorm 𝕜 (WeakSpace 𝕜 E) :=
    LinearMap.toSeminormFamily (E := WeakSpace 𝕜 E) (topDualPairing 𝕜 E).flip
  have hw : WithSeminorms q := LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E).flip
  rw [hw.mem_nhds_iff] at hball_mem
  obtain ⟨s, r, hr, hsub⟩ := hball_mem
  let f : E →ₗ[𝕜] (s → 𝕜) :=
    { toFun := fun x φ ↦ φ.1 x
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hker : LinearMap.ker f ≠ ⊥ := fun hbot ↦
    hinf (Module.Finite.of_injective f (LinearMap.ker_eq_bot.mp hbot))
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let w : E := ((2 / ‖v‖ : ℝ) : 𝕜) • v
  have hw_norm : ‖w‖ = 2 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      div_mul_cancel₀ _ hv_pos.ne']
  have hw_ball : toWeakSpace 𝕜 E w ∈ (s.sup q).ball 0 r := by
    rw [Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun φ hφ ↦ ?_
    have hφv : φ v = 0 := congr_fun (LinearMap.mem_ker.mp hv_mem) ⟨φ, hφ⟩
    change ‖φ w‖ < r
    rw [show φ w = 0 by simp [w, map_smul, hφv], norm_zero]
    exact hr
  have hlt_one : qsup (toWeakSpace 𝕜 E w) < 1 := by
    simpa [Seminorm.mem_ball_zero] using hsub hw_ball
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector 𝕜 w (by rw [hw_norm]; norm_num)
  have hle_sup : p ⟨φ, hφ_norm.le⟩ (toWeakSpace 𝕜 E w) ≤ qsup (toWeakSpace 𝕜 E w) := by
    change p ⟨φ, hφ_norm.le⟩ (toWeakSpace 𝕜 E w) ≤ (⨆ ψ : I, p ψ) (toWeakSpace 𝕜 E w)
    rw [Seminorm.iSup_apply hp_bdd]
    exact le_ciSup ((Seminorm.bddAbove_range_iff.mp hp_bdd) (toWeakSpace 𝕜 E w)) ⟨φ, hφ_norm.le⟩
  have hval : p ⟨φ, hφ_norm.le⟩ (toWeakSpace 𝕜 E w) = 2 := by
    change ‖φ w‖ = 2
    rw [hφ_val, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg w), hw_norm]
  linarith

/-- Every infinite-dimensional Banach space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
equipped with its weak topology $\sigma(E, E')$ is Hausdorff, locally convex, strictly webbed,
locally complete, locally Baire, and quasi-locally Baire, yet neither barrelled nor a Baire
space. -/
theorem example3_weakSpace_of_infiniteDimensional_banach {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [CompleteSpace E] (hinf : ¬ Module.Finite 𝕜 E) :
    T2Space (WeakSpace 𝕜 E) ∧
      LocallyConvexSpace 𝕜 (WeakSpace 𝕜 E) ∧
      LocallyConvex.StrictlyWebbedSpace 𝕜 (WeakSpace 𝕜 E) ∧
      ¬ BarrelledSpace 𝕜 (WeakSpace 𝕜 E) ∧
      ¬ BaireSpace (WeakSpace 𝕜 E) ∧
      IsLocallyComplete 𝕜 (WeakSpace 𝕜 E) ∧
      IsLocallyBaire 𝕜 (WeakSpace 𝕜 E) ∧
      IsQuasiLocallyBaire 𝕜 (WeakSpace 𝕜 E) := by
  have ht2 : T2Space (WeakSpace 𝕜 E) := inferInstance
  have _ : LocallyConvexSpace ℝ (WeakSpace 𝕜 E) :=
    (LinearMap.weakBilin_withSeminorms (topDualPairing 𝕜 E).flip).toLocallyConvexSpace
  have hlc : LocallyConvexSpace 𝕜 (WeakSpace 𝕜 E) := LocallyConvexSpace.of_real
  have hsw : LocallyConvex.StrictlyWebbedSpace 𝕜 (WeakSpace 𝕜 E) := by
    have _ : LocallyConvex.StrictlyWebbedSpace 𝕜 E :=
      LocallyConvex.StrictlyWebbedSpace.of_normed_complete
    exact LocallyConvex.StrictlyWebbedSpace.of_continuous_surjective
      (toWeakSpaceCLM 𝕜 E).toLinearMap (toWeakSpaceCLM 𝕜 E).continuous
      (toWeakSpaceCLM_bijective (𝕜 := 𝕜) (E := E)).2
  have hnot_bar : ¬ BarrelledSpace 𝕜 (WeakSpace 𝕜 E) :=
    not_barrelledSpace_weakSpace_of_not_finite hinf
  have hnot_baire : ¬ BaireSpace (WeakSpace 𝕜 E) := fun hbaire ↦ by
    have _ : BaireSpace (WeakSpace 𝕜 E) := hbaire
    exact hnot_bar inferInstance
  have hloc_comp : IsLocallyComplete 𝕜 (WeakSpace 𝕜 E) := by
    rw [isLocallyComplete_iff]
    intro A hA
    let e := toWeakSpace 𝕜 E
    have hA_img : e '' (e.symm '' A) = A := e.toEquiv.image_symm_image A
    have hA₀ : IsVonNBounded 𝕜 (e.symm '' A) :=
      Bornology.isVonNBounded_iff_isVonNBounded_toWeakSpace.mpr (hA_img.symm ▸ hA)
    obtain ⟨B₀, hB₀, hsub₀⟩ :=
      (isLocallyComplete_iff.mp (normed_isLocallyComplete_iff_completeSpace.mpr inferInstance))
        (e.symm '' A) hA₀
    refine ⟨toWeakSpaceCLM 𝕜 E '' B₀, ?_, ?_⟩
    · exact isKBanachDisk_image_of_continuous_injective hB₀
        (toWeakSpaceCLM 𝕜 E).toLinearMap (toWeakSpaceCLM 𝕜 E).continuous
        (toWeakSpaceCLM_bijective (𝕜 := 𝕜) (E := E)).1
    · rw [← hA_img]
      exact image_mono hsub₀
  have hloc_baire : IsLocallyBaire 𝕜 (WeakSpace 𝕜 E) := hloc_comp.isLocallyBaire
  have hqlb : IsQuasiLocallyBaire 𝕜 (WeakSpace 𝕜 E) := hloc_baire.isQuasiLocallyBaire
  exact ⟨ht2, hlc, hsw, hnot_bar, hnot_baire, hloc_comp, hloc_baire, hqlb⟩

/-- Concrete instantiation of the weak-topology example on the infinite-dimensional Hilbert
sequence space $\ell^2(\mathbb{N}; \mathbb{K})$ for $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. -/
theorem example3_weakSpace_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    T2Space (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      LocallyConvexSpace 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      LocallyConvex.StrictlyWebbedSpace 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ BarrelledSpace 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      ¬ BaireSpace (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      IsLocallyComplete 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      IsLocallyBaire 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) ∧
      IsQuasiLocallyBaire 𝕜 (WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2)) :=
  example3_weakSpace_of_infiniteDimensional_banach (not_finite_lp_two 𝕜)

end Example3

end Papers.arxiv_2105_06358
