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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2105_06358.Defs

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Incomplete Normed Baire Spaces and Compatible Topologies (`arxiv-2105.06358`)

This module formalizes Example 2 from Section 3 of Thomas E. Gilsdorf, *Inductive limits of quasi
locally Baire spaces* (`arXiv:2105.06358`), together with the supporting Mackey duality results
and the existence of an incomplete normed Baire subspace of $\ell^2(\mathbb{K})$ for
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, using only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_06358.IsCompatibleTopology`,
  `Papers.arxiv_2105_06358.isVonNBounded_iff_of_isCompatibleTopology`,
  `Papers.arxiv_2105_06358.isKBanachDisk_iff_of_isCompatibleTopology`,
  `Papers.arxiv_2105_06358.isLocallyComplete_iff_of_isCompatibleTopology`:
  duality-compatible locally convex topologies and Mackey's invariance of bounded sets, Banach
  disks, and local completeness.
- `Papers.arxiv_2105_06358.IsCompatibleQuasiLocallyComplete`,
  `Papers.arxiv_2105_06358.isCompatibleQuasiLocallyComplete_iff_isLocallyComplete`:
  equivalence between quasi-local completeness with respect to compatible topologies and local
  completeness.
- `Papers.arxiv_2105_06358.isLocallyComplete_iff_completeSpace`,
  `Papers.arxiv_2105_06358.isLocallyBaire_of_baireSpace`:
  local completeness and local Baireness on normed spaces.
- `Papers.arxiv_2105_06358.exists_incomplete_baire_normedSpace`,
  `Papers.arxiv_2105_06358.example2_exists_incomplete_baire_space`:
  existence of an incomplete normed Baire subspace of $\ell^2(\mathbb{K})$ witnessing Example 2.
-/

public section

universe u

open Bornology Cardinal Filter Function Metric Set TopologicalSpace Topology
open scoped Cardinal ComplexOrder Pointwise

namespace Papers.arxiv_2105_06358

section CompatibleTopologies

private lemma locallyConvexSpace_real_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [LocallyConvexSpace 𝕜 E] : LocallyConvexSpace ℝ E :=
  (locallyConvexSpace_iff_exists_convex_subset ℝ E).mpr fun x U hU ↦
    let ⟨S, hS, hSc, hSU⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset 𝕜 E).mp inferInstance x U hU
    ⟨S, hS, convex_RCLike_iff_convex_real.mp hSc, hSU⟩

/-- A locally convex Hausdorff vector topology $\rho$ on a $\mathbb{K}$-vector space $(E, \tau)$ is
*compatible* with the duality $(E, E')$ if $\rho$ and $\tau$ admit the same continuous
$\mathbb{K}$-linear functionals. -/
def IsCompatibleTopology (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    [τ : TopologicalSpace E] (ρ : TopologicalSpace E) : Prop :=
  @IsTopologicalAddGroup E ρ _ ∧
  @ContinuousSMul 𝕜 E _ _ ρ ∧
  @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
  @T2Space E ρ ∧
  ∀ f : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 ρ _ f ↔ @Continuous E 𝕜 τ _ f

/-- Characterization of `IsCompatibleTopology`. -/
@[simp] theorem isCompatibleTopology_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E]
    {ρ : TopologicalSpace E} [τ : TopologicalSpace E] :
    IsCompatibleTopology 𝕜 E ρ ↔
      @IsTopologicalAddGroup E ρ _ ∧
      @ContinuousSMul 𝕜 E _ _ ρ ∧
      @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
      @T2Space E ρ ∧
      ∀ f : E →ₗ[𝕜] 𝕜, @Continuous E 𝕜 ρ _ f ↔ @Continuous E 𝕜 τ _ f :=
  Iff.rfl

/-- By Mackey's boundedness theorem, compatible locally convex topologies have the same von Neumann
bounded subsets. -/
theorem isVonNBounded_iff_of_isCompatibleTopology {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ : TopologicalSpace E} [τ : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace 𝕜 E]
    (hρ : IsCompatibleTopology 𝕜 E ρ) {A : Set E} :
    @IsVonNBounded 𝕜 E _ _ _ ρ A ↔ @IsVonNBounded 𝕜 E _ _ _ τ A := by
  obtain ⟨haddρ, hsmulρ, hlcρ, _, hdual⟩ := hρ
  have hlcτ_real : @LocallyConvexSpace ℝ E _ _ _ _ τ :=
    locallyConvexSpace_real_of_rclike (𝕜 := 𝕜)
  have hlcρ_real : @LocallyConvexSpace ℝ E _ _ _ _ ρ :=
    @locallyConvexSpace_real_of_rclike 𝕜 E _ _ _ _ _ ρ hlcρ
  rw [@Bornology.isVonNBounded_iff_forall_strongDual_isBounded 𝕜 E _ _ _ _ _ ρ
      haddρ hsmulρ hlcρ_real A,
    @Bornology.isVonNBounded_iff_forall_strongDual_isBounded 𝕜 E _ _ _ _ _ τ
      inferInstance inferInstance hlcτ_real A]
  constructor
  · intro h φ
    let f : E →ₗ[𝕜] 𝕜 := φ.toLinearMap
    have hcont : @Continuous E 𝕜 ρ _ f := (hdual f).mpr φ.continuous
    exact h (by let _ : TopologicalSpace E := ρ; exact ⟨f, hcont⟩)
  · intro h φ
    let f : E →ₗ[𝕜] 𝕜 := by
      let _ : TopologicalSpace E := ρ
      exact φ.toLinearMap
    have hcontρ : @Continuous E 𝕜 ρ _ f := by
      let _ : TopologicalSpace E := ρ
      exact φ.continuous
    exact h ⟨f, (hdual f).mp hcontρ⟩

/-- Compatible locally convex topologies have the same $\mathbb{K}$-Banach disks. -/
theorem isKBanachDisk_iff_of_isCompatibleTopology {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ : TopologicalSpace E} [τ : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace 𝕜 E]
    (hρ : IsCompatibleTopology 𝕜 E ρ) {B : Set E} :
    @IsKBanachDisk 𝕜 _ E _ _ _ ρ B ↔ @IsKBanachDisk 𝕜 _ E _ _ _ τ B := by
  refine ⟨fun hBρ ↦ ?_, fun hBτ ↦ ?_⟩
  · have hbdρ : @IsVonNBounded 𝕜 E _ _ _ ρ B :=
      ((@isBoundedKDisk_iff 𝕜 _ E _ _ _ ρ B).mp ((@isKBanachDisk_iff 𝕜 _ E _ _ _ ρ B).mp hBρ).1).2
    exact @isKBanachDisk_of_topology_change 𝕜 E _ _ _ _ _ ρ τ B hBρ
      ((isVonNBounded_iff_of_isCompatibleTopology hρ).mp hbdρ)
  · have hbdτ : @IsVonNBounded 𝕜 E _ _ _ τ B :=
      ((@isBoundedKDisk_iff 𝕜 _ E _ _ _ τ B).mp ((@isKBanachDisk_iff 𝕜 _ E _ _ _ τ B).mp hBτ).1).2
    exact @isKBanachDisk_of_topology_change 𝕜 E _ _ _ _ _ τ ρ B hBτ
      ((isVonNBounded_iff_of_isCompatibleTopology hρ).mpr hbdτ)

/-- Compatible locally convex topologies share the property of being locally complete. -/
theorem isLocallyComplete_iff_of_isCompatibleTopology {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ : TopologicalSpace E} [τ : TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace 𝕜 E]
    (hρ : IsCompatibleTopology 𝕜 E ρ) :
    @IsLocallyComplete 𝕜 E _ _ _ _ ρ ↔ @IsLocallyComplete 𝕜 E _ _ _ _ τ := by
  simp only [isLocallyComplete_iff]
  constructor
  · intro h A hA
    obtain ⟨B, hB, hAB⟩ := h A ((isVonNBounded_iff_of_isCompatibleTopology hρ).mpr hA)
    exact ⟨B, (isKBanachDisk_iff_of_isCompatibleTopology hρ).mp hB, hAB⟩
  · intro h A hA
    obtain ⟨B, hB, hAB⟩ := h A ((isVonNBounded_iff_of_isCompatibleTopology hρ).mp hA)
    exact ⟨B, (isKBanachDisk_iff_of_isCompatibleTopology hρ).mpr hB, hAB⟩

/-- A locally convex space $(E, \tau)$ is *quasi-locally complete with respect to compatible
topologies* if every $\tau$-bounded subset $A \subseteq E$ is contained in a $\rho$-Banach disk
for some compatible locally convex topology $\rho$ coarser than $\tau$. -/
def IsCompatibleQuasiLocallyComplete (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [τ : TopologicalSpace E] : Prop :=
  ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
    ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
      @IsCompatibleTopology 𝕜 E _ _ _ τ ρ ∧
      ∃ B : Set E, @IsKBanachDisk 𝕜 _ E _ _ _ ρ B ∧ A ⊆ B

/-- Characterization of `IsCompatibleQuasiLocallyComplete`. -/
@[simp] theorem isCompatibleQuasiLocallyComplete_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [τ : TopologicalSpace E] :
    IsCompatibleQuasiLocallyComplete 𝕜 E ↔
      ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
        ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
          @IsCompatibleTopology 𝕜 E _ _ _ τ ρ ∧
          ∃ B : Set E, @IsKBanachDisk 𝕜 _ E _ _ _ ρ B ∧ A ⊆ B :=
  Iff.rfl

/-- A Hausdorff locally convex space is quasi-locally complete with respect to compatible
topologies if and only if it is locally complete. -/
theorem isCompatibleQuasiLocallyComplete_iff_isLocallyComplete {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] [hadd : IsTopologicalAddGroup E] [hsmul : ContinuousSMul 𝕜 E]
    [hlc : LocallyConvexSpace 𝕜 E] [ht2 : T2Space E] :
    IsCompatibleQuasiLocallyComplete 𝕜 E ↔ IsLocallyComplete 𝕜 E := by
  rw [isCompatibleQuasiLocallyComplete_iff, isLocallyComplete_iff]
  constructor
  · intro h A hA
    obtain ⟨ρ, _, hρ, B, hB, hAB⟩ := h A hA
    exact ⟨B, (@isKBanachDisk_iff_of_isCompatibleTopology 𝕜 E _ _ _ _ _ ρ τ
      hadd hsmul hlc hρ B).mp hB, hAB⟩
  · intro h A hA
    refine ⟨τ, le_rfl, ⟨hadd, hsmul, hlc, ht2, fun _ ↦ Iff.rfl⟩, h A hA⟩

end CompatibleTopologies

section NormedSpaces

/-- A normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally complete if and only
if it is complete. -/
theorem isLocallyComplete_iff_completeSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] :
    IsLocallyComplete 𝕜 E ↔ CompleteSpace E := by
  rw [isLocallyComplete_iff]
  constructor
  · intro h
    refine convenientSpace_iff_completeSpace.mp ?_
    rw [convenientSpace_iff_forall_isVonNBounded_subset_isBanachDisk]
    intro S hS
    obtain ⟨B, hB, hSB⟩ := h S (isVonNBounded_rclike_iff_real.mpr hS)
    exact ⟨B, (isKBanachDisk_iff.mp hB).2, hSB⟩
  · intro hcomp A hA
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hA)
    let r : ℝ := max R 1
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hbd : IsBoundedKDisk 𝕜 (Metric.closedBall (0 : E) r) :=
      isBoundedKDisk_iff.mpr
        ⟨⟨Metric.mem_closedBall_self hr_pos.le, balanced_closedBall_zero, convex_closedBall 0 r⟩,
          NormedSpace.isVonNBounded_closedBall 𝕜 E r⟩
    have hcbd : IsClosedBoundedDisk (Metric.closedBall (0 : E) r) :=
      isClosedBoundedDisk_iff_isBoundedDisk.mpr ⟨hbd.toIsBoundedDisk, Metric.isClosed_closedBall⟩
    have hban : IsBanachDisk (Metric.closedBall (0 : E) r) :=
      CompleteSpace.convenientSpace.isBanachDisk_of_isClosedBoundedDisk hcbd
    refine ⟨Metric.closedBall (0 : E) r, isKBanachDisk_iff.mpr ⟨hbd, hban⟩, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x hx).trans (le_max_left R 1)

/-- Every Baire normed space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally Baire. -/
theorem isLocallyBaire_of_baireSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E]
    [BaireSpace E] : IsLocallyBaire 𝕜 E := by
  rw [isLocallyBaire_iff]
  intro A hA
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp hA)
  let r : ℝ := max R 1
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let B : Set E := Metric.closedBall (0 : E) r
  have hbd : IsBoundedKDisk 𝕜 B :=
    isBoundedKDisk_iff.mpr
      ⟨⟨Metric.mem_closedBall_self hr_pos.le, balanced_closedBall_zero, convex_closedBall 0 r⟩,
        NormedSpace.isVonNBounded_closedBall 𝕜 E r⟩
  refine ⟨B, isBaireDisk_iff.mpr ⟨hbd, ?_⟩, fun x hx ↦ ?_⟩
  · let _ : IsBoundedDisk B := hbd.toIsBoundedDisk
    have hspan : Submodule.span ℝ B = ⊤ :=
      ((absorbent_nhds_zero (Metric.closedBall_mem_nhds (0 : E) hr_pos)).mono
        Submodule.subset_span).submodule_eq_top
    have hnorm : ∀ x : DiskSpan B, ‖x‖ = ‖(x : E)‖ / r := fun x ↦ by
      rw [DiskSpan.norm_def, gauge_closedBall hr_pos.le]
    let e : E ≃ₜ DiskSpan B :=
      { toFun := fun y ↦ DiskSpan.ofMem B (by simp [hspan])
        invFun := fun x ↦ (x : E)
        left_inv := fun y ↦ DiskSpan.coe_ofMem B _
        right_inv := fun x ↦ DiskSpan.ext (DiskSpan.coe_ofMem B _)
        continuous_toFun := by
          rw [Metric.continuous_iff]
          intro y ε hε
          refine ⟨ε * r, mul_pos hε hr_pos, fun z hz ↦ ?_⟩
          rw [dist_eq_norm, hnorm, DiskSpan.coe_sub, DiskSpan.coe_ofMem, DiskSpan.coe_ofMem,
            div_lt_iff₀ hr_pos]
          simpa [dist_eq_norm] using hz
        continuous_invFun := by
          rw [Metric.continuous_iff]
          intro x ε hε
          refine ⟨ε / r, div_pos hε hr_pos, fun y hy ↦ ?_⟩
          rw [dist_eq_norm, hnorm, DiskSpan.coe_sub, div_lt_div_iff_of_pos_right hr_pos] at hy
          simpa [dist_eq_norm] using hy }
    exact e.baireSpace
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR x hx).trans (le_max_left R 1)

end NormedSpaces

section IncompleteBaireConstruction

private abbrev LpTwo (𝕜 : Type*) [RCLike 𝕜] := lp (fun _ : ℕ ↦ 𝕜) 2

private lemma separableSpace_rclike (𝕜 : Type*) [RCLike 𝕜] : SeparableSpace 𝕜 := by
  let f : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hf_cont : Continuous f :=
    (RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hf_surj : Surjective f := fun c ↦
    ⟨(RCLike.re c, RCLike.im c), RCLike.re_add_im c⟩
  exact hf_surj.denseRange.separableSpace hf_cont

private lemma separableSpace_lpTwo (𝕜 : Type*) [RCLike 𝕜] : SeparableSpace (LpTwo 𝕜) := by
  have _ : SeparableSpace 𝕜 := separableSpace_rclike 𝕜
  exact lp.separableSpace (p := 2) (by simp)

private lemma exists_mem_ball_iInter_not_mem_submodule {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {x₀ : X} {ε : ℝ} (hε : 0 < ε)
    {V : ℕ → Set X} (hV_open : ∀ n, IsOpen (V n)) (hV_dense : ∀ n, Dense (V n))
    {N : Submodule 𝕜 X} (hN : N < ⊤) :
    ∃ y : X, y ∈ Metric.ball x₀ (2 * ε) ∧ (∀ n, y ∈ V n) ∧ y ∉ N := by
  by_contra h
  push Not at h
  have hball_sub : Metric.ball (0 : X) ε ⊆ (N : Set X) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    let W : ℕ → Set X := fun n ↦ V n ∩ (fun x ↦ x + v) ⁻¹' V n
    have hW_open : ∀ n, IsOpen (W n) := fun n ↦
      (hV_open n).inter ((hV_open n).preimage (continuous_id.add continuous_const))
    have hW_dense : ∀ n, Dense (W n) := fun n ↦ by
      have hshift : Dense ((fun x : X ↦ x + v) ⁻¹' V n) :=
        (hV_dense n).preimage (Homeomorph.addRight v).isOpenMap
      exact (hV_dense n).inter_of_isOpen_left hshift (hV_open n)
    have hInter_dense : Dense (⋂ n, W n) := dense_iInter_of_isOpen hW_open hW_dense
    obtain ⟨g₁, hg₁_ball, hg₁_inter⟩ :=
      hInter_dense.inter_open_nonempty (Metric.ball x₀ ε) Metric.isOpen_ball
        ⟨x₀, Metric.mem_ball_self hε⟩
    have hg₁_V : ∀ n, g₁ ∈ V n := fun n ↦ (mem_iInter.mp hg₁_inter n).1
    have hg₂_V : ∀ n, g₁ + v ∈ V n := fun n ↦ (mem_iInter.mp hg₁_inter n).2
    have hg₁_ball2 : g₁ ∈ Metric.ball x₀ (2 * ε) :=
      Metric.ball_subset_ball (by linarith) hg₁_ball
    have hg₂_ball2 : g₁ + v ∈ Metric.ball x₀ (2 * ε) := by
      rw [Metric.mem_ball] at hg₁_ball ⊢
      calc dist (g₁ + v) x₀ ≤ dist (g₁ + v) g₁ + dist g₁ x₀ := dist_triangle _ _ _
        _ = ‖v‖ + dist g₁ x₀ := by simp [dist_eq_norm]
        _ < ε + ε := add_lt_add hv hg₁_ball
        _ = 2 * ε := by ring
    have hg₁_mem : g₁ ∈ N := h g₁ hg₁_ball2 hg₁_V
    have hg₂_mem : g₁ + v ∈ N := h (g₁ + v) hg₂_ball2 hg₂_V
    have hv_eq : v = (g₁ + v) - g₁ := by abel
    rw [hv_eq]
    exact N.sub_mem hg₂_mem hg₁_mem
  have htop : N = ⊤ := by
    rw [eq_top_iff]
    intro w _
    let r : ℝ := (‖w‖ + 1) / (ε / 2)
    have hr_pos : 0 < r := div_pos (by positivity) (half_pos hε)
    have hr_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast hr_pos.ne'
    have hscaled_mem : (r : 𝕜)⁻¹ • w ∈ Metric.ball (0 : X) ε := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hr_pos, inv_mul_eq_div]
      have hdiv : ‖w‖ / r = (ε / 2) * (‖w‖ / (‖w‖ + 1)) := by
        dsimp only [r]
        field_simp [hε.ne', (show (0 : ℝ) < ‖w‖ + 1 by positivity).ne']
      rw [hdiv]
      have hlt1 : ‖w‖ / (‖w‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      nlinarith
    have hw_eq : w = (r : 𝕜) • ((r : 𝕜)⁻¹ • w) := by
      rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
    rw [hw_eq]
    exact N.smul_mem (r : 𝕜) (hball_sub hscaled_mem)
  exact hN.ne htop

private noncomputable def geomSeq {𝕜 : Type*} [RCLike 𝕜]
    (r : Set.Ioo (0 : ℝ) (1 / 2)) : LpTwo 𝕜 :=
  ⟨fun n ↦ ((r : ℝ) : 𝕜) ^ n, by
    change Memℓp (fun n : ℕ ↦ ((r : ℝ) : 𝕜) ^ n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hterm : ∀ n : ℕ, ‖((r : ℝ) : 𝕜) ^ n‖ ^ (2 : ENNReal).toReal = ((r : ℝ) ^ 2) ^ n := by
      intro n
      have h2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
      rw [h2, Real.rpow_natCast, norm_pow, RCLike.norm_ofReal, abs_of_pos r.2.1,
        ← pow_mul, mul_comm, pow_mul]
    simp_rw [hterm]
    have hr2_lt : (r : ℝ) ^ 2 < 1 := by
      have h1 : (r : ℝ) < 1 := r.2.2.trans (by norm_num)
      nlinarith [r.2.1]
    exact summable_geometric_of_lt_one (sq_nonneg _) hr2_lt⟩

private lemma geomSeq_apply {𝕜 : Type*} [RCLike 𝕜]
    (r : Set.Ioo (0 : ℝ) (1 / 2)) (n : ℕ) :
    geomSeq (𝕜 := 𝕜) r n = ((r : ℝ) : 𝕜) ^ n := rfl

private lemma tendsto_finset_sum_zero {ι 𝕜 : Type*} [RCLike 𝕜] (s : Finset ι)
    (f : ι → ℕ → 𝕜) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : Tendsto (f a) atTop (𝓝 0) := hf a (Finset.mem_insert_self a s)
    have hs' : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha, add_zero] using ha'.add hs'

private lemma linearIndependent_geomSeq (𝕜 : Type*) [RCLike 𝕜] :
    LinearIndependent 𝕜 (geomSeq (𝕜 := 𝕜)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc
  by_contra hne
  push Not at hne
  let t : Finset (Set.Ioo (0 : ℝ) (1 / 2)) := s.filter (fun r ↦ c r ≠ 0)
  have ht_nonempty : t.Nonempty := by
    obtain ⟨r, hr, hcr⟩ := hne
    exact ⟨r, Finset.mem_filter.mpr ⟨hr, hcr⟩⟩
  have ht_sum : ∑ r ∈ t, c r • geomSeq (𝕜 := 𝕜) r = 0 := by
    calc ∑ r ∈ t, c r • geomSeq (𝕜 := 𝕜) r
        = ∑ r ∈ s, c r • geomSeq (𝕜 := 𝕜) r := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hrt ↦ ?_
            have hcr : c r = 0 := by
              by_contra h
              exact hrt (Finset.mem_filter.mpr ⟨hr, h⟩)
            simp [hcr]
      _ = 0 := hc
  let r₀ : Set.Ioo (0 : ℝ) (1 / 2) := t.max' ht_nonempty
  have hr₀_mem : r₀ ∈ t := Finset.max'_mem t ht_nonempty
  have hc₀_ne : c r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hzero_n : ∀ n : ℕ,
      c r₀ + ∑ r ∈ t.erase r₀, c r * ((((r : ℝ) / (r₀ : ℝ) : ℝ) : 𝕜) ^ n) = 0 := by
    intro n
    have hcoord : ∑ r ∈ t, c r * ((r : ℝ) : 𝕜) ^ n = 0 := by
      have h0 : (∑ r ∈ t, c r • geomSeq (𝕜 := 𝕜) r) n = 0 :=
        congrArg (fun f : LpTwo 𝕜 ↦ f n) ht_sum
      simp only [lp.coeFn_sum, lp.coeFn_smul] at h0
      change (∑ r ∈ t, c r • fun k ↦ geomSeq (𝕜 := 𝕜) r k) n = 0 at h0
      simpa [Finset.sum_apply, geomSeq_apply, smul_eq_mul] using h0
    have hsplit : c r₀ * ((r₀ : ℝ) : 𝕜) ^ n +
        ∑ r ∈ t.erase r₀, c r * ((r : ℝ) : 𝕜) ^ n = 0 := by
      rwa [Finset.add_sum_erase t (fun r ↦ c r * ((r : ℝ) : 𝕜) ^ n) hr₀_mem]
    have hr₀_pow_ne : ((r₀ : ℝ) : 𝕜) ^ n ≠ 0 :=
      pow_ne_zero n (by exact_mod_cast r₀.2.1.ne')
    have hdiv := congrArg (fun z : 𝕜 ↦ z / ((r₀ : ℝ) : 𝕜) ^ n) hsplit
    rw [zero_div, add_div, mul_div_cancel_right₀ _ hr₀_pow_ne, Finset.sum_div] at hdiv
    rw [← hdiv]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_assoc, ← div_pow, ← RCLike.ofReal_div]
  have htend_sum : Tendsto
      (fun n : ℕ ↦ ∑ r ∈ t.erase r₀, c r * ((((r : ℝ) / (r₀ : ℝ) : ℝ) : 𝕜) ^ n))
      atTop (𝓝 0) := by
    refine tendsto_finset_sum_zero (t.erase r₀) _ fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < (r₀ : ℝ) :=
      lt_of_le_of_ne (t.le_max' r (Finset.mem_of_mem_erase hr))
        (Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hr))
    have hratio_nonneg : 0 ≤ (r : ℝ) / (r₀ : ℝ) := div_nonneg r.2.1.le r₀.2.1.le
    have hratio_lt : (r : ℝ) / (r₀ : ℝ) < 1 := (div_lt_one r₀.2.1).mpr hr_lt
    have hreal : Tendsto (fun n : ℕ ↦ ((r : ℝ) / (r₀ : ℝ)) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt
    have hcoe : Tendsto (fun n : ℕ ↦ ((((r : ℝ) / (r₀ : ℝ) : ℝ) : 𝕜) ^ n)) atTop (𝓝 0) := by
      have hcomp := (RCLike.continuous_ofReal (K := 𝕜)).continuousAt.tendsto.comp hreal
      simpa [Function.comp_def, RCLike.ofReal_pow] using hcomp
    simpa [mul_zero] using hcoe.const_mul (c r)
  have htend_c₀ : Tendsto
      (fun n : ℕ ↦ c r₀ + ∑ r ∈ t.erase r₀, c r * ((((r : ℝ) / (r₀ : ℝ) : ℝ) : 𝕜) ^ n))
      atTop (𝓝 (c r₀)) := by
    simpa [add_zero] using htend_sum.const_add (c r₀)
  have htend_zero : Tendsto
      (fun n : ℕ ↦ c r₀ + ∑ r ∈ t.erase r₀, c r * ((((r : ℝ) / (r₀ : ℝ) : ℝ) : 𝕜) ^ n))
      atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ (hzero_n n).symm
  exact hc₀_ne (tendsto_nhds_unique htend_c₀ htend_zero)

private lemma span_lt_top_of_card_lt_continuum {𝕜 : Type u} [RCLike 𝕜]
    {S : Set (LpTwo 𝕜)} (hS : #S < Cardinal.continuum.{u}) :
    Submodule.span 𝕜 S < ⊤ := by
  refine lt_of_le_of_ne le_top fun htop ↦ ?_
  have hrank_ge : Cardinal.continuum.{u} ≤ Module.rank 𝕜 (LpTwo 𝕜) := by
    have hli := (linearIndependent_geomSeq 𝕜).cardinal_lift_le_rank
    rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1 / 2), Cardinal.lift_continuum,
      Cardinal.lift_id'] at hli
    exact hli
  have hrank_le : Module.rank 𝕜 (LpTwo 𝕜) ≤ #S := by
    have htop_rank : Module.rank 𝕜 (LpTwo 𝕜) = Module.rank 𝕜 (Submodule.span 𝕜 S) := by
      rw [htop, rank_top]
    rw [htop_rank]
    exact rank_span_le S
  exact (hrank_ge.trans hrank_le).not_gt hS

private abbrev BallIdx : Type := ℕ × {q : ℚ // 0 < q}

private def openOf {X : Type*} [PseudoMetricSpace X] (D : ℕ → X) (A : Set BallIdx) : Set X :=
  ⋃ p ∈ A, Metric.ball (D p.1) (p.2 : ℝ)

private lemma isOpen_openOf {X : Type*} [PseudoMetricSpace X] (D : ℕ → X) (A : Set BallIdx) :
    IsOpen (openOf D A) :=
  isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

private lemma exists_basic_ball_subset {X : Type*} [PseudoMetricSpace X]
    {D : ℕ → X} (hD : DenseRange D) {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ p : BallIdx, x ∈ Metric.ball (D p.1) (p.2 : ℝ) ∧
      Metric.ball (D p.1) (2 * (p.2 : ℝ)) ⊆ U := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < r / 3)
  have hq_rat : (0 : ℚ) < q := by exact_mod_cast hq_pos
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp hD x (q : ℝ) hq_pos
  refine ⟨(i, ⟨q, hq_rat⟩), hi, fun y hy ↦ hr_sub ?_⟩
  rw [Metric.mem_ball] at hy ⊢
  calc dist y x ≤ dist y (D i) + dist (D i) x := dist_triangle _ _ _
    _ = dist y (D i) + dist x (D i) := by rw [dist_comm (D i) x]
    _ < 2 * (q : ℝ) + (q : ℝ) := add_lt_add hy hi
    _ < r := by linarith

private lemma openOf_eq_of_isOpen {X : Type*} [PseudoMetricSpace X]
    {D : ℕ → X} (hD : DenseRange D) {U : Set X} (hU : IsOpen U) :
    openOf D {p : BallIdx | Metric.ball (D p.1) (p.2 : ℝ) ⊆ U} = U := by
  refine Subset.antisymm (iUnion₂_subset fun _ hp ↦ hp) fun x hx ↦ ?_
  obtain ⟨p, hxp, hp2⟩ := exists_basic_ball_subset hD hU hx
  have hp_sub : Metric.ball (D p.1) (p.2 : ℝ) ⊆ U :=
    (Metric.ball_subset_ball (by
      have hp_pos : (0 : ℝ) < (p.2 : ℝ) := by exact_mod_cast p.2.2
      linarith)).trans hp2
  exact mem_biUnion hp_sub hxp

private lemma openOf_univ_eq_univ {X : Type*} [PseudoMetricSpace X]
    {D : ℕ → X} (hD : DenseRange D) :
    openOf D Set.univ = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun x _ ↦ ?_
  obtain ⟨p, hxp, _⟩ := exists_basic_ball_subset hD isOpen_univ (mem_univ x)
  exact mem_biUnion (mem_univ p) hxp

private structure DenseGDeltaParam {X : Type*} [PseudoMetricSpace X] (D : ℕ → X) : Type where
  ball : BallIdx
  sets : ℕ → Set BallIdx
  dense : ∀ n, Dense (openOf D (sets n))

private lemma mk_denseGDeltaParam_le {X : Type*} [PseudoMetricSpace X] (D : ℕ → X) :
    #(DenseGDeltaParam D) ≤ Cardinal.continuum.{0} := by
  have hinj : Injective (fun p : DenseGDeltaParam D ↦ (p.ball, p.sets)) := by
    intro p q hpq
    cases p; cases q
    simp only [Prod.mk.injEq] at hpq
    rcases hpq with ⟨rfl, rfl⟩
    rfl
  calc #(DenseGDeltaParam D)
      ≤ #(BallIdx × (ℕ → Set BallIdx)) := Cardinal.mk_le_of_injective hinj
    _ = #BallIdx * #(Set BallIdx) ^ #ℕ := by
        rw [Cardinal.mk_prod, Cardinal.mk_pi, Cardinal.prod_const]
        simp only [Cardinal.lift_id]
    _ ≤ ℵ₀ * (2 ^ ℵ₀) ^ ℵ₀ := by
        have hidx : #BallIdx ≤ ℵ₀ := Cardinal.mk_le_aleph0
        have hset : #(Set BallIdx) ≤ 2 ^ ℵ₀ := by
          rw [Cardinal.mk_set]
          exact Cardinal.power_le_power_left (by norm_num) hidx
        rw [Cardinal.mk_nat]
        exact mul_le_mul' hidx (Cardinal.power_le_power_right hset)
    _ = Cardinal.continuum.{0} := by
        rw [← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0, Cardinal.two_power_aleph0,
          Cardinal.aleph0_mul_continuum]

private lemma exists_incomplete_baire_submodule (𝕜 : Type u) [RCLike 𝕜] :
    ∃ E : Submodule 𝕜 (LpTwo 𝕜), BaireSpace E ∧ ¬ CompleteSpace E := by
  classical
  have _ : SeparableSpace (LpTwo 𝕜) := separableSpace_lpTwo 𝕜
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (LpTwo 𝕜)
  let P := DenseGDeltaParam D
  obtain ⟨hlin, hwf, hord⟩ := Cardinal.exists_ord_eq_type_lt P
  let _ : LinearOrder P := hlin
  have _ : WellFoundedLT P := hwf
  have hP_le : #P ≤ Cardinal.continuum.{0} := mk_denseGDeltaParam_le D
  let z₀ : LpTwo 𝕜 := lp.single 2 0 (1 : 𝕜)
  have hz₀_ne : z₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f : LpTwo 𝕜 ↦ f 0) h0
    simp [z₀] at h1
  have hstep : ∀ (p : P) (f : ∀ q : P, q < p → LpTwo 𝕜),
      ∃ y : LpTwo 𝕜,
        y ∈ Metric.ball (D p.ball.1) (2 * (p.ball.2 : ℝ)) ∧
        (∀ n, y ∈ openOf D (p.sets n)) ∧
        y ∉ Submodule.span 𝕜
          (insert z₀ (Set.range (fun q : Set.Iio p ↦ f q.1 q.2))) := by
    intro p f
    let S : Set (LpTwo 𝕜) := insert z₀ (Set.range (fun q : Set.Iio p ↦ f q.1 q.2))
    have hS_lt : #S < Cardinal.continuum.{u} := by
      have hIio_lt : #(Set.Iio p) < Cardinal.continuum.{0} :=
        (Cardinal.mk_Iio_lt p hord).trans_le hP_le
      have hplus_lt : #(Set.Iio p) + 1 < Cardinal.continuum.{0} :=
        Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum hIio_lt
          (one_lt_aleph0.trans_le Cardinal.aleph0_le_continuum)
      have hrange : #(Set.range (fun q : Set.Iio p ↦ f q.1 q.2)) ≤
          Cardinal.lift.{u, 0} #(Set.Iio p) := by
        simpa [Cardinal.lift_id'] using
          Cardinal.mk_range_le_lift (f := fun q : Set.Iio p ↦ f q.1 q.2)
      have hS_le : #S ≤ Cardinal.lift.{u, 0} (#(Set.Iio p) + 1) := by
        calc #S ≤ #(Set.range (fun q : Set.Iio p ↦ f q.1 q.2)) + 1 :=
              Cardinal.mk_insert_le
          _ ≤ Cardinal.lift.{u, 0} #(Set.Iio p) + 1 := add_le_add hrange le_rfl
          _ = Cardinal.lift.{u, 0} (#(Set.Iio p) + 1) := by simp
      refine hS_le.trans_lt ?_
      rw [← Cardinal.lift_continuum.{u, 0}]
      exact Cardinal.lift_lt.mpr hplus_lt
    have hspan_lt : Submodule.span 𝕜 S < ⊤ := span_lt_top_of_card_lt_continuum hS_lt
    have hq_pos : (0 : ℝ) < (p.ball.2 : ℝ) := by exact_mod_cast p.ball.2.2
    exact exists_mem_ball_iInter_not_mem_submodule hq_pos
      (fun n ↦ isOpen_openOf D (p.sets n)) p.dense hspan_lt
  let x : P → LpTwo 𝕜 :=
    WellFoundedLT.fix fun p f ↦ Classical.choose (hstep p f)
  have hx_spec : ∀ p : P,
      x p ∈ Metric.ball (D p.ball.1) (2 * (p.ball.2 : ℝ)) ∧
      (∀ n, x p ∈ openOf D (p.sets n)) ∧
      x p ∉ Submodule.span 𝕜
        (insert z₀ (Set.range (fun q : Set.Iio p ↦ x q.1))) := by
    intro p
    have hfix : x p = Classical.choose (hstep p fun q _ ↦ x q) :=
      WellFoundedLT.fix_eq _ p
    rw [hfix]
    exact Classical.choose_spec (hstep p fun q _ ↦ x q)
  let E : Submodule 𝕜 (LpTwo 𝕜) := Submodule.span 𝕜 (Set.range x)
  have hz₀_not_mem : z₀ ∉ E := by
    intro hz₀_mem
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz₀_mem
    have hsupp_ne : c.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hc0 : c = 0 := Finsupp.support_eq_empty.mp hempty
      rw [hc0, Finsupp.sum_zero_index] at hc
      exact hz₀_ne hc.symm
    let p₀ : P := c.support.max' hsupp_ne
    have hp₀_mem : p₀ ∈ c.support := Finset.max'_mem c.support hsupp_ne
    have hcp₀_ne : c p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀_mem
    have hsplit : c p₀ • x p₀ + ∑ q ∈ c.support.erase p₀, c q • x q = z₀ := by
      rw [Finset.add_sum_erase c.support (fun q ↦ c q • x q) hp₀_mem]
      simpa [Finsupp.sum] using hc
    have hxp₀_eq : x p₀ = (c p₀)⁻¹ • (z₀ - ∑ q ∈ c.support.erase p₀, c q • x q) := by
      have hsub : c p₀ • x p₀ = z₀ - ∑ q ∈ c.support.erase p₀, c q • x q :=
        eq_sub_of_add_eq hsplit
      rw [← hsub, smul_smul, inv_mul_cancel₀ hcp₀_ne, one_smul]
    let M : Submodule 𝕜 (LpTwo 𝕜) :=
      Submodule.span 𝕜 (insert z₀ (Set.range (fun q : Set.Iio p₀ ↦ x q.1)))
    have hxp₀_mem : x p₀ ∈ M := by
      rw [hxp₀_eq]
      refine M.smul_mem _ (M.sub_mem (Submodule.subset_span (mem_insert _ _)) ?_)
      refine M.sum_mem fun q hq ↦ M.smul_mem _ ?_
      have hq_lt : q < p₀ := lt_of_le_of_ne
        (c.support.le_max' q (Finset.mem_of_mem_erase hq)) (Finset.ne_of_mem_erase hq)
      exact Submodule.subset_span (mem_insert_of_mem _ ⟨⟨q, hq_lt⟩, rfl⟩)
    exact (hx_spec p₀).2.2 hxp₀_mem
  have hE_dense : Dense (E : Set (LpTwo 𝕜)) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨u, hu⟩
    obtain ⟨b, _, hb_sub⟩ := exists_basic_ball_subset hD hU hu
    have huniv_dense : ∀ _ : ℕ, Dense (openOf D Set.univ) := fun _ ↦ by
      rw [openOf_univ_eq_univ hD]; exact dense_univ
    let p : P := ⟨b, fun _ ↦ Set.univ, huniv_dense⟩
    exact ⟨x p, hb_sub (hx_spec p).1, Submodule.subset_span ⟨p, rfl⟩⟩
  have hE_not_complete : ¬ CompleteSpace E := by
    intro hcomp
    have hclosed : IsClosed (E : Set (LpTwo 𝕜)) :=
      (completeSpace_coe_iff_isComplete.mp hcomp).isClosed
    have huniv : (E : Set (LpTwo 𝕜)) = Set.univ := by
      rw [← hclosed.closure_eq, hE_dense.closure_eq]
    have : z₀ ∈ (E : Set (LpTwo 𝕜)) := huniv.symm ▸ mem_univ z₀
    exact hz₀_not_mem this
  have hE_baire : BaireSpace E := by
    refine ⟨fun f hf_open hf_dense ↦ ?_⟩
    rw [dense_iff_inter_open]
    intro W hW ⟨w, hw⟩
    obtain ⟨W_X, hWX_open, hWX_eq⟩ := isOpen_induced_iff.mp hW
    have hV_ex : ∀ n, ∃ V : Set (LpTwo 𝕜), IsOpen V ∧ ((↑) : E → LpTwo 𝕜) ⁻¹' V = f n :=
      fun n ↦ isOpen_induced_iff.mp (hf_open n)
    choose V hV_open hV_eq using hV_ex
    have hV_dense : ∀ n, Dense (V n) := by
      intro n
      rw [dense_iff_inter_open]
      intro O hO hO_ne
      obtain ⟨y, hyO, hyE⟩ := hE_dense.inter_open_nonempty O hO hO_ne
      have hpre_open : IsOpen (((↑) : E → LpTwo 𝕜) ⁻¹' O) :=
        hO.preimage continuous_subtype_val
      have hpre_ne : (((↑) : E → LpTwo 𝕜) ⁻¹' O).Nonempty := ⟨⟨y, hyE⟩, hyO⟩
      obtain ⟨e, heO, hef⟩ := (hf_dense n).inter_open_nonempty _ hpre_open hpre_ne
      rw [← hV_eq n] at hef
      exact ⟨(e : LpTwo 𝕜), heO, hef⟩
    let A : ℕ → Set BallIdx := fun n ↦ {q : BallIdx | Metric.ball (D q.1) (q.2 : ℝ) ⊆ V n}
    have hA_eq : ∀ n, openOf D (A n) = V n := fun n ↦ openOf_eq_of_isOpen hD (hV_open n)
    have hA_dense : ∀ n, Dense (openOf D (A n)) := fun n ↦ (hA_eq n).symm ▸ hV_dense n
    have hw_WX : (w : LpTwo 𝕜) ∈ W_X := by rwa [← hWX_eq] at hw
    obtain ⟨b, _, hb_sub⟩ := exists_basic_ball_subset hD hWX_open hw_WX
    let p : P := ⟨b, A, hA_dense⟩
    have hxp_E : x p ∈ E := Submodule.subset_span ⟨p, rfl⟩
    refine ⟨⟨x p, hxp_E⟩, ?_, ?_⟩
    · rw [← hWX_eq]; exact hb_sub (hx_spec p).1
    · rw [mem_iInter]
      intro n
      rw [← hV_eq n]
      exact (hA_eq n) ▸ (hx_spec p).2.1 n
  exact ⟨E, hE_baire, hE_not_complete⟩

/-- Existence of an incomplete normed Baire subspace of $\ell^2(\mathbb{K})$ for
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. This space is locally Baire (hence quasi-locally
Baire), not locally complete, admits no compatible locally complete topology, and is not
quasi-locally complete with respect to compatible topologies. -/
theorem exists_incomplete_baire_normedSpace (𝕜 : Type*) [RCLike 𝕜] :
    ∃ E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
      BaireSpace E ∧
      ¬ CompleteSpace E ∧
      IsLocallyBaire 𝕜 E ∧
      IsQuasiLocallyBaire 𝕜 E ∧
      ¬ IsLocallyComplete 𝕜 E ∧
      (∀ ρ : TopologicalSpace E,
        @IsCompatibleTopology 𝕜 E _ _ _ UniformSpace.toTopologicalSpace ρ →
        ¬ @IsLocallyComplete 𝕜 E _ _ _ _ ρ) ∧
      ¬ IsCompatibleQuasiLocallyComplete 𝕜 E := by
  obtain ⟨E, hBaire, hNotComp⟩ := exists_incomplete_baire_submodule 𝕜
  have hadd : IsTopologicalAddGroup E := inferInstance
  have hsmul : ContinuousSMul 𝕜 E := inferInstance
  have hlc : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
  have hLocBaire : IsLocallyBaire 𝕜 E := isLocallyBaire_of_baireSpace
  have hQuasiBaire : IsQuasiLocallyBaire 𝕜 E := hLocBaire.isQuasiLocallyBaire
  have hNotLocComp : ¬ IsLocallyComplete 𝕜 E := by
    rwa [isLocallyComplete_iff_completeSpace]
  have hNoCompatLocComp :
      ∀ ρ : TopologicalSpace E,
        @IsCompatibleTopology 𝕜 E _ _ _ UniformSpace.toTopologicalSpace ρ →
        ¬ @IsLocallyComplete 𝕜 E _ _ _ _ ρ := fun ρ hρ hρ_lc ↦
    hNotLocComp ((@isLocallyComplete_iff_of_isCompatibleTopology 𝕜 E _ _ _ _ _ ρ
      UniformSpace.toTopologicalSpace hadd hsmul hlc hρ).mp hρ_lc)
  have hNotCompatQuasi : ¬ IsCompatibleQuasiLocallyComplete 𝕜 E := by
    rwa [isCompatibleQuasiLocallyComplete_iff_isLocallyComplete]
  exact ⟨E, hBaire, hNotComp, hLocBaire, hQuasiBaire, hNotLocComp, hNoCompatLocComp,
    hNotCompatQuasi⟩

/-- **Example 2**: over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, there exists a normed
subspace $E \subseteq \ell^2(\mathbb{K})$ that is Baire and incomplete, hence locally Baire and
quasi-locally Baire, yet not locally complete, admitting no compatible locally complete topology,
and not quasi-locally complete with respect to compatible topologies. -/
theorem example2_exists_incomplete_baire_space (𝕜 : Type*) [RCLike 𝕜] :
    ∃ E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 2),
      BaireSpace E ∧
      ¬ CompleteSpace E ∧
      IsLocallyBaire 𝕜 E ∧
      IsQuasiLocallyBaire 𝕜 E ∧
      ¬ IsLocallyComplete 𝕜 E ∧
      (∀ ρ : TopologicalSpace E,
        @IsCompatibleTopology 𝕜 E _ _ _ UniformSpace.toTopologicalSpace ρ →
        ¬ @IsLocallyComplete 𝕜 E _ _ _ _ ρ) ∧
      ¬ IsCompatibleQuasiLocallyComplete 𝕜 E :=
  exists_incomplete_baire_normedSpace 𝕜

end IncompleteBaireConstruction

end Papers.arxiv_2105_06358
