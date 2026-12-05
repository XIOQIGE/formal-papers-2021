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

public import PaperLib.Analysis.LocallyConvex.BanachDisk
public import PaperLib.Analysis.LocallyConvex.OpenMapping.StrictWeb
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Analysis.LocallyConvex.FinalTopology

import PaperLib.Analysis.LocallyConvex.Bornological
import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Topology

/-!
# Definitions and Inductive Limit Infrastructure for `arxiv-2105.06358`

This module formalizes the standing definitions from Section 1 of Thomas E. Gilsdorf,
*Inductive limits of quasi locally Baire spaces* (`arXiv:2105.06358`): disks, bounded disks,
Banach and Baire disks over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, locally complete and
locally Baire spaces, quasi-locally complete spaces (Definition 1), quasi-locally Baire spaces
(Definition 2), locally convex inductive limits via `TauCeti.finalLocallyConvexTopology`,
regularity of inductive limits, and Hausdorffness of regular inductive limits.

## Main declarations

- `Papers.arxiv_2105_06358.IsDisk`, `Papers.arxiv_2105_06358.IsBoundedKDisk`,
  `Papers.arxiv_2105_06358.IsKBanachDisk`, `Papers.arxiv_2105_06358.IsBaireDisk`:
  $\mathbb{K}$-disks, bounded disks, Banach disks, and Baire disks bridged to `DiskSpan` and
  `IsBanachDisk`.
- `Papers.arxiv_2105_06358.IsLocallyComplete`, `Papers.arxiv_2105_06358.IsLocallyBaire`,
  `Papers.arxiv_2105_06358.IsQuasiLocallyComplete`,
  `Papers.arxiv_2105_06358.IsQuasiLocallyBaire`: local completeness, local Baireness,
  Definition 1, and Definition 2.
- `Papers.arxiv_2105_06358.indlimTopology`, `Papers.arxiv_2105_06358.IsRegular`,
  `Papers.arxiv_2105_06358.indlimTopology_strictlyWebbedSpace`,
  `Papers.arxiv_2105_06358.indlimTopology_t2Space_of_isRegular`: locally convex inductive limits,
  regularity, strict webbedness, and Hausdorffness of regular inductive limits.
-/

public section

open Bornology Filter Function Set Topology
open scoped ComplexOrder Pointwise

namespace Papers.arxiv_2105_06358

section DiskDefinitions

/-- A subset $B$ of a $\mathbb{K}$-vector space $E$ is a *disk* (`IsDisk 𝕜 B`) if $0 \in B$, $B$
is $\mathbb{K}$-balanced, and $B$ is convex. -/
def IsDisk (𝕜 : Type*) [SeminormedRing 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] (B : Set E) : Prop :=
  (0 : E) ∈ B ∧ Balanced 𝕜 B ∧ Convex ℝ B

/-- Characterization of `IsDisk 𝕜 B`. -/
@[simp] theorem isDisk_iff {𝕜 : Type*} [SeminormedRing 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] {B : Set E} :
    IsDisk 𝕜 B ↔ (0 : E) ∈ B ∧ Balanced 𝕜 B ∧ Convex ℝ B :=
  Iff.rfl

/-- A subset $B$ of a topological vector space $E$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$
is a *bounded disk* (`IsBoundedKDisk 𝕜 B`) if it is a $\mathbb{K}$-disk that is von Neumann
bounded over $\mathbb{K}$. -/
def IsBoundedKDisk (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E] (B : Set E) : Prop :=
  IsDisk 𝕜 B ∧ IsVonNBounded 𝕜 B

/-- Characterization of `IsBoundedKDisk 𝕜 B`. -/
@[simp] theorem isBoundedKDisk_iff {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E] {B : Set E} :
    IsBoundedKDisk 𝕜 B ↔ ((0 : E) ∈ B ∧ Balanced 𝕜 B ∧ Convex ℝ B) ∧ IsVonNBounded 𝕜 B :=
  Iff.rfl

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every $\mathbb{K}$-balanced set is
$\mathbb{R}$-balanced. -/
theorem balanced_real_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {B : Set E} (hB : Balanced 𝕜 B) : Balanced ℝ B := by
  intro r hr
  have hkr : ‖(r : 𝕜)‖ ≤ 1 := by simpa [RCLike.norm_ofReal] using hr
  have hsmul : r • B = (r : 𝕜) • B := by
    ext x
    simp [Set.mem_smul_set, algebraMap_smul]
  rw [hsmul]
  exact hB (r : 𝕜) hkr

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, every $\mathbb{K}$-von Neumann bounded set
is $\mathbb{R}$-von Neumann bounded. -/
theorem isVonNBounded_real_of_rclike {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] {A : Set E} (hA : IsVonNBounded 𝕜 A) : IsVonNBounded ℝ A := by
  intro U hU
  obtain ⟨r, hr⟩ := (hA hU).exists_pos
  refine Absorbs.of_norm ⟨r, fun a ha ↦ ?_⟩
  have hka : r ≤ ‖(a : 𝕜)‖ := by simpa [RCLike.norm_ofReal] using ha
  have hsmul : a • U = (a : 𝕜) • U := by
    ext x; simp [Set.mem_smul_set, algebraMap_smul]
  rw [hsmul]
  exact hr.2 (a : 𝕜) hka

/-- Over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, in a topological vector space with
continuous $\mathbb{K}$-scalar multiplication, $\mathbb{K}$-von Neumann boundedness agrees with
$\mathbb{R}$-von Neumann boundedness. -/
theorem isVonNBounded_rclike_iff_real {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] {A : Set E} :
    IsVonNBounded 𝕜 A ↔ IsVonNBounded ℝ A := by
  refine ⟨isVonNBounded_real_of_rclike, fun hA V hV ↦ ?_⟩
  obtain ⟨U, ⟨hU_nhds, hU_bal⟩, hUV⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.mp hV
  obtain ⟨r, hr_pos, hr⟩ := (hA hU_nhds).exists_pos
  refine Absorbs.of_norm ⟨r, fun c hc x hx ↦ ?_⟩
  have hc_pos : 0 < ‖c‖ := hr_pos.trans_le hc
  have hc_ne : c ≠ 0 := norm_pos_iff.mp hc_pos
  have hnorm_ge : r ≤ ‖(‖c‖ : ℝ)‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hc_pos]; exact hc
  obtain ⟨u, huU, hxu⟩ := hr ‖c‖ hnorm_ge hx
  have hunit : ‖(‖c‖ : 𝕜) * c⁻¹‖ ≤ 1 := by
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos, mul_inv_cancel₀ hc_pos.ne']
  refine ⟨((‖c‖ : 𝕜) * c⁻¹) • u, hUV (hU_bal.smul_mem hunit huU), ?_⟩
  dsimp only at hxu ⊢
  rw [smul_smul, mul_comm (‖c‖ : 𝕜) c⁻¹, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜) ‖c‖ u, hxu]

/-- Bridge from `IsBoundedKDisk 𝕜 B` to the canonical `PaperLib` real bounded disk
`IsBoundedDisk B`. -/
theorem IsBoundedKDisk.toIsBoundedDisk {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] {B : Set E} (hB : IsBoundedKDisk 𝕜 B) : IsBoundedDisk B :=
  ⟨hB.1.1, balanced_real_of_rclike hB.1.2.1, hB.1.2.2, isVonNBounded_real_of_rclike hB.2⟩

/-- When $B$ is $\mathbb{K}$-balanced, its $\mathbb{R}$-linear span coincides with its
$\mathbb{K}$-linear span. -/
theorem span_real_eq_span_rclike_of_balanced {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {B : Set E} (hB : Balanced 𝕜 B) :
    (Submodule.span ℝ B : Set E) = (Submodule.span 𝕜 B : Set E) := by
  refine Subset.antisymm ?_ ?_
  · exact Submodule.span_le.mpr
      (show B ⊆ (((Submodule.span 𝕜 B).restrictScalars ℝ : Submodule ℝ E) : Set E) from
        Submodule.subset_span)
  · have hclosed_smul : ∀ (c : 𝕜) {x : E}, x ∈ Submodule.span ℝ B → c • x ∈ Submodule.span ℝ B := by
      intro c x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        by_cases hc : c = 0
        · simp [hc]
        · have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
          have hunit : ‖(‖c‖ : 𝕜)⁻¹ * c‖ ≤ 1 := by
            rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hnorm_pos,
              inv_mul_cancel₀ hnorm_pos.ne']
          have hmem : ((‖c‖ : 𝕜)⁻¹ * c) • y ∈ B := hB.smul_mem hunit hy
          have heq : c • y = ‖c‖ • (((‖c‖ : 𝕜)⁻¹ * c) • y) := by
            rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← mul_assoc,
              mul_inv_cancel₀ (by exact_mod_cast hnorm_pos.ne'), one_mul]
          rw [heq]
          exact (Submodule.span ℝ B).smul_mem ‖c‖ (Submodule.subset_span hmem)
      | zero => simp
      | add y z _ _ ihy ihz => rw [smul_add]; exact (Submodule.span ℝ B).add_mem ihy ihz
      | smul a y _ ihy =>
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm,
          ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
        exact (Submodule.span ℝ B).smul_mem a ihy
    let S : Submodule 𝕜 E :=
      { carrier := Submodule.span ℝ B
        add_mem' := (Submodule.span ℝ B).add_mem
        zero_mem' := (Submodule.span ℝ B).zero_mem
        smul_mem' := fun c _ hx ↦ hclosed_smul c hx }
    exact Submodule.span_le.mpr (show B ⊆ (S : Set E) from Submodule.subset_span)

private lemma smul_mem_span_real_of_balanced {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {B : Set E} (hB : Balanced 𝕜 B) (c : 𝕜) {x : E} (hx : x ∈ Submodule.span ℝ B) :
    c • x ∈ Submodule.span ℝ B := by
  have hx' : x ∈ (Submodule.span 𝕜 B : Set E) := (span_real_eq_span_rclike_of_balanced hB) ▸ hx
  have hcx : c • x ∈ (Submodule.span 𝕜 B : Set E) := (Submodule.span 𝕜 B).smul_mem c hx'
  have hmem : c • x ∈ (Submodule.span ℝ B : Set E) :=
    (span_real_eq_span_rclike_of_balanced hB).symm ▸ hcx
  exact hmem

/-- $\mathbb{K}$-module structure on `DiskSpan B` when $B$ is $\mathbb{K}$-balanced. -/
@[instance_reducible]
noncomputable def diskSpanModule {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : Set E) (hB : Balanced 𝕜 B) : Module 𝕜 (DiskSpan B) where
  smul c x := DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB c x.coe_mem)
  one_smul x := DiskSpan.ext (by
    change ((DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB 1 x.coe_mem) : DiskSpan B) : E) = _
    rw [DiskSpan.coe_ofMem, one_smul])
  mul_smul a b x := DiskSpan.ext (by
    change ((DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB (a * b) x.coe_mem) :
      DiskSpan B) : E) =
      ((DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB a
        (DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB b x.coe_mem)).coe_mem) :
      DiskSpan B) : E)
    rw [DiskSpan.coe_ofMem, DiskSpan.coe_ofMem, DiskSpan.coe_ofMem, mul_smul])
  smul_zero a := DiskSpan.ext (by
    change ((DiskSpan.ofMem B _ : DiskSpan B) : E) = ((0 : DiskSpan B) : E)
    rw [DiskSpan.coe_ofMem, DiskSpan.coe_zero, smul_zero])
  smul_add a x y := DiskSpan.ext (by
    change ((DiskSpan.ofMem B _ : DiskSpan B) : E) =
      ((DiskSpan.ofMem B _ + DiskSpan.ofMem B _ : DiskSpan B) : E)
    rw [DiskSpan.coe_ofMem, DiskSpan.coe_add, DiskSpan.coe_add, DiskSpan.coe_ofMem,
      DiskSpan.coe_ofMem, smul_add])
  add_smul a b x := DiskSpan.ext (by
    change ((DiskSpan.ofMem B _ : DiskSpan B) : E) =
      ((DiskSpan.ofMem B _ + DiskSpan.ofMem B _ : DiskSpan B) : E)
    rw [DiskSpan.coe_ofMem, DiskSpan.coe_add, DiskSpan.coe_ofMem, DiskSpan.coe_ofMem, add_smul])
  zero_smul x := DiskSpan.ext (by
    change ((DiskSpan.ofMem B _ : DiskSpan B) : E) = ((0 : DiskSpan B) : E)
    rw [DiskSpan.coe_ofMem, DiskSpan.coe_zero, zero_smul])

/-- Scalar multiplication in `diskSpanModule B hB` agrees with coercion into `E`. -/
theorem diskSpanModule_coe_smul {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : Set E) (hB : Balanced 𝕜 B) (c : 𝕜) (x : DiskSpan B) :
    ((let _ := diskSpanModule B hB; c • x : DiskSpan B) : E) = c • (x : E) := by
  change ((DiskSpan.ofMem B (smul_mem_span_real_of_balanced hB c x.coe_mem) : DiskSpan B) : E) = _
  exact DiskSpan.coe_ofMem B _

/-- Scalar tower `IsScalarTower ℝ 𝕜 (DiskSpan B)` for `diskSpanModule B hB`. -/
theorem diskSpanIsScalarTower {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : Set E) (hB : Balanced 𝕜 B) :
    let _ := diskSpanModule B hB
    IsScalarTower ℝ 𝕜 (DiskSpan B) := by
  let _ := diskSpanModule B hB
  refine ⟨fun r c x ↦ DiskSpan.ext ?_⟩
  rw [diskSpanModule_coe_smul, DiskSpan.coe_smul, diskSpanModule_coe_smul, smul_assoc]

/-- $\mathbb{K}$-normed space structure on `DiskSpan B` for a $\mathbb{K}$-balanced bounded disk. -/
@[instance_reducible]
noncomputable def diskSpanNormedSpace {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] (B : Set E) [hB_bd : IsBoundedDisk B] (hB : Balanced 𝕜 B) :
    let _ := diskSpanModule B hB
    NormedSpace 𝕜 (DiskSpan B) := by
  let _ := diskSpanModule B hB
  refine ⟨fun c x ↦ ?_⟩
  change ‖(let _ := diskSpanModule B hB; c • x)‖ ≤ ‖c‖ * ‖x‖
  rw [DiskSpan.norm_def, DiskSpan.norm_def, diskSpanModule_coe_smul]
  by_cases hc : c = 0
  · simp [hc, gauge_zero]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have heq : c • (x : E) = ‖c‖ • (((‖c‖ : 𝕜)⁻¹ * c) • (x : E)) := by
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← mul_assoc,
        mul_inv_cancel₀ (by exact_mod_cast hpos.ne'), one_mul]
    rw [heq, gauge_smul_of_nonneg hpos.le]
    refine mul_le_mul_of_nonneg_left ?_ hpos.le
    have hunit : ‖(‖c‖ : 𝕜)⁻¹ * c‖ ≤ 1 := by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
    have hsmul_sub : ∀ r : ℝ, 0 < r → (x : E) ∈ r • B →
        ((‖c‖ : 𝕜)⁻¹ * c) • (x : E) ∈ r • B := by
      intro r hr hx
      obtain ⟨b, hbB, hxb⟩ := hx
      refine ⟨((‖c‖ : 𝕜)⁻¹ * c) • b, hB.smul_mem hunit hbB, ?_⟩
      dsimp only at hxb ⊢
      rw [← hxb, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : ‖x‖ < gauge B (x : E) + ε := by rw [DiskSpan.norm_def]; linarith
    have hx_mem : (x : E) ∈ (gauge B (x : E) + ε) • B := DiskSpan.norm_lt_imp_mem_smul hlt
    have hpos' : 0 < gauge B (x : E) + ε := add_pos_of_nonneg_of_pos (gauge_nonneg _) hε
    exact gauge_le_of_mem hpos'.le (hsmul_sub _ hpos' hx_mem)

/-- Canonical $\mathbb{K}$-linear inclusion `DiskSpan B →ₗ[𝕜] E` when $B$ is
$\mathbb{K}$-balanced. -/
noncomputable def diskSpanInclusionLinear {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : Set E) (hB : Balanced 𝕜 B) :
    let _ := diskSpanModule B hB
    DiskSpan B →ₗ[𝕜] E :=
  let _ := diskSpanModule B hB
  { toFun := fun x ↦ (x : E)
    map_add' := fun x y ↦ DiskSpan.coe_add B x y
    map_smul' := fun c x ↦ diskSpanModule_coe_smul B hB c x }

/-- Evaluation of `diskSpanInclusionLinear B hB`. -/
@[simp] theorem diskSpanInclusionLinear_apply {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (B : Set E) (hB : Balanced 𝕜 B) (x : DiskSpan B) :
    diskSpanInclusionLinear B hB x = (x : E) := by
  exact id rfl

/-- `diskSpanInclusionLinear B hB` is continuous for any bounded $\mathbb{K}$-disk $B$. -/
theorem diskSpanInclusionLinear_continuous {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    (B : Set E) [IsBoundedDisk B] (hB : Balanced 𝕜 B) :
    Continuous (diskSpanInclusionLinear B hB) :=
  (diskSpanInclusion B).continuous

/-- The topology on `DiskSpan B` induced by `gauge B` is independent of the ambient topology on
`E` as long as `B` is a bounded disk in both topologies. -/
theorem diskSpan_topologicalSpace_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {τ₁ τ₂ : TopologicalSpace E} {B : Set E}
    (h₁ : @IsBoundedDisk E _ _ τ₁ B) (h₂ : @IsBoundedDisk E _ _ τ₂ B) :
    (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₁ B h₁).toUniformSpace.toTopologicalSpace =
      (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₂ B h₂).toUniformSpace.toTopologicalSpace := by
  have hdist : ∀ x y : DiskSpan B,
      @dist (DiskSpan B) (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₁ B h₁).toDist x y =
      @dist (DiskSpan B) (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₂ B h₂).toDist x y := by
    intro x y
    simp only [dist_eq_norm, DiskSpan.norm_def]
  let id_iso :
      @Homeomorph (DiskSpan B) (DiskSpan B)
        (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₁ B h₁).toUniformSpace.toTopologicalSpace
        (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₂ B h₂).toUniformSpace.toTopologicalSpace :=
    { toEquiv := Equiv.refl (DiskSpan B)
      continuous_toFun := by
        refine (@Metric.continuous_iff (DiskSpan B) (DiskSpan B)
          (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₁ B h₁).toPseudoMetricSpace
          (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₂ B h₂).toPseudoMetricSpace id).mpr ?_
        intro x ε hε
        refine ⟨ε, hε, fun y hy ↦ ?_⟩
        simpa [hdist] using hy
      continuous_invFun := by
        refine (@Metric.continuous_iff (DiskSpan B) (DiskSpan B)
          (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₂ B h₂).toPseudoMetricSpace
          (@DiskSpan.instSeminormedAddCommGroup E _ _ τ₁ B h₁).toPseudoMetricSpace id).mpr ?_
        intro x ε hε
        refine ⟨ε, hε, fun y hy ↦ ?_⟩
        simpa [hdist] using hy }
  exact le_antisymm
    ((@continuous_id_iff_le (DiskSpan B) _ _).mp id_iso.continuous_toFun)
    ((@continuous_id_iff_le (DiskSpan B) _ _).mp id_iso.continuous_invFun)

/-- A subset $B \subseteq E$ is a *$\mathbb{K}$-Banach disk* (`IsKBanachDisk 𝕜 B`) if it is a
bounded $\mathbb{K}$-disk whose Minkowski-gauge span `DiskSpan B` is complete. -/
def IsKBanachDisk (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [TopologicalSpace E] (B : Set E) : Prop :=
  IsBoundedKDisk 𝕜 B ∧ IsBanachDisk B

/-- Characterization of `IsKBanachDisk 𝕜 B`. -/
@[simp] theorem isKBanachDisk_iff {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [TopologicalSpace E] {B : Set E} :
    IsKBanachDisk 𝕜 B ↔ IsBoundedKDisk 𝕜 B ∧ IsBanachDisk B :=
  Iff.rfl

/-- A subset $B \subseteq E$ is a *$\mathbb{K}$-Baire disk* (`IsBaireDisk 𝕜 B`) if it is a
bounded $\mathbb{K}$-disk whose Minkowski-gauge span `DiskSpan B` is a Baire space. -/
def IsBaireDisk (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] (B : Set E) : Prop :=
  ∃ hB : IsBoundedKDisk 𝕜 B,
    @BaireSpace (DiskSpan B)
      (@DiskSpan.instSeminormedAddCommGroup E _ _ τ B
        hB.toIsBoundedDisk).toUniformSpace.toTopologicalSpace

/-- Characterization of `IsBaireDisk 𝕜 B`. -/
@[simp] theorem isBaireDisk_iff {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] {B : Set E} :
    IsBaireDisk 𝕜 B ↔
      ∃ hB : IsBoundedKDisk 𝕜 B,
        @BaireSpace (DiskSpan B)
          (@DiskSpan.instSeminormedAddCommGroup E _ _ τ B
            hB.toIsBoundedDisk).toUniformSpace.toTopologicalSpace :=
  Iff.rfl

/-- Every $\mathbb{K}$-Banach disk is a $\mathbb{K}$-Baire disk. -/
theorem IsKBanachDisk.isBaireDisk {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] {B : Set E} (hB : IsKBanachDisk 𝕜 B) : IsBaireDisk 𝕜 B := by
  refine ⟨hB.1, ?_⟩
  let _ : IsBoundedDisk B := hB.1.toIsBoundedDisk
  have _ : CompleteSpace (DiskSpan B) := hB.2.completeSpace
  exact inferInstance

/-- If $B$ is a $\rho$-Baire disk for some topology $\rho$ on $E$ and $B$ is also bounded for a
topology $\tau$ on $E$, then $B$ is a $\tau$-Baire disk. -/
theorem isBaireDisk_of_topology_change {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ τ : TopologicalSpace E} {B : Set E}
    (hBρ : @IsBaireDisk 𝕜 _ E _ _ _ _ ρ B)
    (hBτ : @IsVonNBounded 𝕜 E _ _ _ τ B) :
    @IsBaireDisk 𝕜 _ E _ _ _ _ τ B := by
  obtain ⟨hbdρ, hbaireρ⟩ := hBρ
  have hbdτ : @IsBoundedKDisk 𝕜 _ E _ _ _ τ B := ⟨hbdρ.1, hBτ⟩
  refine ⟨hbdτ, ?_⟩
  have htop := @diskSpan_topologicalSpace_eq E _ _ ρ τ B
    (@IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ ρ B hbdρ)
    (@IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ τ B hbdτ)
  rwa [← htop]

/-- If $B$ is a $\rho$-Banach disk for some topology $\rho$ on $E$ and $B$ is also bounded for a
topology $\tau$ on $E$, then $B$ is a $\tau$-Banach disk. -/
theorem isKBanachDisk_of_topology_change {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    {ρ τ : TopologicalSpace E} {B : Set E}
    (hBρ : @IsKBanachDisk 𝕜 _ E _ _ _ ρ B)
    (hBτ : @IsVonNBounded 𝕜 E _ _ _ τ B) :
    @IsKBanachDisk 𝕜 _ E _ _ _ τ B := by
  have hbdτ : @IsBoundedKDisk 𝕜 _ E _ _ _ τ B := ⟨hBρ.1.1, hBτ⟩
  have hbd_real_ρ : @IsBoundedDisk E _ _ ρ B :=
    @IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ ρ B hBρ.1
  have hbd_real_τ : @IsBoundedDisk E _ _ τ B :=
    @IsBoundedKDisk.toIsBoundedDisk 𝕜 E _ _ _ _ _ τ B hbdτ
  have hcompρ : @CompleteSpace (DiskSpan B)
      (@DiskSpan.instSeminormedAddCommGroup E _ _ ρ B hbd_real_ρ).toUniformSpace :=
    hBρ.2.completeSpace
  have heq_unif :
      (@DiskSpan.instSeminormedAddCommGroup E _ _ ρ B hbd_real_ρ).toUniformSpace =
      (@DiskSpan.instSeminormedAddCommGroup E _ _ τ B hbd_real_τ).toUniformSpace := by
    refine UniformSpace.ext ?_
    ext s
    simp only [Metric.mem_uniformity_dist, dist_eq_norm, DiskSpan.norm_def]
  have hcompτ : @CompleteSpace (DiskSpan B)
      (@DiskSpan.instSeminormedAddCommGroup E _ _ τ B hbd_real_τ).toUniformSpace := by
    rwa [← heq_unif]
  exact ⟨hbdτ, @IsBanachDisk.mk E _ _ τ B hbd_real_τ hcompτ⟩

/-- The image of a $\mathbb{K}$-Baire disk under a continuous injective $\mathbb{K}$-linear map is
a $\mathbb{K}$-Baire disk. -/
theorem IsBaireDisk.image_of_continuous_injective {𝕜 E F : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F]
    {B : Set E} (hB : IsBaireDisk 𝕜 B) (T : E →ₗ[𝕜] F)
    (hT_cont : Continuous T) (hT_inj : Injective T) :
    IsBaireDisk 𝕜 (T '' B) := by
  obtain ⟨hB_bd, hB_baire⟩ := hB
  have hTB_disk : IsDisk 𝕜 (T '' B) := by
    refine ⟨⟨0, hB_bd.1.1, map_zero T⟩, ?_, hB_bd.1.2.2.linear_image (T.restrictScalars ℝ)⟩
    rintro c hc _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨c • x, hB_bd.1.2.1.smul_mem hc hx, by simp [map_smul]⟩
  have hTB_vonN : IsVonNBounded 𝕜 (T '' B) :=
    hB_bd.2.image (ContinuousLinearMap.mk T hT_cont)
  have hTB_bd : IsBoundedKDisk 𝕜 (T '' B) := ⟨hTB_disk, hTB_vonN⟩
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
  let eEquiv : DiskSpan B ≃ DiskSpan (T '' B) := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_symm_cont : Continuous eEquiv.symm := by
    rw [Metric.continuous_iff]
    intro y ε hε
    refine ⟨ε, hε, fun z hz ↦ ?_⟩
    rw [dist_eq_norm] at hz ⊢
    have heq : ‖eEquiv.symm z - eEquiv.symm y‖ = ‖z - y‖ := by
      calc ‖eEquiv.symm z - eEquiv.symm y‖
          = ‖f (eEquiv.symm z - eEquiv.symm y)‖ := (hf_norm _).symm
        _ = ‖f (eEquiv.symm z) - f (eEquiv.symm y)‖ := by rw [map_sub]
        _ = ‖z - y‖ := by
            have hz' : f (eEquiv.symm z) = z := eEquiv.apply_symm_apply z
            have hy' : f (eEquiv.symm y) = y := eEquiv.apply_symm_apply y
            rw [hz', hy']
    rwa [heq]
  let e : DiskSpan B ≃ₜ DiskSpan (T '' B) :=
    { toEquiv := eEquiv
      continuous_toFun := f.continuous
      continuous_invFun := he_symm_cont }
  have _ : BaireSpace (DiskSpan B) := hB_baire
  exact e.baireSpace

end DiskDefinitions

section LocalAndQuasiLocalDefinitions

/-- A space $E$ over $\mathbb{K}$ is *locally complete* if every von Neumann bounded subset of $E$
is contained in a $\mathbb{K}$-Banach disk (`main.tex:58`). -/
def IsLocallyComplete (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [TopologicalSpace E] : Prop :=
  ∀ A : Set E, IsVonNBounded 𝕜 A → ∃ B : Set E, IsKBanachDisk 𝕜 B ∧ A ⊆ B

/-- A space $E$ over $\mathbb{K}$ is *locally Baire* if every von Neumann bounded subset of $E$ is
contained in a $\mathbb{K}$-Baire disk (`main.tex:58`). -/
def IsLocallyBaire (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [TopologicalSpace E] : Prop :=
  ∀ A : Set E, IsVonNBounded 𝕜 A → ∃ B : Set E, IsBaireDisk 𝕜 B ∧ A ⊆ B

/-- **Definition 1** (`main.tex:69-70`): a Hausdorff locally convex space $E = (E, \tau)$ over
$\mathbb{K}$ is *quasi-locally complete* (or *quasi-fast complete*) if for every bounded subset
$A \subseteq E$ there exists a Hausdorff locally convex vector topology $\rho$ on $E$ coarser than
$\tau$ (`τ ≤ ρ`) such that $A$ is contained in a $\rho$-Banach disk. -/
def IsQuasiLocallyComplete (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [τ : TopologicalSpace E] : Prop :=
  ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
    ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
      @IsTopologicalAddGroup E ρ _ ∧
      @ContinuousSMul 𝕜 E _ _ ρ ∧
      @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
      @T2Space E ρ ∧
      ∃ B : Set E, @IsKBanachDisk 𝕜 _ E _ _ _ ρ B ∧ A ⊆ B

/-- **Definition 2** (`main.tex:74-75`): a Hausdorff locally convex space $E = (E, \tau)$ over
$\mathbb{K}$ is *quasi-locally Baire* if for every bounded subset $A \subseteq E$ there exists a
Hausdorff locally convex vector topology $\rho$ on $E$ coarser than $\tau$ (`τ ≤ ρ`) such that
$A$ is contained in a $\rho$-Baire disk. -/
def IsQuasiLocallyBaire (𝕜 E : Type*) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] : Prop :=
  ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
    ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
      @IsTopologicalAddGroup E ρ _ ∧
      @ContinuousSMul 𝕜 E _ _ ρ ∧
      @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
      @T2Space E ρ ∧
      ∃ B : Set E, @IsBaireDisk 𝕜 _ E _ _ _ _ ρ B ∧ A ⊆ B

/-- Characterization of `IsLocallyComplete`. -/
@[simp] theorem isLocallyComplete_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E] :
    IsLocallyComplete 𝕜 E ↔ ∀ A : Set E, IsVonNBounded 𝕜 A → ∃ B, IsKBanachDisk 𝕜 B ∧ A ⊆ B :=
  Iff.rfl

/-- Characterization of `IsLocallyBaire`. -/
@[simp] theorem isLocallyBaire_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] :
    IsLocallyBaire 𝕜 E ↔ ∀ A : Set E, IsVonNBounded 𝕜 A → ∃ B, IsBaireDisk 𝕜 B ∧ A ⊆ B :=
  Iff.rfl

/-- Characterization of `IsQuasiLocallyComplete`. -/
@[simp] theorem isQuasiLocallyComplete_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [τ : TopologicalSpace E] :
    IsQuasiLocallyComplete 𝕜 E ↔
      ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
        ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
          @IsTopologicalAddGroup E ρ _ ∧
          @ContinuousSMul 𝕜 E _ _ ρ ∧
          @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
          @T2Space E ρ ∧
          ∃ B : Set E, @IsKBanachDisk 𝕜 _ E _ _ _ ρ B ∧ A ⊆ B :=
  Iff.rfl

/-- Characterization of `IsQuasiLocallyBaire`. -/
@[simp] theorem isQuasiLocallyBaire_iff {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [τ : TopologicalSpace E] :
    IsQuasiLocallyBaire 𝕜 E ↔
      ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ τ A →
        ∃ (ρ : TopologicalSpace E), τ ≤ ρ ∧
          @IsTopologicalAddGroup E ρ _ ∧
          @ContinuousSMul 𝕜 E _ _ ρ ∧
          @LocallyConvexSpace 𝕜 E _ _ _ _ ρ ∧
          @T2Space E ρ ∧
          ∃ B : Set E, @IsBaireDisk 𝕜 _ E _ _ _ _ ρ B ∧ A ⊆ B :=
  Iff.rfl

/-- Every locally complete space is locally Baire (`main.tex:58`). -/
theorem IsLocallyComplete.isLocallyBaire {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    (h : IsLocallyComplete 𝕜 E) : IsLocallyBaire 𝕜 E := fun A hA ↦
  let ⟨B, hB, hAB⟩ := h A hA
  ⟨B, hB.isBaireDisk, hAB⟩

/-- Every locally complete Hausdorff locally convex space is quasi-locally complete. -/
theorem IsLocallyComplete.isQuasiLocallyComplete {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace 𝕜 E] [T2Space E]
    (h : IsLocallyComplete 𝕜 E) : IsQuasiLocallyComplete 𝕜 E := fun A hA ↦
  ⟨τ, le_rfl, inferInstance, inferInstance, inferInstance, inferInstance, h A hA⟩

/-- Every locally Baire Hausdorff locally convex space is quasi-locally Baire (`main.tex:96`). -/
theorem IsLocallyBaire.isQuasiLocallyBaire {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [τ : TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]
    [LocallyConvexSpace 𝕜 E] [T2Space E]
    (h : IsLocallyBaire 𝕜 E) : IsQuasiLocallyBaire 𝕜 E := fun A hA ↦
  ⟨τ, le_rfl, inferInstance, inferInstance, inferInstance, inferInstance, h A hA⟩

/-- Every quasi-locally complete space is quasi-locally Baire (`main.tex:96`). -/
theorem IsQuasiLocallyComplete.isQuasiLocallyBaire {𝕜 E : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    (h : IsQuasiLocallyComplete 𝕜 E) : IsQuasiLocallyBaire 𝕜 E := fun A hA ↦ by
  obtain ⟨ρ, hle, hadd, hsmul, hlc, ht2, B, hB, hAB⟩ := h A hA
  exact ⟨ρ, hle, hadd, hsmul, hlc, ht2, B, @IsKBanachDisk.isBaireDisk 𝕜 E _ _ _ _ _ ρ B hB, hAB⟩

end LocalAndQuasiLocalDefinitions

section InductiveLimitDefinitions

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- The locally convex inductive limit topology $\tau_{\mathrm{ind}}$ on $E = \bigcup_n S_n$
generated by a sequence of topological submodules $(S_n, \tau_n)$, realized via
`TauCeti.finalLocallyConvexTopology`. -/
@[instance_reducible]
noncomputable def indlimTopology (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) : TopologicalSpace E :=
  @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ S n) E
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) τ _ _
    (fun n ↦ (S n).subtype.restrictScalars ℝ)

/-- Unfolding identity for `indlimTopology`. -/
theorem indlimTopology_def (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n)) :
    indlimTopology S τ =
      @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ S n) E
        (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) τ _ _
        (fun n ↦ (S n).subtype.restrictScalars ℝ) := by
  exact id rfl

/-- `indlimTopology S τ` makes `E` a topological additive group. -/
theorem indlimTopology_isTopologicalAddGroup (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) :
    @IsTopologicalAddGroup E (indlimTopology S τ) _ := by
  rw [indlimTopology_def]
  let _ : ∀ n, TopologicalSpace (S n) := τ
  infer_instance

/-- `indlimTopology S τ` has continuous $\mathbb{R}$-scalar multiplication. -/
theorem indlimTopology_continuousSMul_real (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) :
    @ContinuousSMul ℝ E _ _ (indlimTopology S τ) := by
  rw [indlimTopology_def]
  let _ : ∀ n, TopologicalSpace (S n) := τ
  infer_instance

/-- `indlimTopology S τ` is $\mathbb{R}$-locally convex. -/
theorem indlimTopology_locallyConvexSpace_real (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) :
    @LocallyConvexSpace ℝ E _ _ _ _ (indlimTopology S τ) := by
  rw [indlimTopology_def]
  let _ : ∀ n, TopologicalSpace (S n) := τ
  infer_instance

/-- `indlimTopology S τ` is $\mathbb{K}$-locally convex for $\mathbb{K} \in \{\mathbb{R},
\mathbb{C}\}$. -/
theorem indlimTopology_locallyConvexSpace (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) :
    @LocallyConvexSpace 𝕜 E _ _ _ _ (indlimTopology S τ) := by
  let _ : TopologicalSpace E := indlimTopology S τ
  have _ : LocallyConvexSpace ℝ E := indlimTopology_locallyConvexSpace_real S τ
  exact LocallyConvexSpace.of_real

/-- Every canonical inclusion $S_n \hookrightarrow (E, \tau_{\mathrm{ind}})$ is continuous. -/
theorem indlimTopology_continuous_subtype (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n)) (n : ℕ) :
    @Continuous (S n) E (τ n) (indlimTopology S τ) (S n).subtype := by
  rw [indlimTopology_def]
  exact @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun n ↦ S n) E _ _ τ _ _
    (fun n ↦ (S n).subtype.restrictScalars ℝ) n

/-- When each step $(S_n, \tau_n)$ has continuous $\mathbb{K}$-scalar multiplication, so does the
locally convex inductive limit $(E, \tau_{\mathrm{ind}})$. -/
theorem indlimTopology_continuousSMul (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n))
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n)) :
    @ContinuousSMul 𝕜 E _ _ (indlimTopology S τ) := by
  let _ : TopologicalSpace E := indlimTopology S τ
  have _ : IsTopologicalAddGroup E := indlimTopology_isTopologicalAddGroup S τ
  have _ : ContinuousSMul ℝ E := indlimTopology_continuousSMul_real S τ
  have _ : LocallyConvexSpace ℝ E := indlimTopology_locallyConvexSpace_real S τ
  let mulI : E →ₗ[ℝ] E :=
    { toFun := fun x ↦ (RCLike.I : 𝕜) • x
      map_add' := fun x y ↦ smul_add _ x y
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_comm,
          ← RCLike.real_smul_eq_coe_smul (K := 𝕜)] }
  have hmulI_cont : @Continuous E E (indlimTopology S τ) (indlimTopology S τ) mulI := by
    change @Continuous E E
      (@TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ S n) E _ _ τ _ _
        (fun n ↦ (S n).subtype.restrictScalars ℝ))
      (indlimTopology S τ) mulI
    refine (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      ℕ (fun n ↦ S n) E _ _ τ _ _ (fun n ↦ (S n).subtype.restrictScalars ℝ)
      E _ _ (indlimTopology S τ) (indlimTopology_isTopologicalAddGroup S τ)
      (indlimTopology_continuousSMul_real S τ) (indlimTopology_locallyConvexSpace_real S τ)
      ℝ _ _ _ _ _ _ mulI).mpr fun n ↦ ?_
    have heq : (mulI ∘ (S n).subtype.restrictScalars ℝ) =
        (S n).subtype ∘ (fun y : S n ↦ (RCLike.I : 𝕜) • y) := by
      ext y; simp [mulI]
    rw [heq]
    let _ := τ n
    have _ := hsmul n
    exact (indlimTopology_continuous_subtype S τ n).comp (continuous_const_smul (RCLike.I : 𝕜))
  refine ⟨?_⟩
  have hdecomp : (fun p : 𝕜 × E ↦ p.1 • p.2) =
      fun p : 𝕜 × E ↦ (RCLike.re p.1) • p.2 + (RCLike.im p.1) • mulI p.2 := by
    ext ⟨c, x⟩
    simp only [mulI, LinearMap.coe_mk, AddHom.coe_mk]
    rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), RCLike.real_smul_eq_coe_smul (K := 𝕜),
      smul_smul, ← add_smul, RCLike.re_add_im]
  rw [hdecomp]
  exact ((RCLike.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((RCLike.continuous_im.comp continuous_fst).smul (hmulI_cont.comp continuous_snd))

/-- If each step $(S_n, \tau_n)$ is strictly webbed and $E = \bigcup_n S_n$, then
$(E, \tau_{\mathrm{ind}})$ is strictly webbed (`[RR, p. 163]`). -/
theorem indlimTopology_strictlyWebbedSpace (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n))
    (hcov : (⋃ n : ℕ, (S n : Set E)) = univ)
    (hsw : ∀ n, @LocallyConvex.StrictlyWebbedSpace 𝕜 (S n) _ _ _ _ (τ n)) :
    @LocallyConvex.StrictlyWebbedSpace 𝕜 E _ _ _ _ (indlimTopology S τ) := by
  let _ : TopologicalSpace E := indlimTopology S τ
  let _ : ∀ n, TopologicalSpace (S n) := τ
  let ι : ∀ n, S n →L[𝕜] E := fun n ↦
    { toLinearMap := (S n).subtype
      cont := indlimTopology_continuous_subtype S τ n }
  have hcov' : (⋃ n : ℕ, Set.range (ι n)) = univ := by
    convert hcov using 2 with n
    ext x; simp [ι]
  exact @LocallyConvex.StrictlyWebbedSpace.of_iUnion_range_eq_univ 𝕜 E (fun n ↦ S n)
    _ _ _ _ _ _ _ τ hsw ι hcov'

end InductiveLimitDefinitions

/-- Regularity of a locally convex inductive limit (`main.tex:58`): $(E, \tau_{\mathrm{ind}})$ is
*regular* (`IsRegular 𝕜 S τ`) if every $\tau_{\mathrm{ind}}$-bounded subset $A \subseteq E$ is
contained in some step $S_m$ and is $\tau_m$-bounded in $(S_m, \tau_m)$. -/
def IsRegular (𝕜 : Type*) [RCLike 𝕜] {E : Type*}
    [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n)) : Prop :=
  ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ (indlimTopology S τ) A →
    ∃ m : ℕ, A ⊆ (S m : Set E) ∧ @IsVonNBounded 𝕜 (S m) _ _ _ (τ m) ((S m).subtype ⁻¹' A)

section Regularity

variable {𝕜 E : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]

/-- Characterization of `IsRegular 𝕜 S τ`. -/
@[simp] theorem isRegular_iff (S : ℕ → Submodule 𝕜 E) (τ : ∀ n, TopologicalSpace (S n)) :
    IsRegular 𝕜 S τ ↔
      ∀ A : Set E, @IsVonNBounded 𝕜 E _ _ _ (indlimTopology S τ) A →
        ∃ m : ℕ, A ⊆ (S m : Set E) ∧ @IsVonNBounded 𝕜 (S m) _ _ _ (τ m) ((S m).subtype ⁻¹' A) :=
  Iff.rfl

/-- Every regular locally convex inductive limit of Hausdorff spaces is Hausdorff
(`[PCB, 8.5.13 (iii), p. 286]`, cited at `main.tex:91`). -/
theorem indlimTopology_t2Space_of_isRegular (S : ℕ → Submodule 𝕜 E)
    (τ : ∀ n, TopologicalSpace (S n))
    (hsmul : ∀ n, @ContinuousSMul 𝕜 (S n) _ _ (τ n))
    (ht2 : ∀ n, @T2Space (S n) (τ n))
    (hreg : IsRegular 𝕜 S τ) :
    @T2Space E (indlimTopology S τ) := by
  let _ : TopologicalSpace E := indlimTopology S τ
  have _ : IsTopologicalAddGroup E := indlimTopology_isTopologicalAddGroup S τ
  have _ : ContinuousSMul 𝕜 E := indlimTopology_continuousSMul S τ hsmul
  have hcl_zero : ∀ z : E, z ∈ closure ({(0 : E)} : Set E) → z = 0 := by
    intro z hz
    by_contra hz_ne
    let L : Set E := Set.range (fun c : 𝕜 ↦ c • z)
    have hL_bdd : IsVonNBounded 𝕜 L := by
      intro V hV
      obtain ⟨U, ⟨hU_nhds, _⟩, hUV⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.mp hV
      refine Absorbs.of_norm ⟨1, ?_⟩
      rintro a ha _ ⟨c, rfl⟩
      have ha_ne : a ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le ha)
      have hsmul_cl : (a⁻¹ * c) • z ∈ closure ({(0 : E)} : Set E) := by
        have h := image_closure_subset_closure_image (continuous_const_smul (a⁻¹ * c))
          (mem_image_of_mem _ hz)
        simpa using h
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.mp hsmul_cl
        ((fun w ↦ (a⁻¹ * c) • z - w) ⁻¹' U)
        ((continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (by simpa using hU_nhds))
      simp only [mem_singleton_iff] at hu2
      simp only [mem_preimage, hu2, sub_zero] at hu1
      refine ⟨(a⁻¹ * c) • z, hUV hu1, ?_⟩
      dsimp only
      rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ha_ne, one_mul]
    obtain ⟨m, hL_sub, hL_bdd_m⟩ := hreg L hL_bdd
    have hz_mem : z ∈ S m := hL_sub ⟨1, one_smul _ _⟩
    let d : S m := ⟨z, hz_mem⟩
    have hd_ne : d ≠ 0 := fun h ↦ hz_ne (congrArg Subtype.val h)
    let _ := τ m
    have _ := ht2 m
    have _ := hsmul m
    obtain ⟨U, hU_nhds, hd_notU⟩ : ∃ U ∈ 𝓝 (0 : S m), d ∉ U := by
      have hopen : IsOpen ({d}ᶜ : Set (S m)) := isClosed_singleton.isOpen_compl
      exact ⟨{d}ᶜ, hopen.mem_nhds (by simp [hd_ne.symm]), by simp⟩
    obtain ⟨r, hr_pos, hr⟩ := (hL_bdd_m hU_nhds).exists_pos
    have hmem_pre : ((r : 𝕜) • d) ∈ (S m).subtype ⁻¹' L := ⟨(r : 𝕜), rfl⟩
    obtain ⟨u, huU, hru⟩ := hr (r : 𝕜) (by rw [RCLike.norm_ofReal, abs_of_pos hr_pos]) hmem_pre
    dsimp only at hru
    have hdu : u = d := smul_right_injective (S m) (by exact_mod_cast hr_pos.ne') hru
    exact hd_notU (hdu ▸ huU)
  have _ : T1Space E := ⟨fun x ↦ by
    have heq : ({x} : Set E) = (fun w ↦ w - x) ⁻¹' ({0} : Set E) := by
      ext w; simp [sub_eq_zero]
    rw [heq]
    have h0_cl : IsClosed ({(0 : E)} : Set E) := by
      rw [← closure_eq_iff_isClosed]
      exact Subset.antisymm (fun z hz ↦ hcl_zero z hz) subset_closure
    exact h0_cl.preimage (continuous_id.sub continuous_const)⟩
  exact inferInstance

end Regularity

end Papers.arxiv_2105_06358
