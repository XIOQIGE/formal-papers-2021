module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Kadets, Dmytro Seliutin,
   "Completeness in topological vector spaces and filters on N", arXiv:2106.15192,
   https://arxiv.org/abs/2106.15192. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.BoundedUltralimit
public import Papers.arxiv_2106_15192.BoundedCompleteness
public import TauCeti.Analysis.Normed.Lp.Dual

import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# The Subspace `c(F) ⊆ ℓ_∞`, `(ℓ₁, σ(ℓ₁, E))`, and Modulus Sequential Failure

This module formalizes Section 5 (*Concluding remarks and open questions*) of Vladimir Kadets and
Dmytro Seliutin, *"Completeness in topological vector spaces and filters on $\mathbb{N}$"*
(`arXiv:2106.15192v1`), under standard Lean axioms.

It constructs the subspace `c(F) ⊆ ℓ_∞` of bounded `F`-convergent scalar sequences and the weak
pairing topology `(ℓ₁, σ(ℓ₁, E))` for `E ⊆ ℓ_∞`, proves that `(ℓ₁, σ(ℓ₁, c(F)))` is never
`F`-complete (nor boundedly `F`-complete) for any free filter `F` on `ℕ`, and proves Theorem 5.4:
for every unbounded modulus function `f`, `(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))` is not sequentially
complete (nor boundedly sequentially complete).

## Main declarations

* `Papers.arxiv_2106_15192.zeroAtInftySubmodule`,
  `Papers.arxiv_2106_15192.boundedFilterConvSubmodule`: the classical subspaces `c₀` and `c(F)`
  inside `ℓ_∞(ℕ, 𝕜)`.
* `Papers.arxiv_2106_15192.lpOneInftyPairing`, `Papers.arxiv_2106_15192.lpOneSubspacePairing`,
  `Papers.arxiv_2106_15192.weakSpaceLpOneEquivWeakBilinTop`: the canonical bilinear pairing
  between `ℓ₁(ℕ, 𝕜)` and subspaces `E ⊆ ℓ_∞(ℕ, 𝕜)` inducing `(ℓ₁, σ(ℓ₁, E))`.
* `Papers.arxiv_2106_15192.not_isBoundedlyCompleteOver_lpOne_boundedFilterConvSubmodule`,
  `Papers.arxiv_2106_15192.not_isCompleteOver_lpOne_boundedFilterConvSubmodule`: for every free
  filter `F` on `ℕ`, `(ℓ₁, σ(ℓ₁, c(F)))` is neither boundedly `F`-complete nor `F`-complete.
* `Papers.arxiv_2106_15192.not_isBoundedlySeqComplete_lpOne_modulusFilter`,
  `Papers.arxiv_2106_15192.not_isSeqCompleteTVS_lpOne_modulusFilter`,
  `Papers.arxiv_2106_15192.not_isSeqCompleteTVS_lpOne_modulusFilter_real`: Theorem 5.4 of
  Kadets–Seliutin, showing that `(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))` is not sequentially complete for
  any unbounded modulus function `f`.

## Source correspondence

Corresponds to Section 5 (*Concluding remarks and open questions*, lines 477–521) of
`main.tex` (`arXiv:2106.15192v1`):
* Construction of `c(F)` and `(ℓ₁, σ(ℓ₁, E))` (lines 482–495): `zeroAtInftySubmodule`,
  `boundedFilterConvSubmodule`, `lpOneInftyPairing`, `lpOneSubspacePairing`,
  `weakSpaceLpOneEquivWeakBilinTop`, `not_isBoundedlyCompleteOver_lpOne_boundedFilterConvSubmodule`,
  `not_isCompleteOver_lpOne_boundedFilterConvSubmodule`.
* Theorem 5.4 (lines 501–518):
  `not_isBoundedlySeqComplete_lpOne_modulusFilter`, `not_isSeqCompleteTVS_lpOne_modulusFilter`,
  `not_isSeqCompleteTVS_lpOne_modulusFilter_real`.
-/

public section

open scoped NNReal ENNReal Topology
open PaperLib

namespace Papers.arxiv_2106_15192

/-! ### Helper characterization of convergence and `F`-Cauchyness in `WeakBilin B` -/

private abbrev toWeakBilin {𝕜 E F_dual : Type*} [CommSemiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
    [AddCommMonoid F_dual] [Module 𝕜 F_dual] (B : E →ₗ[𝕜] F_dual →ₗ[𝕜] 𝕜) :
    E ≃ₗ[𝕜] WeakBilin B :=
  LinearEquiv.refl 𝕜 E

private lemma tendsto_weakBilin_iff_forall_eval {𝕜 E F_dual : Type*} [CommRing 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F_dual] [Module 𝕜 F_dual]
    [TopologicalSpace 𝕜] (B : E →ₗ[𝕜] F_dual →ₗ[𝕜] 𝕜)
    {ι : Type*} {L : Filter ι} {x : ι → WeakBilin B} {z : WeakBilin B} :
    Filter.Tendsto x L (𝓝 z) ↔ ∀ y : F_dual, Filter.Tendsto (fun n ↦ B (x n) y) L (𝓝 (B z y)) := by
  rw [WeakBilin.instTopologicalSpace, nhds_induced, Filter.tendsto_comap_iff, tendsto_pi_nhds]
  rfl

private lemma isFilterCauchySeq_weakBilin_of_forall_tendsto {𝕜 E F_dual : Type*} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F_dual] [Module 𝕜 F_dual]
    (B : E →ₗ[𝕜] F_dual →ₗ[𝕜] 𝕜) {L : Filter ℕ} [L.NeBot] {x : ℕ → E}
    (h : ∀ y : F_dual, ∃ l : 𝕜, Filter.Tendsto (fun n : ℕ ↦ B (x n) y) L (𝓝 l)) :
    IsFilterCauchySeq L (fun n : ℕ ↦ toWeakBilin B (x n)) := by
  rw [isFilterCauchySeq_iff_image_sub]
  intro U hU
  rw [WeakBilin.instTopologicalSpace, nhds_induced, Filter.mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨s, hs_fin, t, ht_mem, ht_sub⟩ := hV
  have hcoord : ∀ y : F_dual, y ∈ s → ∃ A ∈ L, ∀ n ∈ A, ∀ m ∈ A, B (x n) y - B (x m) y ∈ t y := by
    intro y _
    obtain ⟨l, hl⟩ := h y
    have ht0 : t y ∈ 𝓝 ((B (0 : E)) y) := ht_mem y
    rw [map_zero, LinearMap.zero_apply] at ht0
    have hsub_cont : Continuous fun p : 𝕜 × 𝕜 ↦ p.1 - p.2 := continuous_sub
    have hnhds : {p : 𝕜 × 𝕜 | p.1 - p.2 ∈ t y} ∈ 𝓝 (l, l) :=
      hsub_cont.continuousAt.preimage_mem_nhds (by simpa only [sub_self] using ht0)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    obtain ⟨W₁, hW₁, W₂, hW₂, hW_sub⟩ := hnhds
    refine ⟨(fun n ↦ B (x n) y) ⁻¹' (W₁ ∩ W₂),
      Filter.inter_mem (hl hW₁) (hl hW₂), fun n hn m hm ↦ ?_⟩
    exact hW_sub (Set.mk_mem_prod hn.1 hm.2)
  choose! A hA_mem hA_diff using hcoord
  refine ⟨⋂ y ∈ s, A y, (Filter.biInter_mem hs_fin).mpr fun y hy ↦ hA_mem y hy, ?_⟩
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
  apply hVU
  apply ht_sub
  intro y hy
  have heval : B ((toWeakBilin B) (x n) - (toWeakBilin B) (x m)) y = B (x n) y - B (x m) y := by
    change B (x n - x m) y = B (x n) y - B (x m) y
    rw [map_sub, LinearMap.sub_apply]
  dsimp only
  rw [heval]
  exact hA_diff y hy n (Set.mem_iInter₂.mp hn y hy) m (Set.mem_iInter₂.mp hm y hy)

/-! ### Section 5: The subspace `c(F) ⊆ ℓ_∞`, `(ℓ₁, σ(ℓ₁, E))`, and modulus sequential failure -/

/-- The classical subspace `c₀(ℕ, 𝕜)` inside `ℓ_∞(ℕ, 𝕜)` (`lp (fun _ : ℕ ↦ 𝕜) ∞`), consisting of
bounded scalar sequences tending to `0` along `Filter.atTop`. -/
def zeroAtInftySubmodule (𝕜 : Type*) [NormedField 𝕜] : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) where
  carrier :=
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞ | Filter.Tendsto (fun n : ℕ ↦ (y : ℕ → 𝕜) n) Filter.atTop (𝓝 0)}
  zero_mem' := by
    change Filter.Tendsto (fun n : ℕ ↦ ((0 : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n) Filter.atTop (𝓝 0)
    simp
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    change Filter.Tendsto (fun n : ℕ ↦ ((y₁ + y₂ : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n)
      Filter.atTop (𝓝 0)
    simpa only [lp.coeFn_add, Pi.add_apply, add_zero] using hy₁.add hy₂
  smul_mem' c y hy := by
    change Filter.Tendsto (fun n : ℕ ↦ ((c • y : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n)
      Filter.atTop (𝓝 0)
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_zero] using hy.const_mul c

/-- Membership characterization for `zeroAtInftySubmodule`. -/
@[simp, grind =]
theorem mem_zeroAtInftySubmodule_iff {𝕜 : Type*} [NormedField 𝕜] {y : lp (fun _ : ℕ ↦ 𝕜) ∞} :
    y ∈ zeroAtInftySubmodule 𝕜 ↔ Filter.Tendsto (fun n : ℕ ↦ (y : ℕ → 𝕜) n) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- Every coordinate vector `lp.single ∞ k c` belongs to `zeroAtInftySubmodule 𝕜`. -/
theorem single_mem_zeroAtInftySubmodule (𝕜 : Type*) [NormedField 𝕜] (k : ℕ) (c : 𝕜) :
    lp.single ∞ k c ∈ zeroAtInftySubmodule 𝕜 := by
  rw [mem_zeroAtInftySubmodule_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop k] with n hn
  simp [lp.single_apply, Pi.single_eq_of_ne hn.ne']

/-- The linear subspace `c(F)` of `ℓ_∞(ℕ, 𝕜)` (`lp (fun _ : ℕ ↦ 𝕜) ∞`), consisting of all bounded
scalar sequences that converge along a filter `F` on `ℕ`. -/
def boundedFilterConvSubmodule (𝕜 : Type*) [NormedField 𝕜] (F : Filter ℕ) :
    Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞) where
  carrier :=
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞ | ∃ l : 𝕜, Filter.Tendsto (fun n : ℕ ↦ (y : ℕ → 𝕜) n) F (𝓝 l)}
  zero_mem' := ⟨0, by
    change Filter.Tendsto (fun n : ℕ ↦ ((0 : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n) F (𝓝 0)
    have h0 : (fun n : ℕ ↦ ((0 : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n) = fun _ ↦ (0 : 𝕜) := by
      ext n; simp
    rw [h0]
    exact tendsto_const_nhds⟩
  add_mem' {y₁ y₂} := fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ ↦ ⟨l₁ + l₂, by
    change Filter.Tendsto (fun n : ℕ ↦ ((y₁ + y₂ : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n) F
      (𝓝 (l₁ + l₂))
    simpa only [lp.coeFn_add, Pi.add_apply] using hl₁.add hl₂⟩
  smul_mem' c y := fun ⟨l, hl⟩ ↦ ⟨c * l, by
    change Filter.Tendsto (fun n : ℕ ↦ ((c • y : lp (fun _ : ℕ ↦ 𝕜) ∞) : ℕ → 𝕜) n) F
      (𝓝 (c * l))
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hl.const_mul c⟩

/-- Membership characterization for `boundedFilterConvSubmodule`. -/
@[simp, grind =]
theorem mem_boundedFilterConvSubmodule_iff {𝕜 : Type*} [NormedField 𝕜] {F : Filter ℕ}
    {y : lp (fun _ : ℕ ↦ 𝕜) ∞} :
    y ∈ boundedFilterConvSubmodule 𝕜 F ↔
      ∃ l : 𝕜, Filter.Tendsto (fun n : ℕ ↦ (y : ℕ → 𝕜) n) F (𝓝 l) :=
  Iff.rfl

/-- Every constant bounded sequence belongs to `boundedFilterConvSubmodule 𝕜 F`. -/
theorem const_mem_boundedFilterConvSubmodule (𝕜 : Type*) [NormedField 𝕜] (F : Filter ℕ) (c : 𝕜) :
    (⟨fun _ : ℕ ↦ c, memℓp_infty ⟨‖c‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩ :
      lp (fun _ : ℕ ↦ 𝕜) ∞) ∈ boundedFilterConvSubmodule 𝕜 F :=
  ⟨c, tendsto_const_nhds⟩

/-- Inclusion `c₀ ⊆ c(atTop)` inside `ℓ_∞(ℕ, 𝕜)`. -/
theorem zeroAtInftySubmodule_le_boundedFilterConvSubmodule_atTop (𝕜 : Type*) [NormedField 𝕜] :
    zeroAtInftySubmodule 𝕜 ≤ boundedFilterConvSubmodule 𝕜 Filter.atTop :=
  fun _ hy ↦ ⟨0, hy⟩

/-- Antitonicity of `boundedFilterConvSubmodule` in Lean's filter refinement order: if `F₂ ≤ F₁`
(`F₁.sets ⊆ F₂.sets`), then `boundedFilterConvSubmodule 𝕜 F₁ ≤ boundedFilterConvSubmodule 𝕜 F₂`. -/
theorem boundedFilterConvSubmodule_anti (𝕜 : Type*) [NormedField 𝕜] {F₁ F₂ : Filter ℕ}
    (h : F₂ ≤ F₁) :
    boundedFilterConvSubmodule 𝕜 F₁ ≤ boundedFilterConvSubmodule 𝕜 F₂ :=
  fun _ ⟨l, hl⟩ ↦ ⟨l, hl.mono_left h⟩

/-- Inclusion `c(atTop) ⊆ c(F)` for every free filter `F` on `ℕ`. -/
theorem boundedFilterConvSubmodule_atTop_le_of_isFree (𝕜 : Type*) [NormedField 𝕜] {F : Filter ℕ}
    (hF : F.IsFree) :
    boundedFilterConvSubmodule 𝕜 Filter.atTop ≤ boundedFilterConvSubmodule 𝕜 F :=
  boundedFilterConvSubmodule_anti 𝕜 hF.le_atTop

/-- Inclusion `c₀ ⊆ c(F)` for every free filter `F` on `ℕ`. -/
theorem zeroAtInftySubmodule_le_boundedFilterConvSubmodule_of_isFree (𝕜 : Type*) [NormedField 𝕜]
    {F : Filter ℕ} (hF : F.IsFree) :
    zeroAtInftySubmodule 𝕜 ≤ boundedFilterConvSubmodule 𝕜 F :=
  (zeroAtInftySubmodule_le_boundedFilterConvSubmodule_atTop 𝕜).trans
    (boundedFilterConvSubmodule_atTop_le_of_isFree 𝕜 hF)

/-- For every ultrafilter `U` on `ℕ` over a proper normed field `𝕜` (in particular `[RCLike 𝕜]`),
every bounded sequence converges over `U`, so `boundedFilterConvSubmodule 𝕜 (U : Filter ℕ) = ⊤`. -/
@[simp]
theorem boundedFilterConvSubmodule_ultrafilter_eq_top (𝕜 : Type*) [NormedField 𝕜] [ProperSpace 𝕜]
    (U : Ultrafilter ℕ) :
    boundedFilterConvSubmodule 𝕜 (U : Filter ℕ) = ⊤ :=
  eq_top_iff.mpr fun y _ ↦ ⟨(U : Filter ℕ).limUnder y, lp.tendsto_limUnder_ultrafilter U y⟩

/-- The canonical scalar series pairing `(z, y) ↦ ∑' n : ℕ, y n * z n` between `ℓ₁(ℕ, 𝕜)` and
`ℓ_∞(ℕ, 𝕜)`. -/
noncomputable def lpOneInftyPairing (𝕜 : Type*) [RCLike 𝕜] :
    lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) ∞ →ₗ[𝕜] 𝕜 :=
  ((ContinuousLinearMap.coeLM 𝕜).comp
    (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).toLinearEquiv.toLinearMap).flip

/-- Evaluation of `lpOneInftyPairing` as `∑' n : ℕ, y n * z n`. -/
@[simp, grind =]
theorem lpOneInftyPairing_apply (𝕜 : Type*) [RCLike 𝕜] (z : lp (fun _ : ℕ ↦ 𝕜) 1)
    (y : lp (fun _ : ℕ ↦ 𝕜) ∞) :
    lpOneInftyPairing 𝕜 z y = ∑' n : ℕ, y n * z n :=
  lp.dualEquiv_apply ENNReal.one_ne_top y z

/-- Restricted bilinear pairing `(z, y) ↦ ∑' n : ℕ, (y.1 : ℕ → 𝕜) n * z n` between `ℓ₁(ℕ, 𝕜)` and
any linear subspace `E ⊆ ℓ_∞(ℕ, 𝕜)`, whose associated `WeakBilin` space models `(ℓ₁, σ(ℓ₁, E))`. -/
noncomputable def lpOneSubspacePairing {𝕜 : Type*} [RCLike 𝕜]
    (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] E →ₗ[𝕜] 𝕜 :=
  (lpOneInftyPairing 𝕜).compl₂ E.subtype

/-- Evaluation of `lpOneSubspacePairing E` at `z ∈ ℓ₁` and `y ∈ E`. -/
@[simp, grind =]
theorem lpOneSubspacePairing_apply {𝕜 : Type*} [RCLike 𝕜]
    (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (z : lp (fun _ : ℕ ↦ 𝕜) 1) (y : E) :
    lpOneSubspacePairing E z y = ∑' n : ℕ, (y.1 : ℕ → 𝕜) n * z n :=
  lp.dualEquiv_apply ENNReal.one_ne_top y.1 z

/-- Evaluating `lpOneSubspacePairing E` on a unit coordinate vector `lp.single 1 n c` returns
`(y.1 : ℕ → 𝕜) n * c`. -/
theorem lpOneSubspacePairing_single_left {𝕜 : Type*} [RCLike 𝕜]
    (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (n : ℕ) (c : 𝕜) (y : E) :
    lpOneSubspacePairing E (lp.single 1 n c) y = (y.1 : ℕ → 𝕜) n * c := by
  change lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y.1 (lp.single 1 n c) = (y.1 : ℕ → 𝕜) n * c
  exact lp.dualEquiv_apply_single ENNReal.one_ne_top y.1 n c

/-- Continuous linear map from the Banach space `ℓ₁(ℕ, 𝕜)` into `(ℓ₁, σ(ℓ₁, E))`
(`WeakBilin (lpOneSubspacePairing E)`). -/
noncomputable def toLpOneSubspaceWeakCLM {𝕜 : Type*} [RCLike 𝕜]
    (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :
    lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] WeakBilin (lpOneSubspacePairing E) where
  toLinearMap := (toWeakBilin (lpOneSubspacePairing E)).toLinearMap
  cont := WeakBilin.continuous_of_continuous_eval _ fun y ↦ by
    have hfn : (fun z : lp (fun _ : ℕ ↦ 𝕜) 1 ↦
        lpOneSubspacePairing E ((toWeakBilin (lpOneSubspacePairing E)).symm
          (toWeakBilin (lpOneSubspacePairing E) z)) y) =
        fun z : lp (fun _ : ℕ ↦ 𝕜) 1 ↦ lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y.1 z := by
      ext z
      exact (lpOneSubspacePairing_apply E z y).trans
        (lp.dualEquiv_apply ENNReal.one_ne_top y.1 z).symm
    change Continuous (fun z : lp (fun _ : ℕ ↦ 𝕜) 1 ↦
        lpOneSubspacePairing E ((toWeakBilin (lpOneSubspacePairing E)).symm
          (toWeakBilin (lpOneSubspacePairing E) z)) y)
    rw [hfn]
    exact (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y.1).continuous

private lemma toLpOneSubspaceWeakCLM_apply {𝕜 : Type*} [RCLike 𝕜]
    (E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) (z : lp (fun _ : ℕ ↦ 𝕜) 1) :
    toLpOneSubspaceWeakCLM E z = toWeakBilin (lpOneSubspacePairing E) z :=
  rfl

/-- Whenever `c₀ ⊆ E ⊆ ℓ_∞`, `(ℓ₁, σ(ℓ₁, E))` (`WeakBilin (lpOneSubspacePairing E)`) is Hausdorff
(`T2Space`). -/
theorem t2Space_weakBilin_lpOneSubspacePairing {𝕜 : Type*} [RCLike 𝕜]
    {E : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)} (hE : zeroAtInftySubmodule 𝕜 ≤ E) :
    T2Space (WeakBilin (lpOneSubspacePairing E)) := by
  refine (WeakBilin.isEmbedding (B := lpOneSubspacePairing E) fun z₁ z₂ h ↦ ?_).t2Space
  refine lp.ext (funext fun k ↦ ?_)
  let yk : E := ⟨lp.single ∞ k (1 : 𝕜), hE (single_mem_zeroAtInftySubmodule 𝕜 k 1)⟩
  have hk := DFunLike.congr_fun h yk
  simpa [lpOneSubspacePairing_apply, yk, lp.single_apply, Pi.single_apply] using hk

/-- Canonical continuous linear equivalence identifying `WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1)` with
`WeakBilin (lpOneSubspacePairing (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)))` (`(ℓ₁, σ(ℓ₁, ℓ_∞))`) via
the duality `lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top`. -/
noncomputable def weakSpaceLpOneEquivWeakBilinTop (𝕜 : Type*) [RCLike 𝕜] :
    WeakSpace 𝕜 (lp (fun _ : ℕ ↦ 𝕜) 1) ≃L[𝕜]
      WeakBilin (lpOneSubspacePairing (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))) := by
  let L1 := lp (fun _ : ℕ ↦ 𝕜) 1
  let Btop := lpOneSubspacePairing (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞))
  let linEq : WeakSpace 𝕜 L1 ≃ₗ[𝕜] WeakBilin Btop :=
    (toWeakSpace 𝕜 L1).symm.trans (toWeakBilin Btop)
  have hcont_fwd : Continuous linEq :=
    WeakBilin.continuous_of_continuous_eval Btop fun y ↦ by
      let f : StrongDual 𝕜 L1 := lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y.1
      have hfn : (fun w : WeakSpace 𝕜 L1 ↦ Btop (linEq w) y) =
          fun w : WeakSpace 𝕜 L1 ↦ topDualPairing 𝕜 L1 f ((toWeakSpace 𝕜 L1).symm w) := by
        ext w
        change lpOneSubspacePairing _ ((toWeakSpace 𝕜 L1).symm w) y =
          lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top y.1 ((toWeakSpace 𝕜 L1).symm w)
        exact (lpOneSubspacePairing_apply _ ((toWeakSpace 𝕜 L1).symm w) y).trans
          (lp.dualEquiv_apply ENNReal.one_ne_top y.1 ((toWeakSpace 𝕜 L1).symm w)).symm
      rw [hfn]
      exact WeakBilin.eval_continuous (topDualPairing 𝕜 L1).flip f
  have hcont_inv : Continuous linEq.symm :=
    continuous_iff_continuousAt.mpr fun w ↦ by
      change ContinuousAt (fun u : WeakBilin Btop ↦ toWeakSpace 𝕜 L1 ((toWeakBilin Btop).symm u)) w
      refine TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦ ?_
      let y : (⊤ : Submodule 𝕜 (lp (fun _ : ℕ ↦ 𝕜) ∞)) :=
        ⟨(lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f, trivial⟩
      have hfn : (fun u : WeakBilin Btop ↦ f ((toWeakBilin Btop).symm u)) =
          fun u : WeakBilin Btop ↦ Btop u y := by
        ext u
        change f ((toWeakBilin Btop).symm u) =
          lpOneSubspacePairing _ ((toWeakBilin Btop).symm u) y
        rw [lpOneSubspacePairing_apply,
          ← lp.dualEquiv_apply ENNReal.one_ne_top y.1 ((toWeakBilin Btop).symm u)]
        change f ((toWeakBilin Btop).symm u) =
          (lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top)
            ((lp.dualEquiv 𝕜 ℕ ∞ 1 ENNReal.one_ne_top).symm f) ((toWeakBilin Btop).symm u)
        rw [LinearIsometryEquiv.apply_symm_apply]
      rw [hfn, congrFun hfn w]
      exact (WeakBilin.eval_continuous Btop y).continuousAt.tendsto
  exact
    { toLinearEquiv := linEq
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_inv }

/-- For `[RCLike 𝕜]` and every free filter `F` on `ℕ`, the Hausdorff locally convex space
`(ℓ₁, σ(ℓ₁, c(F)))` (`WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 F))`) is not
boundedly complete over `F`: the unit basis `(e_n)` is norm-bounded (hence von Neumann bounded) and
Cauchy over `F` because `⟨e_n, y⟩ = y_n` converges along `F` for every `y ∈ c(F)`, yet any limit
`z ∈ ℓ₁` must vanish coordinatewise against `c₀ ⊆ c(F)` while pairing to `1` against the constant
sequence `1 ∈ c(F)`. -/
theorem not_isBoundedlyCompleteOver_lpOne_boundedFilterConvSubmodule (𝕜 : Type*) [RCLike 𝕜]
    {F : Filter ℕ} (hF : F.IsFree) :
    ¬ IsBoundedlyCompleteOver 𝕜 F
        (WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 F))) := by
  have : F.NeBot := hF.neBot
  intro hcompl
  let E := boundedFilterConvSubmodule 𝕜 F
  let B := lpOneSubspacePairing E
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun n ↦ lp.single 1 n (1 : 𝕜)
  have he_norm : Bornology.IsBounded (Set.range e) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [e, lp.norm_single zero_lt_one]
  have he_vbdd : Bornology.IsVonNBounded 𝕜 (Set.range (fun n : ℕ ↦ toWeakBilin B (e n))) := by
    have hrng : Set.range (fun n : ℕ ↦ toWeakBilin B (e n)) =
        toLpOneSubspaceWeakCLM E '' Set.range e := by
      ext v
      simp only [Set.mem_range, Set.mem_image, toLpOneSubspaceWeakCLM_apply]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩
    rw [hrng]
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr he_norm).image (toLpOneSubspaceWeakCLM E)
  have he_cauchy : IsFilterCauchySeq F (fun n : ℕ ↦ toWeakBilin B (e n)) := by
    refine isFilterCauchySeq_weakBilin_of_forall_tendsto B fun y ↦ ?_
    obtain ⟨l, hl⟩ := mem_boundedFilterConvSubmodule_iff.mp y.2
    refine ⟨l, hl.congr fun n ↦ ?_⟩
    change (y.1 : ℕ → 𝕜) n = lpOneSubspacePairing E (lp.single 1 n (1 : 𝕜)) y
    rw [lpOneSubspacePairing_single_left, mul_one]
  obtain ⟨w, hw⟩ := hcompl (fun n : ℕ ↦ toWeakBilin B (e n)) he_vbdd he_cauchy
  let z : lp (fun _ : ℕ ↦ 𝕜) 1 := (toWeakBilin B).symm w
  have hw' : Filter.Tendsto (fun n : ℕ ↦ toWeakBilin B (e n)) F (𝓝 (toWeakBilin B z)) := hw
  have hw_eval := (tendsto_weakBilin_iff_forall_eval B).mp hw'
  have hc0_le : zeroAtInftySubmodule 𝕜 ≤ E :=
    zeroAtInftySubmodule_le_boundedFilterConvSubmodule_of_isFree 𝕜 hF
  have hz_coord : ∀ k : ℕ, z k = 0 := by
    intro k
    let yk : E := ⟨lp.single ∞ k (1 : 𝕜), hc0_le (single_mem_zeroAtInftySubmodule 𝕜 k 1)⟩
    have hyk_zero : Filter.Tendsto (fun n : ℕ ↦ (yk.1 : ℕ → 𝕜) n) F (𝓝 0) :=
      (single_mem_zeroAtInftySubmodule 𝕜 k 1).mono_left hF.le_atTop
    have hzk_lim : Filter.Tendsto (fun n : ℕ ↦ B (e n) yk) F (𝓝 (B z yk)) := hw_eval yk
    have h0_lim : Filter.Tendsto (fun n : ℕ ↦ B (e n) yk) F (𝓝 (0 : 𝕜)) := by
      refine hyk_zero.congr fun n ↦ ?_
      change (yk.1 : ℕ → 𝕜) n = lpOneSubspacePairing E (lp.single 1 n (1 : 𝕜)) yk
      rw [lpOneSubspacePairing_single_left, mul_one]
    have hzk_eq : B z yk = z k := by
      simp [B, yk, lpOneSubspacePairing_apply, lp.single_apply, Pi.single_apply]
    exact hzk_eq ▸ tendsto_nhds_unique hzk_lim h0_lim
  have hz0 : z = 0 := lp.ext (funext hz_coord)
  let yOne : E := ⟨⟨fun _ : ℕ ↦ (1 : 𝕜), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩,
    const_mem_boundedFilterConvSubmodule 𝕜 F 1⟩
  have h1_lim : Filter.Tendsto (fun n : ℕ ↦ B (e n) yOne) F (𝓝 (1 : 𝕜)) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_
    change (1 : 𝕜) = lpOneSubspacePairing E (lp.single 1 n (1 : 𝕜)) yOne
    rw [lpOneSubspacePairing_single_left, mul_one]
  have hz_lim : Filter.Tendsto (fun n : ℕ ↦ B (e n) yOne) F (𝓝 (0 : 𝕜)) := by
    have hz_app : B z yOne = 0 := by rw [hz0, map_zero]; rfl
    exact hz_app ▸ hw_eval yOne
  exact one_ne_zero (tendsto_nhds_unique h1_lim hz_lim)

/-- For `[RCLike 𝕜]` and every free filter `F` on `ℕ`, `(ℓ₁, σ(ℓ₁, c(F)))` is not complete over
`F`. -/
theorem not_isCompleteOver_lpOne_boundedFilterConvSubmodule (𝕜 : Type*) [RCLike 𝕜] {F : Filter ℕ}
    (hF : F.IsFree) :
    ¬ IsCompleteOver F
        (WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 F))) :=
  fun hc ↦ not_isBoundedlyCompleteOver_lpOne_boundedFilterConvSubmodule 𝕜 hF
    (hc.isBoundedlyCompleteOver 𝕜)

/-- For `[RCLike 𝕜]` and every unbounded modulus function `f`, the space
`(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))`
(`WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 (modulusFilter f hf)))`) is not
boundedly sequentially complete. -/
theorem not_isBoundedlySeqComplete_lpOne_modulusFilter (𝕜 : Type*) [RCLike 𝕜]
    (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    ¬ IsBoundedlySeqComplete 𝕜
        (WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 (modulusFilter f hf)))) := by
  intro hseq
  let F := modulusFilter f hf
  have hF_free : F.IsFree := isFree_modulusFilter f hf
  let E := boundedFilterConvSubmodule 𝕜 F
  let B := lpOneSubspacePairing E
  let e : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := fun k ↦ lp.single 1 k (1 : 𝕜)
  let x : ℕ → lp (fun _ : ℕ ↦ 𝕜) 1 := cesaroAvg e
  have hx_norm : Bornology.IsBounded (Set.range x) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases eq_or_ne n 0 with rfl | hn
    · simp [x, e, lp.norm_single zero_lt_one]
    · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
      rw [show x n = cesaroAvg e n from rfl, cesaroAvg_of_pos e (Nat.pos_of_ne_zero hn),
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * ‖∑ k ∈ Finset.Icc 1 n, e k‖
          ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 n, ‖e k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ * ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [e, lp.norm_single zero_lt_one]
        _ = 1 := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn_pos.ne']
  have hx_vbdd : Bornology.IsVonNBounded 𝕜 (Set.range (fun n : ℕ ↦ toWeakBilin B (x n))) := by
    have hrng : Set.range (fun n : ℕ ↦ toWeakBilin B (x n)) =
        toLpOneSubspaceWeakCLM E '' Set.range x := by
      ext v
      simp only [Set.mem_range, Set.mem_image, toLpOneSubspaceWeakCLM_apply]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨x n, ⟨n, rfl⟩, hn⟩, fun ⟨_, ⟨n, rfl⟩, hn⟩ ↦ ⟨n, hn⟩⟩
    rw [hrng]
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr hx_norm).image (toLpOneSubspaceWeakCLM E)
  have hx_pair : ∀ (y : E) {n : ℕ}, 1 ≤ n → B (x n) y = cesaroAvg (fun k : ℕ ↦ y.1 k) n := by
    intro y n hn1
    let g : lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[ℝ] 𝕜 := (B.flip y).restrictScalars ℝ
    change g (cesaroAvg e n) = cesaroAvg (fun k : ℕ ↦ y.1 k) n
    rw [cesaroAvg_of_pos e hn1, cesaroAvg_of_pos _ hn1, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change lpOneSubspacePairing E (lp.single 1 k (1 : 𝕜)) y = y.1 k
    rw [lpOneSubspacePairing_single_left, mul_one]
  have hx_cauchy : IsFilterCauchySeq Filter.atTop (fun n : ℕ ↦ toWeakBilin B (x n)) := by
    refine isFilterCauchySeq_weakBilin_of_forall_tendsto B fun y ↦ ?_
    obtain ⟨l, hlF⟩ := mem_boundedFilterConvSubmodule_iff.mp y.2
    have hl_stat : Filter.Tendsto (fun k : ℕ ↦ y.1 k) statisticalFilter (𝓝 l) :=
      hlF.mono_left (statisticalFilter_le_modulusFilter f hf)
    have hvbdd_y : Bornology.IsVonNBounded 𝕜 (Set.range (fun k : ℕ ↦ y.1 k)) :=
      (NormedSpace.isVonNBounded_iff 𝕜).mpr (lp.isBounded_range y.1)
    have hstat_cauchy : IsFilterCauchySeq statisticalFilter (fun k : ℕ ↦ y.1 k) :=
      isFilterCauchySeq_iff.mpr
        (isTVSCauchy_iff_cauchy_of_isUniformAddGroup.mpr hl_stat.cauchy_map)
    have hces_cauchy : CauchySeq (cesaroAvg (fun k : ℕ ↦ y.1 k)) :=
      isFilterCauchySeq_atTop_iff_cauchySeq_of_isUniformAddGroup.mp
        (isVonNBounded_and_cauchy_cesaroAvg hvbdd_y hstat_cauchy).2
    obtain ⟨l', hl'⟩ := cauchySeq_tendsto_of_complete hces_cauchy
    refine ⟨l', hl'.congr' ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    exact (hx_pair y hn1).symm
  obtain ⟨w, hw⟩ := hseq (fun n : ℕ ↦ toWeakBilin B (x n)) hx_vbdd hx_cauchy
  let z : lp (fun _ : ℕ ↦ 𝕜) 1 := (toWeakBilin B).symm w
  have hw' : Filter.Tendsto (fun n : ℕ ↦ toWeakBilin B (x n)) Filter.atTop (𝓝 (toWeakBilin B z)) :=
    hw
  have hw_eval := (tendsto_weakBilin_iff_forall_eval B).mp hw'
  have hc0_le : zeroAtInftySubmodule 𝕜 ≤ E :=
    zeroAtInftySubmodule_le_boundedFilterConvSubmodule_of_isFree 𝕜 hF_free
  have hz_coord : ∀ k : ℕ, z k = 0 := by
    intro k
    let yk : E := ⟨lp.single ∞ k (1 : 𝕜), hc0_le (single_mem_zeroAtInftySubmodule 𝕜 k 1)⟩
    have hsum_single : ∀ n : ℕ, k + 1 ≤ n →
        ∑ j ∈ Finset.Icc 1 n, (yk.1 : ℕ → 𝕜) j = (if 1 ≤ k then 1 else 0) := by
      intro n hn
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [nonpos_iff_eq_zero, one_ne_zero, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj0 : j ≠ 0 := by
          have hj1 := (Finset.mem_Icc.mp hj).1
          omega
        simp [yk, lp.single_apply, Pi.single_eq_of_ne hj0]
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
        have hk_icc : k ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hk1, Nat.le_of_succ_le hn⟩
        simp only [hk1, ↓reduceIte]
        rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ by simp [yk, lp.single_apply, Pi.single_eq_of_ne hjk])
          (fun hk_nmem ↦ (hk_nmem hk_icc).elim)]
        simp [yk, lp.single_apply]
    have hces_lim : Filter.Tendsto (fun n : ℕ ↦ B (x n) yk) Filter.atTop (𝓝 (0 : 𝕜)) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (if 1 ≤ k then (1 : 𝕜) else 0))
          Filter.atTop (𝓝 (0 : 𝕜)) := by
        simpa only [Function.comp_apply, zero_smul ℝ] using
          (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const
            (if 1 ≤ k then (1 : 𝕜) else 0)
      refine h0.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 1)] with n hn
      rw [hx_pair yk (by omega), cesaroAvg_of_pos _ (by omega), hsum_single n hn]
    have hzk_eq : B z yk = z k := by
      simp [B, yk, lpOneSubspacePairing_apply, lp.single_apply, Pi.single_apply]
    exact hzk_eq ▸ tendsto_nhds_unique (hw_eval yk) hces_lim
  have hz0 : z = 0 := lp.ext (funext hz_coord)
  let yOne : E := ⟨⟨fun _ : ℕ ↦ (1 : 𝕜), memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩,
    const_mem_boundedFilterConvSubmodule 𝕜 F 1⟩
  have h1_lim : Filter.Tendsto (fun n : ℕ ↦ B (x n) yOne) Filter.atTop (𝓝 (1 : 𝕜)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hcard : (Finset.Icc 1 n).card = n := by rw [Nat.card_Icc]; omega
    rw [hx_pair yOne hn1, cesaroAvg_of_pos _ hn1]
    have hsum1 : ∑ _k ∈ Finset.Icc 1 n, (yOne.1 : ℕ → 𝕜) _k = (n : ℝ) • (1 : 𝕜) := by
      simp [yOne, hcard, Nat.cast_smul_eq_nsmul]
    rw [hsum1, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul]
  have hz_lim : Filter.Tendsto (fun n : ℕ ↦ B (x n) yOne) Filter.atTop (𝓝 (0 : 𝕜)) := by
    have hz_app : B z yOne = 0 := by rw [hz0, map_zero]; rfl
    exact hz_app ▸ hw_eval yOne
  exact one_ne_zero (tendsto_nhds_unique h1_lim hz_lim)

/-- For `[RCLike 𝕜]` and every unbounded modulus function `f`, the space
`(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))`
(`WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 (modulusFilter f hf)))`) is not
sequentially complete. -/
theorem not_isSeqCompleteTVS_lpOne_modulusFilter (𝕜 : Type*) [RCLike 𝕜]
    (f : ℝ≥0 → ℝ≥0) (hf : Filter.IsUnboundedModulus f) :
    ¬ IsSeqCompleteTVS
        (WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule 𝕜 (modulusFilter f hf)))) :=
  fun hseq ↦ not_isBoundedlySeqComplete_lpOne_modulusFilter 𝕜 f hf (hseq.isBoundedlySeqComplete 𝕜)

/-- Real specialization: for every unbounded modulus function `f`, the real Hausdorff locally convex
space `(ℓ₁, σ(ℓ₁, c(F_{f\text{-st}})))` is not sequentially complete. -/
theorem not_isSeqCompleteTVS_lpOne_modulusFilter_real (f : ℝ≥0 → ℝ≥0)
    (hf : Filter.IsUnboundedModulus f) :
    ¬ IsSeqCompleteTVS
        (WeakBilin (lpOneSubspacePairing (boundedFilterConvSubmodule ℝ (modulusFilter f hf)))) :=
  not_isSeqCompleteTVS_lpOne_modulusFilter ℝ f hf

end Papers.arxiv_2106_15192
