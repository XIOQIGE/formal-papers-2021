module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongyang Chen, Tomasz Kania, Yingbin Ruan,
   "Quantifying properties ($K$) and ($\mu^{s}$)", arXiv:2102.00857,
   https://arxiv.org/abs/2102.00857. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# James's Distortion Theorems for `c₀` and `ℓ₁`

This module formalizes R. C. James's distortion theorems for isomorphic embeddings of `c₀`
(`C₀(ℕ, 𝕜)`) and `ℓ₁` (`lp (fun _ : ℕ ↦ 𝕜) 1`) into a Banach space `X` over `[RCLike 𝕜]`,
together with the real-to-`RCLike` `ℓ₁`-distortion boost needed for the Bourgain–Pfitzner
convex-block compactness theorem.

## Main results

* `james_c0_distortion_blocks` and `james_c0_distortion`: James's `c₀`-distortion theorem.
* `james_l1_distortion_finset` and `james_l1_distortion`: James's `ℓ₁`-distortion theorem.
* `clm_lp_one_of_seq_lower_bound`: construction of a bounded linear map out of `ℓ₁` from a
  uniformly bounded sequence with a finite-sum `ℓ₁` lower bound.
* `exists_clm_lp_one_lower_bound_of_real_l1_lower_bound`: upgrading a real `ℓ₁` lower bound on
  a bounded sequence in `X` to a `𝕜`-linear isomorphic embedding of `ℓ₁` into `X`.

## Source correspondence

- `main.tex:323-325`: James's `c₀`-distortion theorem (via `[DRT]`/`[DF]`).
- `main.tex:490-491`: James's `ℓ₁`-distortion theorem.
- `main.tex:549-552`: real-to-`RCLike` `ℓ₁` boost for Bourgain–Pfitzner.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_00857

open Bornology Filter Metric Set Topology
open scoped BigOperators ZeroAtInfty

section SharedBlockHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma disjoint_of_seq_blocks (M : ℕ) (pickS : ℕ → Finset ℕ)
    (hge : ∀ m, ∀ i ∈ pickS m, m ≤ i) :
    let mSeq : ℕ → ℕ := Nat.rec M (fun _ prev ↦ max prev ((pickS prev).sup Nat.succ))
    let s : ℕ → Finset ℕ := fun n ↦ pickS (mSeq n)
    (∀ n, ∀ i ∈ s n, M ≤ i) ∧ (∀ j k, j ≠ k → Disjoint (s j) (s k)) := by
  intro mSeq s
  have hmSeq_mono : Monotone mSeq := monotone_nat_of_le_succ fun n ↦ le_max_left _ _
  refine ⟨fun n i hi ↦ (hmSeq_mono (Nat.zero_le n)).trans (hge (mSeq n) i hi), ?_⟩
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (s j) (s k) := fun {j k} hjk ↦
    Finset.disjoint_left.2 fun i hij hik ↦ by
      have hi1 : i < mSeq (j + 1) :=
        Nat.lt_of_succ_le ((Finset.le_sup (f := Nat.succ) hij).trans (le_max_right _ _))
      have hi2 : mSeq k ≤ i := hge (mSeq k) i hik
      have hmle : mSeq (j + 1) ≤ mSeq k := hmSeq_mono hjk
      omega
  exact fun j k hjk ↦ (lt_or_gt_of_ne hjk).elim hlt fun h ↦ (hlt h).symm

private lemma block_biUnion_coeff_and_sum (s : ℕ → Finset ℕ)
    (hdisj : ∀ j k, j ≠ k → Disjoint (s j) (s k)) (a : ℕ → ℕ → 𝕜) (F : Finset ℕ)
    (b : ℕ → 𝕜) (x : ℕ → X) :
    let aBig : ℕ → 𝕜 := fun i ↦ ∑ j ∈ F, if i ∈ s j then b j * a j i else 0
    (∀ k ∈ F, ∀ i ∈ s k, aBig i = b k * a k i) ∧
      (∑ j ∈ F, b j • ∑ i ∈ s j, a j i • x i) = ∑ i ∈ F.biUnion s, aBig i • x i := by
  classical
  intro aBig
  have haBig : ∀ k ∈ F, ∀ i ∈ s k, aBig i = b k * a k i := fun k hkF i hik ↦ by
    dsimp only [aBig]; rw [Finset.sum_eq_single k]
    · simp [hik]
    · intro j _ hjk; simp [Finset.disjoint_left.1 (hdisj k j hjk.symm) hik]
    · exact fun hk' ↦ False.elim (hk' hkF)
  refine ⟨haBig, ?_⟩
  rw [Finset.sum_biUnion fun j _ k _ hjk ↦ hdisj j k hjk]
  refine Finset.sum_congr rfl fun k hkF ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hik ↦ by rw [haBig k hkF i hik, mul_smul]

private lemma sum_smul_rescale (F : Finset ℕ) (b : ℕ → 𝕜) (z : ℕ → X) (s : ℝ) {a : ℝ}
    (ha : a ≠ 0) :
    ∑ j ∈ F, b j • (s : 𝕜) • z j =
      ((s * a : ℝ) : 𝕜) • ∑ j ∈ F, (((a⁻¹ : ℝ) : 𝕜) * b j) • z j := by
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul]; congr 1
  have hane : (a : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 ha
  simp_rw [RCLike.ofReal_mul, RCLike.ofReal_inv]; field_simp

end SharedBlockHelpers

section C0Distortion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma sum_smul_c0Single_eq (s : Finset ℕ) (b : ℕ → 𝕜) :
    (∑ j ∈ s, b j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)) =
      ∑ j ∈ s, ZeroAtInftyContinuousMap.single j (b j) :=
  Finset.sum_congr rfl fun j _ ↦ ZeroAtInftyContinuousMap.smul_single_one j (b j)

private lemma norm_sum_smul_c0Single_le (s : Finset ℕ) (b : ℕ → 𝕜) {R : ℝ} (hR : 0 ≤ R)
    (hb : ∀ j ∈ s, ‖b j‖ ≤ R) :
    ‖∑ j ∈ s, b j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ ≤ R := by
  rw [sum_smul_c0Single_eq]
  refine (ZeroAtInftyContinuousMap.norm_le hR).2 fun j ↦ ?_
  rw [ZeroAtInftyContinuousMap.sum_single_apply]
  split_ifs with hj <;> [exact hb j hj; simp [hR]]

private def c0DistortionSet (S : C₀(ℕ, 𝕜) →L[𝕜] X) (m : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (s : Finset ℕ) (a : ℕ → 𝕜), (∀ i ∈ s, m ≤ i) ∧ (∀ i ∈ s, ‖a i‖ ≤ 1) ∧
    r = ‖∑ i ∈ s, a i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))‖ }

private lemma c0DistortionSet_nonempty (S : C₀(ℕ, 𝕜) →L[𝕜] X) (m : ℕ) :
    (c0DistortionSet S m).Nonempty :=
  ⟨0, ∅, 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h),
    fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp⟩

private lemma c0DistortionSet_bddAbove (S : C₀(ℕ, 𝕜) →L[𝕜] X) (m : ℕ) :
    BddAbove (c0DistortionSet S m) := by
  refine ⟨‖S‖, ?_⟩; rintro _ ⟨s, a, _, ha, rfl⟩
  have hmap : (∑ i ∈ s, a i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))) =
      S (∑ i ∈ s, a i • ZeroAtInftyContinuousMap.single i (1 : 𝕜)) := by
    simp only [map_sum, map_smul]
  rw [hmap]
  exact (S.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg S) (norm_sum_smul_c0Single_le s a zero_le_one ha))

private lemma le_sSup_c0DistortionSet (S : C₀(ℕ, 𝕜) →L[𝕜] X) {c : ℝ}
    (hS : ∀ z : C₀(ℕ, 𝕜), c * ‖z‖ ≤ ‖S z‖) (m : ℕ) :
    c ≤ sSup (c0DistortionSet S m) := by
  have hmem : ‖S (ZeroAtInftyContinuousMap.single m (1 : 𝕜))‖ ∈ c0DistortionSet S m :=
    ⟨{m}, fun _ ↦ 1, fun i hi ↦ (Finset.mem_singleton.1 hi) ▸ le_rfl,
      fun _ _ ↦ by simp, by simp⟩
  have hle : c ≤ ‖S (ZeroAtInftyContinuousMap.single m (1 : 𝕜))‖ := by
    simpa [ZeroAtInftyContinuousMap.norm_single] using
      hS (ZeroAtInftyContinuousMap.single m (1 : 𝕜))
  exact hle.trans (le_csSup (c0DistortionSet_bddAbove S m) hmem)

private lemma c0_block_bounds (S : C₀(ℕ, 𝕜) →L[𝕜] X) (M : ℕ) (s : ℕ → Finset ℕ)
    (a : ℕ → ℕ → 𝕜) (hsM : ∀ n, ∀ i ∈ s n, M ≤ i) (ha : ∀ n, ∀ i ∈ s n, ‖a n i‖ ≤ 1)
    (hdisj : ∀ j k, j ≠ k → Disjoint (s j) (s k)) (F : Finset ℕ) (b : ℕ → 𝕜)
    (hb : ∀ j ∈ F, ‖b j‖ ≤ 1) :
    ‖∑ j ∈ F, b j • ∑ i ∈ s j, a j i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))‖ ≤
      sSup (c0DistortionSet S M) := by
  classical
  obtain ⟨haBig, hsum⟩ := block_biUnion_coeff_and_sum s hdisj a F b
    (fun i ↦ S (ZeroAtInftyContinuousMap.single i (1 : 𝕜)))
  rw [hsum]
  refine le_csSup (c0DistortionSet_bddAbove S M) ⟨F.biUnion s, _, ?_, ?_, rfl⟩
  · intro i hi; rcases Finset.mem_biUnion.1 hi with ⟨k, _, hik⟩; exact hsM k i hik
  · intro i hi; rcases Finset.mem_biUnion.1 hi with ⟨k, hkF, hik⟩
    have hval := haBig k hkF i hik; dsimp only at hval; rw [hval, norm_mul]
    exact (mul_le_mul (hb k hkF) (ha k i hik) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma c0_block_upper (S : C₀(ℕ, 𝕜) →L[𝕜] X) (M : ℕ) (hKM : 0 < sSup (c0DistortionSet S M))
    (s : ℕ → Finset ℕ) (a : ℕ → ℕ → 𝕜) (hsM : ∀ n, ∀ i ∈ s n, M ≤ i)
    (ha : ∀ n, ∀ i ∈ s n, ‖a n i‖ ≤ 1) (hdisj : ∀ j k, j ≠ k → Disjoint (s j) (s k))
    (F : Finset ℕ) (b : ℕ → 𝕜) {R : ℝ} (hR : 0 ≤ R) (hb : ∀ j ∈ F, ‖b j‖ ≤ R) :
    ‖∑ j ∈ F, b j • (((sSup (c0DistortionSet S M))⁻¹ : ℝ) : 𝕜) •
      ∑ i ∈ s j, a j i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))‖ ≤ R := by
  let K_M : ℝ := sSup (c0DistortionSet S M)
  let z : ℕ → X := fun j ↦ ∑ i ∈ s j, a j i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))
  rcases hR.eq_or_lt with rfl | hRpos
  · have hzero : ∀ j ∈ F, b j • ((K_M⁻¹ : ℝ) : 𝕜) • z j = 0 := fun j hj ↦ by
      simp [norm_eq_zero.1 (le_antisymm (hb j hj) (norm_nonneg _))]
    rw [Finset.sum_eq_zero hzero, norm_zero]
  · have hcoeff : ∀ j ∈ F, ‖((R⁻¹ : ℝ) : 𝕜) * b j‖ ≤ 1 := fun j hj ↦ by
      rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hRpos)]
      exact inv_mul_le_one_of_le₀ (hb j hj) hRpos.le
    have hbd := c0_block_bounds S M s a hsM ha hdisj F (fun j ↦ ((R⁻¹ : ℝ) : 𝕜) * b j) hcoeff
    rw [sum_smul_rescale F b z K_M⁻¹ hRpos.ne', norm_smul, RCLike.norm_ofReal,
      abs_of_pos (mul_pos (inv_pos.2 hKM) hRpos)]
    exact (mul_le_mul_of_nonneg_left hbd (mul_pos (inv_pos.2 hKM) hRpos).le).trans_eq
      (by field_simp [hKM.ne'])

/-- Finite-block form of James's `c₀`-distortion theorem: if `C₀(ℕ, 𝕜)` embeds isomorphically
into `X`, then for any `δ ∈ (0, 1)` there exists a sequence `(v n)` in `B_X` whose finite linear
combinations are `(1 - δ)`-equivalent to the `c₀` norm. -/
theorem james_c0_distortion_blocks (S : C₀(ℕ, 𝕜) →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hS : ∀ z : C₀(ℕ, 𝕜), c * ‖z‖ ≤ ‖S z‖) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ v : ℕ → X, (∀ n, ‖v n‖ ≤ 1) ∧
      ∀ (F : Finset ℕ) (b : ℕ → 𝕜),
        (1 - δ) * ‖∑ j ∈ F, b j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ ≤
          ‖∑ j ∈ F, b j • v j‖ ∧
        ‖∑ j ∈ F, b j • v j‖ ≤
          ‖∑ j ∈ F, b j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ := by
  classical
  let Km : ℕ → ℝ := fun m ↦ sSup (c0DistortionSet S m)
  have hKm_ge : ∀ m, c ≤ Km m := fun m ↦ le_sSup_c0DistortionSet S hS m
  let K : ℝ := ⨅ m, Km m
  have hK_pos : 0 < K := hc.trans_le (le_ciInf hKm_ge)
  have hK_le : ∀ m, K ≤ Km m := fun m ↦ ciInf_le ⟨c, by rintro _ ⟨m, rfl⟩; exact hKm_ge m⟩ m
  let r : ℝ := 1 - δ / 4
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have h2delta : 0 < 2 - δ := by linarith
  have hlt1 : 1 < 2 * r / (2 - δ) := (one_lt_div h2delta).2 (by dsimp [r]; linarith)
  obtain ⟨M, hM⟩ := exists_lt_of_ciInf_lt (lt_mul_of_one_lt_left hK_pos hlt1)
  have hKM_pos : 0 < Km M := hK_pos.trans_le (hK_le M)
  have hM_mul : (2 - δ) * Km M < 2 * r * K := by
    have h1 := mul_lt_mul_of_pos_left hM h2delta
    rwa [← mul_assoc, mul_div_cancel₀ _ h2delta.ne'] at h1
  have hstep : ∀ m : ℕ, ∃ (s : Finset ℕ) (a : ℕ → 𝕜),
      (∀ i ∈ s, m ≤ i) ∧ (∀ i ∈ s, ‖a i‖ ≤ 1) ∧
        r * K < ‖∑ i ∈ s, a i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))‖ := fun m ↦ by
    obtain ⟨_, ⟨s, a, hs, ha, rfl⟩, hlt⟩ :=
      (lt_csSup_iff (c0DistortionSet_bddAbove S m) (c0DistortionSet_nonempty S m)).1
        ((mul_lt_of_lt_one_left hK_pos hr_lt).trans_le (hK_le m))
    exact ⟨s, a, hs, ha, hlt⟩
  let pickS : ℕ → Finset ℕ := fun m ↦ Classical.choose (hstep m)
  let pickA : ℕ → ℕ → 𝕜 := fun m ↦ Classical.choose (Classical.choose_spec (hstep m))
  have hpick := fun m ↦ Classical.choose_spec (Classical.choose_spec (hstep m))
  let mSeq : ℕ → ℕ := Nat.rec M (fun _ prev ↦ max prev ((pickS prev).sup Nat.succ))
  let s : ℕ → Finset ℕ := fun n ↦ pickS (mSeq n)
  let a : ℕ → ℕ → 𝕜 := fun n ↦ pickA (mSeq n)
  obtain ⟨hsM, hdisj⟩ := disjoint_of_seq_blocks M pickS (fun m ↦ (hpick m).1)
  have ha : ∀ n, ∀ i ∈ s n, ‖a n i‖ ≤ 1 := fun n ↦ (hpick (mSeq n)).2.1
  let z : ℕ → X := fun n ↦ ∑ i ∈ s n, a n i • S (ZeroAtInftyContinuousMap.single i (1 : 𝕜))
  have hz_gt : ∀ n, r * K < ‖z n‖ := fun n ↦ (hpick (mSeq n)).2.2
  let v : ℕ → X := fun n ↦ (((Km M)⁻¹ : ℝ) : 𝕜) • z n
  refine ⟨v, fun n ↦ ?_, fun F b ↦ ?_⟩
  · simpa [v, z] using c0_block_upper S M hKM_pos s a hsM ha hdisj {n} (fun _ ↦ 1) zero_le_one
      (fun _ _ ↦ by simp)
  · let N : ℝ := ‖∑ j ∈ F, b j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖
    have hN_nonneg : 0 ≤ N := norm_nonneg _
    have hN_coeff : ∀ j ∈ F, ‖b j‖ ≤ N := fun j hj ↦ by
      have hcoe := ZeroAtInftyContinuousMap.norm_coe_le_norm
        (∑ k ∈ F, b k • ZeroAtInftyContinuousMap.single k (1 : 𝕜)) j
      simpa only [N, sum_smul_c0Single_eq, ZeroAtInftyContinuousMap.sum_single_apply,
        ite_eq_left hj] using hcoe
    refine ⟨?_, c0_block_upper S M hKM_pos s a hsM ha hdisj F b hN_nonneg hN_coeff⟩
    rcases hN_nonneg.eq_or_lt with hN0 | hNpos
    · change (1 - δ) * N ≤ _; rw [← hN0, mul_zero]; exact norm_nonneg _
    · have hFne : F.Nonempty := by
        by_contra hFempty; rw [Finset.not_nonempty_iff_eq_empty] at hFempty
        simp [N, hFempty] at hNpos
      obtain ⟨j₀, hj₀, hj₀_max⟩ := Finset.exists_max_image F (fun j ↦ ‖b j‖) hFne
      have hN_eq : N = ‖b j₀‖ :=
        le_antisymm (norm_sum_smul_c0Single_le F b (norm_nonneg _) hj₀_max) (hN_coeff j₀ hj₀)
      let b' : ℕ → 𝕜 := fun j ↦ ((N⁻¹ : ℝ) : 𝕜) * b j
      have hb' : ∀ j ∈ F, ‖b' j‖ ≤ 1 := fun j hj ↦ by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hNpos)]
        exact inv_mul_le_one_of_le₀ (hN_coeff j hj) hNpos.le
      have hb'j₀ : ‖b' j₀‖ = 1 := by
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hNpos), ← hN_eq,
          inv_mul_cancel₀ hNpos.ne']
      let u : X := b' j₀ • z j₀
      let w : X := ∑ j ∈ F.erase j₀, b' j • z j
      have huw_add : u + w = ∑ j ∈ F, b' j • z j := Finset.add_sum_erase F (fun j ↦ b' j • z j) hj₀
      have huw_sub : u - w = ∑ j ∈ F, (if j = j₀ then b' j else -b' j) • z j := by
        rw [← Finset.add_sum_erase F (fun j ↦ (if j = j₀ then b' j else -b' j) • z j) hj₀]
        simp only [ite_true, sub_eq_add_neg, w, u, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun j hj ↦ by
          rw [ite_eq_right (Finset.ne_of_mem_erase hj), neg_smul]
      have hle_sub : ‖u - w‖ ≤ Km M := huw_sub ▸ c0_block_bounds S M s a hsM ha hdisj F _
        fun j hj ↦ by split_ifs <;> simp [hb' j hj]
      have hu_gt : r * K < ‖u‖ := by dsimp only [u]; rw [norm_smul, hb'j₀, one_mul]; exact hz_gt j₀
      have hid : (2 : 𝕜) • u = (u + w) + (u - w) := by
        rw [← one_add_one_eq_two, add_smul, one_smul]; abel
      have h2u : 2 * ‖u‖ ≤ ‖u + w‖ + Km M := calc
        2 * ‖u‖ = ‖(2 : 𝕜) • u‖ := by rw [norm_smul (2 : 𝕜) u, RCLike.norm_two]
        _ = ‖(u + w) + (u - w)‖ := by rw [hid]
        _ ≤ ‖u + w‖ + Km M := (norm_add_le _ _).trans (add_le_add_right hle_sub _)
      have hlow_uw : (1 - δ) * Km M ≤ ‖u + w‖ := by linarith
      have hscale : ∑ j ∈ F, b j • v j = (((Km M)⁻¹ * N : ℝ) : 𝕜) • (u + w) := by
        simpa only [huw_add, v, b'] using sum_smul_rescale F b z (Km M)⁻¹ hNpos.ne'
      rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos (mul_pos (inv_pos.2 hKM_pos) hNpos)]
      calc (1 - δ) * N = ((Km M)⁻¹ * N) * ((1 - δ) * Km M) := by field_simp [hKM_pos.ne']
        _ ≤ ((Km M)⁻¹ * N) * ‖u + w‖ :=
          mul_le_mul_of_nonneg_left hlow_uw (mul_pos (inv_pos.2 hKM_pos) hNpos).le

/-- **James's `c₀`-distortion theorem**: if `C₀(ℕ, 𝕜)` embeds isomorphically into a Banach space
`X`, then for every `δ ∈ (0, 1)` there exists a continuous linear map `T : C₀(ℕ, 𝕜) →L[𝕜] X`
satisfying `(1 - δ) * ‖z‖ ≤ ‖T z‖ ≤ ‖z‖` for all `z : C₀(ℕ, 𝕜)`. -/
theorem james_c0_distortion [CompleteSpace X] (S : C₀(ℕ, 𝕜) →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hS : ∀ z : C₀(ℕ, 𝕜), c * ‖z‖ ≤ ‖S z‖) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ T : C₀(ℕ, 𝕜) →L[𝕜] X, ∀ z : C₀(ℕ, 𝕜), (1 - δ) * ‖z‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ ‖z‖ := by
  obtain ⟨v, _, hv⟩ := james_c0_distortion_blocks S hc hS hδ0 hδ1
  have hsummable : ∀ z : C₀(ℕ, 𝕜), Summable fun j ↦ z j • v j := fun z ↦ by
    rw [summable_iff_vanishing_norm]; intro ε hε
    have hfin : { j : ℕ | ¬‖z j‖ < ε / 2 }.Finite :=
      eventually_cofinite.1 (NormedAddGroup.tendsto_nhds_zero.1 z.tendsto_cofinite _ (half_pos hε))
    refine ⟨hfin.toFinset, fun t ht ↦ ?_⟩
    have hnorm_t := norm_sum_smul_c0Single_le t z (half_pos hε).le fun i hi ↦
      (not_not.1 fun hbad ↦ Finset.disjoint_left.1 ht hi (hfin.mem_toFinset.2 hbad)).le
    exact ((hv t z).2.trans hnorm_t).trans_lt (half_lt_self hε)
  let L : C₀(ℕ, 𝕜) →ₗ[𝕜] X :=
    { toFun := fun z ↦ ∑' j, z j • v j
      map_add' := fun z₁ z₂ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (hsummable z₁).tsum_add (hsummable z₂)
      map_smul' := fun a z ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsummable z).tsum_const_smul a }
  have hupper : ∀ z : C₀(ℕ, 𝕜), ‖L z‖ ≤ 1 * ‖z‖ := fun z ↦ by
    rw [one_mul]; refine le_of_tendsto (hsummable z).hasSum.norm (Eventually.of_forall fun s ↦ ?_)
    exact (hv s z).2.trans
      (norm_sum_smul_c0Single_le s z (norm_nonneg z) fun i _ ↦ z.norm_coe_le_norm i)
  refine ⟨L.mkContinuous 1 hupper, fun z ↦ ⟨?_, by simpa using hupper z⟩⟩
  obtain ⟨i₀, hi₀⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm z
  refine ge_of_tendsto (hsummable z).hasSum.norm
    ((Filter.eventually_atTop.2 ⟨{i₀}, fun s hs ↦ Finset.singleton_subset_iff.1 hs⟩).mono
      fun s his ↦ ?_)
  have hz_le : ‖z‖ ≤ ‖∑ j ∈ s, z j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)‖ := by
    have hcoe := ZeroAtInftyContinuousMap.norm_coe_le_norm
      (∑ j ∈ s, z j • ZeroAtInftyContinuousMap.single j (1 : 𝕜)) i₀
    rwa [sum_smul_c0Single_eq, ZeroAtInftyContinuousMap.sum_single_apply, ite_eq_left his, hi₀,
      ← sum_smul_c0Single_eq] at hcoe
  exact (mul_le_mul_of_nonneg_left hz_le (sub_nonneg.2 hδ1.le)).trans (hv s z).1

end C0Distortion

section L1Distortion

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private def l1DistortionSet (S : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X) (m : ℕ) : Set ℝ :=
  { r : ℝ | ∃ (s : Finset ℕ) (a : ℕ → 𝕜), (∀ i ∈ s, m ≤ i) ∧ (∑ i ∈ s, ‖a i‖ = 1) ∧
    r = ‖∑ i ∈ s, a i • S (lp.single 1 i (1 : 𝕜))‖ }

private lemma norm_sum_smul_lpSingle_one (s : Finset ℕ) (a : ℕ → 𝕜) :
    ‖∑ i ∈ s, a i • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i (1 : 𝕜)‖ = ∑ i ∈ s, ‖a i‖ := by
  have hsum : (∑ i ∈ s, a i • lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i (1 : 𝕜)) =
      ∑ i ∈ s, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 i (a i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsum]
  simpa using lp.norm_sum_single (E := fun _ : ℕ ↦ 𝕜) (p := 1) (by simp) a s

private lemma l1DistortionSet_nonempty (S : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X) (m : ℕ) :
    (l1DistortionSet S m).Nonempty :=
  ⟨_, {m}, fun _ ↦ 1, fun i hi ↦ (Finset.mem_singleton.1 hi) ▸ le_rfl, by simp, rfl⟩

private lemma le_of_mem_l1DistortionSet (S : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X) {c : ℝ}
    (hS : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, c * ‖z‖ ≤ ‖S z‖) (m : ℕ) :
    ∀ r ∈ l1DistortionSet S m, c ≤ r := by
  rintro _ ⟨s, a, _, ha1, rfl⟩
  have hmap : (∑ i ∈ s, a i • S (lp.single 1 i (1 : 𝕜))) =
      S (∑ i ∈ s, a i • lp.single 1 i (1 : 𝕜)) := by simp only [map_sum, map_smul]
  have hle := hS (∑ i ∈ s, a i • lp.single 1 i (1 : 𝕜))
  rwa [norm_sum_smul_lpSingle_one, ha1, mul_one, ← hmap] at hle

/-- Finite-sum form of James's `ℓ₁`-distortion theorem: if `ℓ₁` embeds isomorphically into `X`,
then for every `δ ∈ (0, 1)` there exists a sequence `(u n)` in `B_X` whose finite linear
combinations satisfy `(1 - δ) ∑ j < N, ‖b j‖ ≤ ‖∑ j < N, b j • u j‖`. -/
theorem james_l1_distortion_finset (S : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X) {c : ℝ} (hc : 0 < c)
    (hS : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, c * ‖z‖ ≤ ‖S z‖) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ u : ℕ → X, (∀ n, ‖u n‖ ≤ 1) ∧
      ∀ (N : ℕ) (b : ℕ → 𝕜),
        (1 - δ) * ∑ j ∈ Finset.range N, ‖b j‖ ≤ ‖∑ j ∈ Finset.range N, b j • u j‖ := by
  classical
  let x : ℕ → X := fun i ↦ S (lp.single 1 i (1 : 𝕜))
  let Km : ℕ → ℝ := fun m ↦ sInf (l1DistortionSet S m)
  have hbdd : ∀ m, BddBelow (l1DistortionSet S m) := fun m ↦ ⟨c, le_of_mem_l1DistortionSet S hS m⟩
  have hKm_ge : ∀ m, c ≤ Km m := fun m ↦
    le_csInf (l1DistortionSet_nonempty S m) (le_of_mem_l1DistortionSet S hS m)
  have hKm_le : ∀ m, Km m ≤ ‖S‖ := fun m ↦ by
    have hmem : ‖x m‖ ∈ l1DistortionSet S m := ⟨{m}, fun _ ↦ 1,
      fun i hi ↦ (Finset.mem_singleton.1 hi) ▸ le_rfl, by simp, by simp [x]⟩
    exact (csInf_le (hbdd m) hmem).trans (by simpa [x] using S.le_opNorm (lp.single 1 m 1))
  let K : ℝ := ⨆ m, Km m
  have hKm_le_K : ∀ m, Km m ≤ K := fun m ↦ le_ciSup ⟨‖S‖, by rintro _ ⟨m, rfl⟩; exact hKm_le m⟩ m
  have hK_pos : 0 < K := hc.trans_le ((hKm_ge 0).trans (hKm_le_K 0))
  set r : ℝ := √(1 - δ)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr_lt : r < 1 := (Real.sqrt_lt' zero_lt_one).2 (by linarith)
  have hr_sq : r ^ 2 = 1 - δ := Real.sq_sqrt (by linarith)
  obtain ⟨M, hM⟩ := exists_lt_of_lt_ciSup (mul_lt_of_lt_one_left hK_pos hr_lt)
  have hstep : ∀ m : ℕ, ∃ (s : Finset ℕ) (a : ℕ → 𝕜),
      (∀ i ∈ s, m ≤ i) ∧ (∑ i ∈ s, ‖a i‖ = 1) ∧ ‖∑ i ∈ s, a i • x i‖ < K / r := fun m ↦ by
    have hlt : Km m < K / r := (hKm_le_K m).trans_lt
      ((lt_div_iff₀ hr_pos).2 (by simpa [mul_comm] using mul_lt_of_lt_one_left hK_pos hr_lt))
    obtain ⟨_, ⟨s, a, hs, ha1, rfl⟩, hlt'⟩ :=
      (csInf_lt_iff (hbdd m) (l1DistortionSet_nonempty S m)).1 hlt
    exact ⟨s, a, hs, ha1, hlt'⟩
  let pickS : ℕ → Finset ℕ := fun m ↦ Classical.choose (hstep m)
  let pickA : ℕ → ℕ → 𝕜 := fun m ↦ Classical.choose (Classical.choose_spec (hstep m))
  have hpick : ∀ m, (∀ i ∈ pickS m, m ≤ i) ∧ (∑ i ∈ pickS m, ‖pickA m i‖ = 1) ∧
      ‖∑ i ∈ pickS m, pickA m i • x i‖ < K / r :=
    fun m ↦ Classical.choose_spec (Classical.choose_spec (hstep m))
  let mSeq : ℕ → ℕ := Nat.rec M (fun _ prev ↦ max prev ((pickS prev).sup Nat.succ))
  let s : ℕ → Finset ℕ := fun n ↦ pickS (mSeq n)
  let a : ℕ → ℕ → 𝕜 := fun n ↦ pickA (mSeq n)
  obtain ⟨hsM, hdisj⟩ := disjoint_of_seq_blocks M pickS (fun m ↦ (hpick m).1)
  have ha1 : ∀ n, ∑ i ∈ s n, ‖a n i‖ = 1 := fun n ↦ (hpick (mSeq n)).2.1
  have hz_lt : ∀ n, ‖∑ i ∈ s n, a n i • x i‖ < K / r := fun n ↦ (hpick (mSeq n)).2.2
  let z : ℕ → X := fun n ↦ ∑ i ∈ s n, a n i • x i
  let u : ℕ → X := fun n ↦ ((r / K : ℝ) : 𝕜) • z n
  refine ⟨u, fun n ↦ ?_, fun N b ↦ ?_⟩
  · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hr_pos hK_pos)]
    exact (mul_le_mul_of_nonneg_left (hz_lt n).le (div_pos hr_pos hK_pos).le).trans_eq
      (by field_simp [hr_pos.ne', hK_pos.ne'])
  · set Tb : ℝ := ∑ j ∈ Finset.range N, ‖b j‖
    rcases (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _ : 0 ≤ Tb).eq_or_lt with hTb0 | hTbpos
    · dsimp only [Tb]; rw [← hTb0, mul_zero]; exact norm_nonneg _
    · let b' : ℕ → 𝕜 := fun j ↦ ((Tb⁻¹ : ℝ) : 𝕜) * b j
      obtain ⟨haBig, hsum⟩ := block_biUnion_coeff_and_sum s hdisj a (Finset.range N) b' x
      have haBig_sum : ∑ i ∈ (Finset.range N).biUnion s,
          ‖∑ j ∈ Finset.range N, if i ∈ s j then b' j * a j i else 0‖ = 1 := by
        rw [Finset.sum_biUnion fun j _ k _ hjk ↦ hdisj j k hjk]
        calc ∑ j ∈ Finset.range N, ∑ i ∈ s j,
              ‖∑ k ∈ Finset.range N, if i ∈ s k then b' k * a k i else 0‖
            = ∑ j ∈ Finset.range N, ∑ i ∈ s j, ‖b' j * a j i‖ :=
              Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ by
                have h := haBig j hj i hi; dsimp only at h; rw [h]
          _ = ∑ j ∈ Finset.range N, Tb⁻¹ * ‖b j‖ * ∑ i ∈ s j, ‖a j i‖ :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [norm_mul, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hTbpos),
                  mul_assoc]
          _ = 1 := by simp_rw [ha1, mul_one, ← Finset.mul_sum, Tb, inv_mul_cancel₀ hTbpos.ne']
      have hmem : ‖∑ j ∈ Finset.range N, b' j • z j‖ ∈ l1DistortionSet S M :=
        ⟨(Finset.range N).biUnion s, _, fun i hi ↦ by
          rcases Finset.mem_biUnion.1 hi with ⟨k, _, hik⟩; exact hsM k i hik, haBig_sum,
          by simpa only [z, x] using congrArg norm hsum⟩
      have hKM_le : r * K ≤ ‖∑ j ∈ Finset.range N, b' j • z j‖ :=
        hM.le.trans (csInf_le (hbdd M) hmem)
      have hscale : ∑ j ∈ Finset.range N, b j • u j =
          ((r / K * Tb : ℝ) : 𝕜) • ∑ j ∈ Finset.range N, b' j • z j := by
        simpa only [u, b'] using sum_smul_rescale (Finset.range N) b z (r / K) hTbpos.ne'
      rw [hscale, norm_smul, RCLike.norm_ofReal,
        abs_of_pos (mul_pos (div_pos hr_pos hK_pos) hTbpos)]
      calc (1 - δ) * Tb = (r / K * Tb) * (r * K) := by rw [← hr_sq]; field_simp [hK_pos.ne']
        _ ≤ (r / K * Tb) * ‖∑ j ∈ Finset.range N, b' j • z j‖ :=
            mul_le_mul_of_nonneg_left hKM_le (mul_pos (div_pos hr_pos hK_pos) hTbpos).le

/-- Constructs a continuous linear map `T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X` sending
`lp.single 1 n 1` to `u n` and satisfying `c * ‖z‖ ≤ ‖T z‖ ≤ R * ‖z‖` from a bounded sequence
`(u n)` with uniform finite-sum `ℓ₁` lower bound `c`. -/
theorem clm_lp_one_of_seq_lower_bound [CompleteSpace X] (u : ℕ → X) {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R)
    {c : ℝ} (hc : 0 < c)
    (hlb : ∀ (N : ℕ) (b : ℕ → 𝕜),
      c * ∑ j ∈ Finset.range N, ‖b j‖ ≤ ‖∑ j ∈ Finset.range N, b j • u j‖) :
    ∃ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X,
      (∀ z, c * ‖z‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ R * ‖z‖) ∧
        ∀ n, T (lp.single 1 n (1 : 𝕜)) = u n := by
  have hR : 0 ≤ R := (norm_nonneg (u 0)).trans (hu 0)
  have hsummable_norm : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, Summable fun j ↦ ‖z j • u j‖ := fun z ↦
    ((lp.hasSum_norm_one z).summable.mul_right R).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _)
  have hsummable : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, Summable fun j ↦ z j • u j :=
    fun z ↦ (hsummable_norm z).of_norm
  let L : lp (fun _ : ℕ ↦ 𝕜) 1 →ₗ[𝕜] X :=
    { toFun := fun z ↦ ∑' j, z j • u j
      map_add' := fun z₁ z₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul]
        exact (hsummable z₁).tsum_add (hsummable z₂)
      map_smul' := fun a z ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (hsummable z).tsum_const_smul a }
  have hupper : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, ‖L z‖ ≤ R * ‖z‖ := fun z ↦ calc
    ‖L z‖ ≤ ∑' j, ‖z j • u j‖ := norm_tsum_le_tsum_norm (hsummable_norm z)
    _ ≤ ∑' j, ‖z j‖ * R := (hsummable_norm z).tsum_le_tsum
      (fun j ↦ by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hu j) (norm_nonneg _))
      ((lp.hasSum_norm_one z).summable.mul_right R)
    _ = R * ‖z‖ := by rw [tsum_mul_right, (lp.hasSum_norm_one z).tsum_eq, mul_comm]
  refine ⟨L.mkContinuous R hupper, fun z ↦ ⟨?_, hupper z⟩, fun n ↦ ?_⟩
  · have hlim := le_of_tendsto_of_tendsto (lp.hasSum_norm_one z).tendsto_sum_nat
      ((hsummable z).hasSum.tendsto_sum_nat.norm.const_mul c⁻¹)
      (Eventually.of_forall fun N ↦ ((le_div_iff₀' hc).2 (hlb N z)).trans_eq (div_eq_inv_mul _ _))
    exact (le_div_iff₀' hc).1 (hlim.trans_eq (div_eq_inv_mul _ _).symm)
  · change (∑' j, lp.single (E := fun _ : ℕ ↦ 𝕜) 1 n (1 : 𝕜) j • u j) = u n
    rw [tsum_eq_single n] <;> simp (config := { contextual := true })

/-- **James's `ℓ₁`-distortion theorem**: if `ℓ₁` embeds isomorphically into a Banach space `X`,
then for every `δ ∈ (0, 1)` there exists a continuous linear map `T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X`
satisfying `(1 - δ) * ‖z‖ ≤ ‖T z‖ ≤ ‖z‖` for all `z`. -/
theorem james_l1_distortion [CompleteSpace X] (S : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X) {c : ℝ}
    (hc : 0 < c) (hS : ∀ z : lp (fun _ : ℕ ↦ 𝕜) 1, c * ‖z‖ ≤ ‖S z‖) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    ∃ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X, ∀ z, (1 - δ) * ‖z‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ ‖z‖ := by
  obtain ⟨u, hu, hlb⟩ := james_l1_distortion_finset S hc hS hδ0 hδ1
  obtain ⟨T, hT, _⟩ := clm_lp_one_of_seq_lower_bound u hu (sub_pos.2 hδ1) hlb
  exact ⟨T, fun z ↦ by simpa only [one_mul] using hT z⟩

end L1Distortion

section RealToRCLikeL1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_sum_restrictScalars (N : ℕ) (r : ℕ → ℝ) (v : ℕ → RestrictScalars ℝ 𝕜 X) :
    ‖∑ j ∈ Finset.range N, r j • v j‖ =
      ‖∑ j ∈ Finset.range N, (r j : 𝕜) • (RestrictScalars.addEquiv ℝ 𝕜 X (v j))‖ := by
  have he : RestrictScalars.addEquiv ℝ 𝕜 X (∑ j ∈ Finset.range N, r j • v j) =
      ∑ j ∈ Finset.range N, (r j : 𝕜) • (RestrictScalars.addEquiv ℝ 𝕜 X (v j)) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RestrictScalars.smul_def, RCLike.algebraMap_eq_ofReal]
    exact (RestrictScalars.addEquiv ℝ 𝕜 X).apply_symm_apply _
  change ‖RestrictScalars.addEquiv ℝ 𝕜 X (∑ j ∈ Finset.range N, r j • v j)‖ = _
  rw [he]

private lemma real_l1_boost_seq [CompleteSpace X] (y : ℕ → X) (hy : ∀ n, ‖y n‖ ≤ 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀)
    (hlb : ∀ (N : ℕ) (r : ℕ → ℝ),
      c₀ * ∑ i ∈ Finset.range N, |r i| ≤ ‖∑ i ∈ Finset.range N, (r i : 𝕜) • y i‖) :
    ∃ z : ℕ → X, (∀ n, ‖z n‖ ≤ 1) ∧ ∀ (N : ℕ) (r : ℕ → ℝ),
      (99 / 100 : ℝ) * ∑ j ∈ Finset.range N, |r j| ≤
        ‖∑ j ∈ Finset.range N, (r j : 𝕜) • z j‖ := by
  have hsumm_norm : ∀ w : lp (fun _ : ℕ ↦ ℝ) 1, Summable fun j ↦ ‖(w j : 𝕜) • y j‖ := fun w ↦
    (lp.hasSum_norm_one w).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
      rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hy j)
  have hsumm : ∀ w : lp (fun _ : ℕ ↦ ℝ) 1, Summable fun j ↦ (w j : 𝕜) • y j :=
    fun w ↦ (hsumm_norm w).of_norm
  let L : lp (fun _ : ℕ ↦ ℝ) 1 →ₗ[ℝ] RestrictScalars ℝ 𝕜 X :=
    { toFun := fun w ↦ (RestrictScalars.addEquiv ℝ 𝕜 X).symm (∑' j, (w j : 𝕜) • y j)
      map_add' := fun w₁ w₂ ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, add_smul, map_add]
        exact congrArg _ ((hsumm w₁).tsum_add (hsumm w₂))
      map_smul' := fun a w ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RCLike.ofReal_mul, mul_smul,
          RingHom.id_apply, RestrictScalars.smul_def, RCLike.algebraMap_eq_ofReal,
          AddEquiv.apply_symm_apply]
        exact congrArg _ ((hsumm w).tsum_const_smul (a : 𝕜)) }
  have hupper : ∀ w : lp (fun _ : ℕ ↦ ℝ) 1, ‖L w‖ ≤ 1 * ‖w‖ := fun w ↦ by
    change ‖∑' j, (w j : 𝕜) • y j‖ ≤ 1 * ‖w‖; rw [one_mul]
    calc ‖∑' j, (w j : 𝕜) • y j‖ ≤ ∑' j, ‖(w j : 𝕜) • y j‖ := norm_tsum_le_tsum_norm (hsumm_norm w)
      _ ≤ ∑' j, ‖w j‖ := (hsumm_norm w).tsum_le_tsum (fun j ↦ by
          rw [norm_smul, RCLike.norm_ofReal, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (abs_nonneg _) (hy j)) (lp.hasSum_norm_one w).summable
      _ = ‖w‖ := (lp.hasSum_norm_one w).tsum_eq
  let Sℝ : lp (fun _ : ℕ ↦ ℝ) 1 →L[ℝ] RestrictScalars ℝ 𝕜 X := L.mkContinuous 1 hupper
  have hSℝ : ∀ w : lp (fun _ : ℕ ↦ ℝ) 1, c₀ * ‖w‖ ≤ ‖Sℝ w‖ := fun w ↦
    le_of_tendsto_of_tendsto
      (by simpa only [Real.norm_eq_abs] using (lp.hasSum_norm_one w).tendsto_sum_nat.const_mul c₀)
      (hsumm w).hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N ↦ hlb N w)
  let instR : RCLike ℝ := inferInstance
  let inst1 : NormedAddCommGroup (RestrictScalars ℝ 𝕜 X) := inferInstance
  let inst2 : NormedSpace ℝ (RestrictScalars ℝ 𝕜 X) := inferInstance
  obtain ⟨zℝ, hzℝ, hdistℝ⟩ := @james_l1_distortion_finset ℝ (RestrictScalars ℝ 𝕜 X) instR inst1
    inst2 Sℝ c₀ hc₀ hSℝ (1 / 100) (by norm_num) (by norm_num)
  refine ⟨fun n ↦ RestrictScalars.addEquiv ℝ 𝕜 X (zℝ n), hzℝ, fun N r ↦ ?_⟩
  have h99 := (hdistℝ N r).trans_eq (norm_sum_restrictScalars N r zℝ)
  norm_num at h99; simpa only [Real.norm_eq_abs] using h99

private lemma real_to_rclike_l1_bound_of_re_ge (z : ℕ → X) (hz : ∀ n, ‖z n‖ ≤ 1)
    (hz_real : ∀ (N : ℕ) (r : ℕ → ℝ),
      (99 / 100 : ℝ) * ∑ j ∈ Finset.range N, |r j| ≤ ‖∑ j ∈ Finset.range N, (r j : 𝕜) • z j‖)
    (N : ℕ) (b : ℕ → 𝕜)
    (hre : (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ≤
      ∑ j ∈ Finset.range N, |RCLike.re (b j)|) :
    (34 / 100 : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ≤ ‖∑ j ∈ Finset.range N, b j • z j‖ := by
  set M : ℝ := ∑ j ∈ Finset.range N, ‖b j‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let s : ℕ → ℝ := fun j ↦ if 0 ≤ RCLike.re (b j) then 1 else -1
  have hs_abs : ∀ j, |s j| = 1 := fun j ↦ by dsimp [s]; split_ifs <;> norm_num
  have hs_sq : ∀ j, s j ^ 2 = 1 := fun j ↦ by dsimp [s]; split_ifs <;> norm_num
  have hre_eq : ∀ j, RCLike.re (b j) = s j * |RCLike.re (b j)| := fun j ↦ by
    dsimp [s]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h), neg_neg]
  let r : ℕ → ℝ := fun j ↦ ‖b j‖ * s j
  have hr_abs : ∀ j, |r j| = ‖b j‖ := fun j ↦ by
    rw [abs_mul, hs_abs j, mul_one, abs_of_nonneg (norm_nonneg _)]
  let v : X := ∑ j ∈ Finset.range N, (r j : 𝕜) • z j
  have hv : (99 / 100 : ℝ) * M ≤ ‖v‖ := by simpa [M, hr_abs, v] using hz_real N r
  obtain ⟨F, hF_norm, hFv⟩ := exists_dual_vector'' 𝕜 v
  let w : ℕ → 𝕜 := fun j ↦ F (z j)
  have hw_norm : ∀ j, ‖w j‖ ≤ 1 := fun j ↦ (F.le_opNorm (z j)).trans <|
    (mul_le_mul hF_norm (hz j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hFv_sum : ‖v‖ = ∑ j ∈ Finset.range N, ‖b j‖ * (s j * RCLike.re (w j)) := by
    have h1 : (‖v‖ : 𝕜) = ∑ j ∈ Finset.range N, (r j : 𝕜) * w j := by
      rw [← hFv, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
    have h2 := congrArg RCLike.re h1
    rw [RCLike.ofReal_re, map_sum] at h2
    rw [h2]; exact Finset.sum_congr rfl fun j _ ↦ by rw [RCLike.re_ofReal_mul, mul_assoc]
  have hsr_le : ∀ j, |s j * RCLike.re (w j)| ≤ 1 := fun j ↦ by
    rw [abs_mul, hs_abs j, one_mul]; exact (RCLike.abs_re_le_norm (w j)).trans (hw_norm j)
  have hdeficit_nonneg : ∀ j, 0 ≤ 1 - s j * RCLike.re (w j) :=
    fun j ↦ sub_nonneg.2 (abs_le.1 (hsr_le j)).2
  have hdeficit_sum : ∑ j ∈ Finset.range N, ‖b j‖ * (1 - s j * RCLike.re (w j)) ≤
      (1 / 100 : ℝ) * M := by
    rw [show (∑ j ∈ Finset.range N, ‖b j‖ * (1 - s j * RCLike.re (w j))) = M - ‖v‖ by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← hFv_sum, M]]
    linarith
  have him_sq_le : ∀ j, ‖b j‖ * RCLike.im (w j) ^ 2 ≤
      2 * (‖b j‖ * (1 - s j * RCLike.re (w j))) := fun j ↦ by
    have hnormsq : RCLike.re (w j) ^ 2 + RCLike.im (w j) ^ 2 ≤ 1 := by
      have hsq : ‖w j‖ ^ 2 ≤ 1 := by nlinarith [hw_norm j, norm_nonneg (w j)]
      linarith [RCLike.norm_sq_eq_def (z := w j)]
    have hre_sq : RCLike.re (w j) ^ 2 = (s j * RCLike.re (w j)) ^ 2 := by
      rw [mul_pow, hs_sq j, one_mul]
    have h1 : -1 ≤ s j * RCLike.re (w j) := (abs_le.1 (hsr_le j)).1
    have hbound : RCLike.im (w j) ^ 2 ≤ 2 * (1 - s j * RCLike.re (w j)) := by nlinarith
    exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (by ring)
  have him_sum_le : ∑ j ∈ Finset.range N, ‖b j‖ * |RCLike.im (w j)| ≤ (15 / 100 : ℝ) * M := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun j ↦ √‖b j‖)
      (fun j ↦ √‖b j‖ * |RCLike.im (w j)|)
    have hlhs : (∑ j ∈ Finset.range N, √‖b j‖ * (√‖b j‖ * |RCLike.im (w j)|)) =
        ∑ j ∈ Finset.range N, ‖b j‖ * |RCLike.im (w j)| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
    have hsq1 : (∑ j ∈ Finset.range N, (√‖b j‖) ^ 2) = M :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (norm_nonneg _)
    have hsq2 : (∑ j ∈ Finset.range N, (√‖b j‖ * |RCLike.im (w j)|) ^ 2) ≤ (1 / 50 : ℝ) * M := by
      have heq : (∑ j ∈ Finset.range N, (√‖b j‖ * |RCLike.im (w j)|) ^ 2) =
          ∑ j ∈ Finset.range N, ‖b j‖ * RCLike.im (w j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (norm_nonneg _), sq_abs]
      rw [heq]
      have hle := Finset.sum_le_sum (s := Finset.range N) fun j _ ↦ him_sq_le j
      rw [← Finset.mul_sum] at hle; linarith
    have hsqrt_le : √((1 / 50 : ℝ) * M) ≤ (15 / 100 : ℝ) * √M := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (Real.sqrt_nonneg _)
    rw [hlhs, hsq1] at hcs
    calc _ ≤ √M * √((1 / 50 : ℝ) * M) :=
          hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq2) (Real.sqrt_nonneg _))
      _ ≤ √M * ((15 / 100 : ℝ) * √M) := mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = (15 / 100 : ℝ) * M := by
          rw [← mul_assoc, mul_comm (√M) _, mul_assoc, Real.mul_self_sqrt hM_nonneg]
  let S : X := ∑ j ∈ Finset.range N, b j • z j
  have hFS : F S = ∑ j ∈ Finset.range N, b j * w j := by
    simp only [S, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
  have hre_FS : RCLike.re (F S) = (∑ j ∈ Finset.range N, RCLike.re (b j) * RCLike.re (w j)) -
      ∑ j ∈ Finset.range N, RCLike.im (b j) * RCLike.im (w j) := by
    rw [hFS, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ RCLike.mul_re (b j) (w j)
  have hpart1 : (49 / 100 : ℝ) * M ≤ ∑ j ∈ Finset.range N, RCLike.re (b j) * RCLike.re (w j) := by
    have hident : ∀ j, RCLike.re (b j) * RCLike.re (w j) =
        |RCLike.re (b j)| - |RCLike.re (b j)| * (1 - s j * RCLike.re (w j)) := fun j ↦ by
      conv_lhs => rw [hre_eq j]
      ring
    have hle : ∑ j ∈ Finset.range N, |RCLike.re (b j)| * (1 - s j * RCLike.re (w j)) ≤
        ∑ j ∈ Finset.range N, ‖b j‖ * (1 - s j * RCLike.re (w j)) := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (RCLike.abs_re_le_norm (b j)) (hdeficit_nonneg j)
    simp_rw [hident, Finset.sum_sub_distrib]; linarith
  have hpart2 : ∑ j ∈ Finset.range N, RCLike.im (b j) * RCLike.im (w j) ≤ (15 / 100 : ℝ) * M :=
    ((Finset.sum_le_sum fun j _ ↦ (le_abs_self _).trans_eq (abs_mul _ _)).trans
      (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (RCLike.abs_im_le_norm (b j)) (abs_nonneg _))).trans
          him_sum_le
  exact (by linarith : (34 / 100 : ℝ) * M ≤ RCLike.re (F S)).trans ((RCLike.re_le_norm (F S)).trans
    ((F.le_opNorm S).trans ((mul_le_mul_of_nonneg_right hF_norm (norm_nonneg S)).trans_eq
      (one_mul _))))

/-- Upgrading a real `ℓ₁` lower bound on a bounded sequence in `X` to a `𝕜`-linear isomorphic
embedding `lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X`. -/
theorem exists_clm_lp_one_lower_bound_of_real_l1_lower_bound [CompleteSpace X] (y : ℕ → X)
    (hy : ∀ n, ‖y n‖ ≤ 1) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlb : ∀ (N : ℕ) (r : ℕ → ℝ),
      c₀ * ∑ i ∈ Finset.range N, |r i| ≤ ‖∑ i ∈ Finset.range N, (r i : 𝕜) • y i‖) :
    ∃ T : lp (fun _ : ℕ ↦ 𝕜) 1 →L[𝕜] X, ∃ c > 0, ∀ z, c * ‖z‖ ≤ ‖T z‖ := by
  obtain ⟨z, hz, hz_real⟩ := real_l1_boost_seq y hy hc₀ hlb
  have hlb_all : ∀ (N : ℕ) (b : ℕ → 𝕜),
      (34 / 100 : ℝ) * ∑ j ∈ Finset.range N, ‖b j‖ ≤ ‖∑ j ∈ Finset.range N, b j • z j‖ := by
    intro N b
    set M : ℝ := ∑ j ∈ Finset.range N, ‖b j‖
    have hsum_le : M ≤ (∑ j ∈ Finset.range N, |RCLike.re (b j)|) +
        ∑ j ∈ Finset.range N, |RCLike.im (b j)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [RCLike.norm_sq_eq_def]; nlinarith [sq_abs (RCLike.re (b j)), sq_abs (RCLike.im (b j)),
        abs_nonneg (RCLike.re (b j)), abs_nonneg (RCLike.im (b j))]
    rcases le_or_gt ((1 / 2 : ℝ) * M) (∑ j ∈ Finset.range N, |RCLike.re (b j)|) with hre | him_gt
    · exact real_to_rclike_l1_bound_of_re_ge z hz hz_real N b hre
    · have him : (1 / 2 : ℝ) * M ≤ ∑ j ∈ Finset.range N, |RCLike.im (b j)| := by linarith
      rcases (Finset.sum_nonneg fun j _ ↦ norm_nonneg (b j) : 0 ≤ M).eq_or_lt with hM0 | hMpos
      · dsimp only [M]; rw [← hM0, mul_zero]; exact norm_nonneg _
      · have hI_ne : (RCLike.I : 𝕜) ≠ 0 := fun hI ↦ by
          have hzero : ∑ j ∈ Finset.range N, |RCLike.im (b j)| = 0 := Finset.sum_eq_zero fun j _ ↦
            by have h1 := RCLike.I_im (b j); rw [hI, map_zero, mul_zero] at h1; simp [← h1]
          linarith
        have hnorm_negI : ‖-(RCLike.I : 𝕜)‖ = 1 := by
          rw [norm_neg, RCLike.norm_I_of_ne_zero hI_ne]
        let b' : ℕ → 𝕜 := fun j ↦ -RCLike.I * b j
        have hb'_norm : ∑ j ∈ Finset.range N, ‖b' j‖ = M :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_mul, hnorm_negI, one_mul]
        have hre_b' : (1 / 2 : ℝ) * ∑ j ∈ Finset.range N, ‖b' j‖ ≤
            ∑ j ∈ Finset.range N, |RCLike.re (b' j)| := by
          rw [hb'_norm]; exact him.trans_eq (Finset.sum_congr rfl fun j _ ↦ by
            simp only [b', neg_mul, map_neg, RCLike.I_mul_re, neg_neg])
        have hbd' := real_to_rclike_l1_bound_of_re_ge z hz hz_real N b' hre_b'
        have heq : (∑ j ∈ Finset.range N, b' j • z j) =
            (-RCLike.I : 𝕜) • ∑ j ∈ Finset.range N, b j • z j := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [b']; rw [smul_smul]
        have hS_norm : ‖∑ j ∈ Finset.range N, b' j • z j‖ = ‖∑ j ∈ Finset.range N, b j • z j‖ := by
          rw [heq, norm_smul, hnorm_negI, one_mul]
        rwa [hb'_norm, hS_norm] at hbd'
  obtain ⟨T, hT, _⟩ := clm_lp_one_of_seq_lower_bound z hz (by norm_num : (0 : ℝ) < 34 / 100) hlb_all
  exact ⟨T, 34 / 100, by norm_num, fun w ↦ (hT w).1⟩

end RealToRCLikeL1

end Papers.arxiv_2102_00857
