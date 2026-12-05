/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "Weak and Strong Convergence of
   Generalized Proximal Point Algorithms with Relaxed Parameters", arXiv:2110.07015,
   https://arxiv.org/abs/2110.07015. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07015.AlgorithmAndBoundedness

import Papers.arxiv_2110_07015.BallTruncation

/-!
# Asymptotic Regularity and Weak Cluster Points of GPPA Iterates

Formalization of `prop:Jckboundedweakcluster`, `prop:Rockafellar`, and `prop:xk-Jckto0` in
Section 3 (*Asymptotic regularity*) of Hui Ouyang, *Weak and Strong Convergence of Generalized
Proximal Point Algorithms with Relaxed Parameters* (`arXiv:2110.07015`):

- `isBounded_resolvent_gppaIter`, `tendsto_succ_sub_resolvent_zero`,
  `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto`
  (``(i)–(iii));
- `tendsto_gppaIter_sub_resolvent_zero_of_summable`,
  `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_summable` (``(i)–(ii));
- `summable_gppaIter_sub_resolvent_sq`, `liminf_norm_gppaIter_sub_resolvent_zero`,
  `tendsto_gppaIter_sub_resolvent_zero_of_liminf_pos`,
  `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_liminf_pos` (``(i)–(iv)).
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section AsymptoticRegularityCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isBoundedUnder_ge_of_nonneg (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) :
    IsBoundedUnder (· ≥ ·) atTop f :=
  isBoundedUnder_of ⟨0, hf⟩

private lemma bddAbove_of_tendsto_real {f : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    BddAbove (range fun k ↦ |f k|) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk := hR (f k) (mem_range_self k)
  rw [Real.norm_eq_abs] at hk
  exact hk

private lemma bddAbove_norm_of_tendsto {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {l : E}
    (hf : Tendsto f atTop (𝓝 l)) : BddAbove (range fun k ↦ ‖f k‖) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hR (f k) (mem_range_self k)

private lemma ereal_liminf_abs_pos_of_tendsto_one {γ : ℕ → ℝ} (hγ : Tendsto γ atTop (𝓝 1)) :
    (0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop := by
  have hlim : Tendsto (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop (𝓝 ((1 : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    simpa only [abs_one] using hγ.abs
  rw [hlim.liminf_eq]
  exact EReal.coe_pos.mpr zero_lt_one

/-- Boundedness of `(J_{c_k A} x_k)` and step-difference convergence
(``(i)): if `(x_k)` is bounded and either `zer A ≠ ∅` or
`liminf |γ_k| > 0` with `(α_k)`, `(β_k)`, `(δ_k e_k)` bounded, then `(J_{c_k A} x_k)` is bounded.
-/
theorem isBounded_resolvent_gppaIter {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hcond : (zeroSet A).Nonempty ∨
      ((0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop ∧
        BddAbove (range fun k ↦ |α k|) ∧
        BddAbove (range fun k ↦ |β k|) ∧
        BddAbove (range fun k ↦ ‖δ k • e k‖))) :
    IsBounded (range fun k ↦ resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k)) := by
  let x := gppaIter u A c α β γ δ e x₀
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hx_le : ∀ k, ‖x k‖ ≤ max 0 M := fun k ↦
    (hM (x k) (mem_range_self k)).trans (le_max_right 0 M)
  rcases hcond with ⟨p, hp⟩ | ⟨hγ_li, hα_bdd, hβ_bdd, hδe_bdd⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨max 0 M + 2 * ‖p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hp_fix : resolvent A (c k) p = p := (hA.isFixedPt_resolvent_iff (hc k)).mpr hp
    have hlip : ‖resolvent A (c k) (x k) - p‖ ≤ ‖x k - p‖ := by
      have h := (hA.isFirmlyNonexpansive_resolvent (hc k)).lipschitzWith_one.dist_le_mul (x k) p
      simpa [dist_eq_norm, hp_fix] using h
    calc ‖resolvent A (c k) (x k)‖
        ≤ ‖resolvent A (c k) (x k) - p‖ + ‖p‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖x k - p‖ + ‖p‖ := add_le_add hlip le_rfl
      _ ≤ (‖x k‖ + ‖p‖) + ‖p‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ max 0 M + 2 * ‖p‖ := by linarith [hx_le k]
  · obtain ⟨A₀, hA₀⟩ := hα_bdd
    obtain ⟨B₀, hB₀⟩ := hβ_bdd
    obtain ⟨L₀, hL₀⟩ := hδe_bdd
    let A_hat := max 0 A₀
    let B_hat := max 0 B₀
    let L_hat := max 0 L₀
    let M_hat := max 0 M
    obtain ⟨γ_bar, hγ_bar_pos_coe, hγ_lt⟩ := EReal.exists_between_coe_real hγ_li
    have hγ_bar_pos : 0 < γ_bar := EReal.coe_pos.mp hγ_bar_pos_coe
    have hev : ∀ᶠ k in atTop, γ_bar < |γ k| :=
      (eventually_lt_of_lt_liminf hγ_lt).mono fun _ hk ↦ EReal.coe_lt_coe_iff.mp hk
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    let C_tail : ℝ := γ_bar⁻¹ * (M_hat + A_hat * ‖u‖ + B_hat * M_hat + L_hat)
    let C_head : ℝ := ∑ i ∈ range N, ‖resolvent A (c i) (x i)‖
    refine isBounded_iff_forall_norm_le.mpr ⟨max C_tail C_head, ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases le_or_gt N k with hk | hk
    · have hγk : γ_bar < |γ k| := hN k hk
      have hγ_ne : γ k ≠ 0 := abs_pos.mp (hγ_bar_pos.trans hγk)
      have hrel : resolvent A (c k) (x k) =
          (γ k)⁻¹ • (x (k + 1) - α k • u - β k • x k - δ k • e k) := by
        dsimp only [x]
        rw [gppaIter_succ]
        rw [show α k • u + β k • gppaIter u A c α β γ δ e x₀ k +
            γ k • resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) + δ k • e k -
            α k • u - β k • gppaIter u A c α β γ δ e x₀ k - δ k • e k =
            γ k • resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k) by abel]
        rw [smul_smul, inv_mul_cancel₀ hγ_ne, one_smul]
      have hnum : ‖x (k + 1) - α k • u - β k • x k - δ k • e k‖ ≤
          M_hat + A_hat * ‖u‖ + B_hat * M_hat + L_hat := by
        have hα_k : |α k| ≤ A_hat := (hA₀ (mem_range_self k)).trans (le_max_right 0 A₀)
        have hβ_k : |β k| ≤ B_hat := (hB₀ (mem_range_self k)).trans (le_max_right 0 B₀)
        have hδ_k : ‖δ k • e k‖ ≤ L_hat := (hL₀ (mem_range_self k)).trans (le_max_right 0 L₀)
        calc ‖x (k + 1) - α k • u - β k • x k - δ k • e k‖
            ≤ ‖x (k + 1) - α k • u - β k • x k‖ + ‖δ k • e k‖ := norm_sub_le _ _
          _ ≤ (‖x (k + 1) - α k • u‖ + ‖β k • x k‖) + ‖δ k • e k‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ ≤ ((‖x (k + 1)‖ + ‖α k • u‖) + ‖β k • x k‖) + ‖δ k • e k‖ :=
              add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ = ‖x (k + 1)‖ + |α k| * ‖u‖ + |β k| * ‖x k‖ + ‖δ k • e k‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ M_hat + A_hat * ‖u‖ + B_hat * M_hat + L_hat := by
              have h1 := mul_le_mul_of_nonneg_right hα_k (norm_nonneg u)
              have h2 := mul_le_mul hβ_k (hx_le k) (norm_nonneg _) (by positivity)
              linarith [hx_le (k + 1)]
      have hinv_le : |(γ k)⁻¹| ≤ γ_bar⁻¹ := by
        rw [abs_inv]
        exact inv_anti₀ hγ_bar_pos hγk.le
      calc ‖resolvent A (c k) (x k)‖
          = |(γ k)⁻¹| * ‖x (k + 1) - α k • u - β k • x k - δ k • e k‖ := by
            rw [hrel, norm_smul, Real.norm_eq_abs]
        _ ≤ γ_bar⁻¹ * (M_hat + A_hat * ‖u‖ + B_hat * M_hat + L_hat) :=
            mul_le_mul hinv_le hnum (norm_nonneg _) (inv_nonneg.mpr hγ_bar_pos.le)
        _ ≤ max C_tail C_head := le_max_left _ _
    · exact (single_le_sum (fun i _ ↦ norm_nonneg (resolvent A (c i) (x i)))
        (mem_range.mpr hk)).trans (le_max_right _ _)

/-- Step-resolvent asymptotic regularity ``(ii): if `(x_k)` is
bounded, `α_k → 0`, `β_k → 0`, `γ_k → 1`, and `δ_k e_k → 0`, then `x_{k+1} - J_{c_k A}(x_k) → 0`.
-/
theorem tendsto_succ_sub_resolvent_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 1)) (hδe : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0)) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x (k + 1) - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
    (Or.inr ⟨ereal_liminf_abs_pos_of_tendsto_one hγ, bddAbove_of_tendsto_real hα,
      bddAbove_of_tendsto_real hβ, bddAbove_norm_of_tendsto hδe⟩)
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  have hR_nn : 0 ≤ max 0 R := le_max_left 0 R
  have hM_nn : 0 ≤ max 0 M := le_max_left 0 M
  have hbd : ∀ k, ‖x (k + 1) - resolvent A (c k) (x k)‖ ≤
      ‖α k • u + β k • x k + δ k • e k‖ + |γ k - 1| * max 0 R := fun k ↦ by
    have hid : x (k + 1) - resolvent A (c k) (x k) =
        (α k • u + β k • x k + δ k • e k) + (γ k - 1) • resolvent A (c k) (x k) := by
      dsimp only [x]
      rw [gppaIter_succ, sub_smul, one_smul]
      abel
    have hJk : ‖resolvent A (c k) (x k)‖ ≤ max 0 R :=
      (hR (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 R)
    calc ‖x (k + 1) - resolvent A (c k) (x k)‖
        ≤ ‖α k • u + β k • x k + δ k • e k‖ + ‖(γ k - 1) • resolvent A (c k) (x k)‖ := by
          rw [hid]; exact norm_add_le _ _
      _ = ‖α k • u + β k • x k + δ k • e k‖ + |γ k - 1| * ‖resolvent A (c k) (x k)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖α k • u + β k • x k + δ k • e k‖ + |γ k - 1| * max 0 R := by
          gcongr
  have hterm1 : Tendsto (fun k ↦ ‖α k • u + β k • x k + δ k • e k‖) atTop (𝓝 0) := by
    have hαu : Tendsto (fun k ↦ α k • u) atTop (𝓝 0) := by
      simpa only [zero_smul] using hα.smul_const u
    have hβx : Tendsto (fun k ↦ β k • x k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k ↦ |β k| * max 0 M) (fun k ↦ ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((hM (x k) (mem_range_self k)).trans (le_max_right 0 M)) (abs_nonneg _)
      · simpa only [abs_zero, zero_mul] using (hβ.abs).mul_const (max 0 M)
    exact tendsto_zero_iff_norm_tendsto_zero.mp
      (by simpa only [add_zero] using (hαu.add hβx).add hδe)
  have hterm2 : Tendsto (fun k ↦ |γ k - 1| * max 0 R) atTop (𝓝 0) := by
    have hγ1 : Tendsto (fun k ↦ |γ k - 1|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hγ.sub_const 1).abs
    simpa only [zero_mul] using hγ1.mul_const (max 0 R)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_)
  simpa only [add_zero] using hterm1.add hterm2

/-- Weak cluster point nonemptiness and `Ω ⊆ zer A` under `c_k → ∞`
(``(iii)). -/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_top : Tendsto c atTop atTop)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hα : Tendsto α atTop (𝓝 0)) (hβ : Tendsto β atTop (𝓝 0))
    (hγ : Tendsto γ atTop (𝓝 1)) (hδe : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0)) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A :=
  ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc
      (Or.inr ⟨hc_top, hx_bdd, 1, tendsto_succ_sub_resolvent_zero hA hc u α β γ δ e x₀
        hx_bdd hα hβ hγ hδe⟩)⟩

/-- Rockafellar-type asymptotic regularity ``(i): if `(x_k)` is bounded,
`|β_k + γ_k / 2| + |γ_k / 2| ≤ 1`, `∑ |α_k| < ∞`, `∑ |1 - β_k - γ_k| < ∞`, `∑ ‖δ_k e_k‖ < ∞`,
and `γ_k → 1`, then `x_k - J_{c_k A}(x_k) → 0`. -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_summable {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hγ : Tendsto γ atTop (𝓝 1)) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hα0 : Tendsto α atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using hα_sum.tendsto_atTop_zero)
  have hφ0 : Tendsto (fun k ↦ 1 - β k - γ k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa only [Real.norm_eq_abs] using hφ_sum.tendsto_atTop_zero)
  have hβ0 : Tendsto β atTop (𝓝 0) := by
    have hid : β = fun k ↦ 1 - (1 - β k - γ k) - γ k := funext fun k ↦ by ring
    rw [hid]
    simpa only [sub_zero, sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hφ0).sub hγ
  have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
  have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
    (Or.inr ⟨ereal_liminf_abs_pos_of_tendsto_one hγ, bddAbove_of_tendsto_real hα0,
      bddAbove_of_tendsto_real hβ0, bddAbove_norm_of_tendsto hδe0⟩)
  obtain ⟨r, hr, htilde, ⟨p, hp⟩, _, hJ_eq⟩ :=
    exists_opAdd_closedBall_prop hA hc hx_bdd hJ_bdd
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  change IsMaximalMonotone tildeA at htilde
  change p ∈ zeroSet tildeA at hp
  change ∀ k, resolvent A (c k) (x k) = resolvent tildeA (c k) (x k) at hJ_eq
  have hx_tilde : ∀ k, x k = gppaIter u tildeA c α β γ δ e x₀ k :=
    fun k ↦ gppaIter_congr_resolvent u c α β γ δ e x₀ (fun j ↦ hJ_eq j) k
  have hstep1 : Tendsto (fun k ↦ x (k + 1) - resolvent tildeA (c k) (x k)) atTop (𝓝 0) := by
    have h := tendsto_succ_sub_resolvent_zero hA hc u α β γ δ e x₀ hx_bdd hα0 hβ0 hγ hδe0
    refine h.congr fun k ↦ ?_
    rw [hJ_eq k]
  let b : ℕ → ℝ := fun k ↦ |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * ‖p‖
  have hb_nn : ∀ k, 0 ≤ b k := fun _ ↦ by positivity
  have hb_sum : Summable b :=
    ((hα_sum.mul_right ‖u‖).add hδe_sum).add (hφ_sum.mul_right ‖p‖)
  have hrec : ∀ k, ‖x (k + 1) - p‖ ≤ ‖x k - p‖ + b k := fun k ↦ by
    have hnorm := norm_gppaIter_succ_sub_le htilde hc u α β γ δ e x₀ hp k
    dsimp only at hnorm
    rw [← hx_tilde (k + 1), ← hx_tilde k] at hnorm
    have hρk : (|β k + γ k / 2| + |γ k / 2|) * ‖x k - p‖ ≤ ‖x k - p‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (hρ k)
    have htri : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤ b k := by
      calc ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖
          ≤ ‖α k • u + δ k • e k‖ + ‖(1 - β k - γ k) • p‖ := norm_sub_le _ _
        _ ≤ (‖α k • u‖ + ‖δ k • e k‖) + ‖(1 - β k - γ k) • p‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = b k := by
            rw [norm_smul (α k) u, norm_smul (1 - β k - γ k) p,
              Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  obtain ⟨_, hlim_p⟩ := tendsto_liminf_of_le_add_summable (a := fun k ↦ ‖x k - p‖)
    (fun _ ↦ norm_nonneg _) hb_nn hb_sum hrec
  have hres_tilde := (tendsto_sub_resolvent_zero htilde hc hp hlim_p hstep1).1
  refine hres_tilde.congr fun k ↦ ?_
  rw [hJ_eq k]

/-- Rockafellar-type weak cluster inclusion ``(ii). -/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_summable {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hγ : Tendsto γ atTop (𝓝 1)) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A := by
  have hres := tendsto_gppaIter_sub_resolvent_zero_of_summable hA hc u α β γ δ e x₀ hx_bdd hρ
    hα_sum hφ_sum hδe_sum hγ
  refine ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc ?_⟩
  rcases hc_cond with hc_inf | hc_top
  · exact Or.inl ⟨hc_inf, hres⟩
  · exact Or.inr ⟨hc_top, hx_bdd, 0, by simpa using hres⟩

private lemma abs_add_half_le_one_props {β γ : ℝ} (h : |β + γ / 2| + |γ / 2| ≤ 1) :
    |β + γ| ≤ 1 ∧ |β| ≤ 1 ∧ |γ| ≤ 2 ∧ |2 * β + γ| ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc |β + γ| = |(β + γ / 2) + γ / 2| := by ring_nf
      _ ≤ |β + γ / 2| + |γ / 2| := abs_add_le _ _
      _ ≤ 1 := h
  · calc |β| = |(β + γ / 2) - γ / 2| := by ring_nf
      _ ≤ |β + γ / 2| + |γ / 2| := abs_sub _ _
      _ ≤ 1 := h
  · have hhalf : |γ / 2| ≤ 1 := (le_add_of_nonneg_left (abs_nonneg _)).trans h
    rw [abs_div, abs_two] at hhalf
    linarith
  · have h2 : |β + γ / 2| ≤ 1 := (le_add_of_nonneg_right (abs_nonneg _)).trans h
    rw [show 2 * β + γ = 2 * (β + γ / 2) by ring, abs_mul, abs_two]
    linarith

private lemma neg_part_gamma_two_beta_add_gamma_le {β γ : ℝ}
    (hρ : |β + γ / 2| + |γ / 2| ≤ 1) (hγβ : 0 ≤ γ * (β + γ)) :
    -(γ * (2 * β + γ)) ≤ 4 * |1 - β - γ| := by
  obtain ⟨_, _, hγ_le, h2βγ⟩ := abs_add_half_le_one_props hρ
  rcases le_or_gt 0 γ with hγ0 | hγ0
  · have h_sub : -(β + γ / 2) + γ / 2 ≤ 1 := by
      linarith [neg_le_abs (β + γ / 2), le_abs_self (γ / 2)]
    have h1 : -(2 * β + γ) ≤ |1 - β - γ| := by
      have : -(2 * β + γ) ≤ 1 - β - γ := by linarith
      exact this.trans (le_abs_self _)
    have hmul : -(γ * (2 * β + γ)) ≤ γ * |1 - β - γ| := by nlinarith
    have hγ_le2 : γ ≤ 2 := (le_abs_self γ).trans hγ_le
    nlinarith [abs_nonneg (1 - β - γ)]
  · have hβγ_nonpos : β + γ ≤ 0 := by nlinarith
    have h1_le : 1 ≤ |1 - β - γ| := by
      have : 1 ≤ 1 - β - γ := by linarith
      exact this.trans (le_abs_self _)
    have hbd : -(γ * (2 * β + γ)) ≤ 4 := by
      have hmul : |γ * (2 * β + γ)| ≤ 2 * 2 := by
        rw [abs_mul]
        exact mul_le_mul hγ_le h2βγ (abs_nonneg _) zero_le_two
      linarith [neg_le_abs (γ * (2 * β + γ))]
    linarith

/-- Square-summability of resolvent residuals ``(i).
The hypothesis `∀ k, 0 ≤ γ k * (β k + γ k)` expresses `inf_k γ_k (β_k + γ_k) ≥ 0` without
relying on Lean's `⨅` default value `0` on sets not bounded below. -/
theorem summable_gppaIter_sub_resolvent_sq {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖) :
    let x := gppaIter u A c α β γ δ e x₀
    Summable fun k ↦ γ k * (2 * β k + γ k) * ‖x k - resolvent A (c k) (x k)‖ ^ 2 := by
  intro x
  have hx_bdd : IsBounded (range x) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd (Or.inl hzer)
  obtain ⟨p, hp⟩ := hzer
  obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  let L₁ : ℝ := max 0 R₁ + ‖p‖
  let D : ℝ := max 0 R₁ + max 0 R₂
  have hx_p_le : ∀ k, ‖x k - p‖ ≤ L₁ := fun k ↦ by
    have hxk : ‖x k‖ ≤ max 0 R₁ := (hR₁ (x k) (mem_range_self k)).trans (le_max_right 0 R₁)
    exact (norm_sub_le _ _).trans (add_le_add hxk le_rfl)
  have hres_le : ∀ k, ‖x k - resolvent A (c k) (x k)‖ ≤ D := fun k ↦ by
    have hxk : ‖x k‖ ≤ max 0 R₁ := (hR₁ (x k) (mem_range_self k)).trans (le_max_right 0 R₁)
    have hJk : ‖resolvent A (c k) (x k)‖ ≤ max 0 R₂ :=
      (hR₂ (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 R₂)
    exact (norm_sub_le _ _).trans (add_le_add hxk hJk)
  let M : ℕ → ℝ := fun k ↦ |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * ‖p‖
  have hM_sum : Summable M := ((hα_sum.mul_right ‖u‖).add hδe_sum).add (hφ_sum.mul_right ‖p‖)
  let a : ℕ → ℝ := fun k ↦ γ k * (2 * β k + γ k) * ‖x k - resolvent A (c k) (x k)‖ ^ 2
  let negPart : ℕ → ℝ := fun k ↦ max 0 (-a k)
  let posPart : ℕ → ℝ := fun k ↦ a k + negPart k
  have hneg_le : ∀ k, negPart k ≤ 4 * D ^ 2 * |1 - β k - γ k| := fun k ↦ by
    have h1 := neg_part_gamma_two_beta_add_gamma_le (hρ k) (hγβ k)
    have hsq : ‖x k - resolvent A (c k) (x k)‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hres_le k) 2
    have h2 : -a k ≤ 4 * D ^ 2 * |1 - β k - γ k| := by
      dsimp only [a]
      rw [show -(γ k * (2 * β k + γ k) * ‖x k - resolvent A (c k) (x k)‖ ^ 2) =
          (-(γ k * (2 * β k + γ k))) * ‖x k - resolvent A (c k) (x k)‖ ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans
        (by
          calc 4 * |1 - β k - γ k| * ‖x k - resolvent A (c k) (x k)‖ ^ 2
              ≤ 4 * |1 - β k - γ k| * D ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = 4 * D ^ 2 * |1 - β k - γ k| := by ring)
    exact max_le (by positivity) h2
  have hneg_sum : Summable negPart :=
    Summable.of_nonneg_of_le (fun _ ↦ le_max_left _ _) hneg_le (hφ_sum.mul_left (4 * D ^ 2))
  have hstep : ∀ k, a k ≤ ‖x k - p‖ ^ 2 - ‖x (k + 1) - p‖ ^ 2 + 2 * L₁ * M k := fun k ↦ by
    have h := norm_gppaIter_succ_sub_sq_le_sub_resolvent hA hc u α β γ δ e x₀ hp hγβ k
    have hβγ_sq : (β k + γ k) ^ 2 ≤ 1 := by
      have h1 := (abs_add_half_le_one_props (hρ k)).1
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hnorm1 : (β k + γ k) ^ 2 * ‖x k - p‖ ^ 2 ≤ ‖x k - p‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hβγ_sq
    have hM_le : ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ ≤ M k := by
      calc ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖
          ≤ ‖α k • u + δ k • e k‖ + ‖(1 - β k - γ k) • p‖ := norm_sub_le _ _
        _ ≤ (‖α k • u‖ + ‖δ k • e k‖) + ‖(1 - β k - γ k) • p‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = M k := by
            rw [norm_smul (α k) u, norm_smul (1 - β k - γ k) p,
              Real.norm_eq_abs, Real.norm_eq_abs]
    have hL_nn : 0 ≤ L₁ := by positivity
    have hM_nn : 0 ≤ M k := by dsimp only [M]; positivity
    have hprod : 2 * ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ * ‖x (k + 1) - p‖ ≤
        2 * L₁ * M k := by
      calc 2 * ‖α k • u + δ k • e k - (1 - β k - γ k) • p‖ * ‖x (k + 1) - p‖
          ≤ 2 * M k * L₁ := mul_le_mul (mul_le_mul_of_nonneg_left hM_le zero_le_two)
            (hx_p_le (k + 1)) (norm_nonneg _) (by positivity)
        _ = 2 * L₁ * M k := by ring
    dsimp only [a]; linarith
  have hpos_sum : Summable posPart := by
    refine summable_of_sum_range_le (c := ‖x 0 - p‖ ^ 2 + 2 * L₁ * ∑' i, M i + ∑' i, negPart i)
      (fun k ↦ by dsimp only [posPart, negPart]; linarith [le_max_right 0 (-a k)]) fun n ↦ ?_
    have hsum_le : ∑ i ∈ range n, a i ≤
        ∑ i ∈ range n, (‖x i - p‖ ^ 2 - ‖x (i + 1) - p‖ ^ 2) +
          ∑ i ∈ range n, (2 * L₁ * M i) := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun i _ ↦ hstep i
    have htel : ∑ i ∈ range n, (‖x i - p‖ ^ 2 - ‖x (i + 1) - p‖ ^ 2) =
        ‖x 0 - p‖ ^ 2 - ‖x n - p‖ ^ 2 := sum_range_sub' (fun i ↦ ‖x i - p‖ ^ 2) n
    rw [htel] at hsum_le
    have hM_bd : ∑ i ∈ range n, (2 * L₁ * M i) ≤ 2 * L₁ * ∑' i, M i := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hM_sum.sum_le_tsum (range n) fun i _ ↦ by
        dsimp only [M]; positivity) (by positivity)
    have hneg_bd : ∑ i ∈ range n, negPart i ≤ ∑' i, negPart i :=
      hneg_sum.sum_le_tsum (range n) fun _ _ ↦ le_max_left _ _
    have ha_bd : ∑ i ∈ range n, a i ≤ ‖x 0 - p‖ ^ 2 + 2 * L₁ * ∑' i, M i := by
      linarith [sq_nonneg ‖x n - p‖]
    have hsplit : ∑ i ∈ range n, posPart i = ∑ i ∈ range n, a i + ∑ i ∈ range n, negPart i := by
      dsimp only [posPart]; rw [sum_add_distrib]
    linarith
  simpa only [posPart, add_sub_cancel_right] using hpos_sum.sub hneg_sum

/-- Vanishing `liminf` of resolvent residuals when `∑ γ_k (2 β_k + γ_k) = ∞`
(``(ii)).
The hypothesis `∀ k, 0 ≤ γ k * (2 * β k + γ k)` expresses `inf_k γ_k (2 β_k + γ_k) ≥ 0`
without relying on Lean's `⨅` default value `0` on sets not bounded below. -/
theorem liminf_norm_gppaIter_sub_resolvent_zero {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hdiv : ¬ Summable fun k ↦ γ k * (2 * β k + γ k))
    (hnn : ∀ k, 0 ≤ γ k * (2 * β k + γ k)) :
    let x := gppaIter u A c α β γ δ e x₀
    liminf (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop = 0 := by
  intro x
  have hsum := summable_gppaIter_sub_resolvent_sq hA hzer hc u α β γ δ e x₀ hρ hγβ
    hα_sum hφ_sum hδe_sum
  by_contra hne
  have hge0 : 0 ≤ liminf (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop := by
    have hx_bdd := isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
    have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd (Or.inl hzer)
    obtain ⟨R₁, hR₁⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
    obtain ⟨R₂, hR₂⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
    have hbddU : IsBoundedUnder (· ≤ ·) atTop
        (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) :=
      isBoundedUnder_of ⟨max 0 R₁ + max 0 R₂, fun k ↦
        (norm_sub_le _ _).trans (add_le_add ((hR₁ _ (mem_range_self k)).trans (le_max_right 0 R₁))
          ((hR₂ _ (mem_range_self k)).trans (le_max_right 0 R₂)))⟩
    exact le_liminf_of_le hbddU.isCoboundedUnder_ge (Eventually.of_forall fun _ ↦ norm_nonneg _)
  have hpos : 0 < liminf (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop :=
    lt_of_le_of_ne hge0 (Ne.symm hne)
  let ε := liminf (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop / 2
  have hε_pos : 0 < ε := half_pos hpos
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (half_lt_self hpos)
    (isBoundedUnder_ge_of_nonneg _ fun _ ↦ norm_nonneg _))
  have htail : Summable fun k ↦ γ (k + N) * (2 * β (k + N) + γ (k + N)) := by
    refine Summable.of_nonneg_of_le (fun k ↦ hnn (k + N)) (fun k ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum).mul_left (ε ^ 2)⁻¹)
    have hlt := hN (k + N) (Nat.le_add_left N k)
    have hsq : ε ^ 2 ≤ ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2 :=
      pow_le_pow_left₀ hε_pos.le hlt.le 2
    have hmul : ε ^ 2 * (γ (k + N) * (2 * β (k + N) + γ (k + N))) ≤
        γ (k + N) * (2 * β (k + N) + γ (k + N)) *
          ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2 := by
      rw [mul_comm (ε ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq (hnn (k + N))
    calc γ (k + N) * (2 * β (k + N) + γ (k + N))
        = (ε ^ 2)⁻¹ * (ε ^ 2 * (γ (k + N) * (2 * β (k + N) + γ (k + N)))) := by
          rw [← mul_assoc, inv_mul_cancel₀ (sq_pos_of_pos hε_pos).ne', one_mul]
      _ ≤ (ε ^ 2)⁻¹ * (γ (k + N) * (2 * β (k + N) + γ (k + N)) *
            ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
  exact hdiv ((summable_nat_add_iff N).mp htail)

/-- Asymptotic regularity under `liminf γ_k (2 β_k + γ_k) > 0` (``(iii)). -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_liminf_pos {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hli : 0 < liminf (fun k ↦ γ k * (2 * β k + γ k)) atTop) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hsum := summable_gppaIter_sub_resolvent_sq hA hzer hc u α β γ δ e x₀ hρ hγβ
    hα_sum hφ_sum hδe_sum
  have hbddL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ γ k * (2 * β k + γ k) :=
    isBoundedUnder_of ⟨-4, fun k ↦ by
      obtain ⟨_, _, hγ, h2βγ⟩ := abs_add_half_le_one_props (hρ k)
      have habs : |γ k * (2 * β k + γ k)| ≤ 4 := by
        rw [abs_mul]; exact (mul_le_mul hγ h2βγ (abs_nonneg _) zero_le_two).trans (by norm_num)
      linarith [neg_abs_le (γ k * (2 * β k + γ k))]⟩
  let η : ℝ := liminf (fun k ↦ γ k * (2 * β k + γ k)) atTop / 2
  have hη_pos : 0 < η := half_pos hli
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf (half_lt_self hli) hbddL)
  have htail_sq : Summable fun k ↦ ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      (((summable_nat_add_iff N).mpr hsum).mul_left η⁻¹)
    have hηk : η < γ (k + N) * (2 * β (k + N) + γ (k + N)) := hN (k + N) (Nat.le_add_left N k)
    have hmul : η * ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2 ≤
        γ (k + N) * (2 * β (k + N) + γ (k + N)) *
          ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hηk.le (sq_nonneg _)
    calc ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2
        = η⁻¹ * (η * ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2) := by
          rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul]
      _ ≤ η⁻¹ * (γ (k + N) * (2 * β (k + N) + γ (k + N)) *
            ‖x (k + N) - resolvent A (c (k + N)) (x (k + N))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hη_pos.le)
  have hsq_lim : Tendsto (fun k ↦ ‖x k - resolvent A (c k) (x k)‖ ^ 2) atTop (𝓝 0) :=
    ((summable_nat_add_iff N).mp htail_sq).tendsto_atTop_zero
  have hnorm_lim : Tendsto (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_lim

/-- Weak cluster inclusion under `liminf γ_k (2 β_k + γ_k) > 0` (``(iv)).
-/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_liminf_pos {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hli : 0 < liminf (fun k ↦ γ k * (2 * β k + γ k)) atTop) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A := by
  have hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  have hres := tendsto_gppaIter_sub_resolvent_zero_of_liminf_pos hA hzer hc u α β γ δ e x₀
    hρ hγβ hα_sum hφ_sum hδe_sum hli
  refine ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc ?_⟩
  rcases hc_cond with hc_inf | hc_top
  · exact Or.inl ⟨hc_inf, hres⟩
  · exact Or.inr ⟨hc_top, hx_bdd, 0, by simpa using hres⟩

end AsymptoticRegularityCore

end Papers.arxiv_2110_07015
