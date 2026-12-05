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

public import Papers.arxiv_2110_07015.AsymptoticRegularity

/-!
# Xu–Wang-Type Asymptotic Regularity of GPPA Iterates

Formalization of `prop:weakclustersXY` in Section 3 (*Asymptotic regularity*) of Hui Ouyang,
*Weak and Strong Convergence of Generalized Proximal Point Algorithms with Relaxed Parameters*
(`arXiv:2110.07015`):

- `isBounded_resolvent_gppaIter_of_limsup_abs_lt_one` (``(i));
- `tendsto_gppaIter_sub_resolvent_zero_of_limsup` (``(ii));
- `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup` (``(iii)).

All `liminf`/`limsup` hypotheses include explicit `IsBoundedUnder` guards.
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section AsymptoticRegularityXY

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bddAbove_abs_of_tendsto {f : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l)) :
    BddAbove (range fun k ↦ |f k|) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk := hR (f k) (mem_range_self k)
  rwa [Real.norm_eq_abs] at hk

private lemma bddAbove_norm_of_tendsto' {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {l : E}
    (hf : Tendsto f atTop (𝓝 l)) : BddAbove (range fun k ↦ ‖f k‖) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hR (f k) (mem_range_self k)

/-- Boundedness of `(J_{c_k A} x_k)` under relaxed `limsup/liminf` conditions
(``(i)). -/
theorem isBounded_resolvent_gppaIter_of_limsup_abs_lt_one {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hβγ : ∀ k, β k + γ k ≤ 1)
    (hα : Tendsto α atTop (𝓝 0))
    (hβ_bdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦ |β k|)
    (hβ_ls : limsup (fun k ↦ |β k|) atTop < 1)
    (hψ : Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0))
    (hη_bddL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - γ k / 2)
    (hη_li : 0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop)
    (hδe : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0)) :
    IsBounded (range fun k ↦ resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k)) := by
  let a : ℝ := liminf (fun k ↦ 1 - β k - γ k / 2) atTop / 2
  have ha_pos : 0 < a := half_pos hη_li
  have hev_η : ∀ᶠ k in atTop, a < 1 - β k - γ k / 2 :=
    eventually_lt_of_lt_liminf (half_lt_self hη_li) hη_bddL
  have hev_β : ∀ᶠ k in atTop, |β k| < 1 := eventually_lt_of_limsup_lt hβ_ls hβ_bdd
  have hev_ψ : ∀ᶠ k in atTop, |1 - α k - β k - γ k| < a / 4 := by
    have h := (by simpa only [abs_zero] using hψ.abs :
      Tendsto (fun k ↦ |1 - α k - β k - γ k|) atTop (𝓝 0))
    exact h.eventually (gt_mem_nhds (by positivity))
  have hev_α : ∀ᶠ k in atTop, |α k| < a / 4 := by
    have h := (by simpa only [abs_zero] using hα.abs : Tendsto (fun k ↦ |α k|) atTop (𝓝 0))
    exact h.eventually (gt_mem_nhds (by positivity))
  have hev_γ : ∀ᶠ k in atTop, a ≤ |γ k| ∧ |γ k| ≤ 2 := by
    refine (hev_η.and (hev_β.and (hev_ψ.and hev_α))).mono fun k ⟨hηk, hβk, hψk, hαk⟩ ↦ ?_
    have hψ_ub : 1 - α k - β k - γ k < a / 4 := (le_abs_self _).trans_lt hψk
    have hα_ub : α k < a / 4 := (le_abs_self _).trans_lt hαk
    have hγ_pos : a < γ k := by linarith
    have hγ_ub : γ k ≤ 2 := by linarith [hβγ k, neg_le_abs (β k)]
    rw [abs_of_pos (ha_pos.trans hγ_pos)]
    exact ⟨hγ_pos.le, hγ_ub⟩
  have hγ_li : (0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop := by
    refine (EReal.coe_pos.mpr ha_pos).trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
    exact hev_γ.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h.1
  have hβ_abs_bdd : BddAbove (range fun k ↦ |β k|) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_β
    refine ⟨max 1 (∑ i ∈ range N, |β i|), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases le_or_gt N k with hk | hk
    · exact (hN k hk).le.trans (le_max_left _ _)
    · exact (single_le_sum (fun i _ ↦ abs_nonneg (β i)) (mem_range.mpr hk)).trans
        (le_max_right _ _)
  exact isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
    (Or.inr ⟨hγ_li, bddAbove_abs_of_tendsto hα, hβ_abs_bdd, bddAbove_norm_of_tendsto' hδe⟩)

/-- Xu–Wang–type asymptotic regularity ``(ii). -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_limsup {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hβγ : ∀ k, β k + γ k ≤ 1)
    (hα : Tendsto α atTop (𝓝 0))
    (hβ_bdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦ |β k|)
    (hβ_ls : limsup (fun k ↦ |β k|) atTop < 1)
    (hψ : Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0))
    (hη_bddL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - γ k / 2)
    (hη_bddU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 1 - β k - γ k / 2)
    (hη_li : 0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop)
    (hη_ls : limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1)
    (hδe : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0))
    (hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0)) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hJ_bdd := isBounded_resolvent_gppaIter_of_limsup_abs_lt_one hA hc u α β γ δ e x₀ hx_bdd
    hβγ hα hβ_bdd hβ_ls hψ hη_bddL hη_li hδe
  let η : ℕ → ℝ := fun k ↦ 1 - β k - γ k / 2
  let a : ℝ := liminf η atTop / 2
  let b : ℝ := (limsup η atTop + 1) / 2
  let d : ℝ := (limsup (fun k ↦ |β k|) atTop + 1) / 2
  have ha_pos : 0 < a := half_pos hη_li
  have hb_lt1 : b < 1 := by dsimp only [b]; linarith
  have hd_lt1 : d < 1 := by dsimp only [d]; linarith
  have hev_a : ∀ᶠ k in atTop, a < η k := eventually_lt_of_lt_liminf (half_lt_self hη_li) hη_bddL
  have hev_b : ∀ᶠ k in atTop, η k < b :=
    eventually_lt_of_limsup_lt (by dsimp only [b]; linarith) hη_bddU
  have hev_d : ∀ᶠ k in atTop, |β k| < d :=
    eventually_lt_of_limsup_lt (by dsimp only [d]; linarith) hβ_bdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_a.and (hev_b.and hev_d))
  have hη_ge : ∀ k ≥ N, a < η k := fun k hk ↦ (hN k hk).1
  have hη_le : ∀ k ≥ N, η k < b := fun k hk ↦ (hN k hk).2.1
  have hβ_lt : ∀ k ≥ N, |β k| < d := fun k hk ↦ (hN k hk).2.2
  have hγ_bd : ∀ k ≥ N, |γ k| ≤ 2 := fun k hk ↦ by
    have hη_lt1 : η k < 1 := (hη_le k hk).trans hb_lt1
    have hβ_lt1 : |β k| < 1 := (hβ_lt k hk).trans hd_lt1
    have hβ_bounds := abs_lt.mp hβ_lt1
    dsimp only [η] at hη_lt1
    exact abs_le.mpr ⟨by linarith, by linarith [hβγ k]⟩
  have hratio_le1 : ∀ k ≥ N, |γ k| / (2 * η k) ≤ 1 := fun k hk ↦ by
    have hη_pos : 0 < η k := ha_pos.trans (hη_ge k hk)
    have hβ_abs1 : |β k| < 1 := (hβ_lt k hk).trans hd_lt1
    rw [div_le_one (by positivity)]
    have hsum : |γ k| + γ k + 2 * β k ≤ 2 := by
      rcases le_or_gt (γ k) 0 with hγ0 | hγ0
      · rw [abs_of_nonpos hγ0]; linarith [le_abs_self (β k)]
      · rw [abs_of_pos hγ0]; linarith [hβγ k]
    dsimp only [η]
    linarith
  let T : ℕ → H → H := fun k ↦ reflectedResolvent A (c k)
  let y : ℕ → H := fun k ↦ (η k)⁻¹ • ((γ k / 2) • T k (x k) + α k • u + δ k • e k)
  let u' : ℕ → H := fun n ↦ x (N + n)
  let v' : ℕ → H := fun n ↦ y (N + n)
  let η' : ℕ → ℝ := fun n ↦ η (N + n)
  have hη'_pos : ∀ n, 0 < η' n := fun n ↦ ha_pos.trans (hη_ge (N + n) (Nat.le_add_right N n))
  have hη'_lt1 : ∀ n, η' n < 1 := fun n ↦ (hη_le (N + n) (Nat.le_add_right N n)).trans hb_lt1
  have hrec' : ∀ n, u' (n + 1) = (1 - η' n) • u' n + η' n • v' n := fun n ↦ by
    dsimp only [u', v', η']
    rw [show N + (n + 1) = N + n + 1 by omega]
    dsimp only [y]
    rw [smul_smul, mul_inv_cancel₀ (ha_pos.trans (hη_ge (N + n) (Nat.le_add_right N n))).ne',
      one_smul, show 1 - η (N + n) = β (N + n) + γ (N + n) / 2 by dsimp only [η]; ring]
    simpa only [add_assoc] using gppaIter_succ_reflectedResolvent u A c α β γ δ e x₀ (N + n)
  obtain ⟨Mx, hMx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨MJ, hMJ⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  let Mx0 := max 0 Mx
  let MJ0 := max 0 MJ
  have hT_bd : ∀ k, ‖T k (x k)‖ ≤ 2 * MJ0 + Mx0 := fun k ↦ by
    have hxk : ‖x k‖ ≤ Mx0 := (hMx (x k) (mem_range_self k)).trans (le_max_right 0 Mx)
    have hJk : ‖resolvent A (c k) (x k)‖ ≤ MJ0 :=
      (hMJ (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 MJ)
    calc ‖T k (x k)‖ = ‖(2 : ℝ) • resolvent A (c k) (x k) - x k‖ := by
          dsimp only [T]; rw [reflectedResolvent_apply]
      _ ≤ ‖(2 : ℝ) • resolvent A (c k) (x k)‖ + ‖x k‖ := norm_sub_le _ _
      _ = 2 * ‖resolvent A (c k) (x k)‖ + ‖x k‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ 2 * MJ0 + Mx0 := by linarith
  have hTx_bd : ∀ k, ‖T k (x k) - x k‖ ≤ 2 * (Mx0 + MJ0) := fun k ↦ by
    calc ‖T k (x k) - x k‖ ≤ ‖T k (x k)‖ + ‖x k‖ := norm_sub_le _ _
      _ ≤ (2 * MJ0 + Mx0) + Mx0 := add_le_add (hT_bd k)
          ((hMx (x k) (mem_range_self k)).trans (le_max_right 0 Mx))
      _ = 2 * (Mx0 + MJ0) := by ring
  have hu'_bdd : IsBounded (range u') :=
    hx_bdd.subset (fun _ ⟨n, hn⟩ ↦ hn ▸ mem_range_self (N + n))
  have hv'_bdd : IsBounded (range v') := by
    obtain ⟨A₀, hA₀⟩ := bddAbove_abs_of_tendsto hα
    obtain ⟨D₀, hD₀⟩ := bddAbove_norm_of_tendsto' hδe
    let Bv := (2 * MJ0 + Mx0) + a⁻¹ * (max 0 A₀ * ‖u‖ + max 0 D₀)
    refine isBounded_iff_forall_norm_le.mpr ⟨Bv, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hn : N ≤ N + n := Nat.le_add_right N n
    have hη_n : a < η (N + n) := hη_ge (N + n) hn
    have h1 : |γ (N + n)| ≤ 2 * η (N + n) := by
      have := hratio_le1 (N + n) hn
      rwa [div_le_one (by linarith)] at this
    have h2 : |γ (N + n) / 2| ≤ η (N + n) := by
      rw [abs_div, abs_two]; linarith
    have hnum : ‖(γ (N + n) / 2) • T (N + n) (x (N + n)) + α (N + n) • u +
        δ (N + n) • e (N + n)‖ ≤
        η (N + n) * (2 * MJ0 + Mx0) + max 0 A₀ * ‖u‖ + max 0 D₀ := by
      have hα_n : |α (N + n)| ≤ max 0 A₀ := (hA₀ (mem_range_self _)).trans (le_max_right 0 A₀)
      have hδ_n : ‖δ (N + n) • e (N + n)‖ ≤ max 0 D₀ :=
        (hD₀ (mem_range_self _)).trans (le_max_right 0 D₀)
      calc ‖(γ (N + n) / 2) • T (N + n) (x (N + n)) + α (N + n) • u + δ (N + n) • e (N + n)‖
          ≤ ‖(γ (N + n) / 2) • T (N + n) (x (N + n)) + α (N + n) • u‖ +
              ‖δ (N + n) • e (N + n)‖ := norm_add_le _ _
        _ ≤ (‖(γ (N + n) / 2) • T (N + n) (x (N + n))‖ + ‖α (N + n) • u‖) +
              ‖δ (N + n) • e (N + n)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = |γ (N + n) / 2| * ‖T (N + n) (x (N + n))‖ + |α (N + n)| * ‖u‖ +
              ‖δ (N + n) • e (N + n)‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
                Real.norm_eq_abs]
        _ ≤ η (N + n) * (2 * MJ0 + Mx0) + max 0 A₀ * ‖u‖ + max 0 D₀ := by
            have ha1 := mul_le_mul h2 (hT_bd (N + n)) (norm_nonneg _) (by linarith)
            have ha2 := mul_le_mul_of_nonneg_right hα_n (norm_nonneg u)
            linarith
    have hdiv_le : (η (N + n))⁻¹ * (η (N + n) * (2 * MJ0 + Mx0) + max 0 A₀ * ‖u‖ + max 0 D₀) ≤
        Bv := by
      have hinv : (η (N + n))⁻¹ ≤ a⁻¹ := inv_anti₀ ha_pos hη_n.le
      have hne0 : η (N + n) ≠ 0 := (ha_pos.trans hη_n).ne'
      rw [mul_add, mul_add, ← mul_assoc, inv_mul_cancel₀ hne0, one_mul]
      have : (η (N + n))⁻¹ * (max 0 A₀ * ‖u‖) ≤ a⁻¹ * (max 0 A₀ * ‖u‖) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
      have : (η (N + n))⁻¹ * max 0 D₀ ≤ a⁻¹ * max 0 D₀ :=
        mul_le_mul_of_nonneg_right hinv (le_max_left 0 D₀)
      dsimp only [Bv]; linarith
    calc ‖v' n‖ = (η (N + n))⁻¹ * ‖(γ (N + n) / 2) • T (N + n) (x (N + n)) + α (N + n) • u +
          δ (N + n) • e (N + n)‖ := by
          dsimp only [v', y]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ha_pos.trans hη_n).le)]
      _ ≤ Bv :=
          (mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (ha_pos.trans hη_n).le)).trans hdiv_le
  have hη'_bdL : IsBoundedUnder (· ≥ ·) atTop η' :=
    isBoundedUnder_of ⟨a, fun n ↦ (hη_ge (N + n) (Nat.le_add_right N n)).le⟩
  have hη'_bdU : IsBoundedUnder (· ≤ ·) atTop η' :=
    isBoundedUnder_of ⟨b, fun n ↦ (hη_le (N + n) (Nat.le_add_right N n)).le⟩
  have hη'_li : 0 < liminf η' atTop :=
    ha_pos.trans_le (le_liminf_of_le hη'_bdU.isCoboundedUnder_ge
      (Eventually.of_forall fun n ↦ (hη_ge (N + n) (Nat.le_add_right N n)).le))
  have hη'_ls : limsup η' atTop < 1 :=
    (limsup_le_of_le hη'_bdL.isCoboundedUnder_le
      (Eventually.of_forall fun n ↦ (hη_le (N + n) (Nat.le_add_right N n)).le)).trans_lt hb_lt1
  let coeffDiff : ℕ → ℝ := fun k ↦ |γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k)|
  let αDiff : ℕ → ℝ := fun k ↦ |α (k + 1) / η (k + 1) - α k / η k|
  let δDiff : ℕ → ℝ := fun k ↦
    ‖(η (k + 1))⁻¹ • (δ (k + 1) • e (k + 1)) - (η k)⁻¹ • (δ k • e k)‖
  let Λ : ℕ → ℝ := fun k ↦
    |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0)) + coeffDiff k * (2 * MJ0 + Mx0) +
      αDiff k * ‖u‖ + δDiff k
  have hv_step : ∀ n, ‖v' (n + 1) - v' n‖ - ‖u' (n + 1) - u' n‖ ≤ Λ (N + n) := fun n ↦ by
    let k := N + n
    have hk_ge : N ≤ k := Nat.le_add_right N n
    have hk1_ge : N ≤ k + 1 := Nat.le_add_right N (n + 1)
    have hT_split :
        ‖(γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
          (γ k / (2 * η k)) • T k (x k)‖ ≤
          ‖u' (n + 1) - u' n‖ + |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0)) +
            coeffDiff k * (2 * MJ0 + Mx0) := by
      have hid : (γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
            (γ k / (2 * η k)) • T k (x k) =
          (γ (k + 1) / (2 * η (k + 1))) • (T (k + 1) (x (k + 1)) - T k (x (k + 1))) +
            (γ (k + 1) / (2 * η (k + 1))) • (T k (x (k + 1)) - T k (x k)) +
            (γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k)) • T k (x k) := by
        rw [smul_sub, smul_sub, sub_smul]
        abel
      have hratio : |γ (k + 1) / (2 * η (k + 1))| ≤ 1 := by
        rw [abs_div, abs_of_pos (mul_pos zero_lt_two (ha_pos.trans (hη_ge (k + 1) hk1_ge)))]
        exact hratio_le1 (k + 1) hk1_ge
      have hpert : ‖T (k + 1) (x (k + 1)) - T k (x (k + 1))‖ ≤
          |1 - c k / c (k + 1)| * ‖T (k + 1) (x (k + 1)) - x (k + 1)‖ :=
        norm_reflectedResolvent_sub_le hA (hc (k + 1)) (hc k) (x (k + 1))
      have hnonexp : ‖T k (x (k + 1)) - T k (x k)‖ ≤ ‖x (k + 1) - x k‖ := by
        dsimp only [T]
        simpa [dist_eq_norm, NNReal.coe_one, one_mul] using
          (lipschitzWith_one_reflectedResolvent hA (hc k)).dist_le_mul (x (k + 1)) (x k)
      have h1 : ‖(γ (k + 1) / (2 * η (k + 1))) • (T (k + 1) (x (k + 1)) - T k (x (k + 1)))‖ ≤
          |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0)) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |γ (k + 1) / (2 * η (k + 1))| * ‖T (k + 1) (x (k + 1)) - T k (x (k + 1))‖
            ≤ 1 * ‖T (k + 1) (x (k + 1)) - T k (x (k + 1))‖ :=
              mul_le_mul_of_nonneg_right hratio (norm_nonneg _)
          _ = ‖T (k + 1) (x (k + 1)) - T k (x (k + 1))‖ := one_mul _
          _ ≤ |1 - c k / c (k + 1)| * ‖T (k + 1) (x (k + 1)) - x (k + 1)‖ := hpert
          _ ≤ |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0)) :=
              mul_le_mul_of_nonneg_left (hTx_bd (k + 1)) (abs_nonneg _)
      have h2 : ‖(γ (k + 1) / (2 * η (k + 1))) • (T k (x (k + 1)) - T k (x k))‖ ≤
          ‖u' (n + 1) - u' n‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hequ : x (k + 1) - x k = u' (n + 1) - u' n := by
          dsimp only [u', k]; rw [show N + (n + 1) = N + n + 1 by omega]
        rw [← hequ]
        exact (mul_le_mul_of_nonneg_right hratio (norm_nonneg _)).trans
          (by rw [one_mul]; exact hnonexp)
      have h3 : ‖(γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k)) • T k (x k)‖ ≤
          coeffDiff k * (2 * MJ0 + Mx0) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hT_bd k) (abs_nonneg _)
      calc ‖(γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
              (γ k / (2 * η k)) • T k (x k)‖
          ≤ ‖(γ (k + 1) / (2 * η (k + 1))) • (T (k + 1) (x (k + 1)) - T k (x (k + 1))) +
              (γ (k + 1) / (2 * η (k + 1))) • (T k (x (k + 1)) - T k (x k))‖ +
              ‖(γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k)) • T k (x k)‖ := by
            rw [hid]; exact norm_add_le _ _
        _ ≤ (‖(γ (k + 1) / (2 * η (k + 1))) • (T (k + 1) (x (k + 1)) - T k (x (k + 1)))‖ +
              ‖(γ (k + 1) / (2 * η (k + 1))) • (T k (x (k + 1)) - T k (x k))‖) +
              ‖(γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k)) • T k (x k)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖u' (n + 1) - u' n‖ + |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0)) +
              coeffDiff k * (2 * MJ0 + Mx0) := by linarith
    have hv_split : v' (n + 1) - v' n =
        ((γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) - (γ k / (2 * η k)) • T k (x k)) +
          (α (k + 1) / η (k + 1) - α k / η k) • u +
          ((η (k + 1))⁻¹ • (δ (k + 1) • e (k + 1)) - (η k)⁻¹ • (δ k • e k)) := by
      have hy_eq : ∀ m, N ≤ m → y m = (γ m / (2 * η m)) • T m (x m) + (α m / η m) • u +
          (η m)⁻¹ • (δ m • e m) := fun m hm ↦ by
        have hne : η m ≠ 0 := (ha_pos.trans (hη_ge m hm)).ne'
        have hsc : (η m)⁻¹ * (γ m / 2) = γ m / (2 * η m) := by field_simp
        dsimp only [y]
        rw [smul_add, smul_add, smul_smul _ (γ m / 2), hsc, smul_smul _ (α m),
          ← div_eq_inv_mul]
      dsimp only [v', k]
      rw [show N + (n + 1) = N + n + 1 by omega, hy_eq _ hk1_ge, hy_eq _ hk_ge, sub_smul]
      abel
    have hv_le : ‖v' (n + 1) - v' n‖ ≤ ‖u' (n + 1) - u' n‖ + Λ k := by
      calc ‖v' (n + 1) - v' n‖
          ≤ ‖((γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
              (γ k / (2 * η k)) • T k (x k)) + (α (k + 1) / η (k + 1) - α k / η k) • u‖ +
              δDiff k := by rw [hv_split]; exact norm_add_le _ _
        _ ≤ (‖(γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
              (γ k / (2 * η k)) • T k (x k)‖ + ‖(α (k + 1) / η (k + 1) - α k / η k) • u‖) +
              δDiff k := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖(γ (k + 1) / (2 * η (k + 1))) • T (k + 1) (x (k + 1)) -
              (γ k / (2 * η k)) • T k (x k)‖ + αDiff k * ‖u‖ + δDiff k := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖u' (n + 1) - u' n‖ + Λ k := by dsimp only [Λ]; linarith
    linarith
  have hΛ_lim : Tendsto Λ atTop (𝓝 0) := by
    have hcoeff_bd : ∀ k ≥ N, coeffDiff k ≤ (2 * a ^ 2)⁻¹ * (2 * |1 - α k - β k - γ k| +
        2 * |1 - α (k + 1) - β (k + 1) - γ (k + 1)| + 2 * |α k| + 2 * |α (k + 1)|) := by
      intro k hk
      have hk1 : N ≤ k + 1 := Nat.le_succ_of_le hk
      have hηk : a < η k := hη_ge k hk
      have hηk1 : a < η (k + 1) := hη_ge (k + 1) hk1
      have hγk := hγ_bd k hk
      have hγk1 := hγ_bd (k + 1) hk1
      have hid : γ (k + 1) / (2 * η (k + 1)) - γ k / (2 * η k) =
          (γ (k + 1) * (1 - β k) - γ k * (1 - β (k + 1))) / (2 * (η (k + 1) * η k)) := by
        have hid2 : η k = (1 - β k) - γ k / 2 := rfl
        have hid3 : η (k + 1) = (1 - β (k + 1)) - γ (k + 1) / 2 := rfl
        have hne1 : η k ≠ 0 := (ha_pos.trans hηk).ne'
        have hne2 : η (k + 1) ≠ 0 := (ha_pos.trans hηk1).ne'
        field_simp
        rw [hid2, hid3]
        ring
      have hnum_eq : γ (k + 1) * (1 - β k) - γ k * (1 - β (k + 1)) =
          γ (k + 1) * (1 - α k - β k - γ k) - γ k * (1 - α (k + 1) - β (k + 1) - γ (k + 1)) +
            γ (k + 1) * α k - γ k * α (k + 1) := by ring
      have hnum_bd : |γ (k + 1) * (1 - β k) - γ k * (1 - β (k + 1))| ≤
          2 * |1 - α k - β k - γ k| + 2 * |1 - α (k + 1) - β (k + 1) - γ (k + 1)| +
            2 * |α k| + 2 * |α (k + 1)| := by
        rw [hnum_eq]
        have h1 : |γ (k + 1) * (1 - α k - β k - γ k)| ≤ 2 * |1 - α k - β k - γ k| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hγk1 (abs_nonneg _)
        have h2 : |γ k * (1 - α (k + 1) - β (k + 1) - γ (k + 1))| ≤
            2 * |1 - α (k + 1) - β (k + 1) - γ (k + 1)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hγk (abs_nonneg _)
        have h3 : |γ (k + 1) * α k| ≤ 2 * |α k| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hγk1 (abs_nonneg _)
        have h4 : |γ k * α (k + 1)| ≤ 2 * |α (k + 1)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hγk (abs_nonneg _)
        have htri : |γ (k + 1) * (1 - α k - β k - γ k) -
              γ k * (1 - α (k + 1) - β (k + 1) - γ (k + 1)) +
              γ (k + 1) * α k - γ k * α (k + 1)| ≤
            |γ (k + 1) * (1 - α k - β k - γ k)| +
              |γ k * (1 - α (k + 1) - β (k + 1) - γ (k + 1))| +
              |γ (k + 1) * α k| + |γ k * α (k + 1)| := by
          refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
          exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        linarith
      have hden_ge : 2 * a ^ 2 ≤ 2 * (η (k + 1) * η k) := by
        have hmul := mul_le_mul hηk1.le hηk.le ha_pos.le (ha_pos.trans hηk1).le
        rw [← sq] at hmul
        linarith
      dsimp only [coeffDiff]
      rw [hid, abs_div, abs_of_pos (mul_pos zero_lt_two (mul_pos (ha_pos.trans hηk1)
        (ha_pos.trans hηk))), div_eq_mul_inv, mul_comm _ (2 * (η (k + 1) * η k))⁻¹]
      exact mul_le_mul (inv_anti₀ (by positivity) hden_ge) hnum_bd (abs_nonneg _) (by positivity)
    have hα_zero : Tendsto (fun k ↦ |α k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hα.abs
    have hψ_zero : Tendsto (fun k ↦ |1 - α k - β k - γ k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hψ.abs
    have hδ_zero : Tendsto (fun k ↦ ‖δ k • e k‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hδe
    have hcoeff_zero : Tendsto coeffDiff atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (eventually_atTop.mpr ⟨N, hcoeff_bd⟩)
      have hsum : Tendsto (fun k ↦ (2 * a ^ 2)⁻¹ * (2 * |1 - α k - β k - γ k| +
          2 * |1 - α (k + 1) - β (k + 1) - γ (k + 1)| + 2 * |α k| + 2 * |α (k + 1)|))
          atTop (𝓝 0) := by
        have h1 := hψ_zero.const_mul 2
        have h2 := (hψ_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2
        have h3 := hα_zero.const_mul 2
        have h4 := (hα_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2
        simpa only [Function.comp_def, mul_zero, add_zero] using
          (((h1.add h2).add h3).add h4).const_mul (2 * a ^ 2)⁻¹
      exact hsum
    have hαDiff_zero : Tendsto αDiff atTop (𝓝 0) := by
      have hbd : Tendsto (fun k ↦ a⁻¹ * (|α (k + 1)| + |α k|)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, add_zero, mul_zero] using
          ((hα_zero.comp (tendsto_add_atTop_nat 1)).add hα_zero).const_mul a⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hηk := ha_pos.trans (hη_ge k hk)
      have hηk1 := ha_pos.trans (hη_ge (k + 1) (Nat.le_succ_of_le hk))
      have htri : |α (k + 1) / η (k + 1) - α k / η k| ≤
          |α (k + 1)| / η (k + 1) + |α k| / η k := by
        calc |α (k + 1) / η (k + 1) - α k / η k|
            ≤ |α (k + 1) / η (k + 1)| + |α k / η k| := abs_sub _ _
          _ = |α (k + 1)| / η (k + 1) + |α k| / η k := by
              rw [abs_div, abs_div, abs_of_pos hηk1, abs_of_pos hηk]
      have h1 : |α (k + 1)| / η (k + 1) ≤ a⁻¹ * |α (k + 1)| := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right
          (inv_anti₀ ha_pos (hη_ge (k + 1) (Nat.le_succ_of_le hk)).le) (abs_nonneg _)
      have h2 : |α k| / η k ≤ a⁻¹ * |α k| := by
        rw [div_eq_mul_inv, mul_comm]; exact mul_le_mul_of_nonneg_right
          (inv_anti₀ ha_pos (hη_ge k hk).le) (abs_nonneg _)
      dsimp only [αDiff]; linarith
    have hδDiff_zero : Tendsto δDiff atTop (𝓝 0) := by
      have hbd : Tendsto (fun k ↦ a⁻¹ * (‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖))
          atTop (𝓝 0) := by
        simpa only [Function.comp_def, add_zero, mul_zero] using
          ((hδ_zero.comp (tendsto_add_atTop_nat 1)).add hδ_zero).const_mul a⁻¹
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbd
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hηk := ha_pos.trans (hη_ge k hk)
      have hηk1 := ha_pos.trans (hη_ge (k + 1) (Nat.le_succ_of_le hk))
      have h1 : (η (k + 1))⁻¹ * ‖δ (k + 1) • e (k + 1)‖ ≤ a⁻¹ * ‖δ (k + 1) • e (k + 1)‖ :=
        mul_le_mul_of_nonneg_right
          (inv_anti₀ ha_pos (hη_ge (k + 1) (Nat.le_succ_of_le hk)).le) (norm_nonneg _)
      have h2 : (η k)⁻¹ * ‖δ k • e k‖ ≤ a⁻¹ * ‖δ k • e k‖ :=
        mul_le_mul_of_nonneg_right (inv_anti₀ ha_pos (hη_ge k hk).le) (norm_nonneg _)
      have htri : δDiff k ≤ (η (k + 1))⁻¹ * ‖δ (k + 1) • e (k + 1)‖ + (η k)⁻¹ * ‖δ k • e k‖ := by
        dsimp only [δDiff]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul (η (k + 1))⁻¹, norm_smul (η k)⁻¹,
          Real.norm_of_nonneg (inv_nonneg.mpr hηk1.le),
          Real.norm_of_nonneg (inv_nonneg.mpr hηk.le)]
      linarith
    have hc_zero : Tendsto (fun k ↦ |1 - c k / c (k + 1)| * (2 * (Mx0 + MJ0))) atTop (𝓝 0) := by
      have hcr : Tendsto (fun k ↦ |1 - c k / c (k + 1)|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hc_ratio.abs
      simpa only [zero_mul] using hcr.mul_const (2 * (Mx0 + MJ0))
    simpa only [add_zero, zero_mul] using
      ((hc_zero.add (hcoeff_zero.mul_const (2 * MJ0 + Mx0))).add
        (hαDiff_zero.mul_const ‖u‖)).add hδDiff_zero
  have hdiff_ls : limsup (fun n ↦ ‖v' (n + 1) - v' n‖ - ‖u' (n + 1) - u' n‖) atTop ≤ 0 := by
    have hbddL : IsBoundedUnder (· ≥ ·) atTop
        (fun n ↦ ‖v' (n + 1) - v' n‖ - ‖u' (n + 1) - u' n‖) := by
      obtain ⟨Bu, hBu⟩ := isBounded_iff_forall_norm_le.mp hu'_bdd
      refine isBoundedUnder_of ⟨-(2 * max 0 Bu), fun n ↦ ?_⟩
      have h1 : ‖v' (n + 1) - v' n‖ ≥ 0 := norm_nonneg _
      have h2 : ‖u' (n + 1) - u' n‖ ≤ 2 * max 0 Bu := by
        have ha1 := (hBu (u' (n + 1)) (mem_range_self (n + 1))).trans (le_max_right 0 Bu)
        have ha2 := (hBu (u' n) (mem_range_self n)).trans (le_max_right 0 Bu)
        exact (norm_sub_le _ _).trans (by linarith)
      linarith
    have hΛ_shift : Tendsto (fun n ↦ Λ (N + n)) atTop (𝓝 0) :=
      (hΛ_lim.comp (tendsto_add_atTop_nat N)).congr fun n ↦ by simp only [Function.comp_def,
        Nat.add_comm]
    calc limsup (fun n ↦ ‖v' (n + 1) - v' n‖ - ‖u' (n + 1) - u' n‖) atTop
        ≤ limsup (fun n ↦ Λ (N + n)) atTop := limsup_le_limsup (Eventually.of_forall hv_step)
          hbddL.isCoboundedUnder_le hΛ_shift.isBoundedUnder_le
      _ = 0 := hΛ_shift.limsup_eq
  have hvu_zero : Tendsto (fun n ↦ ‖v' n - u' n‖) atTop (𝓝 0) :=
    suzuki_2005_lem2_2 hu'_bdd hv'_bdd (fun n ↦ (hη'_pos n).le) (fun n ↦ (hη'_lt1 n).le)
      hη'_li hη'_ls (fun n ↦ (hrec' n).trans (add_comm _ _)) hdiff_ls
  have hu_step_zero : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    have hshift : Tendsto (fun n ↦ x (N + n + 1) - x (N + n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have heq : ∀ n, ‖x (N + n + 1) - x (N + n)‖ = η' n * ‖v' n - u' n‖ := fun n ↦ by
        have h := hrec' n
        have hs : u' (n + 1) - u' n = η' n • (v' n - u' n) := by
          rw [h, sub_smul, one_smul, smul_sub]; abel
        rw [show x (N + n + 1) - x (N + n) = u' (n + 1) - u' n by
          dsimp only [u']; rw [show N + (n + 1) = N + n + 1 by omega]]
        rw [hs, norm_smul, Real.norm_of_nonneg (hη'_pos n).le]
      simp_rw [heq]
      have h0 : Tendsto (fun n ↦ 1 * ‖v' n - u' n‖) atTop (𝓝 0) := by
        simpa only [one_mul] using hvu_zero
      exact squeeze_zero (fun n ↦ mul_nonneg (hη'_pos n).le (norm_nonneg _))
        (fun n ↦ mul_le_mul_of_nonneg_right (hη'_lt1 n).le (norm_nonneg _)) h0
    rw [← tendsto_add_atTop_iff_nat N]
    refine hshift.congr fun n ↦ ?_
    rw [show n + N = N + n by omega]
  have hfin : Tendsto (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop (𝓝 0) := by
    let err : ℕ → ℝ := fun k ↦ ‖x k - x (k + 1)‖ + |α k| * (‖u‖ + MJ0) +
      ‖δ k • e k‖ + |1 - α k - β k - γ k| * MJ0
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖x k - x (k + 1)‖) atTop (𝓝 0) := by
        simpa only [norm_sub_rev] using tendsto_zero_iff_norm_tendsto_zero.mp hu_step_zero
      have hα_abs : Tendsto (fun k ↦ |α k|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hα.abs
      have hψ_abs : Tendsto (fun k ↦ |1 - α k - β k - γ k|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hψ.abs
      have h2 := hα_abs.mul_const (‖u‖ + MJ0)
      have h3 := tendsto_zero_iff_norm_tendsto_zero.mp hδe
      have h4 := hψ_abs.mul_const MJ0
      simpa only [add_zero, zero_mul] using ((h1.add h2).add h3).add h4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using herr_lim.const_mul (1 - d)⁻¹)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
    have hJk : ‖resolvent A (c k) (x k)‖ ≤ MJ0 :=
      (hMJ (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 MJ)
    have hid : x (k + 1) - resolvent A (c k) (x k) =
        α k • (u - resolvent A (c k) (x k)) + β k • (x k - resolvent A (c k) (x k)) +
          δ k • e k - (1 - α k - β k - γ k) • resolvent A (c k) (x k) := by
      dsimp only [x]
      rw [gppaIter_succ]
      module
    have htri : ‖x k - resolvent A (c k) (x k)‖ ≤
        |β k| * ‖x k - resolvent A (c k) (x k)‖ + err k := by
      have hstep : ‖x (k + 1) - resolvent A (c k) (x k)‖ ≤
          |α k| * (‖u‖ + MJ0) + |β k| * ‖x k - resolvent A (c k) (x k)‖ +
            ‖δ k • e k‖ + |1 - α k - β k - γ k| * MJ0 := by
        have ha : ‖α k • (u - resolvent A (c k) (x k))‖ ≤ |α k| * (‖u‖ + MJ0) := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith)) (abs_nonneg _)
        have hb : ‖β k • (x k - resolvent A (c k) (x k))‖ =
            |β k| * ‖x k - resolvent A (c k) (x k)‖ := by rw [norm_smul, Real.norm_eq_abs]
        have hc1 : ‖(1 - α k - β k - γ k) • resolvent A (c k) (x k)‖ ≤
            |1 - α k - β k - γ k| * MJ0 := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left hJk (abs_nonneg _)
        calc ‖x (k + 1) - resolvent A (c k) (x k)‖
            ≤ ‖α k • (u - resolvent A (c k) (x k)) + β k • (x k - resolvent A (c k) (x k)) +
                δ k • e k‖ + ‖(1 - α k - β k - γ k) • resolvent A (c k) (x k)‖ := by
              rw [hid]; exact norm_sub_le _ _
          _ ≤ (‖α k • (u - resolvent A (c k) (x k)) + β k • (x k - resolvent A (c k) (x k))‖ +
                ‖δ k • e k‖) + ‖(1 - α k - β k - γ k) • resolvent A (c k) (x k)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖α k • (u - resolvent A (c k) (x k))‖ +
                ‖β k • (x k - resolvent A (c k) (x k))‖) + ‖δ k • e k‖) +
                ‖(1 - α k - β k - γ k) • resolvent A (c k) (x k)‖ :=
              add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
          _ ≤ _ := by linarith
      have hmain := norm_sub_le_norm_sub_add_norm_sub (x k) (x (k + 1)) (resolvent A (c k) (x k))
      dsimp only [err]; linarith
    have h1mβ : 1 - d ≤ 1 - |β k| := by linarith [hβ_lt k hk]
    have hpos_d : 0 < 1 - d := sub_pos.mpr hd_lt1
    have hmul : (1 - d) * ‖x k - resolvent A (c k) (x k)‖ ≤ err k := by
      nlinarith [norm_nonneg (x k - resolvent A (c k) (x k))]
    calc ‖x k - resolvent A (c k) (x k)‖
        = (1 - d)⁻¹ * ((1 - d) * ‖x k - resolvent A (c k) (x k)‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos_d.ne', one_mul]
      _ ≤ (1 - d)⁻¹ * err k := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos_d.le)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hfin

/-- Weak cluster inclusion under relaxed `limsup/liminf` conditions
(``(iii)). -/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hβγ : ∀ k, β k + γ k ≤ 1)
    (hα : Tendsto α atTop (𝓝 0))
    (hβ_bdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦ |β k|)
    (hβ_ls : limsup (fun k ↦ |β k|) atTop < 1)
    (hψ : Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0))
    (hη_bddL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - γ k / 2)
    (hη_bddU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 1 - β k - γ k / 2)
    (hη_li : 0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop)
    (hη_ls : limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1)
    (hδe : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0))
    (hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0)) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A := by
  have hres := tendsto_gppaIter_sub_resolvent_zero_of_limsup hA hc u α β γ δ e x₀ hx_bdd hβγ hα
    hβ_bdd hβ_ls hψ hη_bddL hη_bddU hη_li hη_ls hδe hc_ratio
  refine ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc ?_⟩
  rcases hc_cond with hc_inf | hc_top
  · exact Or.inl ⟨hc_inf, hres⟩
  · exact Or.inr ⟨hc_top, hx_bdd, 0, by simpa using hres⟩

end AsymptoticRegularityXY

end Papers.arxiv_2110_07015
