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

public import Papers.arxiv_2110_07015.AsymptoticRegularityXY
public import Papers.arxiv_2110_07015.AsymptoticRegularityVariation

/-!
# Strong Convergence of Generalized Proximal Point Algorithms

Formalization of `prop:StrongConver`, `theorem:StrongConvergence`, and
`theorem:StrongConvergence:YS` in Section 4 (*Convergence of generalized proximal point
algorithms*, subsection *Strong convergence*) of Hui Ouyang, *Weak and Strong Convergence of
Generalized Proximal Point Algorithms with Relaxed Parameters* (`arXiv:2110.07015`):

- `tendsto_nearestPointProj_zeroSet_of_isBounded` (``(1)–(6));
- `tendsto_nearestPointProj_zeroSet` (``(1)–(4));
- `tendsto_nearestPointProj_zeroSet_ys` (``(1)–(3)).
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section StrongConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma isBoundedUnder_shift_inner {A : H → Set H} (hA : IsMaximalMonotone A)
    {x : ℕ → H} (hx_bdd : IsBounded (range x)) (hΩ_sub : weakSeqClusterPts x ⊆ zeroSet A)
    (u : H) :
    let p := nearestPointProj (zeroSet A) u
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ) ∧
      limsup (fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ) atTop ≤ 0 := by
  intro p
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  have hbd : ∀ k, |⟪u - p, x (k + 1) - p⟫_ℝ| ≤ ‖u - p‖ * (max 0 R + ‖p‖) := fun k ↦ by
    have hxk1 : ‖x (k + 1)‖ ≤ max 0 R :=
      (hR (x (k + 1)) (mem_range_self _)).trans (le_max_right _ _)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hxk1 le_rfl))
        (norm_nonneg _))
  have hbddL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ :=
    isBoundedUnder_of ⟨-(‖u - p‖ * (max 0 R + ‖p‖)), fun k ↦ (abs_le.mp (hbd k)).1⟩
  have hbddU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ :=
    isBoundedUnder_of ⟨‖u - p‖ * (max 0 R + ‖p‖), fun k ↦ (abs_le.mp (hbd k)).2⟩
  have hx1_bdd : IsBounded (range fun k ↦ x (k + 1)) :=
    hx_bdd.subset (fun _ ⟨k, hk⟩ ↦ hk ▸ mem_range_self (k + 1))
  have hΩ1_sub : weakSeqClusterPts (fun k ↦ x (k + 1)) ⊆ zeroSet A := by
    intro z ⟨φ, hφ, hlim⟩
    exact hΩ_sub ⟨fun i ↦ φ i + 1, fun _ _ hlt ↦ Nat.add_lt_add_right (hφ hlt) 1, hlim⟩
  have hls : limsup (fun k ↦ ⟪u - p, x (k + 1) - p⟫_ℝ) atTop ≤ 0 :=
    limsup_inner_nearestPointProj_zeroSet_le_zero hA hx1_bdd hΩ1_sub u
  exact ⟨hbddL, hbddU, hls⟩

private lemma two_mul_isBoundedUnder_and_limsup_le_zero {f : ℕ → ℝ}
    (hf_bdL : IsBoundedUnder (· ≥ ·) atTop f) (hf_bdU : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ls : limsup f atTop ≤ 0) :
    IsBoundedUnder (· ≤ ·) atTop (fun k ↦ 2 * f k) ∧
      limsup (fun k ↦ 2 * f k) atTop ≤ 0 := by
  have ⟨a, ha⟩ := hf_bdL
  have ⟨b, hb⟩ := hf_bdU
  rw [eventually_map] at ha hb
  have hbdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 2 * f k :=
    ⟨2 * a, eventually_map.mpr (ha.mono fun _ hk ↦ by linarith)⟩
  have hbdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 2 * f k :=
    ⟨2 * b, eventually_map.mpr (hb.mono fun _ hk ↦ by linarith)⟩
  refine ⟨hbdU, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  rw [zero_add]
  exact limsup_le_of_le hbdL.isCoboundedUnder_le
    ((eventually_lt_of_limsup_lt (hf_ls.trans_lt (half_pos hε)) hf_bdU).mono
      fun _ hk ↦ by linarith)

private lemma limsup_add_tendsto_zero_le_zero {f g : ℕ → ℝ}
    (hf_bdL : IsBoundedUnder (· ≥ ·) atTop f) (hf_bdU : IsBoundedUnder (· ≤ ·) atTop f)
    (hf_ls : limsup f atTop ≤ 0) (hg : Tendsto g atTop (𝓝 0)) :
    IsBoundedUnder (· ≥ ·) atTop (fun k ↦ f k + g k) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ f k + g k) ∧
      limsup (fun k ↦ f k + g k) atTop ≤ 0 := by
  have ⟨a, ha⟩ := hf_bdL
  have ⟨b, hb⟩ := hf_bdU
  rw [eventually_map] at ha hb
  obtain ⟨ga, hga⟩ := hg.isBoundedUnder_ge
  obtain ⟨gb, hgb⟩ := hg.isBoundedUnder_le
  rw [eventually_map] at hga hgb
  have hbdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ f k + g k :=
    ⟨a + ga, eventually_map.mpr ((ha.and hga).mono fun _ ⟨h1, h2⟩ ↦ add_le_add h1 h2)⟩
  have hbdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ f k + g k :=
    ⟨b + gb, eventually_map.mpr ((hb.and hgb).mono fun _ ⟨h1, h2⟩ ↦ add_le_add h1 h2)⟩
  refine ⟨hbdL, hbdU, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  rw [zero_add]
  have hf_ev : ∀ᶠ k in atTop, f k < ε / 2 :=
    eventually_lt_of_limsup_lt (hf_ls.trans_lt (half_pos hε)) hf_bdU
  have hg_ev : ∀ᶠ k in atTop, g k < ε / 2 := hg.eventually (gt_mem_nhds (half_pos hε))
  exact limsup_le_of_le hbdL.isCoboundedUnder_le
    ((hf_ev.and hg_ev).mono fun _ ⟨h1, h2⟩ ↦ by linarith)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma tendsto_of_sq_norm_sub_zero {x : ℕ → H} {p : H}
    (hsq : Tendsto (fun k ↦ ‖x k - p‖ ^ 2) atTop (𝓝 0)) : Tendsto x atTop (𝓝 p) := by
  rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma bddAbove_abs_of_tendsto_zero' {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    BddAbove (range fun k ↦ |f k|) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk := hR (f k) (mem_range_self k)
  rwa [Real.norm_eq_abs] at hk

private lemma bddAbove_norm_of_tendsto_zero' {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (hf : Tendsto f atTop (𝓝 0)) : BddAbove (range fun k ↦ ‖f k‖) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hR (f k) (mem_range_self k)

private lemma bddAbove_of_summable_nonneg' {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hf : Summable f) : BddAbove (range f) := by
  refine ⟨∑' i, f i, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa only [sum_singleton] using hf.sum_le_tsum {k} fun i _ ↦ hf_nn i

private lemma rho_le_one_bounds {β γ : ℕ → ℝ} (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1) :
    (∀ k, β k + γ k ≤ 1) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k|) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun k ↦ 1 - β k - γ k / 2) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun k ↦ 1 - β k - γ k / 2) := by
  refine ⟨fun k ↦ ?_, isBoundedUnder_of ⟨1, fun k ↦ ?_⟩,
    isBoundedUnder_of ⟨0, fun k ↦ ?_⟩, isBoundedUnder_of ⟨2, fun k ↦ ?_⟩⟩
  · have htri : |β k + γ k| ≤ 1 := by
      calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
        _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_add_le _ _
        _ ≤ 1 := hρ k
    exact (le_abs_self _).trans htri
  · calc |β k| = |(β k + γ k / 2) - γ k / 2| := by ring_nf
      _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_sub _ _
      _ ≤ 1 := hρ k
  · have h1 : β k + γ k / 2 ≤ 1 :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hρ k))
    linarith
  · have h1 : -(β k + γ k / 2) ≤ 1 :=
      (neg_le_abs _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hρ k))
    linarith

private lemma G_bdd_above {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    {p : H} (hp : p ∈ zeroSet A)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hδe_bdd : BddAbove (range fun k ↦ ‖δ k • e k‖))
    (hψ_bdd : BddAbove (range fun k ↦ |1 - α k - β k - γ k|)) :
    let x := gppaIter u A c α β γ δ e x₀
    let T := fun k ↦ reflectedResolvent A (c k)
    let φ := fun k ↦ 1 - β k - γ k
    let ψ := fun k ↦ 1 - α k - β k - γ k
    let F := fun k ↦ ‖δ k • e k - ψ k • u‖
    let G := fun k ↦ F k + 2 *
      ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T k (x k) - p) + φ k • (u - p)‖
    ∃ G₀ : ℝ, 0 ≤ G₀ ∧ ∀ k, G k ≤ G₀ := by
  intro x T φ ψ F G
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨D₀, hD₀⟩ := hδe_bdd
  obtain ⟨Ψ₀, hΨ₀⟩ := hψ_bdd
  let M_x := max 0 Rx + ‖p‖
  let F_max := max 0 D₀ + max 0 Ψ₀ * ‖u‖
  let G₀ := F_max + 2 * (M_x + 2 * ‖u - p‖)
  refine ⟨G₀, by dsimp only [G₀, F_max, M_x]; positivity, fun k ↦ ?_⟩
  have hxp : ‖x k - p‖ ≤ M_x :=
    (norm_sub_le _ _).trans (add_le_add ((hRx (x k) (mem_range_self k)).trans (le_max_right 0 Rx))
      le_rfl)
  have hTp : ‖T k (x k) - p‖ ≤ M_x := by
    have hp_fix : reflectedResolvent A (c k) p = p :=
      (isFixedPt_reflectedResolvent_iff hA (hc k)).mpr hp
    have hlip : ‖T k (x k) - p‖ ≤ ‖x k - p‖ := by
      dsimp only [T]
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, hp_fix] using
        (lipschitzWith_one_reflectedResolvent hA (hc k)).dist_le_mul (x k) p
    exact hlip.trans hxp
  have hF_le : F k ≤ F_max := by
    have h1 : ‖δ k • e k‖ ≤ max 0 D₀ := (hD₀ (mem_range_self k)).trans (le_max_right 0 D₀)
    have h2 : |ψ k| ≤ max 0 Ψ₀ := (hΨ₀ (mem_range_self k)).trans (le_max_right 0 Ψ₀)
    have h3 : ‖ψ k • u‖ ≤ max 0 Ψ₀ * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
    exact (norm_sub_le _ _).trans (by linarith)
  have hφ_le : |φ k| ≤ 2 := by
    have hbg : |β k + γ k| ≤ 1 := by
      calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
        _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_add_le _ _
        _ ≤ 1 := hρ k
    calc |φ k| = |1 - (β k + γ k)| := by dsimp only [φ]; ring_nf
      _ ≤ |1| + |β k + γ k| := abs_sub _ _
      _ ≤ 2 := by rw [abs_one]; linarith
  have hw_le : ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T k (x k) - p) + φ k • (u - p)‖ ≤
      M_x + 2 * ‖u - p‖ := by
    have h1 : ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T k (x k) - p)‖ ≤ M_x := by
      calc ‖(β k + γ k / 2) • (x k - p) + (γ k / 2) • (T k (x k) - p)‖
          ≤ ‖(β k + γ k / 2) • (x k - p)‖ + ‖(γ k / 2) • (T k (x k) - p)‖ := norm_add_le _ _
        _ = |β k + γ k / 2| * ‖x k - p‖ + |γ k / 2| * ‖T k (x k) - p‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (|β k + γ k / 2| + |γ k / 2|) * M_x := by
            nlinarith [abs_nonneg (β k + γ k / 2), abs_nonneg (γ k / 2), hxp, hTp]
        _ ≤ M_x := mul_le_of_le_one_left (by dsimp only [M_x]; positivity) (hρ k)
    have h2 : ‖φ k • (u - p)‖ ≤ 2 * ‖u - p‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hφ_le (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  dsimp only [G, G₀]
  linarith

private lemma rho_sq_lt_one_of_rho_lt_one {β γ : ℕ → ℝ}
    (hρ_lt1 : ∀ k, |β k + γ k / 2| + |γ k / 2| < 1) (k : ℕ) :
    (|β k + γ k / 2| + |γ k / 2|) ^ 2 < 1 :=
  pow_lt_one₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hρ_lt1 k) two_ne_zero

private lemma strong_case_setup {A : H → Set H} (hA : IsMaximalMonotone A)
    {x : ℕ → H} (hx_bdd : IsBounded (range x)) (hΩ_sub : weakSeqClusterPts x ⊆ zeroSet A)
    (β γ : ℕ → ℝ) (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1) (u : H) :
    let p := nearestPointProj (zeroSet A) u
    p ∈ zeroSet A ∧
      (∀ k, 0 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2) ∧
      (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1) ∧
      ∃ R_p : ℝ, ∀ k, ‖x k - p‖ ≤ R_p := by
  intro p
  obtain ⟨z₀, hz₀⟩ := nonempty_weakSeqClusterPts_of_isBounded hx_bdd
  have hzer : (zeroSet A).Nonempty := ⟨z₀, hΩ_sub hz₀⟩
  have hp := (sub_mem_convexNormalCone_of_nearestPointProj hzer hA.isClosed_zeroSet
    hA.convex_zeroSet u).1
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  refine ⟨hp, fun _ ↦ sq_nonneg _, fun k ↦ ?_, max 0 Rx + ‖p‖, fun k ↦ ?_⟩
  · simpa only [one_pow] using
      pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) (hρ k) 2
  · exact (norm_sub_le _ _).trans
      (add_le_add ((hRx (x k) (mem_range_self k)).trans (le_max_right 0 Rx)) le_rfl)

private lemma prop_strong_case1 {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hΩ_sub : weakSeqClusterPts (gppaIter u A c α β γ δ e x₀) ⊆ zeroSet A)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hψ_sum : Summable fun k ↦ |1 - α k - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hp : nearestPointProj (zeroSet A) u ∈ zeroSet A)
    (hξ₀ : ∀ k, 0 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hξ₁ : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1)
    (hsub : ((∀ k, 0 ≤ β k + γ k) ∧ (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧
        BddAbove (range fun k ↦ (1 - β k - γ k) /
          (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)))) :
    Tendsto (fun k ↦ ‖gppaIter u A c α β γ δ e x₀ k - nearestPointProj (zeroSet A) u‖ ^ 2)
      atTop (𝓝 0) := by
  let x := gppaIter u A c α β γ δ e x₀
  let p := nearestPointProj (zeroSet A) u
  let ρ : ℕ → ℝ := fun k ↦ |β k + γ k / 2| + |γ k / 2|
  let ξ : ℕ → ℝ := fun k ↦ ρ k ^ 2
  have hφ_nn : ∀ k, 0 ≤ 1 - β k - γ k := fun k ↦ by
    have h1 : β k + γ k ≤ ρ k := by
      calc β k + γ k ≤ |β k + γ k| := le_abs_self _
        _ = |(β k + γ k / 2) + γ k / 2| := by ring_nf
        _ ≤ ρ k := abs_add_le _ _
    linarith [hρ k]
  let φ : ℕ → ℝ := fun k ↦ 1 - β k - γ k
  let ψ : ℕ → ℝ := fun k ↦ 1 - α k - β k - γ k
  let F : ℕ → ℝ := fun k ↦ ‖δ k • e k - ψ k • u‖
  let G : ℕ → ℝ := fun k ↦ F k + 2 * ‖(β k + γ k / 2) • (x k - p) +
    (γ k / 2) • (reflectedResolvent A (c k) (x k) - p) + φ k • (u - p)‖
  have hψ_bdd := bddAbove_of_summable_nonneg' (fun _ ↦ abs_nonneg _) hψ_sum
  have hδe_bdd := bddAbove_of_summable_nonneg' (fun _ ↦ norm_nonneg _) hδe_sum
  obtain ⟨G₀, _, hG_le⟩ := G_bdd_above hA hc u α β γ δ e x₀ hp hx_bdd hρ hδe_bdd hψ_bdd
  have hF_sum : Summable F :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul (ψ k) u, Real.norm_eq_abs]) (hδe_sum.add (hψ_sum.mul_right ‖u‖))
  have hFG_sum : Summable fun k ↦ |F k * G k| := by
    have hnn : ∀ k, 0 ≤ F k * G k := fun k ↦
      mul_nonneg (norm_nonneg _) (add_nonneg (norm_nonneg _) (by positivity))
    simpa only [abs_of_nonneg (hnn _)] using
      Summable.of_nonneg_of_le hnn (fun k ↦ mul_le_mul_of_nonneg_left (hG_le k) (norm_nonneg _))
        (hF_sum.mul_right G₀)
  obtain ⟨hinn_bdL, hinn_bdU, hinn_ls⟩ := isBoundedUnder_shift_inner hA hx_bdd hΩ_sub u
  have herr_lim : Tendsto (fun k ↦ ⟪u - p, -δ k • e k + ψ k • u⟫_ℝ) atTop (𝓝 0) := by
    have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
    have hψ0 : Tendsto ψ atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using hψ_sum.tendsto_atTop_zero)
    have hvec : Tendsto (fun k ↦ -δ k • e k + ψ k • u) atTop (𝓝 0) := by
      simpa only [neg_smul, neg_zero, zero_smul, add_zero] using hδe0.neg.add (hψ0.smul_const u)
    simpa only [inner_zero_right] using
      (tendsto_const_nhds (x := u - p)).inner hvec
  let ω : ℕ → ℝ := fun k ↦ 2 * ⟪u - p, x (k + 1) - p - δ k • e k + ψ k • u⟫_ℝ
  have hω_eq : ω = fun k ↦ 2 * (⟪u - p, x (k + 1) - p⟫_ℝ + ⟪u - p, -δ k • e k + ψ k • u⟫_ℝ) :=
    funext fun k ↦ by
      dsimp only [ω]
      rw [show x (k + 1) - p - δ k • e k + ψ k • u =
        (x (k + 1) - p) + (-δ k • e k + ψ k • u) by module, inner_add_right]
  obtain ⟨hbdL_sum, hbdU_sum, hls_sum⟩ :=
    limsup_add_tendsto_zero_le_zero hinn_bdL hinn_bdU hinn_ls herr_lim
  obtain ⟨hω_bd, hω_ls⟩ := two_mul_isBoundedUnder_and_limsup_le_zero hbdL_sum hbdU_sum hls_sum
  rw [← hω_eq] at hω_bd hω_ls
  rcases hsub with ⟨_, hξ_le⟩ | ⟨hρ_lt1, hdiv_bdd⟩
  · refine seq_rec_tendsto_zero_of_le_one (fun _ ↦ sq_nonneg _) hξ₀ hξ₁ hφ_nn
      (fun k ↦ by linarith [hξ_le k]) hdiv hω_bd hω_ls hFG_sum fun k ↦ ?_
    have hstep := norm_gppaIter_succ_sub_sq_le_phi hA hc u α β γ δ e x₀ hp k
    dsimp only [x, ω, φ, ψ, F, G, ξ, ρ] at hstep ⊢
    linarith
  · refine seq_rec_tendsto_zero_of_div_bdd (fun _ ↦ sq_nonneg _) hξ₀
      (rho_sq_lt_one_of_rho_lt_one hρ_lt1) hφ_nn hdiv_bdd hdiv hω_bd hω_ls hFG_sum fun k ↦ ?_
    have hstep := norm_gppaIter_succ_sub_sq_le_phi hA hc u α β γ δ e x₀ hp k
    dsimp only [x, ω, φ, ψ, F, G, ξ, ρ] at hstep ⊢
    linarith

private lemma prop_strong_case2 {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hΩ_sub : weakSeqClusterPts (gppaIter u A c α β γ δ e x₀) ⊆ zeroSet A)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hψ_sum : Summable fun k ↦ |1 - α k - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hp : nearestPointProj (zeroSet A) u ∈ zeroSet A)
    (hξ₀ : ∀ k, 0 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hξ₁ : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1)
    (R_p : ℝ)
    (hxp_le : ∀ k, ‖gppaIter u A c α β γ δ e x₀ k - nearestPointProj (zeroSet A) u‖ ≤ R_p)
    (hsub : ((∀ k, 0 ≤ α k) ∧ (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧ (∀ k, 0 ≤ α k) ∧
        BddAbove (range fun k ↦ α k / (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)))) :
    Tendsto (fun k ↦ ‖gppaIter u A c α β γ δ e x₀ k - nearestPointProj (zeroSet A) u‖ ^ 2)
      atTop (𝓝 0) := by
  let x := gppaIter u A c α β γ δ e x₀
  let p := nearestPointProj (zeroSet A) u
  let ρ : ℕ → ℝ := fun k ↦ |β k + γ k / 2| + |γ k / 2|
  let ξ : ℕ → ℝ := fun k ↦ ρ k ^ 2
  have hγ_sum : Summable fun k ↦ |2 * ⟪δ k • e k - (1 - α k - β k - γ k) • p,
      x (k + 1) - p⟫_ℝ| := by
    have hdom : Summable fun k ↦ 2 * R_p * (‖δ k • e k‖ + |1 - α k - β k - γ k| * ‖p‖) :=
      (hδe_sum.add (hψ_sum.mul_right ‖p‖)).mul_left (2 * R_p)
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hdom
    rw [abs_mul, abs_two]
    have h1 : |⟪δ k • e k - (1 - α k - β k - γ k) • p, x (k + 1) - p⟫_ℝ| ≤
        (‖δ k • e k‖ + |1 - α k - β k - γ k| * ‖p‖) * R_p := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hn1 : ‖δ k • e k - (1 - α k - β k - γ k) • p‖ ≤
          ‖δ k • e k‖ + |1 - α k - β k - γ k| * ‖p‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul (1 - α k - β k - γ k) p, Real.norm_eq_abs]
      exact mul_le_mul hn1 (hxp_le (k + 1)) (norm_nonneg _) (by positivity)
    linarith
  obtain ⟨hinn_bdL, hinn_bdU, hinn_ls⟩ := isBoundedUnder_shift_inner hA hx_bdd hΩ_sub u
  obtain ⟨h2ω_bd, h2ω_ls⟩ := two_mul_isBoundedUnder_and_limsup_le_zero hinn_bdL hinn_bdU hinn_ls
  have hstep_all : ∀ k, ‖x (k + 1) - p‖ ^ 2 ≤ ξ k * ‖x k - p‖ ^ 2 +
      α k * (2 * ⟪u - p, x (k + 1) - p⟫_ℝ) +
      2 * ⟪δ k • e k - (1 - α k - β k - γ k) • p, x (k + 1) - p⟫_ℝ := fun k ↦ by
    have hstep := norm_gppaIter_succ_sub_sq_le_inner hA hc u α β γ δ e x₀ hp k
    dsimp only at hstep
    have hid : α k • u + δ k • e k - (1 - β k - γ k) • p =
        α k • (u - p) + (δ k • e k - (1 - α k - β k - γ k) • p) := by module
    rw [hid, inner_add_left, real_inner_smul_left] at hstep
    dsimp only [ξ, ρ]
    linarith
  rcases hsub with ⟨hα_nn, hαξ⟩ | ⟨hρ_lt1, hα_nn, hdiv_bdd⟩
  · exact seq_rec_tendsto_zero_of_le_one (fun _ ↦ sq_nonneg _) hξ₀ hξ₁ hα_nn
      (fun k ↦ by linarith [hαξ k]) hdiv h2ω_bd h2ω_ls hγ_sum hstep_all
  · exact seq_rec_tendsto_zero_of_div_bdd (fun _ ↦ sq_nonneg _) hξ₀
      (rho_sq_lt_one_of_rho_lt_one hρ_lt1) hα_nn hdiv_bdd hdiv h2ω_bd h2ω_ls hγ_sum hstep_all

private lemma prop_strong_case3 {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hΩ_sub : weakSeqClusterPts (gppaIter u A c α β γ δ e x₀) ⊆ zeroSet A)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hp : nearestPointProj (zeroSet A) u ∈ zeroSet A)
    (hξ₀ : ∀ k, 0 ≤ (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hξ₁ : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1)
    (R_p : ℝ)
    (hxp_le : ∀ k, ‖gppaIter u A c α β γ δ e x₀ k - nearestPointProj (zeroSet A) u‖ ≤ R_p)
    (hα_pos : ∀ k, 0 < α k)
    (hδe_rat : Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0))
    (hψ_rat : Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0))
    (hsub : (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧
        BddAbove (range fun k ↦ α k / (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)))) :
    Tendsto (fun k ↦ ‖gppaIter u A c α β γ δ e x₀ k - nearestPointProj (zeroSet A) u‖ ^ 2)
      atTop (𝓝 0) := by
  let x := gppaIter u A c α β γ δ e x₀
  let p := nearestPointProj (zeroSet A) u
  let ρ : ℕ → ℝ := fun k ↦ |β k + γ k / 2| + |γ k / 2|
  let ξ : ℕ → ℝ := fun k ↦ ρ k ^ 2
  let err_in : ℕ → ℝ := fun k ↦
    ⟪(α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p, x (k + 1) - p⟫_ℝ
  have herr_lim : Tendsto err_in atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖(α k)⁻¹ • (δ k • e k)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp hδe_rat
    have h2 : Tendsto (fun k ↦ |(1 - α k - β k - γ k) / α k| * ‖p‖) atTop (𝓝 0) := by
      have hψ0 : Tendsto (fun k ↦ |(1 - α k - β k - γ k) / α k|) atTop (𝓝 0) := by
        simpa only [abs_zero] using hψ_rat.abs
      simpa only [zero_mul] using hψ0.mul_const ‖p‖
    have hdom : Tendsto (fun k ↦
        (‖(α k)⁻¹ • (δ k • e k)‖ + |(1 - α k - β k - γ k) / α k| * ‖p‖) * R_p) atTop (𝓝 0) := by
      simpa only [add_zero, zero_mul] using (h1.add h2).mul_const R_p
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) hdom)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hn1 : ‖(α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p‖ ≤
        ‖(α k)⁻¹ • (δ k • e k)‖ + |(1 - α k - β k - γ k) / α k| * ‖p‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul ((1 - α k - β k - γ k) / α k) p, Real.norm_eq_abs]
    exact mul_le_mul hn1 (hxp_le (k + 1)) (norm_nonneg _) (by positivity)
  obtain ⟨hinn_bdL, hinn_bdU, hinn_ls⟩ := isBoundedUnder_shift_inner hA hx_bdd hΩ_sub u
  obtain ⟨hbdL_sum, hbdU_sum, hls_sum⟩ :=
    limsup_add_tendsto_zero_le_zero hinn_bdL hinn_bdU hinn_ls herr_lim
  obtain ⟨hω_bd, hω_ls⟩ := two_mul_isBoundedUnder_and_limsup_le_zero hbdL_sum hbdU_sum hls_sum
  have hstep_all : ∀ k, ‖x (k + 1) - p‖ ^ 2 ≤ ξ k * ‖x k - p‖ ^ 2 +
      α k * (2 * (⟪u - p, x (k + 1) - p⟫_ℝ + err_in k)) + (0 : ℝ) := fun k ↦ by
    have hstep := norm_gppaIter_succ_sub_sq_le_inner hA hc u α β γ δ e x₀ hp k
    dsimp only at hstep
    have hid : α k • u + δ k • e k - (1 - β k - γ k) • p =
        α k • ((u - p) + ((α k)⁻¹ • (δ k • e k) - ((1 - α k - β k - γ k) / α k) • p)) := by
      have h1 : α k • ((α k)⁻¹ • (δ k • e k)) = δ k • e k :=
        smul_inv_smul₀ (hα_pos k).ne' (δ k • e k)
      have h2 : α k • (((1 - α k - β k - γ k) / α k) • p) = (1 - α k - β k - γ k) • p := by
        rw [smul_smul, mul_div_cancel₀ _ (hα_pos k).ne']
      simp_rw [smul_add, smul_sub]
      rw [h1, h2]
      module
    rw [hid, real_inner_smul_left, inner_add_left] at hstep
    dsimp only [ξ, ρ, err_in]
    linarith
  have h0_sum : Summable fun _ : ℕ ↦ |(0 : ℝ)| := by
    simpa only [abs_zero] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
  rcases hsub with hαξ | ⟨hρ_lt1, hdiv_bdd⟩
  · exact seq_rec_tendsto_zero_of_le_one (fun _ ↦ sq_nonneg _) hξ₀ hξ₁
      (fun k ↦ (hα_pos k).le) (fun k ↦ by linarith [hαξ k]) hdiv
      hω_bd hω_ls h0_sum hstep_all
  · exact seq_rec_tendsto_zero_of_div_bdd (fun _ ↦ sq_nonneg _) hξ₀
      (rho_sq_lt_one_of_rho_lt_one hρ_lt1) (fun k ↦ (hα_pos k).le) hdiv_bdd hdiv
      hω_bd hω_ls h0_sum hstep_all

/-- Strong convergence from boundedness and `Ω ⊆ zer A` (``(1)–(6)). -/
theorem tendsto_nearestPointProj_zeroSet_of_isBounded {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hΩ_sub : weakSeqClusterPts (gppaIter u A c α β γ δ e x₀) ⊆ zeroSet A)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hcase :
      ((∀ k, 0 ≤ β k + γ k) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧
        BddAbove (range fun k ↦ (1 - β k - γ k) /
          (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, α k ∈ Icc (0 : ℝ) 1) ∧
        (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧
        (∀ k, 0 ≤ α k) ∧
        BddAbove (range fun k ↦ α k / (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, α k ∈ Ioc (0 : ℝ) 1) ∧
        (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1) ∧
        Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| < 1) ∧
        (∀ k, 0 < α k) ∧
        BddAbove (range fun k ↦ α k / (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)) ∧
        Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0))) :
    Tendsto (gppaIter u A c α β γ δ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  refine tendsto_of_sq_norm_sub_zero ?_
  obtain ⟨hp, hξ₀, hξ₁, R_p, hxp_le⟩ := strong_case_setup hA hx_bdd hΩ_sub β γ hρ u
  rcases hcase with ⟨hβγ_nn, hξ_le, hψ_sum, hδe_sum⟩ |
      ⟨hρ_lt1, hdiv_bdd, hψ_sum, hδe_sum⟩ |
      ⟨hα_mem, hαξ, hψ_sum, hδe_sum⟩ |
      ⟨hρ_lt1, hα_nn, hdiv_bdd, hψ_sum, hδe_sum⟩ |
      ⟨hα_mem, hαξ, hδe_rat, hψ_rat⟩ |
      ⟨hρ_lt1, hα_pos, hdiv_bdd, hδe_rat, hψ_rat⟩
  · exact prop_strong_case1 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hρ hdiv hψ_sum hδe_sum
      hp hξ₀ hξ₁ (Or.inl ⟨hβγ_nn, hξ_le⟩)
  · exact prop_strong_case1 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hρ hdiv hψ_sum hδe_sum
      hp hξ₀ hξ₁ (Or.inr ⟨hρ_lt1, hdiv_bdd⟩)
  · exact prop_strong_case2 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hdiv hψ_sum hδe_sum
      hp hξ₀ hξ₁ R_p hxp_le (Or.inl ⟨fun k ↦ (hα_mem k).1, hαξ⟩)
  · exact prop_strong_case2 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hdiv hψ_sum hδe_sum
      hp hξ₀ hξ₁ R_p hxp_le (Or.inr ⟨hρ_lt1, hα_nn, hdiv_bdd⟩)
  · exact prop_strong_case3 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hdiv hp hξ₀ hξ₁ R_p hxp_le
      (fun k ↦ (hα_mem k).1) hδe_rat hψ_rat (Or.inl hαξ)
  · exact prop_strong_case3 hA hc u α β γ δ e x₀ hx_bdd hΩ_sub hdiv hp hξ₀ hξ₁ R_p hxp_le
      hα_pos hδe_rat hψ_rat (Or.inr ⟨hρ_lt1, hdiv_bdd⟩)

private lemma strongConv_alpha_sum_helper {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hαρ : ∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1)
    (hβγ_nn : ∀ k, 0 ≤ β k + γ k)
    (hξ_le : ∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0)
    (hψ_sum : Summable fun k ↦ |1 - α k - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hΩ : IsBounded (range (gppaIter u A c α β γ δ e x₀)) →
      weakSeqClusterPts (gppaIter u A c α β γ δ e x₀) ⊆ zeroSet A) :
    Tendsto (gppaIter u A c α β γ δ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  have hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inr (Or.inl ⟨hαρ, hψ_sum, hδe_sum⟩)))
  have hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1 := fun k ↦ by linarith [hαρ k, abs_nonneg (α k)]
  exact tendsto_nearestPointProj_zeroSet_of_isBounded hA hc u α β γ δ e x₀ hx_bdd (hΩ hx_bdd)
    hρ hdiv (Or.inl ⟨hβγ_nn, hξ_le, hψ_sum, hδe_sum⟩)

/-- Strong convergence of `(x_k)` to `P_{zer A} u` (``(1)–(4)). -/
theorem tendsto_nearestPointProj_zeroSet {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hcase :
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        (∀ k, 0 ≤ β k + γ k) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖) ∧
        Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧ Tendsto γ atTop (𝓝 1) ∧
        Tendsto c atTop atTop) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        (∀ k, 0 ≤ β k + γ k) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖) ∧
        Tendsto α atTop (𝓝 0) ∧
        limsup (fun k ↦ |β k|) atTop < 1 ∧
        0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop ∧
        limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1 ∧
        Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0) ∧
        (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        (∀ k, 0 ≤ β k + γ k) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) ^ 2 - β k - γ k ≤ 0) ∧
        (∀ k, |γ k| ≤ 1) ∧
        Summable (fun k ↦ |(α (k + 1) + γ (k + 1)) - (α k + γ k)|) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ |β k|) ∧
        ¬ Summable (fun k ↦ 1 - |γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖) ∧
        ((Summable fun k ↦ |α (k + 1) - α k|) ∨
          ((∀ k, |γ k| ≠ 1) ∧
            Tendsto (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) atTop (𝓝 0))) ∧
        Tendsto α atTop (𝓝 0) ∧
        Tendsto (fun k ↦ α k + γ k) atTop (𝓝 1) ∧
        0 < ⨅ k, c k ∧
        Summable (fun k ↦ |c (k + 1) - c k|)) ∨
      ((∀ k, α k ∈ Ioc (0 : ℝ) 1) ∧
        (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧ Tendsto γ atTop (𝓝 1) ∧
        Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0) ∧
        Tendsto c atTop atTop)) :
    Tendsto (gppaIter u A c α β γ δ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  rcases hcase with ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum, hα0, hβ0, hγ1, hc_top⟩ |
      ⟨hαρ, hβγ_nn, hξ_le, hψ_sum, hδe_sum, hα0, hβ_ls, hη_li, hη_ls, hc_ratio, hc_cond⟩ |
      ⟨hαρ, hβγ_nn, hξ_le, hγ_le, hαγ_var, hψ_sum, hβ_sum, hγ_div, hδe_sum, hα_cond, hα0,
        hαγ_lim, hc_inf, hc_var⟩ |
      ⟨hα_mem, hαρ, hα0, hβ0, hγ1, hδe_rat, hψ_rat, hc_top⟩
  · refine strongConv_alpha_sum_helper hA hzer hc u α β γ δ e x₀ hdiv hαρ hβγ_nn hξ_le
      hψ_sum hδe_sum fun hx_bdd ↦ ?_
    have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
    exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto hA hc hc_top u α β γ δ e x₀
      hx_bdd hα0 hβ0 hγ1 hδe0).2
  · refine strongConv_alpha_sum_helper hA hzer hc u α β γ δ e x₀ hdiv hαρ hβγ_nn hξ_le
      hψ_sum hδe_sum fun hx_bdd ↦ ?_
    have hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1 := fun k ↦ by linarith [hαρ k, abs_nonneg (α k)]
    obtain ⟨hβγ, hβ_bdd, hη_bdL, hη_bdU⟩ := rho_le_one_bounds hρ
    have hψ0 : Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (by simpa only [Real.norm_eq_abs] using hψ_sum.tendsto_atTop_zero)
    have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
    exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup hA hc hc_cond u α β γ δ e x₀
      hx_bdd hβγ hα0 hβ_bdd hβ_ls hψ0 hη_bdL hη_bdU hη_li hη_ls hδe0 hc_ratio).2
  · refine strongConv_alpha_sum_helper hA hzer hc u α β γ δ e x₀ hdiv hαρ hβγ_nn hξ_le
      hψ_sum hδe_sum fun hx_bdd ↦ ?_
    exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_step_var hA hzer hc hc_inf hc_var
      u α β γ δ e x₀ hx_bdd hα_cond hγ_le hαγ_lim hγ_div hαγ_var hα0 hβ_sum hδe_sum).2
  · have hx_bdd := isBounded_range_gppaIter_of_pos hA hzer hc u α β γ δ e x₀ hα_mem hαρ
      hδe_rat hψ_rat
    have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ 1 * ‖(α k)⁻¹ • (δ k • e k)‖) atTop (𝓝 0) := by
        simpa only [one_mul] using tendsto_zero_iff_norm_tendsto_zero.mp hδe_rat
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0)
      have hα_pos : 0 < α k := (hα_mem k).1
      have hid : δ k • e k = α k • ((α k)⁻¹ • (δ k • e k)) := by
        rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]
      conv_lhs => rw [hid, norm_smul, Real.norm_of_nonneg hα_pos.le]
      exact mul_le_mul_of_nonneg_right (hα_mem k).2 (norm_nonneg _)
    have hΩ_sub := (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto hA hc hc_top
      u α β γ δ e x₀ hx_bdd hα0 hβ0 hγ1 hδe0).2
    have hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1 := fun k ↦ by
      linarith [hαρ k, (hα_mem k).1]
    have hαξ : ∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ 1 := fun k ↦ by
      have hnn : 0 ≤ |β k + γ k / 2| + |γ k / 2| := add_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsq : (|β k + γ k / 2| + |γ k / 2|) ^ 2 ≤ |β k + γ k / 2| + |γ k / 2| := by
        simpa only [sq] using mul_le_of_le_one_left hnn (hρ k)
      linarith [hαρ k]
    exact tendsto_nearestPointProj_zeroSet_of_isBounded hA hc u α β γ δ e x₀ hx_bdd hΩ_sub
      hρ hdiv (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hα_mem, hαξ, hδe_rat, hψ_rat⟩)))))

/-- Strong convergence to `P_{zer A} u` under Yao–Shahzad-type assumptions
(``(1)–(3)). -/
theorem tendsto_nearestPointProj_zeroSet_ys {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hξ_lt1 : ∀ k, |β k + γ k / 2| + |γ k / 2| < 1)
    (hdiv : ¬ Summable fun k ↦ 1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)
    (hβ_ls : limsup (fun k ↦ |β k|) atTop < 1)
    (hη_li : 0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop)
    (hη_ls : limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1)
    (hδe_rat : Tendsto (fun k ↦ (1 - β k - γ k)⁻¹ • (δ k • e k)) atTop (𝓝 0))
    (hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0))
    (hdiv_bdd : BddAbove (range fun k ↦ (1 - β k - γ k) /
      (1 - (|β k + γ k / 2| + |γ k / 2|) ^ 2)))
    (hc_cond : 0 < ⨅ k, c k ∨ Tendsto c atTop atTop)
    (hcase :
      (u = 0 ∧ Summable (fun k ↦ |1 - β k - γ k - δ k|) ∧ BddAbove (range fun k ↦ ‖e k‖) ∧
        (∀ k, |β k + γ k / 2| + |γ k / 2| + |δ k| ≤ 1) ∧ (∀ k, α k = 0) ∧
        Tendsto (fun k ↦ 1 - β k - γ k) atTop (𝓝 0)) ∨
      (BddAbove (range fun k ↦ ‖e k‖) ∧ Summable (fun k ↦ |α k|) ∧
        Summable (fun k ↦ |1 - β k - γ k - δ k|) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / (1 - β k - γ k)) atTop (𝓝 0) ∧
        (∀ k, |β k + γ k / 2| + |γ k / 2| + |δ k| ≤ 1)) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Tendsto α atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / (1 - β k - γ k)) atTop (𝓝 0) ∧
        Summable (fun k ↦ ‖δ k • e k‖) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|))) :
    Tendsto (gppaIter u A c α β γ δ e x₀) atTop (𝓝 (nearestPointProj (zeroSet A) u)) := by
  let x := gppaIter u A c α β γ δ e x₀
  let ξ : ℕ → ℝ := fun k ↦ |β k + γ k / 2| + |γ k / 2|
  let φ : ℕ → ℝ := fun k ↦ 1 - β k - γ k
  let ψ : ℕ → ℝ := fun k ↦ 1 - α k - β k - γ k
  have hρ : ∀ k, ξ k ≤ 1 := fun k ↦ (hξ_lt1 k).le
  obtain ⟨hβγ, hβ_bdd, hη_bdL, hη_bdU⟩ := rho_le_one_bounds hρ
  have hφ_pos : ∀ k, 0 < φ k := fun k ↦ by
    have h1 : |β k + γ k| < 1 := by
      calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
        _ ≤ ξ k := abs_add_le _ _
        _ < 1 := hξ_lt1 k
    dsimp only [φ]; linarith [(abs_lt.mp h1).2]
  have hφ_le2 : ∀ k, φ k ≤ 2 := fun k ↦ by
    have h1 : |β k + γ k| < 1 := by
      calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
        _ ≤ ξ k := abs_add_le _ _
        _ < 1 := hξ_lt1 k
    dsimp only [φ]; linarith [(abs_lt.mp h1).1]
  have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ 2 * ‖(φ k)⁻¹ • (δ k • e k)‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hδe_rat).const_mul 2
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0)
    have hid : δ k • e k = φ k • ((φ k)⁻¹ • (δ k • e k)) := by
      rw [smul_smul, mul_inv_cancel₀ (hφ_pos k).ne', one_smul]
    conv_lhs => rw [hid, norm_smul, Real.norm_of_nonneg (hφ_pos k).le]
    exact mul_le_mul_of_nonneg_right (hφ_le2 k) (norm_nonneg _)
  have hstep1 : IsBounded (range x) ∧ Tendsto α atTop (𝓝 0) ∧ Tendsto ψ atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (ψ k / φ k) • u) atTop (𝓝 0) := by
    rcases hcase with ⟨rfl, hφδ_sum, he_bdd, hξδ, hα_eq, hφ0⟩ |
        ⟨he_bdd, hα_sum, hφδ_sum, hψ_rat, hξδ⟩ |
        ⟨hαξ, hα0, hψ_rat, hδe_sum, hψ_sum⟩
    · have hα_sum : Summable fun k ↦ |α k| := by
        simpa only [hα_eq, abs_zero] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))
      have hx_bdd := isBounded_range_gppaIter hA hzer hc 0 α β γ δ e x₀
        (Or.inr (Or.inr (Or.inr ⟨hξδ, he_bdd, hφδ_sum, hα_sum⟩)))
      have hα0 : Tendsto α atTop (𝓝 0) := by
        rw [show α = fun _ ↦ 0 from funext hα_eq]
        exact tendsto_const_nhds
      have hψ0 : Tendsto ψ atTop (𝓝 0) := by
        simpa only [ψ, hα_eq, sub_zero] using hφ0
      have hψu : Tendsto (fun k ↦ (ψ k / φ k) • (0 : H)) atTop (𝓝 0) := by
        simpa only [smul_zero] using tendsto_const_nhds (x := (0 : H))
      exact ⟨hx_bdd, hα0, hψ0, hψu⟩
    · have hx_bdd := isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
        (Or.inr (Or.inr (Or.inr ⟨hξδ, he_bdd, hφδ_sum, hα_sum⟩)))
      have hα0 : Tendsto α atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa only [Real.norm_eq_abs] using hα_sum.tendsto_atTop_zero)
      have hψ0 : Tendsto ψ atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ 2 * |ψ k / φ k|) atTop (𝓝 0) := by
          simpa only [abs_zero, mul_zero] using hψ_rat.abs.const_mul 2
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0)
        have hψ_eq : |ψ k| = φ k * |ψ k / φ k| := by
          rw [abs_div, abs_of_pos (hφ_pos k), mul_div_cancel₀ _ (hφ_pos k).ne']
        rw [Real.norm_eq_abs, hψ_eq]
        exact mul_le_mul_of_nonneg_right (hφ_le2 k) (abs_nonneg _)
      exact ⟨hx_bdd, hα0, hψ0, by simpa only [zero_smul] using hψ_rat.smul_const u⟩
    · have hx_bdd := isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
        (Or.inr (Or.inr (Or.inl ⟨hαξ, hψ_sum, hδe_sum⟩)))
      have hψ0 : Tendsto ψ atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa only [Real.norm_eq_abs] using hψ_sum.tendsto_atTop_zero)
      exact ⟨hx_bdd, hα0, hψ0, by simpa only [zero_smul] using hψ_rat.smul_const u⟩
  obtain ⟨hx_bdd, hα0, hψ0, hψ_rat_u⟩ := hstep1
  have hΩ_sub : weakSeqClusterPts x ⊆ zeroSet A :=
    (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup hA hc hc_cond u α β γ δ e x₀
      hx_bdd hβγ hα0 hβ_bdd hβ_ls hψ0 hη_bdL hη_bdU hη_li hη_ls hδe0 hc_ratio).2
  let p : H := nearestPointProj (zeroSet A) u
  have hp : p ∈ zeroSet A :=
    (sub_mem_convexNormalCone_of_nearestPointProj hzer hA.isClosed_zeroSet hA.convex_zeroSet u).1
  let F : ℕ → ℝ := fun k ↦ ‖δ k • e k - ψ k • u‖
  let G : ℕ → ℝ := fun k ↦ F k + 2 * ‖(β k + γ k / 2) • (x k - p) +
    (γ k / 2) • (reflectedResolvent A (c k) (x k) - p) + φ k • (u - p)‖
  obtain ⟨G₀, hG₀_nn, hG_le⟩ := G_bdd_above hA hc u α β γ δ e x₀ hp hx_bdd hρ
    (bddAbove_norm_of_tendsto_zero' hδe0) (bddAbove_abs_of_tendsto_zero' hψ0)
  have hFG_lim : Tendsto (fun k ↦ F k * G k / φ k) atTop (𝓝 0) := by
    have hdom : Tendsto (fun k ↦
        (‖(φ k)⁻¹ • (δ k • e k)‖ + ‖(ψ k / φ k) • u‖) * G₀) atTop (𝓝 0) := by
      have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hδe_rat
      have h2 := tendsto_zero_iff_norm_tendsto_zero.mp hψ_rat_u
      simpa only [add_zero, zero_mul] using (h1.add h2).mul_const G₀
    refine squeeze_zero (fun k ↦ div_nonneg (mul_nonneg (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (by positivity))) (hφ_pos k).le) (fun k ↦ ?_) hdom
    have hF_div : F k / φ k = ‖(φ k)⁻¹ • (δ k • e k) - (ψ k / φ k) • u‖ := by
      have hinv : (φ k)⁻¹ • (δ k • e k - ψ k • u) =
          (φ k)⁻¹ • (δ k • e k) - (ψ k / φ k) • u := by
        rw [smul_sub, smul_smul (φ k)⁻¹ (ψ k) u, div_eq_mul_inv, mul_comm]
      rw [← hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hφ_pos k).le), ← div_eq_inv_mul]
    have h1 : F k / φ k ≤ ‖(φ k)⁻¹ • (δ k • e k)‖ + ‖(ψ k / φ k) • u‖ := by
      rw [hF_div]; exact norm_sub_le _ _
    have h2 : G k * (F k / φ k) ≤ G₀ * (F k / φ k) :=
      mul_le_mul_of_nonneg_right (hG_le k) (div_nonneg (norm_nonneg _) (hφ_pos k).le)
    have h3 : G₀ * (F k / φ k) ≤ G₀ * (‖(φ k)⁻¹ • (δ k • e k)‖ + ‖(ψ k / φ k) • u‖) :=
      mul_le_mul_of_nonneg_left h1 hG₀_nn
    calc F k * G k / φ k = G k * (F k / φ k) := by ring
      _ ≤ (‖(φ k)⁻¹ • (δ k • e k)‖ + ‖(ψ k / φ k) • u‖) * G₀ := by linarith
  obtain ⟨hinn_bdL, hinn_bdU, hinn_ls⟩ := isBoundedUnder_shift_inner hA hx_bdd hΩ_sub u
  have herr_lim : Tendsto (fun k ↦ ⟪u - p, -δ k • e k + ψ k • u⟫_ℝ + F k * G k / (2 * φ k))
      atTop (𝓝 0) := by
    have hvec : Tendsto (fun k ↦ -δ k • e k + ψ k • u) atTop (𝓝 0) := by
      simpa only [neg_smul, neg_zero, zero_smul, add_zero] using hδe0.neg.add (hψ0.smul_const u)
    have h1 : Tendsto (fun k ↦ ⟪u - p, -δ k • e k + ψ k • u⟫_ℝ) atTop (𝓝 0) := by
      simpa only [inner_zero_right] using (tendsto_const_nhds (x := u - p)).inner hvec
    have h2 : Tendsto (fun k ↦ F k * G k / (2 * φ k)) atTop (𝓝 0) := by
      have hid : (fun k ↦ F k * G k / (2 * φ k)) = fun k ↦ (1 / 2 : ℝ) * (F k * G k / φ k) :=
        funext fun k ↦ by
          have hne : φ k ≠ 0 := (hφ_pos k).ne'
          field_simp
      rw [hid]
      simpa only [mul_zero] using hFG_lim.const_mul (1 / 2 : ℝ)
    simpa only [add_zero] using h1.add h2
  obtain ⟨hbdL_sum, hbdU_sum, hls_sum⟩ :=
    limsup_add_tendsto_zero_le_zero hinn_bdL hinn_bdU hinn_ls herr_lim
  obtain ⟨hω_bd, hω_ls⟩ := two_mul_isBoundedUnder_and_limsup_le_zero hbdL_sum hbdU_sum hls_sum
  let ω : ℕ → ℝ := fun k ↦ 2 * ⟪u - p, x (k + 1) - p - δ k • e k + ψ k • u⟫_ℝ + F k * G k / φ k
  have hω_eq : ω = fun k ↦ 2 * (⟪u - p, x (k + 1) - p⟫_ℝ +
      (⟪u - p, -δ k • e k + ψ k • u⟫_ℝ + F k * G k / (2 * φ k))) := funext fun k ↦ by
    dsimp only [ω]
    rw [show x (k + 1) - p - δ k • e k + ψ k • u =
      (x (k + 1) - p) + (-δ k • e k + ψ k • u) by module, inner_add_right]
    have hne : φ k ≠ 0 := (hφ_pos k).ne'
    field_simp
    ring
  rw [← hω_eq] at hω_bd hω_ls
  refine tendsto_of_sq_norm_sub_zero ?_
  refine seq_rec_tendsto_zero_of_div_bdd (γ := fun _ ↦ 0)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _)
    (rho_sq_lt_one_of_rho_lt_one hξ_lt1) (fun k ↦ (hφ_pos k).le) hdiv_bdd hdiv
    hω_bd hω_ls (by simpa only [abs_zero] using (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    fun k ↦ ?_
  have hstep := norm_gppaIter_succ_sub_sq_le_phi hA hc u α β γ δ e x₀ hp k
  have hωmul : φ k * ω k =
      2 * φ k * ⟪u - p, x (k + 1) - p - δ k • e k + ψ k • u⟫_ℝ + F k * G k := by
    dsimp only [ω]
    rw [mul_add, mul_div_cancel₀ _ (hφ_pos k).ne']
    ring
  dsimp only [x, φ, ψ, F, G, ξ] at hstep hωmul ⊢
  linarith

end StrongConvergence

end Papers.arxiv_2110_07015
