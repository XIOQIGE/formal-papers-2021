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
# Asymptotic Regularity Under Step-Size Variation Bounds

Formalization of `prop:weakclustersxkJck` and `prop:xk+1xkJckto0` in Section 3 (*Asymptotic
regularity*) of Hui Ouyang, *Weak and Strong Convergence of Generalized Proximal Point Algorithms
with Relaxed Parameters* (`arXiv:2110.07015`):

- `tendsto_gppaIter_sub_resolvent_zero_of_var` and
  `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_var` (``);
- `tendsto_gppaIter_sub_resolvent_zero_of_step_var` and
  `nonempty_weakSeqClusterPts_and_subset_zeroSet_of_step_var` (``).
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section AsymptoticRegularityVariation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bddAbove_of_summable_diff {f : ℕ → ℝ} (hf : Summable fun k ↦ |f (k + 1) - f k|) :
    ∀ k, f k ≤ f 0 + ∑' i, |f (i + 1) - f i| := by
  intro k
  have htel : f k - f 0 = ∑ i ∈ range k, (f (i + 1) - f i) := (sum_range_sub f k).symm
  have habs : |f k - f 0| ≤ ∑ i ∈ range k, |f (i + 1) - f i| := by
    rw [htel]
    exact abs_sum_le_sum_abs _ _
  have htsum : ∑ i ∈ range k, |f (i + 1) - f i| ≤ ∑' i, |f (i + 1) - f i| :=
    hf.sum_le_tsum (range k) fun _ _ ↦ abs_nonneg _
  linarith [le_abs_self (f k - f 0)]

private lemma norm_reflectedResolvent_sub_le_of_le {A : H → Set H} (hA : IsMaximalMonotone A)
    {μ γ : ℝ} (hμ : 0 < μ) (hμγ : μ ≤ γ) (x y : H) :
    ‖reflectedResolvent A γ x - reflectedResolvent A μ y‖ ≤
      ‖x - y‖ + 2 * (1 - μ / γ) * ‖x - resolvent A γ x‖ := by
  have hγ : 0 < γ := hμ.trans_le hμγ
  have hratio_nn : 0 ≤ μ / γ := (div_pos hμ hγ).le
  have hratio_le : μ / γ ≤ 1 := (div_le_one hγ).mpr hμγ
  have h1m_nn : 0 ≤ 1 - μ / γ := sub_nonneg.mpr hratio_le
  set j := resolvent A γ x
  set w := (μ / γ) • x + (1 - μ / γ) • j
  have heq := reflectedResolvent_eq hA hγ hμ x
  change reflectedResolvent A γ x = reflectedResolvent A μ w + (1 - μ / γ) • (j - x) at heq
  have hlip : ‖reflectedResolvent A μ w - reflectedResolvent A μ y‖ ≤ ‖w - y‖ := by
    simpa [dist_eq_norm, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_reflectedResolvent hA hμ).dist_le_mul w y
  have hwy : w - y = (μ / γ) • (x - y) + (1 - μ / γ) • (j - y) := by
    dsimp only [w]
    module
  have hwy_le : ‖w - y‖ ≤ (μ / γ) * ‖x - y‖ + (1 - μ / γ) * ‖j - y‖ := by
    rw [hwy]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hratio_nn, Real.norm_of_nonneg h1m_nn]
  have hjy : ‖j - y‖ ≤ ‖x - y‖ + ‖x - j‖ := by
    calc ‖j - y‖ = ‖(x - y) - (x - j)‖ := by abel_nf
      _ ≤ ‖x - y‖ + ‖x - j‖ := norm_sub_le _ _
  have hwy_bound : ‖w - y‖ ≤ ‖x - y‖ + (1 - μ / γ) * ‖x - j‖ := by
    have hmul : (1 - μ / γ) * ‖j - y‖ ≤ (1 - μ / γ) * (‖x - y‖ + ‖x - j‖) :=
      mul_le_mul_of_nonneg_left hjy h1m_nn
    linarith
  have htail : ‖(1 - μ / γ) • (j - x)‖ = (1 - μ / γ) * ‖x - j‖ := by
    rw [norm_smul, Real.norm_of_nonneg h1m_nn, norm_sub_rev j x]
  calc ‖reflectedResolvent A γ x - reflectedResolvent A μ y‖
      = ‖(reflectedResolvent A μ w - reflectedResolvent A μ y) +
          (1 - μ / γ) • (j - x)‖ := by rw [heq]; abel_nf
    _ ≤ ‖reflectedResolvent A μ w - reflectedResolvent A μ y‖ +
          ‖(1 - μ / γ) • (j - x)‖ := norm_add_le _ _
    _ ≤ ‖w - y‖ + (1 - μ / γ) * ‖x - j‖ := add_le_add hlip htail.le
    _ ≤ ‖x - y‖ + 2 * (1 - μ / γ) * ‖x - j‖ := by linarith

omit [CompleteSpace H] in
private lemma summable_err_seq (u : H) {α β γ δ : ℕ → ℝ} {e : ℕ → H} {v : ℕ → H} {R : ℝ}
    (hv : ∀ k, ‖v k‖ ≤ R) (hα : Summable fun k ↦ |α k|)
    (hφ : Summable fun k ↦ |1 - β k - γ k|) (hδe : Summable fun k ↦ ‖δ k • e k‖) :
    Summable fun k ↦ ‖α k • u + δ k • e k - (1 - β k - γ k) • v k‖ := by
  have hR_nn : 0 ≤ max 0 R := le_max_left 0 R
  have hdom : Summable fun k ↦ |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * max 0 R :=
    ((hα.mul_right ‖u‖).add hδe).add (hφ.mul_right (max 0 R))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hdom
  calc ‖α k • u + δ k • e k - (1 - β k - γ k) • v k‖
      ≤ ‖α k • u + δ k • e k‖ + ‖(1 - β k - γ k) • v k‖ := norm_sub_le _ _
    _ ≤ (‖α k • u‖ + ‖δ k • e k‖) + ‖(1 - β k - γ k) • v k‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * ‖v k‖ := by
        rw [norm_smul (α k) u, norm_smul (1 - β k - γ k) (v k),
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * max 0 R := by
        have hvk : ‖v k‖ ≤ max 0 R := (hv k).trans (le_max_right 0 R)
        have h1 : |1 - β k - γ k| * ‖v k‖ ≤ |1 - β k - γ k| * max 0 R :=
          mul_le_mul_of_nonneg_left hvk (abs_nonneg _)
        linarith

private lemma neg_part_mul_sub_pos {c_k c_k1 : ℝ} :
    0 ≤ |c_k1 - c_k| - (c_k - c_k1) := by
  linarith [le_abs_self (c_k - c_k1), abs_sub_comm c_k c_k1]

/-- Asymptotic regularity under bounded step-size variation (``,
part 1): when `zer A ≠ ∅`, `inf c_k > 0`, `∑ |c_{k+1} - c_k| < ∞`, and the Marino–Xu relaxation
conditions hold, `x_k - J_{c_k A}(x_k) → 0`. -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_var {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (h2βγ : ∀ k, 0 ≤ γ k * (2 * β k + γ k))
    (hmax : ∀ k, |β k + γ k| * |γ k| ≤ max (1 - |β k|) (2 - 2 * |β k + γ k / 2|))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hdiv : ¬ Summable fun k ↦ γ k * (2 * β k + γ k))
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hx_bdd : IsBounded (range x) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd (Or.inl hzer)
  have hs_liminf : liminf (fun k ↦ ‖x k - resolvent A (c k) (x k)‖) atTop = 0 :=
    liminf_norm_gppaIter_sub_resolvent_zero hA hzer hc u α β γ δ e x₀
      hρ hγβ hα_sum hφ_sum hδe_sum hdiv h2βγ
  let T : ℕ → H → H := fun k ↦ reflectedResolvent A (c k)
  let s : ℕ → ℝ := fun k ↦ ‖x k - resolvent A (c k) (x k)‖
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨RJ, hRJ⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  have hRx_le : ∀ k, ‖x k‖ ≤ max 0 Rx := fun k ↦
    (hRx (x k) (mem_range_self k)).trans (le_max_right 0 Rx)
  have hRJ_le : ∀ k, ‖resolvent A (c k) (x k)‖ ≤ max 0 RJ := fun k ↦
    (hRJ (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 RJ)
  have hT_le : ∀ k, ‖T k (x k)‖ ≤ 2 * max 0 RJ + max 0 Rx := fun k ↦ by
    dsimp only [T]
    rw [reflectedResolvent_apply]
    calc ‖(2 : ℝ) • resolvent A (c k) (x k) - x k‖
        ≤ ‖(2 : ℝ) • resolvent A (c k) (x k)‖ + ‖x k‖ := norm_sub_le _ _
      _ = 2 * ‖resolvent A (c k) (x k)‖ + ‖x k‖ := by rw [norm_smul, Real.norm_ofNat]
      _ ≤ 2 * max 0 RJ + max 0 Rx := by linarith [hRJ_le k, hRx_le k]
  let s_hat : ℝ := max 0 Rx + max 0 RJ
  have hs_hat_nn : 0 ≤ s_hat := by positivity
  have hs_le : ∀ k, s k ≤ s_hat := fun k ↦
    (norm_sub_le _ _).trans (add_le_add (hRx_le k) (hRJ_le k))
  let F₁ : ℕ → ℝ := fun k ↦ ‖α k • u + δ k • e k - (1 - β k - γ k) • T (k + 1) (x (k + 1))‖
  let F₂ : ℕ → ℝ := fun k ↦
    ‖α k • u + δ k • e k - (1 - β k - γ k) • resolvent A (c (k + 1)) (x (k + 1))‖
  let G₁ : ℕ → ℝ := fun k ↦ ‖α k • u + δ k • e k - (1 - β k - γ k) • x k‖
  let G₂ : ℕ → ℝ := fun k ↦ ‖α k • u + δ k • e k - (1 - β k - γ k) • resolvent A (c k) (x k)‖
  have hF₁_sum : Summable F₁ :=
    summable_err_seq u (fun k ↦ hT_le (k + 1)) hα_sum hφ_sum hδe_sum
  have hF₂_sum : Summable F₂ :=
    summable_err_seq u (fun k ↦ hRJ_le (k + 1)) hα_sum hφ_sum hδe_sum
  have hG₁_sum : Summable G₁ := summable_err_seq u hRx_le hα_sum hφ_sum hδe_sum
  have hG₂_sum : Summable G₂ := summable_err_seq u hRJ_le hα_sum hφ_sum hδe_sum
  have hstep_T : ∀ k, 2 * s (k + 1) ≤ 2 * |β k + γ k / 2| * s k +
      |β k + γ k| * ‖T k (x k) - T (k + 1) (x (k + 1))‖ + F₁ k := fun k ↦ by
    have hTs1 : 2 * s (k + 1) = ‖x (k + 1) - T (k + 1) (x (k + 1))‖ := by
      dsimp only [T, s]; rw [norm_sub_reflectedResolvent]
    have hTs0 : ‖x k - T k (x k)‖ = 2 * s k := by
      dsimp only [T, s]; rw [norm_sub_reflectedResolvent]
    have hid : x (k + 1) - T (k + 1) (x (k + 1)) =
        (β k + γ k / 2) • (x k - T k (x k)) +
          (β k + γ k) • (T k (x k) - T (k + 1) (x (k + 1))) +
          (α k • u + δ k • e k - (1 - β k - γ k) • T (k + 1) (x (k + 1))) := by
      dsimp only [x, T]
      rw [gppaIter_succ_reflectedResolvent]
      module
    rw [hTs1, hid]
    calc ‖(β k + γ k / 2) • (x k - T k (x k)) +
            (β k + γ k) • (T k (x k) - T (k + 1) (x (k + 1))) +
            (α k • u + δ k • e k - (1 - β k - γ k) • T (k + 1) (x (k + 1)))‖
        ≤ ‖(β k + γ k / 2) • (x k - T k (x k)) +
            (β k + γ k) • (T k (x k) - T (k + 1) (x (k + 1)))‖ + F₁ k := norm_add_le _ _
      _ ≤ (‖(β k + γ k / 2) • (x k - T k (x k))‖ +
            ‖(β k + γ k) • (T k (x k) - T (k + 1) (x (k + 1)))‖) + F₁ k :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * |β k + γ k / 2| * s k +
            |β k + γ k| * ‖T k (x k) - T (k + 1) (x (k + 1))‖ + F₁ k := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hTs0]
          ring
  have hstep_J : ∀ k, s (k + 1) ≤ |β k| * s k +
      |β k + γ k| * ‖resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))‖ + F₂ k :=
    fun k ↦ by
      have hid : x (k + 1) - resolvent A (c (k + 1)) (x (k + 1)) =
          β k • (x k - resolvent A (c k) (x k)) +
            (β k + γ k) • (resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))) +
            (α k • u + δ k • e k -
              (1 - β k - γ k) • resolvent A (c (k + 1)) (x (k + 1))) := by
        dsimp only [x]
        rw [gppaIter_succ]
        module
      dsimp only [s]
      rw [hid]
      calc ‖β k • (x k - resolvent A (c k) (x k)) +
              (β k + γ k) • (resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))) +
              (α k • u + δ k • e k - (1 - β k - γ k) • resolvent A (c (k + 1)) (x (k + 1)))‖
          ≤ ‖β k • (x k - resolvent A (c k) (x k)) +
              (β k + γ k) • (resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1)))‖ +
              F₂ k := norm_add_le _ _
        _ ≤ (‖β k • (x k - resolvent A (c k) (x k))‖ +
              ‖(β k + γ k) • (resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1)))‖) +
              F₂ k := add_le_add (norm_add_le _ _) le_rfl
        _ = |β k| * ‖x k - resolvent A (c k) (x k)‖ +
              |β k + γ k| * ‖resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))‖ +
              F₂ k := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hx_step : ∀ k, ‖x (k + 1) - x k‖ ≤ |γ k| * s k + G₁ k := fun k ↦ by
    have hid : x (k + 1) - x k = (-γ k) • (x k - resolvent A (c k) (x k)) +
        (α k • u + δ k • e k - (1 - β k - γ k) • x k) := by
      dsimp only [x]; rw [gppaIter_succ]; module
    rw [hid]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
  have hxJ_step : ∀ k, ‖resolvent A (c k) (x k) - x (k + 1)‖ ≤ |β k| * s k + G₂ k := fun k ↦ by
    have hid : resolvent A (c k) (x k) - x (k + 1) = (-β k) • (x k - resolvent A (c k) (x k)) -
        (α k • u + δ k • e k - (1 - β k - γ k) • resolvent A (c k) (x k)) := by
      dsimp only [x]; rw [gppaIter_succ]; module
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_neg]
  have hβγ_le1 : ∀ k, |β k + γ k| ≤ 1 := fun k ↦ by
    calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
      _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_add_le _ _
      _ ≤ 1 := hρ k
  let c_bar : ℝ := ⨅ k, c k
  have hc_bddB : BddBelow (range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hc_bar_le : ∀ k, c_bar ≤ c k := fun k ↦ ciInf_le hc_bddB k
  let err : ℕ → ℝ := fun k ↦
    (2 * s_hat / c_bar ^ 2) * |c (k + 1) - c k| + (F₁ k + F₂ k + G₁ k + G₂ k) / c_bar
  have herr_nn : ∀ k, 0 ≤ err k := fun k ↦ by
    have hF1 : 0 ≤ F₁ k := norm_nonneg _
    have hF2 : 0 ≤ F₂ k := norm_nonneg _
    have hG1 : 0 ≤ G₁ k := norm_nonneg _
    have hG2 : 0 ≤ G₂ k := norm_nonneg _
    dsimp only [err]; positivity
  have herr_sum : Summable err :=
    ((hc_var.mul_left (2 * s_hat / c_bar ^ 2))).add
      ((((hF₁_sum.add hF₂_sum).add hG₁_sum).add hG₂_sum).div_const c_bar)
  have hrec : ∀ k, s (k + 1) / c (k + 1) ≤ s k / c k + err k := fun k ↦ by
    have hs_nn : 0 ≤ s k := norm_nonneg _
    have hs1_nn : 0 ≤ s (k + 1) := norm_nonneg _
    have hck_pos : 0 < c k := hc k
    have hck1_pos : 0 < c (k + 1) := hc (k + 1)
    have hF1 : 0 ≤ F₁ k := norm_nonneg _
    have hF2 : 0 ≤ F₂ k := norm_nonneg _
    have hG1 : 0 ≤ G₁ k := norm_nonneg _
    have hG2 : 0 ≤ G₂ k := norm_nonneg _
    rcases le_or_gt (c k) (c (k + 1)) with hck_le | hck_gt
    · have hT_diff : ‖T k (x k) - T (k + 1) (x (k + 1))‖ ≤
          |γ k| * s k + G₁ k + 2 * (1 - c k / c (k + 1)) * s (k + 1) := by
        have h1 := norm_reflectedResolvent_sub_le_of_le hA hck_pos hck_le (x (k + 1)) (x k)
        dsimp only [T, s] at h1 ⊢
        rw [norm_sub_rev (reflectedResolvent A (c k) (x k))
          (reflectedResolvent A (c (k + 1)) (x (k + 1)))]
        linarith [hx_step k]
      have h2s : 2 * s (k + 1) ≤ 2 * s k + 2 * (1 - c k / c (k + 1)) * s (k + 1) +
          F₁ k + G₁ k := by
        have hstep := hstep_T k
        have hmul1 : |β k + γ k| * ‖T k (x k) - T (k + 1) (x (k + 1))‖ ≤
            |β k + γ k| * (|γ k| * s k + G₁ k + 2 * (1 - c k / c (k + 1)) * s (k + 1)) :=
          mul_le_mul_of_nonneg_left hT_diff (abs_nonneg _)
        have hcoef1 : 2 * |β k + γ k / 2| + |β k + γ k| * |γ k| ≤ 2 := by
          have hbg : |β k + γ k| * |γ k| ≤ 2 * |γ k / 2| := by
            calc |β k + γ k| * |γ k| ≤ 1 * |γ k| := mul_le_mul_of_nonneg_right (hβγ_le1 k)
                  (abs_nonneg _)
              _ = 2 * |γ k / 2| := by rw [one_mul, abs_div, abs_two]; ring
          linarith [hρ k]
        have h1mr_nn : 0 ≤ 1 - c k / c (k + 1) := sub_nonneg.mpr ((div_le_one hck1_pos).mpr hck_le)
        have hg1 : |β k + γ k| * G₁ k ≤ G₁ k := mul_le_of_le_one_left hG1 (hβγ_le1 k)
        have h2r : |β k + γ k| * (2 * (1 - c k / c (k + 1)) * s (k + 1)) ≤
            2 * (1 - c k / c (k + 1)) * s (k + 1) :=
          mul_le_of_le_one_left (by positivity) (hβγ_le1 k)
        nlinarith
      have hratio_eq : 2 * s (k + 1) - 2 * (1 - c k / c (k + 1)) * s (k + 1) =
          2 * c k * (s (k + 1) / c (k + 1)) := by
        field_simp [hck1_pos.ne']
        ring
      have hdiv2ck : s (k + 1) / c (k + 1) ≤ s k / c k + (F₁ k + G₁ k) / (2 * c k) := by
        have hden : 0 < 2 * c k := by positivity
        have hre : 2 * c k * (s (k + 1) / c (k + 1)) ≤ 2 * c k * (s k / c k) + (F₁ k + G₁ k) := by
          have hck_eq : 2 * c k * (s k / c k) = 2 * s k := by field_simp [hck_pos.ne']
          linarith
        have hmul := div_le_div_of_nonneg_right hre hden.le
        rw [mul_div_cancel_left₀ _ hden.ne', add_div, mul_div_cancel_left₀ _ hden.ne'] at hmul
        exact hmul
      have hFG_le : (F₁ k + G₁ k) / (2 * c k) ≤ (F₁ k + F₂ k + G₁ k + G₂ k) / c_bar := by
        have hc1 : c_bar ≤ 2 * c k := by linarith [hc_bar_le k]
        exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) hc_inf hc1)
      have hterm1_nn : 0 ≤ (2 * s_hat / c_bar ^ 2) * |c (k + 1) - c k| := by positivity
      dsimp only [err]
      linarith
    · have hs_claim : s (k + 1) ≤ s k + (1 - c (k + 1) / c k) * s k +
          F₁ k + F₂ k + G₁ k + G₂ k := by
        rcases le_max_iff.mp (hmax k) with hcase1 | hcase2
        · have hJ_diff : ‖resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))‖ ≤
              (c (k + 1) / c k) * (|γ k| * s k + G₁ k) +
                (1 - c (k + 1) / c k) * (|β k| * s k + G₂ k) := by
            have hsc := resolvent_id_relation hA hck_pos hck1_pos (x k)
            set z := (c (k + 1) / c k) • x k + (1 - c (k + 1) / c k) • resolvent A (c k) (x k)
            have hlip : ‖resolvent A (c (k + 1)) z - resolvent A (c (k + 1)) (x (k + 1))‖ ≤
                ‖z - x (k + 1)‖ := by
              simpa [dist_eq_norm, NNReal.coe_one, one_mul] using
                (hA.isFirmlyNonexpansive_resolvent hck1_pos).lipschitzWith_one.dist_le_mul
                  z (x (k + 1))
            have hzx : z - x (k + 1) = (c (k + 1) / c k) • (x k - x (k + 1)) +
                (1 - c (k + 1) / c k) • (resolvent A (c k) (x k) - x (k + 1)) := by
              dsimp only [z]; module
            have hr_nn : 0 ≤ c (k + 1) / c k := (div_pos hck1_pos hck_pos).le
            have h1mr_nn : 0 ≤ 1 - c (k + 1) / c k :=
              sub_nonneg.mpr ((div_le_one hck_pos).mpr hck_gt.le)
            have htri : ‖z - x (k + 1)‖ ≤ (c (k + 1) / c k) * ‖x k - x (k + 1)‖ +
                (1 - c (k + 1) / c k) * ‖resolvent A (c k) (x k) - x (k + 1)‖ := by
              rw [hzx]
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hr_nn, Real.norm_of_nonneg h1mr_nn]
            rw [hsc]
            have h1 : (c (k + 1) / c k) * ‖x k - x (k + 1)‖ ≤
                (c (k + 1) / c k) * (|γ k| * s k + G₁ k) := by
              rw [norm_sub_rev]
              exact mul_le_mul_of_nonneg_left (hx_step k) hr_nn
            have h2 : (1 - c (k + 1) / c k) * ‖resolvent A (c k) (x k) - x (k + 1)‖ ≤
                (1 - c (k + 1) / c k) * (|β k| * s k + G₂ k) :=
              mul_le_mul_of_nonneg_left (hxJ_step k) h1mr_nn
            linarith
          have hstep := hstep_J k
          have hmul : |β k + γ k| *
              ‖resolvent A (c k) (x k) - resolvent A (c (k + 1)) (x (k + 1))‖ ≤
              |β k + γ k| * ((c (k + 1) / c k) * (|γ k| * s k + G₁ k) +
                (1 - c (k + 1) / c k) * (|β k| * s k + G₂ k)) :=
            mul_le_mul_of_nonneg_left hJ_diff (abs_nonneg _)
          have hr_le : c (k + 1) / c k ≤ 1 := (div_le_one hck_pos).mpr hck_gt.le
          have hr_nn : 0 ≤ c (k + 1) / c k := (div_pos hck1_pos hck_pos).le
          have h1mr_nn : 0 ≤ 1 - c (k + 1) / c k := sub_nonneg.mpr hr_le
          have hβ_sub_γ : |β k + γ k| * (|β k| - |γ k|) ≤ 1 := by
            have hdiff_le : |β k| - |γ k| ≤ |β k + γ k| := by
              have htri : |β k| = |(β k + γ k) - γ k| := by ring_nf
              linarith [abs_sub (β k + γ k) (γ k)]
            rcases le_total (|β k| - |γ k|) 0 with hneg | hpos
            · exact (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hneg).trans zero_le_one
            · exact (mul_le_mul (hβγ_le1 k) (hdiff_le.trans (hβγ_le1 k)) hpos zero_le_one).trans
                (by norm_num)
          have hcoef1 : |β k| + |β k + γ k| * |γ k| ≤ 1 := by linarith
          have hG_bd : |β k + γ k| * ((c (k + 1) / c k) * G₁ k + (1 - c (k + 1) / c k) * G₂ k) ≤
              G₁ k + G₂ k := by
            have h1 : (c (k + 1) / c k) * G₁ k ≤ G₁ k := mul_le_of_le_one_left hG1 hr_le
            have h2 : (1 - c (k + 1) / c k) * G₂ k ≤ G₂ k :=
              mul_le_of_le_one_left hG2 (by linarith)
            exact (mul_le_of_le_one_left (by positivity) (hβγ_le1 k)).trans (by linarith)
          have hid_s : (|β k| + |β k + γ k| * ((c (k + 1) / c k) * |γ k| +
              (1 - c (k + 1) / c k) * |β k|)) * s k =
              (|β k| + |β k + γ k| * |γ k|) * s k +
                |β k + γ k| * (|β k| - |γ k|) * ((1 - c (k + 1) / c k) * s k) := by ring
          have h1s : (|β k| + |β k + γ k| * |γ k|) * s k ≤ s k :=
            mul_le_of_le_one_left hs_nn hcoef1
          have h2s : |β k + γ k| * (|β k| - |γ k|) * ((1 - c (k + 1) / c k) * s k) ≤
              (1 - c (k + 1) / c k) * s k :=
            mul_le_of_le_one_left (mul_nonneg h1mr_nn hs_nn) hβ_sub_γ
          nlinarith
        · have hT_diff : ‖T k (x k) - T (k + 1) (x (k + 1))‖ ≤
              |γ k| * s k + G₁ k + 2 * (1 - c (k + 1) / c k) * s k := by
            have h1 := norm_reflectedResolvent_sub_le_of_le hA hck1_pos hck_gt.le (x k) (x (k + 1))
            dsimp only [T, s] at h1 ⊢
            rw [norm_sub_rev (x k) (x (k + 1))] at h1
            linarith [hx_step k]
          have hstep := hstep_T k
          have hmul : |β k + γ k| * ‖T k (x k) - T (k + 1) (x (k + 1))‖ ≤
              |β k + γ k| * (|γ k| * s k + G₁ k + 2 * (1 - c (k + 1) / c k) * s k) :=
            mul_le_mul_of_nonneg_left hT_diff (abs_nonneg _)
          have h1mr_nn : 0 ≤ 1 - c (k + 1) / c k :=
            sub_nonneg.mpr ((div_le_one hck_pos).mpr hck_gt.le)
          have hg1 : |β k + γ k| * G₁ k ≤ G₁ k := mul_le_of_le_one_left hG1 (hβγ_le1 k)
          have h2r : |β k + γ k| * (2 * (1 - c (k + 1) / c k) * s k) ≤
              2 * (1 - c (k + 1) / c k) * s k :=
            mul_le_of_le_one_left (by positivity) (hβγ_le1 k)
          have hcoef : (2 * |β k + γ k / 2| + |β k + γ k| * |γ k|) * s k ≤ 2 * s k :=
            mul_le_mul_of_nonneg_right (by linarith) hs_nn
          nlinarith
      have hdiv_c1 : s (k + 1) / c (k + 1) ≤
          s k / c (k + 1) + ((1 - c (k + 1) / c k) / c (k + 1)) * s k +
            (F₁ k + F₂ k + G₁ k + G₂ k) / c (k + 1) := by
        have h := div_le_div_of_nonneg_right hs_claim hck1_pos.le
        ring_nf at h ⊢
        exact h
      have hdiff_id : s k / c (k + 1) + ((1 - c (k + 1) / c k) / c (k + 1)) * s k - s k / c k =
          2 * ((c k - c (k + 1)) / (c k * c (k + 1))) * s k := by
        field_simp [hck_pos.ne', hck1_pos.ne']
        ring
      have hprod_le : c_bar ^ 2 ≤ c k * c (k + 1) := by
        have := mul_le_mul (hc_bar_le k) (hc_bar_le (k + 1)) hc_inf.le hck_pos.le
        rwa [← sq] at this
      have hdiff_nonneg : 0 ≤ c k - c (k + 1) := sub_nonneg.mpr hck_gt.le
      have hdiff_abs : c k - c (k + 1) = |c (k + 1) - c k| := by
        rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
      have hfrac_le : (c k - c (k + 1)) / (c k * c (k + 1)) ≤ |c (k + 1) - c k| / c_bar ^ 2 := by
        rw [hdiff_abs]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hc_inf) hprod_le
      have h2_le : 2 * ((c k - c (k + 1)) / (c k * c (k + 1))) * s k ≤
          (2 * s_hat / c_bar ^ 2) * |c (k + 1) - c k| := by
        calc 2 * ((c k - c (k + 1)) / (c k * c (k + 1))) * s k
            ≤ 2 * (|c (k + 1) - c k| / c_bar ^ 2) * s_hat :=
              mul_le_mul (mul_le_mul_of_nonneg_left hfrac_le zero_le_two) (hs_le k) hs_nn
                (by positivity)
          _ = (2 * s_hat / c_bar ^ 2) * |c (k + 1) - c k| := by ring
      have hFG_le : (F₁ k + F₂ k + G₁ k + G₂ k) / c (k + 1) ≤
          (F₁ k + F₂ k + G₁ k + G₂ k) / c_bar :=
        div_le_div_of_nonneg_left (by positivity) hc_inf (hc_bar_le (k + 1))
      dsimp only [err]
      linarith
  obtain ⟨hL_nn, hL_lim⟩ := tendsto_liminf_of_le_add_summable (a := fun k ↦ s k / c k)
    (fun k ↦ div_nonneg (norm_nonneg _) (hc k).le) herr_nn herr_sum hrec
  have hsc_0 : Tendsto (fun k ↦ s k / c k) atTop (𝓝 0) := by
    have hL0 : liminf (fun k ↦ s k / c k) atTop = 0 := by
      by_contra hne
      have hL_pos : 0 < liminf (fun k ↦ s k / c k) atTop := lt_of_le_of_ne hL_nn (Ne.symm hne)
      set L := liminf (fun k ↦ s k / c k) atTop
      have hev_L : ∀ᶠ k in atTop, L / 2 < s k / c k :=
        hL_lim.eventually (lt_mem_nhds (half_lt_self hL_pos))
      have hev_s : ∀ᶠ k in atTop, c_bar * (L / 2) ≤ s k := hev_L.mono fun k hk ↦ by
        have hk1 : L / 2 ≤ s k / c_bar :=
          hk.le.trans (div_le_div_of_nonneg_left (norm_nonneg _) hc_inf (hc_bar_le k))
        exact (mul_comm c_bar (L / 2)).trans_le ((le_div_iff₀ hc_inf).mp hk1)
      have hbdd_s : IsBoundedUnder (· ≤ ·) atTop s := isBoundedUnder_of ⟨s_hat, hs_le⟩
      have hli_ge : c_bar * (L / 2) ≤ liminf s atTop :=
        le_liminf_of_le hbdd_s.isCoboundedUnder_ge hev_s
      rw [hs_liminf] at hli_ge
      linarith [mul_pos hc_inf (half_pos hL_pos)]
    simpa only [hL0] using hL_lim
  let c_hat : ℝ := c 0 + ∑' i, |c (i + 1) - c i|
  have hc_hat : ∀ k, c k ≤ c_hat := bddAbove_of_summable_diff hc_var
  have hc_hat_pos : 0 < c_hat := (hc 0).trans_le (hc_hat 0)
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa only [zero_mul] using hsc_0.mul_const c_hat)
    calc s k = (s k / c k) * c k := by field_simp [(hc k).ne']
      _ ≤ (s k / c k) * c_hat :=
          mul_le_mul_of_nonneg_left (hc_hat k) (div_nonneg (norm_nonneg _) (hc k).le)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hs_zero

/-- Weak cluster point nonemptiness and `Ω ⊆ zer A` under step-size variation bounds
(``, part 2). -/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_var {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hγβ : ∀ k, 0 ≤ γ k * (β k + γ k))
    (h2βγ : ∀ k, 0 ≤ γ k * (2 * β k + γ k))
    (hmax : ∀ k, |β k + γ k| * |γ k| ≤ max (1 - |β k|) (2 - 2 * |β k + γ k / 2|))
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hdiv : ¬ Summable fun k ↦ γ k * (2 * β k + γ k))
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A := by
  have hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  have hres := tendsto_gppaIter_sub_resolvent_zero_of_var hA hzer hc hc_inf hc_var
    u α β γ δ e x₀ hρ hγβ h2βγ hmax hα_sum hφ_sum hdiv hδe_sum
  exact ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc (Or.inl ⟨hc_inf, hres⟩)⟩

/-- Asymptotic regularity under step-difference variation bounds (``,
part 1). -/
theorem tendsto_gppaIter_sub_resolvent_zero_of_step_var {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hα_cond : (Summable fun k ↦ |α (k + 1) - α k|) ∨
      ((∀ k, |γ k| ≠ 1) ∧
        Tendsto (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) atTop (𝓝 0)))
    (hγ_le : ∀ k, |γ k| ≤ 1)
    (hαγ_lim : Tendsto (fun k ↦ α k + γ k) atTop (𝓝 1))
    (hγ_div : ¬ Summable fun k ↦ 1 - |γ k|)
    (hαγ_var : Summable fun k ↦ |(α (k + 1) + γ (k + 1)) - (α k + γ k)|)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_sum : Summable fun k ↦ |β k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖) :
    let x := gppaIter u A c α β γ δ e x₀
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0) := by
  intro x
  have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd (Or.inl hzer)
  obtain ⟨Rx, hRx⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
  obtain ⟨RJ, hRJ⟩ := isBounded_iff_forall_norm_le.mp hJ_bdd
  have hRx_le : ∀ k, ‖x k‖ ≤ max 0 Rx := fun k ↦
    (hRx (x k) (mem_range_self k)).trans (le_max_right 0 Rx)
  have hRJ_le : ∀ k, ‖resolvent A (c k) (x k)‖ ≤ max 0 RJ := fun k ↦
    (hRJ (resolvent A (c k) (x k)) (mem_range_self k)).trans (le_max_right 0 RJ)
  have hα0 : Tendsto (fun k ↦ α k • (u - resolvent A (c k) (x k))) atTop (𝓝 0) := by
    have hα_abs : Tendsto (fun k ↦ |α k|) atTop (𝓝 0) := by
      simpa only [abs_zero] using hα_lim.abs
    refine squeeze_zero_norm (a := fun k ↦ |α k| * (‖u‖ + max 0 RJ)) (fun k ↦ ?_)
      (by simpa only [zero_mul] using hα_abs.mul_const (‖u‖ + max 0 RJ))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (hRJ_le k)))
      (abs_nonneg _)
  have hαγ0 : Tendsto (fun k ↦ (α k + γ k - 1) • resolvent A (c k) (x k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |α k + γ k - 1|) atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero] using (hαγ_lim.sub_const 1).abs
    refine squeeze_zero_norm (a := fun k ↦ |α k + γ k - 1| * max 0 RJ) (fun k ↦ ?_)
      (by simpa only [zero_mul] using h1.mul_const (max 0 RJ))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hRJ_le k) (abs_nonneg _)
  have hβ0 : Tendsto (fun k ↦ β k • x k) atTop (𝓝 0) := by
    have hβ_lim : Tendsto (fun k ↦ |β k|) atTop (𝓝 0) := hβ_sum.tendsto_atTop_zero
    refine squeeze_zero_norm (a := fun k ↦ |β k| * max 0 Rx) (fun k ↦ ?_)
      (by simpa only [zero_mul] using hβ_lim.mul_const (max 0 Rx))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hRx_le k) (abs_nonneg _)
  have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
  have hstep1 : Tendsto (fun k ↦ x (k + 1) - resolvent A (c k) (x k)) atTop (𝓝 0) := by
    have hid : ∀ k, x (k + 1) - resolvent A (c k) (x k) =
        α k • (u - resolvent A (c k) (x k)) + (α k + γ k - 1) • resolvent A (c k) (x k) +
          β k • x k + δ k • e k := fun k ↦ by
      dsimp only [x]; rw [gppaIter_succ]; module
    simp_rw [hid]
    simpa only [add_zero] using ((hα0.add hαγ0).add hβ0).add hδe0
  let c_hat : ℝ := c 0 + ∑' i, |c (i + 1) - c i|
  have hc_hat : ∀ k, c k ≤ c_hat := bddAbove_of_summable_diff hc_var
  have hc_hat_nn : 0 ≤ c_hat := (hc 0).le.trans (hc_hat 0)
  let c_bar : ℝ := ⨅ k, c k
  have hc_bddB : BddBelow (range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
  have hc_bar_le : ∀ k, c_bar ≤ c k := fun k ↦ ciInf_le hc_bddB k
  let D_Jx : ℝ := max 0 RJ + max 0 Rx
  let D_uJ : ℝ := ‖u‖ + max 0 RJ
  have hD_Jx_nn : 0 ≤ D_Jx := by positivity
  have hD_uJ_nn : 0 ≤ D_uJ := by positivity
  let M : ℕ → ℝ := fun k ↦
    |c (k + 1) - c k| * D_Jx +
      c_hat * |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ +
      c_hat * ((|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖)
  have hM_nn : ∀ k, 0 ≤ M k := fun _ ↦ by dsimp only [M]; positivity
  have hM_sum : Summable M := by
    have hβ_sum1 : Summable fun k ↦ |β (k + 1)| := (summable_nat_add_iff 1).mpr hβ_sum
    have hδ_sum1 : Summable fun k ↦ ‖δ (k + 1) • e (k + 1)‖ :=
      (summable_nat_add_iff 1).mpr hδe_sum
    exact ((hc_var.mul_right D_Jx).add
      ((hαγ_var.mul_left c_hat).mul_right (max 0 RJ))).add
      ((((hβ_sum1.add hβ_sum).mul_right (max 0 Rx)).add hδ_sum1).add hδe_sum |>.mul_left c_hat)
  let t : ℕ → ℝ := fun k ↦ c k * ‖x (k + 1) - x k‖
  have ht_nn : ∀ k, 0 ≤ t k := fun k ↦ mul_nonneg (hc k).le (norm_nonneg _)
  have hrec : ∀ k, t (k + 1) ≤
      |γ (k + 1)| * t k + c_hat * |α (k + 1) - α k| * D_uJ + M k := fun k ↦ by
    have hck_pos : 0 < c k := hc k
    have hck1_pos : 0 < c (k + 1) := hc (k + 1)
    have hJ_pert : ‖resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k)‖ ≤
        (c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
          |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖ := by
      have hsc := resolvent_id_relation hA hck1_pos hck_pos (x (k + 1))
      set z := (c k / c (k + 1)) • x (k + 1) +
        (1 - c k / c (k + 1)) • resolvent A (c (k + 1)) (x (k + 1))
      have hlip : ‖resolvent A (c k) z - resolvent A (c k) (x k)‖ ≤ ‖z - x k‖ := by
        simpa [dist_eq_norm, NNReal.coe_one, one_mul] using
          (hA.isFirmlyNonexpansive_resolvent hck_pos).lipschitzWith_one.dist_le_mul z (x k)
      have hzx : z - x k = (c k / c (k + 1)) • (x (k + 1) - x k) +
          (1 - c k / c (k + 1)) • (resolvent A (c (k + 1)) (x (k + 1)) - x k) := by
        dsimp only [z]; module
      have htri : ‖z - x k‖ ≤ (c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
          |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖ := by
        rw [hzx]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_pos hck_pos hck1_pos).le,
          Real.norm_eq_abs]
      conv_lhs => rw [hsc]
      exact hlip.trans htri
    have hid : x (k + 2) - x (k + 1) =
        (α (k + 1) - α k) • (u - resolvent A (c k) (x k)) +
          γ (k + 1) • (resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k)) +
          ((α (k + 1) + γ (k + 1)) - (α k + γ k)) • resolvent A (c k) (x k) +
          (β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1) - δ k • e k) := by
      dsimp only [x]; rw [gppaIter_succ, gppaIter_succ]; module
    have hnorm_x : ‖x (k + 2) - x (k + 1)‖ ≤
        |α (k + 1) - α k| * D_uJ +
          |γ (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k)‖ +
          |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ +
          ((|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖) := by
      have h1 : ‖(α (k + 1) - α k) • (u - resolvent A (c k) (x k))‖ ≤
          |α (k + 1) - α k| * D_uJ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl (hRJ_le k)))
          (abs_nonneg _)
      have h2 : ‖γ (k + 1) • (resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k))‖ =
          |γ (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      have h3 : ‖((α (k + 1) + γ (k + 1)) - (α k + γ k)) • resolvent A (c k) (x k)‖ ≤
          |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hRJ_le k) (abs_nonneg _)
      have h4 : ‖β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1) - δ k • e k‖ ≤
          (|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖ := by
        have hb1 : ‖β (k + 1) • x (k + 1)‖ ≤ |β (k + 1)| * max 0 Rx := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hRx_le (k + 1)) (abs_nonneg _)
        have hb0 : ‖β k • x k‖ ≤ |β k| * max 0 Rx := by
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hRx_le k) (abs_nonneg _)
        calc ‖β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1) - δ k • e k‖
            ≤ ‖β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1)‖ +
                ‖δ k • e k‖ := norm_sub_le _ _
          _ ≤ (‖β (k + 1) • x (k + 1) - β k • x k‖ + ‖δ (k + 1) • e (k + 1)‖) +
                ‖δ k • e k‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ((‖β (k + 1) • x (k + 1)‖ + ‖β k • x k‖) + ‖δ (k + 1) • e (k + 1)‖) +
                ‖δ k • e k‖ := add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
          _ ≤ _ := by linarith
      rw [hid]
      have htri :
          ‖(α (k + 1) - α k) • (u - resolvent A (c k) (x k)) +
              γ (k + 1) • (resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k)) +
              ((α (k + 1) + γ (k + 1)) - (α k + γ k)) • resolvent A (c k) (x k) +
              (β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1) - δ k • e k)‖ ≤
            ‖(α (k + 1) - α k) • (u - resolvent A (c k) (x k))‖ +
              ‖γ (k + 1) • (resolvent A (c (k + 1)) (x (k + 1)) - resolvent A (c k) (x k))‖ +
              ‖((α (k + 1) + γ (k + 1)) - (α k + γ k)) • resolvent A (c k) (x k)‖ +
              ‖β (k + 1) • x (k + 1) - β k • x k + δ (k + 1) • e (k + 1) - δ k • e k‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith
    have hmul_c1 : c (k + 1) * ‖x (k + 2) - x (k + 1)‖ ≤
        c (k + 1) * (|α (k + 1) - α k| * D_uJ) +
          c (k + 1) * (|γ (k + 1)| *
            ((c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
              |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖)) +
          c (k + 1) * (|(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ) +
          c (k + 1) * ((|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ +
            ‖δ k • e k‖) := by
      have hJ_mul := mul_le_mul_of_nonneg_left hJ_pert (abs_nonneg (γ (k + 1)))
      have hsum_le : ‖x (k + 2) - x (k + 1)‖ ≤
          |α (k + 1) - α k| * D_uJ +
            |γ (k + 1)| * ((c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
              |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖) +
            |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ +
            ((|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ +
              ‖δ k • e k‖) := by linarith
      have hm := mul_le_mul_of_nonneg_left hsum_le hck1_pos.le
      linarith
    have h_diff_id : c (k + 1) * |1 - c k / c (k + 1)| = |c (k + 1) - c k| := by
      rw [← abs_of_pos hck1_pos, ← abs_mul, abs_of_pos hck1_pos]
      congr 1
      field_simp [hck1_pos.ne']
    have h_mid : c (k + 1) * (|γ (k + 1)| * ((c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
          |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖)) ≤
        |γ (k + 1)| * t k + |c (k + 1) - c k| * D_Jx := by
      have hid1 : c (k + 1) * (|γ (k + 1)| * ((c k / c (k + 1)) * ‖x (k + 1) - x k‖ +
            |1 - c k / c (k + 1)| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖)) =
          |γ (k + 1)| * (c k * ‖x (k + 1) - x k‖) +
            |γ (k + 1)| * ((c (k + 1) * |1 - c k / c (k + 1)|) *
              ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖) := by
        field_simp [hck1_pos.ne']
      rw [hid1, h_diff_id]
      have hJx_le : ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖ ≤ D_Jx :=
        (norm_sub_le _ _).trans (add_le_add (hRJ_le (k + 1)) (hRx_le k))
      have hγ_tail : |γ (k + 1)| * (|c (k + 1) - c k| *
            ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖) ≤
          |c (k + 1) - c k| * D_Jx := by
        calc |γ (k + 1)| * (|c (k + 1) - c k| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖)
            ≤ 1 * (|c (k + 1) - c k| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖) :=
              mul_le_mul_of_nonneg_right (hγ_le (k + 1)) (by positivity)
          _ = |c (k + 1) - c k| * ‖resolvent A (c (k + 1)) (x (k + 1)) - x k‖ := one_mul _
          _ ≤ |c (k + 1) - c k| * D_Jx := mul_le_mul_of_nonneg_left hJx_le (abs_nonneg _)
      dsimp only [t]
      linarith
    have hc1_le := hc_hat (k + 1)
    have h1 : c (k + 1) * (|α (k + 1) - α k| * D_uJ) ≤ c_hat * |α (k + 1) - α k| * D_uJ := by
      calc c (k + 1) * (|α (k + 1) - α k| * D_uJ)
          ≤ c_hat * (|α (k + 1) - α k| * D_uJ) := mul_le_mul_of_nonneg_right hc1_le (by positivity)
        _ = c_hat * |α (k + 1) - α k| * D_uJ := by ring
    have h3 : c (k + 1) * (|(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ) ≤
        c_hat * |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ := by
      calc c (k + 1) * (|(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ)
          ≤ c_hat * (|(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ) :=
            mul_le_mul_of_nonneg_right hc1_le (by positivity)
        _ = c_hat * |(α (k + 1) + γ (k + 1)) - (α k + γ k)| * max 0 RJ := by ring
    have h4 : c (k + 1) * ((|β (k + 1)| + |β k|) * max 0 Rx +
          ‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖) ≤
        c_hat * ((|β (k + 1)| + |β k|) * max 0 Rx + ‖δ (k + 1) • e (k + 1)‖ + ‖δ k • e k‖) :=
      mul_le_mul_of_nonneg_right hc1_le (by positivity)
    dsimp only [t, M]
    linarith
  have hdiv_shift : ¬ Summable fun k ↦ 1 - |γ (k + 1)| :=
    fun h ↦ hγ_div ((summable_nat_add_iff 1).mp h)
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    rcases hα_cond with hα_diff_sum | ⟨hγ_ne, hα_ratio⟩
    · have hr_sum : Summable fun k ↦ |c_hat * |α (k + 1) - α k| * D_uJ + M k| := by
        have hnn : ∀ k, 0 ≤ c_hat * |α (k + 1) - α k| * D_uJ + M k := fun k ↦ by
          have := hM_nn k; positivity
        simpa only [abs_of_nonneg (hnn _)] using
          ((hα_diff_sum.mul_left c_hat).mul_right D_uJ).add hM_sum
      refine seq_rec_tendsto_zero_of_le_one ht_nn (fun _ ↦ abs_nonneg _) (fun k ↦ hγ_le (k + 1))
        (fun _ ↦ le_rfl) (fun k ↦ by linarith [hγ_le (k + 1)]) hdiv_shift
        (isBoundedUnder_of ⟨0, fun _ ↦ le_rfl⟩) (limsup_const (0 : ℝ)).le hr_sum ?_
      intro k
      simpa only [zero_mul, add_zero] using (hrec k).trans (by
        rw [add_assoc])
    · let ω : ℕ → ℝ := fun k ↦ c_hat * (|α (k + 1) - α k| / (1 - |γ (k + 1)|)) * D_uJ
      have hω_lim : Tendsto ω atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using (hα_ratio.const_mul c_hat).mul_const D_uJ
      have hM_abs : Summable fun k ↦ |M k| := by
        simpa only [abs_of_nonneg (hM_nn _)] using hM_sum
      refine seq_rec_tendsto_zero_of_le_one ht_nn (fun _ ↦ abs_nonneg _) (fun k ↦ hγ_le (k + 1))
        (fun k ↦ sub_nonneg.mpr (hγ_le (k + 1))) (fun _ ↦ by ring_nf; exact le_rfl) hdiv_shift
        hω_lim.isBoundedUnder_le hω_lim.limsup_eq.le hM_abs fun k ↦ ?_
      have h1m_pos : 0 < 1 - |γ (k + 1)| :=
        sub_pos.mpr (lt_of_le_of_ne (hγ_le (k + 1)) (hγ_ne (k + 1)))
      have hmul : (1 - |γ (k + 1)|) * ω k = c_hat * |α (k + 1) - α k| * D_uJ := by
        dsimp only [ω]
        field_simp [h1m_pos.ne']
      linarith [hrec k]
  have hx_diff0 : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa only [zero_mul] using ht_lim.mul_const c_bar⁻¹))
    calc ‖x (k + 1) - x k‖ = (c k * ‖x (k + 1) - x k‖) * (c k)⁻¹ := by
          field_simp [(hc k).ne']
      _ ≤ t k * c_bar⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hc_inf (hc_bar_le k)) (ht_nn k)
  exact (by simpa only [sub_sub_sub_cancel_left, sub_zero] using hstep1.sub hx_diff0 :
    Tendsto (fun k ↦ x k - resolvent A (c k) (x k)) atTop (𝓝 0))

/-- Weak cluster point nonemptiness and `Ω ⊆ zer A` under step-difference variation bounds
(``, part 2). -/
theorem nonempty_weakSeqClusterPts_and_subset_zeroSet_of_step_var {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hα_cond : (Summable fun k ↦ |α (k + 1) - α k|) ∨
      ((∀ k, |γ k| ≠ 1) ∧
        Tendsto (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) atTop (𝓝 0)))
    (hγ_le : ∀ k, |γ k| ≤ 1)
    (hαγ_lim : Tendsto (fun k ↦ α k + γ k) atTop (𝓝 1))
    (hγ_div : ¬ Summable fun k ↦ 1 - |γ k|)
    (hαγ_var : Summable fun k ↦ |(α (k + 1) + γ (k + 1)) - (α k + γ k)|)
    (hα_lim : Tendsto α atTop (𝓝 0))
    (hβ_sum : Summable fun k ↦ |β k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖) :
    let x := gppaIter u A c α β γ δ e x₀
    (weakSeqClusterPts x).Nonempty ∧ weakSeqClusterPts x ⊆ zeroSet A :=
  ⟨nonempty_weakSeqClusterPts_of_isBounded hx_bdd,
    weakSeqClusterPts_subset_zeroSet hA hc (Or.inl ⟨hc_inf,
      tendsto_gppaIter_sub_resolvent_zero_of_step_var hA hzer hc hc_inf hc_var
        u α β γ δ e x₀ hx_bdd hα_cond hγ_le hαγ_lim hγ_div hαγ_var hα_lim hβ_sum hδe_sum⟩)⟩

end AsymptoticRegularityVariation

end Papers.arxiv_2110_07015
