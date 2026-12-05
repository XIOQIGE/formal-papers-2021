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

import Papers.arxiv_2110_07015.BallTruncation

/-!
# Equivalence of Boundedness of GPPA Iterates and `zer A ≠ ∅`

Formalization of `Theorem:ZerBounded` and `theorem:ZerBoundedIFF` in Section 3 (*Equivalence of
boundedness and non-emptiness of sets of zeroes*) of Hui Ouyang, *Weak and Strong Convergence of
Generalized Proximal Point Algorithms with Relaxed Parameters* (`arXiv:2110.07015`):

- `zeroSet_nonempty_iff_isBounded_gppaIter` (``);
- `isBounded_gppaIter_of_relaxed` (``(1));
- `zeroSet_nonempty_iff_isBounded_gppaIter_of_relaxed` (``(2)).
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section BoundednessEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma bddAbove_of_summable_nonneg {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hf : Summable f) : BddAbove (range f) := by
  refine ⟨∑' i, f i, ?_⟩
  rintro _ ⟨k, rfl⟩
  simpa only [sum_singleton] using hf.sum_le_tsum {k} fun i _ ↦ hf_nn i

private lemma bddAbove_abs_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    BddAbove (range fun k ↦ |f k|) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hf.cauchySeq.isBounded_range
  refine ⟨R, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hk := hR (f k) (mem_range_self k)
  rwa [Real.norm_eq_abs] at hk

private lemma zeroSet_nonempty_of_opAdd_closedBall {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hx_bdd : IsBounded (range (gppaIter u A c α β γ δ e x₀)))
    (hJ_bdd : IsBounded (range fun k ↦ resolvent A (c k) (gppaIter u A c α β γ δ e x₀ k)))
    (hsub : ∀ {B : H → Set H}, IsMaximalMonotone B → (zeroSet B).Nonempty →
      let y := gppaIter u B c α β γ δ e x₀
      IsBounded (range y) → (weakSeqClusterPts y).Nonempty ∧ weakSeqClusterPts y ⊆ zeroSet B) :
    (zeroSet A).Nonempty := by
  let x := gppaIter u A c α β γ δ e x₀
  obtain ⟨r, _, htilde, hzer_tilde, hΩ_sub, hJ_eq⟩ :=
    exists_opAdd_closedBall_prop hA hc hx_bdd hJ_bdd
  let tildeA : H → Set H :=
    opAdd A (TauCeti.subdifferential (innerₗ H) (indicatorEReal (closedBall (0 : H) r)))
  change IsMaximalMonotone tildeA at htilde
  change (zeroSet tildeA).Nonempty at hzer_tilde
  change (weakSeqClusterPts x ∩ zeroSet tildeA) ⊆ zeroSet A at hΩ_sub
  change ∀ k, resolvent A (c k) (x k) = resolvent tildeA (c k) (x k) at hJ_eq
  have hx_tilde : x = gppaIter u tildeA c α β γ δ e x₀ :=
    funext fun k ↦ gppaIter_congr_resolvent u c α β γ δ e x₀ (fun j ↦ hJ_eq j) k
  have hx_tilde_bdd : IsBounded (range (gppaIter u tildeA c α β γ δ e x₀)) := by
    rwa [← hx_tilde]
  obtain ⟨⟨z, hz_cl⟩, hz_sub⟩ := hsub htilde hzer_tilde hx_tilde_bdd
  have hz_tilde : z ∈ zeroSet tildeA := hz_sub hz_cl
  rw [← hx_tilde] at hz_cl
  exact ⟨z, hΩ_sub ⟨hz_cl, hz_tilde⟩⟩

/-- Equivalence of `zer A ≠ ∅` and boundedness of `(x_k)` (``).
The hypotheses `∀ k, 0 ≤ γ k * (β k + γ k)` and `∀ k, 0 ≤ γ k * (2 * β k + γ k)` encode
`inf_k γ_k (β_k + γ_k) ≥ 0` and `inf_k γ_k (2 β_k + γ_k) ≥ 0` without relying on Lean's `⨅`
default value `0`. -/
theorem zeroSet_nonempty_iff_isBounded_gppaIter {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hcase :
      (Tendsto γ atTop (𝓝 1) ∧ (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      ((∀ k, 0 ≤ γ k * (β k + γ k)) ∧
        0 < liminf (fun k ↦ γ k * (2 * β k + γ k)) atTop ∧
        (0 < ⨅ k, c k ∨ Tendsto c atTop atTop) ∧
        0 < liminf (fun k ↦ |γ k|) atTop ∧
        BddAbove (range fun k ↦ |β k|)) ∨
      ((∀ k, 0 ≤ γ k * (β k + γ k)) ∧
        (∀ k, 0 ≤ γ k * (2 * β k + γ k)) ∧
        (∀ k, |β k + γ k| * |γ k| ≤ max (1 - |β k|) (2 - 2 * |β k + γ k / 2|)) ∧
        ¬ Summable (fun k ↦ γ k * (2 * β k + γ k)) ∧
        0 < ⨅ k, c k ∧
        Summable (fun k ↦ |c (k + 1) - c k|) ∧
        0 < liminf (fun k ↦ |γ k|) atTop ∧
        BddAbove (range fun k ↦ |β k|))) :
    (zeroSet A).Nonempty ↔ IsBounded (range (gppaIter u A c α β γ δ e x₀)) := by
  constructor
  · intro hzer
    exact isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  · intro hx_bdd
    rcases hcase with ⟨hγ, hc_cond⟩ | ⟨hγβ, hli, hc_cond, hγ_li, hβ_bdd⟩ |
        ⟨hγβ, h2βγ, hmax, hdiv, hc_inf, hc_var, hγ_li, hβ_bdd⟩
    · obtain ⟨⟨z, hz_cl⟩, hz_sub⟩ :=
        nonempty_weakSeqClusterPts_and_subset_zeroSet_of_summable hA hc hc_cond
          u α β γ δ e x₀ hx_bdd hρ hα_sum hφ_sum hδe_sum hγ
      exact ⟨z, hz_sub hz_cl⟩
    · have hα_bdd := bddAbove_of_summable_nonneg (fun _ ↦ abs_nonneg _) hα_sum
      have hδe_bdd := bddAbove_of_summable_nonneg (fun _ ↦ norm_nonneg _) hδe_sum
      have hγ_li_ereal : (0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop := by
        have hpos : 0 < liminf (fun k ↦ |γ k|) atTop / 2 := half_pos hγ_li
        have hev : ∀ᶠ k in atTop, liminf (fun k ↦ |γ k|) atTop / 2 < |γ k| :=
          eventually_lt_of_lt_liminf (half_lt_self hγ_li)
            (isBoundedUnder_of ⟨0, fun _ ↦ abs_nonneg _⟩)
        exact (EReal.coe_pos.mpr hpos).trans_le (le_liminf_of_le (by isBoundedDefault)
          (hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le))
      have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
        (Or.inr ⟨hγ_li_ereal, hα_bdd, hβ_bdd, hδe_bdd⟩)
      exact zeroSet_nonempty_of_opAdd_closedBall hA hc u α β γ δ e x₀ hx_bdd hJ_bdd
        fun hB hB_zer _ ↦
          nonempty_weakSeqClusterPts_and_subset_zeroSet_of_liminf_pos hB hB_zer hc hc_cond
            u α β γ δ e x₀ hρ hγβ hα_sum hφ_sum hδe_sum hli
    · have hα_bdd := bddAbove_of_summable_nonneg (fun _ ↦ abs_nonneg _) hα_sum
      have hδe_bdd := bddAbove_of_summable_nonneg (fun _ ↦ norm_nonneg _) hδe_sum
      have hγ_li_ereal : (0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop := by
        have hpos : 0 < liminf (fun k ↦ |γ k|) atTop / 2 := half_pos hγ_li
        have hev : ∀ᶠ k in atTop, liminf (fun k ↦ |γ k|) atTop / 2 < |γ k| :=
          eventually_lt_of_lt_liminf (half_lt_self hγ_li)
            (isBoundedUnder_of ⟨0, fun _ ↦ abs_nonneg _⟩)
        exact (EReal.coe_pos.mpr hpos).trans_le (le_liminf_of_le (by isBoundedDefault)
          (hev.mono fun _ hk ↦ EReal.coe_le_coe_iff.mpr hk.le))
      have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
        (Or.inr ⟨hγ_li_ereal, hα_bdd, hβ_bdd, hδe_bdd⟩)
      exact zeroSet_nonempty_of_opAdd_closedBall hA hc u α β γ δ e x₀ hx_bdd hJ_bdd
        fun hB hB_zer _ ↦
          nonempty_weakSeqClusterPts_and_subset_zeroSet_of_var hB hB_zer hc hc_inf hc_var
            u α β γ δ e x₀ hρ hγβ h2βγ hmax hα_sum hφ_sum hdiv hδe_sum

/-- Boundedness of `(x_k)` under any of the five coefficient regimes (I)–(V) of
``(1) when `zer A ≠ ∅`. -/
theorem isBounded_gppaIter_of_relaxed {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hI_V :
      (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k + γ k / 2| + |γ k / 2|) ∧
        limsup (fun k ↦ |β k + γ k / 2| + |γ k / 2|) atTop < 1 ∧
        BddAbove (range fun k ↦ |α k|) ∧
        BddAbove (range fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1) ∧
        ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∨ Summable fun k ↦ |α k|) ∧
        (((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1) ∧ BddAbove (range fun k ↦ ‖e k‖)) ∨
          Summable fun k ↦ ‖δ k • e k‖) ∧
        ((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |1 - β k - γ k| ≤ 1) ∨
          Summable fun k ↦ |1 - β k - γ k|)) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      (BddAbove (range fun k ↦ ‖e k‖) ∧
        Summable (fun k ↦ |α k|) ∧
        Summable (fun k ↦ |1 - β k - γ k - δ k|) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1)) ∨
      ((∀ k, α k ∈ Ioc (0 : ℝ) 1) ∧
        (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0))) :
    IsBounded (range (gppaIter u A c α β γ δ e x₀)) := by
  rcases hI_V with hI | hII | hIII | ⟨he_bdd, hα_sum, hψ_sum, hρδ⟩ | ⟨hα_mem, hαρ, hδe, hφ⟩
  · exact isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀ (Or.inl hI)
  · exact isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀ (Or.inr (Or.inl hII))
  · exact isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀ (Or.inr (Or.inr (Or.inl hIII)))
  · exact isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inr (Or.inr ⟨hρδ, he_bdd, hψ_sum, hα_sum⟩)))
  · exact isBounded_range_gppaIter_of_pos hA hzer hc u α β γ δ e x₀ hα_mem hαρ hδe hφ

/-- Equivalence of `zer A ≠ ∅` and boundedness of `(x_k)` under relaxed conditions
``(2). -/
theorem zeroSet_nonempty_iff_isBounded_gppaIter_of_relaxed {A : H → Set H}
    (hA : IsMaximalMonotone A) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hI_V :
      (IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k + γ k / 2| + |γ k / 2|) ∧
        limsup (fun k ↦ |β k + γ k / 2| + |γ k / 2|) atTop < 1 ∧
        BddAbove (range fun k ↦ |α k|) ∧
        BddAbove (range fun k ↦ ‖δ k • e k‖)) ∨
      ((∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1) ∧
        ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∨ Summable fun k ↦ |α k|) ∧
        (((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1) ∧ BddAbove (range fun k ↦ ‖e k‖)) ∨
          Summable fun k ↦ ‖δ k • e k‖) ∧
        ((∀ k, (|β k + γ k / 2| + |γ k / 2|) + |1 - β k - γ k| ≤ 1) ∨
          Summable fun k ↦ |1 - β k - γ k|)) ∨
      ((∀ k, |α k| + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Summable (fun k ↦ |1 - α k - β k - γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖)) ∨
      (BddAbove (range fun k ↦ ‖e k‖) ∧
        Summable (fun k ↦ |α k|) ∧
        Summable (fun k ↦ |1 - β k - γ k - δ k|) ∧
        (∀ k, (|β k + γ k / 2| + |γ k / 2|) + |δ k| ≤ 1)) ∨
      ((∀ k, α k ∈ Ioc (0 : ℝ) 1) ∧
        (∀ k, α k + (|β k + γ k / 2| + |γ k / 2|) ≤ 1) ∧
        Tendsto (fun k ↦ (α k)⁻¹ • (δ k • e k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ (1 - α k - β k - γ k) / α k) atTop (𝓝 0)))
    (hadd :
      (Tendsto c atTop atTop ∧ Tendsto α atTop (𝓝 0) ∧ Tendsto β atTop (𝓝 0) ∧
        Tendsto γ atTop (𝓝 1) ∧ Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0)) ∨
      ((∀ k, β k + γ k ≤ 1) ∧ Tendsto α atTop (𝓝 0) ∧
        limsup (fun k ↦ |β k|) atTop < 1 ∧
        Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0) ∧
        0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop ∧
        limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1 ∧
        Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0) ∧
        (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      (((Summable fun k ↦ |α (k + 1) - α k|) ∨
          ((∀ k, |γ k| ≠ 1) ∧
            Tendsto (fun k ↦ |α (k + 1) - α k| / (1 - |γ (k + 1)|)) atTop (𝓝 0))) ∧
        (∀ k, |γ k| ≤ 1) ∧ Tendsto α atTop (𝓝 0) ∧
        Tendsto (fun k ↦ α k + γ k) atTop (𝓝 1) ∧
        Summable (fun k ↦ |(α (k + 1) + γ (k + 1)) - (α k + γ k)|) ∧
        Summable (fun k ↦ |β k|) ∧
        ¬ Summable (fun k ↦ 1 - |γ k|) ∧
        Summable (fun k ↦ ‖δ k • e k‖) ∧
        0 < ⨅ k, c k ∧
        Summable (fun k ↦ |c (k + 1) - c k|))) :
    (zeroSet A).Nonempty ↔ IsBounded (range (gppaIter u A c α β γ δ e x₀)) := by
  refine ⟨fun hzer ↦ isBounded_gppaIter_of_relaxed hA hzer hc u α β γ δ e x₀ hI_V, fun hx_bdd ↦ ?_⟩
  rcases hadd with ⟨hc_top, hα, hβ, hγ, hδe⟩ |
      ⟨hβγ, hα, hβ_ls, hψ, hη_li, hη_ls, hδe, hc_ratio, hc_cond⟩ |
      ⟨hα_cond, hγ_le, hα_lim, hαγ_lim, hαγ_var, hβ_sum, hγ_div, hδe_sum, hc_inf, hc_var⟩
  · obtain ⟨⟨z, hz_cl⟩, hz_sub⟩ :=
      nonempty_weakSeqClusterPts_and_subset_zeroSet_of_tendsto hA hc hc_top
        u α β γ δ e x₀ hx_bdd hα hβ hγ hδe
    exact ⟨z, hz_sub hz_cl⟩
  · have hρ_bddU : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k + γ k / 2| + |γ k / 2|) := by
      rcases hI_V with ⟨hbd, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1⟩ | ⟨hα_mem, h1, _⟩
      · exact hbd
      · exact isBoundedUnder_of ⟨1, h1⟩
      · exact isBoundedUnder_of ⟨1, fun k ↦ by linarith [h1 k, abs_nonneg (α k)]⟩
      · exact isBoundedUnder_of ⟨1, fun k ↦ by linarith [h1 k, abs_nonneg (δ k)]⟩
      · exact isBoundedUnder_of ⟨1, fun k ↦ by linarith [h1 k, (hα_mem k).1]⟩
    obtain ⟨R, hR⟩ := hρ_bddU
    rw [eventually_map] at hR
    have hβ_bdd : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ |β k|) :=
      ⟨R, eventually_map.mpr (hR.mono fun k hk ↦ by
        calc |β k| = |(β k + γ k / 2) - γ k / 2| := by ring_nf
          _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_sub _ _
          _ ≤ R := hk)⟩
    have hη_bdL : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ 1 - β k - γ k / 2) :=
      ⟨1 - R, eventually_map.mpr (hR.mono fun k hk ↦ by
        have h1 : β k + γ k / 2 ≤ R :=
          (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hk)
        linarith)⟩
    have hη_bdU : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ 1 - β k - γ k / 2) :=
      ⟨1 + R, eventually_map.mpr (hR.mono fun k hk ↦ by
        have h1 : -(β k + γ k / 2) ≤ R :=
          (neg_le_abs _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hk)
        linarith)⟩
    obtain ⟨⟨z, hz_cl⟩, hz_sub⟩ :=
      nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup hA hc hc_cond
        u α β γ δ e x₀ hx_bdd hβγ hα hβ_bdd hβ_ls hψ hη_bdL hη_bdU hη_li hη_ls hδe hc_ratio
    exact ⟨z, hz_sub hz_cl⟩
  · have hγ_lim : Tendsto γ atTop (𝓝 1) := by
      simpa only [sub_zero, add_sub_cancel_left] using hαγ_lim.sub hα_lim
    have hγ_li : (0 : EReal) < liminf (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop := by
      have hlim : Tendsto (fun k ↦ ((|γ k| : ℝ) : EReal)) atTop (𝓝 ((1 : ℝ) : EReal)) := by
        refine EReal.tendsto_coe.mpr ?_
        simpa only [abs_one] using hγ_lim.abs
      rw [hlim.liminf_eq]
      exact EReal.coe_pos.mpr zero_lt_one
    have hα_bdd := bddAbove_abs_of_tendsto_zero hα_lim
    have hβ_bdd := bddAbove_of_summable_nonneg (fun _ ↦ abs_nonneg _) hβ_sum
    have hδe_bdd := bddAbove_of_summable_nonneg (fun _ ↦ norm_nonneg _) hδe_sum
    have hJ_bdd := isBounded_resolvent_gppaIter hA hc u α β γ δ e x₀ hx_bdd
      (Or.inr ⟨hγ_li, hα_bdd, hβ_bdd, hδe_bdd⟩)
    exact zeroSet_nonempty_of_opAdd_closedBall hA hc u α β γ δ e x₀ hx_bdd hJ_bdd
      fun hB hB_zer hy_bdd ↦
        nonempty_weakSeqClusterPts_and_subset_zeroSet_of_step_var hB hB_zer hc hc_inf hc_var
          u α β γ δ e x₀ hy_bdd hα_cond hγ_le hαγ_lim hγ_div hαγ_var hα_lim hβ_sum hδe_sum

end BoundednessEquiv

end Papers.arxiv_2110_07015
