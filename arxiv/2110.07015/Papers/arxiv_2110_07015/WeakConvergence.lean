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
# Weak Convergence of Generalized Proximal Point Algorithms

Formalization of `theorem:WeakConverg` and `remark:WeakConvergence` in Section 4 (*Convergence of
generalized proximal point algorithms*, subsection *Weak convergence*) of Hui Ouyang, *Weak and
Strong Convergence of Generalized Proximal Point Algorithms with Relaxed Parameters*
(`arXiv:2110.07015`):

- `tendsto_toWeakSpace_gppaIter` (``(1)–(4));
- `tendsto_toWeakSpace_gppaIter_rockafellar`, `tendsto_toWeakSpace_gppaIter_xu2002`,
  `tendsto_toWeakSpace_gppaIter_yaonoor2008`, `tendsto_toWeakSpace_gppaIter_ecksteinBertsekas1992`,
  and `tendsto_toWeakSpace_gppaIter_marinoXu2004` (``(1)–(5)).
-/

@[expose] public section

open Bornology Filter Finset Metric MonotoneOperator Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2110_07015

section WeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_tendsto_norm_sub_of_summable {A : H → Set H} (hA : IsMaximalMonotone A)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    {p : H} (hp : p ∈ zeroSet A) :
    ∃ q : ℝ, Tendsto (fun k ↦ ‖gppaIter u A c α β γ δ e x₀ k - p‖) atTop (𝓝 q) := by
  let x := gppaIter u A c α β γ δ e x₀
  let b : ℕ → ℝ := fun k ↦ |α k| * ‖u‖ + ‖δ k • e k‖ + |1 - β k - γ k| * ‖p‖
  have hb_nn : ∀ k, 0 ≤ b k := fun _ ↦ by positivity
  have hb_sum : Summable b :=
    ((hα_sum.mul_right ‖u‖).add hδe_sum).add (hφ_sum.mul_right ‖p‖)
  have hrec : ∀ k, ‖x (k + 1) - p‖ ≤ ‖x k - p‖ + b k := fun k ↦ by
    have hnorm := norm_gppaIter_succ_sub_le hA hc u α β γ δ e x₀ hp k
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
  obtain ⟨_, hlim⟩ := tendsto_liminf_of_le_add_summable (a := fun k ↦ ‖x k - p‖)
    (fun _ ↦ norm_nonneg _) hb_nn hb_sum hrec
  exact ⟨liminf (fun k ↦ ‖x k - p‖) atTop, hlim⟩

/-- Weak convergence of GPPA iterates (``(1)–(4)): if `zer A ≠ ∅`,
`|β_k + γ_k / 2| + |γ_k / 2| ≤ 1`, `∑ |α_k| < ∞`, `∑ |1 - β_k - γ_k| < ∞`, `∑ ‖δ_k e_k‖ < ∞`,
and any of the four regularity regimes (1)–(4) holds, then `(x_k)` converges weakly to a point
in `zer A`. Note: `∀ k, 0 ≤ γ k * (β k + γ k)` and `∀ k, 0 ≤ γ k * (2 * β k + γ k)` encode
`inf_k ≥ 0` uniformly without depending on `⨅`'s default value `0`. -/
theorem tendsto_toWeakSpace_gppaIter {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (u : H) (α β γ δ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hρ : ∀ k, |β k + γ k / 2| + |γ k / 2| ≤ 1)
    (hα_sum : Summable fun k ↦ |α k|)
    (hφ_sum : Summable fun k ↦ |1 - β k - γ k|)
    (hδe_sum : Summable fun k ↦ ‖δ k • e k‖)
    (hcase :
      (Tendsto γ atTop (𝓝 1) ∧ (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      (limsup (fun k ↦ |β k|) atTop < 1 ∧
        0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop ∧
        limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1 ∧
        Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0) ∧
        (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      ((∀ k, 0 ≤ γ k * (β k + γ k)) ∧
        0 < liminf (fun k ↦ γ k * (2 * β k + γ k)) atTop ∧
        (0 < ⨅ k, c k ∨ Tendsto c atTop atTop)) ∨
      ((∀ k, 0 ≤ γ k * (β k + γ k)) ∧
        (∀ k, 0 ≤ γ k * (2 * β k + γ k)) ∧
        ¬ Summable (fun k ↦ γ k * (2 * β k + γ k)) ∧
        (∀ k, |β k + γ k| * |γ k| ≤ max (1 - |β k|) (2 - 2 * |β k + γ k / 2|)) ∧
        0 < ⨅ k, c k ∧
        Summable (fun k ↦ |c (k + 1) - c k|))) :
    let x := gppaIter u A c α β γ δ e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  intro x
  have hx_bdd : IsBounded (range x) :=
    isBounded_range_gppaIter hA hzer hc u α β γ δ e x₀
      (Or.inr (Or.inl ⟨hρ, Or.inr hα_sum, Or.inr hδe_sum, Or.inr hφ_sum⟩))
  have hlim : ∀ p ∈ zeroSet A, ∃ q : ℝ, Tendsto (fun k ↦ ‖x k - p‖) atTop (𝓝 q) :=
    fun p hp ↦ exists_tendsto_norm_sub_of_summable hA hc u α β γ δ e x₀ hρ
      hα_sum hφ_sum hδe_sum hp
  have hΩ_sub : weakSeqClusterPts x ⊆ zeroSet A := by
    rcases hcase with ⟨hγ, hc_cond⟩ |
        ⟨hβ_ls, hη_li, hη_ls, hc_ratio, hc_cond⟩ |
        ⟨hγβ, hli, hc_cond⟩ | ⟨hγβ, h2βγ, hdiv, hmax, hc_inf, hc_var⟩
    · exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_summable hA hc hc_cond
        u α β γ δ e x₀ hx_bdd hρ hα_sum hφ_sum hδe_sum hγ).2
    · have hβγ : ∀ k, β k + γ k ≤ 1 := fun k ↦ by
        have htri : |β k + γ k| ≤ 1 := by
          calc |β k + γ k| = |(β k + γ k / 2) + γ k / 2| := by ring_nf
            _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_add_le _ _
            _ ≤ 1 := hρ k
        exact (le_abs_self _).trans htri
      have hβ_bdd : IsBoundedUnder (· ≤ ·) atTop fun k ↦ |β k| :=
        isBoundedUnder_of ⟨1, fun k ↦ by
          calc |β k| = |(β k + γ k / 2) - γ k / 2| := by ring_nf
            _ ≤ |β k + γ k / 2| + |γ k / 2| := abs_sub _ _
            _ ≤ 1 := hρ k⟩
      have hη_bdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ 1 - β k - γ k / 2 :=
        isBoundedUnder_of ⟨0, fun k ↦ by
          have h1 : β k + γ k / 2 ≤ 1 :=
            (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hρ k))
          linarith⟩
      have hη_bdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ 1 - β k - γ k / 2 :=
        isBoundedUnder_of ⟨2, fun k ↦ by
          have h1 : -(β k + γ k / 2) ≤ 1 :=
            (neg_le_abs _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hρ k))
          linarith⟩
      have hα0 : Tendsto α atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa only [Real.norm_eq_abs] using hα_sum.tendsto_atTop_zero)
      have hφ0 : Tendsto (fun k ↦ 1 - β k - γ k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (by simpa only [Real.norm_eq_abs] using hφ_sum.tendsto_atTop_zero)
      have hψ0 : Tendsto (fun k ↦ 1 - α k - β k - γ k) atTop (𝓝 0) := by
        have hid : (fun k ↦ 1 - α k - β k - γ k) = fun k ↦ (1 - β k - γ k) - α k :=
          funext fun k ↦ by ring
        rw [hid]
        simpa only [sub_zero] using hφ0.sub hα0
      have hδe0 : Tendsto (fun k ↦ δ k • e k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hδe_sum.tendsto_atTop_zero
      exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_limsup hA hc hc_cond
        u α β γ δ e x₀ hx_bdd hβγ hα0 hβ_bdd hβ_ls hψ0 hη_bdL hη_bdU hη_li hη_ls
        hδe0 hc_ratio).2
    · exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_liminf_pos hA hzer hc hc_cond
        u α β γ δ e x₀ hρ hγβ hα_sum hφ_sum hδe_sum hli).2
    · exact (nonempty_weakSeqClusterPts_and_subset_zeroSet_of_var hA hzer hc hc_inf hc_var
        u α β γ δ e x₀ hρ hγβ h2βγ hmax hα_sum hφ_sum hdiv hδe_sum).2
  exact tendsto_toWeakSpace_of_weakSeqClusterPts_subset hzer hΩ_sub hlim

/-- Rockafellar's classical proximal point algorithm (``(1),
Rockafellar 1976 Theorem 1): `α_k = β_k = 0`, `γ_k = δ_k = 1`, `inf c_k > 0`, `∑ ‖e_k‖ < ∞`. -/
theorem tendsto_toWeakSpace_gppaIter_rockafellar {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (u : H) (e : ℕ → H) (x₀ : H) (he_sum : Summable fun k ↦ ‖e k‖) :
    let x := gppaIter u A c 0 0 1 1 e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) :=
  tendsto_toWeakSpace_gppaIter hA hzer hc u 0 0 1 1 e x₀
    (fun _ ↦ by norm_num)
    (by simpa only [Pi.zero_apply, abs_zero] using summable_zero)
    (by simpa only [Pi.zero_apply, Pi.one_apply, sub_zero, sub_self, abs_zero] using summable_zero)
    (by simpa only [Pi.one_apply, one_smul] using he_sum)
    (Or.inl ⟨tendsto_const_nhds, Or.inl hc_inf⟩)

/-- Xu's relaxed proximal point algorithm (``(2), Xu 2002
Theorem 5.2): `α_k = 0`, `β_k ∈ [0, 1 - d]` (`0 < d < 1`), `β_k → 0`, `γ_k = δ_k = 1 - β_k`,
`c_k → ∞`, `∑ ‖e_k‖ < ∞`. -/
theorem tendsto_toWeakSpace_gppaIter_xu2002 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_top : Tendsto c atTop atTop)
    (u : H) (β : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hd : ∃ d ∈ Ioo (0 : ℝ) 1, ∀ k, β k ∈ Icc 0 (1 - d))
    (hβ0 : Tendsto β atTop (𝓝 0)) (he_sum : Summable fun k ↦ ‖e k‖) :
    let x := gppaIter u A c 0 β (fun k ↦ 1 - β k) (fun k ↦ 1 - β k) e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨d, hd_mem, hβ_mem⟩ := hd
  have hβ_le1 : ∀ k, 0 ≤ β k ∧ β k ≤ 1 := fun k ↦
    ⟨(hβ_mem k).1, (hβ_mem k).2.trans (by linarith [hd_mem.1])⟩
  refine tendsto_toWeakSpace_gppaIter hA hzer hc u 0 β (fun k ↦ 1 - β k) (fun k ↦ 1 - β k) e x₀
    (fun k ↦ ?_)
    (by simpa only [Pi.zero_apply, abs_zero] using summable_zero)
    (by simpa only [sub_sub_cancel_left, abs_zero, sub_self] using summable_zero) ?_ ?_
  · have h1 : 0 ≤ β k + (1 - β k) / 2 := by linarith [(hβ_le1 k).1, (hβ_le1 k).2]
    have h2 : 0 ≤ (1 - β k) / 2 := by linarith [(hβ_le1 k).2]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) he_sum
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hβ_le1 k).2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hβ_le1 k).1])
  · exact Or.inl ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hβ0, Or.inr hc_top⟩

/-- Yao–Noor weak convergence (``(3), Yao–Noor 2008 Theorem 3.2):
`α_k = 0`, `β_k ∈ [0, 1]`, `γ_k = 1 - β_k`, `δ_k = 1`, `0 < liminf γ_k ≤ limsup γ_k < 2`,
`inf c_k > 0`, `c_{k+1} - c_k → 0`, `∑ ‖e_k‖ < ∞`. -/
theorem tendsto_toWeakSpace_gppaIter_yaonoor2008 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (hc_diff : Tendsto (fun k ↦ c (k + 1) - c k) atTop (𝓝 0))
    (u : H) (β : ℕ → ℝ) (e : ℕ → H) (x₀ : H) (hβ : ∀ k, β k ∈ Icc (0 : ℝ) 1)
    (hγ_li : 0 < liminf (fun k ↦ 1 - β k) atTop)
    (hγ_ls : limsup (fun k ↦ 1 - β k) atTop < 2)
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let x := gppaIter u A c 0 β (fun k ↦ 1 - β k) 1 e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  let γ : ℕ → ℝ := fun k ↦ 1 - β k
  have hγ_bddL : IsBoundedUnder (· ≥ ·) atTop γ :=
    isBoundedUnder_of ⟨0, fun k ↦ sub_nonneg.mpr (hβ k).2⟩
  have hγ_bddU : IsBoundedUnder (· ≤ ·) atTop γ :=
    isBoundedUnder_of ⟨1, fun k ↦ by dsimp only [γ]; linarith [(hβ k).1]⟩
  have hβ_ls : limsup (fun k ↦ |β k|) atTop < 1 := by
    let a₀ : ℝ := liminf γ atTop / 2
    have ha₀_pos : 0 < a₀ := half_pos hγ_li
    have hev : ∀ᶠ k in atTop, |β k| ≤ 1 - a₀ :=
      (eventually_lt_of_lt_liminf (half_lt_self hγ_li) hγ_bddL).mono fun k hk ↦ by
        rw [abs_of_nonneg (hβ k).1]
        dsimp only [γ, a₀] at hk ⊢
        linarith
    have hbdL : IsBoundedUnder (· ≥ ·) atTop fun k ↦ |β k| :=
      isBoundedUnder_of ⟨0, fun k ↦ abs_nonneg _⟩
    exact (limsup_le_of_le hbdL.isCoboundedUnder_le hev).trans_lt (sub_lt_self 1 ha₀_pos)
  have hη_eq : (fun k ↦ 1 - β k - γ k / 2) = fun k ↦ (1 / 2 : ℝ) * γ k :=
    funext fun k ↦ by dsimp only [γ]; ring
  have hη_bdL : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ 1 - β k - γ k / 2) := by
    rw [hη_eq]
    exact isBoundedUnder_of ⟨0, fun k ↦ mul_nonneg (by norm_num) (sub_nonneg.mpr (hβ k).2)⟩
  have hη_bdU : IsBoundedUnder (· ≤ ·) atTop (fun k ↦ 1 - β k - γ k / 2) := by
    rw [hη_eq]
    exact isBoundedUnder_of ⟨1 / 2, fun k ↦ by dsimp only [γ]; linarith [(hβ k).1]⟩
  have hη_li : 0 < liminf (fun k ↦ 1 - β k - γ k / 2) atTop := by
    have hev : ∀ᶠ k in atTop, (liminf γ atTop) / 4 ≤ 1 - β k - γ k / 2 :=
      (eventually_lt_of_lt_liminf (half_lt_self hγ_li) hγ_bddL).mono fun k hk ↦ by
        dsimp only [γ] at hk ⊢
        linarith
    exact (by positivity : (0 : ℝ) < liminf γ atTop / 4).trans_le
      (le_liminf_of_le hη_bdU.isCoboundedUnder_ge hev)
  have hη_ls : limsup (fun k ↦ 1 - β k - γ k / 2) atTop < 1 := by
    have hlt : limsup γ atTop < (limsup γ atTop + 2) / 2 := by linarith
    have hev : ∀ᶠ k in atTop, 1 - β k - γ k / 2 ≤ (limsup γ atTop + 2) / 4 :=
      (eventually_lt_of_limsup_lt hlt hγ_bddU).mono fun k hk ↦ by
        dsimp only [γ] at hk ⊢
        linarith
    exact (limsup_le_of_le hη_bdL.isCoboundedUnder_le hev).trans_lt (by linarith)
  have hc_ratio : Tendsto (fun k ↦ 1 - c k / c (k + 1)) atTop (𝓝 0) := by
    set c_bar := ⨅ k, c k
    have hc_bddB : BddBelow (range c) := ⟨0, by rintro _ ⟨k, rfl⟩; exact (hc k).le⟩
    have hc_bar_le : ∀ k, c_bar ≤ c k := fun k ↦ ciInf_le hc_bddB k
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (by simpa only [abs_zero, zero_div] using hc_diff.abs.div_const c_bar))
    rw [Real.norm_eq_abs, show 1 - c k / c (k + 1) = (c (k + 1) - c k) / c (k + 1) by
      field_simp [(hc (k + 1)).ne'], abs_div, abs_of_pos (hc (k + 1))]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hc_inf (hc_bar_le (k + 1))
  refine tendsto_toWeakSpace_gppaIter hA hzer hc u 0 β γ 1 e x₀ (fun k ↦ ?_)
    (by simpa only [Pi.zero_apply, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    (by simpa only [γ, sub_self, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    (by simpa only [Pi.one_apply, one_smul] using he_sum)
    (Or.inr (Or.inl ⟨hβ_ls, hη_li, hη_ls, hc_ratio, Or.inl hc_inf⟩))
  have h1 : 0 ≤ β k + γ k / 2 := by dsimp only [γ]; linarith [(hβ k).1, (hβ k).2]
  have h2 : 0 ≤ γ k / 2 := by dsimp only [γ]; linarith [(hβ k).2]
  rw [abs_of_nonneg h1, abs_of_nonneg h2]
  dsimp only [γ]; linarith

/-- Eckstein–Bertsekas weak convergence (``(4), Eckstein–Bertsekas
1992 Theorem 3): `α_k = 0`, `β_k = 1 - γ_k`, `δ_k = γ_k`, `0 < inf γ_k ≤ sup γ_k < 2`,
`inf c_k > 0`, `∑ ‖e_k‖ < ∞`. -/
theorem tendsto_toWeakSpace_gppaIter_ecksteinBertsekas1992 {A : H → Set H}
    (hA : IsMaximalMonotone A) (hzer : (zeroSet A).Nonempty)
    {c : ℕ → ℝ} (hc : ∀ k, 0 < c k) (hc_inf : 0 < ⨅ k, c k)
    (u : H) (γ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hγ_nn : ∀ k, 0 ≤ γ k) (hγ_inf : 0 < ⨅ k, γ k)
    (hγ_sup : ⨆ k, γ k < 2) (hγ_bdd : BddAbove (range γ))
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let x := gppaIter u A c 0 (fun k ↦ 1 - γ k) γ γ e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  have hγ_bddB : BddBelow (range γ) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hγ_nn k⟩
  have hγ_ge : ∀ k, (⨅ i, γ i) ≤ γ k := fun k ↦ ciInf_le hγ_bddB k
  have hγ_le : ∀ k, γ k ≤ ⨆ i, γ i := fun k ↦ le_ciSup hγ_bdd k
  have h2_pos : 0 < 2 - ⨆ i, γ i := sub_pos.mpr hγ_sup
  have hη_min : 0 < (⨅ i, γ i) * (2 - ⨆ i, γ i) := mul_pos hγ_inf h2_pos
  have h_prod : ∀ k, (⨅ i, γ i) * (2 - ⨆ i, γ i) ≤ γ k * (2 * (1 - γ k) + γ k) := fun k ↦ by
    have h1 : 2 - ⨆ i, γ i ≤ 2 - γ k := by linarith [hγ_le k]
    rw [show 2 * (1 - γ k) + γ k = 2 - γ k by ring]
    exact mul_le_mul (hγ_ge k) h1 h2_pos.le (hγ_nn k)
  have hli : 0 < liminf (fun k ↦ γ k * (2 * (1 - γ k) + γ k)) atTop := by
    have hbdU : IsBoundedUnder (· ≤ ·) atTop fun k ↦ γ k * (2 * (1 - γ k) + γ k) :=
      isBoundedUnder_of ⟨4, fun k ↦ by
        have hlt2 : γ k < 2 := (hγ_le k).trans_lt hγ_sup
        nlinarith [hγ_nn k]⟩
    exact hη_min.trans_le (le_liminf_of_le hbdU.isCoboundedUnder_ge (Eventually.of_forall h_prod))
  refine tendsto_toWeakSpace_gppaIter hA hzer hc u 0 (fun k ↦ 1 - γ k) γ γ e x₀
    (fun k ↦ ?_)
    (by simpa only [Pi.zero_apply, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    (by simpa only [sub_sub_cancel, sub_self, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ))) ?_ ?_
  · have hlt2 : γ k ≤ 2 := (hγ_le k).trans hγ_sup.le
    have h1 : 0 ≤ (1 - γ k) + γ k / 2 := by linarith
    have h2 : 0 ≤ γ k / 2 := by linarith [hγ_nn k]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (he_sum.mul_left 2)
    rw [norm_smul, Real.norm_of_nonneg (hγ_nn k)]
    exact mul_le_mul_of_nonneg_right ((hγ_le k).trans hγ_sup.le) (norm_nonneg _)
  · exact Or.inr (Or.inr (Or.inl ⟨fun k ↦ by rw [sub_add_cancel, mul_one]; exact hγ_nn k, hli,
      Or.inl hc_inf⟩))

/-- Marino–Xu weak convergence (``(5), Marino–Xu 2004 Theorems 3.5
and 3.6): `α_k = 0`, `γ_k ∈ (0, 2)`, `β_k = 1 - γ_k`, `δ_k = 1`, `∑ γ_k (2 - γ_k) = ∞`,
`inf c_k > 0`, `∑ |c_{k+1} - c_k| < ∞`, `∑ ‖e_k‖ < ∞`. -/
theorem tendsto_toWeakSpace_gppaIter_marinoXu2004 {A : H → Set H} (hA : IsMaximalMonotone A)
    (hzer : (zeroSet A).Nonempty) {c : ℕ → ℝ} (hc : ∀ k, 0 < c k)
    (hc_inf : 0 < ⨅ k, c k) (hc_var : Summable fun k ↦ |c (k + 1) - c k|)
    (u : H) (γ : ℕ → ℝ) (e : ℕ → H) (x₀ : H)
    (hγ_mem : ∀ k, γ k ∈ Ioo (0 : ℝ) 2)
    (hγ_div : ¬ Summable fun k ↦ γ k * (2 - γ k))
    (he_sum : Summable fun k ↦ ‖e k‖) :
    let x := gppaIter u A c 0 (fun k ↦ 1 - γ k) γ 1 e x₀
    ∃ x_star ∈ zeroSet A,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  refine tendsto_toWeakSpace_gppaIter hA hzer hc u 0 (fun k ↦ 1 - γ k) γ 1 e x₀
    (fun k ↦ ?_)
    (by simpa only [Pi.zero_apply, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    (by simpa only [sub_sub_cancel, sub_self, abs_zero] using
      (summable_zero : Summable fun _ : ℕ ↦ (0 : ℝ)))
    (by simpa only [Pi.one_apply, one_smul] using he_sum) ?_
  · have h1 : 0 ≤ (1 - γ k) + γ k / 2 := by linarith [(hγ_mem k).2]
    have h2 : 0 ≤ γ k / 2 := by linarith [(hγ_mem k).1]
    rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith
  · refine Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, hc_inf, hc_var⟩))
    · intro k; rw [sub_add_cancel, mul_one]; exact (hγ_mem k).1.le
    · intro k; rw [show 2 * (1 - γ k) + γ k = 2 - γ k by ring]
      exact mul_nonneg (hγ_mem k).1.le (by linarith [(hγ_mem k).2])
    · simpa only [show ∀ k, 2 * (1 - γ k) + γ k = 2 - γ k from fun k ↦ by ring] using hγ_div
    · intro k
      rw [sub_add_cancel, abs_one, one_mul, abs_of_pos (hγ_mem k).1]
      refine le_max_of_le_right ?_
      rw [show (1 - γ k) + γ k / 2 = 1 - γ k / 2 by ring,
        abs_of_nonneg (by linarith [(hγ_mem k).2])]
      linarith

end WeakConvergence

end Papers.arxiv_2110_07015
