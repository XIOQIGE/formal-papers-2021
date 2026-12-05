module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter F. Mascarenhas, "On the
   differentiability of interval functions", arXiv:2109.04878 (v1),
   https://arxiv.org/abs/2109.04878. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04878.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences

/-!
# Necessary Condition for One-Sided Endpoint Differentiability

This module formalizes Theorem `\ref{thm}` of Walter F. Mascarenhas, *On the differentiability of
interval functions* (`arXiv:2109.04878v1`, `inter_deriv.tex`,
lines 207-223, proved at lines 344-544): if an interval-valued function `F(t) = [f(t), g(t)]`
admits a right-hand (respectively, left-hand) Markov derivative at `x ∈ interior Ω` and its
endpoints satisfy the separated linear relation `α(t) f(t) + β(t) g(t) = c(t) + d(t)` on
`Ω ∩ (x, +∞)` (respectively, `Ω ∩ (-∞, x)`) with `α, β, c` continuous, `d(x) = d'_±(x) = 0`,
`|α(t)| + |β(t)| ≤ μ`, and `μ |α(t) - β(t)| ≥ 1`, then the endpoint functions `f` and `g` admit
right-hand (respectively, left-hand) derivatives at `x`.

## Main declarations

* `Papers.arxiv_2109_04878.rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt`:
  right-hand Theorem `\ref{thm}` for `F : ℝ → NonemptyInterval ℝ`.
* `Papers.arxiv_2109_04878.rightDifferentiableAt_of_hasRightMarkovDerivAt_intervalOfEndpoints`:
  right-hand Theorem `\ref{thm}` for `intervalOfEndpoints f g` with `f ≤ g` on `Ω`.
* `Papers.arxiv_2109_04878.leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt`:
  left-hand Theorem `\ref{thm}` for `F : ℝ → NonemptyInterval ℝ`.
* `Papers.arxiv_2109_04878.leftDifferentiableAt_of_hasLeftMarkovDerivAt_intervalOfEndpoints`:
  left-hand Theorem `\ref{thm}` for `intervalOfEndpoints f g` with `f ≤ g` on `Ω`.

## Source correspondence

* `inter_deriv.tex` (`arXiv:2109.04878v1`):
  * Theorem `\ref{thm}`, right-hand part (`inter_deriv.tex:207-218`, proof at `344-544`) ->
    `rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt`,
    `rightDifferentiableAt_of_hasRightMarkovDerivAt_intervalOfEndpoints`
  * Theorem `\ref{thm}`, left-hand part (`inter_deriv.tex:219-222`) ->
    `leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt`,
    `leftDifferentiableAt_of_hasLeftMarkovDerivAt_intervalOfEndpoints`

## Formalization Notes

None in this module (the typographical subscript `d'_+(0) = 0` / `d'_-(0) = 0` in
`inter_deriv.tex:217,221` is regularized to `d'_+(x) = 0` and `d'_-(x) = 0`, matching `d(x) = 0`
in line 210 and `d'_+(x) = 0` in line 400).
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2109_04878

/-! ### Private topological, sequential, and algebraic helpers -/

private lemma exists_mem_closure_inter_Ioo {x u : ℝ} (hxu : x < u) {P Q : Set ℝ}
    (hP_ne : (P ∩ Ioo x u).Nonempty) (hQ_ne : (Q ∩ Ioo x u).Nonempty)
    (hPQ : Ioo x u ⊆ P ∪ Q) :
    ∃ t ∈ Ioo x u, t ∈ closure (P ∩ Ioo x u) ∧ t ∈ closure (Q ∩ Ioo x u) := by
  by_contra hnot
  push Not at hnot
  set U := Ioo x u
  set P' := P ∩ U
  set Q' := Q ∩ U
  have hU_sub : U ⊆ (closure Q')ᶜ ∪ (closure P')ᶜ := by
    intro t ht
    by_cases htP : t ∈ closure P'
    · exact Or.inl (hnot t ht htP)
    · exact Or.inr htP
  have hU_cQ : (U ∩ (closure Q')ᶜ).Nonempty := by
    rcases hP_ne with ⟨p, hpP, hpU⟩
    refine ⟨p, hpU, fun hpQ ↦ hnot p hpU (subset_closure ⟨hpP, hpU⟩) hpQ⟩
  have hU_cP : (U ∩ (closure P')ᶜ).Nonempty := by
    rcases hQ_ne with ⟨q, hqQ, hqU⟩
    refine ⟨q, hqU, fun hqP ↦ hnot q hqU hqP (subset_closure ⟨hqQ, hqU⟩)⟩
  rcases (isConnected_Ioo hxu).isPreconnected (closure Q')ᶜ (closure P')ᶜ
      isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hU_sub hU_cQ hU_cP with
    ⟨t, htU, htcQ, htcP⟩
  rcases hPQ htU with htP | htQ
  · exact htcP (subset_closure ⟨htP, htU⟩)
  · exact htcQ (subset_closure ⟨htQ, htU⟩)

private lemma exists_subseq_tendsto_triple {u v w : ℕ → ℝ} {M : ℝ}
    (hu : ∀ k, |u k| ≤ M) (hv : ∀ k, |v k| ≤ M) (hw : ∀ k, |w k| ≤ M) :
    ∃ (a b c : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 a) ∧
      Tendsto (v ∘ φ) atTop (𝓝 b) ∧
      Tendsto (w ∘ φ) atTop (𝓝 c) := by
  obtain ⟨a, _, φ₁, hφ₁, ha⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ abs_le.mp (hu k))
  obtain ⟨b, _, φ₂, hφ₂, hb⟩ := isCompact_Icc.tendsto_subseq (fun k ↦ abs_le.mp (hv (φ₁ k)))
  obtain ⟨c, _, φ₃, hφ₃, hc⟩ :=
    isCompact_Icc.tendsto_subseq (fun k ↦ abs_le.mp (hw (φ₁ (φ₂ k))))
  refine ⟨a, b, c, φ₁ ∘ φ₂ ∘ φ₃, hφ₁.comp (hφ₂.comp hφ₃), ?_, ?_, hc⟩
  · exact ha.comp (hφ₂.comp hφ₃).tendsto_atTop
  · exact hb.comp hφ₃.tendsto_atTop

private lemma eq_of_le_and_sub_le_mul_eps {a b C : ℝ} (hab : a ≤ b) (hC : 0 < C)
    (h : ∀ ε > 0, b - a ≤ C * ε) : a = b := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exfalso
    have hε : 0 < (b - a) / (2 * C) := by positivity
    have hle := h ((b - a) / (2 * C)) hε
    have hcalc : C * ((b - a) / (2 * C)) = (b - a) / 2 := by
      field_simp [hC.ne']
    linarith
  · rfl

private lemma bound_of_slope_bound {y y₀ a ε δ : ℝ}
    (hslope : |y - a| ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    |y₀ + δ * y| ≤ |y₀| + (|a| + ε) * 1 := by
  have hy_abs : |y| ≤ |a| + ε := by
    have h1 := abs_sub_abs_le_abs_sub y a
    linarith
  calc |y₀ + δ * y| ≤ |y₀| + |δ * y| := abs_add_le _ _
    _ = |y₀| + δ * |y| := by rw [abs_mul, abs_of_pos hδ0]
    _ ≤ |y₀| + 1 * (|a| + ε) := by nlinarith [abs_nonneg y]
    _ = |y₀| + (|a| + ε) * 1 := by ring

private lemma rightDifferentiableAt_endpoints_eq_case
    {f g : ℝ → ℝ} {Ω : Set ℝ} {x δ : ℝ}
    {α β c d : ℝ → ℝ} {μ a_lo a_hi : ℝ}
    (hδ : 0 < δ) (hIoo_Ω : Ioo (x - δ) (x + δ) ⊆ Ω)
    (hμ : 0 < μ) (hdx : d x = 0)
    (hbound : ∀ t ∈ Ω, |α t| + |β t| ≤ μ)
    (hsep : ∀ t ∈ Ω, 1 ≤ μ * |α t - β t|)
    (heq : ∀ t ∈ Ω ∩ Ioi x, α t * f t + β t * g t = c t + d t)
    (hα : ContinuousOn α (Ω ∩ Ioi x))
    (hβ : ContinuousOn β (Ω ∩ Ioi x))
    (hc : ContinuousOn c (Ω ∩ Ioi x))
    (hd : HasRightDerivAt d 0 x)
    (halo_le : a_lo ≤ a_hi)
    (hmin_lim : Tendsto (fun t ↦ min (slope f x t) (slope g x t)) (𝓝[>] x) (𝓝 a_lo))
    (hmax_lim : Tendsto (fun t ↦ max (slope f x t) (slope g x t)) (𝓝[>] x) (𝓝 a_hi))
    (hP_dense : ∀ u ∈ Ioo x (x + δ),
      ({t ∈ Ioo x (x + δ) | f t - f x ≤ g t - g x} ∩ Ioo x u).Nonempty)
    (hQ_dense : ∀ u ∈ Ioo x (x + δ),
      ({t ∈ Ioo x (x + δ) | g t - g x ≤ f t - f x} ∩ Ioo x u).Nonempty) :
    RightDifferentiableAt f x ∧ RightDifferentiableAt g x := by
  have hIoo_right : Ioo x (x + δ) ⊆ Ω ∩ Ioi x := fun t ht ↦
    ⟨hIoo_Ω ⟨by linarith [ht.1], ht.2⟩, ht.1⟩
  have ha_eq : a_lo = a_hi := by
    refine eq_of_le_and_sub_le_mul_eps (C := 2 * μ * (1 + μ)) halo_le (by positivity) fun ε hε ↦ ?_
    -- Choose `t_ε ∈ (x, x + δ)` such that the error bounds hold on `(x, t_ε)`.
    have hd_slope : Tendsto (slope d x) (𝓝[>] x) (𝓝 0) :=
      hasRightDerivAt_iff_tendsto_slope.mp hd
    have hev_d : ∀ᶠ t in 𝓝[>] x, |slope d x t| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hd_slope ε hε
    have hev_min : ∀ᶠ t in 𝓝[>] x, |min (slope f x t) (slope g x t) - a_lo| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmin_lim ε hε
    have hev_max : ∀ᶠ t in 𝓝[>] x, |max (slope f x t) (slope g x t) - a_hi| < ε := by
      simpa [Real.dist_eq] using Metric.tendsto_nhds.mp hmax_lim ε hε
    have hev_Ioo : ∀ᶠ t in 𝓝[>] x, t ∈ Ioo x (x + δ) :=
      Ioo_mem_nhdsGT (lt_add_of_pos_right x hδ)
    have hev_all : ∀ᶠ t in 𝓝[>] x,
        t ∈ Ioo x (x + δ) ∧ |slope d x t| < ε ∧
        |min (slope f x t) (slope g x t) - a_lo| < ε ∧
        |max (slope f x t) (slope g x t) - a_hi| < ε :=
      hev_Ioo.and (hev_d.and (hev_min.and hev_max))
    obtain ⟨t_ε₀, ht_ε₀_gt, ht_ε₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_all
    let t_ε : ℝ := min t_ε₀ (x + δ / 2)
    have hx_lt_tε : x < t_ε := lt_min ht_ε₀_gt (by linarith)
    have ht_ε_lt : t_ε < x + δ := (min_le_right _ _).trans_lt (by linarith)
    have ht_ε_sub : Ioo x t_ε ⊆
        {t | t ∈ Ioo x (x + δ) ∧ |slope d x t| < ε ∧
          |min (slope f x t) (slope g x t) - a_lo| < ε ∧
          |max (slope f x t) (slope g x t) - a_hi| < ε} :=
      Subset.trans (Ioo_subset_Ioo_right (min_le_left _ _)) ht_ε₀_sub
    have ht_ε_mem : t_ε ∈ Ioo x (x + δ) := ⟨hx_lt_tε, ht_ε_lt⟩
    -- Apply connectedness of `(x, t_ε)` to `P_ε = P ∩ (x, t_ε)` and `Q_ε = Q ∩ (x, t_ε)`.
    let P := {t ∈ Ioo x (x + δ) | f t - f x ≤ g t - g x}
    let Q := {t ∈ Ioo x (x + δ) | g t - g x ≤ f t - f x}
    have hPQ_cover : Ioo x t_ε ⊆ P ∪ Q := by
      intro s hs
      have hs_big : s ∈ Ioo x (x + δ) := ⟨hs.1, hs.2.trans ht_ε_lt⟩
      rcases le_total (f s - f x) (g s - g x) with hle | hle
      · exact Or.inl ⟨hs_big, hle⟩
      · exact Or.inr ⟨hs_big, hle⟩
    obtain ⟨t, ht_Ioo, ht_clP, ht_clQ⟩ :=
      exists_mem_closure_inter_Ioo hx_lt_tε (hP_dense t_ε ht_ε_mem) (hQ_dense t_ε ht_ε_mem)
        hPQ_cover
    have htx_pos : 0 < t - x := sub_pos.mpr ht_Ioo.1
    have ht_big : t ∈ Ioo x (x + δ) := ⟨ht_Ioo.1, ht_Ioo.2.trans ht_ε_lt⟩
    have ht_Ω : t ∈ Ω := (hIoo_right ht_big).1
    -- Extract sequences `p_k ∈ P_ε` and `q_k ∈ Q_ε` converging to `t`.
    obtain ⟨p, hp_mem, hp_lim⟩ := mem_closure_iff_seq_limit.mp ht_clP
    obtain ⟨q, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp ht_clQ
    -- Establish uniform bounds on `f, g, d` along `p` and `q`.
    let M : ℝ := max (ε * δ)
      (max (|f x| + (|a_lo| + ε) * δ) (max (|f x| + (|a_hi| + ε) * δ)
        (max (|g x| + (|a_lo| + ε) * δ) (|g x| + (|a_hi| + ε) * δ))))
    have hp_d_bnd : ∀ k, |d (p k)| ≤ ε * (p k - x) := fun k ↦ by
      have hsub : 0 < p k - x := sub_pos.mpr (hp_mem k).2.1
      have hsd := le_of_lt (ht_ε_sub (hp_mem k).2).2.1
      rw [slope_def_field, hdx, sub_zero, abs_div, abs_of_pos hsub, div_le_iff₀ hsub] at hsd
      exact hsd
    have hp_f_bnd : ∀ k, |slope f x (p k) - a_lo| ≤ ε := fun k ↦ by
      have hsub : 0 < p k - x := sub_pos.mpr (hp_mem k).2.1
      have hsl : slope f x (p k) ≤ slope g x (p k) := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hp_mem k).1.2 hsub.le
      have hsm := le_of_lt (ht_ε_sub (hp_mem k).2).2.2.1
      rwa [min_eq_left hsl] at hsm
    have hp_g_bnd : ∀ k, |slope g x (p k) - a_hi| ≤ ε := fun k ↦ by
      have hsub : 0 < p k - x := sub_pos.mpr (hp_mem k).2.1
      have hsl : slope f x (p k) ≤ slope g x (p k) := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hp_mem k).1.2 hsub.le
      have hsm := le_of_lt (ht_ε_sub (hp_mem k).2).2.2.2
      rwa [max_eq_right hsl] at hsm
    have hq_d_bnd : ∀ k, |d (q k)| ≤ ε * (q k - x) := fun k ↦ by
      have hsub : 0 < q k - x := sub_pos.mpr (hq_mem k).2.1
      have hsd := le_of_lt (ht_ε_sub (hq_mem k).2).2.1
      rw [slope_def_field, hdx, sub_zero, abs_div, abs_of_pos hsub, div_le_iff₀ hsub] at hsd
      exact hsd
    have hq_g_bnd : ∀ k, |slope g x (q k) - a_lo| ≤ ε := fun k ↦ by
      have hsub : 0 < q k - x := sub_pos.mpr (hq_mem k).2.1
      have hsl : slope g x (q k) ≤ slope f x (q k) := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hq_mem k).1.2 hsub.le
      have hsm := le_of_lt (ht_ε_sub (hq_mem k).2).2.2.1
      rwa [min_eq_right hsl] at hsm
    have hq_f_bnd : ∀ k, |slope f x (q k) - a_hi| ≤ ε := fun k ↦ by
      have hsub : 0 < q k - x := sub_pos.mpr (hq_mem k).2.1
      have hsl : slope g x (q k) ≤ slope f x (q k) := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hq_mem k).1.2 hsub.le
      have hsm := le_of_lt (ht_ε_sub (hq_mem k).2).2.2.2
      rwa [max_eq_left hsl] at hsm
    have h_val_bnd : ∀ {h : ℝ → ℝ} {a y : ℝ}, 0 < y - x → y - x < δ →
        |slope h x y - a| ≤ ε → |h y| ≤ |h x| + (|a| + ε) * δ := by
      intro h a y hsub1 hsub2 hsl
      have hy_eq : h y = h x + (y - x) * slope h x y := by
        rw [slope_def_field, mul_div_cancel₀ _ hsub1.ne', add_sub_cancel]
      have hsl_abs : |slope h x y| ≤ |a| + ε := by
        have h1 := abs_sub_abs_le_abs_sub (slope h x y) a
        linarith
      calc |h y| = |h x + (y - x) * slope h x y| := by rw [← hy_eq]
        _ ≤ |h x| + |(y - x) * slope h x y| := abs_add_le _ _
        _ = |h x| + (y - x) * |slope h x y| := by rw [abs_mul, abs_of_pos hsub1]
        _ ≤ |h x| + δ * (|a| + ε) := by nlinarith [abs_nonneg (slope h x y)]
        _ = |h x| + (|a| + ε) * δ := by ring
    -- Pass to convergent subsequences along `p` and `q`.
    obtain ⟨f_p, g_p, d_p, φ, hφ, hfp_lim, hgp_lim, hdp_lim⟩ :=
      exists_subseq_tendsto_triple (M := M)
        (fun k ↦ (h_val_bnd (sub_pos.mpr (hp_mem k).2.1)
          (sub_lt_iff_lt_add'.mpr (hp_mem k).1.1.2) (hp_f_bnd k)).trans
          (le_max_of_le_right (le_max_left _ _)))
        (fun k ↦ (h_val_bnd (sub_pos.mpr (hp_mem k).2.1)
          (sub_lt_iff_lt_add'.mpr (hp_mem k).1.1.2) (hp_g_bnd k)).trans
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_right _ _)))))
        (fun k ↦ (hp_d_bnd k).trans
          ((mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.mpr (hp_mem k).1.1.2).le hε.le).trans
            (le_max_left _ _)))
    obtain ⟨f_q, g_q, d_q, ψ, hψ, hfq_lim, hgq_lim, hdq_lim⟩ :=
      exists_subseq_tendsto_triple (M := M)
        (fun k ↦ (h_val_bnd (sub_pos.mpr (hq_mem k).2.1)
          (sub_lt_iff_lt_add'.mpr (hq_mem k).1.1.2) (hq_f_bnd k)).trans
          (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
        (fun k ↦ (h_val_bnd (sub_pos.mpr (hq_mem k).2.1)
          (sub_lt_iff_lt_add'.mpr (hq_mem k).1.1.2) (hq_g_bnd k)).trans
          (le_max_of_le_right (le_max_of_le_right
            (le_max_of_le_right (le_max_left _ _)))))
        (fun k ↦ (hq_d_bnd k).trans
          ((mul_le_mul_of_nonneg_left (sub_lt_iff_lt_add'.mpr (hq_mem k).1.1.2).le hε.le).trans
            (le_max_left _ _)))
    have hpφ_lim : Tendsto (p ∘ φ) atTop (𝓝 t) := hp_lim.comp hφ.tendsto_atTop
    have hqψ_lim : Tendsto (q ∘ ψ) atTop (𝓝 t) := hq_lim.comp hψ.tendsto_atTop
    -- Pass to the limit in the linear equation and slope inequalities.
    have ht_nhds : Ω ∩ Ioi x ∈ 𝓝 t :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_big) hIoo_right
    have hα_t : ContinuousAt α t := hα.continuousAt ht_nhds
    have hβ_t : ContinuousAt β t := hβ.continuousAt ht_nhds
    have hc_t : ContinuousAt c t := hc.continuousAt ht_nhds
    have heq_p : α t * f_p + β t * g_p = c t + d_p := by
      have h1 : Tendsto (fun k ↦ α (p (φ k)) * f (p (φ k)) + β (p (φ k)) * g (p (φ k)))
          atTop (𝓝 (α t * f_p + β t * g_p)) :=
        ((hα_t.tendsto.comp hpφ_lim).mul hfp_lim).add ((hβ_t.tendsto.comp hpφ_lim).mul hgp_lim)
      have h2 : Tendsto (fun k ↦ c (p (φ k)) + d (p (φ k))) atTop (𝓝 (c t + d_p)) :=
        (hc_t.tendsto.comp hpφ_lim).add hdp_lim
      exact tendsto_nhds_unique (h1.congr fun k ↦ heq _ (hIoo_right (hp_mem (φ k)).1.1)) h2
    have heq_q : α t * f_q + β t * g_q = c t + d_q := by
      have h1 : Tendsto (fun k ↦ α (q (ψ k)) * f (q (ψ k)) + β (q (ψ k)) * g (q (ψ k)))
          atTop (𝓝 (α t * f_q + β t * g_q)) :=
        ((hα_t.tendsto.comp hqψ_lim).mul hfq_lim).add ((hβ_t.tendsto.comp hqψ_lim).mul hgq_lim)
      have h2 : Tendsto (fun k ↦ c (q (ψ k)) + d (q (ψ k))) atTop (𝓝 (c t + d_q)) :=
        (hc_t.tendsto.comp hqψ_lim).add hdq_lim
      exact tendsto_nhds_unique (h1.congr fun k ↦ heq _ (hIoo_right (hq_mem (ψ k)).1.1)) h2
    have hdp_abs : |d_p| ≤ ε * (t - x) := by
      refine le_of_tendsto_of_tendsto (continuous_abs.tendsto d_p |>.comp hdp_lim)
        (tendsto_const_nhds.mul (hpφ_lim.sub tendsto_const_nhds)) ?_
      exact Filter.Eventually.of_forall fun k ↦ hp_d_bnd (φ k)
    have hdq_abs : |d_q| ≤ ε * (t - x) := by
      refine le_of_tendsto_of_tendsto (continuous_abs.tendsto d_q |>.comp hdq_lim)
        (tendsto_const_nhds.mul (hqψ_lim.sub tendsto_const_nhds)) ?_
      exact Filter.Eventually.of_forall fun k ↦ hq_d_bnd (ψ k)
    have hfp_slope : |(f_p - f x) / (t - x) - a_lo| ≤ ε := by
      have hlim : Tendsto (fun k ↦ |slope f x (p (φ k)) - a_lo|) atTop
          (𝓝 |(f_p - f x) / (t - x) - a_lo|) := by
        refine (continuous_abs.tendsto _).comp ?_
        have hdiv : Tendsto (fun k ↦ (f (p (φ k)) - f x) / (p (φ k) - x)) atTop
            (𝓝 ((f_p - f x) / (t - x))) :=
          (hfp_lim.sub tendsto_const_nhds).div (hpφ_lim.sub tendsto_const_nhds) htx_pos.ne'
        simpa only [slope_def_field] using hdiv.sub tendsto_const_nhds
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hp_f_bnd (φ k))
    have hfq_slope : |(f_q - f x) / (t - x) - a_hi| ≤ ε := by
      have hlim : Tendsto (fun k ↦ |slope f x (q (ψ k)) - a_hi|) atTop
          (𝓝 |(f_q - f x) / (t - x) - a_hi|) := by
        refine (continuous_abs.tendsto _).comp ?_
        have hdiv : Tendsto (fun k ↦ (f (q (ψ k)) - f x) / (q (ψ k) - x)) atTop
            (𝓝 ((f_q - f x) / (t - x))) :=
          (hfq_lim.sub tendsto_const_nhds).div (hqψ_lim.sub tendsto_const_nhds) htx_pos.ne'
        simpa only [slope_def_field] using hdiv.sub tendsto_const_nhds
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hq_f_bnd (ψ k))
    have hgp_slope : |(g_p - g x) / (t - x) - a_hi| ≤ ε := by
      have hlim : Tendsto (fun k ↦ |slope g x (p (φ k)) - a_hi|) atTop
          (𝓝 |(g_p - g x) / (t - x) - a_hi|) := by
        refine (continuous_abs.tendsto _).comp ?_
        have hdiv : Tendsto (fun k ↦ (g (p (φ k)) - g x) / (p (φ k) - x)) atTop
            (𝓝 ((g_p - g x) / (t - x))) :=
          (hgp_lim.sub tendsto_const_nhds).div (hpφ_lim.sub tendsto_const_nhds) htx_pos.ne'
        simpa only [slope_def_field] using hdiv.sub tendsto_const_nhds
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hp_g_bnd (φ k))
    have hgq_slope : |(g_q - g x) / (t - x) - a_lo| ≤ ε := by
      have hlim : Tendsto (fun k ↦ |slope g x (q (ψ k)) - a_lo|) atTop
          (𝓝 |(g_q - g x) / (t - x) - a_lo|) := by
        refine (continuous_abs.tendsto _).comp ?_
        have hdiv : Tendsto (fun k ↦ (g (q (ψ k)) - g x) / (q (ψ k) - x)) atTop
            (𝓝 ((g_q - g x) / (t - x))) :=
          (hgq_lim.sub tendsto_const_nhds).div (hqψ_lim.sub tendsto_const_nhds) htx_pos.ne'
        simpa only [slope_def_field] using hdiv.sub tendsto_const_nhds
      exact le_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hq_g_bnd (ψ k))
    -- Combine the limiting identities and inequalities to bound `a_hi - a_lo` (`\eqref{tiny_da}`).
    have hfoo : |α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x))| ≤ 2 * ε := by
      have hcomb : α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)) =
          (d_p - d_q) / (t - x) := by
        field_simp [htx_pos.ne']
        linarith
      rw [hcomb, abs_div, abs_of_pos htx_pos, div_le_iff₀ htx_pos]
      have hsub_d : |d_p - d_q| ≤ |d_p| + |d_q| := abs_sub _ _
      linarith
    have hdiff_f : |(f_p - f_q) / (t - x) + (a_hi - a_lo)| ≤ 2 * ε := by
      have hid : (f_p - f_q) / (t - x) + (a_hi - a_lo) =
          ((f_p - f x) / (t - x) - a_lo) - ((f_q - f x) / (t - x) - a_hi) := by
        field_simp [htx_pos.ne']
        ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have hdiff_g : |(g_p - g_q) / (t - x) - (a_hi - a_lo)| ≤ 2 * ε := by
      have hid : (g_p - g_q) / (t - x) - (a_hi - a_lo) =
          ((g_p - g x) / (t - x) - a_hi) - ((g_q - g x) / (t - x) - a_lo) := by
        field_simp [htx_pos.ne']
        ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
    have hbar : |α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)) +
        (α t - β t) * (a_hi - a_lo)| ≤ 2 * (|α t| + |β t|) * ε := by
      have hid : α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)) +
          (α t - β t) * (a_hi - a_lo) =
          α t * ((f_p - f_q) / (t - x) + (a_hi - a_lo)) +
            β t * ((g_p - g_q) / (t - x) - (a_hi - a_lo)) := by ring
      rw [hid]
      calc |α t * ((f_p - f_q) / (t - x) + (a_hi - a_lo)) +
            β t * ((g_p - g_q) / (t - x) - (a_hi - a_lo))|
          ≤ |α t * ((f_p - f_q) / (t - x) + (a_hi - a_lo))| +
              |β t * ((g_p - g_q) / (t - x) - (a_hi - a_lo))| := abs_add_le _ _
        _ = |α t| * |(f_p - f_q) / (t - x) + (a_hi - a_lo)| +
              |β t| * |(g_p - g_q) / (t - x) - (a_hi - a_lo)| := by rw [abs_mul, abs_mul]
        _ ≤ |α t| * (2 * ε) + |β t| * (2 * ε) := by
              nlinarith [abs_nonneg (α t), abs_nonneg (β t)]
        _ = 2 * (|α t| + |β t|) * ε := by ring
    have hprod_le : |(α t - β t) * (a_hi - a_lo)| ≤ 2 * (1 + μ) * ε := by
      have hid : (α t - β t) * (a_hi - a_lo) =
          (α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)) +
            (α t - β t) * (a_hi - a_lo)) -
          (α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x))) := by ring
      have h1 : |(α t - β t) * (a_hi - a_lo)| ≤ 2 * (1 + |α t| + |β t|) * ε := by
        rw [hid]
        have htri := abs_sub
          (α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)) +
            (α t - β t) * (a_hi - a_lo))
          (α t * ((f_p - f_q) / (t - x)) + β t * ((g_p - g_q) / (t - x)))
        linarith
      have h2 := hbound t ht_Ω
      nlinarith
    have hda_nonneg : 0 ≤ a_hi - a_lo := sub_nonneg.mpr halo_le
    calc a_hi - a_lo = 1 * (a_hi - a_lo) := (one_mul _).symm
      _ ≤ (μ * |α t - β t|) * (a_hi - a_lo) :=
            mul_le_mul_of_nonneg_right (hsep t ht_Ω) hda_nonneg
      _ = μ * (|α t - β t| * |a_hi - a_lo|) := by rw [abs_of_nonneg hda_nonneg]; ring
      _ = μ * |(α t - β t) * (a_hi - a_lo)| := by rw [abs_mul]
      _ ≤ μ * (2 * (1 + μ) * ε) := mul_le_mul_of_nonneg_left hprod_le hμ.le
      _ = 2 * μ * (1 + μ) * ε := by ring
  -- Squeeze `slope f x` and `slope g x` between `min` and `max`, both converging to `a_lo = a_hi`.
  subst ha_eq
  refine ⟨⟨a_lo, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩,
      ⟨a_lo, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin_lim hmax_lim
      (fun _ ↦ min_le_left _ _) (fun _ ↦ le_max_left _ _)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin_lim hmax_lim
      (fun _ ↦ min_le_right _ _) (fun _ ↦ le_max_right _ _)

private lemma rightMarkovDifferentiableAt_comp_neg {F : ℝ → NonemptyInterval ℝ} {x : ℝ}
    (hF : LeftMarkovDifferentiableAt F x) :
    RightMarkovDifferentiableAt (fun s ↦ F (-s)) (-x) := by
  rcases hF with ⟨F', hF'⟩
  refine ⟨(-1 : ℝ) • F', hasRightMarkovDerivAt_iff_tendsto.mpr ?_⟩
  have hlim := hasLeftMarkovDerivAt_iff_tendsto.mp hF'
  have hneg_tendsto : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-x)) (𝓝[<] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (-x)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s (hs : -x < s)
      exact neg_lt.mp hs
  have hsmul_cont : Continuous (fun q : NonemptyInterval ℝ ↦ (-1 : ℝ) • q) :=
    NonemptyInterval.continuous_smul.comp (continuous_const.prodMk continuous_id)
  refine ((hsmul_cont.tendsto F').comp (hlim.comp hneg_tendsto)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (_ : -x < s)
  dsimp only [Function.comp_def]
  rw [neg_neg, ← NonemptyInterval.mul_smul_real]
  congr 1
  have hinv : (s - -x)⁻¹ = -1 * (-s - x)⁻¹ := by
    have heq : s - -x = -(-s - x) := by ring
    rw [heq, inv_neg, neg_one_mul]
  exact hinv.symm

private lemma leftDifferentiableAt_of_rightDifferentiableAt_comp_neg {f : ℝ → ℝ} {x : ℝ}
    (hf : RightDifferentiableAt (fun s ↦ f (-s)) (-x)) :
    LeftDifferentiableAt f x := by
  rcases hf with ⟨df, hdf⟩
  refine ⟨-df, hasLeftDerivAt_iff_tendsto_slope.mpr ?_⟩
  have hlim := hasRightDerivAt_iff_tendsto_slope.mp hdf
  have hneg_tendsto : Tendsto (fun y : ℝ ↦ -y) (𝓝[<] x) (𝓝[>] (-x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      exact lt_neg.mpr (by simpa using hy)
  refine ((continuous_neg.tendsto df).comp (hlim.comp hneg_tendsto)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (_ : y < x)
  dsimp only [Function.comp_def]
  simp only [slope_def_field, neg_neg]
  have heq : -y - -x = -(y - x) := by ring
  rw [heq, div_neg, neg_neg]

/-! ### Theorem `\ref{thm}`: right-hand and left-hand necessary conditions -/

/-- **Theorem (`\ref{thm}`, right-hand part, `inter_deriv.tex:207-218`)**:
Suppose `x ∈ interior Ω`, `μ > 0`, `d(x) = 0`, `|α(t)| + |β(t)| ≤ μ`, and
`μ |α(t) - β(t)| ≥ 1` on `Ω`. If `F : ℝ → NonemptyInterval ℝ` admits a right-hand Markov
derivative `F'_+(x)`, `α(t) F(t).fst + β(t) F(t).snd = c(t) + d(t)` holds on `Ω ∩ (x, +∞)`,
`α, β, c` are continuous on `Ω ∩ (x, +∞)`, and `d'_+(x) = 0`, then the endpoint functions
`t ↦ (F t).fst` and `t ↦ (F t).snd` admit right-hand derivatives at `x`. -/
theorem rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    {α β c d : ℝ → ℝ} {μ : ℝ}
    (hx : x ∈ interior Ω) (hμ : 0 < μ) (hdx : d x = 0)
    (hbound : ∀ t ∈ Ω, |α t| + |β t| ≤ μ)
    (hsep : ∀ t ∈ Ω, 1 ≤ μ * |α t - β t|)
    (hF : RightMarkovDifferentiableAt F x)
    (heq : ∀ t ∈ Ω ∩ Ioi x, α t * (F t).fst + β t * (F t).snd = c t + d t)
    (hα : ContinuousOn α (Ω ∩ Ioi x))
    (hβ : ContinuousOn β (Ω ∩ Ioi x))
    (hc : ContinuousOn c (Ω ∩ Ioi x))
    (hd : HasRightDerivAt d 0 x) :
    RightDifferentiableAt (fun t ↦ (F t).fst) x ∧
      RightDifferentiableAt (fun t ↦ (F t).snd) x := by
  let f : ℝ → ℝ := fun t ↦ (F t).fst
  let g : ℝ → ℝ := fun t ↦ (F t).snd
  rcases hF with ⟨F', hF'⟩
  have hlim := hasRightMarkovDerivAt_iff_tendsto.mp hF'
  have hmin_lim : Tendsto (fun t ↦ min (slope f x t) (slope g x t)) (𝓝[>] x) (𝓝 F'.fst) := by
    refine ((NonemptyInterval.continuous_fst.tendsto F').comp hlim).congr fun t ↦ ?_
    exact fst_smul_inv_markovSub F x t
  have hmax_lim : Tendsto (fun t ↦ max (slope f x t) (slope g x t)) (𝓝[>] x) (𝓝 F'.snd) := by
    refine ((NonemptyInterval.continuous_snd.tendsto F').comp hlim).congr fun t ↦ ?_
    exact snd_smul_inv_markovSub F x t
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hIoo_Ω : Ioo (x - δ) (x + δ) ⊆ Ω := fun t ht ↦
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  -- Case 1: `P = {t ∈ (x, x + δ) | f(t) - f(x) ≤ g(t) - g(x)}` has `inf P > x` (or is empty).
  by_cases hP_empty : ∃ u ∈ Ioo x (x + δ),
      ({t ∈ Ioo x (x + δ) | f t - f x ≤ g t - g x} ∩ Ioo x u) = ∅
  · rcases hP_empty with ⟨u, hu, hnoP⟩
    have hgt : ∀ t ∈ Ioo x u, g t - g x < f t - f x := by
      intro t ht
      by_contra hle
      push Not at hle
      have hmem : t ∈ {t ∈ Ioo x (x + δ) | f t - f x ≤ g t - g x} ∩ Ioo x u :=
        ⟨⟨⟨ht.1, ht.2.trans hu.2⟩, hle⟩, ht⟩
      rw [hnoP] at hmem
      exact hmem
    refine ⟨⟨F'.snd, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩,
        ⟨F'.fst, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩⟩
    · refine hmax_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
      have hsub : 0 < t - x := sub_pos.mpr ht.1
      have hsl : slope g x t ≤ slope f x t := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hgt t ht).le hsub.le
      exact max_eq_left hsl
    · refine hmin_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
      have hsub : 0 < t - x := sub_pos.mpr ht.1
      have hsl : slope g x t ≤ slope f x t := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hgt t ht).le hsub.le
      exact min_eq_right hsl
  -- Case 2: `Q = {t ∈ (x, x + δ) | g(t) - g(x) ≤ f(t) - f(x)}` has `inf Q > x` (or is empty).
  by_cases hQ_empty : ∃ u ∈ Ioo x (x + δ),
      ({t ∈ Ioo x (x + δ) | g t - g x ≤ f t - f x} ∩ Ioo x u) = ∅
  · rcases hQ_empty with ⟨u, hu, hnoQ⟩
    have hlt : ∀ t ∈ Ioo x u, f t - f x < g t - g x := by
      intro t ht
      by_contra hle
      push Not at hle
      have hmem : t ∈ {t ∈ Ioo x (x + δ) | g t - g x ≤ f t - f x} ∩ Ioo x u :=
        ⟨⟨⟨ht.1, ht.2.trans hu.2⟩, hle⟩, ht⟩
      rw [hnoQ] at hmem
      exact hmem
    refine ⟨⟨F'.fst, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩,
        ⟨F'.snd, hasRightDerivAt_iff_tendsto_slope.mpr ?_⟩⟩
    · refine hmin_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
      have hsub : 0 < t - x := sub_pos.mpr ht.1
      have hsl : slope f x t ≤ slope g x t := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hlt t ht).le hsub.le
      exact min_eq_left hsl
    · refine hmax_lim.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu.1] with t ht
      have hsub : 0 < t - x := sub_pos.mpr ht.1
      have hsl : slope f x t ≤ slope g x t := by
        simpa only [slope_def_field] using div_le_div_of_nonneg_right (hlt t ht).le hsub.le
      exact max_eq_right hsl
  -- Main case: `inf P = inf Q = x`, so `F'.fst = F'.snd`.
  push Not at hP_empty hQ_empty
  exact rightDifferentiableAt_endpoints_eq_case hδ hIoo_Ω hμ hdx hbound hsep heq hα hβ hc hd
    F'.fst_le_snd hmin_lim hmax_lim
    (fun u hu ↦ by simpa [f, g] using hP_empty u hu)
    (fun u hu ↦ by simpa [f, g] using hQ_empty u hu)

/-- **Theorem (`\ref{thm}`, right-hand part on `Ω`, `inter_deriv.tex:207-218`)**:
Formulation for `F(t) = [f(t), g(t)]` defined from `f, g : ℝ → ℝ` with `f(t) ≤ g(t)` on `Ω`. -/
theorem rightDifferentiableAt_of_hasRightMarkovDerivAt_intervalOfEndpoints
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x : ℝ}
    {α β c d : ℝ → ℝ} {μ : ℝ}
    (hx : x ∈ interior Ω) (hμ : 0 < μ) (hdx : d x = 0)
    (hbound : ∀ t ∈ Ω, |α t| + |β t| ≤ μ)
    (hsep : ∀ t ∈ Ω, 1 ≤ μ * |α t - β t|)
    (hF : RightMarkovDifferentiableAt (intervalOfEndpoints f g) x)
    (heq : ∀ t ∈ Ω ∩ Ioi x, α t * f t + β t * g t = c t + d t)
    (hα : ContinuousOn α (Ω ∩ Ioi x))
    (hβ : ContinuousOn β (Ω ∩ Ioi x))
    (hc : ContinuousOn c (Ω ∩ Ioi x))
    (hd : HasRightDerivAt d 0 x) :
    RightDifferentiableAt f x ∧ RightDifferentiableAt g x := by
  have heq' : ∀ t ∈ Ω ∩ Ioi x,
      α t * (intervalOfEndpoints f g t).fst + β t * (intervalOfEndpoints f g t).snd =
        c t + d t := by
    intro t ht
    rw [fst_intervalOfEndpoints_of_le (hfg t ht.1), snd_intervalOfEndpoints_of_le (hfg t ht.1)]
    exact heq t ht
  obtain ⟨⟨df, hdf⟩, ⟨dg, hdg⟩⟩ :=
    rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt
      hx hμ hdx hbound hsep hF heq' hα hβ hc hd
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  refine ⟨⟨df, hasRightDerivAt_congr_of_eventuallyEq hdf ?_
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))⟩,
    ⟨dg, hasRightDerivAt_congr_of_eventuallyEq hdg ?_
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))⟩⟩
  · filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact fst_intervalOfEndpoints_of_le (hfg t ht)
  · filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact snd_intervalOfEndpoints_of_le (hfg t ht)

/-- **Theorem (`\ref{thm}`, left-hand part, `inter_deriv.tex:219-222`)**:
If `F : ℝ → NonemptyInterval ℝ` admits a left-hand Markov derivative `F'_-(x)` at `x ∈ interior Ω`,
`α(t) F(t).fst + β(t) F(t).snd = c(t) + d(t)` on `Ω ∩ (-∞, x)`, `α, β, c` are continuous on
`Ω ∩ (-∞, x)`, `d(x) = d'_-(x) = 0`, `|α(t)| + |β(t)| ≤ μ`, and `μ |α(t) - β(t)| ≥ 1` on `Ω`,
then `t ↦ (F t).fst` and `t ↦ (F t).snd` admit left-hand derivatives at `x`. -/
theorem leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt
    {F : ℝ → NonemptyInterval ℝ} {Ω : Set ℝ} {x : ℝ}
    {α β c d : ℝ → ℝ} {μ : ℝ}
    (hx : x ∈ interior Ω) (hμ : 0 < μ) (hdx : d x = 0)
    (hbound : ∀ t ∈ Ω, |α t| + |β t| ≤ μ)
    (hsep : ∀ t ∈ Ω, 1 ≤ μ * |α t - β t|)
    (hF : LeftMarkovDifferentiableAt F x)
    (heq : ∀ t ∈ Ω ∩ Iio x, α t * (F t).fst + β t * (F t).snd = c t + d t)
    (hα : ContinuousOn α (Ω ∩ Iio x))
    (hβ : ContinuousOn β (Ω ∩ Iio x))
    (hc : ContinuousOn c (Ω ∩ Iio x))
    (hd : HasLeftDerivAt d 0 x) :
    LeftDifferentiableAt (fun t ↦ (F t).fst) x ∧
      LeftDifferentiableAt (fun t ↦ (F t).snd) x := by
  let Ω' : Set ℝ := Neg.neg ⁻¹' Ω
  have hx' : -x ∈ interior Ω' := by
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    have hneg_x : -(-x) = x := neg_neg x
    exact continuous_neg.continuousAt (x := -x) (hneg_x.symm ▸ hx)
  have hmaps : MapsTo Neg.neg (Ω' ∩ Ioi (-x)) (Ω ∩ Iio x) := fun s hs ↦
    ⟨hs.1, neg_lt.mp hs.2⟩
  have hd' : HasRightDerivAt (fun s ↦ d (-s)) 0 (-x) := by
    rw [hasRightDerivAt_iff_tendsto_slope]
    have hlim := hasLeftDerivAt_iff_tendsto_slope.mp hd
    have hneg_tendsto : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-x)) (𝓝[<] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (continuous_neg.tendsto (-x)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s (hs : -x < s)
        exact neg_lt.mp hs
    have hlim0 : Tendsto (fun s : ℝ ↦ -(slope d x (-s))) (𝓝[>] (-x)) (𝓝 0) := by
      have hcomp := (continuous_neg.tendsto (0 : ℝ)).comp (hlim.comp hneg_tendsto)
      simpa [Function.comp_def] using hcomp
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (_ : -x < s)
    simp only [slope_def_field, neg_neg]
    have heq : s - -x = -(-s - x) := by ring
    rw [heq, div_neg]
  obtain ⟨hf_r, hg_r⟩ := rightDifferentiableAt_endpoints_of_hasRightMarkovDerivAt
    (F := fun s ↦ F (-s)) (Ω := Ω') (x := -x)
    (α := fun s ↦ α (-s)) (β := fun s ↦ β (-s)) (c := fun s ↦ c (-s)) (d := fun s ↦ d (-s))
    hx' hμ (by simp [hdx])
    (fun s hs ↦ hbound (-s) hs)
    (fun s hs ↦ hsep (-s) hs)
    (rightMarkovDifferentiableAt_comp_neg hF)
    (fun s hs ↦ heq (-s) (hmaps hs))
    (hα.comp continuous_neg.continuousOn hmaps)
    (hβ.comp continuous_neg.continuousOn hmaps)
    (hc.comp continuous_neg.continuousOn hmaps)
    hd'
  exact ⟨leftDifferentiableAt_of_rightDifferentiableAt_comp_neg hf_r,
    leftDifferentiableAt_of_rightDifferentiableAt_comp_neg hg_r⟩

/-- **Theorem (`\ref{thm}`, left-hand part on `Ω`, `inter_deriv.tex:219-222`)**:
Formulation for `F(t) = [f(t), g(t)]` defined from `f, g : ℝ → ℝ` with `f(t) ≤ g(t)` on `Ω`. -/
theorem leftDifferentiableAt_of_hasLeftMarkovDerivAt_intervalOfEndpoints
    {f g : ℝ → ℝ} {Ω : Set ℝ} (hfg : ∀ t ∈ Ω, f t ≤ g t) {x : ℝ}
    {α β c d : ℝ → ℝ} {μ : ℝ}
    (hx : x ∈ interior Ω) (hμ : 0 < μ) (hdx : d x = 0)
    (hbound : ∀ t ∈ Ω, |α t| + |β t| ≤ μ)
    (hsep : ∀ t ∈ Ω, 1 ≤ μ * |α t - β t|)
    (hF : LeftMarkovDifferentiableAt (intervalOfEndpoints f g) x)
    (heq : ∀ t ∈ Ω ∩ Iio x, α t * f t + β t * g t = c t + d t)
    (hα : ContinuousOn α (Ω ∩ Iio x))
    (hβ : ContinuousOn β (Ω ∩ Iio x))
    (hc : ContinuousOn c (Ω ∩ Iio x))
    (hd : HasLeftDerivAt d 0 x) :
    LeftDifferentiableAt f x ∧ LeftDifferentiableAt g x := by
  have heq' : ∀ t ∈ Ω ∩ Iio x,
      α t * (intervalOfEndpoints f g t).fst + β t * (intervalOfEndpoints f g t).snd =
        c t + d t := by
    intro t ht
    rw [fst_intervalOfEndpoints_of_le (hfg t ht.1), snd_intervalOfEndpoints_of_le (hfg t ht.1)]
    exact heq t ht
  obtain ⟨⟨df, hdf⟩, ⟨dg, hdg⟩⟩ :=
    leftDifferentiableAt_endpoints_of_hasLeftMarkovDerivAt
      hx hμ hdx hbound hsep hF heq' hα hβ hc hd
  have hΩ_nhds : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
  refine ⟨⟨df, hasLeftDerivAt_congr_of_eventuallyEq hdf ?_
      (fst_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))⟩,
    ⟨dg, hasLeftDerivAt_congr_of_eventuallyEq hdg ?_
      (snd_intervalOfEndpoints_of_le (hfg x (interior_subset hx)))⟩⟩
  · filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact fst_intervalOfEndpoints_of_le (hfg t ht)
  · filter_upwards [nhdsWithin_le_nhds hΩ_nhds] with t ht
    exact snd_intervalOfEndpoints_of_le (hfg t ht)

end Papers.arxiv_2109_04878
