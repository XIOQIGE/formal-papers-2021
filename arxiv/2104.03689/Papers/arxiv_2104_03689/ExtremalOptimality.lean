/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import Papers.arxiv_2104_03689.ExtremalTriples

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# First-, Second-, and Third-Order Optimality Conditions for Positive Extremals

Formalizes Subsection 4.1.1 (`GSWW_arxiv_v2.tex:945–1880`) of Grafke, Scholtes, Wagner, and
Westdickenberg (`arXiv:2104.03689v2`), establishing the first-, second-, and third-order necessary
optimality conditions satisfied by any positive extremal triple `q₀ = (x₀, y₀, z₀)`:

* `extremalUnitDir` (with `extremalUnitDir_def`, `norm_extremalUnitDir`,
  `extremalUnitDir_ne_zero`): unit direction `(x₀ - y₀) / ‖x₀ - y₀‖` along a positive extremal.
* `positiveExtremal_dirDeriv_z0_eq_zero`, `positiveExtremal_optcond2`:
  directional derivative of `u` at `z₀` along `y₀ - x₀` vanishes in arbitrary dimension `d`.
* `positiveExtremal_eq_or_const_on_segment`, `positiveExtremal_u_x0_eq_u_z0`:
  for `2 ≤ d`, either `x₀ = z₀` or `u` is constant on `[z₀, x₀]`, yielding `u(x₀) = u(z₀)` in
  arbitrary dimension `d`.
* `positiveExtremal_secondDirDeriv_z0_eq_zero`,
  `positiveExtremal_secondDirDeriv_z0_eq_zero_general` (`\label{optcond007}`, `\eqref{optcond6}`):
  `(y₀ - x₀) · D²u(z₀) · (y₀ - x₀) = 0` in arbitrary dimension `d`.
* `positiveExtremal_grad_ne_zero`, `positiveExtremal_grad_x0_ne_zero`,
  `positiveExtremal_optcond22_unit_grad_eq` (`\label{optcond22}`, `\eqref{optcond3}`):
  nonvanishing gradients and full unit-gradient alignment at `x₀`, `y₀`, and `z₀` in arbitrary
  dimension `d`.
* `positiveExtremal_optcond12_or_hessian_zero`, `positiveExtremal_optcond12_of_hessian_ne_zero`,
  `positiveExtremal_grad_norm_ne_of_hessian_ne_zero`:
  when `x₀ = z₀` (`t₀ = 1`), either `D²u(z₀)(y₀ - z₀) = 0` and `∇u(y₀) = ∇u(z₀)`, or
  `∇u(z₀) = α • D²u(z₀)(y₀ - z₀)` with `α ≠ 0` and `‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖`.
* `optcond51_of_implication`, `optcond5_of_implication`, `positiveExtremal_optcond51`,
  `positiveExtremal_optcond5` (`\label{optcond51}`, `\eqref{optcond40}`):
  gradient-ratio relations for `t₀ ∈ (0, 1)`.
* `positiveExtremal_optcond13_nonneg`: when `x₀ = z₀`,
  `0 ≤ D³u(z₀)(y₀ - z₀)(y₀ - z₀)(y₀ - z₀)`.

## Formalization notes

Under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and `IsPositiveExtremal` alone, three
unguarded claims in `GSWW_arxiv_v2.tex` for the endpoint case `t₀ = 1` (`x₀ = z₀`) fail in
general:

* `\label{optcond12}` claims linearity between `∇u(z₀)` and `D²u(z₀)(y₀ - z₀)` with a nonzero
  scalar `α`, which fails when `D²u(z₀)(y₀ - z₀) = 0`. Here
  `positiveExtremal_optcond12_or_hessian_zero` proves the unconditional dichotomy, while
  `positiveExtremal_optcond12_of_hessian_ne_zero` assumes `D²u(z₀)(y₀ - z₀) ≠ 0`.
* `\label{optcond22}` claims the strict norm inequality `‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖` when `t₀ = 1`,
  which likewise fails when `D²u(z₀)(y₀ - z₀) = 0` (where `∇u(y₀) = ∇u(z₀)` holds instead). Here
  `positiveExtremal_optcond22_unit_grad_eq` proves unit-gradient alignment `\eqref{optcond3}`
  unconditionally, while `positiveExtremal_grad_norm_ne_of_hessian_ne_zero` assumes
  `D²u(z₀)(y₀ - z₀) ≠ 0`.
* `\label{optcond13}` claims `D³u(z₀)(y₀ - z₀)³ = 0`, whereas the nonpositivity half
  `D³u(z₀)(y₀ - z₀)³ ≤ 0` fails in general under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`,
  and `IsPositiveExtremal`; only `0 ≤ D³u(z₀)(y₀ - z₀)³` is proved in
  `positiveExtremal_optcond13_nonneg`.

These three unguarded claims are refuted explicitly in
`Papers.arxiv_2104_03689.Counterexamples` and documented in `Papers/arxiv_2104_03689/README.md`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

/-! ### Extremal Unit Direction -/

/-- Unit vector `e = (x₀ - y₀) / ‖x₀ - y₀‖` pointing from `y₀` to `x₀`. -/
def extremalUnitDir {d : ℕ}
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖q₀.1 - q₀.2.1‖⁻¹ • (q₀.1 - q₀.2.1)

/-- Definitional unfolding lemma for `extremalUnitDir`. -/
theorem extremalUnitDir_def {d : ℕ}
    (q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    extremalUnitDir q₀ = ‖q₀.1 - q₀.2.1‖⁻¹ • (q₀.1 - q₀.2.1) := rfl

/-- When `q₀.1 ≠ q₀.2.1`, `extremalUnitDir q₀` has unit norm. -/
theorem norm_extremalUnitDir {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hne : q₀.1 ≠ q₀.2.1) : ‖extremalUnitDir q₀‖ = 1 := by
  have hpos : 0 < ‖q₀.1 - q₀.2.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [extremalUnitDir, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- When `q₀.1 ≠ q₀.2.1`, `extremalUnitDir q₀` is nonzero. -/
theorem extremalUnitDir_ne_zero {d : ℕ}
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hne : q₀.1 ≠ q₀.2.1) : extremalUnitDir q₀ ≠ 0 := by
  intro h0; have h1 := norm_extremalUnitDir hne; rw [h0, norm_zero] at h1; norm_num at h1

private lemma hasDerivAt_line {d : ℕ} (a w : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a + s • w) w s₀ := by
  simpa using ((hasDerivAt_id s₀).smul_const w).const_add a

private lemma hasDerivAt_seg {d : ℕ} (a b : EuclideanSpace ℝ (Fin d)) (s₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • a + s • b) (b - a) s₀ :=
  ((((hasDerivAt_id s₀).const_sub 1).smul_const a).add
    ((hasDerivAt_id s₀).smul_const b)).congr_deriv (by module)

private lemma tendsto_coeff_of_seq {d : ℕ}
    {seq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    {x₀ y₀ z₀ : EuclideanSpace ℝ (Fin d)} {t₀ : ℝ} (hxy_ne : x₀ ≠ y₀) (ht₀_pos : 0 < t₀)
    (hz₀ : z₀ = t₀ • x₀ + (1 - t₀) • y₀)
    (hx_lim : Tendsto (fun k ↦ (seq k).1) atTop (nhds x₀))
    (hy_lim : Tendsto (fun k ↦ (seq k).2.1) atTop (nhds y₀))
    (hz_lim : Tendsto (fun k ↦ (seq k).2.2) atTop (nhds z₀))
    {tseq : ℕ → ℝ} (htseq_pos : ∀ k, 0 < tseq k)
    (htseq_eq : ∀ k, (seq k).2.2 = tseq k • (seq k).1 + (1 - tseq k) • (seq k).2.1) :
    Tendsto tseq atTop (nhds t₀) := by
  have hL_pos : 0 < ‖x₀ - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy_ne)
  have hnorm_zy : ‖z₀ - y₀‖ = t₀ * ‖x₀ - y₀‖ := by
    rw [show z₀ - y₀ = t₀ • (x₀ - y₀) by rw [hz₀]; module, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht₀_pos]
  have hdiv_lim : Tendsto
      ((fun k ↦ ‖(seq k).2.2 - (seq k).2.1‖) / fun k ↦ ‖(seq k).1 - (seq k).2.1‖)
      atTop (nhds t₀) := by
    have h := (hz_lim.sub hy_lim).norm.div (hx_lim.sub hy_lim).norm hL_pos.ne'
    rwa [hnorm_zy, mul_div_cancel_right₀ _ hL_pos.ne'] at h
  have hev_eq : ∀ᶠ k in atTop,
      tseq k = ‖(seq k).2.2 - (seq k).2.1‖ / ‖(seq k).1 - (seq k).2.1‖ := by
    filter_upwards [(hx_lim.sub hy_lim).eventually_ne (sub_ne_zero.mpr hxy_ne)] with k hne_k
    have hsub : (seq k).2.2 - (seq k).2.1 = tseq k • ((seq k).1 - (seq k).2.1) := by
      rw [htseq_eq k]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (htseq_pos k),
      mul_div_cancel_right₀ (tseq k) (norm_ne_zero_iff.mpr hne_k)]
  exact hdiv_lim.congr' (hev_eq.mono fun _ h ↦ h.symm)

/-! ### First-Order Optimality Along the Extremal Direction -/

private lemma positiveExtremal_collinear_setup {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    q₀.2.1 ∈ superlevelSet p u c_star ∧ q₀.2.2 ∈ superlevelSet p u c_star ∧
    q₀.1 ∈ superlevelSet p u c_star ∧ q₀.1 ≠ q₀.2.1 ∧ 0 < ‖q₀.1 - q₀.2.1‖ ∧
    ∃ t₀ ∈ Set.Ioc (0 : ℝ) 1, q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1 := by
  obtain ⟨hy, hz, hx⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  have hne := positiveExtremal_x0_ne_y0 hq₀
  rcases hq₀.2.2.2.2.1 with ⟨t₀, ht₀, hcomb⟩
  exact ⟨hy, hz, hx, hne, norm_pos_iff.mpr (sub_ne_zero.mpr hne),
    t₀, positiveExtremal_t0_mem_Ioc hq₀ ht₀ hcomb, hcomb⟩

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)`, the directional derivative of `u` at `z₀`
along `extremalUnitDir q₀` vanishes. -/
theorem positiveExtremal_dirDeriv_z0_eq_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : fderiv ℝ u q₀.2.2 (extremalUnitDir q₀) = 0 := by
  have hopen := isOpen_fundamentalCube d p
  obtain ⟨hy₀_mem, hz₀_mem, hx₀_mem, hxy_ne, hL_pos, t₀, ht₀Ioc, hz₀_comb⟩ :=
    positiveExtremal_collinear_setup hu hH1 hq₀
  have he_dir : q₀.1 - q₀.2.1 = ‖q₀.1 - q₀.2.1‖ • extremalUnitDir q₀ := by
    simp [extremalUnitDir, smul_smul, mul_inv_cancel₀ hL_pos.ne']
  by_cases hxz : q₀.1 = q₀.2.2
  · let g : ℝ → ℝ := fun s ↦ u ((1 - s) • q₀.2.1 + s • q₀.1)
    have hg_min : ∀ s ∈ Set.Ioo (0 : ℝ) 1, g 1 ≤ g s := by
      intro s hs; by_contra hlt; push Not at hlt
      have h1_val : g 1 = u q₀.1 := by simp [g]
      rw [h1_val] at hlt
      have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1, q₀.2.1, (1 - s) • q₀.2.1 + s • q₀.1)
        ⟨hx₀_mem, hy₀_mem, ⟨s, hs, add_comm _ _⟩, hlt⟩
      rw [tripleGap_apply, tripleGap_apply, ← hxz] at hgap; linarith
    have hg_deriv_at : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt g (fderiv ℝ u ((1 - s) • q₀.2.1 + s • q₀.1) (q₀.1 - q₀.2.1)) s := fun s hs ↦ by
      have hpt_cube : (1 - s) • q₀.2.1 + s • q₀.1 ∈ fundamentalCube d p :=
        convex_fundamentalCube d p hy₀_mem.1 hx₀_mem.1 (sub_nonneg.mpr hs.2) hs.1
          (sub_add_cancel 1 s)
      exact ((hu.1.contDiffAt (hopen.mem_nhds hpt_cube)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_seg q₀.2.1 q₀.1 s)
    have hderiv_le : fderiv ℝ u q₀.1 (q₀.1 - q₀.2.1) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hd1 := hg_deriv_at 1 ⟨zero_le_one, le_rfl⟩
      simp only [sub_self, zero_smul, one_smul, zero_add] at hd1
      let seq_t : ℕ → ℝ := fun n ↦ -1 / ((n : ℝ) + 2)
      have hseq_tend : Tendsto seq_t atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (nhds 0) := by
          simpa [Function.comp_def, Nat.cast_add, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)]
            using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        simpa [seq_t, neg_div] using h1.neg
      have hseq_ne : ∀ n : ℕ, seq_t n ≠ 0 := fun n ↦ by
        simp only [seq_t]; have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        linarith [div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) this]
      have hslope_tend := hd1.tendsto_slope_zero.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hseq_tend, Eventually.of_forall hseq_ne⟩)
      have hslope_nonpos : ∀ n : ℕ, (seq_t n)⁻¹ • (g (1 + seq_t n) - g 1) ≤ 0 := fun n ↦ by
        have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hmem : 1 + seq_t n ∈ Set.Ioo (0 : ℝ) 1 := by
          simp only [seq_t, Set.mem_Ioo]
          have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr (by linarith)
          have hneg : -1 / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos (by norm_num) hn_pos
          rw [neg_div] at hneg ⊢; exact ⟨by linarith, by linarith⟩
        have hinv_neg : (seq_t n)⁻¹ < 0 := inv_neg''.mpr (by
          simp only [seq_t]; exact div_neg_of_neg_of_pos (by norm_num) hn_pos)
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg hinv_neg.le (sub_nonneg.mpr (hg_min _ hmem))
      linarith [le_of_tendsto' hslope_tend hslope_nonpos]
    obtain ⟨seq, hseq_adm, hseq_lim, _⟩ := hq₀.1
    have hx_lim := (continuous_fst.tendsto _).comp hseq_lim
    have hy_lim := ((continuous_fst.comp continuous_snd).tendsto _).comp hseq_lim
    have hz_lim : Tendsto (fun k ↦ (seq k).2.2) atTop (nhds q₀.1) :=
      hxz ▸ ((continuous_snd.comp continuous_snd).tendsto _).comp hseq_lim
    choose tseq htseq_mem htseq_eq using fun k ↦ (hseq_adm k).2.2.1
    have ht_lim : Tendsto tseq atTop (nhds 1) :=
      tendsto_coeff_of_seq hxy_ne zero_lt_one (by simp) hx_lim hy_lim hz_lim
        (fun k ↦ (htseq_mem k).1) htseq_eq
    have hex_rk : ∀ k : ℕ, ∃ r ∈ Set.Ioo (tseq k) 1,
        0 < fderiv ℝ u ((1 - r) • (seq k).2.1 + r • (seq k).1)
          ((seq k).1 - (seq k).2.1) := fun k ↦ by
      let gk : ℝ → ℝ := fun s ↦ u ((1 - s) • (seq k).2.1 + s • (seq k).1)
      have hgk_deriv : ∀ s ∈ Set.Icc (tseq k) 1,
          HasDerivAt gk (fderiv ℝ u ((1 - s) • (seq k).2.1 + s • (seq k).1)
            ((seq k).1 - (seq k).2.1)) s := fun s hs ↦ by
        have hpt_cube : (1 - s) • (seq k).2.1 + s • (seq k).1 ∈ fundamentalCube d p :=
          convex_fundamentalCube d p (hseq_adm k).2.1.1 (hseq_adm k).1.1 (sub_nonneg.mpr hs.2)
            (le_trans (htseq_mem k).1.le hs.1) (sub_add_cancel 1 s)
        exact ((hu.1.contDiffAt (hopen.mem_nhds hpt_cube)).differentiableAt
          (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_seg (seq k).2.1 (seq k).1 s)
      obtain ⟨r, hr, hslp⟩ := exists_hasDerivAt_eq_slope gk
        (fun s ↦ fderiv ℝ u ((1 - s) • (seq k).2.1 + s • (seq k).1) ((seq k).1 - (seq k).2.1))
        (htseq_mem k).2 (fun s hs ↦ (hgk_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hgk_deriv s (Ioo_subset_Icc_self hs))
      refine ⟨r, hr, ?_⟩
      have hgk1 : gk 1 = u (seq k).1 := by simp [gk]
      have hgkt : gk (tseq k) = u (seq k).2.2 := by simp only [gk, htseq_eq k, add_comm]
      rw [hgk1, hgkt] at hslp; rw [hslp]
      exact div_pos (sub_pos.mpr (hseq_adm k).2.2.2) (sub_pos.mpr (htseq_mem k).2)
    choose rseq hrseq_mem hrseq_pos using hex_rk
    have hr_lim : Tendsto rseq atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lim tendsto_const_nhds
        (fun k ↦ (hrseq_mem k).1.le) (fun k ↦ (hrseq_mem k).2.le)
    have hpt_lim : Tendsto (fun k ↦ (1 - rseq k) • (seq k).2.1 + rseq k • (seq k).1)
        atTop (nhds q₀.1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hr_lim).smul hy_lim).add
        (hr_lim.smul hx_lim)
    have hfd_cont : ContinuousAt (fderiv ℝ u) q₀.1 :=
      ((hu.1.contDiffAt (hopen.mem_nhds hx₀_mem.1)).fderiv_right (m := 1) (by simp)).continuousAt
    have hpair_lim := (hfd_cont.tendsto.comp hpt_lim).prodMk_nhds (hx_lim.sub hy_lim)
    have hderiv_ge : 0 ≤ fderiv ℝ u q₀.1 (q₀.1 - q₀.2.1) :=
      ge_of_tendsto' ((isBoundedBilinearMap_apply.continuous.tendsto _).comp hpair_lim)
        fun k ↦ (hrseq_pos k).le
    have hzero : fderiv ℝ u q₀.1 (q₀.1 - q₀.2.1) = 0 := le_antisymm hderiv_le hderiv_ge
    rw [← hxz, extremalUnitDir, map_smul, hzero, smul_zero]
  · have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀Ioc.2 fun ht1 ↦ hxz (by simp [hz₀_comb, ht1])
    let d₁ : ℝ := t₀ * ‖q₀.1 - q₀.2.1‖
    let d₂ : ℝ := (1 - t₀) * ‖q₀.1 - q₀.2.1‖
    have hd₁ : 0 < d₁ := mul_pos ht₀Ioc.1 hL_pos
    have hd₂ : 0 < d₂ := mul_pos (sub_pos.mpr ht₀_lt) hL_pos
    have hmin : IsLocalMin (fun s : ℝ ↦ u (q₀.2.2 + s • extremalUnitDir q₀)) 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hd₁ hd₂)] with s hs
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hs
      simp only [zero_smul, add_zero]; by_contra hlt; push Not at hlt
      let t' : ℝ := (d₁ + s) / ‖q₀.1 - q₀.2.1‖
      have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := by
        have hs1 : -d₁ < s := lt_of_le_of_lt (neg_le_neg (min_le_left d₁ d₂)) hs.1
        have hs2 : s < d₂ := lt_of_lt_of_le hs.2 (min_le_right d₁ d₂)
        have hd_sum : d₁ + d₂ = ‖q₀.1 - q₀.2.1‖ := by simp only [d₁, d₂]; ring
        refine ⟨div_pos (by linarith) hL_pos, (div_lt_one hL_pos).mpr (by linarith)⟩
      have hz'_eq : q₀.2.2 + s • extremalUnitDir q₀ = t' • q₀.1 + (1 - t') • q₀.2.1 := by
        have hz₀_shift : q₀.2.2 = q₀.2.1 + d₁ • extremalUnitDir q₀ := by
          have : q₀.2.2 - q₀.2.1 = t₀ • (q₀.1 - q₀.2.1) := by rw [hz₀_comb]; module
          rw [← sub_eq_iff_eq_add', this, he_dir, smul_smul]
        calc q₀.2.2 + s • extremalUnitDir q₀
            = q₀.2.1 + (d₁ + s) • extremalUnitDir q₀ := by rw [hz₀_shift, add_assoc, ← add_smul]
          _ = q₀.2.1 + t' • (q₀.1 - q₀.2.1) := by
                rw [he_dir, smul_smul]; congr 2; simp only [t']; field_simp [hL_pos.ne']
          _ = t' • q₀.1 + (1 - t') • q₀.2.1 := by module
      have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1, q₀.2.1, q₀.2.2 + s • extremalUnitDir q₀)
        ⟨hx₀_mem, hy₀_mem, ⟨t', ht'_mem, hz'_eq⟩, lt_of_lt_of_le hlt hq₀.2.2.2.2.2.1⟩
      rw [tripleGap_apply, tripleGap_apply] at hgap; linarith
    have hdiff := (hu.1.contDiffAt (hopen.mem_nhds hz₀_mem.1)).differentiableAt (by simp)
    have hfd0 : HasFDerivAt u (fderiv ℝ u q₀.2.2) (q₀.2.2 + (0 : ℝ) • extremalUnitDir q₀) := by
      simpa using hdiff.hasFDerivAt
    exact hmin.hasDerivAt_eq_zero (hfd0.comp_hasDerivAt 0 (hasDerivAt_line q₀.2.2 _ 0))

/-! ### Constancy Along the Segment and Second-Order Optimality at `z₀` -/

/-- In dimension `2 ≤ d`, there cannot exist `d₂ > 0` such that
`z₀ + d₂ • e ∈ superlevelSet p u c_star` and `u(z₀) < u(z₀ + d₂ • e)`, since rotating and
rescaling the segment `[y₀, z₀ + d₂ • e]` around `z₀` makes `y₀` a local maximum of `u`,
contradicting `y₀ ≠ 0`. -/
private theorem false_of_exists_pos_gt_along_ray {d : ℕ} (hd : 2 ≤ d) {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {d₂ : ℝ} (hd₂ : 0 < d₂)
    (hx_mem : q₀.2.2 + d₂ • extremalUnitDir q₀ ∈ superlevelSet p u c_star)
    (hx_gt : u q₀.2.2 < u (q₀.2.2 + d₂ • extremalUnitDir q₀)) : False := by
  have hopen := isOpen_fundamentalCube d p
  have hS_open := isOpen_superlevelSet hu.1.continuousOn c_star
  obtain ⟨hy₀_mem, _, _, hxy_ne, hL_pos, t₀, ht₀Ioc, hz₀_comb⟩ :=
    positiveExtremal_collinear_setup hu hH1 hq₀
  have hyz_ne : q₀.2.1 ≠ q₀.2.2 := positiveExtremal_y0_ne_z0 hq₀
  have hy₀_ne_zero : q₀.2.1 ≠ 0 := positiveExtremal_y0_ne_zero hu hH1 hq₀
  let e : EuclideanSpace ℝ (Fin d) := extremalUnitDir q₀
  have he_norm : ‖e‖ = 1 := norm_extremalUnitDir hxy_ne
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
    lt_of_lt_of_le Nat.zero_lt_two (by simpa [finrank_euclideanSpace] using hd)
  let d₁ : ℝ := t₀ * ‖q₀.1 - q₀.2.1‖
  have hd₁ : 0 < d₁ := mul_pos ht₀Ioc.1 hL_pos
  have hzy_eq : q₀.2.2 - q₀.2.1 = d₁ • e := by
    rw [show q₀.2.2 - q₀.2.1 = t₀ • (q₀.1 - q₀.2.1) by rw [hz₀_comb]; module]
    dsimp only [e, extremalUnitDir]; rw [smul_smul]; congr 1; field_simp [hL_pos.ne']; rfl
  let X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ q₀.2.2 + d₂ • (‖q₀.2.2 - y‖⁻¹ • (q₀.2.2 - y))
  have hX_y₀ : X q₀.2.1 = q₀.2.2 + d₂ • e := by
    simp only [X, hzy_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hd₁, he_norm, mul_one, smul_smul]
    rw [mul_assoc, inv_mul_cancel₀ hd₁.ne', mul_one]
  have hX_cont : ContinuousAt X q₀.2.1 := by
    have hsub : ContinuousAt (fun y ↦ q₀.2.2 - y) q₀.2.1 :=
      (continuous_const.sub continuous_id).continuousAt
    exact continuousAt_const.add (((hsub.norm.inv₀ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr hyz_ne.symm))).smul hsub).const_smul d₂)
  have hx_gt' : u q₀.2.2 < u (X q₀.2.1) := by rwa [hX_y₀]
  have hX_gt_z : ∀ᶠ y in 𝓝 q₀.2.1, u q₀.2.2 < u (X y) :=
    ((hu.1.continuousOn.continuousAt (hopen.mem_nhds (hX_y₀ ▸ hx_mem.1))).comp
      hX_cont).eventually (Ioi_mem_nhds hx_gt')
  have hy_ne_z : ∀ᶠ y in 𝓝 q₀.2.1, q₀.2.2 - y ≠ 0 :=
    (continuous_const.sub continuous_id).continuousAt.eventually_ne (sub_ne_zero.mpr hyz_ne.symm)
  have hmax : IsLocalMax u q₀.2.1 := by
    filter_upwards [hX_cont.preimage_mem_nhds (hX_y₀ ▸ hS_open.mem_nhds hx_mem),
      hX_gt_z, hS_open.mem_nhds hy₀_mem, hy_ne_z] with y hX_S hX_gt' hy_S hyz_k
    have hny_pos : 0 < ‖q₀.2.2 - y‖ := norm_pos_iff.mpr hyz_k
    let τ : ℝ := ‖q₀.2.2 - y‖ / (d₂ + ‖q₀.2.2 - y‖)
    have hτ_mem : τ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨div_pos hny_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hz₀_comb' : q₀.2.2 = τ • X y + (1 - τ) • y := by
      have hden : d₂ + ‖q₀.2.2 - y‖ ≠ 0 := by linarith
      have hc : (1 - τ) - τ * (d₂ * ‖q₀.2.2 - y‖⁻¹) = 0 := by
        simp only [τ]; field_simp [hny_pos.ne', hden]; ring
      simp only [X, smul_add, smul_smul]
      calc q₀.2.2 = (τ + (1 - τ)) • q₀.2.2 + ((1 - τ) - τ * (d₂ * ‖q₀.2.2 - y‖⁻¹)) •
            (y - q₀.2.2) := by rw [add_sub_cancel, hc, one_smul, zero_smul, add_zero]
        _ = _ := by module
    have hgap := hq₀.2.2.2.2.2.2.2 (X y, y, q₀.2.2) ⟨hX_S, hy_S, ⟨τ, hτ_mem, hz₀_comb'⟩, hX_gt'⟩
    rw [tripleGap_apply, tripleGap_apply] at hgap; linarith
  have hfd_ne : fderiv ℝ u q₀.2.1 ≠ 0 := by
    rw [ne_eq, hu.2.2.2.2.2.2 q₀.2.1 hy₀_mem.1]
    rintro (h0 | hmin_all); · exact hy₀_ne_zero h0
    · obtain ⟨y_low, hy_low_cube, _⟩ := hH1.2.1; linarith [hmin_all y_low hy_low_cube, hy₀_mem.2]
  exact False.elim (by have := hdim_pos.ne; exact hfd_ne hmax.fderiv_eq_zero)

/-- In dimension `2 ≤ d`, for any positive extremal `q₀ = (x₀, y₀, z₀)`, either `x₀ = z₀` or `u`
is constant on the line segment `[z₀, x₀]`. -/
theorem positiveExtremal_eq_or_const_on_segment {d : ℕ} (hd : 2 ≤ d) {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    q₀.1 = q₀.2.2 ∨ ∀ s ∈ Set.Icc (0 : ℝ) 1, u ((1 - s) • q₀.2.2 + s • q₀.1) = u q₀.2.2 := by
  by_cases hxz : q₀.1 = q₀.2.2; · exact Or.inl hxz
  · right
    obtain ⟨hy₀_mem, hz₀_mem, hx₀_mem, _, hL_pos, t₀, ht₀Ioc, hz₀_comb⟩ :=
      positiveExtremal_collinear_setup hu hH1 hq₀
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀Ioc.2 fun ht1 ↦ hxz (by simp [hz₀_comb, ht1])
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos; · simp
    · let xtilde : EuclideanSpace ℝ (Fin d) := (1 - s) • q₀.2.2 + s • q₀.1
      have hxt_in_S : xtilde ∈ superlevelSet p u c_star :=
        hH1.2.2.1 hz₀_mem hx₀_mem (sub_nonneg.mpr hs.2) hs_pos.le (sub_add_cancel 1 s)
      rcases lt_trichotomy (u xtilde) (u q₀.2.2) with hlt | heq | hgt
      · exfalso
        have hs_lt : s < 1 := lt_of_le_of_ne hs.2 fun hs1 ↦ by
          have h1 : xtilde = q₀.1 := by simp [xtilde, hs1]
          rw [h1] at hlt; linarith [hq₀.2.2.2.2.2.1]
        let t' : ℝ := t₀ + s * (1 - t₀)
        have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := by
          have : 1 - t' = (1 - s) * (1 - t₀) := by simp only [t']; ring
          have : 0 < (1 - s) * (1 - t₀) := mul_pos (sub_pos.mpr hs_lt) (sub_pos.mpr ht₀_lt)
          exact ⟨by nlinarith [ht₀Ioc.1, sub_pos.mpr ht₀_lt], by linarith⟩
        have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1, q₀.2.1, xtilde)
          ⟨hx₀_mem, hy₀_mem, ⟨t', ht'_mem, by simp only [xtilde, hz₀_comb, t']; module⟩,
            lt_of_lt_of_le hlt hq₀.2.2.2.2.2.1⟩
        rw [tripleGap_apply, tripleGap_apply] at hgap; linarith
      · exact heq
      · exfalso
        let d₂ : ℝ := s * (1 - t₀) * ‖q₀.1 - q₀.2.1‖
        have hd₂ : 0 < d₂ := mul_pos (mul_pos hs_pos (sub_pos.mpr ht₀_lt)) hL_pos
        have hxt_ray : xtilde = q₀.2.2 + d₂ • extremalUnitDir q₀ := by
          rw [← sub_eq_iff_eq_add',
            show xtilde - q₀.2.2 = (s * (1 - t₀)) • (q₀.1 - q₀.2.1) by
              simp only [xtilde, hz₀_comb]; module, extremalUnitDir, smul_smul]
          congr 1; simp only [d₂]; field_simp [hL_pos.ne']
        exact false_of_exists_pos_gt_along_ray hd hu hH1 hq₀ hd₂
          (hxt_ray ▸ hxt_in_S) (hxt_ray ▸ hgt)

/-- In dimension `2 ≤ d`, for any positive extremal `q₀ = (x₀, y₀, z₀)`, the second directional
derivative of `u` at `z₀` along `extremalUnitDir q₀` vanishes: `∂_e² u(z₀) = 0`. -/
theorem positiveExtremal_secondDirDeriv_z0_eq_zero {d : ℕ} (hd : 2 ≤ d) {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    fderiv ℝ (fderiv ℝ u) q₀.2.2 (extremalUnitDir q₀) (extremalUnitDir q₀) = 0 := by
  have hopen := isOpen_fundamentalCube d p
  have hS_open := isOpen_superlevelSet hu.1.continuousOn c_star
  obtain ⟨hy₀_mem, hz₀_mem, hx₀_mem, hxy_ne, hL_pos, t₀, ht₀Ioc, hz₀_comb⟩ :=
    positiveExtremal_collinear_setup hu hH1 hq₀
  let e : EuclideanSpace ℝ (Fin d) := extremalUnitDir q₀
  have hfirst : fderiv ℝ u q₀.2.2 e = 0 := positiveExtremal_dirDeriv_z0_eq_zero hu hH1 hq₀
  let g : ℝ → ℝ := fun s ↦ u (q₀.2.2 + s • e)
  obtain ⟨r_ball, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS_open q₀.2.2 hz₀_mem
  have hg_deriv : ∀ s ∈ Metric.ball (0 : ℝ) r_ball,
      HasDerivAt g (fderiv ℝ u (q₀.2.2 + s • e) e) s := fun s hs ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    have hpt_ball : q₀.2.2 + s • e ∈ Metric.ball q₀.2.2 r_ball := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        norm_extremalUnitDir hxy_ne, mul_one]; exact hs
    exact ((hu.1.contDiffAt (hopen.mem_nhds (hr_sub hpt_ball).1)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_line q₀.2.2 e s)
  have hg'_deriv : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (q₀.2.2 + s • e) e)
      (fderiv ℝ (fderiv ℝ u) q₀.2.2 e e) 0 := by
    have hcd1 := (hu.1.contDiffAt (hopen.mem_nhds hz₀_mem.1)).fderiv_right (m := 1) (by simp)
    have hfd_at : HasFDerivAt (fun x ↦ fderiv ℝ u x e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) q₀.2.2)) q₀.2.2 :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp q₀.2.2
        (hcd1.differentiableAt (by simp)).hasFDerivAt
    have hfd0 : HasFDerivAt (fun x ↦ fderiv ℝ u x e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) q₀.2.2))
        (q₀.2.2 + (0 : ℝ) • e) := by simpa using hfd_at
    exact hfd0.comp_hasDerivAt 0 (hasDerivAt_line q₀.2.2 e 0)
  have hnonneg : 0 ≤ fderiv ℝ (fderiv ℝ u) q₀.2.2 e e := by
    by_contra hneg; push Not at hneg
    have hlim := hg'_deriv.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero, hfirst, sub_zero] at hlim
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds hneg)))
    let d₁ : ℝ := t₀ * ‖q₀.1 - q₀.2.1‖
    have hd₁ : 0 < d₁ := mul_pos ht₀Ioc.1 hL_pos
    let h : ℝ := min (min (δ₁ / 2) (r_ball / 2)) (d₁ / 2)
    have hh_pos : 0 < h := lt_min (lt_min (half_pos hδ₁_pos) (half_pos hr_pos)) (half_pos hd₁)
    have hs_ball_left : ∀ s ∈ Set.Icc (-h) 0, s ∈ Metric.ball (0 : ℝ) r_ball := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      have h1 : h ≤ r_ball / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmono : StrictMonoOn g (Set.Icc (-h) 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc (-h) 0)
        (fun s hs ↦ (hg_deriv s (hs_ball_left s hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg_deriv s (hs_ball_left s (Ioo_subset_Icc_self hs))).deriv]
      have hs_δ : dist s 0 < δ₁ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        have h1 : h ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hprod := hδ₁ hs_δ hs.2.ne
      rw [smul_eq_mul] at hprod; have hsinv : s⁻¹ < 0 := inv_neg''.mpr hs.2; nlinarith
    have hlt_z : u (q₀.2.2 + (-h) • e) < u q₀.2.2 := by
      simpa [g] using hmono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    let t' : ℝ := (d₁ - h) / ‖q₀.1 - q₀.2.1‖
    have ht'_mem : t' ∈ Set.Ioo (0 : ℝ) 1 := by
      have hh_lt_d₁ : h < d₁ := by linarith [min_le_right (min (δ₁ / 2) (r_ball / 2)) (d₁ / 2)]
      have hd₁_le : d₁ ≤ ‖q₀.1 - q₀.2.1‖ := mul_le_of_le_one_left hL_pos.le ht₀Ioc.2
      exact ⟨div_pos (by linarith) hL_pos, (div_lt_one hL_pos).mpr (by linarith)⟩
    have hz'_comb : q₀.2.2 + (-h) • e = t' • q₀.1 + (1 - t') • q₀.2.1 := by
      have hz₀_shift : q₀.2.2 = q₀.2.1 + d₁ • e := by
        rw [← sub_eq_iff_eq_add',
          show q₀.2.2 - q₀.2.1 = t₀ • (q₀.1 - q₀.2.1) by rw [hz₀_comb]; module]
        dsimp only [e, extremalUnitDir]; rw [smul_smul]; congr 1; field_simp [hL_pos.ne']; rfl
      rw [hz₀_shift, add_assoc, ← add_smul, show d₁ + -h = d₁ - h by ring]
      dsimp only [e, extremalUnitDir]; rw [smul_smul,
        show (d₁ - h) * ‖q₀.1 - q₀.2.1‖⁻¹ = t' by simp only [t', div_eq_mul_inv]]; module
    have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1, q₀.2.1, q₀.2.2 + (-h) • e)
      ⟨hx₀_mem, hy₀_mem, ⟨t', ht'_mem, hz'_comb⟩, lt_of_lt_of_le hlt_z hq₀.2.2.2.2.2.1⟩
    rw [tripleGap_apply, tripleGap_apply] at hgap; linarith
  have hnonpos : fderiv ℝ (fderiv ℝ u) q₀.2.2 e e ≤ 0 := by
    by_contra hpos; push Not at hpos
    have hlim := hg'_deriv.tendsto_slope_zero
    simp only [zero_add, zero_smul, add_zero, hfirst, sub_zero] at hlim
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hpos)))
    let d₂ : ℝ := min (δ₂ / 2) (r_ball / 2)
    have hd₂ : 0 < d₂ := lt_min (half_pos hδ₂_pos) (half_pos hr_pos)
    have hs_ball_right : ∀ s ∈ Set.Icc 0 d₂, s ∈ Metric.ball (0 : ℝ) r_ball := fun s hs ↦ by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hs.1], by linarith [hs.2, min_le_right (δ₂ / 2) (r_ball / 2)]⟩
    have hmono : StrictMonoOn g (Set.Icc 0 d₂) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 d₂)
        (fun s hs ↦ (hg_deriv s (hs_ball_right s hs)).continuousAt.continuousWithinAt) fun s hs ↦ ?_
      rw [interior_Icc] at hs; rw [(hg_deriv s (hs_ball_right s (Ioo_subset_Icc_self hs))).deriv]
      have hs_δ : dist s 0 < δ₂ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2, min_le_left (δ₂ / 2) (r_ball / 2)]⟩
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hs.1)).mp (hδ₂ hs_δ hs.1.ne')
    have hgt_z : u q₀.2.2 < u (q₀.2.2 + d₂ • e) := by
      simpa [g] using hmono ⟨le_rfl, hd₂.le⟩ ⟨hd₂.le, le_rfl⟩ hd₂
    have hd₂_in : q₀.2.2 + d₂ • e ∈ superlevelSet p u c_star := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hd₂, norm_extremalUnitDir hxy_ne, mul_one]
      linarith [min_le_right (δ₂ / 2) (r_ball / 2)]
    exact false_of_exists_pos_gt_along_ray hd hu hH1 hq₀ hd₂ hd₂_in hgt_z
  exact le_antisymm hnonpos hnonneg

/-! ### Gradient Nonvanishing at `y₀` and `z₀` -/

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)`, both gradients `fderiv ℝ u y₀` and
`fderiv ℝ u z₀` are nonzero. -/
theorem positiveExtremal_grad_ne_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : fderiv ℝ u q₀.2.1 ≠ 0 ∧ fderiv ℝ u q₀.2.2 ≠ 0 := by
  obtain ⟨hy₀_mem, hz₀_mem, _⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  obtain ⟨y_low, hy_low_cube, hy_low_lt⟩ := hH1.2.1
  have hy₀_ne : q₀.2.1 ≠ 0 := positiveExtremal_y0_ne_zero hu hH1 hq₀
  have hz₀_ne : q₀.2.2 ≠ 0 := fun hz0 ↦ by
    have hy₀_lt_0 := hu.2.2.1 q₀.2.1 hy₀_mem.1 hy₀_ne
    have hgap : 0 < u q₀.2.1 - u q₀.2.2 := hq₀.2.2.2.2.2.2.1; rw [hz0] at hgap; linarith
  refine ⟨?_, ?_⟩
  · rw [ne_eq, hu.2.2.2.2.2.2 q₀.2.1 hy₀_mem.1]
    rintro (h0 | hmin); · exact hy₀_ne h0
    · linarith [hmin y_low hy_low_cube, hy₀_mem.2]
  · rw [ne_eq, hu.2.2.2.2.2.2 q₀.2.2 hz₀_mem.1]
    rintro (h0 | hmin); · exact hz₀_ne h0
    · linarith [hmin y_low hy_low_cube, hz₀_mem.2]

/-! ### Dimension-Free First- and Second-Order Optimality Conditions -/

/-- Any positive extremal for a Steiner-symmetric function forces `2 ≤ d`, since in `d = 0`
all points coincide and in `d = 1` Steiner symmetry forces every superlevel set to be an interval
so `tripleGap u q ≤ 0` for all admissible triples. -/
private lemma two_le_dim_of_positiveExtremal {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) : 2 ≤ d := by
  by_contra hlt
  rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
  · exact positiveExtremal_x0_ne_y0 hq₀ (PiLp.ext fun i ↦ Fin.elim0 i)
  · let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hval : ∀ x ∈ fundamentalCube 1 p, u x = u (|x 0| • e) := fun x hx ↦ by
      have hx_eq : x = x 0 • e := PiLp.ext fun i ↦ by fin_cases i; simp [e]
      by_cases h0 : 0 ≤ x 0
      · rw [abs_of_nonneg h0, ← hx_eq]
      · push Not at h0; rw [abs_of_neg h0, ← hu.2.1 0 x hx]
        exact congrArg u (PiLp.ext fun i ↦ by fin_cases i; simp [e])
    have hmono : ∀ a b, a ∈ fundamentalCube 1 p → b ∈ fundamentalCube 1 p →
        |a 0| < |b 0| → u b < u a := fun a b ha hb hlt ↦ by
      rw [hval a ha, hval b hb]
      exact hu.2.2.2.1 e he |a 0| |b 0| (abs_nonneg _) hlt
        (fun i ↦ by fin_cases i; simpa [e, abs_abs] using hb 0)
    have hadm_nonpos : ∀ q ∈ AdmissibleTriples p u c_star, tripleGap u q ≤ 0 := by
      rintro q ⟨hx, hy, ⟨t, ht, hz⟩, huzx⟩
      have hz_cube : q.2.2 ∈ fundamentalCube 1 p :=
        hz ▸ convex_fundamentalCube 1 p hx.1 hy.1 ht.1.le (sub_nonneg.mpr ht.2.le)
          (add_sub_cancel t 1)
      have hxz_lt : |q.1 0| < |q.2.2 0| := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt'
        · have : u q.2.2 = u q.1 := by rw [hval q.2.2 hz_cube, hval q.1 hx.1, heq]
          linarith
        · linarith [hmono q.2.2 q.1 hz_cube hx.1 hlt']
      have htri : |q.2.2 0| ≤ t * |q.1 0| + (1 - t) * |q.2.1 0| := by
        rw [show q.2.2 0 = t * q.1 0 + (1 - t) * q.2.1 0 by simp [hz]]
        calc |t * q.1 0 + (1 - t) * q.2.1 0|
            ≤ |t * q.1 0| + |(1 - t) * q.2.1 0| := abs_add_le _ _
          _ = t * |q.1 0| + (1 - t) * |q.2.1 0| := by
              rw [abs_mul, abs_mul, abs_of_pos ht.1, abs_of_pos (sub_pos.mpr ht.2)]
      have hyz_lt : u q.2.1 < u q.2.2 :=
        hmono q.2.2 q.2.1 hz_cube hy.1 (by nlinarith [ht.1, ht.2])
      rw [show tripleGap u q = u q.2.1 - u q.2.2 from tripleGap_apply u q.1 q.2.1 q.2.2]; linarith
    obtain ⟨seq, hseq_adm, _, hgap_lim⟩ := hq₀.1
    linarith [le_of_tendsto' hgap_lim fun k ↦ hadm_nonpos (seq k) (hseq_adm k), hq₀.2.2.2.2.2.2.1]

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` in arbitrary dimension `d`,
`(y₀ - x₀) · ∇u(z₀) = 0`. -/
theorem positiveExtremal_optcond2 {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    fderiv ℝ u q₀.2.2 (q₀.2.1 - q₀.1) = 0 := by
  have hL_pos : 0 < ‖q₀.1 - q₀.2.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (positiveExtremal_x0_ne_y0 hq₀))
  have hdir : q₀.2.1 - q₀.1 = (-‖q₀.1 - q₀.2.1‖) • extremalUnitDir q₀ := by
    rw [extremalUnitDir, smul_smul, neg_mul, mul_inv_cancel₀ hL_pos.ne', neg_one_smul, neg_sub]
  rw [hdir, map_smul, positiveExtremal_dirDeriv_z0_eq_zero hu hH1 hq₀, smul_zero]

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` in arbitrary dimension `d`, `u(x₀) = u(z₀)`. -/
theorem positiveExtremal_u_x0_eq_u_z0 {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    u q₀.1 = u q₀.2.2 :=
  (positiveExtremal_eq_or_const_on_segment (two_le_dim_of_positiveExtremal hu hq₀)
    hu hH1 hq₀).elim (congrArg u)
    (fun hconst ↦ by simpa using hconst 1 (right_mem_Icc.mpr zero_le_one))

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)`, the gradient `∇u(x₀)` is nonzero. -/
theorem positiveExtremal_grad_x0_ne_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    fderiv ℝ u q₀.1 ≠ 0 := by
  obtain ⟨hy₀_mem, _, hx₀_mem⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  obtain ⟨y_low, hy_low_cube, _⟩ := hH1.2.1
  have hx₀_ne : q₀.1 ≠ 0 := fun hx0 ↦ by
    have h1 := hu.2.2.1 q₀.2.1 hy₀_mem.1 (positiveExtremal_y0_ne_zero hu hH1 hq₀)
    have h2 := positiveExtremal_u_x0_eq_u_z0 hu hH1 hq₀
    have hgap : 0 < u q₀.2.1 - u q₀.2.2 := hq₀.2.2.2.2.2.2.1
    rw [hx0] at h2; linarith
  rw [ne_eq, hu.2.2.2.2.2.2 q₀.1 hx₀_mem.1]
  rintro (h0 | hmin); · exact hx₀_ne h0
  · linarith [hmin y_low hy_low_cube, hx₀_mem.2]

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` in arbitrary dimension `d`,
`(y₀ - x₀) · D²u(z₀) · (y₀ - x₀) = 0`. -/
theorem positiveExtremal_secondDirDeriv_z0_eq_zero_general {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.1) (q₀.2.1 - q₀.1) = 0 := by
  have hunit := positiveExtremal_secondDirDeriv_z0_eq_zero
    (two_le_dim_of_positiveExtremal hu hq₀) hu hH1 hq₀
  have hL_pos : 0 < ‖q₀.1 - q₀.2.1‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (positiveExtremal_x0_ne_y0 hq₀))
  have hdir : q₀.2.1 - q₀.1 = (-‖q₀.1 - q₀.2.1‖) • extremalUnitDir q₀ := by
    rw [extremalUnitDir, smul_smul, neg_mul, mul_inv_cancel₀ hL_pos.ne', neg_one_smul, neg_sub]
  simp only [hdir, map_smul, smul_apply, hunit, smul_zero]

/-! ### Private Taylor Sign, Linear Functional, and Perturbation Helpers -/

private lemma exists_apply_eq_one_of_ne_zero {d : ℕ}
    {L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hL : L ≠ 0) :
    ∃ v : EuclideanSpace ℝ (Fin d), L v = 1 := by
  have hex : ∃ w, L w ≠ 0 := by
    by_contra hall; push Not at hall; exact hL (ContinuousLinearMap.ext hall)
  obtain ⟨w, hw⟩ := hex
  exact ⟨(L w)⁻¹ • w, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]⟩

private lemma smul_eq_of_unit_eq {d : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hg₁ : g₁ ≠ 0)
    (hunit : ‖g₂‖⁻¹ • g₂ = ‖g₁‖⁻¹ • g₁) :
    g₁ = (‖g₁‖ / ‖g₂‖) • g₂ := by
  have h1 := congrArg (‖g₁‖ • ·) hunit
  simp only [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₁), one_smul] at h1
  exact h1.symm.trans (by rw [div_eq_mul_inv])

private lemma unit_eq_of_neg_imp_nonpos {d : ℕ}
    {L₁ L₂ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (himp : ∀ v, L₁ v < 0 → L₂ v ≤ 0) : ‖L₁‖⁻¹ • L₁ = ‖L₂‖⁻¹ • L₂ := by
  obtain ⟨w, hw⟩ := exists_apply_eq_one_of_ne_zero hL₁
  have hLw : 0 ≤ L₂ w := by
    have hle := himp (-w) (by rw [map_neg, hw]; norm_num); rw [map_neg] at hle; linarith
  have hker : ∀ v, L₁ v = 0 → L₂ v = 0 := fun v hv ↦ by
    have hle : ∀ x, L₁ x = 0 → L₂ x ≤ 0 := fun x hx ↦ by
      by_contra hpos; push Not at hpos
      let δ : ℝ := L₂ x / (2 * (L₂ w + 1))
      have hδ : 0 < δ := div_pos hpos (by linarith)
      have h2 := himp (x - δ • w) (by
        rw [map_sub, map_smul, hx, hw, smul_eq_mul, mul_one, zero_sub]; linarith)
      rw [map_sub, map_smul, smul_eq_mul] at h2
      have h3 : δ * (2 * (L₂ w + 1)) = L₂ x := div_mul_cancel₀ _ (by linarith)
      nlinarith
    have h1 := hle v hv
    have h2 := hle (-v) (by rw [map_neg, hv, neg_zero]); rw [map_neg] at h2; linarith
  have hsmul : L₂ = (L₂ w) • L₁ := by
    ext x
    have h0 := hker (x - (L₁ x) • w)
      (by rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    simp only [smul_apply, smul_eq_mul]; linarith
  have hc : 0 < L₂ w := lt_of_le_of_ne hLw fun hc0 ↦ hL₂ (by rw [hsmul, ← hc0, zero_smul])
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos hc, mul_inv, smul_smul]
  congr 1; field_simp [hc.ne', (norm_pos_iff.mpr hL₁).ne']

private lemma eventually_pos_of_hasDerivAt_pos_right {h : ℝ → ℝ} {c : ℝ}
    (h0 : h 0 = 0) (hd : HasDerivAt h c 0) (hc : 0 < c) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h s := by
  have hlim := hd.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at hlim
  filter_upwards [hlim.eventually (Ioi_mem_nhds hc), self_mem_nhdsWithin] with s hs hspos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hspos)).mp hs

private lemma hasDerivAt_nonpos_of_eventually_nonpos_right {h : ℝ → ℝ} {c : ℝ}
    (h0 : h 0 = 0) (hd : HasDerivAt h c 0) (hle : ∀ᶠ s in 𝓝[>] (0 : ℝ), h s ≤ 0) : c ≤ 0 := by
  by_contra hpos; push Not at hpos
  obtain ⟨_, hspos, hsle⟩ := ((eventually_pos_of_hasDerivAt_pos_right h0 hd hpos).and hle).exists
  linarith

private lemma eventually_pos_of_deriv_pos_right {h h' : ℝ → ℝ}
    (h0 : h 0 = 0) (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h' s) s)
    (hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h' s) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h s := by
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.eventually_nhds_iff_ball.mp hd
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos)
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hmono : StrictMonoOn h (Set.Icc 0 δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 δ) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · exact (hd₁ s (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hs.1]
        linarith [hs.2, min_le_left (δ₁ / 2) (δ₂ / 2)])).continuousAt.continuousWithinAt
    · rw [interior_Icc] at hs
      rw [(hd₁ s (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
        linarith [hs.2, min_le_left (δ₁ / 2) (δ₂ / 2)])).deriv]
      exact hd₂ (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]
        linarith [hs.2, min_le_right (δ₁ / 2) (δ₂ / 2)]) hs.1
  refine eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun s hs hspos ↦ ?_⟩)
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hspos] at hs
  simpa [h0] using hmono ⟨le_rfl, hδ.le⟩ ⟨hspos.le, hs.le⟩ hspos

private lemma eventually_pos_of_second_deriv_pos_right {h h' : ℝ → ℝ} {c : ℝ}
    (h0 : h 0 = 0) (h'0 : h' 0 = 0) (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h' s) s)
    (hd' : HasDerivAt h' c 0) (hc : 0 < c) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h s :=
  eventually_pos_of_deriv_pos_right h0 hd (eventually_pos_of_hasDerivAt_pos_right h'0 hd' hc)

private lemma eventually_pos_of_third_deriv_pos_right {h h' h'' : ℝ → ℝ} {c : ℝ}
    (h0 : h 0 = 0) (h'0 : h' 0 = 0) (h''0 : h'' 0 = 0)
    (hd : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h (h' s) s)
    (hd' : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt h' (h'' s) s)
    (hd'' : HasDerivAt h'' c 0) (hc : 0 < c) : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h s :=
  eventually_pos_of_deriv_pos_right h0 hd
    (eventually_pos_of_second_deriv_pos_right h'0 h''0 hd' hd'' hc)

private lemma hasDerivAt_quadCurve {d : ℕ} (a v₁ v₂ : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ a + r • v₁ + r ^ 2 • v₂) (v₁ + (2 * s) • v₂) s :=
  (hasDerivAt_line a v₁ s).add (by simpa [pow_one] using (hasDerivAt_pow 2 s).smul_const v₂)

private lemma hasDerivAt_u_line {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ fundamentalCube d p) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ u (a + s • v)) (fderiv ℝ u a v) 0 := by
  have hfd : HasFDerivAt u (fderiv ℝ u a) (a + (0 : ℝ) • v) := by
    simpa using ((hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds ha)).differentiableAt
      (by simp)).hasFDerivAt
  exact hfd.comp_hasDerivAt 0 (hasDerivAt_line a v 0)

private lemma hasDerivAt_u_quadCurve {d : ℕ} {p : ℝ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ fundamentalCube d p) (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ u (a + s • v₁ + s ^ 2 • v₂)) (fderiv ℝ u a v₁) 0 := by
  have hfd : HasFDerivAt u (fderiv ℝ u a) (a + (0 : ℝ) • v₁ + (0 : ℝ) ^ 2 • v₂) := by
    simpa using ((hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds ha)).differentiableAt
      (by simp)).hasFDerivAt
  exact hfd.comp_hasDerivAt 0 (by simpa using hasDerivAt_quadCurve a v₁ v₂ (0 : ℝ))

private lemma eventually_hasDerivAt_comp_quadCurve {d : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ fundamentalCube d p)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ ↦ u (a + r • v₁ + r ^ 2 • v₂))
      (fderiv ℝ u (a + s • v₁ + s ^ 2 • v₂) (v₁ + (2 * s) • v₂)) s := by
  have hopen := isOpen_fundamentalCube d p
  have hcont : ContinuousAt (fun r : ℝ ↦ a + r • v₁ + r ^ 2 • v₂) 0 := by fun_prop
  filter_upwards [hcont.preimage_mem_nhds (by simpa using hopen.mem_nhds ha)] with s hs
  have hfd := ((hu.1.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
  exact hfd.comp_hasDerivAt s (hasDerivAt_quadCurve a v₁ v₂ s)

private lemma hasDerivAt_second_comp_quadCurve {d : ℕ} {p : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ fundamentalCube d p)
    (v₁ v₂ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (a + s • v₁ + s ^ 2 • v₂) (v₁ + (2 * s) • v₂))
      (fderiv ℝ (fderiv ℝ u) a v₁ v₁ + 2 * fderiv ℝ u a v₂) 0 := by
  have hcd1 := (hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds ha)).fderiv_right
    (m := 1) (by simp)
  have hF : HasDerivAt (fun s : ℝ ↦ fderiv ℝ u (a + s • v₁ + s ^ 2 • v₂))
      (fderiv ℝ (fderiv ℝ u) a v₁) 0 := by
    have hfd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) a)
        (a + (0 : ℝ) • v₁ + (0 : ℝ) ^ 2 • v₂) := by
      simpa using (hcd1.differentiableAt (by simp)).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (by simpa using hasDerivAt_quadCurve a v₁ v₂ (0 : ℝ))
  have hG : HasDerivAt (fun s : ℝ ↦ v₁ + (2 * s) • v₂) ((2 : ℝ) • v₂) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const v₂).const_add v₁
  convert hF.clm_apply hG using 1; simp [map_smul, smul_eq_mul, add_comm]

private lemma positiveExtremal_perturbation_imp {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1)
    (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) (Φx Φy : EuclideanSpace ℝ (Fin d))
    (hadm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < u (q₀.1 + ε • Φx) -
      u (q₀.2.2 + ε • (q₀.2.1 - q₀.1 + t₀ • Φx + (1 - t₀) • Φy) + ε ^ 2 • (Φy - Φx))) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (u (q₀.2.1 + ε • Φy) -
      u (q₀.2.2 + ε • (q₀.2.1 - q₀.1 + t₀ • Φx + (1 - t₀) • Φy) + ε ^ 2 • (Φy - Φx))) -
      (u q₀.2.1 - u q₀.2.2) ≤ 0 := by
  have hS_open := isOpen_superlevelSet hu.1.continuousOn c_star
  obtain ⟨hy₀_mem, _, hx₀_mem⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  have hx_cont : ContinuousAt (fun ε : ℝ ↦ q₀.1 + ε • Φx) 0 := by fun_prop
  have hy_cont : ContinuousAt (fun ε : ℝ ↦ q₀.2.1 + ε • Φy) 0 := by fun_prop
  filter_upwards [hadm, self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ht₀.1),
    nhdsWithin_le_nhds (hx_cont.preimage_mem_nhds (by simpa using hS_open.mem_nhds hx₀_mem)),
    nhdsWithin_le_nhds (hy_cont.preimage_mem_nhds (by simpa using hS_open.mem_nhds hy₀_mem))]
    with ε hA hε_pos hε_lt hx_S hy_S
  have hε_pos' : 0 < ε := hε_pos; have hε_lt' : ε < t₀ := hε_lt
  have hcomb : q₀.2.2 + ε • (q₀.2.1 - q₀.1 + t₀ • Φx + (1 - t₀) • Φy) + ε ^ 2 • (Φy - Φx) =
      (t₀ - ε) • (q₀.1 + ε • Φx) + (1 - (t₀ - ε)) • (q₀.2.1 + ε • Φy) := by
    rw [hz₀, sq]; module
  have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1 + ε • Φx, q₀.2.1 + ε • Φy,
      q₀.2.2 + ε • (q₀.2.1 - q₀.1 + t₀ • Φx + (1 - t₀) • Φy) + ε ^ 2 • (Φy - Φx))
    ⟨hx_S, hy_S, ⟨t₀ - ε, ⟨by linarith, by linarith [ht₀.2]⟩, hcomb⟩, by linarith⟩
  rw [tripleGap_apply, tripleGap_apply] at hgap; linarith

private lemma positiveExtremal_firstOrder_imp {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) (Φx Φy : EuclideanSpace ℝ (Fin d))
    (hA_pos : t₀ * fderiv ℝ u q₀.2.2 Φx + (1 - t₀) * fderiv ℝ u q₀.2.2 Φy <
      fderiv ℝ u q₀.1 Φx) :
    fderiv ℝ u q₀.2.1 Φy ≤ t₀ * fderiv ℝ u q₀.2.2 Φx + (1 - t₀) * fderiv ℝ u q₀.2.2 Φy := by
  obtain ⟨hy₀_mem, hz₀_mem, hx₀_mem⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  let vz1 := q₀.2.1 - q₀.1 + t₀ • Φx + (1 - t₀) • Φy; let vz2 := Φy - Φx
  have hdir_z : fderiv ℝ u q₀.2.2 vz1 =
      t₀ * fderiv ℝ u q₀.2.2 Φx + (1 - t₀) * fderiv ℝ u q₀.2.2 Φy := by
    simp only [vz1, map_add, map_smul, smul_eq_mul, positiveExtremal_optcond2 hu hH1 hq₀, zero_add]
  have hd_z := hasDerivAt_u_quadCurve hu hz₀_mem.1 vz1 vz2
  have hA_ev := eventually_pos_of_hasDerivAt_pos_right
    (by simp [positiveExtremal_u_x0_eq_u_z0 hu hH1 hq₀])
    ((hasDerivAt_u_line hu hx₀_mem.1 Φx).sub hd_z) (by rw [hdir_z]; linarith)
  have hM_ev := positiveExtremal_perturbation_imp hu hH1 hq₀ ⟨ht₀.1, ht₀.2.le⟩ hz₀ Φx Φy hA_ev
  have hM_le := hasDerivAt_nonpos_of_eventually_nonpos_right (by simp)
    (((hasDerivAt_u_line hu hy₀_mem.1 Φy).sub hd_z).sub_const _) hM_ev
  rw [hdir_z] at hM_le; linarith

private lemma positiveExtremal_t0_eq_one_imp {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) (hxz : q₀.1 = q₀.2.2)
    (Φx Φy : EuclideanSpace ℝ (Fin d))
    (hpos : 0 < fderiv ℝ u q₀.2.2 (Φx - Φy) -
      fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) Φx) :
    fderiv ℝ u q₀.2.1 Φy ≤ fderiv ℝ u q₀.2.2 Φx := by
  obtain ⟨hy₀_mem, hz₀_mem, _⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  let w := q₀.2.1 - q₀.2.2; have hw_eq : q₀.2.1 - q₀.1 = w := by simp [w, hxz]
  have hDu_w : fderiv ℝ u q₀.2.2 w = 0 := hw_eq ▸ positiveExtremal_optcond2 hu hH1 hq₀
  have hD2u_ww : fderiv ℝ (fderiv ℝ u) q₀.2.2 w w = 0 :=
    hw_eq ▸ positiveExtremal_secondDirDeriv_z0_eq_zero_general hu hH1 hq₀
  have hsym : fderiv ℝ (fderiv ℝ u) q₀.2.2 Φx w = fderiv ℝ (fderiv ℝ u) q₀.2.2 w Φx :=
    ContDiffAt.isSymmSndFDerivAt (hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds hz₀_mem.1))
      (by simp : minSmoothness ℝ 2 ≤ ∞) Φx w
  let vz1 := w + Φx; let vz2 := Φy - Φx
  have hvz1_eq : q₀.2.1 - q₀.1 + (1 : ℝ) • Φx + (1 - (1 : ℝ)) • Φy = vz1 := by simp [vz1, w, hxz]
  have hA_d1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt
      (fun r : ℝ ↦ u (q₀.2.2 + r • Φx + r ^ 2 • 0) - u (q₀.2.2 + r • vz1 + r ^ 2 • vz2))
      (fderiv ℝ u (q₀.2.2 + s • Φx + s ^ 2 • 0) (Φx + (2 * s) • 0) -
        fderiv ℝ u (q₀.2.2 + s • vz1 + s ^ 2 • vz2) (vz1 + (2 * s) • vz2)) s := by
    filter_upwards [eventually_hasDerivAt_comp_quadCurve hu hz₀_mem.1 Φx 0,
      eventually_hasDerivAt_comp_quadCurve hu hz₀_mem.1 vz1 vz2] with s hx hz
    exact hx.sub hz
  have hA''_pos : 0 < (fderiv ℝ (fderiv ℝ u) q₀.2.2 Φx Φx + 2 * fderiv ℝ u q₀.2.2 0) -
      (fderiv ℝ (fderiv ℝ u) q₀.2.2 vz1 vz1 + 2 * fderiv ℝ u q₀.2.2 vz2) := by
    have hexp : fderiv ℝ (fderiv ℝ u) q₀.2.2 vz1 vz1 =
        2 * fderiv ℝ (fderiv ℝ u) q₀.2.2 w Φx + fderiv ℝ (fderiv ℝ u) q₀.2.2 Φx Φx := by
      simp only [vz1, map_add, add_apply, hD2u_ww, hsym, zero_add]; ring
    have hsub : fderiv ℝ u q₀.2.2 vz2 = -fderiv ℝ u q₀.2.2 (Φx - Φy) := by
      rw [show vz2 = -(Φx - Φy) by simp [vz2], map_neg]
    rw [hexp, hsub, map_zero]; linarith
  have hA_ev_raw := eventually_pos_of_second_deriv_pos_right (by simp)
    (by simp [vz1, map_add, hDu_w]) hA_d1
    ((hasDerivAt_second_comp_quadCurve hu hz₀_mem.1 Φx 0).sub
      (hasDerivAt_second_comp_quadCurve hu hz₀_mem.1 vz1 vz2)) hA''_pos
  have hA_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < u (q₀.1 + ε • Φx) -
      u (q₀.2.2 + ε • (q₀.2.1 - q₀.1 + (1 : ℝ) • Φx + (1 - (1 : ℝ)) • Φy) +
        ε ^ 2 • (Φy - Φx)) :=
    hA_ev_raw.mono fun ε hε ↦ by rw [hvz1_eq, hxz]; simpa only [smul_zero, add_zero] using hε
  have hM_ev := positiveExtremal_perturbation_imp hu hH1 hq₀ ⟨zero_lt_one, le_rfl⟩
    (by simp [hxz]) Φx Φy hA_ev
  have hd_z : HasDerivAt
      (fun ε : ℝ ↦ u (q₀.2.2 + ε • (q₀.2.1 - q₀.1 + (1 : ℝ) • Φx + (1 - (1 : ℝ)) • Φy) +
        ε ^ 2 • (Φy - Φx))) (fderiv ℝ u q₀.2.2 Φx) 0 := by
    have h1 := hasDerivAt_u_quadCurve hu hz₀_mem.1 vz1 vz2
    rw [show fderiv ℝ u q₀.2.2 vz1 = fderiv ℝ u q₀.2.2 Φx by simp [vz1, map_add, hDu_w]] at h1
    simpa only [hvz1_eq, vz2] using h1
  have hM_le := hasDerivAt_nonpos_of_eventually_nonpos_right (by simp)
    (((hasDerivAt_u_line hu hy₀_mem.1 Φy).sub hd_z).sub_const _) hM_ev
  linarith

/-! ### Hessian-Gradient Dichotomy, Gradient Alignment, Ratios, and Third-Order Sign -/

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` with `x₀ = z₀` (`t₀ = 1`), either
`D²u(z₀)(y₀ - z₀) = 0` and `∇u(y₀) = ∇u(z₀)`, or there exists `α ≠ 0` such that
`∇u(z₀) = α • D²u(z₀)(y₀ - z₀)`. Note that the unguarded claim of linearity between `∇u(z₀)`
and `D²u(z₀)(y₀ - z₀)` fails in general under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and
`IsPositiveExtremal` when `D²u(z₀)(y₀ - z₀) = 0` (refuted explicitly in
`Papers.arxiv_2104_03689.Counterexamples` and documented in
`Papers/arxiv_2104_03689/README.md`). -/
theorem positiveExtremal_optcond12_or_hessian_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) (hxz : q₀.1 = q₀.2.2) :
    (fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) = 0 ∧
        fderiv ℝ u q₀.2.1 = fderiv ℝ u q₀.2.2) ∨
      ∃ α : ℝ, α ≠ 0 ∧
        fderiv ℝ u q₀.2.2 = α • fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) := by
  obtain ⟨hgy, hgz⟩ := positiveExtremal_grad_ne_zero hu hH1 hq₀
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_one_of_ne_zero hgz
  let H : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2)
  by_cases hH : H = 0
  · left; refine ⟨hH, ContinuousLinearMap.ext fun y ↦ ?_⟩
    have hle : ∀ z : EuclideanSpace ℝ (Fin d), fderiv ℝ u q₀.2.1 z ≤ fderiv ℝ u q₀.2.2 z := by
      intro z; by_contra hgt; push Not at hgt
      let δ : ℝ := (fderiv ℝ u q₀.2.1 z - fderiv ℝ u q₀.2.2 z) / 2
      have h1 := positiveExtremal_t0_eq_one_imp hu hH1 hq₀ hxz (z + δ • v₀) z (by
        have hH0 : fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) (z + δ • v₀) = 0 := by
          change H (z + δ • v₀) = 0; rw [hH]; rfl
        rw [hH0, sub_zero, add_sub_cancel_left, map_smul, hv₀, smul_eq_mul, mul_one]
        exact half_pos (sub_pos.mpr hgt))
      rw [map_add, map_smul, hv₀, smul_eq_mul, mul_one] at h1; dsimp only [δ] at h1; linarith
    have h1 := hle y; have h2 := hle (-y); rw [map_neg, map_neg] at h2; linarith
  · right
    have hker : ∀ v, fderiv ℝ u q₀.2.2 v = 0 → H v = 0 := fun v hv ↦ by
      by_contra hHv; obtain ⟨y₁, hy₁⟩ := exists_apply_eq_one_of_ne_zero hgy
      let v' : EuclideanSpace ℝ (Fin d) := if H v < 0 then v else -v
      have hv'_z : fderiv ℝ u q₀.2.2 v' = 0 := by dsimp only [v']; split_ifs <;> simp [hv]
      have hv'_H : H v' < 0 := by
        dsimp only [v']; split_ifs with hneg
        · exact hneg
        · push Not at hneg; rw [map_neg]; linarith [lt_of_le_of_ne hneg (Ne.symm hHv)]
      let ε : ℝ := (-H v') / (2 * (|fderiv ℝ u q₀.2.2 y₁| + 1))
      have hε : 0 < ε := div_pos (neg_pos.mpr hv'_H) (by positivity)
      have hmul : ε * (2 * (|fderiv ℝ u q₀.2.2 y₁| + 1)) = -H v' :=
        div_mul_cancel₀ _ (by positivity)
      have hres := positiveExtremal_t0_eq_one_imp hu hH1 hq₀ hxz v' (ε • y₁) (by
        rw [map_sub, map_smul, hv'_z, zero_sub, smul_eq_mul]
        have h1 : ε * fderiv ℝ u q₀.2.2 y₁ ≤ ε * |fderiv ℝ u q₀.2.2 y₁| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
        nlinarith [abs_nonneg (fderiv ℝ u q₀.2.2 y₁)])
      rw [hv'_z, map_smul, hy₁, smul_eq_mul, mul_one] at hres; linarith
    have hH_smul : H = (H v₀) • fderiv ℝ u q₀.2.2 := by
      ext x
      have h0 := hker (x - (fderiv ℝ u q₀.2.2 x) • v₀)
        (by rw [map_sub, map_smul, hv₀, smul_eq_mul, mul_one, sub_self])
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
      simp only [smul_apply, smul_eq_mul]; linarith
    have hHv₀ : H v₀ ≠ 0 := fun h0 ↦ hH (by rw [hH_smul, h0, zero_smul])
    refine ⟨(H v₀)⁻¹, inv_ne_zero hHv₀, ?_⟩
    have heq : fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) = (H v₀) • fderiv ℝ u q₀.2.2 :=
      hH_smul
    rw [heq, smul_smul, inv_mul_cancel₀ hHv₀, one_smul]

/-- When `x₀ = z₀` (`t₀ = 1`) and `D²u(z₀)(y₀ - z₀) ≠ 0`, there exists `α ≠ 0` such that
`∇u(z₀) = α • D²u(z₀)(y₀ - z₀)`. Note that the unguarded claim of linearity between `∇u(z₀)` and
`D²u(z₀)(y₀ - z₀)` fails in general under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and
`IsPositiveExtremal` when `D²u(z₀)(y₀ - z₀) = 0` (refuted explicitly in
`Papers.arxiv_2104_03689.Counterexamples` and documented in
`Papers/arxiv_2104_03689/README.md`). -/
theorem positiveExtremal_optcond12_of_hessian_ne_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) (hxz : q₀.1 = q₀.2.2)
    (hHne : fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) ≠ 0) :
    ∃ α : ℝ, α ≠ 0 ∧
      fderiv ℝ u q₀.2.2 = α • fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) :=
  (positiveExtremal_optcond12_or_hessian_zero hu hH1 hq₀ hxz).resolve_left fun h ↦ hHne h.1

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` in arbitrary dimension `d`, the normalized
gradients at `x₀`, `y₀`, and `z₀` all coincide. -/
theorem positiveExtremal_optcond22_unit_grad_eq {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) :
    ‖fderiv ℝ u q₀.2.2‖⁻¹ • fderiv ℝ u q₀.2.2 = ‖fderiv ℝ u q₀.2.1‖⁻¹ • fderiv ℝ u q₀.2.1 ∧
      ‖fderiv ℝ u q₀.2.2‖⁻¹ • fderiv ℝ u q₀.2.2 = ‖fderiv ℝ u q₀.1‖⁻¹ • fderiv ℝ u q₀.1 := by
  obtain ⟨hgy, hgz⟩ := positiveExtremal_grad_ne_zero hu hH1 hq₀
  have hgx := positiveExtremal_grad_x0_ne_zero hu hH1 hq₀
  obtain ⟨_, _, _, _, _, t₀, ht₀Ioc, hz₀_comb⟩ := positiveExtremal_collinear_setup hu hH1 hq₀
  by_cases hxz : q₀.1 = q₀.2.2
  · refine ⟨?_, by rw [hxz]⟩
    rcases positiveExtremal_optcond12_or_hessian_zero hu hH1 hq₀ hxz with ⟨_, hgy'⟩ | _
    · rw [hgy']
    · exact unit_eq_of_neg_imp_nonpos hgz hgy fun v hv ↦ by
        simpa using positiveExtremal_t0_eq_one_imp hu hH1 hq₀ hxz 0 v
          (by simp only [zero_sub, map_neg, map_zero, sub_zero]; linarith)
  · have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀Ioc.2 fun ht1 ↦ hxz (by simp [hz₀_comb, ht1])
    refine ⟨unit_eq_of_neg_imp_nonpos hgz hgy fun v hv ↦ ?_,
      unit_eq_of_neg_imp_nonpos hgz hgx fun v hv ↦ ?_⟩
    · have hneg : (1 - t₀) * fderiv ℝ u q₀.2.2 v < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr ht₀_lt) hv
      have h1 := positiveExtremal_firstOrder_imp hu hH1 hq₀ ⟨ht₀Ioc.1, ht₀_lt⟩ hz₀_comb 0 v
        (by simpa using hneg)
      simp only [map_zero, mul_zero, zero_add] at h1; linarith
    · by_contra hpos; push Not at hpos
      have hneg : t₀ * fderiv ℝ u q₀.2.2 v < 0 := mul_neg_of_pos_of_neg ht₀Ioc.1 hv
      have h1 := positiveExtremal_firstOrder_imp hu hH1 hq₀ ⟨ht₀Ioc.1, ht₀_lt⟩ hz₀_comb v 0
        (by simp only [map_zero, mul_zero, add_zero]; linarith)
      simp only [map_zero, mul_zero, add_zero] at h1; linarith

/-- When `x₀ = z₀` (`t₀ = 1`) and `D²u(z₀)(y₀ - z₀) ≠ 0`, the gradient norms differ:
`‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖`. Note that the unguarded strict norm inequality `‖∇u(y₀)‖ ≠ ‖∇u(z₀)‖` when
`t₀ = 1` fails in general under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and
`IsPositiveExtremal` when `D²u(z₀)(y₀ - z₀) = 0` (refuted explicitly in
`Papers.arxiv_2104_03689.Counterexamples` and documented in
`Papers/arxiv_2104_03689/README.md`). -/
theorem positiveExtremal_grad_norm_ne_of_hessian_ne_zero {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) (hxz : q₀.1 = q₀.2.2)
    (hHne : fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) ≠ 0) :
    ‖fderiv ℝ u q₀.2.1‖ ≠ ‖fderiv ℝ u q₀.2.2‖ := by
  obtain ⟨hgy, hgz⟩ := positiveExtremal_grad_ne_zero hu hH1 hq₀
  obtain ⟨α, hα, hHα⟩ := positiveExtremal_optcond12_of_hessian_ne_zero hu hH1 hq₀ hxz hHne
  have hH_eq : fderiv ℝ (fderiv ℝ u) q₀.2.2 (q₀.2.1 - q₀.2.2) = α⁻¹ • fderiv ℝ u q₀.2.2 := by
    rw [hHα, smul_smul, inv_mul_cancel₀ hα, one_smul]
  let b : ℝ := ‖fderiv ℝ u q₀.2.1‖ / ‖fderiv ℝ u q₀.2.2‖
  have hnz : 0 < ‖fderiv ℝ u q₀.2.2‖ := norm_pos_iff.mpr hgz
  have hb : 0 < b := div_pos (norm_pos_iff.mpr hgy) hnz
  have hgy_eq := smul_eq_of_unit_eq hgy (positiveExtremal_optcond22_unit_grad_eq hu hH1 hq₀).1
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_one_of_ne_zero hgz
  have hlin : ∀ X : ℝ, b * (1 - α⁻¹) * X ≤ X := fun X ↦ by
    by_contra hgt; push Not at hgt
    let δ : ℝ := (b * (1 - α⁻¹) * X - X) / (2 * b); let Y : ℝ := (1 - α⁻¹) * X - δ
    have hres := positiveExtremal_t0_eq_one_imp hu hH1 hq₀ hxz (X • v₀) (Y • v₀) (by
      rw [hH_eq, smul_apply, map_sub, map_smul, map_smul, hv₀,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by linarith); dsimp only [Y]; linarith)
    rw [hgy_eq, smul_apply, map_smul, map_smul, hv₀,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hres
    have hδb : b * δ = (b * (1 - α⁻¹) * X - X) / 2 := by dsimp only [δ]; field_simp [hb.ne']
    dsimp only [b, Y] at hres hδb ⊢; linarith
  have hprod : b * (1 - α⁻¹) = 1 := by linarith [hlin 1, hlin (-1)]
  intro hnorm_eq
  rw [show b = 1 by simp only [b, hnorm_eq, div_self hnz.ne'], one_mul] at hprod
  exact inv_ne_zero hα (by linarith)

private lemma optcond5_core_of_implication {a b t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (himp : ∀ X Y : ℝ, a * X > t₀ * X + (1 - t₀) * Y → b * Y ≤ t₀ * X + (1 - t₀) * Y) :
    b ≠ 1 - t₀ ∧ a * (b - 1) + t₀ * (a - b) = 0 := by
  have h1mt : 0 < 1 - t₀ := sub_pos.mpr ht₀.2
  have hb_ne : b ≠ 1 - t₀ := fun hbeq ↦ by
    let Y : ℝ := ((a - t₀) * (-1) - 1) / (1 - t₀)
    have hY : (1 - t₀) * Y = (a - t₀) * (-1) - 1 := mul_div_cancel₀ _ h1mt.ne'
    have hres := himp (-1) Y (by linarith); rw [hbeq] at hres; linarith [ht₀.1]
  have hcb : 0 < b - (1 - t₀) := lt_of_le_of_ne
    (sub_nonneg.mpr (by linarith [himp 0 (-1) (by linarith)])) (sub_ne_zero.mpr hb_ne).symm
  have hge_le : ∀ X : ℝ, (b - (1 - t₀)) * (a - t₀) * X ≤ t₀ * (1 - t₀) * X := fun X ↦ by
    by_contra hgt; push Not at hgt
    let δ : ℝ := ((b - (1 - t₀)) * (a - t₀) * X - t₀ * (1 - t₀) * X) / (2 * (b - (1 - t₀)))
    have hδ : 0 < δ := div_pos (sub_pos.mpr hgt) (by linarith)
    let Y : ℝ := ((a - t₀) * X - δ) / (1 - t₀)
    have hY : (1 - t₀) * Y = (a - t₀) * X - δ := mul_div_cancel₀ _ h1mt.ne'
    have hres := himp X Y (by linarith)
    have hmul : (b - (1 - t₀)) * ((1 - t₀) * Y) ≤ t₀ * (1 - t₀) * X := by nlinarith [h1mt]
    rw [hY] at hmul
    have hδ_eq : (b - (1 - t₀)) * δ =
        ((b - (1 - t₀)) * (a - t₀) * X - t₀ * (1 - t₀) * X) / 2 := by
      dsimp only [δ]; field_simp [hcb.ne']
    linarith
  have heq : (b - (1 - t₀)) * (a - t₀) = t₀ * (1 - t₀) := by linarith [hge_le 1, hge_le (-1)]
  exact ⟨hb_ne, by nlinarith⟩

/-- Pure real-algebra properties for `0 < a, b` and `t₀ ∈ (0, 1)`: the gradient-ratio implication
`a * X > t₀ * X + (1 - t₀) * Y → b * Y ≤ t₀ * X + (1 - t₀) * Y` yields `b ≠ 1 - t₀`,
`a = b → a = 1 ∧ b = 1`, and if `a ≠ b` then `t₀ = a * (1 - b) / (a - b)` with either
`b < 1 < a` or `a < 1 < b`. -/
theorem optcond5_of_implication {a b t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (himp : ∀ X Y : ℝ, a * X > t₀ * X + (1 - t₀) * Y → b * Y ≤ t₀ * X + (1 - t₀) * Y) :
    b ≠ 1 - t₀ ∧ (a = b → a = 1 ∧ b = 1) ∧
      (a ≠ b → t₀ = a * (1 - b) / (a - b) ∧ ((b < 1 ∧ 1 < a) ∨ (1 < b ∧ a < 1))) := by
  obtain ⟨hb_ne, hcore⟩ := optcond5_core_of_implication ht₀ himp
  refine ⟨hb_ne, fun hab ↦ ?_, fun hab ↦ ?_⟩
  · rw [hab] at hcore
    have hb1 : b = 1 := by
      linarith [(mul_eq_zero.mp (by linarith : b * (b - 1) = 0)).resolve_left hb.ne']
    exact ⟨hab.trans hb1, hb1⟩
  · have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have ht0_eq : t₀ = a * (1 - b) / (a - b) := by rw [eq_div_iff hsub_ne]; linarith
    have h1mt_eq : 1 - t₀ = b * (a - 1) / (a - b) := by rw [eq_div_iff hsub_ne]; linarith
    refine ⟨ht0_eq, ?_⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · right
      have h1 : a * (1 - b) < 0 :=
        ((div_pos_iff.mp (ht0_eq ▸ ht₀.1)).resolve_left fun h ↦ by linarith).1
      have h2 : b * (a - 1) < 0 :=
        ((div_pos_iff.mp (h1mt_eq ▸ sub_pos.mpr ht₀.2)).resolve_left fun h ↦ by linarith).1
      exact ⟨by nlinarith, by nlinarith⟩
    · left
      have h1 : 0 < a * (1 - b) := (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp (ht0_eq ▸ ht₀.1)
      have h2 : 0 < b * (a - 1) :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hgt)).mp (h1mt_eq ▸ sub_pos.mpr ht₀.2)
      exact ⟨by nlinarith, by nlinarith⟩

/-- Pure real-algebra criterion for `0 < a, b` and `t₀ ∈ (0, 1)`: the gradient-ratio implication
`a * X > t₀ * X + (1 - t₀) * Y → b * Y ≤ t₀ * X + (1 - t₀) * Y` yields `a = 1 ↔ b = 1`. -/
theorem optcond51_of_implication {a b t₀ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (himp : ∀ X Y : ℝ, a * X > t₀ * X + (1 - t₀) * Y → b * Y ≤ t₀ * X + (1 - t₀) * Y) :
    a = 1 ↔ b = 1 := by
  have hne := (optcond5_of_implication ha hb ht₀ himp).2.2
  constructor <;> intro h1 <;> by_contra h2
  · rcases (hne (fun hab ↦ h2 (hab.symm.trans h1))).2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
  · rcases (hne (fun hab ↦ h2 (hab.trans h1))).2 with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith

private lemma positiveExtremal_ratio_implication {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) :
    0 < ‖fderiv ℝ u q₀.1‖ / ‖fderiv ℝ u q₀.2.2‖ ∧
      0 < ‖fderiv ℝ u q₀.2.1‖ / ‖fderiv ℝ u q₀.2.2‖ ∧
      ∀ X Y : ℝ,
        (‖fderiv ℝ u q₀.1‖ / ‖fderiv ℝ u q₀.2.2‖) * X > t₀ * X + (1 - t₀) * Y →
        (‖fderiv ℝ u q₀.2.1‖ / ‖fderiv ℝ u q₀.2.2‖) * Y ≤ t₀ * X + (1 - t₀) * Y := by
  obtain ⟨hgy, hgz⟩ := positiveExtremal_grad_ne_zero hu hH1 hq₀
  have hgx := positiveExtremal_grad_x0_ne_zero hu hH1 hq₀
  obtain ⟨huy, hux⟩ := positiveExtremal_optcond22_unit_grad_eq hu hH1 hq₀
  obtain ⟨v₀, hv₀⟩ := exists_apply_eq_one_of_ne_zero hgz
  refine ⟨div_pos (norm_pos_iff.mpr hgx) (norm_pos_iff.mpr hgz),
    div_pos (norm_pos_iff.mpr hgy) (norm_pos_iff.mpr hgz), fun X Y hgt ↦ ?_⟩
  have h1 := positiveExtremal_firstOrder_imp hu hH1 hq₀ ht₀ hz₀ (X • v₀) (Y • v₀) (by
    rw [smul_eq_of_unit_eq hgx hux, smul_apply, map_smul, map_smul, hv₀,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one]; exact hgt)
  rwa [smul_eq_of_unit_eq hgy huy, smul_apply, map_smul, map_smul, hv₀,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1

/-- On any positive extremal with `t₀ ∈ (0, 1)`,
`‖∇u(x₀)‖ / ‖∇u(z₀)‖ = 1 ↔ ‖∇u(y₀)‖ / ‖∇u(z₀)‖ = 1`. -/
theorem positiveExtremal_optcond51 {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) :
    ‖fderiv ℝ u q₀.1‖ / ‖fderiv ℝ u q₀.2.2‖ = 1 ↔
      ‖fderiv ℝ u q₀.2.1‖ / ‖fderiv ℝ u q₀.2.2‖ = 1 :=
  let ⟨ha, hb, himp⟩ := positiveExtremal_ratio_implication hu hH1 hq₀ ht₀ hz₀
  optcond51_of_implication ha hb ht₀ himp

/-- On any positive extremal with `t₀ ∈ (0, 1)`, setting `a = ‖∇u(x₀)‖ / ‖∇u(z₀)‖` and
`b = ‖∇u(y₀)‖ / ‖∇u(z₀)‖`, we have `b ≠ 1 - t₀`, `a = b → a = 1 ∧ b = 1`, and if `a ≠ b` then
`t₀ = a * (1 - b) / (a - b)` and either `b < 1 < a` or `a < 1 < b`. -/
theorem positiveExtremal_optcond5 {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hz₀ : q₀.2.2 = t₀ • q₀.1 + (1 - t₀) • q₀.2.1) :
    let a := ‖fderiv ℝ u q₀.1‖ / ‖fderiv ℝ u q₀.2.2‖
    let b := ‖fderiv ℝ u q₀.2.1‖ / ‖fderiv ℝ u q₀.2.2‖
    b ≠ 1 - t₀ ∧ (a = b → a = 1 ∧ b = 1) ∧
      (a ≠ b → t₀ = a * (1 - b) / (a - b) ∧ ((b < 1 ∧ 1 < a) ∨ (1 < b ∧ a < 1))) :=
  let ⟨ha, hb, himp⟩ := positiveExtremal_ratio_implication hu hH1 hq₀ ht₀ hz₀
  optcond5_of_implication ha hb ht₀ himp

/-- For any positive extremal `q₀ = (x₀, y₀, z₀)` with `x₀ = z₀` (`t₀ = 1`), the third directional
derivative of `u` at `z₀` along `y₀ - z₀` is nonnegative:
`0 ≤ D³u(z₀)(y₀ - z₀)(y₀ - z₀)(y₀ - z₀)`. Note that the unguarded nonpositivity half
`D³u(z₀)(y₀ - z₀)³ ≤ 0` fails in general under `IsSteinerSymmetricAtOrigin`, `HypothesisH1`, and
`IsPositiveExtremal` (refuted explicitly in `Papers.arxiv_2104_03689.Counterexamples` and
documented in `Papers/arxiv_2104_03689/README.md`). -/
theorem positiveExtremal_optcond13_nonneg {d : ℕ} {p c_star : ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IsSteinerSymmetricAtOrigin p u)
    (hH1 : HypothesisH1 p u c_star)
    {q₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)}
    (hq₀ : IsPositiveExtremal p u c_star q₀) (hxz : q₀.1 = q₀.2.2) :
    0 ≤ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) q₀.2.2
      (q₀.2.1 - q₀.2.2) (q₀.2.1 - q₀.2.2) (q₀.2.1 - q₀.2.2) := by
  by_contra hneg; push Not at hneg
  have hopen := isOpen_fundamentalCube d p
  obtain ⟨hy₀_mem, hz₀_mem, hx₀_mem⟩ := positiveExtremal_mem_superlevel hu hH1 hq₀
  let w := q₀.2.1 - q₀.2.2; have hw_eq : q₀.2.1 - q₀.1 = w := by simp [w, hxz]
  have hDu_w : fderiv ℝ u q₀.2.2 w = 0 := hw_eq ▸ positiveExtremal_optcond2 hu hH1 hq₀
  have hD2u_ww : fderiv ℝ (fderiv ℝ u) q₀.2.2 w w = 0 :=
    hw_eq ▸ positiveExtremal_secondDirDeriv_z0_eq_zero_general hu hH1 hq₀
  have hcont : ContinuousAt (fun s : ℝ ↦ q₀.2.2 + s • w) 0 := by fun_prop
  have hmem_nhds := hcont.preimage_mem_nhds (by simpa using hopen.mem_nhds hz₀_mem.1)
  have hd1 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ ↦ u q₀.2.2 - u (q₀.2.2 + r • w))
      (-fderiv ℝ u (q₀.2.2 + s • w) w) s := by
    filter_upwards [hmem_nhds] with s hs
    have hd := ((hu.1.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt s (hasDerivAt_line q₀.2.2 w s)
    exact ((hasDerivAt_const s (u q₀.2.2)).sub hd).congr_deriv (by ring)
  have hd2 : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun r : ℝ ↦ -fderiv ℝ u (q₀.2.2 + r • w) w)
      (-fderiv ℝ (fderiv ℝ u) (q₀.2.2 + s • w) w w) s := by
    filter_upwards [hmem_nhds] with s hs
    have hcd1 := (hu.1.contDiffAt (hopen.mem_nhds hs)).fderiv_right (m := 1) (by simp)
    exact (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (q₀.2.2 + s • w)
      (hcd1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt s
      (hasDerivAt_line q₀.2.2 w s)).neg
  have hd3 : HasDerivAt (fun r : ℝ ↦ -fderiv ℝ (fderiv ℝ u) (q₀.2.2 + r • w) w w)
      (-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) q₀.2.2 w w w) 0 := by
    have hcd2 := ((hu.1.contDiffAt (hopen.mem_nhds hz₀_mem.1)).fderiv_right (m := ∞)
      (by simp)).fderiv_right (m := 1) (by simp)
    have hfd2 := (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp q₀.2.2
      ((ContinuousLinearMap.apply ℝ _ w).hasFDerivAt.comp q₀.2.2
        (hcd2.differentiableAt (by simp)).hasFDerivAt)
    have hfd2' : HasFDerivAt (fun x ↦ fderiv ℝ (fderiv ℝ u) x w w)
        ((ContinuousLinearMap.apply ℝ ℝ w).comp
          ((ContinuousLinearMap.apply ℝ _ w).comp (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) q₀.2.2)))
        (q₀.2.2 + (0 : ℝ) • w) := by simpa [Function.comp_def] using hfd2
    exact (hfd2'.comp_hasDerivAt 0 (hasDerivAt_line q₀.2.2 w 0)).neg
  have hpos_ev := eventually_pos_of_third_deriv_pos_right
    (by simp) (by simp [hDu_w]) (by simp [hD2u_ww]) hd1 hd2 hd3 (neg_pos.mpr hneg)
  have hpos_s : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s, hs_u, hs0, hs1⟩ :=
    (hpos_ev.and (hpos_s.and (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)))).exists
  have hcomb : q₀.2.2 + s • w = (1 - s) • q₀.1 + (1 - (1 - s)) • q₀.2.1 := by
    simp only [w, hxz]; module
  have hgap := hq₀.2.2.2.2.2.2.2 (q₀.1, q₀.2.1, q₀.2.2 + s • w)
    ⟨hx₀_mem, hy₀_mem, ⟨1 - s, ⟨by linarith, by linarith⟩, hcomb⟩, by rw [hxz]; linarith⟩
  rw [tripleGap_apply, tripleGap_apply] at hgap; linarith

end Papers.arxiv_2104_03689
