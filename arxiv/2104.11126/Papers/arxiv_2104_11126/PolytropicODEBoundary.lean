module

/- Source paper attribution (adapted work):
   Title: On self-gravitating polytropic elastic balls
   Author: Simone Calogero
   Source: https://arxiv.org/abs/2104.11126 (arXiv:2104.11126; DOI 10.1007/s00023-022-01205-w)
   Copyright: Copyright (c) 2021 Simone Calogero (retained under license)
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/)
   Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
   Warranty disclaimer: Provided "as-is" without warranties (CC BY 4.0 Section 5).
   Adapted work: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original author is implied. -/


public import Papers.arxiv_2104_11126.PolytropicODEExistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Boundary Behavior of Maximal Polytropic Radial Solutions (Lemma `\label{existencelemma}`)

Boundary asymptotics of maximal strongly regular solutions of the polytropic radial ODE
(`\eqref{deltastat}`, `\eqref{deltahom}`) as `r \to R_\mathrm{max}^-`, formalizing
Appendix Lemma `\label{existencelemma}`(i)–(ii) of Simone Calogero,
*On self-gravitating polytropic elastic balls* (`arXiv:2104.11126`).

## Main declarations

* `IsMaximalPolyRadialSol.tendsto_zero_of_lt_top`: Lemma `\label{existencelemma}`(i)
  (generalized to `\alpha \ge 0`): when `R_max < \infty`, `\delta(r) \to 0`,
  `\eta(r) \to \eta_R > 0`, and `\delta(r) / \eta(r) \to 0` as `r \to R_max^-`.
* `IsMaximalPolyRadialSol.tendsto_zero_atTop`: Lemma `\label{existencelemma}`(ii): when
  `\alpha = 0` and `R_max = \infty`, `\delta(r) \to 0` and `\eta(r) \to 0` as `r \to \infty`.

## Source correspondence

* `Polytropic_prestressed12.tex` Appendix Lemma `\label{existencelemma}` (lines 2102–2176).

## Formalization Notes

* In the proof of Lemma `\label{existencelemma}`(ii) (`Polytropic_prestressed12.tex`, lines
  2160–2162), boundedness of `B(y) / y` on `(0, 1)` is asserted for `\beta \ge 1`, whereas at
  `\beta = 1`, `B(y) / y = y - \log y - 1 \to +\infty` as `y \to 0^+`. The statement remains
  true at `\beta = 1`, proved here via the integrating factor for
  `r ^ (3 (1 - \gamma)) * (\log \delta - \log \delta_c)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2104_11126

private lemma rpow_add_one_eq {x p q : ℝ} (hx : 0 < x) (h : p + 1 = q) : x ^ p * x = x ^ q := by
  rw [← h, Real.rpow_add hx, Real.rpow_one]

/-! ### 6. Boundary Behavior of Maximal Solutions (Appendix Lemma `\label{existencelemma}`) -/

section ExistenceLemma

private lemma rpow_bounds_on_Icc {x m M p : ℝ} (hm : 0 < m) (hx : x ∈ Set.Icc m M) :
    min (m ^ p) (M ^ p) ≤ x ^ p ∧ x ^ p ≤ max (m ^ p) (M ^ p) := by
  have hx0 : 0 < x := hm.trans_le hx.1
  have hM0 : 0 < M := hx0.trans_le hx.2
  rcases le_or_gt 0 p with hp | hp
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hm.le hx.1 hp),
      (Real.rpow_le_rpow hx0.le hx.2 hp).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos hx0 hx.2 hp.le),
      (Real.rpow_le_rpow_of_nonpos hm hx.1 hp.le).trans (le_max_left _ _)⟩

private lemma exists_tendsto_nhdsLT_of_monotoneOn {f : ℝ → ℝ} {a b M : ℝ} (hab : a < b)
    (hm : MonotoneOn f (Set.Ico a b)) (hbdd : ∀ r ∈ Set.Ico a b, f r ≤ M) :
    ∃ L, Tendsto f (𝓝[<] b) (𝓝 L) := by
  let g : ℝ → ℝ := fun r ↦ if r < a then f a else if r < b then f r else M
  have hg : Monotone g := fun x y hxy ↦ by
    dsimp only [g]; split_ifs with h1 h2 h3 h4 h5 h6
    · exact le_rfl
    · exact hm ⟨le_rfl, hab⟩ ⟨not_lt.mp h2, h3⟩ (not_lt.mp h2)
    · exact hbdd a ⟨le_rfl, hab⟩
    · linarith
    · exact hm ⟨not_lt.mp h1, h4⟩ ⟨not_lt.mp h5, h6⟩ hxy
    · exact hbdd x ⟨not_lt.mp h1, h4⟩
    · linarith
    · linarith
    · exact le_rfl
  refine ⟨sSup (g '' Set.Iio b), (hg.tendsto_nhdsLT b).congr' ?_⟩
  exact Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun r hr ↦ by
    simp [g, not_lt.mpr hr.1.le, hr.2]

private lemma exists_tendsto_nhdsLT_of_antitoneOn {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (ha : AntitoneOn f (Set.Ico a b)) (hbdd : ∀ r ∈ Set.Ico a b, m ≤ f r) :
    ∃ L, m ≤ L ∧ Tendsto f (𝓝[<] b) (𝓝 L) := by
  obtain ⟨L', hL'⟩ := exists_tendsto_nhdsLT_of_monotoneOn (f := fun r ↦ -f r) (M := -m) hab
    (fun _ hx _ hy hxy ↦ neg_le_neg (ha hx hy hxy)) (fun r hr ↦ neg_le_neg (hbdd r hr))
  have hf : Tendsto f (𝓝[<] b) (𝓝 (-L')) := by simpa using hL'.neg
  refine ⟨-L', ge_of_tendsto hf (Filter.mem_of_superset (Ioo_mem_nhdsLT hab)
    fun r hr ↦ hbdd r ⟨hr.1.le, hr.2⟩), hf⟩

private lemma exists_tendsto_atTop_of_antitoneOn {f : ℝ → ℝ} {a m : ℝ}
    (ha : AntitoneOn f (Set.Ici a)) (hbdd : ∀ r ∈ Set.Ici a, m ≤ f r) :
    ∃ L, m ≤ L ∧ Tendsto f atTop (𝓝 L) := by
  let g : ℝ → ℝ := fun r ↦ f (max r a)
  have hg : Antitone g := fun _ _ hxy ↦ ha (le_max_right _ _) (le_max_right _ _)
    (max_le_max_right a hxy)
  have hL := tendsto_atTop_ciInf hg ⟨m, fun _ ⟨r, hr⟩ ↦ hr ▸ hbdd _ (le_max_right r a)⟩
  have hf : Tendsto f atTop (𝓝 (⨅ r, g r)) := hL.congr' <|
    Filter.mem_of_superset (Filter.Ici_mem_atTop a) fun r hr ↦ by simp [g, max_eq_left hr]
  exact ⟨⨅ r, g r, ge_of_tendsto hf (Filter.mem_of_superset (Filter.Ici_mem_atTop a) hbdd), hf⟩

private lemma exists_tendsto_nhdsLT_of_deriv_bdd {f : ℝ → ℝ} {a b M B : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (hc : ContinuousOn f (Set.Ico a b))
    (hd : ∀ r ∈ Set.Ioo a b, DifferentiableAt ℝ f r ∧ |deriv f r| ≤ M)
    (hfB : ∀ r ∈ Set.Ico a b, f r ≤ B) : ∃ L, Tendsto f (𝓝[<] b) (𝓝 L) := by
  let g : ℝ → ℝ := fun r ↦ f r + M * r
  have hg_mono : MonotoneOn g (Set.Ico a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico a b)
      (hc.add (continuousOn_const.mul continuousOn_id)) ?_ ?_
    · rw [interior_Ico]
      exact fun r hr ↦ ((hd r hr).1.add (differentiableAt_id.const_mul M)).differentiableWithinAt
    · rw [interior_Ico]; intro r hr
      have hdg : HasDerivAt g (deriv f r + M) r := by
        simpa using (hd r hr).1.hasDerivAt.fun_add ((hasDerivAt_id' r).const_mul M)
      rw [hdg.deriv]; linarith [(abs_le.mp (hd r hr).2).1]
  obtain ⟨L', hL'⟩ := exists_tendsto_nhdsLT_of_monotoneOn (M := B + M * b) hab hg_mono
    fun r hr ↦ add_le_add (hfB r hr) (mul_le_mul_of_nonneg_left hr.2.le hM)
  have hsub : Tendsto (fun r ↦ g r - M * r) (𝓝[<] b) (𝓝 (L' - M * b)) :=
    hL'.sub ((tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds)
  exact ⟨L' - M * b, hsub.congr fun r ↦ by simp [g]⟩

private lemma polyB_mul_rpow_le_of_le_two {β : ℝ} (hβ : β ≠ 0) (hβ2 : β ≤ 2) :
    ∃ C > (0 : ℝ), ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ^ (1 - β) * polyB β y ≤ C := by
  by_cases h1 : β = 1
  · subst h1; refine ⟨1, zero_lt_one, fun y hy ↦ ?_⟩
    rw [sub_self, Real.rpow_zero, one_mul, polyB_def]; simp only [ite_true]
    have hlog : -Real.log y ≤ y⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr hy.1)
    have hmul : y * (y - Real.log y - 1) ≤ y * (y + (y⁻¹ - 1) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hy.1.le
    have hsq : y * (y + (y⁻¹ - 1) - 1) = (1 - y) ^ 2 := by field_simp [hy.1.ne']; ring
    rw [hsq] at hmul; nlinarith [hy.1, hy.2]
  · have hden : 0 < |β * (β - 1)| := abs_pos.mpr (mul_ne_zero hβ (sub_ne_zero.mpr h1))
    refine ⟨(1 + |β - 1| + |β|) / |β * (β - 1)|, by positivity, fun y hy ↦ ?_⟩
    rw [polyB_def, ite_eq_right h1]
    have heq : y ^ (1 - β) * ((y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1))) =
        (y ^ (2 - β) + (β - 1) * y ^ 2 - β * y) / (β * (β - 1)) := by
      have hp1 : y ^ (1 - β) * y = y ^ (2 - β) := rpow_add_one_eq hy.1 (by ring)
      have hp2 : y ^ (1 - β) * y ^ (1 + β) = y ^ 2 := by
        rw [← Real.rpow_add hy.1, show 1 - β + (1 + β) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have hp3 : y ^ (1 - β) * y ^ β = y := by
        rw [← Real.rpow_add hy.1, show 1 - β + β = 1 by ring, Real.rpow_one]
      rw [mul_div_assoc', mul_sub, mul_add, hp1, mul_left_comm, hp2, mul_left_comm, hp3]
    rw [heq]; refine (le_abs_self _).trans ?_; rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ hden.le
    have h1y : |y ^ (2 - β)| ≤ 1 := by
      rw [abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
      exact Real.rpow_le_one hy.1.le hy.2.le (by linarith)
    have h2y : |(β - 1) * y ^ 2| ≤ |β - 1| := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [hy.1, hy.2])
    have h3y : |β * y| ≤ |β| := by
      rw [abs_mul, abs_of_pos hy.1]; exact mul_le_of_le_one_right (abs_nonneg _) hy.2.le
    calc |y ^ (2 - β) + (β - 1) * y ^ 2 - β * y|
        ≤ |y ^ (2 - β) + (β - 1) * y ^ 2| + |β * y| := abs_sub _ _
      _ ≤ |y ^ (2 - β)| + |(β - 1) * y ^ 2| + |β * y| := by
          linarith [abs_add_le (y ^ (2 - β)) ((β - 1) * y ^ 2)]
      _ ≤ 1 + |β - 1| + |β| := by linarith

private lemma polyB_le_of_gt_two {β y : ℝ} (hβ : 2 < β) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyB β y ≤ 1 / (β - 1) := by
  have h1 : β ≠ 1 := by linarith
  rw [polyB_def, ite_eq_right h1]
  have hp1 : y ^ (1 + β) ≤ 1 := Real.rpow_le_one hy.1.le hy.2.le (by linarith)
  have hp2 : 0 ≤ y ^ β := (Real.rpow_pos_of_pos hy.1 β).le
  have hnum : y + (β - 1) * y ^ (1 + β) - β * y ^ β ≤ β := by nlinarith [hy.2]
  have hden : 0 < β * (β - 1) := by nlinarith
  calc (y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1))
      ≤ β / (β * (β - 1)) := div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (β - 1) := by field_simp [show β ≠ 0 by linarith, show β - 1 ≠ 0 by linarith]

private lemma polyB_div_le_of_gt_one {β y : ℝ} (hβ : 1 < β) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    polyB β y / y ≤ 1 / (β - 1) := by
  have h1 : β ≠ 1 := by linarith
  rw [polyB_def, ite_eq_right h1]
  have heq : (y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1)) / y =
      (1 + (β - 1) * y ^ β - β * y ^ (β - 1)) / (β * (β - 1)) := by
    have hp1 : y ^ (1 + β) = y * y ^ β := by
      rw [Real.rpow_add hy.1, Real.rpow_one]
    have hp2 : y ^ β = y * y ^ (β - 1) := by
      rw [← rpow_add_one_eq hy.1 (by ring : β - 1 + 1 = β)]; ring
    rw [hp1, hp2]; field_simp [hy.1.ne', show β ≠ 0 by linarith, show β - 1 ≠ 0 by linarith]
  rw [heq]
  have hp1 : y ^ β ≤ 1 := Real.rpow_le_one hy.1.le hy.2.le (by linarith)
  have hp2 : 0 ≤ y ^ (β - 1) := (Real.rpow_pos_of_pos hy.1 _).le
  have hnum : 1 + (β - 1) * y ^ β - β * y ^ (β - 1) ≤ β := by nlinarith
  have hden : 0 < β * (β - 1) := by nlinarith
  calc _ ≤ β / (β * (β - 1)) := div_le_div_of_nonneg_right hnum hden.le
    _ = 1 / (β - 1) := by field_simp [show β ≠ 0 by linarith, show β - 1 ≠ 0 by linarith]

private lemma polyB_mul_neg_rpow_le_of_lt_one {β : ℝ} (hβ : β ≠ 0) (hβ1 : β < 1) :
    ∃ C > (0 : ℝ), ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ^ (-β) * polyB β y ≤ C := by
  have h1 : β ≠ 1 := hβ1.ne
  have hden : 0 < |β * (β - 1)| := abs_pos.mpr (mul_ne_zero hβ (sub_ne_zero.mpr h1))
  refine ⟨(1 + |β - 1| + |β|) / |β * (β - 1)|, by positivity, fun y hy ↦ ?_⟩
  rw [polyB_def, ite_eq_right h1]
  have heq : y ^ (-β) * ((y + (β - 1) * y ^ (1 + β) - β * y ^ β) / (β * (β - 1))) =
      (y ^ (1 - β) + (β - 1) * y - β) / (β * (β - 1)) := by
    have hp1 : y ^ (-β) * y = y ^ (1 - β) := rpow_add_one_eq hy.1 (by ring)
    have hp2 : y ^ (-β) * y ^ (1 + β) = y := by
      rw [← Real.rpow_add hy.1, show -β + (1 + β) = 1 by ring, Real.rpow_one]
    have hp3 : y ^ (-β) * y ^ β = 1 := by
      rw [← Real.rpow_add hy.1, neg_add_cancel, Real.rpow_zero]
    rw [mul_div_assoc', mul_sub, mul_add, hp1, mul_left_comm, hp2, mul_left_comm, hp3, mul_one]
  rw [heq]; refine (le_abs_self _).trans ?_; rw [abs_div]
  refine div_le_div_of_nonneg_right ?_ hden.le
  have h1y : |y ^ (1 - β)| ≤ 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    exact Real.rpow_le_one hy.1.le hy.2.le (by linarith)
  have h2y : |(β - 1) * y| ≤ |β - 1| := by
    rw [abs_mul, abs_of_pos hy.1]; exact mul_le_of_le_one_right (abs_nonneg _) hy.2.le
  calc |y ^ (1 - β) + (β - 1) * y - β|
      ≤ |y ^ (1 - β) + (β - 1) * y| + |β| := abs_sub _ _
    _ ≤ |y ^ (1 - β)| + |(β - 1) * y| + |β| := by
        linarith [abs_add_le (y ^ (1 - β)) ((β - 1) * y)]
    _ ≤ 1 + |β - 1| + |β| := by linarith

/-- **Lemma `\label{existencelemma}`(i)** (`Polytropic_prestressed12.tex`, lines 2110, 2135–2157,
generalized to `α ≥ 0`): if a maximal regular polytropic radial solution has finite maximal radius
`R_max = (R₀ : ℝ)`, then `δ(r) → 0`, `η(r) → η_R > 0`, and `δ(r) / η(r) → 0` as `r → R₀⁻`. -/
theorem IsMaximalPolyRadialSol.tendsto_zero_of_lt_top {γ β θ α δc R₀ : ℝ} {δ : ℝ → ℝ}
    (hβ : β ≠ 0) (hθ : 0 < θ) (hα : 0 ≤ α)
    (hmax : IsMaximalPolyRadialSol γ β θ α δc (R₀ : WithTop ℝ) δ) :
    Tendsto δ (𝓝[<] R₀) (𝓝 0) ∧
      (∃ η_R > (0 : ℝ), Tendsto (avgDensityStatic δ) (𝓝[<] R₀) (𝓝 η_R)) ∧
      Tendsto (fun r ↦ δ r / avgDensityStatic δ r) (𝓝[<] R₀) (𝓝 0) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hsol : IsPolyRadialSol γ β θ α (R₀ : WithTop ℝ) δ := hmax.1.1
  have hR₀ : 0 < R₀ := WithTop.coe_pos.mp hsol.1
  have hδc : 0 < δc := hmax.2.1 ▸ hsol.pos_zero
  have hmono := hsol.lt_avgDensityStatic_and_deriv_neg hβ hθ hα
  have hη_anti : AntitoneOn η (Set.Ico 0 R₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R₀)
      (by simpa [staticInterval_coe] using hsol.continuousOn_avgDensityStatic) ?_ ?_
    · rw [interior_Ico]; exact fun r hr ↦ (hsol.hasDerivAt_avgDensityStatic
        (by simpa [staticIntervalOpen_coe] using hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      exact fun r hr ↦ (hmono r (by simpa [staticIntervalOpen_coe] using hr)).2.le
  have hη_le : ∀ r ∈ Set.Ico 0 R₀, η r ≤ δc := fun r hr ↦ by
    have := hη_anti ⟨le_rfl, hR₀⟩ hr hr.1; simpa [η, hmax.2.1] using this
  have hδ_lt : ∀ r ∈ Set.Ioo 0 R₀, δ r < η r := fun r hr ↦
    (hmono r (by simpa [staticIntervalOpen_coe] using hr)).1
  have hδ_pos : ∀ r ∈ Set.Ico 0 R₀, 0 < δ r := fun r hr ↦
    hsol.2.2.2.1 r (by simpa [staticInterval_coe] using hr)
  let a : ℝ := R₀ / 2
  have ha_pos : 0 < a := half_pos hR₀
  have ha_lt : a < R₀ := half_lt_self hR₀
  have hηa_pos : 0 < η a := hsol.avgDensityStatic_pos
    (by rw [staticInterval_coe]; exact ⟨ha_pos.le, ha_lt⟩)
  let η_min : ℝ := η a / 8
  have hηmin_pos : 0 < η_min := by positivity
  have hη_ge : ∀ r ∈ Set.Ico a R₀, η_min ≤ η r := fun r hr ↦ by
    have hmass_mono : MonotoneOn (fun s ↦ s ^ 3 * η s) (Set.Ico a R₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico a R₀)
        ((continuousOn_id.pow 3).mul (hsol.continuousOn_avgDensityStatic.mono fun s hs ↦ by
          rw [staticInterval_coe]; exact ⟨ha_pos.le.trans hs.1, hs.2⟩)) ?_ ?_
      · rw [interior_Ico]; intro s hs
        exact (((hasDerivAt_pow 3 s).fun_mul (hsol.hasDerivAt_avgDensityStatic
          (by rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hs.1, hs.2⟩))
          )).differentiableAt.differentiableWithinAt
      · rw [interior_Ico]; intro s hs
        have hd : HasDerivAt (fun u ↦ u ^ 3 * η u) (3 * δ s * s ^ 2) s := by
          refine ((show HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * s ^ 2) s by
            simpa using hasDerivAt_pow 3 s).fun_mul (hsol.hasDerivAt_avgDensityStatic
            (by rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hs.1, hs.2⟩))).congr_deriv ?_
          field_simp [(ha_pos.trans hs.1).ne']; ring
        rw [hd.deriv]; have hsp := ha_pos.trans hs.1
        have hδs := hδ_pos s ⟨hsp.le, hs.2⟩; positivity
    have hle := hmass_mono ⟨le_rfl, ha_lt⟩ hr hr.1
    have hrp : 0 < r := ha_pos.trans_le hr.1
    have hr3 : r ^ 3 ≤ R₀ ^ 3 := pow_le_pow_left₀ hrp.le hr.2.le 3
    have ha3 : a ^ 3 = R₀ ^ 3 / 8 := by dsimp [a]; ring
    dsimp only at hle; rw [ha3] at hle
    have h1 : R₀ ^ 3 / 8 * η a ≤ R₀ ^ 3 * η r := hle.trans
      (mul_le_mul_of_nonneg_right hr3 (hsol.avgDensityStatic_pos
        (by rw [staticInterval_coe]; exact ⟨hrp.le, hr.2⟩)).le)
    have hR3 : 0 < R₀ ^ 3 := pow_pos hR₀ 3
    dsimp only [η_min]; nlinarith
  obtain ⟨η_R, hηR_ge, hη_lim⟩ := exists_tendsto_nhdsLT_of_antitoneOn ha_lt
    (hη_anti.mono fun _ hr ↦ ⟨ha_pos.le.trans hr.1, hr.2⟩) hη_ge
  have hηR_pos : 0 < η_R := hηmin_pos.trans_le hηR_ge
  have hδ_lim_ex : ∃ L, Tendsto δ (𝓝[<] R₀) (𝓝 L) := by
    by_cases hβγ : β ≤ γ
    · obtain ⟨L, _, hL⟩ := exists_tendsto_nhdsLT_of_antitoneOn (f := δ) (m := 0) ha_lt
        (antitoneOn_of_deriv_nonpos (convex_Ico a R₀) (hsol.2.1.mono fun s hs ↦ by
          rw [staticInterval_coe]; exact ⟨ha_pos.le.trans hs.1, hs.2⟩)
          (by rw [interior_Ico]; exact fun r hr ↦ (hsol.2.2.2.2 r
            (by rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hr.1, hr.2⟩)
            ).differentiableAt.differentiableWithinAt)
          (by
            rw [interior_Ico]; intro r hr
            have hrO : r ∈ staticIntervalOpen (R₀ : WithTop ℝ) := by
              rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hr.1, hr.2⟩
            rw [(hsol.2.2.2.2 r hrO).deriv, polyRadialRHS_def]
            have hδr := hδ_pos r ⟨hrO.1.le, hr.2⟩
            have hηr := hsol.avgDensityStatic_pos (staticIntervalOpen_subset_staticInterval _ hrO)
            have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
              ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r ⟨hrO.1, hr.2⟩)⟩
            have hB := (polyB_pos hβ hy.1 hy.2.ne).le
            have ht1 : 3 * (β - γ) / r * polyB β (δ r / η r) * η r ≤ 0 := by
              have h1 : 3 * (β - γ) / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hrO.1.le
              exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1 hB) hηr.le
            have ht2 : 0 ≤ θ * r * η r ^ (1 - γ) * δ r * (η r + α) := by
              have := Real.rpow_pos_of_pos hηr (1 - γ); have hrp := hrO.1; positivity
            exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hy.1 _).le (by linarith)))
        (fun r hr ↦ (hδ_pos r ⟨ha_pos.le.trans hr.1, hr.2⟩).le)
      exact ⟨L, hL⟩
    · push Not at hβγ
      by_cases hβ2 : β ≤ 2
      · obtain ⟨CB, hCB, hB_bdd⟩ := polyB_mul_rpow_le_of_le_two hβ hβ2
        let Mη : ℝ := max (η_min ^ (β - γ)) (δc ^ (β - γ))
        let M : ℝ := 3 * (β - γ) / a * CB * δc + θ * R₀ * Mη * δc ^ (2 - β) * (δc + α)
        refine exists_tendsto_nhdsLT_of_deriv_bdd (M := M) (B := δc) ha_lt (by positivity)
          (hsol.2.1.mono fun s hs ↦ by rw [staticInterval_coe]; exact ⟨ha_pos.le.trans hs.1, hs.2⟩)
          (fun r hr ↦ ?_) (fun r hr ↦ (hδ_lt r ⟨ha_pos.trans_le hr.1, hr.2⟩).le.trans
            (hη_le r ⟨ha_pos.le.trans hr.1, hr.2⟩))
        have hrO : r ∈ staticIntervalOpen (R₀ : WithTop ℝ) := by
          rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hr.1, hr.2⟩
        have hd := hsol.2.2.2.2 r hrO
        refine ⟨hd.differentiableAt, ?_⟩; rw [hd.deriv, polyRadialRHS_def]
        have hδr := hδ_pos r ⟨hrO.1.le, hr.2⟩
        have hηr : 0 < η r := hηmin_pos.trans_le (hη_ge r ⟨hr.1.le, hr.2⟩)
        have hη_box : η r ∈ Set.Icc η_min δc := ⟨hη_ge r ⟨hr.1.le, hr.2⟩, hη_le r ⟨hrO.1.le, hr.2⟩⟩
        have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r ⟨hrO.1, hr.2⟩)⟩
        have hsplit : (δ r / η r) ^ (1 - β) * (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
            θ * r * η r ^ (1 - γ) * δ r * (η r + α)) =
            3 * (β - γ) / r * ((δ r / η r) ^ (1 - β) * polyB β (δ r / η r)) * η r -
            θ * r * η r ^ (β - γ) * δ r ^ (2 - β) * (η r + α) := by
          have hp : (δ r / η r) ^ (1 - β) * η r ^ (1 - γ) * δ r =
              η r ^ (β - γ) * δ r ^ (2 - β) := by
            rw [Real.div_rpow hδr.le hηr.le (1 - β), div_eq_mul_inv, ← Real.rpow_neg hηr.le]
            calc δ r ^ (1 - β) * η r ^ (-(1 - β)) * η r ^ (1 - γ) * δ r
                = (η r ^ (-(1 - β)) * η r ^ (1 - γ)) * (δ r ^ (1 - β) * δ r) := by ring
              _ = η r ^ (β - γ) * δ r ^ (2 - β) := by
                  rw [← Real.rpow_add hηr, show -(1 - β) + (1 - γ) = β - γ by ring,
                    rpow_add_one_eq hδr (by ring : 1 - β + 1 = 2 - β)]
          rw [mul_sub]; congr 1
          · ring
          · calc (δ r / η r) ^ (1 - β) * (θ * r * η r ^ (1 - γ) * δ r * (η r + α))
                = θ * r * ((δ r / η r) ^ (1 - β) * η r ^ (1 - γ) * δ r) * (η r + α) := by ring
              _ = θ * r * η r ^ (β - γ) * δ r ^ (2 - β) * (η r + α) := by rw [hp]; ring
        rw [hsplit]
        have ht1 : 0 ≤ 3 * (β - γ) / r * ((δ r / η r) ^ (1 - β) * polyB β (δ r / η r)) * η r := by
          have hB := (polyB_pos hβ hy.1 hy.2.ne).le
          have hrp := hrO.1; have hpr := (Real.rpow_pos_of_pos hy.1 (1 - β)).le; positivity
        have ht1_le : 3 * (β - γ) / r * ((δ r / η r) ^ (1 - β) * polyB β (δ r / η r)) * η r ≤
            3 * (β - γ) / a * CB * δc := by
          have h1 : 3 * (β - γ) / r ≤ 3 * (β - γ) / a :=
            div_le_div_of_nonneg_left (by linarith) ha_pos hr.1.le
          have h2 := hB_bdd _ hy
          have h3 := hη_box.2
          have hpr := (Real.rpow_pos_of_pos hy.1 (1 - β)).le
          have hB := (polyB_pos hβ hy.1 hy.2.ne).le
          gcongr
        have ht2 : 0 ≤ θ * r * η r ^ (β - γ) * δ r ^ (2 - β) * (η r + α) := by
          have h1 := Real.rpow_pos_of_pos hηr (β - γ); have h2 := Real.rpow_pos_of_pos hδr (2 - β)
          have hrp := hrO.1; positivity
        have ht2_le : θ * r * η r ^ (β - γ) * δ r ^ (2 - β) * (η r + α) ≤
            θ * R₀ * Mη * δc ^ (2 - β) * (δc + α) := by
          have h1 : η r ^ (β - γ) ≤ Mη := (rpow_bounds_on_Icc hηmin_pos hη_box).2
          have h2 : δ r ^ (2 - β) ≤ δc ^ (2 - β) :=
            Real.rpow_le_rpow hδr.le ((hδ_lt r ⟨hrO.1, hr.2⟩).le.trans hη_box.2) (by linarith)
          have h3 : η r + α ≤ δc + α := by linarith [hη_box.2]
          have h4 := hr.2.le
          have h1' := (Real.rpow_pos_of_pos hηr (β - γ)).le
          have h2' := (Real.rpow_pos_of_pos hδr (2 - β)).le
          gcongr
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · push Not at hβ2
        let Mη : ℝ := max (η_min ^ (β - γ)) (δc ^ (β - γ))
        let M : ℝ := β * (3 * (β - γ) / a * (1 / (β - 1)) * δc ^ β +
          θ * R₀ * Mη * δc * (δc + α))
        have hpow_lim : ∃ L', Tendsto (fun r ↦ (δ r) ^ β) (𝓝[<] R₀) (𝓝 L') := by
          refine exists_tendsto_nhdsLT_of_deriv_bdd (M := M) (B := δc ^ β) ha_lt (by
            have : 0 < β - 1 := by linarith
            have : 0 ≤ Mη := le_trans (Real.rpow_pos_of_pos hηmin_pos _).le (le_max_left _ _)
            positivity)
            ((hsol.2.1.mono fun s hs ↦ by
              rw [staticInterval_coe]; exact ⟨ha_pos.le.trans hs.1, hs.2⟩).rpow_const
              fun s hs ↦ Or.inl (hδ_pos s ⟨ha_pos.le.trans hs.1, hs.2⟩).ne')
            (fun r hr ↦ ?_) (fun r hr ↦ Real.rpow_le_rpow (hδ_pos r ⟨ha_pos.le.trans hr.1, hr.2⟩).le
              ((hδ_lt r ⟨ha_pos.trans_le hr.1, hr.2⟩).le.trans
                (hη_le r ⟨ha_pos.le.trans hr.1, hr.2⟩))
              (by linarith))
          have hrO : r ∈ staticIntervalOpen (R₀ : WithTop ℝ) := by
            rw [staticIntervalOpen_coe]; exact ⟨ha_pos.trans hr.1, hr.2⟩
          have hδr := hδ_pos r ⟨hrO.1.le, hr.2⟩
          have hηr : 0 < η r := hηmin_pos.trans_le (hη_ge r ⟨hr.1.le, hr.2⟩)
          have hη_box : η r ∈ Set.Icc η_min δc :=
            ⟨hη_ge r ⟨hr.1.le, hr.2⟩, hη_le r ⟨hrO.1.le, hr.2⟩⟩
          have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r ⟨hrO.1, hr.2⟩)⟩
          have hd := (hsol.2.2.2.2 r hrO).rpow_const (Or.inl hδr.ne') (p := β)
          refine ⟨hd.differentiableAt, ?_⟩; rw [hd.deriv, polyRadialRHS_def]
          have hsplit : ((δ r / η r) ^ (1 - β) *
              (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
                θ * r * η r ^ (1 - γ) * δ r * (η r + α))) * β * δ r ^ (β - 1) =
              β * (3 * (β - γ) / r * polyB β (δ r / η r) * η r ^ β -
                θ * r * η r ^ (β - γ) * δ r * (η r + α)) := by
            have hcancel : δ r ^ (β - 1) * (δ r / η r) ^ (1 - β) = η r ^ (β - 1) := by
              rw [Real.div_rpow hδr.le hηr.le, div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hδr,
                show β - 1 + (1 - β) = 0 by ring, Real.rpow_zero, one_mul,
                ← Real.rpow_neg hηr.le, show -(1 - β) = β - 1 by ring]
            have hlhs : ((δ r / η r) ^ (1 - β) *
                (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
                  θ * r * η r ^ (1 - γ) * δ r * (η r + α))) * β * δ r ^ (β - 1) =
                β * ((δ r ^ (β - 1) * (δ r / η r) ^ (1 - β)) *
                  (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
                    θ * r * η r ^ (1 - γ) * δ r * (η r + α))) := by ring
            rw [hlhs, hcancel]; congr 1; rw [mul_sub]; congr 1
            · calc η r ^ (β - 1) * (3 * (β - γ) / r * polyB β (δ r / η r) * η r)
                  = 3 * (β - γ) / r * polyB β (δ r / η r) * (η r ^ (β - 1) * η r) := by ring
                _ = 3 * (β - γ) / r * polyB β (δ r / η r) * η r ^ β := by
                    rw [rpow_add_one_eq hηr (by ring)]
            · calc η r ^ (β - 1) * (θ * r * η r ^ (1 - γ) * δ r * (η r + α))
                  = θ * r * (η r ^ (β - 1) * η r ^ (1 - γ)) * δ r * (η r + α) := by ring
                _ = θ * r * η r ^ (β - γ) * δ r * (η r + α) := by
                    rw [← Real.rpow_add hηr, show β - 1 + (1 - γ) = β - γ by ring]
          change |((δ r / η r) ^ (1 - β) *
              (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
                θ * r * η r ^ (1 - γ) * δ r * (η r + α))) * β * δ r ^ (β - 1)| ≤ M
          rw [hsplit]
          have ht1 : 0 ≤ 3 * (β - γ) / r * polyB β (δ r / η r) * η r ^ β := by
            have hB := (polyB_pos hβ hy.1 hy.2.ne).le; have hrp := hrO.1
            have hηp := (Real.rpow_pos_of_pos hηr β).le; positivity
          have ht1_le : 3 * (β - γ) / r * polyB β (δ r / η r) * η r ^ β ≤
              3 * (β - γ) / a * (1 / (β - 1)) * δc ^ β := by
            have h1 : 3 * (β - γ) / r ≤ 3 * (β - γ) / a :=
              div_le_div_of_nonneg_left (by linarith) ha_pos hr.1.le
            have h2 := polyB_le_of_gt_two hβ2 hy
            have h3 : η r ^ β ≤ δc ^ β := Real.rpow_le_rpow hηr.le hη_box.2 (by linarith)
            have hB := (polyB_pos hβ hy.1 hy.2.ne).le
            have hηp := (Real.rpow_pos_of_pos hηr β).le
            have hβm1 : 0 < β - 1 := by linarith
            gcongr
          have ht2 : 0 ≤ θ * r * η r ^ (β - γ) * δ r * (η r + α) := by
            have h1 := Real.rpow_pos_of_pos hηr (β - γ); have hrp := hrO.1; positivity
          have ht2_le : θ * r * η r ^ (β - γ) * δ r * (η r + α) ≤
              θ * R₀ * Mη * δc * (δc + α) := by
            have h1 : η r ^ (β - γ) ≤ Mη := (rpow_bounds_on_Icc hηmin_pos hη_box).2
            have h2 : δ r ≤ δc := (hδ_lt r ⟨hrO.1, hr.2⟩).le.trans hη_box.2
            have h3 : η r + α ≤ δc + α := by linarith [hη_box.2]
            have h4 := hr.2.le; have h1' := (Real.rpow_pos_of_pos hηr (β - γ)).le
            gcongr
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
        obtain ⟨L', hL'⟩ := hpow_lim
        have hL'_nn : 0 ≤ L' := ge_of_tendsto hL' (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀)
          fun r hr ↦ (Real.rpow_pos_of_pos (hδ_pos r ⟨hr.1.le, hr.2⟩) β).le)
        refine ⟨L' ^ (1 / β), ((Real.continuous_rpow_const (q := 1 / β)
          (by positivity)).continuousAt.tendsto.comp hL').congr'
            (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀) fun r hr ↦ by
              change (δ r ^ β) ^ (1 / β) = δ r
              rw [← Real.rpow_mul (hδ_pos r ⟨hr.1.le, hr.2⟩).le, mul_one_div_cancel hβ,
                Real.rpow_one])⟩
  obtain ⟨L, hL⟩ := hδ_lim_ex
  have hL_nn : 0 ≤ L := ge_of_tendsto hL (Filter.mem_of_superset (Ioo_mem_nhdsLT hR₀)
    fun r hr ↦ (hδ_pos r ⟨hr.1.le, hr.2⟩).le)
  have hL0 : L = 0 := by
    by_contra hne
    have hLpos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
    let K : Set (ℝ × ℝ × ℝ) := Set.Icc a R₀ ×ˢ (Set.Icc (L / 2) δc ×ˢ Set.Icc η_min δc)
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hK_sub : K ⊆ Set.Ioi 0 ×ˢ (Set.Ioi 0 ×ˢ Set.Ioi 0) := fun p hp ↦
      ⟨ha_pos.trans_le hp.1.1, (half_pos hLpos).trans_le hp.2.1.1, hηmin_pos.trans_le hp.2.2.1⟩
    have hexit := hmax.compact_exit hβ hK_comp hK_sub
    have hmem : ∀ᶠ r in 𝓝[<] R₀, (r, δ r, η r) ∈ K := by
      filter_upwards [hL.eventually (Ioi_mem_nhds (half_lt_self hLpos)),
        Ioo_mem_nhdsLT ha_lt] with r hδ_ge hr
      exact ⟨⟨hr.1.le, hr.2.le⟩,
        ⟨hδ_ge.le, (hδ_lt r ⟨ha_pos.trans hr.1, hr.2⟩).le.trans
          (hη_le r ⟨(ha_pos.trans hr.1).le, hr.2⟩)⟩,
        ⟨hη_ge r ⟨hr.1.le, hr.2⟩, hη_le r ⟨(ha_pos.trans hr.1).le, hr.2⟩⟩⟩
    obtain ⟨r, h1, h2⟩ := (hmem.and hexit).exists
    exact h2 h1
  subst hL0
  have hdiv : Tendsto (fun r ↦ δ r / avgDensityStatic δ r) (𝓝[<] R₀) (𝓝 (0 / η_R)) :=
    hL.div hη_lim hηR_pos.ne'
  rw [zero_div] at hdiv
  exact ⟨hL, ⟨η_R, hηR_pos, hη_lim⟩, hdiv⟩

/-- **Lemma `\label{existencelemma}`(ii)** (`Polytropic_prestressed12.tex`, lines 2111, 2158–2175,
including the repaired `β = 1` proof via integrating factor): if a maximal regular static
polytropic radial solution (`α = 0`) is global (`R_max = ⊤`), then `δ(r) → 0` and `η(r) → 0` as
`r → ∞`. -/
theorem IsMaximalPolyRadialSol.tendsto_zero_atTop {γ β θ δc : ℝ} {δ : ℝ → ℝ}
    (hβ : β ≠ 0) (hθ : 0 < θ) (hmax : IsMaximalPolyRadialSol γ β θ 0 δc ⊤ δ) :
    Tendsto δ atTop (𝓝 0) ∧ Tendsto (avgDensityStatic δ) atTop (𝓝 0) := by
  let η : ℝ → ℝ := avgDensityStatic δ
  have hsol : IsPolyRadialSol γ β θ 0 ⊤ δ := hmax.1.1
  have hδc : 0 < δc := hmax.2.1 ▸ hsol.pos_zero
  have hmono := hsol.lt_avgDensityStatic_and_deriv_neg hβ hθ le_rfl
  have hη_anti : AntitoneOn η (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (by simpa [staticInterval_top] using hsol.continuousOn_avgDensityStatic) ?_ ?_
    · rw [interior_Ici]; exact fun r hr ↦ (hsol.hasDerivAt_avgDensityStatic
        (by simpa [staticIntervalOpen_top] using hr)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      exact fun r hr ↦ (hmono r (by simpa [staticIntervalOpen_top] using hr)).2.le
  have hη_le : ∀ r ∈ Set.Ici (0 : ℝ), η r ≤ δc := fun r hr ↦ by
    have := hη_anti le_rfl hr hr; simpa [η, hmax.2.1] using this
  have hδ_lt : ∀ r ∈ Set.Ioi (0 : ℝ), δ r < η r := fun r hr ↦
    (hmono r (by simpa [staticIntervalOpen_top] using hr)).1
  have hδ_pos : ∀ r ∈ Set.Ici (0 : ℝ), 0 < δ r := fun r hr ↦
    hsol.2.2.2.1 r (by simpa [staticInterval_top] using hr)
  obtain ⟨η_inf, hηinf_nn, hη_lim⟩ := exists_tendsto_atTop_of_antitoneOn hη_anti
    fun r hr ↦ (hsol.avgDensityStatic_pos (by simpa [staticInterval_top] using hr)).le
  rcases eq_or_lt_of_le hηinf_nn with hη0 | hηinf_pos
  · rw [← hη0] at hη_lim
    refine ⟨squeeze_zero' (Filter.mem_of_superset (Filter.Ioi_mem_atTop 0) fun r hr ↦
      (hδ_pos r hr.le).le) (Filter.mem_of_superset (Filter.Ioi_mem_atTop 0) fun r hr ↦
      (hδ_lt r hr).le) hη_lim, hη_lim⟩
  · exfalso
    have hη_ge : ∀ r ∈ Set.Ici (0 : ℝ), η_inf ≤ η r := fun r hr ↦
      le_of_tendsto hη_lim (Filter.mem_of_superset (Filter.Ici_mem_atTop r) fun s hs ↦
        hη_anti hr (hr.trans hs) hs)
    have hδ_to_zero_of_anti : ∀ R₁ ≥ (1 : ℝ), (∀ r ∈ Set.Ioi R₁, deriv δ r ≤ 0) →
        Tendsto δ atTop (𝓝 0) := fun R₁ hR₁ hder_le ↦ by
      have hδ_anti : AntitoneOn δ (Set.Ici R₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici R₁) (hsol.2.1.mono fun s hs ↦ by
          rw [staticInterval_top]; exact (zero_le_one.trans hR₁).trans hs) ?_ ?_
        · rw [interior_Ici]; exact fun r hr ↦ (hsol.2.2.2.2 r (by
            rw [staticIntervalOpen_top]; exact (zero_lt_one.trans_le hR₁).trans hr)
            ).differentiableAt.differentiableWithinAt
        · rw [interior_Ici]; exact hder_le
      obtain ⟨δ_inf, hδinf_nn, hδ_lim⟩ := exists_tendsto_atTop_of_antitoneOn hδ_anti
        fun r hr ↦ (hδ_pos r ((zero_le_one.trans hR₁).trans hr)).le
      have hδ0 : δ_inf = 0 := by
        by_contra hne
        have hδinf_pos : 0 < δ_inf := lt_of_le_of_ne hδinf_nn (Ne.symm hne)
        have hδ_ge : ∀ r ∈ Set.Ici R₁, δ_inf ≤ δ r := fun r hr ↦
          le_of_tendsto hδ_lim (Filter.mem_of_superset (Filter.Ici_mem_atTop r) fun s hs ↦
            hδ_anti hr (hr.trans hs) hs)
        let y₀ : ℝ := δ_inf / δc
        have hy₀_pos : 0 < y₀ := div_pos hδinf_pos hδc
        have hB_cont : ContinuousOn (fun y ↦ y ^ (1 - β) * polyB β y) (Set.Icc y₀ 1) := by
          have h1 : ContinuousOn (fun y : ℝ ↦ y ^ (1 - β)) (Set.Icc y₀ 1) :=
            continuousOn_id.rpow_const fun y hy ↦ Or.inl (hy₀_pos.trans_le hy.1).ne'
          have h2 : ContinuousOn (polyB β) (Set.Icc y₀ 1) :=
            (((continuousOn_const.sub continuousOn_id).pow 2).mul
              ((contDiffOn_polyH β).continuousOn.mono
                (fun y (hy : y ∈ Set.Icc y₀ 1) ↦ hy₀_pos.trans_le hy.1))).congr
              fun y hy ↦ polyB_eq_sq_mul_polyH hβ (hy₀_pos.trans_le hy.1)
          exact h1.mul h2
        obtain ⟨CB', hCB'⟩ := isCompact_Icc.exists_bound_of_continuousOn hB_cont
        let CB : ℝ := max CB' 0
        let c₁ : ℝ := 3 * |β - γ| * CB * δc
        let c₂ : ℝ := θ * min (y₀ ^ (1 - β)) (1 ^ (1 - β)) *
          min (η_inf ^ (2 - γ)) (δc ^ (2 - γ)) * δ_inf
        have hc₂ : 0 < c₂ := by
          have h1 : 0 < min (y₀ ^ (1 - β)) (1 ^ (1 - β)) :=
            lt_min (Real.rpow_pos_of_pos hy₀_pos _) (by simp)
          have h2 : 0 < min (η_inf ^ (2 - γ)) (δc ^ (2 - γ)) :=
            lt_min (Real.rpow_pos_of_pos hηinf_pos _) (Real.rpow_pos_of_pos hδc _)
          positivity
        let R₂ : ℝ := max R₁ ((c₁ + 1) / c₂ + 1)
        have hR₂_ge : R₁ ≤ R₂ := le_max_left _ _
        have hR₂_pos : 0 < R₂ := (zero_lt_one.trans_le hR₁).trans_le hR₂_ge
        have hlin_anti : AntitoneOn (fun r ↦ δ r + r) (Set.Ici R₂) := by
          refine antitoneOn_of_deriv_nonpos (convex_Ici R₂)
            ((hsol.2.1.mono fun s hs ↦ by
              rw [staticInterval_top]; exact hR₂_pos.le.trans hs).add continuousOn_id) ?_ ?_
          · rw [interior_Ici]; exact fun r hr ↦ ((hsol.2.2.2.2 r (by
              rw [staticIntervalOpen_top]; exact hR₂_pos.trans hr)).differentiableAt.add
              differentiableAt_id).differentiableWithinAt
          · rw [interior_Ici]; intro r hr
            have hrO : r ∈ staticIntervalOpen ⊤ := by
              rw [staticIntervalOpen_top]; exact hR₂_pos.trans hr
            have hder := (hsol.2.2.2.2 r hrO).fun_add (hasDerivAt_id' r)
            rw [hder.deriv, polyRadialRHS_static (hηinf_pos.trans_le (hη_ge r hrO.1.le))]
            have hδr := hδ_ge r (hR₂_ge.trans hr.le)
            have hη_box : η r ∈ Set.Icc η_inf δc := ⟨hη_ge r hrO.1.le, hη_le r hrO.1.le⟩
            have hy_box : δ r / η r ∈ Set.Icc y₀ 1 :=
              ⟨div_le_div₀ (hδinf_pos.le.trans hδr) hδr (hηinf_pos.trans_le hη_box.1) hη_box.2,
                (div_le_one (hηinf_pos.trans_le hη_box.1)).mpr (hδ_lt r hrO.1).le⟩
            have hB_le : |(δ r / η r) ^ (1 - β) * polyB β (δ r / η r)| ≤ CB :=
              (Real.norm_eq_abs _ ▸ hCB' _ hy_box).trans (le_max_left _ _)
            have ht1 : (δ r / η r) ^ (1 - β) * (3 * (β - γ) / r * polyB β (δ r / η r) * η r) ≤
                c₁ / r := by
              have hrew : (δ r / η r) ^ (1 - β) * (3 * (β - γ) / r * polyB β (δ r / η r) * η r) =
                  3 * (β - γ) * ((δ r / η r) ^ (1 - β) * polyB β (δ r / η r)) * η r / r := by ring
              rw [hrew]; refine div_le_div_of_nonneg_right ?_ hrO.1.le
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                abs_of_pos (hηinf_pos.trans_le hη_box.1)]
              have h3 := hη_box.2
              have hCB0 : 0 ≤ CB := le_max_right _ _
              have hη_nn : 0 ≤ η r := (hηinf_pos.trans_le hη_box.1).le
              dsimp only [c₁]; gcongr
            have ht2 : c₂ * r ≤ (δ r / η r) ^ (1 - β) * (θ * r * η r ^ (2 - γ) * δ r) := by
              have h1 : min (y₀ ^ (1 - β)) (1 ^ (1 - β)) ≤ (δ r / η r) ^ (1 - β) :=
                (rpow_bounds_on_Icc hy₀_pos hy_box).1
              have h2 : min (η_inf ^ (2 - γ)) (δc ^ (2 - γ)) ≤ η r ^ (2 - γ) :=
                (rpow_bounds_on_Icc hηinf_pos hη_box).1
              have h1p : 0 ≤ min (y₀ ^ (1 - β)) (1 ^ (1 - β)) :=
                (lt_min (Real.rpow_pos_of_pos hy₀_pos _) (by simp)).le
              have h2p : 0 ≤ min (η_inf ^ (2 - γ)) (δc ^ (2 - γ)) :=
                (lt_min (Real.rpow_pos_of_pos hηinf_pos _) (Real.rpow_pos_of_pos hδc _)).le
              have hy1_nn : 0 ≤ (δ r / η r) ^ (1 - β) := h1p.trans h1
              have hη2_nn : 0 ≤ η r ^ (2 - γ) := h2p.trans h2
              have hrp := hrO.1
              have h3 : c₂ * r = min (y₀ ^ (1 - β)) (1 ^ (1 - β)) *
                  (θ * r * min (η_inf ^ (2 - γ)) (δc ^ (2 - γ)) * δ_inf) := by dsimp [c₂]; ring
              rw [h3]; gcongr
            have hr1 : 1 ≤ r := (hR₁.trans hR₂_ge).trans hr.le
            have hc1r : c₁ / r ≤ c₁ := div_le_self (by
              have : 0 ≤ CB := le_max_right _ _; positivity) hr1
            have hc2r : c₁ + 1 ≤ c₂ * r := by
              have : (c₁ + 1) / c₂ ≤ r := by
                have := (le_max_right R₁ ((c₁ + 1) / c₂ + 1)).trans hr.le; linarith
              rwa [div_le_iff₀ hc₂, mul_comm] at this
            rw [mul_sub]; linarith
        let r_bad : ℝ := R₂ + δ R₂ + 1
        have hr_bad : R₂ ≤ r_bad := by
          have := hδ_pos R₂ hR₂_pos.le; dsimp [r_bad]; linarith
        have hle := hlin_anti le_rfl hr_bad hr_bad
        have hpos := hδ_pos r_bad (hR₂_pos.le.trans hr_bad)
        dsimp only [r_bad] at hle; linarith
      rwa [hδ0] at hδ_lim
    have hδ_lim0 : Tendsto δ atTop (𝓝 0) := by
      by_cases hβγ : β ≤ γ
      · refine hδ_to_zero_of_anti 1 le_rfl fun r hr ↦ ?_
        have hrO : r ∈ staticIntervalOpen ⊤ := by
          rw [staticIntervalOpen_top]; exact zero_lt_one.trans hr
        rw [(hsol.2.2.2.2 r hrO).deriv,
          polyRadialRHS_static (hηinf_pos.trans_le (hη_ge r hrO.1.le))]
        have hδr := hδ_pos r hrO.1.le
        have hηr : 0 < η r := hηinf_pos.trans_le (hη_ge r hrO.1.le)
        have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r hrO.1)⟩
        have ht1 : 3 * (β - γ) / r * polyB β (δ r / η r) * η r ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hrO.1.le)
            (polyB_pos hβ hy.1 hy.2.ne).le) hηr.le
        have ht2 : 0 ≤ θ * r * η r ^ (2 - γ) * δ r := by
          have := Real.rpow_pos_of_pos hηr (2 - γ); have hrp := hrO.1; positivity
        exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hy.1 _).le (by linarith)
      · push Not at hβγ
        rcases lt_trichotomy β 1 with hβ1 | rfl | hβ1
        · obtain ⟨CB, hCB, hB_bdd⟩ := polyB_mul_neg_rpow_le_of_lt_one hβ hβ1
          let c₁ : ℝ := 3 * (β - γ) * CB
          let m₂ : ℝ := min (η_inf ^ (1 + β - γ)) (δc ^ (1 + β - γ))
          have hm₂ : 0 < m₂ := lt_min (Real.rpow_pos_of_pos hηinf_pos _)
            (Real.rpow_pos_of_pos hδc _)
          let c₂ : ℝ := θ * m₂
          have hc₁ : 0 < c₁ := by positivity
          have hc₂ : 0 < c₂ := by positivity
          let p : ℝ := (1 - β) * c₁
          let q : ℝ := (1 - β) * c₂
          have hp_pos : 0 < p := mul_pos (by linarith) hc₁
          have hq_pos : 0 < q := mul_pos (by linarith) hc₂
          let h : ℝ → ℝ := fun r ↦ r ^ p * (δ r) ^ (β - 1) - (q / (p + 2)) * r ^ (p + 2)
          have hh_mono : MonotoneOn h (Set.Ici 1) := by
            refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
            · exact ((continuousOn_id.rpow_const fun s hs ↦
                  Or.inl (zero_lt_one.trans_le hs).ne').mul
                ((hsol.2.1.mono fun s hs ↦ by
                  rw [staticInterval_top]; exact zero_le_one.trans hs).rpow_const
                  fun s hs ↦ Or.inl (hδ_pos s (zero_le_one.trans hs)).ne')).sub
                (continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
                  Or.inl (zero_lt_one.trans_le hs).ne'))
            · rw [interior_Ici]; intro r hr
              have hrp : 0 < r := zero_lt_one.trans hr
              have hδr := hδ_pos r hrp.le
              exact (((Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := p)).fun_mul
                ((hsol.2.2.2.2 r (by simpa using hrp)).rpow_const (Or.inl hδr.ne')
                  (p := β - 1))).fun_sub
                ((Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := p + 2)).const_mul
                  (q / (p + 2)))).differentiableAt.differentiableWithinAt
            · rw [interior_Ici]; intro r hr
              have hrp : 0 < r := zero_lt_one.trans hr
              have hδr := hδ_pos r hrp.le
              have hηr : 0 < η r := hηinf_pos.trans_le (hη_ge r hrp.le)
              have hη_box : η r ∈ Set.Icc η_inf δc := ⟨hη_ge r hrp.le, hη_le r hrp.le⟩
              have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r hrp)⟩
              have hδ'_le : polyRadialRHS γ β θ 0 r (δ r) (η r) ≤
                  (c₁ / r) * δ r - c₂ * r * (δ r) ^ (2 - β) := by
                rw [polyRadialRHS_static hηr]
                have hrew : (δ r / η r) ^ (1 - β) *
                    (3 * (β - γ) / r * polyB β (δ r / η r) * η r -
                      θ * r * η r ^ (2 - γ) * δ r) =
                    3 * (β - γ) / r * ((δ r / η r) ^ (-β) * polyB β (δ r / η r)) * δ r -
                    θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
                  have h1 : (δ r / η r) ^ (1 - β) * η r = (δ r / η r) ^ (-β) * δ r := by
                    rw [show 1 - β = -β + 1 by ring, Real.rpow_add hy.1, Real.rpow_one]
                    field_simp [hηr.ne']
                  have h2 : (δ r / η r) ^ (1 - β) * η r ^ (2 - γ) * δ r =
                      η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
                    rw [Real.div_rpow hδr.le hηr.le, div_eq_mul_inv, ← Real.rpow_neg hηr.le]
                    calc δ r ^ (1 - β) * η r ^ (-(1 - β)) * η r ^ (2 - γ) * δ r
                        = (η r ^ (-(1 - β)) * η r ^ (2 - γ)) * (δ r ^ (1 - β) * δ r) := by ring
                      _ = η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
                          rw [← Real.rpow_add hηr, show -(1 - β) + (2 - γ) = 1 + β - γ by ring,
                            rpow_add_one_eq hδr (by ring : 1 - β + 1 = 2 - β)]
                  rw [mul_sub]; congr 1
                  · calc (δ r / η r) ^ (1 - β) * (3 * (β - γ) / r * polyB β (δ r / η r) * η r)
                        = 3 * (β - γ) / r * polyB β (δ r / η r) *
                            ((δ r / η r) ^ (1 - β) * η r) := by ring
                      _ = 3 * (β - γ) / r * ((δ r / η r) ^ (-β) * polyB β (δ r / η r)) * δ r := by
                          rw [h1]; ring
                  · calc (δ r / η r) ^ (1 - β) * (θ * r * η r ^ (2 - γ) * δ r)
                        = θ * r * ((δ r / η r) ^ (1 - β) * η r ^ (2 - γ) * δ r) := by ring
                      _ = θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by rw [h2]; ring
                rw [hrew]
                have ht1 : 3 * (β - γ) / r * ((δ r / η r) ^ (-β) * polyB β (δ r / η r)) * δ r ≤
                    (c₁ / r) * δ r := by
                  have hB := hB_bdd _ hy
                  dsimp only [c₁]; rw [show 3 * (β - γ) * CB / r * δ r =
                    3 * (β - γ) / r * CB * δ r by ring]
                  gcongr
                have ht2 : c₂ * r * δ r ^ (2 - β) ≤ θ * r * η r ^ (1 + β - γ) * δ r ^ (2 - β) := by
                  have hm : m₂ ≤ η r ^ (1 + β - γ) := (rpow_bounds_on_Icc hηinf_pos hη_box).1
                  dsimp only [c₂]; rw [show θ * m₂ * r * δ r ^ (2 - β) =
                    θ * r * m₂ * δ r ^ (2 - β) by ring]
                  gcongr
                linarith
              have hd : HasDerivAt h (r ^ p * ((β - 1) * δ r ^ (β - 2) *
                  polyRadialRHS γ β θ 0 r (δ r) (η r) + (p / r) * δ r ^ (β - 1) - q * r)) r := by
                have h1 := Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := p)
                have h2 := (hsol.2.2.2.2 r (by simpa using hrp)).rpow_const (Or.inl hδr.ne')
                  (p := β - 1)
                have h3 := (Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := p + 2)).const_mul
                  (q / (p + 2))
                refine ((h1.fun_mul h2).fun_sub h3).congr_deriv ?_
                have hr1 : r ^ (p - 1) = r ^ p / r := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hrp, sub_eq_add_neg]
                have hr2 : r ^ (p + 2 - 1) = r ^ p * r := by
                  rw [show p + 2 - 1 = p + 1 by ring, rpow_add_one_eq hrp rfl]
                rw [hr1, hr2, show β - 1 - 1 = β - 2 by ring]
                field_simp [show p + 2 ≠ 0 by linarith, hrp.ne']; ring
              rw [hd.deriv]
              refine mul_nonneg (Real.rpow_pos_of_pos hrp p).le ?_
              have hneg : (β - 1) * δ r ^ (β - 2) < 0 :=
                mul_neg_of_neg_of_pos (by linarith) (Real.rpow_pos_of_pos hδr _)
              have hmul := mul_le_mul_of_nonpos_left hδ'_le hneg.le
              have heq : (β - 1) * δ r ^ (β - 2) * ((c₁ / r) * δ r - c₂ * r * δ r ^ (2 - β)) =
                  -(p / r) * δ r ^ (β - 1) + q * r := by
                have hd1 : δ r ^ (β - 2) * δ r = δ r ^ (β - 1) := rpow_add_one_eq hδr (by ring)
                have hd2 : δ r ^ (β - 2) * δ r ^ (2 - β) = 1 := by
                  rw [← Real.rpow_add hδr, show β - 2 + (2 - β) = 0 by ring, Real.rpow_zero]
                dsimp only [p, q]
                calc (β - 1) * δ r ^ (β - 2) * ((c₁ / r) * δ r - c₂ * r * δ r ^ (2 - β))
                    = (β - 1) * (c₁ / r) * (δ r ^ (β - 2) * δ r) -
                      (β - 1) * c₂ * r * (δ r ^ (β - 2) * δ r ^ (2 - β)) := by ring
                  _ = -((1 - β) * c₁ / r) * δ r ^ (β - 1) + (1 - β) * c₂ * r := by
                      rw [hd1, hd2]; ring
              linarith
          rw [Metric.tendsto_atTop]; intro ε hε
          let B : ℝ := max (ε ^ (β - 1)) 0 + |h 1|
          let R₁ : ℝ := max 1 (B * (p + 2) / q + 1)
          refine ⟨R₁, fun r hr ↦ ?_⟩
          have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
          have hrp : 0 < r := zero_lt_one.trans_le hr1
          have hle := hh_mono le_rfl hr1 hr1
          have hrp_ge1 : 1 ≤ r ^ p := Real.one_le_rpow hr1 hp_pos.le
          have hrp_pos : 0 < r ^ p := zero_lt_one.trans_le hrp_ge1
          have hpow : (q / (p + 2)) * r ^ 2 - |h 1| ≤ (δ r) ^ (β - 1) := by
            have h1 : h 1 + (q / (p + 2)) * r ^ (p + 2) ≤ r ^ p * (δ r) ^ (β - 1) := by
              dsimp only [h] at hle; linarith
            have h2 : r ^ (p + 2) = r ^ p * r ^ 2 := by
              rw [Real.rpow_add hrp, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
            rw [h2] at h1
            have h3 : h 1 / r ^ p + (q / (p + 2)) * r ^ 2 ≤ (δ r) ^ (β - 1) := by
              have := div_le_div_of_nonneg_right h1 hrp_pos.le
              rw [add_div, mul_div_cancel_left₀ _ hrp_pos.ne',
                show q / (p + 2) * (r ^ p * r ^ 2) / r ^ p = q / (p + 2) * r ^ 2 by
                  field_simp [hrp_pos.ne']] at this
              exact this
            have h4 : -|h 1| ≤ h 1 / r ^ p := by
              rw [le_div_iff₀ hrp_pos]
              calc -|h 1| * r ^ p ≤ -|h 1| * 1 := by nlinarith [abs_nonneg (h 1)]
                _ ≤ h 1 := by linarith [neg_abs_le (h 1)]
            linarith
          have hr2 : B < (q / (p + 2)) * r ^ 2 - |h 1| + |h 1| := by
            have hB_lt : B * (p + 2) / q < r := by
              have := (le_max_right 1 (B * (p + 2) / q + 1)).trans hr; linarith
            have hrr : r ≤ r ^ 2 := by nlinarith
            have h1 : B * (p + 2) / q < r ^ 2 := hB_lt.trans_le hrr
            rw [div_lt_iff₀ hq_pos] at h1
            have : B < q / (p + 2) * r ^ 2 := by
              rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : (0 : ℝ) < p + 2)]; linarith
            linarith
          have hδ_pow : ε ^ (β - 1) < (δ r) ^ (β - 1) := by
            have : ε ^ (β - 1) ≤ B - |h 1| := by dsimp [B]; linarith [le_max_left (ε ^ (β - 1)) 0]
            linarith
          have hδ_lt_ε : δ r < ε := by
            by_contra hge; push Not at hge
            exact not_le_of_gt hδ_pow (Real.rpow_le_rpow_of_nonpos hε hge (by linarith))
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos r hrp.le)]; exact hδ_lt_ε
        · let c₁ : ℝ := 3 * (1 - γ)
          let m₃ : ℝ := min (η_inf ^ (2 - γ)) (δc ^ (2 - γ))
          have hm₃ : 0 < m₃ := lt_min (Real.rpow_pos_of_pos hηinf_pos _)
            (Real.rpow_pos_of_pos hδc _)
          let c₃ : ℝ := θ * m₃
          have hc₁ : 0 < c₁ := by linarith
          have hc₃ : 0 < c₃ := by positivity
          let h : ℝ → ℝ := fun r ↦
            r ^ c₁ * (Real.log (δ r) - Real.log δc) + (c₃ / (c₁ + 2)) * r ^ (c₁ + 2)
          have hh_anti : AntitoneOn h (Set.Ici 1) := by
            refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
            · exact ((continuousOn_id.rpow_const fun s hs ↦
                  Or.inl (zero_lt_one.trans_le hs).ne').mul
                (((hsol.2.1.mono fun s hs ↦ by
                  rw [staticInterval_top]; exact zero_le_one.trans hs).log
                  fun s hs ↦ (hδ_pos s (zero_le_one.trans hs)).ne').sub continuousOn_const)).add
                (continuousOn_const.mul (continuousOn_id.rpow_const fun s hs ↦
                  Or.inl (zero_lt_one.trans_le hs).ne'))
            · rw [interior_Ici]; intro r hr
              have hrp : 0 < r := zero_lt_one.trans hr
              have hδr := hδ_pos r hrp.le
              exact (((Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := c₁)).fun_mul
                (((hsol.2.2.2.2 r (by simpa using hrp)).log hδr.ne').sub_const _)).fun_add
                ((Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := c₁ + 2)).const_mul
                  (c₃ / (c₁ + 2)))).differentiableAt.differentiableWithinAt
            · rw [interior_Ici]; intro r hr
              have hrp : 0 < r := zero_lt_one.trans hr
              have hδr := hδ_pos r hrp.le
              have hηr : 0 < η r := hηinf_pos.trans_le (hη_ge r hrp.le)
              have hη_box : η r ∈ Set.Icc η_inf δc := ⟨hη_ge r hrp.le, hη_le r hrp.le⟩
              have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r hrp)⟩
              have hlog_der : polyRadialRHS γ 1 θ 0 r (δ r) (η r) / δ r ≤
                  (c₁ / r) * (Real.log δc - Real.log (δ r)) - c₃ * r := by
                rw [polyRadialRHS_static hηr, sub_self, Real.rpow_zero, one_mul, polyB_def]
                simp only [ite_true]
                have hrew : (3 * (1 - γ) / r *
                    (δ r / η r * (δ r / η r - Real.log (δ r / η r) - 1)) *
                    η r - θ * r * η r ^ (2 - γ) * δ r) / δ r =
                    (c₁ / r) * (δ r / η r - Real.log (δ r / η r) - 1) -
                      θ * r * η r ^ (2 - γ) := by
                  dsimp only [c₁]; field_simp [hδr.ne', hηr.ne', hrp.ne']
                rw [hrew]
                have h1 : δ r / η r - Real.log (δ r / η r) - 1 ≤ Real.log δc - Real.log (δ r) := by
                  rw [Real.log_div hδr.ne' hηr.ne']
                  linarith [hy.2, Real.log_le_log hηr hη_box.2]
                have h2 : c₃ * r ≤ θ * r * η r ^ (2 - γ) := by
                  have hm : m₃ ≤ η r ^ (2 - γ) := (rpow_bounds_on_Icc hηinf_pos hη_box).1
                  dsimp only [c₃]; rw [show θ * m₃ * r = θ * r * m₃ by ring]; gcongr
                have h3 : (c₁ / r) * (δ r / η r - Real.log (δ r / η r) - 1) ≤
                    (c₁ / r) * (Real.log δc - Real.log (δ r)) :=
                  mul_le_mul_of_nonneg_left h1 (div_pos hc₁ hrp).le
                linarith
              have hd : HasDerivAt h (r ^ c₁ * (polyRadialRHS γ 1 θ 0 r (δ r) (η r) / δ r +
                  (c₁ / r) * (Real.log (δ r) - Real.log δc) + c₃ * r)) r := by
                have h1 := Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := c₁)
                have h2 := ((hsol.2.2.2.2 r (by simpa using hrp)).log hδr.ne').sub_const
                  (Real.log δc)
                have h3 := (Real.hasDerivAt_rpow_const (Or.inl hrp.ne') (p := c₁ + 2)).const_mul
                  (c₃ / (c₁ + 2))
                refine ((h1.fun_mul h2).fun_add h3).congr_deriv ?_
                have hr1 : r ^ (c₁ - 1) = r ^ c₁ / r := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hrp, sub_eq_add_neg]
                have hr2 : r ^ (c₁ + 2 - 1) = r ^ c₁ * r := by
                  rw [show c₁ + 2 - 1 = c₁ + 1 by ring, rpow_add_one_eq hrp rfl]
                rw [hr1, hr2]; field_simp [show c₁ + 2 ≠ 0 by linarith, hrp.ne']; ring
              rw [hd.deriv]
              exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hrp c₁).le (by linarith)
          rw [Metric.tendsto_atTop]; intro ε hε
          let B : ℝ := max (Real.log δc + |h 1| - Real.log ε) 0
          let R₁ : ℝ := max 1 (B * (c₁ + 2) / c₃ + 1)
          refine ⟨R₁, fun r hr ↦ ?_⟩
          have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
          have hrp : 0 < r := zero_lt_one.trans_le hr1
          have hle := hh_anti le_rfl hr1 hr1
          have hrc_ge1 : 1 ≤ r ^ c₁ := Real.one_le_rpow hr1 hc₁.le
          have hrc_pos : 0 < r ^ c₁ := zero_lt_one.trans_le hrc_ge1
          have hlog_le : Real.log (δ r) ≤ Real.log δc + |h 1| - (c₃ / (c₁ + 2)) * r ^ 2 := by
            have h2 : r ^ (c₁ + 2) = r ^ c₁ * r ^ 2 := by
              rw [Real.rpow_add hrp, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
            dsimp only [h] at hle; rw [h2] at hle
            have h3 := div_le_div_of_nonneg_right hle hrc_pos.le
            rw [add_div, mul_div_cancel_left₀ _ hrc_pos.ne',
              show c₃ / (c₁ + 2) * (r ^ c₁ * r ^ 2) / r ^ c₁ = c₃ / (c₁ + 2) * r ^ 2 by
                field_simp [hrc_pos.ne']] at h3
            have h4 : h 1 / r ^ c₁ ≤ |h 1| := by
              rw [div_le_iff₀ hrc_pos]
              calc h 1 ≤ |h 1| := le_abs_self _
                _ ≤ |h 1| * r ^ c₁ := le_mul_of_one_le_right (abs_nonneg _) hrc_ge1
            linarith
          have hB_lt : B < (c₃ / (c₁ + 2)) * r ^ 2 := by
            have h1 : B * (c₁ + 2) / c₃ < r ^ 2 := by
              have hle' := (le_max_right 1 (B * (c₁ + 2) / c₃ + 1)).trans hr
              nlinarith
            rw [div_lt_iff₀ hc₃] at h1
            rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith : (0 : ℝ) < c₁ + 2)]; linarith
          have hlog_lt : Real.log (δ r) < Real.log ε := by
            have : Real.log δc + |h 1| - Real.log ε ≤ B := le_max_left _ _; linarith
          have hδ_lt_ε : δ r < ε :=
            (Real.log_lt_log_iff (hδ_pos r hrp.le) hε).mp hlog_lt
          rw [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos r hrp.le)]; exact hδ_lt_ε
        · let m₃ : ℝ := min (η_inf ^ (2 - γ)) (δc ^ (2 - γ))
          have hm₃ : 0 < m₃ := lt_min (Real.rpow_pos_of_pos hηinf_pos _)
            (Real.rpow_pos_of_pos hδc _)
          let R₁ : ℝ := max 1 (3 * (β - γ) / ((β - 1) * (θ * m₃)) + 1)
          refine hδ_to_zero_of_anti R₁ (le_max_left _ _) fun r hr ↦ ?_
          have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
          have hrO : r ∈ staticIntervalOpen ⊤ := by
            rw [staticIntervalOpen_top]; exact zero_lt_one.trans hr1
          rw [(hsol.2.2.2.2 r hrO).deriv,
            polyRadialRHS_static (hηinf_pos.trans_le (hη_ge r hrO.1.le))]
          have hδr := hδ_pos r hrO.1.le
          have hηr : 0 < η r := hηinf_pos.trans_le (hη_ge r hrO.1.le)
          have hη_box : η r ∈ Set.Icc η_inf δc := ⟨hη_ge r hrO.1.le, hη_le r hrO.1.le⟩
          have hy : δ r / η r ∈ Set.Ioo (0 : ℝ) 1 :=
            ⟨div_pos hδr hηr, (div_lt_one hηr).mpr (hδ_lt r hrO.1)⟩
          have hrew : 3 * (β - γ) / r * polyB β (δ r / η r) * η r - θ * r * η r ^ (2 - γ) * δ r =
              δ r * (3 * (β - γ) / r * (polyB β (δ r / η r) / (δ r / η r)) -
                θ * r * η r ^ (2 - γ)) := by field_simp [hδr.ne', hηr.ne']
          rw [hrew]
          refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hy.1 _).le
            (mul_nonpos_of_nonneg_of_nonpos hδr.le ?_)
          have h1 : 3 * (β - γ) / r * (polyB β (δ r / η r) / (δ r / η r)) ≤
              3 * (β - γ) / ((β - 1) * r) := by
            have := polyB_div_le_of_gt_one hβ1 hy
            calc _ ≤ 3 * (β - γ) / r * (1 / (β - 1)) := by gcongr
              _ = 3 * (β - γ) / ((β - 1) * r) := by
                  have hβm1 : β - 1 ≠ 0 := by linarith
                  field_simp [hrO.1.ne', hβm1]
          have h2 : θ * m₃ * r ≤ θ * r * η r ^ (2 - γ) := by
            have hm : m₃ ≤ η r ^ (2 - γ) := (rpow_bounds_on_Icc hηinf_pos hη_box).1
            rw [show θ * m₃ * r = θ * r * m₃ by ring]; gcongr
          have h3 : 3 * (β - γ) / ((β - 1) * r) ≤ θ * m₃ * r := by
            have hbound : 3 * (β - γ) / ((β - 1) * (θ * m₃)) < r := by
              have := (le_max_right 1 (3 * (β - γ) / ((β - 1) * (θ * m₃)) + 1)).trans_lt hr
              linarith
            have hr2 : 3 * (β - γ) / ((β - 1) * (θ * m₃)) ≤ r ^ 2 :=
              hbound.le.trans (by nlinarith)
            have hβm1 : 0 < β - 1 := by linarith
            rw [div_le_iff₀ (by positivity)] at hr2
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
    have hη_lim0 : Tendsto η atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M', hM'⟩ := Metric.tendsto_atTop.mp hδ_lim0 (ε / 2) (half_pos hε)
      let M : ℝ := max M' 1
      have hM1 : 1 ≤ M := le_max_right _ _
      have hMpos : 0 < M := zero_lt_one.trans_le hM1
      let R₁ : ℝ := max M (M * (2 * δc / ε + 1))
      refine ⟨R₁, fun r hr ↦ ?_⟩
      have hMr : M ≤ r := (le_max_left _ _).trans hr
      have hrp : 0 < r := hMpos.trans_le hMr
      have hc0M : ContinuousOn (fun s ↦ δ s * s ^ 2) (Set.Icc 0 M) :=
        (hsol.2.1.mono fun s hs ↦ by rw [staticInterval_top]; exact hs.1).mul
          (continuousOn_id.pow 2)
      have hcMr : ContinuousOn (fun s ↦ δ s * s ^ 2) (Set.Icc M r) :=
        (hsol.2.1.mono fun s hs ↦ by
          rw [staticInterval_top]; exact hMpos.le.trans hs.1).mul (continuousOn_id.pow 2)
      have hsplit : ∫ s in (0 : ℝ)..r, δ s * s ^ 2 =
          (∫ s in (0 : ℝ)..M, δ s * s ^ 2) + (∫ s in M..r, δ s * s ^ 2) :=
        (intervalIntegral.integral_add_adjacent_intervals (hc0M.intervalIntegrable_of_Icc hMpos.le)
          (hcMr.intervalIntegrable_of_Icc hMr)).symm
      have hi1 : ∫ s in (0 : ℝ)..M, δ s * s ^ 2 ≤ δc * (M ^ 3 / 3) := by
        have := intervalIntegral.integral_mono_on (μ := volume) hMpos.le
          (hc0M.intervalIntegrable_of_Icc hMpos.le)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 M) fun s hs ↦ by
            have hle : δ s ≤ δc := by
              rcases eq_or_lt_of_le hs.1 with rfl | hsp
              · exact hmax.2.1.le
              · exact (hδ_lt s hsp).le.trans (hη_le s hs.1)
            exact mul_le_mul_of_nonneg_right hle (sq_nonneg s)
        have hle' : ∫ s in (0 : ℝ)..M, δ s * s ^ 2 ≤ δc * (M ^ 3 / 3) := by
          simp only [Pi.mul_apply, intervalIntegral.integral_const_mul, integral_pow] at this
          norm_num at this; exact this
        exact hle'
      have hi2 : ∫ s in M..r, δ s * s ^ 2 ≤ (ε / 2) * (r ^ 3 / 3) := by
        have := intervalIntegral.integral_mono_on (μ := volume) hMr
          (hcMr.intervalIntegrable_of_Icc hMr)
          ((continuous_const.mul (continuous_pow 2)).intervalIntegrable M r) fun s hs ↦ by
            have hsm : M' ≤ s := (le_max_left M' 1).trans hs.1
            have hs_lt : δ s < ε / 2 := by
              have := hM' s hsm
              rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos s (hMpos.le.trans hs.1))] at this
            exact mul_le_mul_of_nonneg_right hs_lt.le (sq_nonneg s)
        simp only [Pi.mul_apply, intervalIntegral.integral_const_mul, integral_pow] at this
        norm_num at this
        have hM3 : 0 ≤ M ^ 3 := pow_nonneg hMpos.le 3
        nlinarith
      have hη_bd : η r ≤ δc * (M / r) ^ 3 + ε / 2 := by
        dsimp only [η]; rw [avgDensityStatic_of_pos _ hrp, hsplit]
        have hsum : (∫ s in (0 : ℝ)..M, δ s * s ^ 2) + (∫ s in M..r, δ s * s ^ 2) ≤
            δc * (M ^ 3 / 3) + (ε / 2) * (r ^ 3 / 3) := add_le_add hi1 hi2
        have hmul := mul_le_mul_of_nonneg_left hsum
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 3) (pow_nonneg hrp.le 3))
        refine hmul.trans_eq ?_; field_simp [hrp.ne']
      have hcube : δc * (M / r) ^ 3 < ε / 2 := by
        have hMr_lt : M / r < ε / (2 * δc) := by
          have hr_gt : M * (2 * δc / ε) < r := by
            have := (le_max_right M (M * (2 * δc / ε + 1))).trans hr; linarith
          rw [div_lt_div_iff₀ hrp (by positivity)]
          rw [mul_div_assoc', div_lt_iff₀ hε] at hr_gt; linarith
        have hMr_le1 : M / r ≤ 1 := (div_le_one hrp).mpr hMr
        have hcub : (M / r) ^ 3 ≤ M / r := by
          have hnn : 0 ≤ M / r := div_nonneg hMpos.le hrp.le
          calc (M / r) ^ 3 = (M / r) * (M / r) * (M / r) := by ring
            _ ≤ (M / r) * 1 * 1 := by gcongr
            _ = M / r := by ring
        calc δc * (M / r) ^ 3 ≤ δc * (M / r) := mul_le_mul_of_nonneg_left hcub hδc.le
          _ < δc * (ε / (2 * δc)) := mul_lt_mul_of_pos_left hMr_lt hδc
          _ = ε / 2 := by field_simp [hδc.ne']
      rw [Real.dist_eq, sub_zero, abs_of_pos (hηinf_pos.trans_le (hη_ge r hrp.le))]; linarith
    exact hηinf_pos.ne' (tendsto_nhds_unique hη_lim hη_lim0)

end ExistenceLemma

end Papers.arxiv_2104_11126
