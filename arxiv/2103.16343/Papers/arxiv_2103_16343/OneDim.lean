/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Taghavi, "A Dynamical approach to
   Quasi-Analytic type Problems", arXiv:2103.16343v2, https://arxiv.org/abs/2103.16343v2. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16343.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Grönwall's Inequality and One-Dimensional Dynamical Flat-Function Vanishing

Formalization of the differential Grönwall inequality (`Gronwal Inequality`) and Ali Taghavi's
dynamical proof (`Proof of Theorem 1`) of George Stoica's one-dimensional flat-function vanishing
theorem (Theorem 1) from `arXiv:2103.16343v2`:

1. **Differential Grönwall inequality (`gronwall_inequality`, `gronwall_const`)**:
   if `β, u : ℝ → ℝ` are continuous on `[a, b]` and `u` is differentiable on `(a, b)` with
   `u'(t) ≤ β(t) u(t)`, then `u(t) ≤ u(a) exp(∫_a^t β(s) ds)` for all `t ∈ [a, b]`.
2. **Right-isolated zeros (`exists_right_isolated_zero_Icc`)**:
   any continuous function `f` on `[0, 1]` with `f 0 = 0` that is not identically zero on
   `[0, 1]` possesses a right-isolated zero `x₀ ∈ [0, 1)`.
3. **One-dimensional vanishing theorem (`stoica_vanishing_of_flat`)**:
   if `f : ℝ → ℝ` is `C^1` on `[0, 1]`, infinitely differentiable at `0` within `[0, 1]` with
   `iteratedDerivWithin n f [0, 1] 0 = 0` for all `n : ℕ`, and satisfies
   `‖x * derivWithin f [0, 1] x‖ ≤ C * ‖f x‖` on `[0, 1]`, then `f x = 0` for all `x ∈ [0, 1]`.
4. **Dynamical reformulation and 1D `G.S.` operator (`stoica_vanishing_dynamical`,
   `isGSOperatorAt_oneDim_radial`)**:
   the radial vector field `X(x) = x` on `ℝ` is a `G.S.` operator at `0`.
5. **Non-vacuity and sharpness witnesses (`witness_gronwall_inequality`,
   `witness_exists_right_isolated_zero_Icc`, `witness_quasianalyticClass_exp`,
   `sharpness_stoica_not_flat`)**:
   concrete witnesses verifying non-vacuity of the hypotheses and sharpness of flatness at `0`.

## Main declarations

* `Papers.arxiv_2103_16343.gronwall_inequality`: differential Grönwall inequality on `[a, b]`.
* `Papers.arxiv_2103_16343.gronwall_const`: constant-coefficient specialization of
  `gronwall_inequality`.
* `Papers.arxiv_2103_16343.exists_right_isolated_zero_Icc`: existence of a right-isolated zero
  for a non-identically-zero continuous function on `[0, 1]` vanishing at `0`.
* `Papers.arxiv_2103_16343.stoica_vanishing_of_flat`: Theorem 1, proved via
  the dynamical reparametrization `u(t) = f(x₀ e^t)` and Grönwall's inequality.
* `Papers.arxiv_2103_16343.stoica_vanishing_dynamical`,
  `Papers.arxiv_2103_16343.isGSOperatorAt_oneDim_radial`: Remark 1 and the 1D `G.S.` property.
* `Papers.arxiv_2103_16343.witness_gronwall_inequality`,
  `Papers.arxiv_2103_16343.witness_exists_right_isolated_zero_Icc`,
  `Papers.arxiv_2103_16343.witness_quasianalyticClass_exp`,
  `Papers.arxiv_2103_16343.sharpness_stoica_not_flat`: non-vacuity and sharpness witnesses.

## Source correspondence

* `main.tex` (`arXiv:2103.16343v2`):
  * Theorem 1 (lines 35–37) and Proof of Theorem 1 (lines 87–100):
    `exists_right_isolated_zero_Icc`, `stoica_vanishing_of_flat`.
  * Gronwal Inequality (lines 55–57): `gronwall_inequality`, `gronwall_const`.
  * Remark 1 (lines 79–85) and Section "Discussions and further Researches" (line 126):
    `stoica_vanishing_dynamical`, `isGSOperatorAt_oneDim_radial`.

## Formalization notes

In the informal proof of Theorem 1 (`main.tex`, line 98), the upper endpoint
`t = ln(δ/x)` is misprinted once as `t = δ/x` and `(f(δ)/δ)^C` appears for `f(δ)/δ^C`; the
theorem statement itself is valid and proved here with the exact endpoint `Real.log (δ / x)`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval Manifold

namespace Papers.arxiv_2103_16343

/-! ### 1. Differential Grönwall Inequality -/

/-- **Differential Grönwall inequality** (`Gronwal Inequality` in `arXiv:2103.16343v2`): if `β`
and `u` are
continuous on `[a, b]` and `u` has derivative `u' t ≤ β t * u t` on `(a, b)`, then
`u t ≤ u a * Real.exp (∫ s in a..t, β s)` for every `t ∈ [a, b]`. -/
theorem gronwall_inequality {a b : ℝ} {β u u' : ℝ → ℝ} (hab : a ≤ b)
    (hβ : ContinuousOn β (Icc a b)) (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo a b, u' t ≤ β t * u t) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (∫ s in a..t, β s) := by
  let B : ℝ → ℝ := fun t ↦ ∫ s in a..t, β s
  let w : ℝ → ℝ := fun t ↦ u t * Real.exp (-B t)
  have hβ_int : IntervalIntegrable β volume a b := hβ.intervalIntegrable_of_Icc hab
  have hB_cont : ContinuousOn B (Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (by rw [uIcc_of_le hab]; exact hβ.integrableOn_Icc (μ := volume))
    rwa [uIcc_of_le hab] at hprim
  have hw_cont : ContinuousOn w (Icc a b) :=
    hu.mul (Real.continuous_exp.comp_continuousOn hB_cont.neg)
  have hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w ((u' t - β t * u t) * Real.exp (-B t)) t := by
    intro t ht
    have ht_mem : t ∈ Icc a b := Ioo_subset_Icc_self ht
    have hβ_t : ContinuousAt β t := hβ.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have hβ_int_t : IntervalIntegrable β volume a t :=
      hβ_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hab ▸ ht_mem))
    have hB_t : HasDerivAt B (β t) t :=
      intervalIntegral.integral_hasDerivAt_right hβ_int_t
        ⟨Ioo a b, Ioo_mem_nhds ht.1 ht.2,
          (hβ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        hβ_t
    have hexp_t : HasDerivAt (fun s ↦ Real.exp (-B s)) (Real.exp (-B t) * (-β t)) t :=
      hB_t.neg.exp
    convert (hu' t ht).mul hexp_t using 1
    ring
  have hw_anti : AntitoneOn w (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hw_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht' : t ∈ Ioo a b := by rwa [interior_Icc] at ht
      exact (hw_deriv t ht').differentiableAt.differentiableWithinAt
    · have ht' : t ∈ Ioo a b := by rwa [interior_Icc] at ht
      rw [(hw_deriv t ht').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hineq t ht'))
        (Real.exp_pos _).le
  intro t ht
  have hwa : w t ≤ w a := hw_anti (left_mem_Icc.mpr hab) ht ht.1
  have hBa : B a = 0 := intervalIntegral.integral_same
  simp only [w, hBa, neg_zero, Real.exp_zero, mul_one] at hwa
  have hpos : 0 < Real.exp (B t) := Real.exp_pos (B t)
  calc u t = u t * Real.exp (-B t) * Real.exp (B t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ u a * Real.exp (B t) := mul_le_mul_of_nonneg_right hwa hpos.le

/-- **Constant-coefficient Grönwall inequality**: if `u` is continuous on `[a, b]` and
`u'(t) ≤ c * u(t)` on `(a, b)`, then `u(t) ≤ u a * Real.exp (c * (t - a))` for `t ∈ [a, b]`. -/
theorem gronwall_const {a b c : ℝ} {u u' : ℝ → ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b))
    (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ioo a b, u' t ≤ c * u t) :
    ∀ t ∈ Icc a b, u t ≤ u a * Real.exp (c * (t - a)) := by
  intro t ht
  have h := gronwall_inequality hab continuousOn_const hu hu' hineq t ht
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-! ### 2. Right-Isolated Zeros and Theorem 1 -/

/-- If `f : ℝ → ℝ` is continuous on `[0, 1]`, vanishes at `0`, and is not identically zero on
`[0, 1]`, then `f` has a right-isolated zero `x₀ ∈ [0, 1)`. -/
theorem exists_right_isolated_zero_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hf0 : f 0 = 0) (hne : ∃ x ∈ Icc 0 1, f x ≠ 0) :
    ∃ x₀ ∈ Ico (0 : ℝ) 1, IsRightIsolatedZero f (Icc 0 1) x₀ := by
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := hne
  have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_mem.1 (fun h ↦ hx₁_ne (h ▸ hf0))
  let Z : Set ℝ := {x ∈ Icc (0 : ℝ) x₁ | f x = 0}
  have hZ_closed : IsClosed Z :=
    (hf.mono (Icc_subset_Icc_right hx₁_mem.2)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hZ_comp : IsCompact Z :=
    isCompact_Icc.of_isClosed_subset hZ_closed fun _ hx ↦ hx.1
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, hx₁_pos.le⟩, hf0⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := hZ_comp.exists_isMaxOn hZ_ne continuousOn_id
  have hx₀_lt_x₁ : x₀ < x₁ :=
    lt_of_le_of_ne hx₀_mem.1.2 (fun h ↦ hx₁_ne (h ▸ hx₀_mem.2))
  refine ⟨x₀, ⟨hx₀_mem.1.1, hx₀_lt_x₁.trans_le hx₁_mem.2⟩,
    ⟨hx₀_mem.1.1, hx₀_mem.1.2.trans hx₁_mem.2⟩, hx₀_mem.2, x₁ - x₀, sub_pos.mpr hx₀_lt_x₁, ?_, ?_⟩
  · intro t ht
    rw [add_sub_cancel] at ht
    exact ⟨hx₀_mem.1.1.trans ht.1.le, ht.2.trans hx₁_mem.2⟩
  · intro t ht hft
    rw [add_sub_cancel] at ht
    have htZ : t ∈ Z := ⟨⟨hx₀_mem.1.1.trans ht.1.le, ht.2⟩, hft⟩
    exact not_lt.mpr (hx₀_max htZ) ht.1

/-- **Theorem 1 (`arXiv:2103.16343v2`, proved via Taghavi's dynamical argument)**:
let `f : ℝ → ℝ` be `C^1` on `[0, 1]`, infinitely differentiable at `0` within `[0, 1]` with
`iteratedDerivWithin n f [0, 1] 0 = 0` for all `n : ℕ`. If there exists `C : ℝ` such that
`|x * derivWithin f [0, 1] x| ≤ C * |f x|` for all `x ∈ [0, 1]`, then `f x = 0` for every
`x ∈ [0, 1]`. -/
theorem stoica_vanishing_of_flat {f : ℝ → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (Icc 0 1))
    (hf_inf : ContDiffWithinAt ℝ ∞ f (Icc 0 1) 0)
    (hflat : ∀ n : ℕ, iteratedDerivWithin n f (Icc 0 1) 0 = 0)
    {C : ℝ} (hineq : ∀ x ∈ Icc (0 : ℝ) 1, |x * derivWithin f (Icc 0 1) x| ≤ C * |f x|) :
    ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  by_contra hnot
  push Not at hnot
  have hf0 : f 0 = 0 := by
    have h0 := hflat 0
    simpa [iteratedDerivWithin_zero] using h0
  obtain ⟨x₀, hx₀_ico, _, hfx₀, δ, hδ_pos, hsub, hnonzero⟩ :=
    exists_right_isolated_zero_Icc hf1.continuousOn hf0 hnot
  have hδ1 : x₀ + δ ≤ 1 := (hsub ⟨lt_add_of_pos_right x₀ hδ_pos, le_rfl⟩).2
  have hsign : (∀ x ∈ Ioc x₀ (x₀ + δ), 0 < f x) ∨ (∀ x ∈ Ioc x₀ (x₀ + δ), f x < 0) := by
    have hconn : IsPreconnected (Ioc x₀ (x₀ + δ)) := isPreconnected_Ioc
    have hcont_ioc : ContinuousOn f (Ioc x₀ (x₀ + δ)) := hf1.continuousOn.mono hsub
    have hne_pt : x₀ + δ ∈ Ioc x₀ (x₀ + δ) := ⟨lt_add_of_pos_right x₀ hδ_pos, le_rfl⟩
    rcases lt_or_gt_of_ne (hnonzero (x₀ + δ) hne_pt) with hneg | hpos
    · right
      intro x hx
      rcases lt_or_gt_of_ne (hnonzero x hx) with hx_neg | hx_pos
      · exact hx_neg
      · exfalso
        have h0_mem : (0 : ℝ) ∈ f '' Ioc x₀ (x₀ + δ) :=
          hconn.intermediate_value hne_pt hx hcont_ioc ⟨hneg.le, hx_pos.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := h0_mem
        exact hnonzero z hz_mem hz0
    · left
      intro x hx
      rcases lt_or_gt_of_ne (hnonzero x hx) with hx_neg | hx_pos
      · exfalso
        have h0_mem : (0 : ℝ) ∈ f '' Ioc x₀ (x₀ + δ) :=
          hconn.intermediate_value hx hne_pt hcont_ioc ⟨hx_neg.le, hpos.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := h0_mem
        exact hnonzero z hz_mem hz0
      · exact hx_pos
  suffices hpos_case : ∀ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Icc 0 1) →
      ContDiffWithinAt ℝ ∞ g (Icc 0 1) 0 →
      (∀ n : ℕ, iteratedDerivWithin n g (Icc 0 1) 0 = 0) →
      (∀ x ∈ Icc (0 : ℝ) 1, |x * derivWithin g (Icc 0 1) x| ≤ C * |g x|) →
      g x₀ = 0 → (∀ x ∈ Ioc x₀ (x₀ + δ), 0 < g x) → False by
    rcases hsign with hpos | hneg
    · exact hpos_case f hf1 hf_inf hflat hineq hfx₀ hpos
    · refine hpos_case (-f) hf1.neg hf_inf.neg (fun n ↦ ?_) (fun x hx ↦ ?_) (by simp [hfx₀])
        (fun x hx ↦ neg_pos.mpr (hneg x hx))
      · rw [iteratedDerivWithin_neg, hflat n, neg_zero]
      · have hdn : derivWithin (-f) (Icc 0 1) x = -derivWithin f (Icc 0 1) x :=
          ((hf1.differentiableOn one_ne_zero x hx).hasDerivWithinAt.neg).derivWithin
            (uniqueDiffOn_Icc zero_lt_one x hx)
        rw [hdn, Pi.neg_apply, mul_neg, abs_neg, abs_neg]
        exact hineq x hx
  intro g hg1 hg_inf hg_flat hg_ineq hgx₀ hg_pos
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (derivWithin g (Icc 0 1) x) x := by
    intro x hx
    have hd : DifferentiableAt ℝ g x :=
      (hg1.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
        (Icc_mem_nhds hx.1 hx.2)
    have hdw : derivWithin g (Icc 0 1) x = deriv g x :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
    rw [hdw]
    exact hd.hasDerivAt
  by_cases hx₀_pos : 0 < x₀
  · -- Case 1: `x₀ > 0`
    let T : ℝ := Real.log ((x₀ + δ) / x₀)
    have hT_pos : 0 < T := Real.log_pos ((one_lt_div hx₀_pos).mpr (lt_add_of_pos_right x₀ hδ_pos))
    let u : ℝ → ℝ := fun t ↦ g (x₀ * Real.exp t)
    have hmap : ∀ t ∈ Icc 0 T, x₀ * Real.exp t ∈ Icc 0 1 := by
      intro t ht
      refine ⟨mul_nonneg hx₀_pos.le (Real.exp_pos t).le, ?_⟩
      calc x₀ * Real.exp t ≤ x₀ * Real.exp T :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx₀_pos.le
        _ = x₀ + δ := by
            rw [Real.exp_log (div_pos (by linarith) hx₀_pos), mul_div_cancel₀ _ hx₀_pos.ne']
        _ ≤ 1 := hδ1
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      hg1.continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn hmap
    have hu_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt u (x₀ * Real.exp t * derivWithin g (Icc 0 1) (x₀ * Real.exp t)) t := by
      intro t ht
      have hxt_pos : 0 < x₀ * Real.exp t := mul_pos hx₀_pos (Real.exp_pos t)
      have hxt_lt1 : x₀ * Real.exp t < 1 := by
        calc x₀ * Real.exp t < x₀ * Real.exp T :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht.2) hx₀_pos
          _ = x₀ + δ := by
              rw [Real.exp_log (div_pos (by linarith) hx₀_pos), mul_div_cancel₀ _ hx₀_pos.ne']
          _ ≤ 1 := hδ1
      have hinner : HasDerivAt (fun s ↦ x₀ * Real.exp s) (x₀ * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul x₀
      exact ((hg_deriv (x₀ * Real.exp t) ⟨hxt_pos, hxt_lt1⟩).comp t hinner).congr_deriv
        (mul_comm _ _)
    have hu_ineq : ∀ t ∈ Ioo 0 T,
        x₀ * Real.exp t * derivWithin g (Icc 0 1) (x₀ * Real.exp t) ≤ C * u t := by
      intro t ht
      have hxt_mem : x₀ * Real.exp t ∈ Icc 0 1 := hmap t (Ioo_subset_Icc_self ht)
      have hxt_ioc : x₀ * Real.exp t ∈ Ioc x₀ (x₀ + δ) := by
        refine ⟨?_, ?_⟩
        · simpa using mul_lt_mul_of_pos_left (Real.one_lt_exp_iff.mpr ht.1) hx₀_pos
        · calc x₀ * Real.exp t ≤ x₀ * Real.exp T :=
                mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) hx₀_pos.le
            _ = x₀ + δ := by
                rw [Real.exp_log (div_pos (by linarith) hx₀_pos), mul_div_cancel₀ _ hx₀_pos.ne']
      have hg_xt_pos : 0 < u t := hg_pos (x₀ * Real.exp t) hxt_ioc
      calc x₀ * Real.exp t * derivWithin g (Icc 0 1) (x₀ * Real.exp t)
          ≤ |x₀ * Real.exp t * derivWithin g (Icc 0 1) (x₀ * Real.exp t)| := le_abs_self _
        _ ≤ C * |u t| := hg_ineq (x₀ * Real.exp t) hxt_mem
        _ = C * u t := by rw [abs_of_pos hg_xt_pos]
    have hgr := gronwall_const hT_pos.le hu_cont hu_deriv hu_ineq T (right_mem_Icc.mpr hT_pos.le)
    have hu0 : u 0 = 0 := by simp [u, hgx₀]
    have huT : u T = g (x₀ + δ) := by
      dsimp only [u, T]
      rw [Real.exp_log (div_pos (by linarith) hx₀_pos), mul_div_cancel₀ _ hx₀_pos.ne']
    rw [hu0, zero_mul, huT] at hgr
    exact not_lt.mpr hgr (hg_pos (x₀ + δ) ⟨lt_add_of_pos_right x₀ hδ_pos, le_rfl⟩)
  · -- Case 2: `x₀ = 0`
    have hx₀_eq : x₀ = 0 := le_antisymm (not_lt.mp hx₀_pos) hx₀_ico.1
    subst hx₀_eq
    rw [zero_add] at hδ1 hsub hg_pos
    have hC_pos : 0 ≤ C := by
      have hδ_mem : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ_pos.le, hδ1⟩
      have h1 := hg_ineq δ hδ_mem
      have hgδ_pos : 0 < g δ := hg_pos δ ⟨hδ_pos, le_rfl⟩
      have hnonneg : 0 ≤ C * |g δ| := (abs_nonneg _).trans h1
      rw [abs_of_pos hgδ_pos] at hnonneg
      exact nonneg_of_mul_nonneg_left hnonneg hgδ_pos
    obtain ⟨k, hk⟩ := exists_nat_gt C
    have hlim_g := hg_inf.tendsto_div_pow_zero_of_iteratedDerivWithin_eq_zero
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) hg_flat k
    let c₀ : ℝ := g δ / δ ^ k
    have hc₀_pos : 0 < c₀ := div_pos (hg_pos δ ⟨hδ_pos, le_rfl⟩) (pow_pos hδ_pos k)
    have hev_lim : ∀ᶠ y in 𝓝[Icc (0 : ℝ) 1 \ {0}] 0, ‖g y‖ / |y - 0| ^ k < c₀ :=
      hlim_g.eventually (Iio_mem_nhds hc₀_pos)
    have hsub_ioo : Ioo (0 : ℝ) (min δ 1) ⊆ Icc 0 1 \ {0} := fun y hy ↦
      ⟨⟨hy.1.le, hy.2.le.trans (min_le_right δ 1)⟩, hy.1.ne'⟩
    have hev_ioo : ∀ᶠ y in 𝓝[>] (0 : ℝ), y ∈ Ioo 0 (min δ 1) :=
      Ioo_mem_nhdsGT (lt_min hδ_pos zero_lt_one)
    obtain ⟨x, hx_bd, hx_ioo⟩ :=
      ((hev_lim.filter_mono
        ((nhdsWithin_le_of_mem hev_ioo).trans (nhdsWithin_mono 0 hsub_ioo))).and hev_ioo).exists
    have hx_pos : 0 < x := hx_ioo.1
    have hx_lt_δ : x < δ := lt_of_lt_of_le hx_ioo.2 (min_le_left δ 1)
    have hx_lt_1 : x < 1 := lt_of_lt_of_le hx_ioo.2 (min_le_right δ 1)
    let T : ℝ := Real.log (δ / x)
    have hT_pos : 0 < T := Real.log_pos ((one_lt_div hx_pos).mpr hx_lt_δ)
    let u : ℝ → ℝ := fun t ↦ g (x * Real.exp t)
    have hmap : ∀ t ∈ Icc 0 T, x * Real.exp t ∈ Icc 0 1 := by
      intro t ht
      refine ⟨mul_nonneg hx_pos.le (Real.exp_pos t).le, ?_⟩
      calc x * Real.exp t ≤ x * Real.exp T :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) hx_pos.le
        _ = δ := by rw [Real.exp_log (div_pos hδ_pos hx_pos), mul_div_cancel₀ _ hx_pos.ne']
        _ ≤ 1 := hδ1
    have hu_cont : ContinuousOn u (Icc 0 T) :=
      hg1.continuousOn.comp (continuous_const.mul Real.continuous_exp).continuousOn hmap
    have hu_deriv : ∀ t ∈ Ioo 0 T,
        HasDerivAt u (x * Real.exp t * derivWithin g (Icc 0 1) (x * Real.exp t)) t := by
      intro t ht
      have hxt_pos : 0 < x * Real.exp t := mul_pos hx_pos (Real.exp_pos t)
      have hxt_lt1 : x * Real.exp t < 1 := by
        calc x * Real.exp t < x * Real.exp T :=
              mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ht.2) hx_pos
          _ = δ := by rw [Real.exp_log (div_pos hδ_pos hx_pos), mul_div_cancel₀ _ hx_pos.ne']
          _ ≤ 1 := hδ1
      have hinner : HasDerivAt (fun s ↦ x * Real.exp s) (x * Real.exp t) t :=
        (Real.hasDerivAt_exp t).const_mul x
      exact ((hg_deriv (x * Real.exp t) ⟨hxt_pos, hxt_lt1⟩).comp t hinner).congr_deriv
        (mul_comm _ _)
    have hu_ineq : ∀ t ∈ Ioo 0 T,
        x * Real.exp t * derivWithin g (Icc 0 1) (x * Real.exp t) ≤ C * u t := by
      intro t ht
      have hxt_mem : x * Real.exp t ∈ Icc 0 1 := hmap t (Ioo_subset_Icc_self ht)
      have hxt_ioc : x * Real.exp t ∈ Ioc 0 δ := by
        refine ⟨mul_pos hx_pos (Real.exp_pos t), ?_⟩
        calc x * Real.exp t ≤ x * Real.exp T :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2.le) hx_pos.le
          _ = δ := by rw [Real.exp_log (div_pos hδ_pos hx_pos), mul_div_cancel₀ _ hx_pos.ne']
      calc x * Real.exp t * derivWithin g (Icc 0 1) (x * Real.exp t)
          ≤ |x * Real.exp t * derivWithin g (Icc 0 1) (x * Real.exp t)| := le_abs_self _
        _ ≤ C * |u t| := hg_ineq (x * Real.exp t) hxt_mem
        _ = C * u t := by rw [abs_of_pos (hg_pos (x * Real.exp t) hxt_ioc)]
    have hgr := gronwall_const hT_pos.le hu_cont hu_deriv hu_ineq T (right_mem_Icc.mpr hT_pos.le)
    have hu0 : u 0 = g x := by simp [u]
    have huT : u T = g δ := by
      dsimp only [u, T]
      rw [Real.exp_log (div_pos hδ_pos hx_pos), mul_div_cancel₀ _ hx_pos.ne']
    rw [hu0, huT] at hgr
    have hexp_CT : Real.exp (C * (T - 0)) = (δ / x) ^ C := by
      rw [sub_zero, mul_comm, Real.exp_mul, Real.exp_log (div_pos hδ_pos hx_pos)]
    rw [hexp_CT] at hgr
    have hratio_gt1 : 1 < δ / x := (one_lt_div hx_pos).mpr hx_lt_δ
    have hpow_le : (δ / x) ^ C ≤ (δ / x) ^ (k : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hratio_gt1.le hk.le
    have hgx_pos : 0 < g x := hg_pos x ⟨hx_pos, hx_lt_δ.le⟩
    have hgδ_le : g δ ≤ g x * (δ / x) ^ k := by
      calc g δ ≤ g x * (δ / x) ^ C := hgr
        _ ≤ g x * (δ / x) ^ (k : ℝ) := mul_le_mul_of_nonneg_left hpow_le hgx_pos.le
        _ = g x * (δ / x) ^ k := by rw [Real.rpow_natCast]
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hx_pos k)] at hgδ_le
    have hc₀_le : c₀ ≤ g x / x ^ k := by
      rw [le_div_iff₀ (pow_pos hx_pos k)]
      calc c₀ * x ^ k = (g δ * x ^ k) / δ ^ k := by simp [c₀, div_mul_eq_mul_div]
        _ ≤ g x := (div_le_iff₀ (pow_pos hδ_pos k)).mpr hgδ_le
    simp only [sub_zero, Real.norm_eq_abs, abs_of_pos hgx_pos, abs_of_pos hx_pos] at hx_bd
    linarith

/-! ### 3. Dynamical Reformulation (Remark 1) and 1D `G.S.` Operator -/

/-- **Remark 1 (`arXiv:2103.16343v2`, lines 79–85)**: dynamical formulation of Theorem 1 on
`EuclideanSpace ℝ (Fin 1)` for the radial vector field `X(x) = x`: any `C^1` function on an
open ball `ball 0 R` (`R > 0`) that is flat at `0` and satisfies
`|derivationalOp id f x| ≤ C * |f x|` vanishes identically on `ball 0 R`. -/
theorem stoica_vanishing_dynamical {R C : ℝ} (hR : 0 < R)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf1 : ContDiffOn ℝ 1 f (ball 0 R))
    (hflat : ContDiff.IsFlatAt f 0)
    (hineq : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R,
      |derivationalOp id f x| ≤ C * |f x|) :
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R, f x = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hsingle (y : ℝ) : EuclideanSpace.single 0 y = y • e₀ := by
    ext i
    fin_cases i
    simp [e₀]
  have hhalf : ∀ (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      ContDiffOn ℝ 1 g (ball 0 R) → ContDiff.IsFlatAt g 0 →
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R, |derivationalOp id g x| ≤ C * |g x|) →
      ∀ (r : ℝ), 0 < r → r < R → ∀ t ∈ Icc (0 : ℝ) 1, g ((r * t) • e₀) = 0 := by
    intro g hg1 hg_flat hg_ineq r hr0 hrR
    let ℓ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      ContinuousLinearMap.toSpanSingleton ℝ (r • e₀)
    let u : ℝ → ℝ := g ∘ ℓ
    have hℓ_apply (t : ℝ) : ℓ t = (r * t) • e₀ := by
      simp [ℓ, ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm]
    have hℓ_map : MapsTo ℓ (Icc 0 1) (ball 0 R) := by
      intro t ht
      rw [mem_ball, dist_zero_right, hℓ_apply]
      simp only [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos hr0,
        abs_of_nonneg ht.1]
      nlinarith [ht.2]
    have hu1 : ContDiffOn ℝ 1 u (Icc 0 1) :=
      hg1.comp (ℓ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn hℓ_map
    have hu_cd_zero : ContDiffAt ℝ ∞ u 0 := by
      have h0 : ℓ 0 = 0 := map_zero ℓ
      exact (h0 ▸ hg_flat.1).comp 0 ℓ.contDiff.contDiffAt
    have hu_taylor : ContDiff.IsTaylorFlatAt u 0 := by
      rw [ContDiff.isTaylorFlatAt_iff]
      intro k
      have hg_o : g =o[𝓝 (0 : EuclideanSpace ℝ (Fin 1))] fun y ↦ ‖y - 0‖ ^ k :=
        (ContDiff.isFlatAt_iff_isTaylorFlatAt hg_flat.1).mp hg_flat k
      have hcomp_o : u =o[𝓝 (0 : ℝ)] fun t ↦ ‖ℓ t - 0‖ ^ k :=
        hg_o.comp_tendsto (by simpa using ℓ.continuous.tendsto 0)
      have hbig : (fun t : ℝ ↦ ‖ℓ t - 0‖ ^ k) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ ‖t - 0‖ ^ k := by
        refine IsBigO.of_bound (‖ℓ‖ ^ k) (Eventually.of_forall fun t ↦ ?_)
        simp only [sub_zero, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (ℓ.le_opNorm t) k
      exact hcomp_o.trans_isBigO hbig
    have hu_flat_at : ContDiff.IsFlatAt u 0 :=
      (ContDiff.isFlatAt_iff_isTaylorFlatAt hu_cd_zero).mpr hu_taylor
    have hu_flat : ∀ n : ℕ, iteratedDerivWithin n u (Icc 0 1) 0 = 0 := by
      intro n
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hu_cd_zero.of_le (WithTop.coe_le_coe.mpr le_top)) (left_mem_Icc.mpr zero_le_one),
        iteratedDeriv, hu_flat_at.2 n]
      simp
    have hu_ineq : ∀ t ∈ Icc (0 : ℝ) 1, |t * derivWithin u (Icc 0 1) t| ≤ C * |u t| := by
      intro t ht
      have hℓ_deriv : HasDerivAt ℓ (r • e₀) t := by
        simpa [ℓ] using ℓ.hasDerivAt
      have hg_diff_t : DifferentiableAt ℝ g (ℓ t) :=
        (hg1.differentiableOn one_ne_zero (ℓ t) (hℓ_map ht)).differentiableAt
          (isOpen_ball.mem_nhds (hℓ_map ht))
      have hu_deriv_t : HasDerivAt u (fderiv ℝ g (ℓ t) (r • e₀)) t :=
        hg_diff_t.hasFDerivAt.comp_hasDerivAt t hℓ_deriv
      have hdw : derivWithin u (Icc 0 1) t = fderiv ℝ g (ℓ t) (r • e₀) :=
        hu_deriv_t.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
      rw [hdw]
      have hlin : t * fderiv ℝ g (ℓ t) (r • e₀) = derivationalOp id g (ℓ t) := by
        rw [derivationalOp_eq_fderiv, id_eq]
        have hvec : ℓ t = t • (r • e₀) := by
          rw [hℓ_apply, smul_smul, mul_comm]
        calc t * fderiv ℝ g (ℓ t) (r • e₀)
            = t * (r * fderiv ℝ g (ℓ t) e₀) := by rw [map_smul, smul_eq_mul]
          _ = fderiv ℝ g (ℓ t) (t • (r • e₀)) := by
              rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          _ = fderiv ℝ g (ℓ t) (ℓ t) := by rw [← hvec]
      rw [hlin]
      exact hg_ineq (ℓ t) (hℓ_map ht)
    intro t ht
    simpa [u, hℓ_apply] using
      stoica_vanishing_of_flat hu1 hu_cd_zero.contDiffWithinAt hu_flat hu_ineq t ht
  intro x hx
  have hx_norm : ‖x‖ < R := by simpa [dist_zero_right] using hx
  let r : ℝ := (‖x‖ + R) / 2
  have hr0 : 0 < r := show 0 < (‖x‖ + R) / 2 by linarith [norm_nonneg x]
  have hrR : r < R := show (‖x‖ + R) / 2 < R by linarith
  have hx_eq : x = (x 0) • e₀ := by
    rw [← hsingle]
    ext i; fin_cases i; simp
  have hx0_abs : |x 0| ≤ r := by
    have hnorm0 : |x 0| = ‖x‖ := by
      conv_rhs => rw [hx_eq]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs]
    change |x 0| ≤ (‖x‖ + R) / 2
    linarith
  rcases le_total 0 (x 0) with hx_nonneg | hx_nonpos
  · have ht_mem : x 0 / r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hx_nonneg hr0.le, (div_le_one hr0).mpr ((abs_of_nonneg hx_nonneg) ▸ hx0_abs)⟩
    have hval := hhalf f hf1 hflat hineq r hr0 hrR (x 0 / r) ht_mem
    have hr_mul : r * (x 0 / r) = x 0 := mul_div_cancel₀ _ hr0.ne'
    have hval' : f ((x 0) • e₀) = 0 := by simpa [hr_mul] using hval
    rwa [← hx_eq] at hval'
  · let negL : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let f_neg : EuclideanSpace ℝ (Fin 1) → ℝ := f ∘ negL
    have hf_neg_cd : ContDiffOn ℝ 1 f_neg (ball 0 R) := by
      refine hf1.comp (negL.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn fun y hy ↦ ?_
      simpa [negL] using hy
    have hf_neg_cd0 : ContDiffAt ℝ ∞ f_neg 0 := by
      have h0 : negL 0 = 0 := map_zero negL
      exact (h0 ▸ hflat.1).comp 0 negL.contDiff.contDiffAt
    have hf_neg_flat : ContDiff.IsFlatAt f_neg 0 := by
      refine (ContDiff.isFlatAt_iff_isTaylorFlatAt hf_neg_cd0).mpr ?_
      rw [ContDiff.isTaylorFlatAt_iff]
      intro k
      have hf_o : f =o[𝓝 (0 : EuclideanSpace ℝ (Fin 1))] fun y ↦ ‖y - 0‖ ^ k :=
        (ContDiff.isFlatAt_iff_isTaylorFlatAt hflat.1).mp hflat k
      have hcomp_o : f_neg =o[𝓝 (0 : EuclideanSpace ℝ (Fin 1))] fun y ↦ ‖negL y - 0‖ ^ k :=
        hf_o.comp_tendsto (by simpa using negL.continuous.tendsto 0)
      refine hcomp_o.congr' EventuallyEq.rfl (Eventually.of_forall fun y ↦ ?_)
      simp [negL]
    have hf_neg_ineq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R,
        |derivationalOp id f_neg y| ≤ C * |f_neg y| := by
      intro y hy
      have hy_neg : -y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) R := by simpa using hy
      have hf_diff : DifferentiableAt ℝ f (-y) :=
        (hf1.differentiableOn one_ne_zero (-y) hy_neg).differentiableAt
          (isOpen_ball.mem_nhds hy_neg)
      have hfd : fderiv ℝ f_neg y = (fderiv ℝ f (-y)).comp negL :=
        (hf_diff.hasFDerivAt.comp y negL.hasFDerivAt).fderiv
      rw [derivationalOp_eq_fderiv, hfd]
      have h1 : ((fderiv ℝ f (-y)).comp negL) (id y) = derivationalOp id f (-y) := by
        rw [derivationalOp_eq_fderiv, id_eq, ContinuousLinearMap.comp_apply]
        simp [negL]
      rw [h1]
      exact hineq (-y) hy_neg
    have ht_mem : (-x 0) / r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (neg_nonneg.mpr hx_nonpos) hr0.le,
        (div_le_one hr0).mpr ((abs_of_nonpos hx_nonpos) ▸ hx0_abs)⟩
    have hval := hhalf f_neg hf_neg_cd hf_neg_flat hf_neg_ineq r hr0 hrR ((-x 0) / r) ht_mem
    have hr_mul : r * ((-x 0) / r) = -x 0 := mul_div_cancel₀ _ hr0.ne'
    have hneg_single : -((-x 0) • e₀) = x := by
      rw [neg_smul, neg_neg, ← hx_eq]
    have hval' : f (-((-x 0) • e₀)) = 0 := by
      simpa [f_neg, negL, hr_mul] using hval
    rwa [hneg_single] at hval'

/-- **1D `G.S.` operator theorem (`arXiv:2103.16343v2`, Section 3)**: the radial derivational
operator `f ↦ (x ↦ x * f'(x))` on `EuclideanSpace ℝ (Fin 1)` is a `G.S.` operator at `0`. -/
theorem isGSOperatorAt_oneDim_radial :
    IsGSOperatorAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (derivationalOp (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))) 0 := by
  rw [isGSOperatorAt_modelSpace_iff]
  intro f c hflat hineq
  obtain ⟨u, hu_nhds, hcu⟩ :=
    hflat.1.contDiffOn (m := (1 : ℕ)) (WithTop.coe_le_coe.mpr le_top) (by simp)
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.nhds_basis_ball.mem_iff.mp hu_nhds
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.nhds_basis_ball.mem_iff.mp hineq
  let R : ℝ := min r₁ r₂
  have hR : 0 < R := lt_min hr₁ hr₂
  have hvanish := stoica_vanishing_dynamical hR
    ((hcu.mono hsub₁).mono (ball_subset_ball (min_le_left r₁ r₂))) hflat
    (fun x hx ↦ hball₂ (ball_subset_ball (min_le_right r₁ r₂) hx))
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 1)) hR] with x hx
  exact hvanish x hx

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Non-degenerate witness (`u t = Real.exp (2 * t)`, `β t = 2` on `[0, 1]`) satisfying all
hypotheses of `gronwall_inequality` and `gronwall_const` with `0 < u 1`. -/
theorem witness_gronwall_inequality :
    let u : ℝ → ℝ := fun t ↦ Real.exp (2 * t)
    let β : ℝ → ℝ := fun _ ↦ 2
    let u' : ℝ → ℝ := fun t ↦ 2 * Real.exp (2 * t)
    (0 : ℝ) ≤ 1 ∧ ContinuousOn β (Icc 0 1) ∧ ContinuousOn u (Icc 0 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt u (u' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u' t ≤ β t * u t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, u' t ≤ 2 * u t) ∧
      0 < u 1 := by
  refine ⟨zero_le_one, continuousOn_const,
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn,
    fun t _ ↦ ?_, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, Real.exp_pos _⟩
  exact ((Real.hasDerivAt_exp (2 * t)).comp t
    ((hasDerivAt_id t).const_mul (2 : ℝ))).congr_deriv (by ring)

/-- Non-trivial witness showing `0` is a right-isolated zero of `x ↦ x` on `[0, 1]` and
instantiating `exists_right_isolated_zero_Icc`. -/
theorem witness_exists_right_isolated_zero_Icc :
    IsRightIsolatedZero (fun x : ℝ ↦ x) (Icc 0 1) 0 := by
  obtain ⟨x₀, _, hx₀⟩ := exists_right_isolated_zero_Icc continuousOn_id rfl
    ⟨1, right_mem_Icc.mpr zero_le_one, one_ne_zero⟩
  have hx₀_eq : x₀ = 0 := hx₀.2.1
  rwa [hx₀_eq] at hx₀

/-- Non-vacuity witness showing `Real.exp` belongs to `quasianalyticClass 0 1 (fun _ ↦ Real.exp 1)`
defined via `iteratedDerivWithin`. -/
theorem witness_quasianalyticClass_exp :
    Real.exp ∈ quasianalyticClass 0 1 (fun _ ↦ Real.exp 1) := by
  have hexp_iter : ∀ n : ℕ, iteratedDeriv n Real.exp = Real.exp := by
    intro n
    induction n with
    | zero => exact iteratedDeriv_zero
    | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  refine ⟨Real.contDiff_exp.contDiffOn, 1, zero_lt_one, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (Real.contDiff_exp.contDiffAt.of_le le_top) hx, hexp_iter n,
    Real.norm_of_nonneg (Real.exp_pos x).le, one_pow, one_mul]
  exact Real.exp_le_exp.mpr hx.2

/-- Sharpness witness `f x = x` showing that flatness at `0` cannot be dropped in
`stoica_vanishing_of_flat` (Theorem 1). -/
theorem sharpness_stoica_not_flat :
    let f : ℝ → ℝ := fun x ↦ x
    ContDiffOn ℝ 1 f (Icc 0 1) ∧ ContDiffWithinAt ℝ ∞ f (Icc 0 1) 0 ∧ f 0 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |x * derivWithin f (Icc 0 1) x| ≤ 1 * |f x|) ∧ f 1 ≠ 0 := by
  refine ⟨contDiffOn_id, contDiffWithinAt_id, rfl, fun x hx ↦ ?_, one_ne_zero⟩
  have hderiv : derivWithin (fun y : ℝ ↦ y) (Icc 0 1) x = 1 :=
    (hasDerivWithinAt_id x (Icc 0 1)).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  simp [hderiv]

end Papers.arxiv_2103_16343

end
