module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2105_00601.KernelAndOperator

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Integral Taylor Quotients and Space-Time Regularity Extraction

Analytical building blocks for Section 3 (``) and Section 5
(``) of Amanda Gute and Xingjie Helen Li,
*Maximum Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems*
(`arXiv:2105.00601`, 2021-05-02 snapshot):

- **Interface-Aligned Continuous QNL Operator**: `qnlOpNonlocalInterface` assigns the interface
  node `x = 0` to `nonlocalOp` (`if x ≤ 0`), matching the `i ≤ N` vs `N < i ≤ N + r` split in
  `discreteQNLOp` and the Section 3 consistency proof, together with `qnlOpNonlocalInterface_const`
  and `qnlOpNonlocalInterface_eq_qnlOp_of_ne_zero`.
- **First-Moment Scaling**: `integral_zero_horizon_mul_rescaledKernel` proves
  `∫_0^δ s γ_δ(s) ds = δ⁻¹ ∫_0^1 u γ(u) du`.
- **Exact Integral Difference-Quotient Bounds**: quantitative first-order (forward, backward,
  symmetric) and second-order finite-difference remainder estimates on compact intervals `[a, b]`
  and explicit Euler temporal remainder bounds on `[0, T]`.
- **Joint `C^3` Regularity Extraction and `t = 0` PDE Extension**: `extract_space_time_bounds`
  and `hasDerivWithinAt_time_pde` extract uniform bounds on spatial derivatives up to order 3 and
  temporal derivatives up to order 2 on `[-1 - δ, 1] × [0, T]`, and extend the continuous PDE
  relation from `(0, T)` to `t = 0` by continuity.

## Main declarations

- `Papers.arxiv_2105_00601.qnlOpNonlocalInterface`,
  `Papers.arxiv_2105_00601.qnlOpNonlocalInterface_eq_qnlOp_of_ne_zero`.
- `Papers.arxiv_2105_00601.integral_zero_horizon_mul_rescaledKernel`.
- `Papers.arxiv_2105_00601.abs_forward_diff_sub_deriv_le`,
  `Papers.arxiv_2105_00601.abs_backward_diff_quot_sub_le`,
  `Papers.arxiv_2105_00601.abs_symm_first_diff_quot_sub_le`,
  `Papers.arxiv_2105_00601.abs_second_diff_sub_deriv2_le`,
  `Papers.arxiv_2105_00601.abs_second_diff_quot_sub_le`,
  `Papers.arxiv_2105_00601.abs_euler_time_step_le`.
- `Papers.arxiv_2105_00601.intervalIntegrable_shift_mul_rescaledKernel`,
  `Papers.arxiv_2105_00601.nonlocalOp_eq_zero_to_horizon`,
  `Papers.arxiv_2105_00601.intervalIntegrable_nonlocal_symm`.
- `Papers.arxiv_2105_00601.hasDerivWithinAt_time_pde`.

## Source correspondence

- Section 3 (``, `\eqref{NLconteqn}`–`\eqref{TError}`,
  lines 233–467): exact Taylor quotient identities and time-extension helpers supporting the
  consistency and convergence proofs.

## Formalization Notes

- `\eqref{QNL_op}` (lines 162, 166) assigns `x = 0` to `transitionalOp` while Section 3 (line 291)
  and `discreteQNLOp` assign `i = N` (`x_N = 0`) to `nonlocalOp`; `qnlOpNonlocalInterface` repairs
  the split at `x = 0` (`x ≤ 0`).
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Interface-Aligned Operator and First-Moment Scaling -/

section InterfaceOperator

/-- Continuous QNL coupling operator assigning the interface node `x = 0` to `nonlocalOp`
(`if x ≤ 0`), matching the `i ≤ N` vs `N < i ≤ N + r` branch split of `discreteQNLOp`. -/
noncomputable def qnlOpNonlocalInterface (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then nonlocalOp δ γ_δ u x
  else if x ≤ δ then transitionalOp δ γ_δ u x
  else iteratedDeriv 2 u x

/-- Definitional characterization of `qnlOpNonlocalInterface`. -/
theorem qnlOpNonlocalInterface_def (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) :
    qnlOpNonlocalInterface δ γ_δ u = fun x ↦
      if x ≤ 0 then nonlocalOp δ γ_δ u x
      else if x ≤ δ then transitionalOp δ γ_δ u x
      else iteratedDeriv 2 u x := rfl

@[simp, grind =]
theorem qnlOpNonlocalInterface_of_le_zero (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ≤ 0) :
    qnlOpNonlocalInterface δ γ_δ u x = nonlocalOp δ γ_δ u x := by
  simp [qnlOpNonlocalInterface_def, hx]

@[simp, grind =]
theorem qnlOpNonlocalInterface_of_pos_of_le (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxδ : x ≤ δ) :
    qnlOpNonlocalInterface δ γ_δ u x = transitionalOp δ γ_δ u x := by
  simp [qnlOpNonlocalInterface_def, not_le.mpr hx0, hxδ]

@[simp, grind =]
theorem qnlOpNonlocalInterface_of_gt (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 < x) (hxδ : δ < x) :
    qnlOpNonlocalInterface δ γ_δ u x = iteratedDeriv 2 u x := by
  simp [qnlOpNonlocalInterface_def, not_le.mpr hx0, not_le.mpr hxδ]

/-- Off the interface `x = 0`, `qnlOpNonlocalInterface` coincides with `qnlOp`. -/
theorem qnlOpNonlocalInterface_eq_qnlOp_of_ne_zero (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ≠ 0) :
    qnlOpNonlocalInterface δ γ_δ u x = qnlOp δ γ_δ u x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [qnlOpNonlocalInterface_of_le_zero δ γ_δ u hlt.le, qnlOp_of_lt_zero δ γ_δ u hlt]
  · exact absurd rfl hx
  · simp only [qnlOpNonlocalInterface_def, qnlOp_def, not_le.mpr hgt, not_lt.mpr hgt.le, ↓reduceIte]

@[simp]
theorem qnlOpNonlocalInterface_const (δ : ℝ) (γ_δ : ℝ → ℝ) (c x : ℝ) :
    qnlOpNonlocalInterface δ γ_δ (fun _ ↦ c) x = 0 := by
  simp only [qnlOpNonlocalInterface_def]; split_ifs
  · exact nonlocalOp_const δ γ_δ c x
  · exact transitionalOp_const δ γ_δ c x
  · simp [iteratedDeriv_const]

/-- Half-horizon first-moment scaling `∫_0^δ s γ_δ(s) ds = δ⁻¹ ∫_0^1 s γ(s) ds`. -/
theorem integral_zero_horizon_mul_rescaledKernel (γ : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, s * rescaledKernel δ γ s = δ⁻¹ * ∫ u in (0 : ℝ)..1, u * γ u := by
  have hcongr : ∫ s in (0 : ℝ)..δ, s * rescaledKernel δ γ s =
      ∫ s in (0 : ℝ)..δ, δ⁻¹ ^ 2 * ((s / δ) * γ (s / δ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hδ.le] at hs
    simp only [rescaledKernel_apply, abs_of_nonneg hs.1]
    field_simp [hδ.ne']
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun u ↦ u * γ u) hδ.ne', zero_div, div_self hδ.ne']
  simp only [smul_eq_mul]
  field_simp [hδ.ne']

end InterfaceOperator

/-! ### 2. Integral Taylor Identities and Difference-Quotient Bounds -/

section TaylorBounds

private lemma hasDerivAt_shift_pos {g g' : ℝ → ℝ} {a b x h : ℝ} (hh : h ≠ 0)
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hx : x ∈ Icc a b) (hxh : x + h ∈ Icc a b) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ g (x + τ * h)) (h * g' (x + θ * h)) θ := by
  have hc : x + θ * h ∈ Ioo a b := by
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · exact ⟨by nlinarith [hxh.1, hθ.2, hlt], by nlinarith [hx.2, hθ.1, hlt]⟩
    · exact ⟨by nlinarith [hx.1, hθ.1, hgt], by nlinarith [hxh.2, hθ.2, hgt]⟩
  have hdg : HasDerivAt g (g' (x + θ * h)) (x + θ * h) :=
    (hd (x + θ * h) (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)
  have haff : HasDerivAt (fun τ : ℝ ↦ x + τ * h) h θ :=
    ((hasDerivAt_const θ x).fun_add ((hasDerivAt_id θ).mul_const h)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun τ ↦ g (x + τ * h)) (g' (x + θ * h) * h) θ := hdg.comp θ haff
  exact hcomp.congr_deriv (by ring)

private lemma hasDerivAt_shift_neg {g g' : ℝ → ℝ} {a b x h : ℝ} (hh : h ≠ 0)
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt g (g' y) (Icc a b) y)
    (hx : x ∈ Icc a b) (hxh : x - h ∈ Icc a b) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun τ ↦ g (x - τ * h)) (-h * g' (x - θ * h)) θ := by
  have hc : x - θ * h ∈ Ioo a b := by
    rcases lt_or_gt_of_ne hh with hlt | hgt
    · exact ⟨by nlinarith [hx.1, hθ.1, hlt], by nlinarith [hxh.2, hθ.2, hlt]⟩
    · exact ⟨by nlinarith [hxh.1, hθ.2, hgt], by nlinarith [hx.2, hθ.1, hgt]⟩
  have hdg : HasDerivAt g (g' (x - θ * h)) (x - θ * h) :=
    (hd (x - θ * h) (Ioo_subset_Icc_self hc)).hasDerivAt (Icc_mem_nhds hc.1 hc.2)
  have haff : HasDerivAt (fun τ : ℝ ↦ x - τ * h) (-h) θ :=
    ((hasDerivAt_const θ x).fun_sub ((hasDerivAt_id θ).mul_const h)).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun τ ↦ g (x - τ * h)) (g' (x - θ * h) * (-h)) θ := hdg.comp θ haff
  exact hcomp.congr_deriv (by ring)

private lemma cont_shift_pos {g : ℝ → ℝ} {a b x h : ℝ} (hc : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hxh : x + h ∈ Icc a b) :
    ContinuousOn (fun θ ↦ g (x + θ * h)) (Icc 0 1) := by
  refine hc.comp (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_
  intro θ hθ
  rcases le_total 0 h with hh | hh
  · exact ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxh.2, hθ.2]⟩
  · exact ⟨by nlinarith [hxh.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩

private lemma cont_shift_neg {g : ℝ → ℝ} {a b x h : ℝ} (hc : ContinuousOn g (Icc a b))
    (hx : x ∈ Icc a b) (hxh : x - h ∈ Icc a b) :
    ContinuousOn (fun θ ↦ g (x - θ * h)) (Icc 0 1) := by
  have hmem : x + (-h) ∈ Icc a b := by simpa [sub_eq_add_neg] using hxh
  simpa [sub_eq_add_neg, mul_neg] using cont_shift_pos hc hx hmem

private lemma forward_diff_eq_integral {g g₁ : ℝ → ℝ} {a b x h : ℝ} (hh : h ≠ 0)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hx : x ∈ Icc a b) (hxh : x + h ∈ Icc a b) :
    (g (x + h) - g x) / h = ∫ θ in (0 : ℝ)..1, g₁ (x + θ * h) := by
  have hint : IntervalIntegrable (fun θ ↦ h * g₁ (x + θ * h)) volume 0 1 :=
    (continuousOn_const.mul (cont_shift_pos hcg₁ hx hxh)).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (cont_shift_pos hcg hx hxh) (fun θ hθ ↦ hasDerivAt_shift_pos hh hd hx hxh hθ) hint
  simp only [one_mul, zero_mul, add_zero] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  exact (div_eq_iff hh).mpr (by rw [mul_comm, hftc])

private lemma backward_diff_eq_integral {g g₁ : ℝ → ℝ} {a b x h : ℝ} (hh : h ≠ 0)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hx : x ∈ Icc a b) (hxh : x - h ∈ Icc a b) :
    (g (x - h) - g x) / h = -∫ θ in (0 : ℝ)..1, g₁ (x - θ * h) := by
  have hmem : x + (-h) ∈ Icc a b := by simpa [sub_eq_add_neg] using hxh
  have hfwd := forward_diff_eq_integral (neg_ne_zero.mpr hh) hcg hcg₁ hd hx hmem
  have heq : (g (x - h) - g x) / h = -((g (x + (-h)) - g x) / (-h)) := by
    rw [sub_eq_add_neg x h, div_neg, neg_neg]
  rw [heq, hfwd]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  simp [sub_eq_add_neg, mul_neg]

private lemma second_diff_eq_integral {g g₁ g₂ : ℝ → ℝ} {a b x h : ℝ} (hh : h ≠ 0)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hcg₂ : ContinuousOn g₂ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hxp : x + h ∈ Icc a b) (hxm : x - h ∈ Icc a b) (hx : x ∈ Icc a b) :
    (g (x + h) - 2 * g x + g (x - h)) / h ^ 2 =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * (g₂ (x + θ * h) + g₂ (x - θ * h)) := by
  let ψ : ℝ → ℝ := fun θ ↦
    (1 - θ) * h * (g₁ (x + θ * h) - g₁ (x - θ * h)) + (g (x + θ * h) + g (x - θ * h))
  let ψ' : ℝ → ℝ := fun θ ↦ (1 - θ) * h ^ 2 * (g₂ (x + θ * h) + g₂ (x - θ * h))
  have hcψ : ContinuousOn ψ (Icc 0 1) :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const |>.mul
      ((cont_shift_pos hcg₁ hx hxp).sub (cont_shift_neg hcg₁ hx hxm))).add
      ((cont_shift_pos hcg hx hxp).add (cont_shift_neg hcg hx hxm))
  have hint : IntervalIntegrable ψ' volume 0 1 :=
    ((continuousOn_const.sub continuousOn_id).mul continuousOn_const |>.mul
      ((cont_shift_pos hcg₂ hx hxp).add (cont_shift_neg hcg₂ hx hxm))).intervalIntegrable_of_Icc
      zero_le_one
  have hdψ : ∀ θ ∈ Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' θ) θ := by
    intro θ hθ
    have hd_a : HasDerivAt (fun τ ↦ (1 - τ) * h) (-h) θ := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ 1 - τ) (-1) θ := by
        simpa using (hasDerivAt_const θ (1 : ℝ)).fun_sub (hasDerivAt_id θ)
      simpa using h1.mul_const h
    have hd_b : HasDerivAt (fun τ ↦ g₁ (x + τ * h) - g₁ (x - τ * h))
        (h * g₂ (x + θ * h) + h * g₂ (x - θ * h)) θ :=
      ((hasDerivAt_shift_pos hh hd₂ hx hxp hθ).fun_sub
        (hasDerivAt_shift_neg hh hd₂ hx hxm hθ)).congr_deriv (by ring)
    have hd_c : HasDerivAt (fun τ ↦ g (x + τ * h) + g (x - τ * h))
        (h * g₁ (x + θ * h) - h * g₁ (x - θ * h)) θ :=
      ((hasDerivAt_shift_pos hh hd₁ hx hxp hθ).fun_add
        (hasDerivAt_shift_neg hh hd₁ hx hxm hθ)).congr_deriv (by ring)
    exact ((hd_a.fun_mul hd_b).fun_add hd_c).congr_deriv (by dsimp only [ψ']; ring)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcψ hdψ hint
  have hval : ψ 1 - ψ 0 = g (x + h) - 2 * g x + g (x - h) := by
    dsimp only [ψ]
    simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
    ring
  have hpull : ∫ θ in (0 : ℝ)..1, ψ' θ =
      h ^ 2 * ∫ θ in (0 : ℝ)..1, (1 - θ) * (g₂ (x + θ * h) + g₂ (x - θ * h)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_; dsimp only [ψ']; ring
  rw [hval, hpull] at hftc
  exact (div_eq_iff (pow_ne_zero 2 hh)).mpr (by linarith)

private lemma abs_lipschitz_on_Icc {f f' : ℝ → ℝ} {a b M : ℝ}
    (hd : ∀ y ∈ Icc a b, HasDerivWithinAt f (f' y) (Icc a b) y)
    (hbd : ∀ y ∈ Icc a b, |f' y| ≤ M) {y z : ℝ} (hy : y ∈ Icc a b) (hz : z ∈ Icc a b) :
    |f y - f z| ≤ M * |y - z| := by
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc a b) hd (fun w hw ↦ by simpa [Real.norm_eq_abs] using hbd w hw)
    (convex_Icc a b) hz hy

private lemma abs_integral_first_diff_le {g₁ g₂ : ℝ → ℝ} {a b M₂ d : ℝ}
    {u v : ℝ → ℝ} (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hcu : ContinuousOn (fun θ ↦ g₁ (u θ)) (Icc 0 1))
    (hcv : ContinuousOn (fun θ ↦ g₁ (v θ)) (Icc 0 1))
    (hu_mem : ∀ θ ∈ Icc (0 : ℝ) 1, u θ ∈ Icc a b)
    (hv_mem : ∀ θ ∈ Icc (0 : ℝ) 1, v θ ∈ Icc a b)
    (huv_dist : ∀ θ ∈ Icc (0 : ℝ) 1, |u θ - v θ| ≤ θ * d) :
    |∫ θ in (0 : ℝ)..1, (g₁ (u θ) - g₁ (v θ))| ≤ (1 / 2 : ℝ) * M₂ * d := by
  have hint_bd : IntervalIntegrable (fun θ : ℝ ↦ M₂ * d * θ) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hM₂ : 0 ≤ M₂ := (abs_nonneg (g₂ (u 0))).trans (hbd₂ _ (hu_mem 0 ⟨le_rfl, zero_le_one⟩))
  have hmono : ∫ θ in (0 : ℝ)..1, |g₁ (u θ) - g₁ (v θ)| ≤ ∫ θ in (0 : ℝ)..1, M₂ * d * θ := by
    refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      ((hcu.sub hcv).abs.intervalIntegrable_of_Icc zero_le_one) hint_bd fun θ hθ ↦ ?_
    calc
      |g₁ (u θ) - g₁ (v θ)| ≤ M₂ * |u θ - v θ| :=
        abs_lipschitz_on_Icc hd₂ hbd₂ (hu_mem θ hθ) (hv_mem θ hθ)
      _ ≤ M₂ * (θ * d) := mul_le_mul_of_nonneg_left (huv_dist θ hθ) hM₂
      _ = M₂ * d * θ := by ring
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (E := ℝ) (f := fun θ ↦ g₁ (u θ) - g₁ (v θ)) (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
  rw [Real.norm_eq_abs] at hni
  have hni' : |∫ θ in (0 : ℝ)..1, (g₁ (u θ) - g₁ (v θ))| ≤
      ∫ θ in (0 : ℝ)..1, |g₁ (u θ) - g₁ (v θ)| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ θ in (0 : ℝ)..1, (g₁ (u θ) - g₁ (v θ))| ≤
        ∫ θ in (0 : ℝ)..1, |g₁ (u θ) - g₁ (v θ)| := hni'
    _ ≤ ∫ θ in (0 : ℝ)..1, M₂ * d * θ := hmono
    _ = (1 / 2 : ℝ) * M₂ * d := by
        rw [intervalIntegral.integral_const_mul, integral_id]; norm_num; ring

private lemma abs_integral_second_diff_le {g₂ g₃ : ℝ → ℝ} {a b M₃ d : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hd₃ : ∀ y ∈ Icc a b, HasDerivWithinAt g₂ (g₃ y) (Icc a b) y)
    (hbd₃ : ∀ y ∈ Icc a b, |g₃ y| ≤ M₃)
    (hcf1 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ))) (Icc 0 1))
    (hcf2 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ))) (Icc 0 1))
    (hu1 : ∀ θ ∈ Icc (0 : ℝ) 1, u₁ θ ∈ Icc a b) (hv1 : ∀ θ ∈ Icc (0 : ℝ) 1, v₁ θ ∈ Icc a b)
    (hu2 : ∀ θ ∈ Icc (0 : ℝ) 1, u₂ θ ∈ Icc a b) (hv2 : ∀ θ ∈ Icc (0 : ℝ) 1, v₂ θ ∈ Icc a b)
    (hdu : ∀ θ ∈ Icc (0 : ℝ) 1, |u₁ θ - u₂ θ| ≤ θ * d)
    (hdv : ∀ θ ∈ Icc (0 : ℝ) 1, |v₁ θ - v₂ θ| ≤ θ * d) :
    |∫ θ in (0 : ℝ)..1,
        ((1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ)))| ≤
      (1 / 3 : ℝ) * M₃ * d := by
  have hint_bd : IntervalIntegrable (fun θ : ℝ ↦ 2 * M₃ * d * ((1 - θ) * θ)) volume 0 1 :=
    (continuous_const.mul
      ((continuous_const.sub continuous_id).mul continuous_id)).intervalIntegrable 0 1
  have hM₃ : 0 ≤ M₃ := (abs_nonneg (g₃ (u₁ 0))).trans (hbd₃ _ (hu1 0 ⟨le_rfl, zero_le_one⟩))
  have hmono : ∫ θ in (0 : ℝ)..1,
        |(1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ))| ≤
      ∫ θ in (0 : ℝ)..1, 2 * M₃ * d * ((1 - θ) * θ) := by
    refine intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1)
      ((hcf1.sub hcf2).abs.intervalIntegrable_of_Icc zero_le_one) hint_bd fun θ hθ ↦ ?_
    have hp := (abs_lipschitz_on_Icc hd₃ hbd₃ (hu1 θ hθ) (hu2 θ hθ)).trans
      (mul_le_mul_of_nonneg_left (hdu θ hθ) hM₃)
    have hm := (abs_lipschitz_on_Icc hd₃ hbd₃ (hv1 θ hθ) (hv2 θ hθ)).trans
      (mul_le_mul_of_nonneg_left (hdv θ hθ) hM₃)
    have heq : (1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ)) =
        (1 - θ) * ((g₂ (u₁ θ) - g₂ (u₂ θ)) + (g₂ (v₁ θ) - g₂ (v₂ θ))) := by ring
    rw [heq, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2)]
    calc
      (1 - θ) * |(g₂ (u₁ θ) - g₂ (u₂ θ)) + (g₂ (v₁ θ) - g₂ (v₂ θ))| ≤
          (1 - θ) * (|g₂ (u₁ θ) - g₂ (u₂ θ)| + |g₂ (v₁ θ) - g₂ (v₂ θ)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (sub_nonneg.mpr hθ.2)
      _ ≤ (1 - θ) * (M₃ * (θ * d) + M₃ * (θ * d)) :=
        mul_le_mul_of_nonneg_left (add_le_add hp hm) (sub_nonneg.mpr hθ.2)
      _ = 2 * M₃ * d * ((1 - θ) * θ) := by ring
  have hpoly : ∫ θ in (0 : ℝ)..1, (1 - θ) * θ = (1 / 6 : ℝ) := by
    have heq : (fun θ : ℝ ↦ (1 - θ) * θ) = fun θ ↦ θ - θ ^ 2 := by ext θ; ring
    rw [heq, intervalIntegral.integral_sub (f := fun θ : ℝ ↦ θ) (g := fun θ : ℝ ↦ θ ^ 2)
      (continuous_id.intervalIntegrable 0 1) ((continuous_pow 2).intervalIntegrable 0 1),
      integral_id, integral_pow]
    norm_num
  have hni := intervalIntegral.norm_integral_le_integral_norm (E := ℝ)
    (f := fun θ ↦ (1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ)))
    (μ := volume) (zero_le_one : (0 : ℝ) ≤ 1)
  rw [Real.norm_eq_abs] at hni
  have hni' : |∫ θ in (0 : ℝ)..1,
      ((1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ)))| ≤
      ∫ θ in (0 : ℝ)..1,
        |(1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ))| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ θ in (0 : ℝ)..1,
        ((1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ)))| ≤
        ∫ θ in (0 : ℝ)..1,
          |(1 - θ) * (g₂ (u₁ θ) + g₂ (v₁ θ)) - (1 - θ) * (g₂ (u₂ θ) + g₂ (v₂ θ))| := hni'
    _ ≤ ∫ θ in (0 : ℝ)..1, 2 * M₃ * d * ((1 - θ) * θ) := hmono
    _ = (1 / 3 : ℝ) * M₃ * d := by rw [intervalIntegral.integral_const_mul, hpoly]; ring

/-- Forward finite-difference error bound `|(g(x + h) - g x)/h - g₁ x| ≤ (1/2) M₂ h`. -/
theorem abs_forward_diff_sub_deriv_le {g g₁ g₂ : ℝ → ℝ} {a b x h M₂ : ℝ} (hh : 0 < h)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hxh : x + h ∈ Icc a b) :
    |(g (x + h) - g x) / h - g₁ x| ≤ (1 / 2 : ℝ) * M₂ * h := by
  rw [forward_diff_eq_integral hh.ne' hcg hcg₁ hd₁ hx hxh]
  have hc : g₁ x = ∫ _ in (0 : ℝ)..1, g₁ x := by simp
  rw [hc, ← intervalIntegral.integral_sub
    ((cont_shift_pos hcg₁ hx hxh).intervalIntegrable_of_Icc zero_le_one)
    intervalIntegrable_const]
  refine abs_integral_first_diff_le hd₂ hbd₂ (cont_shift_pos hcg₁ hx hxh) continuousOn_const
    (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxh.2, hθ.2]⟩) (fun _ _ ↦ hx)
    fun θ hθ ↦ ?_
  rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hθ.1 hh.le), mul_comm]

/-- Backward difference-quotient comparison bound
`|(g(x - s₁) - g x)/s₁ - (g(x - s₂) - g x)/s₂| ≤ (1/2) M₂ |s₁ - s₂|`. -/
theorem abs_backward_diff_quot_sub_le {g g₁ g₂ : ℝ → ℝ} {a b x s₁ s₂ M₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hx₁ : x - s₁ ∈ Icc a b) (hx₂ : x - s₂ ∈ Icc a b) :
    |(g (x - s₁) - g x) / s₁ - (g (x - s₂) - g x) / s₂| ≤ (1 / 2 : ℝ) * M₂ * |s₁ - s₂| := by
  rw [backward_diff_eq_integral hs₁.ne' hcg hcg₁ hd₁ hx hx₁,
    backward_diff_eq_integral hs₂.ne' hcg hcg₁ hd₁ hx hx₂,
    neg_sub_neg, ← intervalIntegral.integral_sub
    ((cont_shift_neg hcg₁ hx hx₂).intervalIntegrable_of_Icc zero_le_one)
    ((cont_shift_neg hcg₁ hx hx₁).intervalIntegrable_of_Icc zero_le_one)]
  refine abs_integral_first_diff_le hd₂ hbd₂ (cont_shift_neg hcg₁ hx hx₂)
    (cont_shift_neg hcg₁ hx hx₁)
    (fun θ hθ ↦ ⟨by nlinarith [hx₂.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩)
    (fun θ hθ ↦ ⟨by nlinarith [hx₁.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩)
    fun θ hθ ↦ ?_
  have heq : (x - θ * s₂) - (x - θ * s₁) = θ * (s₁ - s₂) := by ring
  rw [heq, abs_mul, abs_of_nonneg hθ.1]

/-- Symmetric first-order difference-quotient comparison bound
`|(g(x + s₁) - g(x - s₁))/(2 s₁) - (g(x + s₂) - g(x - s₂))/(2 s₂)| ≤ (1/2) M₂ |s₁ - s₂|`. -/
theorem abs_symm_first_diff_quot_sub_le {g g₁ g₂ : ℝ → ℝ} {a b x s₁ s₂ M₂ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hxp₁ : x + s₁ ∈ Icc a b) (hxm₁ : x - s₁ ∈ Icc a b)
    (hxp₂ : x + s₂ ∈ Icc a b) (hxm₂ : x - s₂ ∈ Icc a b) :
    |(g (x + s₁) - g (x - s₁)) / (2 * s₁) - (g (x + s₂) - g (x - s₂)) / (2 * s₂)| ≤
      (1 / 2 : ℝ) * M₂ * |s₁ - s₂| := by
  have heq : (g (x + s₁) - g (x - s₁)) / (2 * s₁) - (g (x + s₂) - g (x - s₂)) / (2 * s₂) =
      (1 / 2 : ℝ) * (((g (x + s₁) - g x) / s₁ - (g (x + s₂) - g x) / s₂) -
        ((g (x - s₁) - g x) / s₁ - (g (x - s₂) - g x) / s₂)) := by ring
  have hfwd : |(g (x + s₁) - g x) / s₁ - (g (x + s₂) - g x) / s₂| ≤
      (1 / 2 : ℝ) * M₂ * |s₁ - s₂| := by
    rw [forward_diff_eq_integral hs₁.ne' hcg hcg₁ hd₁ hx hxp₁,
      forward_diff_eq_integral hs₂.ne' hcg hcg₁ hd₁ hx hxp₂,
      ← intervalIntegral.integral_sub
      ((cont_shift_pos hcg₁ hx hxp₁).intervalIntegrable_of_Icc zero_le_one)
      ((cont_shift_pos hcg₁ hx hxp₂).intervalIntegrable_of_Icc zero_le_one)]
    refine abs_integral_first_diff_le hd₂ hbd₂ (cont_shift_pos hcg₁ hx hxp₁)
      (cont_shift_pos hcg₁ hx hxp₂)
      (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxp₁.2, hθ.2]⟩)
      (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxp₂.2, hθ.2]⟩)
      fun θ hθ ↦ ?_
    have h1 : (x + θ * s₁) - (x + θ * s₂) = θ * (s₁ - s₂) := by ring
    rw [h1, abs_mul, abs_of_nonneg hθ.1]
  have hbwd := abs_backward_diff_quot_sub_le hs₁ hs₂ hcg hcg₁ hd₁ hd₂ hbd₂ hx hxm₁ hxm₂
  rw [heq, abs_mul, abs_of_nonneg (by norm_num)]
  calc
    (1 / 2 : ℝ) * |((g (x + s₁) - g x) / s₁ - (g (x + s₂) - g x) / s₂) -
        ((g (x - s₁) - g x) / s₁ - (g (x - s₂) - g x) / s₂)| ≤
        (1 / 2 : ℝ) * (|(g (x + s₁) - g x) / s₁ - (g (x + s₂) - g x) / s₂| +
          |(g (x - s₁) - g x) / s₁ - (g (x - s₂) - g x) / s₂|) :=
      mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) * M₂ * |s₁ - s₂| + (1 / 2 : ℝ) * M₂ * |s₁ - s₂|) :=
      mul_le_mul_of_nonneg_left (add_le_add hfwd hbwd) (by norm_num)
    _ = (1 / 2 : ℝ) * M₂ * |s₁ - s₂| := by ring

/-- Central second-difference approximation bound
`|(g(x + h) - 2 g x + g(x - h))/h^2 - g₂ x| ≤ (1/3) M₃ h`. -/
theorem abs_second_diff_sub_deriv2_le {g g₁ g₂ g₃ : ℝ → ℝ} {a b x h M₃ : ℝ} (hh : 0 < h)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hcg₂ : ContinuousOn g₂ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hd₃ : ∀ y ∈ Icc a b, HasDerivWithinAt g₂ (g₃ y) (Icc a b) y)
    (hbd₃ : ∀ y ∈ Icc a b, |g₃ y| ≤ M₃)
    (hx : x ∈ Icc a b) (hxp : x + h ∈ Icc a b) (hxm : x - h ∈ Icc a b) :
    |(g (x + h) - 2 * g x + g (x - h)) / h ^ 2 - g₂ x| ≤ (1 / 3 : ℝ) * M₃ * h := by
  rw [second_diff_eq_integral hh.ne' hcg hcg₁ hcg₂ hd₁ hd₂ hxp hxm hx]
  have hc : g₂ x = ∫ θ in (0 : ℝ)..1, (1 - θ) * (g₂ x + g₂ x) := by
    have hpull : ∫ θ in (0 : ℝ)..1, (1 - θ) * (g₂ x + g₂ x) =
        (g₂ x + g₂ x) * ∫ θ in (0 : ℝ)..1, (1 - θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hint1 : ∫ θ in (0 : ℝ)..1, (1 - θ) = (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun θ : ℝ ↦ θ)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 1),
        intervalIntegral.integral_const, integral_id]
      norm_num
    rw [hpull, hint1]; ring
  have hcf1 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ (x + θ * h) + g₂ (x - θ * h))) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((cont_shift_pos hcg₂ hx hxp).add (cont_shift_neg hcg₂ hx hxm))
  have hcf2 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ x + g₂ x)) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul continuousOn_const
  rw [hc, ← intervalIntegral.integral_sub (hcf1.intervalIntegrable_of_Icc zero_le_one)
    (hcf2.intervalIntegrable_of_Icc zero_le_one)]
  refine abs_integral_second_diff_le hd₃ hbd₃ hcf1 hcf2
    (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxp.2, hθ.2]⟩)
    (fun θ hθ ↦ ⟨by nlinarith [hxm.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩)
    (fun _ _ ↦ hx) (fun _ _ ↦ hx)
    (fun θ hθ ↦ by rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg hθ.1 hh.le), mul_comm])
    fun θ hθ ↦ by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (mul_nonneg hθ.1 hh.le), mul_comm]

/-- Central second-difference quotient comparison bound for `|(Δ²g)(s₁) - (Δ²g)(s₂)|`. -/
theorem abs_second_diff_quot_sub_le {g g₁ g₂ g₃ : ℝ → ℝ} {a b x s₁ s₂ M₃ : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hcg₂ : ContinuousOn g₂ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hd₃ : ∀ y ∈ Icc a b, HasDerivWithinAt g₂ (g₃ y) (Icc a b) y)
    (hbd₃ : ∀ y ∈ Icc a b, |g₃ y| ≤ M₃)
    (hx : x ∈ Icc a b) (hxp₁ : x + s₁ ∈ Icc a b) (hxm₁ : x - s₁ ∈ Icc a b)
    (hxp₂ : x + s₂ ∈ Icc a b) (hxm₂ : x - s₂ ∈ Icc a b) :
    |(g (x + s₁) - 2 * g x + g (x - s₁)) / s₁ ^ 2 -
        (g (x + s₂) - 2 * g x + g (x - s₂)) / s₂ ^ 2| ≤
      (1 / 3 : ℝ) * M₃ * |s₁ - s₂| := by
  have hcf1 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ (x + θ * s₁) + g₂ (x - θ * s₁))) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((cont_shift_pos hcg₂ hx hxp₁).add (cont_shift_neg hcg₂ hx hxm₁))
  have hcf2 : ContinuousOn (fun θ ↦ (1 - θ) * (g₂ (x + θ * s₂) + g₂ (x - θ * s₂))) (Icc 0 1) :=
    (continuousOn_const.sub continuousOn_id).mul
      ((cont_shift_pos hcg₂ hx hxp₂).add (cont_shift_neg hcg₂ hx hxm₂))
  rw [second_diff_eq_integral hs₁.ne' hcg hcg₁ hcg₂ hd₁ hd₂ hxp₁ hxm₁ hx,
    second_diff_eq_integral hs₂.ne' hcg hcg₁ hcg₂ hd₁ hd₂ hxp₂ hxm₂ hx,
    ← intervalIntegral.integral_sub (hcf1.intervalIntegrable_of_Icc zero_le_one)
      (hcf2.intervalIntegrable_of_Icc zero_le_one)]
  refine abs_integral_second_diff_le hd₃ hbd₃ hcf1 hcf2
    (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxp₁.2, hθ.2]⟩)
    (fun θ hθ ↦ ⟨by nlinarith [hxm₁.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩)
    (fun θ hθ ↦ ⟨by nlinarith [hx.1, hθ.1], by nlinarith [hxp₂.2, hθ.2]⟩)
    (fun θ hθ ↦ ⟨by nlinarith [hxm₂.1, hθ.2], by nlinarith [hx.2, hθ.1]⟩)
    (fun θ hθ ↦ by
      have h1 : (x + θ * s₁) - (x + θ * s₂) = θ * (s₁ - s₂) := by ring
      rw [h1, abs_mul, abs_of_nonneg hθ.1])
    fun θ hθ ↦ by
      have h1 : (x - θ * s₁) - (x - θ * s₂) = θ * (s₂ - s₁) := by ring
      rw [h1, abs_mul, abs_of_nonneg hθ.1, abs_sub_comm]

/-- Explicit Euler single-step temporal Taylor remainder bound
`|g(t + dt) - (g t + dt * g₁ t)| ≤ (1/2) M_t dt^2`. -/
theorem abs_euler_time_step_le {g g₁ g₂ : ℝ → ℝ} {T t dt M_t : ℝ} (hdt : 0 ≤ dt)
    (hcg : ContinuousOn g (Icc 0 T)) (hcg₁ : ContinuousOn g₁ (Icc 0 T))
    (hd₁ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt g (g₁ τ) (Icc 0 T) τ)
    (hd₂ : ∀ τ ∈ Icc 0 T, HasDerivWithinAt g₁ (g₂ τ) (Icc 0 T) τ)
    (hbd₂ : ∀ τ ∈ Icc 0 T, |g₂ τ| ≤ M_t)
    (ht : t ∈ Icc 0 T) (htdt : t + dt ∈ Icc 0 T) :
    |g (t + dt) - (g t + dt * g₁ t)| ≤ (1 / 2 : ℝ) * M_t * dt ^ 2 := by
  rcases eq_or_lt_of_le hdt with rfl | hdt_pos
  · simp
  · have hbd := abs_forward_diff_sub_deriv_le hdt_pos hcg hcg₁ hd₁ hd₂ hbd₂ ht htdt
    have heq : g (t + dt) - (g t + dt * g₁ t) = dt * ((g (t + dt) - g t) / dt - g₁ t) := by
      field_simp [hdt_pos.ne']; ring
    rw [heq, abs_mul, abs_of_nonneg hdt]
    calc
      dt * |(g (t + dt) - g t) / dt - g₁ t| ≤ dt * ((1 / 2 : ℝ) * M_t * dt) :=
        mul_le_mul_of_nonneg_left hbd hdt
      _ = (1 / 2 : ℝ) * M_t * dt ^ 2 := by ring

end TaylorBounds

/-! ### 3. Joint Smoothness Extraction and PDE Extension to `t = 0` -/

section RegularityExtraction

/-- Directional spatial `HasDerivWithinAt` on `Icc a b ×ˢ Icc 0 T`. -/
theorem dir_derivWithin_x {a b T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ Icc 0 T))
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun y ↦ F (y, t))
      (fderivWithin ℝ F (Icc a b ×ˢ Icc 0 T) (x, t) (1, 0)) (Icc a b) x := by
  have hdF : DifferentiableWithinAt ℝ F (Icc a b ×ˢ Icc 0 T) (x, t) :=
    (hF.differentiableOn one_ne_zero) (x, t) ⟨hx, ht⟩
  have hcurve : HasDerivWithinAt (fun y : ℝ ↦ (y, t)) ((1 : ℝ), (0 : ℝ)) (Icc a b) x :=
    (hasDerivWithinAt_id x (Icc a b)).prodMk (hasDerivWithinAt_const x (Icc a b) t)
  exact hdF.hasFDerivWithinAt.comp_hasDerivWithinAt x hcurve (fun _ hy ↦ mk_mem_prod hy ht)

/-- Directional temporal `HasDerivWithinAt` on `Icc a b ×ˢ Icc 0 T`. -/
theorem dir_derivWithin_t {a b T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F (Icc a b ×ˢ Icc 0 T))
    {x : ℝ} (hx : x ∈ Icc a b) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ F (x, τ))
      (fderivWithin ℝ F (Icc a b ×ˢ Icc 0 T) (x, t) (0, 1)) (Icc 0 T) t := by
  have hdF : DifferentiableWithinAt ℝ F (Icc a b ×ˢ Icc 0 T) (x, t) :=
    (hF.differentiableOn one_ne_zero) (x, t) ⟨hx, ht⟩
  have hcurve : HasDerivWithinAt (fun τ : ℝ ↦ (x, τ)) ((0 : ℝ), (1 : ℝ)) (Icc 0 T) t :=
    (hasDerivWithinAt_const t (Icc 0 T) x).prodMk (hasDerivWithinAt_id t (Icc 0 T))
  exact hdF.hasFDerivWithinAt.comp_hasDerivWithinAt t hcurve (fun _ hτ ↦ mk_mem_prod hx hτ)

/-- Directional `fderivWithin` lowers `ContDiffOn` order from `m + 1` to `m` on
`Icc a b ×ˢ Icc 0 T`. -/
theorem contDiffOn_dir_deriv {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {F : ℝ × ℝ → ℝ} {m : ℕ}
    (hF : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F (Icc a b ×ˢ Icc 0 T)) (v : ℝ × ℝ) :
    ContDiffOn ℝ m (fun p ↦ fderivWithin ℝ F (Icc a b ×ˢ Icc 0 T) p v) (Icc a b ×ˢ Icc 0 T) := by
  have hs : UniqueDiffOn ℝ (Icc a b ×ˢ Icc 0 T) :=
    (uniqueDiffOn_Icc hab).prod (uniqueDiffOn_Icc hT)
  have hf : ContDiffOn ℝ m (fderivWithin ℝ F (Icc a b ×ˢ Icc 0 T)) (Icc a b ×ˢ Icc 0 T) :=
    hF.fderivWithin hs (by norm_cast)
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn hf

/-- Uniform nonnegative bound for a continuous function on `Icc a b ×ˢ Icc 0 T`. -/
theorem compact_bound_nonneg {a b T : ℝ} {G : ℝ × ℝ → ℝ}
    (hG : ContinuousOn G (Icc a b ×ˢ Icc 0 T)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ Icc a b ×ˢ Icc 0 T, |G p| ≤ M := by
  have hcomp : IsCompact (Icc a b ×ˢ Icc 0 T) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hG
  refine ⟨max B 0, le_max_right _ _, fun p hp ↦ ?_⟩
  have h1 := hB p hp
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

private lemma slice_deriv_eq {a b T : ℝ} {F F1 : ℝ × ℝ → ℝ}
    (h1 : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y ↦ F (y, t)) (F1 (x, t)) (Icc a b) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Ioo a b) :
    deriv (fun y ↦ F (y, t)) x = F1 (x, t) :=
  ((h1 t ht x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

private lemma slice_iteratedDeriv2_eq {a b T : ℝ} {F F1 F2 : ℝ × ℝ → ℝ}
    (h1 : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y ↦ F (y, t)) (F1 (x, t)) (Icc a b) x)
    (h2 : ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun y ↦ F1 (y, t)) (F2 (x, t)) (Icc a b) x)
    {t : ℝ} (ht : t ∈ Icc 0 T) {x : ℝ} (hx : x ∈ Ioo a b) :
    iteratedDeriv 2 (fun y ↦ F (y, t)) x = F2 (x, t) := by
  have h2eq : (2 : ℕ) = 1 + 1 := rfl
  rw [h2eq, iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (fun y ↦ F (y, t)) =ᶠ[nhds x] (fun y ↦ F1 (y, t)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds hx.1 hx.2) fun y hy ↦ slice_deriv_eq h1 ht hy
  exact (((h2 t ht x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)).congr_of_eventuallyEq hev).deriv

/-- Interval integrability of `(g (x + σ * s) - g x) * rescaledKernel δ γ s` on `[0, δ]`. -/
theorem intervalIntegrable_shift_mul_rescaledKernel {δ : ℝ} (hδ : 0 < δ)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {g g₁ g₂ : ℝ → ℝ} {a b x σ M₂ : ℝ}
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hxσ : x + σ * δ ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ (g (x + σ * s) - g x) * rescaledKernel δ γ s) volume 0 δ := by
  let γ_δ := rescaledKernel δ γ
  rcases eq_or_ne σ 0 with rfl | hσ
  · simp
  · let q : ℝ → ℝ := fun s ↦ σ * ∫ θ in (0 : ℝ)..1, g₁ (x + θ * (σ * s))
    have hmem_s : ∀ s ∈ Icc 0 δ, x + σ * s ∈ Icc a b := fun s hs ↦ by
      have ht : s / δ ∈ Icc 0 1 := ⟨div_nonneg hs.1 hδ.le, (div_le_one hδ).mpr hs.2⟩
      have heq : x + σ * s = (1 - s / δ) * x + (s / δ) * (x + σ * δ) := by
        field_simp [hδ.ne']; ring
      rw [heq]
      exact ⟨by nlinarith [hx.1, hxσ.1, ht.1, ht.2], by nlinarith [hx.2, hxσ.2, ht.1, ht.2]⟩
    have hq_cont : ContinuousOn q (Icc 0 δ) := by
      refine Metric.continuousOn_iff.mpr fun s hs ε hε ↦ ?_
      have hM₂ : 0 ≤ M₂ := (abs_nonneg (g₂ x)).trans (hbd₂ x hx)
      let L : ℝ := M₂ * σ ^ 2 + 1
      have hL_pos : 0 < L := by positivity
      refine ⟨ε / L, div_pos hε hL_pos, fun s' hs' hdist ↦ ?_⟩
      have hs_mem := hmem_s s hs
      have hs'_mem := hmem_s s' hs'
      have hc1 := cont_shift_pos hcg₁ hx hs_mem
      have hc2 := cont_shift_pos hcg₁ hx hs'_mem
      have hbd_int : |∫ θ in (0 : ℝ)..1, (g₁ (x + θ * (σ * s')) - g₁ (x + θ * (σ * s)))| ≤
          M₂ * |σ| * |s' - s| := by
        have h1 := abs_integral_first_diff_le hd₂ hbd₂ hc2 hc1
          (fun θ hθ ↦ by
            have heq : x + θ * (σ * s') = (1 - θ) * x + θ * (x + σ * s') := by ring
            rw [heq]; exact ⟨by nlinarith [hx.1, hs'_mem.1, hθ.1, hθ.2],
              by nlinarith [hx.2, hs'_mem.2, hθ.1, hθ.2]⟩)
          (fun θ hθ ↦ by
            have heq : x + θ * (σ * s) = (1 - θ) * x + θ * (x + σ * s) := by ring
            rw [heq]; exact ⟨by nlinarith [hx.1, hs_mem.1, hθ.1, hθ.2],
              by nlinarith [hx.2, hs_mem.2, hθ.1, hθ.2]⟩)
          fun θ hθ ↦ by
            have h1 : (x + θ * (σ * s')) - (x + θ * (σ * s)) = θ * (σ * (s' - s)) := by ring
            rw [h1, abs_mul, abs_mul, abs_of_nonneg hθ.1]
        have hpos_m : 0 ≤ M₂ * |σ| * |s' - s| := by positivity
        linarith
      have hdiff : |q s' - q s| ≤ M₂ * σ ^ 2 * |s' - s| := by
        dsimp only [q]
        rw [← mul_sub, abs_mul, ← intervalIntegral.integral_sub
          (hc2.intervalIntegrable_of_Icc zero_le_one)
          (hc1.intervalIntegrable_of_Icc zero_le_one)]
        calc
          |σ| * |∫ θ in (0 : ℝ)..1, (g₁ (x + θ * (σ * s')) - g₁ (x + θ * (σ * s)))| ≤
              |σ| * (M₂ * |σ| * |s' - s|) := mul_le_mul_of_nonneg_left hbd_int (abs_nonneg σ)
          _ = M₂ * σ ^ 2 * |s' - s| := by
            have hsq : |σ| * |σ| = σ ^ 2 := by rw [← sq, sq_abs]
            calc
              |σ| * (M₂ * |σ| * |s' - s|) = M₂ * (|σ| * |σ|) * |s' - s| := by ring
              _ = M₂ * σ ^ 2 * |s' - s| := by rw [hsq]
      rw [Real.dist_eq] at hdist ⊢
      have h1 : M₂ * σ ^ 2 * |s' - s| ≤ L * |s' - s| :=
        mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
      have h2 : L * |s' - s| < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
      have heq_eps : L * (ε / L) = ε := mul_div_cancel₀ ε hL_pos.ne'
      linarith
    have hint_q : IntervalIntegrable (fun s ↦ q s * (s * γ_δ s)) volume 0 δ :=
      (intervalIntegrable_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl).continuousOn_mul
        (by rwa [uIcc_of_le hδ.le])
    refine (intervalIntegrable_congr ?_).mp hint_q
    intro s hs
    rw [uIoc_of_le hδ.le] at hs
    have hfwd := forward_diff_eq_integral (mul_ne_zero hσ hs.1.ne') hcg hcg₁ hd₁ hx
      (hmem_s s ⟨hs.1.le, hs.2⟩)
    dsimp only [q]
    rw [← hfwd]
    dsimp only [γ_δ]
    field_simp [hσ, hs.1.ne']

/-- Symmetrized half-horizon representation of `nonlocalOp` for differentiable `g`. -/
theorem nonlocalOp_eq_zero_to_horizon {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {g g₁ g₂ : ℝ → ℝ} {a b x M₂ : ℝ}
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hxp : x + δ ∈ Icc a b) (hxm : x - δ ∈ Icc a b) :
    nonlocalOp δ (rescaledKernel δ γ) g x =
      ∫ s in (0 : ℝ)..δ, (g (x + s) - 2 * g x + g (x - s)) * rescaledKernel δ γ s := by
  let γ_δ := rescaledKernel δ γ
  have hpos_int : IntervalIntegrable (fun s ↦ (g (x + s) - g x) * γ_δ s) volume 0 δ := by
    have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := 1) hδ hγ hcg hcg₁ hd₁ hd₂
      hbd₂ hx (by simpa using hxp)
    exact (intervalIntegrable_congr fun s _ ↦ by
      dsimp only [γ_δ]; simp only [one_mul]).mp hraw
  have hneg_int_pos : IntervalIntegrable (fun s ↦ (g (x - s) - g x) * γ_δ s) volume 0 δ := by
    have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := -1) hδ hγ hcg hcg₁ hd₁ hd₂
      hbd₂ hx (by simpa [sub_eq_add_neg] using hxm)
    exact (intervalIntegrable_congr fun s _ ↦ by
      dsimp only [γ_δ]; simp only [sub_eq_add_neg, neg_one_mul]).mp hraw
  have hneg_int : IntervalIntegrable (fun s ↦ (g (x + s) - g x) * γ_δ s) volume (-δ) 0 := by
    have hc : IntervalIntegrable (fun s ↦ (g (x - (-s)) - g x) * γ_δ (-s)) volume (-δ) 0 := by
      have hiff := (IntervalIntegrable.iff_comp_neg
        (f := fun s ↦ (g (x - s) - g x) * γ_δ s) (a := 0) (b := δ)).mp
        hneg_int_pos
      rw [neg_zero] at hiff
      exact hiff.symm
    exact (intervalIntegrable_congr fun s _ ↦ by
      dsimp only [γ_δ]; simp only [sub_neg_eq_add, rescaledKernel_neg]).mp hc
  simp only [nonlocalOp_def]
  rw [← intervalIntegral.integral_add_adjacent_intervals hneg_int hpos_int]
  have hcomp := intervalIntegral.integral_comp_neg (a := -δ) (b := 0)
    (f := fun s ↦ (g (x - s) - g x) * γ_δ s)
  simp only [neg_zero, neg_neg] at hcomp
  have hleft : ∫ s in (-δ)..0, (g (x + s) - g x) * γ_δ s =
      ∫ s in (0 : ℝ)..δ, (g (x - s) - g x) * γ_δ s := by
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [γ_δ]; simp only [sub_neg_eq_add, rescaledKernel_neg]
  rw [hleft, add_comm, ← intervalIntegral.integral_add hpos_int hneg_int_pos]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring

/-- Interval integrability of the symmetrized nonlocal integrand `(g(x+s) - 2g(x) + g(x-s)) γ_δ(s)`
on `[0, δ]`. -/
theorem intervalIntegrable_nonlocal_symm {δ : ℝ} (hδ : 0 < δ) {γ : ℝ → ℝ}
    (hγ : IsQNLProfile γ) {g g₁ g₂ : ℝ → ℝ} {a b x M₂ : ℝ}
    (hcg : ContinuousOn g (Icc a b)) (hcg₁ : ContinuousOn g₁ (Icc a b))
    (hd₁ : ∀ y ∈ Icc a b, HasDerivWithinAt g (g₁ y) (Icc a b) y)
    (hd₂ : ∀ y ∈ Icc a b, HasDerivWithinAt g₁ (g₂ y) (Icc a b) y)
    (hbd₂ : ∀ y ∈ Icc a b, |g₂ y| ≤ M₂)
    (hx : x ∈ Icc a b) (hxp : x + δ ∈ Icc a b) (hxm : x - δ ∈ Icc a b) :
    IntervalIntegrable (fun s ↦ (g (x + s) - 2 * g x + g (x - s)) * rescaledKernel δ γ s)
      volume 0 δ := by
  have hpos : IntervalIntegrable (fun s ↦ (g (x + s) - g x) * rescaledKernel δ γ s) volume 0 δ := by
    have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := 1) hδ hγ hcg hcg₁ hd₁ hd₂
      hbd₂ hx (by simpa using hxp)
    exact (intervalIntegrable_congr fun s _ ↦ by simp only [one_mul]).mp hraw
  have hneg : IntervalIntegrable (fun s ↦ (g (x - s) - g x) * rescaledKernel δ γ s) volume 0 δ := by
    have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := -1) hδ hγ hcg hcg₁ hd₁ hd₂
      hbd₂ hx (by simpa [sub_eq_add_neg] using hxm)
    exact (intervalIntegrable_congr fun s _ ↦ by
      simp only [sub_eq_add_neg, neg_one_mul]).mp hraw
  refine (intervalIntegrable_congr fun s _ ↦ ?_).mp (hpos.add hneg); ring

private lemma tendsto_zero_of_abs_le_mul_id {T : ℝ} {ψ : ℝ → ℝ} {K : ℝ}
    (hbd : ∀ τ ∈ Ioo 0 T, |ψ τ - ψ 0| ≤ K * τ) :
    Filter.Tendsto ψ (nhdsWithin 0 (Ioo 0 T)) (nhds (ψ 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_nhdsWithin_iff]
  have hK_pos : 0 < |K| + 1 := by positivity
  refine Filter.Eventually.mono (Metric.ball_mem_nhds 0 (div_pos hε hK_pos))
    fun τ hτ_ball hτ_mem ↦ ?_
  rw [Real.dist_eq] at hτ_ball ⊢
  rw [sub_zero] at hτ_ball
  have hτ_abs : |τ| = τ := abs_of_pos hτ_mem.1
  calc
    |ψ τ - ψ 0| ≤ K * τ := hbd τ hτ_mem
    _ ≤ |K| * |τ| := by rw [hτ_abs]; exact mul_le_mul_of_nonneg_right (le_abs_self K) hτ_mem.1.le
    _ < (|K| + 1) * (ε / (|K| + 1)) := by
      have h1 : |K| * |τ| ≤ (|K| + 1) * |τ| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      have h2 : (|K| + 1) * |τ| < (|K| + 1) * (ε / (|K| + 1)) :=
        mul_lt_mul_of_pos_left hτ_ball hK_pos
      linarith
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

private lemma tendsto_slice_zero_of_cont {a b T : ℝ} (hT : 0 < T) {H : ℝ × ℝ → ℝ}
    (hH : ContinuousOn H (Icc a b ×ˢ Icc 0 T)) {x : ℝ} (hx : x ∈ Icc a b) :
    Filter.Tendsto (fun τ ↦ H (x, τ)) (nhdsWithin 0 (Ioo 0 T)) (nhds (H (x, 0))) := by
  have hcont_t : ContinuousWithinAt (fun τ ↦ H (x, τ)) (Icc 0 T) 0 :=
    hH.continuousWithinAt ⟨hx, ⟨le_rfl, hT.le⟩⟩ |>.comp
      ((continuous_const.prodMk continuous_id).continuousWithinAt)
      (fun _ hτ ↦ mk_mem_prod hx hτ)
  exact hcont_t.tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)

private lemma spatial_lip_in_time {a b T Mxt : ℝ} {u G1 : ℝ → ℝ → ℝ}
    (huc : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hG1c : ContinuousOn (fun p : ℝ × ℝ ↦ G1 p.1 p.2) (Icc a b ×ˢ Icc 0 T))
    (hdt : ∀ y ∈ Icc a b, ∀ σ ∈ Ioo (0 : ℝ) T, HasDerivAt (fun τ ↦ u y τ) (G1 y σ) σ)
    (hdxG : ∀ σ ∈ Icc 0 T, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun z ↦ G1 z σ) (fderivWithin ℝ (fun p : ℝ × ℝ ↦ G1 p.1 p.2)
        (Icc a b ×ˢ Icc 0 T) (y, σ) (1, 0)) (Icc a b) y)
    (hbdGx1 : ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      |fderivWithin ℝ (fun p : ℝ × ℝ ↦ G1 p.1 p.2) (Icc a b ×ˢ Icc 0 T) p (1, 0)| ≤ Mxt)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    |(u y τ - u x τ) - (u y 0 - u x 0)| ≤ Mxt * |y - x| * τ := by
  let dom := Icc a b ×ˢ Icc 0 T
  have hmap : ∀ z ∈ Icc a b, MapsTo (fun σ : ℝ ↦ (z, σ)) (Icc 0 τ) dom :=
    fun z hz _ hσ ↦ mk_mem_prod hz ⟨hσ.1, hσ.2.trans hτ.2⟩
  have hct : ContinuousOn (fun σ ↦ u y σ - u x σ) (Icc 0 τ) :=
    (huc.comp (continuousOn_const.prodMk continuousOn_id) (hmap y hy)).sub
      (huc.comp (continuousOn_const.prodMk continuousOn_id) (hmap x hx))
  have hint : IntervalIntegrable (fun σ ↦ G1 y σ - G1 x σ) volume 0 τ :=
    ((hG1c.comp (continuousOn_const.prodMk continuousOn_id) (hmap y hy)).sub
      (hG1c.comp (continuousOn_const.prodMk continuousOn_id) (hmap x hx))).intervalIntegrable_of_Icc
      hτ.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hct
    (fun σ hσ ↦ (hdt y hy σ ⟨hσ.1, hσ.2.trans_le hτ.2⟩).sub
      (hdt x hx σ ⟨hσ.1, hσ.2.trans_le hτ.2⟩))
    hint
  have heq_sub : (u y τ - u x τ) - (u y 0 - u x 0) = ∫ σ in (0 : ℝ)..τ, (G1 y σ - G1 x σ) :=
    hftc.symm
  rw [heq_sub]
  have hmono : ∫ σ in (0 : ℝ)..τ, |G1 y σ - G1 x σ| ≤ ∫ _ in (0 : ℝ)..τ, Mxt * |y - x| := by
    refine intervalIntegral.integral_mono_on hτ.1
      (((hG1c.comp (continuousOn_const.prodMk continuousOn_id) (hmap y hy)).sub
        (hG1c.comp (continuousOn_const.prodMk continuousOn_id)
          (hmap x hx))).abs.intervalIntegrable_of_Icc hτ.1)
      intervalIntegrable_const fun σ hσ ↦ ?_
    have hσT : σ ∈ Icc 0 T := ⟨hσ.1, hσ.2.trans hτ.2⟩
    exact abs_lipschitz_on_Icc (hdxG σ hσT) (fun z hz ↦ hbdGx1 (z, σ) ⟨hz, hσT⟩) hy hx
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (E := ℝ) (f := fun σ ↦ G1 y σ - G1 x σ) (μ := volume) hτ.1
  rw [Real.norm_eq_abs] at hni
  have hni' : |∫ σ in (0 : ℝ)..τ, (G1 y σ - G1 x σ)| ≤ ∫ σ in (0 : ℝ)..τ, |G1 y σ - G1 x σ| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ σ in (0 : ℝ)..τ, (G1 y σ - G1 x σ)| ≤ ∫ σ in (0 : ℝ)..τ, |G1 y σ - G1 x σ| := hni'
    _ ≤ ∫ _ in (0 : ℝ)..τ, Mxt * |y - x| := hmono
    _ = Mxt * |y - x| * τ := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring

private lemma nonlocalOp_tendsto_zero {δ T M₂ Mxt : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u F1 F2 : ℝ → ℝ → ℝ}
    (hcg : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ u y t') (Icc (-1 - δ) 1))
    (hcg1 : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ F1 y t') (Icc (-1 - δ) 1))
    (hdx0 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ u z t') (F1 y t') (Icc (-1 - δ) 1) y)
    (hdx1 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ F1 z t') (F2 y t') (Icc (-1 - δ) 1) y)
    (hbdF2 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1, |F2 y t'| ≤ M₂)
    (hlip : ∀ y ∈ Icc (-1 - δ) 1, ∀ τ ∈ Icc 0 T, ∀ x ∈ Icc (-1 - δ) 1,
      |(u y τ - u x τ) - (u y 0 - u x 0)| ≤ Mxt * |y - x| * τ)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : x ≤ 0) :
    let γ_δ := rescaledKernel δ γ
    Filter.Tendsto (fun τ ↦ nonlocalOp δ γ_δ (fun y ↦ u y τ) x)
      (nhdsWithin 0 (Ioo 0 T)) (nhds (nonlocalOp δ γ_δ (fun y ↦ u y 0) x)) := by
  let a : ℝ := -1 - δ
  let b : ℝ := 1
  let γ_δ := rescaledKernel δ γ
  have hx_dom : x ∈ Icc a b := ⟨by dsimp only [a]; linarith [hx.1], hx.2.le⟩
  have hxp_dom : x + δ ∈ Icc a b :=
    ⟨by dsimp only [a]; linarith [hx.1, hδ.le], by dsimp only [b]; linarith [hx0, hδ1]⟩
  have hxm_dom : x - δ ∈ Icc a b :=
    ⟨by dsimp only [a]; linarith [hx.1], by dsimp only [b]; linarith [hx0, hδ.le]⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let K₁ : ℝ := 2 * Mxt * ∫ s in (0 : ℝ)..δ, s * γ_δ s
  refine tendsto_zero_of_abs_le_mul_id (K := K₁) fun τ hτ ↦ ?_
  have hτ_mem := Ioo_subset_Icc_self hτ
  have heqτ := nonlocalOp_eq_zero_to_horizon hδ hγ (hcg τ hτ_mem) (hcg1 τ hτ_mem)
    (hdx0 τ hτ_mem) (hdx1 τ hτ_mem) (hbdF2 τ hτ_mem) hx_dom hxp_dom hxm_dom
  have heq0 := nonlocalOp_eq_zero_to_horizon hδ hγ (hcg 0 h0_mem) (hcg1 0 h0_mem)
    (hdx0 0 h0_mem) (hdx1 0 h0_mem) (hbdF2 0 h0_mem) hx_dom hxp_dom hxm_dom
  have hintτ := intervalIntegrable_nonlocal_symm hδ hγ (hcg τ hτ_mem) (hcg1 τ hτ_mem)
    (hdx0 τ hτ_mem) (hdx1 τ hτ_mem) (hbdF2 τ hτ_mem) hx_dom hxp_dom hxm_dom
  have hint0 := intervalIntegrable_nonlocal_symm hδ hγ (hcg 0 h0_mem) (hcg1 0 h0_mem)
    (hdx0 0 h0_mem) (hdx1 0 h0_mem) (hbdF2 0 h0_mem) hx_dom hxp_dom hxm_dom
  rw [heqτ, heq0, ← intervalIntegral.integral_sub hintτ hint0]
  have hmono : ∫ s in (0 : ℝ)..δ,
        |((u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
          (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s)| ≤
      ∫ s in (0 : ℝ)..δ, (2 * Mxt * τ) * (s * γ_δ s) := by
    refine intervalIntegral.integral_mono_on hδ.le (hintτ.sub hint0).abs
      ((intervalIntegrable_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl).const_mul _)
      fun s hs ↦ ?_
    have hsp_dom : x + s ∈ Icc a b :=
      ⟨by linarith [hx_dom.1, hs.1], by linarith [hxp_dom.2, hs.2]⟩
    have hsm_dom : x - s ∈ Icc a b :=
      ⟨by linarith [hxm_dom.1, hs.2], by linarith [hx_dom.2, hs.1]⟩
    have hp := hlip (x + s) hsp_dom τ hτ_mem x hx_dom
    have hm := hlip (x - s) hsm_dom τ hτ_mem x hx_dom
    rw [add_sub_cancel_left, abs_of_nonneg hs.1] at hp
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs.1] at hm
    have hker_nn := rescaledKernel_nonneg hγ hδ.le s
    have hfact : (u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
        (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s =
        (((u (x + s) τ - u x τ) - (u (x + s) 0 - u x 0)) +
          ((u (x - s) τ - u x τ) - (u (x - s) 0 - u x 0))) * γ_δ s := by ring
    rw [hfact, abs_mul, abs_of_nonneg hker_nn]
    calc
      |((u (x + s) τ - u x τ) - (u (x + s) 0 - u x 0)) +
          ((u (x - s) τ - u x τ) - (u (x - s) 0 - u x 0))| * γ_δ s ≤
          (|(u (x + s) τ - u x τ) - (u (x + s) 0 - u x 0)| +
            |(u (x - s) τ - u x τ) - (u (x - s) 0 - u x 0)|) * γ_δ s :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) hker_nn
      _ ≤ (Mxt * s * τ + Mxt * s * τ) * γ_δ s :=
        mul_le_mul_of_nonneg_right (add_le_add hp hm) hker_nn
      _ = (2 * Mxt * τ) * (s * γ_δ s) := by ring
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (E := ℝ) (f := fun s ↦ (u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
      (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s) (μ := volume) hδ.le
  rw [Real.norm_eq_abs] at hni
  have hni' :
      |∫ s in (0 : ℝ)..δ, ((u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
        (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s)| ≤
      ∫ s in (0 : ℝ)..δ, |((u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
        (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s)| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ s in (0 : ℝ)..δ, ((u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
          (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s)| ≤
        ∫ s in (0 : ℝ)..δ, |((u (x + s) τ - 2 * u x τ + u (x - s) τ) * γ_δ s -
          (u (x + s) 0 - 2 * u x 0 + u (x - s) 0) * γ_δ s)| := hni'
    _ ≤ ∫ s in (0 : ℝ)..δ, (2 * Mxt * τ) * (s * γ_δ s) := hmono
    _ = K₁ * τ := by rw [intervalIntegral.integral_const_mul]; dsimp only [K₁]; ring

private lemma transitionalOp_tail_tendsto_zero {δ T M₂ Mxt : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hT : 0 < T) {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u F1 F2 : ℝ → ℝ → ℝ}
    (hcg : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ u y t') (Icc (-1 - δ) 1))
    (hcg1 : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ F1 y t') (Icc (-1 - δ) 1))
    (hdx0 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ u z t') (F1 y t') (Icc (-1 - δ) 1) y)
    (hdx1 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1,
      HasDerivWithinAt (fun z ↦ F1 z t') (F2 y t') (Icc (-1 - δ) 1) y)
    (hbdF2 : ∀ t' ∈ Icc 0 T, ∀ y ∈ Icc (-1 - δ) 1, |F2 y t'| ≤ M₂)
    (hlip : ∀ y ∈ Icc (-1 - δ) 1, ∀ τ ∈ Icc 0 T, ∀ x ∈ Icc (-1 - δ) 1,
      |(u y τ - u x τ) - (u y 0 - u x 0)| ≤ Mxt * |y - x| * τ)
    {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (hx0 : 0 ≤ x) (hxδ : x ≤ δ) :
    let γ_δ := rescaledKernel δ γ
    Filter.Tendsto (fun τ ↦ ∫ s in x..δ, γ_δ s * (u (x - s) τ - u x τ))
      (nhdsWithin 0 (Ioo 0 T)) (nhds (∫ s in x..δ, γ_δ s * (u (x - s) 0 - u x 0))) := by
  let a : ℝ := -1 - δ
  let b : ℝ := 1
  let γ_δ := rescaledKernel δ γ
  have hx_dom : x ∈ Icc a b := ⟨by dsimp only [a]; linarith [hx.1], hx.2.le⟩
  have hxm_dom : x - δ ∈ Icc a b :=
    ⟨by dsimp only [a]; linarith [hx0, hδ1], by dsimp only [b]; linarith [hxδ, hδ.le]⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  let K₁ : ℝ := Mxt * ∫ s in x..δ, s * γ_δ s
  refine tendsto_zero_of_abs_le_mul_id (K := K₁) fun τ hτ ↦ ?_
  have hτ_mem := Ioo_subset_Icc_self hτ
  have hint : ∀ t' ∈ Icc 0 T,
      IntervalIntegrable (fun s ↦ γ_δ s * (u (x - s) t' - u x t')) volume x δ := by
    intro t' ht'
    have h0δ : IntervalIntegrable (fun s ↦ (u (x - s) t' - u x t') * γ_δ s) volume 0 δ := by
      have hraw := intervalIntegrable_shift_mul_rescaledKernel (σ := -1) hδ hγ
        (hcg t' ht') (hcg1 t' ht') (hdx0 t' ht') (hdx1 t' ht') (hbdF2 t' ht')
        hx_dom (by rw [neg_one_mul, ← sub_eq_add_neg]; exact hxm_dom)
      exact (intervalIntegrable_congr fun s _ ↦ by
        dsimp only [γ_δ]; simp only [sub_eq_add_neg, neg_one_mul]).mp hraw
    exact ((intervalIntegrable_congr fun s _ ↦ by ring).mp h0δ).mono_set
      (by rw [uIcc_of_le hxδ, uIcc_of_le hδ.le]; exact Icc_subset_Icc hx0 le_rfl)
  rw [← intervalIntegral.integral_sub (hint τ hτ_mem) (hint 0 h0_mem)]
  have hmono : ∫ s in x..δ,
        |γ_δ s * (u (x - s) τ - u x τ) - γ_δ s * (u (x - s) 0 - u x 0)| ≤
      ∫ s in x..δ, (Mxt * τ) * (s * γ_δ s) := by
    refine intervalIntegral.integral_mono_on hxδ ((hint τ hτ_mem).sub (hint 0 h0_mem)).abs
      ((intervalIntegrable_mul_rescaledKernel hγ hδ hx0 hxδ le_rfl).const_mul _) fun s hs ↦ ?_
    have hs_nn : 0 ≤ s := hx0.trans hs.1
    have hsm_dom : x - s ∈ Icc a b :=
      ⟨by linarith [hxm_dom.1, hs.2], by linarith [hx_dom.2, hs_nn]⟩
    have hm := hlip (x - s) hsm_dom τ hτ_mem x hx_dom
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hs_nn] at hm
    have hker_nn := rescaledKernel_nonneg hγ hδ.le s
    have hfact : γ_δ s * (u (x - s) τ - u x τ) - γ_δ s * (u (x - s) 0 - u x 0) =
        ((u (x - s) τ - u x τ) - (u (x - s) 0 - u x 0)) * γ_δ s := by ring
    rw [hfact, abs_mul, abs_of_nonneg hker_nn]
    calc
      |(u (x - s) τ - u x τ) - (u (x - s) 0 - u x 0)| * γ_δ s ≤
          (Mxt * s * τ) * γ_δ s := mul_le_mul_of_nonneg_right hm hker_nn
      _ = (Mxt * τ) * (s * γ_δ s) := by ring
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (E := ℝ) (f := fun s ↦ γ_δ s * (u (x - s) τ - u x τ) -
      γ_δ s * (u (x - s) 0 - u x 0)) (μ := volume) hxδ
  rw [Real.norm_eq_abs] at hni
  have hni' : |∫ s in x..δ, (γ_δ s * (u (x - s) τ - u x τ) -
        γ_δ s * (u (x - s) 0 - u x 0))| ≤
      ∫ s in x..δ, |γ_δ s * (u (x - s) τ - u x τ) - γ_δ s * (u (x - s) 0 - u x 0)| := by
    simpa only [Real.norm_eq_abs] using hni
  calc
    |∫ s in x..δ, (γ_δ s * (u (x - s) τ - u x τ) - γ_δ s * (u (x - s) 0 - u x 0))| ≤
        ∫ s in x..δ, |γ_δ s * (u (x - s) τ - u x τ) - γ_δ s * (u (x - s) 0 - u x 0)| := hni'
    _ ≤ ∫ s in x..δ, (Mxt * τ) * (s * γ_δ s) := hmono
    _ = K₁ * τ := by rw [intervalIntegral.integral_const_mul]; dsimp only [K₁]; ring

/-- Extends the continuous QNL PDE identity `u_t = L u + f` from `Ioo 0 T` to `Ico 0 T`
(in particular `t = 0`) for any `ContDiffOn ℝ 3` solution with continuous-at-`0` forcing `f`. -/
theorem hasDerivWithinAt_time_pde {δ T : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hT : 0 < T)
    {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {u f : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 3 (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T))
    (useLeftInterface : Bool)
    (hpde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun τ ↦ u x τ)
        ((if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t) t)
    (hf : ∀ x ∈ Ioo (-1 : ℝ) 1, ContinuousWithinAt (f x) (Icc 0 T) 0) :
    ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ico 0 T,
      fderivWithin ℝ (Function.uncurry u) (Icc (-1 - δ) 1 ×ˢ Icc 0 T) (x, t) (0, 1) =
        (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t := by
  let a : ℝ := -1 - δ
  let b : ℝ := 1
  have hab : a < b := by dsimp only [a, b]; linarith
  let dom : Set (ℝ × ℝ) := Icc a b ×ˢ Icc 0 T
  let F : ℝ × ℝ → ℝ := Function.uncurry u
  let F1 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F dom p (1, 0)
  let F2 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F1 dom p (1, 0)
  let G1 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ F dom p (0, 1)
  let Gx1 : ℝ × ℝ → ℝ := fun p ↦ fderivWithin ℝ G1 dom p (1, 0)
  have hF1 : ContDiffOn ℝ 2 F1 dom := contDiffOn_dir_deriv hab hT hu (1, 0)
  have hF2 : ContDiffOn ℝ 1 F2 dom := contDiffOn_dir_deriv hab hT hF1 (1, 0)
  have hG1 : ContDiffOn ℝ 2 G1 dom := contDiffOn_dir_deriv hab hT hu (0, 1)
  have hGx1 : ContDiffOn ℝ 1 Gx1 dom := contDiffOn_dir_deriv hab hT hG1 (1, 0)
  obtain ⟨M₂, _, hbdF2⟩ := compact_bound_nonneg hF2.continuousOn
  obtain ⟨Mxt, _, hbdGx1⟩ := compact_bound_nonneg hGx1.continuousOn
  have hdx0 : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun z ↦ F (z, t)) (F1 (y, t)) (Icc a b) y :=
    fun t ht y hy ↦ dir_derivWithin_x (hu.of_le (by norm_num)) ht hy
  have hdx1 : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun z ↦ F1 (z, t)) (F2 (y, t)) (Icc a b) y :=
    fun t ht y hy ↦ dir_derivWithin_x (hF1.of_le (by norm_num)) ht hy
  have hdxG : ∀ t ∈ Icc 0 T, ∀ y ∈ Icc a b,
      HasDerivWithinAt (fun z ↦ G1 (z, t)) (Gx1 (y, t)) (Icc a b) y :=
    fun t ht y hy ↦ dir_derivWithin_x (hG1.of_le (by norm_num)) ht hy
  have hG_at_int : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
      G1 (x, t) =
        (if useLeftInterface then qnlOpNonlocalInterface else qnlOp)
          δ (rescaledKernel δ γ) (fun y ↦ u y t) x + f x t := by
    intro x hx t ht
    have hx_dom : x ∈ Icc a b := ⟨by dsimp only [a]; linarith [hx.1], hx.2.le⟩
    have hd_G1 : HasDerivAt (fun τ ↦ u x τ) (G1 (x, t)) t :=
      (dir_derivWithin_t (hu.of_le (by norm_num)) hx_dom (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    exact hd_G1.unique (hpde x hx t ht)
  intro x hx t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · have hx_dom : x ∈ Icc a b := ⟨by dsimp only [a]; linarith [hx.1], hx.2.le⟩
    have hx_ioo : x ∈ Ioo a b := ⟨by dsimp only [a]; linarith [hx.1], hx.2⟩
    let γ_δ := rescaledKernel δ γ
    let L := (if useLeftInterface then qnlOpNonlocalInterface else qnlOp) δ γ_δ
    have hcg : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ u y t') (Icc a b) := fun t' ht' ↦
      hu.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ mk_mem_prod hy ht')
    have hcg1 : ∀ t' ∈ Icc 0 T, ContinuousOn (fun y ↦ F1 (y, t')) (Icc a b) := fun t' ht' ↦
      hF1.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun y hy ↦ mk_mem_prod hy ht')
    have hlip : ∀ y ∈ Icc a b, ∀ τ ∈ Icc 0 T, ∀ z ∈ Icc a b,
        |(u y τ - u z τ) - (u y 0 - u z 0)| ≤ Mxt * |y - z| * τ :=
      fun y hy τ hτ z hz ↦ spatial_lip_in_time hu.continuousOn hG1.continuousOn
        (fun w hw σ hσ ↦ (dir_derivWithin_t (hu.of_le (by norm_num)) hw
          (Ioo_subset_Icc_self hσ)).hasDerivAt (Icc_mem_nhds hσ.1 hσ.2))
        (fun σ hσ w hw ↦ hdxG σ hσ w hw) hbdGx1 hz hy hτ
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
    have hd1_tend : Filter.Tendsto (fun τ ↦ deriv (fun y ↦ u y τ) x)
        (nhdsWithin 0 (Ioo 0 T)) (nhds (deriv (fun y ↦ u y 0) x)) := by
      have hlim := tendsto_slice_zero_of_cont hT hF1.continuousOn hx_dom
      change Filter.Tendsto (fun τ ↦ deriv (fun y ↦ F (y, τ)) x)
        (nhdsWithin 0 (Ioo 0 T)) (nhds (deriv (fun y ↦ F (y, 0)) x))
      rw [slice_deriv_eq hdx0 h0_mem hx_ioo]
      exact hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦
        (slice_deriv_eq hdx0 (Ioo_subset_Icc_self hτ) hx_ioo).symm)
    have hd2_tend : Filter.Tendsto (fun τ ↦ iteratedDeriv 2 (fun y ↦ u y τ) x)
        (nhdsWithin 0 (Ioo 0 T)) (nhds (iteratedDeriv 2 (fun y ↦ u y 0) x)) := by
      have hlim := tendsto_slice_zero_of_cont hT hF2.continuousOn hx_dom
      change Filter.Tendsto (fun τ ↦ iteratedDeriv 2 (fun y ↦ F (y, τ)) x)
        (nhdsWithin 0 (Ioo 0 T)) (nhds (iteratedDeriv 2 (fun y ↦ F (y, 0)) x))
      rw [slice_iteratedDeriv2_eq hdx0 hdx1 h0_mem hx_ioo]
      exact hlim.congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦
        (slice_iteratedDeriv2_eq hdx0 hdx1 (Ioo_subset_Icc_self hτ) hx_ioo).symm)
    have hnl_case : x ≤ 0 →
        Filter.Tendsto (fun τ ↦ nonlocalOp δ γ_δ (fun y ↦ u y τ) x)
          (nhdsWithin 0 (Ioo 0 T)) (nhds (nonlocalOp δ γ_δ (fun y ↦ u y 0) x)) := fun hx0 ↦
      nonlocalOp_tendsto_zero hδ hδ1 hT hγ hcg hcg1 hdx0 hdx1
        (fun t' ht' y hy ↦ hbdF2 (y, t') ⟨hy, ht'⟩) hlip hx hx0
    have htr_case : 0 ≤ x → x ≤ δ →
        Filter.Tendsto (fun τ ↦ transitionalOp δ γ_δ (fun y ↦ u y τ) x)
          (nhdsWithin 0 (Ioo 0 T)) (nhds (transitionalOp δ γ_δ (fun y ↦ u y 0) x)) :=
      fun hx0 hxδ ↦ by
        simp only [transitionalOp_def]
        exact ((transitionalOp_tail_tendsto_zero hδ hδ1 hT hγ hcg hcg1 hdx0 hdx1
          (fun t' ht' y hy ↦ hbdF2 (y, t') ⟨hy, ht'⟩) hlip hx hx0 hxδ).add
          (tendsto_const_nhds.mul hd1_tend)).add (tendsto_const_nhds.mul hd2_tend)
    have hL_tend : Filter.Tendsto (fun τ ↦ L (fun y ↦ u y τ) x) (nhdsWithin 0 (Ioo 0 T))
        (nhds (L (fun y ↦ u y 0) x)) := by
      cases useLeftInterface
      · simp only [L, Bool.false_eq_true, ↓reduceIte, qnlOp_def]
        by_cases hxlt : x < 0
        · simp only [hxlt, ↓reduceIte]; exact hnl_case hxlt.le
        · by_cases hxδ : x ≤ δ
          · simp only [hxlt, hxδ, ↓reduceIte]; exact htr_case (not_lt.mp hxlt) hxδ
          · simp only [hxlt, hxδ, ↓reduceIte]; exact hd2_tend
      · simp only [L, ↓reduceIte, qnlOpNonlocalInterface_def]
        by_cases hxle : x ≤ 0
        · simp only [hxle, ↓reduceIte]; exact hnl_case hxle
        · by_cases hxδ : x ≤ δ
          · simp only [hxle, hxδ, ↓reduceIte]; exact htr_case (not_le.mp hxle).le hxδ
          · simp only [hxle, hxδ, ↓reduceIte]; exact hd2_tend
    have hf_tend := (hf x hx).tendsto.mono_left (nhdsWithin_mono 0 Ioo_subset_Icc_self)
    have hG1_tend := tendsto_slice_zero_of_cont hT hG1.continuousOn hx_dom
    have hG1_eq_tend : Filter.Tendsto (fun τ ↦ G1 (x, τ)) (nhdsWithin 0 (Ioo 0 T))
        (nhds (L (fun y ↦ u y 0) x + f x 0)) :=
      (hL_tend.add hf_tend).congr' (eventually_mem_nhdsWithin.mono fun τ hτ ↦
        (hG_at_int x hx τ hτ).symm)
    have hne : (nhdsWithin (0 : ℝ) (Ioo 0 T)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]
      exact ⟨le_rfl, hT.le⟩
    exact tendsto_nhds_unique hG1_tend hG1_eq_tend
  · exact hG_at_int x hx t ⟨ht_pos, ht.2⟩

end RegularityExtraction

end Papers.arxiv_2105_00601
