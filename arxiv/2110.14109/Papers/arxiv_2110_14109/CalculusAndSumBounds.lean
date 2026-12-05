module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Pan, Haishan Ye, Tong Zhang,
   "Eigencurve: Optimal Learning Rate Schedule for SGD on Quadratic Objectives with Skewed
   Hessian Spectrums", arXiv:2110.14109 (v1), https://arxiv.org/abs/2110.14109. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_14109.ScheduleProps
public import Mathlib.Analysis.SumIntegralComparisons

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Calculus Identities and Summation-Integral Bounds for Eigencurve

This module proves the summation-integral comparisons (`prop:dec`), monotonicity of
`exp (-α * x) * x ^ 2` (`lem:f_mono`), the antiderivative of `exp (-α * x) * x` (`eq:int`),
and the Eigencurve schedule lower, variance-sum, and telescoping bounds (`eq:ge_sum`, `eq:aa`,
`eq:alpha_cancel`).

All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `sum_Ico_le_integral_of_monotoneOn`, `integral_le_sum_Ico_of_antitoneOn`,
  `sum_Ico_le_sum_Icc_of_nonneg`, `sum_Icc_le_add_integral_of_antitoneOn`,
  `prop_dec_middle_counterexample`: discrete-integral comparisons (`prop:dec`).
* `exp_neg_mul_sq_monotoneOn`, `exp_neg_mul_sq_antitoneOn`: monotonicity intervals of
  `x ↦ Real.exp (-α * x) * x ^ 2` (`lem:f_mono`).
* `hasDerivAt_exp_neg_mul_linear`, `integral_exp_neg_mul_self`: derivative and interval
  integral of `x ↦ Real.exp (-α * x) * x` (`eq:int`).
* `sum_eigencurveSchedule_ge`, `sum_eigencurveSchedule_range_ge`: lower bounds on partial sums
  of `eigencurveSchedule` (`eq:ge_sum`).
* `eigencurve_var_sum_le_diff_rpow`: integral comparison for the variance polynomial sum
  (`eq:aa`).
* `eigencurve_alpha_telescope_le`: telescoping bound on weighted `α_i` differences
  (`eq:alpha_cancel`).

## Source correspondence

* Appendix D (`main.tex:1867-1918`): `prop:dec` (`eq:inc_int`, `eq:dec_int`), `lem:f_mono`,
  `eq:int`.
* Appendix F (`main.tex:2238-2617`): `eq:ge_sum`, `eq:aa`, `eq:alpha_cancel`.

## Formalization notes

* In `main.tex:1875-1884` (`eq:dec_int`), the middle inequality
  `∑_{k=t₀}^{t̃-1} f(k) ≤ ∑_{k=t₀}^{t̃} f(k)` omits the nonnegativity condition `0 ≤ f(t̃)`
  (false for `f(x) = -1` on `[0, 1]`, as shown in `prop_dec_middle_counterexample`). We add
  `0 ≤ f b` in `sum_Ico_le_sum_Icc_of_nonneg`.
* In `main.tex:2311` and `main.tex:2444`, the lemmas `eq:aa` and `eq:alpha_cancel` assume
  `1 ≤ ĩ`, whereas both inequalities hold for all `0 ≤ ĩ` (`i_tilde : ℕ`). We prove them for
  all `i_tilde : ℕ`.
-/

public section

namespace Papers.arxiv_2110_14109

/-! ### Sum-integral comparisons (`prop:dec`) -/

section SumIntegralComparisons

/-- Increasing sum-to-integral bound `eq:inc_int`: for `a ≤ b` and `f` monotone on `[a, b]`,
`∑ k ∈ Finset.Ico a b, f k ≤ ∫ x in (a : ℝ)..b, f x`. -/
theorem sum_Ico_le_integral_of_monotoneOn {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : MonotoneOn f (Set.Icc (a : ℝ) b)) :
    ∑ k ∈ Finset.Ico a b, f k ≤ ∫ x in (a : ℝ)..b, f x :=
  hf.sum_le_integral_Ico hab

/-- First part of `eq:dec_int`: for `a ≤ b` and `f` antitone on `[a, b]`,
`∫ x in (a : ℝ)..b, f x ≤ ∑ k ∈ Finset.Ico a b, f k`. -/
theorem integral_le_sum_Ico_of_antitoneOn {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : AntitoneOn f (Set.Icc (a : ℝ) b)) :
    ∫ x in (a : ℝ)..b, f x ≤ ∑ k ∈ Finset.Ico a b, f k :=
  hf.integral_le_sum_Ico hab

/-- Repaired middle inequality of `eq:dec_int`: when `a ≤ b` and `0 ≤ f b`,
`∑ k ∈ Finset.Ico a b, f k ≤ ∑ k ∈ Finset.Icc a b, f k`. -/
theorem sum_Ico_le_sum_Icc_of_nonneg {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b) (hfb : 0 ≤ f b) :
    ∑ k ∈ Finset.Ico a b, f k ≤ ∑ k ∈ Finset.Icc a b, f k := by
  rw [← Finset.insert_right_Ico hab, Finset.sum_insert Finset.right_notMem_Ico]
  linarith

/-- Third part of `eq:dec_int`: for `a ≤ b` and `f` antitone on `[a, b]`,
`∑ k ∈ Finset.Icc a b, f k ≤ f a + ∫ x in (a : ℝ)..b, f x`. -/
theorem sum_Icc_le_add_integral_of_antitoneOn {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : AntitoneOn f (Set.Icc (a : ℝ) b)) :
    ∑ k ∈ Finset.Icc a b, f k ≤ f a + ∫ x in (a : ℝ)..b, f x := by
  have hIcc : Finset.Icc a b = Finset.Ico a (b + 1) := by
    ext k
    simp
  have hsplit :
      ∑ k ∈ Finset.Icc a b, f k = f a + ∑ k ∈ Finset.Ico a b, f ((k + 1 : ℕ) : ℝ) := by
    rw [hIcc, Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_succ_of_le hab)]
    congr 1
    rw [← Finset.sum_Ico_add' (fun k : ℕ ↦ f (k : ℝ)) a b 1]
  rw [hsplit]
  linarith [hf.sum_le_integral_Ico hab]

/-- Counterexample showing the middle inequality of `eq:dec_int` fails for negative antitone
functions (`f(x) = -1` on `[0, 1]`). -/
theorem prop_dec_middle_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℕ), a ≤ b ∧ AntitoneOn f (Set.Icc (a : ℝ) b) ∧
      ¬ (∑ k ∈ Finset.Ico a b, f k ≤ ∑ k ∈ Finset.Icc a b, f k) := by
  refine ⟨fun _ ↦ (-1 : ℝ), 0, 1, by decide, fun _ _ _ _ _ ↦ le_rfl, ?_⟩
  norm_num

end SumIntegralComparisons

/-! ### Monotonicity and explicit integral of exponential-polynomial kernels -/

section ExponentialCalculus

private lemma hasDerivAt_exp_neg_mul_sq (α x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t) * t ^ 2)
      (x * Real.exp (-α * x) * (2 - α * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (Real.exp (-α * x) * (-α)) x := h1.exp
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2) ((2 : ℕ) * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  convert h2.mul h3 using 1
  ring

/-- `lem:f_mono` (increasing part): for `0 < α`, `x ↦ Real.exp (-α * x) * x ^ 2` is monotone
increasing on `[0, 2 / α]`. -/
theorem exp_neg_mul_sq_monotoneOn {α : ℝ} (hα : 0 < α) :
    MonotoneOn (fun x : ℝ ↦ Real.exp (-α * x) * x ^ 2) (Set.Icc 0 (2 / α)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / α)) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-α * x) * x ^ 2).continuousOn
  · exact fun x _ ↦ (hasDerivAt_exp_neg_mul_sq α x).differentiableAt.differentiableWithinAt
  · intro x hx_int
    have hx : x ∈ Set.Icc 0 (2 / α) := interior_subset hx_int
    rw [(hasDerivAt_exp_neg_mul_sq α x).deriv]
    have h0 : 0 ≤ x := hx.1
    have h2 : 0 ≤ 2 - α * x := by
      have hmul := (le_div_iff₀' hα).1 hx.2
      linarith
    positivity

/-- `lem:f_mono` (decreasing part): for `0 < α`, `x ↦ Real.exp (-α * x) * x ^ 2` is monotone
decreasing on `[2 / α, +∞)`. -/
theorem exp_neg_mul_sq_antitoneOn {α : ℝ} (hα : 0 < α) :
    AntitoneOn (fun x : ℝ ↦ Real.exp (-α * x) * x ^ 2) (Set.Ici (2 / α)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici (2 / α)) ?_ ?_ ?_
  · exact (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-α * x) * x ^ 2).continuousOn
  · exact fun x _ ↦ (hasDerivAt_exp_neg_mul_sq α x).differentiableAt.differentiableWithinAt
  · intro x hx_int
    have hx : 2 / α ≤ x := interior_subset hx_int
    rw [(hasDerivAt_exp_neg_mul_sq α x).deriv]
    have h0 : 0 ≤ x := (div_nonneg zero_le_two hα.le).trans hx
    have h2 : 2 - α * x ≤ 0 := by
      have hmul := (div_le_iff₀' hα).1 hx
      linarith
    have hpos : 0 ≤ x * Real.exp (-α * x) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hpos h2

/-- Antiderivative identity for `eq:int`: the derivative of
`t ↦ -α⁻¹ * (t * Real.exp (-α * t) + α⁻¹ * Real.exp (-α * t))` is `Real.exp (-α * x) * x`. -/
theorem hasDerivAt_exp_neg_mul_linear {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ -α⁻¹ * (t * Real.exp (-α * t) + α⁻¹ * Real.exp (-α * t)))
      (Real.exp (-α * x) * x) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) x := by
    simpa using (hasDerivAt_id x).const_mul (-α)
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (Real.exp (-α * x) * (-α)) x := h1.exp
  have hterm1 : HasDerivAt (fun t : ℝ ↦ t * Real.exp (-α * t))
      (1 * Real.exp (-α * x) + x * (Real.exp (-α * x) * (-α))) x :=
    (hasDerivAt_id x).mul hexp
  have hterm2 : HasDerivAt (fun t : ℝ ↦ α⁻¹ * Real.exp (-α * t))
      (α⁻¹ * (Real.exp (-α * x) * (-α))) x :=
    hexp.const_mul α⁻¹
  convert (hterm1.add hterm2).const_mul (-α⁻¹) using 1
  field_simp [hα]
  ring

/-- Definite integral formula `eq:int` over `[a, b]`. -/
theorem integral_exp_neg_mul_self {α : ℝ} (hα : α ≠ 0) (a b : ℝ) :
    ∫ x in a..b, Real.exp (-α * x) * x =
      (-α⁻¹ * (b * Real.exp (-α * b) + α⁻¹ * Real.exp (-α * b))) -
        (-α⁻¹ * (a * Real.exp (-α * a) + α⁻¹ * Real.exp (-α * a))) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_exp_neg_mul_linear hα x)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-α * x) * x).intervalIntegrable a b)

end ExponentialCalculus

/-! ### Lower bound on partial sums of `eigencurveSchedule` (`eq:ge_sum`) -/

section ScheduleLowerBound

private lemma sum_eigencurveSchedule_Ico_ge {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) {I_max i k : ℕ} (hi : i < I_max)
    (hk_lo : bp i ≤ k) (hk_hi : k ≤ bp (i + 1)) :
    (1 / ((2 : ℝ) ^ i * μ)) *
        Real.log (eigencurveAlpha L μ bp (i + 1) /
          (eigencurveAlpha L μ bp i + (2 : ℝ) ^ i * μ * ((k - bp i : ℕ) : ℝ))) ≤
      ∑ t ∈ Finset.Ico k (bp (i + 1)), eigencurveSchedule L μ bp I_max t := by
  let A : ℝ := eigencurveAlpha L μ bp i
  let c : ℝ := (2 : ℝ) ^ i * μ
  let b₀ : ℝ := (bp i : ℝ)
  let g : ℝ → ℝ := fun x ↦ 1 / (A + c * (x - b₀))
  let G : ℝ → ℝ := fun x ↦ c⁻¹ * Real.log (A + c * (x - b₀))
  have hA_pos : 0 < A := eigencurveAlpha_pos hL hμ.le bp i
  have hc_pos : 0 < c := by positivity
  have hden_pos : ∀ x : ℝ, (k : ℝ) ≤ x → 0 < A + c * (x - b₀) := by
    intro x hx
    have hbk : b₀ ≤ (k : ℝ) := show (bp i : ℝ) ≤ (k : ℝ) from by exact_mod_cast hk_lo
    have hbx : 0 ≤ x - b₀ := by linarith
    positivity
  have hg_anti : AntitoneOn g (Set.Icc (k : ℝ) (bp (i + 1) : ℝ)) := by
    intro x hx y hy hxy
    simp only [g]
    refine one_div_le_one_div_of_le (hden_pos x hx.1) ?_
    have hmul : c * (x - b₀) ≤ c * (y - b₀) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
    linarith
  have hk_le_real : (k : ℝ) ≤ (bp (i + 1) : ℝ) := by exact_mod_cast hk_hi
  have hderiv : ∀ x ∈ Set.uIcc (k : ℝ) (bp (i + 1) : ℝ), HasDerivAt G (g x) x := by
    intro x hx
    rw [Set.uIcc_of_le hk_le_real] at hx
    have hx_pos := hden_pos x hx.1
    have hlin : HasDerivAt (fun t : ℝ ↦ A + c * (t - b₀)) c x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - b₀) 1 x := (hasDerivAt_id x).sub_const b₀
      simpa using (hsub.const_mul c).const_add A
    have hlog := (hlin.log hx_pos.ne').const_mul c⁻¹
    convert hlog using 1
    simp only [g]
    field_simp [hc_pos.ne']
  have hcont : ContinuousOn g (Set.uIcc (k : ℝ) (bp (i + 1) : ℝ)) := by
    rw [Set.uIcc_of_le hk_le_real]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun x hx ↦ ?_
    exact (hden_pos x hx.1).ne'
  have hint : IntervalIntegrable g MeasureTheory.volume (k : ℝ) (bp (i + 1) : ℝ) :=
    hcont.intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hhi_pos : 0 < A + c * ((bp (i + 1) : ℝ) - b₀) := hden_pos _ hk_le_real
  have hlo_pos : 0 < A + c * ((k : ℝ) - b₀) := hden_pos _ le_rfl
  have hG_sub : G (bp (i + 1) : ℝ) - G (k : ℝ) =
      (1 / c) * Real.log (eigencurveAlpha L μ bp (i + 1) /
        (A + c * ((k - bp i : ℕ) : ℝ))) := by
    simp only [G]
    rw [← mul_sub, ← Real.log_div hhi_pos.ne' hlo_pos.ne', one_div]
    have hnum : A + c * ((bp (i + 1) : ℝ) - b₀) = eigencurveAlpha L μ bp (i + 1) := by
      have hbi : bp i ≤ bp (i + 1) := hmono (Nat.le_succ i)
      have hsub : (bp (i + 1) : ℝ) - b₀ = ((bp (i + 1) - bp i : ℕ) : ℝ) := by
        simpa [b₀] using (Nat.cast_sub hbi).symm
      rw [hsub, eigencurveAlpha_succ]
      simp only [A, c]
      ring
    have hden : A + c * ((k : ℝ) - b₀) = A + c * ((k - bp i : ℕ) : ℝ) := by
      have hsub : (k : ℝ) - b₀ = ((k - bp i : ℕ) : ℝ) := by
        simpa [b₀] using (Nat.cast_sub hk_lo).symm
      rw [hsub]
    rw [hnum, hden]
  have hsum_eq : ∑ t ∈ Finset.Ico k (bp (i + 1)), g t =
      ∑ t ∈ Finset.Ico k (bp (i + 1)), eigencurveSchedule L μ bp I_max t := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Finset.mem_Ico] at ht
    rw [eigencurveSchedule_eq_of_Ico hmono hi (hk_lo.trans ht.1) ht.2]
    have hsub : (t : ℝ) - b₀ = ((t - bp i : ℕ) : ℝ) := by
      simpa [b₀] using (Nat.cast_sub (hk_lo.trans ht.1)).symm
    simp only [g, A, c, hsub]
  calc (1 / ((2 : ℝ) ^ i * μ)) *
        Real.log (eigencurveAlpha L μ bp (i + 1) /
          (eigencurveAlpha L μ bp i + (2 : ℝ) ^ i * μ * ((k - bp i : ℕ) : ℝ)))
      = ∫ x in (k : ℝ)..(bp (i + 1) : ℝ), g x := by rw [hFTC, hG_sub]
    _ ≤ ∑ t ∈ Finset.Ico k (bp (i + 1)), g t := integral_le_sum_Ico_of_antitoneOn hk_hi hg_anti
    _ = ∑ t ∈ Finset.Ico k (bp (i + 1)), eigencurveSchedule L μ bp I_max t := hsum_eq

private lemma sum_eigencurveSchedule_full_Ico_ge {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) {I_max a b : ℕ} (hab : a ≤ b) (hb : b ≤ I_max) :
    ∑ i ∈ Finset.Ico a b, (1 / ((2 : ℝ) ^ i * μ)) *
        Real.log (eigencurveAlpha L μ bp (i + 1) / eigencurveAlpha L μ bp i) ≤
      ∑ t ∈ Finset.Ico (bp a) (bp b), eigencurveSchedule L μ bp I_max t := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
    have hmI : m < I_max := hb
    have hfull := sum_eigencurveSchedule_Ico_ge (L := L) (μ := μ) hL hμ hmono hmI
      (le_refl (bp m)) (hmono (Nat.le_succ m))
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hfull
    rw [Finset.sum_Ico_succ_top ham]
    have hsplit : Finset.Ico (bp a) (bp (m + 1)) =
        Finset.Ico (bp a) (bp m) ∪ Finset.Ico (bp m) (bp (m + 1)) :=
      (Finset.Ico_union_Ico_eq_Ico (hmono ham) (hmono (Nat.le_succ m))).symm
    have hdisj : Disjoint (Finset.Ico (bp a) (bp m)) (Finset.Ico (bp m) (bp (m + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, Finset.sum_union hdisj]
    exact add_le_add (ih (Nat.le_of_lt hmI)) hfull

/-- Tail lower bound `eq:ge_sum`: for `i' ≤ i_tilde < I_max` and `bp i' ≤ k ≤ bp (i' + 1)`,
the partial sum of `eigencurveSchedule` over `[k, bp (i_tilde + 1))` dominates the logarithmic
integral estimate across intervals `i', ..., i_tilde`. -/
theorem sum_eigencurveSchedule_ge {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) {I_max i' i_tilde k : ℕ}
    (hi' : i' ≤ i_tilde) (hi_tilde : i_tilde < I_max)
    (hk_lo : bp i' ≤ k) (hk_hi : k ≤ bp (i' + 1)) :
    ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), eigencurveSchedule L μ bp I_max t ≥
      (∑ i ∈ Finset.Ico (i' + 1) (i_tilde + 1),
        (1 / ((2 : ℝ) ^ i * μ)) *
          Real.log (eigencurveAlpha L μ bp (i + 1) / eigencurveAlpha L μ bp i)) +
      (1 / ((2 : ℝ) ^ i' * μ)) *
        Real.log (eigencurveAlpha L μ bp (i' + 1) /
          (eigencurveAlpha L μ bp i' + (2 : ℝ) ^ i' * μ * ((k - bp i' : ℕ) : ℝ))) := by
  have hhead := sum_eigencurveSchedule_Ico_ge (L := L) (μ := μ) hL hμ hmono
    (lt_of_le_of_lt hi' hi_tilde) hk_lo hk_hi
  have htail := sum_eigencurveSchedule_full_Ico_ge (L := L) (μ := μ) hL hμ hmono
    (Nat.succ_le_succ hi') hi_tilde
  have hle : bp (i' + 1) ≤ bp (i_tilde + 1) := hmono (Nat.succ_le_succ hi')
  have hsplit : Finset.Ico k (bp (i_tilde + 1)) =
      Finset.Ico k (bp (i' + 1)) ∪ Finset.Ico (bp (i' + 1)) (bp (i_tilde + 1)) :=
    (Finset.Ico_union_Ico_eq_Ico hk_hi hle).symm
  have hdisj : Disjoint (Finset.Ico k (bp (i' + 1)))
      (Finset.Ico (bp (i' + 1)) (bp (i_tilde + 1))) :=
    Finset.Ico_disjoint_Ico_consecutive _ _ _
  change _ ≤ ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), eigencurveSchedule L μ bp I_max t
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- Full-prefix specialization of `sum_eigencurveSchedule_ge` starting at `k = bp 0 = 0`. -/
theorem sum_eigencurveSchedule_range_ge {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) {I_max i_tilde : ℕ}
    (hi_tilde : i_tilde < I_max) :
    ∑ t ∈ Finset.range (bp (i_tilde + 1)), eigencurveSchedule L μ bp I_max t ≥
      ∑ i ∈ Finset.range (i_tilde + 1), (1 / ((2 : ℝ) ^ i * μ)) *
        Real.log (eigencurveAlpha L μ bp (i + 1) / eigencurveAlpha L μ bp i) := by
  have h := sum_eigencurveSchedule_ge (L := L) (μ := μ) hL hμ hmono (Nat.zero_le i_tilde)
    hi_tilde (by simp [hbp0]) (Nat.zero_le _)
  simp only [Nat.Ico_zero_eq_range, hbp0, Nat.sub_zero, Nat.cast_zero, mul_zero, add_zero] at h
  have hsum : ∑ i ∈ Finset.range (i_tilde + 1), (1 / ((2 : ℝ) ^ i * μ)) *
      Real.log (eigencurveAlpha L μ bp (i + 1) / eigencurveAlpha L μ bp i) =
      (1 / ((2 : ℝ) ^ 0 * μ)) *
        Real.log (eigencurveAlpha L μ bp 1 / eigencurveAlpha L μ bp 0) +
      ∑ i ∈ Finset.Ico 1 (i_tilde + 1), (1 / ((2 : ℝ) ^ i * μ)) *
        Real.log (eigencurveAlpha L μ bp (i + 1) / eigencurveAlpha L μ bp i) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos i_tilde)]
  change _ ≤ _
  linarith

end ScheduleLowerBound

/-! ### Variance polynomial integral bound (`eq:aa`) and telescoping bound (`eq:alpha_cancel`) -/

section VarianceSumAndTelescope

private lemma eigencurve_var_interval_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) {i_tilde i : ℕ}
    (hi_lo : 1 ≤ i) (hi_hi : i ≤ i_tilde + 1) :
    ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
        (eigencurveAlpha L μ bp (i - 1) +
          (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)) ^
            (2 ^ (i_tilde + 2 - i) - 2) ≤
      2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) *
        (eigencurveAlpha L μ bp i ^ (2 ^ (i_tilde + 2 - i) - 1) -
          eigencurveAlpha L μ bp (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) := by
  let p : ℕ := 2 ^ (i_tilde + 2 - i)
  have hp2 : 2 ≤ p := by
    have hexp : 1 ≤ i_tilde + 2 - i := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (i_tilde + 2 - i) := Nat.pow_le_pow_right (by norm_num) hexp
  have hp_sub : p - 2 + 1 = p - 1 := by omega
  let A : ℝ := eigencurveAlpha L μ bp (i - 1)
  let c : ℝ := (2 : ℝ) ^ (i - 1) * μ
  let b₀ : ℝ := (bp (i - 1) : ℝ)
  let g : ℝ → ℝ := fun x ↦ (A + c * (x - b₀)) ^ (p - 2)
  let G : ℝ → ℝ := fun x ↦ (((p - 1 : ℕ) : ℝ) * c)⁻¹ * (A + c * (x - b₀)) ^ (p - 1)
  have hA_pos : 0 < A := eigencurveAlpha_pos hL hμ.le bp (i - 1)
  have hc_pos : 0 < c := by positivity
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have hbp_le : bp (i - 1) ≤ bp i := hmono (Nat.sub_le i 1)
  have hg_mono : MonotoneOn g (Set.Icc b₀ (bp i : ℝ)) := by
    intro x hx y hy hxy
    simp only [g]
    have h0 : 0 ≤ A + c * (x - b₀) := by
      have : 0 ≤ x - b₀ := sub_nonneg.mpr hx.1
      positivity
    have hle : A + c * (x - b₀) ≤ A + c * (y - b₀) := by
      have : c * (x - b₀) ≤ c * (y - b₀) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
      linarith
    exact pow_le_pow_left₀ h0 hle (p - 2)
  have hderiv : ∀ x ∈ Set.uIcc b₀ (bp i : ℝ), HasDerivAt G (g x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ A + c * (t - b₀)) c x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ t - b₀) 1 x := (hasDerivAt_id x).sub_const b₀
      simpa using (hsub.const_mul c).const_add A
    have hpow := (hlin.pow (p - 1)).const_mul (((p - 1 : ℕ) : ℝ) * c)⁻¹
    convert hpow using 1
    have hpm : p - 1 - 1 = p - 2 := by omega
    rw [hpm]
    simp only [g]
    field_simp [hp1_pos.ne', hc_pos.ne']
  have hint : IntervalIntegrable g MeasureTheory.volume b₀ (bp i : ℝ) :=
    (by fun_prop : Continuous g).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hi_succ : i - 1 + 1 = i := Nat.sub_add_cancel hi_lo
  have htop : A + c * ((bp i : ℝ) - b₀) = eigencurveAlpha L μ bp i := by
    have hsub : (bp i : ℝ) - b₀ = ((bp i - bp (i - 1) : ℕ) : ℝ) := by
      simpa [b₀] using (Nat.cast_sub hbp_le).symm
    rw [hsub]
    calc A + c * ((bp i - bp (i - 1) : ℕ) : ℝ)
        = eigencurveAlpha L μ bp (i - 1) +
            μ * ((bp (i - 1 + 1) - bp (i - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (i - 1) := by
          simp only [A, c, hi_succ]
          ring
      _ = eigencurveAlpha L μ bp (i - 1 + 1) := (eigencurveAlpha_succ L μ bp (i - 1)).symm
      _ = eigencurveAlpha L μ bp i := by rw [hi_succ]
  have hbot : A + c * (b₀ - b₀) = eigencurveAlpha L μ bp (i - 1) := by simp [A]
  have hG_sub : G (bp i : ℝ) - G b₀ =
      (((p - 1 : ℕ) : ℝ) * c)⁻¹ *
        (eigencurveAlpha L μ bp i ^ (p - 1) - eigencurveAlpha L μ bp (i - 1) ^ (p - 1)) := by
    simp only [G]
    rw [htop, hbot]
    ring
  have hsum_eq : ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
      (A + c * ((k - bp (i - 1) : ℕ) : ℝ)) ^ (p - 2) =
      ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i), g k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hsub : ((k - bp (i - 1) : ℕ) : ℝ) = (k : ℝ) - b₀ := by
      simpa [b₀] using Nat.cast_sub hk.1
    simp only [g, hsub]
  have hcoef_le : (((p - 1 : ℕ) : ℝ) * c)⁻¹ ≤ 2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) := by
    have hp_cast : ((p - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (i_tilde + 2 - i) - 1 := by
      have hp1 : 1 ≤ p := by omega
      rw [Nat.cast_sub hp1, Nat.cast_one]
      simp [p]
    have hpow_mul :
        (2 : ℝ) ^ (i_tilde + 2 - i) * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ (i_tilde + 1) := by
      rw [← pow_add]
      congr 1
      omega
    have hden_eq : ((p - 1 : ℕ) : ℝ) * c =
        ((2 : ℝ) ^ (i_tilde + 1) - (2 : ℝ) ^ (i - 1)) * μ := by
      rw [hp_cast]
      simp only [c]
      calc ((2 : ℝ) ^ (i_tilde + 2 - i) - 1) * ((2 : ℝ) ^ (i - 1) * μ)
          = ((2 : ℝ) ^ (i_tilde + 2 - i) * (2 : ℝ) ^ (i - 1) - (2 : ℝ) ^ (i - 1)) * μ := by
            ring
        _ = ((2 : ℝ) ^ (i_tilde + 1) - (2 : ℝ) ^ (i - 1)) * μ := by rw [hpow_mul]
    have hpow_le : (2 : ℝ) ^ (i - 1) ≤ (2 : ℝ) ^ i_tilde :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    have hhalf_pos : (0 : ℝ) < (2 : ℝ) ^ i_tilde * μ := by positivity
    have hden_ge : (2 : ℝ) ^ i_tilde * μ ≤ ((p - 1 : ℕ) : ℝ) * c := by
      rw [hden_eq]
      have hpow_split : (2 : ℝ) ^ (i_tilde + 1) - (2 : ℝ) ^ i_tilde = (2 : ℝ) ^ i_tilde := by
        rw [pow_succ]
        ring
      nlinarith
    have hinv := inv_anti₀ hhalf_pos hden_ge
    have hrhs : ((2 : ℝ) ^ i_tilde * μ)⁻¹ = 2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) := by
      rw [pow_succ]
      field_simp [hμ.ne']
    linarith
  have hdiff_nonneg : 0 ≤ eigencurveAlpha L μ bp i ^ (p - 1) -
      eigencurveAlpha L μ bp (i - 1) ^ (p - 1) := by
    have hα_le : eigencurveAlpha L μ bp (i - 1) ≤ eigencurveAlpha L μ bp i :=
      eigencurveAlpha_monotone hμ.le bp (Nat.sub_le i 1)
    have hpow := pow_le_pow_left₀ (eigencurveAlpha_pos hL hμ.le bp (i - 1)).le hα_le (p - 1)
    linarith
  calc ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
        (A + c * ((k - bp (i - 1) : ℕ) : ℝ)) ^ (p - 2)
      = ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i), g k := hsum_eq
    _ ≤ ∫ x in b₀..(bp i : ℝ), g x := sum_Ico_le_integral_of_monotoneOn hbp_le hg_mono
    _ = (((p - 1 : ℕ) : ℝ) * c)⁻¹ *
          (eigencurveAlpha L μ bp i ^ (p - 1) - eigencurveAlpha L μ bp (i - 1) ^ (p - 1)) := by
        rw [hFTC, hG_sub]
    _ ≤ 2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) *
          (eigencurveAlpha L μ bp i ^ (p - 1) - eigencurveAlpha L μ bp (i - 1) ^ (p - 1)) :=
        mul_le_mul_of_nonneg_right hcoef_le hdiff_nonneg

/-- Variance sum bound `eq:aa` for all `i_tilde : ℕ`. -/
theorem eigencurve_var_sum_le_diff_rpow {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) (i_tilde : ℕ) :
    ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
        (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
            (2 ^ (i_tilde + 2 - j))) *
        (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) *
        ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
          (eigencurveAlpha L μ bp (i - 1) +
            (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)) ^
              (2 ^ (i_tilde + 2 - i) - 2) ≤
      2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) *
        ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
          (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
            (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
              (2 ^ (i_tilde + 2 - j))) *
          (eigencurveAlpha L μ bp i ^ (2 ^ (i_tilde + 2 - i) - 1) -
            eigencurveAlpha L μ bp (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
          (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hinner := eigencurve_var_interval_le (L := L) (μ := μ) hL hμ hmono hi.1 hi.2
  have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
      (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
        (2 ^ (i_tilde + 2 - j)) := by
    refine Finset.prod_nonneg fun j _ ↦ pow_nonneg ?_ _
    exact div_nonneg (eigencurveAlpha_pos hL hμ.le bp (j - 1)).le
      (eigencurveAlpha_pos hL hμ.le bp j).le
  have hinv_nonneg : 0 ≤ (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) :=
    pow_nonneg (inv_nonneg.mpr (eigencurveAlpha_pos hL hμ.le bp i).le) _
  have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hprod_nonneg hinv_nonneg)
  calc (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
            (2 ^ (i_tilde + 2 - j))) *
        (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) *
        ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
          (eigencurveAlpha L μ bp (i - 1) +
            (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)) ^
              (2 ^ (i_tilde + 2 - i) - 2)
      ≤ (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
            (2 ^ (i_tilde + 2 - j))) *
        (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) *
        (2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) *
          (eigencurveAlpha L μ bp i ^ (2 ^ (i_tilde + 2 - i) - 1) -
            eigencurveAlpha L μ bp (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1))) := hmul
    _ = 2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) *
        ((∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
            (2 ^ (i_tilde + 2 - j))) *
          (eigencurveAlpha L μ bp i ^ (2 ^ (i_tilde + 2 - i) - 1) -
            eigencurveAlpha L μ bp (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
          (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i))) := by ring

/-- Telescoping bound `eq:alpha_cancel` for any positive sequence `α : ℕ → ℝ` and all
`i_tilde : ℕ`. -/
theorem eigencurve_alpha_telescope_le (i_tilde : ℕ) (α : ℕ → ℝ)
    (hα : ∀ i ≤ i_tilde + 1, 0 < α i) :
    ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
        (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1), (α (j - 1) / α j) ^ (2 ^ (i_tilde + 2 - j))) *
          (α i ^ (2 ^ (i_tilde + 2 - i) - 1) - α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
          (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) ≤
      (α (i_tilde + 1))⁻¹ := by
  let P : ℕ → ℝ := fun i ↦
    ∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1), (α (j - 1) / α j) ^ (2 ^ (i_tilde + 2 - j))
  let F : ℕ → ℝ := fun i ↦
    if i ≤ i_tilde + 1 then
      P i * (α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) / α i ^ (2 ^ (i_tilde + 2 - i)))
    else
      (α (i_tilde + 1))⁻¹
  have hterm : ∀ i ∈ Finset.Ico 1 (i_tilde + 2),
      P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) - α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
        (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) = F (i + 1) - F i := by
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hi_le : i ≤ i_tilde + 1 := Nat.lt_succ_iff.mp hi.2
    have hαi : α i ≠ 0 := (hα i hi_le).ne'
    have hexp_pos : 1 ≤ 2 ^ (i_tilde + 2 - i) := Nat.one_le_pow _ 2 (by norm_num)
    have hpow_cancel :
        α i ^ (2 ^ (i_tilde + 2 - i) - 1) * (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) = (α i)⁻¹ := by
      have hsplit :
          2 ^ (i_tilde + 2 - i) = (2 ^ (i_tilde + 2 - i) - 1) + 1 :=
        (Nat.sub_add_cancel hexp_pos).symm
      rw [hsplit, pow_succ]
      calc α i ^ (2 ^ (i_tilde + 2 - i) - 1) *
            ((α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i) - 1) * (α i)⁻¹)
          = (α i ^ (2 ^ (i_tilde + 2 - i) - 1) *
              (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i) - 1)) * (α i)⁻¹ := by ring
        _ = (α i * (α i)⁻¹) ^ (2 ^ (i_tilde + 2 - i) - 1) * (α i)⁻¹ := by rw [← mul_pow]
        _ = (α i)⁻¹ := by simp [hαi]
    have hpow_div :
        α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) * (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) =
          α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) / α i ^ (2 ^ (i_tilde + 2 - i)) := by
      rw [div_eq_mul_inv, inv_pow]
    have hLHS :
        P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) - α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
          (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) =
          P i * (α i)⁻¹ -
            P i * (α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) / α i ^ (2 ^ (i_tilde + 2 - i))) := by
      calc P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) -
              α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
            (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i))
          = P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) * (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i))) -
              P i * (α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) *
                (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i))) := by ring
        _ = P i * (α i)⁻¹ -
              P i * (α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) /
                α i ^ (2 ^ (i_tilde + 2 - i))) := by
            rw [hpow_cancel, hpow_div]
    have hFi :
        F i = P i *
          (α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1) / α i ^ (2 ^ (i_tilde + 2 - i))) := by
      simp [F, hi_le]
    have hFsucc : F (i + 1) = P i * (α i)⁻¹ := by
      rcases eq_or_lt_of_le hi_le with rfl | hi_lt
      · have hnot : ¬ (i_tilde + 1 + 1 ≤ i_tilde + 1) := by omega
        have hPtop : P (i_tilde + 1) = 1 := by simp [P]
        simp [F, hnot, hPtop]
      · have hi1_le : i + 1 ≤ i_tilde + 1 := hi_lt
        have hPsplit : P i = (α i / α (i + 1)) ^ (2 ^ (i_tilde + 2 - (i + 1))) * P (i + 1) := by
          simp only [P]
          have hIcc : Finset.Icc (i + 1) (i_tilde + 1) =
              insert (i + 1) (Finset.Icc (i + 1 + 1) (i_tilde + 1)) := by
            ext j
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          rw [hIcc, Finset.prod_insert (by simp)]
          simp
        simp only [F, hi1_le, ↓reduceIte, Nat.add_sub_cancel]
        rw [hPsplit]
        have hq_pos : 1 ≤ 2 ^ (i_tilde + 2 - (i + 1)) := Nat.one_le_pow _ 2 (by norm_num)
        have hpow_sub : α i ^ (2 ^ (i_tilde + 2 - (i + 1))) * (α i)⁻¹ =
            α i ^ (2 ^ (i_tilde + 2 - (i + 1)) - 1) := by
          have hsplit : 2 ^ (i_tilde + 2 - (i + 1)) = (2 ^ (i_tilde + 2 - (i + 1)) - 1) + 1 :=
            (Nat.sub_add_cancel hq_pos).symm
          rw [hsplit, pow_succ]
          calc (α i ^ (2 ^ (i_tilde + 2 - (i + 1)) - 1) * α i) * (α i)⁻¹
              = α i ^ (2 ^ (i_tilde + 2 - (i + 1)) - 1) * (α i * (α i)⁻¹) := by ring
            _ = α i ^ (2 ^ (i_tilde + 2 - (i + 1)) - 1) := by simp [hαi]
        rw [← hpow_sub, div_pow]
        ring
    rw [hLHS, hFi, hFsucc]
  have hsum_eq : ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
      P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) - α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
        (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) = F (i_tilde + 2) - F 1 := by
    have hIcc : Finset.Icc 1 (i_tilde + 1) = Finset.Ico 1 (i_tilde + 2) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    rw [hIcc, Finset.sum_congr rfl hterm]
    have hshift := Finset.sum_Ico_eq_sum_range (fun i ↦ F (i + 1) - F i) 1 (i_tilde + 2)
    rw [hshift, show i_tilde + 2 - 1 = i_tilde + 1 by omega]
    have hrange := Finset.sum_range_sub (fun k ↦ F (1 + k)) (i_tilde + 1)
    rw [show 1 + (i_tilde + 1) = i_tilde + 2 by omega, add_zero] at hrange
    simpa [Nat.add_assoc] using hrange
  have hFtop : F (i_tilde + 2) = (α (i_tilde + 1))⁻¹ := by
    have hnot : ¬ (i_tilde + 2 ≤ i_tilde + 1) := by omega
    simp [F, hnot]
  have hF1_nonneg : 0 ≤ F 1 := by
    have h1 : 1 ≤ i_tilde + 1 := by omega
    simp only [F, h1, ↓reduceIte, P]
    refine mul_nonneg (Finset.prod_nonneg fun j hj ↦ ?_) (div_nonneg ?_ ?_)
    · rw [Finset.mem_Icc] at hj
      exact pow_nonneg (div_nonneg (hα (j - 1) (by omega)).le (hα j hj.2).le) _
    · exact pow_nonneg (hα 0 (Nat.zero_le _)).le _
    · exact pow_nonneg (hα 1 h1).le _
  change ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
      P i * (α i ^ (2 ^ (i_tilde + 2 - i) - 1) - α (i - 1) ^ (2 ^ (i_tilde + 2 - i) - 1)) *
        (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) ≤ (α (i_tilde + 1))⁻¹
  rw [hsum_eq, hFtop]
  linarith

end VarianceSumAndTelescope

end Papers.arxiv_2110_14109
