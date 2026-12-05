module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William G. Faris, "The SIR model of an
   epidemic", arXiv:2104.12029, https://arxiv.org/abs/2104.12029. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12029.SIRModel
public import Papers.arxiv_2104_12029.FinalSize
public import Papers.arxiv_2104_12029.PeakInfection
public import Papers.arxiv_2104_12029.FastestIncrease
public import Papers.arxiv_2104_12029.SIModel
public import Papers.arxiv_2104_12029.ModifiedSIR

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Source Discrepancy Counterexamples and Intended-Domain Witnesses

This module provides compiling formal counterexamples for the three compiled-source discrepancies
documented in `Papers/arxiv_2104_12029/README.md` (`## Formalization Notes`), together with
concrete non-degenerate intended-domain witnesses verifying that the main theorem hypotheses of
William G. Faris, *"The SIR model of an epidemic"* (`arXiv:2104.12029v1`), are jointly inhabited.

## Main declarations

* `IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_of_le`: when `r₀ > 0`, `S₀ ∈ (0, 1)`,
  `I₀ = 1 - S₀`, and `r₀ * (S₀ - I₀) ≤ 1`, the rate of new infections `-dS/dτ = r₀ * S * I`
  decreases strictly on `[0, ∞)` (achieving its maximum at `τ = 0`) and never satisfies
  `r₀ * I τ = r₀ * S τ - 1` for `τ > 0`.
* `counterexample_prop3_max_rate_not_inflection`: concrete supercritical epidemic witness
  (`r₀ = 3 / 2`, `S₀ = 3 / 4`, `I₀ = 1 / 4`, where `r₀ * S₀ = 9 / 8 > 1`) demonstrating that
  without the threshold condition `1 < r₀ * (S₀ - I₀)`, Proposition 3 fails: `-dS/dτ` attains its
  global maximum at `τ = 0` rather than at a root of `r₀ * I = r₀ * S - 1`.
* `counterexample_eq15_positive_exponent`: proof that for every `r₀ > 0` and every `R ∈ (0, 1)`,
  the positive-exponent equation `1 - R = exp (r₀ * R)` printed in Section 5 has no solutions in
  `(0, 1)`, in contrast to `1 - R = exp (-r₀ * R)`.
* `not_isModifiedSIRSolutionOn_univ_of_two_lt` and `counterexample_modSIR_branch_flip`: proofs
  that for every `r₀ > 2` (and concretely at `r₀ = 3`, `τStar = 0`, `τ = 1`), the explicit
  Kermack–McKendrick `tanh`/`sech²` trajectory crosses `r₀ * R = 1` past the peak and enters the
  sign-flipped square-root branch `r₀ * R = 1 + √(2 * S - 1)` and `dS/dτ = +r₀ * √(2 * S - 1) * I`,
  so it does not solve the Section 8 square-root ODE system globally on `ℝ`.
* `joint_intended_domain_nonvacuity` and `subcritical_epidemic_witness`: concrete supercritical and
  subcritical SIR trajectories witnessing joint satisfiability of all main hypotheses.

## Source correspondence

* Section 5 (`sirmodel.tex`, line 216):
  `counterexample_eq15_positive_exponent`.
* Section 6, Proposition 3 (`sirmodel.tex`, lines 275–285):
  `IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_of_le` and
  `counterexample_prop3_max_rate_not_inflection`.
* Section 8 (`sirmodel.tex`, lines 351–382 and 409–417):
  `not_isModifiedSIRSolutionOn_univ_of_two_lt` and `counterexample_modSIR_branch_flip`.

## Formalization Notes

1. In Section 6, Proposition 3, the characterization of the maximum of `-dS/dτ` by
   `r₀ * I = r₀ * S - 1` omits the threshold hypothesis `r₀ * (S₀ - I₀) > 1` (mentioned
   informally in the preceding paragraph as `I₀ ≈ 0`, `S₀ ≈ 1`, `r₀ > 1`). When
   `r₀ * (S₀ - I₀) ≤ 1`, `-dS/dτ` is strictly decreasing on `[0, ∞)` and attains its maximum at
   `τ = 0` with `r₀ * I ≠ r₀ * S - 1` on `(0, ∞)` (and on `[0, ∞)` when `r₀ * (S₀ - I₀) < 1`).
2. In Section 5, the `S₀ ≈ 1` approximation to the final-size equation is printed as
   `1 - R_∞ ≈ e^{r₀ R_∞}` rather than `1 - R_∞ = e^{-r₀ R_∞}` (the negative-exponent form
   immediately used in the fixed-point iteration `g(R) = 1 - e^{-r₀ R}`).
3. In Section 8, the modified SIR system is stated for all `r₀ > 1`, but when `r₀ > 2` the
   explicit `tanh`/`sech²` trajectory satisfies `r₀ * R_∞ = 2 * (1 - 1 / r₀) > 1` and therefore
   crosses `S = 1 / 2` tangentially into the sign-flipped branch `r₀ * R = 1 + √(2 * S - 1)` and
   `dS/dτ = +r₀ * √(2 * S - 1) * I` for all `τ` past the turning point `r₀ * R τ = 1`.
-/

public section

namespace Papers.arxiv_2104_12029

open Filter Set Topology

/-! ### Counterexample and boundary behavior for Section 6, Proposition 3 -/

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `r₀ * (S₀ - I₀) ≤ 1`, every `τ > 0`
along a rescaled SIR solution satisfies `r₀ * (S τ - I τ) < 1`, so `r₀ * I τ ≠ r₀ * S τ - 1`. -/
theorem IsRescaledSIRSolution.mul_sub_lt_one_of_le {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hle : r₀ * (S₀ - I₀) ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) :
    r₀ * (S τ - I τ) < 1 := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hsum : S₀ + I₀ = 1 := by linarith
  rcases le_or_gt (S τ) (1 / (2 * r₀)) with hS_le | hS_gt
  · have hmul_le : r₀ * S τ ≤ 1 / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hS_le hr₀.le
      have h2 : r₀ * (1 / (2 * r₀)) = 1 / 2 := by field_simp [hr₀.ne']
      linarith
    have hI_pos : 0 < I τ := h.i_pos hI₀_pos hτ.le
    nlinarith
  · have hS_lt_s₀ : S τ < S₀ := by
      rw [← h.s_zero]
      exact h.strictAntiOn_s hr₀ hS₀.1 hI₀_pos le_rfl hτ.le hτ
    have hcurve_lt : inflectionCurve r₀ S₀ S₀ < inflectionCurve r₀ S₀ (S τ) :=
      strictAntiOn_inflectionCurve hr₀ hS₀.1 hS_gt (hS_gt.trans hS_lt_s₀) hS_lt_s₀
    rw [inflectionCurve_at_s₀ r₀ hS₀.1, ← hI₀, inflectionCurve_def,
      ← h.i_eq_of_s hr₀.ne' hS₀.1 hsum hτ.le] at hcurve_lt
    linarith

/-- When `r₀ > 0`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, and `r₀ * (S₀ - I₀) ≤ 1`, the rate of new
infections `-dS/dτ = r₀ * S * I` decreases strictly on `[0, ∞)`. -/
theorem IsRescaledSIRSolution.strictAntiOn_neg_deriv_s_of_le {r₀ S₀ I₀ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledSIRSolution r₀ S₀ I₀ S I R) (hr₀ : 0 < r₀)
    (hS₀ : S₀ ∈ Set.Ioo 0 1) (hI₀ : I₀ = 1 - S₀) (hle : r₀ * (S₀ - I₀) ≤ 1) :
    StrictAntiOn (fun τ ↦ r₀ * S τ * I τ) (Set.Ici 0) := by
  have hI₀_pos : 0 < I₀ := by linarith [hS₀.2]
  have hcont : ContinuousOn (fun τ ↦ r₀ * S τ * I τ) (Set.Ici 0) :=
    (continuousOn_const.mul h.continuousOn_s).mul h.continuousOn_i
  refine strictAntiOn_of_hasDerivWithinAt_neg
    (f' := fun τ ↦ r₀ * S τ * I τ * ((r₀ * S τ - 1) - r₀ * I τ))
    (convex_Ici 0) hcont (fun τ hτ ↦ ?_) (fun τ hτ ↦ ?_)
  · rw [interior_Ici] at hτ
    exact (h.hasDerivAt_neg_deriv_s hτ.le).hasDerivWithinAt
  · rw [interior_Ici] at hτ
    have hlt := h.mul_sub_lt_one_of_le hr₀ hS₀ hI₀ hle hτ
    exact mul_neg_of_pos_of_neg
      (mul_pos (mul_pos hr₀ (h.s_pos hS₀.1 hτ.le)) (h.i_pos hI₀_pos hτ.le)) (by linarith)

/-- Concrete counterexample to the unguarded statement of Section 6, Proposition 3: for
`r₀ = 3 / 2`, `S₀ = 3 / 4`, and `I₀ = 1 / 4`, all standing epidemic assumptions hold
(`r₀ > 1`, `S₀ ∈ (0, 1)`, `I₀ = 1 - S₀`, `r₀ * S₀ = 9 / 8 > 1`), yet `-dS/dτ = r₀ * S * I`
attains its global maximum on `[0, ∞)` at `τ = 0` (with value `9 / 32`), and
`r₀ * I τ ≠ r₀ * S τ - 1` for every `τ ≥ 0`. -/
theorem counterexample_prop3_max_rate_not_inflection :
    let r₀ : ℝ := 3 / 2
    let S₀ : ℝ := 3 / 4
    let I₀ : ℝ := 1 / 4
    1 < r₀ ∧ S₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ I₀ = 1 - S₀ ∧ 1 < r₀ * S₀ ∧
      IsRescaledSIRSolution r₀ S₀ I₀
        (sirRescaledS r₀ S₀) (sirRescaledI r₀ S₀) (sirRescaledR r₀ S₀) ∧
      IsMaxOn (fun τ ↦ r₀ * sirRescaledS r₀ S₀ τ * sirRescaledI r₀ S₀ τ) (Set.Ici 0) 0 ∧
      (3 / 2 : ℝ) * sirRescaledS r₀ S₀ 0 * sirRescaledI r₀ S₀ 0 = 9 / 32 ∧
      ∀ τ ≥ 0, r₀ * sirRescaledI r₀ S₀ τ ≠ r₀ * sirRescaledS r₀ S₀ τ - 1 := by
  dsimp only
  have hr₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hS₀ : (3 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀ : (1 / 4 : ℝ) = 1 - 3 / 4 := by norm_num
  have hle : (3 / 2 : ℝ) * (3 / 4 - 1 / 4) ≤ 1 := by norm_num
  have hsol : IsRescaledSIRSolution (3 / 2) (3 / 4) (1 / 4)
      (sirRescaledS (3 / 2) (3 / 4)) (sirRescaledI (3 / 2) (3 / 4))
      (sirRescaledR (3 / 2) (3 / 4)) :=
    isRescaledSIRSolution_sirRescaled hr₀ hS₀ hI₀
  have hanti := hsol.strictAntiOn_neg_deriv_s_of_le hr₀ hS₀ hI₀ hle
  refine ⟨by norm_num, hS₀, hI₀, by norm_num, hsol, ?_, ?_, ?_⟩
  · intro τ (hτ : 0 ≤ τ)
    exact hanti.antitoneOn le_rfl hτ hτ
  · rw [hsol.s_zero, hsol.i_zero]
    norm_num
  · intro τ hτ heq
    rcases eq_or_lt_of_le hτ with rfl | hτ_pos
    · rw [hsol.s_zero, hsol.i_zero] at heq
      norm_num at heq
    · have hlt := hsol.mul_sub_lt_one_of_le hr₀ hS₀ hI₀ hle hτ_pos
      linarith

/-! ### Counterexample for Section 5, Equation (15) exponent sign -/

/-- For every `r₀ > 0` and every `R ∈ (0, 1)`, the positive-exponent equation
`1 - R = exp (r₀ * R)` has no solutions (`1 - R < 1 < exp (r₀ * R)`), whereas the
negative-exponent equation `1 - R = exp (-r₀ * R)` has the unique root `limitFinalRemoved r₀`
when `r₀ > 1`. -/
theorem counterexample_eq15_positive_exponent {r₀ : ℝ} (hr₀ : 0 < r₀) :
    (∀ R ∈ Set.Ioo (0 : ℝ) 1, 1 - R < Real.exp (r₀ * R) ∧ 1 - R ≠ Real.exp (r₀ * R)) ∧
      (1 < r₀ →
        limitFinalRemoved r₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
          1 - limitFinalRemoved r₀ = Real.exp (-r₀ * limitFinalRemoved r₀)) := by
  refine ⟨fun R hR ↦ ?_,
    fun hr₀_gt ↦ ⟨limitFinalRemoved_mem_Ioo hr₀_gt, limitFinalRemoved_eq hr₀_gt⟩⟩
  have hlt1 : 1 - R < 1 := by linarith [hR.1]
  have hgt1 : 1 < Real.exp (r₀ * R) := Real.one_lt_exp_iff.mpr (mul_pos hr₀ hR.1)
  exact ⟨hlt1.trans hgt1, (hlt1.trans hgt1).ne⟩

/-! ### Counterexample for Section 8 modified SIR branch flip when `r₀ > 2` -/

/-- Past the turning point `r₀ * modSIRRemoved r₀ τStar τ > 1`, the explicit Kermack–McKendrick
trajectory satisfies the sign-flipped relation `r₀ * R = 1 + √(2 * S - 1)` (contradicting
`r₀ * R = 1 - √(2 * S - 1)`) and the sign-flipped differential equation
`dS/dτ = +r₀ * √(2 * S - 1) * I`, so it does not solve the Section 8 square-root ODE system
globally on `ℝ`. -/
theorem modSIR_branch_flip_of_gt_one {r₀ τStar τ : ℝ} (hr₀ : 1 < r₀)
    (hgt : 1 < r₀ * modSIRRemoved r₀ τStar τ) :
    r₀ * modSIRRemoved r₀ τStar τ =
        1 + Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) ∧
      r₀ * modSIRRemoved r₀ τStar τ ≠
        1 - Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) ∧
      HasDerivAt (modSIRSusceptible r₀ τStar)
        (r₀ * Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) *
          modSIRInfected r₀ τStar τ) τ ∧
      ¬ IsModifiedSIRSolutionOn r₀ (modSIRSusceptible r₀ τStar)
          (modSIRInfected r₀ τStar) (modSIRRemoved r₀ τStar) Set.univ := by
  have hr₀_pos : 0 < r₀ := zero_lt_one.trans hr₀
  have hsqrt : Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) =
      r₀ * modSIRRemoved r₀ τStar τ - 1 := by
    rw [modSIRSusceptible_def]
    have hsq : 2 * (1 - r₀ * modSIRRemoved r₀ τStar τ +
        (1 / 2) * r₀ ^ 2 * (modSIRRemoved r₀ τStar τ) ^ 2) - 1 =
        (r₀ * modSIRRemoved r₀ τStar τ - 1) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by linarith)]
  have hsqrt_pos : 0 < Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) := by linarith
  have hderiv_pos_branch : HasDerivAt (modSIRSusceptible r₀ τStar)
      (r₀ * Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) *
        modSIRInfected r₀ τStar τ) τ := by
    refine (hasDerivAt_modSIRSusceptible_poly hr₀ τStar τ).congr_deriv ?_
    rw [hsqrt]
    ring
  refine ⟨by linarith, by linarith, hderiv_pos_branch, fun hsol ↦ ?_⟩
  have hderiv_neg_branch := (hsol τ trivial).2.2.1
  have heq := hderiv_pos_branch.unique hderiv_neg_branch
  have hI_pos : 0 < modSIRInfected r₀ τStar τ := by
    rw [modSIRInfected_def]
    have hsub : 0 < 1 - 1 / r₀ := sub_pos.mpr ((div_lt_one hr₀_pos).mpr hr₀)
    have hcosh : 0 < Real.cosh ((1 / 2) * (r₀ - 1) * (τ - τStar)) := Real.cosh_pos _
    positivity
  have hprod_pos :
      0 < r₀ * Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) *
        modSIRInfected r₀ τStar τ :=
    mul_pos (mul_pos hr₀_pos hsqrt_pos) hI_pos
  linarith

/-- For every `r₀ > 2` and every peak time `τStar : ℝ`, the explicit Kermack–McKendrick
`tanh`/`sech²` trajectory fails to satisfy the Section 8 square-root ODE system globally on `ℝ`,
because `r₀ * R τ → 2 * (1 - 1 / r₀) > 1` as `τ → +∞`. -/
theorem not_isModifiedSIRSolutionOn_univ_of_two_lt {r₀ : ℝ} (hr₀ : 2 < r₀) (τStar : ℝ) :
    ¬ IsModifiedSIRSolutionOn r₀ (modSIRSusceptible r₀ τStar)
        (modSIRInfected r₀ τStar) (modSIRRemoved r₀ τStar) Set.univ := by
  have hr₀_gt1 : 1 < r₀ := by linarith
  have hlim : Tendsto (fun τ ↦ r₀ * modSIRRemoved r₀ τStar τ) atTop
      (𝓝 (r₀ * modSIRLimitRemoved r₀)) :=
    (tendsto_modSIRRemoved_atTop hr₀_gt1 τStar).const_mul r₀
  have hlim_gt : 1 < r₀ * modSIRLimitRemoved r₀ := by
    rw [modSIRLimitRemoved_def]
    have hr₀_pos : 0 < r₀ := by linarith
    have hmul : r₀ * ((2 / r₀) * (1 - 1 / r₀)) = 2 - 2 / r₀ := by
      field_simp
    rw [hmul]
    have hdiv : 2 / r₀ < 1 := (div_lt_one hr₀_pos).mpr hr₀
    linarith
  have hev : ∀ᶠ τ in atTop, 1 < r₀ * modSIRRemoved r₀ τStar τ := hlim (Ioi_mem_nhds hlim_gt)
  obtain ⟨τ, hτ⟩ := hev.exists
  exact (modSIR_branch_flip_of_gt_one hr₀_gt1 hτ).2.2.2

/-- Concrete counterexample for the Section 8 modified SIR system when `r₀ > 2`: for `r₀ = 3` and
`τStar = 0`, at `τ = 1` we have `3 * R(1) > 1`, so
`3 * R(1) = 1 + √(2 * S(1) - 1) ≠ 1 - √(2 * S(1) - 1)`, `dS/dτ = +3 * √(2 * S(1) - 1) * I(1)`,
and the explicit `tanh`/`sech²` trajectory does not solve the Section 8 square-root ODE system on
`Set.univ`. -/
theorem counterexample_modSIR_branch_flip :
    let r₀ : ℝ := 3
    let τStar : ℝ := 0
    let τ : ℝ := 1
    1 < r₀ ∧
      1 < r₀ * modSIRRemoved r₀ τStar τ ∧
      r₀ * modSIRRemoved r₀ τStar τ =
        1 + Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) ∧
      r₀ * modSIRRemoved r₀ τStar τ ≠
        1 - Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) ∧
      HasDerivAt (modSIRSusceptible r₀ τStar)
        (r₀ * Real.sqrt (2 * modSIRSusceptible r₀ τStar τ - 1) *
          modSIRInfected r₀ τStar τ) τ ∧
      ¬ IsModifiedSIRSolutionOn r₀ (modSIRSusceptible r₀ τStar)
          (modSIRInfected r₀ τStar) (modSIRRemoved r₀ τStar) Set.univ := by
  dsimp only
  have htanh : (1 / 2 : ℝ) < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hexp_gt : (2 : ℝ) < Real.exp 1 := by
      have h := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    have hmul_inv : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hden_pos : 0 < (Real.exp 1 + Real.exp (-1)) / 2 := by positivity
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    nlinarith
  have hgt : 1 < (3 : ℝ) * modSIRRemoved 3 0 1 := by
    rw [modSIRRemoved_def]
    have harg : (1 / 2 : ℝ) * (3 - 1) * (1 - 0) = 1 := by norm_num
    rw [harg]
    linarith
  have hflip := modSIR_branch_flip_of_gt_one (by norm_num : (1 : ℝ) < 3) hgt
  exact ⟨by norm_num, hgt, hflip⟩

/-! ### Joint intended-domain non-vacuity and regime witnesses -/

/-- Concrete supercritical physical-time epidemic (`b = 3 / 5`, `a = 1 / 5`, `r₀ = 3`,
`S₀ = 99 / 100`, `I₀ = 1 / 100`) simultaneously satisfying the ODE system, supercritical peak
condition `1 < r₀ * S₀`, inflection condition `1 < r₀ * (S₀ - I₀)`, existence and uniqueness of
both the inflection time `t_inf` and peak time `tStar` with `0 < t_inf < tStar`, universal peak
removal bound `R* < 1 / exp 1`, and asymptotic convergence to `(S_∞, 0, R_∞)`. -/
theorem joint_intended_domain_nonvacuity :
    let b : ℝ := 3 / 5
    let a : ℝ := 1 / 5
    let S₀ : ℝ := 99 / 100
    let I₀ : ℝ := 1 / 100
    IsSIRSolution b a S₀ I₀ (sirS b a S₀) (sirI b a S₀) (sirR b a S₀) ∧
      (∃! tStar ∈ Set.Ioi (0 : ℝ), (b / a) * sirS b a S₀ tStar = 1) ∧
      (∃! t_inf ∈ Set.Ioi (0 : ℝ), (b / a) * sirI b a S₀ t_inf = (b / a) * sirS b a S₀ t_inf - 1) ∧
      peakRemoved (b / a) S₀ < 1 / Real.exp 1 ∧
      Tendsto (sirR b a S₀) atTop (𝓝 (finalRemoved (b / a) S₀)) := by
  dsimp only
  have hb : (0 : ℝ) < 3 / 5 := by norm_num
  have ha : (0 : ℝ) < 1 / 5 := by norm_num
  have hS₀ : (99 / 100 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀ : (1 / 100 : ℝ) = 1 - 99 / 100 := by norm_num
  have hsol := isSIRSolution_sir hb ha hS₀ hI₀
  refine ⟨hsol,
    hsol.existsUnique_peakTime hb ha hS₀ hI₀ (by norm_num),
    hsol.existsUnique_inflectionTime hb ha hS₀ hI₀ (by norm_num),
    peakRemoved_lt_inv_exp (by norm_num) hS₀,
    hsol.tendsto_r_atTop hb ha hS₀ hI₀⟩

/-- Concrete subcritical trajectory witness (`r₀ = 1 / 2`, `S₀ = 4 / 5`, `I₀ = 1 / 5`, where
`r₀ * S₀ = 2 / 5 ≤ 1`) demonstrating strict monotone decay of `I` from `τ = 0` and nontrivial
final removed proportion `finalRemoved (1 / 2) (4 / 5) ∈ (0, 1)`. -/
theorem subcritical_epidemic_witness :
    let r₀ : ℝ := 1 / 2
    let S₀ : ℝ := 4 / 5
    let I₀ : ℝ := 1 / 5
    IsRescaledSIRSolution r₀ S₀ I₀
      (sirRescaledS r₀ S₀) (sirRescaledI r₀ S₀) (sirRescaledR r₀ S₀) ∧
      StrictAntiOn (sirRescaledI r₀ S₀) (Set.Ici 0) ∧
      finalRemoved r₀ S₀ ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only
  have hr₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hS₀ : (4 / 5 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hI₀ : (1 / 5 : ℝ) = 1 - 4 / 5 := by norm_num
  have hsol := isRescaledSIRSolution_sirRescaled hr₀ hS₀ hI₀
  exact ⟨hsol, hsol.strictAntiOn_i_of_le hr₀ hS₀.1 (by norm_num) (by norm_num),
    finalRemoved_mem_Ioo hr₀ hS₀⟩

end Papers.arxiv_2104_12029
