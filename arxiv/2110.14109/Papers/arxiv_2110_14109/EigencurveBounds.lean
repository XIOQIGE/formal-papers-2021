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

public import Papers.arxiv_2110_14109.CalculusAndSumBounds
public import Papers.arxiv_2110_14109.StochasticDecomposition

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eigencurve Variance and Bias Bounds
(`lem:dec`, `eq:ti`, `lem:done_var`, `lem:bound_bias`, `lem:inv_p`)

This module proves the per-eigenvalue variance contraction bounds and combines them with the
stochastic quadratic decomposition to establish the main finite-horizon Eigencurve convergence
bounds. All declarations reside in `namespace Papers.arxiv_2110_14109` and require only standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `eigencurveVarTerm`, `eigencurveVarTerm_def`, `eigencurveVarTerm_zero`, `eigencurveVarTerm_succ`,
  `eigencurveVarTerm_nonneg`: variance contraction sum `v_{t, j}` and its recurrence.
* `eigencurveVarTerm_le_max`: monotone-schedule variance contraction inequality (`lem:dec`,
  `eq:var_trans`).
* `two_mul_exp_two_le_fifteen`, `eigencurveVarTerm_bp_le`: breakpoint variance bound (`eq:ti`).
* `expected_quadraticError_eigencurve_exp_le`: exponential-bias quadratic error bound
  (`lem:done_var`).
* `expected_quadraticError_eigencurve_le`: polynomial-bias quadratic error bound
  (`lem:bound_bias`).
* `eigencurve_excessRisk_integrable`, `expectedExcessRisk_eigencurve_le`: integrability and
  expected excess risk bound (`lem:inv_p`, `eq:var1`).

## Source correspondence

* Section 3.1 (`main.tex:578-594`): `lem:inv_p` (`eq:var1`).
* Appendix E (`main.tex:2619-2907`): `lem:dec` (`eq:var_trans`), `eq:ti`.
* Appendix E (`main.tex:2908-2964`, `2996-3116`): `lem:done_var`, `lem:bound_bias`, proof of
  `lem:inv_p`.

## Formalization Notes

* In `main.tex:2621` (`lem:dec`), the bound `v_{t', j} ≤ max(v_{t, j}, η_t / λ_j)` is stated for
  `1 ≤ t ≤ t'`, whereas it holds for all `0 ≤ t ≤ t'` whenever `0 ≤ η_k` and `η_k λ_j ≤ 1`.
* In `main.tex:3028` (`eq:exp` in `lem:bound_bias`), `(α_1 / α_{ĩ+1})^2` is a misprint for
  `(α_0 / α_{ĩ+1})^2 = L^2 η_{t_{ĩ+1}}^2`, and `0 < bp 1` (`0 < Δ_1`) is required by
  `eq:delta_and_t` for the `1 / Δ_1^2` bound.
-/

public section

namespace Papers.arxiv_2110_14109

open scoped Matrix InnerProductSpace

/-! ### Variance contraction term and monotone recurrence (`lem:dec`) -/

section VarianceRecurrence

/-- Variance contraction sum `v_{t, j} = ∑_{k=0}^{t-1} η_k^2 ∏_{i=k+1}^{t-1} (1 - η_i λ)^2`
(equal to `0` at `t = 0`). -/
noncomputable def eigencurveVarTerm (η : ℕ → ℝ) (lam : ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ Finset.range t, η k ^ 2 * (∏ i ∈ Finset.Ico (k + 1) t, (1 - η i * lam)) ^ 2

theorem eigencurveVarTerm_def (η : ℕ → ℝ) (lam : ℝ) (t : ℕ) :
    eigencurveVarTerm η lam t =
      ∑ k ∈ Finset.range t, η k ^ 2 * (∏ i ∈ Finset.Ico (k + 1) t, (1 - η i * lam)) ^ 2 := by
  rfl

@[simp]
theorem eigencurveVarTerm_zero (η : ℕ → ℝ) (lam : ℝ) :
    eigencurveVarTerm η lam 0 = 0 := by
  simp [eigencurveVarTerm_def]

theorem eigencurveVarTerm_succ (η : ℕ → ℝ) (lam : ℝ) (t : ℕ) :
    eigencurveVarTerm η lam (t + 1) =
      η t ^ 2 + (1 - η t * lam) ^ 2 * eigencurveVarTerm η lam t := by
  rw [eigencurveVarTerm_def, eigencurveVarTerm_def, Finset.sum_range_succ, Finset.mul_sum]
  have htop : η t ^ 2 * (∏ i ∈ Finset.Ico (t + 1) (t + 1), (1 - η i * lam)) ^ 2 = η t ^ 2 := by
    simp
  have hsum : ∑ k ∈ Finset.range t,
      η k ^ 2 * (∏ i ∈ Finset.Ico (k + 1) (t + 1), (1 - η i * lam)) ^ 2 =
      ∑ k ∈ Finset.range t, (1 - η t * lam) ^ 2 *
        (η k ^ 2 * (∏ i ∈ Finset.Ico (k + 1) t, (1 - η i * lam)) ^ 2) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hlt : k < t := Finset.mem_range.mp hk
    rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt hlt)]
    ring
  rw [htop, hsum, add_comm]

theorem eigencurveVarTerm_nonneg (η : ℕ → ℝ) (lam : ℝ) (t : ℕ) :
    0 ≤ eigencurveVarTerm η lam t := by
  rw [eigencurveVarTerm_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

private lemma eigencurveVarTerm_succ_le_max {η : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    {s : ℕ} (hη_nonneg : 0 ≤ η s) (hη_upper : η s * lam ≤ 1) :
    eigencurveVarTerm η lam (s + 1) ≤ max (eigencurveVarTerm η lam s) (η s / lam) := by
  rw [eigencurveVarTerm_succ]
  set v := eigencurveVarTerm η lam s
  set x := η s * lam
  set M := max v (η s / lam)
  have hv_nonneg : 0 ≤ v := eigencurveVarTerm_nonneg η lam s
  have hx_nonneg : 0 ≤ x := mul_nonneg hη_nonneg hlam.le
  have h1x_nonneg : 0 ≤ 1 - x := sub_nonneg.mpr hη_upper
  have hsq_le : (1 - x) ^ 2 ≤ 1 - x := by
    nlinarith
  have hv_le : (1 - x) ^ 2 * v ≤ (1 - x) * v :=
    mul_le_mul_of_nonneg_right hsq_le hv_nonneg
  have hid : η s ^ 2 + (1 - x) * v = (1 - x) * v + x * (η s / lam) := by
    simp only [x]
    field_simp [hlam.ne']
    ring
  have hvM : v ≤ M := le_max_left _ _
  have hηM : η s / lam ≤ M := le_max_right _ _
  have hcomb : (1 - x) * v + x * (η s / lam) ≤ (1 - x) * M + x * M :=
    add_le_add (mul_le_mul_of_nonneg_left hvM h1x_nonneg)
      (mul_le_mul_of_nonneg_left hηM hx_nonneg)
  have hM : (1 - x) * M + x * M = M := by ring
  linarith

/-- Variance contraction recurrence bound `eq:var_trans` (`lem:dec`): for `0 < lam`,
antitone nonnegative `η` satisfying `η k * lam ≤ 1`, and `t ≤ t'`,
`eigencurveVarTerm η lam t' ≤ max (eigencurveVarTerm η lam t) (η t / lam)`. -/
theorem eigencurveVarTerm_le_max {η : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hη_anti : Antitone η) (hη_nonneg : ∀ k, 0 ≤ η k) (hη_upper : ∀ k, η k * lam ≤ 1)
    {t t' : ℕ} (ht : t ≤ t') :
    eigencurveVarTerm η lam t' ≤ max (eigencurveVarTerm η lam t) (η t / lam) := by
  induction t', ht using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ s hts ih =>
    have hstep := eigencurveVarTerm_succ_le_max hlam (hη_nonneg s) (hη_upper s)
    refine hstep.trans (max_le ih ?_)
    have hη_le : η s / lam ≤ η t / lam := div_le_div_of_nonneg_right (hη_anti hts) hlam.le
    exact hη_le.trans (le_max_right _ _)

end VarianceRecurrence

/-! ### Breakpoint variance bound (`eq:ti`) -/

section BreakpointVarianceBound

/-- Numerical bound `2 * exp 2 ≤ 15` used in `eq:ti`. -/
theorem two_mul_exp_two_le_fifteen : 2 * Real.exp 2 ≤ 15 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  rw [h2]
  nlinarith

private lemma sum_range_bp_eq {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp)
    (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range (bp m), f k =
      ∑ i ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i), f k := by
  induction m with
  | zero => simp [hbp0]
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hmem : m + 1 ∉ Finset.Icc 1 m := by
      simp
    have hsplit : Finset.Ico 0 (bp (m + 1)) =
        Finset.Ico 0 (bp m) ∪ Finset.Ico (bp m) (bp (m + 1)) := by
      refine (Finset.Ico_union_Ico_eq_Ico ?_ (hmono (Nat.le_succ m))).symm
      simp
    have hdisj : Disjoint (Finset.Ico 0 (bp m)) (Finset.Ico (bp m) (bp (m + 1))) :=
      Finset.Ico_disjoint_Ico_consecutive _ _ _
    rw [hIcc, Finset.sum_insert hmem, Nat.add_sub_cancel, ← ih, ← Nat.Ico_zero_eq_range,
      ← Nat.Ico_zero_eq_range, hsplit, Finset.sum_union hdisj, add_comm]

private lemma prod_Ico_shift_eq_Icc (a b : ℕ) (g : ℕ → ℝ) :
    ∏ j ∈ Finset.Ico a b, g (j + 1) = ∏ m ∈ Finset.Icc (a + 1) b, g m := by
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ h
    omega
  · intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨m - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j _
    rfl

private lemma eigencurveVarTerm_bp_inner_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hmono : Monotone bp) {I_max i_tilde : ℕ} (hi : i_tilde < I_max)
    {lam : ℝ} (hlam_lo : μ * (2 : ℝ) ^ i_tilde ≤ lam)
    {i k : ℕ} (hi_lo : 1 ≤ i) (hi_hi : i ≤ i_tilde + 1)
    (hk_lo : bp (i - 1) ≤ k) (hk_hi : k < bp i) :
    eigencurveSchedule L μ bp I_max k ^ 2 *
        Real.exp (-2 * lam *
          ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), eigencurveSchedule L μ bp I_max t) ≤
      (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
        (eigencurveAlpha L μ bp (j - 1) / eigencurveAlpha L μ bp j) ^
          (2 ^ (i_tilde + 2 - j))) *
        (eigencurveAlpha L μ bp i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) *
        (eigencurveAlpha L μ bp (i - 1) +
          (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)) ^
            (2 ^ (i_tilde + 2 - i) - 2) := by
  let α := eigencurveAlpha L μ bp
  let η := eigencurveSchedule L μ bp I_max
  let X : ℝ := α (i - 1) + (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)
  have hα_pos : ∀ m, 0 < α m := fun m ↦ eigencurveAlpha_pos hL hμ.le bp m
  have hX_pos : 0 < X := by
    have hαi := hα_pos (i - 1)
    positivity
  have hi_succ : i - 1 + 1 = i := Nat.sub_add_cancel hi_lo
  have hηk : η k = 1 / X := by
    simpa [η, X, α, hi_succ] using
      eigencurveSchedule_eq_of_Ico (L := L) (μ := μ) hmono (by omega : i - 1 < I_max)
        hk_lo (by rwa [hi_succ])
  have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t :=
    Finset.sum_nonneg fun t _ ↦ (eigencurveSchedule_pos hL hμ.le bp I_max t).le
  have hlam_step :
      -2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t ≤
        -2 * (μ * (2 : ℝ) ^ i_tilde) * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t := by
    nlinarith
  have hge := sum_eigencurveSchedule_ge (L := L) (μ := μ) hL hμ hmono
    (by omega : i - 1 ≤ i_tilde) hi hk_lo (by rw [hi_succ]; exact hk_hi.le)
  rw [hi_succ] at hge
  have hexp_arg_le :
      -2 * (μ * (2 : ℝ) ^ i_tilde) * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t ≤
        (∑ j ∈ Finset.Ico i (i_tilde + 1),
          ((2 ^ (i_tilde + 1 - j) : ℕ) : ℝ) * Real.log (α j / α (j + 1))) +
        ((2 ^ (i_tilde + 2 - i) : ℕ) : ℝ) * Real.log (X / α i) := by
    have hmul_le : -2 * (μ * (2 : ℝ) ^ i_tilde) * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t ≤
        -2 * (μ * (2 : ℝ) ^ i_tilde) *
          ((∑ j ∈ Finset.Ico i (i_tilde + 1),
            (1 / ((2 : ℝ) ^ j * μ)) * Real.log (α (j + 1) / α j)) +
          (1 / ((2 : ℝ) ^ (i - 1) * μ)) * Real.log (α i / X)) :=
      mul_le_mul_of_nonpos_left hge (by
        have hpos : 0 ≤ 2 * (μ * (2 : ℝ) ^ i_tilde) := by positivity
        linarith)
    refine hmul_le.trans_eq ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj_le : j ≤ i_tilde := Nat.lt_succ_iff.mp hj.2
      have hpow_div : 2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ j * μ)) =
          ((2 ^ (i_tilde + 1 - j) : ℕ) : ℝ) := by
        have hsplit : i_tilde + 1 = (i_tilde + 1 - j) + j := (Nat.sub_add_cancel (by omega)).symm
        have hpow : (2 : ℝ) * (2 : ℝ) ^ i_tilde = (2 : ℝ) ^ (i_tilde + 1 - j) * (2 : ℝ) ^ j := by
          rw [← pow_succ']
          conv_lhs => rw [hsplit]
          rw [pow_add]
        push_cast
        calc 2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ j * μ))
            = μ * ((2 : ℝ) * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ j * μ)) := by ring
          _ = μ * ((2 : ℝ) ^ (i_tilde + 1 - j) * (2 : ℝ) ^ j) *
                (1 / ((2 : ℝ) ^ j * μ)) := by rw [hpow]
          _ = (2 : ℝ) ^ (i_tilde + 1 - j) := by field_simp [hμ.ne']
      have hlog_inv : -Real.log (α (j + 1) / α j) = Real.log (α j / α (j + 1)) := by
        rw [← Real.log_inv, inv_div]
      calc -2 * (μ * (2 : ℝ) ^ i_tilde) *
              ((1 / ((2 : ℝ) ^ j * μ)) * Real.log (α (j + 1) / α j))
          = (2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ j * μ))) *
              (-Real.log (α (j + 1) / α j)) := by ring
        _ = ((2 ^ (i_tilde + 1 - j) : ℕ) : ℝ) * Real.log (α j / α (j + 1)) := by
            rw [hpow_div, hlog_inv]
    · have hpow_div : 2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ (i - 1) * μ)) =
          ((2 ^ (i_tilde + 2 - i) : ℕ) : ℝ) := by
        have hsplit : i_tilde + 1 = (i_tilde + 2 - i) + (i - 1) := by omega
        have hpow : (2 : ℝ) * (2 : ℝ) ^ i_tilde =
            (2 : ℝ) ^ (i_tilde + 2 - i) * (2 : ℝ) ^ (i - 1) := by
          rw [← pow_succ']
          conv_lhs => rw [hsplit]
          rw [pow_add]
        push_cast
        calc 2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ (i - 1) * μ))
            = μ * ((2 : ℝ) * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ (i - 1) * μ)) := by ring
          _ = μ * ((2 : ℝ) ^ (i_tilde + 2 - i) * (2 : ℝ) ^ (i - 1)) *
                (1 / ((2 : ℝ) ^ (i - 1) * μ)) := by rw [hpow]
          _ = (2 : ℝ) ^ (i_tilde + 2 - i) := by field_simp [hμ.ne']
      have hlog_inv : -Real.log (α i / X) = Real.log (X / α i) := by
        rw [← Real.log_inv, inv_div]
      calc -2 * (μ * (2 : ℝ) ^ i_tilde) * ((1 / ((2 : ℝ) ^ (i - 1) * μ)) * Real.log (α i / X))
          = (2 * (μ * (2 : ℝ) ^ i_tilde) * (1 / ((2 : ℝ) ^ (i - 1) * μ))) *
              (-Real.log (α i / X)) := by ring
        _ = ((2 ^ (i_tilde + 2 - i) : ℕ) : ℝ) * Real.log (X / α i) := by
            rw [hpow_div, hlog_inv]
  have hexp_eq :
      Real.exp ((∑ j ∈ Finset.Ico i (i_tilde + 1),
          ((2 ^ (i_tilde + 1 - j) : ℕ) : ℝ) * Real.log (α j / α (j + 1))) +
          ((2 ^ (i_tilde + 2 - i) : ℕ) : ℝ) * Real.log (X / α i)) =
        (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (α (j - 1) / α j) ^ (2 ^ (i_tilde + 2 - j))) *
          (X / α i) ^ (2 ^ (i_tilde + 2 - i)) := by
    rw [Real.exp_add, Real.exp_sum, Real.exp_nat_mul,
      Real.exp_log (div_pos hX_pos (hα_pos i))]
    congr 1
    calc ∏ j ∈ Finset.Ico i (i_tilde + 1),
          Real.exp (((2 ^ (i_tilde + 1 - j) : ℕ) : ℝ) * Real.log (α j / α (j + 1)))
        = ∏ j ∈ Finset.Ico i (i_tilde + 1),
            (α j / α (j + 1)) ^ (2 ^ (i_tilde + 1 - j)) := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [Real.exp_nat_mul, Real.exp_log (div_pos (hα_pos j) (hα_pos (j + 1)))]
      _ = ∏ m ∈ Finset.Icc (i + 1) (i_tilde + 1),
            (α (m - 1) / α m) ^ (2 ^ (i_tilde + 2 - m)) := by
          have h := prod_Ico_shift_eq_Icc i (i_tilde + 1)
            (fun m ↦ (α (m - 1) / α m) ^ (2 ^ (i_tilde + 2 - m)))
          simpa [Nat.add_sub_cancel] using h
  have hexp_le :
      Real.exp (-2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t) ≤
        (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
          (α (j - 1) / α j) ^ (2 ^ (i_tilde + 2 - j))) *
          (X / α i) ^ (2 ^ (i_tilde + 2 - i)) :=
    (Real.exp_le_exp.mpr (hlam_step.trans hexp_arg_le)).trans_eq hexp_eq
  have hmul := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg (η k))
  refine hmul.trans_eq ?_
  rw [hηk]
  set p := 2 ^ (i_tilde + 2 - i)
  have hp2 : 2 ≤ p := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (i_tilde + 2 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp_eq : p = (p - 2) + 2 := (Nat.sub_add_cancel hp2).symm
  have hXpow : X ^ p = X ^ (p - 2) * X ^ 2 := by
    rw [← pow_add, ← hp_eq]
  rw [div_pow, div_pow, hXpow, one_pow, inv_eq_one_div, div_pow, one_pow]
  dsimp only [α, X]
  have hαi_ne : eigencurveAlpha L μ bp i ≠ 0 := (hα_pos i).ne'
  have hX_ne : eigencurveAlpha L μ bp (i - 1) +
      (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ) ≠ 0 := hX_pos.ne'
  field_simp [hαi_ne, hX_ne]

/-- Breakpoint variance contraction bound `eq:ti`: for `λ` in bin `i_tilde < I_max` (`λ ≤ L`),
`eigencurveVarTerm η λ (bp (i_tilde + 1)) ≤ 15 * (η (bp (i_tilde + 1)) / λ)`. -/
theorem eigencurveVarTerm_bp_le {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {bp : ℕ → ℕ} (hbp0 : bp 0 = 0) (hmono : Monotone bp) {I_max i_tilde : ℕ}
    (hi : i_tilde < I_max) {lam : ℝ} (hbin : eigencurveBin μ I_max i_tilde lam)
    (hlamL : lam ≤ L) :
    eigencurveVarTerm (eigencurveSchedule L μ bp I_max) lam (bp (i_tilde + 1)) ≤
      15 * (eigencurveSchedule L μ bp I_max (bp (i_tilde + 1)) / lam) := by
  let η := eigencurveSchedule L μ bp I_max
  let α := eigencurveAlpha L μ bp
  obtain ⟨hlam_lo, hlam_hi⟩ := eigencurveBin_bounds hbin
  have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hlam_lo
  have hη_max : ∀ t, η t ≤ 1 / L := fun t ↦
    eigencurveSchedule_le_inv_max hL hμ.le hbp0 hmono I_max t
  have hstep1 :
      eigencurveVarTerm η lam (bp (i_tilde + 1)) ≤
        Real.exp 2 * ∑ k ∈ Finset.range (bp (i_tilde + 1)),
          η k ^ 2 * Real.exp (-2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t) := by
    rw [eigencurveVarTerm_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_lt : k < bp (i_tilde + 1) := Finset.mem_range.mp hk
    have hfac : ∀ i, 0 ≤ 1 - η i * lam ∧ 1 - η i * lam ≤ Real.exp (-(η i * lam)) := fun i ↦ by
      have hηi_nonneg : 0 ≤ η i := (eigencurveSchedule_pos hL hμ.le bp I_max i).le
      have hmul_le : η i * lam ≤ 1 := by
        calc η i * lam ≤ (1 / L) * L := mul_le_mul (hη_max i) hlamL hlam_pos.le (by positivity)
          _ = 1 := one_div_mul_cancel hL.ne'
      exact ⟨sub_nonneg.mpr hmul_le,
        by simpa [sub_eq_neg_add] using Real.add_one_le_exp (-(η i * lam))⟩
    have hprod_le :
        ∏ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), (1 - η i * lam) ≤
          Real.exp (-lam * ∑ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), η i) := by
      refine (Finset.prod_le_prod₀ (fun i _ ↦ (hfac i).1) (fun i _ ↦ (hfac i).2)).trans_eq ?_
      rw [← Real.exp_sum]
      congr 1
      simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
      ring
    have hsq_le :
        (∏ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), (1 - η i * lam)) ^ 2 ≤
          Real.exp (-2 * lam * ∑ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), η i) := by
      have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), (1 - η i * lam) :=
        Finset.prod_nonneg fun i _ ↦ (hfac i).1
      refine (sq_le_sq' (le_trans (neg_nonpos.mpr (Real.exp_pos _).le) hprod_nonneg)
        hprod_le).trans_eq ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hsum_split :
        ∑ i ∈ Finset.Ico k (bp (i_tilde + 1)), η i =
          η k + ∑ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), η i :=
      Finset.sum_eq_sum_Ico_succ_bot hk_lt η
    have hexp_split :
        Real.exp (-2 * lam * ∑ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), η i) =
          Real.exp (2 * η k * lam) *
            Real.exp (-2 * lam * ∑ i ∈ Finset.Ico k (bp (i_tilde + 1)), η i) := by
      rw [← Real.exp_add, hsum_split]
      congr 1
      ring
    have hexp2 : Real.exp (2 * η k * lam) ≤ Real.exp 2 := by
      refine Real.exp_le_exp.mpr ?_
      have hηk_nonneg : 0 ≤ η k := (eigencurveSchedule_pos hL hμ.le bp I_max k).le
      have hmul_le : η k * lam ≤ 1 := by
        calc η k * lam ≤ (1 / L) * L := mul_le_mul (hη_max k) hlamL hlam_pos.le (by positivity)
          _ = 1 := one_div_mul_cancel hL.ne'
      linarith
    have hcomb :
        (∏ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), (1 - η i * lam)) ^ 2 ≤
          Real.exp 2 * Real.exp (-2 * lam * ∑ i ∈ Finset.Ico k (bp (i_tilde + 1)), η i) := by
      refine hsq_le.trans ?_
      rw [hexp_split]
      exact mul_le_mul_of_nonneg_right hexp2 (Real.exp_pos _).le
    calc η k ^ 2 * (∏ i ∈ Finset.Ico (k + 1) (bp (i_tilde + 1)), (1 - η i * lam)) ^ 2
        ≤ η k ^ 2 *
            (Real.exp 2 * Real.exp (-2 * lam * ∑ i ∈ Finset.Ico k (bp (i_tilde + 1)), η i)) :=
          mul_le_mul_of_nonneg_left hcomb (sq_nonneg _)
      _ = Real.exp 2 *
            (η k ^ 2 * Real.exp (-2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t)) := by
          ring
  have hstep2 :
      ∑ k ∈ Finset.range (bp (i_tilde + 1)),
          η k ^ 2 * Real.exp (-2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t) ≤
        2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) * (α (i_tilde + 1))⁻¹ := by
    rw [sum_range_bp_eq hbp0 hmono _ (i_tilde + 1)]
    have hterm_le :
        ∑ i ∈ Finset.Icc 1 (i_tilde + 1), ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
          η k ^ 2 * Real.exp (-2 * lam * ∑ t ∈ Finset.Ico k (bp (i_tilde + 1)), η t) ≤
        ∑ i ∈ Finset.Icc 1 (i_tilde + 1),
          (∏ j ∈ Finset.Icc (i + 1) (i_tilde + 1),
            (α (j - 1) / α j) ^ (2 ^ (i_tilde + 2 - j))) *
            (α i)⁻¹ ^ (2 ^ (i_tilde + 2 - i)) *
            ∑ k ∈ Finset.Ico (bp (i - 1)) (bp i),
              (α (i - 1) + (2 : ℝ) ^ (i - 1) * μ * ((k - bp (i - 1) : ℕ) : ℝ)) ^
                (2 ^ (i_tilde + 2 - i) - 2) := by
      refine Finset.sum_le_sum fun i hi_mem ↦ ?_
      rw [Finset.mem_Icc] at hi_mem
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      rw [Finset.mem_Ico] at hk_mem
      exact eigencurveVarTerm_bp_inner_le hL hμ hmono hi hlam_lo hi_mem.1 hi_mem.2
        hk_mem.1 hk_mem.2
    have haa := eigencurve_var_sum_le_diff_rpow (L := L) (μ := μ) hL hμ hmono i_tilde
    have htele := eigencurve_alpha_telescope_le i_tilde α
      (fun m _ ↦ eigencurveAlpha_pos hL hμ.le bp m)
    have htele_mul := mul_le_mul_of_nonneg_left htele
      (by positivity : 0 ≤ 2 * (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)))
    exact hterm_le.trans (haa.trans htele_mul)
  have hbound_exp :
      eigencurveVarTerm η lam (bp (i_tilde + 1)) ≤
        (2 * Real.exp 2) * ((1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) * (α (i_tilde + 1))⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos 2).le
    refine hstep1.trans (hmul.trans_eq ?_)
    ring
  have hinv_le : 1 / ((2 : ℝ) ^ (i_tilde + 1) * μ) ≤ 1 / lam := by
    refine one_div_le_one_div_of_le hlam_pos ?_
    linarith
  have hη_bp : η (bp (i_tilde + 1)) = (α (i_tilde + 1))⁻¹ := by
    dsimp only [η, α]
    rw [eigencurveSchedule_at_bp hbp0 hmono (Nat.succ_le_of_lt hi), one_div]
  have hfrac_le :
      (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) * (α (i_tilde + 1))⁻¹ ≤ η (bp (i_tilde + 1)) / lam := by
    have h1 := mul_le_mul_of_nonneg_right hinv_le
      (inv_nonneg.mpr (eigencurveAlpha_pos hL hμ.le bp (i_tilde + 1)).le)
    calc (1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) * (α (i_tilde + 1))⁻¹
        ≤ (1 / lam) * (eigencurveAlpha L μ bp (i_tilde + 1))⁻¹ := h1
      _ = η (bp (i_tilde + 1)) / lam := by rw [hη_bp, one_div, div_eq_mul_inv, mul_comm]
  have hη_bp_nonneg : 0 ≤ η (bp (i_tilde + 1)) / lam :=
    div_nonneg (eigencurveSchedule_pos hL hμ.le bp I_max _).le hlam_pos.le
  calc eigencurveVarTerm η lam (bp (i_tilde + 1))
      ≤ (2 * Real.exp 2) * ((1 / ((2 : ℝ) ^ (i_tilde + 1) * μ)) * (α (i_tilde + 1))⁻¹) :=
        hbound_exp
    _ ≤ (2 * Real.exp 2) * (η (bp (i_tilde + 1)) / lam) :=
        mul_le_mul_of_nonneg_left hfrac_le (by positivity)
    _ ≤ 15 * (η (bp (i_tilde + 1)) / lam) :=
        mul_le_mul_of_nonneg_right two_mul_exp_two_le_fifteen hη_bp_nonneg

end BreakpointVarianceBound

/-! ### Convergence bounds for Eigencurve (`lem:done_var`, `lem:bound_bias`, `lem:inv_p`) -/

section MainEigencurveBounds

private lemma eigencurve_varSum_bound {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {bp : ℕ → ℕ}
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) {T : ℕ}
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1) :
    ∑ j : Fin d, hH.1.eigenvalues j ^ 2 *
        eigencurveVarTerm (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) (hH.1.eigenvalues j) (T + 1) ≤
      15 * hessianMinEig hH.1 *
        ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          ((2 : ℝ) ^ (i_tilde + 1) *
            (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
            eigencurveAlpha (hessianMaxEig hH.1) (hessianMinEig hH.1) bp (i_tilde + 1) := by
  classical
  let μ := hessianMinEig hH.1
  let L := hessianMaxEig hH.1
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let η := eigencurveSchedule L μ bp I_max
  have hμ : 0 < μ := hessianMinEig_pos hH
  have hL : 0 < L := hessianMaxEig_pos hH
  have hη_anti : Antitone η := eigencurveSchedule_antitone hL hμ.le hbp0 hmono I_max
  have hη_pos : ∀ k, 0 < η k := fun k ↦ eigencurveSchedule_pos hL hμ.le bp I_max k
  have hη_max : ∀ k, η k ≤ 1 / L := fun k ↦
    eigencurveSchedule_le_inv_max hL hμ.le hbp0 hmono I_max k
  have hL_upper : L ≤ μ * (2 : ℝ) ^ I_max := by
    have hκ := condNum_le_two_pow_eigencurveIntervalCount (one_le_hessianCondNum hH)
    change hessianCondNum hH.1 ≤ (2 : ℝ) ^ I_max at hκ
    rw [hessianCondNum_def] at hκ
    exact (div_le_iff₀' hμ).mp hκ
  let S : ℕ → Finset (Fin d) := fun i_tilde ↦
    Finset.univ.filter (fun j : Fin d ↦ eigencurveBin μ I_max i_tilde (hH.1.eigenvalues j))
  have hdisj : (Finset.range I_max : Set ℕ).PairwiseDisjoint S := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    rw [Finset.mem_filter] at hj₁ hj₂
    exact eigencurveBin_disjoint hμ (Finset.mem_range.mp hi₁) (Finset.mem_range.mp hi₂)
      hne (hH.1.eigenvalues j) hj₁.2 hj₂.2
  have hunion : (Finset.range I_max).biUnion S = Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, S]
    obtain ⟨i_tilde, ⟨hi_lt, hbin⟩, _⟩ := exists_unique_eigencurveBin hμ
      (eigencurveIntervalCount_pos _) hL_upper
      (hessianMinEig_le_eigenvalues hH.1 j) (eigenvalues_le_hessianMaxEig hH.1 j)
    exact ⟨i_tilde, hi_lt, hbin⟩
  have hpart :
      ∑ j : Fin d, hH.1.eigenvalues j ^ 2 * eigencurveVarTerm η (hH.1.eigenvalues j) (T + 1) =
        ∑ i_tilde ∈ Finset.range I_max, ∑ j ∈ S i_tilde,
          hH.1.eigenvalues j ^ 2 * eigencurveVarTerm η (hH.1.eigenvalues j) (T + 1) := by
    rw [← Finset.sum_biUnion hdisj, hunion]
  rw [hpart, Finset.mul_sum]
  refine Finset.sum_le_sum fun i_tilde hi_mem ↦ ?_
  have hi_lt : i_tilde < I_max := Finset.mem_range.mp hi_mem
  have hbin_le : ∀ j ∈ S i_tilde,
      hH.1.eigenvalues j ^ 2 * eigencurveVarTerm η (hH.1.eigenvalues j) (T + 1) ≤
        15 * μ * ((2 : ℝ) ^ (i_tilde + 1) / eigencurveAlpha L μ bp (i_tilde + 1)) := by
    intro j hj_mem
    have hbin : eigencurveBin μ I_max i_tilde (hH.1.eigenvalues j) :=
      (Finset.mem_filter.mp hj_mem).2
    have hlam_pos : 0 < hH.1.eigenvalues j := hH.eigenvalues_pos j
    have hlam_L : hH.1.eigenvalues j ≤ L := eigenvalues_le_hessianMaxEig hH.1 j
    have hη_upper : ∀ k, η k * hH.1.eigenvalues j ≤ 1 := fun k ↦ by
      calc η k * hH.1.eigenvalues j ≤ (1 / L) * L :=
            mul_le_mul (hη_max k) hlam_L hlam_pos.le (by positivity)
        _ = 1 := one_div_mul_cancel hL.ne'
    have ht_le : bp (i_tilde + 1) ≤ T + 1 :=
      (hmono (Nat.succ_le_of_lt hi_lt)).trans hbpT
    have hdec := eigencurveVarTerm_le_max hlam_pos hη_anti (fun k ↦ (hη_pos k).le) hη_upper ht_le
    have hti := eigencurveVarTerm_bp_le hL hμ hbp0 hmono hi_lt hbin hlam_L
    have hratio_nonneg : 0 ≤ η (bp (i_tilde + 1)) / hH.1.eigenvalues j :=
      div_nonneg (hη_pos _).le hlam_pos.le
    have hvar_le :
        eigencurveVarTerm η (hH.1.eigenvalues j) (T + 1) ≤
          15 * (η (bp (i_tilde + 1)) / hH.1.eigenvalues j) :=
      hdec.trans (max_le hti (by linarith))
    have hmul := mul_le_mul_of_nonneg_left hvar_le (sq_nonneg (hH.1.eigenvalues j))
    have hbin_hi : hH.1.eigenvalues j ≤ μ * (2 : ℝ) ^ (i_tilde + 1) :=
      (eigencurveBin_bounds hbin).2
    have hη_bp : η (bp (i_tilde + 1)) = 1 / eigencurveAlpha L μ bp (i_tilde + 1) :=
      eigencurveSchedule_at_bp hbp0 hmono (Nat.succ_le_of_lt hi_lt)
    calc hH.1.eigenvalues j ^ 2 * eigencurveVarTerm η (hH.1.eigenvalues j) (T + 1)
        ≤ hH.1.eigenvalues j ^ 2 * (15 * (η (bp (i_tilde + 1)) / hH.1.eigenvalues j)) := hmul
      _ = 15 * hH.1.eigenvalues j * η (bp (i_tilde + 1)) := by
          field_simp [hlam_pos.ne']
      _ ≤ 15 * (μ * (2 : ℝ) ^ (i_tilde + 1)) * (1 / eigencurveAlpha L μ bp (i_tilde + 1)) := by
          rw [hη_bp]
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          exact one_div_nonneg.mpr (eigencurveAlpha_pos hL hμ.le bp _).le
      _ = 15 * μ * ((2 : ℝ) ^ (i_tilde + 1) / eigencurveAlpha L μ bp (i_tilde + 1)) := by ring
  have hsum_le := Finset.sum_le_sum hbin_le
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard : (S i_tilde).card = eigencurveBinCount μ hH.1.eigenvalues I_max i_tilde := by
    simp [S, eigencurveBinCount_def]
  refine hsum_le.trans_eq ?_
  rw [hcard]
  ring

/-- Finite-horizon quadratic error bound for Eigencurve with exponential bias decay
(`lem:done_var`). -/
theorem expected_quadraticError_eigencurve_exp_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MeasureTheory.MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MeasureTheory.MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (σ : ℝ) (T : ℕ)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    ∫ ω, (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1) - w_star) ⬝ᵥ
      (H *ᵥ (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1) - w_star)) ∂P ≤
      ((w₀ - w_star) ⬝ᵥ (H *ᵥ (w₀ - w_star))) *
        Real.exp (-2 * hessianMinEig hH.1 * ∑ k ∈ Finset.range (T + 1),
          eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
            (eigencurveIntervalCount (hessianCondNum hH.1)) k) +
      15 * σ ^ 2 * hessianMinEig hH.1 *
        ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          ((2 : ℝ) ^ (i_tilde + 1) *
            (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
            eigencurveAlpha (hessianMaxEig hH.1) (hessianMinEig hH.1) bp (i_tilde + 1) := by
  let μ := hessianMinEig hH.1
  let L := hessianMaxEig hH.1
  let η := eigencurveSchedule L μ bp (eigencurveIntervalCount (hessianCondNum hH.1))
  have hμ := hessianMinEig_pos hH
  have hL := hessianMaxEig_pos hH
  have hdecomp := expected_quadraticError_decomp P hH.1 hw H_samp b_samp η w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean T
  have hη_bnds : ∀ k ≤ T, 0 ≤ η k ∧ η k ≤ 1 / L := fun k _ ↦
    ⟨(eigencurveSchedule_pos hL hμ.le bp _ k).le,
      eigencurveSchedule_le_inv_max hL hμ.le hbp0 hmono _ k⟩
  have hbias := biasTerm_le_of_posDef hH hη_bnds (w₀ - w_star)
  have hnL2 : ∀ τ ≤ T, ∀ j, MeasureTheory.MemLp
      (fun ω ↦ noiseVec H b (H_samp ω τ) (b_samp ω τ)
        (sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) j) 2 P := fun τ _ j ↦
    noiseVec_memLp_two P H_samp b_samp H b η w₀ hindep hHm hbm hHL2 hbL2 τ j
  have hvariance := varianceTerm_le_of_noiseCov_le P hH.1 b H_samp b_samp
    (fun ω τ ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ τ) η σ T hnL2 hvar
  have hvarsum := eigencurve_varSum_bound hH hbp0 hmono hbpT
  have hvar_tot :
      σ ^ 2 * ∑ j : Fin d, hH.1.eigenvalues j ^ 2 *
          ∑ k ∈ Finset.range (T + 1), η k ^ 2 *
            (∏ i ∈ Finset.Ico (k + 1) (T + 1), (1 - η i * hH.1.eigenvalues j)) ^ 2 ≤
        15 * σ ^ 2 * μ * ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          ((2 : ℝ) ^ (i_tilde + 1) *
            (eigencurveBinCount μ hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
            eigencurveAlpha L μ bp (i_tilde + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hvarsum (sq_nonneg σ)
    refine hmul.trans_eq ?_
    ring
  rw [hdecomp]
  exact add_le_add hbias (hvariance.trans hvar_tot)

private lemma exp_neg_two_minEig_sum_le_condNum_div_sq {d : ℕ} [NeZero d]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {bp : ℕ → ℕ}
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (hbp1 : 0 < bp 1) {T : ℕ}
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1) :
    Real.exp (-2 * hessianMinEig hH.1 * ∑ k ∈ Finset.range (T + 1),
        eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1)) k) ≤
      (hessianCondNum hH.1 / (bp 1 : ℝ)) ^ 2 := by
  let μ := hessianMinEig hH.1
  let L := hessianMaxEig hH.1
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  have hμ := hessianMinEig_pos hH
  have hL := hessianMaxEig_pos hH
  have hbp1_le : bp 1 ≤ T + 1 := (hmono (one_le_eigencurveIntervalCount _)).trans hbpT
  have hsum_sub :
      ∑ k ∈ Finset.range (bp 1), eigencurveSchedule L μ bp I_max k ≤
        ∑ k ∈ Finset.range (T + 1), eigencurveSchedule L μ bp I_max k :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hbp1_le)
      (fun k _ _ ↦ (eigencurveSchedule_pos hL hμ.le bp I_max k).le)
  have hge0 := sum_eigencurveSchedule_range_ge (L := L) (μ := μ) (I_max := I_max) hL hμ hbp0 hmono
    (eigencurveIntervalCount_pos (hessianCondNum hH.1))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, one_mul,
    eigencurveAlpha_zero] at hge0
  have hα1_eq : eigencurveAlpha L μ bp 1 = L + μ * (bp 1 : ℝ) := by
    rw [eigencurveAlpha_succ, eigencurveAlpha_zero, hbp0, Nat.sub_zero, pow_zero, mul_one]
  have hα1_pos : 0 < eigencurveAlpha L μ bp 1 := eigencurveAlpha_pos hL hμ.le bp 1
  have harg_le : -2 * μ * ∑ k ∈ Finset.range (T + 1), eigencurveSchedule L μ bp I_max k ≤
      ((2 : ℕ) : ℝ) * Real.log (L / eigencurveAlpha L μ bp 1) := by
    have hmul : -2 * μ * ∑ k ∈ Finset.range (T + 1), eigencurveSchedule L μ bp I_max k ≤
        -2 * μ * ((1 / μ) * Real.log (eigencurveAlpha L μ bp 1 / L)) := by
      have h1 : (1 / μ) * Real.log (eigencurveAlpha L μ bp 1 / L) ≤
          ∑ k ∈ Finset.range (T + 1), eigencurveSchedule L μ bp I_max k := hge0.trans hsum_sub
      nlinarith
    refine hmul.trans_eq ?_
    have hlog_inv : -Real.log (eigencurveAlpha L μ bp 1 / L) =
        Real.log (L / eigencurveAlpha L μ bp 1) := by
      rw [← Real.log_inv, inv_div]
    calc -2 * μ * ((1 / μ) * Real.log (eigencurveAlpha L μ bp 1 / L))
        = 2 * (μ * (1 / μ)) * (-Real.log (eigencurveAlpha L μ bp 1 / L)) := by ring
      _ = ((2 : ℕ) : ℝ) * Real.log (L / eigencurveAlpha L μ bp 1) := by
          have hμ_ne : μ ≠ 0 := hμ.ne'
          rw [hlog_inv, mul_one_div_cancel hμ_ne, mul_one]
          norm_num
  have hexp1 : Real.exp (-2 * μ * ∑ k ∈ Finset.range (T + 1), eigencurveSchedule L μ bp I_max k) ≤
      (L / eigencurveAlpha L μ bp 1) ^ 2 := by
    refine (Real.exp_le_exp.mpr harg_le).trans_eq ?_
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hL hα1_pos)]
  have hbp1_pos : (0 : ℝ) < (bp 1 : ℝ) := by exact_mod_cast hbp1
  have hden_le : μ * (bp 1 : ℝ) ≤ eigencurveAlpha L μ bp 1 := by
    rw [hα1_eq]
    linarith
  have hdiv_le : L / eigencurveAlpha L μ bp 1 ≤ hessianCondNum hH.1 / (bp 1 : ℝ) := by
    rw [hessianCondNum_def, div_div]
    exact div_le_div_of_nonneg_left hL.le (mul_pos hμ hbp1_pos) hden_le
  exact hexp1.trans (pow_le_pow_left₀ (div_nonneg hL.le hα1_pos.le) hdiv_le 2)

/-- Finite-horizon quadratic error bound for Eigencurve with polynomial bias decay
`(κ / Δ_1)^2` (`lem:bound_bias`). -/
theorem expected_quadraticError_eigencurve_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MeasureTheory.MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MeasureTheory.MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (hbp1 : 0 < bp 1) (σ : ℝ) (T : ℕ)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    ∫ ω, (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1) - w_star) ⬝ᵥ
      (H *ᵥ (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1) - w_star)) ∂P ≤
      ((w₀ - w_star) ⬝ᵥ (H *ᵥ (w₀ - w_star))) * (hessianCondNum hH.1 / (bp 1 : ℝ)) ^ 2 +
      15 * σ ^ 2 * hessianMinEig hH.1 *
        ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          ((2 : ℝ) ^ (i_tilde + 1) *
            (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
            eigencurveAlpha (hessianMaxEig hH.1) (hessianMinEig hH.1) bp (i_tilde + 1) := by
  have hexp_bound := expected_quadraticError_eigencurve_exp_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono σ T hbpT hvar
  have hexp_le := exp_neg_two_minEig_sum_le_condNum_div_sq hH hbp0 hmono hbp1 hbpT
  have hquad_nonneg : 0 ≤ (w₀ - w_star) ⬝ᵥ (H *ᵥ (w₀ - w_star)) := by
    simpa [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg (w₀ - w_star)
  exact hexp_bound.trans (add_le_add (mul_le_mul_of_nonneg_left hexp_le hquad_nonneg) le_rfl)

private lemma integrable_finset_sum' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (P : MeasureTheory.Measure Ω) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) P) :
    MeasureTheory.Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  rw [show (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, f i from funext fun _ ↦ by simp]
  exact Finset.sum_induction f (fun g ↦ MeasureTheory.Integrable g P)
    (fun _ _ ha hb ↦ ha.add hb) (MeasureTheory.integrable_zero _ _ _) hf

/-- Integrability of the quadratic excess risk `f(w_t) - f(w_*)` along `sgdIterate`. -/
theorem eigencurve_excessRisk_integrable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (H : Matrix (Fin d) (Fin d) ℝ) (b w_star : Fin d → ℝ)
    (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ) (b_samp : Ω → ℕ → Fin d → ℝ)
    (η : ℕ → ℝ) (w₀ : Fin d → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MeasureTheory.MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MeasureTheory.MemLp (fun ω ↦ b_samp ω t i) 2 P) (t : ℕ) :
    MeasureTheory.Integrable
      (fun ω ↦ expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω) η w₀ t) -
        expectedQuadraticObj H b w_star) P := by
  have hwL2 : ∀ j : Fin d, MeasureTheory.MemLp
      (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω) η w₀ t j) 2 P := fun j ↦
    sgdIterate_memLp_two P H_samp b_samp η w₀ hindep hHm hbm hHL2 hbL2 t j
  have hquad_int : MeasureTheory.Integrable
      (fun ω ↦ ∑ i : Fin d, ∑ j : Fin d,
        sgdIterate (H_samp ω) (b_samp ω) η w₀ t i *
          (H i j * sgdIterate (H_samp ω) (b_samp ω) η w₀ t j)) P := by
    refine integrable_finset_sum' P _ _ fun i _ ↦ ?_
    refine integrable_finset_sum' P _ _ fun j _ ↦ ?_
    have hij := MeasureTheory.memLp_one_iff_integrable.mp ((hwL2 i).mul (hwL2 j))
    simpa [mul_left_comm] using hij.const_mul (H i j)
  have hlin_int : MeasureTheory.Integrable
      (fun ω ↦ ∑ i : Fin d, b i * sgdIterate (H_samp ω) (b_samp ω) η w₀ t i) P := by
    refine integrable_finset_sum' P _ _ fun i _ ↦ ?_
    exact ((hwL2 i).integrable one_le_two).const_mul (b i)
  have heq : (fun ω ↦ expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω) η w₀ t) -
      expectedQuadraticObj H b w_star) =
      fun ω ↦ (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        sgdIterate (H_samp ω) (b_samp ω) η w₀ t i *
          (H i j * sgdIterate (H_samp ω) (b_samp ω) η w₀ t j)) -
        (∑ i : Fin d, b i * sgdIterate (H_samp ω) (b_samp ω) η w₀ t i) -
        expectedQuadraticObj H b w_star := by
    ext ω
    simp [expectedQuadraticObj_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [heq]
  exact ((hquad_int.const_mul (1 / 2 : ℝ)).sub hlin_int).sub
    (MeasureTheory.integrable_const _)

/-- Expected excess risk bound `eq:var1` (`lem:inv_p`). -/
theorem expectedExcessRisk_eigencurve_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    [NeZero d] (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) {b w_star : Fin d → ℝ}
    (hw : H *ᵥ w_star = b) (H_samp : Ω → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (b_samp : Ω → ℕ → Fin d → ℝ) (bp : ℕ → ℕ) (w₀ : Fin d → ℝ)
    (hindep : ProbabilityTheory.iIndepFun (fun t ω ↦ (H_samp ω t, b_samp ω t)) P)
    (hHm : ∀ t i j, Measurable (fun ω ↦ H_samp ω t i j))
    (hbm : ∀ t i, Measurable (fun ω ↦ b_samp ω t i))
    (hHL2 : ∀ t i j, MeasureTheory.MemLp (fun ω ↦ H_samp ω t i j) 2 P)
    (hbL2 : ∀ t i, MeasureTheory.MemLp (fun ω ↦ b_samp ω t i) 2 P)
    (hH_mean : ∀ t i j, ∫ ω, H_samp ω t i j ∂P = H i j)
    (hb_mean : ∀ t i, ∫ ω, b_samp ω t i ∂P = b i)
    (hbp0 : bp 0 = 0) (hmono : Monotone bp) (hbp1 : 0 < bp 1) (σ : ℝ) (T : ℕ)
    (hbpT : bp (eigencurveIntervalCount (hessianCondNum hH.1)) ≤ T + 1)
    (hvar : ∀ τ ≤ T, (σ ^ 2 • H - noiseCov P H b (fun ω ↦ H_samp ω τ)
      (fun ω ↦ b_samp ω τ) (fun ω ↦ sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ τ)).PosSemidef) :
    ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω)
        (eigencurveSchedule (hessianMaxEig hH.1) (hessianMinEig hH.1) bp
          (eigencurveIntervalCount (hessianCondNum hH.1))) w₀ (T + 1)) -
        expectedQuadraticObj H b w_star) ∂P ≤
      (expectedQuadraticObj H b w₀ - expectedQuadraticObj H b w_star) *
        (hessianCondNum hH.1 / (bp 1 : ℝ)) ^ 2 +
      (15 / 2 : ℝ) * σ ^ 2 * hessianMinEig hH.1 *
        ∑ i_tilde ∈ Finset.range (eigencurveIntervalCount (hessianCondNum hH.1)),
          ((2 : ℝ) ^ (i_tilde + 1) *
            (eigencurveBinCount (hessianMinEig hH.1) hH.1.eigenvalues
              (eigencurveIntervalCount (hessianCondNum hH.1)) i_tilde : ℝ)) /
            (hessianMaxEig hH.1 + hessianMinEig hH.1 *
              ∑ j ∈ Finset.range (i_tilde + 1),
                ((bp (j + 1) - bp j : ℕ) : ℝ) * (2 : ℝ) ^ j) := by
  let μ := hessianMinEig hH.1
  let L := hessianMaxEig hH.1
  let I_max := eigencurveIntervalCount (hessianCondNum hH.1)
  let η := eigencurveSchedule L μ bp I_max
  have hmain := expected_quadraticError_eigencurve_le P hH hw H_samp b_samp bp w₀
    hindep hHm hbm hHL2 hbL2 hH_mean hb_mean hbp0 hmono hbp1 σ T hbpT hvar
  have hhalf :
      ∫ ω, (expectedQuadraticObj H b (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1)) -
          expectedQuadraticObj H b w_star) ∂P =
        (1 / 2 : ℝ) * ∫ ω, (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star) ⬝ᵥ
          (H *ᵥ (sgdIterate (H_samp ω) (b_samp ω) η w₀ (T + 1) - w_star)) ∂P := by
    simp_rw [expectedQuadraticObj_sub_eq hH.1 hw]
    exact MeasureTheory.integral_const_mul (1 / 2 : ℝ) _
  have hmul := mul_le_mul_of_nonneg_left hmain (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← hhalf] at hmul
  refine hmul.trans_eq ?_
  rw [mul_add, expectedQuadraticObj_sub_eq hH.1 hw w₀]
  simp_rw [← eigencurveAlpha_def]
  ring

end MainEigencurveBounds

end Papers.arxiv_2110_14109
