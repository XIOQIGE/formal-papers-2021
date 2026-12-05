module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahla Mohsenifard, "Physical Layer
   Security in Relay Networks with Outdated Relay Selection", arXiv:2110.11102 (v1),
   https://arxiv.org/abs/2110.11102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2110_11102.Defs
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ergodic Secrecy Capacity (`arXiv:2110.11102`)

This module formalizes Section III.C and Appendix C of Shahla Mohsenifard, *Physical Layer
Security in Relay Networks with Outdated Relay Selection* (`arXiv:2110.11102v1`), including:

- The exponential-logarithmic integral identity `integral_Ioi_log_add_one_mul_exp_neg_div`
  (Eq. (20)): $\int_0^\infty \ln(1 + x) e^{-x/\alpha}\,dx = \alpha e^{1/\alpha} E_1(1/\alpha)$,
  with the base-2 variant `integral_Ioi_logb_two_add_one_mul_exp_neg_div`.
- The split form `ergodicSecrecyCapacity_eq_split` (Eq. (13)) separating `ergodicSecrecyCapacity`
  (Eq. (12)) into the two iterated integrals $I_1 - I_2$.
- The repaired closed-form analytical expression `ergodicSecrecyCapacityFormula` (Eq. (14) with the
  two corrected signs $+ (\bar{\gamma}_{ce} + \bar{\gamma}_{SD})$ and
  $+ (\bar{\gamma}_{SE} + g_n)$) and its full proof `ergodicSecrecyCapacity_eq_formula` via
  Appendix C and Eq. (20).
- The paper's literal Eq. (14) expression `ergodicSecrecyCapacityPaperFormula` and the strict
  disproof `ergodicSecrecyCapacityPaperFormula_ne_ergodicSecrecyCapacity_counterexample`,
  together with a non-degenerate $N = 2$, $\rho = 1/2$ joint-satisfiability witness.

## Main declarations
- `Papers.arxiv_2110_11102.ergodicSecrecyTerm`
- `Papers.arxiv_2110_11102.ergodicSecrecyCapacityFormula`
- `Papers.arxiv_2110_11102.ergodicSecrecyCapacityPaperFormula`
- `Papers.arxiv_2110_11102.integral_Ioi_log_add_one_mul_exp_neg_div`
- `Papers.arxiv_2110_11102.ergodicSecrecyCapacity_eq_split`
- `Papers.arxiv_2110_11102.ergodicSecrecyCapacity_eq_formula`
- `Papers.arxiv_2110_11102.ergodicSecrecyPaperFormula_ne_counterexample`
- `Papers.arxiv_2110_11102.ergodicSecrecyCapacity_joint_nonvacuity_example`
-/

@[expose] public section

namespace Papers.arxiv_2110_11102

open Filter MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-- Closed-form kernel $J(\alpha) = \alpha e^{1/\alpha} E_1(1/\alpha)$ representing
$\int_0^\infty \ln(1 + x) e^{-x/\alpha}\,dx$ for $\alpha > 0$ (Eq. (20)). -/
def expLogIntegralFactor (α : ℝ) : ℝ :=
  α * Real.exp (1 / α) * Real.expIntegralE1 (1 / α)

lemma expLogIntegralFactor_def :
    expLogIntegralFactor =
      fun α : ℝ ↦ α * Real.exp (1 / α) * Real.expIntegralE1 (1 / α) := rfl

@[simp]
lemma expLogIntegralFactor_apply (α : ℝ) :
    expLogIntegralFactor α = α * Real.exp (1 / α) * Real.expIntegralE1 (1 / α) := rfl

/-- Harmonic-combination auxiliary $H(a, b) = J\!\left(\frac{1}{1/a + 1/b}\right)$ appearing in
Eq. (14). -/
def harmonicExpLogFactor (a b : ℝ) : ℝ :=
  expLogIntegralFactor (1 / (1 / a + 1 / b))

lemma harmonicExpLogFactor_def :
    harmonicExpLogFactor = fun a b : ℝ ↦ expLogIntegralFactor (1 / (1 / a + 1 / b)) := rfl

@[simp]
lemma harmonicExpLogFactor_apply (a b : ℝ) :
    harmonicExpLogFactor a b = expLogIntegralFactor (1 / (1 / a + 1 / b)) := rfl

/-- Repaired single-summand helper for the closed-form ergodic secrecy capacity Eq. (14),
using the corrected signs $+ (\bar{\gamma}_{ce} + \bar{\gamma}_{SD})$ and
$+ (\bar{\gamma}_{SE} + g_n)$ in the bracket. -/
def ergodicSecrecyTerm (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
    ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
    ((γBarCE - γBarSE) *
        (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) - expLogIntegralFactor γBarSD) -
      (γBarCE + outdatedBranchSNR γBarC ρ n) *
        harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE +
      (γBarCE + γBarSD) * harmonicExpLogFactor γBarSD γBarCE +
      (γBarSE + outdatedBranchSNR γBarC ρ n) *
        harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE -
      (γBarSE + γBarSD) * harmonicExpLogFactor γBarSD γBarSE)

lemma ergodicSecrecyTerm_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) (n : ℕ) :
    ergodicSecrecyTerm N γBarC γBarSD γBarCE γBarSE ρ n =
      (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
        ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
        ((γBarCE - γBarSE) *
            (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) - expLogIntegralFactor γBarSD) -
          (γBarCE + outdatedBranchSNR γBarC ρ n) *
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE +
          (γBarCE + γBarSD) * harmonicExpLogFactor γBarSD γBarCE +
          (γBarSE + outdatedBranchSNR γBarC ρ n) *
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE -
          (γBarSE + γBarSD) * harmonicExpLogFactor γBarSD γBarSE) := rfl

/-- Repaired closed-form analytical expression for the ergodic secrecy capacity $\overline{C}_s$
from Section III.C, Eq. (14), correcting the two bracket sign errors in the printed formula. -/
def ergodicSecrecyCapacityFormula (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ergodicSecrecyTerm N γBarC γBarSD γBarCE γBarSE ρ n

lemma ergodicSecrecyCapacityFormula_def :
    ergodicSecrecyCapacityFormula = fun (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N, ergodicSecrecyTerm N γBarC γBarSD γBarCE γBarSE ρ n := rfl

lemma ergodicSecrecyCapacityFormula_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) :
    ergodicSecrecyCapacityFormula N γBarC γBarSD γBarCE γBarSE ρ =
      ∑ n ∈ Finset.Icc 1 N, ergodicSecrecyTerm N γBarC γBarSD γBarCE γBarSE ρ n := rfl

/-- Single-summand helper for the literal Eq. (14) printed in `arXiv:2110.11102v1` (with the
printed signs $+ (\bar{\gamma}_{ce} - \bar{\gamma}_{SD})$ and $+ (\bar{\gamma}_{SE} - g_n)$). -/
def ergodicSecrecyPaperTerm (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
    ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
    ((γBarCE - γBarSE) *
        (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) - expLogIntegralFactor γBarSD) -
      (γBarCE + outdatedBranchSNR γBarC ρ n) *
        harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE +
      (γBarCE - γBarSD) * harmonicExpLogFactor γBarSD γBarCE +
      (γBarSE - outdatedBranchSNR γBarC ρ n) *
        harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE -
      (γBarSE + γBarSD) * harmonicExpLogFactor γBarSD γBarSE)

lemma ergodicSecrecyPaperTerm_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) (n : ℕ) :
    ergodicSecrecyPaperTerm N γBarC γBarSD γBarCE γBarSE ρ n =
      (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
        ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
        ((γBarCE - γBarSE) *
            (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) - expLogIntegralFactor γBarSD) -
          (γBarCE + outdatedBranchSNR γBarC ρ n) *
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE +
          (γBarCE - γBarSD) * harmonicExpLogFactor γBarSD γBarCE +
          (γBarSE - outdatedBranchSNR γBarC ρ n) *
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE -
          (γBarSE + γBarSD) * harmonicExpLogFactor γBarSD γBarSE) := rfl

/-- Literal Eq. (14) expression printed in Section III.C of `arXiv:2110.11102v1`. -/
def ergodicSecrecyCapacityPaperFormula (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ergodicSecrecyPaperTerm N γBarC γBarSD γBarCE γBarSE ρ n

lemma ergodicSecrecyCapacityPaperFormula_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) :
    ergodicSecrecyCapacityPaperFormula N γBarC γBarSD γBarCE γBarSE ρ =
      ∑ n ∈ Finset.Icc 1 N, ergodicSecrecyPaperTerm N γBarC γBarSD γBarCE γBarSE ρ n := rfl

private lemma antideriv_log_add_one_mul_exp_neg_div {α : ℝ} (hα : 0 < α) {x : ℝ} (hx : -1 < x) :
    HasDerivAt
      (fun t : ℝ ↦
        -α * Real.exp (-t / α) * Real.log (1 + t) -
          α * Real.exp (1 / α) * Real.expIntegralE1 ((1 + t) / α))
      (Real.log (1 + x) * Real.exp (-x / α)) x := by
  have hx1 : 0 < 1 + x := by linarith
  have hu : 0 < (1 + x) / α := div_pos hx1 hα
  have hd_exp : HasDerivAt (fun t : ℝ ↦ -α * Real.exp (-t / α)) (Real.exp (-x / α)) x := by
    have hd_arg : HasDerivAt (fun t : ℝ ↦ -t / α) (-α⁻¹) x := by
      simpa [neg_div] using ((hasDerivAt_id x).neg.div_const α)
    have hcomp := ((Real.hasDerivAt_exp (-x / α)).comp x hd_arg).const_mul (-α)
    have hval : -α * (Real.exp (-x / α) * -α⁻¹) = Real.exp (-x / α) := by
      field_simp [hα.ne']
    rwa [hval] at hcomp
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
    have hd_arg : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    simpa [one_div] using hd_arg.log hx1.ne'
  have hd_prod :
      HasDerivAt (fun t : ℝ ↦ -α * Real.exp (-t / α) * Real.log (1 + t))
        (Real.exp (-x / α) * Real.log (1 + x) +
          -α * Real.exp (-x / α) * (1 / (1 + x))) x :=
    hd_exp.mul hd_log
  have hd_e1 :
      HasDerivAt (fun t : ℝ ↦ α * Real.exp (1 / α) * Real.expIntegralE1 ((1 + t) / α))
        (-α * Real.exp (-x / α) * (1 / (1 + x))) x := by
    have hd_arg : HasDerivAt (fun t : ℝ ↦ (1 + t) / α) α⁻¹ x := by
      simpa using ((hasDerivAt_id x).const_add 1).div_const α
    have hcomp := ((Real.hasDerivAt_expIntegralE1 hu).comp x hd_arg).const_mul
      (α * Real.exp (1 / α))
    have harg_eq : -((1 + x) / α) + 1 / α = -x / α := by
      field_simp [hα.ne']
      ring
    have hval :
        α * Real.exp (1 / α) * (-Real.exp (-((1 + x) / α)) / ((1 + x) / α) * α⁻¹) =
          -α * Real.exp (-x / α) * (1 / (1 + x)) := by
      calc
        α * Real.exp (1 / α) * (-Real.exp (-((1 + x) / α)) / ((1 + x) / α) * α⁻¹)
          = -α * (Real.exp (-((1 + x) / α)) * Real.exp (1 / α)) * (1 / (1 + x)) := by
            field_simp [hα.ne', hx1.ne']
        _ = -α * Real.exp (-x / α) * (1 / (1 + x)) := by
            rw [← Real.exp_add, harg_eq]
    rwa [hval] at hcomp
  refine (hd_prod.sub hd_e1).congr_deriv ?_
  ring

private lemma tendsto_exp_neg_div_mul_log_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ -α * Real.exp (-x / α) * Real.log (1 + x)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x / α) * Real.log (1 + x)) atTop (𝓝 0) := by
    have hexp_lim :
        Tendsto (fun x : ℝ ↦ (1 + x) * Real.exp (-x / α)) atTop (𝓝 0) := by
      have ht : Tendsto (fun x : ℝ ↦ (1 + x) / α) atTop atTop :=
        tendsto_atTop_add_const_left atTop 1 tendsto_id |>.atTop_div_const hα
      have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht
      have hscale :
          Tendsto (fun x : ℝ ↦ α * Real.exp (1 / α) * (((1 + x) / α) ^ 1 *
            Real.exp (-((1 + x) / α)))) atTop (𝓝 (α * Real.exp (1 / α) * 0)) :=
        hpow.const_mul (α * Real.exp (1 / α))
      rw [mul_zero] at hscale
      refine hscale.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      have harg_eq : -((1 + x) / α) + 1 / α = -x / α := by
        field_simp [hα.ne']
        ring
      calc
        α * Real.exp (1 / α) * (((1 + x) / α) ^ 1 * Real.exp (-((1 + x) / α)))
          = (1 + x) * (Real.exp (-((1 + x) / α)) * Real.exp (1 / α)) := by
            rw [pow_one]
            field_simp [hα.ne']
        _ = (1 + x) * Real.exp (-x / α) := by rw [← Real.exp_add, harg_eq]
    refine squeeze_zero' ?_ ?_ hexp_lim
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by linarith))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hlog_le : Real.log (1 + x) ≤ 1 + x := by
        have hle := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
        linarith
      rw [mul_comm (Real.exp (-x / α)) (Real.log (1 + x))]
      exact mul_le_mul_of_nonneg_right hlog_le (Real.exp_pos _).le
  have hmul := h1.const_mul (-α)
  rw [mul_zero] at hmul
  exact hmul.congr fun x ↦ by ring

private lemma tendsto_expIntegralE1_div_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x : ℝ ↦ α * Real.exp (1 / α) * Real.expIntegralE1 ((1 + x) / α)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.expIntegralE1 ((1 + x) / α)) atTop (𝓝 0) := by
    have ht : Tendsto (fun x : ℝ ↦ (1 + x) / α) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1 tendsto_id |>.atTop_div_const hα
    have hzero : Tendsto (fun u : ℝ ↦ Real.exp (-u) / u) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.div_atTop tendsto_id
    have hbound : Tendsto (fun x : ℝ ↦ Real.exp (-((1 + x) / α)) / ((1 + x) / α)) atTop (𝓝 0) :=
      hzero.comp ht
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact (Real.expIntegralE1_pos (div_pos (by linarith) hα)).le
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact Real.expIntegralE1_le_exp_neg_div (div_pos (by linarith) hα)
  simpa using (h1.const_mul (α * Real.exp (1 / α)))

/-- Exponential-logarithmic improper integral identity (Appendix C, Eq. (20)):
$\int_0^\infty \ln(1 + x) e^{-x/\alpha}\,dx = \alpha e^{1/\alpha} E_1(1/\alpha)$
for $\alpha > 0$. -/
theorem integral_Ioi_log_add_one_mul_exp_neg_div {α : ℝ} (hα : 0 < α) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * Real.exp (-x / α) = expLogIntegralFactor α := by
  let G : ℝ → ℝ := fun t ↦
    -α * Real.exp (-t / α) * Real.log (1 + t) -
      α * Real.exp (1 / α) * Real.expIntegralE1 ((1 + t) / α)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (Real.log (1 + x) * Real.exp (-x / α)) x :=
    fun x hx ↦ antideriv_log_add_one_mul_exp_neg_div hα (by linarith [mem_Ici.mp hx])
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.log (1 + x) * Real.exp (-x / α) := by
    intro x hx
    exact mul_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp hx])) (Real.exp_pos _).le
  have hGtop : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_exp_neg_div_mul_log_atTop hα).sub (tendsto_expIntegralE1_div_atTop hα)
  have hres := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hGtop
  simpa [G, expLogIntegralFactor_apply] using hres

/-- Integrability of $\ln(1 + x) e^{-x/\alpha}$ on $(0, \infty)$ for $\alpha > 0$. -/
lemma integrableOn_Ioi_log_add_one_mul_exp_neg_div {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-x / α)) (Ioi 0) := by
  let G : ℝ → ℝ := fun t ↦
    -α * Real.exp (-t / α) * Real.log (1 + t) -
      α * Real.exp (1 / α) * Real.expIntegralE1 ((1 + t) / α)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (Real.log (1 + x) * Real.exp (-x / α)) x :=
    fun x hx ↦ antideriv_log_add_one_mul_exp_neg_div hα (by linarith [mem_Ici.mp hx])
  have hnonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.log (1 + x) * Real.exp (-x / α) := by
    intro x hx
    exact mul_nonneg (Real.log_nonneg (by linarith [mem_Ioi.mp hx])) (Real.exp_pos _).le
  have hGtop : Tendsto G atTop (𝓝 0) := by
    simpa [G] using (tendsto_exp_neg_div_mul_log_atTop hα).sub (tendsto_expIntegralE1_div_atTop hα)
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg hGtop

/-- Integrability of $\ln(1 + x) e^{-x/a} e^{-x/b}$ on $(0, \infty)$ for $a, b > 0$. -/
lemma integrableOn_Ioi_log_add_one_mul_exp_neg_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.log (1 + x) * (Real.exp (-x / a) * Real.exp (-x / b)))
      (Ioi 0) := by
  have hab : 0 < 1 / (1 / a + 1 / b) :=
    div_pos zero_lt_one (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  have hcongr : EqOn (fun x : ℝ ↦ Real.log (1 + x) * (Real.exp (-x / a) * Real.exp (-x / b)))
      (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-x / (1 / (1 / a + 1 / b)))) (Ioi 0) := by
    intro x _
    dsimp only
    have harg : -x / (1 / (1 / a + 1 / b)) = -x / a + -x / b := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [← Real.exp_add, harg]
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact integrableOn_Ioi_log_add_one_mul_exp_neg_div hab

/-- Evaluation $\int_0^\infty \ln(1 + x) e^{-x/a} e^{-x/b}\,dx = H(a, b)$ for $a, b > 0$. -/
lemma integral_Ioi_log_add_one_mul_exp_neg_div_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), Real.log (1 + x) * (Real.exp (-x / a) * Real.exp (-x / b)) =
      harmonicExpLogFactor a b := by
  have hab : 0 < 1 / (1 / a + 1 / b) :=
    div_pos zero_lt_one (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  have hcongr : EqOn (fun x : ℝ ↦ Real.log (1 + x) * (Real.exp (-x / a) * Real.exp (-x / b)))
      (fun x : ℝ ↦ Real.log (1 + x) * Real.exp (-x / (1 / (1 / a + 1 / b)))) (Ioi 0) := by
    intro x _
    dsimp only
    have harg : -x / (1 / (1 / a + 1 / b)) = -x / a + -x / b := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [← Real.exp_add, harg]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_log_add_one_mul_exp_neg_div hab, harmonicExpLogFactor_apply]

private lemma integrableOn_finset_sum_ergodic {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_ergodic {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      integrableOn_finset_sum_ergodic s f t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrableOn_log_mul_pdfGammaOpr {N : ℕ} {γBarC γBarSD ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hρ1 : ρ < 1) :
    IntegrableOn (fun y : ℝ ↦ Real.log (1 + y) * pdfGammaOpr N γBarC γBarSD ρ y) (Ioi 0) := by
  have hcongr : EqOn (fun y : ℝ ↦ Real.log (1 + y) * pdfGammaOpr N γBarC γBarSD ρ y)
      (fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
            Real.log (1 + y) * Real.exp (-y / γBarSD))) (Ioi 0) := by
    intro y hy
    dsimp only
    rw [pdfGammaOpr_of_nonneg (le_of_lt hy), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
  exact integrableOn_finset_sum_ergodic (Finset.Icc 1 N) _ (Ioi 0) fun n hn ↦
    ((integrableOn_Ioi_log_add_one_mul_exp_neg_div
      (outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1)).sub
      (integrableOn_Ioi_log_add_one_mul_exp_neg_div hSD)).const_mul _

private lemma integral_Ioc_zero_pdfGammaOprE {γBarCE γBarSE y : ℝ}
    (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) (hy : 0 ≤ y) :
    (∫ x in Ioi (0 : ℝ),
        if x < y then pdfGammaOprE γBarCE γBarSE x else 0) =
      (γBarCE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarCE)) -
        (γBarSE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarSE)) := by
  have hsplit : Ioi (0 : ℝ) ∩ Iio y = Ioo (0 : ℝ) y := by
    ext x; simp
  have hIoo : (∫ x in Ioi (0 : ℝ), if x < y then pdfGammaOprE γBarCE γBarSE x else 0) =
      ∫ x in Ioo (0 : ℝ) y, pdfGammaOprE γBarCE γBarSE x := by
    have hInd : (fun x : ℝ ↦ if x < y then pdfGammaOprE γBarCE γBarSE x else 0) =
        (Iio y).indicator (pdfGammaOprE γBarCE γBarSE) := by
      ext x; simp [Set.indicator_apply]
    rw [hInd, setIntegral_indicator measurableSet_Iio, hsplit]
  have hIoc : ∫ x in Ioo (0 : ℝ) y, pdfGammaOprE γBarCE γBarSE x =
      ∫ x in Ioc (0 : ℝ) y, pdfGammaOprE γBarCE γBarSE x :=
    setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [hIoo, hIoc]
  have hcongr : EqOn (pdfGammaOprE γBarCE γBarSE)
      (fun x : ℝ ↦ (1 / (γBarCE - γBarSE)) * (Real.exp (-x / γBarCE) - Real.exp (-x / γBarSE)))
      (Ioc 0 y) :=
    fun x hx ↦ pdfGammaOprE_of_nonneg (le_of_lt hx.1)
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
  have hint_exp : ∀ {α : ℝ}, 0 < α →
      ∫ x in Ioc (0 : ℝ) y, Real.exp (-x / α) = α * (1 - Real.exp (-y / α)) := by
    intro α hα
    have hf : ∀ x ∈ uIcc (0 : ℝ) y,
        HasDerivAt (fun t : ℝ ↦ -α * Real.exp (-t / α)) (Real.exp (-x / α)) x := by
      intro x _
      have hd : HasDerivAt (fun t : ℝ ↦ -t / α) (-α⁻¹) x := by
        simpa [neg_div] using ((hasDerivAt_id x).neg.div_const α)
      have hcomp := ((Real.hasDerivAt_exp (-x / α)).comp x hd).const_mul (-α)
      have hval : -α * (Real.exp (-x / α) * -α⁻¹) = Real.exp (-x / α) := by
        field_simp [hα.ne']
      rwa [hval] at hcomp
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x / α)) := by fun_prop
    rw [← intervalIntegral.integral_of_le hy,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hcont.intervalIntegrable 0 y)]
    have hzero : -(0 : ℝ) / α = 0 := by simp
    rw [hzero, Real.exp_zero]
    ring
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / γBarCE)) (Ioc 0 y) :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / γBarSE)) (Ioc 0 y) :=
    (Continuous.integrableOn_Ioc (by fun_prop))
  rw [integral_sub hint1 hint2, hint_exp hCE, hint_exp hSE]
  ring

private lemma integral_Ioi_threshold_exp_neg_div_x {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    ∫ y in Ioi (x : ℝ), Real.exp (-y / a) = a * Real.exp (-x / a) := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y / a)) = fun y : ℝ ↦ Real.exp ((-a⁻¹) * y) := by
    ext y; ring_nf
  rw [hfun, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha)) x]
  have _ := hx
  have harg : (-a⁻¹) * x = -x / a := by ring
  rw [harg]
  field_simp [ha.ne']

/-- Integral split identity (Section III.C, Eq. (13)): decomposing `ergodicSecrecyCapacity`
into the main-channel contribution minus the eavesdropper-channel contribution over the region
$\gamma_{opr} > \gamma_{opr,e}$. -/
theorem ergodicSecrecyCapacity_eq_split {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) (hρ1 : ρ < 1) :
    ergodicSecrecyCapacity N γBarC γBarSD γBarCE γBarSE ρ =
      (∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + y) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) -
      (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + x) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) := by
  rw [ergodicSecrecyCapacity_apply]
  let w : ℝ × ℝ → ℝ := fun z ↦
    pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
  have hw_int : IntegrableOn w (Ioi 0 ×ˢ Ioi 0) := by
    have hf1 := integrableOn_Ioi_pdfGammaOpr (N := N) hC hSD hρ1
    have hf2 := integrableOn_Ioi_pdfGammaOprE hCE hSE
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hf1.mul_prod hf2
  have hf1_int : IntegrableOn
      (fun z : ℝ × ℝ ↦ (1 / 2) * Real.logb 2 (1 + z.1) * w z) (Ioi 0 ×ˢ Ioi 0) := by
    have hlog1 : IntegrableOn
        (fun y : ℝ ↦ (1 / 2) * (Real.log 2)⁻¹ * (Real.log (1 + y) *
          pdfGammaOpr N γBarC γBarSD ρ y)) (Ioi 0) :=
      (integrableOn_log_mul_pdfGammaOpr hC hSD hρ1).const_mul _
    have hfun : (fun z : ℝ × ℝ ↦ (1 / 2) * Real.logb 2 (1 + z.1) * w z) =
        fun z : ℝ × ℝ ↦ ((1 / 2) * (Real.log 2)⁻¹ * (Real.log (1 + z.1) *
          pdfGammaOpr N γBarC γBarSD ρ z.1)) * pdfGammaOprE γBarCE γBarSE z.2 := by
      ext z
      simp only [w, Real.logb]
      ring
    rw [hfun, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact hlog1.mul_prod (integrableOn_Ioi_pdfGammaOprE hCE hSE)
  have hf2_int : IntegrableOn
      (fun z : ℝ × ℝ ↦ (1 / 2) * Real.logb 2 (1 + z.2) * w z) (Ioi 0 ×ˢ Ioi 0) := by
    have hlog2_base : IntegrableOn
        (fun x : ℝ ↦ Real.log (1 + x) * pdfGammaOprE γBarCE γBarSE x) (Ioi 0) := by
      have hcongr : EqOn (fun x : ℝ ↦ Real.log (1 + x) * pdfGammaOprE γBarCE γBarSE x)
          (fun x : ℝ ↦ (1 / (γBarCE - γBarSE)) *
            (Real.log (1 + x) * Real.exp (-x / γBarCE) -
              Real.log (1 + x) * Real.exp (-x / γBarSE))) (Ioi 0) := by
        intro x hx
        dsimp only
        rw [pdfGammaOprE_of_nonneg (le_of_lt hx)]
        ring
      rw [integrableOn_congr_fun hcongr measurableSet_Ioi]
      exact ((integrableOn_Ioi_log_add_one_mul_exp_neg_div hCE).sub
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div hSE)).const_mul _
    have hlog2 : IntegrableOn
        (fun x : ℝ ↦ (1 / 2) * (Real.log 2)⁻¹ * (Real.log (1 + x) *
          pdfGammaOprE γBarCE γBarSE x)) (Ioi 0) :=
      hlog2_base.const_mul _
    have hfun : (fun z : ℝ × ℝ ↦ (1 / 2) * Real.logb 2 (1 + z.2) * w z) =
        fun z : ℝ × ℝ ↦ pdfGammaOpr N γBarC γBarSD ρ z.1 *
          ((1 / 2) * (Real.log 2)⁻¹ * (Real.log (1 + z.2) *
            pdfGammaOprE γBarCE γBarSE z.2)) := by
      ext z
      simp only [w, Real.logb]
      ring
    rw [hfun, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integrableOn_Ioi_pdfGammaOpr (N := N) hC hSD hρ1).mul_prod hlog2
  have hlt_meas : MeasurableSet {z : ℝ × ℝ | z.2 < z.1} :=
    measurableSet_lt measurable_snd measurable_fst
  have hf1_ind : IntegrableOn
      (fun z : ℝ × ℝ ↦ if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0)
      (Ioi 0 ×ˢ Ioi 0) := by
    have hEq : (fun z : ℝ × ℝ ↦ if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0) =
        {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z ↦ (1 / 2) * Real.logb 2 (1 + z.1) * w z) := by
      ext z; simp [Set.indicator_apply]
    rw [hEq]
    exact hf1_int.indicator hlt_meas
  have hf2_ind : IntegrableOn
      (fun z : ℝ × ℝ ↦ if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0)
      (Ioi 0 ×ˢ Ioi 0) := by
    have hEq : (fun z : ℝ × ℝ ↦ if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) =
        {z : ℝ × ℝ | z.2 < z.1}.indicator (fun z ↦ (1 / 2) * Real.logb 2 (1 + z.2) * w z) := by
      ext z; simp [Set.indicator_apply]
    rw [hEq]
    exact hf2_int.indicator hlt_meas
  have hcs_ind : IntegrableOn
      (fun z : ℝ × ℝ ↦ secrecyCapacity z.1 z.2 * w z) (Ioi 0 ×ˢ Ioi 0) := by
    have hEq : (fun z : ℝ × ℝ ↦ secrecyCapacity z.1 z.2 * w z) =
        fun z : ℝ × ℝ ↦
          (if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0) -
          (if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) := by
      ext z
      by_cases hz : z.2 < z.1
      · rw [secrecyCapacity_of_lt hz]; simp [hz]; ring
      · simp [secrecyCapacity_of_le (not_lt.mp hz), hz]
    rw [hEq]
    exact hf1_ind.sub hf2_ind
  have _ := hw_int
  have hsplit_lhs :
      (∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        secrecyCapacity y x * (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)) =
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), secrecyCapacity z.1 z.2 * w z := by
    symm
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod _ (by simpa [← Measure.volume_eq_prod] using hcs_ind)
  have h_sub_prod :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), secrecyCapacity z.1 z.2 * w z) =
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0) -
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) := by
    have hEq : (fun z : ℝ × ℝ ↦ secrecyCapacity z.1 z.2 * w z) =
        fun z : ℝ × ℝ ↦
          (if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0) -
          (if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) := by
      ext z
      by_cases hz : z.2 < z.1
      · rw [secrecyCapacity_of_lt hz]; simp [hz]; ring
      · simp [secrecyCapacity_of_le (not_lt.mp hz), hz]
    rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) (fun z _ ↦ congrFun hEq z)]
    exact integral_sub hf1_ind hf2_ind
  have h1_iter :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.1) * w z else 0) =
      ∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + y) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0 := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod _ (by simpa [← Measure.volume_eq_prod] using hf1_ind)
  have h2_iter :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) =
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + x) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0 := by
    rw [Measure.volume_eq_prod]
    have hsw_fun :
        (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0) ∂(volume.prod volume)) =
        ∫ u in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (if u.1 < u.2 then
            (1 / 2) * Real.logb 2 (1 + u.1) *
              (pdfGammaOpr N γBarC γBarSD ρ u.2 * pdfGammaOprE γBarCE γBarSE u.1)
          else 0) ∂(volume.prod volume) := by
      exact (setIntegral_prod_swap (μ := volume) (ν := volume) (Ioi (0 : ℝ)) (Ioi (0 : ℝ))
        (fun z : ℝ × ℝ ↦
          if z.2 < z.1 then (1 / 2) * Real.logb 2 (1 + z.2) * w z else 0)).symm
    rw [hsw_fun]
    have hsw_int : IntegrableOn
        (fun u : ℝ × ℝ ↦
          if u.1 < u.2 then
            (1 / 2) * Real.logb 2 (1 + u.1) *
              (pdfGammaOpr N γBarC γBarSD ρ u.2 * pdfGammaOprE γBarCE γBarSE u.1)
          else 0) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
      have hsw := hf2_ind.swap (μ := volume) (ν := volume)
      simpa [Function.comp_def, w, ← Measure.volume_eq_prod] using hsw
    exact setIntegral_prod _ hsw_int
  rw [hsplit_lhs, h_sub_prod, h1_iter, h2_iter]

private lemma ergodicSecrecy_part1_eq {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE)
    (hρ1 : ρ < 1) :
    (∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
      if x < y then
        (1 / 2) * Real.logb 2 (1 + y) *
          (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
      else 0) =
    ∑ n ∈ Finset.Icc 1 N,
      (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
        ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
        (γBarCE * (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) -
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE -
            expLogIntegralFactor γBarSD + harmonicExpLogFactor γBarSD γBarCE) -
          γBarSE * (expLogIntegralFactor (outdatedBranchSNR γBarC ρ n) -
            harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE -
            expLogIntegralFactor γBarSD + harmonicExpLogFactor γBarSD γBarSE)) := by
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + y) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) =
      (1 / (2 * Real.log 2)) * Real.log (1 + y) * pdfGammaOpr N γBarC γBarSD ρ y *
        ((γBarCE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarSE))) := by
    intro y hy
    have hfun : (fun x : ℝ ↦
        if x < y then
          (1 / 2) * Real.logb 2 (1 + y) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) =
        fun x : ℝ ↦ ((1 / (2 * Real.log 2)) * Real.log (1 + y) *
          pdfGammaOpr N γBarC γBarSD ρ y) *
            (if x < y then pdfGammaOprE γBarCE γBarSE x else 0) := by
      ext x
      by_cases hx : x < y
      · simp [hx, Real.logb]; ring
      · simp [hx]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ congrFun hfun x),
      integral_const_mul, integral_Ioc_zero_pdfGammaOprE hCE hSE (le_of_lt hy)]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hcongr : EqOn
      (fun y : ℝ ↦ (1 / (2 * Real.log 2)) * Real.log (1 + y) * pdfGammaOpr N γBarC γBarSD ρ y *
        ((γBarCE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarSE))))
      (fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
          ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
          (γBarCE *
              (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
                Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
                  Real.exp (-y / γBarCE)) -
                Real.log (1 + y) * Real.exp (-y / γBarSD) +
                Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarCE))) -
            γBarSE *
              (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
                Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
                  Real.exp (-y / γBarSE)) -
                Real.log (1 + y) * Real.exp (-y / γBarSD) +
                Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarSE)))))
      (Ioi 0) := by
    intro y hy
    dsimp only
    rw [pdfGammaOpr_of_nonneg (le_of_lt hy), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_sum : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun y : ℝ ↦
        (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
          ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
          (γBarCE *
              (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
                Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
                  Real.exp (-y / γBarCE)) -
                Real.log (1 + y) * Real.exp (-y / γBarSD) +
                Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarCE))) -
            γBarSE *
              (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
                Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
                  Real.exp (-y / γBarSE)) -
                Real.log (1 + y) * Real.exp (-y / γBarSD) +
                Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarSE)))))
          (Ioi 0) := by
    intro n hn
    have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    have hA : IntegrableOn (fun y : ℝ ↦ γBarCE *
        (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
          Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
            Real.exp (-y / γBarCE)) -
          Real.log (1 + y) * Real.exp (-y / γBarSD) +
          Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarCE)))) (Ioi 0) :=
      ((((integrableOn_Ioi_log_add_one_mul_exp_neg_div hg).sub
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hCE)).sub
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div hSD)).add
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE)).const_mul γBarCE
    have hB : IntegrableOn (fun y : ℝ ↦ γBarSE *
        (Real.log (1 + y) * Real.exp (-y / outdatedBranchSNR γBarC ρ n) -
          Real.log (1 + y) * (Real.exp (-y / outdatedBranchSNR γBarC ρ n) *
            Real.exp (-y / γBarSE)) -
          Real.log (1 + y) * Real.exp (-y / γBarSD) +
          Real.log (1 + y) * (Real.exp (-y / γBarSD) * Real.exp (-y / γBarSE)))) (Ioi 0) :=
      ((((integrableOn_Ioi_log_add_one_mul_exp_neg_div hg).sub
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hSE)).sub
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div hSD)).add
        (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE)).const_mul γBarSE
    exact (hA.sub hB).const_mul _
  rw [integral_finset_sum_ergodic (Finset.Icc 1 N) _ (Ioi 0) hint_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
  have hg1 := integrableOn_Ioi_log_add_one_mul_exp_neg_div hg
  have hsd1 := integrableOn_Ioi_log_add_one_mul_exp_neg_div hSD
  have hgCE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hCE
  have hsdCE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE
  have hgSE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hSE
  have hsdSE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE
  have hsubAB := integral_sub (((hg1.sub hgCE).sub hsd1).add hsdCE |>.const_mul γBarCE)
    (((hg1.sub hgSE).sub hsd1).add hsdSE |>.const_mul γBarSE)
  have haddA := integral_add ((hg1.sub hgCE).sub hsd1) hsdCE
  have hsubA1 := integral_sub (hg1.sub hgCE) hsd1
  have hsubA2 := integral_sub hg1 hgCE
  have haddB := integral_add ((hg1.sub hgSE).sub hsd1) hsdSE
  have hsubB1 := integral_sub (hg1.sub hgSE) hsd1
  have hsubB2 := integral_sub hg1 hgSE
  simp only [Pi.sub_apply, Pi.add_apply] at hsubAB haddA hsubA1 hsubA2 haddB hsubB1 hsubB2
  rw [integral_const_mul]
  congr 1
  rw [hsubAB, integral_const_mul, integral_const_mul,
    haddA, hsubA1, hsubA2, haddB, hsubB1, hsubB2,
    integral_Ioi_log_add_one_mul_exp_neg_div hg,
    integral_Ioi_log_add_one_mul_exp_neg_div hSD,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hg hCE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hg hSE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE]

private lemma ergodicSecrecy_part2_eq {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE)
    (hρ1 : ρ < 1) :
    (∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
      if x < y then
        (1 / 2) * Real.logb 2 (1 + x) *
          (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
      else 0) =
    ∑ n ∈ Finset.Icc 1 N,
      (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
        ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
        (outdatedBranchSNR γBarC ρ n *
            (harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarCE -
              harmonicExpLogFactor (outdatedBranchSNR γBarC ρ n) γBarSE) -
          γBarSD * (harmonicExpLogFactor γBarSD γBarCE -
            harmonicExpLogFactor γBarSD γBarSE)) := by
  have hinner : ∀ x ∈ Ioi (0 : ℝ),
      (∫ y in Ioi (0 : ℝ),
        if x < y then
          (1 / 2) * Real.logb 2 (1 + x) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) =
      (1 / (2 * Real.log 2)) * Real.log (1 + x) * pdfGammaOprE γBarCE γBarSE x *
        ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (outdatedBranchSNR γBarC ρ n * Real.exp (-x / outdatedBranchSNR γBarC ρ n) -
              γBarSD * Real.exp (-x / γBarSD)) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hfun : (fun y : ℝ ↦
        if x < y then
          (1 / 2) * Real.logb 2 (1 + x) *
            (pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x)
        else 0) =
        (Ioi x).indicator (fun y ↦
          ((1 / (2 * Real.log 2)) * Real.log (1 + x) * pdfGammaOprE γBarCE γBarSE x) *
            pdfGammaOpr N γBarC γBarSD ρ y) := by
      ext y
      simp only [Set.indicator_apply, mem_Ioi]
      by_cases hy : x < y
      · simp [hy, Real.logb]; ring
      · simp [hy]
    rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ congrFun hfun y),
      setIntegral_indicator measurableSet_Ioi]
    have hinter : Ioi (0 : ℝ) ∩ Ioi x = Ioi x := by
      ext y
      simp only [mem_inter_iff, mem_Ioi]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_trans hx h, h⟩⟩
    rw [hinter, integral_const_mul]
    congr 1
    have hcongr_pdf : EqOn (pdfGammaOpr N γBarC γBarSD ρ)
        (fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (Real.exp (-y / outdatedBranchSNR γBarC ρ n) - Real.exp (-y / γBarSD)))
        (Ioi x) :=
      fun y hy ↦ pdfGammaOpr_of_nonneg (le_of_lt (lt_trans hx hy))
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_pdf]
    have hint_t : ∀ n ∈ Finset.Icc 1 N,
        IntegrableOn (fun y : ℝ ↦
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (Real.exp (-y / outdatedBranchSNR γBarC ρ n) - Real.exp (-y / γBarSD)))
          (Ioi x) := by
      intro n hn
      have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
      exact (((integrableOn_Ioi_exp_neg_div hg).mono_set (Ioi_subset_Ioi hx0)).sub
        ((integrableOn_Ioi_exp_neg_div hSD).mono_set (Ioi_subset_Ioi hx0))).const_mul _
    rw [integral_finset_sum_ergodic (Finset.Icc 1 N) _ (Ioi x) hint_t]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    rw [integral_const_mul,
      integral_sub ((integrableOn_Ioi_exp_neg_div hg).mono_set (Ioi_subset_Ioi hx0))
        ((integrableOn_Ioi_exp_neg_div hSD).mono_set (Ioi_subset_Ioi hx0)),
      integral_Ioi_threshold_exp_neg_div_x hg hx0,
      integral_Ioi_threshold_exp_neg_div_x hSD hx0]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hcongr : EqOn
      (fun x : ℝ ↦ (1 / (2 * Real.log 2)) * Real.log (1 + x) * pdfGammaOprE γBarCE γBarSE x *
        ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (outdatedBranchSNR γBarC ρ n * Real.exp (-x / outdatedBranchSNR γBarC ρ n) -
              γBarSD * Real.exp (-x / γBarSD)))
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
          ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
          (outdatedBranchSNR γBarC ρ n *
              (Real.log (1 + x) *
                  (Real.exp (-x / outdatedBranchSNR γBarC ρ n) * Real.exp (-x / γBarCE)) -
                Real.log (1 + x) *
                  (Real.exp (-x / outdatedBranchSNR γBarC ρ n) * Real.exp (-x / γBarSE))) -
            γBarSD *
              (Real.log (1 + x) * (Real.exp (-x / γBarSD) * Real.exp (-x / γBarCE)) -
                Real.log (1 + x) * (Real.exp (-x / γBarSD) * Real.exp (-x / γBarSE)))))
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [pdfGammaOprE_of_nonneg (le_of_lt hx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_sum : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦
        (1 / (2 * Real.log 2)) * (1 / (γBarCE - γBarSE)) *
          ((Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
          (outdatedBranchSNR γBarC ρ n *
              (Real.log (1 + x) *
                  (Real.exp (-x / outdatedBranchSNR γBarC ρ n) * Real.exp (-x / γBarCE)) -
                Real.log (1 + x) *
                  (Real.exp (-x / outdatedBranchSNR γBarC ρ n) * Real.exp (-x / γBarSE))) -
            γBarSD *
              (Real.log (1 + x) * (Real.exp (-x / γBarSD) * Real.exp (-x / γBarCE)) -
                Real.log (1 + x) * (Real.exp (-x / γBarSD) * Real.exp (-x / γBarSE)))))
          (Ioi 0) := by
    intro n hn
    have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    have hA := ((integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hCE).sub
      (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hSE)).const_mul
      (outdatedBranchSNR γBarC ρ n)
    have hB := ((integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE).sub
      (integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE)).const_mul γBarSD
    exact (hA.sub hB).const_mul _
  rw [integral_finset_sum_ergodic (Finset.Icc 1 N) _ (Ioi 0) hint_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hg := outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
  have hgCE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hCE
  have hgSE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hg hSE
  have hsdCE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE
  have hsdSE := integrableOn_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE
  have hsubAB := integral_sub ((hgCE.sub hgSE).const_mul (outdatedBranchSNR γBarC ρ n))
    ((hsdCE.sub hsdSE).const_mul γBarSD)
  have hsub1 := integral_sub hgCE hgSE
  have hsub2 := integral_sub hsdCE hsdSE
  simp only [Pi.sub_apply] at hsubAB hsub1 hsub2
  rw [integral_const_mul]
  congr 1
  rw [hsubAB, integral_const_mul, integral_const_mul,
    hsub1, hsub2,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hg hCE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hg hSE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hSD hCE,
    integral_Ioi_log_add_one_mul_exp_neg_div_two hSD hSE]

/-- Repaired closed-form ergodic secrecy capacity (Section III.C, Eq. (14) & Appendix C):
for positive average SNRs, $\rho < 1$, $\bar{\gamma}_{ce} \neq \bar{\gamma}_{SE}$, and
distinct $g_n \neq \bar{\gamma}_{SD}$, `ergodicSecrecyCapacity` equals
`ergodicSecrecyCapacityFormula`. -/
theorem ergodicSecrecyCapacity_eq_formula {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE)
    (hρ1 : ρ < 1) (hneCE : γBarCE ≠ γBarSE)
    (hneSD : ∀ n ∈ Finset.Icc 1 N, outdatedBranchSNR γBarC ρ n ≠ γBarSD) :
    ergodicSecrecyCapacity N γBarC γBarSD γBarCE γBarSE ρ =
      ergodicSecrecyCapacityFormula N γBarC γBarSD γBarCE γBarSE ρ := by
  rw [ergodicSecrecyCapacity_eq_split hC hSD hCE hSE hρ1,
    ergodicSecrecy_part1_eq hC hSD hCE hSE hρ1,
    ergodicSecrecy_part2_eq hC hSD hCE hSE hρ1,
    ← Finset.sum_sub_distrib, ergodicSecrecyCapacityFormula_apply]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [ergodicSecrecyTerm_apply]
  have hsubCE : γBarCE - γBarSE ≠ 0 := sub_ne_zero.mpr hneCE
  have hsubSD : outdatedBranchSNR γBarC ρ n - γBarSD ≠ 0 := sub_ne_zero.mpr (hneSD n hn)
  field_simp [hsubCE, hsubSD]
  ring

/-- Explicit counterexample showing that the literal Eq. (14) expression in `arXiv:2110.11102v1`
(`ergodicSecrecyCapacityPaperFormula`, which has signs $+ (\bar{\gamma}_{ce} - \bar{\gamma}_{SD})$
and $+ (\bar{\gamma}_{SE} - g_n)$) strictly disagrees with `ergodicSecrecyCapacity` for $N = 1$,
$\bar{\gamma}_c = 2$, $\bar{\gamma}_{SD} = 1$, $\bar{\gamma}_{ce} = 2$, $\bar{\gamma}_{SE} = 1$,
$\rho = 0$ (in fact, `ergodicSecrecyCapacity` is strictly positive while the printed Eq. (14) is
strictly less than `ergodicSecrecyCapacity`). -/
theorem ergodicSecrecyPaperFormula_ne_counterexample :
    ergodicSecrecyCapacity 1 2 1 2 1 0 ≠
      ergodicSecrecyCapacityPaperFormula 1 2 1 2 1 0 := by
  have h1 : ergodicSecrecyCapacity 1 2 1 2 1 0 =
      ergodicSecrecyCapacityFormula 1 2 1 2 1 0 :=
    ergodicSecrecyCapacity_eq_formula (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by
        intro n hn
        have hn1 : n = 1 := by
          have := Finset.mem_Icc.mp hn
          omega
        subst hn1
        rw [outdatedBranchSNR_apply]
        norm_num)
  rw [h1, ergodicSecrecyCapacityFormula_apply, ergodicSecrecyCapacityPaperFormula_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [ergodicSecrecyTerm_apply, ergodicSecrecyPaperTerm_apply, outdatedBranchSNR_apply]
  norm_num only
  have hpos1 : 0 < harmonicExpLogFactor 1 2 := by
    rw [harmonicExpLogFactor_apply, expLogIntegralFactor_apply]
    have ha : (0 : ℝ) < 1 / (1 / 1 + 1 / 2) := by norm_num
    exact mul_pos (mul_pos ha (Real.exp_pos _)) (Real.expIntegralE1_pos (one_div_pos.mpr ha))
  have hpos2 : 0 < harmonicExpLogFactor 2 1 := by
    rw [harmonicExpLogFactor_apply, expLogIntegralFactor_apply]
    have ha : (0 : ℝ) < 1 / (1 / 2 + 1 / 1) := by norm_num
    exact mul_pos (mul_pos ha (Real.exp_pos _)) (Real.expIntegralE1_pos (one_div_pos.mpr ha))
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpref_pos : 0 < (1 / (2 * Real.log 2)) := div_pos zero_lt_one (by positivity)
  have hgt : 0 < (1 / (2 * Real.log 2)) *
      (2 * harmonicExpLogFactor 1 2 + 4 * harmonicExpLogFactor 2 1) :=
    mul_pos hpref_pos (by linarith)
  intro heq
  have hsub :
      1 / (2 * Real.log 2) * 1 * (↑(Nat.choose 1 1) * 1 / 1) *
          (1 * (expLogIntegralFactor 2 - expLogIntegralFactor 1) - 4 * harmonicExpLogFactor 2 2 +
            3 * harmonicExpLogFactor 1 2 + 3 * harmonicExpLogFactor 2 1 -
            2 * harmonicExpLogFactor 1 1) -
        1 / (2 * Real.log 2) * 1 * (↑(Nat.choose 1 1) * 1 / 1) *
          (1 * (expLogIntegralFactor 2 - expLogIntegralFactor 1) - 4 * harmonicExpLogFactor 2 2 +
            1 * harmonicExpLogFactor 1 2 + (-1) * harmonicExpLogFactor 2 1 -
            2 * harmonicExpLogFactor 1 1) = 0 := sub_eq_zero.mpr heq
  have hcalc :
      1 / (2 * Real.log 2) * 1 * (↑(Nat.choose 1 1) * 1 / 1) *
          (1 * (expLogIntegralFactor 2 - expLogIntegralFactor 1) - 4 * harmonicExpLogFactor 2 2 +
            3 * harmonicExpLogFactor 1 2 + 3 * harmonicExpLogFactor 2 1 -
            2 * harmonicExpLogFactor 1 1) -
        1 / (2 * Real.log 2) * 1 * (↑(Nat.choose 1 1) * 1 / 1) *
          (1 * (expLogIntegralFactor 2 - expLogIntegralFactor 1) - 4 * harmonicExpLogFactor 2 2 +
            1 * harmonicExpLogFactor 1 2 + (-1) * harmonicExpLogFactor 2 1 -
            2 * harmonicExpLogFactor 1 1) =
        (1 / (2 * Real.log 2)) *
          (2 * harmonicExpLogFactor 1 2 + 4 * harmonicExpLogFactor 2 1) := by
    simp only [Nat.choose_self, Nat.cast_one]
    ring
  linarith

/-- Joint non-vacuity check on non-degenerate parameters ($N = 2$, $\bar{\gamma}_c = 3$,
$\bar{\gamma}_{SD} = 3/2$, $\bar{\gamma}_{ce} = 5/2$, $\bar{\gamma}_{SE} = 6/5$, $\rho = 1/2$):
every standing hypothesis of the closed-form non-zero secrecy capacity, repaired outage, and
repaired ergodic capacity theorems holds simultaneously with $\int_0^\infty f_{\gamma_{opr}} = 1$
and $\int_0^\infty f_{\gamma_{opr,e}} = 1$. -/
theorem ergodicSecrecyCapacity_joint_nonvacuity_example :
    (∫ γ in Ioi (0 : ℝ), pdfGammaOpr 2 3 (3 / 2) (1 / 2) γ = 1) ∧
    (∫ γ in Ioi (0 : ℝ), pdfGammaOprE (5 / 2) (6 / 5) γ = 1) ∧
    (ergodicSecrecyCapacity 2 3 (3 / 2) (5 / 2) (6 / 5) (1 / 2) =
      ergodicSecrecyCapacityFormula 2 3 (3 / 2) (5 / 2) (6 / 5) (1 / 2)) := by
  have hneSD : ∀ n ∈ Finset.Icc 1 2, outdatedBranchSNR 3 (1 / 2) n ≠ (3 / 2 : ℝ) := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hn2⟩
    interval_cases n <;> rw [outdatedBranchSNR_apply] <;> norm_num
  refine ⟨?_, ?_, ?_⟩
  · exact integral_Ioi_pdfGammaOpr_eq_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hneSD
  · exact integral_Ioi_pdfGammaOprE_eq_one (by norm_num) (by norm_num) (by norm_num)
  · exact ergodicSecrecyCapacity_eq_formula (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hneSD

end

end Papers.arxiv_2110_11102
