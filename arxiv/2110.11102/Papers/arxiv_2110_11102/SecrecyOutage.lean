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

public import Papers.arxiv_2110_11102.Defs
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Closed-Form Non-Zero Secrecy Capacity and Secrecy Outage Probability (`arXiv:2110.11102`)

This module formalizes Section III.A (Appendix A) and Section III.B (Appendix B) of
Shahla Mohsenifard, *Physical Layer Security in Relay Networks with Outdated Relay Selection*
(`arXiv:2110.11102v1`), including:

- The closed-form analytical expression `probNonZeroSecrecyFormula` (Eq. (9)) and its full proof
  from `probNonZeroSecrecy` (Eq. (6)) via Fubini / iterated integration (Appendix A).
- The closed-form analytical expression `secrecyOutageProbFormula` (repaired Eq. (11) with the
  exact threshold factor $2^{2 R_s}$ matching $C_s = \frac{1}{2}\log_2\frac{1+\gamma_{opr}}
  {1+\gamma_{opr,e}}$) and its proof from `secrecyOutageProb` (Eq. (10)) via Appendix B.
- The paper's literal Eq. (11) expression `secrecyOutageProbPaperFormula` (with $2^{R_s}$ instead
  of $2^{2 R_s}$) and concrete counterexamples proving that Eq. (11) as printed disagrees with
  $p(C_s < R_s)$.

## Main declarations
- `Papers.arxiv_2110_11102.probNonZeroSecrecyFormula`
- `Papers.arxiv_2110_11102.probNonZeroSecrecy_eq_formula`
- `Papers.arxiv_2110_11102.secrecyOutageProbFormula`
- `Papers.arxiv_2110_11102.secrecyOutageProbPaperFormula`
- `Papers.arxiv_2110_11102.secrecyOutageProb_eq_formula`
-/

@[expose] public section

namespace Papers.arxiv_2110_11102

open MeasureTheory Set
open scoped BigOperators

noncomputable section

/-- Closed-form analytical expression for the probability of non-zero secrecy capacity
$p(C_s > 0)$ from Section III.A, Eq. (9). -/
def probNonZeroSecrecyFormula (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N,
    (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
      (1 - (1 / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
        ((γBarCE / (γBarCE - γBarSE)) *
            (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
              1 / (1 / γBarSD + 1 / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) *
            (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE) -
              1 / (1 / γBarSD + 1 / γBarSE))))

lemma probNonZeroSecrecyFormula_def :
    probNonZeroSecrecyFormula = fun (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) ↦
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
          (1 - (1 / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
            ((γBarCE / (γBarCE - γBarSE)) *
                (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
                  1 / (1 / γBarSD + 1 / γBarCE)) -
              (γBarSE / (γBarCE - γBarSE)) *
                (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE) -
                  1 / (1 / γBarSD + 1 / γBarSE)))) := rfl

lemma probNonZeroSecrecyFormula_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ : ℝ) :
    probNonZeroSecrecyFormula N γBarC γBarSD γBarCE γBarSE ρ =
      ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
          (1 - (1 / (outdatedBranchSNR γBarC ρ n - γBarSD)) *
            ((γBarCE / (γBarCE - γBarSE)) *
                (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
                  1 / (1 / γBarSD + 1 / γBarCE)) -
              (γBarSE / (γBarCE - γBarSE)) *
                (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE) -
                  1 / (1 / γBarSD + 1 / γBarSE)))) := rfl

/-- Single-summand helper for the closed-form secrecy outage probability Eq. (11). -/
def secrecyOutageTerm (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ p2 : ℝ) (n : ℕ) : ℝ :=
  (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
    ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
    (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
        (1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
          1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE)) -
      γBarSD * Real.exp ((1 - p2) / γBarSD) *
        (1 / (p2 / γBarSD + 1 / γBarCE) - 1 / (p2 / γBarSD + 1 / γBarSE)))

lemma secrecyOutageTerm_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ p2 : ℝ) (n : ℕ) :
    secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ p2 n =
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
        ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
        (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
            (1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
              1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE)) -
          γBarSD * Real.exp ((1 - p2) / γBarSD) *
            (1 / (p2 / γBarSD + 1 / γBarCE) - 1 / (p2 / γBarSD + 1 / γBarSE))) := rfl

/-- Repaired closed-form analytical expression for the secrecy outage probability
$p_{out}(R_s) = p(C_s < R_s)$ from Section III.B, Eq. (11), replacing the missing factor of $2$
in the exponent $2^{R_s}$ with $2^{2 R_s}$ so it matches $C_s = \frac{1}{2}\log_2(\cdots)$. -/
def secrecyOutageProbFormula (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.Icc 1 N, secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ ((2 : ℝ) ^ (2 * Rs)) n

lemma secrecyOutageProbFormula_def :
    secrecyOutageProbFormula = fun (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) ↦
      1 - ∑ n ∈ Finset.Icc 1 N,
        secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ ((2 : ℝ) ^ (2 * Rs)) n := rfl

lemma secrecyOutageProbFormula_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) :
    secrecyOutageProbFormula N γBarC γBarSD γBarCE γBarSE ρ Rs =
      1 - ∑ n ∈ Finset.Icc 1 N,
        secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ ((2 : ℝ) ^ (2 * Rs)) n := rfl

/-- Literal Eq. (11) expression printed in the paper (with $2^{R_s}$ instead of $2^{2 R_s}$). -/
def secrecyOutageProbPaperFormula (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) : ℝ :=
  1 - ∑ n ∈ Finset.Icc 1 N, secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ ((2 : ℝ) ^ Rs) n

lemma secrecyOutageProbPaperFormula_apply (N : ℕ) (γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ) :
    secrecyOutageProbPaperFormula N γBarC γBarSD γBarCE γBarSE ρ Rs =
      1 - ∑ n ∈ Finset.Icc 1 N,
        secrecyOutageTerm N γBarC γBarSD γBarCE γBarSE ρ ((2 : ℝ) ^ Rs) n := rfl

private lemma integral_Ioc_zero_exp_neg_div {α y : ℝ} (hα : 0 < α) (hy : 0 ≤ y) :
    ∫ x in Ioc (0 : ℝ) y, Real.exp (-x / α) = α * (1 - Real.exp (-y / α)) := by
  have hf : ∀ x ∈ uIcc (0 : ℝ) y,
      HasDerivAt (fun t : ℝ ↦ -α * Real.exp (-t / α)) (Real.exp (-x / α)) x := by
    intro x _
    have hd : HasDerivAt (fun t : ℝ ↦ -t / α) (-α⁻¹) x := by
      simpa [neg_div] using ((hasDerivAt_id x).neg.div_const α)
    have hcomp := ((Real.hasDerivAt_exp (-x / α)).comp x hd).const_mul (-α)
    have hval : -α * (Real.exp (-x / α) * -α⁻¹) = Real.exp (-x / α) := by
      field_simp [hα.ne']
    rw [hval] at hcomp
    exact hcomp
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-x / α)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hy]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf (hcont.intervalIntegrable 0 y)]
  have hzero : -(0 : ℝ) / α = 0 := by simp
  rw [hzero, Real.exp_zero]
  ring

private lemma integral_Ioi_exp_neg_div_mul_exp_neg_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ y in Ioi (0 : ℝ), Real.exp (-y / a) * (1 - Real.exp (-y / b)) =
      a - 1 / (1 / a + 1 / b) := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y / a) * (1 - Real.exp (-y / b))) =
      fun y : ℝ ↦ Real.exp (-y / a) - Real.exp (-y / (1 / (1 / a + 1 / b))) := by
    ext y
    have harg : -y / (1 / (1 / a + 1 / b)) = -y / a + -y / b := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [mul_sub, mul_one, ← Real.exp_add, harg]
  have hab : 0 < 1 / (1 / a + 1 / b) :=
    div_pos zero_lt_one (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ congrFun hfun y),
    integral_sub (integrableOn_Ioi_exp_neg_div ha) (integrableOn_Ioi_exp_neg_div hab),
    integral_Ioi_exp_neg_div ha, integral_Ioi_exp_neg_div hab]

private lemma integrableOn_Ioi_exp_neg_div_mul_exp_neg_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y / a) * (1 - Real.exp (-y / b))) (Ioi 0) := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y / a) * (1 - Real.exp (-y / b))) =
      fun y : ℝ ↦ Real.exp (-y / a) - Real.exp (-y / (1 / (1 / a + 1 / b))) := by
    ext y
    have harg : -y / (1 / (1 / a + 1 / b)) = -y / a + -y / b := by
      field_simp [ha.ne', hb.ne']
      ring
    rw [mul_sub, mul_one, ← Real.exp_add, harg]
  have hab : 0 < 1 / (1 / a + 1 / b) :=
    div_pos zero_lt_one (add_pos (one_div_pos.mpr ha) (one_div_pos.mpr hb))
  rw [integrableOn_congr_fun (fun y _ ↦ congrFun hfun y) measurableSet_Ioi]
  exact (integrableOn_Ioi_exp_neg_div ha).sub (integrableOn_Ioi_exp_neg_div hab)

private lemma integrableOn_finset_sum_Ioi {ι : Type*} (s : Finset ι)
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

private lemma integral_finset_sum_Ioi {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (t : Set ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) t) :
    (∫ x in t, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in t, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : IntegrableOn (f a) t := hf a (Finset.mem_insert_self a s)
    have h2 : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) t :=
      integrableOn_finset_sum_Ioi s f t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Closed-form probability of non-zero secrecy capacity (Section III.A, Eq. (9) & Appendix A):
under positive average SNRs, $\rho < 1$, $\bar{\gamma}_{ce} \neq \bar{\gamma}_{SE}$,
and distinct $g_n \neq \bar{\gamma}_{SD}$, `probNonZeroSecrecy` equals `probNonZeroSecrecyFormula`.
-/
theorem probNonZeroSecrecy_eq_formula {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE)
    (hρ1 : ρ < 1) (hneCE : γBarCE ≠ γBarSE)
    (hneSD : ∀ n ∈ Finset.Icc 1 N, outdatedBranchSNR γBarC ρ n ≠ γBarSD) :
    probNonZeroSecrecy N γBarC γBarSD γBarCE γBarSE ρ =
      probNonZeroSecrecyFormula N γBarC γBarSD γBarCE γBarSE ρ := by
  rw [probNonZeroSecrecy_apply, probNonZeroSecrecyFormula_apply]
  have hinner : ∀ y ∈ Ioi (0 : ℝ),
      (∫ x in Ioi (0 : ℝ),
        if x < y then pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x else 0) =
      pdfGammaOpr N γBarC γBarSD ρ y *
        ((γBarCE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarSE))) := by
    intro y hy
    have hy0 : 0 ≤ y := le_of_lt hy
    have hsplit : Ioi (0 : ℝ) ∩ Iio y = Ioo (0 : ℝ) y := by
      ext x; simp
    have hIoo : (∫ x in Ioi (0 : ℝ),
        if x < y then pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x else 0) =
        ∫ x in Ioo (0 : ℝ) y,
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x := by
      have hInd : (fun x : ℝ ↦
          if x < y then pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x else 0) =
          (Iio y).indicator
            (fun x ↦ pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x) := by
        ext x
        simp [Set.indicator_apply]
      rw [hInd, setIntegral_indicator measurableSet_Iio, hsplit]
    have hIoc : ∫ x in Ioo (0 : ℝ) y,
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x =
        ∫ x in Ioc (0 : ℝ) y,
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x :=
      setIntegral_congr_set Ioo_ae_eq_Ioc
    rw [hIoo, hIoc, integral_const_mul]
    have hcongr : EqOn (pdfGammaOprE γBarCE γBarSE)
        (fun x : ℝ ↦ (1 / (γBarCE - γBarSE)) * (Real.exp (-x / γBarCE) - Real.exp (-x / γBarSE)))
        (Ioc 0 y) :=
      fun x hx ↦ pdfGammaOprE_of_nonneg (le_of_lt hx.1)
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_const_mul]
    have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / γBarCE)) (Ioc 0 y) :=
      (Continuous.integrableOn_Ioc (by fun_prop))
    have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-x / γBarSE)) (Ioc 0 y) :=
      (Continuous.integrableOn_Ioc (by fun_prop))
    rw [integral_sub hint1 hint2,
      integral_Ioc_zero_exp_neg_div hCE hy0,
      integral_Ioc_zero_exp_neg_div hSE hy0]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner]
  have hcongr : EqOn
      (fun y : ℝ ↦ pdfGammaOpr N γBarC γBarSD ρ y *
        ((γBarCE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) * (1 - Real.exp (-y / γBarSE))))
      (fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          ((γBarCE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarCE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarCE))) -
            (γBarSE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarSE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarSE)))))
      (Ioi 0) := by
    intro y hy
    dsimp only
    rw [pdfGammaOpr_of_nonneg (le_of_lt hy), Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint_sum : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun y : ℝ ↦
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          ((γBarCE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarCE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarCE))) -
            (γBarSE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarSE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarSE))))) (Ioi 0) := by
    intro n hn
    have hg : 0 < outdatedBranchSNR γBarC ρ n :=
      outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    have h1 := ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hCE)).const_mul (γBarCE / (γBarCE - γBarSE))
    have h2 := ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hSE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hSE)).const_mul (γBarSE / (γBarCE - γBarSE))
    exact (h1.sub h2).const_mul _
  rw [integral_finset_sum_Ioi (Finset.Icc 1 N) _ (Ioi 0) hint_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hg : 0 < outdatedBranchSNR γBarC ρ n :=
    outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
  have h1 : IntegrableOn (fun y : ℝ ↦ (γBarCE / (γBarCE - γBarSE)) *
      (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarCE)) -
        Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarCE)))) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hCE)).const_mul (γBarCE / (γBarCE - γBarSE))
  have h2 : IntegrableOn (fun y : ℝ ↦ (γBarSE / (γBarCE - γBarSE)) *
      (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarSE)) -
        Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarSE)))) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hSE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hSE)).const_mul (γBarSE / (γBarCE - γBarSE))
  have hint_n :
      (∫ y in Ioi (0 : ℝ),
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
          ((γBarCE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarCE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarCE))) -
            (γBarSE / (γBarCE - γBarSE)) *
              (Real.exp (-y / outdatedBranchSNR γBarC ρ n) * (1 - Real.exp (-y / γBarSE)) -
                Real.exp (-y / γBarSD) * (1 - Real.exp (-y / γBarSE))))) =
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
        ((γBarCE / (γBarCE - γBarSE)) *
            ((outdatedBranchSNR γBarC ρ n - 1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE)) -
              (γBarSD - 1 / (1 / γBarSD + 1 / γBarCE))) -
          (γBarSE / (γBarCE - γBarSE)) *
            ((outdatedBranchSNR γBarC ρ n - 1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE)) -
              (γBarSD - 1 / (1 / γBarSD + 1 / γBarSE)))) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_sub (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hCE)
        (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hCE),
      integral_sub (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hg hSE)
        (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div hSD hSE),
      integral_Ioi_exp_neg_div_mul_exp_neg_div hg hCE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div hSD hCE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div hg hSE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div hSD hSE]
  rw [hint_n]
  have hsub1 : γBarCE - γBarSE ≠ 0 := sub_ne_zero.mpr hneCE
  have hsub2 : outdatedBranchSNR γBarC ρ n - γBarSD ≠ 0 := sub_ne_zero.mpr (hneSD n hn)
  have h_id :
      ((γBarCE / (γBarCE - γBarSE)) *
          ((outdatedBranchSNR γBarC ρ n - 1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE)) -
            (γBarSD - 1 / (1 / γBarSD + 1 / γBarCE))) -
        (γBarSE / (γBarCE - γBarSE)) *
          ((outdatedBranchSNR γBarC ρ n - 1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE)) -
            (γBarSD - 1 / (1 / γBarSD + 1 / γBarSE)))) =
      (outdatedBranchSNR γBarC ρ n - γBarSD) -
        ((γBarCE / (γBarCE - γBarSE)) *
            (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
              1 / (1 / γBarSD + 1 / γBarCE)) -
          (γBarSE / (γBarCE - γBarSE)) *
            (1 / (1 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE) -
              1 / (1 / γBarSD + 1 / γBarSE))) := by
    field_simp [hsub1]
    ring
  rw [h_id]
  field_simp [hsub2]

private lemma integral_Ioi_threshold_exp_neg_div {a p2 x : ℝ} (ha : 0 < a) (hp2 : 0 ≤ p2)
    (hx : 0 ≤ x) :
    ∫ y in Ioi (p2 * (1 + x) - 1), Real.exp (-y / a) =
      a * Real.exp ((1 - p2) / a) * Real.exp (-(p2 / a) * x) := by
  have hfun : (fun y : ℝ ↦ Real.exp (-y / a)) = fun y : ℝ ↦ Real.exp ((-a⁻¹) * y) := by
    ext y; ring_nf
  rw [hfun, integral_exp_mul_Ioi (neg_lt_zero.mpr (inv_pos.mpr ha)) (p2 * (1 + x) - 1)]
  have harg : (-a⁻¹) * (p2 * (1 + x) - 1) = (1 - p2) / a + -(p2 / a) * x := by
    field_simp [ha.ne']
    ring
  rw [harg, Real.exp_add]
  have _ := hx
  have _ := hp2
  field_simp [ha.ne']

private lemma integral_Ioi_exp_neg_div_mul_exp_neg_div_scale {a p2 b : ℝ}
    (ha : 0 < a) (hp2 : 0 < p2) (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(p2 / a) * x) * Real.exp (-x / b) =
      1 / (p2 / a + 1 / b) := by
  have hrate : 0 < p2 / a + 1 / b := add_pos (div_pos hp2 ha) (one_div_pos.mpr hb)
  have hfun : (fun x : ℝ ↦ Real.exp (-(p2 / a) * x) * Real.exp (-x / b)) =
      fun x : ℝ ↦ Real.exp (-(p2 / a + 1 / b) * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun, integral_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0]
  have hzero : -(p2 / a + 1 / b) * 0 = 0 := by ring
  rw [hzero, Real.exp_zero]
  field_simp [ha.ne', hb.ne']

private lemma integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale {a p2 b : ℝ}
    (ha : 0 < a) (hp2 : 0 < p2) (hb : 0 < b) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(p2 / a) * x) * Real.exp (-x / b)) (Ioi 0) := by
  have hrate : 0 < p2 / a + 1 / b := add_pos (div_pos hp2 ha) (one_div_pos.mpr hb)
  have hfun : (fun x : ℝ ↦ Real.exp (-(p2 / a) * x) * Real.exp (-x / b)) =
      fun x : ℝ ↦ Real.exp (-(p2 / a + 1 / b) * x) := by
    ext x
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hfun]
  exact integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hrate) 0

private lemma integrableOn_prod_pdfGammaOpr_pdfGammaOprE {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ : ℝ}
    (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE) (hρ1 : ρ < 1) :
    IntegrableOn (fun z : ℝ × ℝ ↦
        pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2)
      (Ioi 0 ×ˢ Ioi 0) := by
  have hf1 : IntegrableOn (pdfGammaOpr N γBarC γBarSD ρ) (Ioi 0) :=
    integrableOn_Ioi_pdfGammaOpr hC hSD hρ1
  have hf2 : IntegrableOn (pdfGammaOprE γBarCE γBarSE) (Ioi 0) :=
    integrableOn_Ioi_pdfGammaOprE hCE hSE
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf1.mul_prod hf2

/-- Repaired closed-form secrecy outage probability (Section III.B, Eq. (11) & Appendix B):
for $N \ge 1$, $R_s > 0$, positive average SNRs, $\rho < 1$, $\bar{\gamma}_{ce} \neq
\bar{\gamma}_{SE}$, and distinct $g_n \neq \bar{\gamma}_{SD}$, `secrecyOutageProb` equals
`secrecyOutageProbFormula`. -/
theorem secrecyOutageProb_eq_formula {N : ℕ} {γBarC γBarSD γBarCE γBarSE ρ Rs : ℝ}
    (hN : 1 ≤ N) (hC : 0 < γBarC) (hSD : 0 < γBarSD) (hCE : 0 < γBarCE) (hSE : 0 < γBarSE)
    (hρ1 : ρ < 1) (hRs : 0 < Rs) (hneCE : γBarCE ≠ γBarSE)
    (hneSD : ∀ n ∈ Finset.Icc 1 N, outdatedBranchSNR γBarC ρ n ≠ γBarSD) :
    secrecyOutageProb N γBarC γBarSD γBarCE γBarSE ρ Rs =
      secrecyOutageProbFormula N γBarC γBarSD γBarCE γBarSE ρ Rs := by
  rw [secrecyOutageProb_apply, secrecyOutageProbFormula_apply]
  set p2 : ℝ := (2 : ℝ) ^ (2 * Rs)
  have hp2_gt : (1 : ℝ) < p2 := Real.one_lt_rpow (by norm_num) (by linarith)
  have hp2_pos : 0 < p2 := by linarith
  have hp2_nn : 0 ≤ p2 := le_of_lt hp2_pos
  have hprod_int : IntegrableOn (fun z : ℝ × ℝ ↦
      pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2)
      (Ioi 0 ×ˢ Ioi 0) :=
    integrableOn_prod_pdfGammaOpr_pdfGammaOprE hC hSD hCE hSE hρ1
  have hcond_meas : MeasurableSet {z : ℝ × ℝ | secrecyCapacity z.1 z.2 < Rs} := by
    have hmeas1 : Measurable (fun z : ℝ × ℝ ↦ secrecyCapacity z.1 z.2) := by
      rw [secrecyCapacity_def]
      refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
      refine Measurable.mul measurable_const (Measurable.sub ?_ ?_)
      · exact ((Real.measurable_log.comp (measurable_const.add measurable_fst)).div_const _)
      · exact ((Real.measurable_log.comp (measurable_const.add measurable_snd)).div_const _)
    exact hmeas1 measurableSet_Iio
  have hsub_int : IntegrableOn (fun z : ℝ × ℝ ↦
      if secrecyCapacity z.1 z.2 < Rs then
        pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
      else 0) (Ioi 0 ×ˢ Ioi 0) := by
    have hEq : (fun z : ℝ × ℝ ↦
        if secrecyCapacity z.1 z.2 < Rs then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0) =
        {z : ℝ × ℝ | secrecyCapacity z.1 z.2 < Rs}.indicator
          (fun z : ℝ × ℝ ↦
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2) := by
      ext z
      simp [Set.indicator_apply]
    rw [hEq]
    exact hprod_int.indicator hcond_meas
  have h_all_eq :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2) = 1 := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul,
      integral_Ioi_pdfGammaOpr_eq_one hN hC hSD hρ1 hneSD,
      integral_Ioi_pdfGammaOprE_eq_one hCE hSE hneCE, mul_one]
  have h_split_prod :
      (∫ y in Ioi (0 : ℝ), ∫ x in Ioi (0 : ℝ),
        if secrecyCapacity y x < Rs then
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
        else 0) =
      ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if secrecyCapacity z.1 z.2 < Rs then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0 := by
    symm
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod _ (by simpa [← Measure.volume_eq_prod] using hsub_int)
  have hnot_int : IntegrableOn (fun z : ℝ × ℝ ↦
      if ¬ (secrecyCapacity z.1 z.2 < Rs) then
        pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
      else 0) (Ioi 0 ×ˢ Ioi 0) := by
    have hEq : (fun z : ℝ × ℝ ↦
        if ¬ (secrecyCapacity z.1 z.2 < Rs) then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0) =
        {z : ℝ × ℝ | secrecyCapacity z.1 z.2 < Rs}ᶜ.indicator
          (fun z : ℝ × ℝ ↦
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2) := by
      ext z
      simp [Set.indicator_apply]
    rw [hEq]
    exact hprod_int.indicator hcond_meas.compl
  have h_compl_eq :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if secrecyCapacity z.1 z.2 < Rs then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0) =
      1 - ∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if ¬ (secrecyCapacity z.1 z.2 < Rs) then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0 := by
    have hadd : (fun z : ℝ × ℝ ↦
        pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2) =
        (fun z : ℝ × ℝ ↦
          (if secrecyCapacity z.1 z.2 < Rs then
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
          else 0) +
          (if ¬ (secrecyCapacity z.1 z.2 < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
          else 0)) := by
      ext z
      by_cases hz : secrecyCapacity z.1 z.2 < Rs <;> simp [hz]
    have hsum := congrArg (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), · z) hadd
    dsimp only at hsum
    rw [h_all_eq, integral_add hsub_int hnot_int] at hsum
    linarith
  rw [h_split_prod, h_compl_eq]
  congr 1
  have hnot_swap :
      (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
        if ¬ (secrecyCapacity z.1 z.2 < Rs) then
          pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
        else 0) =
      ∫ x in Ioi (0 : ℝ), ∫ y in Ioi (0 : ℝ),
        if ¬ (secrecyCapacity y x < Rs) then
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
        else 0 := by
    rw [Measure.volume_eq_prod]
    have hsw_fun :
        (∫ z in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (if ¬ (secrecyCapacity z.1 z.2 < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
          else 0) ∂(volume.prod volume)) =
        ∫ w in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ),
          (if ¬ (secrecyCapacity w.2 w.1 < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ w.2 * pdfGammaOprE γBarCE γBarSE w.1
          else 0) ∂(volume.prod volume) := by
      exact (setIntegral_prod_swap (μ := volume) (ν := volume) (Ioi (0 : ℝ)) (Ioi (0 : ℝ))
        (fun z : ℝ × ℝ ↦
          if ¬ (secrecyCapacity z.1 z.2 < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ z.1 * pdfGammaOprE γBarCE γBarSE z.2
          else 0)).symm
    rw [hsw_fun]
    have hsw_int : IntegrableOn
        (fun w : ℝ × ℝ ↦
          if ¬ (secrecyCapacity w.2 w.1 < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ w.2 * pdfGammaOprE γBarCE γBarSE w.1
          else 0) (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) (volume.prod volume) := by
      have hsw := hnot_int.swap (μ := volume) (ν := volume)
      simpa [Function.comp_def, ← Measure.volume_eq_prod] using hsw
    exact setIntegral_prod _ hsw_int
  rw [hnot_swap]
  have hinner_out : ∀ x ∈ Ioi (0 : ℝ),
      (∫ y in Ioi (0 : ℝ),
        if ¬ (secrecyCapacity y x < Rs) then
          pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
        else 0) =
      pdfGammaOprE γBarCE γBarSE x *
        ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
                Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) -
              γBarSD * Real.exp ((1 - p2) / γBarSD) * Real.exp (-(p2 / γBarSD) * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := le_of_lt hx
    have hthresh_pos : 0 < p2 * (1 + x) - 1 := by nlinarith
    have hcongr_in : EqOn
        (fun y : ℝ ↦
          if ¬ (secrecyCapacity y x < Rs) then
            pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x
          else 0)
        (fun y : ℝ ↦
          (Ici (p2 * (1 + x) - 1)).indicator
            (fun y : ℝ ↦ pdfGammaOpr N γBarC γBarSD ρ y * pdfGammaOprE γBarCE γBarSE x) y)
        (Ioi 0) := by
      intro y hy
      simp only [Set.indicator_apply, mem_Ici]
      by_cases hcond : secrecyCapacity y x < Rs
      · have hlt : y < p2 * (1 + x) - 1 := (secrecyCapacity_lt_iff hx0 hRs).mp hcond
        simp [hcond, not_le.mpr hlt]
      · have hge : p2 * (1 + x) - 1 ≤ y :=
          not_lt.mp fun hlt ↦ hcond ((secrecyCapacity_lt_iff hx0 hRs).mpr hlt)
        simp [hcond, hge]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_in,
      setIntegral_indicator measurableSet_Ici]
    have hinter : Ioi (0 : ℝ) ∩ Ici (p2 * (1 + x) - 1) = Ici (p2 * (1 + x) - 1) := by
      ext y
      simp only [mem_inter_iff, mem_Ioi, mem_Ici]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hthresh_pos h, h⟩⟩
    rw [hinter, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_mul_const]
    have hcongr_pdf : EqOn (pdfGammaOpr N γBarC γBarSD ρ)
        (fun y : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (Real.exp (-y / outdatedBranchSNR γBarC ρ n) - Real.exp (-y / γBarSD)))
        (Ioi (p2 * (1 + x) - 1)) :=
      fun y hy ↦ pdfGammaOpr_of_nonneg (le_of_lt (lt_trans hthresh_pos hy))
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_pdf]
    have hint_t : ∀ n ∈ Finset.Icc 1 N,
        IntegrableOn (fun y : ℝ ↦
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (Real.exp (-y / outdatedBranchSNR γBarC ρ n) - Real.exp (-y / γBarSD)))
          (Ioi (p2 * (1 + x) - 1)) := by
      intro n hn
      have hg : 0 < outdatedBranchSNR γBarC ρ n :=
        outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
      have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / outdatedBranchSNR γBarC ρ n))
          (Ioi (p2 * (1 + x) - 1)) :=
        (integrableOn_Ioi_exp_neg_div hg).mono_set (Ioi_subset_Ioi (le_of_lt hthresh_pos))
      have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / γBarSD))
          (Ioi (p2 * (1 + x) - 1)) :=
        (integrableOn_Ioi_exp_neg_div hSD).mono_set (Ioi_subset_Ioi (le_of_lt hthresh_pos))
      exact (h1.sub h2).const_mul _
    rw [integral_finset_sum_Ioi (Finset.Icc 1 N) _ (Ioi (p2 * (1 + x) - 1)) hint_t, mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hg : 0 < outdatedBranchSNR γBarC ρ n :=
      outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    have h1 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / outdatedBranchSNR γBarC ρ n))
        (Ioi (p2 * (1 + x) - 1)) :=
      (integrableOn_Ioi_exp_neg_div hg).mono_set (Ioi_subset_Ioi (le_of_lt hthresh_pos))
    have h2 : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / γBarSD))
        (Ioi (p2 * (1 + x) - 1)) :=
      (integrableOn_Ioi_exp_neg_div hSD).mono_set (Ioi_subset_Ioi (le_of_lt hthresh_pos))
    rw [integral_const_mul, integral_sub h1 h2,
      integral_Ioi_threshold_exp_neg_div hg hp2_nn hx0,
      integral_Ioi_threshold_exp_neg_div hSD hp2_nn hx0]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner_out]
  have hcongr_out : EqOn
      (fun x : ℝ ↦ pdfGammaOprE γBarCE γBarSE x *
        ∑ n ∈ Finset.Icc 1 N,
          (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) / (outdatedBranchSNR γBarC ρ n - γBarSD) *
            (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
                Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) -
              γBarSD * Real.exp ((1 - p2) / γBarSD) * Real.exp (-(p2 / γBarSD) * x)))
      (fun x : ℝ ↦ ∑ n ∈ Finset.Icc 1 N,
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
          ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
          (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
              (Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarSE)) -
            γBarSD * Real.exp ((1 - p2) / γBarSD) *
              (Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarSE))))
      (Ioi 0) := by
    intro x hx
    dsimp only
    rw [pdfGammaOprE_of_nonneg (le_of_lt hx), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr_out]
  have hint_out : ∀ n ∈ Finset.Icc 1 N,
      IntegrableOn (fun x : ℝ ↦
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
          ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
          (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
              (Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarSE)) -
            γBarSD * Real.exp ((1 - p2) / γBarSD) *
              (Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarSE)))) (Ioi 0) := by
    intro n hn
    have hg : 0 < outdatedBranchSNR γBarC ρ n :=
      outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
    have h1 := ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hSE)).const_mul
        (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n))
    have h2 := ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hSE)).const_mul
        (γBarSD * Real.exp ((1 - p2) / γBarSD))
    exact (h1.sub h2).const_mul _
  rw [integral_finset_sum_Ioi (Finset.Icc 1 N) _ (Ioi 0) hint_out]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hg : 0 < outdatedBranchSNR γBarC ρ n :=
    outdatedBranchSNR_pos hC hρ1 (Finset.mem_Icc.mp hn).1
  have h1 : IntegrableOn (fun x : ℝ ↦
      outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
        (Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarCE) -
          Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarSE))) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hSE)).const_mul _
  have h2 : IntegrableOn (fun x : ℝ ↦
      γBarSD * Real.exp ((1 - p2) / γBarSD) *
        (Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarCE) -
          Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarSE))) (Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hCE).sub
      (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hSE)).const_mul _
  have hint_fn :
      (∫ x in Ioi (0 : ℝ),
        (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
          ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
          (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
              (Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / outdatedBranchSNR γBarC ρ n) * x) * Real.exp (-x / γBarSE)) -
            γBarSD * Real.exp ((1 - p2) / γBarSD) *
              (Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarCE) -
                Real.exp (-(p2 / γBarSD) * x) * Real.exp (-x / γBarSE)))) =
      (Nat.choose N n : ℝ) * (-1 : ℝ) ^ (n - 1) *
        ((1 / (γBarCE - γBarSE)) * (1 / (outdatedBranchSNR γBarC ρ n - γBarSD))) *
        (outdatedBranchSNR γBarC ρ n * Real.exp ((1 - p2) / outdatedBranchSNR γBarC ρ n) *
            (1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarCE) -
              1 / (p2 / outdatedBranchSNR γBarC ρ n + 1 / γBarSE)) -
          γBarSD * Real.exp ((1 - p2) / γBarSD) *
            (1 / (p2 / γBarSD + 1 / γBarCE) - 1 / (p2 / γBarSD + 1 / γBarSE))) := by
    rw [integral_const_mul]
    congr 1
    rw [integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_sub (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hCE)
        (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hSE),
      integral_sub (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hCE)
        (integrableOn_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hSE),
      integral_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hCE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div_scale hg hp2_pos hSE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hCE,
      integral_Ioi_exp_neg_div_mul_exp_neg_div_scale hSD hp2_pos hSE]
  rw [secrecyOutageTerm_apply]
  exact hint_fn

/-- Explicit counterexample showing that the literal Eq. (11) expression in `arXiv:2110.11102v1`
(`secrecyOutageProbPaperFormula`, which uses $2^{R_s}$ instead of $2^{2 R_s}$) strictly disagrees
with `secrecyOutageProb` for $N = 1$, $\bar{\gamma}_c = 2$, $\bar{\gamma}_{SD} = 1$,
$\bar{\gamma}_{ce} = 2$, $\bar{\gamma}_{SE} = 1$, $\rho = 0$, $R_s = 1$. -/
theorem secrecyOutageProbPaperFormula_ne_secrecyOutageProb_counterexample :
    secrecyOutageProb 1 2 1 2 1 0 1 ≠
      secrecyOutageProbPaperFormula 1 2 1 2 1 0 1 := by
  have h1 : secrecyOutageProb 1 2 1 2 1 0 1 =
      secrecyOutageProbFormula 1 2 1 2 1 0 1 :=
    secrecyOutageProb_eq_formula (le_refl 1) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
        intro n hn
        have hn1 : n = 1 := by
          have := Finset.mem_Icc.mp hn
          omega
        subst hn1
        rw [outdatedBranchSNR_apply]
        norm_num)
  rw [h1]
  rw [secrecyOutageProbFormula_apply, secrecyOutageProbPaperFormula_apply]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [secrecyOutageTerm_apply, secrecyOutageTerm_apply, outdatedBranchSNR_apply]
  norm_num
  have hlt :
      2 * Real.exp (-(3 / 2) : ℝ) * (1 / 15) + Real.exp (-1 : ℝ) * (1 / 15) <
        2 * Real.exp (-(1 / 2) : ℝ) * (1 / 6) + Real.exp (-3 : ℝ) * (1 / 45) := by
    have hexp1_gt : (27 : ℝ) / 10 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_half_gt : (16 : ℝ) / 10 < Real.exp (1 / 2 : ℝ) := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hexp_half_lt : Real.exp (1 / 2 : ℝ) < (17 : ℝ) / 10 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 / 2 : ℝ)]
    have hexp_neg1 : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hexp_neg_half : Real.exp (-(1 / 2) : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ :=
      Real.exp_neg (1 / 2)
    have hexp_neg3half : Real.exp (-(3 / 2) : ℝ) = Real.exp (-1 : ℝ) * Real.exp (-(1 / 2) : ℝ) := by
      rw [← Real.exp_add]; ring_nf
    have h1_ub : Real.exp (-1 : ℝ) < 10 / 27 := by
      rw [hexp_neg1]; exact (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)
    have hh_ub : Real.exp (-(1 / 2) : ℝ) < 10 / 16 := by
      rw [hexp_neg_half]; exact (inv_lt_iff_one_lt_mul₀ (by linarith)).mpr (by linarith)
    have h3h_ub : Real.exp (-(3 / 2) : ℝ) < (10 / 27) * (10 / 16) := by
      rw [hexp_neg3half]
      exact mul_lt_mul'' h1_ub hh_ub (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _))
    have hh_lb : 10 / 17 < Real.exp (-(1 / 2) : ℝ) := by
      rw [hexp_neg_half, ← one_div]
      rw [lt_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))]
      linarith
    have h3_pos : 0 < Real.exp (-3 : ℝ) := Real.exp_pos _
    linarith
  intro heq
  linarith

end

end Papers.arxiv_2110_11102
