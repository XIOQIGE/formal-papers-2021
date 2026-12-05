module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Iyer, Avishay Tal, Michael
   Whitmeyer, "Junta Distance Approximation with Sub-Exponential Queries", arXiv:2106.00287,
   https://arxiv.org/abs/2106.00287. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2106_00287.Defs

import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Concentration, Boolean Fourier Identities, and Query-Bounded Estimation

Formalizes Section 2 (`section:prelims`, `main-no-comments.tex:209-415`) and Section 3's
foundational normalized-influence identities (`main-no-comments.tex:431-498`) of Iyer, Tal, and
Whitmeyer (`arXiv:2106.00287`) under standard Lean axioms:

* **Fact 2.1 (`fact:chernoff`, `main-no-comments.tex:224-243`)**: two-sided, lower-tail, and
  upper-tail additive Hoeffding bounds (`fact_chernoff_abs`, `fact_chernoff_lower`,
  `fact_chernoff_upper`) and both exact KL-form and quadratic-exponential multiplicative Chernoff
  lower-tail bounds (`fact_chernoff_mul`, `fact_chernoff_mul_exp`).
* **Plancherel, Parseval, Claim 2.7 (`claim:maximum correlation junta`), Fact 2.8
  (`fact:noise-op-l1-norm`), Fact 2.14 (`fact:expected-square`), Claim 3.2, and Eq. (1)**:
  Fourier correlation identities, `DependsOn` support vanishing
  (`fourierCoeff_eq_zero_of_dependsOn`), maximum correlation with a subset junta via `projAvg`,
  $L^1$ noise contraction, random-restriction second-moment Fourier identity, and
  normalized-influence subset bounds.
* **Oracle-program primitives, Claim 2.9 (`claim:estimate Fourier`), Claim 2.11
  (`claim:estimate Fourier non-Boolean`), and sub-oracle coupling (`substSubOracle`)**:
  independent program repetition `replicateFin`, zero-query finite uniform sampling
  `sampleUniform`, empirical Fourier estimation for Boolean and bounded randomized functions, and
  worst-case query-budgeted total-variation drift bounds when substituting approximate randomized
  oracles for exact deterministic sub-oracles.
-/

public section

namespace Papers.arxiv_2106_00287

open Cslib Cslib.BitString Cslib.Probability PaperLib PaperLib.BooleanFunction Finset
open scoped BigOperators ENNReal

/-! ### Section 2.1: Additive and Multiplicative Chernoff–Hoeffding Bounds (Fact 2.1) -/

section Concentration

variable {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Fact 2.1, Item 1 (`fact:chernoff`, `main-no-comments.tex:237`): two-sided additive
Chernoff–Hoeffding bound for independent `[0, 1]`-valued random variables. -/
public theorem fact_chernoff_abs (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 ≤ η) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | Fintype.card ι * η ≤
      |(∑ i, score i (ω i)) - ∑ i, ∑ a, (p i a).toReal * score i a|}).toReal ≤
        2 * Real.exp (-2 * Fintype.card ι * η ^ 2) :=
  Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul p score hscore hη

/-- Fact 2.1, Item 2 (`fact:chernoff`, `main-no-comments.tex:239`): lower-tail additive
Chernoff–Hoeffding bound for independent `[0, 1]`-valued random variables. -/
public theorem fact_chernoff_lower (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 ≤ η) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω | ∑ i, score i (ω i) ≤
      (∑ i, ∑ a, (p i a).toReal * score i a) - Fintype.card ι * η}).toReal ≤
        Real.exp (-2 * Fintype.card ι * η ^ 2) :=
  Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul p score hscore hη

/-- Upper-tail counterpart of `fact_chernoff_lower`. -/
public theorem fact_chernoff_upper (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1) {η : ℝ} (hη : 0 ≤ η) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure {ω |
      (∑ i, ∑ a, (p i a).toReal * score i a) + Fintype.card ι * η ≤
        ∑ i, score i (ω i)}).toReal ≤
        Real.exp (-2 * Fintype.card ι * η ^ 2) :=
  Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul p score hscore hη

omit [Fintype ι] [∀ i, Fintype (α i)] in
private theorem exp_neg_mul_le_one_sub {t x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (-t * x) ≤ 1 - x * (1 - Real.exp (-t)) := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (sub_nonneg.mpr hx1) hx0 (sub_add_cancel 1 x)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have harg : x * -t = -t * x := by ring
  rw [harg] at hconv
  linarith

omit [Fintype ι] [∀ i, Fintype (α i)] in
private theorem chernoff_kl_ge_half_sq {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) :
    η ^ 2 / 2 ≤ (1 - η) * Real.log (1 - η) + η := by
  let g : ℝ → ℝ := fun s ↦ (1 - s) * Real.log (1 - s) + (s - s ^ 2 / 2)
  have hderiv : ∀ s ∈ Set.Ioo 0 η, HasDerivAt g (-Real.log (1 - s) - s) s := by
    intro s hs
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have hd_sub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have hd_log : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) (-(1 - s)⁻¹) s := by
      simpa [neg_div, one_div] using hd_sub.log hs1.ne'
    have hd1 : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
        (-Real.log (1 - s) - 1) s := by
      refine (hd_sub.mul hd_log).congr_deriv ?_
      have hne : 1 - s ≠ 0 := hs1.ne'
      field_simp; ring
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - s) s := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
        simpa [pow_one] using (((hasDerivAt_id s).pow 2).div_const 2)
      exact (hasDerivAt_id s).sub hsq
    have hsum : HasDerivAt g ((-Real.log (1 - s) - 1) + (1 - s)) s := hd1.add hd2
    exact hsum.congr_deriv (by ring)
  have hcont : ContinuousOn g (Set.Icc 0 η) := by
    intro s hs
    have hs1 : 1 - s ≠ 0 := by linarith [hs.2]
    fun_prop (disch := assumption)
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 η) hcont
    (fun s hs ↦ (hderiv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
    (fun s hs ↦ by
      have hs_ioo : s ∈ Set.Ioo 0 η := by rwa [interior_Icc] at hs
      have hlog := Real.log_le_sub_one_of_pos (by linarith [hs_ioo.2] : 0 < 1 - s)
      linarith)
    ⟨le_rfl, hη0⟩ ⟨hη0, le_rfl⟩ hη0
  simp only [g, sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hmono
  linarith

private theorem pi_sum_le_one_sub_mul_kl (p : ∀ i, PMF (α i))
    (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ₀ η : ℝ}
    (hμ₀_le : μ₀ ≤ ∑ i, ∑ a, (p i a).toReal * score i a)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀}).toReal ≤
      Real.exp (-((1 - η) * Real.log (1 - η) + η) * μ₀) := by
  classical
  let sc (i : ι) (a : α i) : ℝ := if a ∈ (p i).support then score i a else 0
  have hsc_mem (i : ι) (a : α i) : sc i a ∈ Set.Icc 0 1 := by
    dsimp [sc]
    split_ifs with ha
    · exact hscore i a ha
    · exact ⟨le_rfl, zero_le_one⟩
  have hmean_eq : (∑ i, ∑ a, (p i a).toReal * sc i a) =
      ∑ i, ∑ a, (p i a).toReal * score i a := by
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun a _ ↦ ?_
    dsimp [sc]
    split_ifs with ha
    · rfl
    · rw [((p i).apply_eq_zero_iff a).mpr ha, ENNReal.toReal_zero, zero_mul, zero_mul]
  set μ := ∑ i, ∑ a, (p i a).toReal * sc i a
  have hμ_ge : μ₀ ≤ μ := hmean_eq ▸ hμ₀_le
  have hevent_le :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀}).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ}).toReal := by
    have hsub : ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀}) ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ}) := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun ω ↦ ?_
      by_cases hsupp : ω ∈ (Cslib.Probability.PMF.pi p).support
      · have hsum_eq : ∑ i, sc i (ω i) = ∑ i, score i (ω i) :=
          sum_congr rfl fun i _ ↦
            ite_eq_left ((Cslib.Probability.PMF.mem_support_pi_iff p ω).mp hsupp i)
        by_cases hmem : ∑ i, score i (ω i) ≤ (1 - η) * μ₀
        · have hmem2 : ∑ i, sc i (ω i) ≤ (1 - η) * μ := by
            rw [hsum_eq]
            exact hmem.trans (mul_le_mul_of_nonneg_left hμ_ge (by linarith))
          rw [Set.indicator_of_mem (show ω ∈ {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀} from hmem),
            Set.indicator_of_mem (show ω ∈ {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ} from hmem2)]
        · rw [Set.indicator_of_notMem
            (show ω ∉ {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀} from hmem)]
          exact zero_le
      · have hz : Cslib.Probability.PMF.pi p ω = 0 :=
          ((Cslib.Probability.PMF.pi p).apply_eq_zero_iff ω).mpr hsupp
        simp [Set.indicator_apply, hz]
    exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hsub
  set t : ℝ := -Real.log (1 - η)
  have ht_nonneg : 0 ≤ t := by
    have hlog_le : Real.log (1 - η) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    dsimp [t]; linarith
  have hexp_neg_t : Real.exp (-t) = 1 - η := by
    simp [t, Real.exp_log (show 0 < 1 - η by linarith)]
  have hmgf_coord (i : ι) :
      ∑ a, (p i a).toReal * Real.exp (-t * sc i a) ≤
        Real.exp (-η * ∑ a, (p i a).toReal * sc i a) := by
    calc ∑ a, (p i a).toReal * Real.exp (-t * sc i a)
        ≤ ∑ a, (p i a).toReal * (1 - sc i a * η) := by
          refine sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          have h1 := exp_neg_mul_le_one_sub (t := t) (hsc_mem i a).1 (hsc_mem i a).2
          rw [hexp_neg_t] at h1
          linarith
      _ = 1 - η * ∑ a, (p i a).toReal * sc i a := by
          simp only [mul_sub, mul_one, sum_sub_distrib, Cslib.Probability.PMF.sum_toReal]
          congr 1
          rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ Real.exp (-η * ∑ a, (p i a).toReal * sc i a) := by
          linarith [Real.add_one_le_exp (-η * ∑ a, (p i a).toReal * sc i a)]
  have hmgf_prod :
      ∑ ω, ((Cslib.Probability.PMF.pi p) ω).toReal * Real.exp (-t * ∑ i, sc i (ω i)) ≤
        Real.exp (-η * μ) := by
    have hfactor :
        (∑ ω, ((Cslib.Probability.PMF.pi p) ω).toReal * Real.exp (-t * ∑ i, sc i (ω i))) =
          ∏ i, ∑ a, (p i a).toReal * Real.exp (-t * sc i a) := by
      rw [Fintype.prod_sum (fun i a ↦ (p i a).toReal * Real.exp (-t * sc i a))]
      refine sum_congr rfl fun ω _ ↦ ?_
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, mul_sum, Real.exp_sum,
        ← prod_mul_distrib]
    rw [hfactor]
    calc ∏ i, ∑ a, (p i a).toReal * Real.exp (-t * sc i a)
        ≤ ∏ i, Real.exp (-η * ∑ a, (p i a).toReal * sc i a) := by
          gcongr with i
          exact hmgf_coord i
      _ = Real.exp (-η * μ) := by rw [← Real.exp_sum, ← mul_sum]
  set C : ℝ := Real.exp (t * (1 - η) * μ)
  have hmarkov :
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ}).toReal ≤
        Real.exp (-((1 - η) * Real.log (1 - η) + η) * μ) := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
    calc ∑ ω, ((Cslib.Probability.PMF.pi p) ω).toReal *
          (if ω ∈ {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ} then (1 : ℝ) else 0)
        ≤ ∑ ω, C * (((Cslib.Probability.PMF.pi p) ω).toReal *
            Real.exp (-t * ∑ i, sc i (ω i))) := by
          refine sum_le_sum fun ω _ ↦ ?_
          have h1 : (if ω ∈ {ω | ∑ i, sc i (ω i) ≤ (1 - η) * μ} then (1 : ℝ) else 0) ≤
              C * Real.exp (-t * ∑ i, sc i (ω i)) := by
            split_ifs with hω
            · dsimp [C]
              rw [← Real.exp_add]
              exact Real.one_le_exp (by nlinarith [show ∑ i, sc i (ω i) ≤ (1 - η) * μ from hω])
            · dsimp [C]; positivity
          have h2 := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg (a := PMF.pi p ω))
          linarith
      _ = C * ∑ ω, ((Cslib.Probability.PMF.pi p) ω).toReal *
            Real.exp (-t * ∑ i, sc i (ω i)) := (mul_sum _ _ _).symm
      _ ≤ C * Real.exp (-η * μ) :=
          mul_le_mul_of_nonneg_left hmgf_prod (by dsimp [C]; positivity)
      _ = Real.exp (-((1 - η) * Real.log (1 - η) + η) * μ) := by
          dsimp [C, t]
          rw [← Real.exp_add]
          congr 1
          ring
  have hkl_nonneg : 0 ≤ (1 - η) * Real.log (1 - η) + η := by
    linarith [chernoff_kl_ge_half_sq hη0 hη1, sq_nonneg η]
  have hexp_mono : Real.exp (-((1 - η) * Real.log (1 - η) + η) * μ) ≤
      Real.exp (-((1 - η) * Real.log (1 - η) + η) * μ₀) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hevent_le.trans (hmarkov.trans hexp_mono)

/-- Fact 2.1, Item 3 (exact KL form, `fact:chernoff`, `main-no-comments.tex:241-243`): for
independent `[0, 1]`-valued random variables with total mean at least `μ₀ ≥ 0` and `0 ≤ η < 1`,
$\Pr[\sum_i X_i \le (1 - \eta)\mu_0] \le
\left(\frac{e^{-\eta}}{(1 - \eta)^{1 - \eta}}\right)^{\mu_0}$. -/
public theorem fact_chernoff_mul (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ₀ η : ℝ}
    (hμ₀_le : μ₀ ≤ ∑ i, ∑ a, (p i a).toReal * score i a)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀}).toReal ≤
      (Real.exp (-η) / (1 - η) ^ (1 - η)) ^ μ₀ := by
  have hkl := pi_sum_le_one_sub_mul_kl p score hscore hμ₀_le hη0 hη1
  have h1mη_pos : 0 < 1 - η := by linarith
  have hbase_eq : Real.exp (-η) / (1 - η) ^ (1 - η) =
      Real.exp (-((1 - η) * Real.log (1 - η) + η)) := by
    rw [Real.rpow_def_of_pos h1mη_pos, ← Real.exp_sub]
    congr 1
    ring
  have hbase_pos : 0 < Real.exp (-η) / (1 - η) ^ (1 - η) := by
    rw [hbase_eq]; positivity
  rw [Real.rpow_def_of_pos hbase_pos, hbase_eq, Real.log_exp]
  exact hkl

/-- Fact 2.1, Item 3 (exponential form, `fact:chernoff`, `main-no-comments.tex:242`): for
independent `[0, 1]`-valued random variables with total mean at least `μ₀ ≥ 0` and `0 ≤ η < 1`,
$\Pr[\sum_i X_i \le (1 - \eta)\mu_0] \le \exp(-\eta^2 \mu_0 / 2)$. -/
public theorem fact_chernoff_mul_exp (p : ∀ i, PMF (α i)) (score : ∀ i, α i → ℝ)
    (hscore : ∀ i a, a ∈ (p i).support → score i a ∈ Set.Icc 0 1)
    {μ₀ η : ℝ} (hμ₀_nonneg : 0 ≤ μ₀)
    (hμ₀_le : μ₀ ≤ ∑ i, ∑ a, (p i a).toReal * score i a)
    (hη0 : 0 ≤ η) (hη1 : η < 1) :
    ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | ∑ i, score i (ω i) ≤ (1 - η) * μ₀}).toReal ≤
      Real.exp (-(η ^ 2 * μ₀) / 2) := by
  have hkl := pi_sum_le_one_sub_mul_kl p score hscore hμ₀_le hη0 hη1
  have hsq := chernoff_kl_ge_half_sq hη0 hη1
  exact hkl.trans (Real.exp_le_exp.mpr (by nlinarith))

end Concentration

/-! ### Section 2.2 & Section 3: Fourier Identities, Nearest Juntas, Noise, and Restrictions -/

section BooleanFourier

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Plancherel's identity (`main-no-comments.tex:268`):
$\mathbb{E}_x[f(x)g(x)] = \sum_S \hat{f}(S)\hat{g}(S)$. -/
public theorem fact_plancherel (f g : (ι → Bool) → ℝ) :
    corr f g = ∑ S, fourierCoeff f S * fourierCoeff g S :=
  expect_mul_eq_sum_fourierCoeff_mul f g

/-- Parseval's identity (`main-no-comments.tex:270`):
$\mathbb{E}_x[f(x)^2] = \sum_S \hat{f}(S)^2$. -/
public theorem fact_parseval (f : (ι → Bool) → ℝ) :
    (𝔼 x, f x ^ 2) = ∑ S, fourierCoeff f S ^ 2 :=
  expect_sq_eq_sum_fourierCoeff_sq f

/-- Parseval's identity for Boolean functions (`main-no-comments.tex:270`):
$\sum_S \widehat{\mathrm{toRealSign}(f)}(S)^2 = 1$. -/
public theorem fact_parseval_bool (f : (ι → Bool) → Bool) :
    (∑ S, fourierCoeff (toRealSign f) S ^ 2) = 1 :=
  sum_fourierCoeff_sq_signVal f

/-- Claim 2.7 (`claim:maximum correlation junta`, `main-no-comments.tex:305-315`): for every
real-valued function `f : (ι → Bool) → ℝ` and coordinate subset `T : Finset ι`, the maximum
correlation of `f` with a Boolean junta on `T` equals $\mathbb{E}_x[|f^{\subseteq T}(x)|]$ and is
achieved by `signRound (projAvg T f) ∈ juntasSub T`. -/
public theorem claim_maximum_correlation_junta (f : (ι → Bool) → ℝ) (T : Finset ι) :
    signRound (projAvg T f) ∈ juntasSub T ∧
      corr f (toRealSign (signRound (projAvg T f))) = 𝔼 x, |projAvg T f x| ∧
      corrWithClass f (juntasSub T) = 𝔼 x, |projAvg T f x| := by
  have hmem : signRound (projAvg T f) ∈ juntasSub T :=
    dependsOn_signRound_subsetProjection T f
  have hachieve : corr f (toRealSign (signRound (projAvg T f))) = 𝔼 x, |projAvg T f x| :=
    expect_mul_signVal_signRound_subsetProjection T f
  refine ⟨hmem, hachieve, le_antisymm ?_ ?_⟩
  · refine csSup_le ((juntasSub_nonempty T).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    exact expect_mul_signVal_le_expect_abs_subsetProjection f hg
  · rw [← hachieve]
    refine le_csSup ⟨𝔼 x, |projAvg T f x|, ?_⟩ ⟨signRound (projAvg T f), hmem, rfl⟩
    rintro _ ⟨g, hg, rfl⟩
    exact expect_mul_signVal_le_expect_abs_subsetProjection f hg

/-- Fact 2.8 (`fact:noise-op-l1-norm`, `main-no-comments.tex:328-334`): for $|\rho| \le 1$,
$\|T_\rho f\|_1 \le \|f\|_1$. -/
public theorem fact_noise_op_l1_norm {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : (ι → Bool) → ℝ) :
    𝔼 x, |noiseOp ρ f x| ≤ 𝔼 x, |f x| :=
  expect_abs_noiseOp_le hρ f

/-- Fact 2.14 (`fact:expected-square`, `main-no-comments.tex:397-402`): for any coordinate set
`J` and subset `S`,
$\mathbb{E}_z[\widehat{f_{\overline{J} \to z}}(S)^2] = \sum_{U : U \cap J = S} \hat{f}(U)^2$. -/
public theorem fact_expected_square (f : (ι → Bool) → ℝ) (J S : Finset ι) :
    (𝔼 z, fourierCoeff (restrictCompl J z f) S ^ 2) =
      ∑ U with U ∩ J = S, fourierCoeff f U ^ 2 :=
  expect_fourierCoeff_piecewise_sq f J S

/-- Claim 3.2 (`main-no-comments.tex:441-445`):
$\sum_i \mathbf{NInf}_i[f] = \mathrm{Var}[f]$. -/
public theorem claim_sum_normInf_eq_variance (f : (ι → Bool) → ℝ) :
    (∑ i : ι, normInf i f) = 𝔼 x, (f x - 𝔼 y, f y) ^ 2 :=
  sum_normalizedInfluence_eq_variance f

/-- Equation (1) (`eq:normed-infs`, `main-no-comments.tex:448-458`): for `#T ≤ k`,
$\sum_{\emptyset \neq S \subseteq T} \hat{f}(S)^2 \le \sum_{i \in T} \mathbf{NInf}_i^{\le k}[f]$. -/
public theorem eq_normed_infs {k : ℕ} {T : Finset ι} (hT : #T ≤ k) (f : (ι → Bool) → ℝ) :
    ∑ S with S.Nonempty ∧ S ⊆ T, fourierCoeff f S ^ 2 ≤
      ∑ i ∈ T, lowDegNormInf k i f :=
  sum_fourierCoeff_sq_subset_le_sum_lowDegreeNormalizedInfluence hT f

/-- Subset generalization of Equation (1) (`main-no-comments.tex:1163-1166`): for `#V ≤ k`,
$\sum_{S \subseteq V,\, |S| \ge \kappa} \hat{f}(S)^2 \le
\sum_{U \subseteq V,\, |U| = \kappa} \mathbf{NInf}_U^{\le k}[f]$. -/
public theorem eq_set_normed_infs {k κ : ℕ} {V : Finset ι} (hV : #V ≤ k) (f : (ι → Bool) → ℝ) :
    ∑ S with S ⊆ V ∧ κ ≤ #S, fourierCoeff f S ^ 2 ≤
      ∑ U with U ⊆ V ∧ #U = κ, lowDegSetNormInf k U f :=
  sum_fourierCoeff_sq_le_sum_lowDegreeSetNormalizedInfluence hV f

/-- If `f` depends only on `T : Finset ι` and `¬S ⊆ T`, then `fourierCoeff f S = 0`. -/
public theorem fourierCoeff_eq_zero_of_dependsOn {f : (ι → Bool) → ℝ} {T S : Finset ι}
    (hf : DependsOn f (T : Set ι)) (hST : ¬S ⊆ T) :
    fourierCoeff f S = 0 := by
  rw [← subsetProjection_eq_self_of_dependsOn hf, fourierCoeff_subsetProjection, ite_eq_right hST]

end BooleanFourier

/-! ### Program Repetition, Empirical Fourier Estimation (Claims 2.9 & 2.11),
  and Sub-Oracle Coupling -/

section OracleEstimation

/-- Uniform draw from a nonempty finite type inside `ProbOracleComp`, making zero external
queries. -/
@[expose] noncomputable def sampleUniform {Query : Type*} {spec : Query → Type}
    (α : Type*) [Fintype α] [Nonempty α] : ProbOracleComp spec α :=
  ProbOracleComp.sample (ProbComp.uniform α)

/-- `sampleUniform` evaluates to `PMF.uniformOfFintype α` under any external oracle handler. -/
@[simp]
theorem evalWith_sampleUniform {Query : Type*} {spec : Query → Type}
    (ora : (q : Query) → PMF (spec q)) (α : Type*) [Fintype α] [Nonempty α] :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
      (sampleUniform (spec := spec) α) = PMF.uniformOfFintype α := by
  rw [sampleUniform, ProbOracleComp.sample_eq_liftLeft,
    OracleComp.evalWith_sumHandler_liftLeft, ← ProbComp.eval_eq_evalWith, ProbComp.eval_uniform]

/-- `evalQueryAlg` on `sampleUniform α` evaluates to `PMF.uniformOfFintype α`. -/
theorem evalQueryAlg_sampleUniform {ι : Type*} (α : Type) [Fintype α] [Nonempty α]
    (f : (ι → Bool) → Bool) :
    evalQueryAlg (sampleUniform α) f = PMF.uniformOfFintype α :=
  evalWith_sampleUniform (fnOracle f) α

/-- `sampleUniform` makes `0` external queries. -/
theorem isQueryBounded_sampleUniform {Query : Type*} {spec : Query → Type}
    (α : Type) [Fintype α] [Nonempty α] :
    ProbOracleComp.IsQueryBounded (sampleUniform (spec := spec) α) 0 :=
  ProbOracleComp.IsQueryBounded.sample (ProbComp.uniform α)

/-- Mapping a pure function over a query-bounded `ProbOracleComp` preserves its query budget. -/
theorem isQueryBounded_map {Query : Type*} {spec : Query → Type} {α β : Type}
    {P : ProbOracleComp spec α} {q : ℕ} (f : α → β)
    (hP : ProbOracleComp.IsQueryBounded P q) :
    ProbOracleComp.IsQueryBounded (f <$> P) q := by
  rw [← bind_pure_comp]
  simpa using hP.bind fun a ↦ .pure (f a) 0

/-- Execute `m` independent sequential runs of `P`, collecting results as a tuple `Fin m → α`. -/
def replicateFin {Query : Type*} {spec : Query → Type} {α : Type*} :
    (m : ℕ) → ProbOracleComp spec α → ProbOracleComp spec (Fin m → α)
  | 0, _ => pure Fin.elim0
  | m + 1, P =>
    PFunctor.FreeM.bind P fun head ↦
      PFunctor.FreeM.map (Fin.cons head) (replicateFin m P)

/-- Under any stateless handler `h`, `replicateFin m P` has the independent product distribution
`PMF.pi (fun _ : Fin m ↦ evalWith h P)`. -/
@[simp]
theorem evalWith_replicateFin {Query : Type*} {spec : Query → Type} {α : Type*} [Finite α]
    (h : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    (m : ℕ) (P : ProbOracleComp spec α) :
    OracleComp.evalWith h (replicateFin m P) =
      Cslib.Probability.PMF.pi fun _ : Fin m ↦ OracleComp.evalWith h P := by
  classical
  let _ := Fintype.ofFinite α
  induction m with
  | zero =>
    ext ω
    have hω : ω = Fin.elim0 := Subsingleton.elim ω Fin.elim0
    subst hω
    simp [replicateFin, Cslib.Probability.PMF.pi_apply]
  | succ m ih =>
    ext ω
    simp only [replicateFin, OracleComp.evalWith_freeMBind, OracleComp.evalWith_freeMMap, ih,
      PMF.bind_apply, PMF.map_apply, Cslib.Probability.PMF.pi_apply]
    rw [Fin.prod_univ_succ, tsum_eq_single (ω 0)]
    · congr 1
      rw [tsum_eq_single (Fin.tail ω)]
      · have hcons : Fin.cons (ω 0) (Fin.tail ω) = ω := Fin.cons_self_tail ω
        simp [hcons, Fin.tail]
      · intro tail htail
        have hne : ω ≠ Fin.cons (ω 0) tail := by
          intro heq
          apply htail
          have ht := congrArg Fin.tail heq
          simpa [Fin.tail_cons] using ht.symm
        simp [hne]
    · intro head hhead
      simp only [mul_eq_zero, tsum_eq_zero_iff, ite_eq_right_iff]
      right
      intro tail heq
      exfalso
      apply hhead
      have h0 := congrArg (fun f ↦ f 0) heq
      simpa [Fin.cons_zero] using h0.symm

/-- `replicateFin m P` makes at most `m * q` external queries when each run of `P` makes at most
`q` external queries. -/
theorem isQueryBounded_replicateFin {Query : Type*} {spec : Query → Type} {α : Type}
    {P : ProbOracleComp spec α} {q : ℕ} (m : ℕ)
    (hP : ProbOracleComp.IsQueryBounded P q) :
    ProbOracleComp.IsQueryBounded (replicateFin m P) (m * q) := by
  induction m with
  | zero =>
    simp only [replicateFin, Nat.zero_mul]
    exact .pure Fin.elim0 0
  | succ m ih =>
    change ProbOracleComp.IsQueryBounded
      (P >>= fun head ↦ (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) <$> replicateFin m P)
      ((m + 1) * q)
    rw [show (m + 1) * q = q + m * q by ring]
    exact hP.bind fun head ↦
      isQueryBounded_map (fun tail ↦ Fin.cons (α := fun _ ↦ α) head tail) ih

/-- `evalQueryAlg` on `replicateFin m P` yields the independent product `PMF.pi`. -/
theorem evalQueryAlg_replicateFin {ι : Type*} {α : Type} [Finite α]
    (m : ℕ) (P : QueryAlg ι α) (f : (ι → Bool) → Bool) :
    evalQueryAlg (replicateFin m P) f =
      Cslib.Probability.PMF.pi fun _ : Fin m ↦ evalQueryAlg P f :=
  evalWith_replicateFin _ m P

/-! #### Sub-Oracle Substitution and Query-Bounded Total-Variation Drift -/

private theorem isCostBounded_mul_right {κ : Type*} {sp : OracleSpec.{_, 0} κ} {β : Type}
    {cost : κ → ℕ} {P : OracleComp sp β} {Q : ℕ} (c : ℕ)
    (hP : OracleComp.IsCostBounded cost P Q) :
    OracleComp.IsCostBounded (fun q ↦ cost q * c) P (Q * c) := by
  induction hP with
  | pure a n => exact .pure a (n * c)
  | liftBind q cont n _ ih =>
    rw [Nat.add_mul]
    exact .liftBind q cont (n * c) ih

/-- Replace external calls of an outer `ProbOracleComp subSpec α` program `P` by sub-oracle
implementations `impl : (q : SubQuery) → ProbOracleComp extSpec (subSpec q)`, preserving fresh
private randomness. -/
@[expose] def substSubOracle {SubQuery ExtQuery : Type*} {subSpec : SubQuery → Type}
    {extSpec : ExtQuery → Type} {α : Type}
    (impl : (q : SubQuery) → ProbOracleComp extSpec (subSpec q))
    (P : ProbOracleComp subSpec α) : ProbOracleComp extSpec α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun n ↦ ProbOracleComp.sample (ProbComp.unifFin n)) impl) P

/-- Semantics of `substSubOracle`: evaluating `substSubOracle impl P` against `extOra` agrees with
evaluating `P` against the induced sub-oracle distributions. -/
theorem evalWith_substSubOracle {SubQuery ExtQuery : Type*} {subSpec : SubQuery → Type}
    {extSpec : ExtQuery → Type} {α : Type}
    (impl : (q : SubQuery) → ProbOracleComp extSpec (subSpec q))
    (extOra : (e : ExtQuery) → PMF (extSpec e))
    (P : ProbOracleComp subSpec α) :
    OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle extOra)
      (substSubOracle impl P) =
    OracleComp.evalWith
      (OracleComp.sumHandler ProbComp.unifOracle
        (fun q ↦ OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle extOra) (impl q)))
      P := by
  rw [substSubOracle, OracleComp.evalWith_interpret]
  congr 1
  ext q
  cases q with
  | inl n =>
    simp [OracleComp.sumHandler, ProbOracleComp.sample_eq_liftLeft, ProbComp.unifFin]
  | inr q =>
    rfl

/-- Sampling uniformly from `ι → Bool` and outputting `f y` has `{±1}` expectation
`𝔼 y, toRealSign f y`. -/
public theorem pmfSignExpect_uniform_bind_pure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    pmfSignExpect ((PMF.uniformOfFintype (ι → Bool)).bind fun y ↦ PMF.pure (f y)) =
      𝔼 y : ι → Bool, toRealSign f y := by
  have hmap : ((PMF.uniformOfFintype (ι → Bool)).bind fun y ↦ PMF.pure (f y)) =
      (PMF.uniformOfFintype (ι → Bool)).map f := by
    ext b; simp [PMF.bind_apply, PMF.map_apply]
  rw [hmap, pmfSignExpect_map_bool, Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
  rfl

/-- Query budget composition for `substSubOracle`: if `P` makes at most `Q` sub-oracle calls and
every `impl q` makes at most `qSub` external queries, then `substSubOracle impl P` makes at most
`Q * qSub` external queries. -/
theorem isQueryBounded_substSubOracle {SubQuery ExtQuery : Type*} {subSpec : SubQuery → Type}
    {extSpec : ExtQuery → Type} {α : Type}
    {impl : (q : SubQuery) → ProbOracleComp extSpec (subSpec q)}
    {P : ProbOracleComp subSpec α} {Q qSub : ℕ}
    (hP : ProbOracleComp.IsQueryBounded P Q)
    (himpl : ∀ q, ProbOracleComp.IsQueryBounded (impl q) qSub) :
    ProbOracleComp.IsQueryBounded (substSubOracle impl P) (Q * qSub) := by
  have hscaled := isCostBounded_mul_right qSub hP
  refine hscaled.interpret fun q ↦ ?_
  cases q with
  | inl n =>
    simpa using ProbOracleComp.IsQueryBounded.sample (ProbComp.unifFin n)
  | inr q =>
    simpa using himpl q

/-- **Query-bounded oracle-drift coupling**: if `P : ProbOracleComp subSpec α` makes at most `Q`
sub-oracle queries, and on every query `q` the randomized handler `realOra q` disagrees with the
deterministic answer `ideal q` with probability at most `η ≥ 0`, then for every output event
`E : Set α`, the probability of `E` under `realOra` differs from its probability under `ideal` by
at most `Q * η`. -/
theorem evalWith_tv_le_of_isQueryBounded {SubQuery : Type*} {subSpec : SubQuery → Type}
    [∀ q, Finite (subSpec q)] {α : Type}
    {P : ProbOracleComp subSpec α} {Q : ℕ}
    (hP : ProbOracleComp.IsQueryBounded P Q)
    (ideal : (q : SubQuery) → subSpec q)
    (realOra : (q : SubQuery) → PMF (subSpec q))
    {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ q, 1 - (realOra q (ideal q)).toReal ≤ η)
    (E : Set α) :
    |((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle realOra) P).toOuterMeasure
        E).toReal -
      ((OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (ideal q)))
          P).toOuterMeasure E).toReal| ≤ (Q : ℝ) * η := by
  classical
  induction hP with
  | pure a n =>
    simp only [OracleComp.evalWith_pure, sub_self, abs_zero]
    positivity
  | liftBind q cont n _ ih =>
    cases q with
    | inl k =>
      simp only [Sum.elim_inl, Nat.add_zero, OracleComp.evalWith_bind, OracleComp.evalWith_query]
      change |(((ProbComp.unifOracle k).bind fun a ↦
            OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle realOra)
              (cont a)).toOuterMeasure E).toReal -
          (((ProbComp.unifOracle k).bind fun a ↦
            OracleComp.evalWith
              (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (ideal q)))
              (cont a)).toOuterMeasure E).toReal| ≤ (n : ℝ) * η
      simp only [Cslib.Probability.PMF.toOuterMeasure_bind_toReal, ← sum_sub_distrib, ← mul_sub]
      set d : Fin (k + 1) → ℝ := fun a ↦
        ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle realOra)
            (cont a)).toOuterMeasure E).toReal -
          ((OracleComp.evalWith
              (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (ideal q)))
              (cont a)).toOuterMeasure E).toReal
      calc |∑ a : Fin (k + 1), (ProbComp.unifOracle k a).toReal * d a|
          ≤ ∑ a : Fin (k + 1), (ProbComp.unifOracle k a).toReal * |d a| := by
            have habs := abs_sum_le_sum_abs
              (fun a : Fin (k + 1) ↦ (ProbComp.unifOracle k a).toReal * d a) univ
            simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using habs
        _ ≤ (n : ℝ) * η := Cslib.Probability.PMF.sum_mul_le _ _ _ ih
    | inr q =>
      let _ : Fintype (subSpec q) := Fintype.ofFinite (subSpec q)
      have hreal : OracleComp.sumHandler ProbComp.unifOracle realOra (Sum.inr q) =
          realOra q := rfl
      have hideal : OracleComp.sumHandler ProbComp.unifOracle (fun r ↦ PMF.pure (ideal r))
          (Sum.inr q) = PMF.pure (ideal q) := rfl
      simp only [Sum.elim_inr, OracleComp.evalWith_bind, OracleComp.evalWith_query,
        hreal, hideal, PMF.pure_bind]
      rw [Cslib.Probability.PMF.toOuterMeasure_bind_toReal (p := realOra q)]
      set p₂ : subSpec q → ℝ := fun b ↦
        ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle realOra)
          (cont b)).toOuterMeasure E).toReal
      set p₁ : subSpec q → ℝ := fun b ↦
        ((OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (fun r ↦ PMF.pure (ideal r)))
          (cont b)).toOuterMeasure E).toReal
      change |∑ b : subSpec q, (realOra q b).toReal * p₂ b - p₁ (ideal q)| ≤ ↑(n + 1) * η
      have hsum1 : p₁ (ideal q) = ∑ b : subSpec q, (realOra q b).toReal * p₁ (ideal q) := by
        rw [← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]
      rw [hsum1, ← sum_sub_distrib]
      have htri : |∑ b : subSpec q, ((realOra q b).toReal * p₂ b -
          (realOra q b).toReal * p₁ (ideal q))| ≤
          ∑ b : subSpec q, (realOra q b).toReal * |p₂ b - p₁ (ideal q)| := by
        simp_rw [← mul_sub]
        have habs := abs_sum_le_sum_abs
          (fun b : subSpec q ↦ (realOra q b).toReal * (p₂ b - p₁ (ideal q))) univ
        simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using habs
      refine htri.trans ?_
      rw [← add_sum_erase univ _ (mem_univ (ideal q))]
      have hmain : (realOra q (ideal q)).toReal * |p₂ (ideal q) - p₁ (ideal q)| ≤ (n : ℝ) * η := by
        have hprob_le1 : (realOra q (ideal q)).toReal ≤ 1 := by
          have htot := Cslib.Probability.PMF.sum_toReal (realOra q)
          rw [← add_sum_erase univ _ (mem_univ (ideal q))] at htot
          have hrest_nn : 0 ≤ ∑ b ∈ univ.erase (ideal q), (realOra q b).toReal :=
            sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
          linarith
        calc (realOra q (ideal q)).toReal * |p₂ (ideal q) - p₁ (ideal q)|
            ≤ 1 * ((n : ℝ) * η) :=
              mul_le_mul hprob_le1 (ih (ideal q)) (abs_nonneg _) zero_le_one
          _ = (n : ℝ) * η := one_mul _
      have htail : ∑ b ∈ univ.erase (ideal q), (realOra q b).toReal * |p₂ b - p₁ (ideal q)| ≤
        η := by
        have hpt_le1 (b : subSpec q) : |p₂ b - p₁ (ideal q)| ≤ 1 := by
          have hp2_0 : 0 ≤ p₂ b := ENNReal.toReal_nonneg
          have hp2_1 : p₂ b ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top
              (Cslib.Probability.PMF.toOuterMeasure_le_one _ E)
          have hp1_0 : 0 ≤ p₁ (ideal q) := ENNReal.toReal_nonneg
          have hp1_1 : p₁ (ideal q) ≤ 1 := by
            simpa using ENNReal.toReal_mono ENNReal.one_ne_top
              (Cslib.Probability.PMF.toOuterMeasure_le_one _ E)
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        calc ∑ b ∈ univ.erase (ideal q), (realOra q b).toReal * |p₂ b - p₁ (ideal q)|
            ≤ ∑ b ∈ univ.erase (ideal q), (realOra q b).toReal * 1 :=
              sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hpt_le1 b) ENNReal.toReal_nonneg
          _ = 1 - (realOra q (ideal q)).toReal := by
              simp only [mul_one]
              have htot := Cslib.Probability.PMF.sum_toReal (realOra q)
              rw [← add_sum_erase univ _ (mem_univ (ideal q))] at htot
              linarith
          _ ≤ η := herr q
      push_cast
      linarith

/-- Combined total-variation drift bound for `substSubOracle`. -/
theorem evalWith_substSubOracle_tv_le {SubQuery ExtQuery : Type*} {subSpec : SubQuery → Type}
    [∀ q, Finite (subSpec q)] {extSpec : ExtQuery → Type} {α : Type}
    {P : ProbOracleComp subSpec α} {Q : ℕ}
    (hP : ProbOracleComp.IsQueryBounded P Q)
    (ideal : (q : SubQuery) → subSpec q)
    (impl : (q : SubQuery) → ProbOracleComp extSpec (subSpec q))
    (extOra : (e : ExtQuery) → PMF (extSpec e))
    {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ q,
      1 - (OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle extOra)
        (impl q) (ideal q)).toReal ≤ η)
    (E : Set α) :
    |((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle extOra)
        (substSubOracle impl P)).toOuterMeasure E).toReal -
      ((OracleComp.evalWith
          (OracleComp.sumHandler ProbComp.unifOracle (fun q ↦ PMF.pure (ideal q)))
          P).toOuterMeasure E).toReal| ≤ (Q : ℝ) * η := by
  rw [evalWith_substSubOracle]
  exact evalWith_tv_le_of_isQueryBounded hP ideal _ hη herr E

/-! #### Empirical Fourier Estimation: Claim 2.11 and Claim 2.9 -/

/-- Sample count $\lceil 2 \ln(2 / \delta) / \varepsilon^2 \rceil$ sufficient for additive error
`ε` with failure probability at most `δ` in Hoeffding Fourier estimation
(`main-no-comments.tex:340,376`). -/
@[expose] noncomputable def fourierSampleCount (ε δ : ℝ) : ℕ :=
  Nat.ceil (2 * Real.log (2 / δ) / ε ^ 2)

/-- Ceiling upper bound for `fourierSampleCount`: if `2 * log (2 / δ) / ε ^ 2 ≤ n`, then
`fourierSampleCount ε δ ≤ n`. -/
theorem fourierSampleCount_le_of_le {ε δ : ℝ} {n : ℕ}
    (h : 2 * Real.log (2 / δ) / ε ^ 2 ≤ n) : fourierSampleCount ε δ ≤ n :=
  Nat.ceil_le.mpr h

/-- Real-cast upper bound `(fourierSampleCount ε δ : ℝ) ≤ 2 * log (2 / δ) / ε ^ 2 + 1` when
nonnegative. -/
theorem fourierSampleCount_cast_le_add_one {ε δ : ℝ}
    (h : 0 ≤ 2 * Real.log (2 / δ) / ε ^ 2) :
    (fourierSampleCount ε δ : ℝ) ≤ 2 * Real.log (2 / δ) / ε ^ 2 + 1 :=
  (Nat.ceil_lt_add_one h).le

/-- Antitonicity of `fourierSampleCount` in the failure probability `δ > 0`. -/
theorem fourierSampleCount_anti_delta {ε δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ : δ₁ ≤ δ₂) :
    fourierSampleCount ε δ₂ ≤ fourierSampleCount ε δ₁ := by
  rw [fourierSampleCount, fourierSampleCount]
  refine Nat.ceil_mono (div_le_div_of_nonneg_right ?_ (sq_nonneg ε))
  have hδ₂ : 0 < δ₂ := lt_of_lt_of_le hδ₁ hδ
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) hδ₁ hδ))
    (by norm_num)

/-- Exponential tail bound for `fourierSampleCount`: when `m ≥ fourierSampleCount ε δ`,
`2 * exp (- m * ε ^ 2 / 2) ≤ δ`. -/
theorem two_mul_exp_neg_le_of_fourierSampleCount {ε δ : ℝ} {m : ℕ}
    (hε : 0 < ε) (hδ : 0 < δ) (hm : fourierSampleCount ε δ ≤ m) :
    2 * Real.exp (-((m : ℝ) * ε ^ 2) / 2) ≤ δ := by
  have hceil : 2 * Real.log (2 / δ) / ε ^ 2 ≤ m :=
    (Nat.ceil_le.mp hm)
  have hlog : Real.log (2 / δ) ≤ (m : ℝ) * ε ^ 2 / 2 := by
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    rw [div_le_iff₀ hε2] at hceil
    linarith
  have hexp : Real.exp (-((m : ℝ) * ε ^ 2) / 2) ≤ δ / 2 := by
    have hpos : 0 < δ / 2 := by positivity
    rw [← Real.exp_log hpos]
    refine Real.exp_le_exp.mpr ?_
    have hinv : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [show δ / 2 = (2 / δ)⁻¹ by field_simp, Real.log_inv]
    linarith
  linarith

/-- Union-bound conditioning lemma for `PMF.bind`: if `A` fails under `p` with probability at most
`δ₁` and for every `a ∈ A`, `E` occurs under `q a` with probability at most `δ₂` (`0 ≤ δ₂`), then
`E` occurs under `p.bind q` with probability at most `δ₁ + δ₂`. -/
theorem toOuterMeasure_bind_le_add {α β : Type*} (p : PMF α) (q : α → PMF β)
    (A : Set α) (E : Set β) {δ₁ δ₂ : ℝ}
    (hA : (p.toOuterMeasure Aᶜ).toReal ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hE : ∀ a ∈ A, ((q a).toOuterMeasure E).toReal ≤ δ₂) :
    ((p.bind q).toOuterMeasure E).toReal ≤ δ₁ + δ₂ := by
  classical
  have hle_enn : (p.bind q).toOuterMeasure E ≤ p.toOuterMeasure Aᶜ + ENNReal.ofReal δ₂ := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    have hpt (a : α) :
        p a * (q a).toOuterMeasure E ≤ Aᶜ.indicator p a + p a * ENNReal.ofReal δ₂ := by
      by_cases ha : a ∈ A
      · have hnot : a ∉ Aᶜ := by simpa using ha
        rw [Set.indicator_of_notMem hnot, zero_add]
        have hqa : (q a).toOuterMeasure E ≤ ENNReal.ofReal δ₂ :=
          (ENNReal.le_ofReal_iff_toReal_le (Cslib.Probability.PMF.toOuterMeasure_ne_top _ E)
            hδ₂).mpr (hE a ha)
        exact mul_le_mul_right hqa (p a)
      · have hmem : a ∈ Aᶜ := ha
        rw [Set.indicator_of_mem hmem]
        calc p a * (q a).toOuterMeasure E
            ≤ p a * 1 := mul_le_mul_right (Cslib.Probability.PMF.toOuterMeasure_le_one _ E) (p a)
          _ = p a := mul_one _
          _ ≤ p a + p a * ENNReal.ofReal δ₂ := le_self_add
    calc (∑' a, p a * (q a).toOuterMeasure E)
        ≤ ∑' a, (Aᶜ.indicator p a + p a * ENNReal.ofReal δ₂) := tsum_le_tsum hpt
      _ = (∑' a, Aᶜ.indicator p a) + ∑' a, p a * ENNReal.ofReal δ₂ := tsum_add
      _ = (∑' a, Aᶜ.indicator p a) + ENNReal.ofReal δ₂ := by
          rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨Cslib.Probability.PMF.toOuterMeasure_ne_top p Aᶜ,
      ENNReal.ofReal_ne_top⟩) hle_enn
  rw [ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top p Aᶜ) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hδ₂] at htoReal
  linarith

/-- Generic `m`-sample empirical mean algorithm for a bounded score `s : α → ℝ` on an oracle trial
`T : ProbOracleComp spec α`. -/
@[expose] noncomputable def empiricalMeanAlg {Query : Type*} {spec : Query → Type} {α : Type}
    (T : ProbOracleComp spec α) (s : α → ℝ) (m : ℕ) : ProbOracleComp spec ℝ :=
  (fun ω : Fin m → α ↦ (∑ j : Fin m, s (ω j)) / (m : ℝ)) <$> replicateFin m T

/-- Concentration of `empiricalMeanAlg`: if `T` uses at most `q` queries and `|s a| ≤ 1` everywhere,
then for `m ≥ fourierSampleCount ε δ`, `empiricalMeanAlg T s m` uses at most `m * q` queries and
deviates from its exact expectation by `≥ ε` with probability at most `δ`. -/
theorem empiricalMeanAlg_spec {Query : Type*} {spec : Query → Type} {α : Type} [Fintype α]
    {ora : (e : Query) → PMF (spec e)}
    {T : ProbOracleComp spec α} {q : ℕ} (hT : ProbOracleComp.IsQueryBounded T q)
    (s : α → ℝ) (hs : ∀ a, |s a| ≤ 1)
    {ε δ : ℝ} {m : ℕ} (hε : 0 < ε) (hδ : 0 < δ) (hm : fourierSampleCount ε δ ≤ m) :
    ProbOracleComp.IsQueryBounded (empiricalMeanAlg T s m) (m * q) ∧
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
          (empiricalMeanAlg T s m)).toOuterMeasure
        {r | ε ≤ |r - ∑ a : α,
          ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora) T) a).toReal *
            s a|}).toReal ≤ δ := by
  set pT := OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora) T
  refine ⟨isQueryBounded_map _ (isQueryBounded_replicateFin m hT), ?_⟩
  have heval : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
      (empiricalMeanAlg T s m) =
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ pT).map
        (fun ω ↦ (∑ j : Fin m, s (ω j)) / (m : ℝ)) := by
    simp [empiricalMeanAlg, pT]
  rw [heval, PMF.toOuterMeasure_map_apply]
  have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
    (m := m) pT s hs hε.le
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal.trans (two_mul_exp_neg_le_of_fourierSampleCount hε hδ hm)

/-- Single sample pair `(x, b)` for estimating a Fourier coefficient of a bounded function via
algorithm `A` (`main-no-comments.tex:380-383`). -/
@[expose] noncomputable def fourierBoundedTrial {κ : Type} {Query : Type*} {spec : Query → Type}
    [Fintype κ] [DecidableEq κ]
    (A : (κ → Bool) → ProbOracleComp spec Bool) :
    ProbOracleComp spec ((κ → Bool) × Bool) := do
  let x ← sampleUniform (κ → Bool)
  let b ← A x
  return (x, b)

/-- Empirical Fourier estimator for a bounded function computed by randomized algorithm `A` using
`m` independent trials (`claim:estimate Fourier non-Boolean`, `main-no-comments.tex:372-388`). -/
@[expose] noncomputable def estimateFourierBounded {κ : Type} {Query : Type*} {spec : Query → Type}
    [Fintype κ] [DecidableEq κ]
    (A : (κ → Bool) → ProbOracleComp spec Bool) (S : Finset κ) (m : ℕ) :
    ProbOracleComp spec ℝ :=
  (fun ω : Fin m → (κ → Bool) × Bool ↦
    (∑ j : Fin m, signVal (ω j).2 * chi ℝ S (ω j).1) / (m : ℝ)) <$>
    replicateFin m (fourierBoundedTrial A)

/-- Standalone worst-case query bound for `fourierBoundedTrial`. -/
public theorem isQueryBounded_fourierBoundedTrial {κ : Type} {Query : Type*}
    {spec : Query → Type} [Fintype κ] [DecidableEq κ]
    {A : (κ → Bool) → ProbOracleComp spec Bool} {q : ℕ}
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) q) :
    ProbOracleComp.IsQueryBounded (fourierBoundedTrial A) q := by
  simpa [fourierBoundedTrial] using
    (isQueryBounded_sampleUniform (κ → Bool)).bind fun x ↦
      isQueryBounded_map (fun b ↦ (x, b)) (hA_q x)

/-- Standalone worst-case query bound for `estimateFourierBounded`. -/
public theorem isQueryBounded_estimateFourierBounded {κ : Type} {Query : Type*}
    {spec : Query → Type} [Fintype κ] [DecidableEq κ]
    {A : (κ → Bool) → ProbOracleComp spec Bool} {q : ℕ}
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) q) (S : Finset κ) (m : ℕ) :
    ProbOracleComp.IsQueryBounded (estimateFourierBounded A S m) (m * q) :=
  isQueryBounded_map _ (isQueryBounded_replicateFin m (isQueryBounded_fourierBoundedTrial hA_q))

/-- Output distribution of `estimateFourierBounded` as a mapped product of trials. -/
public theorem evalWith_estimateFourierBounded {κ : Type} {Query : Type*}
    {spec : Query → Type} [Fintype κ] [DecidableEq κ]
    (h : (q : ℕ ⊕ Query) → PMF ((probOracleSpec spec) q))
    (A : (κ → Bool) → ProbOracleComp spec Bool) (S : Finset κ) (m : ℕ) :
    OracleComp.evalWith h (estimateFourierBounded A S m) =
      (OracleComp.evalWith h (replicateFin m (fourierBoundedTrial A))).map
        (fun ω ↦ (∑ j : Fin m, signVal (ω j).2 * chi ℝ S (ω j).1) / (m : ℝ)) := by
  rw [estimateFourierBounded, OracleComp.evalWith_map]

/-- Claim 2.11 (`claim:estimate Fourier non-Boolean`, `main-no-comments.tex:372-388`): if `A` is a
randomized algorithm for bounded `h : (κ → Bool) → ℝ` making at most `q` queries per evaluation,
then for `m ≥ fourierSampleCount ε δ`, `estimateFourierBounded A S m` makes at most `m * q`
queries and approximates `fourierCoeff h S` within `±ε` with failure probability at most `δ`. -/
public theorem claim_estimate_fourier_bounded {κ : Type} {Query : Type*} {spec : Query → Type}
    [Fintype κ] [DecidableEq κ]
    {ora : (e : Query) → PMF (spec e)} {h : (κ → Bool) → ℝ}
    {A : (κ → Bool) → ProbOracleComp spec Bool} {q : ℕ}
    (hAlg : IsRandomizedBoundedAlg ora h A)
    (hA_q : ∀ x, ProbOracleComp.IsQueryBounded (A x) q)
    (S : Finset κ) {ε δ : ℝ} {m : ℕ}
    (hε : 0 < ε) (hδ : 0 < δ) (hm : fourierSampleCount ε δ ≤ m) :
    ProbOracleComp.IsQueryBounded (estimateFourierBounded A S m) (m * q) ∧
      ((OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle ora)
          (estimateFourierBounded A S m)).toOuterMeasure
        {r | ε ≤ |r - fourierCoeff h S|}).toReal ≤ δ := by
  refine ⟨isQueryBounded_estimateFourierBounded hA_q S m, ?_⟩
  set H := OracleComp.sumHandler ProbComp.unifOracle ora
  set pTrial := OracleComp.evalWith H (fourierBoundedTrial A)
  set s : (κ → Bool) × Bool → ℝ := fun xb ↦ signVal xb.2 * chi ℝ S xb.1
  have hs_abs (xb : (κ → Bool) × Bool) : |s xb| ≤ 1 := by
    simp [s, chi, abs_mul, Finset.abs_prod]
  have hmean : ∑ xb : (κ → Bool) × Bool, (pTrial xb).toReal * s xb = fourierCoeff h S := by
    have hpTrial : pTrial = (PMF.uniformOfFintype (κ → Bool)).bind
        (fun x ↦ (OracleComp.evalWith H (A x)).map (fun b ↦ (x, b))) := by
      simp [pTrial, fourierBoundedTrial, H, bind_pure_comp]
    rw [hpTrial, Cslib.Probability.PMF.sum_bind_mul]
    have dinner (x : κ → Bool) :
        ∑ xb : (κ → Bool) × Bool,
          (((OracleComp.evalWith H (A x)).map (fun b ↦ (x, b))) xb).toReal * s xb =
          h x * chi ℝ S x := by
      rw [Cslib.Probability.PMF.sum_map_mul]
      have hpull : (∑ b : Bool, ((OracleComp.evalWith H (A x)) b).toReal * s (x, b)) =
          (∑ b : Bool, ((OracleComp.evalWith H (A x)) b).toReal * signVal b) * chi ℝ S x := by
        rw [sum_mul]; exact sum_congr rfl fun b _ ↦ by dsimp [s]; ring
      rw [hpull, sum_bool_toReal_mul_signVal, hAlg.expect_eq x]
    simp_rw [dinner]
    rw [Cslib.Probability.PMF.sum_uniformOfFintype_toReal_mul]
    rfl
  have heval : OracleComp.evalWith H (estimateFourierBounded A S m) =
      (Cslib.Probability.PMF.pi fun _ : Fin m ↦ pTrial).map
        (fun ω ↦ (∑ j : Fin m, s (ω j)) / (m : ℝ)) := by
    simp [estimateFourierBounded, s, pTrial]
  rw [heval, PMF.toOuterMeasure_map_apply]
  have hhoeff := Cslib.Probability.PMF.pi_abs_sum_div_sub_sum_mul_ge_le
    (m := m) pTrial s hs_abs hε.le
  rw [hmean] at hhoeff
  have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhoeff
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal.trans (two_mul_exp_neg_le_of_fourierSampleCount hε hδ hm)

/-- `queryFn` is a 1-query unbiased randomized algorithm for `toRealSign f`. -/
theorem isRandomizedBoundedAlg_queryFn {ι : Type*} (f : (ι → Bool) → Bool) :
    IsRandomizedBoundedAlg (fnOracle f) (toRealSign f) queryFn where
  abs_le_one x := (abs_toRealSign f x).le
  expect_eq x := by
    have hev : OracleComp.evalWith (OracleComp.sumHandler ProbComp.unifOracle (fnOracle f))
        (queryFn x) = PMF.pure (f x) := evalQueryAlg_queryFn f x
    rw [hev, pmfSignExpect_pure]
    rfl

/-- Empirical Fourier estimator for a Boolean function `f` on subset `S` using `m` queries
(`claim:estimate Fourier`, `main-no-comments.tex:336-341`). -/
@[expose] noncomputable def estimateFourierBool {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (m : ℕ) : QueryAlg ι ℝ :=
  estimateFourierBounded queryFn S m

/-- Claim 2.9 (`claim:estimate Fourier`, `main-no-comments.tex:336-341`): for every Boolean
function `f : (ι → Bool) → Bool`, subset `S : Finset ι`, `0 < ε`, `0 < δ`, and
`m ≥ fourierSampleCount ε δ`, `estimateFourierBool S m` makes at most `m` queries to `f` and
estimates `fourierCoeff (toRealSign f) S` within `±ε` with failure probability at most `δ`. -/
public theorem claim_estimate_fourier_bool {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (S : Finset ι) {ε δ : ℝ} {m : ℕ}
    (hε : 0 < ε) (hδ : 0 < δ) (hm : fourierSampleCount ε δ ≤ m) :
    ProbOracleComp.IsQueryBounded (estimateFourierBool S m) m ∧
      ((evalQueryAlg (estimateFourierBool S m) f).toOuterMeasure
        {r | ε ≤ |r - fourierCoeff (toRealSign f) S|}).toReal ≤ δ := by
  have h := claim_estimate_fourier_bounded (isRandomizedBoundedAlg_queryFn f)
    isQueryBounded_queryFn S hε hδ hm
  exact ⟨h.1.mono (Nat.mul_one m).le, h.2⟩

end OracleEstimation

end Papers.arxiv_2106_00287
