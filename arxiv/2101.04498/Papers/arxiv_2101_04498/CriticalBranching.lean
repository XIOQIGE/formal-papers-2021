module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, S. Redner, "Immortal
   Branching Processes", arXiv:2101.04498, https://arxiv.org/abs/2101.04498, DOI:
   https://doi.org/10.1016/j.physa.2021.125853. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Critical Branching Process: Distribution, Extinction, and Exponential Ansatz

This module formalizes Section 2 (`\label{sec:classic}`, `main.tex:218-263`) of P. L. Krapivsky
and S. Redner, *Immortal Branching Processes* (`arXiv:2101.04498`), in Lean with standard
axioms.

For the continuous-time critical binary branching process starting from a single particle at
$t = 0$ (with equal unit birth and death rates $P \to P + P$ and $P \to \emptyset$), the
population-size distribution $P_m(t)$ satisfies the master equation
$$\frac{dP_m}{dt} = (m + 1) P_{m + 1} - 2 m P_m + (m - 1) P_{m - 1} \qquad (m \ge 1)$$
with initial condition $P_m(0) = \delta_{m, 1}$, and admits the closed-form geometric law
$$P_0(t) = \frac{t}{1 + t}, \qquad P_m(t) = \frac{t^{m - 1}}{(1 + t)^{m + 1}} \quad (m \ge 1).$$

## Main declarations

- `Papers.arxiv_2101_04498.criticalBranchingProb`: exact population-size probabilities $P_m(t)$
  for $m \ge 0$, together with positivity, boundedness, continuity, and interval integral
  identities.
- `Papers.arxiv_2101_04498.criticalBranchingMeasure`: probability measure on $\mathbb{N}$ at
  time $t$, generating series, eventual extinction, and divergence of the mean extinction time.
- `Papers.arxiv_2101_04498.IsCriticalBranchingSol`: differential master equation for $m \ge 1$
  on $[0, \infty)$.
- `Papers.arxiv_2101_04498.criticalExpAnsatz`: geometric ansatz $P_m(t) = A(t)\,a(t)^{m - 1}$,
  its ODE reduction (`isCriticalBranchingSol_criticalExpAnsatz_iff`), and initial-value uniqueness
  on $[0, \infty)$ (`criticalExpAnsatz_eq_criticalBranchingProb_of_hasDerivWithinAt`).

## Source correspondence

- `\label{sec:classic}` (`main.tex:218-263`):
  - `\eqref{master}` (`main.tex:224-231`): `IsCriticalBranchingSol`,
    `hasDerivAt_criticalBranchingProb`, `isCriticalBranchingSol_criticalBranchingProb`.
  - `\eqref{exp}` (`main.tex:236-242`): `criticalExpAnsatz`,
    `isCriticalBranchingSol_criticalExpAnsatz_iff`,
    `eq_criticalExpAnsatz_params_of_hasDerivWithinAt`,
    `criticalExpAnsatz_eq_criticalBranchingProb_of_hasDerivWithinAt`.
  - `\eqref{classical}` (`main.tex:244-246`): `criticalBranchingProb`,
    `criticalBranchingProb_of_pos`, `hasSum_criticalBranchingProb`,
    `criticalBranchingMeasure`.
  - Survival probability and eventual extinction (`main.tex:254-258`):
    `hasSum_criticalBranchingProb_succ`, `tendsto_tsum_criticalBranchingProb_succ_atTop`,
    `not_integrableOn_one_sub_criticalBranchingProb_zero`,
    `not_integrableOn_mul_criticalBranchingProb_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_04498

/-! ### 1. Exact population distribution `criticalBranchingProb` -/

/-- Population-size probability $P_m(t)$ at time $t$ for the classical critical binary branching
process started from a single particle at $t = 0$: $P_0(t) = t / (1 + t)$ and
$P_m(t) = t^{m - 1} / (1 + t)^{m + 1}$ for $m \ge 1$. -/
noncomputable def criticalBranchingProb (m : ℕ) (t : ℝ) : ℝ :=
  if m = 0 then t / (1 + t) else t ^ (m - 1) / (1 + t) ^ (m + 1)

/-- Explicit piecewise formula for `criticalBranchingProb`. -/
theorem criticalBranchingProb_def (m : ℕ) (t : ℝ) :
    criticalBranchingProb m t =
      if m = 0 then t / (1 + t) else t ^ (m - 1) / (1 + t) ^ (m + 1) := by
  rfl

@[simp]
theorem criticalBranchingProb_zero_left (t : ℝ) :
    criticalBranchingProb 0 t = t / (1 + t) := by
  rfl

@[simp]
theorem criticalBranchingProb_succ (n : ℕ) (t : ℝ) :
    criticalBranchingProb (n + 1) t = t ^ n / (1 + t) ^ (n + 2) := by
  simp [criticalBranchingProb]

/-- Single-cell population probability $P_1(t) = (1 + t)^{-2}$ in critical branching. -/
theorem criticalBranchingProb_one (t : ℝ) :
    criticalBranchingProb 1 t = 1 / (1 + t) ^ 2 := by
  simp [criticalBranchingProb]

/-- Initial distribution $P_m(0) = \delta_{m, 1}$ at time $t = 0$. -/
@[simp]
theorem criticalBranchingProb_zero_right (m : ℕ) :
    criticalBranchingProb m 0 = if m = 1 then 1 else 0 := by
  rcases m with _ | _ | n <;> simp [criticalBranchingProb]

/-- Closed-form population-size probability $P_m(t) = t^{m - 1} / (1 + t)^{m + 1}$ for $m \ge 1$. -/
theorem criticalBranchingProb_of_pos {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    criticalBranchingProb m t = t ^ (m - 1) / (1 + t) ^ (m + 1) := by
  have hm0 : m ≠ 0 := by omega
  simp [criticalBranchingProb, hm0]

/-- Nonnegativity of $P_m(t)$ for $t \ge 0$. -/
theorem criticalBranchingProb_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ criticalBranchingProb m t := by
  rcases m with _ | n
  · simp only [criticalBranchingProb_zero_left]; positivity
  · simp only [criticalBranchingProb_succ]; positivity

/-- Strict positivity of $P_m(t)$ for $t > 0$. -/
theorem criticalBranchingProb_pos (m : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < criticalBranchingProb m t := by
  rcases m with _ | n
  · simp only [criticalBranchingProb_zero_left]; positivity
  · simp only [criticalBranchingProb_succ]; positivity

/-- Upper bound $P_m(t) \le 1$ for $t \ge 0$. -/
theorem criticalBranchingProb_le_one (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    criticalBranchingProb m t ≤ 1 := by
  have h1t : 0 < 1 + t := by linarith
  rcases m with _ | n
  · simp only [criticalBranchingProb_zero_left]
    rw [div_le_one h1t]; linarith
  · simp only [criticalBranchingProb_succ]
    rw [div_le_one (pow_pos h1t _)]
    exact (pow_le_pow_left₀ ht (by linarith) n).trans (pow_le_pow_right₀ (by linarith) (by omega))

private lemma mul_pow_mul_one_sub_le_one (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((n + 1 : ℕ) : ℝ) * r ^ n * (1 - r) ≤ 1 - r ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 + 1 : ℕ) : ℝ) * r ^ (k + 1) * (1 - r) =
        (((k + 1 : ℕ) : ℝ) * r ^ k * (1 - r)) * r + r ^ (k + 1) * (1 - r) := by push_cast; ring
    rw [hstep, pow_succ r (k + 1)]
    have hmul := mul_le_mul_of_nonneg_right ih hr0
    have hpow0 : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 (k + 1)
    have hpow1 : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1
    nlinarith

/-- Uniform upper bound $m P_m(t) \le (1 + t)^{-1}$ for $m \ge 1$ and $t \ge 0$. -/
theorem mul_criticalBranchingProb_le {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    (m : ℝ) * criticalBranchingProb m t ≤ 1 / (1 + t) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  have h1t : 0 < 1 + t := by linarith
  let r : ℝ := t / (1 + t)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := (div_le_one h1t).mpr (by linarith)
  have hprob : ((n + 1 : ℕ) : ℝ) * criticalBranchingProb (n + 1) t =
      (((n + 1 : ℕ) : ℝ) * r ^ n * (1 - r)) * (1 / (1 + t)) := by
    simp only [criticalBranchingProb_succ, r, div_pow]; field_simp; ring
  rw [hprob]
  have hle1 : ((n + 1 : ℕ) : ℝ) * r ^ n * (1 - r) ≤ 1 :=
    (mul_pow_mul_one_sub_le_one n hr0 hr1).trans (by linarith [pow_nonneg hr0 (n + 1)])
  simpa using mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ 1 / (1 + t))

/-- Continuity of $t \mapsto P_m(t)$ on $(-1, \infty)$. -/
theorem continuousOn_criticalBranchingProb (m : ℕ) :
    ContinuousOn (criticalBranchingProb m) (Set.Ioi (-1)) := by
  rcases m with _ | n
  · rw [show criticalBranchingProb 0 = fun t : ℝ ↦ t / (1 + t) from
      funext criticalBranchingProb_zero_left]
    exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun t ht ↦ by
      linarith [Set.mem_Ioi.mp ht]
  · rw [show criticalBranchingProb (n + 1) = fun t : ℝ ↦ t ^ n / (1 + t) ^ (n + 2) from
      funext (criticalBranchingProb_succ n)]
    exact (continuousOn_id.pow n).div ((continuousOn_const.add continuousOn_id).pow (n + 2))
      fun t ht ↦ pow_ne_zero _ (by linarith [Set.mem_Ioi.mp ht])

/-- Continuity of $t \mapsto P_m(t)$ on $[0, \infty)$. -/
theorem continuousOn_criticalBranchingProb_Ici (m : ℕ) :
    ContinuousOn (criticalBranchingProb m) (Set.Ici 0) :=
  (continuousOn_criticalBranchingProb m).mono fun _ ht ↦
    Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp ht])

/-- Exact antiderivative identity $\frac{d}{dt}\bigl(\frac{t}{1 + t}\bigr)^m = m P_m(t)$ for
$m \ge 1$ and $t > -1$. -/
theorem hasDerivAt_pow_div_one_add {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun s : ℝ ↦ (s / (1 + s)) ^ m) ((m : ℝ) * criticalBranchingProb m t) t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  have h1t : 1 + t ≠ 0 := by linarith
  have hquot : HasDerivAt (fun s : ℝ ↦ s / (1 + s)) (1 / (1 + t) ^ 2) t :=
    ((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h1t).congr_deriv (by ring)
  refine (hquot.fun_pow (n + 1)).congr_deriv ?_
  simp only [criticalBranchingProb_succ, Nat.add_sub_cancel, div_pow]; field_simp; ring

/-- Exact interval integral $\int_a^b m P_m(s)\,ds = \bigl(\frac{b}{1 + b}\bigr)^m -
\bigl(\frac{a}{1 + a}\bigr)^m$ for $m \ge 1$ and $a, b > -1$. -/
theorem intervalIntegral_mul_criticalBranchingProb_of_gt_neg_one {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    (∫ s in a..b, (m : ℝ) * criticalBranchingProb m s) =
      (b / (1 + b)) ^ m - (a / (1 + a)) ^ m := by
  have huIcc : Set.uIcc a b ⊆ Set.Ioi (-1) := fun s hs ↦ by
    simp only [Set.mem_Ioi]
    rcases Set.mem_uIcc.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_pow_div_one_add hm (huIcc hs))
    (continuousOn_const.mul ((continuousOn_criticalBranchingProb m).mono huIcc)).intervalIntegrable

/-- Exact interval integral $\int_a^b m P_m(s)\,ds = \bigl(\frac{b}{1 + b}\bigr)^m -
\bigl(\frac{a}{1 + a}\bigr)^m$ for $m \ge 1$ and $a, b \ge 0$. -/
theorem intervalIntegral_mul_criticalBranchingProb {m : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ s in a..b, (m : ℝ) * criticalBranchingProb m s) =
      (b / (1 + b)) ^ m - (a / (1 + a)) ^ m :=
  intervalIntegral_mul_criticalBranchingProb_of_gt_neg_one hm (by linarith) (by linarith)

/-! ### 2. Generating series, probability measure, and extinction -/

/-- Exact probability generating series $\sum_{m \ge 1} P_m(t)\,z^m =
\frac{z}{(1 + t)(1 + t - t z)}$ for $t \ge 0$ and $|t z| < 1 + t$. -/
theorem hasSum_criticalBranchingProb_mul_pow {t z : ℝ} (ht : 0 ≤ t) (hz : |t * z| < 1 + t) :
    HasSum (fun n : ℕ ↦ criticalBranchingProb (n + 1) t * z ^ (n + 1))
      (z / ((1 + t) * (1 + t - t * z))) := by
  have h1t : 0 < 1 + t := by linarith
  have hr : |t * z / (1 + t)| < 1 := by rwa [abs_div, abs_of_pos h1t, div_lt_one h1t]
  have hgeom := (hasSum_geometric_of_abs_lt_one hr).mul_left (z / (1 + t) ^ 2)
  have hfun : (fun n : ℕ ↦ z / (1 + t) ^ 2 * (t * z / (1 + t)) ^ n) =
      fun n : ℕ ↦ criticalBranchingProb (n + 1) t * z ^ (n + 1) := by
    ext n; simp only [criticalBranchingProb_succ, div_pow, mul_pow]; field_simp; ring
  rw [hfun] at hgeom
  convert hgeom using 1
  have hden : 1 + t - t * z ≠ 0 := by linarith [le_abs_self (t * z)]
  field_simp

/-- Exact survival-probability summation $\sum_{m \ge 1} P_m(t) = (1 + t)^{-1}$ for $t \ge 0$. -/
theorem hasSum_criticalBranchingProb_succ {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ ↦ criticalBranchingProb (n + 1) t) (1 / (1 + t)) := by
  have hz : |t * 1| < 1 + t := by rw [mul_one, abs_of_nonneg ht]; linarith
  convert hasSum_criticalBranchingProb_mul_pow ht hz using 1
  · ext n; simp
  · have : 1 + t ≠ 0 := by linarith
    field_simp; ring

/-- Summability of $(P_{n + 1}(t))_{n \ge 0}$ for $t \ge 0$. -/
theorem summable_criticalBranchingProb_succ {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ ↦ criticalBranchingProb (n + 1) t) :=
  (hasSum_criticalBranchingProb_succ ht).summable

/-- Survival probability identity $\sum_{m = 1}^\infty P_m(t) = (1 + t)^{-1}$ for $t \ge 0$. -/
theorem tsum_criticalBranchingProb_succ {t : ℝ} (ht : 0 ≤ t) :
    (∑' n : ℕ, criticalBranchingProb (n + 1) t) = 1 / (1 + t) :=
  (hasSum_criticalBranchingProb_succ ht).tsum_eq

/-- Total probability normalization $\sum_{m = 0}^\infty P_m(t) = 1$ for $t \ge 0$. -/
theorem hasSum_criticalBranchingProb {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun m : ℕ ↦ criticalBranchingProb m t) 1 := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, criticalBranchingProb_zero_left]
  convert hasSum_criticalBranchingProb_succ ht using 1
  have : 1 + t ≠ 0 := by linarith
  field_simp; ring

/-- Summability of $(P_m(t))_{m \ge 0}$ for $t \ge 0$. -/
theorem summable_criticalBranchingProb {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun m : ℕ ↦ criticalBranchingProb m t) :=
  (hasSum_criticalBranchingProb ht).summable

/-- Normalization $\sum_{m = 0}^\infty P_m(t) = 1$ as a `tsum` identity for $t \ge 0$. -/
theorem tsum_criticalBranchingProb {t : ℝ} (ht : 0 ≤ t) :
    (∑' m : ℕ, criticalBranchingProb m t) = 1 :=
  (hasSum_criticalBranchingProb ht).tsum_eq

/-- Population-size probability measure on $\mathbb{N}$ at time $t$: for $t \ge 0$, the weighted
Dirac sum $\sum_{m = 0}^\infty P_m(t)\,\delta_m$; for $t < 0$, the initial point mass
$\delta_1$. -/
noncomputable def criticalBranchingMeasure (t : ℝ) : MeasureTheory.Measure ℕ :=
  if 0 ≤ t then
    MeasureTheory.Measure.sum fun m : ℕ ↦
      ENNReal.ofReal (criticalBranchingProb m t) • MeasureTheory.Measure.dirac m
  else
    MeasureTheory.Measure.dirac 1

/-- Explicit piecewise definition of `criticalBranchingMeasure`. -/
theorem criticalBranchingMeasure_def (t : ℝ) :
    criticalBranchingMeasure t =
      if 0 ≤ t then
        MeasureTheory.Measure.sum fun m : ℕ ↦
          ENNReal.ofReal (criticalBranchingProb m t) • MeasureTheory.Measure.dirac m
      else
        MeasureTheory.Measure.dirac 1 := by
  rfl

@[simp]
theorem criticalBranchingMeasure_singleton (t : ℝ) (m : ℕ) :
    criticalBranchingMeasure t {m} =
      if 0 ≤ t then ENNReal.ofReal (criticalBranchingProb m t)
      else if m = 1 then 1 else 0 := by
  by_cases ht : 0 ≤ t
  · simp only [criticalBranchingMeasure, ht, ↓reduceIte,
      MeasureTheory.Measure.sum_apply _ (MeasurableSet.singleton m), smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton m), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  · simp only [criticalBranchingMeasure, ht, ↓reduceIte,
      MeasureTheory.Measure.dirac_apply' _ (MeasurableSet.singleton m), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply, eq_comm]

/-- Singleton measure evaluation `(criticalBranchingMeasure t) {m} = ENNReal.ofReal (P_m(t))`
for $t \ge 0$. -/
theorem criticalBranchingMeasure_singleton_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    criticalBranchingMeasure t {m} = ENNReal.ofReal (criticalBranchingProb m t) := by
  simp [ht]

/-- Real-valued singleton measure evaluation `(criticalBranchingMeasure t).real {m} = P_m(t)`
for $t \ge 0$. -/
theorem criticalBranchingMeasure_real_singleton_of_nonneg (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalBranchingMeasure t).real {m} = criticalBranchingProb m t := by
  rw [MeasureTheory.measureReal_def, criticalBranchingMeasure_singleton_of_nonneg m ht,
    ENNReal.toReal_ofReal (criticalBranchingProb_nonneg m ht)]

/-- `criticalBranchingMeasure t` is a probability measure on $\mathbb{N}$ for every
$t \in \mathbb{R}$. -/
instance instIsProbabilityMeasureCriticalBranchingMeasure (t : ℝ) :
    MeasureTheory.IsProbabilityMeasure (criticalBranchingMeasure t) := by
  rw [MeasureTheory.isProbabilityMeasure_iff]
  by_cases ht : 0 ≤ t
  · simp only [criticalBranchingMeasure, ht, ↓reduceIte,
      MeasureTheory.Measure.sum_apply _ MeasurableSet.univ, smul_apply, smul_eq_mul,
      MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ criticalBranchingProb_nonneg m ht)
      (summable_criticalBranchingProb ht), tsum_criticalBranchingProb ht, ENNReal.ofReal_one]
  · simp only [criticalBranchingMeasure, ht, ↓reduceIte]
    exact MeasureTheory.IsProbabilityMeasure.measure_univ

private lemma tendsto_one_div_one_add_atTop :
    Filter.Tendsto (fun t : ℝ ↦ 1 / (1 + t)) Filter.atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp
    (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) Filter.tendsto_id)).congr
    fun _ ↦ by simp [one_div]

/-- Eventual extinction: the survival probability $\sum_{m \ge 1} P_m(t)$ tends to $0$ as
$t \to \infty$. -/
theorem tendsto_tsum_criticalBranchingProb_succ_atTop :
    Filter.Tendsto (fun t : ℝ ↦ ∑' n : ℕ, criticalBranchingProb (n + 1) t)
      Filter.atTop (nhds 0) := by
  refine tendsto_one_div_one_add_atTop.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  exact (tsum_criticalBranchingProb_succ ht).symm

/-- Eventual extinction: the extinction probability $P_0(t)$ tends to $1$ as $t \to \infty$. -/
theorem tendsto_criticalBranchingProb_zero_atTop :
    Filter.Tendsto (criticalBranchingProb 0) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_one_add_atTop
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (-1 : ℝ)] with t ht
  have : 1 + t ≠ 0 := by linarith
  simp only [criticalBranchingProb_zero_left]; field_simp; ring

private lemma not_integrableOn_Ici_of_antideriv {f F : ℝ → ℝ}
    (hf_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f t) (hf_cont : ContinuousOn f (Set.Ici 0))
    (hF_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt F (f t) t)
    (hF_unbdd : ∀ C : ℝ, ∃ b : ℝ, 0 ≤ b ∧ C < F b - F 0) :
    ¬ MeasureTheory.IntegrableOn f (Set.Ici 0) := by
  intro hint
  obtain ⟨b, hb, hgt⟩ := hF_unbdd (∫ t in Set.Ici 0, f t)
  have huIcc : Set.uIcc 0 b ⊆ Set.Ici 0 := by
    rw [Set.uIcc_of_le hb]; exact Set.Icc_subset_Ici_self
  have hint_eq : (∫ s in (0 : ℝ)..b, f s) = F b - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hF_deriv s (huIcc hs)) (hf_cont.mono huIcc).intervalIntegrable
  have hle : (∫ s in Set.Ioc 0 b, f s) ≤ ∫ t in Set.Ici 0, f t :=
    MeasureTheory.setIntegral_mono_set hint
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ hf_nonneg s hs)
      (Filter.Eventually.of_forall fun _ hs ↦ le_of_lt hs.1)
  rw [intervalIntegral.integral_of_le hb] at hint_eq
  linarith

/-- Infinite mean extinction time (survival-tail form): the survival probability
$1 - P_0(t) = (1 + t)^{-1}$ is not integrable on $[0, \infty)$. -/
theorem not_integrableOn_one_sub_criticalBranchingProb_zero :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ ↦ 1 - criticalBranchingProb 0 t) (Set.Ici 0) := by
  refine not_integrableOn_Ici_of_antideriv (F := fun u ↦ Real.log (1 + u))
    (fun t ht ↦ sub_nonneg.mpr (criticalBranchingProb_le_one 0 ht))
    (continuousOn_const.sub (continuousOn_criticalBranchingProb_Ici 0))
    (fun s hs ↦ ?_) (fun C ↦ ⟨Real.exp (C + 1), (Real.exp_pos _).le, ?_⟩)
  · have h1s : 1 + s ≠ 0 := by linarith
    refine (((hasDerivAt_id' s).const_add 1).log h1s).congr_deriv ?_
    rw [criticalBranchingProb_zero_left]; field_simp; ring
  · have hgt := Real.log_lt_log (Real.exp_pos (C + 1)) (by linarith : Real.exp (C + 1) < 1 + _)
    rw [Real.log_exp] at hgt
    simp only [add_zero, Real.log_one, sub_zero]
    linarith

/-- Infinite mean extinction time (extinction-density form): $t P_0'(t) = t P_1(t) =
t / (1 + t)^2$ is not integrable on $[0, \infty)$. -/
theorem not_integrableOn_mul_criticalBranchingProb_one :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ ↦ t * criticalBranchingProb 1 t) (Set.Ici 0) := by
  refine not_integrableOn_Ici_of_antideriv (F := fun u ↦ Real.log (1 + u) + 1 / (1 + u))
    (fun t ht ↦ mul_nonneg ht (criticalBranchingProb_nonneg 1 ht))
    (continuousOn_id.mul (continuousOn_criticalBranchingProb_Ici 1))
    (fun s hs ↦ ?_) (fun C ↦ ⟨Real.exp (C + 2), (Real.exp_pos _).le, ?_⟩)
  · have h1s : 1 + s ≠ 0 := by linarith
    have hlog := ((hasDerivAt_id' s).const_add 1).log h1s
    have hinv := (hasDerivAt_const s (1 : ℝ)).fun_div ((hasDerivAt_id' s).const_add 1) h1s
    refine (hlog.fun_add hinv).congr_deriv ?_
    rw [criticalBranchingProb_one]; field_simp; ring
  · have hgt := Real.log_lt_log (Real.exp_pos (C + 2)) (by linarith : Real.exp (C + 2) < 1 + _)
    rw [Real.log_exp] at hgt
    have hpos : 0 < 1 / (1 + Real.exp (C + 2)) := by positivity
    simp only [add_zero, Real.log_one, div_one, zero_add]
    linarith

/-! ### 3. Master equation and exponential ansatz -/

/-- A family $P : \mathbb{N} \to \mathbb{R} \to \mathbb{R}$ solves the classical critical
branching master equation on $[0, \infty)$ if for every $m \ge 1$ and $t \ge 0$, $P_m$ has right
derivative $(m + 1) P_{m + 1}(t) - 2 m P_m(t) + (m - 1) P_{m - 1}(t)$ within $[0, \infty)$. -/
def IsCriticalBranchingSol (P : ℕ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt (P m)
      (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)
      (Set.Ici 0) t

/-- Explicit unfolding formula for `IsCriticalBranchingSol`. -/
theorem isCriticalBranchingSol_def (P : ℕ → ℝ → ℝ) :
    IsCriticalBranchingSol P ↔
      ∀ m : ℕ, 1 ≤ m → ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt (P m)
          (((m : ℝ) + 1) * P (m + 1) t - 2 * (m : ℝ) * P m t + ((m : ℝ) - 1) * P (m - 1) t)
          (Set.Ici 0) t := by
  rfl

/-- Extinction-probability rate equation $\frac{dP_0}{dt} = P_1(t)$ for $t > -1$. -/
theorem hasDerivAt_criticalBranchingProb_zero {t : ℝ} (ht : -1 < t) :
    HasDerivAt (criticalBranchingProb 0) (criticalBranchingProb 1 t) t := by
  have h1t : 1 + t ≠ 0 := by linarith
  rw [show criticalBranchingProb 0 = fun s : ℝ ↦ s / (1 + s) from
    funext criticalBranchingProb_zero_left, criticalBranchingProb_one]
  exact ((hasDerivAt_id' t).fun_div ((hasDerivAt_id' t).const_add 1) h1t).congr_deriv (by ring)

/-- Exact derivative of $P_m(t)$ satisfying the critical branching master equation for all $m \ge 1$
and $t > -1$. -/
theorem hasDerivAt_criticalBranchingProb {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : -1 < t) :
    HasDerivAt (criticalBranchingProb m)
      (((m : ℝ) + 1) * criticalBranchingProb (m + 1) t -
        2 * (m : ℝ) * criticalBranchingProb m t +
        ((m : ℝ) - 1) * criticalBranchingProb (m - 1) t) t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  have h1t : 1 + t ≠ 0 := by linarith
  rcases n with _ | k
  · rw [show criticalBranchingProb 1 = fun s : ℝ ↦ 1 / (1 + s) ^ 2 from
      funext criticalBranchingProb_one]
    refine ((hasDerivAt_const t (1 : ℝ)).fun_div (((hasDerivAt_id' t).const_add 1).fun_pow 2)
      (pow_ne_zero 2 h1t)).congr_deriv ?_
    have h2 : criticalBranchingProb 2 t = t / (1 + t) ^ 3 := by simp [criticalBranchingProb]
    rw [h2]; dsimp only
    push_cast; field_simp; ring
  · rw [show criticalBranchingProb (k + 1 + 1) = fun s : ℝ ↦ s ^ (k + 1) / (1 + s) ^ (k + 3) from
      funext (criticalBranchingProb_succ (k + 1))]
    have hnum : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * t ^ k) t := by
      simpa using (hasDerivAt_id' t).fun_pow (k + 1)
    have hden : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (k + 3))
        (((k + 3 : ℕ) : ℝ) * (1 + t) ^ (k + 2)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).fun_pow (k + 3)
    refine (hnum.fun_div hden (pow_ne_zero (k + 3) h1t)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, criticalBranchingProb_succ]
    push_cast; field_simp; ring

/-- The closed-form distribution `criticalBranchingProb` solves the master equation on
$[0, \infty)$. -/
theorem isCriticalBranchingSol_criticalBranchingProb :
    IsCriticalBranchingSol criticalBranchingProb :=
  fun _ hm _ ht ↦ (hasDerivAt_criticalBranchingProb hm (by linarith)).hasDerivWithinAt

/-- Exponential (geometric) ansatz $P_m(t) = A(t)\,a(t)^{m - 1}$ for the population distribution. -/
def criticalExpAnsatz (A a : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  A t * (a t) ^ (m - 1)

/-- Explicit formula for `criticalExpAnsatz`. -/
theorem criticalExpAnsatz_def (A a : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    criticalExpAnsatz A a m t = A t * (a t) ^ (m - 1) := by
  rfl

/-- Evaluation of `criticalExpAnsatz` at $m = 1$. -/
theorem criticalExpAnsatz_one (A a : ℝ → ℝ) (t : ℝ) :
    criticalExpAnsatz A a 1 t = A t := by
  simp [criticalExpAnsatz]

@[simp]
theorem criticalExpAnsatz_succ (A a : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    criticalExpAnsatz A a (n + 1) t = A t * (a t) ^ n := by
  simp [criticalExpAnsatz]

/-- Equivalence between the infinite critical branching master system for the exponential ansatz
$P_m(t) = A(t)\,a(t)^{m - 1}$ (with $a$ differentiable on $[0, \infty)$ and $A(t) \ne 0$) and
the coupled ODEs $A' = 2 A (a - 1)$, $a' = (a - 1)^2$ on $[0, \infty)$. -/
theorem isCriticalBranchingSol_criticalExpAnsatz_iff {A a : ℝ → ℝ}
    (ha : DifferentiableOn ℝ a (Set.Ici 0)) (hA_ne : ∀ t : ℝ, 0 ≤ t → A t ≠ 0) :
    IsCriticalBranchingSol (criticalExpAnsatz A a) ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt A (2 * A t * (a t - 1)) (Set.Ici 0) t ∧
          HasDerivWithinAt a ((a t - 1) ^ 2) (Set.Ici 0) t := by
  constructor
  · intro hsol t ht
    have hA_deriv : HasDerivWithinAt A (2 * A t * (a t - 1)) (Set.Ici 0) t := by
      have h1 := hsol 1 (le_refl 1) t ht
      rw [show criticalExpAnsatz A a 1 = A from funext (criticalExpAnsatz_one A a)] at h1
      refine h1.congr_deriv ?_
      have h2 : criticalExpAnsatz A a 2 t = A t * a t := by simp [criticalExpAnsatz]
      rw [h2]; push_cast; ring
    refine ⟨hA_deriv, ?_⟩
    have ha_diff : HasDerivWithinAt a (derivWithin a (Set.Ici 0) t) (Set.Ici 0) t :=
      (ha t ht).hasDerivWithinAt
    have h2_prod : HasDerivWithinAt (criticalExpAnsatz A a 2)
        (2 * A t * (a t - 1) * a t + A t * derivWithin a (Set.Ici 0) t) (Set.Ici 0) t := by
      rw [show criticalExpAnsatz A a 2 = fun s ↦ A s * a s by ext s; simp [criticalExpAnsatz]]
      exact hA_deriv.fun_mul ha_diff
    have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
      ((uniqueDiffOn_Ici 0 t ht).eq h2_prod (hsol 2 (by omega) t ht))
    have hda : derivWithin a (Set.Ici 0) t = (a t - 1) ^ 2 := by
      have hlin : A t * derivWithin a (Set.Ici 0) t = A t * (a t - 1) ^ 2 := by
        simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, criticalExpAnsatz] at heq
        push_cast at heq
        linear_combination heq
      exact mul_left_cancel₀ (hA_ne t ht) hlin
    rwa [hda] at ha_diff
  · intro hode m hm t ht
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
    obtain ⟨hAd, had⟩ := hode t ht
    rcases n with _ | k
    · rw [show criticalExpAnsatz A a 1 = A from funext (criticalExpAnsatz_one A a)]
      refine hAd.congr_deriv ?_
      have h2 : criticalExpAnsatz A a 2 t = A t * a t := by simp [criticalExpAnsatz]
      rw [h2]; dsimp only [criticalExpAnsatz]
      push_cast; ring
    · rw [show criticalExpAnsatz A a (k + 1 + 1) = fun s ↦ A s * a s ^ (k + 1) from
        funext (criticalExpAnsatz_succ A a (k + 1))]
      refine (hAd.fun_mul (had.fun_pow (k + 1))).congr_deriv ?_
      simp only [Nat.add_sub_cancel, criticalExpAnsatz_succ]
      push_cast; ring

private lemma eq_of_hasDerivAt_zero_Ioo {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hcont : ContinuousOn g (Set.Icc 0 T)) (hderiv : ∀ u ∈ Set.Ioo 0 T, HasDerivAt g 0 u) :
    g T = g 0 := by
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) hT hcont hderiv
  have hzero : (g T - g 0) / (T - 0) = 0 := hslope.symm
  rw [sub_zero, div_eq_zero_iff] at hzero
  exact sub_eq_zero.mp (hzero.resolve_right hT.ne')

/-- Unique solution $a(t) = t / (1 + t)$ on $[0, \infty)$ of the autonomous Riccati initial-value
problem $a'(t) = (a(t) - 1)^2$, $a(0) = 0$. -/
theorem eq_div_one_add_of_hasDerivWithinAt_sq {a : ℝ → ℝ} (ha0 : a 0 = 0)
    (ha : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt a ((a t - 1) ^ 2) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    a t = t / (1 + t) := by
  have ha_cont : ContinuousOn a (Set.Ici 0) := fun s hs ↦ (ha s hs).continuousWithinAt
  have hinv_const : ∀ {T : ℝ}, 0 < T → (∀ u ∈ Set.Icc 0 T, a u ≠ 1) →
      (1 - a T)⁻¹ = 1 + T := by
    intro T hT hne
    have hcont : ContinuousOn (fun u ↦ (1 - a u)⁻¹ - (1 + u)) (Set.Icc 0 T) :=
      (ContinuousOn.inv₀ (continuousOn_const.sub (ha_cont.mono Set.Icc_subset_Ici_self))
        fun u hu ↦ sub_ne_zero.mpr (hne u hu).symm).sub (continuousOn_const.add continuousOn_id)
    have heq := eq_of_hasDerivAt_zero_Ioo hT hcont fun u hu ↦ by
      have hau := (ha u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)
      have h1au : 1 - a u ≠ 0 := sub_ne_zero.mpr (hne u ⟨hu.1.le, hu.2.le⟩).symm
      have hsub : HasDerivAt (fun s ↦ 1 - a s) (-((a u - 1) ^ 2)) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub hau
      have hinv : HasDerivAt (fun s ↦ (1 - a s)⁻¹) 1 u :=
        (hsub.inv h1au).congr_deriv (by field_simp; ring)
      simpa using hinv.fun_sub ((hasDerivAt_id' u).const_add 1)
    simp only [ha0, sub_zero, inv_one, add_zero, sub_self] at heq
    exact sub_eq_zero.mp heq
  have ha_ne_one : ∀ u : ℝ, 0 ≤ u → a u ≠ 1 := by
    intro u hu hu1
    let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ a s = 1}
    have hS_ne : S.Nonempty := ⟨u, hu, hu1⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
    have hcomp_cont : Continuous (fun s : ℝ ↦ a (max 0 s)) :=
      ha_cont.comp_continuous (continuous_const.max continuous_id) fun s ↦ le_max_left 0 s
    have hS_closed : IsClosed S := by
      rw [show S = Set.Ici 0 ∩ (fun s : ℝ ↦ a (max 0 s)) ⁻¹' {1} by
        ext s; simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
          Set.mem_singleton_iff]
        exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, by rwa [max_eq_right h0]⟩,
          fun ⟨h0, h1⟩ ↦ ⟨h0, by rwa [max_eq_right h0] at h1⟩⟩]
      exact isClosed_Ici.inter (isClosed_singleton.preimage hcomp_cont)
    let t₀ : ℝ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := ht₀_mem.1.lt_of_ne fun h0 ↦ by linarith [h0 ▸ ht₀_mem.2]
    have hprod_Ioo : ∀ s ∈ Set.Ioo 0 t₀, (1 - a s) * (1 + s) = 1 := by
      intro s hs
      have hne_s : ∀ v ∈ Set.Icc 0 s, a v ≠ 1 := fun v hv hv1 ↦ by
        linarith [csInf_le hS_bdd ⟨hv.1, hv1⟩, hv.2, hs.2]
      rw [← hinv_const hs.1 hne_s]
      exact mul_inv_cancel₀ (sub_ne_zero.mpr (hne_s s ⟨hs.1.le, le_rfl⟩).symm)
    have hnhds_ne : (nhdsWithin t₀ (Set.Ioo 0 t₀)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩)
    have hlim_prod : Filter.Tendsto (fun s ↦ (1 - a s) * (1 + s))
        (nhdsWithin t₀ (Set.Ioo 0 t₀)) (nhds ((1 - a t₀) * (1 + t₀))) :=
      (continuousWithinAt_const.sub
        ((ha_cont t₀ ht₀_mem.1).mono fun _ (hs : _ ∈ Set.Ioo 0 t₀) ↦ hs.1.le)).mul
        (continuousWithinAt_const.add continuousWithinAt_id)
    have hlim_one : Filter.Tendsto (fun s ↦ (1 - a s) * (1 + s))
        (nhdsWithin t₀ (Set.Ioo 0 t₀)) (nhds 1) :=
      tendsto_const_nhds.congr' <| Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioo 0 t₀, self_mem_nhdsWithin, fun s hs ↦ (hprod_Ioo s hs).symm⟩
    have hval := tendsto_nhds_unique hlim_prod hlim_one
    rw [ht₀_mem.2, sub_self, zero_mul] at hval; norm_num at hval
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [ha0]
  · have heq := hinv_const ht_pos fun u hu ↦ ha_ne_one u hu.1
    have hmul : (1 - a t) * (1 + t) = 1 := by
      rw [← heq]; exact mul_inv_cancel₀ (sub_ne_zero.mpr (ha_ne_one t ht).symm)
    have : 1 + t ≠ 0 := by linarith
    field_simp; linarith

/-- Unique solution $A(t) = (1 + t)^{-2}$, $a(t) = t / (1 + t)$ on $[0, \infty)$ of the
exponential-ansatz ODE system $A' = 2 A (a - 1)$, $a' = (a - 1)^2$ with $A(0) = 1$, $a(0) = 0$. -/
theorem eq_criticalExpAnsatz_params_of_hasDerivWithinAt {A a : ℝ → ℝ}
    (hA0 : A 0 = 1) (ha0 : a 0 = 0)
    (hA : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt A (2 * A t * (a t - 1)) (Set.Ici 0) t)
    (ha : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt a ((a t - 1) ^ 2) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    A t = 1 / (1 + t) ^ 2 ∧ a t = t / (1 + t) := by
  have ha_eq : ∀ u : ℝ, 0 ≤ u → a u = u / (1 + u) :=
    fun u hu ↦ eq_div_one_add_of_hasDerivWithinAt_sq ha0 ha hu
  refine ⟨?_, ha_eq t ht⟩
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [hA0]
  · have hA_cont : ContinuousOn A (Set.Ici 0) := fun s hs ↦ (hA s hs).continuousWithinAt
    have hg_cont : ContinuousOn (fun u ↦ A u * (1 + u) ^ 2) (Set.Icc 0 t) :=
      (hA_cont.mono Set.Icc_subset_Ici_self).mul ((continuousOn_const.add continuousOn_id).pow 2)
    have heq := eq_of_hasDerivAt_zero_Ioo ht_pos hg_cont fun u hu ↦ by
      have hAu := (hA u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)
      have hsq : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ 2) (2 * (1 + u)) u :=
        (((hasDerivAt_id' u).const_add 1).fun_pow 2).congr_deriv (by ring)
      refine (hAu.fun_mul hsq).congr_deriv ?_
      have : 1 + u ≠ 0 := by linarith [hu.1]
      rw [ha_eq u hu.1.le]; field_simp; ring
    simp only [hA0, add_zero, one_pow, mul_one] at heq
    have : (1 + t) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
    field_simp; linarith

/-- Any exponential ansatz $P_m(t) = A(t)\,a(t)^{m - 1}$ solving the reduced ODEs with initial
conditions $A(0) = 1$, $a(0) = 0$ coincides with `criticalBranchingProb` for all $m \ge 1$ and
$t \ge 0$. -/
theorem criticalExpAnsatz_eq_criticalBranchingProb_of_hasDerivWithinAt {A a : ℝ → ℝ}
    (hA0 : A 0 = 1) (ha0 : a 0 = 0)
    (hA : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt A (2 * A t * (a t - 1)) (Set.Ici 0) t)
    (ha : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt a ((a t - 1) ^ 2) (Set.Ici 0) t)
    {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    criticalExpAnsatz A a m t = criticalBranchingProb m t := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_add_of_le' hm
  obtain ⟨hAt, hat⟩ := eq_criticalExpAnsatz_params_of_hasDerivWithinAt hA0 ha0 hA ha ht
  have : 1 + t ≠ 0 := by linarith
  simp only [criticalExpAnsatz_succ, criticalBranchingProb_succ, hAt, hat, div_pow]
  field_simp; ring

end Papers.arxiv_2101_04498

end
