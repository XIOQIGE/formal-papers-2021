module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Chiaradonna, Nicolas Lanchier,
   "Bidirectional bond percolation model for the spread of information in financial markets",
   arXiv:2109.04958 (v1), https://arxiv.org/abs/2109.04958. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04958.Model
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Truncated Geometric Upward Distance, Thinned Offspring Moments, and Subtree Progeny Laws

This module formalizes the subtree decomposition moment calculations for bidirectional bond
percolation on Galton–Watson trees in `arXiv:2109.04958v1` (Sections 2–4):

1. **Truncated geometric upward distance (Lemma 4)**:
   `Papers.arxiv_2109_04958.truncatedGeomLaw` on $\mathbb{N}$ supported on $\{0, \dots, r\}$
   with weights $q^k(1 - q)$ for $k < r$ and $q^r$ at $k = r$, together with its first two
   factorial moments $\mathbb{E}[D]$ and $\mathbb{E}[D(D - 1)]$.
2. **Thinned offspring distributions $X_+$ and $X_-$ (Lemmas 7–8)**:
   `Papers.arxiv_2109_04958.thinnedOffspringPlusLaw` and
   `Papers.arxiv_2109_04958.thinnedOffspringMinusLaw` formed by compounding $\mu$ and its
   $-1$-shifted law with Mathlib's
   `ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)`,
   with exact means $\mu p$, $(\mu - 1)p$ and variances $p(1 - p)\mu + p^2\sigma^2$,
   $p(1 - p)(\mu - 1) + p^2\sigma^2$ expressed directly via Mathlib's `ProbabilityTheory.variance`.
3. **Finite-radius and infinite-horizon subtree total progeny moments (Lemmas 5–6)**:
   Recursive total progeny laws `Papers.arxiv_2109_04958.totalProgenyLaw` and
   `Papers.arxiv_2109_04958.diffProgenyLaw`, closed-form first and second moments at height $m$
   (both for $\nu_+ \ne 1$ and the critical boundary $\nu_+ = 1$), and subcritical
   infinite-horizon limits as $m \to \infty$.

## Main declarations

- `Papers.arxiv_2109_04958.truncatedGeomLaw`,
  `Papers.arxiv_2109_04958.isProbabilityMeasure_truncatedGeomLaw`,
  `Papers.arxiv_2109_04958.integral_truncatedGeomLaw`,
  `Papers.arxiv_2109_04958.integral_mul_sub_one_truncatedGeomLaw`: truncated geometric upward
  distance law and factorial moments.
- `Papers.arxiv_2109_04958.shiftedMinusOneLaw`,
  `Papers.arxiv_2109_04958.thinnedOffspringPlusLaw`,
  `Papers.arxiv_2109_04958.thinnedOffspringMinusLaw`,
  `Papers.arxiv_2109_04958.offspringMean_thinnedOffspringPlusLaw`,
  `Papers.arxiv_2109_04958.offspringMean_thinnedOffspringMinusLaw`,
  `Papers.arxiv_2109_04958.variance_thinnedOffspringPlusLaw`,
  `Papers.arxiv_2109_04958.variance_thinnedOffspringMinusLaw`: thinned offspring laws $X_+$ and
  $X_-$, their means, and their variances.
- `Papers.arxiv_2109_04958.totalProgenyLaw`, `Papers.arxiv_2109_04958.diffProgenyLaw`,
  `Papers.arxiv_2109_04958.integral_totalProgenyLaw`,
  `Papers.arxiv_2109_04958.integral_totalProgenyLaw_of_eq_one`,
  `Papers.arxiv_2109_04958.integral_sq_totalProgenyLaw`,
  `Papers.arxiv_2109_04958.integral_sq_totalProgenyLaw_of_eq_one`,
  `Papers.arxiv_2109_04958.totalProgenyLaw_critical_erratum_counterexample`,
  `Papers.arxiv_2109_04958.tendsto_integral_totalProgenyLaw`,
  `Papers.arxiv_2109_04958.tendsto_integral_sq_totalProgenyLaw`,
  `Papers.arxiv_2109_04958.integral_diffProgenyLaw`,
  `Papers.arxiv_2109_04958.integral_sq_diffProgenyLaw`,
  `Papers.arxiv_2109_04958.tendsto_integral_diffProgenyLaw`,
  `Papers.arxiv_2109_04958.tendsto_integral_sq_diffProgenyLaw`: finite-radius and
  infinite-horizon subtree total progeny moments.

## Source correspondence

- `percolation.tex`:
  - `\label{lem:D}`: `truncatedGeomLaw`, `isProbabilityMeasure_truncatedGeomLaw`,
    `truncatedGeomLaw_singleton_lt`, `truncatedGeomLaw_singleton_eq`, `truncatedGeomLaw_Ioi`,
    `integral_truncatedGeomLaw`, `integral_mul_sub_one_truncatedGeomLaw`.
  - `\label{lem:mean}`: `offspringMean_thinnedOffspringPlusLaw`,
    `offspringMean_thinnedOffspringMinusLaw`.
  - `\label{lem:variance}`: `variance_thinnedOffspringPlusLaw`, `variance_thinnedOffspringMinusLaw`.
  - `\label{eq:subtrees}`, `\label{lem:plus}`, `\label{eq:infinite-1}`: `totalProgenyLaw`,
    `integral_totalProgenyLaw`, `integral_totalProgenyLaw_of_eq_one`,
    `integral_sq_totalProgenyLaw`, `integral_sq_totalProgenyLaw_of_eq_one`,
    `totalProgenyLaw_critical_erratum_counterexample`,
    `tendsto_integral_totalProgenyLaw`, `tendsto_integral_sq_totalProgenyLaw`.
  - `\label{eq:subtrees}`, `\label{lem:minus}`, `\label{eq:infinite-2}`: `diffProgenyLaw`,
    `integral_diffProgenyLaw`, `integral_sq_diffProgenyLaw`,
    `tendsto_integral_diffProgenyLaw`, `tendsto_integral_sq_diffProgenyLaw`.

## Formalization notes

In Lemma 5 (`percolation.tex`, lines 251–257), the closed-form geometric
quotients for $\mathbb{E}[S(x_j)]$ and $\mathbb{E}[S(x_j)^2]$ divide by $1 - \nu_+ = 0$ at
$\nu_+ = 1$ (e.g., $\mu = \delta_2$, $p = 1/2$). In Lean's totalized division, the literal
expressions evaluate to $0$, whereas at height $m = 1$ the true moments equal $2$ and $9/2$
respectively (`totalProgenyLaw_critical_erratum_counterexample`). The repaired boundary identities
at $\nu_+ = 1$ are proved in `integral_totalProgenyLaw_of_eq_one` and
`integral_sq_totalProgenyLaw_of_eq_one`. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2109_04958

/-! ### 1. Truncated geometric upward distance moments -/

section TruncatedGeom

/-- Truncated geometric probability law on $\mathbb{N}$ supported on $\{0, \dots, r\}$, assigning
weight $q^k (1 - q)$ to $k < r$, weight $q^r$ to $r$, and $0$ to $k > r$. -/
def truncatedGeomLaw (q : ℝ) (r : ℕ) : Measure ℕ :=
  (∑ k ∈ Finset.range r, ENNReal.ofReal (q ^ k * (1 - q)) • Measure.dirac k) +
    ENNReal.ofReal (q ^ r) • Measure.dirac r

/-- Definitional unfolding of `truncatedGeomLaw`. -/
theorem truncatedGeomLaw_def (q : ℝ) (r : ℕ) :
    truncatedGeomLaw q r =
      (∑ k ∈ Finset.range r, ENNReal.ofReal (q ^ k * (1 - q)) • Measure.dirac k) +
        ENNReal.ofReal (q ^ r) • Measure.dirac r := rfl

/-- Evaluation of `truncatedGeomLaw` on a subset $A \subseteq \mathbb{N}$. -/
@[simp, grind =]
theorem truncatedGeomLaw_apply (q : ℝ) (r : ℕ) (A : Set ℕ) :
    truncatedGeomLaw q r A =
      (∑ k ∈ Finset.range r, ENNReal.ofReal (q ^ k * (1 - q)) * A.indicator 1 k) +
        ENNReal.ofReal (q ^ r) * A.indicator 1 r := by
  simp [truncatedGeomLaw_def]

/-- Every `truncatedGeomLaw` is a finite measure on $\mathbb{N}$. -/
instance instIsFiniteMeasureTruncatedGeomLaw (q : ℝ) (r : ℕ) :
    IsFiniteMeasure (truncatedGeomLaw q r) where
  measure_univ_lt_top := by
    rw [truncatedGeomLaw_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

/-- Singleton mass of `truncatedGeomLaw` at $k < r$. -/
theorem truncatedGeomLaw_singleton_lt {q : ℝ} {r k : ℕ} (hk : k < r) :
    truncatedGeomLaw q r {k} = ENNReal.ofReal (q ^ k * (1 - q)) := by
  rw [truncatedGeomLaw_apply,
    Finset.sum_eq_single k
      (fun j _ hjk ↦ by simp [indicator_of_notMem (mem_singleton_iff.not.mpr hjk)])
      (fun hmem ↦ (hmem (Finset.mem_range.mpr hk)).elim)]
  simp [indicator_of_notMem (mem_singleton_iff.not.mpr (Nat.ne_of_gt hk))]

/-- Singleton mass of `truncatedGeomLaw` at the truncation boundary $r$. -/
theorem truncatedGeomLaw_singleton_eq (q : ℝ) (r : ℕ) :
    truncatedGeomLaw q r {r} = ENNReal.ofReal (q ^ r) := by
  rw [truncatedGeomLaw_apply,
    Finset.sum_eq_zero fun j hj ↦ by
      have hne : j ≠ r := Nat.ne_of_lt (Finset.mem_range.mp hj)
      simp [indicator_of_notMem (mem_singleton_iff.not.mpr hne)]]
  simp

/-- Tail measure of `truncatedGeomLaw` strictly above $r$ is zero. -/
theorem truncatedGeomLaw_Ioi (q : ℝ) (r : ℕ) : truncatedGeomLaw q r (Ioi r) = 0 := by
  rw [truncatedGeomLaw_apply,
    Finset.sum_eq_zero fun j hj ↦ by
      have hnot : j ∉ Ioi r := not_lt.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))
      simp [indicator_of_notMem hnot]]
  simp

private lemma sum_range_geom_mul_one_sub (q : ℝ) (r : ℕ) :
    (∑ k ∈ Finset.range r, q ^ k * (1 - q)) + q ^ r = 1 := by
  have htel : ∀ k : ℕ, q ^ k * (1 - q) = q ^ k - q ^ (k + 1) := fun k ↦ by ring
  simp_rw [htel, Finset.sum_range_sub' (fun k : ℕ ↦ q ^ k) r]; ring

/-- For $0 \le q \le 1$, `truncatedGeomLaw` is a probability measure on $\mathbb{N}$. -/
theorem isProbabilityMeasure_truncatedGeomLaw {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r : ℕ) :
    IsProbabilityMeasure (truncatedGeomLaw q r) where
  measure_univ := by
    rw [truncatedGeomLaw_apply]
    simp only [indicator_univ, Pi.one_apply, mul_one]
    have hnn : ∀ k ∈ Finset.range r, 0 ≤ q ^ k * (1 - q) := fun k _ ↦
      mul_nonneg (pow_nonneg hq0 k) (sub_nonneg.mpr hq1)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn,
      ← ENNReal.ofReal_add (Finset.sum_nonneg hnn) (pow_nonneg hq0 r),
      sum_range_geom_mul_one_sub, ENNReal.ofReal_one]

private lemma integrable_sum_range_measure (μ : ℕ → Measure ℕ) (f : ℕ → ℝ) (r : ℕ)
    (h : ∀ k < r, Integrable f (μ k)) : Integrable f (∑ k ∈ Finset.range r, μ k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)).add_measure (h r (Nat.lt_succ_self r))

private lemma integral_sum_range_measure (μ : ℕ → Measure ℕ) (f : ℕ → ℝ) (r : ℕ)
    (h : ∀ k < r, Integrable f (μ k)) :
    ∫ k : ℕ, f k ∂(∑ k ∈ Finset.range r, μ k) = ∑ k ∈ Finset.range r, ∫ k : ℕ, f k ∂(μ k) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ,
      integral_add_measure (integrable_sum_range_measure μ f r fun k hk ↦
        h k (Nat.lt_succ_of_lt hk)) (h r (Nat.lt_succ_self r)),
      ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

private lemma integral_truncatedGeomLaw_fn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (r : ℕ)
    (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂truncatedGeomLaw q r =
      (∑ k ∈ Finset.range r, q ^ k * (1 - q) * f k) + q ^ r * f r := by
  have hterm : ∀ k : ℕ,
      Integrable f (ENNReal.ofReal (q ^ k * (1 - q)) • Measure.dirac k) := fun k ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hlast : Integrable f (ENNReal.ofReal (q ^ r) • Measure.dirac r) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [truncatedGeomLaw_def,
    integral_add_measure (integrable_sum_range_measure _ f r fun k _ ↦ hterm k) hlast,
    integral_sum_range_measure _ f r fun k _ ↦ hterm k]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hq0 _),
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hq0 _) (sub_nonneg.mpr hq1))]

/-- First moment of the truncated geometric upward distance:
$\mathbb{E}[D] = q\,\frac{1 - q^r}{1 - q}$ for $0 \le q < 1$. -/
theorem integral_truncatedGeomLaw {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂truncatedGeomLaw q r = q * ((1 - q ^ r) / (1 - q)) := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [integral_truncatedGeomLaw_fn hq0 hq1.le r]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_assoc,
      show q ^ r * (1 - q) * (r : ℝ) + q ^ (r + 1) * ((r + 1 : ℕ) : ℝ) =
        q ^ r * (r : ℝ) + q ^ (r + 1) by push_cast; ring,
      ← add_assoc, ih]
    field_simp [hne]; ring

/-- Second factorial moment of the truncated geometric upward distance:
$\mathbb{E}[D(D - 1)] = \frac{2 q^2 (1 - r q^{r-1} + (r - 1) q^r)}{(1 - q)^2}$ for $0 \le q < 1$. -/
theorem integral_mul_sub_one_truncatedGeomLaw {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (r : ℕ) :
    ∫ k : ℕ, (k : ℝ) * ((k : ℝ) - 1) ∂truncatedGeomLaw q r =
      2 * q ^ 2 * (1 - (r : ℝ) * q ^ (r - 1) + ((r : ℝ) - 1) * q ^ r) / (1 - q) ^ 2 := by
  have hne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
  rw [integral_truncatedGeomLaw_fn hq0 hq1.le r]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, add_assoc,
      show q ^ r * (1 - q) * ((r : ℝ) * ((r : ℝ) - 1)) +
          q ^ (r + 1) * (((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1)) =
        q ^ r * ((r : ℝ) * ((r : ℝ) - 1)) + 2 * (r : ℝ) * q ^ (r + 1) by push_cast; ring,
      ← add_assoc, ih]
    cases r with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; push_cast; field_simp [hne]; ring

end TruncatedGeom

/-! ### 2. Thinned offspring distributions $X_+$ and $X_-$ -/

section ThinnedOffspring

private lemma coe_clampUnit_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clampUnit p : ℝ) = p := by
  simp [clampUnit, min_eq_right hp1, max_eq_right hp0]

private lemma offspringMean_bernoulliNat {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    offspringMean (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) = p := by
  rw [offspringMean_def, ProbabilityTheory.integral_bernoulliMeasure]
  simp [coe_clampUnit_of_mem_Icc hp0 hp1]

private lemma variance_bernoulliNat {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ))
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) = p * (1 - p) := by
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop),
    ProbabilityTheory.integral_bernoulliMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [Nat.cast_one, Nat.cast_zero, coe_clampUnit_of_mem_Icc hp0 hp1]
  ring

private lemma integrable_natCast_of_integrable_sq {ν : Measure ℕ}
    (h2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
  h2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ by
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    simpa [sq] using (Nat.cast_le (α := ℝ)).mpr (show k ≤ k * k by cases k <;> simp [Nat.mul_succ]))

private lemma variance_compoundRandomSumMeasure (ν μ : Measure ℕ) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν)
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (compoundRandomSumMeasure ν μ) =
      offspringMean ν * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ +
        (offspringMean μ) ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν := by
  have hν : HasFiniteOffspringMean ν := ⟨inferInstance, integrable_natCast_of_integrable_sq hν2⟩
  have hμ : HasFiniteOffspringMean μ := ⟨inferInstance, integrable_natCast_of_integrable_sq hμ2⟩
  have hcomp2 := integrable_sq_compoundRandomSumMeasure ν μ hν2 hμ2
  rw [offspringVar_eq_integral_sq_sub _ hcomp2,
    integral_sq_compoundRandomSumMeasure ν μ hν2 hμ2, offspringMean_compoundRandomSumMeasure,
    offspringVar_eq_integral_sq_sub ν hν2, offspringMean_def μ,
    ← ProbabilityTheory.variance_eq_integral (by fun_prop)]
  ring

/-- Pushforward of a measure $\mu$ on $\mathbb{N}$ under $k \mapsto k - 1$. -/
def shiftedMinusOneLaw (μ : Measure ℕ) : Measure ℕ := μ.map (fun k : ℕ ↦ k - 1)

/-- Definitional unfolding of `shiftedMinusOneLaw`. -/
theorem shiftedMinusOneLaw_def (μ : Measure ℕ) :
    shiftedMinusOneLaw μ = μ.map (fun k : ℕ ↦ k - 1) := rfl

/-- Pushforward of a probability measure on $\mathbb{N}$ under $k \mapsto k - 1$ is a probability
measure. -/
instance instIsProbabilityMeasureShiftedMinusOneLaw (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (shiftedMinusOneLaw μ) where
  measure_univ := by
    rw [shiftedMinusOneLaw_def, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      preimage_univ, measure_univ]

private lemma integrable_natCast_shiftedMinusOneLaw {μ : Measure ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (shiftedMinusOneLaw μ) := by
  rw [shiftedMinusOneLaw_def,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  refine hμ.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Nat.sub_le k 1)

private lemma integrable_sq_shiftedMinusOneLaw {μ : Measure ℕ}
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (shiftedMinusOneLaw μ) := by
  rw [shiftedMinusOneLaw_def,
    integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  refine hμ2.mono' (by fun_prop) (Eventually.of_forall fun k ↦ ?_)
  simp only [Function.comp_apply, Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.sub_le k 1)
  nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]

private lemma ae_one_le_of_singleton_zero_eq_zero {μ : Measure ℕ} (hμ0 : μ {0} = 0) :
    ∀ᵐ k : ℕ ∂μ, 1 ≤ k := by
  rw [ae_iff]; exact measure_mono_null (fun k hk ↦ by simp at hk ⊢; omega) hμ0

private lemma offspringMean_shiftedMinusOneLaw {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    offspringMean (shiftedMinusOneLaw μ) = offspringMean μ - 1 := by
  rw [offspringMean_def, shiftedMinusOneLaw_def,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hae : (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ)) =ᵐ[μ] fun k : ℕ ↦ (k : ℝ) - 1 := by
    filter_upwards [ae_one_le_of_singleton_zero_eq_zero hμ0] with k hk
    rw [Nat.cast_sub hk, Nat.cast_one]
  rw [integral_congr_ae hae, integral_sub hμ (integrable_const _), integral_const,
    probReal_univ, one_smul, ← offspringMean_def]

private lemma variance_shiftedMinusOneLaw {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (shiftedMinusOneLaw μ) =
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  have hμ := integrable_natCast_of_integrable_sq hμ2
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop), ← offspringMean_def,
    offspringMean_shiftedMinusOneLaw hμ0 hμ, shiftedMinusOneLaw_def,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hae : (fun k : ℕ ↦ (((k - 1 : ℕ) : ℝ) - (offspringMean μ - 1)) ^ 2) =ᵐ[μ]
      fun k : ℕ ↦ ((k : ℝ) - offspringMean μ) ^ 2 := by
    filter_upwards [ae_one_le_of_singleton_zero_eq_zero hμ0] with k hk
    rw [Nat.cast_sub hk, Nat.cast_one]; ring
  rw [integral_congr_ae hae, ProbabilityTheory.variance_eq_integral (by fun_prop),
    ← offspringMean_def]

/-- Distribution of the number of wet offspring $X_+ = \sum_{i=1}^Y \xi_i$ of a vertex under
offspring law $\mu$ and downward open probability $p$. -/
def thinnedOffspringPlusLaw (μ : Measure ℕ) (p : ℝ) : Measure ℕ :=
  compoundRandomSumMeasure μ (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))

/-- Definitional unfolding of `thinnedOffspringPlusLaw`. -/
theorem thinnedOffspringPlusLaw_def (μ : Measure ℕ) (p : ℝ) :
    thinnedOffspringPlusLaw μ p =
      compoundRandomSumMeasure μ
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) := rfl

/-- Distribution of the number of wet offspring $X_- = \sum_{i=1}^{Y-1} \xi_i$ excluding one
distinguished child under offspring law $\mu$ and downward open probability $p$. -/
def thinnedOffspringMinusLaw (μ : Measure ℕ) (p : ℝ) : Measure ℕ :=
  compoundRandomSumMeasure (shiftedMinusOneLaw μ)
    (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p))

/-- Definitional unfolding of `thinnedOffspringMinusLaw`. -/
theorem thinnedOffspringMinusLaw_def (μ : Measure ℕ) (p : ℝ) :
    thinnedOffspringMinusLaw μ p =
      compoundRandomSumMeasure (shiftedMinusOneLaw μ)
        (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) := rfl

/-- Mean of the thinned offspring distribution $X_+$: $\mathbb{E}[X_+] = \mu p$. -/
theorem offspringMean_thinnedOffspringPlusLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    offspringMean (thinnedOffspringPlusLaw μ p) = offspringMean μ * p := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, hμ⟩
  have : HasFiniteOffspringMean
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) :=
    ⟨inferInstance, ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _⟩
  rw [thinnedOffspringPlusLaw_def, offspringMean_compoundRandomSumMeasure,
    offspringMean_bernoulliNat hp0 hp1]

/-- Mean of the thinned offspring distribution $X_-$ excluding one child when $\mu(\{0\}) = 0$:
$\mathbb{E}[X_-] = (\mu - 1) p$. -/
theorem offspringMean_thinnedOffspringMinusLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    offspringMean (thinnedOffspringMinusLaw μ p) = (offspringMean μ - 1) * p := by
  have : HasFiniteOffspringMean (shiftedMinusOneLaw μ) :=
    ⟨inferInstance, integrable_natCast_shiftedMinusOneLaw hμ⟩
  have : HasFiniteOffspringMean
      (ProbabilityTheory.bernoulliMeasure (1 : ℕ) (0 : ℕ) (clampUnit p)) :=
    ⟨inferInstance, ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _⟩
  rw [thinnedOffspringMinusLaw_def, offspringMean_compoundRandomSumMeasure,
    offspringMean_shiftedMinusOneLaw hμ0 hμ, offspringMean_bernoulliNat hp0 hp1]

/-- Variance of the thinned offspring distribution $X_+$:
$\mathrm{Var}(X_+) = p(1 - p)\mu + p^2\sigma^2$. -/
theorem variance_thinnedOffspringPlusLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (thinnedOffspringPlusLaw μ p) =
      p * (1 - p) * offspringMean μ +
        p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  rw [thinnedOffspringPlusLaw_def,
    variance_compoundRandomSumMeasure μ _ hμ2
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _),
    variance_bernoulliNat hp0 hp1, offspringMean_bernoulliNat hp0 hp1]
  ring

/-- Variance of the thinned offspring distribution $X_-$ excluding one child when $\mu(\{0\}) = 0$:
$\mathrm{Var}(X_-) = p(1 - p)(\mu - 1) + p^2\sigma^2$. -/
theorem variance_thinnedOffspringMinusLaw (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (hμ0 : μ {0} = 0) (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (thinnedOffspringMinusLaw μ p) =
      p * (1 - p) * (offspringMean μ - 1) +
        p ^ 2 * ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) μ := by
  rw [thinnedOffspringMinusLaw_def,
    variance_compoundRandomSumMeasure (shiftedMinusOneLaw μ) _
      (integrable_sq_shiftedMinusOneLaw hμ2)
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _),
    offspringMean_shiftedMinusOneLaw hμ0 (integrable_natCast_of_integrable_sq hμ2),
    variance_shiftedMinusOneLaw hμ0 hμ2, variance_bernoulliNat hp0 hp1,
    offspringMean_bernoulliNat hp0 hp1]
  ring

end ThinnedOffspring

/-! ### 3. Total progeny laws of finite-radius subtrees -/

section SubtreeTotalProgeny

/-- Distribution of the total number of wet vertices in a Galton–Watson subtree of height $m$
under thinned offspring law $\nu$. -/
def totalProgenyLaw (ν : Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 1
  | m + 1 => (compoundRandomSumMeasure ν (totalProgenyLaw ν m)).map (· + 1)

/-- At height $m = 0$, `totalProgenyLaw` is the point mass $\delta_1$. -/
@[simp, grind =]
theorem totalProgenyLaw_zero (ν : Measure ℕ) : totalProgenyLaw ν 0 = Measure.dirac 1 := rfl

/-- One-step height recursion for `totalProgenyLaw`. -/
@[simp, grind =]
theorem totalProgenyLaw_succ (ν : Measure ℕ) (m : ℕ) :
    totalProgenyLaw ν (m + 1) =
      (compoundRandomSumMeasure ν (totalProgenyLaw ν m)).map (· + 1) := rfl

/-- Distribution of the total number of wet vertices in a subtree of height $m + 1$ with root
offspring law $\nu_-$ and descendant offspring law $\nu_+$. -/
def diffProgenyLaw (ν₁ ν₂ : Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 1
  | m + 1 => (compoundRandomSumMeasure ν₁ (totalProgenyLaw ν₂ m)).map (· + 1)

/-- At height $0$, `diffProgenyLaw` is the point mass $\delta_1$. -/
@[simp, grind =]
theorem diffProgenyLaw_zero (ν₁ ν₂ : Measure ℕ) :
    diffProgenyLaw ν₁ ν₂ 0 = Measure.dirac 1 := rfl

/-- One-step height recursion for `diffProgenyLaw`. -/
@[simp, grind =]
theorem diffProgenyLaw_succ (ν₁ ν₂ : Measure ℕ) (m : ℕ) :
    diffProgenyLaw ν₁ ν₂ (m + 1) =
      (compoundRandomSumMeasure ν₁ (totalProgenyLaw ν₂ m)).map (· + 1) := rfl

/-- For any probability measure $\nu$ on $\mathbb{N}$ and height $m$, `totalProgenyLaw` is a
probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureTotalProgenyLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (m : ℕ) : IsProbabilityMeasure (totalProgenyLaw ν m) := by
  induction m with
  | zero => rw [totalProgenyLaw_zero]; infer_instance
  | succ m =>
    refine ⟨?_⟩
    rw [totalProgenyLaw_succ, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      preimage_univ, measure_univ]

/-- For probability measures $\nu_-, \nu_+$ on $\mathbb{N}$ and height $m$, `diffProgenyLaw` is a
probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureDiffProgenyLaw (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (m : ℕ) : IsProbabilityMeasure (diffProgenyLaw ν₁ ν₂ m) := by
  cases m with
  | zero => rw [diffProgenyLaw_zero]; infer_instance
  | succ m =>
    refine ⟨?_⟩
    rw [diffProgenyLaw_succ, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
      preimage_univ, measure_univ]

private lemma integrable_natCast_map_add_one {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun k : ℕ ↦ (k : ℝ)) ρ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) (ρ.map (· + 1)) := by
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  simpa [Function.comp_def] using hρ.add (integrable_const (1 : ℝ))

private lemma integrable_sq_map_add_one {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ρ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (ρ.map (· + 1)) := by
  have hρ := integrable_natCast_of_integrable_sq hρ2
  rw [integrable_map_measure (by fun_prop) (measurable_of_countable _).aemeasurable]
  have heq : ((fun k : ℕ ↦ (k : ℝ) ^ 2) ∘ (· + 1)) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := funext fun k ↦ by
    simp only [Function.comp_apply]; push_cast; ring
  rw [heq]; exact (hρ2.add (hρ.const_mul 2)).add (integrable_const (1 : ℝ))

private lemma offspringMean_map_add_one {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ : Integrable (fun k : ℕ ↦ (k : ℝ)) ρ) :
    offspringMean (ρ.map (· + 1)) = 1 + offspringMean ρ := by
  rw [offspringMean_def, integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) = fun k : ℕ ↦ (k : ℝ) + 1 := funext fun k ↦ by
    push_cast; ring
  rw [heq, integral_add hρ (integrable_const _), integral_const, probReal_univ, one_smul,
    ← offspringMean_def]; ring

private lemma integral_sq_map_add_one {ρ : Measure ℕ} [IsProbabilityMeasure ρ]
    (hρ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ρ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂ρ.map (· + 1) =
      1 + 2 * offspringMean ρ + ∫ k : ℕ, (k : ℝ) ^ 2 ∂ρ := by
  have hρ := integrable_natCast_of_integrable_sq hρ2
  rw [integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  have hadd : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ)) ρ := hρ2.add (hρ.const_mul 2)
  have heq : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ 2) =
      fun k : ℕ ↦ (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1 := funext fun k ↦ by push_cast; ring
  rw [heq, integral_add hadd (integrable_const _), integral_add hρ2 (hρ.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, ← offspringMean_def]; ring

private lemma hasFiniteOffspringMean_totalProgenyLaw (ν : Measure ℕ) [HasFiniteOffspringMean ν]
    (m : ℕ) : HasFiniteOffspringMean (totalProgenyLaw ν m) := by
  induction m with
  | zero => rw [totalProgenyLaw_zero]; infer_instance
  | succ m =>
    rw [totalProgenyLaw_succ]
    have hcomp := (instHasFiniteOffspringMeanCompoundRandomSumMeasure ν
      (totalProgenyLaw ν m)).integrable_natCast
    exact ⟨inferInstance, integrable_natCast_map_add_one hcomp⟩

private lemma integrable_sq_totalProgenyLaw (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν) (m : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) (totalProgenyLaw ν m) := by
  induction m with
  | zero => rw [totalProgenyLaw_zero]; exact integrable_dirac (by simp)
  | succ m ih =>
    rw [totalProgenyLaw_succ]
    exact integrable_sq_map_add_one
      (integrable_sq_compoundRandomSumMeasure ν (totalProgenyLaw ν m) hν2 ih)

private lemma offspringMean_totalProgenyLaw_succ (ν : Measure ℕ) [HasFiniteOffspringMean ν]
    (m : ℕ) :
    offspringMean (totalProgenyLaw ν (m + 1)) =
      1 + offspringMean ν * offspringMean (totalProgenyLaw ν m) := by
  have hm := hasFiniteOffspringMean_totalProgenyLaw ν m
  have hcomp := (instHasFiniteOffspringMeanCompoundRandomSumMeasure ν
    (totalProgenyLaw ν m)).integrable_natCast
  rw [totalProgenyLaw_succ, offspringMean_map_add_one hcomp, offspringMean_compoundRandomSumMeasure]

/-- First moment of `totalProgenyLaw` at the critical boundary $m(\nu_+) = 1$:
$\mathbb{E}[S(x_j)] = m + 1$. -/
theorem integral_totalProgenyLaw_of_eq_one (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (heq : offspringMean ν₂ = 1) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m = (m : ℝ) + 1 := by
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, hν₂⟩
  rw [← offspringMean_def]
  induction m with
  | zero => rw [totalProgenyLaw_zero, offspringMean_dirac]; norm_num
  | succ m ih =>
    rw [offspringMean_totalProgenyLaw_succ, heq, one_mul, ih]
    push_cast; ring

/-- First moment of the total progeny size of a subtree of height $m$ when $m(\nu_+) \ne 1$:
$\mathbb{E}[S(x_j)] = \frac{1 - m(\nu_+)^{m+1}}{1 - m(\nu_+)}$. -/
theorem integral_totalProgenyLaw (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (hne : offspringMean ν₂ ≠ 1) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m =
      (1 - (offspringMean ν₂) ^ (m + 1)) / (1 - offspringMean ν₂) := by
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, hν₂⟩
  have h1 : 1 - offspringMean ν₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [← offspringMean_def]
  induction m with
  | zero => rw [totalProgenyLaw_zero, offspringMean_dirac]; field_simp [h1]; ring
  | succ m ih => rw [offspringMean_totalProgenyLaw_succ, ih]; field_simp [h1]; ring

/-- First moment of `diffProgenyLaw` at height $m + 1$:
$\mathbb{E}[S(x_j \setminus x_{j+1})] = 1 + m(\nu_-)\,\mathbb{E}[S(x_{j+1})]$. -/
theorem integral_diffProgenyLaw (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₁)
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ∂diffProgenyLaw ν₁ ν₂ (m + 1) =
      1 + offspringMean ν₁ * (∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m) := by
  have : HasFiniteOffspringMean ν₁ := ⟨inferInstance, hν₁⟩
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, hν₂⟩
  have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
  have hcomp := (instHasFiniteOffspringMeanCompoundRandomSumMeasure ν₁
    (totalProgenyLaw ν₂ m)).integrable_natCast
  rw [← offspringMean_def, ← offspringMean_def, diffProgenyLaw_succ,
    offspringMean_map_add_one hcomp, offspringMean_compoundRandomSumMeasure]

/-- Second moment of `diffProgenyLaw` at height $m + 1$:
$\mathbb{E}[S(x_j \setminus x_{j+1})^2] = 1 + 2 m(\nu_-) \mathbb{E}[S] + m(\nu_-) \mathbb{E}[S^2] +
(\mathrm{Var}(\nu_-) + m(\nu_-)^2 - m(\nu_-)) \mathbb{E}[S]^2$. -/
theorem integral_sq_diffProgenyLaw (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₁)
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂diffProgenyLaw ν₁ ν₂ (m + 1) =
      1 + 2 * offspringMean ν₁ * (∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m) +
        offspringMean ν₁ * (∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m) +
        (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₁ +
          (offspringMean ν₁) ^ 2 - offspringMean ν₁) *
          (∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m) ^ 2 := by
  have : HasFiniteOffspringMean ν₁ := ⟨inferInstance, integrable_natCast_of_integrable_sq hν₁2⟩
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, integrable_natCast_of_integrable_sq hν₂2⟩
  have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
  have hm2 := integrable_sq_totalProgenyLaw ν₂ hν₂2 m
  rw [diffProgenyLaw_succ,
    integral_sq_map_add_one (integrable_sq_compoundRandomSumMeasure ν₁ (totalProgenyLaw ν₂ m)
      hν₁2 hm2),
    offspringMean_compoundRandomSumMeasure,
    integral_sq_compoundRandomSumMeasure ν₁ (totalProgenyLaw ν₂ m) hν₁2 hm2,
    offspringVar_eq_integral_sq_sub ν₁ hν₁2,
    offspringMean_def (totalProgenyLaw ν₂ m),
    ← ProbabilityTheory.variance_eq_integral (X := fun k : ℕ ↦ (k : ℝ)) (by fun_prop),
    offspringVar_eq_integral_sq_sub (totalProgenyLaw ν₂ m) hm2,
    offspringMean_def (totalProgenyLaw ν₂ m)]
  ring

private lemma variance_totalProgenyLaw_eq (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (hne : offspringMean ν₂ ≠ 1) (m : ℕ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (totalProgenyLaw ν₂ m) =
      (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ / (1 - offspringMean ν₂) ^ 2) *
        ((1 - (offspringMean ν₂) ^ (2 * m + 1)) / (1 - offspringMean ν₂) -
          (2 * (m : ℝ) + 1) * (offspringMean ν₂) ^ m) := by
  have hν₂1 := integrable_natCast_of_integrable_sq hν₂2
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, hν₂1⟩
  have h1 : 1 - offspringMean ν₂ ≠ 0 := sub_ne_zero.mpr hne.symm
  induction m with
  | zero =>
    rw [ProbabilityTheory.variance_eq_integral (by fun_prop), ← offspringMean_def,
      totalProgenyLaw_zero, offspringMean_dirac]
    simp [div_self h1]
  | succ m ih =>
    have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
    have hms := hasFiniteOffspringMean_totalProgenyLaw ν₂ (m + 1)
    have hrec := integral_sq_diffProgenyLaw ν₂ ν₂ hν₂2 hν₂2 m
    have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m =
        ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (totalProgenyLaw ν₂ m) +
          (offspringMean (totalProgenyLaw ν₂ m)) ^ 2 := by
      rw [offspringVar_eq_integral_sq_sub _ (integrable_sq_totalProgenyLaw ν₂ hν₂2 m)]; ring
    have ha : offspringMean (totalProgenyLaw ν₂ m) =
        (1 - (offspringMean ν₂) ^ (m + 1)) / (1 - offspringMean ν₂) := by
      rw [offspringMean_def, integral_totalProgenyLaw ν₂ hν₂1 hne m]
    rw [offspringVar_eq_integral_sq_sub _ (integrable_sq_totalProgenyLaw ν₂ hν₂2 (m + 1)),
      offspringMean_totalProgenyLaw_succ, totalProgenyLaw_succ, ← diffProgenyLaw_succ ν₂ ν₂ m,
      hrec, hsq, ← offspringMean_def (totalProgenyLaw ν₂ m), ih, ha]
    set μ := offspringMean ν₂
    set σ2 := ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂
    push_cast
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, pow_succ]
    field_simp [h1]; ring

private lemma variance_totalProgenyLaw_of_eq_one (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (heq : offspringMean ν₂ = 1) (m : ℕ) :
    ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (totalProgenyLaw ν₂ m) =
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ *
        ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) := by
  have hν₂1 := integrable_natCast_of_integrable_sq hν₂2
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, hν₂1⟩
  induction m with
  | zero => simp [totalProgenyLaw_zero]
  | succ m ih =>
    have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
    have hms := hasFiniteOffspringMean_totalProgenyLaw ν₂ (m + 1)
    have hrec := integral_sq_diffProgenyLaw ν₂ ν₂ hν₂2 hν₂2 m
    have hsq : ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m =
        ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) (totalProgenyLaw ν₂ m) +
          (offspringMean (totalProgenyLaw ν₂ m)) ^ 2 := by
      rw [offspringVar_eq_integral_sq_sub _ (integrable_sq_totalProgenyLaw ν₂ hν₂2 m)]; ring
    have ha : offspringMean (totalProgenyLaw ν₂ m) = (m : ℝ) + 1 := by
      rw [offspringMean_def, integral_totalProgenyLaw_of_eq_one ν₂ hν₂1 heq m]
    rw [offspringVar_eq_integral_sq_sub _ (integrable_sq_totalProgenyLaw ν₂ hν₂2 (m + 1)),
      offspringMean_totalProgenyLaw_succ, totalProgenyLaw_succ, ← diffProgenyLaw_succ ν₂ ν₂ m,
      hrec, hsq, ← offspringMean_def (totalProgenyLaw ν₂ m), ih, ha, heq]
    push_cast; ring

/-- Second moment of `totalProgenyLaw` at the critical boundary $m(\nu_+) = 1$:
$\mathbb{E}[S(x_j)^2] = \Sigma_+^2 \frac{m(m + 1)(2m + 1)}{6} + (m + 1)^2$. -/
theorem integral_sq_totalProgenyLaw_of_eq_one (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (heq : offspringMean ν₂ = 1) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m =
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ *
          ((m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6) +
        ((m : ℝ) + 1) ^ 2 := by
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, integrable_natCast_of_integrable_sq hν₂2⟩
  have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
  have hvar := offspringVar_eq_integral_sq_sub (totalProgenyLaw ν₂ m)
    (integrable_sq_totalProgenyLaw ν₂ hν₂2 m)
  rw [variance_totalProgenyLaw_of_eq_one ν₂ hν₂2 heq m, offspringMean_def (totalProgenyLaw ν₂ m),
    integral_totalProgenyLaw_of_eq_one ν₂ (integrable_natCast_of_integrable_sq hν₂2) heq m] at hvar
  linarith

/-- Second moment of the total progeny size of a subtree of height $m$ when $m(\nu_+) \ne 1$:
$\mathbb{E}[S(x_j)^2] = \frac{\Sigma_+^2}{(1 - \nu_+)^2}\Big(\frac{1 - \nu_+^{2m+1}}{1 - \nu_+} -
(2m + 1)\nu_+^m\Big) + \Big(\frac{1 - \nu_+^{m+1}}{1 - \nu_+}\Big)^2$. -/
theorem integral_sq_totalProgenyLaw (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (hne : offspringMean ν₂ ≠ 1) (m : ℕ) :
    ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m =
      (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ / (1 - offspringMean ν₂) ^ 2) *
        ((1 - (offspringMean ν₂) ^ (2 * m + 1)) / (1 - offspringMean ν₂) -
          (2 * (m : ℝ) + 1) * (offspringMean ν₂) ^ m) +
        ((1 - (offspringMean ν₂) ^ (m + 1)) / (1 - offspringMean ν₂)) ^ 2 := by
  have : HasFiniteOffspringMean ν₂ := ⟨inferInstance, integrable_natCast_of_integrable_sq hν₂2⟩
  have hm := hasFiniteOffspringMean_totalProgenyLaw ν₂ m
  have hvar := offspringVar_eq_integral_sq_sub (totalProgenyLaw ν₂ m)
    (integrable_sq_totalProgenyLaw ν₂ hν₂2 m)
  rw [variance_totalProgenyLaw_eq ν₂ hν₂2 hne m, offspringMean_def (totalProgenyLaw ν₂ m),
    integral_totalProgenyLaw ν₂ (integrable_natCast_of_integrable_sq hν₂2) hne m] at hvar
  linarith

/-- **Source erratum counterexample (`\label{lem:plus}` singularity at $\nu_+ = 1$)**:
for $\mu = \delta_2$, $p = 1/2$, and height $m = 1$, all standing hypotheses hold with
$\nu_+ = \mu p = 1$ and $\Sigma_+^2 = 1/2$, so the closed-form quotients in `\label{lem:plus}`
divide by $1 - \nu_+ = 0$ (evaluating to $0$ in Lean), whereas $\mathbb{E}[S(x_j)] = 2$ and
$\mathbb{E}[S(x_j)^2] = 9/2$. -/
theorem totalProgenyLaw_critical_erratum_counterexample :
    let μ : Measure ℕ := Measure.dirac 2
    let p : ℝ := 1 / 2
    let ν := thinnedOffspringPlusLaw μ p
    IsProbabilityMeasure ν ∧ μ {0} = 0 ∧ 0 < p ∧ p < 1 ∧ offspringMean ν = 1 ∧
      ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν = 1 / 2 ∧
      (1 - (offspringMean ν) ^ (1 + 1)) / (1 - offspringMean ν) = 0 ∧
      (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν / (1 - offspringMean ν) ^ 2) *
          ((1 - (offspringMean ν) ^ (2 * 1 + 1)) / (1 - offspringMean ν) -
            (2 * (1 : ℝ) + 1) * (offspringMean ν) ^ 1) +
          ((1 - (offspringMean ν) ^ (1 + 1)) / (1 - offspringMean ν)) ^ 2 = 0 ∧
      ∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν 1 = 2 ∧
      ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν 1 = 9 / 2 := by
  intro μ p ν
  have hp0 : (0 : ℝ) ≤ p := by norm_num [p]
  have hp1 : p ≤ 1 := by norm_num [p]
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := integrable_dirac (by simp)
  have hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ := integrable_dirac (by simp)
  have hν_prob : IsProbabilityMeasure ν := by
    rw [show ν = thinnedOffspringPlusLaw μ p from rfl, thinnedOffspringPlusLaw_def]
    infer_instance
  have hmean : offspringMean ν = 1 := by
    rw [show ν = thinnedOffspringPlusLaw μ p from rfl,
      offspringMean_thinnedOffspringPlusLaw μ hμ1 hp0 hp1, offspringMean_dirac]
    norm_num [p]
  have hvar : ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν = 1 / 2 := by
    rw [show ν = thinnedOffspringPlusLaw μ p from rfl,
      variance_thinnedOffspringPlusLaw μ hμ2 hp0 hp1, offspringMean_dirac,
      ProbabilityTheory.variance_dirac]
    norm_num [p]
  have hν2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν :=
    integrable_sq_compoundRandomSumMeasure μ _ hμ2
      (ProbabilityTheory.integrable_bernoulliMeasure _ _ _ _)
  have hm1 : ∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν 1 = 2 := by
    rw [integral_totalProgenyLaw_of_eq_one ν (integrable_natCast_of_integrable_sq hν2) hmean 1]
    norm_num
  have hm2 : ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν 1 = 9 / 2 := by
    rw [integral_sq_totalProgenyLaw_of_eq_one ν hν2 hmean 1, hvar]
    norm_num
  refine ⟨hν_prob, by simp [μ], by norm_num [p], by norm_num [p], hmean, hvar, ?_, ?_, hm1, hm2⟩
  · rw [hmean]; norm_num
  · rw [hmean, hvar]; norm_num

private lemma tendsto_geom_components {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Tendsto (fun m : ℕ ↦ a ^ (m + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ a ^ (2 * m + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ ↦ (m : ℝ) * a ^ m) atTop (𝓝 0) := by
  have hp : Tendsto (fun m : ℕ ↦ a ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1
  refine ⟨by simpa using (tendsto_add_atTop_iff_nat 1).mpr hp, ?_,
    by simpa using tendsto_self_mul_const_pow_of_lt_one ha0 ha1⟩
  have h2 : Tendsto (fun m : ℕ ↦ (a ^ m) ^ 2 * a) atTop (𝓝 (0 ^ 2 * a)) := (hp.pow 2).mul_const a
  simpa [pow_add, pow_mul, mul_comm, mul_left_comm] using h2

/-- Infinite-horizon limit of the first moment of `totalProgenyLaw` in the subcritical regime
$m(\nu_+) < 1$: $\lim_{m \to \infty} \mathbb{E}[S(x_j)] = \frac{1}{1 - m(\nu_+)}$. -/
theorem tendsto_integral_totalProgenyLaw (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (hsub : offspringMean ν₂ < 1) :
    Tendsto (fun m : ℕ ↦ ∫ k : ℕ, (k : ℝ) ∂totalProgenyLaw ν₂ m) atTop
      (𝓝 (1 / (1 - offspringMean ν₂))) := by
  simp_rw [integral_totalProgenyLaw ν₂ hν₂ hsub.ne]
  obtain ⟨hp1, _, _⟩ := tendsto_geom_components (offspringMean_nonneg ν₂) hsub
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using (hc1.sub hp1).div_const (1 - offspringMean ν₂)

/-- Infinite-horizon limit of the second moment of `totalProgenyLaw` in the subcritical regime
$m(\nu_+) < 1$:
$\lim_{m \to \infty} \mathbb{E}[S(x_j)^2] = \frac{1}{(1 - m(\nu_+))^2}
\Big(1 + \frac{\Sigma_+^2}{1 - m(\nu_+)}\Big)$. -/
theorem tendsto_integral_sq_totalProgenyLaw (ν₂ : Measure ℕ) [IsProbabilityMeasure ν₂]
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (hsub : offspringMean ν₂ < 1) :
    Tendsto (fun m : ℕ ↦ ∫ k : ℕ, (k : ℝ) ^ 2 ∂totalProgenyLaw ν₂ m) atTop
      (𝓝 ((1 / (1 - offspringMean ν₂) ^ 2) *
        (1 + ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ /
          (1 - offspringMean ν₂)))) := by
  have h1 : 1 - offspringMean ν₂ ≠ 0 := sub_ne_zero.mpr hsub.ne'
  simp_rw [integral_sq_totalProgenyLaw ν₂ hν₂2 hsub.ne]
  obtain ⟨hp1, hp2, hlin⟩ := tendsto_geom_components (offspringMean_nonneg ν₂) hsub
  have hlin' : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * (offspringMean ν₂) ^ m) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (offspringMean_nonneg ν₂) hsub
    have heq : (fun m : ℕ ↦ (2 * (m : ℝ) + 1) * (offspringMean ν₂) ^ m) =
        fun m : ℕ ↦ 2 * ((m : ℝ) * (offspringMean ν₂) ^ m) + (offspringMean ν₂) ^ m :=
      funext fun m ↦ by ring
    rw [heq]; simpa using (hlin.const_mul 2).add hpow
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim :=
    ((((hc1.sub hp2).div_const (1 - offspringMean ν₂)).sub hlin').const_mul
      (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ / (1 - offspringMean ν₂) ^ 2)).add
      (((hc1.sub hp1).div_const (1 - offspringMean ν₂)).pow 2)
  convert hlim using 2
  field_simp [h1]; ring

/-- Infinite-horizon limit of the first moment of `diffProgenyLaw` in the subcritical regime
$m(\nu_+) < 1$:
$\lim_{m \to \infty} \mathbb{E}[S(x_j \setminus x_{j+1})] = 1 + \frac{m(\nu_-)}{1 - m(\nu_+)}$. -/
theorem tendsto_integral_diffProgenyLaw (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₁)
    (hν₂ : Integrable (fun k : ℕ ↦ (k : ℝ)) ν₂) (hsub : offspringMean ν₂ < 1) :
    Tendsto (fun m : ℕ ↦ ∫ k : ℕ, (k : ℝ) ∂diffProgenyLaw ν₁ ν₂ (m + 1)) atTop
      (𝓝 (1 + offspringMean ν₁ / (1 - offspringMean ν₂))) := by
  simp_rw [integral_diffProgenyLaw ν₁ ν₂ hν₁ hν₂]
  have ht := (tendsto_integral_totalProgenyLaw ν₂ hν₂ hsub).const_mul (offspringMean ν₁)
  convert tendsto_const_nhds.add ht using 2; ring

/-- Infinite-horizon limit of the second moment of `diffProgenyLaw` in the subcritical regime
$m(\nu_+) < 1$:
$\lim_{m \to \infty} \mathbb{E}[S(x_j \setminus x_{j+1})^2] = 1 + \frac{2 m(\nu_-)}{1 - m(\nu_+)} +
\frac{\Sigma_-^2 + m(\nu_-)^2}{(1 - m(\nu_+))^2} + \frac{\Sigma_+^2 m(\nu_-)}{(1 - m(\nu_+))^3}$. -/
theorem tendsto_integral_sq_diffProgenyLaw (ν₁ ν₂ : Measure ℕ) [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (hν₁2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₁)
    (hν₂2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) ν₂) (hsub : offspringMean ν₂ < 1) :
    Tendsto (fun m : ℕ ↦ ∫ k : ℕ, (k : ℝ) ^ 2 ∂diffProgenyLaw ν₁ ν₂ (m + 1)) atTop
      (𝓝 (1 + 2 * offspringMean ν₁ / (1 - offspringMean ν₂) +
        (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₁ + (offspringMean ν₁) ^ 2) /
          (1 - offspringMean ν₂) ^ 2 +
        ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₂ * offspringMean ν₁ /
          (1 - offspringMean ν₂) ^ 3)) := by
  have h1 : 1 - offspringMean ν₂ ≠ 0 := sub_ne_zero.mpr hsub.ne'
  simp_rw [integral_sq_diffProgenyLaw ν₁ ν₂ hν₁2 hν₂2]
  have ht1 := tendsto_integral_totalProgenyLaw ν₂ (integrable_natCast_of_integrable_sq hν₂2) hsub
  have ht2 := tendsto_integral_sq_totalProgenyLaw ν₂ hν₂2 hsub
  have hc1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hlim := (((hc1.add (ht1.const_mul (2 * offspringMean ν₁))).add
    (ht2.const_mul (offspringMean ν₁))).add
    ((ht1.pow 2).const_mul (ProbabilityTheory.variance (fun k : ℕ ↦ (k : ℝ)) ν₁ +
      (offspringMean ν₁) ^ 2 - offspringMean ν₁)))
  convert hlim using 2
  field_simp [h1]; ring

end SubtreeTotalProgeny

end Papers.arxiv_2109_04958
