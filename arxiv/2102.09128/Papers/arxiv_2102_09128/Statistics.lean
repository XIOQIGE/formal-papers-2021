module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Statistical Foundations, Chi-Squared Quantile Bounds, and Group Noise Tails

This module formalizes under standard Lean axioms the probability and mathematical statistics
foundations, chi-squared upper-quantile bounds, and grouped Gaussian noise tail estimates for the
statistical regularization method of Cheng, Zhang, and Zhong (`arXiv:2102.09128v1`).

## Main declarations

* `ElementaryProbSpace`, `elementaryProbSpaceOfMeasure`, `IsBorelRandomVariable`,
  `isBorelRandomVariable_iff_measurable`: elementary finitely additive probability spaces, canonical
  instantiation from a probability measure, and Borel random variables.
* `lindeberg_levy_clt`, `cdf_stdGaussian_eq_integral`, `expectation_sampleMean_eq`,
  `variance_sampleMean_eq`: Lindeberg–Lévy central limit theorem, standard Gaussian cumulative
  distribution integral formula, and sample-mean moment identities.
* `markov_ineq_ge`, `markov_ineq_comp_strictMonoOn`, `markov_ineq_comp_monotoneOn`: Markov's
  inequality and its monotone-transformation variants.
* `gammaPDFReal_eq_of_nonneg`, `hasLaw_sum_sq_stdGaussian`, `mean_chiSquaredMeasure_nat`,
  `variance_chiSquaredMeasure_nat`, `hasLaw_add_chiSquaredMeasure_nat`,
  `cdf_chiSquaredMeasure_nat_eq`: Gamma and chi-squared laws, moments, additivity, and lower
  incomplete gamma cumulative distribution formula.
* `chiSqPsi`, `chiSqZBar`, `chiSqQuantile`, `chiSqQuantile_div_le_chiSqZBar`,
  `chiSqZBar_strictAnti`, `tendsto_chiSqZBar_atTop`: Chernoff–Markov upper bound `\bar{z}_{M,p}`
  for normalized `(1 - p)`-quantiles of `\chi^2(M)`, strict decrease in `M`, and limit `1`.
* `hasLaw_groupNoiseMean`, `iIndepFun_groupNoiseMean`, `hasLaw_scaled_groupNoiseSq_chiSquared`,
  `prob_groupNoiseSq_le_chiSqZBar`: Gaussian law and mutual independence of group noise sample
  means, exact `\chi^2(M)` law of the scaled mean-square group noise, and `1 - p` confidence bound.

## Source correspondence

* Section 2.2, Definitions 2.2–2.3 (lines 158–171): `ElementaryProbSpace`,
  `elementaryProbSpaceOfMeasure`, `IsBorelRandomVariable`, `isBorelRandomVariable_iff_measurable`.
* Section 2.2, Theorem 2.4 (`\label{levy}`, lines 173–185): `lindeberg_levy_clt`,
  `cdf_stdGaussian_eq_integral`, `expectation_sampleMean_eq`, `variance_sampleMean_eq`,
  `sqrt_variance_sampleMean_eq`.
* Section 2.2, Theorem 2.5 (`\label{Markov}`, equations (2.8)–(2.9), lines 186–195):
  `markov_ineq_ge`, `markov_ineq_comp_strictMonoOn`, `markov_ineq_comp_monotoneOn`.
* Section 2.2, Definition 2.6 & Proposition 2.7 (`\label{chisquare}`, lines 198–231):
  `gammaPDFReal_eq_of_nonneg`, `gamma_eq_integral_pos`, `gamma_one_eq`,
  `gamma_recurrence_of_one_lt`, `gamma_natCast_eq_factorial`,
  `chiSquaredMeasure_nat_eq_gammaMeasure`, `hasLaw_sum_sq_stdGaussian`,
  `mean_chiSquaredMeasure_nat`, `variance_chiSquaredMeasure_nat`,
  `hasLaw_add_chiSquaredMeasure_nat`, `cdf_chiSquaredMeasure_nat_eq`,
  `lowerIncompleteGamma_half_eq_integral`.
* Section 3, Lemma 3.5 (`\label{chi}`, equation (3.20) `\label{property}`, lines 454–500):
  `existsUnique_chiSqZBar`, `chiSqZBar`, `chiSqQuantile_div_le_chiSqZBar`,
  `chiSqQuantile_div_le_chiSqZBar_of_lt_37`, `chiSqZBar_strictAnti`, `chiSqZBar_le_of_le`,
  `tendsto_chiSqZBar_atTop`.
* Section 3, Remark 3.6 (equation (3.23) `\label{important}`, lines 446–452 and 502–515):
  `hasLaw_groupNoiseMean`, `iIndepFun_groupNoiseMean`, `hasLaw_scaled_groupNoiseSq_chiSquared`,
  `prob_groupNoiseSq_le_chiSqZBar`, `prob_groupNoiseSq_le_chiSqZBar_of_lt_37`.

## Formalization notes

Minor typographical conventions in `arXiv:2102.09128v1` are made explicit without altering any main
mathematical statement: in Theorem 2.4 (line 180) the standard Gaussian cumulative distribution
integral runs over `(-\infty, x]` (`Set.Iic x`); in Theorem 2.5 equation (2.9) (line 193) the event
equality `P(X ≥ a) = P(φ(X) ≥ φ(a))` uses strict monotonicity of `φ` on `[0, \infty)` while the
upper bound holds for monotone `φ`; in Definition 2.6 (lines 201, 210–211) the domain is `x ≥ 0`
with `r > 1` for `Γ(r) = (r - 1) Γ(r - 1)` and integer `r ≥ 1` for `Γ(r) = (r - 1)!`; and Lemma 3.5
holds for all `M ≥ 1, p ∈ (0, 1)` as well as `M ≥ 2, 0 < p < 0.37`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09128

/-! ### Elementary probability spaces and Borel random variables -/

/-- An elementary probability space on a sample carrier `Ω`: an algebra `events` of subsets of `Ω`
closed under empty set, complement, and binary union, equipped with a `[0, 1]`-valued normalized
finitely additive probability set function `prob`. -/
structure ElementaryProbSpace (Ω : Type*) where
  /-- The algebra of events (`\mathcal{F}`). -/
  events : Set (Set Ω)
  /-- The empty set belongs to the algebra of events. -/
  empty_mem : ∅ ∈ events
  /-- The algebra of events is closed under complementation. -/
  compl_mem : ∀ {A : Set Ω}, A ∈ events → Aᶜ ∈ events
  /-- The algebra of events is closed under binary union. -/
  union_mem : ∀ {A B : Set Ω}, A ∈ events → B ∈ events → A ∪ B ∈ events
  /-- The real-valued probability set function on subsets of `Ω`. -/
  prob : Set Ω → ℝ
  /-- Every event has probability in `[0, 1]`. -/
  prob_mem_Icc : ∀ {A : Set Ω}, A ∈ events → prob A ∈ Set.Icc 0 1
  /-- The full sample space has unit probability. -/
  prob_univ : prob Set.univ = 1
  /-- Finite additivity over pairwise disjoint indexed families of events. -/
  prob_biUnion_range : ∀ (n : ℕ) (A : ℕ → Set Ω),
    (∀ k < n, A k ∈ events) →
    (Finset.range n : Set ℕ).PairwiseDisjoint A →
    prob (⋃ k < n, A k) = ∑ k ∈ Finset.range n, prob (A k)

/-- The full sample space belongs to the event algebra of an `ElementaryProbSpace`. -/
theorem ElementaryProbSpace.univ_mem {Ω : Type*} (E : ElementaryProbSpace Ω) :
    Set.univ ∈ E.events := by
  simpa using E.compl_mem E.empty_mem

/-- The event algebra of an `ElementaryProbSpace` is closed under binary intersection. -/
theorem ElementaryProbSpace.inter_mem {Ω : Type*} (E : ElementaryProbSpace Ω) {A B : Set Ω}
    (hA : A ∈ E.events) (hB : B ∈ E.events) : A ∩ B ∈ E.events := by
  have h := E.compl_mem (E.union_mem (E.compl_mem hA) (E.compl_mem hB))
  rwa [compl_union, compl_compl, compl_compl] at h

/-- The empty event has probability zero in any `ElementaryProbSpace`. -/
@[simp, grind =]
theorem ElementaryProbSpace.prob_empty {Ω : Type*} (E : ElementaryProbSpace Ω) :
    E.prob ∅ = 0 := by
  simpa using E.prob_biUnion_range 0 (fun _ ↦ ∅) (by simp) (by simp)

/-- Binary disjoint additivity in an `ElementaryProbSpace`. -/
theorem ElementaryProbSpace.prob_union_of_disjoint {Ω : Type*} (E : ElementaryProbSpace Ω)
    {A B : Set Ω} (hA : A ∈ E.events) (hB : B ∈ E.events) (hAB : Disjoint A B) :
    E.prob (A ∪ B) = E.prob A + E.prob B := by
  let F : ℕ → Set Ω := fun k ↦ if k = 0 then A else B
  have hmem : ∀ k < 2, F k ∈ E.events := by
    rintro (_ | _ | _) hk <;> [exact hA; exact hB; omega]
  have hdisj : (Finset.range 2 : Set ℕ).PairwiseDisjoint F := by
    rintro (_ | _ | _) hi (_ | _ | _) hj hij <;>
      simp only [Finset.coe_range, Set.mem_Iio] at hi hj <;>
      first | exact (hij rfl).elim | exact hAB | exact hAB.symm | omega
  have hunion : (⋃ k < 2, F k) = A ∪ B := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_union, exists_prop]
    exact ⟨by rintro ⟨_ | _ | _, _, hω⟩ <;> [exact .inl hω; exact .inr hω; omega],
      by rintro (hω | hω) <;> [exact ⟨0, by omega, hω⟩; exact ⟨1, by omega, hω⟩]⟩
  have h := E.prob_biUnion_range 2 F hmem hdisj
  rwa [hunion, Finset.sum_range_succ, Finset.sum_range_one] at h

/-- Complement probability rule `P(Aᶜ) = 1 - P(A)` in an `ElementaryProbSpace`. -/
theorem ElementaryProbSpace.prob_compl {Ω : Type*} (E : ElementaryProbSpace Ω) {A : Set Ω}
    (hA : A ∈ E.events) : E.prob Aᶜ = 1 - E.prob A := by
  have h := E.prob_union_of_disjoint hA (E.compl_mem hA) disjoint_compl_right
  rw [union_compl_self, E.prob_univ] at h
  linarith

/-- Canonical `ElementaryProbSpace` induced by a measure-theoretic probability measure `P`, taking
measurable sets as events and `P.real` as the probability set function. -/
def elementaryProbSpaceOfMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] : ElementaryProbSpace Ω where
  events := {A : Set Ω | MeasurableSet A}
  empty_mem := MeasurableSet.empty
  compl_mem hA := hA.compl
  union_mem hA hB := hA.union hB
  prob := P.real
  prob_mem_Icc _ := ⟨measureReal_nonneg, measureReal_le_one⟩
  prob_univ := probReal_univ
  prob_biUnion_range n A hA hdisj := by
    have hunion : (⋃ k < n, A k) = ⋃ k ∈ Finset.range n, A k := by
      simp only [Finset.mem_range]
    rw [hunion]
    exact measureReal_biUnion_finset hdisj (fun k hk ↦ hA k (Finset.mem_range.mp hk))

/-- Defining equality for `elementaryProbSpaceOfMeasure`. -/
theorem elementaryProbSpaceOfMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (elementaryProbSpaceOfMeasure P).events = {A : Set Ω | MeasurableSet A} ∧
      (elementaryProbSpaceOfMeasure P).prob = P.real := by
  exact ⟨rfl, rfl⟩

/-- Events of `elementaryProbSpaceOfMeasure P` are precisely the measurable sets. -/
@[simp, grind =]
theorem elementaryProbSpaceOfMeasure_events {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    (elementaryProbSpaceOfMeasure P).events = {A : Set Ω | MeasurableSet A} := by rfl

/-- The probability function of `elementaryProbSpaceOfMeasure P` is `P.real`. -/
@[simp, grind =]
theorem elementaryProbSpaceOfMeasure_prob {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) :
    (elementaryProbSpaceOfMeasure P).prob A = P.real A := by rfl

/-- A real-valued function `ψ : Ω → ℝ` is a Borel random variable if the preimage of every Borel
set in `ℝ` is measurable in `Ω`. -/
def IsBorelRandomVariable {Ω : Type*} [MeasurableSpace Ω] (ψ : Ω → ℝ) : Prop :=
  ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (ψ ⁻¹' B)

/-- Defining formula for `IsBorelRandomVariable`. -/
theorem isBorelRandomVariable_def {Ω : Type*} [MeasurableSpace Ω] (ψ : Ω → ℝ) :
    IsBorelRandomVariable ψ = ∀ B : Set ℝ, MeasurableSet B → MeasurableSet (ψ ⁻¹' B) := by rfl

/-- `IsBorelRandomVariable ψ` is equivalent to `Measurable ψ`. -/
@[simp, grind =]
theorem isBorelRandomVariable_iff_measurable {Ω : Type*} [MeasurableSpace Ω] (ψ : Ω → ℝ) :
    IsBorelRandomVariable ψ ↔ Measurable ψ :=
  ⟨fun h _ hB ↦ h _ hB, fun h _ hB ↦ h hB⟩

/-! ### Lindeberg–Lévy central limit theorem and sample-mean moments -/

/-- **Lindeberg–Lévy Central Limit Theorem.** For independent identically distributed real random
variables `X : ℕ → Ω → ℝ` with mean `μ` and positive variance `σ ^ 2` (`0 < σ`), the standardized
partial sums `(∑ i < n, X i - n * μ) / (σ * √n)` converge in distribution as `n → ∞` to any
standard Gaussian random variable `Z ∼ N(0, 1)` under standard Lean axioms. -/
theorem lindeberg_levy_clt {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {μ σ : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P)
    (hμ : P[X 0] = μ) (hσ_pos : 0 < σ) (hσ : variance (X 0) P = σ ^ 2)
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * μ) / (σ * √(n : ℝ)))
      atTop Z (fun _ ↦ P) P' := by
  have hσ_ne : σ ≠ 0 := hσ_pos.ne'
  have hvar_ne : variance (X 0) P ≠ 0 := by
    rw [hσ]
    positivity
  have hLp : MemLp (X 0) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aemeasurable_fst.aestronglyMeasurable hvar_ne
  have hv_nnreal : (variance (X 0) P).toNNReal = NNReal.mk (σ ^ 2) (sq_nonneg σ) := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (variance_nonneg _ _), hσ, NNReal.coe_mk]
  have hscaledLaw : HasLaw (fun ω' ↦ σ * Z ω') (gaussianReal 0 (variance (X 0) P).toNNReal) P' := by
    rw [hv_nnreal]
    simpa only [mul_zero, mul_one] using gaussianReal_const_mul hZ σ
  have hclt :=
    (tendstoInDistribution_inv_sqrt_mul_sum_sub hscaledLaw hLp hindep hident).continuous_comp
      (g := fun y : ℝ ↦ y / σ) (by fun_prop)
  convert hclt using 1
  · ext n ω
    simp only [Function.comp_apply, hμ]
    ring
  · ext ω'
    simp [Function.comp_apply, mul_div_cancel_left₀ _ hσ_ne]

/-- Integral representation of the cumulative distribution function of the standard Gaussian law
`N(0, 1)`. -/
theorem cdf_stdGaussian_eq_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = (1 / √(2 * Real.pi)) * ∫ t in Set.Iic x, Real.exp (-t ^ 2 / 2) := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x),
    ENNReal.toReal_ofReal (integral_nonneg fun t ↦ gaussianPDFReal_nonneg 0 1 t)]
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (1 / √(2 * Real.pi)) * Real.exp (-t ^ 2 / 2) := by
    intro t
    simp [gaussianPDFReal, one_div]
  simp_rw [hpdf]
  exact integral_const_mul _ _

/-- The sample mean `(∑ i < n, X i) / n` of `n ≥ 1` identically distributed integrable random
variables with common expectation `μ` has expectation `μ`. -/
theorem expectation_sampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hInt : Integrable (X 0) P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hμ : P[X 0] = μ) :
    P[fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)] = μ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hInt_i : ∀ i ∈ Finset.range n, Integrable (X i) P :=
    fun i _ ↦ (hident i).integrable_iff.mpr hInt
  rw [integral_div, integral_finsetSum _ hInt_i]
  have hsum : (∑ i ∈ Finset.range n, P[X i]) = (n : ℝ) * μ := by
    calc
      (∑ i ∈ Finset.range n, P[X i]) = ∑ _i ∈ Finset.range n, μ :=
        Finset.sum_congr rfl fun i _ ↦ (hident i).integral_eq.trans hμ
      _ = (n : ℝ) * μ := by simp
  rw [hsum, mul_div_cancel_left₀ μ hn0]

/-- The sample mean `(∑ i < n, X i) / n` of `n ≥ 1` mutually independent identically distributed
square-integrable random variables with variance `σ ^ 2` has variance `σ ^ 2 / n`. -/
theorem variance_sampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {σ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hLp : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hσ : variance (X 0) P = σ ^ 2) :
    variance (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) P = σ ^ 2 / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLp_i : ∀ i ∈ Finset.range n, MemLp (X i) 2 P :=
    fun i _ ↦ (hident i).memLp_iff.mpr hLp
  have hpair : Set.Pairwise (Finset.range n : Set ℕ) fun i j ↦ X i ⟂ᵢ[P] X j :=
    fun _ _ _ _ hij ↦ hindep.indepFun hij
  have hfun : (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) =
      fun ω ↦ (∑ i ∈ Finset.range n, X i) ω * (n : ℝ)⁻¹ := by
    ext ω
    simp [div_eq_mul_inv]
  rw [hfun, variance_mul_const, IndepFun.variance_sum hLp_i hpair]
  have hsum : (∑ i ∈ Finset.range n, variance (X i) P) = (n : ℝ) * σ ^ 2 := by
    calc
      (∑ i ∈ Finset.range n, variance (X i) P) = ∑ _i ∈ Finset.range n, σ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq.trans hσ
      _ = (n : ℝ) * σ ^ 2 := by simp
  rw [hsum]
  field_simp [hn0]

/-- Standard deviation of the sample mean of `n ≥ 1` mutually independent identically distributed
square-integrable random variables with standard deviation `σ ≥ 0`. -/
theorem sqrt_variance_sampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {σ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hσ_nonneg : 0 ≤ σ)
    (hLp : MemLp (X 0) 2 P) (hindep : iIndepFun X P)
    (hident : ∀ i : ℕ, IdentDistrib (X i) (X 0) P P) (hσ : variance (X 0) P = σ ^ 2) :
    √(variance (fun ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) P) = σ / √(n : ℝ) := by
  rw [variance_sampleMean_eq hn hLp hindep hident hσ, Real.sqrt_div (sq_nonneg σ),
    Real.sqrt_sq hσ_nonneg]

/-! ### Markov's inequality and monotone transformations -/

/-- **Markov's inequality.** For an integrable almost-everywhere nonnegative random variable `X` on
a measure space and `a > 0`, `P(X ≥ a) ≤ E[X] / a`. -/
theorem markov_ineq_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {a : ℝ} (hX_int : Integrable X P) (hX_nonneg : 0 ≤ᵐ[P] X) (ha : 0 < a) :
    P.real {ω | a ≤ X ω} ≤ P[X] / a := by
  rw [le_div_iff₀ ha]
  simpa only [mul_comm a] using mul_meas_ge_le_integral_of_nonneg hX_nonneg hX_int a

/-- **Transformed Markov's inequality (strictly increasing case).** If `X ≥ 0` everywhere, `a > 0`,
and `φ` is nonnegative and strictly increasing on `[0, ∞)` with `φ(a) > 0` and `φ ∘ X` integrable,
then `P(X ≥ a) = P(φ(X) ≥ φ(a)) ≤ E[φ(X)] / φ(a)`. -/
theorem markov_ineq_comp_strictMonoOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {φ : ℝ → ℝ} {a : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (ha : 0 < a) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφa : 0 < φ a)
    (hφ_int : Integrable (fun ω ↦ φ (X ω)) P) :
    P.real {ω | a ≤ X ω} = P.real {ω | φ a ≤ φ (X ω)} ∧
      P.real {ω | φ a ≤ φ (X ω)} ≤ P[fun ω ↦ φ (X ω)] / φ a := by
  have hset : {ω | a ≤ X ω} = {ω | φ a ≤ φ (X ω)} := by
    ext ω
    exact (hφ_mono.le_iff_le ha.le (hX ω)).symm
  refine ⟨congrArg P.real hset, ?_⟩
  exact markov_ineq_ge hφ_int (Eventually.of_forall fun ω ↦ hφ_nonneg (X ω) (hX ω)) hφa

/-- **Transformed Markov's inequality (monotone case).** If `X ≥ 0` everywhere, `a > 0`, and `φ` is
nonnegative and monotone on `[0, ∞)` with `φ(a) > 0` and `φ ∘ X` integrable, then
`P(X ≥ a) ≤ E[φ(X)] / φ(a)`. -/
theorem markov_ineq_comp_monotoneOn {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {φ : ℝ → ℝ} {a : ℝ}
    (hX : ∀ ω, 0 ≤ X ω) (ha : 0 < a) (hφ_mono : MonotoneOn φ (Set.Ici 0))
    (hφ_nonneg : ∀ x, 0 ≤ x → 0 ≤ φ x) (hφa : 0 < φ a)
    (hφ_int : Integrable (fun ω ↦ φ (X ω)) P) :
    P.real {ω | a ≤ X ω} ≤ P[fun ω ↦ φ (X ω)] / φ a := by
  have hsub : {ω | a ≤ X ω} ⊆ {ω | φ a ≤ φ (X ω)} :=
    fun ω hω ↦ hφ_mono ha.le (hX ω) hω
  exact (measureReal_mono hsub).trans
    (markov_ineq_ge hφ_int (Eventually.of_forall fun ω ↦ hφ_nonneg (X ω) (hX ω)) hφa)

/-! ### Gamma and chi-squared distributions -/

/-- On `[0, ∞)`, the Gamma probability density function with shape `r` and rate `lam` equals
`(lam ^ r / Γ(r)) * x ^ (r - 1) * exp (-lam * x)`. -/
theorem gammaPDFReal_eq_of_nonneg (r lam : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal r lam x = lam ^ r / Real.Gamma r * x ^ (r - 1) * Real.exp (-lam * x) := by
  rw [gammaPDFReal, ite_eq_left hx, neg_mul]

/-- Euler's integral representation `Γ(r) = ∫_{(0, ∞)} x ^ (r - 1) * exp (-x) dx` for `r > 0`. -/
theorem gamma_eq_integral_pos {r : ℝ} (hr : 0 < r) :
    Real.Gamma r = ∫ x in Set.Ioi (0 : ℝ), x ^ (r - 1) * Real.exp (-x) := by
  rw [Real.Gamma_eq_integral hr]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ mul_comm _ _

/-- Value of Euler's Gamma function at `1`: `Γ(1) = 1`. -/
theorem gamma_one_eq : Real.Gamma 1 = 1 :=
  Real.Gamma_one

/-- Functional equation `Γ(r) = (r - 1) * Γ(r - 1)` for `r > 1`. -/
theorem gamma_recurrence_of_one_lt {r : ℝ} (hr : 1 < r) :
    Real.Gamma r = (r - 1) * Real.Gamma (r - 1) := by
  have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  simpa only [sub_add_cancel] using Real.Gamma_add_one hne

/-- Factorial identity `Γ(r) = (r - 1)!` for positive integers `r ≥ 1`. -/
theorem gamma_natCast_eq_factorial {r : ℕ} (hr : 1 ≤ r) :
    Real.Gamma (r : ℝ) = ((r - 1).factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simpa only [Nat.cast_succ, Nat.add_sub_cancel] using Real.Gamma_nat_eq_factorial m

/-- For positive integer degrees of freedom `m ≥ 1`, the chi-squared measure `\chi^2(m)` is the
Gamma measure with shape `m / 2` and rate `1 / 2`. -/
theorem chiSquaredMeasure_nat_eq_gammaMeasure {m : ℕ} (hm : 1 ≤ m) :
    TauCeti.Probability.chiSquaredMeasure (m : ℝ) = gammaMeasure ((m : ℝ) / 2) (1 / 2) :=
  TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (Nat.cast_pos.mpr (by omega))

/-- Sum of squares of `n` mutually independent standard Gaussian random variables `X_i ∼ N(0, 1)`
has the chi-squared distribution `\chi^2(n)` (`chiSquaredMeasure n`). -/
theorem hasLaw_sum_sq_stdGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i : Fin n, HasLaw (X i) (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ∑ i : Fin n, (X i ω) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) P := by
  simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw

/-- The mean of `\chi^2(n)` is `n`. -/
theorem mean_chiSquaredMeasure_nat (n : ℕ) :
    ∫ x, x ∂TauCeti.Probability.chiSquaredMeasure (n : ℝ) = (n : ℝ) :=
  TauCeti.Probability.integral_id_chiSquaredMeasure (Nat.cast_nonneg n)

/-- The variance of `\chi^2(n)` is `2 * n`. -/
theorem variance_chiSquaredMeasure_nat (n : ℕ) :
    variance id (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) = 2 * (n : ℝ) :=
  TauCeti.Probability.variance_id_chiSquaredMeasure (Nat.cast_nonneg n)

/-- Sum of two independent chi-squared random variables `X ∼ \chi^2(n₁)` and `Y ∼ \chi^2(n₂)` has
law `\chi^2(n₁ + n₂)`. -/
theorem hasLaw_add_chiSquaredMeasure_nat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ : ℕ} {X Y : Ω → ℝ} (hXY : IndepFun X Y P)
    (hX : HasLaw X (TauCeti.Probability.chiSquaredMeasure (n₁ : ℝ)) P)
    (hY : HasLaw Y (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) P) :
    HasLaw (X + Y) (TauCeti.Probability.chiSquaredMeasure ((n₁ + n₂ : ℕ) : ℝ)) P := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n₁ : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n₁)
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (n₂ : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg n₂)
  have hadd := hXY.hasLaw_add hX hY
  rwa [TauCeti.Probability.chiSquaredMeasure_conv_chiSquaredMeasure (Nat.cast_nonneg n₁)
    (Nat.cast_nonneg n₂), ← Nat.cast_add] at hadd

/-- For `n ≥ 1`, the cumulative distribution function of `\chi^2(n)` equals
`γ(n / 2, x / 2) / Γ(n / 2)`. -/
theorem cdf_chiSquaredMeasure_nat_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    cdf (TauCeti.Probability.chiSquaredMeasure (n : ℝ)) x =
      TauCeti.lowerIncompleteGamma ((n : ℝ) / 2) (x / 2) / Real.Gamma ((n : ℝ) / 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hn_pos, TauCeti.regularizedGamma_eq_div]

/-- Integral representation of the lower incomplete gamma factor `γ(n / 2, x / 2)` for `x ≥ 0`. -/
theorem lowerIncompleteGamma_half_eq_integral (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma ((n : ℝ) / 2) (x / 2) =
      ∫ t in (0 : ℝ)..(x / 2), t ^ ((n : ℝ) / 2 - 1) * Real.exp (-t) :=
  TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg hx zero_le_two)

/-! ### Chi-squared quantile upper bound `\bar{z}_{M,p}` -/

/-- Auxiliary Chernoff profile `ψ(x) = x * exp (1 - x)` governing the upper tail of normalized
chi-squared random variables. -/
def chiSqPsi (x : ℝ) : ℝ :=
  x * Real.exp (1 - x)

/-- Defining formula for `chiSqPsi`. -/
theorem chiSqPsi_def (x : ℝ) : chiSqPsi x = x * Real.exp (1 - x) := by rfl

/-- At `x = 1`, `chiSqPsi 1 = 1`. -/
@[simp, grind =]
theorem chiSqPsi_one : chiSqPsi 1 = 1 := by
  simp [chiSqPsi]

/-- `chiSqPsi x` is strictly positive for `x > 0`. -/
theorem chiSqPsi_pos {x : ℝ} (hx : 0 < x) : 0 < chiSqPsi x :=
  mul_pos hx (Real.exp_pos _)

/-- `chiSqPsi` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_chiSqPsi : Continuous chiSqPsi := by
  unfold chiSqPsi
  fun_prop

/-- `chiSqPsi` is continuous on `[1, ∞)`. -/
theorem continuousOn_chiSqPsi : ContinuousOn chiSqPsi (Set.Ici 1) :=
  continuous_chiSqPsi.continuousOn

/-- `chiSqPsi` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_chiSqPsi : StrictAntiOn chiSqPsi (Set.Ici 1) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  have hd : 0 < y - x := sub_pos.mpr hxy
  have hexp_lt : (y - x) + 1 < Real.exp (y - x) := Real.add_one_lt_exp hd.ne'
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  have hy_lt : y < x * Real.exp (y - x) :=
    calc
      y = x + (y - x) := by ring
      _ ≤ x + x * (y - x) := by nlinarith
      _ = x * ((y - x) + 1) := by ring
      _ < x * Real.exp (y - x) := mul_lt_mul_of_pos_left hexp_lt hx_pos
  calc
    chiSqPsi y = y * Real.exp (1 - y) := rfl
    _ < x * Real.exp (y - x) * Real.exp (1 - y) :=
      mul_lt_mul_of_pos_right hy_lt (Real.exp_pos _)
    _ = x * Real.exp ((y - x) + (1 - y)) := by rw [mul_assoc, ← Real.exp_add]
    _ = chiSqPsi x := by
      unfold chiSqPsi
      congr 2
      ring

/-- `chiSqPsi x → 0` as `x → +∞`. -/
theorem tendsto_chiSqPsi_atTop : Tendsto chiSqPsi atTop (𝓝 0) := by
  have h0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (Real.exp 1)
  rw [mul_zero] at h0
  refine h0.congr fun x ↦ ?_
  simp only [pow_one, chiSqPsi, sub_eq_add_neg, Real.exp_add]
  ring

private theorem existsUnique_chiSqPsi_eq {c : ℝ} (hc : c ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, 1 < z ∧ chiSqPsi z = c := by
  obtain ⟨B, hB⟩ :=
    eventually_atTop.mp (tendsto_chiSqPsi_atTop.eventually (eventually_lt_nhds hc.1))
  let R : ℝ := max B 2
  have h1R : (1 : ℝ) ≤ R := by
    dsimp [R]
    linarith [le_max_right B 2]
  have hψR : chiSqPsi R < c := hB R (le_max_left B 2)
  have hc_mem : c ∈ Set.Icc (chiSqPsi R) (chiSqPsi 1) := by
    rw [chiSqPsi_one]
    exact ⟨hψR.le, hc.2.le⟩
  obtain ⟨z, hz_mem, hψz⟩ :=
    intermediate_value_Icc' h1R continuous_chiSqPsi.continuousOn hc_mem
  have hz_gt : 1 < z := by
    refine lt_of_le_of_ne hz_mem.1 fun h1 ↦ ?_
    rw [← h1, chiSqPsi_one] at hψz
    exact hc.2.ne hψz.symm
  refine ⟨z, ⟨hz_gt, hψz⟩, fun w ⟨hw_gt, hψw⟩ ↦ ?_⟩
  exact strictAntiOn_chiSqPsi.injOn hw_gt.le hz_gt.le (hψw.trans hψz.symm)

/-- For every integer `M ≥ 1` and `p ∈ (0, 1)`, there exists a unique `z ∈ (1, ∞)` satisfying
`z * exp (1 - z) = p ^ (2 / M)`. -/
theorem existsUnique_chiSqZBar {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    ∃! z : ℝ, z ∈ Set.Ioi (1 : ℝ) ∧ chiSqPsi z = p ^ (2 / (M : ℝ)) := by
  have hexp_pos : 0 < 2 / (M : ℝ) := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hc : p ^ (2 / (M : ℝ)) ∈ Set.Ioo 0 1 :=
    ⟨Real.rpow_pos_of_pos hp.1 _, Real.rpow_lt_one hp.1.le hp.2 hexp_pos⟩
  exact existsUnique_chiSqPsi_eq hc

/-- The upper quantile-ratio root `\bar{z}_{M,p} ∈ (1, ∞)`: the unique root in `(1, ∞)` of
`z * exp (1 - z) = p ^ (2 / M)` when `1 ≤ M` and `p ∈ (0, 1)`, and `1` outside that parameter
domain. -/
def chiSqZBar (M : ℕ) (p : ℝ) : ℝ :=
  if h : 1 ≤ M ∧ p ∈ Set.Ioo 0 1 then (existsUnique_chiSqZBar h.1 h.2).choose else 1

/-- Defining characterization of `chiSqZBar`: for `1 ≤ M` and `p ∈ (0, 1)`, `1 < chiSqZBar M p`
and `chiSqPsi (chiSqZBar M p) = p ^ (2 / M)`. -/
theorem chiSqZBar_spec {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    1 < chiSqZBar M p ∧ chiSqPsi (chiSqZBar M p) = p ^ (2 / (M : ℝ)) := by
  have h : 1 ≤ M ∧ p ∈ Set.Ioo 0 1 := ⟨hM, hp⟩
  rw [chiSqZBar, dite_eq_left h]
  exact (existsUnique_chiSqZBar hM hp).choose_spec.1

/-- `chiSqZBar M p` strictly exceeds `1` whenever `1 ≤ M` and `p ∈ (0, 1)`. -/
theorem one_lt_chiSqZBar {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    1 < chiSqZBar M p :=
  (chiSqZBar_spec hM hp).1

/-- Defining equation `chiSqPsi (chiSqZBar M p) = p ^ (2 / M)` for `1 ≤ M` and `p ∈ (0, 1)`. -/
@[simp, grind =]
theorem chiSqPsi_chiSqZBar {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    chiSqPsi (chiSqZBar M p) = p ^ (2 / (M : ℝ)) :=
  (chiSqZBar_spec hM hp).2

/-- Uniqueness characterization of `chiSqZBar M p` for `1 ≤ M` and `p ∈ (0, 1)`. -/
theorem chiSqZBar_eq_iff {M : ℕ} {p z : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    chiSqZBar M p = z ↔ 1 < z ∧ chiSqPsi z = p ^ (2 / (M : ℝ)) := by
  constructor
  · rintro rfl
    exact chiSqZBar_spec hM hp
  · intro hz
    exact ((existsUnique_chiSqZBar hM hp).unique (chiSqZBar_spec hM hp) hz)

/-- Totalization boundary value of `chiSqZBar` at `M = 0`. -/
@[simp, grind =]
theorem chiSqZBar_zero (p : ℝ) : chiSqZBar 0 p = 1 := by
  simp [chiSqZBar]

/-- The `(1 - p)`-quantile `Z_{M,p}` of `\chi^2(M)`. -/
def chiSqQuantile (M : ℕ) (p : ℝ) : ℝ :=
  (TauCeti.Probability.chiSquaredMeasure (M : ℝ)).quantile (1 - p)

/-- Defining formula for `chiSqQuantile`. -/
theorem chiSqQuantile_def (M : ℕ) (p : ℝ) :
    chiSqQuantile M p = (TauCeti.Probability.chiSquaredMeasure (M : ℝ)).quantile (1 - p) := by rfl

/-- **Normalized chi-squared quantile upper bound.** For every `M ≥ 1` and `p ∈ (0, 1)`, the
normalized `(1 - p)`-quantile `Z_{M,p} / M` of `\chi^2(M)` is bounded above by `\bar{z}_{M,p}`. -/
theorem chiSqQuantile_div_le_chiSqZBar {M : ℕ} {p : ℝ} (hM : 1 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    chiSqQuantile M p / (M : ℝ) ≤ chiSqZBar M p := by
  set z : ℝ := chiSqQuantile M p / (M : ℝ)
  rcases le_or_gt z 1 with hz | hz
  · exact hz.trans (one_lt_chiSqZBar hM hp).le
  · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hz_pos : 0 < z := zero_lt_one.trans hz
    let μ : Measure ℝ := TauCeti.Probability.chiSquaredMeasure (M : ℝ)
    let _ : IsProbabilityMeasure μ :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hM_pos.le
    let _ : NullSingletonClass μ :=
      TauCeti.Probability.nullSingletonClass_chiSquaredMeasure hM_pos
    have hzM_eq : z * (M : ℝ) = μ.quantile (1 - p) := by
      dsimp [z, chiSqQuantile, μ]
      exact div_mul_cancel₀ _ hM_ne
    have hzM_pos : 0 < z * (M : ℝ) := mul_pos hz_pos hM_pos
    -- Tail probability at the `(1 - p)`-quantile of the atomless law `\chi^2(M)` is exactly `p`.
    have htail : μ.real (Set.Ici (z * (M : ℝ))) = p := by
      rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := μ)),
        Measure.measureReal_Ioi_eq_one_sub_cdf, hzM_eq,
        Measure.cdf_quantile_of_noAtoms μ (by linarith [hp.2]) (by linarith [hp.1])]
      ring
    -- Apply exponential Markov inequality at the optimal rate `t = (z - 1) / (2 * z) ∈ (0, 1 / 2)`.
    let t : ℝ := (z - 1) / (2 * z)
    have ht_pos : 0 < t := div_pos (sub_pos.mpr hz) (by positivity)
    have ht_lt_half : t < 2⁻¹ := by
      dsimp [t]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * z)]
      linarith
    let X : ℝ → ℝ := fun x ↦ max x 0
    have hX_ae : X =ᵐ[μ] id :=
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure (M : ℝ)).mono fun x hx ↦ max_eq_left hx
    have hset_X : {x : ℝ | z * (M : ℝ) ≤ X x} = Set.Ici (z * (M : ℝ)) := by
      ext x
      simp only [X, Set.mem_ofPred_eq, Set.mem_Ici, le_max_iff]
      exact ⟨fun h ↦ h.elim id fun hle ↦ (hzM_pos.not_ge hle).elim, Or.inl⟩
    let φ : ℝ → ℝ := fun x ↦ Real.exp (t * x)
    have hφ_mono : StrictMonoOn φ (Set.Ici 0) :=
      fun _ _ _ _ hxy ↦ Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hxy ht_pos)
    have hφ_exp_ae : (fun x ↦ Real.exp (t * x)) =ᵐ[μ] fun x ↦ φ (X x) :=
      hX_ae.symm.mono fun x (hx : x = X x) ↦ congrArg φ hx
    have hφ_int_id : Integrable (fun x : ℝ ↦ Real.exp (t * x)) μ := by
      have hmem : t ∈ integrableExpSet id μ := by
        rw [TauCeti.Probability.integrableExpSet_id_chiSquaredMeasure hM_pos]
        exact Set.mem_Iio.mpr (by linarith)
      simpa only [integrableExpSet, Set.mem_ofPred_eq, id_eq] using hmem
    have hφ_int : Integrable (fun x ↦ φ (X x)) μ := hφ_int_id.congr hφ_exp_ae
    have hmarkov := markov_ineq_comp_strictMonoOn (P := μ) (X := X) (φ := φ)
      (fun x ↦ le_max_right x 0) hzM_pos hφ_mono (fun _ _ ↦ (Real.exp_pos _).le)
      (Real.exp_pos _) hφ_int
    have hexpect : μ[fun x ↦ φ (X x)] = (1 - 2 * t) ^ (-((M : ℝ) / 2)) := by
      rw [← integral_congr_ae hφ_exp_ae]
      exact TauCeti.Probability.mgf_id_chiSquaredMeasure hM_pos.le ht_lt_half
    have hp_le_ratio : p ≤ (1 - 2 * t) ^ (-((M : ℝ) / 2)) / Real.exp (t * (z * (M : ℝ))) := by
      have h1 := hmarkov.1.trans_le hmarkov.2
      rwa [hset_X, htail, hexpect] at h1
    -- Identify the Chernoff ratio `(1 - 2 * t) ^ (-M / 2) / exp (t * z * M)` with `ψ(z) ^ (M / 2)`.
    have h1m2t : 1 - 2 * t = z⁻¹ := by
      dsimp [t]
      field_simp [hz_pos.ne']
      ring
    have hrpow_inv : (z⁻¹) ^ (-((M : ℝ) / 2)) = z ^ ((M : ℝ) / 2) := by
      rw [Real.inv_rpow hz_pos.le, Real.rpow_neg hz_pos.le, inv_inv]
    have htzM : -(t * (z * (M : ℝ))) = (1 - z) * ((M : ℝ) / 2) := by
      dsimp [t]
      field_simp [hz_pos.ne']
      ring
    have hratio_eq :
        (1 - 2 * t) ^ (-((M : ℝ) / 2)) / Real.exp (t * (z * (M : ℝ))) =
          (chiSqPsi z) ^ ((M : ℝ) / 2) := by
      rw [h1m2t, hrpow_inv, div_eq_mul_inv, ← Real.exp_neg, htzM, Real.exp_mul,
        ← Real.mul_rpow hz_pos.le (Real.exp_pos _).le]
      rfl
    have hp_le_psi : p ≤ (chiSqPsi z) ^ ((M : ℝ) / 2) := hp_le_ratio.trans_eq hratio_eq
    have hexp_pos : 0 < 2 / (M : ℝ) := by positivity
    have hpsi_le : chiSqPsi (chiSqZBar M p) ≤ chiSqPsi z := by
      rw [chiSqPsi_chiSqZBar hM hp]
      calc
        p ^ (2 / (M : ℝ)) ≤ ((chiSqPsi z) ^ ((M : ℝ) / 2)) ^ (2 / (M : ℝ)) :=
          Real.rpow_le_rpow hp.1.le hp_le_psi hexp_pos.le
        _ = (chiSqPsi z) ^ (((M : ℝ) / 2) * (2 / (M : ℝ))) :=
          (Real.rpow_mul (chiSqPsi_pos hz_pos).le _ _).symm
        _ = chiSqPsi z := by
          have hmul : ((M : ℝ) / 2) * (2 / (M : ℝ)) = 1 := by field_simp [hM_ne]
          rw [hmul, Real.rpow_one]
    exact (strictAntiOn_chiSqPsi.le_iff_ge (one_lt_chiSqZBar hM hp).le hz.le).mp hpsi_le

/-- Specialization of `chiSqQuantile_div_le_chiSqZBar` to the regime `2 ≤ M` and `0 < p < 0.37`. -/
theorem chiSqQuantile_div_le_chiSqZBar_of_lt_37 {M : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp0 : 0 < p)
    (hp1 : p < 0.37) :
    chiSqQuantile M p / (M : ℝ) ≤ chiSqZBar M p :=
  chiSqQuantile_div_le_chiSqZBar (by omega) ⟨hp0, by linarith⟩

/-- Strict monotonicity of `chiSqZBar M p` in the degree parameter: if `1 ≤ M₁ < M₂` and
`p ∈ (0, 1)`, then `chiSqZBar M₂ p < chiSqZBar M₁ p`. -/
theorem chiSqZBar_lt_of_lt {M₁ M₂ : ℕ} {p : ℝ} (hM₁ : 1 ≤ M₁) (hlt : M₁ < M₂)
    (hp : p ∈ Set.Ioo 0 1) :
    chiSqZBar M₂ p < chiSqZBar M₁ p := by
  have hM₂ : 1 ≤ M₂ := by omega
  have hM₁_pos : (0 : ℝ) < (M₁ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp_lt : 2 / (M₂ : ℝ) < 2 / (M₁ : ℝ) :=
    div_lt_div_of_pos_left two_pos hM₁_pos (Nat.cast_lt.mpr hlt)
  have hpsi_lt : chiSqPsi (chiSqZBar M₁ p) < chiSqPsi (chiSqZBar M₂ p) := by
    rw [chiSqPsi_chiSqZBar hM₁ hp, chiSqPsi_chiSqZBar hM₂ hp]
    exact Real.rpow_lt_rpow_of_exponent_gt hp.1 hp.2 hexp_lt
  exact (strictAntiOn_chiSqPsi.lt_iff_gt (one_lt_chiSqZBar hM₁ hp).le
    (one_lt_chiSqZBar hM₂ hp).le).mp hpsi_lt

/-- Stepwise strict decrease `\bar{z}_{M,p} < \bar{z}_{M-1,p}` for `2 ≤ M` and `p ∈ (0, 1)`. -/
theorem chiSqZBar_strictAnti {M : ℕ} {p : ℝ} (hM : 2 ≤ M) (hp : p ∈ Set.Ioo 0 1) :
    chiSqZBar M p < chiSqZBar (M - 1) p :=
  chiSqZBar_lt_of_lt (by omega) (by omega) hp

/-- Weak antitone property of `chiSqZBar M p` in `M` for `1 ≤ M₁ ≤ M₂` and `p ∈ (0, 1)`. -/
theorem chiSqZBar_le_of_le {M₁ M₂ : ℕ} {p : ℝ} (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂)
    (hp : p ∈ Set.Ioo 0 1) :
    chiSqZBar M₂ p ≤ chiSqZBar M₁ p := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (chiSqZBar_lt_of_lt hM₁ hlt hp).le

/-- Asymptotic convergence `\lim_{M → ∞} \bar{z}_{M,p} = 1` for every `p ∈ (0, 1)`. -/
theorem tendsto_chiSqZBar_atTop {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    Tendsto (fun M : ℕ ↦ chiSqZBar M p) atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with M hM
    exact ha.trans (one_lt_chiSqZBar hM hp)
  · have hpsi_b : chiSqPsi b < 1 := by
      rw [← chiSqPsi_one]
      exact strictAntiOn_chiSqPsi le_rfl hb.le hb
    have hexp_tendsto : Tendsto (fun M : ℕ ↦ (2 : ℝ) / (M : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow_tendsto : Tendsto (fun M : ℕ ↦ p ^ (2 / (M : ℝ))) atTop (𝓝 1) := by
      have h0 := (Real.continuousAt_const_rpow hp.1.ne').tendsto.comp hexp_tendsto
      rwa [Real.rpow_zero] at h0
    filter_upwards [eventually_ge_atTop 1,
      hrpow_tendsto.eventually (eventually_gt_nhds hpsi_b)] with M hM hgt
    rw [← chiSqPsi_chiSqZBar hM hp] at hgt
    exact (strictAntiOn_chiSqPsi.lt_iff_gt hb.le (one_lt_chiSqZBar hM hp).le).mp hgt

/-! ### Group noise sample means and chi-squared tail bound -/

/-- Index bound `i * N + r < M * N` for group `i : Fin M` and intra-group sample `r : Fin N`. -/
theorem blockIdx_lt {M N : ℕ} (i : Fin M) (r : Fin N) : i.val * N + r.val < M * N :=
  calc
    i.val * N + r.val < i.val * N + N := Nat.add_lt_add_left r.isLt _
    _ = (i.val + 1) * N := (Nat.succ_mul i.val N).symm
    _ ≤ M * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt i.isLt)

private def blockSigmaEquiv (M N : ℕ) : ((_ : Fin M) × Fin N) ≃ Fin (M * N) where
  toFun p := ⟨p.1.val * N + p.2.val, blockIdx_lt p.1 p.2⟩
  invFun k :=
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact k.elim0
    ⟨⟨k.val / N, (Nat.div_lt_iff_lt_mul hN).mpr k.isLt⟩,
     ⟨k.val % N, Nat.mod_lt k.val hN⟩⟩
  left_inv := fun ⟨i, r⟩ ↦ by
    have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact r.elim0
    refine Sigma.ext ?_ (heq_of_eq ?_)
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
    · apply Fin.ext
      dsimp
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  right_inv k := by
    apply Fin.ext
    dsimp
    simpa [Nat.mul_comm] using Nat.div_add_mod k.val N

private theorem map_block_means_eq_pi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N), HasLaw (η idx) μ₀ P) :
    P.map (fun ω (i : Fin M) ↦
        (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) =
      Measure.pi (fun _ : Fin M ↦
        (Measure.pi fun _ : Fin N ↦ μ₀).map
          (fun z : Fin N → ℝ ↦ (∑ r : Fin N, z r) / (N : ℝ))) := by
  have hjoint : P.map (fun ω idx ↦ η idx ω) = Measure.pi (fun _ : Fin (M * N) ↦ μ₀) := by
    rw [hindep.map_fun_eq_pi_map (fun idx ↦ (hlaw idx).aemeasurable)]
    exact congrArg Measure.pi (funext fun idx ↦ (hlaw idx).map_eq)
  let eSigma := (MeasurableEquiv.piCongrLeft (fun _ : Fin (M * N) ↦ ℝ) (blockSigmaEquiv M N)).symm
  have hmpSigma : MeasurePreserving eSigma (Measure.pi fun _ : Fin (M * N) ↦ μ₀)
      (Measure.pi fun _ : (_ : Fin M) × Fin N ↦ μ₀) :=
    MeasurePreserving.symm _
      (measurePreserving_piCongrLeft (fun _ : Fin (M * N) ↦ μ₀) (blockSigmaEquiv M N))
  let eCurry := MeasurableEquiv.piCurry (fun (_ : Fin M) (_ : Fin N) ↦ ℝ)
  have hmpCurry : MeasurePreserving eCurry (Measure.pi fun _ : (_ : Fin M) × Fin N ↦ μ₀)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ μ₀) :=
    TauCeti.measurePreserving_piCurry (fun (_ : Fin M) (_ : Fin N) ↦ μ₀)
  let avg : (Fin N → ℝ) → ℝ := fun z ↦ (∑ r : Fin N, z r) / (N : ℝ)
  have havg_meas : Measurable avg := by unfold avg; fun_prop
  let ν : Measure ℝ := (Measure.pi fun _ : Fin N ↦ μ₀).map avg
  let _ : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply havg_meas .univ]; simp⟩
  have hmpAvg : MeasurePreserving (fun (u : Fin M → Fin N → ℝ) (i : Fin M) ↦ avg (u i))
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ μ₀) (Measure.pi fun _ : Fin M ↦ ν) :=
    measurePreserving_pi _ _ fun _ ↦ ⟨havg_meas, rfl⟩
  have hmpTotal : MeasurePreserving
      ((fun (u : Fin M → Fin N → ℝ) (i : Fin M) ↦ avg (u i)) ∘ eCurry ∘ eSigma)
      (Measure.pi fun _ : Fin (M * N) ↦ μ₀) (Measure.pi fun _ : Fin M ↦ ν) :=
    hmpAvg.comp (hmpCurry.comp hmpSigma)
  have hae_η : AEMeasurable (fun ω idx ↦ η idx ω) P :=
    AEMeasurable.of_eval fun idx ↦ (hlaw idx).aemeasurable
  have hcomp_eq : (fun ω (i : Fin M) ↦
      (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) =
        ((fun (u : Fin M → Fin N → ℝ) (i : Fin M) ↦ avg (u i)) ∘ eCurry ∘ eSigma) ∘
          (fun ω idx ↦ η idx ω) := by
    funext ω i
    have heq : ∀ r : Fin N,
        (eSigma (fun idx ↦ η idx ω)) ⟨i, r⟩ = η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω :=
      fun r ↦ Equiv.piCongrLeft_symm_apply (fun _ : Fin (M * N) ↦ ℝ)
        (blockSigmaEquiv M N) (fun idx ↦ η idx ω) ⟨i, r⟩
    change (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ) =
      (∑ r : Fin N, (eSigma (fun idx ↦ η idx ω)) ⟨i, r⟩) / (N : ℝ)
    simp_rw [heq]
  rw [hcomp_eq, ← AEMeasurable.map_map_of_aemeasurable hmpTotal.measurable.aemeasurable hae_η,
    hjoint, hmpTotal.map_eq]

private theorem map_pi_gaussianReal_mean {N : ℕ} (hN : 1 ≤ N) (σ : ℝ) :
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))).map
        (fun z : Fin N → ℝ ↦ (∑ r : Fin N, z r) / (N : ℝ)) =
      gaussianReal 0
        (NNReal.mk (σ ^ 2 / (N : ℝ)) (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg N))) := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let Q : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ gaussianReal 0 v
  let Y : Fin N → (Fin N → ℝ) → ℝ := fun r z ↦ z r
  have hindepY : iIndepFun Y Q := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlawY : ∀ r : Fin N, HasLaw (Y r) (gaussianReal 0 v) Q :=
    fun r ↦ ⟨(measurable_pi_apply r).aemeasurable, (measurePreserving_eval _ r).map_eq⟩
  have hsum_finset : ∀ s : Finset (Fin N),
      HasLaw (∑ r ∈ s, Y r) (gaussianReal 0 (s.card • v)) Q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty, Finset.card_empty, zero_smul, gaussianReal_zero_var]
        exact hasLaw_dirac_of_ae_eq (Eventually.of_forall fun _ ↦ rfl)
    | @insert r s hr ih =>
        have hind := (hindepY.indepFun_finsetSum_of_notMem₀
          (fun j ↦ (hlawY j).aemeasurable) hr).symm
        have hmap := gaussianReal_add_gaussianReal_of_indepFun hind (hlawY r) ih
        have hcard : v + s.card • v = (insert r s).card • v := by
          rw [Finset.card_insert_of_notMem hr, add_nsmul, one_nsmul, add_comm]
        rw [zero_add, hcard] at hmap
        simpa only [Finset.sum_insert hr] using
          (⟨(hlawY r).aemeasurable.add ih.aemeasurable, hmap⟩ :
            HasLaw (Y r + ∑ j ∈ s, Y j) (gaussianReal 0 ((insert r s).card • v)) Q)
  have hsum_univ : Q.map (fun z : Fin N → ℝ ↦ ∑ r : Fin N, z r) = gaussianReal 0 (N • v) := by
    have h := (hsum_finset Finset.univ).map_eq
    have hfun : (∑ r ∈ (Finset.univ : Finset (Fin N)), Y r) = fun z ↦ ∑ r : Fin N, z r :=
      funext fun z ↦ by simp [Y]
    simpa only [hfun, Finset.card_univ, Fintype.card_fin] using h
  have hdiv_eq : (fun z : Fin N → ℝ ↦ (∑ r : Fin N, z r) / (N : ℝ)) =
      ((N : ℝ)⁻¹ * ·) ∘ (fun z : Fin N → ℝ ↦ ∑ r : Fin N, z r) :=
    funext fun z ↦ by simp [div_eq_inv_mul]
  rw [hdiv_eq, ← Measure.map_map (by fun_prop) (by fun_prop), hsum_univ, gaussianReal_map_const_mul,
    mul_zero]
  congr 1
  apply NNReal.coe_injective
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [NNReal.coe_mul, NNReal.coe_mk, nsmul_eq_mul, NNReal.coe_natCast, v]
  field_simp [hN0]

/-- Each group noise sample mean `(∑ r : Fin N, η_{iN + r}) / N` of an independent `N(0, σ ^ 2)`
family has Gaussian law `N(0, σ ^ 2 / N)`. -/
theorem hasLaw_groupNoiseMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M N : ℕ} (hN : 1 ≤ N) {σ : ℝ}
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N),
      HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) (i : Fin M) :
    HasLaw (fun ω ↦ (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ))
      (gaussianReal 0
        (NNReal.mk (σ ^ 2 / (N : ℝ)) (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg N)))) P := by
  have hpi := (map_block_means_eq_pi hindep hlaw).trans
    (congrArg Measure.pi (funext fun _ ↦ map_pi_gaussianReal_mean hN σ))
  have hae : AEMeasurable
      (fun ω (j : Fin M) ↦ (∑ r : Fin N, η ⟨j.val * N + r.val, blockIdx_lt j r⟩ ω) / (N : ℝ)) P :=
    AEMeasurable.of_eval fun j ↦
      (Finset.aemeasurable_fun_sum _ fun r _ ↦ (hlaw _).aemeasurable).div_const _
  refine ⟨(measurable_pi_apply i).aemeasurable.comp_aemeasurable hae, ?_⟩
  have heval := (measurePreserving_eval (fun _ : Fin M ↦ gaussianReal 0
    (NNReal.mk (σ ^ 2 / (N : ℝ)) (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg N)))) i).map_eq
  rwa [← hpi, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hae]
    at heval

/-- The `M` group noise sample means `i ↦ (∑ r : Fin N, η_{iN + r}) / N` are mutually
independent. -/
theorem iIndepFun_groupNoiseMean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} {σ : ℝ}
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N),
      HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    iIndepFun (fun (i : Fin M) ω ↦
      (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) P := by
  let v : ℝ≥0 := NNReal.mk (σ ^ 2) (sq_nonneg σ)
  let ηBar : Fin M → Ω → ℝ :=
    fun i ω ↦ (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)
  have hae_i : ∀ i : Fin M, AEMeasurable (ηBar i) P :=
    fun i ↦ (Finset.aemeasurable_fun_sum _ fun r _ ↦ (hlaw _).aemeasurable).div_const _
  have hpi := map_block_means_eq_pi hindep hlaw
  refine (iIndepFun_iff_map_fun_eq_pi_map hae_i).mpr (hpi.trans (congrArg Measure.pi <| funext
    fun i ↦ ?_))
  let avg : (Fin N → ℝ) → ℝ := fun z ↦ (∑ r : Fin N, z r) / (N : ℝ)
  have havg_meas : Measurable avg := by unfold avg; fun_prop
  let ν : Measure ℝ := (Measure.pi fun _ : Fin N ↦ gaussianReal 0 v).map avg
  let _ : IsProbabilityMeasure ν := ⟨by rw [Measure.map_apply havg_meas .univ]; simp⟩
  have heval := (measurePreserving_eval (fun _ : Fin M ↦ ν) i).map_eq
  rw [← hpi, AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    (AEMeasurable.of_eval hae_i)] at heval
  exact heval.symm

/-- The scaled mean-square group noise `(M * N / σ ^ 2) * ((∑ i : Fin M, η̄_i ^ 2) / M)` has exact
chi-squared law `\chi^2(M)` (`chiSquaredMeasure M`). -/
theorem hasLaw_scaled_groupNoiseSq_chiSquared {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N),
      HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    HasLaw (fun ω ↦ ((M * N : ℝ) / σ ^ 2) *
      ((∑ i : Fin M,
        ((∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) ^ 2) / (M : ℝ)))
      (TauCeti.Probability.chiSquaredMeasure (M : ℝ)) P := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hσ0 : σ ≠ 0 := hσ.ne'
  let c : ℝ := √(N : ℝ) / σ
  let ηBar : Fin M → Ω → ℝ :=
    fun i ω ↦ (∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)
  let Z : Fin M → Ω → ℝ := fun i ω ↦ c * ηBar i ω
  have hindepZ : iIndepFun Z P :=
    (iIndepFun_groupNoiseMean hindep hlaw).comp (fun _ x ↦ c * x) (fun _ ↦ by fun_prop)
  have hlawZ : ∀ i : Fin M, HasLaw (Z i) (gaussianReal 0 1) P := by
    intro i
    have hmean := hasLaw_groupNoiseMean hN hindep hlaw i
    have hscaled := gaussianReal_const_mul hmean c
    rw [mul_zero] at hscaled
    have hvar_one : NNReal.mk (c ^ 2) (sq_nonneg c) *
        NNReal.mk (σ ^ 2 / (N : ℝ)) (div_nonneg (sq_nonneg σ) (Nat.cast_nonneg N)) = 1 := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, c]
      rw [div_pow, Real.sq_sqrt hN_pos.le]
      field_simp [hN0, hσ0]
    rwa [hvar_one] at hscaled
  have hchi := hasLaw_sum_sq_stdGaussian hindepZ hlawZ
  have hfun : (fun ω ↦ ∑ i : Fin M, (Z i ω) ^ 2) =
      fun ω ↦ ((M * N : ℝ) / σ ^ 2) * ((∑ i : Fin M, (ηBar i ω) ^ 2) / (M : ℝ)) := by
    funext ω
    simp only [Z, c, mul_pow, div_pow, Real.sq_sqrt hN_pos.le, ← Finset.mul_sum]
    field_simp [hM0, hσ0]
  rwa [hfun] at hchi

/-- **Group noise confidence upper bound.** For `1 ≤ M`, `1 ≤ N`, `0 < σ`, and `p ∈ (0, 1)`, the
mean-square group noise `(∑ i : Fin M, η̄_i ^ 2) / M` is bounded above by
`chiSqZBar M p * σ ^ 2 / N` with probability at least `1 - p`. -/
theorem prob_groupNoiseSq_le_chiSqZBar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N),
      HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    1 - p ≤ P.real {ω |
      (∑ i : Fin M,
        ((∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) ^ 2) / (M : ℝ) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)} := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ
  let S : Ω → ℝ := fun ω ↦
    (∑ i : Fin M,
      ((∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) ^ 2) / (M : ℝ)
  let W : Ω → ℝ := fun ω ↦ ((M * N : ℝ) / σ ^ 2) * S ω
  have hW_law : HasLaw W (TauCeti.Probability.chiSquaredMeasure (M : ℝ)) P :=
    hasLaw_scaled_groupNoiseSq_chiSquared hM hN hσ hindep hlaw
  have hevent : {ω | S ω ≤ chiSqZBar M p * σ ^ 2 / (N : ℝ)} =
      W ⁻¹' Set.Iic (chiSqZBar M p * (M : ℝ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iic, W]
    have hscale_pos : 0 < (M * N : ℝ) / σ ^ 2 := by positivity
    constructor
    · intro hle
      have hmul := mul_le_mul_of_nonneg_left hle hscale_pos.le
      refine hmul.trans_eq ?_
      field_simp [hN_pos.ne', hσ2_pos.ne']
    · intro hle
      have hdiv := div_le_div_of_nonneg_right hle hscale_pos.le
      convert hdiv using 1
      · field_simp [hM_pos.ne', hN_pos.ne', hσ2_pos.ne']
      · field_simp [hM_pos.ne', hN_pos.ne', hσ2_pos.ne']
  let _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure (M : ℝ)) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hM_pos.le
  change 1 - p ≤ P.real {ω | S ω ≤ chiSqZBar M p * σ ^ 2 / (N : ℝ)}
  rw [hevent, ← map_measureReal_apply_of_aemeasurable hW_law.aemeasurable measurableSet_Iic,
    hW_law.map_eq, ← cdf_eq_real,
    ← Measure.quantile_le_iff _ (by linarith [hp.2]) (by linarith [hp.1]),
    ← chiSqQuantile_def, ← div_le_iff₀ hM_pos]
  exact chiSqQuantile_div_le_chiSqZBar hM hp

/-- Specialization of `prob_groupNoiseSq_le_chiSqZBar` to `2 ≤ M` and `0 < p < 0.37`. -/
theorem prob_groupNoiseSq_le_chiSqZBar_of_lt_37 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 0.37)
    {η : Fin (M * N) → Ω → ℝ} (hindep : iIndepFun η P)
    (hlaw : ∀ idx : Fin (M * N),
      HasLaw (η idx) (gaussianReal 0 (NNReal.mk (σ ^ 2) (sq_nonneg σ))) P) :
    1 - p ≤ P.real {ω |
      (∑ i : Fin M,
        ((∑ r : Fin N, η ⟨i.val * N + r.val, blockIdx_lt i r⟩ ω) / (N : ℝ)) ^ 2) / (M : ℝ) ≤
      chiSqZBar M p * σ ^ 2 / (N : ℝ)} :=
  prob_groupNoiseSq_le_chiSqZBar (by omega) hN hσ ⟨hp0, by linarith⟩ hindep hlaw

end Papers.arxiv_2102_09128
