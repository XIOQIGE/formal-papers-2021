module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Yukalov, "A Resolution of St.
   Petersburg Paradox", arXiv:2111.14635, https://arxiv.org/abs/2111.14635. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
public import TauCeti.InformationTheory.KullbackLeibler.Finite
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Choice and Kullback–Leibler Minimization

Formalizes Section 5 of V. I. Yukalov, *"A Resolution of St. Petersburg Paradox"*,
`arXiv:2111.14635` (`J. Math. Econ. 97 (2021) 102537`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `StochasticPreferred`, `StochasticIndifferent`, `StochasticOptimal`: preference, indifference,
  and optimality on `ι`.
* `klInformationFunctional`, `finiteTiltedProb`, `finiteTiltedPMF`, `finiteTiltedMeasure`: KL
  Lagrangian and Boltzmann–Gibbs posterior as weights, `PMF`, and tilted `Measure`.
* `toReal_klDiv_eq_klInformationFunctional`, `klInformationFunctional_finiteTiltedProb_le`,
  `klInformationFunctional_finiteTiltedProb_lt`, `klDiv_finiteTiltedMeasure_le`: bridge to `klDiv`,
  strict variational optimality, stationarity, and positive second variation.
* `lucePrior`, `infiniteTiltedProb`, `infiniteTiltedPMF`, `canonicalAttribute`: Luce priors,
  canonical attributes, and infinite-state Gibbs posteriors.
* `tendsto_finiteTiltedProb_atTop_of_eq_sup'`, `tendsto_finiteTiltedProb_atTop_one_of_unique_max`:
  strong-belief and strong-disbelief limits.
* `not_summable_def4_nonneg_of_not_bddAbove`, `beta_lt_zero_of_normalized_def4_of_not_bddAbove`,
  `not_summable_def4_nonneg_of_nonneg`, `beta_lt_zero_of_normalized_def4`,
  `tendsto_finiteTilted_mean_atTop_of_nonneg`: necessity of `β < 0` when `U` is unbounded above.
* `stPetersburg_last_prob_zero`, `tendsto_stPetersburg_last_prob_of_pos`,
  `not_summable_def4_neg_of_beta_neg`, `beta_nonneg_of_normalized_def4_neg`,
  `not_summable_def4_neg_mean_at_zero`, `beta_pos_of_normalized_def4_neg_and_mean`,
  `beta_pos_of_infiniteTiltedProb_def4_neg`, `stPetersburg_neg_counterexample_mean_tendsto_atBot`:
  errata counterexamples and strict `β > 0` necessity for negative utilities.

## Source correspondence

* Defs. 1–3, Eqs. (9)–(11): `StochasticPreferred`, `StochasticIndifferent`, `StochasticOptimal`,
  `stochasticOptimal_iff_eq_ciSup`.
* Eqs. (12)–(15), Thm. 2 (Eq. (15) writes `i = 1`, `\infty` for `n = 1`, `N`):
  `klInformationFunctional`, `finiteTiltedProb`, `finiteTiltedPMF`, `finiteTiltedMeasure`,
  `toReal_klDiv_eq_klInformationFunctional`, `klInformationFunctional_finiteTiltedProb_le`,
  `klInformationFunctional_finiteTiltedProb_lt`, `klDiv_finiteTiltedMeasure_le`,
  `hasDerivAt_klInformationFunctional_finiteTiltedProb`, `second_variation_finiteTiltedProb_pos`.
* Eqs. (16)–(20), Def. 4: `lucePrior`, `infiniteTiltedProb`, `canonicalAttribute`, `def4_nonneg`,
  `def4_neg`, `tsum_infiniteTiltedProb`, `infiniteTiltedProb_zero`; Eqs. (21)–(22):
  `tendsto_finiteTiltedProb_atTop_of_eq_sup'`, `tendsto_finiteTiltedProb_atTop_one_of_unique_max`,
  `tendsto_finiteTiltedProb_atTop_zero_of_lt_sup'`, and `atBot` counterparts; Thm. 3:
  `not_summable_tilted_weight_of_not_bddAbove`, `not_summable_def4_nonneg_of_not_bddAbove`,
  `beta_lt_zero_of_normalized_tilted_of_not_bddAbove`,
  `beta_lt_zero_of_normalized_def4_of_not_bddAbove`,
  `not_summable_tilted_weight_of_nonneg`, `not_summable_def4_nonneg_of_nonneg`,
  `beta_lt_zero_of_normalized_tilted`, `beta_lt_zero_of_normalized_def4`,
  `tendsto_finiteTilted_mean_atTop_of_nonneg`.

## Formalization Notes

* Proof of Thm. 3, Eq. (23): Claims `p(L_max) = 1` for `β ≥ 0` as `U_max → ∞`. On `U_n = n + 1`,
  partition sum diverges (`not_summable_stPetersburg_den_of_nonneg`); truncations give
  `p_N(L_N) = 2 / (N + 2) → 0` (`β = 0`, `stPetersburg_last_prob_zero`) and
  `p_N(L_N) ≤ (1 + exp (-β) / 2)⁻¹ < 1`, limit `1 - exp (-β) < 1` (`β > 0`,
  `stPetersburg_last_prob_lt_one`, `tendsto_stPetersburg_last_prob_of_pos`).
* Remark after Thm. 3: Claims `β ≥ 0` suffices when `min U_n → -∞`. For `U_n < 0`, Eq. (20)
  already forces `β ≥ 0` from normalizability alone (`not_summable_def4_neg_of_beta_neg`,
  `beta_nonneg_of_normalized_def4_neg`), while at `β = 0` Eq. (20) cannot make both partition sum
  and mean converge (`not_summable_def4_neg_mean_at_zero`); `U_n = -(n + 1)^2` gives a `PMF ℕ`
  (`stPetersburgNegCounterexamplePMF`) with partial means `→ -∞`
  (`stPetersburg_neg_counterexample_mean_tendsto_atBot`). Together, normalizability and finite
  global mean force strict `0 < β` (`beta_pos_of_normalized_def4_neg_and_mean`,
  `beta_pos_of_infiniteTiltedProb_def4_neg`), witnessed non-vacuously by `U_n = -(n + 1)` at
  `β = 1` (`beta_pos_def4_neg_nonvacuous_witness`).
-/

public section

open Filter Finset InformationTheory MeasureTheory Real
open scoped ENNReal Topology

namespace Papers.arxiv_2111_14635

section StochasticPreferences

variable {ι : Type*}

/-- Lottery `i` is stochastically preferred to `j` under weights `p` iff `p j < p i`. -/
def StochasticPreferred (p : ι → ℝ) (i j : ι) : Prop := p j < p i

/-- Lotteries `i` and `j` are stochastically indifferent under weights `p` iff `p i = p j`. -/
def StochasticIndifferent (p : ι → ℝ) (i j : ι) : Prop := p i = p j

/-- Lottery `i` is stochastically optimal under weights `p` iff `p j ≤ p i` for all `j`. -/
def StochasticOptimal (p : ι → ℝ) (i : ι) : Prop := ∀ j, p j ≤ p i

theorem stochasticPreferred_def (p : ι → ℝ) (i j : ι) :
    StochasticPreferred p i j ↔ p j < p i := by rfl
theorem stochasticIndifferent_def (p : ι → ℝ) (i j : ι) :
    StochasticIndifferent p i j ↔ p i = p j := by rfl
theorem stochasticOptimal_def (p : ι → ℝ) (i : ι) :
    StochasticOptimal p i ↔ ∀ j, p j ≤ p i := by rfl
theorem stochasticPreferred_irrefl (p : ι → ℝ) (i : ι) : ¬ StochasticPreferred p i i :=
  lt_irrefl (p i)
theorem stochasticPreferred_asymm {p : ι → ℝ} {i j : ι}
    (h : StochasticPreferred p i j) : ¬ StochasticPreferred p j i := lt_asymm h
theorem stochasticPreferred_trans {p : ι → ℝ} {i j k : ι}
    (hij : StochasticPreferred p i j) (hjk : StochasticPreferred p j k) :
    StochasticPreferred p i k := lt_trans hjk hij
theorem isStrictOrder_stochasticPreferred (p : ι → ℝ) :
    IsStrictOrder ι (StochasticPreferred p) where
  irrefl := stochasticPreferred_irrefl p
  trans _ _ _ := stochasticPreferred_trans
theorem stochasticIndifferent_refl (p : ι → ℝ) (i : ι) : StochasticIndifferent p i i := by
  rw [StochasticIndifferent]
theorem stochasticIndifferent_symm {p : ι → ℝ} {i j : ι}
    (h : StochasticIndifferent p i j) : StochasticIndifferent p j i := h.symm
theorem stochasticIndifferent_trans {p : ι → ℝ} {i j k : ι}
    (hij : StochasticIndifferent p i j) (hjk : StochasticIndifferent p j k) :
    StochasticIndifferent p i k := hij.trans hjk
theorem equivalence_stochasticIndifferent (p : ι → ℝ) : Equivalence (StochasticIndifferent p) :=
  ⟨stochasticIndifferent_refl p, stochasticIndifferent_symm, stochasticIndifferent_trans⟩
theorem stochasticPreferred_trichotomous (p : ι → ℝ) (i j : ι) :
    StochasticPreferred p i j ∨ StochasticIndifferent p i j ∨ StochasticPreferred p j i := by
  rcases lt_trichotomy (p j) (p i) with h | h | h
  exacts [Or.inl h, Or.inr (Or.inl h.symm), Or.inr (Or.inr h)]
theorem stochasticOptimal_iff_not_preferred (p : ι → ℝ) (i : ι) :
    StochasticOptimal p i ↔ ∀ j, ¬ StochasticPreferred p j i := by
  simp only [StochasticOptimal, StochasticPreferred, not_lt]

@[simp]
theorem stochasticOptimal_iff_eq_ciSup [Nonempty ι] (p : ι → ℝ) (hp : BddAbove (Set.range p))
    (i : ι) : StochasticOptimal p i ↔ p i = ⨆ j, p j :=
  ⟨fun h ↦ le_antisymm (le_ciSup hp i) (ciSup_le h), fun h j ↦ h ▸ le_ciSup hp j⟩

theorem stochasticOptimal_pmf_iff_eq_ciSup [Nonempty ι] (q : PMF ι) (i : ι) :
    StochasticOptimal (fun k ↦ (q k).toReal) i ↔ (q i).toReal = ⨆ k, (q k).toReal :=
  stochasticOptimal_iff_eq_ciSup (fun k ↦ (q k).toReal) ⟨1, by
    rintro _ ⟨k, rfl⟩
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using q.coe_le_one k)⟩ i

end StochasticPreferences

section FiniteVariational

/-- The finite-state Kullback–Leibler Lagrangian functional with multipliers `α`, `β` and target
mean `U_bar`. -/
noncomputable def klInformationFunctional {N : ℕ} (p p₀ U_vec : Fin N → ℝ)
    (α β U_bar : ℝ) : ℝ :=
  (∑ n, p n * Real.log (p n / p₀ n)) + α * (1 - ∑ n, p n) + β * (U_bar - ∑ n, p n * U_vec n)

theorem klInformationFunctional_def {N : ℕ} (p p₀ U_vec : Fin N → ℝ) (α β U_bar : ℝ) :
    klInformationFunctional p p₀ U_vec α β U_bar =
      (∑ n, p n * Real.log (p n / p₀ n)) +
        α * (1 - ∑ n, p n) + β * (U_bar - ∑ n, p n * U_vec n) := by rfl

/-- The Boltzmann–Gibbs / exponentially tilted probability weights on `Fin N` with prior `p₀`,
utility vector `U_vec`, and parameter `β`. -/
noncomputable def finiteTiltedProb {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) : ℝ :=
  (p₀ n * Real.exp (β * U_vec n)) / ∑ k, p₀ k * Real.exp (β * U_vec k)

theorem finiteTiltedProb_def {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    finiteTiltedProb p₀ U_vec β n =
      (p₀ n * Real.exp (β * U_vec n)) / ∑ k, p₀ k * Real.exp (β * U_vec k) := by rfl

private theorem sum_tilted_weight_pos {N : ℕ} {p₀ U_vec : Fin N → ℝ}
    (hp₀_nonneg : ∀ k, 0 ≤ p₀ k) (hp₀_pos : ∃ k, 0 < p₀ k) (β : ℝ) :
    0 < ∑ k, p₀ k * Real.exp (β * U_vec k) := by
  obtain ⟨k₀, hk₀⟩ := hp₀_pos
  exact lt_of_lt_of_le (mul_pos hk₀ (Real.exp_pos _)) (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (hp₀_nonneg k) (Real.exp_pos _).le) (Finset.mem_univ k₀))

theorem finiteTiltedProb_nonneg {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) : 0 ≤ finiteTiltedProb p₀ U_vec β n :=
  div_nonneg (mul_nonneg (hp₀ n) (Real.exp_pos _).le)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp₀ k) (Real.exp_pos _).le)
theorem finiteTiltedProb_pos {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    {n : Fin N} (hn : 0 < p₀ n) (U_vec : Fin N → ℝ) (β : ℝ) :
    0 < finiteTiltedProb p₀ U_vec β n :=
  div_pos (mul_pos hn (Real.exp_pos _)) (sum_tilted_weight_pos hp₀ ⟨n, hn⟩ β)
theorem finiteTiltedProb_le_one {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) : finiteTiltedProb p₀ U_vec β n ≤ 1 := by
  rw [finiteTiltedProb_def]
  by_cases h0 : ∑ k, p₀ k * Real.exp (β * U_vec k) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp₀ k) (Real.exp_pos _).le) (Ne.symm h0))]
    exact Finset.single_le_sum (f := fun k ↦ p₀ k * Real.exp (β * U_vec k))
      (fun k _ ↦ mul_nonneg (hp₀ k) (Real.exp_pos _).le) (Finset.mem_univ n)
@[simp]
theorem sum_finiteTiltedProb {N : ℕ} {p₀ : Fin N → ℝ} (hp₀_nonneg : ∀ k, 0 ≤ p₀ k)
    (hp₀_pos : ∃ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β : ℝ) :
    ∑ n, finiteTiltedProb p₀ U_vec β n = 1 := by
  simp only [finiteTiltedProb_def, ← Finset.sum_div]
  exact div_self (sum_tilted_weight_pos hp₀_nonneg hp₀_pos β).ne'
theorem finiteTiltedProb_zero {N : ℕ} (p₀ U_vec : Fin N → ℝ) (n : Fin N) :
    finiteTiltedProb p₀ U_vec 0 n = p₀ n / ∑ k, p₀ k := by simp [finiteTiltedProb_def]

/-- The finite exponentially tilted distribution packaged as a `PMF (Fin N)`. -/
noncomputable def finiteTiltedPMF {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ)
    (hp₀_nonneg : ∀ k, 0 ≤ p₀ k) (hp₀_pos : ∃ k, 0 < p₀ k) : PMF (Fin N) :=
  PMF.ofFintype (fun n ↦ ENNReal.ofReal (finiteTiltedProb p₀ U_vec β n)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ finiteTiltedProb_nonneg hp₀_nonneg U_vec β k),
      sum_finiteTiltedProb hp₀_nonneg hp₀_pos U_vec β, ENNReal.ofReal_one])
@[simp]
theorem finiteTiltedPMF_apply {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ)
    (hp₀_nonneg : ∀ k, 0 ≤ p₀ k) (hp₀_pos : ∃ k, 0 < p₀ k) (n : Fin N) :
    finiteTiltedPMF p₀ U_vec β hp₀_nonneg hp₀_pos n =
      ENNReal.ofReal (finiteTiltedProb p₀ U_vec β n) := by rfl
theorem finiteTiltedPMF_toReal {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ)
    (hp₀_nonneg : ∀ k, 0 ≤ p₀ k) (hp₀_pos : ∃ k, 0 < p₀ k) (n : Fin N) :
    (finiteTiltedPMF p₀ U_vec β hp₀_nonneg hp₀_pos n).toReal = finiteTiltedProb p₀ U_vec β n :=
  ENNReal.toReal_ofReal (finiteTiltedProb_nonneg hp₀_nonneg U_vec β n)

/-- The finite prior measure on `Fin N` with singleton masses `ENNReal.ofReal (p₀ n)`. -/
noncomputable def priorMeasure {N : ℕ} (p₀ : Fin N → ℝ) : Measure (Fin N) :=
  Measure.count.withDensity fun n ↦ ENNReal.ofReal (p₀ n)
theorem priorMeasure_def {N : ℕ} (p₀ : Fin N → ℝ) :
    priorMeasure p₀ = Measure.count.withDensity fun n ↦ ENNReal.ofReal (p₀ n) := by rfl
@[simp]
theorem priorMeasure_singleton {N : ℕ} (p₀ : Fin N → ℝ) (n : Fin N) :
    priorMeasure p₀ {n} = ENNReal.ofReal (p₀ n) := by
  rw [priorMeasure_def, withDensity_apply _ (measurableSet_singleton n),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (Measurable.of_discrete).ennreal_ofReal, Measure.count_singleton, one_smul]
theorem priorMeasure_real_singleton {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k) (n : Fin N) :
    (priorMeasure p₀).real {n} = p₀ n := by
  rw [Measure.real, priorMeasure_singleton, ENNReal.toReal_ofReal (hp₀ n)]
theorem priorMeasure_singleton_ne_zero {N : ℕ} {p₀ : Fin N → ℝ} {n : Fin N} (hn : 0 < p₀ n) :
    priorMeasure p₀ {n} ≠ 0 := by rw [priorMeasure_singleton]; exact (ENNReal.ofReal_pos.mpr hn).ne'
scoped instance isFiniteMeasure_priorMeasure {N : ℕ} (p₀ : Fin N → ℝ) :
    IsFiniteMeasure (priorMeasure p₀) :=
  ⟨by rw [← Finset.coe_univ, ← sum_measure_singleton]; simp only [priorMeasure_singleton]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top⟩

/-- The exponentially tilted posterior `Measure (Fin N)` defined via `MeasureTheory.Measure.tilted`
applied to `priorMeasure p₀` with potential `n ↦ β * U_vec n`. -/
noncomputable def finiteTiltedMeasure {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ) : Measure (Fin N) :=
  (priorMeasure p₀).tilted fun n ↦ β * U_vec n
theorem finiteTiltedMeasure_def {N : ℕ} (p₀ U_vec : Fin N → ℝ) (β : ℝ) :
    finiteTiltedMeasure p₀ U_vec β = (priorMeasure p₀).tilted fun n ↦ β * U_vec n := by rfl
private theorem integral_priorMeasure {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (f : Fin N → ℝ) : ∫ k, f k ∂priorMeasure p₀ = ∑ k, p₀ k * f k := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_eq_mul, priorMeasure_real_singleton hp₀ k]
@[simp]
theorem finiteTiltedMeasure_singleton {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    finiteTiltedMeasure p₀ U_vec β {n} = ENNReal.ofReal (finiteTiltedProb p₀ U_vec β n) := by
  rw [finiteTiltedMeasure_def, tilted_apply' _ _ (measurableSet_singleton n),
    Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (Measurable.of_discrete).ennreal_ofReal, priorMeasure_singleton,
    integral_priorMeasure hp₀, smul_eq_mul, mul_comm, ← ENNReal.ofReal_mul (div_nonneg
      (Real.exp_pos _).le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp₀ k) (Real.exp_pos _).le)),
    finiteTiltedProb_def]
  congr 1; ring
theorem finiteTiltedMeasure_real_singleton {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 ≤ p₀ k)
    (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    (finiteTiltedMeasure p₀ U_vec β).real {n} = finiteTiltedProb p₀ U_vec β n := by
  rw [Measure.real, finiteTiltedMeasure_singleton hp₀,
    ENNReal.toReal_ofReal (finiteTiltedProb_nonneg hp₀ U_vec β n)]
theorem finiteTiltedMeasure_singleton_ne_zero {N : ℕ} {p₀ : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    finiteTiltedMeasure p₀ U_vec β {n} ≠ 0 := by
  rw [finiteTiltedMeasure_singleton (fun k ↦ (hp₀ k).le)]
  exact (ENNReal.ofReal_pos.mpr (finiteTiltedProb_pos (fun k ↦ (hp₀ k).le) (hp₀ n) U_vec β)).ne'
theorem isProbabilityMeasure_finiteTiltedMeasure {N : ℕ} {p₀ : Fin N → ℝ}
    (hp₀_pos : ∃ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β : ℝ) :
    IsProbabilityMeasure (finiteTiltedMeasure p₀ U_vec β) := by
  obtain ⟨k₀, hk₀⟩ := hp₀_pos
  have : NeZero (priorMeasure p₀) := ⟨fun h0 ↦ priorMeasure_singleton_ne_zero hk₀ (by simp [h0])⟩
  exact isProbabilityMeasure_tilted Integrable.of_finite
theorem finiteTiltedMeasure_eq_toMeasure {N : ℕ} {p₀ : Fin N → ℝ}
    (hp₀_nonneg : ∀ k, 0 ≤ p₀ k) (hp₀_pos : ∃ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β : ℝ) :
    finiteTiltedMeasure p₀ U_vec β = (finiteTiltedPMF p₀ U_vec β hp₀_nonneg hp₀_pos).toMeasure := by
  ext s _; rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [finiteTiltedMeasure_singleton hp₀_nonneg,
      PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n), finiteTiltedPMF_apply]
private theorem sum_real_singleton_eq_one {N : ℕ} (ρ : Measure (Fin N))
    [IsProbabilityMeasure ρ] : ∑ k : Fin N, ρ.real {k} = 1 := by
  have hsum : ∑ k : Fin N, ρ {k} = ρ Set.univ := by rw [← Finset.coe_univ, ← sum_measure_singleton]
  rw [show ∑ k : Fin N, ρ.real {k} = (∑ k : Fin N, ρ {k}).toReal from
      (ENNReal.toReal_sum fun k _ ↦ measure_ne_top ρ {k}).symm, hsum]
  exact probReal_univ
private theorem measureReal_singleton_pos {N : ℕ} {ν : Measure (Fin N)} [IsFiniteMeasure ν]
    (hν : ∀ k, ν {k} ≠ 0) (k : Fin N) : 0 < ν.real {k} :=
  ENNReal.toReal_pos (hν k) (measure_ne_top ν {k})
private theorem nonempty_of_isProbabilityMeasure {N : ℕ} (ν : Measure (Fin N))
    [IsProbabilityMeasure ν] : Nonempty (Fin N) := by
  by_contra h; have : IsEmpty (Fin N) := not_nonempty_iff.mp h
  exact zero_ne_one ((show ν Set.univ = 0 by
    rw [← Finset.coe_univ, ← sum_measure_singleton, Finset.univ_eq_empty,
      Finset.sum_empty]).symm.trans measure_univ)

/-- Expresses `klDiv μ ν` on `Fin N` in terms of `klInformationFunctional` for probability
measures with prescribed expected utility `U_bar` under `μ`. -/
theorem toReal_klDiv_eq_klInformationFunctional {N : ℕ} (μ ν : Measure (Fin N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ k, ν {k} ≠ 0)
    (U_vec : Fin N → ℝ) (α β U_bar : ℝ) (hmean : ∑ k, μ.real {k} * U_vec k = U_bar) :
    (klDiv μ ν).toReal =
      klInformationFunctional (fun k ↦ μ.real {k}) (fun k ↦ ν.real {k}) U_vec α β U_bar := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν]
  have hμsum := sum_real_singleton_eq_one μ; have hνsum := sum_real_singleton_eq_one ν
  have hnonneg : 0 ≤ (∑ x, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
      ν.real Set.univ - μ.real Set.univ := by
    rw [show (∑ x, μ.real {x} * Real.log (μ.real {x} / ν.real {x})) +
        ν.real Set.univ - μ.real Set.univ = ∑ x, ν.real {x} * klFun (μ.real {x} / ν.real {x}) by
      have hterm : ∀ x, ν.real {x} * klFun (μ.real {x} / ν.real {x}) =
          μ.real {x} * Real.log (μ.real {x} / ν.real {x}) + ν.real {x} - μ.real {x} := fun x ↦ by
        rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc,
          mul_div_cancel₀ _ (measureReal_singleton_pos hν x).ne']
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hμsum, hνsum, probReal_univ]]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg
      (klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))
  rw [ENNReal.toReal_ofReal hnonneg]
  simp only [probReal_univ, add_sub_cancel_right, klInformationFunctional_def, hμsum, hmean,
    sub_self, mul_zero, add_zero]

/-- Exact excess of `klInformationFunctional` over the Boltzmann–Gibbs posterior as a
nonnegative `klFun` divergence sum. -/
theorem klInformationFunctional_sub_finiteTiltedProb {N : ℕ} {p p₀ U_vec : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (hp : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1) (α β U_bar : ℝ) :
    klInformationFunctional p p₀ U_vec α β U_bar -
        klInformationFunctional (finiteTiltedProb p₀ U_vec β) p₀ U_vec α β U_bar =
      ∑ n, finiteTiltedProb p₀ U_vec β n * klFun (p n / finiteTiltedProb p₀ U_vec β n) := by
  have hne : Nonempty (Fin N) := by
    by_contra h; have : IsEmpty (Fin N) := not_nonempty_iff.mp h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hp_sum; exact zero_ne_one hp_sum
  obtain ⟨k₀⟩ := hne
  let q := finiteTiltedProb p₀ U_vec β; let Z := ∑ k, p₀ k * Real.exp (β * U_vec k)
  have hZpos : 0 < Z := sum_tilted_weight_pos (fun k ↦ (hp₀ k).le) ⟨k₀, hp₀ k₀⟩ β
  have hqpos : ∀ n, 0 < q n := fun n ↦ finiteTiltedProb_pos (fun k ↦ (hp₀ k).le) (hp₀ n) U_vec β
  have hqsum : ∑ n, q n = 1 := sum_finiteTiltedProb (fun k ↦ (hp₀ k).le) ⟨k₀, hp₀ k₀⟩ U_vec β
  have hlogq : ∀ n, Real.log (q n / p₀ n) = β * U_vec n - Real.log Z := fun n ↦ by
    rw [show q n / p₀ n = Real.exp (β * U_vec n) / Z by
        dsimp [q, finiteTiltedProb]; rw [div_div, mul_comm Z (p₀ n), ← div_div,
          mul_div_cancel_left₀ _ (hp₀ n).ne'],
      Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hval : ∀ r : Fin N → ℝ, (∀ n, 0 ≤ r n) → ∑ n, r n = 1 →
      klInformationFunctional r p₀ U_vec α β U_bar =
        (∑ n, r n * Real.log (r n / q n)) + β * U_bar - Real.log Z := fun r hr0 hr_sum ↦ by
    have hlogr : ∀ n, r n * Real.log (r n / p₀ n) =
        r n * Real.log (r n / q n) + r n * (β * U_vec n - Real.log Z) := fun n ↦ by
      rcases (hr0 n).eq_or_lt with h0 | hpos
      · simp [← h0]
      · rw [show r n / p₀ n = (r n / q n) * (q n / p₀ n) by
            field_simp [(hqpos n).ne', (hp₀ n).ne'],
          Real.log_mul (div_pos hpos (hqpos n)).ne' (div_pos (hqpos n) (hp₀ n)).ne',
          hlogq n, mul_add]
    rw [klInformationFunctional_def, hr_sum, sub_self, mul_zero, add_zero]
    simp_rw [hlogr, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hr_sum, one_mul, show ∀ n, r n * (β * U_vec n) = β * (r n * U_vec n) by intro; ring,
      ← Finset.mul_sum]; ring
  have hqval : klInformationFunctional q p₀ U_vec α β U_bar = β * U_bar - Real.log Z := by
    simpa [div_self (hqpos _).ne'] using hval q (fun n ↦ (hqpos n).le) hqsum
  have hkl : ∑ n, q n * klFun (p n / q n) = ∑ n, p n * Real.log (p n / q n) := by
    have hterm : ∀ n, q n * klFun (p n / q n) = p n * Real.log (p n / q n) + q n - p n := fun n ↦ by
      rw [klFun_apply, mul_sub, mul_add, mul_one, ← mul_assoc, mul_div_cancel₀ _ (hqpos n).ne']
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hqsum, hp_sum]; ring
  rw [hval p hp hp_sum, hqval, hkl]; ring

/-- **Global minimization**: `finiteTiltedProb p₀ U_vec β` globally minimizes
`klInformationFunctional` among all probability distributions `p` on `Fin N`. -/
theorem klInformationFunctional_finiteTiltedProb_le {N : ℕ} {p p₀ U_vec : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (hp : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1) (α β U_bar : ℝ) :
    klInformationFunctional (finiteTiltedProb p₀ U_vec β) p₀ U_vec α β U_bar ≤
      klInformationFunctional p p₀ U_vec α β U_bar := by
  rw [← sub_nonneg, klInformationFunctional_sub_finiteTiltedProb hp₀ hp hp_sum]
  exact Finset.sum_nonneg fun n _ ↦ mul_nonneg (finiteTiltedProb_nonneg (fun k ↦ (hp₀ k).le) _ _ n)
    (klFun_nonneg (div_nonneg (hp n) (finiteTiltedProb_nonneg (fun k ↦ (hp₀ k).le) _ _ n)))

/-- **Strict uniqueness**: any probability distribution `p ≠ finiteTiltedProb` attains strictly
larger `klInformationFunctional`. -/
theorem klInformationFunctional_finiteTiltedProb_lt {N : ℕ} {p p₀ U_vec : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (hp : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (α β U_bar : ℝ) (hne : p ≠ finiteTiltedProb p₀ U_vec β) :
    klInformationFunctional (finiteTiltedProb p₀ U_vec β) p₀ U_vec α β U_bar <
      klInformationFunctional p p₀ U_vec α β U_bar := by
  rw [← sub_pos, klInformationFunctional_sub_finiteTiltedProb hp₀ hp hp_sum]
  obtain ⟨n₀, hn₀⟩ : ∃ n, p n ≠ finiteTiltedProb p₀ U_vec β n := by
    by_contra h; push Not at h; exact hne (funext h)
  have hqpos0 := finiteTiltedProb_pos (fun k ↦ (hp₀ k).le) (hp₀ n₀) U_vec β
  have hrnn : 0 ≤ p n₀ / finiteTiltedProb p₀ U_vec β n₀ := div_nonneg (hp n₀) hqpos0.le
  have hkl_ne : klFun (p n₀ / finiteTiltedProb p₀ U_vec β n₀) ≠ 0 := fun h0 ↦
    hn₀ (by rwa [klFun_eq_zero_iff hrnn, div_eq_one_iff_eq hqpos0.ne'] at h0)
  exact lt_of_lt_of_le (mul_pos hqpos0 (lt_of_le_of_ne (klFun_nonneg hrnn) (Ne.symm hkl_ne)))
    (Finset.single_le_sum (fun n _ ↦ mul_nonneg
      (finiteTiltedProb_nonneg (fun k ↦ (hp₀ k).le) U_vec β n) (klFun_nonneg (div_nonneg (hp n)
        (finiteTiltedProb_nonneg (fun k ↦ (hp₀ k).le) U_vec β n)))) (Finset.mem_univ n₀))

theorem klInformationFunctional_eq_finiteTiltedProb_iff {N : ℕ} {p p₀ U_vec : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (hp : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1) (α β U_bar : ℝ) :
    klInformationFunctional p p₀ U_vec α β U_bar =
        klInformationFunctional (finiteTiltedProb p₀ U_vec β) p₀ U_vec α β U_bar ↔
      p = finiteTiltedProb p₀ U_vec β :=
  ⟨fun h ↦ by_contra fun hne ↦
    (klInformationFunctional_finiteTiltedProb_lt hp₀ hp hp_sum α β U_bar hne).ne' h,
    fun h ↦ by rw [h]⟩

/-- **Pythagorean identity for constrained KL minimization**: for any probability measure `μ`
sharing the expected utility `U_bar` of `μ₀ = finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β`,
`klDiv μ ν = klDiv μ μ₀ + klDiv μ₀ ν`. -/
theorem klDiv_finiteTiltedMeasure_eq_add {N : ℕ} (μ ν : Measure (Fin N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ k, ν {k} ≠ 0)
    (U_vec : Fin N → ℝ) (β U_bar : ℝ) (hmean_μ : ∑ k, μ.real {k} * U_vec k = U_bar)
    (hmean_tilted :
      ∑ k, (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β).real {k} * U_vec k = U_bar) :
    klDiv μ ν = klDiv μ (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β) +
      klDiv (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β) ν := by
  let p₀ : Fin N → ℝ := fun k ↦ ν.real {k}; let μ₀ := finiteTiltedMeasure p₀ U_vec β
  have hp₀ : ∀ k, 0 < p₀ k := fun k ↦ measureReal_singleton_pos hν k
  obtain ⟨k₀⟩ := nonempty_of_isProbabilityMeasure ν
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_finiteTiltedMeasure ⟨k₀, hp₀ k₀⟩ U_vec β
  let Z := ∑ k, p₀ k * Real.exp (β * U_vec k)
  have hZpos : 0 < Z := sum_tilted_weight_pos (fun k ↦ (hp₀ k).le) ⟨k₀, hp₀ k₀⟩ β
  have hllr : ∀ k, llr μ₀ ν k = β * U_vec k - Real.log Z := fun k ↦ by
    rw [Measure.llr_eq_log_real_div_real_singleton μ₀ ν k (hν k) (measure_ne_top ν {k}),
      finiteTiltedMeasure_real_singleton (fun j ↦ (hp₀ j).le),
      show finiteTiltedProb p₀ U_vec β k / p₀ k = Real.exp (β * U_vec k) / Z by
        rw [finiteTiltedProb_def, div_div, mul_comm Z (p₀ k), ← div_div,
          mul_div_cancel_left₀ _ (hp₀ k).ne'],
      Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
  have hint_eq : ∫ x, llr μ₀ ν x ∂μ = ∫ x, llr μ₀ ν x ∂μ₀ := by
    rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
    simp_rw [smul_eq_mul, hllr, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_real_singleton_eq_one, one_mul,
      show ∀ k, μ.real {k} * (β * U_vec k) = β * (μ.real {k} * U_vec k) by intro; ring,
      show ∀ k, μ₀.real {k} * (β * U_vec k) = β * (μ₀.real {k} * U_vec k) by intro; ring,
      ← Finset.mul_sum, hmean_μ, show ∑ k, μ₀.real {k} * U_vec k = U_bar from hmean_tilted]
  exact TauCeti.klDiv_eq_klDiv_add_klDiv
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
      (fun k ↦ finiteTiltedMeasure_singleton_ne_zero hp₀ U_vec β k))
    (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν)
    Integrable.of_finite Integrable.of_finite hint_eq

/-- **Constrained KL minimization**: `μ₀` minimizes `klDiv · ν` among all probability measures
sharing its expected utility `U_bar`. -/
theorem klDiv_finiteTiltedMeasure_le {N : ℕ} (μ ν : Measure (Fin N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ k, ν {k} ≠ 0)
    (U_vec : Fin N → ℝ) (β U_bar : ℝ) (hmean_μ : ∑ k, μ.real {k} * U_vec k = U_bar)
    (hmean_tilted :
      ∑ k, (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β).real {k} * U_vec k = U_bar) :
    klDiv (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β) ν ≤ klDiv μ ν := by
  rw [klDiv_finiteTiltedMeasure_eq_add μ ν hν U_vec β U_bar hmean_μ hmean_tilted]; exact le_add_self

/-- **Uniqueness of the constrained KL minimizer**: equality holds iff `μ = μ₀`. -/
theorem klDiv_eq_klDiv_finiteTiltedMeasure_iff {N : ℕ} (μ ν : Measure (Fin N))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ k, ν {k} ≠ 0)
    (U_vec : Fin N → ℝ) (β U_bar : ℝ) (hmean_μ : ∑ k, μ.real {k} * U_vec k = U_bar)
    (hmean_tilted :
      ∑ k, (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β).real {k} * U_vec k = U_bar) :
    klDiv μ ν = klDiv (finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β) ν ↔
      μ = finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β := by
  let μ₀ := finiteTiltedMeasure (fun k ↦ ν.real {k}) U_vec β
  obtain ⟨k₀⟩ := nonempty_of_isProbabilityMeasure ν
  have _ : IsProbabilityMeasure μ₀ :=
    isProbabilityMeasure_finiteTiltedMeasure ⟨k₀, measureReal_singleton_pos hν k₀⟩ U_vec β
  have hfin : klDiv μ₀ ν ≠ ∞ :=
    klDiv_ne_top (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero hν) Integrable.of_finite
  rw [klDiv_finiteTiltedMeasure_eq_add μ ν hν U_vec β U_bar hmean_μ hmean_tilted]
  refine ⟨fun h ↦ (klDiv_eq_zero_iff (μ := μ) (ν := μ₀)).1 ?_, fun h ↦ by simp [h]⟩
  exact nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_right hfin (h.le.trans_eq (zero_add _).symm))

/-- First-order stationarity equation at the Boltzmann–Gibbs posterior. -/
theorem first_variation_klInformationFunctional_eq {N : ℕ} {p₀ : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β : ℝ) (n : Fin N) :
    Real.log (finiteTiltedProb p₀ U_vec β n / p₀ n) + 1 -
        (1 - Real.log (∑ k, p₀ k * Real.exp (β * U_vec k))) - β * U_vec n = 0 := by
  have hZpos := sum_tilted_weight_pos (U_vec := U_vec) (fun k ↦ (hp₀ k).le) ⟨n, hp₀ n⟩ β
  rw [show finiteTiltedProb p₀ U_vec β n / p₀ n =
        Real.exp (β * U_vec n) / ∑ k, p₀ k * Real.exp (β * U_vec k) by
      rw [finiteTiltedProb_def, div_div, mul_comm _ (p₀ n), ← div_div,
        mul_div_cancel_left₀ _ (hp₀ n).ne'],
    Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]; ring

/-- Partial derivative of `klInformationFunctional` with respect to coordinate `p n`. -/
theorem hasDerivAt_klInformationFunctional_update {N : ℕ} (p p₀ U_vec : Fin N → ℝ)
    (α β U_bar : ℝ) (n : Fin N) (hp : 0 < p n) (hp₀ : 0 < p₀ n) :
    HasDerivAt (fun t ↦ klInformationFunctional (Function.update p n t) p₀ U_vec α β U_bar)
      (Real.log (p n / p₀ n) + 1 - α - β * U_vec n) (p n) := by
  let rest := Finset.univ.erase n
  let C_rest : ℝ := (∑ k ∈ rest, p k * Real.log (p k / p₀ k)) +
    α * (1 - ∑ k ∈ rest, p k) + β * (U_bar - ∑ k ∈ rest, p k * U_vec k)
  have hdiv : HasDerivAt (fun t ↦ t / p₀ n) (p₀ n)⁻¹ (p n) := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id (p n)).mul_const (p₀ n)⁻¹
  have hupd : ∀ t (g : Fin N → ℝ → ℝ), (∀ k ≠ n, g k (Function.update p n t k) = g k (p k)) →
      ∑ k, g k (Function.update p n t k) = g n t + ∑ k ∈ rest, g k (p k) := fun t g hg ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Function.update_self]
    exact congrArg (g n t + ·) (Finset.sum_congr rfl fun k hk ↦ hg k (Finset.ne_of_mem_erase hk))
  convert ((((hasDerivAt_id (p n)).mul (hdiv.log (div_pos hp hp₀).ne')).sub
      (by simpa using (hasDerivAt_id (p n)).const_mul α)).sub
      (by simpa [mul_one] using ((hasDerivAt_id (p n)).mul_const (U_vec n)).const_mul β)).add_const
      C_rest using 1
  · ext t; rw [klInformationFunctional_def,
      hupd t (fun k x ↦ x * Real.log (x / p₀ k)) (fun k hk ↦ by rw [Function.update_of_ne hk]),
      hupd t (fun _ x ↦ x) (fun k hk ↦ by rw [Function.update_of_ne hk]),
      hupd t (fun k x ↦ x * U_vec k) (fun k hk ↦ by rw [Function.update_of_ne hk])]
    dsimp [C_rest, id]; ring
  · dsimp [id]; field_simp

/-- Every coordinate partial derivative of `klInformationFunctional` vanishes at
`finiteTiltedProb` with `α = 1 - log Z`. -/
theorem hasDerivAt_klInformationFunctional_finiteTiltedProb {N : ℕ} {p₀ : Fin N → ℝ}
    (hp₀ : ∀ k, 0 < p₀ k) (U_vec : Fin N → ℝ) (β U_bar : ℝ) (n : Fin N) :
    HasDerivAt
      (fun t ↦ klInformationFunctional (Function.update (finiteTiltedProb p₀ U_vec β) n t)
        p₀ U_vec (1 - Real.log (∑ k, p₀ k * Real.exp (β * U_vec k))) β U_bar)
      0 (finiteTiltedProb p₀ U_vec β n) := by
  have h := hasDerivAt_klInformationFunctional_update (finiteTiltedProb p₀ U_vec β) p₀ U_vec
    (1 - Real.log (∑ k, p₀ k * Real.exp (β * U_vec k))) β U_bar n
    (finiteTiltedProb_pos (fun k ↦ (hp₀ k).le) (hp₀ n) U_vec β) (hp₀ n)
  rwa [first_variation_klInformationFunctional_eq hp₀ U_vec β n] at h

/-- Strict positivity of the second variation quadratic form for positive probabilities. -/
theorem second_variation_pos {N : ℕ} {q δ : Fin N → ℝ} (hq : ∀ n, 0 < q n) (hδ : δ ≠ 0) :
    0 < ∑ n, (δ n) ^ 2 / (2 * q n) := by
  obtain ⟨n₀, hn₀⟩ : ∃ n, δ n ≠ 0 := by by_contra h; push Not at h; exact hδ (funext h)
  exact lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hn₀) (mul_pos two_pos (hq n₀)))
    (Finset.single_le_sum (fun n _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg two_pos.le (hq n).le))
      (Finset.mem_univ n₀))

/-- Strict positivity of the second variation at `finiteTiltedProb`. -/
theorem second_variation_finiteTiltedProb_pos {N : ℕ} {p₀ : Fin N → ℝ} (hp₀ : ∀ k, 0 < p₀ k)
    (U_vec : Fin N → ℝ) (β : ℝ) {δ : Fin N → ℝ} (hδ : δ ≠ 0) :
    0 < ∑ n, (δ n) ^ 2 / (2 * finiteTiltedProb p₀ U_vec β n) :=
  second_variation_pos (fun n ↦ finiteTiltedProb_pos (fun k ↦ (hp₀ k).le) (hp₀ n) U_vec β) hδ

/-- Second coordinate derivative of `klInformationFunctional` at `t > 0` equals `t⁻¹ > 0`. -/
theorem hasDerivAt_first_variation {p₀_n α β U_n t : ℝ} (ht : 0 < t) (hp₀ : 0 < p₀_n) :
    HasDerivAt (fun s ↦ Real.log (s / p₀_n) + 1 - α - β * U_n) t⁻¹ t := by
  have hdiv : HasDerivAt (fun s ↦ s / p₀_n) p₀_n⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const p₀_n⁻¹
  convert (((hdiv.log (div_pos ht hp₀).ne').add_const 1).sub_const α).sub_const (β * U_n) using 1
  field_simp

end FiniteVariational

section InfiniteLuceAndLimits

/-- The Luce trial prior induced by nonnegative attributes `a : ℕ → ℝ`. -/
noncomputable def lucePrior (a : ℕ → ℝ) (n : ℕ) : ℝ := a n / ∑' k, a k
theorem lucePrior_def (a : ℕ → ℝ) (n : ℕ) : lucePrior a n = a n / ∑' k, a k := by rfl

/-- The infinite-series Boltzmann–Gibbs posterior weights with attributes `a` and utilities `U`. -/
noncomputable def infiniteTiltedProb (a U : ℕ → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  (a n * Real.exp (β * U n)) / ∑' k, a k * Real.exp (β * U k)
theorem infiniteTiltedProb_def (a U : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    infiniteTiltedProb a U β n = (a n * Real.exp (β * U n)) / ∑' k, a k * Real.exp (β * U k) := by
  rfl

/-- Canonical lottery attribute function: `u` when `0 ≤ u`, and `|u|⁻¹` when `u < 0`. -/
noncomputable def canonicalAttribute (u : ℝ) : ℝ := if 0 ≤ u then u else |u|⁻¹
theorem canonicalAttribute_def (u : ℝ) : canonicalAttribute u = if 0 ≤ u then u else |u|⁻¹ := by
  rfl
theorem canonicalAttribute_of_nonneg {u : ℝ} (hu : 0 ≤ u) : canonicalAttribute u = u := by
  simp [canonicalAttribute_def, hu]
theorem canonicalAttribute_of_neg {u : ℝ} (hu : u < 0) : canonicalAttribute u = |u|⁻¹ := by
  simp [canonicalAttribute_def, not_le_of_gt hu]

/-- Specialization of `infiniteTiltedProb` to nonnegative expected utilities. -/
theorem def4_nonneg {U : ℕ → ℝ} (hU : ∀ k, 0 ≤ U k) (β : ℝ) (n : ℕ) :
    infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U β n =
      (U n * Real.exp (β * U n)) / ∑' k, U k * Real.exp (β * U k) := by
  simp only [infiniteTiltedProb_def, canonicalAttribute_of_nonneg (hU _)]

/-- Specialization of `infiniteTiltedProb` to strictly negative expected utilities. -/
theorem def4_neg {U : ℕ → ℝ} (hU : ∀ k, U k < 0) (β : ℝ) (n : ℕ) :
    infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U β n =
      (|U n|⁻¹ * Real.exp (β * U n)) / ∑' k, |U k|⁻¹ * Real.exp (β * U k) := by
  simp only [infiniteTiltedProb_def, canonicalAttribute_of_neg (hU _)]

theorem infiniteTiltedProb_nonneg {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k) (U : ℕ → ℝ) (β : ℝ) (n : ℕ) :
    0 ≤ infiniteTiltedProb a U β n :=
  div_nonneg (mul_nonneg (ha n) (Real.exp_pos _).le)
    (tsum_nonneg fun k ↦ mul_nonneg (ha k) (Real.exp_pos _).le)
private theorem tsum_infinite_tilted_pos {a U : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_pos : ∃ k, 0 < a k) {β : ℝ} (hs : Summable (fun k ↦ a k * Real.exp (β * U k))) :
    0 < ∑' k, a k * Real.exp (β * U k) := by
  obtain ⟨k₀, hk₀⟩ := ha_pos
  exact lt_of_lt_of_le (mul_pos hk₀ (Real.exp_pos _))
    (hs.le_tsum k₀ fun k _ ↦ mul_nonneg (ha_nonneg k) (Real.exp_pos _).le)
theorem tsum_infiniteTiltedProb {a U : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_pos : ∃ k, 0 < a k) {β : ℝ} (hs : Summable (fun k ↦ a k * Real.exp (β * U k))) :
    ∑' n, infiniteTiltedProb a U β n = 1 := by
  simp only [infiniteTiltedProb_def, tsum_div_const]
  exact div_self (tsum_infinite_tilted_pos ha_nonneg ha_pos hs).ne'
theorem infiniteTiltedProb_le_one {a U : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k) {β : ℝ}
    (hs : Summable (fun k ↦ a k * Real.exp (β * U k))) (n : ℕ) :
    infiniteTiltedProb a U β n ≤ 1 := by
  rw [infiniteTiltedProb_def]
  by_cases h0 : ∑' k, a k * Real.exp (β * U k) = 0
  · simp [h0]
  · rw [div_le_one (lt_of_le_of_ne
      (tsum_nonneg fun k ↦ mul_nonneg (ha_nonneg k) (Real.exp_pos _).le) (Ne.symm h0))]
    exact hs.le_tsum n fun k _ ↦ mul_nonneg (ha_nonneg k) (Real.exp_pos _).le

/-- The infinite-series exponentially tilted distribution packaged as a `PMF ℕ`. -/
noncomputable def infiniteTiltedPMF {a U : ℕ → ℝ} {β : ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_pos : ∃ k, 0 < a k) (hs : Summable (fun k ↦ a k * Real.exp (β * U k))) : PMF ℕ :=
  ⟨fun n ↦ ENNReal.ofReal (infiniteTiltedProb a U β n), by
    have hsum : HasSum (infiniteTiltedProb a U β) 1 := by
      rw [← tsum_infiniteTiltedProb ha_nonneg ha_pos hs]; exact (hs.div_const _).hasSum
    rw [ENNReal.hasSum_iff_tendsto_nat,
      show (fun n ↦ ∑ i ∈ Finset.range n, ENNReal.ofReal (infiniteTiltedProb a U β i)) =
          fun n ↦ ENNReal.ofReal (∑ i ∈ Finset.range n, infiniteTiltedProb a U β i) from funext
        fun n ↦ (ENNReal.ofReal_sum_of_nonneg
          fun i _ ↦ infiniteTiltedProb_nonneg ha_nonneg U β i).symm, ← ENNReal.ofReal_one]
    exact (ENNReal.continuous_ofReal.tendsto 1).comp hsum.tendsto_sum_nat⟩

@[simp]
theorem infiniteTiltedPMF_apply {a U : ℕ → ℝ} {β : ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_pos : ∃ k, 0 < a k) (hs : Summable (fun k ↦ a k * Real.exp (β * U k))) (n : ℕ) :
    infiniteTiltedPMF ha_nonneg ha_pos hs n = ENNReal.ofReal (infiniteTiltedProb a U β n) := by rfl

theorem infiniteTiltedProb_zero (a U : ℕ → ℝ) (n : ℕ) :
    infiniteTiltedProb a U 0 n = lucePrior a n := by simp [infiniteTiltedProb_def, lucePrior_def]

private theorem finiteTiltedProb_shift {N : ℕ} (a U : Fin N → ℝ) (β c : ℝ) (i : Fin N) :
    finiteTiltedProb a U β i =
      (a i * Real.exp (β * (U i - c))) / ∑ j, a j * Real.exp (β * (U j - c)) := by
  rw [finiteTiltedProb_def]
  simp_rw [show ∀ j, a j * Real.exp (β * (U j - c)) =
      (a j * Real.exp (β * U j)) * Real.exp (-β * c) from
    fun j ↦ by rw [mul_assoc, ← Real.exp_add]; congr 2; ring, ← Finset.sum_mul,
    mul_div_mul_right _ _ (Real.exp_pos (-β * c)).ne']

private theorem tendsto_tilted_term_atTop {N : ℕ} (a U : Fin N → ℝ) (c : ℝ)
    (hc : ∀ j, U j ≤ c) (j : Fin N) :
    Tendsto (fun β ↦ a j * Real.exp (β * (U j - c))) atTop
      (𝓝 (if U j = c then a j else 0)) := by
  by_cases hj : U j = c
  · simp [hj]
  · simpa [hj, mul_comm _ (U j - c)] using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_lt_zero.mpr (lt_of_le_of_ne (hc j) hj))))

private theorem tendsto_finset_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {L : α → ℝ}
    (hf : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (L j))) :
    Tendsto (fun x ↦ ∑ j ∈ s, f j x) atTop (𝓝 (∑ j ∈ s, L j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_finiteTiltedProb_atTop_aux {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) (i : Fin N) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atTop
      (𝓝 ((if U i = Finset.univ.sup' Finset.univ_nonempty U then a i else 0) /
        ∑ j ∈ Finset.univ.filter (fun j ↦ U j = Finset.univ.sup' Finset.univ_nonempty U),
          a j)) := by
  let Umax := Finset.univ.sup' Finset.univ_nonempty U
  have hle : ∀ j, U j ≤ Umax := fun j ↦ Finset.le_sup' U (Finset.mem_univ j)
  have hden : Tendsto (fun β ↦ ∑ j, a j * Real.exp (β * (U j - Umax))) atTop
      (𝓝 (∑ j ∈ Finset.univ.filter (fun j ↦ U j = Umax), a j)) := by
    rw [Finset.sum_filter]
    exact tendsto_finset_sum_real Finset.univ fun j _ ↦ tendsto_tilted_term_atTop a U Umax hle j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty U
  have hden_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ U j = Umax), a j :=
    lt_of_lt_of_le (ha j₀) (Finset.single_le_sum (fun j _ ↦ (ha j).le)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.symm⟩))
  simp_rw [finiteTiltedProb_shift a U _ Umax i]
  simpa only [Pi.div_def] using (tendsto_tilted_term_atTop a U Umax hle i).div hden hden_pos.ne'

/-- Strong-belief limit `β → +∞` at a maximizer of `U` on `Fin N`: the posterior mass
converges to the prior share among all maximizers. -/
theorem tendsto_finiteTiltedProb_atTop_of_eq_sup' {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) {i : Fin N}
    (hi : U i = Finset.univ.sup' Finset.univ_nonempty U) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atTop
      (𝓝 (a i / ∑ j ∈ Finset.univ.filter (fun j ↦ U j = Finset.univ.sup' Finset.univ_nonempty U),
        a j)) := by simpa [hi] using tendsto_finiteTiltedProb_atTop_aux ha U i

/-- When `i` is the strict unique maximizer of `U`, `finiteTiltedProb a U β i → 1` as
`β → +∞`. -/
theorem tendsto_finiteTiltedProb_atTop_one_of_unique_max {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) {i : Fin N} (hi : ∀ j, j ≠ i → U j < U i) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atTop (𝓝 1) := by
  have hmax : U i = Finset.univ.sup' Finset.univ_nonempty U := le_antisymm
    (Finset.le_sup' U (Finset.mem_univ i)) (Finset.sup'_le _ _ fun j _ ↦
      (eq_or_ne j i).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (hi j h).le)
  have hfilt :
      Finset.univ.filter (fun j ↦ U j = Finset.univ.sup' Finset.univ_nonempty U) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj ↦ by_contra fun hne ↦ (hi j hne).ne (hj.trans hmax.symm), fun h ↦ h ▸ hmax⟩
  have h := tendsto_finiteTiltedProb_atTop_of_eq_sup' ha U hmax
  rwa [hfilt, Finset.sum_singleton, div_self (ha i).ne'] at h

/-- Non-maximizers vanish under `β → +∞`. -/
theorem tendsto_finiteTiltedProb_atTop_zero_of_lt_sup' {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) {i : Fin N}
    (hi : U i < Finset.univ.sup' Finset.univ_nonempty U) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atTop (𝓝 0) := by
  simpa [hi.ne] using tendsto_finiteTiltedProb_atTop_aux ha U i

private theorem sup'_neg_eq_neg_inf' {N : ℕ} [NeZero N] (U : Fin N → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (-U) = -Finset.univ.inf' Finset.univ_nonempty U :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ neg_le_neg (Finset.inf'_le U (Finset.mem_univ j)))
    (neg_le.mp (Finset.le_inf' _ _ fun j _ ↦ neg_le.mp (Finset.le_sup' (-U) (Finset.mem_univ j))))

private theorem finiteTiltedProb_neg_neg {N : ℕ} (a U : Fin N → ℝ) (β : ℝ) (i : Fin N) :
    finiteTiltedProb a U β i = finiteTiltedProb a (-U) (-β) i := by simp [finiteTiltedProb_def]

/-- Strong-disbelief limit `β → -∞` at a minimizer of `U` on `Fin N`. -/
theorem tendsto_finiteTiltedProb_atBot_of_eq_inf' {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) {i : Fin N}
    (hi : U i = Finset.univ.inf' Finset.univ_nonempty U) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atBot
      (𝓝 (a i / ∑ j ∈ Finset.univ.filter (fun j ↦ U j = Finset.univ.inf' Finset.univ_nonempty U),
        a j)) := by
  have h := (tendsto_finiteTiltedProb_atTop_of_eq_sup' ha (-U)
    (by rw [sup'_neg_eq_neg_inf', Pi.neg_apply, hi])).comp tendsto_neg_atBot_atTop
  rw [Finset.filter_congr fun j _ ↦ by rw [Pi.neg_apply, sup'_neg_eq_neg_inf', neg_inj]] at h
  simpa only [Function.comp_def, ← finiteTiltedProb_neg_neg] using h

/-- Non-minimizers vanish under `β → -∞`. -/
theorem tendsto_finiteTiltedProb_atBot_zero_of_inf'_lt {N : ℕ} [NeZero N] {a : Fin N → ℝ}
    (ha : ∀ k, 0 < a k) (U : Fin N → ℝ) {i : Fin N}
    (hi : Finset.univ.inf' Finset.univ_nonempty U < U i) :
    Tendsto (fun β ↦ finiteTiltedProb a U β i) atBot (𝓝 0) := by
  simpa only [Function.comp_def, ← finiteTiltedProb_neg_neg] using
    (tendsto_finiteTiltedProb_atTop_zero_of_lt_sup' ha (-U)
      (by rw [sup'_neg_eq_neg_inf', Pi.neg_apply]; exact neg_lt_neg hi)).comp
      tendsto_neg_atBot_atTop

end InfiniteLuceAndLimits

section NegativeBetaTheorem

private theorem frequently_gt_of_not_bddAbove {U : ℕ → ℝ}
    (hU : ¬ BddAbove (Set.range U)) (M : ℝ) : ∃ᶠ n in atTop, M < U n := by
  rw [Filter.frequently_atTop]
  intro N
  by_contra! hle
  apply hU
  let B := Finset.sup' (Finset.range (N + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ U
  refine ⟨max M B, ?_⟩
  rintro y ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · exact (Finset.le_sup' U (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans (le_max_right _ _)
  · exact (hle n (Nat.lt_of_not_ge hn).le).trans (le_max_left _ _)

/-- If `U` is unbounded above (`¬ BddAbove (Set.range U)`) and `a_n ≥ c > 0` whenever `1 ≤ U_n`,
then the tilted partition sum diverges for every `β ≥ 0`. -/
theorem not_summable_tilted_weight_of_not_bddAbove {a U : ℕ → ℝ}
    (hU : ¬ BddAbove (Set.range U)) (ha : ∃ c > 0, ∀ n, 1 ≤ U n → c ≤ a n)
    {β : ℝ} (hβ : 0 ≤ β) : ¬ Summable (fun n ↦ a n * Real.exp (β * U n)) := by
  intro hs
  obtain ⟨c, hc, hca⟩ := ha
  have hfreq : ∃ᶠ n in atTop, c ≤ a n * Real.exp (β * U n) := by
    refine (frequently_gt_of_not_bddAbove hU 1).mono fun n hn ↦ ?_
    have hcn := hca n hn.le
    calc c ≤ a n * 1 := by simpa using hcn
      _ ≤ a n * Real.exp (β * U n) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hβ (by linarith))) (hc.le.trans hcn)
  have hev : ∀ᶠ n in atTop, a n * Real.exp (β * U n) < c :=
    hs.tendsto_atTop_zero.eventually (gt_mem_nhds hc)
  obtain ⟨n, hge, hlt⟩ := (hfreq.and_eventually hev).exists
  exact (not_le_of_gt hlt) hge

/-- Under the canonical nonnegative weights `a_n = U_n`, if `U` is unbounded above
(`¬ BddAbove (Set.range U)`) and `β ≥ 0`, the partition sum `∑' n, U_n exp (β U_n)` diverges. -/
theorem not_summable_def4_nonneg_of_not_bddAbove {U : ℕ → ℝ} (hU : ¬ BddAbove (Set.range U))
    {β : ℝ} (hβ : 0 ≤ β) : ¬ Summable (fun n ↦ U n * Real.exp (β * U n)) :=
  not_summable_tilted_weight_of_not_bddAbove hU ⟨1, one_pos, fun _ hn ↦ hn⟩ hβ

/-- Existence of a finite partition sum for `U` unbounded above with positive weights on `1 ≤ U_n`
implies `β < 0`. -/
theorem beta_lt_zero_of_summable_tilted_of_not_bddAbove {a U : ℕ → ℝ}
    (hU : ¬ BddAbove (Set.range U)) (ha : ∃ c > 0, ∀ n, 1 ≤ U n → c ≤ a n) {β : ℝ}
    (hs : Summable (fun n ↦ a n * Real.exp (β * U n))) : β < 0 := by
  by_contra h
  exact not_summable_tilted_weight_of_not_bddAbove hU ha (not_lt.mp h) hs

/-- Any normalizable posterior proportional to `a_n exp (β U_n)` with `U` unbounded above forces
`β < 0`. -/
theorem beta_lt_zero_of_normalized_tilted_of_not_bddAbove {a U p : ℕ → ℝ}
    (hU : ¬ BddAbove (Set.range U)) (ha : ∃ c > 0, ∀ n, 1 ≤ U n → c ≤ a n) {β Z : ℝ}
    (hZ : 0 < Z) (hp_sum : Summable p) (hp : ∀ n, p n = a n * Real.exp (β * U n) / Z) :
    β < 0 :=
  beta_lt_zero_of_summable_tilted_of_not_bddAbove hU ha
    ((hp_sum.mul_right Z).congr fun n ↦ by rw [hp n, div_mul_cancel₀ _ hZ.ne'])

/-- Theorem 3 under unboundedness above (`¬ BddAbove (Set.range U)`): any normalizable posterior
proportional to `U_n exp (β U_n)` forces `β < 0`. -/
theorem beta_lt_zero_of_normalized_def4_of_not_bddAbove {U p : ℕ → ℝ}
    (hU : ¬ BddAbove (Set.range U)) {β Z : ℝ} (hZ : 0 < Z) (hp_sum : Summable p)
    (hp : ∀ n, p n = U n * Real.exp (β * U n) / Z) : β < 0 :=
  beta_lt_zero_of_normalized_tilted_of_not_bddAbove hU ⟨1, one_pos, fun _ hn ↦ hn⟩ hZ hp_sum hp

/-- If `U_n → +∞` and the weights `a_n` are eventually bounded below by a positive constant `c`,
the partition function diverges for every `β ≥ 0`. -/
theorem not_summable_tilted_weight_of_nonneg {a U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) (ha : ∃ c > 0, ∀ᶠ n in atTop, c ≤ a n)
    {β : ℝ} (hβ : 0 ≤ β) : ¬ Summable (fun n ↦ a n * Real.exp (β * U n)) := by
  intro hs; obtain ⟨c, hc, hca⟩ := ha
  have hge : ∀ᶠ n in atTop, c ≤ a n * Real.exp (β * U n) := by
    filter_upwards [hca, hU.eventually_ge_atTop 0] with n hcn hUn
    calc c ≤ a n * 1 := by simpa using hcn
      _ ≤ a n * Real.exp (β * U n) := mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hβ hUn)) (hc.le.trans hcn)
  exact hc.not_ge (ge_of_tendsto hs.tendsto_atTop_zero hge)

/-- Under the canonical nonnegative weights `a_n = U_n`, if `U_n → +∞` and `β ≥ 0`, the partition
function `∑' n, U_n exp (β U_n)` diverges. -/
theorem not_summable_def4_nonneg_of_nonneg {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    {β : ℝ} (hβ : 0 ≤ β) : ¬ Summable (fun n ↦ U n * Real.exp (β * U n)) :=
  not_summable_tilted_weight_of_nonneg hU ⟨1, one_pos, hU.eventually_ge_atTop 1⟩ hβ
/-- Existence of a finite partition sum for `U_n → +∞` with positive tail weights implies
`β < 0`. -/
theorem beta_lt_zero_of_summable_tilted {a U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (ha : ∃ c > 0, ∀ᶠ n in atTop, c ≤ a n) {β : ℝ}
    (hs : Summable (fun n ↦ a n * Real.exp (β * U n))) : β < 0 := by
  by_contra h; exact not_summable_tilted_weight_of_nonneg hU ha (not_lt.mp h) hs
/-- Any normalizable posterior proportional to `a_n exp (β U_n)` with `U_n → +∞` forces `β < 0`. -/
theorem beta_lt_zero_of_normalized_tilted {a U p : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (ha : ∃ c > 0, ∀ᶠ n in atTop, c ≤ a n) {β Z : ℝ} (hZ : 0 < Z)
    (hp_sum : Summable p) (hp : ∀ n, p n = a n * Real.exp (β * U n) / Z) : β < 0 :=
  beta_lt_zero_of_summable_tilted hU ha
    ((hp_sum.mul_right Z).congr fun n ↦ by rw [hp n, div_mul_cancel₀ _ hZ.ne'])
/-- Any normalizable posterior proportional to `U_n exp (β U_n)` with `U_n → +∞` forces
`β < 0`. -/
theorem beta_lt_zero_of_normalized_def4 {U p : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    {β Z : ℝ} (hZ : 0 < Z) (hp_sum : Summable p)
    (hp : ∀ n, p n = U n * Real.exp (β * U n) / Z) : β < 0 :=
  beta_lt_zero_of_normalized_tilted hU ⟨1, one_pos, hU.eventually_ge_atTop 1⟩ hZ hp_sum hp

/-- Finite-truncation divergence: for `U_n → +∞`, nonnegative `a_n` eventually bounded below by
`c > 0`, and `β ≥ 0`, the finite-$N$ tilted expected utility diverges to `+∞` as `N → ∞`. -/
theorem tendsto_finiteTilted_mean_atTop_of_nonneg {a U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) (ha_nonneg : ∀ n, 0 ≤ a n)
    (ha_lower : ∃ c > 0, ∀ᶠ n in atTop, c ≤ a n) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ ↦ ∑ k : Fin (N + 1),
        finiteTiltedProb (fun j : Fin (N + 1) ↦ a j) (fun j : Fin (N + 1) ↦ U j) β k * U k)
      atTop atTop := by
  let w : ℕ → ℝ := fun n ↦ a n * Real.exp (β * U n)
  let S : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range (N + 1), w n
  let T : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.range (N + 1), w n * U n
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ mul_nonneg (ha_nonneg n) (Real.exp_pos _).le
  simp_rw [show ∀ N : ℕ, (∑ k : Fin (N + 1), finiteTiltedProb (fun j : Fin (N + 1) ↦ a j)
      (fun j : Fin (N + 1) ↦ U j) β k * U k) = T N / S N from fun N ↦ by
    simp only [finiteTiltedProb_def, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [Fin.sum_univ_eq_sum_range (fun n ↦ w n * U n) (N + 1), Fin.sum_univ_eq_sum_range w (N + 1)]]
  obtain ⟨c, hc, hca⟩ := ha_lower; obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hca
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hU.eventually_ge_atTop 0)
  have hS_atTop : Tendsto S atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro B; obtain ⟨m, hm⟩ := exists_nat_gt (B / c)
    refine ⟨max K₁ K₂ + m, fun N hN ↦ ?_⟩
    have hsplit := (Finset.sum_range_add_sum_Ico w (show max K₁ K₂ ≤ N + 1 by omega)).symm
    have hIco : ((N + 1 - max K₁ K₂ : ℕ) : ℝ) * c ≤ ∑ n ∈ Finset.Ico (max K₁ K₂) (N + 1), w n := by
      rw [show ((N + 1 - max K₁ K₂ : ℕ) : ℝ) * c = ∑ _n ∈ Finset.Ico (max K₁ K₂) (N + 1), c by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]]
      exact Finset.sum_le_sum fun n hn ↦ by
        have hn' := (Finset.mem_Ico.mp hn).1
        simpa using mul_le_mul (hK₁ n (le_trans (le_max_left _ _) hn'))
          (Real.one_le_exp (mul_nonneg hβ (hK₂ n (le_trans (le_max_right _ _) hn'))))
          zero_le_one (ha_nonneg n)
    have hpre : 0 ≤ ∑ n ∈ Finset.range (max K₁ K₂), w n := Finset.sum_nonneg fun n _ ↦ hw_nn n
    change B ≤ S N
    linarith [(div_lt_iff₀ hc).mp hm, mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : m ≤ N + 1 - max K₁ K₂) :
        (m : ℝ) ≤ (N + 1 - max K₁ K₂ : ℕ)) hc.le]
  rw [Filter.tendsto_atTop_atTop]; intro M; let M' := max M 0 + 1
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hU.eventually_ge_atTop M')
  let S' := ∑ n ∈ Finset.range K, w n; let C := ∑ n ∈ Finset.range K, w n * U n
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hS_atTop.eventually_gt_atTop 0)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp ((tendsto_const_nhds.div_atTop hS_atTop :
    Tendsto (fun N ↦ (C - M' * S') / S N) atTop (𝓝 0)).eventually
      (Ici_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  refine ⟨max K (max N₁ N₂), fun N hN ↦ ?_⟩
  have hKN : K ≤ N + 1 := (le_trans (le_max_left _ _) hN).trans (Nat.le_succ N)
  have hSN := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
  have hsm := hN₂ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
  have hTsplit := (Finset.sum_range_add_sum_Ico (fun n ↦ w n * U n) hKN).symm
  have hSsplit := (Finset.sum_range_add_sum_Ico w hKN).symm
  have hTIco : M' * (S N - S') ≤ ∑ n ∈ Finset.Ico K (N + 1), w n * U n := by
    rw [show S N - S' = ∑ n ∈ Finset.Ico K (N + 1), w n by linarith, Finset.mul_sum]
    exact Finset.sum_le_sum fun n hn ↦ by
      rw [mul_comm M' (w n)]
      exact mul_le_mul_of_nonneg_left (hK n (Finset.mem_Ico.mp hn).1) (hw_nn n)
  have hlow : M' + (C - M' * S') / S N ≤ T N / S N := by
    rw [le_div_iff₀ hSN, add_mul, div_mul_cancel₀ _ hSN.ne']; linarith
  linarith [le_max_left M 0]

/-- Specialization of finite-truncation divergence to `a_n = U_n` when `U_n ≥ 0` and
`U_n → +∞`. -/
theorem tendsto_finiteTilted_def4_mean_atTop_of_nonneg {U : ℕ → ℝ}
    (hU : Tendsto U atTop atTop) (hU_nonneg : ∀ n, 0 ≤ U n) {β : ℝ} (hβ : 0 ≤ β) :
    Tendsto (fun N : ℕ ↦ ∑ k : Fin (N + 1),
        finiteTiltedProb (fun j : Fin (N + 1) ↦ U j) (fun j : Fin (N + 1) ↦ U j) β k * U k)
      atTop atTop :=
  tendsto_finiteTilted_mean_atTop_of_nonneg hU hU_nonneg ⟨1, one_pos, hU.eventually_ge_atTop 1⟩ hβ

end NegativeBetaTheorem

section ErrataCounterexamples

/-- Counterexample 1 (part 1): On `U_n = n + 1`, the infinite partition sum diverges for all
`β ≥ 0`. -/
theorem not_summable_stPetersburg_den_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    ¬ Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * Real.exp (β * ((n : ℝ) + 1))) :=
  not_summable_def4_nonneg_of_nonneg (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) hβ

/-- Counterexample 1 (part 2, `β = 0`): On `Fin (N + 1)` with `U_k = k + 1`, the largest-payoff
lottery `Fin.last N` has probability `2 / (N + 2)` at `β = 0`. -/
theorem stPetersburg_last_prob_zero (N : ℕ) :
    finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) 0 (Fin.last N) = 2 / ((N : ℝ) + 2) := by
  rw [finiteTiltedProb_zero]; simp only [Fin.val_last]
  have hsum : (∑ k : Fin (N + 1), ((k : ℝ) + 1)) = ((N : ℝ) + 1) * ((N : ℝ) + 2) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) + 1)]
    have hnat : 2 * ∑ k ∈ Finset.range (N + 1), (k + 1) = (N + 1) * (N + 2) := by
      induction N with | zero => simp | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
    linarith [show (2 : ℝ) * ∑ k ∈ Finset.range (N + 1), ((k : ℝ) + 1) =
      ((N : ℝ) + 1) * ((N : ℝ) + 2) by exact_mod_cast hnat]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [hsum]; field_simp

/-- At `β = 0`, the finite-$N$ largest-payoff probability tends to `0 ≠ 1`. -/
theorem tendsto_stPetersburg_last_prob_zero :
    Tendsto (fun N : ℕ ↦ finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) 0 (Fin.last N)) atTop (𝓝 0) := by
  simp_rw [stPetersburg_last_prob_zero]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem stPetersburg_last_prob_inv {β : ℝ} (N : ℕ) :
    (finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) β (Fin.last N))⁻¹ =
      ∑ m ∈ Finset.range (N + 1), (1 - (m : ℝ) / ((N : ℝ) + 1)) * (Real.exp (-β)) ^ m := by
  rw [finiteTiltedProb_def, inv_div, Fin.val_last, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (β * ((k : ℝ) + 1))), Finset.sum_div,
    ← Finset.sum_range_reflect
      (fun m ↦ (1 - (m : ℝ) / ((N : ℝ) + 1)) * (Real.exp (-β)) ^ m) (N + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcast : ((N - k : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) := Nat.cast_sub hk'
  have hexp : (Real.exp (-β)) ^ (N - k) =
      Real.exp (β * ((k : ℝ) + 1)) / Real.exp (β * ((N : ℝ) + 1)) := by
    rw [← Real.exp_nat_mul, hcast, ← Real.exp_sub]; congr 1; ring
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [show N + 1 - 1 - k = N - k by omega, hexp, hcast]; field_simp; ring

/-- Counterexample 1 (part 3): For all `N ≥ 1` and any `β : ℝ`, `p_N(Fin.last N)` is strictly
bounded away from `1` by `(1 + Real.exp (-β) / 2)⁻¹ < 1`. -/
theorem stPetersburg_last_prob_lt_one (β : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) β (Fin.last N) ≤ (1 + Real.exp (-β) / 2)⁻¹ ∧
      (1 + Real.exp (-β) / 2)⁻¹ < 1 := by
  have hr_pos := Real.exp_pos (-β)
  refine ⟨?_, inv_lt_one_of_one_lt₀ (by linarith)⟩
  rw [← inv_le_inv₀ (by positivity)
    (finiteTiltedProb_pos (fun k ↦ by positivity) (by positivity) _ β),
    inv_inv, stPetersburg_last_prob_inv]
  have h01 : ∑ m ∈ ({0, 1} : Finset ℕ),
      (1 - (m : ℝ) / ((N : ℝ) + 1)) * (Real.exp (-β)) ^ m ≤
      ∑ m ∈ Finset.range (N + 1), (1 - (m : ℝ) / ((N : ℝ) + 1)) * (Real.exp (-β)) ^ m :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [Finset.mem_range]; rcases hm with rfl | rfl <;> omega) fun m hm _ ↦ mul_nonneg
      (sub_nonneg.mpr ((div_le_one (by positivity : (0 : ℝ) < N + 1)).mpr
        (by exact_mod_cast (Finset.mem_range.mp hm).le))) (pow_nonneg hr_pos.le _)
  have htwo : 1 + Real.exp (-β) / 2 ≤ ∑ m ∈ ({0, 1} : Finset ℕ),
      (1 - (m : ℝ) / ((N : ℝ) + 1)) * (Real.exp (-β)) ^ m := by
    rw [Finset.sum_pair (by norm_num)]
    simp only [Nat.cast_zero, zero_div, sub_zero, pow_zero, mul_one, Nat.cast_one, pow_one]
    have h2 : (2 : ℝ) ≤ N + 1 := by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
    have hhalf : (1 : ℝ) / 2 ≤ 1 - 1 / ((N : ℝ) + 1) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h2]
    linarith [mul_le_mul_of_nonneg_right hhalf hr_pos.le]
  exact htwo.trans h01

/-- Counterexample 1 (part 4, `β > 0`): As `N → ∞`, `p_N(Fin.last N)` converges to
`1 - Real.exp (-β) < 1`, refuting `p(L_max) = 1` in the proof of the negative-`β` theorem. -/
theorem tendsto_stPetersburg_last_prob_of_pos {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun N : ℕ ↦ finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) β (Fin.last N)) atTop (𝓝 (1 - Real.exp (-β))) := by
  have hr_lt : Real.exp (-β) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hβ)
  have h1 := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hr_lt).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hs_lin : Summable (fun m : ℕ ↦ (m : ℝ) * (Real.exp (-β)) ^ m) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hβ).congr fun m ↦ by
      rw [pow_one, mul_comm (-β), Real.exp_nat_mul]
  have h2 : Tendsto (fun N : ℕ ↦ (∑ m ∈ Finset.range (N + 1), (m : ℝ) * (Real.exp (-β)) ^ m) /
      ((N : ℝ) + 1)) atTop (𝓝 0) :=
    (hs_lin.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hinv : Tendsto (fun N : ℕ ↦ (finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
      (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) β (Fin.last N))⁻¹) atTop
      (𝓝 (1 - Real.exp (-β))⁻¹) := by
    simp_rw [show ∀ N : ℕ, (finiteTiltedProb (fun k : Fin (N + 1) ↦ (k : ℝ) + 1)
        (fun k : Fin (N + 1) ↦ (k : ℝ) + 1) β (Fin.last N))⁻¹ =
        (∑ m ∈ Finset.range (N + 1), (Real.exp (-β)) ^ m) -
          (∑ m ∈ Finset.range (N + 1), (m : ℝ) * (Real.exp (-β)) ^ m) / ((N : ℝ) + 1)
      from fun N ↦ by rw [stPetersburg_last_prob_inv]; simp_rw [sub_mul, Finset.sum_sub_distrib,
        div_mul_eq_mul_div, one_mul, ← Finset.sum_div]]
    simpa using h1.sub h2
  simpa only [inv_inv] using hinv.inv₀ (inv_ne_zero (sub_ne_zero.mpr hr_lt.ne'))

private theorem def4_neg_zero_mul {U : ℕ → ℝ} (hU : ∀ n, U n < 0) (n : ℕ) :
    infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U 0 n * U n = -(∑' k, |U k|⁻¹)⁻¹ := by
  rw [def4_neg hU]; simp only [zero_mul, Real.exp_zero, mul_one]
  rw [div_mul_eq_mul_div, show |U n|⁻¹ * U n = -1 by rw [abs_of_neg (hU n)]; field_simp [(hU n).ne],
    neg_div, one_div]

/-- Counterexample 2 (general obstruction at `β = 0`): for any sequence with `U_n < 0`,
even when the partition sum `∑' n, |U_n|⁻¹` converges, the global mean at `β = 0` diverges. -/
theorem not_summable_def4_neg_mean_at_zero {U : ℕ → ℝ} (hU : ∀ n, U n < 0)
    (hs : Summable (fun n ↦ |U n|⁻¹)) :
    ¬ Summable (fun n ↦ infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U 0 n * U n) := by
  intro hmean; simp_rw [def4_neg_zero_mul hU] at hmean
  have hZpos : 0 < ∑' k, |U k|⁻¹ := lt_of_lt_of_le (inv_pos.mpr (abs_pos.mpr (hU 0).ne))
    (hs.le_tsum 0 fun k _ ↦ inv_nonneg.mpr (abs_nonneg _))
  exact (neg_ne_zero.mpr (inv_ne_zero hZpos.ne'))
    (tendsto_nhds_unique tendsto_const_nhds hmean.tendsto_atTop_zero)

/-- Concrete witness sequence `U_n = -(n + 1)^2` for Counterexample 2: summability of the
partition function at `β = 0`. -/
theorem summable_stPetersburg_neg_counterexample_den :
    Summable (fun n : ℕ ↦
      canonicalAttribute (-((n : ℝ) + 1) ^ 2) * Real.exp (0 * (-((n : ℝ) + 1) ^ 2))) := by
  have hs : Summable (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹) := by
    exact_mod_cast (summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1).mpr
      (Real.summable_nat_pow_inv.mpr (by norm_num))
  refine hs.congr fun n ↦ ?_
  rw [canonicalAttribute_of_neg (neg_lt_zero.mpr (sq_pos_of_pos (by positivity))),
    abs_neg, abs_of_nonneg (sq_nonneg _), zero_mul, Real.exp_zero, mul_one]

/-- Genuine `PMF ℕ` inhabited by Counterexample 2 (`U_n = -(n + 1)^2`) at `β = 0`. -/
noncomputable def stPetersburgNegCounterexamplePMF : PMF ℕ :=
  infiniteTiltedPMF (a := fun k : ℕ ↦ canonicalAttribute (-((k : ℝ) + 1) ^ 2))
    (U := fun k : ℕ ↦ -((k : ℝ) + 1) ^ 2) (β := 0)
    (fun k ↦ by
      rw [canonicalAttribute_of_neg (neg_lt_zero.mpr (sq_pos_of_pos (by positivity)))]; positivity)
    ⟨0, by rw [canonicalAttribute_of_neg (neg_lt_zero.mpr (sq_pos_of_pos (by norm_num)))]; norm_num⟩
    summable_stPetersburg_neg_counterexample_den

@[simp]
theorem stPetersburgNegCounterexamplePMF_apply (n : ℕ) :
    stPetersburgNegCounterexamplePMF n =
      ENNReal.ofReal
        (infiniteTiltedProb (fun k : ℕ ↦ canonicalAttribute (-((k : ℝ) + 1) ^ 2))
          (fun k : ℕ ↦ -((k : ℝ) + 1) ^ 2) 0 n) := by
  rfl

/-- Explicit divergence of the partial expected utilities on `U_n = -(n + 1)^2` at `β = 0`,
refuting sufficiency of `β ≥ 0` in the remark after the negative-`β` theorem. -/
theorem stPetersburg_neg_counterexample_mean_tendsto_atBot :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
      infiniteTiltedProb (fun k ↦ canonicalAttribute (-((k : ℝ) + 1) ^ 2))
        (fun k ↦ -((k : ℝ) + 1) ^ 2) 0 n * (-((n : ℝ) + 1) ^ 2)) atTop atBot := by
  let U : ℕ → ℝ := fun k ↦ -((k : ℝ) + 1) ^ 2
  have hU : ∀ n, U n < 0 := fun n ↦ neg_lt_zero.mpr (sq_pos_of_pos (by positivity))
  have hs : Summable (fun n ↦ |U n|⁻¹) := by
    simpa [U, canonicalAttribute_of_neg (hU _)] using summable_stPetersburg_neg_counterexample_den
  have hZpos : 0 < ∑' k, |U k|⁻¹ := lt_of_lt_of_le (inv_pos.mpr (abs_pos.mpr (hU 0).ne))
    (hs.le_tsum 0 fun k _ ↦ inv_nonneg.mpr (abs_nonneg _))
  simp_rw [show ∀ n, infiniteTiltedProb (fun k ↦ canonicalAttribute (-((k : ℝ) + 1) ^ 2))
      (fun k ↦ -((k : ℝ) + 1) ^ 2) 0 n * (-((n : ℝ) + 1) ^ 2) = -(∑' k, |U k|⁻¹)⁻¹ from
    fun n ↦ def4_neg_zero_mul hU n]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg]
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hZpos))

/-- If `U_n < 0` for all `n` and `β < 0`, the partition sum `∑' n, |U_n|⁻¹ * exp (β * U_n)`
diverges because each summand is bounded below by `-β > 0`. -/
theorem not_summable_def4_neg_of_beta_neg {U : ℕ → ℝ} (hU : ∀ n, U n < 0)
    {β : ℝ} (hβ : β < 0) : ¬ Summable (fun n ↦ |U n|⁻¹ * Real.exp (β * U n)) := by
  intro hs
  have hge : ∀ n : ℕ, -β ≤ |U n|⁻¹ * Real.exp (β * U n) := fun n ↦ by
    have hUn : 0 < |U n| := abs_pos.mpr (hU n).ne
    have hexp : (-β) * |U n| ≤ Real.exp (β * U n) := by
      have h1 : (-β) * |U n| ≤ (-β) * |U n| + 1 := le_add_of_nonneg_right zero_le_one
      have h2 := Real.add_one_le_exp ((-β) * |U n|)
      rw [abs_of_neg (hU n)] at h1 h2 ⊢
      have heq : (-β) * (-U n) = β * U n := by ring
      rw [heq] at h2
      linarith
    calc -β = |U n|⁻¹ * ((-β) * |U n|) := by field_simp [hUn.ne']
      _ ≤ |U n|⁻¹ * Real.exp (β * U n) :=
        mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hUn.le)
  have hneg : 0 < -β := neg_pos.mpr hβ
  exact hneg.not_ge (ge_of_tendsto hs.tendsto_atTop_zero (Filter.Eventually.of_forall hge))

/-- Normalizability of Eq. (20) (`p_n = |U_n|⁻¹ * exp (β * U_n) / Z` with `Z > 0`) for negative
utilities `U_n < 0` forces `0 ≤ β`. -/
theorem beta_nonneg_of_normalized_def4_neg {U p : ℕ → ℝ} (hU : ∀ n, U n < 0)
    {β Z : ℝ} (hZ : 0 < Z) (hp_sum : Summable p)
    (hp : ∀ n, p n = |U n|⁻¹ * Real.exp (β * U n) / Z) : 0 ≤ β := by
  by_contra h
  exact not_summable_def4_neg_of_beta_neg hU (not_le.mp h)
    ((hp_sum.mul_right Z).congr fun n ↦ by rw [hp n, div_mul_cancel₀ _ hZ.ne'])

/-- Sharp repair of the Remark after Theorem 3: for negative utilities `U_n < 0` under Eq. (20),
normalizability together with a finite global mean (condition (13)) forces strict `0 < β`. -/
theorem beta_pos_of_normalized_def4_neg_and_mean {U p : ℕ → ℝ} (hU : ∀ n, U n < 0)
    {β Z : ℝ} (hZ : 0 < Z) (hp_sum : Summable p)
    (hmean : Summable (fun n ↦ p n * U n))
    (hp : ∀ n, p n = |U n|⁻¹ * Real.exp (β * U n) / Z) : 0 < β := by
  have hnn : 0 ≤ β := beta_nonneg_of_normalized_def4_neg hU hZ hp_sum hp
  refine lt_of_le_of_ne hnn (Ne.symm ?_)
  rintro rfl
  have hconst : ∀ n, p n * U n = -(Z⁻¹) := fun n ↦ by
    rw [hp n, zero_mul, Real.exp_zero, mul_one, div_mul_eq_mul_div,
      show |U n|⁻¹ * U n = -1 by
        rw [abs_of_neg (hU n), inv_neg, neg_mul, inv_mul_cancel₀ (hU n).ne],
      neg_div, one_div]
  simp_rw [hconst] at hmean
  exact (neg_ne_zero.mpr (inv_ne_zero hZ.ne'))
    (tendsto_nhds_unique tendsto_const_nhds hmean.tendsto_atTop_zero)

/-- `infiniteTiltedProb` form of the strict `0 < β` necessity for negative utilities `U_n < 0`. -/
theorem beta_pos_of_infiniteTiltedProb_def4_neg {U : ℕ → ℝ} (hU : ∀ n, U n < 0) {β : ℝ}
    (hs : Summable (fun n ↦ canonicalAttribute (U n) * Real.exp (β * U n)))
    (hmean : Summable
      (fun n ↦ infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U β n * U n)) :
    0 < β := by
  have hZpos : 0 < ∑' k, |U k|⁻¹ * Real.exp (β * U k) := by
    have hs' : Summable (fun n ↦ |U n|⁻¹ * Real.exp (β * U n)) :=
      hs.congr fun n ↦ by rw [canonicalAttribute_of_neg (hU n)]
    exact tsum_infinite_tilted_pos (fun k ↦ inv_nonneg.mpr (abs_nonneg _))
      ⟨0, inv_pos.mpr (abs_pos.mpr (hU 0).ne)⟩ hs'
  have hp_sum : Summable (infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U β) :=
    hs.div_const _
  exact beta_pos_of_normalized_def4_neg_and_mean hU hZpos hp_sum hmean fun n ↦ def4_neg hU β n

/-- Non-vacuity witness for `beta_pos_of_normalized_def4_neg_and_mean`: on `U_n = -(n + 1)`
(which satisfies `U_n < 0` and `¬ BddBelow (Set.range U)`) with `β = 1`, Eq. (20) yields a
normalizable distribution with finite global mean. -/
theorem beta_pos_def4_neg_nonvacuous_witness :
    let U : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1)
    let β : ℝ := 1
    (∀ n, U n < 0) ∧
      ¬ BddBelow (Set.range U) ∧
      Summable (fun n ↦ canonicalAttribute (U n) * Real.exp (β * U n)) ∧
      Summable (fun n ↦ infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U β n * U n) ∧
      0 < β := by
  let U : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1)
  have hU : ∀ n, U n < 0 := fun n ↦ neg_lt_zero.mpr (by positivity)
  have hUnbdd : ¬ BddBelow (Set.range U) := by
    rintro ⟨B, hB⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-B)
    have hle : B ≤ U n := hB ⟨n, rfl⟩
    dsimp [U] at hle
    linarith
  have hgeom : Summable (fun n : ℕ ↦ (Real.exp (-1)) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have hexp : Summable (fun n : ℕ ↦ Real.exp (1 * U n)) := by
    refine (hgeom.mul_left (Real.exp (-1))).congr fun n ↦ ?_
    dsimp [U]
    rw [one_mul, neg_add, Real.exp_add, mul_comm (Real.exp (-1)), ← Real.exp_nat_mul]
    congr 1; ring_nf
  have hden : Summable (fun n ↦ canonicalAttribute (U n) * Real.exp (1 * U n)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by
      rw [canonicalAttribute_of_neg (hU n)]; positivity) (Real.exp_pos _).le) (fun n ↦ ?_) hexp
    rw [canonicalAttribute_of_neg (hU n)]
    have hle1 : |U n|⁻¹ ≤ 1 := by
      rw [abs_of_neg (hU n)]
      have hge1 : (1 : ℝ) ≤ -U n := by dsimp [U]; linarith
      exact inv_le_one_of_one_le₀ hge1
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
  have hmean : Summable
      (fun n ↦ infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U 1 n * U n) := by
    have hrew : ∀ n, infiniteTiltedProb (fun k ↦ canonicalAttribute (U k)) U 1 n * U n =
        -(∑' k, |U k|⁻¹ * Real.exp (1 * U k))⁻¹ * Real.exp (1 * U n) := fun n ↦ by
      rw [def4_neg hU, div_mul_eq_mul_div, mul_assoc, mul_comm (Real.exp (1 * U n)) (U n),
        ← mul_assoc, show |U n|⁻¹ * U n = -1 by
          rw [abs_of_neg (hU n), inv_neg, neg_mul, inv_mul_cancel₀ (hU n).ne]]
      ring
    simp_rw [hrew]
    exact hexp.mul_left _
  exact ⟨hU, hUnbdd, hden, hmean, zero_lt_one⟩

end ErrataCounterexamples

end Papers.arxiv_2111_14635
