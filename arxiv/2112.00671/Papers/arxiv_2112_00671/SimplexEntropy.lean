module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damián G. Hernández, Inés Samengo,
   "Inferring a property of a large system from a small number of samples", arXiv:2112.00671
   (v1), https://arxiv.org/abs/2112.00671, DOI: https://doi.org/10.3390/e24010125. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2112_00671.MaxEntPrior
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.Distributions.Dirichlet.Support

/-!
# Shannon Entropy Estimation on the Probability Simplex

This module formalizes Section 3.3 (`sec:entropia`, Eqs. 27–29) of Damián G. Hernández and Inés
Samengo, *Inferring a property of a large system from a small number of samples*
(`arXiv:2112.00671v1`), together with an unconditional joint non-vacuity witness theorem for the
inference framework.

## Main declarations

- `simplexMeasure`: Uniform reference measure on the `(k - 1)`-simplex in
  `EuclideanSpace ℝ (Fin k)` via `Dirichlet(1, ..., 1)`.
- `simplexEntropy`, `simplexEntropy_eq_neg_sum_mul_log`,
  `simplexEntropy_eq_pmfShannonEntropyReal`, `simplexEntropy_nonneg_of_mem_simplex`,
  `simplexEntropy_le_log_of_mem_simplex`: Shannon entropy `H(q) = -∑_x q_x log q_x` (Eq. 27 /
  `eq21:entropydef`) and its bounds `0 ≤ H(q) ≤ log k`.
- `integrableExpSet_simplexEntropy_eq_univ`, `exp_mul_simplexEntropy_eq_prod`,
  `maxEntPrior_simplexEntropy_eq_withDensity`: Maximum-entropy exponential prior on the simplex
  `p(q | β) ∝ exp(β H(q)) = ∏_x q_x^{-β q_x}` (Eq. 28 / `eq22:priorqEntropy`).
- `simplexMultinomialLikelihood`, `exp_mul_simplexEntropy_mul_likelihood_eq_prod`,
  `posteriorPartition_simplexEntropy_eq_integral`,
  `integrableExpSet_simplexEntropy_weighted_eq_univ`,
  `maxEntPosterior_simplexEntropy_eq_withDensity`: Multinomial posterior on the simplex
  `p(q | n, β) ∝ ∏_x q_x^{n_x - β q_x}` (Eq. 29 / `eq23:posteriorqEntropy`).
- `relDiffEntropy_le_maxEntPrior_simplexEntropy`,
  `hasDerivAt_log_posteriorPartition_simplexEntropy`, and
  `memberPosteriorMean_eq_priorMean_of_isLocalMax_simplexEntropy`: Maximum-entropy variational
  optimality, first cumulant derivative, and MAP hyperparameter equilibrium on the simplex.
- `exists_nondegenerate_inference_system`: Unconditional joint non-vacuity witness theorem on the
  3-state probability simplex.

## Source correspondence

- Section 3.3 (`eq21:entropydef`): `simplexEntropy`, `simplexEntropy_eq_neg_sum_mul_log`,
  `simplexEntropy_eq_pmfShannonEntropyReal`, `simplexEntropy_nonneg_of_mem_simplex`,
  `simplexEntropy_le_log_of_mem_simplex`.
- Section 3.3 (`eq22:priorqEntropy`): `exp_mul_simplexEntropy_eq_prod`,
  `maxEntPrior_simplexEntropy_eq_withDensity`.
- Section 3.3 (`eq23:posteriorqEntropy`): `exp_mul_simplexEntropy_mul_likelihood_eq_prod`,
  `posteriorPartition_simplexEntropy_eq_integral`, `maxEntPosterior_simplexEntropy_eq_withDensity`,
  `relDiffEntropy_le_maxEntPrior_simplexEntropy`,
  `hasDerivAt_log_posteriorPartition_simplexEntropy`,
  `memberPosteriorMean_eq_priorMean_of_isLocalMax_simplexEntropy`.

## Formalization Notes

None for Section 3.3.
-/

public section

namespace Papers.arxiv_2112_00671

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal Topology

section SimplexEntropy

private lemma continuous_finset_sum' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_prod' {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Canonical uniform reference measure on the `(k - 1)`-dimensional probability simplex in
`EuclideanSpace ℝ (Fin k)`, instantiated as `Dirichlet(1, ..., 1)`. -/
noncomputable def simplexMeasure (k : ℕ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  TauCeti.Probability.dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ))

/-- Definitional unfolding of `simplexMeasure`. -/
theorem simplexMeasure_def (k : ℕ) :
    simplexMeasure k = TauCeti.Probability.dirichletMeasure (fun _ : Fin k ↦ (1 : ℝ)) := by rfl

/-- For `k > 0`, `simplexMeasure k` is a probability measure. -/
instance isProbabilityMeasure_simplexMeasure (k : ℕ) [NeZero k] :
    IsProbabilityMeasure (simplexMeasure k) := by
  rw [simplexMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_dirichletMeasure fun _ ↦ zero_lt_one

/-- Almost every point under `simplexMeasure k` has strictly positive coordinates. -/
theorem ae_pos_simplexMeasure (k : ℕ) :
    ∀ᵐ q ∂(simplexMeasure k), ∀ x : Fin k, 0 < q x := by
  rw [simplexMeasure_def]
  exact TauCeti.Probability.ae_pos_dirichletMeasure

/-- Almost every point under `simplexMeasure k` has coordinates summing to `1`. -/
theorem ae_sum_eq_one_simplexMeasure (k : ℕ) :
    ∀ᵐ q ∂(simplexMeasure k), ∑ x : Fin k, q x = 1 := by
  rw [simplexMeasure_def]
  exact TauCeti.Probability.ae_sum_eq_one_dirichletMeasure

private lemma ae_nonneg_simplexMeasure (k : ℕ) :
    ∀ᵐ q ∂(simplexMeasure k), ∀ x : Fin k, 0 ≤ q x :=
  (ae_pos_simplexMeasure k).mono fun _ hq x ↦ (hq x).le

private lemma ae_mem_simplex_simplexMeasure (k : ℕ) :
    ∀ᵐ q ∂(simplexMeasure k), (∀ x : Fin k, 0 ≤ q x) ∧ ∑ x : Fin k, q x = 1 :=
  (ae_nonneg_simplexMeasure k).and (ae_sum_eq_one_simplexMeasure k)

/-- Shannon entropy `H(q) = -∑_x q_x log q_x` on `EuclideanSpace ℝ (Fin k)` (Eq. 27 /
`eq21:entropydef`). -/
noncomputable def simplexEntropy (k : ℕ) (q : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ x : Fin k, Real.negMulLog (q x)

/-- Definitional unfolding of `simplexEntropy`. -/
theorem simplexEntropy_def (k : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    simplexEntropy k q = ∑ x : Fin k, Real.negMulLog (q x) := by rfl

/-- Continuity of `simplexEntropy k` on `EuclideanSpace ℝ (Fin k)`. -/
theorem continuous_simplexEntropy (k : ℕ) : Continuous (simplexEntropy k) := by
  have h : simplexEntropy k = fun q : EuclideanSpace ℝ (Fin k) ↦
      ∑ x : Fin k, Real.negMulLog (q x) := funext (simplexEntropy_def k)
  rw [h]
  exact continuous_finset_sum' Finset.univ _ fun x _ ↦
    Real.continuous_negMulLog.comp
      ((continuous_apply x).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous)

/-- Negative sum-of-logs formula `H(q) = -∑_x q_x log q_x` (Eq. 27). -/
theorem simplexEntropy_eq_neg_sum_mul_log (k : ℕ) (q : EuclideanSpace ℝ (Fin k)) :
    simplexEntropy k q = -∑ x : Fin k, q x * Real.log (q x) := by
  simp only [simplexEntropy_def, Real.negMulLog, neg_mul, Finset.sum_neg_distrib]

/-- Bridge between `simplexEntropy` and canonical `InformationTheory.pmfShannonEntropyReal`. -/
theorem simplexEntropy_eq_pmfShannonEntropyReal {k : ℕ} (p : PMF (Fin k)) :
    simplexEntropy k ((EuclideanSpace.equiv (Fin k) ℝ).symm fun x ↦ (p x).toReal) =
      pmfShannonEntropyReal p := by
  simp [simplexEntropy_def, pmfShannonEntropyReal_def]

/-- Nonnegativity of `simplexEntropy k q` on the probability simplex. -/
theorem simplexEntropy_nonneg_of_mem_simplex {k : ℕ} {q : EuclideanSpace ℝ (Fin k)}
    (hq0 : ∀ x : Fin k, 0 ≤ q x) (hsum : ∑ x : Fin k, q x = 1) :
    0 ≤ simplexEntropy k q := by
  rw [simplexEntropy_def]
  refine Finset.sum_nonneg fun x _ ↦ Real.negMulLog_nonneg (hq0 x) ?_
  calc q x ≤ ∑ y : Fin k, q y := Finset.single_le_sum (fun y _ ↦ hq0 y) (Finset.mem_univ x)
    _ = 1 := hsum

/-- Maximum-entropy upper bound `H(q) ≤ log k` on the probability simplex. -/
theorem simplexEntropy_le_log_of_mem_simplex {k : ℕ} {q : EuclideanSpace ℝ (Fin k)}
    (hq0 : ∀ x : Fin k, 0 ≤ q x) (hsum : ∑ x : Fin k, q x = 1) :
    simplexEntropy k q ≤ Real.log k := by
  let p : PMF (Fin k) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (q x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hq0 x, hsum, ENNReal.ofReal_one])
  have hp_eq : simplexEntropy k q = pmfShannonEntropyReal p := by
    rw [simplexEntropy_def, pmfShannonEntropyReal_def]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [p, ENNReal.toReal_ofReal (hq0 x)]
  rw [hp_eq]
  simpa using pmfShannonEntropyReal_le_log_card p

/-- The exponential integrability domain of `simplexEntropy k` under `simplexMeasure k` is all of
`ℝ` (for `k > 0`). -/
theorem integrableExpSet_simplexEntropy_eq_univ (k : ℕ) [NeZero k] :
    integrableExpSet (simplexEntropy k) (simplexMeasure k) = Set.univ := by
  ext β
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine Integrable.of_bound
    ((continuous_simplexEntropy k).measurable.const_mul β).exp.aestronglyMeasurable
    (Real.exp (|β| * Real.log k)) ?_
  filter_upwards [ae_mem_simplex_simplexMeasure k] with q ⟨hq0, hsum⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  refine Real.exp_le_exp.mpr ?_
  have hnn : 0 ≤ simplexEntropy k q := simplexEntropy_nonneg_of_mem_simplex hq0 hsum
  have hle : simplexEntropy k q ≤ Real.log k := simplexEntropy_le_log_of_mem_simplex hq0 hsum
  have habs : |simplexEntropy k q| ≤ Real.log k := abs_le.mpr ⟨by linarith, hle⟩
  calc β * simplexEntropy k q ≤ |β * simplexEntropy k q| := le_abs_self _
    _ = |β| * |simplexEntropy k q| := abs_mul _ _
    _ ≤ |β| * Real.log k := mul_le_mul_of_nonneg_left habs (abs_nonneg β)

private lemma mem_integrableExpSet_simplexEntropy (k : ℕ) [NeZero k] (β : ℝ) :
    Integrable (fun q ↦ Real.exp (β * simplexEntropy k q)) (simplexMeasure k) := by
  have h : β ∈ integrableExpSet (simplexEntropy k) (simplexMeasure k) := by
    rw [integrableExpSet_simplexEntropy_eq_univ k]; trivial
  exact h

/-- Product-power formula `exp(β H(q)) = ∏_x q_x^{-β q_x}` on the simplex (Eq. 28). -/
theorem exp_mul_simplexEntropy_eq_prod {k : ℕ} {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ x : Fin k, 0 ≤ q x) (β : ℝ) :
    Real.exp (β * simplexEntropy k q) = ∏ x : Fin k, (q x) ^ (-β * q x) := by
  rw [simplexEntropy_eq_neg_sum_mul_log, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    Real.exp_sum]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hq x) with hx0 | hx_pos
  · simp [← hx0]
  · rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring

/-- Explicit density representation of the maximum-entropy prior for Shannon entropy on the simplex
(Eq. 28 / `eq22:priorqEntropy`). -/
theorem maxEntPrior_simplexEntropy_eq_withDensity (k : ℕ) (β : ℝ) :
    maxEntPrior (simplexMeasure k) (simplexEntropy k) β =
      (simplexMeasure k).withDensity fun q ↦ ENNReal.ofReal
        ((∏ x : Fin k, (q x) ^ (-β * q x)) /
          priorPartition (simplexMeasure k) (simplexEntropy k) β) := by
  ext s hs
  rw [maxEntPrior_def, tilted_apply' _ _ hs, withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_nonneg_simplexMeasure k] with q hq
  rw [exp_mul_simplexEntropy_eq_prod hq β, priorPartition_eq_integral]

/-- Multinomial likelihood `∏_x q_x^{n_x}` on `EuclideanSpace ℝ (Fin k)`. -/
def simplexMultinomialLikelihood {k : ℕ} (n : Fin k → ℕ)
    (q : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∏ x : Fin k, (q x) ^ (n x)

/-- Definitional unfolding of `simplexMultinomialLikelihood`. -/
theorem simplexMultinomialLikelihood_def {k : ℕ} (n : Fin k → ℕ)
    (q : EuclideanSpace ℝ (Fin k)) :
    simplexMultinomialLikelihood n q = ∏ x : Fin k, (q x) ^ (n x) := by rfl

private lemma continuous_simplexMultinomialLikelihood {k : ℕ} (n : Fin k → ℕ) :
    Continuous (simplexMultinomialLikelihood n) := by
  have h : simplexMultinomialLikelihood n = fun q : EuclideanSpace ℝ (Fin k) ↦
      ∏ x : Fin k, (q x) ^ (n x) := funext (simplexMultinomialLikelihood_def n)
  rw [h]
  exact continuous_finset_prod' Finset.univ _ fun x _ ↦
    ((continuous_apply x).comp (EuclideanSpace.equiv (Fin k) ℝ).continuous).pow (n x)

private lemma simplexMultinomialLikelihood_nonneg {k : ℕ} (n : Fin k → ℕ)
    {q : EuclideanSpace ℝ (Fin k)} (hq : ∀ x : Fin k, 0 ≤ q x) :
    0 ≤ simplexMultinomialLikelihood n q :=
  Finset.prod_nonneg fun x _ ↦ pow_nonneg (hq x) _

private lemma simplexMultinomialLikelihood_le_one {k : ℕ} (n : Fin k → ℕ)
    {q : EuclideanSpace ℝ (Fin k)} (hq0 : ∀ x : Fin k, 0 ≤ q x)
    (hsum : ∑ x : Fin k, q x = 1) :
    simplexMultinomialLikelihood n q ≤ 1 := by
  rw [simplexMultinomialLikelihood_def]
  refine (Finset.prod_induction (f := fun x : Fin k ↦ q x ^ n x)
    (p := fun a : ℝ ↦ 0 ≤ a ∧ a ≤ 1)
    (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
    ⟨zero_le_one, le_rfl⟩ fun x _ ↦ ⟨pow_nonneg (hq0 x) _, pow_le_one₀ (hq0 x) ?_⟩).2
  calc q x ≤ ∑ y : Fin k, q y := Finset.single_le_sum (fun y _ ↦ hq0 y) (Finset.mem_univ x)
    _ = 1 := hsum

private lemma measure_pos_of_mem_support_of_isOpen {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {x : X} (hx : x ∈ μ.support)
    {U : Set X} (hU : IsOpen U) (hxU : x ∈ U) : 0 < μ U := by
  by_contra hle
  have h0 : μ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hev : ∀ᶠ u in (𝓝 x).smallSets, ¬ (0 < μ u) :=
    (Filter.eventually_smallSets_subset.mpr (hU.mem_nhds hxU)).mono
      fun u hu ↦ not_lt.mpr ((measure_mono hu).trans_eq h0)
  exact (Measure.mem_support_iff.mp hx) hev

private lemma weightedBaseMeasure_simplex_ne_zero {k : ℕ} [NeZero k] (n : Fin k → ℕ) :
    weightedBaseMeasure (simplexMeasure k) (simplexMultinomialLikelihood n) ≠ 0 := by
  intro h0
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let q₀ : EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm fun _ ↦ (k : ℝ)⁻¹
  have hq₀_supp : q₀ ∈ (simplexMeasure k).support := by
    rw [simplexMeasure_def, TauCeti.Probability.support_dirichletMeasure fun _ ↦ zero_lt_one,
      Set.mem_preimage, Convexity.StdSimplex.range_toFun_comp_weights]
    constructor
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro i; simp [q₀, hk_pos.le]
    · simp only [Set.mem_ofPred_eq]
      have hsum : ∑ x : Fin k, q₀.ofLp x = 1 := by simp [q₀, mul_inv_cancel₀ hk_pos.ne']
      exact hsum
  have hL_pos : 0 < simplexMultinomialLikelihood n q₀ := by
    rw [simplexMultinomialLikelihood_def]
    exact Finset.prod_pos fun x _ ↦ pow_pos (by simp [q₀, hk_pos]) _
  let c : ℝ := simplexMultinomialLikelihood n q₀ / 2
  have hc_pos : 0 < c := half_pos hL_pos
  let U : Set (EuclideanSpace ℝ (Fin k)) := {q | c < simplexMultinomialLikelihood n q}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_simplexMultinomialLikelihood n)
  have hq₀_U : q₀ ∈ U := by change c < simplexMultinomialLikelihood n q₀; dsimp only [c]; linarith
  have hU_pos : 0 < simplexMeasure k U :=
    measure_pos_of_mem_support_of_isOpen hq₀_supp hU_open hq₀_U
  have hwt_pos : 0 < weightedBaseMeasure (simplexMeasure k) (simplexMultinomialLikelihood n) U := by
    rw [weightedBaseMeasure_def, withDensity_apply _ hU_open.measurableSet]
    have hconst : ENNReal.ofReal c * simplexMeasure k U =
        ∫⁻ _q in U, ENNReal.ofReal c ∂(simplexMeasure k) := by rw [setLIntegral_const, mul_comm]
    have hle : ENNReal.ofReal c * simplexMeasure k U ≤
        ∫⁻ q in U, ENNReal.ofReal (simplexMultinomialLikelihood n q) ∂(simplexMeasure k) := by
      rw [hconst]
      refine setLIntegral_mono_ae
        ((continuous_simplexMultinomialLikelihood n).measurable.ennreal_ofReal.aemeasurable
          (μ := (simplexMeasure k).restrict U))
        (Filter.Eventually.of_forall fun q hq ↦ ENNReal.ofReal_le_ofReal (le_of_lt hq))
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hU_pos.ne') hle
  rw [h0] at hwt_pos
  simp at hwt_pos

/-- Product-power integrand identity for the posterior partition function on the simplex (Eq. 29):
`exp(β H(q)) ∏_x q_x^{n_x} = ∏_x q_x^{n_x - β q_x}`. -/
theorem exp_mul_simplexEntropy_mul_likelihood_eq_prod
    {k : ℕ} (n : Fin k → ℕ) {q : EuclideanSpace ℝ (Fin k)}
    (hq : ∀ x : Fin k, 0 ≤ q x) (β : ℝ) :
    Real.exp (β * simplexEntropy k q) * simplexMultinomialLikelihood n q =
      ∏ x : Fin k, (q x) ^ ((n x : ℝ) - β * q x) := by
  rw [exp_mul_simplexEntropy_eq_prod hq β, simplexMultinomialLikelihood_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rcases eq_or_lt_of_le (hq x) with hx0 | hx_pos
  · rw [← hx0]
    by_cases hnx : n x = 0
    · simp [hnx]
    · simp [hnx, Real.zero_rpow (Nat.cast_ne_zero.mpr hnx)]
  · rw [← Real.rpow_natCast (q x) (n x), ← Real.rpow_add hx_pos]; congr 1; ring

/-- Integral formula for the posterior partition function on the simplex (Eq. 29 /
`eq23:posteriorqEntropy`): `Z(n, β) = ∫ ∏_x q_x^{n_x - β q_x} dq`. -/
theorem posteriorPartition_simplexEntropy_eq_integral
    {k : ℕ} (n : Fin k → ℕ) (β : ℝ) :
    posteriorPartition (simplexMeasure k) (simplexMultinomialLikelihood n)
        (simplexEntropy k) β =
      ∫ q, (∏ x : Fin k, (q x) ^ ((n x : ℝ) - β * q x)) ∂(simplexMeasure k) := by
  rw [posteriorPartition_eq_integral
    (continuous_simplexMultinomialLikelihood n).measurable.aemeasurable
    ((ae_nonneg_simplexMeasure k).mono fun q hq ↦ simplexMultinomialLikelihood_nonneg n hq)]
  exact integral_congr_ae ((ae_nonneg_simplexMeasure k).mono fun q hq ↦
    exp_mul_simplexEntropy_mul_likelihood_eq_prod n hq β)

/-- The exponential integrability domain of `simplexEntropy k` under the multinomial-weighted
simplex measure is all of `ℝ` (for `k > 0`). -/
theorem integrableExpSet_simplexEntropy_weighted_eq_univ
    (k : ℕ) [NeZero k] (n : Fin k → ℕ) :
    integrableExpSet (simplexEntropy k)
        (weightedBaseMeasure (simplexMeasure k) (simplexMultinomialLikelihood n)) =
      Set.univ := by
  ext β
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  have hβ_prior := mem_integrableExpSet_simplexEntropy k β
  rw [weightedBaseMeasure_def, integrable_withDensity_iff
    (continuous_simplexMultinomialLikelihood n).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine hβ_prior.mono'
    (hβ_prior.aestronglyMeasurable.mul
      (continuous_simplexMultinomialLikelihood
        n).measurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable)
    ?_
  filter_upwards [ae_mem_simplex_simplexMeasure k] with q ⟨hq0, hsum⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal (simplexMultinomialLikelihood_nonneg n hq0)]
  have hle : simplexMultinomialLikelihood n q ≤ 1 :=
    simplexMultinomialLikelihood_le_one n hq0 hsum
  nlinarith [Real.exp_pos (β * simplexEntropy k q)]

/-- Explicit density representation of the maximum-entropy posterior for Shannon entropy on the
simplex (Eq. 29 / `eq23:posteriorqEntropy`). -/
theorem maxEntPosterior_simplexEntropy_eq_withDensity
    {k : ℕ} (n : Fin k → ℕ) (β : ℝ) :
    maxEntPosterior (simplexMeasure k) (simplexMultinomialLikelihood n)
        (simplexEntropy k) β =
      (simplexMeasure k).withDensity fun q ↦ ENNReal.ofReal
        ((∏ x : Fin k, (q x) ^ ((n x : ℝ) - β * q x)) /
          posteriorPartition (simplexMeasure k) (simplexMultinomialLikelihood n)
            (simplexEntropy k) β) := by
  ext s hs
  rw [maxEntPosterior_def, tilted_apply' _ _ hs, weightedBaseMeasure_def,
    setLIntegral_withDensity_eq_setLIntegral_mul (simplexMeasure k)
      (continuous_simplexMultinomialLikelihood n).measurable.ennreal_ofReal
      (((continuous_simplexEntropy k).measurable.const_mul β).exp.div_const _).ennreal_ofReal hs,
    withDensity_apply _ hs]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_nonneg_simplexMeasure k] with q hq
  simp only [Pi.mul_apply]
  have hZ_eq : ∫ x, Real.exp (β * simplexEntropy k x)
      ∂((simplexMeasure k).withDensity fun y ↦ ENNReal.ofReal (simplexMultinomialLikelihood n y)) =
      posteriorPartition (simplexMeasure k) (simplexMultinomialLikelihood n)
        (simplexEntropy k) β := by
    rw [posteriorPartition_def, mgf, weightedBaseMeasure_def]
  rw [hZ_eq, ← ENNReal.ofReal_mul (simplexMultinomialLikelihood_nonneg n hq)]
  congr 1
  rw [mul_div_assoc', mul_comm (simplexMultinomialLikelihood n q),
    exp_mul_simplexEntropy_mul_likelihood_eq_prod n hq β]

private lemma integrable_simplexEntropy_maxEntPrior (k : ℕ) [NeZero k] (β : ℝ) :
    Integrable (simplexEntropy k) (maxEntPrior (simplexMeasure k) (simplexEntropy k) β) := by
  have : IsProbabilityMeasure (maxEntPrior (simplexMeasure k) (simplexEntropy k) β) :=
    isProbabilityMeasure_maxEntPrior (mem_integrableExpSet_simplexEntropy k β)
  refine Integrable.of_bound (continuous_simplexEntropy k).aestronglyMeasurable (Real.log k) ?_
  have hae : ∀ᵐ q ∂(maxEntPrior (simplexMeasure k) (simplexEntropy k) β),
      (∀ x : Fin k, 0 ≤ q x) ∧ ∑ x : Fin k, q x = 1 := by
    rw [maxEntPrior_def]
    exact tilted_absolutelyContinuous (simplexMeasure k) (fun q ↦ β * simplexEntropy k q)
      (ae_mem_simplex_simplexMeasure k)
  filter_upwards [hae] with q ⟨hq0, hsum⟩
  have h0 := simplexEntropy_nonneg_of_mem_simplex hq0 hsum
  have hlog := Real.log_natCast_nonneg k
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, simplexEntropy_le_log_of_mem_simplex hq0 hsum⟩

/-- Maximum-entropy optimality on the probability simplex: among all probability measures `μ` with
`∫ H dμ = ⟨H | β⟩`, `maxEntPrior (simplexMeasure k) (simplexEntropy k) β` maximizes relative
differential entropy. -/
theorem relDiffEntropy_le_maxEntPrior_simplexEntropy
    {k : ℕ} [NeZero k] {μ : Measure (EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure μ] {β : ℝ}
    (hFμ : Integrable (simplexEntropy k) μ)
    (hmean : ∫ q, simplexEntropy k q ∂μ =
      priorMean (simplexMeasure k) (simplexEntropy k) β) :
    relDiffEntropy (simplexMeasure k) μ ≤
      relDiffEntropy (simplexMeasure k)
        (maxEntPrior (simplexMeasure k) (simplexEntropy k) β) :=
  relDiffEntropy_le_maxEntPrior (mem_integrableExpSet_simplexEntropy k β)
    (integrable_simplexEntropy_maxEntPrior k β) hFμ hmean

/-- First cumulant derivative identity for Shannon entropy on the simplex:
`∂_β log Z(n, β) = ⟨H | n, β⟩` for all `β : ℝ`. -/
theorem hasDerivAt_log_posteriorPartition_simplexEntropy
    {k : ℕ} [NeZero k] (n : Fin k → ℕ) (β : ℝ) :
    HasDerivAt
      (fun b ↦ Real.log (posteriorPartition (simplexMeasure k)
        (simplexMultinomialLikelihood n) (simplexEntropy k) b))
      (memberPosteriorMean (simplexMeasure k)
        (simplexMultinomialLikelihood n) (simplexEntropy k) β)
      β := by
  refine hasDerivAt_log_posteriorPartition ?_
  rw [integrableExpSet_simplexEntropy_weighted_eq_univ k n, interior_univ]
  trivial

/-- Optimal hyperparameter equilibrium for Shannon entropy on the simplex: at any local maximizer
`β₀` of the marginal likelihood `p(n | β)`, posterior and prior mean entropy coincide
(`⟨H | n, β₀⟩ = ⟨H | β₀⟩`). -/
theorem memberPosteriorMean_eq_priorMean_of_isLocalMax_simplexEntropy
    {k : ℕ} [NeZero k] (n : Fin k → ℕ) {β₀ : ℝ}
    (hmax : IsLocalMax (marginalLikelihood (simplexMeasure k)
      (simplexMultinomialLikelihood n) (simplexEntropy k)) β₀) :
    memberPosteriorMean (simplexMeasure k) (simplexMultinomialLikelihood n)
      (simplexEntropy k) β₀ =
      priorMean (simplexMeasure k) (simplexEntropy k) β₀ := by
  refine memberPosteriorMean_eq_priorMean_of_isLocalMax
    (continuous_simplexMultinomialLikelihood n).measurable.aemeasurable
    ((ae_nonneg_simplexMeasure k).mono fun q hq ↦ simplexMultinomialLikelihood_nonneg n hq)
    ?_ ?_ (weightedBaseMeasure_simplex_ne_zero n) hmax
  · rw [integrableExpSet_simplexEntropy_eq_univ k, interior_univ]; trivial
  · rw [integrableExpSet_simplexEntropy_weighted_eq_univ k n, interior_univ]; trivial

private lemma variance_simplexEntropy_three_pos (β : ℝ) :
    0 < Var[simplexEntropy 3; maxEntPrior (simplexMeasure 3) (simplexEntropy 3) β] := by
  set μ : Measure (EuclideanSpace ℝ (Fin 3)) :=
    maxEntPrior (simplexMeasure 3) (simplexEntropy 3) β
  have hβ := mem_integrableExpSet_simplexEntropy 3 β
  have : IsProbabilityMeasure μ := isProbabilityMeasure_maxEntPrior hβ
  have hF_memLp : MemLp (simplexEntropy 3) 2 μ := by
    refine MemLp.of_bound (continuous_simplexEntropy 3).aestronglyMeasurable (Real.log 3) ?_
    have hae : ∀ᵐ q ∂μ, (∀ x : Fin 3, 0 ≤ q x) ∧ ∑ x : Fin 3, q x = 1 := by
      dsimp only [μ]; rw [maxEntPrior_def]
      exact tilted_absolutelyContinuous (simplexMeasure 3) (fun q ↦ β * simplexEntropy 3 q)
        (ae_mem_simplex_simplexMeasure 3)
    filter_upwards [hae] with q ⟨hq0, hsum⟩
    have h0 := simplexEntropy_nonneg_of_mem_simplex hq0 hsum
    have hlog : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, simplexEntropy_le_log_of_mem_simplex hq0 hsum⟩
  refine lt_of_le_of_ne (variance_nonneg _ _) fun hvar0 ↦ ?_
  rw [variance_eq_integral hF_memLp.aemeasurable] at hvar0
  set c : ℝ := ∫ x, simplexEntropy 3 x ∂μ
  have hsq_int : Integrable (fun q ↦ (simplexEntropy 3 q - c) ^ 2) μ := by
    simpa [Real.norm_eq_abs, sq_abs] using (hF_memLp.sub (memLp_const c)).integrable_sq
  have hae_μ : simplexEntropy 3 =ᵐ[μ] fun _ ↦ c := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).mp hvar0.symm]
      with q hq
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hq)
  have hae_ν : simplexEntropy 3 =ᵐ[simplexMeasure 3] fun _ ↦ c := by
    have hae_tilt : simplexEntropy 3 =ᵐ[(simplexMeasure 3).tilted fun q ↦ β * simplexEntropy 3 q]
        fun _ ↦ c := by
      simpa [μ, maxEntPrior_def] using hae_μ
    exact (absolutelyContinuous_tilted hβ) hae_tilt
  have hsupp_eq : ∀ q ∈ (simplexMeasure 3).support, simplexEntropy 3 q = c := fun q hq ↦ by
    by_contra hne
    have hU_open : IsOpen {x | simplexEntropy 3 x ≠ c} :=
      isOpen_compl_singleton.preimage (continuous_simplexEntropy 3)
    exact (measure_pos_of_mem_support_of_isOpen hq hU_open hne).ne' (ae_iff.mp hae_ν)
  let q₁ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 0, 0]
  let q₂ : EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1 / 3, 1 / 3, 1 / 3]
  have hq₁_supp : q₁ ∈ (simplexMeasure 3).support := by
    rw [simplexMeasure_def, TauCeti.Probability.support_dirichletMeasure fun _ ↦ zero_lt_one,
      Set.mem_preimage, Convexity.StdSimplex.range_toFun_comp_weights]
    refine ⟨?_, by simp [q₁, Fin.sum_univ_three]⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro i; fin_cases i <;> simp [q₁]
  have hq₂_supp : q₂ ∈ (simplexMeasure 3).support := by
    rw [simplexMeasure_def, TauCeti.Probability.support_dirichletMeasure fun _ ↦ zero_lt_one,
      Set.mem_preimage, Convexity.StdSimplex.range_toFun_comp_weights]
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro i; fin_cases i <;> simp [q₂]
    · simp only [Set.mem_ofPred_eq]
      have hsum : q₂.ofLp 0 + q₂.ofLp 1 + q₂.ofLp 2 = 1 := by simp [q₂]; norm_num
      simpa [Fin.sum_univ_three] using hsum
  have h1 : simplexEntropy 3 q₁ = 0 := by simp [simplexEntropy_def, q₁, Fin.sum_univ_three]
  have h2 : simplexEntropy 3 q₂ = Real.log 3 := by
    have hcoord : ∀ i : Fin 3, q₂ i = 1 / 3 := fun i ↦ by fin_cases i <;> simp [q₂]
    simp only [simplexEntropy_def, Fin.sum_univ_three, hcoord, Real.negMulLog, one_div,
      Real.log_inv]
    ring
  have hc1 : c = 0 := (hsupp_eq q₁ hq₁_supp).symm.trans h1
  have hc2 : c = Real.log 3 := (hsupp_eq q₂ hq₂_supp).symm.trans h2
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  linarith

/-- Unconditional joint non-vacuity witness theorem for the full Bayesian inference framework:
on the 3-state probability simplex `(simplexMeasure 3, simplexMultinomialLikelihood ![4, 1, 1],
simplexEntropy 3)`, the reference measure is a probability measure, both prior and posterior
exponential families have full parameter domain `ℝ`, all partition functions are strictly positive,
the prior variance at `β = 0` is strictly positive, and `β ↦ ⟨H | β⟩` is strictly increasing on
all of `ℝ`. -/
theorem exists_nondegenerate_inference_system :
    IsProbabilityMeasure (simplexMeasure 3) ∧
    integrableExpSet (simplexEntropy 3) (simplexMeasure 3) = Set.univ ∧
    integrableExpSet (simplexEntropy 3)
      (weightedBaseMeasure (simplexMeasure 3) (simplexMultinomialLikelihood ![4, 1, 1])) =
      Set.univ ∧
    (∀ β : ℝ, 0 < priorPartition (simplexMeasure 3) (simplexEntropy 3) β) ∧
    (∀ β : ℝ, 0 < posteriorPartition (simplexMeasure 3)
      (simplexMultinomialLikelihood ![4, 1, 1]) (simplexEntropy 3) β) ∧
    0 < Var[simplexEntropy 3; maxEntPrior (simplexMeasure 3) (simplexEntropy 3) 0] ∧
    StrictMono (priorMean (simplexMeasure 3) (simplexEntropy 3)) := by
  refine ⟨isProbabilityMeasure_simplexMeasure 3,
    integrableExpSet_simplexEntropy_eq_univ 3,
    integrableExpSet_simplexEntropy_weighted_eq_univ 3 ![4, 1, 1],
    fun β ↦ priorPartition_pos (mem_integrableExpSet_simplexEntropy 3 β),
    fun β ↦ by
      rw [posteriorPartition_def]
      refine mgf_pos' (weightedBaseMeasure_simplex_ne_zero ![4, 1, 1]) ?_
      have h : β ∈ integrableExpSet (simplexEntropy 3)
          (weightedBaseMeasure (simplexMeasure 3) (simplexMultinomialLikelihood ![4, 1, 1])) := by
        rw [integrableExpSet_simplexEntropy_weighted_eq_univ 3 ![4, 1, 1]]; trivial
      exact h,
    variance_simplexEntropy_three_pos 0, ?_⟩
  rw [← strictMonoOn_univ]
  refine strictMonoOn_priorMean convex_univ ?_ fun β _ ↦ variance_simplexEntropy_three_pos β
  rw [integrableExpSet_simplexEntropy_eq_univ 3, interior_univ]

end SimplexEntropy

end Papers.arxiv_2112_00671
