module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Or Zuk, "A phase transition
   for the probability of being a maximum among random vectors with general iid coordinates",
   arXiv:2112.15534, https://arxiv.org/abs/2112.15534. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile

/-!
# Pareto Fronts, Atomless Invariance, Quantile Bounds, and Fixed-Dimension Decay

This module formalizes the deterministic and probabilistic foundations of Pareto fronts for
samples of `n` random vectors in `ℝᵏ` with independent and identically distributed coordinates,
following Sections 2.1, 2.2, and 3 (up to Proposition 1), together with Initial Observation 1, of
Royi Jacobovic and Or Zuk's preprint *A phase transition for the probability of being a maximum
among random vectors with general iid coordinates* (`arXiv:2112.15534`).

## Main declarations

- `Papers.«arxiv-2112.15534».isParetoMax`, `Papers.«arxiv-2112.15534».paretoSet`,
  `Papers.«arxiv-2112.15534».isWeakParetoMax`, `Papers.«arxiv-2112.15534».weakParetoSet`:
  strong and weak Pareto maxima under the coordinatewise product order on `Fin k → ℝ`, with
  monotonicity and strict-monotonicity invariance and concrete benchmark witnesses.
- `Papers.«arxiv-2112.15534».vecPrefix`, `Papers.«arxiv-2112.15534».randomParetoSet`,
  `Papers.«arxiv-2112.15534».randomWeakParetoSet`, `Papers.«arxiv-2112.15534».paretoProb`,
  `Papers.«arxiv-2112.15534».weakParetoProb`, `Papers.«arxiv-2112.15534».jointParetoProb`:
  random vector prefixes, random Pareto fronts, canonical finite-product probabilities,
  measurability, and the universal i.i.d. bridge for any probability space `(Ω, P)`.
- `Papers.«arxiv-2112.15534».paretoProb_eq_weakParetoProb_of_nullSingletonClass`,
  `Papers.«arxiv-2112.15534».paretoProb_eq_uniform_of_nullSingletonClass`:
  coincidence of strong and weak Pareto probabilities for `k ≥ 1` and invariance across all
  atomless real laws (`NullSingletonClass μ`).
- `Papers.«arxiv-2112.15534».paretoProb_le_uniform`,
  `Papers.«arxiv-2112.15534».bernoulli_paretoProb_le`:
  stochastic dominance bracketing of `paretoProb μ k n` between the uniform law on `(0, 1]` and
  Bernoulli laws with parameter `1 - cdf μ x`.
- `Papers.«arxiv-2112.15534».tendsto_paretoProb_atTop_zero`,
  `Papers.«arxiv-2112.15534».ae_eventually_not_mem_randomParetoSet_zero`,
  `Papers.«arxiv-2112.15534».ae_tendsto_indicator_randomParetoSet_zero`:
  almost-sure disappearance of index `0` from the Pareto front as `n → ∞` for fixed `k ≥ 1`.

## Source correspondence

`ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`):
- Section 2.1 (Multivariate maximum, Definition 1, Remark 1, Remark 2): `isParetoMax`,
  `paretoSet`, `isWeakParetoMax`, `weakParetoSet`, `isParetoMax_of_monotone`,
  `isParetoMax_of_strictMono`, `isWeakParetoMax_of_strictMono`, `paretoSet_const_eq_empty`,
  `weakParetoSet_const_eq_univ`, `paretoSet_two_two`.
- Section 2.2 (Problem description, item 1): `vecPrefix`, `randomParetoSet`,
  `ae_eventually_not_mem_randomParetoSet_zero`, `ae_tendsto_indicator_randomParetoSet_zero`.
- Section 3 (The effect of the distribution `F`, up to Proposition 1): `paretoProb`,
  `weakParetoProb`, `jointParetoProb`, `paretoProb_le_weakParetoProb`,
  `paretoProb_eq_weakParetoProb_of_nullSingletonClass`,
  `paretoProb_eq_uniform_of_nullSingletonClass`, `paretoProb_le_uniform`,
  `bernoulli_paretoProb_le`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2112_15534

/-! ### 1. Deterministic Pareto Fronts -/

section Deterministic

variable {k n : ℕ}

/-- An index `i` is a strong Pareto maximum of `x : Fin n → Fin k → ℝ` if no distinct index `j`
weakly dominates `x i` in every coordinate under the product order. -/
def isParetoMax (x : Fin n → Fin k → ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → ¬ (x i ≤ x j)

/-- Unfolding lemma for `isParetoMax`. -/
theorem isParetoMax_def (x : Fin n → Fin k → ℝ) (i : Fin n) :
    isParetoMax x i ↔ ∀ j : Fin n, j ≠ i → ¬ (x i ≤ x j) := Iff.rfl

/-- The finite set of strong Pareto maxima of `x : Fin n → Fin k → ℝ`. -/
def paretoSet (x : Fin n → Fin k → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (isParetoMax x) (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `paretoSet`. -/
theorem paretoSet_def (x : Fin n → Fin k → ℝ) :
    paretoSet x = @Finset.filter (Fin n) (isParetoMax x) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `paretoSet`. -/
@[simp, grind =]
theorem mem_paretoSet_iff (x : Fin n → Fin k → ℝ) (i : Fin n) :
    i ∈ paretoSet x ↔ isParetoMax x i := by
  classical
  rw [paretoSet, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- Coordinatewise characterization of `isParetoMax`: every other vector is strictly smaller in
at least one coordinate. -/
theorem isParetoMax_iff_forall_exists_lt (x : Fin n → Fin k → ℝ) (i : Fin n) :
    isParetoMax x i ↔ ∀ j : Fin n, j ≠ i → ∃ r : Fin k, x j r < x i r := by
  simp only [isParetoMax, Pi.le_def, not_forall, not_le]

/-- An index `i` is a weak Pareto maximum of `x : Fin n → Fin k → ℝ` if no distinct index `j`
strictly dominates `x i` (weakly in all coordinates and strictly in at least one). -/
def isWeakParetoMax (x : Fin n → Fin k → ℝ) (i : Fin n) : Prop :=
  ∀ j : Fin n, j ≠ i → ¬ (x i < x j)

/-- Unfolding lemma for `isWeakParetoMax`. -/
theorem isWeakParetoMax_def (x : Fin n → Fin k → ℝ) (i : Fin n) :
    isWeakParetoMax x i ↔ ∀ j : Fin n, j ≠ i → ¬ (x i < x j) := Iff.rfl

/-- The finite set of weak Pareto maxima of `x : Fin n → Fin k → ℝ`. -/
def weakParetoSet (x : Fin n → Fin k → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (isWeakParetoMax x) (Classical.decPred _) Finset.univ

/-- Unfolding lemma for `weakParetoSet`. -/
theorem weakParetoSet_def (x : Fin n → Fin k → ℝ) :
    weakParetoSet x =
      @Finset.filter (Fin n) (isWeakParetoMax x) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `weakParetoSet`. -/
@[simp, grind =]
theorem mem_weakParetoSet_iff (x : Fin n → Fin k → ℝ) (i : Fin n) :
    i ∈ weakParetoSet x ↔ isWeakParetoMax x i := by
  classical
  rw [weakParetoSet, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ i)

/-- Coordinatewise characterization of `isWeakParetoMax`. -/
theorem isWeakParetoMax_iff_not_exists (x : Fin n → Fin k → ℝ) (i : Fin n) :
    isWeakParetoMax x i ↔
      ∀ j : Fin n, j ≠ i → ¬ ((∀ r : Fin k, x i r ≤ x j r) ∧ ∃ r : Fin k, x i r < x j r) := by
  simp only [isWeakParetoMax, Pi.lt_def, Pi.le_def]

/-- Every strong Pareto maximum is a weak Pareto maximum. -/
theorem isParetoMax.isWeakParetoMax {x : Fin n → Fin k → ℝ} {i : Fin n}
    (hi : isParetoMax x i) : isWeakParetoMax x i :=
  fun j hj hlt ↦ hi j hj hlt.le

/-- The strong Pareto front is a subset of the weak Pareto front. -/
theorem paretoSet_subset_weakParetoSet (x : Fin n → Fin k → ℝ) :
    paretoSet x ⊆ weakParetoSet x :=
  fun _ hi ↦ (mem_weakParetoSet_iff x _).2 ((mem_paretoSet_iff x _).mp hi).isWeakParetoMax

/-- Applying a function that is monotone on a set containing all coordinates can only shrink the
strong Pareto front. -/
theorem isParetoMax_of_monotoneOn {x : Fin n → Fin k → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ i r, x i r ∈ s) (hf : MonotoneOn f s) {i : Fin n}
    (hi : isParetoMax (fun a r ↦ f (x a r)) i) : isParetoMax x i := by
  intro j hj hle
  exact hi j hj fun r ↦ hf (hx i r) (hx j r) (hle r)

/-- Applying a globally monotone function can only shrink the strong Pareto front. -/
theorem isParetoMax_of_monotone {x : Fin n → Fin k → ℝ} {f : ℝ → ℝ} (hf : Monotone f) {i : Fin n}
    (hi : isParetoMax (fun a r ↦ f (x a r)) i) : isParetoMax x i :=
  isParetoMax_of_monotoneOn (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ hf h) hi

/-- The strong Pareto front of a monotone coordinate transformation is a subset of the original
strong Pareto front. -/
theorem paretoSet_comp_subset_of_monotone (x : Fin n → Fin k → ℝ) {f : ℝ → ℝ} (hf : Monotone f) :
    paretoSet (fun a r ↦ f (x a r)) ⊆ paretoSet x :=
  fun _ hi ↦ (mem_paretoSet_iff _ _).2 (isParetoMax_of_monotone hf ((mem_paretoSet_iff _ _).1 hi))

/-- Applying a function that is strictly monotone on a set containing all coordinates preserves
strong Pareto maxima. -/
theorem isParetoMax_of_strictMonoOn {x : Fin n → Fin k → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ i r, x i r ∈ s) (hf : StrictMonoOn f s) (i : Fin n) :
    isParetoMax (fun a r ↦ f (x a r)) i ↔ isParetoMax x i := by
  refine ⟨isParetoMax_of_monotoneOn hx hf.monotoneOn, fun hi j hj hle ↦ hi j hj fun r ↦ ?_⟩
  exact (hf.le_iff_le (hx i r) (hx j r)).1 (hle r)

/-- Applying a globally strictly monotone function preserves strong Pareto maxima. -/
theorem isParetoMax_of_strictMono (x : Fin n → Fin k → ℝ) {f : ℝ → ℝ} (hf : StrictMono f)
    (i : Fin n) :
    isParetoMax (fun a r ↦ f (x a r)) i ↔ isParetoMax x i :=
  isParetoMax_of_strictMonoOn (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ hf h) i

/-- Applying a function that is strictly monotone on a set containing all coordinates preserves
weak Pareto maxima. -/
theorem isWeakParetoMax_of_strictMonoOn {x : Fin n → Fin k → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    (hx : ∀ i r, x i r ∈ s) (hf : StrictMonoOn f s) (i : Fin n) :
    isWeakParetoMax (fun a r ↦ f (x a r)) i ↔ isWeakParetoMax x i := by
  simp only [isWeakParetoMax_iff_not_exists]
  constructor
  · intro h j hj ⟨hle, r, hlt⟩
    exact h j hj ⟨fun t ↦ (hf.le_iff_le (hx i t) (hx j t)).2 (hle t),
      r, hf (hx i r) (hx j r) hlt⟩
  · intro h j hj ⟨hle, r, hlt⟩
    exact h j hj ⟨fun t ↦ (hf.le_iff_le (hx i t) (hx j t)).1 (hle t),
      r, (hf.lt_iff_lt (hx i r) (hx j r)).1 hlt⟩

/-- Applying a globally strictly monotone function preserves weak Pareto maxima. -/
theorem isWeakParetoMax_of_strictMono (x : Fin n → Fin k → ℝ) {f : ℝ → ℝ} (hf : StrictMono f)
    (i : Fin n) :
    isWeakParetoMax (fun a r ↦ f (x a r)) i ↔ isWeakParetoMax x i :=
  isWeakParetoMax_of_strictMonoOn (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ hf h) i

/-- Reindexing the sample vectors by an equivalence preserves strong Pareto maxima. -/
theorem isParetoMax_comp_equiv (x : Fin n → Fin k → ℝ) (e : Fin n ≃ Fin n) (i : Fin n) :
    isParetoMax (fun a ↦ x (e a)) i ↔ isParetoMax x (e i) := by
  refine ⟨fun hi j hj hle ↦ hi (e.symm j) (fun h ↦ hj ?_) ?_, fun hi j hj hle ↦ ?_⟩
  · simpa using congrArg e h
  · simpa using hle
  · exact hi (e j) (fun h ↦ hj (e.injective h)) hle

/-- Reindexing the sample vectors by an equivalence preserves weak Pareto maxima. -/
theorem isWeakParetoMax_comp_equiv (x : Fin n → Fin k → ℝ) (e : Fin n ≃ Fin n) (i : Fin n) :
    isWeakParetoMax (fun a ↦ x (e a)) i ↔ isWeakParetoMax x (e i) := by
  refine ⟨fun hi j hj hlt ↦ hi (e.symm j) (fun h ↦ hj ?_) ?_, fun hi j hj hlt ↦ ?_⟩
  · simpa using congrArg e h
  · simpa using hlt
  · exact hi (e j) (fun h ↦ hj (e.injective h)) hlt

/-- For `n ≥ 2` identical vectors, the strong Pareto front is empty. -/
theorem paretoSet_const_eq_empty {n : ℕ} (hn : 2 ≤ n) (v : Fin k → ℝ) :
    paretoSet (fun _ : Fin n ↦ v) = ∅ := by
  refine Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ ?_
  have hi' := (mem_paretoSet_iff _ i).1 hi
  let j : Fin n := if i.1 = 0 then ⟨1, by lia⟩ else ⟨0, by lia⟩
  have hji : j ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [j] at hval
    split_ifs at hval with h0 <;> lia
  exact hi' j hji le_rfl

/-- For any identical sample of vectors, every index is a weak Pareto maximum. -/
theorem weakParetoSet_const_eq_univ (n k : ℕ) (v : Fin k → ℝ) :
    weakParetoSet (fun _ : Fin n ↦ v) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun i ↦ (mem_weakParetoSet_iff _ i).2 ?_
  intro j _
  exact lt_irrefl v

/-- The two incomparable vectors `(1, 0)` and `(0, 1)` in `ℝ²` are both strong Pareto maxima. -/
theorem paretoSet_two_two :
    paretoSet (![![(1 : ℝ), 0], ![0, 1]] : Fin 2 → Fin 2 → ℝ) = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun i ↦ (mem_paretoSet_iff _ i).2 fun j hj hle ↦ ?_
  fin_cases i <;> fin_cases j
  · exact hj rfl
  · have h0 := hle 0
    norm_num at h0
  · have h1 := hle 1
    norm_num at h1
  · exact hj rfl

end Deterministic

/-! ### 2. Random Pareto Fronts, Canonical Probabilities, and the i.i.d. Bridge -/

section ProbabilisticModel

/-- The `k`-dimensional prefix vector `X_i^{(k)} = (X_{i,0}, …, X_{i,k-1})` extracted from a
double array of real-valued random variables. -/
def vecPrefix {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (i k : ℕ) (ω : Ω) : Fin k → ℝ :=
  fun r ↦ X i r.1 ω

/-- Unfolding lemma for `vecPrefix`. -/
theorem vecPrefix_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (i k : ℕ) (ω : Ω) :
    vecPrefix X i k ω = fun r ↦ X i r.1 ω := rfl

/-- Coordinate evaluation of `vecPrefix`. -/
@[simp, grind =]
theorem vecPrefix_apply {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (i k : ℕ) (ω : Ω) (r : Fin k) :
    vecPrefix X i k ω r = X i r.1 ω := rfl

/-- The random strong Pareto front generated by the first `n` rows of `k` coordinates. -/
def randomParetoSet {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : Finset (Fin n) :=
  paretoSet (fun i : Fin n ↦ vecPrefix X i.1 k ω)

/-- Unfolding lemma for `randomParetoSet`. -/
theorem randomParetoSet_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    randomParetoSet X k n ω = paretoSet (fun i : Fin n ↦ vecPrefix X i.1 k ω) := rfl

/-- Membership characterization for `randomParetoSet`. -/
@[simp, grind =]
theorem mem_randomParetoSet_iff {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) (i : Fin n) :
    i ∈ randomParetoSet X k n ω ↔ isParetoMax (fun a : Fin n ↦ vecPrefix X a.1 k ω) i :=
  mem_paretoSet_iff _ i

/-- The random weak Pareto front generated by the first `n` rows of `k` coordinates. -/
def randomWeakParetoSet {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) : Finset (Fin n) :=
  weakParetoSet (fun i : Fin n ↦ vecPrefix X i.1 k ω)

/-- Unfolding lemma for `randomWeakParetoSet`. -/
theorem randomWeakParetoSet_def {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    randomWeakParetoSet X k n ω = weakParetoSet (fun i : Fin n ↦ vecPrefix X i.1 k ω) := rfl

/-- Membership characterization for `randomWeakParetoSet`. -/
@[simp, grind =]
theorem mem_randomWeakParetoSet_iff {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ) (ω : Ω)
    (i : Fin n) :
    i ∈ randomWeakParetoSet X k n ω ↔
      isWeakParetoMax (fun a : Fin n ↦ vecPrefix X a.1 k ω) i :=
  mem_weakParetoSet_iff _ i

/-- The random strong Pareto front is always contained in the random weak Pareto front. -/
theorem randomParetoSet_subset_randomWeakParetoSet {Ω : Type*} (X : ℕ → ℕ → Ω → ℝ) (k n : ℕ)
    (ω : Ω) : randomParetoSet X k n ω ⊆ randomWeakParetoSet X k n ω :=
  paretoSet_subset_weakParetoSet _

/-- Canonical strong Pareto probability `p_{k,n}^{(μ)}`, defined on the finite product measure
`Measure.pi (fun _ : Fin n × Fin k ↦ μ)` (and `0` when `n = 0`). -/
def paretoProb (μ : Measure ℝ) (k n : ℕ) : ℝ :=
  if hn : 0 < n then
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  else 0

/-- Unfolding lemma for `paretoProb`. -/
theorem paretoProb_def (μ : Measure ℝ) (k n : ℕ) :
    paretoProb μ k n =
      if hn : 0 < n then
        (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
          {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
      else 0 := rfl

/-- Canonical weak Pareto probability `q_{k,n}^{(μ)}`, defined on the finite product measure
`Measure.pi (fun _ : Fin n × Fin k ↦ μ)` (and `0` when `n = 0`). -/
def weakParetoProb (μ : Measure ℝ) (k n : ℕ) : ℝ :=
  if hn : 0 < n then
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ weakParetoSet (fun i r ↦ x (i, r))}
  else 0

/-- Unfolding lemma for `weakParetoProb`. -/
theorem weakParetoProb_def (μ : Measure ℝ) (k n : ℕ) :
    weakParetoProb μ k n =
      if hn : 0 < n then
        (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
          {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ weakParetoSet (fun i r ↦ x (i, r))}
      else 0 := rfl

/-- Canonical joint probability that both the first and second vectors belong to the strong Pareto
front (defined as `0` when `n < 2`). -/
def jointParetoProb (μ : Measure ℝ) (k n : ℕ) : ℝ :=
  if hn : 2 ≤ n then
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ |
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ∈ paretoSet (fun i r ↦ x (i, r)) ∧
        ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  else 0

/-- Unfolding lemma for `jointParetoProb`. -/
theorem jointParetoProb_def (μ : Measure ℝ) (k n : ℕ) :
    jointParetoProb μ k n =
      if hn : 2 ≤ n then
        (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
          {x : Fin n × Fin k → ℝ |
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ∈ paretoSet (fun i r ↦ x (i, r)) ∧
            ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
      else 0 := rfl

@[simp]
theorem paretoProb_zero_right (μ : Measure ℝ) (k : ℕ) : paretoProb μ k 0 = 0 := by
  simp [paretoProb_def]

@[simp]
theorem weakParetoProb_zero_right (μ : Measure ℝ) (k : ℕ) : weakParetoProb μ k 0 = 0 := by
  simp [weakParetoProb_def]

@[simp]
theorem jointParetoProb_of_lt_two (μ : Measure ℝ) (k : ℕ) {n : ℕ} (hn : n < 2) :
    jointParetoProb μ k n = 0 := by
  rw [jointParetoProb_def, dite_eq_right (not_le.mpr hn)]

@[simp]
theorem paretoProb_one_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    paretoProb μ k 1 = 1 := by
  rw [paretoProb_def, dite_eq_left Nat.one_pos]
  have huniv :
      {x : Fin 1 × Fin k → ℝ | ⟨0, Nat.one_pos⟩ ∈ paretoSet (fun i r ↦ x (i, r))} = univ := by
    ext x
    simp only [mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, mem_univ, iff_true]
    intro j hj
    exact (hj (Fin.eq_zero j)).elim
  rw [huniv, probReal_univ]

@[simp]
theorem weakParetoProb_one_right (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    weakParetoProb μ k 1 = 1 := by
  rw [weakParetoProb_def, dite_eq_left Nat.one_pos]
  have huniv :
      {x : Fin 1 × Fin k → ℝ | ⟨0, Nat.one_pos⟩ ∈ weakParetoSet (fun i r ↦ x (i, r))} =
        univ := by
    ext x
    simp only [mem_ofPred_eq, mem_weakParetoSet_iff, isWeakParetoMax_def, mem_univ, iff_true]
    intro j hj
    exact (hj (Fin.eq_zero j)).elim
  rw [huniv, probReal_univ]

theorem paretoProb_nonneg (μ : Measure ℝ) (k n : ℕ) : 0 ≤ paretoProb μ k n := by
  rw [paretoProb_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem weakParetoProb_nonneg (μ : Measure ℝ) (k n : ℕ) : 0 ≤ weakParetoProb μ k n := by
  rw [weakParetoProb_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem jointParetoProb_nonneg (μ : Measure ℝ) (k n : ℕ) : 0 ≤ jointParetoProb μ k n := by
  rw [jointParetoProb_def]
  split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

theorem paretoProb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (k n : ℕ) :
    paretoProb μ k n ≤ 1 := by
  rw [paretoProb_def]
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

theorem weakParetoProb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (k n : ℕ) :
    weakParetoProb μ k n ≤ 1 := by
  rw [weakParetoProb_def]
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

theorem jointParetoProb_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (k n : ℕ) :
    jointParetoProb μ k n ≤ 1 := by
  rw [jointParetoProb_def]
  split_ifs
  · exact measureReal_le_one
  · exact zero_le_one

/-- On the canonical product space `Fin n × Fin k → ℝ`, membership of index `i` in the strong
Pareto front is a Borel-measurable event. -/
theorem measurableSet_mem_paretoSet (n k : ℕ) (i : Fin n) :
    MeasurableSet {x : Fin n × Fin k → ℝ | i ∈ paretoSet (fun a b ↦ x (a, b))} := by
  have heq :
      {x : Fin n × Fin k → ℝ | i ∈ paretoSet (fun a b ↦ x (a, b))} =
        ⋂ j : {j : Fin n // j ≠ i}, ⋃ r : Fin k,
          {x : Fin n × Fin k → ℝ | x (j.1, r) < x (i, r)} := by
    ext x
    simp only [mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_iff_forall_exists_lt,
      mem_iInter, mem_iUnion, Subtype.forall]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iUnion fun r ↦
    measurableSet_lt (measurable_pi_apply (j.1, r)) (measurable_pi_apply (i, r))

/-- On the canonical product space `Fin n × Fin k → ℝ`, membership of index `i` in the weak Pareto
front is a Borel-measurable event. -/
theorem measurableSet_mem_weakParetoSet (n k : ℕ) (i : Fin n) :
    MeasurableSet {x : Fin n × Fin k → ℝ | i ∈ weakParetoSet (fun a b ↦ x (a, b))} := by
  have heq :
      {x : Fin n × Fin k → ℝ | i ∈ weakParetoSet (fun a b ↦ x (a, b))} =
        ⋂ j : {j : Fin n // j ≠ i},
          ((⋂ r : Fin k, {x : Fin n × Fin k → ℝ | x (i, r) ≤ x (j.1, r)}) ∩
            (⋃ r : Fin k, {x : Fin n × Fin k → ℝ | x (i, r) < x (j.1, r)}))ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_weakParetoSet_iff, isWeakParetoMax_iff_not_exists,
      mem_iInter, mem_compl_iff, mem_inter_iff, mem_iUnion, Subtype.forall]
  rw [heq]
  refine MeasurableSet.iInter fun j ↦ MeasurableSet.compl (MeasurableSet.inter ?_ ?_)
  · exact MeasurableSet.iInter fun r ↦
      measurableSet_le (measurable_pi_apply (i, r)) (measurable_pi_apply (j.1, r))
  · exact MeasurableSet.iUnion fun r ↦
      measurableSet_lt (measurable_pi_apply (i, r)) (measurable_pi_apply (j.1, r))

/-- Membership of `i` in the random strong Pareto front is measurable whenever all `X a b` are
measurable. -/
theorem measurableSet_mem_randomParetoSet {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ a b, Measurable (X a b)) (k n : ℕ) (i : Fin n) :
    MeasurableSet {ω | i ∈ randomParetoSet X k n ω} := by
  have hΦ : Measurable (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) :=
    measurable_pi_iff.mpr fun p ↦ hX p.1.1 p.2.1
  exact (measurableSet_mem_paretoSet n k i).preimage hΦ

/-- Membership of `i` in the random weak Pareto front is measurable whenever all `X a b` are
measurable. -/
theorem measurableSet_mem_randomWeakParetoSet {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ a b, Measurable (X a b)) (k n : ℕ) (i : Fin n) :
    MeasurableSet {ω | i ∈ randomWeakParetoSet X k n ω} := by
  have hΦ : Measurable (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) :=
    measurable_pi_iff.mpr fun p ↦ hX p.1.1 p.2.1
  exact (measurableSet_mem_weakParetoSet n k i).preimage hΦ

/-- Membership of `i` in the random strong Pareto front is null-measurable whenever all `X a b`
are `P`-a.e. measurable. -/
theorem nullMeasurableSet_mem_randomParetoSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ a b, AEMeasurable (X a b) P)
    (k n : ℕ) (i : Fin n) :
    NullMeasurableSet {ω | i ∈ randomParetoSet X k n ω} P := by
  have hΦ : AEMeasurable (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) P :=
    aemeasurable_pi_iff.mpr fun p ↦ hX p.1.1 p.2.1
  exact hΦ.nullMeasurableSet_preimage (measurableSet_mem_paretoSet n k i)

/-- Membership of `i` in the random weak Pareto front is null-measurable whenever all `X a b` are
`P`-a.e. measurable. -/
theorem nullMeasurableSet_mem_randomWeakParetoSet {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ a b, AEMeasurable (X a b) P)
    (k n : ℕ) (i : Fin n) :
    NullMeasurableSet {ω | i ∈ randomWeakParetoSet X k n ω} P := by
  have hΦ : AEMeasurable (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) P :=
    aemeasurable_pi_iff.mpr fun p ↦ hX p.1.1 p.2.1
  exact hΦ.nullMeasurableSet_preimage (measurableSet_mem_weakParetoSet n k i)

private lemma measurePreserving_rowPerm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (n k : ℕ) (τ : Fin n ≃ Fin n) :
    MeasurePreserving (fun (x : Fin n × Fin k → ℝ) (p : Fin n × Fin k) ↦ x (τ.symm p.1, p.2))
      (Measure.pi fun _ : Fin n × Fin k ↦ μ) (Measure.pi fun _ : Fin n × Fin k ↦ μ) := by
  let e : Fin n × Fin k ≃ Fin n × Fin k := Equiv.prodCongr τ (Equiv.refl (Fin k))
  let Φ := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin k ↦ ℝ) e
  have hmp : MeasurePreserving Φ
      (Measure.pi fun _ : Fin n × Fin k ↦ μ) (Measure.pi fun _ : Fin n × Fin k ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : Fin n × Fin k ↦ μ) e
  have hfn : (Φ : (Fin n × Fin k → ℝ) → Fin n × Fin k → ℝ) =
      fun x p ↦ x (τ.symm p.1, p.2) := by
    ext x p
    change (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin k ↦ ℝ) e x) p = _
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    simp [e]
    rfl
  rwa [hfn] at hmp

/-- Under the canonical product measure, the probability of being in the strong Pareto front is
independent of the index `i : Fin n`. -/
theorem probReal_mem_paretoSet_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k n : ℕ) (i : Fin n) :
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ | i ∈ paretoSet (fun a b ↦ x (a, b))} = paretoProb μ k n := by
  have hn : 0 < n := Fin.pos i
  let τ : Fin n ≃ Fin n := Equiv.swap ⟨0, hn⟩ i
  have hmp := measurePreserving_rowPerm μ n k τ
  have hpre :
      (fun (x : Fin n × Fin k → ℝ) (p : Fin n × Fin k) ↦ x (τ.symm p.1, p.2)) ⁻¹'
          {x : Fin n × Fin k → ℝ | i ∈ paretoSet (fun a b ↦ x (a, b))} =
        {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ paretoSet (fun a b ↦ x (a, b))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_paretoSet_iff]
    rw [isParetoMax_comp_equiv (fun c b ↦ x (c, b)) τ.symm i]
    simp [τ]
  rw [paretoProb_def, dite_eq_left hn, ← hmp.measureReal_preimage
    (measurableSet_mem_paretoSet n k i).nullMeasurableSet, hpre]

/-- Under the canonical product measure, the probability of being in the weak Pareto front is
independent of the index `i : Fin n`. -/
theorem probReal_mem_weakParetoSet_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k n : ℕ) (i : Fin n) :
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ | i ∈ weakParetoSet (fun a b ↦ x (a, b))} = weakParetoProb μ k n := by
  have hn : 0 < n := Fin.pos i
  let τ : Fin n ≃ Fin n := Equiv.swap ⟨0, hn⟩ i
  have hmp := measurePreserving_rowPerm μ n k τ
  have hpre :
      (fun (x : Fin n × Fin k → ℝ) (p : Fin n × Fin k) ↦ x (τ.symm p.1, p.2)) ⁻¹'
          {x : Fin n × Fin k → ℝ | i ∈ weakParetoSet (fun a b ↦ x (a, b))} =
        {x : Fin n × Fin k → ℝ | ⟨0, hn⟩ ∈ weakParetoSet (fun a b ↦ x (a, b))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_weakParetoSet_iff]
    rw [isWeakParetoMax_comp_equiv (fun c b ↦ x (c, b)) τ.symm i]
    simp [τ]
  rw [weakParetoProb_def, dite_eq_left hn, ← hmp.measureReal_preimage
    (measurableSet_mem_weakParetoSet n k i).nullMeasurableSet, hpre]

/-- Under the canonical product measure, the joint probability that two distinct indices `i ≠ j`
both lie in the strong Pareto front equals `jointParetoProb μ k n`. -/
theorem probReal_pair_mem_paretoSet_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    (Measure.pi (fun _ : Fin n × Fin k ↦ μ)).real
      {x : Fin n × Fin k → ℝ |
        i ∈ paretoSet (fun a b ↦ x (a, b)) ∧ j ∈ paretoSet (fun a b ↦ x (a, b))} =
      jointParetoProb μ k n := by
  have hn : 2 ≤ n := by
    by_contra hlt
    push Not at hlt
    have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.mpr (Nat.lt_succ_iff.mp hlt)
    exact hij (Subsingleton.elim i j)
  have h0n : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  have h1n : 1 < n := Nat.lt_of_lt_of_le Nat.one_lt_two hn
  let τ₁ : Fin n ≃ Fin n := Equiv.swap ⟨0, h0n⟩ i
  let j₁ : Fin n := τ₁.symm j
  have hj₁0 : j₁ ≠ ⟨0, h0n⟩ := by
    intro h
    apply hij
    have h' := congrArg τ₁ h
    simpa [j₁, τ₁] using h'.symm
  let τ₂ : Fin n ≃ Fin n := Equiv.swap ⟨1, h1n⟩ j₁
  let τ : Fin n ≃ Fin n := τ₂.trans τ₁
  have hτ0 : τ ⟨0, h0n⟩ = i := by
    have h01 : (⟨0, h0n⟩ : Fin n) ≠ ⟨1, h1n⟩ := by simp [Fin.ext_iff]
    simp [τ, τ₂, τ₁, Equiv.swap_apply_of_ne_of_ne h01 hj₁0.symm]
  have hτ1 : τ ⟨1, h1n⟩ = j := by
    simp [τ, τ₂, j₁]
  have hmp := measurePreserving_rowPerm μ n k τ
  have hpre :
      (fun (x : Fin n × Fin k → ℝ) (p : Fin n × Fin k) ↦ x (τ.symm p.1, p.2)) ⁻¹'
          {x : Fin n × Fin k → ℝ |
            i ∈ paretoSet (fun a b ↦ x (a, b)) ∧ j ∈ paretoSet (fun a b ↦ x (a, b))} =
        {x : Fin n × Fin k → ℝ |
          ⟨0, h0n⟩ ∈ paretoSet (fun a b ↦ x (a, b)) ∧
          ⟨1, h1n⟩ ∈ paretoSet (fun a b ↦ x (a, b))} := by
    ext x
    simp only [mem_preimage, mem_ofPred_eq, mem_paretoSet_iff]
    rw [isParetoMax_comp_equiv (fun c b ↦ x (c, b)) τ.symm i,
      isParetoMax_comp_equiv (fun c b ↦ x (c, b)) τ.symm j]
    have hi' : τ.symm i = ⟨0, h0n⟩ := (τ.symm_apply_eq).2 hτ0.symm
    have hj' : τ.symm j = ⟨1, h1n⟩ := (τ.symm_apply_eq).2 hτ1.symm
    rw [hi', hj']
  have hm : MeasurableSet {x : Fin n × Fin k → ℝ |
      i ∈ paretoSet (fun a b ↦ x (a, b)) ∧ j ∈ paretoSet (fun a b ↦ x (a, b))} :=
    (measurableSet_mem_paretoSet n k i).inter (measurableSet_mem_paretoSet n k j)
  rw [jointParetoProb_def, dite_eq_left hn, ← hmp.measureReal_preimage hm.nullMeasurableSet, hpre]

private lemma hasLaw_finArray {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k n : ℕ) :
    HasLaw (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω)
      (Measure.pi fun _ : Fin n × Fin k ↦ μ) P := by
  let castPair : Fin n × Fin k → ℕ × ℕ := fun p ↦ (p.1.1, p.2.1)
  have h_inj : Function.Injective castPair := fun p q h ↦ by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  exact (hiid.precomp h_inj).hasLaw_pi fun p ↦ hX p.1.1 p.2.1

/-- Universal i.i.d. bridge for strong Pareto membership: for any probability space `(Ω, P)` and
any doubly indexed i.i.d. array with marginal law `μ`, the probability that index `i` belongs to
the random strong Pareto front equals `paretoProb μ k n`. -/
theorem probReal_mem_randomParetoSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k n : ℕ) (i : Fin n) :
    P.real {ω | i ∈ randomParetoSet X k n ω} = paretoProb μ k n := by
  have hμ : IsProbabilityMeasure μ := (hX 0 0).isProbabilityMeasure_iff.mp inferInstance
  have hlaw := hasLaw_finArray hiid hX k n
  have heq : {ω | i ∈ randomParetoSet X k n ω} =
      {ω | i ∈ paretoSet (fun a b ↦ (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) ω (a, b))} :=
    rfl
  rw [heq, hlaw.measureReal_eq (measurableSet_mem_paretoSet n k i),
    probReal_mem_paretoSet_eq μ k n i]

/-- Specialization of `probReal_mem_randomParetoSet_eq` to index `0`. -/
theorem probReal_zero_mem_randomParetoSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k : ℕ) {n : ℕ} (hn : 0 < n) :
    P.real {ω | ⟨0, hn⟩ ∈ randomParetoSet X k n ω} = paretoProb μ k n :=
  probReal_mem_randomParetoSet_eq hiid hX k n ⟨0, hn⟩

/-- Universal i.i.d. bridge for weak Pareto membership: for any probability space `(Ω, P)` and
any doubly indexed i.i.d. array with marginal law `μ`, the probability that index `i` belongs to
the random weak Pareto front equals `weakParetoProb μ k n`. -/
theorem probReal_mem_randomWeakParetoSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k n : ℕ) (i : Fin n) :
    P.real {ω | i ∈ randomWeakParetoSet X k n ω} = weakParetoProb μ k n := by
  have hμ : IsProbabilityMeasure μ := (hX 0 0).isProbabilityMeasure_iff.mp inferInstance
  have hlaw := hasLaw_finArray hiid hX k n
  have heq : {ω | i ∈ randomWeakParetoSet X k n ω} =
      {ω | i ∈ weakParetoSet
        (fun a b ↦ (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) ω (a, b))} :=
    rfl
  rw [heq, hlaw.measureReal_eq (measurableSet_mem_weakParetoSet n k i),
    probReal_mem_weakParetoSet_eq μ k n i]

/-- Universal i.i.d. bridge for the joint event that indices `0` and `1` (or any distinct pair)
both belong to the random strong Pareto front. -/
theorem probReal_pair_mem_randomParetoSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    P.real {ω | i ∈ randomParetoSet X k n ω ∧ j ∈ randomParetoSet X k n ω} =
      jointParetoProb μ k n := by
  have hμ : IsProbabilityMeasure μ := (hX 0 0).isProbabilityMeasure_iff.mp inferInstance
  have hlaw := hasLaw_finArray hiid hX k n
  have heq : {ω | i ∈ randomParetoSet X k n ω ∧ j ∈ randomParetoSet X k n ω} =
      {ω | i ∈ paretoSet (fun a b ↦ (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) ω (a, b)) ∧
        j ∈ paretoSet (fun a b ↦ (fun ω (p : Fin n × Fin k) ↦ X p.1.1 p.2.1 ω) ω (a, b))} :=
    rfl
  rw [heq, hlaw.measureReal_eq
      (p := fun x : Fin n × Fin k → ℝ ↦
        i ∈ paretoSet (fun a b ↦ x (a, b)) ∧ j ∈ paretoSet (fun a b ↦ x (a, b)))
      ((measurableSet_mem_paretoSet n k i).inter (measurableSet_mem_paretoSet n k j)),
    probReal_pair_mem_paretoSet_eq μ k n hij]

/-- Specialization of `probReal_pair_mem_randomParetoSet_eq` to indices `0` and `1`. -/
theorem probReal_zero_one_mem_randomParetoSet_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    P.real {ω | ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hn⟩ ∈ randomParetoSet X k n ω ∧
        ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hn⟩ ∈ randomParetoSet X k n ω} =
      jointParetoProb μ k n :=
  probReal_pair_mem_randomParetoSet_eq hiid hX k n (by simp [Fin.ext_iff])

end ProbabilisticModel

/-! ### 3. Inequalities, Atomless Invariance, and Extremal Bounds (Proposition 1) -/

section ComparisonAndAtomless

/-- For any finite measure `μ`, the strong Pareto probability never exceeds the weak Pareto
probability. -/
theorem paretoProb_le_weakParetoProb (μ : Measure ℝ) [IsFiniteMeasure μ] (k n : ℕ) :
    paretoProb μ k n ≤ weakParetoProb μ k n := by
  rw [paretoProb_def, weakParetoProb_def]
  split_ifs with hn
  · refine measureReal_mono fun x hx ↦ ?_
    exact paretoSet_subset_weakParetoSet (fun i r ↦ x (i, r)) hx
  · exact le_rfl

private lemma measure_pi_eq_zero_of_ne {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {p q : ι} (hpq : p ≠ q) :
    Measure.pi (fun _ : ι ↦ μ) {x : ι → ℝ | x p = x q} = 0 := by
  have hind : IndepFun (fun x : ι → ℝ ↦ x p) (fun x : ι → ℝ ↦ x q)
      (Measure.pi fun _ : ι ↦ μ) :=
    (iIndepFun_pi (μ := fun _ : ι ↦ μ) (fun _ ↦ aemeasurable_id)).indepFun hpq
  have hlaw : HasLaw (fun x : ι → ℝ ↦ (x p, x q)) (μ.prod μ) (Measure.pi fun _ : ι ↦ μ) :=
    (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_eval _ p).hasLaw
      (measurePreserving_eval _ q).hasLaw).1 hind
  rw [hlaw.measure_eq (p := fun z : ℝ × ℝ ↦ z.1 = z.2) measurableSet_diagonal]
  change (μ.prod μ) (diagonal ℝ) = 0
  rw [Measure.prod_apply measurableSet_diagonal]
  have hzero : ∀ a : ℝ, μ (Prod.mk a ⁻¹' diagonal ℝ) = 0 := fun a ↦ by
    have hpre : Prod.mk a ⁻¹' diagonal ℝ = {a} := by
      ext b
      simp [diagonal, eq_comm]
    rw [hpre, measure_singleton]
  simp_rw [hzero, lintegral_zero]

/-- When `μ` is an atomless probability measure (`NullSingletonClass μ`) and `1 ≤ k`, the strong
and weak Pareto probabilities coincide. -/
theorem paretoProb_eq_weakParetoProb_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    paretoProb μ k n = weakParetoProb μ k n := by
  rw [paretoProb_def, weakParetoProb_def]
  split_ifs with hn
  swap
  · rfl
  refine measureReal_congr ?_
  let r₀ : Fin k := ⟨0, hk⟩
  have hno_ties : ∀ᵐ x ∂(Measure.pi fun _ : Fin n × Fin k ↦ μ),
      ∀ i j : Fin n, i ≠ j → x (i, r₀) ≠ x (j, r₀) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ (h hij).elim
    · have hpq : (i, r₀) ≠ (j, r₀) := fun h ↦ hij (congrArg Prod.fst h)
      have hnull := measure_pi_eq_zero_of_ne μ hpq
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx _
      exact hx
  refine hno_ties.mono fun x hx ↦ ?_
  change (⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))) ↔
    (⟨0, hn⟩ ∈ weakParetoSet (fun i r ↦ x (i, r)))
  refine ⟨fun h ↦ paretoSet_subset_weakParetoSet _ h, fun h ↦ ?_⟩
  rw [mem_paretoSet_iff]
  intro j hj hle
  refine (mem_weakParetoSet_iff _ _).1 h j hj (lt_of_le_of_ne hle fun heq ↦ ?_)
  have hcoord : x (⟨0, hn⟩, r₀) = x (j, r₀) := congrFun heq r₀
  exact hx ⟨0, hn⟩ j hj.symm hcoord

private lemma hasLaw_coordMap {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf_meas : AEMeasurable f ν) (hf_map : ν.map f = μ)
    (n k : ℕ) :
    HasLaw (fun (u : Fin n × Fin k → ℝ) (p : Fin n × Fin k) ↦ f (u p))
      (Measure.pi fun _ : Fin n × Fin k ↦ μ) (Measure.pi fun _ : Fin n × Fin k ↦ ν) := by
  have hsf : ∀ p : Fin n × Fin k, SigmaFinite (ν.map f) := fun _ ↦ by
    rw [hf_map]; infer_instance
  refine ⟨aemeasurable_pi_iff.mpr fun p ↦ hf_meas.comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval _ p), ?_⟩
  rw [Measure.pi_map_pi (fun _ ↦ hf_meas)]
  simp [hf_map]

private lemma paretoProb_le_of_map {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf_meas : AEMeasurable f ν) (hf_map : ν.map f = μ)
    {s : Set ℝ} (hs_ae : ∀ᵐ t ∂ν, t ∈ s) (hf_mono : MonotoneOn f s) (k n : ℕ) :
    paretoProb μ k n ≤ paretoProb ν k n := by
  rw [paretoProb_def, paretoProb_def]
  split_ifs with hn
  swap
  · exact le_rfl
  let Pν := Measure.pi (fun _ : Fin n × Fin k ↦ ν)
  let Pμ := Measure.pi (fun _ : Fin n × Fin k ↦ μ)
  let F : (Fin n × Fin k → ℝ) → (Fin n × Fin k → ℝ) := fun u p ↦ f (u p)
  have hF_law : HasLaw F Pμ Pν := hasLaw_coordMap hf_meas hf_map n k
  let E : Set (Fin n × Fin k → ℝ) :=
    {x | ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  have hEq_prob : Pμ.real E = Pν.real (F ⁻¹' E) :=
    (hF_law.measureReal_eq (p := fun x : Fin n × Fin k → ℝ ↦
      ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))) (measurableSet_mem_paretoSet n k ⟨0, hn⟩)).symm
  change Pμ.real E ≤ Pν.real E
  rw [hEq_prob]
  have hae_mem : ∀ᵐ u ∂Pν, ∀ p : Fin n × Fin k, u p ∈ s := by
    rw [ae_all_iff]
    exact fun p ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n × Fin k ↦ ν) (i := p)).eventually
      hs_ae
  have hae_sub : F ⁻¹' E ≤ᵐ[Pν] E := hae_mem.mono fun u hu hFu ↦ by
    change u ∈ E
    change u ∈ F ⁻¹' E at hFu
    rw [mem_ofPred_eq, mem_paretoSet_iff]
    exact isParetoMax_of_monotoneOn (fun i r ↦ hu (i, r)) hf_mono ((mem_paretoSet_iff _ _).1 hFu)
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_sub)

private lemma paretoProb_eq_of_map {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf_meas : AEMeasurable f ν) (hf_map : ν.map f = μ)
    {s : Set ℝ} (hs_ae : ∀ᵐ t ∂ν, t ∈ s) (hf_strict : StrictMonoOn f s) (k n : ℕ) :
    paretoProb μ k n = paretoProb ν k n := by
  rw [paretoProb_def, paretoProb_def]
  split_ifs with hn
  swap
  · rfl
  let Pν := Measure.pi (fun _ : Fin n × Fin k ↦ ν)
  let Pμ := Measure.pi (fun _ : Fin n × Fin k ↦ μ)
  let F : (Fin n × Fin k → ℝ) → (Fin n × Fin k → ℝ) := fun u p ↦ f (u p)
  have hF_law : HasLaw F Pμ Pν := hasLaw_coordMap hf_meas hf_map n k
  let E : Set (Fin n × Fin k → ℝ) :=
    {x | ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))}
  have hEq_prob : Pμ.real E = Pν.real (F ⁻¹' E) :=
    (hF_law.measureReal_eq (p := fun x : Fin n × Fin k → ℝ ↦
      ⟨0, hn⟩ ∈ paretoSet (fun i r ↦ x (i, r))) (measurableSet_mem_paretoSet n k ⟨0, hn⟩)).symm
  change Pμ.real E = Pν.real E
  rw [hEq_prob]
  have hae_mem : ∀ᵐ u ∂Pν, ∀ p : Fin n × Fin k, u p ∈ s := by
    rw [ae_all_iff]
    exact fun p ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n × Fin k ↦ ν) (i := p)).eventually
      hs_ae
  refine measureReal_congr (hae_mem.mono fun u hu ↦ ?_)
  change (u ∈ F ⁻¹' E) ↔ (u ∈ E)
  simp only [mem_preimage, E, mem_ofPred_eq, mem_paretoSet_iff, F]
  exact isParetoMax_of_strictMonoOn (fun i r ↦ hu (i, r)) hf_strict ⟨0, hn⟩

private lemma uniformMeasure_zero_one_eq_restrict_Ioo :
    TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm

private lemma ae_mem_Ioo_uniformMeasure_zero_one :
    ∀ᵐ t ∂TauCeti.Probability.uniformMeasure 0 1, t ∈ Ioo (0 : ℝ) 1 := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact ae_restrict_mem measurableSet_Ioo

private lemma map_quantile_uniformMeasure_zero_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (TauCeti.Probability.uniformMeasure 0 1).map μ.quantile = μ := by
  rw [uniformMeasure_zero_one_eq_restrict_Ioo]
  exact Measure.map_quantile_volume_Ioo μ

/-- Every atomless real probability measure has the same strong Pareto probability as the
standard uniform distribution on `(0, 1]`. -/
theorem paretoProb_eq_uniform_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (k n : ℕ) :
    paretoProb μ k n = paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n :=
  paretoProb_eq_of_map (Measure.measurable_quantile μ).aemeasurable
    (map_quantile_uniformMeasure_zero_one μ) ae_mem_Ioo_uniformMeasure_zero_one
    (Measure.strictMonoOn_quantile_of_noAtoms μ) k n

/-- Every atomless real probability measure with `1 ≤ k` has the same weak Pareto probability as
the standard uniform distribution on `(0, 1]`. -/
theorem weakParetoProb_eq_uniform_of_nullSingletonClass (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    weakParetoProb μ k n = paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n := by
  rw [← paretoProb_eq_weakParetoProb_of_nullSingletonClass μ hk n]
  exact paretoProb_eq_uniform_of_nullSingletonClass μ k n

/-- **Upper extremal bound**: for every real probability measure `μ`, the strong Pareto
probability is bounded above by that of the standard uniform distribution on `(0, 1]`. -/
theorem paretoProb_le_uniform (μ : Measure ℝ) [IsProbabilityMeasure μ] (k n : ℕ) :
    paretoProb μ k n ≤ paretoProb (TauCeti.Probability.uniformMeasure 0 1) k n :=
  paretoProb_le_of_map (Measure.measurable_quantile μ).aemeasurable
    (map_quantile_uniformMeasure_zero_one μ) ae_mem_Ioo_uniformMeasure_zero_one
    (Measure.monotoneOn_quantile μ) k n

/-- **Lower extremal bound**: for every real probability measure `μ` and every threshold `x : ℝ`,
letting `p = 1 - cdf μ x`, the strong Pareto probability of `Ber(1, 0, p)` is bounded above by
that of `μ`. -/
theorem bernoulli_paretoProb_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) (k n : ℕ) :
    paretoProb
        (bernoulliMeasure (1 : ℝ) 0
          ⟨1 - cdf μ x, sub_nonneg.mpr (cdf_le_one μ x), sub_le_self 1 (cdf_nonneg μ x)⟩)
        k n ≤
      paretoProb μ k n := by
  let f : ℝ → ℝ := (Ioi x).indicator (fun _ ↦ (1 : ℝ))
  have hf_meas : Measurable f := measurable_const.indicator measurableSet_Ioi
  have hlaw : HasLaw f
      (bernoulliMeasure (1 : ℝ) 0
        ⟨μ.real (Ioi x), measureReal_nonneg, measureReal_le_one⟩) μ :=
    hasLaw_indicator_one_bernoulliMeasure measurableSet_Ioi.nullMeasurableSet
  have hp_eq : (⟨μ.real (Ioi x), measureReal_nonneg, measureReal_le_one⟩ : I) =
      ⟨1 - cdf μ x, sub_nonneg.mpr (cdf_le_one μ x), sub_le_self 1 (cdf_nonneg μ x)⟩ := by
    ext
    exact Measure.measureReal_Ioi_eq_one_sub_cdf μ x
  have hf_map : μ.map f = bernoulliMeasure (1 : ℝ) 0
      ⟨1 - cdf μ x, sub_nonneg.mpr (cdf_le_one μ x), sub_le_self 1 (cdf_nonneg μ x)⟩ := by
    rw [← hp_eq]
    exact hlaw.map_eq
  have hf_mono : MonotoneOn f univ := by
    intro a _ b _ hab
    simp only [f, indicator_apply, mem_Ioi]
    split_ifs with ha hb hb
    · exact le_rfl
    · exact (hb (ha.trans_le hab)).elim
    · exact zero_le_one
    · exact le_rfl
  exact paretoProb_le_of_map hf_meas.aemeasurable hf_map (ae_of_all _ fun _ ↦ mem_univ _)
    hf_mono k n

end ComparisonAndAtomless

/-! ### 4. Fixed-Dimension Almost-Sure Vanishing (Initial Observation 1) -/

section FixedDimensionVanishing

private lemma measure_Ici_eq_zero_ae_false (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    μ {x : ℝ | μ (Ici x) = 0} = 0 := by
  let A : Set ℝ := {x : ℝ | μ (Ici x) = 0}
  by_cases hAne : A.Nonempty
  swap
  · change μ A = 0
    rw [not_nonempty_iff_eq_empty.mp hAne, measure_empty]
  by_cases hAbdd : BddBelow A
  · let a : ℝ := sInf A
    by_cases ha : a ∈ A
    · refine measure_mono_null (fun x hx ↦ ?_) ha
      exact csInf_le hAbdd hx
    · have hcov : A ⊆ ⋃ m : ℕ, Ici (a + 1 / ((m : ℝ) + 1)) := by
        intro x hx
        have hax : a < x := lt_of_le_of_ne (csInf_le hAbdd hx) (fun h ↦ ha (h ▸ hx))
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hax)
        refine mem_iUnion.2 ⟨m, mem_Ici.2 ?_⟩
        linarith
      refine measure_mono_null hcov (measure_iUnion_null fun m ↦ ?_)
      have hlt : a < a + 1 / ((m : ℝ) + 1) := by
        have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
        linarith
      obtain ⟨y, hyA, hy⟩ := exists_lt_of_csInf_lt hAne hlt
      exact measure_mono_null (Ici_subset_Ici.2 hy.le) hyA
  · exfalso
    have hall : ∀ y : ℝ, μ (Ici y) = 0 := by
      intro y
      rw [bddBelow_def] at hAbdd
      push Not at hAbdd
      obtain ⟨x, hxA, hxy⟩ := hAbdd y
      exact le_antisymm (le_trans (measure_mono (Ici_subset_Ici.2 hxy.le)) (le_of_eq hxA))
        zero_le
    have huniv : (univ : Set ℝ) = ⋃ n : ℕ, Ici (-(n : ℝ)) := by
      ext y
      simp only [mem_univ, mem_iUnion, mem_Ici, true_iff]
      obtain ⟨n, hn⟩ := exists_nat_ge (-y)
      exact ⟨n, by linarith⟩
    have h0 : μ (univ : Set ℝ) = 0 := by
      rw [huniv]
      exact measure_iUnion_null fun n ↦ hall (-(n : ℝ))
    exact one_ne_zero (measure_univ.symm.trans h0)

private lemma ae_measureReal_Ici_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, 0 < μ.real (Ici x) := by
  have hnull := measure_Ici_eq_zero_ae_false μ
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hx0 : μ (Ici x) ≠ 0 := hx
  rw [measureReal_def]
  exact ENNReal.toReal_pos hx0 (measure_ne_top μ _)

private lemma measurePreserving_uncurry_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] (m k : ℕ) :
    MeasurePreserving (fun (f : Fin m → Fin k → ℝ) (p : Fin m × Fin k) ↦ f p.1 p.2)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin k ↦ μ)
      (Measure.pi fun _ : Fin m × Fin k ↦ μ) := by
  refine ⟨measurable_pi_iff.mpr fun p ↦
      (measurable_pi_apply p.2).comp (measurable_pi_apply p.1), (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  have hpre :
      (fun (f : Fin m → Fin k → ℝ) (p : Fin m × Fin k) ↦ f p.1 p.2) ⁻¹' Set.pi univ s =
        Set.pi univ (fun i : Fin m ↦ Set.pi univ (fun r : Fin k ↦ s (i, r))) := by
    ext f
    simp [Set.mem_pi]
  rw [Measure.map_apply (measurable_pi_iff.mpr fun p ↦
        (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) (MeasurableSet.univ_pi hs),
    hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p : Fin m × Fin k ↦ μ (s p)).symm

private lemma paretoProb_succ_eq_integral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (k N : ℕ) :
    paretoProb μ k (N + 1) =
      ∫ y₀ : Fin k → ℝ, (1 - ∏ r : Fin k, μ.real (Ici (y₀ r))) ^ N
        ∂(Measure.pi fun _ : Fin k ↦ μ) := by
  let νk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let PN : Measure (Fin N → Fin k → ℝ) := Measure.pi fun _ : Fin N ↦ νk
  let P1N : Measure (Fin (N + 1) → Fin k → ℝ) := Measure.pi fun _ : Fin (N + 1) ↦ νk
  let eSplit := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Fin k → ℝ) 0).symm
  have heSplit : MeasurePreserving eSplit (νk.prod PN) P1N :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (N + 1) ↦ νk) 0).symm
  let Φ : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → Fin (N + 1) × Fin k → ℝ :=
    fun z p ↦ eSplit z p.1 p.2
  have hΦ : MeasurePreserving Φ (νk.prod PN) (Measure.pi fun _ : Fin (N + 1) × Fin k ↦ μ) :=
    (measurePreserving_uncurry_pi μ (N + 1) k).comp heSplit
  let S : Set ((Fin k → ℝ) × (Fin N → Fin k → ℝ)) :=
    {z | ∀ j : Fin N, ¬ (z.1 ≤ z.2 j)}
  have hpre : Φ ⁻¹' {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} = S := by
    ext ⟨y₀, y⟩
    have he₀ : eSplit (y₀, y) 0 = y₀ := by
      simp [eSplit]
    have he_succ : ∀ j : Fin N, eSplit (y₀, y) j.succ = y j := fun j ↦ by
      simp [eSplit]
    simp only [mem_preimage, mem_ofPred_eq, mem_paretoSet_iff, isParetoMax_def, S]
    constructor
    · intro h j hle
      refine h j.succ (Fin.succ_ne_zero j) ?_
      change eSplit (y₀, y) 0 ≤ eSplit (y₀, y) j.succ
      simpa [he₀, he_succ j] using hle
    · intro h i hi hle
      induction i using Fin.cases with
      | zero => exact (hi rfl).elim
      | succ j =>
        refine h j ?_
        simpa [Φ, he₀, he_succ j] using hle
  have hm0 : MeasurableSet {x : Fin (N + 1) × Fin k → ℝ |
      ⟨0, Nat.succ_pos N⟩ ∈ paretoSet (fun i r ↦ x (i, r))} :=
    measurableSet_mem_paretoSet (N + 1) k ⟨0, Nat.succ_pos N⟩
  have hS_meas : MeasurableSet S := by
    rw [← hpre]
    exact hm0.preimage hΦ.measurable
  rw [paretoProb_def, dite_eq_left (Nat.succ_pos N),
    ← hΦ.measureReal_preimage hm0.nullMeasurableSet, hpre, ← integral_indicator_one hS_meas]
  have hint : Integrable (S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ))
      (νk.prod PN) :=
    (integrable_const (1 : ℝ)).indicator hS_meas
  rw [integral_prod _ hint]
  refine integral_congr_ae (ae_of_all _ fun y₀ ↦ ?_)
  dsimp only
  have hslice_eq :
      (fun y : Fin N → Fin k → ℝ ↦
          S.indicator (1 : (Fin k → ℝ) × (Fin N → Fin k → ℝ) → ℝ) (y₀, y)) =
        (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}).indicator 1 := by
    classical
    ext y
    rw [indicator_apply, indicator_apply]
    simp [S]
  have hslice_meas :
      MeasurableSet (Set.pi univ fun _ : Fin N ↦ {z : Fin k → ℝ | ¬ (y₀ ≤ z)}) := by
    have hset : {z : Fin k → ℝ | y₀ ≤ z} = Set.pi univ (fun r : Fin k ↦ Ici (y₀ r)) := by
      ext z
      simp [Pi.le_def]
    have hm : MeasurableSet {z : Fin k → ℝ | y₀ ≤ z} := by
      rw [hset]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
    exact MeasurableSet.univ_pi fun _ ↦ hm.compl
  rw [hslice_eq, integral_indicator_one hslice_meas, measureReal_def, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  congr 1
  have hset : {z : Fin k → ℝ | y₀ ≤ z} = Set.pi univ (fun r : Fin k ↦ Ici (y₀ r)) := by
    ext z
    simp [Pi.le_def]
  have hm : MeasurableSet {z : Fin k → ℝ | y₀ ≤ z} := by
    rw [hset]
    exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ici
  rw [← measureReal_def, show {z : Fin k → ℝ | ¬ (y₀ ≤ z)} = {z : Fin k → ℝ | y₀ ≤ z}ᶜ from rfl,
    probReal_compl_eq_one_sub hm, hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- For any fixed dimension `k : ℕ` and any real probability law `μ`, `paretoProb μ k n → 0` as
`n → ∞`. -/
theorem tendsto_paretoProb_atTop_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℕ) :
    Tendsto (fun n ↦ paretoProb μ k n) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  let νk : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ μ
  let g : (Fin k → ℝ) → ℝ := fun y₀ ↦ 1 - ∏ r : Fin k, μ.real (Ici (y₀ r))
  have hanti : Antitone (fun x : ℝ ↦ μ.real (Ici x)) :=
    fun a b hab ↦ measureReal_mono (Ici_subset_Ici.2 hab)
  have hg_meas : Measurable g :=
    measurable_const.sub (Finset.measurable_prod _ fun r _ ↦
      hanti.measurable.comp (measurable_pi_apply r))
  have hg_nonneg : ∀ y₀ : Fin k → ℝ, 0 ≤ g y₀ := fun y₀ ↦ by
    refine sub_nonneg.mpr (Finset.prod_le_one₀ (fun r _ ↦ measureReal_nonneg) fun r _ ↦ ?_)
    exact measureReal_le_one
  have hg_le_one : ∀ y₀ : Fin k → ℝ, g y₀ ≤ 1 := fun y₀ ↦ by
    refine sub_le_self 1 (Finset.prod_nonneg fun r _ ↦ measureReal_nonneg)
  have hg_lt_one_ae : ∀ᵐ y₀ ∂νk, g y₀ < 1 := by
    have hpos_ae : ∀ᵐ y₀ ∂νk, ∀ r : Fin k, 0 < μ.real (Ici (y₀ r)) := by
      rw [ae_all_iff]
      exact fun r ↦ (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin k ↦ μ) (i := r)).eventually
        (ae_measureReal_Ici_pos μ)
    filter_upwards [hpos_ae] with y₀ hy₀
    exact sub_lt_self 1 (Finset.prod_pos fun r _ ↦ hy₀ r)
  have hlim : Tendsto (fun N : ℕ ↦ ∫ y₀ : Fin k → ℝ, g y₀ ^ N ∂νk)
      atTop (𝓝 (∫ _ : Fin k → ℝ, (0 : ℝ) ∂νk)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hg_meas.pow_const N).aestronglyMeasurable) (integrable_const 1)
      (fun N ↦ ae_of_all _ fun y₀ ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (pow_nonneg (hg_nonneg y₀) N)]
      exact pow_le_one₀ (hg_nonneg y₀) (hg_le_one y₀)
    · filter_upwards [hg_lt_one_ae] with y₀ hy₀
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (hg_nonneg y₀) hy₀
  simp only [integral_zero] at hlim
  exact hlim.congr fun N ↦ (paretoProb_succ_eq_integral μ k N).symm

/-- **Initial observation (vanishing at fixed dimension)**: for any fixed `k : ℕ` (in particular
`k ≥ 1`) and any doubly indexed i.i.d. array of real random variables with marginal law `μ`, almost
surely index `0` is eventually absent from `randomParetoSet X k n` for all large `n`. -/
theorem ae_eventually_not_mem_randomParetoSet_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k : ℕ) :
    ∀ᵐ ω ∂P, ∃ N ≥ 1, ∀ n ≥ N, ∀ (hn : 0 < n), ⟨0, hn⟩ ∉ randomParetoSet X k n ω := by
  let E : ℕ → Set Ω := fun N ↦ {ω | ⟨0, Nat.succ_pos N⟩ ∈ randomParetoSet X k (N + 1) ω}
  have hanti : ∀ {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) {ω : Ω},
      ⟨0, Nat.lt_of_lt_of_le hm hmn⟩ ∈ randomParetoSet X k n ω →
        ⟨0, hm⟩ ∈ randomParetoSet X k m ω := by
    intro m n hm hmn ω hn_mem
    rw [mem_randomParetoSet_iff, isParetoMax_def] at hn_mem ⊢
    intro j hj hle
    refine hn_mem ⟨j.1, j.2.trans_le hmn⟩ ?_ hle
    intro heq
    apply hj
    exact Fin.ext (by simpa using congrArg Fin.val heq)
  have hP_E : Tendsto (fun N ↦ P (E N)) atTop (𝓝 0) := by
    have hreal :
        Tendsto (fun N ↦ ENNReal.ofReal (P.real (E N))) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((tendsto_paretoProb_atTop_zero μ k).comp (tendsto_add_atTop_nat 1)).congr fun N ↦
          (probReal_zero_mem_randomParetoSet_eq hiid hX k (Nat.succ_pos N)).symm)
    simpa [ENNReal.ofReal_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      using hreal
  have hinter : P (⋂ N : ℕ, E N) = 0 := by
    refine le_antisymm ?_ zero_le
    exact ge_of_tendsto hP_E (Eventually.of_forall fun N ↦ measure_mono (iInter_subset E N))
  filter_upwards [compl_mem_ae_iff.mpr hinter] with ω hω
  rw [mem_compl_iff, mem_iInter, not_forall] at hω
  obtain ⟨N, hN⟩ := hω
  refine ⟨N + 1, Nat.le_add_left 1 N, fun n hn hn0 hmem ↦ ?_⟩
  exact hN (hanti (Nat.succ_pos N) hn hmem)

/-- Equivalent indicator-limit formulation of the initial observation: for any fixed `k : ℕ` (in
particular `k ≥ 1`), the indicator of `0 ∈ randomParetoSet X k n` converges to `0` almost surely
as `n → ∞`. -/
theorem ae_tendsto_indicator_randomParetoSet_zero
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {X : ℕ → ℕ → Ω → ℝ}
    (hiid : iIndepFun (fun p : ℕ × ℕ ↦ X p.1 p.2) P)
    (hX : ∀ i j, HasLaw (X i j) μ P) (k : ℕ) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ if h : 0 < n then
        (if ⟨0, h⟩ ∈ randomParetoSet X k n ω then (1 : ℝ) else 0) else 0)
      atTop (𝓝 0) := by
  filter_upwards [ae_eventually_not_mem_randomParetoSet_zero hiid hX k] with ω ⟨N, _, hN⟩
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩)
  dsimp only
  by_cases h0 : 0 < n
  · rw [dite_eq_left h0, ite_eq_right (hN n hn h0)]
  · rw [dite_eq_right h0]

end FixedDimensionVanishing

end Papers.arxiv_2112_15534
