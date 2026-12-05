module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İlker Bayram, "Time-Series Estimation from
   Randomly Time-Warped Observations", arXiv:2112.01464 (v1), https://arxiv.org/abs/2112.01464.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.WeightedLaplacian
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Dirichlet Centrality and Boundary-Swap Expectation

This module formalizes the discrete heat-diffusion steady state, two-terminal discrete Dirichlet
random temperature field, expectation identity $\mathbb{E}[X_k] = 1/2$, variance centrality
estimator (Algorithm 1), and 2D rectangular grid asymmetric-arc example (Example 1) of Section 3
(`sec:median`) of İlker Bayram, *Time-Series Estimation from Randomly Time-Warped Observations*
(`arXiv:2112.01464v1`).

## Main declarations

- `Papers.arxiv_2112_01464.DistinctSeedPair`: type of ordered pairs `(i₀, i₁)` of distinct
  vertices `i₀ ≠ i₁`.
- `Papers.arxiv_2112_01464.swapSeedPair`: involution `(i₀, i₁) ↦ (i₁, i₀)` swapping boundary
  terminals.
- `Papers.arxiv_2112_01464.dirichletRandomVar`: unique two-terminal discrete Dirichlet
  solution `X(i₀, i₁) : V → ℝ` with `X(i₀) = 0` and `X(i₁) = 1`.
- `Papers.arxiv_2112_01464.dirichletRandomVar_swap`: boundary-swap symmetry
  `X(i₁, i₀) = 1 - X(i₀, i₁)`.
- `Papers.arxiv_2112_01464.expected_dirichletRandomVar_eq_half`: Proposition 2 of
  `arXiv:2112.01464v1`, proving $\mathbb{E}[X_k] = 1/2$ for every node `k` under any
  swap-invariant probability measure on distinct seed pairs (and in particular under the uniform
  distribution `uniformDistinctSeedMeasure`).
- `Papers.arxiv_2112_01464.variance_dirichletRandomVar_eq`: identity
  $\mathrm{Var}(X_k) = \mathbb{E}[(X_k - 1/2)^2]$.
- `Papers.arxiv_2112_01464.algoCenter`: Algorithm 1 (`algo:center`), computing the inverse
  centrality score $c_k = (J - 1)^{-1} \sum_{j=0}^{J-1} (x^{(j)}_k - 1/2)^2$.
- `Papers.arxiv_2112_01464.grid4Weights`, `Papers.arxiv_2112_01464.asymmetricArcSet`:
  2D 4-neighbor rectangular grid Laplacian and asymmetric arc witness (`ex:dirichlet`) where the
  Euclidean ensemble average lies outside the set while the minimum-variance central node lies
  inside the set.

## Source correspondence

- `main.tex`:
  - `eqn:heat` (`main.tex:220-231`): `discreteHeatStep_steadyState_iff`
  - `eqn:dirichlet` (`main.tex:233`): `dirichletRandomVar`, `dirichletRandomVar_mem_Icc`
  - `ex:dirichlet` (`main.tex:237-240`, `274-276`): `grid4Adj`, `grid4Weights`,
    `asymmetricArcSet`, `asymmetricArcSet_mean_not_mem`, `asymmetricArcSet_center_lt_endpoints`
  - Proposition 2 (`main.tex:249-260`): `dirichletRandomVar_swap`,
    `dirichletRandomVar_add_swap_div_two`, `expected_dirichletRandomVar_eq_half`,
    `expected_dirichletRandomVar_uniform_eq_half`
  - Variance centrality & `algo:center` (`main.tex:261-272`): `variance_dirichletRandomVar_eq`,
    `algoCenter`, `algoCenter_nonneg`, `algoCenter_le`, `expected_algoCenter_eq`

## Formalization Notes

- In `main.tex:228`, the diagonal entry of the graph Laplacian $L$ is printed with a subscript typo
  $\sum_{k \ne i} w_{ij}$ instead of $\sum_{k \ne i} w_{ik}$ (tacitly corrected in Algorithm 2,
  `main.tex:310`). We use `SimpleGraph.edgeWeightLapMatrix`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory SimpleGraph
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2112_01464

section SeedPairs

variable {V : Type*}

/-- Ordered pairs `(i₀, i₁)` of distinct vertices `i₀ ≠ i₁` used as Dirichlet boundary seeds. -/
abbrev DistinctSeedPair (V : Type*) :=
  {p : V × V // p.1 ≠ p.2}

/-- Involution swapping the `0`- and `1`-temperature boundary terminals `(i₀, i₁) ↦ (i₁, i₀)`. -/
@[expose]
def swapSeedPair (p : DistinctSeedPair V) : DistinctSeedPair V :=
  ⟨(p.1.2, p.1.1), p.2.symm⟩

/-- Swapping seed terminals twice returns the original pair. -/
@[simp]
theorem swapSeedPair_swapSeedPair (p : DistinctSeedPair V) :
    swapSeedPair (swapSeedPair p) = p :=
  rfl

/-- First coordinate of `swapSeedPair p`. -/
@[simp]
theorem swapSeedPair_fst (p : DistinctSeedPair V) : (swapSeedPair p).1.1 = p.1.2 :=
  rfl

/-- Second coordinate of `swapSeedPair p`. -/
@[simp]
theorem swapSeedPair_snd (p : DistinctSeedPair V) : (swapSeedPair p).1.2 = p.1.1 :=
  rfl

/-- `swapSeedPair` is an involution on `DistinctSeedPair V`. -/
theorem swapSeedPair_involutive : Function.Involutive (swapSeedPair (V := V)) :=
  swapSeedPair_swapSeedPair

end SeedPairs

section HeatAndDirichlet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For positive step size `α > 0`, a discrete heat distribution `x` is a steady state of the
explicit Euler update `x^{k+1} - x^k = -α L x^k` if and only if `L x = 0`. -/
theorem discreteHeatStep_steadyState_iff {α : ℝ} (hα : 0 < α) (w : V → V → ℝ) (x : V → ℝ) :
    SimpleGraph.discreteHeatStep α w x = x ↔ SimpleGraph.edgeWeightLapMatrix w *ᵥ x = 0 :=
  SimpleGraph.discreteHeatStep_eq_self_iff (ne_of_gt hα) w x

/-- Unique steady-state temperature vector `X(i₀, i₁) : V → ℝ` solving the discrete Dirichlet
problem `L x = 0` on interior vertices with `x(i₀) = 0` and `x(i₁) = 1`. -/
noncomputable def dirichletRandomVar {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (p : DistinctSeedPair V) : V → ℝ :=
  SimpleGraph.discreteDirichletSolution hw_symm hw_nonneg hconn p.2 0 1

/-- Every component of the discrete Dirichlet temperature vector lies in `[0, 1]`. -/
theorem dirichletRandomVar_mem_Icc {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (p : DistinctSeedPair V) (k : V) :
    dirichletRandomVar hw_symm hw_nonneg hconn p k ∈ Set.Icc (0 : ℝ) 1 :=
  SimpleGraph.discreteDirichletSolution_mem_Icc hw_symm hw_nonneg hconn p.2 zero_le_one k

/-- Interchanging the boundary terminals `(i₀, i₁)` maps the discrete Dirichlet temperature field
`x` to `1 - x`. -/
theorem dirichletRandomVar_swap {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (p : DistinctSeedPair V) :
    dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) =
      (1 : V → ℝ) - dirichletRandomVar hw_symm hw_nonneg hconn p :=
  (SimpleGraph.one_sub_discreteDirichletSolution hw_symm hw_nonneg hconn p.2).symm

/-- For every pair of distinct seed terminals `p`, the average of the node-`k` temperature at `p`
and at `swapSeedPair p` equals `1 / 2`. -/
theorem dirichletRandomVar_add_swap_div_two {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (p : DistinctSeedPair V) (k : V) :
    (dirichletRandomVar hw_symm hw_nonneg hconn p k +
      dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k) / 2 = 1 / 2 := by
  rw [dirichletRandomVar_swap]
  simp only [Pi.sub_apply, Pi.one_apply]
  ring

/-- Proposition 2 of `arXiv:2112.01464v1`: under any probability measure `μ` on distinct seed
pairs that is invariant under swapping `(i₀, i₁) ↦ (i₁, i₀)`, the expected steady-state
temperature $\mathbb{E}[X_k]$ equals $1/2$ at every vertex `k`. -/
theorem expected_dirichletRandomVar_eq_half {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    [MeasurableSpace (DistinctSeedPair V)] (μ : Measure (DistinctSeedPair V))
    [IsProbabilityMeasure μ]
    (hswap_meas : Measurable (swapSeedPair (V := V)))
    (hswap_inv : Measure.map swapSeedPair μ = μ)
    (hX_meas : ∀ k : V, AEStronglyMeasurable
      (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ)
    (k : V) :
    ∫ p, dirichletRandomVar hw_symm hw_nonneg hconn p k ∂μ = 1 / 2 := by
  have hint : Integrable (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ := by
    refine Integrable.of_bound (hX_meas k) 1 (ae_of_all _ fun p ↦ ?_)
    have hmem := dirichletRandomVar_mem_Icc hw_symm hw_nonneg hconn p k
    rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]
    exact hmem.2
  have hmap : ∫ p, dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k ∂μ =
      ∫ p, dirichletRandomVar hw_symm hw_nonneg hconn p k ∂μ := by
    have h1 := (integral_map hswap_meas.aemeasurable (hswap_inv.symm ▸ hX_meas k)).symm
    simpa [hswap_inv] using h1
  have hsum : ∫ p, (dirichletRandomVar hw_symm hw_nonneg hconn p k +
      dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k) ∂μ = 1 := by
    have hpt : ∀ p, dirichletRandomVar hw_symm hw_nonneg hconn p k +
        dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k = 1 := fun p ↦ by
      rw [dirichletRandomVar_swap]
      simp
    simp [hpt]
  have hint_swap : Integrable
      (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k) μ := by
    have hcongr : (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn (swapSeedPair p) k) =
        fun p ↦ 1 - dirichletRandomVar hw_symm hw_nonneg hconn p k := by
      ext p; rw [dirichletRandomVar_swap]; simp
    rw [hcongr]
    exact (integrable_const (1 : ℝ)).sub hint
  rw [integral_add hint hint_swap, hmap] at hsum
  linarith

/-- Uniform probability measure over all ordered pairs of distinct vertices `(i₀, i₁)`. -/
noncomputable def uniformDistinctSeedMeasure
    [MeasurableSpace (DistinctSeedPair V)] :
    Measure (DistinctSeedPair V) :=
  Measure.uniformOfFinset Finset.univ

instance instIsProbabilityMeasureUniformDistinctSeedMeasure
    [Nonempty (DistinctSeedPair V)]
    [MeasurableSpace (DistinctSeedPair V)] [MeasurableSingletonClass (DistinctSeedPair V)] :
    IsProbabilityMeasure (uniformDistinctSeedMeasure (V := V)) where
  measure_univ := by
    have hcard_ne : ((Finset.univ : Finset (DistinctSeedPair V)).card : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr Finset.univ_nonempty.card_pos.ne'
    have hcard_top : ((Finset.univ : Finset (DistinctSeedPair V)).card : ℝ≥0∞) ≠ ∞ :=
      ENNReal.natCast_ne_top _
    rw [uniformDistinctSeedMeasure, Measure.uniformOfFinset_apply]
    simp only [Set.mem_univ, Finset.filter_true]
    exact ENNReal.div_self hcard_ne hcard_top

/-- The uniform measure on distinct seed pairs is invariant under swapping `(i₀, i₁)`. -/
theorem uniformDistinctSeedMeasure_map_swap
    [MeasurableSpace (DistinctSeedPair V)] [MeasurableSingletonClass (DistinctSeedPair V)] :
    Measure.map (swapSeedPair (V := V)) (uniformDistinctSeedMeasure (V := V)) =
      uniformDistinctSeedMeasure (V := V) := by
  have hmeas : Measurable (swapSeedPair (V := V)) := measurable_of_countable _
  ext s hs
  rw [Measure.map_apply hmeas hs, uniformDistinctSeedMeasure,
    Measure.uniformOfFinset_apply, Measure.uniformOfFinset_apply]
  congr 2
  refine Finset.card_bij (fun p _ ↦ swapSeedPair p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_preimage, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact swapSeedPair_involutive.injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨swapSeedPair q, ?_, swapSeedPair_swapSeedPair q⟩
    simp [hq]

/-- Corollary of Proposition 2 for the uniform random selection of distinct seed pairs used in
Algorithm 1: $\mathbb{E}[X_k] = 1/2$ for every vertex `k`. -/
theorem expected_dirichletRandomVar_uniform_eq_half {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    [Nonempty (DistinctSeedPair V)]
    [MeasurableSpace (DistinctSeedPair V)] [MeasurableSingletonClass (DistinctSeedPair V)]
    (k : V) :
    ∫ p, dirichletRandomVar hw_symm hw_nonneg hconn p k ∂(uniformDistinctSeedMeasure (V := V)) =
      1 / 2 :=
  expected_dirichletRandomVar_eq_half hw_symm hw_nonneg hconn
    (uniformDistinctSeedMeasure (V := V)) (measurable_of_countable _)
    uniformDistinctSeedMeasure_map_swap
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable) k

/-- Under any swap-invariant probability measure `μ`, the variance of `X_k` equals
$\mathbb{E}[(X_k - 1/2)^2]$. -/
theorem variance_dirichletRandomVar_eq {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    [MeasurableSpace (DistinctSeedPair V)] (μ : Measure (DistinctSeedPair V))
    [IsProbabilityMeasure μ]
    (hswap_meas : Measurable (swapSeedPair (V := V)))
    (hswap_inv : Measure.map swapSeedPair μ = μ)
    (hX_meas : ∀ k : V, AEStronglyMeasurable
      (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ)
    (k : V) :
    ProbabilityTheory.variance (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ =
      ∫ p, (dirichletRandomVar hw_symm hw_nonneg hconn p k - 1 / 2) ^ 2 ∂μ := by
  rw [ProbabilityTheory.variance_eq_integral (hX_meas k).aemeasurable,
    expected_dirichletRandomVar_eq_half hw_symm hw_nonneg hconn μ hswap_meas hswap_inv hX_meas k]

end HeatAndDirichlet

section AlgorithmOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Algorithm 1 (`algo:center`) of `arXiv:2112.01464v1`: sample-variance inverse centrality score
$c_k = (J - 1)^{-1} \sum_{j=0}^{J-1} (x^{(j)}_k - 1/2)^2$ across `J` random Dirichlet trials. -/
@[expose]
noncomputable def algoCenter {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair V) (k : V) : ℝ :=
  ((J : ℝ) - 1)⁻¹ *
    ∑ j : Fin J, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2

/-- Unfolded formula for `algoCenter`. -/
theorem algoCenter_def {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    (J : ℕ) (seeds : Fin J → DistinctSeedPair V) (k : V) :
    algoCenter hw_symm hw_nonneg hconn J seeds k =
      ((J : ℝ) - 1)⁻¹ *
        ∑ j : Fin J, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2 :=
  rfl

/-- For `J ≥ 2`, the inverse centrality score computed by Algorithm 1 is non-negative. -/
theorem algoCenter_nonneg {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    {J : ℕ} (hJ : 2 ≤ J) (seeds : Fin J → DistinctSeedPair V) (k : V) :
    0 ≤ algoCenter hw_symm hw_nonneg hconn J seeds k := by
  rw [algoCenter_def]
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.ofNat_le_cast.mpr hJ
    linarith
  refine mul_nonneg (inv_nonneg.mpr hJ1.le) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- By the discrete maximum principle $x^{(j)}_k \in [0, 1]$, every squared deviation satisfies
$(x^{(j)}_k - 1/2)^2 \le 1/4$, bounding `algoCenter` above by $J / (4(J - 1))$. -/
theorem algoCenter_le {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    {J : ℕ} (hJ : 2 ≤ J) (seeds : Fin J → DistinctSeedPair V) (k : V) :
    algoCenter hw_symm hw_nonneg hconn J seeds k ≤ (J : ℝ) / (4 * ((J : ℝ) - 1)) := by
  rw [algoCenter_def]
  have hJ1 : (0 : ℝ) < (J : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (J : ℝ) := Nat.ofNat_le_cast.mpr hJ
    linarith
  have hsum : ∑ j : Fin J, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2 ≤
      (J : ℝ) * (1 / 4) := by
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin J)),
        (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2 ≤ 1 / 4 := by
      intro j _
      have hmem := dirichletRandomVar_mem_Icc hw_symm hw_nonneg hconn (seeds j) k
      have habs : |dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      nlinarith [abs_nonneg (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2),
        sq_abs (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2)]
    calc
      ∑ j : Fin J, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2
        ≤ ∑ _j : Fin J, (1 / 4 : ℝ) := Finset.sum_le_sum hterm
      _ = (J : ℝ) * (1 / 4) := by simp
  calc
    ((J : ℝ) - 1)⁻¹ *
        ∑ j : Fin J, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j) k - 1 / 2) ^ 2
      ≤ ((J : ℝ) - 1)⁻¹ * ((J : ℝ) * (1 / 4)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hJ1.le)
    _ = (J : ℝ) / (4 * ((J : ℝ) - 1)) := by field_simp

/-- Expected value of Algorithm 1's inverse centrality score when each trial seed pair has
swap-invariant marginal distribution `μ`. -/
theorem expected_algoCenter_eq {w : V → V → ℝ}
    (hw_symm : ∀ i j, w i j = w j i) (hw_nonneg : ∀ i j, 0 ≤ w i j)
    (hconn : (SimpleGraph.weightedSupportGraph hw_symm).Connected)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [MeasurableSpace (DistinctSeedPair V)] (μ : Measure (DistinctSeedPair V))
    [IsProbabilityMeasure μ]
    (hswap_meas : Measurable (swapSeedPair (V := V)))
    (hswap_inv : Measure.map swapSeedPair μ = μ)
    (hX_meas : ∀ k : V, AEStronglyMeasurable
      (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ)
    (J : ℕ) (seeds : Fin J → Ω → DistinctSeedPair V)
    (hseeds_meas : ∀ j : Fin J, Measurable (seeds j))
    (hseeds_law : ∀ j : Fin J, Measure.map (seeds j) P = μ)
    (k : V) :
    ∫ ω, algoCenter hw_symm hw_nonneg hconn J (fun j ↦ seeds j ω) k ∂P =
      ((J : ℝ) / ((J : ℝ) - 1)) *
        ProbabilityTheory.variance (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ := by
  simp only [algoCenter_def]
  rw [integral_const_mul]
  have hterm_int : ∀ j : Fin J,
      Integrable (fun ω ↦ (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2)
        P := by
    intro j
    have hcomp_meas : AEStronglyMeasurable
        (fun ω ↦ (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2) P := by
      have hm1 : AEStronglyMeasurable
          (fun p ↦ (dirichletRandomVar hw_symm hw_nonneg hconn p k - 1 / 2) ^ 2) μ :=
        ((hX_meas k).sub aestronglyMeasurable_const).pow 2
      rw [← hseeds_law j] at hm1
      exact hm1.comp_aemeasurable (hseeds_meas j).aemeasurable
    refine Integrable.of_bound hcomp_meas (1 / 4) (ae_of_all _ fun ω ↦ ?_)
    have hmem := dirichletRandomVar_mem_Icc hw_symm hw_nonneg hconn (seeds j ω) k
    have habs : |dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2| ≤ 1 / 2 :=
      abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2),
      sq_abs (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2)]
  have hsum_int : ∀ s : Finset (Fin J),
      (∀ j ∈ s, Integrable
        (fun ω ↦ (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2) P) →
      Integrable
        (fun ω ↦ ∑ j ∈ s, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2)
        P ∧
      ∫ ω, ∑ j ∈ s, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2 ∂P =
        ∑ j ∈ s, ∫ ω,
          (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2 ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      intro hs
      have ha_int := hs a (Finset.mem_insert_self a s)
      obtain ⟨hs_int, hs_eq⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact ha_int.add hs_int
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int hs_int, hs_eq]
  rw [(hsum_int Finset.univ (fun j _ ↦ hterm_int j)).2]
  have heach : ∀ j : Fin J,
      ∫ ω, (dirichletRandomVar hw_symm hw_nonneg hconn (seeds j ω) k - 1 / 2) ^ 2 ∂P =
        ProbabilityTheory.variance
          (fun p ↦ dirichletRandomVar hw_symm hw_nonneg hconn p k) μ := by
    intro j
    have hm1 : AEStronglyMeasurable
        (fun p ↦ (dirichletRandomVar hw_symm hw_nonneg hconn p k - 1 / 2) ^ 2) μ :=
      ((hX_meas k).sub aestronglyMeasurable_const).pow 2
    rw [← hseeds_law j] at hm1
    have hmap := (integral_map (hseeds_meas j).aemeasurable hm1).symm
    rw [hmap, hseeds_law j,
      variance_dirichletRandomVar_eq hw_symm hw_nonneg hconn μ hswap_meas hswap_inv hX_meas k]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end AlgorithmOne

section GridExample

/-- Four-neighbor (north, south, east, west) adjacency predicate on $\mathbb{Z}^2$ used in
Example 1 (`ex:dirichlet`) of `arXiv:2112.01464v1`. -/
def grid4Adj (p q : ℤ × ℤ) : Prop :=
  (|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)

instance instDecidableRelGrid4Adj : DecidableRel grid4Adj := fun p q ↦
  inferInstanceAs (Decidable ((|p.1 - q.1| = 1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ |p.2 - q.2| = 1)))

/-- Unit edge weights induced by 4-neighbor rectangular grid adjacency on a finite subset
`S : Finset (ℤ × ℤ)`. -/
def grid4Weights (S : Finset (ℤ × ℤ)) (u v : S) : ℝ :=
  if grid4Adj u.1 v.1 then 1 else 0

/-- Symmetry of `grid4Weights`. -/
theorem grid4Weights_symm (S : Finset (ℤ × ℤ)) (u v : S) :
    grid4Weights S u v = grid4Weights S v u := by
  have hsymm : grid4Adj u.1 v.1 ↔ grid4Adj v.1 u.1 := by
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨by rwa [abs_sub_comm], h2.symm⟩
    · right; exact ⟨h1.symm, by rwa [abs_sub_comm]⟩
    · left; exact ⟨by rwa [abs_sub_comm], h2.symm⟩
    · right; exact ⟨h1.symm, by rwa [abs_sub_comm]⟩
  simp only [grid4Weights, hsymm]

/-- Non-negativity of `grid4Weights`. -/
theorem grid4Weights_nonneg (S : Finset (ℤ × ℤ)) (u v : S) :
    0 ≤ grid4Weights S u v := by
  simp only [grid4Weights]
  split_ifs <;> norm_num

/-- Asymmetric L-shaped 3-point grid arc `{(0, 0), (1, 0), (1, 1)} ⊂ ℤ²` illustrating Example 1
(`ex:dirichlet`): a non-convex grid manifold whose Euclidean average lies outside the set while
its minimum-variance Dirichlet center `(1, 0)` lies inside the set. -/
def asymmetricArcSet : Finset (ℤ × ℤ) :=
  {(0, 0), (1, 0), (1, 1)}

/-- The Euclidean coordinate average `(2/3, 1/3)` of the three points in `asymmetricArcSet` does
not belong to `asymmetricArcSet`. -/
theorem asymmetricArcSet_mean_not_mem :
    ((1 / 3 : ℝ) * ∑ p ∈ asymmetricArcSet, (p.1 : ℝ),
      (1 / 3 : ℝ) * ∑ p ∈ asymmetricArcSet, (p.2 : ℝ)) ∉
      {q : ℝ × ℝ | ∃ p ∈ asymmetricArcSet, q = ((p.1 : ℝ), (p.2 : ℝ))} := by
  simp only [asymmetricArcSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨p, hp, heq⟩
  rcases hp with rfl | rfl | rfl <;>
    simp only [Prod.mk.injEq] at heq <;>
    norm_num [Finset.sum_pair] at heq

/-- Connectedness of the 4-neighbor support graph on `asymmetricArcSet`. -/
theorem asymmetricArcSet_connected :
    (SimpleGraph.weightedSupportGraph (grid4Weights_symm asymmetricArcSet)).Connected where
  preconnected u v := by
    let v0 : asymmetricArcSet := ⟨(0, 0), by simp [asymmetricArcSet]⟩
    let v1 : asymmetricArcSet := ⟨(1, 0), by simp [asymmetricArcSet]⟩
    let v2 : asymmetricArcSet := ⟨(1, 1), by simp [asymmetricArcSet]⟩
    have h01 :
        (SimpleGraph.weightedSupportGraph (grid4Weights_symm asymmetricArcSet)).Adj v0 v1 := by
      rw [SimpleGraph.weightedSupportGraph_adj]
      refine ⟨by decide, ?_⟩
      simp [v0, v1, grid4Weights, grid4Adj]
    have h12 :
        (SimpleGraph.weightedSupportGraph (grid4Weights_symm asymmetricArcSet)).Adj v1 v2 := by
      rw [SimpleGraph.weightedSupportGraph_adj]
      refine ⟨by decide, ?_⟩
      simp [v1, v2, grid4Weights, grid4Adj]
    rcases u with ⟨u, hu⟩
    rcases v with ⟨v, hv⟩
    simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact Reachable.refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact Reachable.refl _
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact Reachable.refl _
  nonempty := ⟨⟨(0, 0), by simp [asymmetricArcSet]⟩⟩

/-- On `asymmetricArcSet`, the interior bend vertex `(1, 0)` has strictly smaller Dirichlet
temperature variance across all ordered seed pairs than both endpoints `(0, 0)` and `(1, 1)`
(specifically `1/12 < 1/3`), certifying that the minimum-variance central vertex belongs to
`asymmetricArcSet`. -/
theorem asymmetricArcSet_center_lt_endpoints :
    let v0 : asymmetricArcSet := ⟨(0, 0), by simp [asymmetricArcSet]⟩
    let v1 : asymmetricArcSet := ⟨(1, 0), by simp [asymmetricArcSet]⟩
    let v2 : asymmetricArcSet := ⟨(1, 1), by simp [asymmetricArcSet]⟩
    let X := dirichletRandomVar (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected
    (∑ p : DistinctSeedPair asymmetricArcSet, (X p v1 - 1 / 2) ^ 2) <
      (∑ p : DistinctSeedPair asymmetricArcSet, (X p v0 - 1 / 2) ^ 2) ∧
    (∑ p : DistinctSeedPair asymmetricArcSet, (X p v1 - 1 / 2) ^ 2) <
      (∑ p : DistinctSeedPair asymmetricArcSet, (X p v2 - 1 / 2) ^ 2) := by
  intro v0 v1 v2 X
  have hv01 : v0 ≠ v1 := by decide
  have hv12 : v1 ≠ v2 := by decide
  have hv02 : v0 ≠ v2 := by decide
  have hmid : X ⟨(v0, v2), hv02⟩ v1 = 1 / 2 := by
    let x : asymmetricArcSet → ℝ := fun u ↦ if u = v0 then 0 else if u = v1 then 1 / 2 else 1
    have hx : SimpleGraph.IsDiscreteDirichlet (grid4Weights asymmetricArcSet) v0 v2 0 1 x := by
      rw [SimpleGraph.isDiscreteDirichlet_iff]
      refine ⟨by simp [x], by simp [x, hv02.symm, hv12.symm], fun k hk0 hk2 ↦ ?_⟩
      have hk1 : k = v1 := by
        rcases k with ⟨k, hk⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact False.elim (hk0 rfl)
        · rfl
        · exact False.elim (hk2 rfl)
      subst hk1
      rw [SimpleGraph.edgeWeightLapMatrix_mulVec_apply]
      have huniv : (Finset.univ : Finset asymmetricArcSet) = {v0, v1, v2} := by
        ext ⟨u, hu⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff, v0, v1, v2]
        exact hu
      rw [huniv, Finset.sum_insert (by simp [hv01, hv02]),
        Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
      have hw10 : grid4Weights asymmetricArcSet v1 v0 = 1 := by
        simp [v1, v0, grid4Weights, grid4Adj]
      have hw12 : grid4Weights asymmetricArcSet v1 v2 = 1 := by
        simp [v1, v2, grid4Weights, grid4Adj]
      simp [x, hw10, hw12, hv01.symm, hv12.symm, hv02.symm]
      norm_num
    exact congr_fun (SimpleGraph.discreteDirichletSolution_eq (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv02 0 1 hx).symm v1
  have hend2 : X ⟨(v0, v1), hv01⟩ v2 = 1 := by
    let x : asymmetricArcSet → ℝ := fun u ↦ if u = v0 then 0 else 1
    have hx : SimpleGraph.IsDiscreteDirichlet (grid4Weights asymmetricArcSet) v0 v1 0 1 x := by
      rw [SimpleGraph.isDiscreteDirichlet_iff]
      refine ⟨by simp [x], by simp [x, hv01.symm], fun k hk0 hk1 ↦ ?_⟩
      have hk2 : k = v2 := by
        rcases k with ⟨k, hk⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · exact False.elim (hk0 rfl)
        · exact False.elim (hk1 rfl)
        · rfl
      subst hk2
      rw [SimpleGraph.edgeWeightLapMatrix_mulVec_apply]
      have huniv : (Finset.univ : Finset asymmetricArcSet) = {v0, v1, v2} := by
        ext ⟨u, hu⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff, v0, v1, v2]
        exact hu
      rw [huniv, Finset.sum_insert (by simp [hv01, hv02]),
        Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
      have hw20 : grid4Weights asymmetricArcSet v2 v0 = 0 := by
        simp [v2, v0, grid4Weights, grid4Adj]
      have hw21 : grid4Weights asymmetricArcSet v2 v1 = 1 := by
        simp [v2, v1, grid4Weights, grid4Adj]
      simp [x, hw20, hw21, hv01.symm, hv02.symm]
    exact congr_fun (SimpleGraph.discreteDirichletSolution_eq (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv01 0 1 hx).symm v2
  have hend0 : X ⟨(v1, v2), hv12⟩ v0 = 0 := by
    let x : asymmetricArcSet → ℝ := fun u ↦ if u = v2 then 1 else 0
    have hx : SimpleGraph.IsDiscreteDirichlet (grid4Weights asymmetricArcSet) v1 v2 0 1 x := by
      rw [SimpleGraph.isDiscreteDirichlet_iff]
      refine ⟨by simp [x, hv12], by simp [x], fun k hk1 hk2 ↦ ?_⟩
      have hk0 : k = v0 := by
        rcases k with ⟨k, hk⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rfl
        · exact False.elim (hk1 rfl)
        · exact False.elim (hk2 rfl)
      subst hk0
      rw [SimpleGraph.edgeWeightLapMatrix_mulVec_apply]
      have huniv : (Finset.univ : Finset asymmetricArcSet) = {v0, v1, v2} := by
        ext ⟨u, hu⟩
        simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at hu
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff, v0, v1, v2]
        exact hu
      rw [huniv, Finset.sum_insert (by simp [hv01, hv02]),
        Finset.sum_insert (by simp [hv12]), Finset.sum_singleton]
      have hw01 : grid4Weights asymmetricArcSet v0 v1 = 1 := by
        simp [v0, v1, grid4Weights, grid4Adj]
      have hw02 : grid4Weights asymmetricArcSet v0 v2 = 0 := by
        simp [v0, v2, grid4Weights, grid4Adj]
      simp [x, hw01, hw02, hv02, hv12]
    exact congr_fun (SimpleGraph.discreteDirichletSolution_eq (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv12 0 1 hx).symm v0
  have hpairs : (Finset.univ : Finset (DistinctSeedPair asymmetricArcSet)) =
      {⟨(v0, v1), hv01⟩, ⟨(v1, v0), hv01.symm⟩,
       ⟨(v1, v2), hv12⟩, ⟨(v2, v1), hv12.symm⟩,
       ⟨(v0, v2), hv02⟩, ⟨(v2, v0), hv02.symm⟩} := by
    ext ⟨⟨a, b⟩, hab⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      Prod.mk.injEq, true_iff]
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    simp only [asymmetricArcSet, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact False.elim (hab rfl)
    · left; exact ⟨rfl, rfl⟩
    · right; right; right; right; left; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · exact False.elim (hab rfl)
    · right; right; left; exact ⟨rfl, rfl⟩
    · right; right; right; right; right; exact ⟨rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl⟩
    · exact False.elim (hab rfl)
  have hb01 := (SimpleGraph.isDiscreteDirichlet_iff _ _ _ _ _ _).mp
    (SimpleGraph.discreteDirichletSolution_spec (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv01 0 1)
  have hb12 := (SimpleGraph.isDiscreteDirichlet_iff _ _ _ _ _ _).mp
    (SimpleGraph.discreteDirichletSolution_spec (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv12 0 1)
  have hb02 := (SimpleGraph.isDiscreteDirichlet_iff _ _ _ _ _ _).mp
    (SimpleGraph.discreteDirichletSolution_spec (grid4Weights_symm asymmetricArcSet)
      (grid4Weights_nonneg asymmetricArcSet) asymmetricArcSet_connected hv02 0 1)
  have hswap01 : X ⟨(v1, v0), hv01.symm⟩ = (1 : asymmetricArcSet → ℝ) - X ⟨(v0, v1), hv01⟩ :=
    dirichletRandomVar_swap _ _ _ ⟨(v0, v1), hv01⟩
  have hswap12 : X ⟨(v2, v1), hv12.symm⟩ = (1 : asymmetricArcSet → ℝ) - X ⟨(v1, v2), hv12⟩ :=
    dirichletRandomVar_swap _ _ _ ⟨(v1, v2), hv12⟩
  have hswap02 : X ⟨(v2, v0), hv02.symm⟩ = (1 : asymmetricArcSet → ℝ) - X ⟨(v0, v2), hv02⟩ :=
    dirichletRandomVar_swap _ _ _ ⟨(v0, v2), hv02⟩
  have hv0_01 : X ⟨(v0, v1), hv01⟩ v0 = 0 := hb01.1
  have hv1_01 : X ⟨(v0, v1), hv01⟩ v1 = 1 := hb01.2.1
  have hv1_12 : X ⟨(v1, v2), hv12⟩ v1 = 0 := hb12.1
  have hv2_12 : X ⟨(v1, v2), hv12⟩ v2 = 1 := hb12.2.1
  have hv0_02 : X ⟨(v0, v2), hv02⟩ v0 = 0 := hb02.1
  have hv2_02 : X ⟨(v0, v2), hv02⟩ v2 = 1 := hb02.2.1
  have hnd1 : (⟨(v0, v1), hv01⟩ : DistinctSeedPair asymmetricArcSet) ∉
      ({⟨(v1, v0), hv01.symm⟩, ⟨(v1, v2), hv12⟩, ⟨(v2, v1), hv12.symm⟩,
        ⟨(v0, v2), hv02⟩, ⟨(v2, v0), hv02.symm⟩} :
        Finset (DistinctSeedPair asymmetricArcSet)) := by
    simp [Subtype.ext_iff, Prod.ext_iff, v0, v1, v2]
  have hnd2 : (⟨(v1, v0), hv01.symm⟩ : DistinctSeedPair asymmetricArcSet) ∉
      ({⟨(v1, v2), hv12⟩, ⟨(v2, v1), hv12.symm⟩,
        ⟨(v0, v2), hv02⟩, ⟨(v2, v0), hv02.symm⟩} :
        Finset (DistinctSeedPair asymmetricArcSet)) := by
    simp [Subtype.ext_iff, Prod.ext_iff, v0, v1, v2]
  have hnd3 : (⟨(v1, v2), hv12⟩ : DistinctSeedPair asymmetricArcSet) ∉
      ({⟨(v2, v1), hv12.symm⟩, ⟨(v0, v2), hv02⟩, ⟨(v2, v0), hv02.symm⟩} :
        Finset (DistinctSeedPair asymmetricArcSet)) := by
    simp [Subtype.ext_iff, Prod.ext_iff, v0, v1, v2]
  have hnd4 : (⟨(v2, v1), hv12.symm⟩ : DistinctSeedPair asymmetricArcSet) ∉
      ({⟨(v0, v2), hv02⟩, ⟨(v2, v0), hv02.symm⟩} :
        Finset (DistinctSeedPair asymmetricArcSet)) := by
    simp [Subtype.ext_iff, Prod.ext_iff, v0, v1, v2]
  have hnd5 : (⟨(v0, v2), hv02⟩ : DistinctSeedPair asymmetricArcSet) ∉
      ({⟨(v2, v0), hv02.symm⟩} : Finset (DistinctSeedPair asymmetricArcSet)) := by
    simp [Subtype.ext_iff, Prod.ext_iff, v0, v2]
  have hsum_v1 : ∑ p : DistinctSeedPair asymmetricArcSet, (X p v1 - 1 / 2) ^ 2 = 1 := by
    rw [hpairs, Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
      Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_singleton]
    simp only [hswap01, hswap12, hswap02, Pi.sub_apply, Pi.one_apply, hv1_01, hv1_12, hmid]
    norm_num
  have hsum_v0 : ∑ p : DistinctSeedPair asymmetricArcSet, (X p v0 - 1 / 2) ^ 2 = 3 / 2 := by
    rw [hpairs, Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
      Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_singleton]
    simp only [hswap01, hswap12, hswap02, Pi.sub_apply, Pi.one_apply, hv0_01, hend0, hv0_02]
    norm_num
  have hsum_v2 : ∑ p : DistinctSeedPair asymmetricArcSet, (X p v2 - 1 / 2) ^ 2 = 3 / 2 := by
    rw [hpairs, Finset.sum_insert hnd1, Finset.sum_insert hnd2, Finset.sum_insert hnd3,
      Finset.sum_insert hnd4, Finset.sum_insert hnd5, Finset.sum_singleton]
    simp only [hswap01, hswap12, hswap02, Pi.sub_apply, Pi.one_apply, hend2, hv2_12, hv2_02]
    norm_num
  exact ⟨by linarith, by linarith⟩

end GridExample

end Papers.arxiv_2112_01464
