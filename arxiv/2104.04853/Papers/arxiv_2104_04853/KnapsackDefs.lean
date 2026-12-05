module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Beyond Pointwise
   Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack and
   $k$-System Constraints", arXiv:2104.04853, https://arxiv.org/abs/2104.04853. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AdaptiveSubmodular.Greedy

/-!
# Knapsack Feasibility and Algorithm 1 Policy Definitions

This module defines knapsack feasibility, optimal knapsack-feasible adaptive policies, and the
Algorithm 1 candidate and Sampling-based Adaptive Density-Greedy policies from Shaojie Tang,
*Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack
and $k$-System Constraints*
(`monotoneandnonmonotone-knapsack-k-system.tex`).
All proofs use standard Lean axioms.

* **Knapsack feasibility and optimal policies**: downward-closed budget-feasible subsets
  `{S | ∑ e ∈ S, c e ≤ b}` (`knapsackFeasibleSets`), pathwise policy feasibility
  (`IsKnapsackFeasible`), optimal feasible policies (`IsOptimalKnapsackPolicy`), and existence
  under nonnegative budget (`exists_isOptimalKnapsackPolicy`).
* **Algorithm 1 policies**: maximum-expected-utility singleton `knapsackCandidate1` ($\pi^1$),
  deterministic and Bernoulli-subsampled density-greedy policies (`knapsackGreedyDet`,
  `knapsackGreedySampled`), complementary candidates `knapsackCandidate2` ($\pi^2$, parameter
  $\delta_0$) and `knapsackCandidate3` ($\pi^3$, parameter $1 - \delta_0$, matching selection from
  $E \setminus S_1$), and their ternary mixture `knapsackSADPolicy` ($\pi^{\mathrm{sad}}$) together
  with feasibility guarantees.

## Main declarations

* `Papers.arxiv_2104_04853.knapsackFeasibleSets`,
  `Papers.arxiv_2104_04853.isHereditaryFamily_knapsackFeasibleSets`
* `Papers.arxiv_2104_04853.IsKnapsackFeasible`,
  `Papers.arxiv_2104_04853.IsOptimalKnapsackPolicy`,
  `Papers.arxiv_2104_04853.exists_isOptimalKnapsackPolicy`,
  `Papers.arxiv_2104_04853.exists_isOptimalKnapsackPolicy_of_pos`
* `Papers.arxiv_2104_04853.bestSingletonItem`,
  `Papers.arxiv_2104_04853.singletonExpected_le_bestSingletonItem`,
  `Papers.arxiv_2104_04853.knapsackCandidate1`,
  `Papers.arxiv_2104_04853.expectedUtility_knapsackCandidate1`,
  `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackCandidate1`
* `Papers.arxiv_2104_04853.knapsackGreedyDet`,
  `Papers.arxiv_2104_04853.selectedSet_knapsackGreedyDet_subset`,
  `Papers.arxiv_2104_04853.knapsackGreedySampled`,
  `Papers.arxiv_2104_04853.knapsackCandidate2`,
  `Papers.arxiv_2104_04853.knapsackCandidate3`,
  `Papers.arxiv_2104_04853.knapsackCandidate3_eq_map_compl`,
  `Papers.arxiv_2104_04853.knapsackSADPolicy`
* `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackGreedySampled`,
  `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackCandidate2`,
  `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackCandidate3`,
  `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackSADPolicy`

## Source correspondence

* `monotoneandnonmonotone-knapsack-k-system.tex`:
  * Section 2 (line 170, knapsack feasible policies $\Omega$):
    `Papers.arxiv_2104_04853.knapsackFeasibleSets`,
    `Papers.arxiv_2104_04853.IsKnapsackFeasible`,
    `Papers.arxiv_2104_04853.IsOptimalKnapsackPolicy`,
    `Papers.arxiv_2104_04853.exists_isOptimalKnapsackPolicy`.
  * Section 3.1, Algorithm 1 (``):
    `Papers.arxiv_2104_04853.bestSingletonItem`,
    `Papers.arxiv_2104_04853.knapsackCandidate1`,
    `Papers.arxiv_2104_04853.knapsackGreedyDet`,
    `Papers.arxiv_2104_04853.knapsackGreedySampled`,
    `Papers.arxiv_2104_04853.knapsackCandidate2`,
    `Papers.arxiv_2104_04853.knapsackCandidate3`,
    `Papers.arxiv_2104_04853.knapsackCandidate3_eq_map_compl`,
    `Papers.arxiv_2104_04853.knapsackSADPolicy`,
    `Papers.arxiv_2104_04853.isKnapsackFeasible_knapsackSADPolicy`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04853

open AdaptiveSubmodular
open scoped BigOperators NNReal ENNReal

/-! ### Knapsack feasibility family and optimal policies -/

section Feasibility
variable {E O : Type*}

/-- Family of finite subsets of `E` whose total item cost under `c : E → ℝ` is at most `b`. -/
def knapsackFeasibleSets (c : E → ℝ) (b : ℝ) : Set (Finset E) :=
  {S : Finset E | ∑ e ∈ S, c e ≤ b}

/-- Definitional formula for `knapsackFeasibleSets`. -/
theorem knapsackFeasibleSets_def (c : E → ℝ) (b : ℝ) :
    knapsackFeasibleSets c b = {S : Finset E | ∑ e ∈ S, c e ≤ b} := by rfl

/-- Membership characterization for `knapsackFeasibleSets`. -/
@[simp, grind =]
theorem mem_knapsackFeasibleSets_iff {c : E → ℝ} {b : ℝ} {S : Finset E} :
    S ∈ knapsackFeasibleSets c b ↔ ∑ e ∈ S, c e ≤ b := by exact Iff.rfl

/-- Empty set belongs to `knapsackFeasibleSets c b` whenever `0 ≤ b`. -/
theorem empty_mem_knapsackFeasibleSets {c : E → ℝ} {b : ℝ} (hb : 0 ≤ b) :
    (∅ : Finset E) ∈ knapsackFeasibleSets c b := by
  simp [hb]

/-- Under nonnegative costs `0 ≤ c e` and budget `0 ≤ b`, `knapsackFeasibleSets c b` is a
hereditary independence family. -/
theorem isHereditaryFamily_knapsackFeasibleSets {c : E → ℝ} {b : ℝ}
    (hc : ∀ e, 0 ≤ c e) (hb : 0 ≤ b) :
    IsHereditaryFamily (knapsackFeasibleSets c b) := by
  refine ⟨empty_mem_knapsackFeasibleSets hb, fun A B hBA hA ↦ ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hBA (fun x _ _ ↦ hc x)).trans hA

/-- Knapsack feasibility of an adaptive policy `π`: every realization path on
`π.law.support × p.support` has total cost at most `b`. -/
def IsKnapsackFeasible (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (π : AdaptivePolicy E O) : Prop :=
  π.IsFeasiblePolicy (knapsackFeasibleSets c b) p

/-- Definitional formula for `IsKnapsackFeasible`. -/
theorem isKnapsackFeasible_def (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (π : AdaptivePolicy E O) :
    IsKnapsackFeasible p c b π = π.IsFeasiblePolicy (knapsackFeasibleSets c b) p := by rfl

/-- Characterization of `IsKnapsackFeasible`. -/
@[simp, grind =]
theorem isKnapsackFeasible_iff {p : PMF (E → O)} {c : E → ℝ} {b : ℝ} {π : AdaptivePolicy E O} :
    IsKnapsackFeasible p c b π ↔
      ∀ d ∈ π.law.support, ∀ φ ∈ p.support, ∑ e ∈ d.selectedSet φ, c e ≤ b := by
  exact Iff.rfl

/-- Optimality of an adaptive policy `π_opt` among knapsack-feasible policies. -/
def IsOptimalKnapsackPolicy [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (π_opt : AdaptivePolicy E O) : Prop :=
  π_opt.IsOptimalPolicy (knapsackFeasibleSets c b) f p

/-- Definitional formula for `IsOptimalKnapsackPolicy`. -/
theorem isOptimalKnapsackPolicy_def [Fintype E] [Fintype O] (f : Finset E → (E → O) → ℝ)
    (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (π_opt : AdaptivePolicy E O) :
    IsOptimalKnapsackPolicy f p c b π_opt =
      π_opt.IsOptimalPolicy (knapsackFeasibleSets c b) f p := by rfl

/-- Characterization of `IsOptimalKnapsackPolicy`. -/
@[simp, grind =]
theorem isOptimalKnapsackPolicy_iff [Fintype E] [Fintype O] {f : Finset E → (E → O) → ℝ}
    {p : PMF (E → O)} {c : E → ℝ} {b : ℝ} {π_opt : AdaptivePolicy E O} :
    IsOptimalKnapsackPolicy f p c b π_opt ↔
      IsKnapsackFeasible p c b π_opt ∧
        ∀ π : AdaptivePolicy E O, IsKnapsackFeasible p c b π →
          π.expectedUtility f p ≤ π_opt.expectedUtility f p := by
  exact Iff.rfl

/-- Every optimal knapsack policy is knapsack-feasible. -/
theorem IsOptimalKnapsackPolicy.isKnapsackFeasible [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {c : E → ℝ} {b : ℝ}
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt) :
    IsKnapsackFeasible p c b π_opt := by
  exact hopt.1

/-- Every knapsack-feasible policy has expected utility at most that of an optimal knapsack
policy. -/
theorem IsOptimalKnapsackPolicy.expectedUtility_le [Fintype E] [Fintype O]
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {c : E → ℝ} {b : ℝ}
    {π_opt π : AdaptivePolicy E O} (hopt : IsOptimalKnapsackPolicy f p c b π_opt)
    (hπ : IsKnapsackFeasible p c b π) :
    π.expectedUtility f p ≤ π_opt.expectedUtility f p := by
  exact hopt.2 π hπ

/-- Whenever `0 ≤ b`, there exists an optimal knapsack-feasible adaptive policy. -/
theorem exists_isOptimalKnapsackPolicy [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ π_opt : AdaptivePolicy E O, IsOptimalKnapsackPolicy f p c b π_opt := by
  exact AdaptivePolicy.exists_isOptimalPolicy (empty_mem_knapsackFeasibleSets hb) f p

/-- Under `[Nonempty E]`, positive costs `∀ e, 0 < c e`, and singleton budget fit `∀ e, c e ≤ b`,
there exists an optimal knapsack-feasible adaptive policy. -/
theorem exists_isOptimalKnapsackPolicy_of_pos [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ}
    (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b) :
    ∃ π_opt : AdaptivePolicy E O, IsOptimalKnapsackPolicy f p c b π_opt := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  exact exists_isOptimalKnapsackPolicy f p c (le_trans (le_of_lt (hc_pos e₀)) (hc_le e₀))

end Feasibility

/-! ### Candidate policies and sampling-based adaptive density-greedy policy -/

section AlgorithmOne

/-- Best singleton item `e* ∈ argmax_{e ∈ E} singletonExpected f p e`. -/
noncomputable def bestSingletonItem {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : E :=
  argmaxScore (singletonExpected f p) Finset.univ Finset.univ_nonempty

/-- Definitional formula for `bestSingletonItem`. -/
theorem bestSingletonItem_def {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    bestSingletonItem f p =
      argmaxScore (singletonExpected f p) Finset.univ Finset.univ_nonempty := by rfl

/-- Every item `e` has prior singleton expectation at most that of `bestSingletonItem f p`. -/
theorem singletonExpected_le_bestSingletonItem {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (e : E) :
    singletonExpected f p e ≤ singletonExpected f p (bestSingletonItem f p) :=
  score_le_argmaxScore (singletonExpected f p) Finset.univ Finset.univ_nonempty (Finset.mem_univ e)

/-- First candidate policy `π^1`: deterministically selects `bestSingletonItem f p`. -/
noncomputable def knapsackCandidate1 {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) : AdaptivePolicy E O :=
  AdaptivePolicy.singleton (bestSingletonItem f p)

/-- Definitional formula for `knapsackCandidate1`. -/
theorem knapsackCandidate1_def {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    knapsackCandidate1 f p = AdaptivePolicy.singleton (bestSingletonItem f p) := by rfl

/-- Expected utility of `knapsackCandidate1 f p` equals
`singletonExpected f p (bestSingletonItem f p)`. -/
@[simp]
theorem expectedUtility_knapsackCandidate1 {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    (knapsackCandidate1 f p).expectedUtility f p =
      singletonExpected f p (bestSingletonItem f p) :=
  AdaptivePolicy.expectedUtility_singleton f p (bestSingletonItem f p)

/-- `knapsackCandidate1 f p` is knapsack-feasible whenever every singleton item fits in `b`. -/
theorem isKnapsackFeasible_knapsackCandidate1 {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ} (hc_le : ∀ e, c e ≤ b) :
    IsKnapsackFeasible p c b (knapsackCandidate1 f p) := by
  intro d hd φ _
  change d ∈ (AdaptivePolicy.ofDet (DetPolicy.singleton (bestSingletonItem f p))).law.support at hd
  rw [AdaptivePolicy.law_ofDet, PMF.support_pure, Set.mem_singleton_iff] at hd
  subst hd
  rw [DetPolicy.selectedSet_singleton]
  simpa using hc_le (bestSingletonItem f p)

/-- Deterministic knapsack density-greedy policy restricted to subset `S : Finset E`. -/
noncomputable def knapsackGreedyDet {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (S : Finset E) :
    DetPolicy E O :=
  hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S

/-- Definitional formula for `knapsackGreedyDet`. -/
theorem knapsackGreedyDet_def {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (S : Finset E) :
    knapsackGreedyDet f p c b S =
      hereditaryGreedyDet f p (knapsackFeasibleSets c b) c S := by rfl

/-- Every path of `knapsackGreedyDet f p c b S` selects a subset of `S`. -/
theorem selectedSet_knapsackGreedyDet_subset {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (S : Finset E)
    (φ : E → O) :
    (knapsackGreedyDet f p c b S).selectedSet φ ⊆ S :=
  selectedSet_hereditaryGreedyDet_subset f p (knapsackFeasibleSets c b) c S φ

/-- Bernoulli-subsampled knapsack density-greedy policy with inclusion probability `σ`. -/
noncomputable def knapsackGreedySampled {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (σ : ℝ) :
    AdaptivePolicy E O :=
  hereditaryGreedySampled f p (knapsackFeasibleSets c b) c σ

/-- Definitional formula for `knapsackGreedySampled`. -/
theorem knapsackGreedySampled_def {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (σ : ℝ) :
    knapsackGreedySampled f p c b σ =
      hereditaryGreedySampled f p (knapsackFeasibleSets c b) c σ := by rfl

/-- `knapsackGreedySampled` equals `AdaptivePolicy.bernoulliSample σ (knapsackGreedyDet f p c b)`.
-/
theorem knapsackGreedySampled_eq_bernoulliSample {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (σ : ℝ) :
    knapsackGreedySampled f p c b σ =
      AdaptivePolicy.bernoulliSample σ (knapsackGreedyDet f p c b) := by rfl

/-- Second candidate policy `π^2`: density-greedy on `S₁ ∼ bernoulliSubsetPMF δ₀`. -/
noncomputable def knapsackCandidate2 {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ : ℝ) :
    AdaptivePolicy E O :=
  knapsackGreedySampled f p c b δ₀

/-- Definitional formula for `knapsackCandidate2`. -/
theorem knapsackCandidate2_def {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ : ℝ) :
    knapsackCandidate2 f p c b δ₀ = knapsackGreedySampled f p c b δ₀ := by rfl

/-- Third candidate policy `π^3`: density-greedy on `S₂ = E \ S₁`, equivalently
`knapsackGreedySampled f p c b (1 - δ₀)`. -/
noncomputable def knapsackCandidate3 {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ : ℝ) :
    AdaptivePolicy E O :=
  knapsackGreedySampled f p c b (1 - δ₀)

/-- Definitional formula for `knapsackCandidate3`. -/
theorem knapsackCandidate3_def {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ : ℝ) :
    knapsackCandidate3 f p c b δ₀ = knapsackGreedySampled f p c b (1 - δ₀) := by rfl

/-- For `0 ≤ δ₀ ≤ 1`, `knapsackCandidate3` has the exact law of drawing `S₁ ∼ bernoulliSubsetPMF δ₀`
and running `knapsackGreedyDet` on the complement `S₂ = Finset.univ \ S₁`. -/
theorem knapsackCandidate3_eq_map_compl {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ)
    {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ ≤ 1) :
    knapsackCandidate3 f p c b δ₀ =
      ⟨(bernoulliSubsetPMF δ₀).map
        (fun S ↦ knapsackGreedyDet f p c b (by classical exact Finset.univ \ S))⟩ := by
  rw [knapsackCandidate3_def, knapsackGreedySampled_def, hereditaryGreedySampled_def]
  exact AdaptivePolicy.bernoulliSample_one_sub_eq_map_compl h0 h1 (knapsackGreedyDet f p c b)

/-- Sampling-based Adaptive Density-Greedy Policy `π^{sad}`: ternary mixture of
`knapsackCandidate1`, `knapsackCandidate2`, and `knapsackCandidate3` with weights `δ₁`, `δ₂`, and
`1 - δ₁ - δ₂`. -/
noncomputable def knapsackSADPolicy {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ δ₁ δ₂ : ℝ) :
    AdaptivePolicy E O :=
  AdaptivePolicy.mix3 δ₁ δ₂
    (knapsackCandidate1 f p) (knapsackCandidate2 f p c b δ₀) (knapsackCandidate3 f p c b δ₀)

/-- Definitional formula for `knapsackSADPolicy`. -/
theorem knapsackSADPolicy_def {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (c : E → ℝ) (b : ℝ) (δ₀ δ₁ δ₂ : ℝ) :
    knapsackSADPolicy f p c b δ₀ δ₁ δ₂ =
      AdaptivePolicy.mix3 δ₁ δ₂ (knapsackCandidate1 f p)
        (knapsackCandidate2 f p c b δ₀) (knapsackCandidate3 f p c b δ₀) := by
  rfl

/-- `knapsackGreedySampled` is knapsack-feasible whenever `0 ≤ b`. -/
theorem isKnapsackFeasible_knapsackGreedySampled {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ} (hb : 0 ≤ b) (σ : ℝ) :
    IsKnapsackFeasible p c b (knapsackGreedySampled f p c b σ) :=
  isFeasiblePolicy_hereditaryGreedySampled f p (empty_mem_knapsackFeasibleSets hb) c σ

/-- `knapsackCandidate2` is knapsack-feasible whenever `0 ≤ b`. -/
theorem isKnapsackFeasible_knapsackCandidate2 {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ} (hb : 0 ≤ b) (δ₀ : ℝ) :
    IsKnapsackFeasible p c b (knapsackCandidate2 f p c b δ₀) :=
  isKnapsackFeasible_knapsackGreedySampled f p hb δ₀

/-- `knapsackCandidate3` is knapsack-feasible whenever `0 ≤ b`. -/
theorem isKnapsackFeasible_knapsackCandidate3 {E O : Type*} [Fintype E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ} (hb : 0 ≤ b) (δ₀ : ℝ) :
    IsKnapsackFeasible p c b (knapsackCandidate3 f p c b δ₀) :=
  isKnapsackFeasible_knapsackGreedySampled f p hb (1 - δ₀)

/-- `knapsackSADPolicy` is knapsack-feasible whenever `∀ e, 0 < c e` and `∀ e, c e ≤ b`. -/
theorem isKnapsackFeasible_knapsackSADPolicy {E O : Type*} [Fintype E] [Nonempty E] [Fintype O]
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) {c : E → ℝ} {b : ℝ}
    (hc_pos : ∀ e, 0 < c e) (hc_le : ∀ e, c e ≤ b) (δ₀ δ₁ δ₂ : ℝ) :
    IsKnapsackFeasible p c b (knapsackSADPolicy f p c b δ₀ δ₁ δ₂) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hb : 0 ≤ b := le_trans (le_of_lt (hc_pos e₀)) (hc_le e₀)
  exact AdaptivePolicy.isFeasiblePolicy_mix3 δ₁ δ₂
    (isKnapsackFeasible_knapsackCandidate1 f p hc_le)
    (isKnapsackFeasible_knapsackCandidate2 f p hb δ₀)
    (isKnapsackFeasible_knapsackCandidate3 f p hb δ₀)

end AlgorithmOne

end Papers.arxiv_2104_04853
