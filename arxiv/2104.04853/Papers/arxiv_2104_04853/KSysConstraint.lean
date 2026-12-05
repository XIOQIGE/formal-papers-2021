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

public import PaperLib.Combinatorics.Matroid.IndependenceSystem.Matchoid
public import PaperLib.Optimization.AdaptiveSubmodular.Greedy

import Papers.arxiv_2104_04853.DisjointConcat

/-!
# Non-Monotone Adaptive Submodular Maximization under $k$-System Constraints

This module formalizes Section 4 and the Section 1 $k$-system specializations of Shaojie Tang,
*Beyond Pointwise Submodularity: Non-Monotone Adaptive Submodular Maximization subject to Knapsack
and $k$-System Constraints*
(`monotoneandnonmonotone-knapsack-k-system.tex`), establishing the
$\frac{1}{2k + 4}$ approximation guarantee of the Sampling-based Adaptive Greedy Policy $\pi^{sag}$
for non-monotone adaptive submodular maximization over any $k$-bounded independence family without
pointwise submodularity (using standard Lean axioms):

* **$k$-System policy feasibility and optimality (`IsKSysFeasible`, `IsOptimalKSysPolicy`,
  `exists_isOptimalKSysPolicy`)**: pathwise membership in a $k$-bounded independence family `ℐ` on
  `p.support` and existence of an optimal feasible policy.
* **Algorithm 2 candidate policies and $\pi^{sag}$ (`ksysGreedyDet`, `ksysGreedySampled`,
  `ksysCandidate1`, `ksysCandidate2`, `ksysSAGPolicy`)**: unit-weight hereditary adaptive greedy on
  a Bernoulli-sampled subset $S_1 \sim \mathrm{Bernoulli}(\delta_0)$ and its complement
  $S_2 = E \setminus S_1$ (`ksysCandidate2_eq_map_compl`), mixed with probability $\delta_1$,
  together with $k$-system feasibility.
* **Unconditional proof of the sampled greedy concatenation bound and $\frac{1}{2k + 4}$
  approximation (`ksys_greedySampled_bound_of_feasible`, `ksys_greedySampled_bound`,
  `ksys_candidate1_bound`, `ksys_candidate2_bound`, `ksys_opt_le_concat_candidates`,
  `ksys_opt_le_weighted_candidates`, `ksys_sag_parametric_approx`, `ksys_sag_approx`)**: proves the
  cited sampled $k$-system greedy lemma under standard Lean axioms by combining the deferred-coin
  master concatenation inequality with Jenkyns' prefix-chain charging inequality, deduces the
  parametric approximation ratio $\frac{1}{2k + 1/\delta_0 + 1/(1 - \delta_0)}$ for
  $\delta_0 \in (0, 1)$ and the $\frac{1}{2k + 4}$ guarantee at $\delta_0 = \delta_1 = 1/2$, and
  formalizes the symmetry collapse $\pi^{sag} = \pi^1 = \pi^2$ at $\delta_0 = \delta_1 = 1/2$.
* **Canonical Section 1 constraint specializations (`isKIndepFamily_of_isPSystem`,
  `cardinality_sag_one_sixth_approx`, `matroid_sag_one_sixth_approx`, `iInter_matroid_sag_approx`,
  `pExtendible_sag_approx`, `pMatchoid_sag_approx`)**: bridges `Combinatorics.IsPSystem` to
  `IsKIndepFamily` and specializes the $\frac{1}{2k + 4}$ guarantee to cardinality constraints
  ($1/6$), matroids ($1/6$), $k$-matroid intersections, $k$-extendible systems, and $k$-matchoids.

## Main declarations

* `Papers.arxiv_2104_04853.IsKSysFeasible`,
  `Papers.arxiv_2104_04853.IsOptimalKSysPolicy`,
  `Papers.arxiv_2104_04853.exists_isOptimalKSysPolicy`
* `Papers.arxiv_2104_04853.ksysGreedyDet`,
  `Papers.arxiv_2104_04853.selectedSet_ksysGreedyDet_subset`,
  `Papers.arxiv_2104_04853.ksysGreedySampled`,
  `Papers.arxiv_2104_04853.ksysCandidate1`,
  `Papers.arxiv_2104_04853.ksysCandidate2`,
  `Papers.arxiv_2104_04853.ksysCandidate2_eq_map_compl`,
  `Papers.arxiv_2104_04853.ksysSAGPolicy`
* `Papers.arxiv_2104_04853.isKSysFeasible_ksysGreedySampled`,
  `Papers.arxiv_2104_04853.isKSysFeasible_ksysCandidate1`,
  `Papers.arxiv_2104_04853.isKSysFeasible_ksysCandidate2`,
  `Papers.arxiv_2104_04853.isKSysFeasible_ksysSAGPolicy`
* `Papers.arxiv_2104_04853.ksys_greedySampled_bound_of_feasible`,
  `Papers.arxiv_2104_04853.ksys_greedySampled_bound`,
  `Papers.arxiv_2104_04853.ksys_candidate1_bound`,
  `Papers.arxiv_2104_04853.ksys_candidate2_bound`,
  `Papers.arxiv_2104_04853.ksys_opt_le_concat_candidates`,
  `Papers.arxiv_2104_04853.ksys_opt_le_weighted_candidates`,
  `Papers.arxiv_2104_04853.ksys_sag_parametric_approx`,
  `Papers.arxiv_2104_04853.ksys_sag_approx`
* `Papers.arxiv_2104_04853.ksysCandidate1_half_eq_candidate2`,
  `Papers.arxiv_2104_04853.ksysSAGPolicy_half_eq_candidate1`
* `Papers.arxiv_2104_04853.isKIndepFamily_of_isPSystem`,
  `Papers.arxiv_2104_04853.cardinality_sag_one_sixth_approx`,
  `Papers.arxiv_2104_04853.matroid_sag_one_sixth_approx`,
  `Papers.arxiv_2104_04853.iInter_matroid_sag_approx`,
  `Papers.arxiv_2104_04853.pExtendible_sag_approx`,
  `Papers.arxiv_2104_04853.pMatchoid_sag_approx`

## Source correspondence

* `monotoneandnonmonotone-knapsack-k-system.tex`:
  * Section 2.2 ($k$-system feasible policy space $\Omega$ and $\pi^{opt}$):
    `Papers.arxiv_2104_04853.IsKSysFeasible`,
    `Papers.arxiv_2104_04853.IsOptimalKSysPolicy`,
    `Papers.arxiv_2104_04853.exists_isOptimalKSysPolicy`.
  * Section 4.1 & Algorithm 2 (``):
    `Papers.arxiv_2104_04853.ksysGreedyDet`,
    `Papers.arxiv_2104_04853.ksysGreedySampled`,
    `Papers.arxiv_2104_04853.ksysCandidate1`,
    `Papers.arxiv_2104_04853.ksysCandidate2`,
    `Papers.arxiv_2104_04853.ksysCandidate2_eq_map_compl`,
    `Papers.arxiv_2104_04853.ksysSAGPolicy`,
    `Papers.arxiv_2104_04853.isKSysFeasible_ksysGreedySampled`,
    `Papers.arxiv_2104_04853.isKSysFeasible_ksysCandidate1`,
    `Papers.arxiv_2104_04853.isKSysFeasible_ksysCandidate2`,
    `Papers.arxiv_2104_04853.isKSysFeasible_ksysSAGPolicy`.
  * Section 4.2, Lemma 3 (``):
    `Papers.arxiv_2104_04853.ksys_greedySampled_bound_of_feasible`,
    `Papers.arxiv_2104_04853.ksys_greedySampled_bound`.
  * Section 4.2, Corollary 3 (``) & Corollary 4 (``):
    `Papers.arxiv_2104_04853.ksys_candidate1_bound`,
    `Papers.arxiv_2104_04853.ksys_candidate2_bound`.
  * Section 4.2, Equations (``) and (``), and Theorem 2:
    `Papers.arxiv_2104_04853.ksys_opt_le_concat_candidates`,
    `Papers.arxiv_2104_04853.ksys_opt_le_weighted_candidates`,
    `Papers.arxiv_2104_04853.ksys_sag_parametric_approx`,
    `Papers.arxiv_2104_04853.ksys_sag_approx`.
  * Section 4.2, Remark:
    `Papers.arxiv_2104_04853.ksysCandidate1_half_eq_candidate2`,
    `Papers.arxiv_2104_04853.ksysSAGPolicy_half_eq_candidate1`.
  * Section 1 (lines 114–115, $k$-system constraint specializations):
    `Papers.arxiv_2104_04853.isKIndepFamily_of_isPSystem`,
    `Papers.arxiv_2104_04853.cardinality_sag_one_sixth_approx`,
    `Papers.arxiv_2104_04853.matroid_sag_one_sixth_approx`,
    `Papers.arxiv_2104_04853.iInter_matroid_sag_approx`,
    `Papers.arxiv_2104_04853.pExtendible_sag_approx`,
    `Papers.arxiv_2104_04853.pMatchoid_sag_approx`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_04853

open PaperLib AdaptiveSubmodular
open scoped BigOperators NNReal ENNReal

/-! ### $k$-System policy feasibility and optimal policies -/

section Feasibility
variable {E O : Type*}

/-- Feasibility of an adaptive policy `π` under a $k$-bounded independence family `ℐ` and prior `p`:
every deterministic branch in `π.law.support` selects a member of `ℐ` on every `φ ∈ p.support`. -/
def IsKSysFeasible (ℐ : Set (Finset E)) (p : PMF (E → O)) (π : AdaptivePolicy E O) : Prop :=
  π.IsFeasiblePolicy ℐ p

/-- Definitional equality for `IsKSysFeasible`. -/
theorem isKSysFeasible_def (ℐ : Set (Finset E)) (p : PMF (E → O)) (π : AdaptivePolicy E O) :
    IsKSysFeasible ℐ p π = π.IsFeasiblePolicy ℐ p := by rfl

/-- Characterization of `IsKSysFeasible`. -/
@[simp, grind =]
theorem isKSysFeasible_iff {ℐ : Set (Finset E)} {p : PMF (E → O)} {π : AdaptivePolicy E O} :
    IsKSysFeasible ℐ p π ↔ π.IsFeasiblePolicy ℐ p := by exact Iff.rfl

/-- Optimality of `π_opt` among all adaptive policies feasible for `ℐ` under `(f, p)`. -/
def IsOptimalKSysPolicy [Fintype E] [Fintype O] (ℐ : Set (Finset E))
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (π_opt : AdaptivePolicy E O) : Prop :=
  π_opt.IsOptimalPolicy ℐ f p

/-- Definitional equality for `IsOptimalKSysPolicy`. -/
theorem isOptimalKSysPolicy_def [Fintype E] [Fintype O] (ℐ : Set (Finset E))
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (π_opt : AdaptivePolicy E O) :
    IsOptimalKSysPolicy ℐ f p π_opt = π_opt.IsOptimalPolicy ℐ f p := by rfl

/-- Characterization of `IsOptimalKSysPolicy`. -/
@[simp, grind =]
theorem isOptimalKSysPolicy_iff [Fintype E] [Fintype O] {ℐ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {π_opt : AdaptivePolicy E O} :
    IsOptimalKSysPolicy ℐ f p π_opt ↔ π_opt.IsOptimalPolicy ℐ f p := by exact Iff.rfl

/-- Every optimal policy for `(ℐ, f, p)` is feasible for `ℐ`. -/
theorem IsOptimalKSysPolicy.isKSysFeasible [Fintype E] [Fintype O] {ℐ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {π_opt : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy ℐ f p π_opt) : IsKSysFeasible ℐ p π_opt := by
  exact hopt.1

/-- Every feasible policy `π` has expected utility at most that of an optimal policy `π_opt`. -/
theorem IsOptimalKSysPolicy.expectedUtility_le [Fintype E] [Fintype O] {ℐ : Set (Finset E)}
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} {π_opt π : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy ℐ f p π_opt) (hπ : IsKSysFeasible ℐ p π) :
    π.expectedUtility f p ≤ π_opt.expectedUtility f p := by
  exact hopt.2 π hπ

/-- Every $k$-bounded independence family `ℐ` admits at least one optimal feasible adaptive policy
under `(f, p)`. -/
theorem exists_isOptimalKSysPolicy [Fintype E] [Fintype O] {k : ℕ} {ℐ : Set (Finset E)}
    (hℐ : IsKIndepFamily k ℐ) (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) :
    ∃ π_opt : AdaptivePolicy E O, IsOptimalKSysPolicy ℐ f p π_opt := by
  exact AdaptivePolicy.exists_isOptimalPolicy hℐ.isHereditaryFamily.empty_mem f p

end Feasibility

/-! ### Candidate policies $\pi^1, \pi^2$ and Sampling-based Adaptive Greedy Policy $\pi^{sag}$ -/

section AlgorithmDesign
variable {E O : Type*} [Fintype E] [Fintype O]

/-- Deterministic adaptive greedy policy restricted to a subset `S : Finset E` under independence
family `ℐ` (unit density weights `fun _ ↦ 1`). -/
noncomputable def ksysGreedyDet (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (S : Finset E) : DetPolicy E O :=
  hereditaryGreedyDet f p ℐ (fun _ ↦ 1) S

/-- Definitional equality for `ksysGreedyDet`. -/
theorem ksysGreedyDet_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (S : Finset E) :
    ksysGreedyDet f p ℐ S = hereditaryGreedyDet f p ℐ (fun _ ↦ 1) S := by rfl

/-- Every path of `ksysGreedyDet f p ℐ S` selects a subset of `S`. -/
theorem selectedSet_ksysGreedyDet_subset (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (S : Finset E) (φ : E → O) :
    (ksysGreedyDet f p ℐ S).selectedSet φ ⊆ S :=
  selectedSet_hereditaryGreedyDet_subset f p ℐ (fun _ ↦ 1) S φ

/-- Bernoulli-subsampled adaptive greedy policy selecting greedily inside `S ∼ Bernoulli(σ)` subject
to independence family `ℐ`. -/
noncomputable def ksysGreedySampled (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (σ : ℝ) : AdaptivePolicy E O :=
  hereditaryGreedySampled f p ℐ (fun _ ↦ 1) σ

/-- Definitional equality for `ksysGreedySampled`. -/
theorem ksysGreedySampled_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (σ : ℝ) :
    ksysGreedySampled f p ℐ σ = hereditaryGreedySampled f p ℐ (fun _ ↦ 1) σ := by rfl

/-- `ksysGreedySampled` equals `AdaptivePolicy.bernoulliSample σ (ksysGreedyDet f p ℐ)`. -/
theorem ksysGreedySampled_eq_bernoulliSample (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (σ : ℝ) :
    ksysGreedySampled f p ℐ σ = AdaptivePolicy.bernoulliSample σ (ksysGreedyDet f p ℐ) := by rfl

/-- First candidate policy $\pi^1$ of $\pi^{sag}$: greedy selection over a random subset `S₁`
including each item independently with probability `δ₀`. -/
noncomputable def ksysCandidate1 (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ : ℝ) : AdaptivePolicy E O :=
  ksysGreedySampled f p ℐ δ₀

/-- Definitional equality for `ksysCandidate1`. -/
theorem ksysCandidate1_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ : ℝ) :
    ksysCandidate1 f p ℐ δ₀ = ksysGreedySampled f p ℐ δ₀ := by rfl

/-- Second candidate policy $\pi^2$ of $\pi^{sag}$: greedy selection with complementary sampling
probability `1 - δ₀` (equivalently on the complement $S_2 = E \setminus S_1$). -/
noncomputable def ksysCandidate2 (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ : ℝ) : AdaptivePolicy E O :=
  ksysGreedySampled f p ℐ (1 - δ₀)

/-- Definitional equality for `ksysCandidate2`. -/
theorem ksysCandidate2_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ : ℝ) :
    ksysCandidate2 f p ℐ δ₀ = ksysGreedySampled f p ℐ (1 - δ₀) := by rfl

/-- For `0 ≤ δ₀ ≤ 1`, `ksysCandidate2 f p ℐ δ₀` coincides with drawing `S ∼ bernoulliSubsetPMF δ₀`
and running `ksysGreedyDet` on the complement of `S`. -/
theorem ksysCandidate2_eq_map_compl (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ ≤ 1) :
    ksysCandidate2 f p ℐ δ₀ =
      ⟨(bernoulliSubsetPMF δ₀).map
        (fun S ↦ ksysGreedyDet f p ℐ (by classical exact Finset.univ \ S))⟩ := by
  rw [ksysCandidate2_def, ksysGreedySampled_eq_bernoulliSample]
  exact AdaptivePolicy.bernoulliSample_one_sub_eq_map_compl h0 h1 (ksysGreedyDet f p ℐ)

/-- Sampling-based Adaptive Greedy Policy $\pi^{sag}$ mixing `ksysCandidate1 f p ℐ δ₀` with weight
`δ₁` and `ksysCandidate2 f p ℐ δ₀` with weight `1 - δ₁`. -/
noncomputable def ksysSAGPolicy (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ δ₁ : ℝ) : AdaptivePolicy E O :=
  AdaptivePolicy.mix δ₁ (ksysCandidate1 f p ℐ δ₀) (ksysCandidate2 f p ℐ δ₀)

/-- Definitional equality for `ksysSAGPolicy`. -/
theorem ksysSAGPolicy_def (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) (δ₀ δ₁ : ℝ) :
    ksysSAGPolicy f p ℐ δ₀ δ₁ =
      AdaptivePolicy.mix δ₁ (ksysCandidate1 f p ℐ δ₀) (ksysCandidate2 f p ℐ δ₀) := by rfl

/-- For any $k$-bounded independence family `ℐ`, `ksysGreedySampled f p ℐ σ` is feasible for `ℐ`. -/
theorem isKSysFeasible_ksysGreedySampled {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (σ : ℝ) :
    IsKSysFeasible ℐ p (ksysGreedySampled f p ℐ σ) :=
  isFeasiblePolicy_hereditaryGreedySampled f p hℐ.isHereditaryFamily.empty_mem (fun _ ↦ 1) σ

/-- `ksysCandidate1 f p ℐ δ₀` is feasible for any $k$-bounded independence family `ℐ`. -/
theorem isKSysFeasible_ksysCandidate1 {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (δ₀ : ℝ) :
    IsKSysFeasible ℐ p (ksysCandidate1 f p ℐ δ₀) :=
  isKSysFeasible_ksysGreedySampled hℐ f p δ₀

/-- `ksysCandidate2 f p ℐ δ₀` is feasible for any $k$-bounded independence family `ℐ`. -/
theorem isKSysFeasible_ksysCandidate2 {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (δ₀ : ℝ) :
    IsKSysFeasible ℐ p (ksysCandidate2 f p ℐ δ₀) :=
  isKSysFeasible_ksysGreedySampled hℐ f p (1 - δ₀)

/-- `ksysSAGPolicy f p ℐ δ₀ δ₁` is feasible for any $k$-bounded independence family `ℐ`. -/
theorem isKSysFeasible_ksysSAGPolicy {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    (f : Finset E → (E → O) → ℝ) (p : PMF (E → O)) (δ₀ δ₁ : ℝ) :
    IsKSysFeasible ℐ p (ksysSAGPolicy f p ℐ δ₀ δ₁) :=
  AdaptivePolicy.isFeasiblePolicy_mix δ₁
    (isKSysFeasible_ksysCandidate1 hℐ f p δ₀)
    (isKSysFeasible_ksysCandidate2 hℐ f p δ₀)

end AlgorithmDesign

/-! ### Sampled $k$-system greedy bound and $\frac{1}{2k + 4}$ approximation guarantee -/

section PerformanceAnalysis
variable {E O : Type*} [Fintype E] [Fintype O]

/-- **Sampled $k$-System Greedy Concatenation Bound (General Feasible Comparator)**: for any
$k$-bounded independence family `ℐ`, nonnegative adaptive submodular objective `(f, p)`, sampling
parameter `0 < σ ≤ 1`, and `ℐ`-feasible policy `π_star`, concatenating `π_star` with
`ksysGreedySampled f p ℐ σ` achieves expected utility at most `(k + 1 / σ)` times that of
`ksysGreedySampled f p ℐ σ`. -/
theorem ksys_greedySampled_bound_of_feasible {k : ℕ} {ℐ : Set (Finset E)}
    (hℐ : IsKIndepFamily k ℐ) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {π_star : AdaptivePolicy E O} (hfeas : IsKSysFeasible ℐ p π_star) :
    (π_star.concat (ksysGreedySampled f p ℐ σ)).expectedUtility f p ≤
      ((k : ℝ) + 1 / σ) * (ksysGreedySampled f p ℐ σ).expectedUtility f p := by
  rw [ksysGreedySampled_def]
  let w₁ : E → ℝ := fun _ ↦ 1
  have hw₁ : ∀ e : E, 0 < w₁ e := fun _ ↦ zero_lt_one
  refine (expectedUtility_concat_hereditaryGreedySampled_sub_le hf_sub (fun φ ↦ hf_nonneg ∅ φ) ℐ
    w₁ hσ_pos hσ_le (B := 0) (Nat.cast_nonneg k) π_star ?_).trans_eq (add_zero _)
  intro d_star hd_star S φ hφ
  classical
  rw [add_zero]
  set dg := hereditaryGreedyDet f p ℐ w₁ S
  set K := deferredRejectedSet f p ℐ w₁ S φ
  set Q := (d_star.selectedSet φ \ (dg.selectedSet φ ∪ K)).filter
    (fun q ↦ 0 < condMarginal f p q (dg.finalObs φ))
  have hQ_mem : Q ∈ ℐ :=
    hℐ.isHereditaryFamily.subset ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
      (hfeas d_star hd_star φ hφ)
  have hV_last_mem :
      deferredPrefixFinset f p ℐ w₁ S φ
        (Fin.last (deferredSelectedList f p ℐ w₁ S φ).length) ∈ ℐ := by
    rw [deferredPrefixFinset_last]
    exact selectedSet_hereditaryGreedyDet_mem f p hℐ.isHereditaryFamily.empty_mem w₁ S φ
  have hα_anti : Antitone (fun i : Fin (deferredSelectedList f p ℐ w₁ S φ).length ↦
      condMarginal f p (deferredStepItem f p ℐ w₁ S φ i)
        (deferredStepObs f p ℐ w₁ S φ i.castSucc)) := by
    simpa only [w₁, div_one] using antitone_step_score hf_sub hℐ.isHereditaryFamily hw₁ S hφ
  have hα_nonneg : ∀ i : Fin (deferredSelectedList f p ℐ w₁ S φ).length,
      0 ≤ condMarginal f p (deferredStepItem f p ℐ w₁ S φ i)
        (deferredStepObs f p ℐ w₁ S φ i.castSucc) :=
    fun i ↦ (condMarginal_deferredStepItem_pos f p ℐ w₁ S φ i).le
  have hQ_blocked : ∀ q ∈ Q,
      insert q (deferredPrefixFinset f p ℐ w₁ S φ
        (Fin.last (deferredSelectedList f p ℐ w₁ S φ).length)) ∉ ℐ := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hq_sdiff, hq_pos⟩
    rw [deferredPrefixFinset_last]
    exact insert_notMem_of_notMem_selected_union_rejected hf_sub ℐ hw₁ S hφ
      (Finset.mem_sdiff.mp hq_sdiff).2 hq_pos
  have hw_le : ∀ (i : Fin (deferredSelectedList f p ℐ w₁ S φ).length), ∀ q ∈ Q,
      insert q (deferredPrefixFinset f p ℐ w₁ S φ i.castSucc) ∈ ℐ →
      condMarginal f p q (dg.finalObs φ) ≤
        condMarginal f p (deferredStepItem f p ℐ w₁ S φ i)
          (deferredStepObs f p ℐ w₁ S φ i.castSucc) := by
    intro i q hq hins
    rcases Finset.mem_filter.mp hq with ⟨hq_sdiff, hq_pos⟩
    simpa only [w₁, div_one] using
      div_le_step_div_of_notMem_selected_union_rejected hf_sub ℐ hw₁ S hφ
        (Finset.mem_sdiff.mp hq_sdiff).2 hq_pos i hins
  exact hℐ.sum_le_mul_sum_of_prefix_chain
    (deferredPrefixFinset_zero f p ℐ w₁ S φ)
    (monotone_deferredPrefixFinset f p ℐ w₁ S φ)
    (fun t ↦ (card_deferredPrefixFinset f p ℐ w₁ S φ t).le)
    hV_last_mem hα_anti hα_nonneg hQ_mem hQ_blocked hw_le

/-- **Sampled $k$-System Greedy Concatenation Bound**: for an optimal `ℐ`-feasible policy `π_opt`
and `0 < σ ≤ 1`, `(π_opt.concat (ksysGreedySampled f p ℐ σ)).expectedUtility f p ≤
(k + 1 / σ) * (ksysGreedySampled f p ℐ σ).expectedUtility f p`. -/
theorem ksys_greedySampled_bound {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {σ : ℝ} (hσ_pos : 0 < σ) (hσ_le : σ ≤ 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (π_opt.concat (ksysGreedySampled f p ℐ σ)).expectedUtility f p ≤
      ((k : ℝ) + 1 / σ) * (ksysGreedySampled f p ℐ σ).expectedUtility f p :=
  ksys_greedySampled_bound_of_feasible hℐ hf_nonneg hf_sub hσ_pos hσ_le hopt.isKSysFeasible

/-- Concatenation upper bound for the first candidate policy `ksysCandidate1 f p ℐ δ₀` when
`0 < δ₀ ≤ 1`. -/
theorem ksys_candidate1_bound {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ ≤ 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (π_opt.concat (ksysCandidate1 f p ℐ δ₀)).expectedUtility f p ≤
      ((k : ℝ) + 1 / δ₀) * (ksysCandidate1 f p ℐ δ₀).expectedUtility f p :=
  ksys_greedySampled_bound hℐ hf_nonneg hf_sub h0 h1 hopt

/-- Concatenation upper bound for the second candidate policy `ksysCandidate2 f p ℐ δ₀` when
`0 ≤ δ₀ < 1`. -/
theorem ksys_candidate2_bound {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ < 1)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (π_opt.concat (ksysCandidate2 f p ℐ δ₀)).expectedUtility f p ≤
      ((k : ℝ) + 1 / (1 - δ₀)) * (ksysCandidate2 f p ℐ δ₀).expectedUtility f p :=
  ksys_greedySampled_bound hℐ hf_nonneg hf_sub (sub_pos.mpr h1) (sub_le_self 1 h0) hopt

/-- Complementary-partition concatenation lower bound for `ksysCandidate1` and `ksysCandidate2`
under `0 ≤ δ₀ ≤ 1`. -/
theorem ksys_opt_le_concat_candidates {δ₀ : ℝ} (h0 : 0 ≤ δ₀) (h1 : δ₀ ≤ 1)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) (ℐ : Set (Finset E)) (π_opt : AdaptivePolicy E O) :
    π_opt.expectedUtility f p ≤
      (π_opt.concat (ksysCandidate1 f p ℐ δ₀)).expectedUtility f p +
        (π_opt.concat (ksysCandidate2 f p ℐ δ₀)).expectedUtility f p := by
  rw [ksysCandidate1_def, ksysCandidate2_def, ksysGreedySampled_eq_bernoulliSample,
    ksysGreedySampled_eq_bernoulliSample]
  exact expectedUtility_le_concat_bernoulliSample_add_one_sub h0 h1 hf_nonneg hf_sub π_opt
    fun T φ _ ↦ selectedSet_ksysGreedyDet_subset f p ℐ T φ

/-- Weighted candidate upper bound on `π_opt.expectedUtility f p` for `0 < δ₀ < 1`. -/
theorem ksys_opt_le_weighted_candidates {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 1) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    π_opt.expectedUtility f p ≤
      ((k : ℝ) + 1 / δ₀) * (ksysCandidate1 f p ℐ δ₀).expectedUtility f p +
        ((k : ℝ) + 1 / (1 - δ₀)) * (ksysCandidate2 f p ℐ δ₀).expectedUtility f p := by
  have hconcat := ksys_opt_le_concat_candidates h0.le h1.le hf_nonneg hf_sub ℐ π_opt
  have hc1 := ksys_candidate1_bound hℐ hf_nonneg hf_sub h0 h1.le hopt
  have hc2 := ksys_candidate2_bound hℐ hf_nonneg hf_sub h0.le h1 hopt
  linarith

/-- Parametric approximation bound for `ksysSAGPolicy`: for any `0 < δ₀ < 1` and balancing weight
`δ₁ = (k + 1 / δ₀) / ((k + 1 / δ₀) + (k + 1 / (1 - δ₀)))`, `ksysSAGPolicy` achieves at least
`(1 / (2 * k + 1 / δ₀ + 1 / (1 - δ₀))) * π_opt.expectedUtility f p`. -/
theorem ksys_sag_parametric_approx {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {δ₀ : ℝ} (h0 : 0 < δ₀) (h1 : δ₀ < 1) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (1 / (2 * (k : ℝ) + 1 / δ₀ + 1 / (1 - δ₀))) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p ℐ δ₀
        (((k : ℝ) + 1 / δ₀) / (((k : ℝ) + 1 / δ₀) + ((k : ℝ) + 1 / (1 - δ₀))))).expectedUtility
        f p := by
  let a : ℝ := (k : ℝ) + 1 / δ₀
  let b : ℝ := (k : ℝ) + 1 / (1 - δ₀)
  have ha_pos : 0 < a := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd : 0 < 1 / δ₀ := one_div_pos.mpr h0
    linarith
  have hb_pos : 0 < b := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd : 0 < 1 / (1 - δ₀) := one_div_pos.mpr (sub_pos.mpr h1)
    linarith
  have hab_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hδ₁_nonneg : 0 ≤ a / (a + b) := div_nonneg ha_pos.le hab_pos.le
  have hδ₁_le : a / (a + b) ≤ 1 := div_le_one_of_le₀ (by linarith) hab_pos.le
  rw [ksysSAGPolicy_def]
  change (1 / (2 * (k : ℝ) + 1 / δ₀ + 1 / (1 - δ₀))) * π_opt.expectedUtility f p ≤
    (AdaptivePolicy.mix (a / (a + b)) (ksysCandidate1 f p ℐ δ₀)
      (ksysCandidate2 f p ℐ δ₀)).expectedUtility f p
  rw [AdaptivePolicy.expectedUtility_mix hδ₁_nonneg hδ₁_le]
  have hw := ksys_opt_le_weighted_candidates hℐ h0 h1 hf_nonneg hf_sub hopt
  have hdiv : (1 / (a + b)) * π_opt.expectedUtility f p ≤
      (a / (a + b)) * (ksysCandidate1 f p ℐ δ₀).expectedUtility f p +
        (1 - a / (a + b)) * (ksysCandidate2 f p ℐ δ₀).expectedUtility f p := by
    have h1sub : 1 - a / (a + b) = b / (a + b) := by
      field_simp [hab_pos.ne']
      ring
    rw [h1sub]
    have hmul := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hab_pos.le)
    calc
      (1 / (a + b)) * π_opt.expectedUtility f p = (a + b)⁻¹ * π_opt.expectedUtility f p := by
        rw [one_div]
      _ ≤ (a + b)⁻¹ * (a * (ksysCandidate1 f p ℐ δ₀).expectedUtility f p +
            b * (ksysCandidate2 f p ℐ δ₀).expectedUtility f p) := hmul
      _ = (a / (a + b)) * (ksysCandidate1 f p ℐ δ₀).expectedUtility f p +
            (b / (a + b)) * (ksysCandidate2 f p ℐ δ₀).expectedUtility f p := by ring
  have hab_eq : 2 * (k : ℝ) + 1 / δ₀ + 1 / (1 - δ₀) = a + b := by dsimp only [a, b]; ring
  rwa [hab_eq]

/-- **$\frac{1}{2k + 4}$ Approximation Guarantee for $\pi^{sag}$**: for any $k$-bounded independence
family `ℐ`, nonnegative adaptive submodular objective `(f, p)`, and optimal `ℐ`-feasible policy
`π_opt`, `ksysSAGPolicy f p ℐ (1 / 2) (1 / 2)` achieves expected utility at least
`(1 / (2 * k + 4)) * π_opt.expectedUtility f p`. -/
theorem ksys_sag_approx {k : ℕ} {ℐ : Set (Finset E)} (hℐ : IsKIndepFamily k ℐ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {π_opt : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (1 / (2 * (k : ℝ) + 4)) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p ℐ (1 / 2) (1 / 2)).expectedUtility f p := by
  have h := ksys_sag_parametric_approx hℐ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hf_nonneg hf_sub hopt
  have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hd1 : (((k : ℝ) + 1 / (1 / 2 : ℝ)) /
      (((k : ℝ) + 1 / (1 / 2 : ℝ)) + ((k : ℝ) + 1 / (1 - (1 / 2 : ℝ))))) = 1 / 2 := by
    have hnum : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
    have hden : (1 : ℝ) / (1 - (1 / 2 : ℝ)) = 2 := by norm_num
    rw [hnum, hden]
    field_simp [hk_pos.ne']
    ring
  have hden4 : (2 * (k : ℝ) + 1 / (1 / 2 : ℝ) + 1 / (1 - (1 / 2 : ℝ))) = 2 * (k : ℝ) + 4 := by
    norm_num
    ring
  rwa [hd1, hden4] at h

/-- At `δ₀ = 1 / 2`, the two candidate policies `ksysCandidate1` and `ksysCandidate2` coincide. -/
theorem ksysCandidate1_half_eq_candidate2 (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) :
    ksysCandidate1 f p ℐ (1 / 2) = ksysCandidate2 f p ℐ (1 / 2) := by
  rw [ksysCandidate1_def, ksysCandidate2_def]
  congr 1
  norm_num

/-- At `δ₀ = 1 / 2` and `δ₁ = 1 / 2`, `ksysSAGPolicy` simplifies to `ksysCandidate1` alone with
identical output distribution. -/
theorem ksysSAGPolicy_half_eq_candidate1 (f : Finset E → (E → O) → ℝ) (p : PMF (E → O))
    (ℐ : Set (Finset E)) :
    ksysSAGPolicy f p ℐ (1 / 2) (1 / 2) = ksysCandidate1 f p ℐ (1 / 2) := by
  rw [ksysSAGPolicy_def, ← ksysCandidate1_half_eq_candidate2]
  let π := ksysCandidate1 f p ℐ (1 / 2)
  have hbind : ∀ w : PMF Bool, w.bind (fun b : Bool ↦ if b then π.law else π.law) = π.law :=
    fun w ↦ by simp only [ite_self, PMF.bind_const]
  exact AdaptivePolicy.ext (hbind _)

end PerformanceAnalysis

/-! ### Canonical Section 1 constraint specializations -/

section Specializations

/-- Specialization of `ksys_sag_approx` to a uniform cardinality constraint `{S | S.card ≤ r}`
(`k = 1`, approximation ratio `1 / 6`). -/
theorem cardinality_sag_one_sixth_approx {E O : Type*} [Fintype E] [Fintype O] (r : ℕ)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {π_opt : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy {S : Finset E | S.card ≤ r} f p π_opt) :
    (1 / 6 : ℝ) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p {S : Finset E | S.card ≤ r} (1 / 2) (1 / 2)).expectedUtility f p := by
  have h := ksys_sag_approx (isKIndepFamily_cardLe (E := E) r) hf_nonneg hf_sub hopt
  norm_num at h
  exact h

/-- Specialization of `ksys_sag_approx` to the independent sets of a matroid `M : Matroid E`
(`k = 1`, approximation ratio `1 / 6`). -/
theorem matroid_sag_one_sixth_approx {E O : Type*} [Fintype E] [Fintype O] (M : Matroid E)
    {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)} (hf_nonneg : ∀ S φ, 0 ≤ f S φ)
    (hf_sub : IsAdaptiveSubmodular f p) {π_opt : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy {S : Finset E | M.Indep (S : Set E)} f p π_opt) :
    (1 / 6 : ℝ) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p {S : Finset E | M.Indep (S : Set E)} (1 / 2) (1 / 2)).expectedUtility
        f p := by
  have h := ksys_sag_approx (isKIndepFamily_matroid M) hf_nonneg hf_sub hopt
  norm_num at h
  exact h

/-- Specialization of `ksys_sag_approx` to the intersection of `k` matroids (`1 ≤ k`, approximation
ratio `1 / (2 * k + 4)`). -/
theorem iInter_matroid_sag_approx {E O : Type*} [Fintype E] [Fintype O] {k : ℕ} (hk : 1 ≤ k)
    (M : Fin k → Matroid E) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {π_opt : AdaptivePolicy E O}
    (hopt : IsOptimalKSysPolicy {S : Finset E | ∀ i : Fin k, (M i).Indep (S : Set E)} f p π_opt) :
    (1 / (2 * (k : ℝ) + 4)) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p {S : Finset E | ∀ i : Fin k, (M i).Indep (S : Set E)}
        (1 / 2) (1 / 2)).expectedUtility f p :=
  ksys_sag_approx (isKIndepFamily_iInter_matroid hk M) hf_nonneg hf_sub hopt

/-- Every $k$-system `(N, ℐ)` in the sense of `Combinatorics.IsPSystem` with integer parameter
`1 ≤ k` forms a `k`-bounded independence family `IsKIndepFamily k ℐ`. -/
theorem isKIndepFamily_of_isPSystem {E : Type*} {N : Finset E} {ℐ : Set (Finset E)} {k : ℕ}
    (hk : 1 ≤ k) (hℐ : Combinatorics.IsPSystem N ℐ (k : ℝ)) : IsKIndepFamily k ℐ := by
  classical
  have hsys : Combinatorics.IsIndependenceSystem N ℐ := hℐ.isIndependenceSystem
  refine isKIndepFamily_iff.mpr ⟨hk, ?_, ?_⟩
  · exact isHereditaryFamily_iff.mpr ⟨hsys.empty_mem, fun _ _ hBA hA ↦ hsys.hereditary hBA hA⟩
  · intro R B₁ B₂ hB₁ hB₂
    have hBase : ∀ {B : Finset E}, IsBaseOf ℐ R B → Combinatorics.IsIndepBase ℐ (R ∩ N) B := by
      intro B hB
      rw [Combinatorics.isIndepBase_iff]
      refine ⟨Finset.subset_inter hB.subset (hsys.subset_ground hB.mem), hB.mem,
        fun B' hB' hB'ℐ hBB' ↦ ?_⟩
      exact hB.eq_of_superset hB'ℐ (hB'.trans Finset.inter_subset_left) hBB'
    have hle : (B₁.card : ℝ) ≤ (k : ℝ) * (B₂.card : ℝ) :=
      (Combinatorics.isPSystem_iff.mp hℐ).2 (R ∩ N) Finset.inter_subset_right B₁ B₂
        (hBase hB₁) (hBase hB₂)
    exact_mod_cast hle

/-- Specialization of `ksys_sag_approx` to any $k$-extendible independence system
(`1 ≤ k`, approximation ratio `1 / (2 * k + 4)`). -/
theorem pExtendible_sag_approx {E O : Type*} [Fintype E] [DecidableEq E] [Fintype O]
    {N : Finset E} {k : ℕ} (hk : 1 ≤ k) {ℐ : Set (Finset E)}
    (hℐ : Combinatorics.IsPExtendible N ℐ k) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (1 / (2 * (k : ℝ) + 4)) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p ℐ (1 / 2) (1 / 2)).expectedUtility f p :=
  ksys_sag_approx (isKIndepFamily_of_isPSystem hk (hℐ.isPSystem (by exact_mod_cast hk)))
    hf_nonneg hf_sub hopt

/-- Specialization of `ksys_sag_approx` to any $k$-matchoid independence system
(`1 ≤ k`, approximation ratio `1 / (2 * k + 4)`). -/
theorem pMatchoid_sag_approx {E O : Type*} [Fintype E] [Fintype O] {N : Finset E} {k : ℕ}
    (hk : 1 ≤ k) {ℐ : Set (Finset E)} {ι : Type*} [Fintype ι] {M : ι → Matroid E}
    (hℐ : Combinatorics.IsPMatchoid N ℐ k M) {f : Finset E → (E → O) → ℝ} {p : PMF (E → O)}
    (hf_nonneg : ∀ S φ, 0 ≤ f S φ) (hf_sub : IsAdaptiveSubmodular f p)
    {π_opt : AdaptivePolicy E O} (hopt : IsOptimalKSysPolicy ℐ f p π_opt) :
    (1 / (2 * (k : ℝ) + 4)) * π_opt.expectedUtility f p ≤
      (ksysSAGPolicy f p ℐ (1 / 2) (1 / 2)).expectedUtility f p :=
  ksys_sag_approx (isKIndepFamily_of_isPSystem hk hℐ.isPSystem) hf_nonneg hf_sub hopt

end Specializations

end Papers.arxiv_2104_04853
