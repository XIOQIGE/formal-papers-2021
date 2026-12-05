module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Martinelli, Max
   Ruts Martinez, John Lygeros, "Parallel and Flexible Dynamic Programming via the Randomized
   Mini-Batch Operator", arXiv:2110.02901, https://arxiv.org/abs/2110.02901. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02901.MiniBatchOperator

/-!
# Mini-Batch Modified Policy Iteration and Stochastic Grid-World Witnesses

Formalization of Mini-Batch Modified Policy Iteration (`MB-MPI`) from Sections 2.3 and 3.2 of
Gargiani, Martinelli, Ruts Martinez, and Lygeros, "Parallel and Flexible Dynamic Programming via
the Randomized Mini-Batch Operator" (`arXiv:2110.02901`), together with concrete non-degenerate
stochastic grid-world Markov decision process witnesses inspired by Section 4.

## Main declarations

- `Papers.arxiv_2110_02901.bellmanMPIStep`, `Papers.arxiv_2110_02901.bellmanMPI`,
  `Papers.arxiv_2110_02901.gaussSeidelMPIStep`, `Papers.arxiv_2110_02901.gaussSeidelMPI`:
  Bellman and Gauss-Seidel Modified Policy Iteration reference schemes.
- `Papers.arxiv_2110_02901.miniBatchMPIStep`, `Papers.arxiv_2110_02901.miniBatchMPI`:
  Mini-Batch Modified Policy Iteration (`MB-MPI`) alternating $K$ steps of policy mini-batch
  evaluation `policyMiniBatchOp P g α μ m` with greedy policy improvement `greedyPolicy`.
- `Papers.arxiv_2110_02901.miniBatchMPI_of_le`, `Papers.arxiv_2110_02901.miniBatchMPI_self`,
  `Papers.arxiv_2110_02901.miniBatchMPI_one`: exact specializations of `MB-MPI` to Bellman
  Modified Policy Iteration ($n \le m$, $m = n$) and Gauss-Seidel Modified Policy Iteration
  ($m = 1$).
- `Papers.arxiv_2110_02901.policyCost_le_of_policyBellmanOp_le`,
  `Papers.arxiv_2110_02901.miniBatchMPI_monotone_and_sandwiched`,
  `Papers.arxiv_2110_02901.tendsto_miniBatchMPI_optCost`,
  `Papers.arxiv_2110_02901.tendsto_miniBatchMPI_policyCost`,
  `Papers.arxiv_2110_02901.exists_optimal_miniBatchMPI`: superharmonic verification, monotone
  sandwiching against Bellman value iteration, asymptotic convergence of both value estimates and
  policy costs to $J^*$, and finite-step attainment of an optimal stationary policy.
- `Papers.arxiv_2110_02901.gridWorldAdmissible`, `Papers.arxiv_2110_02901.gridWorldP`,
  `Papers.arxiv_2110_02901.gridWorldG`, `Papers.arxiv_2110_02901.gridWorld_subharmonic_zero`,
  `Papers.arxiv_2110_02901.gridWorld_strictly_suboptimal_policy`,
  `Papers.arxiv_2110_02901.gridWorld_miniBatchMPI_converges`: explicit 4-state stochastic
  FrozenLake-style grid-world MDP witness with genuine fractional transitions (`7/10`, `3/20`,
  `3/20`), varying admissible action sets, absorbing goal state, and concrete `MB-MPI`
  convergence.

## Source correspondence

Corresponds to Sections 2.3, 3.2, and 4 of `mini_batch_operator.tex`:
- Modified Policy Iteration: `bellmanMPIStep`, `bellmanMPI`,
  `gaussSeidelMPIStep`, `gaussSeidelMPI`.
- Mini-Batch Modified Policy Iteration (`MB-MPI`, Section 3.2): `miniBatchMPIStep`,
  `miniBatchMPI`, `miniBatchMPI_of_le`, `miniBatchMPI_self`, `miniBatchMPI_one`,
  `policyCost_le_of_policyBellmanOp_le`, `miniBatchMPI_monotone_and_sandwiched`,
  `tendsto_miniBatchMPI_optCost`, `tendsto_miniBatchMPI_policyCost`,
  `exists_optimal_miniBatchMPI`.
- Section 4 stochastic grid-world benchmark validation: `gridWorldAdmissible`, `gridWorld_hU`,
  `gridWorldP`, `gridWorldG`, `gridWorld_hα₀`, `gridWorld_hα₁`, `gridWorldOptPolicy`,
  `gridWorldHazardPolicy`, `gridWorld_subharmonic_zero`,
  `gridWorld_strictly_suboptimal_policy`, `gridWorld_miniBatchMPI_converges`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2110_02901

private lemma fin_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) (i : Fin n) : P i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih => exact h ⟨k, hk⟩ fun ⟨j, hj⟩ hjk ↦ ih j hjk hj

/-! ### Modified Policy Iteration Schemes -/

section ModifiedPolicyIterationDefs

/-- One step of standard Bellman Modified Policy Iteration: given `(μ, J)`, performs `K` policy
evaluation iterations of `policyBellmanOp` to obtain `J'` and selects a greedy policy with respect
to `J'`. -/
def bellmanMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    AdmissiblePolicy n admissible × (Fin n → ℝ) :=
  let J' := (policyBellmanOp P g α x.1)^[K] x.2
  (greedyPolicy P admissible hU g α J', J')

/-- Definitional unfolding of `bellmanMPIStep`. -/
lemma bellmanMPIStep_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    bellmanMPIStep P admissible hU g α K x =
      (greedyPolicy P admissible hU g α ((policyBellmanOp P g α x.1)^[K] x.2),
        (policyBellmanOp P g α x.1)^[K] x.2) := (rfl)

/-- Policy component returned by `bellmanMPIStep`. -/
@[simp, grind =]
lemma fst_bellmanMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (bellmanMPIStep P admissible hU g α K x).1 =
      greedyPolicy P admissible hU g α ((policyBellmanOp P g α x.1)^[K] x.2) := (rfl)

/-- Value estimate component returned by `bellmanMPIStep`. -/
@[simp, grind =]
lemma snd_bellmanMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (bellmanMPIStep P admissible hU g α K x).2 =
      (policyBellmanOp P g α x.1)^[K] x.2 := (rfl)

/-- Standard Bellman Modified Policy Iteration sequence starting from `(μ₀, J₀)` and iterating
`bellmanMPIStep`. -/
def bellmanMPI {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    ℕ → AdmissiblePolicy n admissible × (Fin n → ℝ)
  | 0 => (μ₀, J₀)
  | t + 1 => bellmanMPIStep P admissible hU g α K
      (bellmanMPI P admissible hU g α K μ₀ J₀ t)

/-- Initial iterate `t = 0` of `bellmanMPI` equals `(μ₀, J₀)`. -/
@[simp, grind =]
lemma bellmanMPI_zero {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    bellmanMPI P admissible hU g α K μ₀ J₀ 0 = (μ₀, J₀) := (rfl)

/-- Recursive step `t + 1` of `bellmanMPI`. -/
@[simp, grind =]
lemma bellmanMPI_succ {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    bellmanMPI P admissible hU g α K μ₀ J₀ (t + 1) =
      bellmanMPIStep P admissible hU g α K
        (bellmanMPI P admissible hU g α K μ₀ J₀ t) := (rfl)

/-- One step of Gauss-Seidel Modified Policy Iteration: given `(μ, J)`, performs `K` policy
evaluation iterations of `policyGaussSeidelOp` to obtain `J'` and selects a greedy policy with
respect to `J'`. -/
def gaussSeidelMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    AdmissiblePolicy n admissible × (Fin n → ℝ) :=
  let J' := (policyGaussSeidelOp P g α x.1)^[K] x.2
  (greedyPolicy P admissible hU g α J', J')

/-- Definitional unfolding of `gaussSeidelMPIStep`. -/
lemma gaussSeidelMPIStep_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    gaussSeidelMPIStep P admissible hU g α K x =
      (greedyPolicy P admissible hU g α ((policyGaussSeidelOp P g α x.1)^[K] x.2),
        (policyGaussSeidelOp P g α x.1)^[K] x.2) := (rfl)

/-- Policy component returned by `gaussSeidelMPIStep`. -/
@[simp, grind =]
lemma fst_gaussSeidelMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (gaussSeidelMPIStep P admissible hU g α K x).1 =
      greedyPolicy P admissible hU g α ((policyGaussSeidelOp P g α x.1)^[K] x.2) := (rfl)

/-- Value estimate component returned by `gaussSeidelMPIStep`. -/
@[simp, grind =]
lemma snd_gaussSeidelMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (gaussSeidelMPIStep P admissible hU g α K x).2 =
      (policyGaussSeidelOp P g α x.1)^[K] x.2 := (rfl)

/-- Gauss-Seidel Modified Policy Iteration sequence starting from `(μ₀, J₀)` and iterating
`gaussSeidelMPIStep`. -/
def gaussSeidelMPI {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    ℕ → AdmissiblePolicy n admissible × (Fin n → ℝ)
  | 0 => (μ₀, J₀)
  | t + 1 => gaussSeidelMPIStep P admissible hU g α K
      (gaussSeidelMPI P admissible hU g α K μ₀ J₀ t)

/-- Initial iterate `t = 0` of `gaussSeidelMPI` equals `(μ₀, J₀)`. -/
@[simp, grind =]
lemma gaussSeidelMPI_zero {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    gaussSeidelMPI P admissible hU g α K μ₀ J₀ 0 = (μ₀, J₀) := (rfl)

/-- Recursive step `t + 1` of `gaussSeidelMPI`. -/
@[simp, grind =]
lemma gaussSeidelMPI_succ {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    gaussSeidelMPI P admissible hU g α K μ₀ J₀ (t + 1) =
      gaussSeidelMPIStep P admissible hU g α K
        (gaussSeidelMPI P admissible hU g α K μ₀ J₀ t) := (rfl)

/-- One step of Mini-Batch Modified Policy Iteration (`MB-MPI`): given batch size `m`, inner
evaluation count `K`, and current pair `(μ, J)`, computes
`J' := (policyMiniBatchOp P g α μ m)^[K] J` and returns
`(greedyPolicy P admissible hU g α J', J')`. -/
def miniBatchMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    AdmissiblePolicy n admissible × (Fin n → ℝ) :=
  let J' := (policyMiniBatchOp P g α x.1 m)^[K] x.2
  (greedyPolicy P admissible hU g α J', J')

/-- Definitional unfolding of `miniBatchMPIStep`. -/
lemma miniBatchMPIStep_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    miniBatchMPIStep P admissible hU g α m K x =
      (greedyPolicy P admissible hU g α ((policyMiniBatchOp P g α x.1 m)^[K] x.2),
        (policyMiniBatchOp P g α x.1 m)^[K] x.2) := (rfl)

/-- Policy component returned by `miniBatchMPIStep`. -/
@[simp, grind =]
lemma fst_miniBatchMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (miniBatchMPIStep P admissible hU g α m K x).1 =
      greedyPolicy P admissible hU g α ((policyMiniBatchOp P g α x.1 m)^[K] x.2) := (rfl)

/-- Value estimate component returned by `miniBatchMPIStep`. -/
@[simp, grind =]
lemma snd_miniBatchMPIStep {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    (miniBatchMPIStep P admissible hU g α m K x).2 =
      (policyMiniBatchOp P g α x.1 m)^[K] x.2 := (rfl)

/-- Mini-Batch Modified Policy Iteration (`MB-MPI`) sequence starting at `(μ₀, J₀)` and
iterating `miniBatchMPIStep`. -/
def miniBatchMPI {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    ℕ → AdmissiblePolicy n admissible × (Fin n → ℝ)
  | 0 => (μ₀, J₀)
  | t + 1 => miniBatchMPIStep P admissible hU g α m K
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t)

/-- Initial iterate `t = 0` of `miniBatchMPI` equals `(μ₀, J₀)`. -/
@[simp, grind =]
lemma miniBatchMPI_zero {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) :
    miniBatchMPI P admissible hU g α m K μ₀ J₀ 0 = (μ₀, J₀) := (rfl)

/-- Recursive step `t + 1` of `miniBatchMPI`. -/
@[simp, grind =]
lemma miniBatchMPI_succ {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    miniBatchMPI P admissible hU g α m K μ₀ J₀ (t + 1) =
      miniBatchMPIStep P admissible hU g α m K
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ t) := (rfl)

/-- Whenever `n ≤ m`, `miniBatchMPIStep` coincides with `bellmanMPIStep`. -/
theorem miniBatchMPIStep_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ) (hnm : n ≤ m)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    miniBatchMPIStep P admissible hU g α m K x =
      bellmanMPIStep P admissible hU g α K x := by
  rw [miniBatchMPIStep_def, bellmanMPIStep_def,
    iterate_policyMiniBatchOp_of_le P g α x.1 m hnm K x.2]

/-- At full batch size `m = n`, `miniBatchMPIStep` recovers `bellmanMPIStep`. -/
@[simp, grind =]
theorem miniBatchMPIStep_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    miniBatchMPIStep P admissible hU g α n K x =
      bellmanMPIStep P admissible hU g α K x :=
  miniBatchMPIStep_of_le P admissible hU g α n K le_rfl x

/-- Whenever `n ≤ m`, `miniBatchMPI` recovers standard Bellman Modified Policy Iteration
`bellmanMPI`. -/
theorem miniBatchMPI_of_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (m K : ℕ) (hnm : n ≤ m)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    miniBatchMPI P admissible hU g α m K μ₀ J₀ t =
      bellmanMPI P admissible hU g α K μ₀ J₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [miniBatchMPI_succ, bellmanMPI_succ, ih,
      miniBatchMPIStep_of_le P admissible hU g α m K hnm]

/-- At full batch size `m = n`, `miniBatchMPI` recovers standard Bellman Modified Policy Iteration
`bellmanMPI`. -/
@[simp, grind =]
theorem miniBatchMPI_self {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    miniBatchMPI P admissible hU g α n K μ₀ J₀ t =
      bellmanMPI P admissible hU g α K μ₀ J₀ t :=
  miniBatchMPI_of_le P admissible hU g α n K le_rfl μ₀ J₀ t

/-- At batch size `m = 1`, `miniBatchMPIStep` recovers `gaussSeidelMPIStep`. -/
@[simp, grind =]
theorem miniBatchMPIStep_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (x : AdmissiblePolicy n admissible × (Fin n → ℝ)) :
    miniBatchMPIStep P admissible hU g α 1 K x =
      gaussSeidelMPIStep P admissible hU g α K x := by
  rw [miniBatchMPIStep_def, gaussSeidelMPIStep_def,
    iterate_policyMiniBatchOp_one P g α x.1 K x.2]

/-- At batch size `m = 1`, `miniBatchMPI` recovers Gauss-Seidel Modified Policy Iteration
`gaussSeidelMPI`. -/
@[simp, grind =]
theorem miniBatchMPI_one {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (K : ℕ)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ) (t : ℕ) :
    miniBatchMPI P admissible hU g α 1 K μ₀ J₀ t =
      gaussSeidelMPI P admissible hU g α K μ₀ J₀ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [miniBatchMPI_succ, gaussSeidelMPI_succ, ih, miniBatchMPIStep_one]

end ModifiedPolicyIterationDefs

/-! ### Superharmonic Verification and Convergence of `MB-MPI` -/

section ModifiedPolicyIterationConvergence

/-- Superharmonic verification principle for `policyBellmanOp`: if `0 ≤ α < 1` and
`policyBellmanOp P g α μ J ≤ J`, then `policyCost P g hα₀ hα₁ μ ≤ J`. -/
theorem policyCost_le_of_policyBellmanOp_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    {J : Fin n → ℝ} (hJ : policyBellmanOp P g α μ J ≤ J) :
    policyCost P g hα₀ hα₁ μ ≤ J := by
  rw [policyCost_eq_neg_policyValue, neg_le]
  refine ProbabilityTheory.le_policyValue_of_le_policyBellmanOp
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ hα₁ (fun _ ↦ μ) ?_
  rw [← neg_le, ← policyBellmanOp_eq_neg_horizon]
  exact hJ

/-- Subharmonic verification principle for `policyBellmanOp`: if `0 ≤ α < 1` and
`J ≤ policyBellmanOp P g α μ J`, then `J ≤ policyCost P g hα₀ hα₁ μ`. -/
theorem le_policyCost_of_le_policyBellmanOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    {J : Fin n → ℝ} (hJ : J ≤ policyBellmanOp P g α μ J) :
    J ≤ policyCost P g hα₀ hα₁ μ := by
  rw [policyCost_eq_neg_policyValue, le_neg]
  refine ProbabilityTheory.policyValue_le_of_policyBellmanOp_le
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ hα₁ (fun _ ↦ μ) ?_
  rw [← le_neg, ← policyBellmanOp_eq_neg_horizon]
  exact hJ

private lemma bellmanOp_le_policyBellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    bellmanOp P admissible hU g α J ≤ policyBellmanOp P g α μ J := fun i ↦ by
  rw [bellmanOp_apply, policyBellmanOp_apply]
  exact Finset.inf'_le _ (μ.mem i)

private lemma policyMiniBatchOp_le_policyBellmanOp_of_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n))
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) {J : Fin n → ℝ}
    (hJ : policyBellmanOp P g α μ J ≤ J) :
    policyMiniBatchOp P g α μ m J ≤ policyBellmanOp P g α μ J := by
  intro i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [policyMiniBatchOp_apply, policyBellmanOp_apply]
    have hsplit :
        ∑ j : Fin n, (P i (μ.act i) j).toReal * J j =
          ∑ j ∈ Finset.univ \ updatedSet n m i, (P i (μ.act i) j).toReal * J j +
          ∑ j ∈ updatedSet n m i, (P i (μ.act i) j).toReal * J j :=
      (Finset.sum_sdiff (Finset.subset_univ (updatedSet n m i))).symm
    rw [hsplit, mul_add, ← add_assoc]
    gcongr with j hj
    exact (ih j (mem_updatedSet_lt hj)).trans (hJ j)

private lemma policyBellmanOp_policyMiniBatchOp_le {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n))
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) {J : Fin n → ℝ}
    (hJ : policyBellmanOp P g α μ J ≤ J) :
    policyBellmanOp P g α μ (policyMiniBatchOp P g α μ m J) ≤
      policyMiniBatchOp P g α μ m J := by
  have hle : policyMiniBatchOp P g α μ m J ≤ J :=
    (policyMiniBatchOp_le_policyBellmanOp_of_le P g hα₀ μ m hJ).trans hJ
  intro i
  rw [policyBellmanOp_apply, policyMiniBatchOp_apply]
  have hsplit :
      ∑ j : Fin n, (P i (μ.act i) j).toReal * policyMiniBatchOp P g α μ m J j =
        ∑ j ∈ Finset.univ \ updatedSet n m i,
          (P i (μ.act i) j).toReal * policyMiniBatchOp P g α μ m J j +
        ∑ j ∈ updatedSet n m i,
          (P i (μ.act i) j).toReal * policyMiniBatchOp P g α μ m J j :=
    (Finset.sum_sdiff (Finset.subset_univ (updatedSet n m i))).symm
  rw [hsplit, mul_add, ← add_assoc]
  gcongr with j _
  exact hle j

private lemma iterate_policyMiniBatchOp_le_of_pos {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n))
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) {K : ℕ} (hK : 1 ≤ K)
    (μ : AdmissiblePolicy n admissible) (m : ℕ) {J : Fin n → ℝ}
    (hJ : policyBellmanOp P g α μ J ≤ J) :
    (policyMiniBatchOp P g α μ m)^[K] J ≤ policyBellmanOp P g α μ J ∧
      policyBellmanOp P g α μ ((policyMiniBatchOp P g α μ m)^[K] J) ≤
        (policyMiniBatchOp P g α μ m)^[K] J := by
  have hinv : ∀ r : ℕ,
      policyBellmanOp P g α μ ((policyMiniBatchOp P g α μ m)^[r] J) ≤
        (policyMiniBatchOp P g α μ m)^[r] J ∧
      (policyMiniBatchOp P g α μ m)^[r] J ≤ J := by
    intro r
    induction r with
    | zero => exact ⟨hJ, le_rfl⟩
    | succ r ih =>
      rcases ih with ⟨h1, h2⟩
      rw [Function.iterate_succ_apply']
      refine ⟨policyBellmanOp_policyMiniBatchOp_le P g hα₀ μ m h1, ?_⟩
      exact (policyMiniBatchOp_le_policyBellmanOp_of_le P g hα₀ μ m h1).trans (h1.trans h2)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK
  rcases hinv r with ⟨h1, h2⟩
  rw [Function.iterate_succ_apply']
  refine ⟨?_, policyBellmanOp_policyMiniBatchOp_le P g hα₀ μ m h1⟩
  exact (policyMiniBatchOp_le_policyBellmanOp_of_le P g hα₀ μ m h1).trans
    (policyBellmanOp_mono P g hα₀ μ h2)

private lemma miniBatchMPI_superharmonic_invariant {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) (t : ℕ) :
    policyBellmanOp P g α
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2 ≤
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2 := by
  induction t with
  | zero => exact h₀
  | succ t ih =>
    rw [miniBatchMPI_succ, fst_miniBatchMPIStep, snd_miniBatchMPIStep]
    set J' := (policyMiniBatchOp P g α
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1 m)^[K]
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2
    have hstep := iterate_policyMiniBatchOp_le_of_pos P g hα₀ hK
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1 m ih
    have hgreedy :
        policyBellmanOp P g α (greedyPolicy P admissible hU g α J') J' =
          bellmanOp P admissible hU g α J' :=
      (isGreedyPolicy_iff P admissible hU g α J'
        (greedyPolicy P admissible hU g α J')).mp
        (isGreedyPolicy_greedyPolicy P admissible hU g α J')
    rw [hgreedy]
    exact (bellmanOp_le_policyBellmanOp P admissible hU g α _ J').trans hstep.2

private lemma miniBatchMPI_succ_le_bellmanOp {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) (s : ℕ) :
    (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 2)).2 ≤
      bellmanOp P admissible hU g α
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 := by
  have hinv := miniBatchMPI_superharmonic_invariant P admissible hU g hα₀ m K hK
    μ₀ J₀ h₀ (s + 1)
  have hstep := iterate_policyMiniBatchOp_le_of_pos P g hα₀ hK
    (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1 m hinv
  have hgreedy :
      policyBellmanOp P g α
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 =
      bellmanOp P admissible hU g α
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 := by
    rw [miniBatchMPI_succ, fst_miniBatchMPIStep, snd_miniBatchMPIStep]
    exact (isGreedyPolicy_iff P admissible hU g α _ _).mp
      (isGreedyPolicy_greedyPolicy P admissible hU g α _)
  rw [miniBatchMPI_succ, snd_miniBatchMPIStep]
  exact hstep.1.trans_eq hgreedy

/-- Monotone descent and sandwiching against Bellman value iteration for `MB-MPI`: when
`0 ≤ α < 1`, `1 ≤ K`, and `(μ₀, J₀)` satisfies `policyBellmanOp P g α μ₀ J₀ ≤ J₀`, for every
`t ≥ 1` the policy cost `J_{μ_t}` is sandwiched between `J*` and `J_t`, the iterates `J_t`
decrease monotonically, and `J_{t+1} ≤ T^t J_1`. -/
theorem miniBatchMPI_monotone_and_sandwiched {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) (t : ℕ) (ht : 1 ≤ t) :
    optCost P admissible hU g hα₀ hα₁ ≤
      policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1 ∧
    policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1 ≤
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2 ∧
    (miniBatchMPI P admissible hU g α m K μ₀ J₀ (t + 1)).2 ≤
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2 ∧
    (miniBatchMPI P admissible hU g α m K μ₀ J₀ (t + 1)).2 ≤
      (bellmanOp P admissible hU g α)^[t]
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ 1).2 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hinv :
      policyBellmanOp P g α
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 ≤
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 :=
    miniBatchMPI_superharmonic_invariant P admissible hU g hα₀ m K hK μ₀ J₀ h₀ (s + 1)
  have h1 :
      optCost P admissible hU g hα₀ hα₁ ≤
        policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1 :=
    optCost_le_policyCost P admissible hU g hα₀ hα₁ _
  have h2 :
      policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1 ≤
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 :=
    policyCost_le_of_policyBellmanOp_le P g hα₀ hα₁ _ hinv
  have h3 :
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 2)).2 ≤
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 := by
    have hstep := iterate_policyMiniBatchOp_le_of_pos P g hα₀ hK
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).1 m hinv
    rw [miniBatchMPI_succ, snd_miniBatchMPIStep]
    exact hstep.1.trans hinv
  have h4 : ∀ r : ℕ,
      (miniBatchMPI P admissible hU g α m K μ₀ J₀ (r + 2)).2 ≤
        (bellmanOp P admissible hU g α)^[r + 1]
          (miniBatchMPI P admissible hU g α m K μ₀ J₀ 1).2 := by
    intro r
    induction r with
    | zero =>
      rw [Function.iterate_one]
      exact miniBatchMPI_succ_le_bellmanOp P admissible hU g hα₀ m K hK μ₀ J₀ h₀ 0
    | succ r ihr =>
      rw [Function.iterate_succ_apply']
      exact (miniBatchMPI_succ_le_bellmanOp P admissible hU g hα₀ m K hK μ₀ J₀ h₀ (r + 1)).trans
        (bellmanOp_mono P admissible hU g hα₀ ihr)
  exact ⟨h1, h2, h3, h4 s⟩

/-- Asymptotic convergence of `MB-MPI` value estimates to the optimal cost `optCost`. -/
theorem tendsto_miniBatchMPI_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) :
    Tendsto (fun t ↦ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).2) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁)) := by
  rw [tendsto_pi_nhds]
  intro i
  rw [← tendsto_add_atTop_iff_nat 2]
  have hVI :
      Tendsto
        (fun s ↦ (bellmanOp P admissible hU g α)^[s + 1]
          (miniBatchMPI P admissible hU g α m K μ₀ J₀ 1).2 i)
        atTop (𝓝 (optCost P admissible hU g hα₀ hα₁ i)) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_iterate_bellmanOp_optCost_apply P admissible hU g hα₀ hα₁
        (miniBatchMPI P admissible hU g α m K μ₀ J₀ 1).2 i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hVI ?_ ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hs := miniBatchMPI_monotone_and_sandwiched P admissible hU g hα₀ hα₁ m K hK
      μ₀ J₀ h₀ (s + 2) (by omega)
    exact (hs.1.trans hs.2.1) i
  · refine Eventually.of_forall fun s ↦ ?_
    have hs := miniBatchMPI_monotone_and_sandwiched P admissible hU g hα₀ hα₁ m K hK
      μ₀ J₀ h₀ (s + 1) (by omega)
    exact hs.2.2.2 i

/-- Asymptotic convergence of the policy costs `policyCost ... (miniBatchMPI ... t).1` along
`MB-MPI` to the optimal cost `optCost`. -/
theorem tendsto_miniBatchMPI_policyCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) :
    Tendsto
      (fun t ↦ policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1)
      atTop (𝓝 (optCost P admissible hU g hα₀ hα₁)) := by
  have hJ := tendsto_miniBatchMPI_optCost P admissible hU g hα₀ hα₁ m K hK μ₀ J₀ h₀
  rw [tendsto_pi_nhds] at hJ ⊢
  intro i
  rw [← tendsto_add_atTop_iff_nat 1]
  have hJi :
      Tendsto (fun s ↦ (miniBatchMPI P admissible hU g α m K μ₀ J₀ (s + 1)).2 i)
        atTop (𝓝 (optCost P admissible hU g hα₀ hα₁ i)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hJ i)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hJi ?_ ?_
  · refine Eventually.of_forall fun s ↦ ?_
    have hs := miniBatchMPI_monotone_and_sandwiched P admissible hU g hα₀ hα₁ m K hK
      μ₀ J₀ h₀ (s + 1) (by omega)
    exact hs.1 i
  · refine Eventually.of_forall fun s ↦ ?_
    have hs := miniBatchMPI_monotone_and_sandwiched P admissible hU g hα₀ hα₁ m K hK
      μ₀ J₀ h₀ (s + 1) (by omega)
    exact hs.2.1 i

private lemma eventually_eq_of_tendsto_fintype {α β : Type*} [Finite α] [MetricSpace β]
    (f : α → β) (s : ℕ → α) (y : β) (h : Tendsto (fun t ↦ f (s t)) atTop (𝓝 y)) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀, f (s t) = y := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let S : Finset α := Finset.univ.filter (fun a ↦ f a ≠ y)
  by_cases hS : S.Nonempty
  · let ε : ℝ := S.inf' hS (fun a ↦ dist (f a) y)
    have hε : 0 < ε := by
      rw [Finset.lt_inf'_iff]
      intro a ha
      exact dist_pos.mpr (Finset.mem_filter.mp ha).2
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp h ε hε
    refine ⟨T₀, fun t ht ↦ ?_⟩
    by_contra hne
    have hmem : s t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : ε ≤ dist (f (s t)) y := Finset.inf'_le _ hmem
    linarith [hT₀ t ht]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨0, fun t _ ↦ ?_⟩
    by_contra hne
    have hmem : s t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hS] at hmem
    exact Finset.notMem_empty _ hmem

/-- Finite-step optimality attainment for `MB-MPI`: under `0 ≤ α < 1`, `1 ≤ K`, and
`policyBellmanOp P g α μ₀ J₀ ≤ J₀`, there exists `T₀ : ℕ` such that for all `t ≥ T₀`, the policy
produced by `MB-MPI` at iteration `t` achieves the exact optimal cost `optCost`. -/
theorem exists_optimal_miniBatchMPI {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (m K : ℕ) (hK : 1 ≤ K)
    (μ₀ : AdmissiblePolicy n admissible) (J₀ : Fin n → ℝ)
    (h₀ : policyBellmanOp P g α μ₀ J₀ ≤ J₀) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      policyCost P g hα₀ hα₁ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1 =
        optCost P admissible hU g hα₀ hα₁ :=
  eventually_eq_of_tendsto_fintype
    (fun μ : AdmissiblePolicy n admissible ↦ policyCost P g hα₀ hα₁ μ)
    (fun t ↦ (miniBatchMPI P admissible hU g α m K μ₀ J₀ t).1)
    (optCost P admissible hU g hα₀ hα₁)
    (tendsto_miniBatchMPI_policyCost P admissible hU g hα₀ hα₁ m K hK μ₀ J₀ h₀)

end ModifiedPolicyIterationConvergence

/-! ### Four-State Stochastic Grid-World MDP Witness -/

section GridWorldWitness

/-- Admissible action sets for a 4-state stochastic FrozenLake-style grid-world MDP with
3 actions (`0`: move right/escape, `1`: move down/left, `2`: stay): state `0` (start) admits
`{0, 1, 2}`, state `1` (safe ice) admits `{0, 1}`, state `2` (hazard) admits `{0, 2}`, and
state `3` (absorbing goal) admits `{2}`. -/
def gridWorldAdmissible : Fin 4 → Finset (Fin 3)
  | 0 => {0, 1, 2}
  | 1 => {0, 1}
  | 2 => {0, 2}
  | 3 => {2}

/-- Every state in the 4-state grid-world MDP has a nonempty admissible action set. -/
lemma gridWorld_hU : ∀ i : Fin 4, (gridWorldAdmissible i).Nonempty
  | 0 => ⟨0, by simp [gridWorldAdmissible]⟩
  | 1 => ⟨0, by simp [gridWorldAdmissible]⟩
  | 2 => ⟨0, by simp [gridWorldAdmissible]⟩
  | 3 => ⟨2, by simp [gridWorldAdmissible]⟩

private def gridWorldRawP : Fin 4 → Fin 3 → Fin 4 → ℝ
  | 0, 0, 0 => 3 / 20
  | 0, 0, 1 => 7 / 10
  | 0, 0, 2 => 3 / 20
  | 0, 0, 3 => 0
  | 0, 1, 0 => 3 / 20
  | 0, 1, 1 => 3 / 20
  | 0, 1, 2 => 7 / 10
  | 0, 1, 3 => 0
  | 0, 2, 0 => 7 / 10
  | 0, 2, 1 => 3 / 20
  | 0, 2, 2 => 3 / 20
  | 0, 2, 3 => 0
  | 1, 0, 0 => 3 / 20
  | 1, 0, 1 => 3 / 20
  | 1, 0, 2 => 0
  | 1, 0, 3 => 7 / 10
  | 1, 1, 0 => 7 / 10
  | 1, 1, 1 => 3 / 20
  | 1, 1, 2 => 0
  | 1, 1, 3 => 3 / 20
  | 1, 2, 0 => 3 / 20
  | 1, 2, 1 => 7 / 10
  | 1, 2, 2 => 0
  | 1, 2, 3 => 3 / 20
  | 2, 0, 0 => 3 / 20
  | 2, 0, 1 => 0
  | 2, 0, 2 => 7 / 10
  | 2, 0, 3 => 3 / 20
  | 2, 1, 0 => 0
  | 2, 1, 1 => 0
  | 2, 1, 2 => 1
  | 2, 1, 3 => 0
  | 2, 2, 0 => 0
  | 2, 2, 1 => 0
  | 2, 2, 2 => 1
  | 2, 2, 3 => 0
  | 3, _, 0 => 0
  | 3, _, 1 => 0
  | 3, _, 2 => 0
  | 3, _, 3 => 1

private lemma gridWorldRawP_nonneg : ∀ i u j, 0 ≤ gridWorldRawP i u j := by
  intro i u j
  fin_cases i <;> fin_cases u <;> fin_cases j <;> norm_num [gridWorldRawP]

private lemma gridWorldRawP_sum_one : ∀ i u, ∑ j : Fin 4, gridWorldRawP i u j = 1 := by
  intro i u
  fin_cases i <;> fin_cases u <;> simp [Fin.sum_univ_four, gridWorldRawP] <;> norm_num

/-- Stochastic transition probability kernel `Fin 4 → Fin 3 → PMF (Fin 4)` for the 4-state
FrozenLake-style grid-world MDP with slip transitions `7/10`, `3/20`, `3/20` and absorbing goal
state `3`. -/
def gridWorldP : Fin 4 → Fin 3 → PMF (Fin 4) :=
  mkTransitionPMF gridWorldRawP gridWorldRawP_nonneg gridWorldRawP_sum_one

@[simp, grind =]
private lemma toReal_gridWorldP_apply (i : Fin 4) (u : Fin 3) (j : Fin 4) :
    (gridWorldP i u j).toReal = gridWorldRawP i u j :=
  toReal_mkTransitionPMF_apply gridWorldRawP gridWorldRawP_nonneg gridWorldRawP_sum_one i u j

/-- Stage-cost function `Fin 4 → Fin 3 → ℝ` for the 4-state grid-world MDP: normal states `0`
and `1` incur cost `1`, hazard state `2` incurs cost `10`, and absorbing goal state `3` incurs
cost `0`. -/
def gridWorldG : Fin 4 → Fin 3 → ℝ
  | 0, _ => 1
  | 1, _ => 1
  | 2, _ => 10
  | 3, _ => 0

/-- Lower bound `0 ≤ 95 / 100` on the grid-world discount factor. -/
lemma gridWorld_hα₀ : (0 : ℝ) ≤ 95 / 100 := by norm_num

/-- Upper bound `95 / 100 < 1` on the grid-world discount factor. -/
lemma gridWorld_hα₁ : (95 / 100 : ℝ) < 1 := by norm_num

/-- Optimal stationary policy for the 4-state grid-world MDP, selecting action `0` (move toward
the goal) on states `0, 1, 2` and action `2` (stay) at the absorbing goal state `3`. -/
def gridWorldOptPolicy : AdmissiblePolicy 4 gridWorldAdmissible :=
  AdmissiblePolicy.mkOfMem
    (fun i ↦ match i with
      | 0 => 0
      | 1 => 0
      | 2 => 0
      | 3 => 2)
    (fun i ↦ by fin_cases i <;> simp [gridWorldAdmissible])

/-- Suboptimal hazard-seeking stationary policy for the 4-state grid-world MDP, moving toward
hazard state `2` from `0`, retreating toward `0` from `1`, and remaining in `2` and `3`. -/
def gridWorldHazardPolicy : AdmissiblePolicy 4 gridWorldAdmissible :=
  AdmissiblePolicy.mkOfMem
    (fun i ↦ match i with
      | 0 => 1
      | 1 => 1
      | 2 => 2
      | 3 => 2)
    (fun i ↦ by fin_cases i <;> simp [gridWorldAdmissible])

private def gridWorldOptCostVec : Fin 4 → ℝ
  | 0 => 15835200 / 1802693
  | 1 => 33136400 / 12618851
  | 2 => 60547600 / 1802693
  | 3 => 0

private def gridWorldHazardCostVec : Fin 4 → ℝ
  | 0 => 18407600 / 102487
  | 1 => 2056400 / 14641
  | 2 => 200
  | 3 => 0

private lemma policyCost_gridWorldOptPolicy :
    policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁ gridWorldOptPolicy =
      gridWorldOptCostVec := by
  symm
  refine eq_policyCost_of_policyBellmanOp_eq gridWorldP gridWorldG
    gridWorld_hα₀ gridWorld_hα₁ gridWorldOptPolicy ?_
  ext i
  rw [policyBellmanOp_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_four, gridWorldOptPolicy, gridWorldG, gridWorldRawP,
      gridWorldOptCostVec] <;>
    norm_num

private lemma policyCost_gridWorldHazardPolicy :
    policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁ gridWorldHazardPolicy =
      gridWorldHazardCostVec := by
  symm
  refine eq_policyCost_of_policyBellmanOp_eq gridWorldP gridWorldG
    gridWorld_hα₀ gridWorld_hα₁ gridWorldHazardPolicy ?_
  ext i
  rw [policyBellmanOp_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_four, gridWorldHazardPolicy, gridWorldG, gridWorldRawP,
      gridWorldHazardCostVec] <;>
    norm_num

/-- Nonnegativity and subharmonicity of the zero cost vector on the 4-state stochastic grid-world
MDP: `0 ≤ T 0 ≤ J*` componentwise across all states. -/
theorem gridWorld_subharmonic_zero :
    ∀ i : Fin 4,
      (0 : Fin 4 → ℝ) i ≤
        bellmanOp gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG (95 / 100) 0 i ∧
      bellmanOp gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG (95 / 100) 0 i ≤
        optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          gridWorld_hα₀ gridWorld_hα₁ i := by
  have h0_le_T0 :
      (0 : Fin 4 → ℝ) ≤
        bellmanOp gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG (95 / 100) 0 := by
    intro i
    rw [Pi.zero_apply, bellmanOp_apply]
    refine Finset.le_inf' (gridWorld_hU i) _ fun u _ ↦ ?_
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
    fin_cases i <;> norm_num [gridWorldG]
  have hiter : ∀ k : ℕ,
      (0 : Fin 4 → ℝ) ≤
        (bellmanOp gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG (95 / 100))^[k] 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact h0_le_T0.trans
        (bellmanOp_mono gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG gridWorld_hα₀ ih)
  have h0_le_opt :
      (0 : Fin 4 → ℝ) ≤
        optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          gridWorld_hα₀ gridWorld_hα₁ := fun i ↦
    ge_of_tendsto'
      (tendsto_iterate_bellmanOp_optCost_apply gridWorldP gridWorldAdmissible gridWorld_hU
        gridWorldG gridWorld_hα₀ gridWorld_hα₁ 0 i)
      fun k ↦ hiter k i
  have hT0_le_opt :
      bellmanOp gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG (95 / 100) 0 ≤
        optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          gridWorld_hα₀ gridWorld_hα₁ :=
    (bellmanOp_mono gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
      gridWorld_hα₀ h0_le_opt).trans_eq
      (bellmanOp_optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
        gridWorld_hα₀ gridWorld_hα₁)
  exact fun i ↦ ⟨h0_le_T0 i, hT0_le_opt i⟩

/-- Strict policy separation witness on the 4-state stochastic grid-world MDP: there exist two
stationary admissible policies `μ₁, μ₂` with `policyCost μ₁ < policyCost μ₂`. -/
theorem gridWorld_strictly_suboptimal_policy :
    ∃ μ₁ μ₂ : AdmissiblePolicy 4 gridWorldAdmissible,
      policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁ μ₁ <
        policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁ μ₂ := by
  refine ⟨gridWorldOptPolicy, gridWorldHazardPolicy, ?_⟩
  rw [policyCost_gridWorldOptPolicy, policyCost_gridWorldHazardPolicy, Pi.lt_def]
  refine ⟨fun i ↦ ?_, 0, ?_⟩
  · fin_cases i <;> norm_num [gridWorldOptCostVec, gridWorldHazardCostVec]
  · norm_num [gridWorldOptCostVec, gridWorldHazardCostVec]

private lemma gridWorldHazardPolicy_superharmonic :
    policyBellmanOp gridWorldP gridWorldG (95 / 100) gridWorldHazardPolicy
      (Function.const (Fin 4) 200) ≤ Function.const (Fin 4) 200 := by
  intro i
  rw [policyBellmanOp_apply]
  simp only [Function.const_apply]
  have hsum :
      ∑ j : Fin 4,
        (gridWorldP i (gridWorldHazardPolicy.act i) j).toReal * (200 : ℝ) = 200 := by
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  rw [hsum]
  have hg : gridWorldG i (gridWorldHazardPolicy.act i) ≤ 10 := by
    fin_cases i <;> norm_num [gridWorldG]
  linarith

/-- Concrete instantiation of `MB-MPI` convergence (`tendsto_miniBatchMPI_optCost`) on the
4-state stochastic grid-world MDP with batch size `m = 2`, inner evaluation iterations `K = 3`,
initial policy `gridWorldHazardPolicy`, and superharmonic constant initial cost vector
`Function.const (Fin 4) 200`. -/
theorem gridWorld_miniBatchMPI_converges :
    Tendsto
      (fun t ↦ (miniBatchMPI gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
        (95 / 100) 2 3 gridWorldHazardPolicy (Function.const (Fin 4) 200) t).2)
      atTop
      (𝓝 (optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
        gridWorld_hα₀ gridWorld_hα₁)) :=
  tendsto_miniBatchMPI_optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
    gridWorld_hα₀ gridWorld_hα₁ 2 3 (by norm_num)
    gridWorldHazardPolicy (Function.const (Fin 4) 200) gridWorldHazardPolicy_superharmonic

/-- Concrete instantiation of `MB-MPI` policy-cost convergence on the 4-state stochastic
grid-world MDP with batch size `m = 2` and inner evaluation iterations `K = 3`. -/
theorem gridWorld_miniBatchMPI_policyCost_converges :
    Tendsto
      (fun t ↦ policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁
        (miniBatchMPI gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          (95 / 100) 2 3 gridWorldHazardPolicy (Function.const (Fin 4) 200) t).1)
      atTop
      (𝓝 (optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
        gridWorld_hα₀ gridWorld_hα₁)) :=
  tendsto_miniBatchMPI_policyCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
    gridWorld_hα₀ gridWorld_hα₁ 2 3 (by norm_num)
    gridWorldHazardPolicy (Function.const (Fin 4) 200) gridWorldHazardPolicy_superharmonic

/-- Finite-step attainment of an optimal policy by `MB-MPI` on the 4-state stochastic
grid-world MDP with batch size `m = 2` and inner evaluation iterations `K = 3`. -/
theorem gridWorld_exists_optimal_miniBatchMPI :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      policyCost gridWorldP gridWorldG gridWorld_hα₀ gridWorld_hα₁
        (miniBatchMPI gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          (95 / 100) 2 3 gridWorldHazardPolicy (Function.const (Fin 4) 200) t).1 =
        optCost gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
          gridWorld_hα₀ gridWorld_hα₁ :=
  exists_optimal_miniBatchMPI gridWorldP gridWorldAdmissible gridWorld_hU gridWorldG
    gridWorld_hα₀ gridWorld_hα₁ 2 3 (by norm_num)
    gridWorldHazardPolicy (Function.const (Fin 4) 200) gridWorldHazardPolicy_superharmonic

end GridWorldWitness

end Papers.arxiv_2110_02901

end
end
