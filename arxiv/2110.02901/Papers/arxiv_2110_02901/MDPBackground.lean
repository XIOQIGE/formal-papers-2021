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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Discounted Markov Decision Processes: Bellman and Gauss-Seidel Operators

Formalization of the discounted infinite-horizon Markov decision process (MDP) background from
Section 2 of Gargiani, Martinelli, Ruts Martinez, and Lygeros, "Parallel and Flexible Dynamic
Programming via the Randomized Mini-Batch Operator" (`arXiv:2110.02901`).

## Main declarations

- `Papers.arxiv_2110_02901.mkTransitionPMF`: constructs a transition probability kernel
  `Fin n → U → PMF (Fin n)` from raw stochastic probabilities `p : Fin n → U → Fin n → ℝ`.
- `Papers.arxiv_2110_02901.AdmissiblePolicy`: stationary admissible control policies
  $\mu : \mathcal{S} \to \mathcal{U}$ with $\mu(i) \in \mathcal{U}(i)$ for all $i \in \mathcal{S}$.
- `Papers.arxiv_2110_02901.policyBellmanOp`, `Papers.arxiv_2110_02901.bellmanOp`: the
  policy Bellman operator $T_\mu$ and optimal Bellman operator $T$, together with bridge identities
  `policyBellmanOp_eq_neg_horizon` and `bellmanOp_eq_neg_horizon` to
  `ProbabilityTheory.policyBellmanOp` and `ProbabilityTheory.optBellmanOp`.
- `Papers.arxiv_2110_02901.policyCost`, `Papers.arxiv_2110_02901.optCost`: unique Banach
  fixed-point discounted cost functions $J_\mu$ and $J^*$ for $0 \le \alpha < 1$, monotonicity,
  constant-shift equivariance, supremum-norm $\alpha$-contractions, and Picard-Banach
  value-iteration convergence.
- `Papers.arxiv_2110_02901.stateMarginal`, `Papers.arxiv_2110_02901.finiteHorizonCost`,
  `Papers.arxiv_2110_02901.tendsto_finiteHorizonCost_policyCost`: finite-horizon Markov chain
  expected discounted cost and its infinite-horizon convergence to $J_\mu(i_0)$.
- `Papers.arxiv_2110_02901.optCost_le_policyCost`,
  `Papers.arxiv_2110_02901.exists_policyCost_eq_optCost`,
  `Papers.arxiv_2110_02901.optCost_eq_inf'_policyCost`,
  `Papers.arxiv_2110_02901.greedyPolicy`,
  `Papers.arxiv_2110_02901.isGreedyPolicy_greedyPolicy`: optimality of $J^*$ over stationary
  admissible policies and existence of greedy optimal policies.
- `Papers.arxiv_2110_02901.gaussSeidelSet`, `Papers.arxiv_2110_02901.gaussSeidelOp`,
  `Papers.arxiv_2110_02901.policyGaussSeidelOp`: the Gauss-Seidel updated-state set
  $\mathcal{M}_F(i)$ and sequential Gauss-Seidel operators $F$ and $F_\mu$.

## Source correspondence

Corresponds to Section 2 of `mini_batch_operator.tex`:
- Problem Framework: `AdmissiblePolicy`, `stateMarginal`, `finiteHorizonCost`,
  `finiteHorizonCost_eq_iterate_policyBellmanOp`, `tendsto_finiteHorizonCost_policyCost`,
  `optCost_le_policyCost`, `exists_policyCost_eq_optCost`, `optCost_eq_inf'_policyCost`,
  `policyBellmanOp_policyCost`, `bellmanOp_optCost`.
- The Bellman Operators: `policyBellmanOp`, `bellmanOp`, `contractingWith_policyBellmanOp`,
  `contractingWith_bellmanOp`, `tendsto_iterate_policyBellmanOp_policyCost`,
  `tendsto_iterate_bellmanOp_optCost`.
- The Main DP Methods: `IsGreedyPolicy`, `greedyPolicy`, `isGreedyPolicy_greedyPolicy`.
- The Gauss-Seidel Operators: `gaussSeidelSet`, `gaussSeidelOp`, `policyGaussSeidelOp`,
  `eq_gaussSeidelOp_of_forall`, `eq_policyGaussSeidelOp_of_forall`,
  `contractingWith_gaussSeidelOp`, `contractingWith_policyGaussSeidelOp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter

namespace Papers.arxiv_2110_02901

/-! ### Transition Kernels and Stationary Admissible Policies -/

section TransitionAndPolicy

/-- Construct a transition probability kernel `Fin n → U → PMF (Fin n)` from raw real
transition probabilities `p i u j` that are nonnegative and sum to `1` over `j : Fin n`. -/
def mkTransitionPMF {n : ℕ} {U : Type*} (p : Fin n → U → Fin n → ℝ)
    (hp_nonneg : ∀ i u j, 0 ≤ p i u j) (hp_sum : ∀ i u, ∑ j : Fin n, p i u j = 1) :
    Fin n → U → PMF (Fin n) :=
  fun i u ↦ PMF.ofFintype (fun j ↦ ENNReal.ofReal (p i u j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp_nonneg i u j), hp_sum i u, ENNReal.ofReal_one]

/-- Definitional unfolding of `mkTransitionPMF`. -/
lemma mkTransitionPMF_def {n : ℕ} {U : Type*} (p : Fin n → U → Fin n → ℝ)
    (hp_nonneg : ∀ i u j, 0 ≤ p i u j) (hp_sum : ∀ i u, ∑ j : Fin n, p i u j = 1) :
    mkTransitionPMF p hp_nonneg hp_sum =
      fun i u ↦ PMF.ofFintype (fun j ↦ ENNReal.ofReal (p i u j))
        (by rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hp_nonneg i u j),
          hp_sum i u, ENNReal.ofReal_one]) := (rfl)

/-- Real-valued entry evaluation of a transition kernel constructed via `mkTransitionPMF`. -/
@[simp, grind =]
lemma toReal_mkTransitionPMF_apply {n : ℕ} {U : Type*} (p : Fin n → U → Fin n → ℝ)
    (hp_nonneg : ∀ i u j, 0 ≤ p i u j) (hp_sum : ∀ i u, ∑ j : Fin n, p i u j = 1)
    (i : Fin n) (u : U) (j : Fin n) :
    (mkTransitionPMF p hp_nonneg hp_sum i u j).toReal = p i u j := by
  rw [mkTransitionPMF_def]
  simp [ENNReal.toReal_ofReal (hp_nonneg i u j)]

/-- Stationary admissible control policy $\mu : \mathcal{S} \to \mathcal{U}$ satisfying
$\mu(i) \in \mathcal{U}(i)$ for every state $i \in \mathcal{S}$. -/
@[expose] def AdmissiblePolicy (n : ℕ) {U : Type*} (admissible : Fin n → Finset U) : Type _ :=
  ∀ i : Fin n, admissible i

/-- Underlying control action $\mu(i) \in \mathcal{U}$ selected by policy $\mu$ at state $i$. -/
@[expose] def AdmissiblePolicy.act {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (μ : AdmissiblePolicy n admissible) (i : Fin n) : U :=
  (μ i).1

/-- Definitional unfolding of `AdmissiblePolicy.act`. -/
lemma AdmissiblePolicy.act_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (μ : AdmissiblePolicy n admissible) (i : Fin n) : μ.act i = (μ i).1 := (rfl)

/-- Coercion of `μ i : admissible i` to `U` agrees with `μ.act i`. -/
lemma AdmissiblePolicy.coe_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (μ : AdmissiblePolicy n admissible) (i : Fin n) : (μ i : U) = μ.act i := (rfl)

/-- Admissibility membership $\mu(i) \in \mathcal{U}(i)$ for every state $i$. -/
lemma AdmissiblePolicy.mem {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (μ : AdmissiblePolicy n admissible) (i : Fin n) : μ.act i ∈ admissible i :=
  (μ i).2

/-- Extensionality for stationary admissible policies. -/
@[ext]
theorem AdmissiblePolicy.ext {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    {μ ν : AdmissiblePolicy n admissible} (h : ∀ i : Fin n, μ.act i = ν.act i) : μ = ν :=
  funext fun i ↦ Subtype.ext (h i)

/-- Construct a stationary admissible policy from a map `f : Fin n → U` and a pointwise
admissibility proof `∀ i, f i ∈ admissible i`. -/
@[expose] def AdmissiblePolicy.mkOfMem {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (f : Fin n → U) (hf : ∀ i : Fin n, f i ∈ admissible i) : AdmissiblePolicy n admissible :=
  fun i ↦ ⟨f i, hf i⟩

/-- Evaluation of `AdmissiblePolicy.mkOfMem` at state `i`. -/
@[simp, grind =]
lemma AdmissiblePolicy.act_mkOfMem {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (f : Fin n → U) (hf : ∀ i : Fin n, f i ∈ admissible i) (i : Fin n) :
    (AdmissiblePolicy.mkOfMem f hf).act i = f i := (rfl)

/-- Fintype instance on the space of stationary admissible policies. -/
instance instFintypeAdmissiblePolicy (n : ℕ) {U : Type*} (admissible : Fin n → Finset U) :
    Fintype (AdmissiblePolicy n admissible) :=
  Pi.instFintype

/-- Nonemptiness of the stationary admissible policy space whenever every $\mathcal{U}(i)$ is
nonempty. -/
lemma nonempty_admissiblePolicy {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (hU : ∀ i : Fin n, (admissible i).Nonempty) :
    Nonempty (AdmissiblePolicy n admissible) :=
  ⟨AdmissiblePolicy.mkOfMem (fun i ↦ (hU i).choose) (fun i ↦ (hU i).choose_spec)⟩

end TransitionAndPolicy

/-! ### Bellman Operators and Bridge to Discounted Reward Theory -/

section BellmanOperators

/-- Policy Bellman operator $(T_\mu J)(i) = g(i, \mu(i)) + \alpha \sum_j p_{ij}(\mu(i)) J(j)$. -/
def policyBellmanOp {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ g i (μ.act i) + α * ∑ j : Fin n, (P i (μ.act i) j).toReal * J j

/-- Definitional unfolding of `policyBellmanOp`. -/
lemma policyBellmanOp_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyBellmanOp P g α μ J =
      fun i ↦ g i (μ.act i) + α * ∑ j : Fin n, (P i (μ.act i) j).toReal * J j := (rfl)

/-- Pointwise evaluation of `policyBellmanOp` at state `i`. -/
@[simp, grind =]
lemma policyBellmanOp_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) (i : Fin n) :
    policyBellmanOp P g α μ J i =
      g i (μ.act i) + α * ∑ j : Fin n, (P i (μ.act i) j).toReal * J j := (rfl)

/-- Optimal Bellman operator
$(TJ)(i) = \min_{u \in \mathcal{U}(i)} [g(i, u) + \alpha \sum_j p_{ij}(u) J(j)]$. -/
def bellmanOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ (admissible i).inf' (hU i) fun u ↦
    g i u + α * ∑ j : Fin n, (P i u j).toReal * J j

/-- Definitional unfolding of `bellmanOp`. -/
lemma bellmanOp_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    bellmanOp P admissible hU g α J =
      fun i ↦ (admissible i).inf' (hU i) fun u ↦
        g i u + α * ∑ j : Fin n, (P i u j).toReal * J j := (rfl)

/-- Pointwise evaluation of `bellmanOp` at state `i`. -/
@[simp, grind =]
lemma bellmanOp_apply {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) (i : Fin n) :
    bellmanOp P admissible hU g α J i =
      (admissible i).inf' (hU i) fun u ↦
        g i u + α * ∑ j : Fin n, (P i u j).toReal * J j := (rfl)

/-- Bridge identity connecting `policyBellmanOp` for discounted cost `g` to
`ProbabilityTheory.policyBellmanOp` with action space `AdmissiblePolicy n admissible` and reward
`-g`. -/
theorem policyBellmanOp_eq_neg_horizon {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyBellmanOp P g α μ J =
      -ProbabilityTheory.policyBellmanOp
        (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
        (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
        α (fun _ ↦ μ) (-J) := by
  ext i
  rw [Pi.neg_apply, ProbabilityTheory.policyBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def, policyBellmanOp_apply]
  simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Bridge identity connecting `bellmanOp` for discounted cost `g` to
`ProbabilityTheory.optBellmanOp` with action space `AdmissiblePolicy n admissible` and reward
`-g`. -/
theorem bellmanOp_eq_neg_horizon {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    bellmanOp P admissible hU g α J =
      -@ProbabilityTheory.optBellmanOp (Fin n) (AdmissiblePolicy n admissible)
        _ _ (nonempty_admissiblePolicy hU)
        (fun i ν ↦ P i (ν.act i)) (-fun i ν ↦ g i (ν.act i)) α (-J) := by
  classical
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  ext i
  rw [Pi.neg_apply, ProbabilityTheory.optBellmanOp_apply, bellmanOp_apply]
  have hval : ∀ ν : AdmissiblePolicy n admissible,
      ProbabilityTheory.bellmanActionVal (fun i ν ↦ P i (ν.act i))
        (-fun i ν ↦ g i (ν.act i)) α (-J) i ν =
        -(g i (ν.act i) + α * ∑ j : Fin n, (P i (ν.act i) j).toReal * J j) := fun ν ↦ by
    rw [ProbabilityTheory.bellmanActionVal_def]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  simp_rw [hval]
  apply le_antisymm
  · rw [le_neg]
    refine Finset.sup'_le Finset.univ_nonempty _ fun ν _ ↦ neg_le_neg ?_
    exact Finset.inf'_le _ (ν.mem i)
  · refine Finset.le_inf' (hU i) _ fun u hu ↦ ?_
    rw [neg_le]
    let ν : AdmissiblePolicy n admissible := AdmissiblePolicy.mkOfMem
      (fun k ↦ if k = i then u else (hU k).choose)
      (fun k ↦ by
        split_ifs with h
        · subst h; exact hu
        · exact (hU k).choose_spec)
    have hact : ν.act i = u := by simp [ν]
    rw [← hact]
    exact Finset.le_sup'
      (fun μ : AdmissiblePolicy n admissible ↦
        -(g i (μ.act i) + α * ∑ j : Fin n, (P i (μ.act i) j).toReal * J j))
      (Finset.mem_univ ν)

end BellmanOperators

/-! ### Monotonicity, Shift-Equivariance, Contractions, and Fixed-Point Costs -/

section BellmanContractions

private lemma contractingWith_of_norm_sub_le {n : ℕ} {T : (Fin n → ℝ) → (Fin n → ℝ)} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hnorm : ∀ J J' : Fin n → ℝ, ‖T J - T J'‖ ≤ α * ‖J - J'‖) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) T := by
  refine ⟨Subtype.mk_lt_mk.mpr hα₁, LipschitzWith.of_dist_le_mul fun J J' ↦ ?_⟩
  change dist (T J) (T J') ≤ α * dist J J'
  simpa only [dist_eq_norm] using hnorm J J'

/-- Monotonicity of `policyBellmanOp` for `0 ≤ α`. -/
theorem policyBellmanOp_mono {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) :
    Monotone (policyBellmanOp P g α μ) := by
  intro J₁ J₂ hJ
  rw [policyBellmanOp_eq_neg_horizon, policyBellmanOp_eq_neg_horizon]
  exact neg_le_neg (ProbabilityTheory.policyBellmanOp_mono
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ (fun _ ↦ μ) (neg_le_neg hJ))

/-- Monotonicity of `bellmanOp` for `0 ≤ α`. -/
theorem bellmanOp_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) :
    Monotone (bellmanOp P admissible hU g α) := by
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  intro J₁ J₂ hJ
  rw [bellmanOp_eq_neg_horizon, bellmanOp_eq_neg_horizon]
  exact neg_le_neg (ProbabilityTheory.optBellmanOp_mono
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ (neg_le_neg hJ))

/-- Constant-shift equivariance of `policyBellmanOp`:
$T_\mu(J + c\,\mathbf{1}) = T_\mu J + \alpha c\,\mathbf{1}$. -/
theorem policyBellmanOp_add_const {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) (c : ℝ) :
    policyBellmanOp P g α μ (J + Function.const (Fin n) c) =
      policyBellmanOp P g α μ J + Function.const (Fin n) (α * c) := by
  rw [policyBellmanOp_eq_neg_horizon, policyBellmanOp_eq_neg_horizon]
  have hneg : -(J + Function.const (Fin n) c) = -J + Function.const (Fin n) (-c) := by
    ext i; simp; ring
  rw [hneg, ProbabilityTheory.policyBellmanOp_add_const]
  ext i; simp; ring

/-- Constant-shift equivariance of `bellmanOp`:
$T(J + c\,\mathbf{1}) = T J + \alpha c\,\mathbf{1}$. -/
theorem bellmanOp_add_const {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) (c : ℝ) :
    bellmanOp P admissible hU g α (J + Function.const (Fin n) c) =
      bellmanOp P admissible hU g α J + Function.const (Fin n) (α * c) := by
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  rw [bellmanOp_eq_neg_horizon, bellmanOp_eq_neg_horizon]
  have hneg : -(J + Function.const (Fin n) c) = -J + Function.const (Fin n) (-c) := by
    ext i; simp; ring
  rw [hneg, ProbabilityTheory.optBellmanOp_add_const]
  ext i; simp; ring

/-- Supremum-norm Lipschitz bound $\|T_\mu J - T_\mu J'\|_\infty \le \alpha \|J - J'\|_\infty$. -/
theorem norm_policyBellmanOp_sub_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) (J J' : Fin n → ℝ) :
    ‖policyBellmanOp P g α μ J - policyBellmanOp P g α μ J'‖ ≤ α * ‖J - J'‖ := by
  rw [policyBellmanOp_eq_neg_horizon, policyBellmanOp_eq_neg_horizon, neg_sub_neg]
  simpa only [neg_sub_neg] using ProbabilityTheory.norm_policyBellmanOp_sub_le
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ (fun _ ↦ μ) (-J') (-J)

/-- Supremum-norm Lipschitz bound $\|T J - T J'\|_\infty \le \alpha \|J - J'\|_\infty$. -/
theorem norm_bellmanOp_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (J J' : Fin n → ℝ) :
    ‖bellmanOp P admissible hU g α J - bellmanOp P admissible hU g α J'‖ ≤ α * ‖J - J'‖ := by
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  rw [bellmanOp_eq_neg_horizon, bellmanOp_eq_neg_horizon, neg_sub_neg]
  simpa only [neg_sub_neg] using ProbabilityTheory.norm_optBellmanOp_sub_le
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ (-J') (-J)

/-- For `0 ≤ α < 1`, `policyBellmanOp P g α μ` is an $\alpha$-contraction on `Fin n → ℝ`. -/
theorem contractingWith_policyBellmanOp {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (policyBellmanOp P g α μ) :=
  contractingWith_of_norm_sub_le hα₀ hα₁ (norm_policyBellmanOp_sub_le P g hα₀ μ)

/-- For `0 < α < 1`, `policyBellmanOp P g α μ` is an $\alpha$-contraction on `Fin n → ℝ`. -/
lemma contractingWith_policyBellmanOp_of_pos {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    ContractingWith (⟨α, hα₀.le⟩ : ℝ≥0) (policyBellmanOp P g α μ) :=
  contractingWith_policyBellmanOp P g hα₀.le hα₁ μ

/-- For `0 ≤ α < 1`, `bellmanOp P admissible hU g α` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_bellmanOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (bellmanOp P admissible hU g α) :=
  contractingWith_of_norm_sub_le hα₀ hα₁ (norm_bellmanOp_sub_le P admissible hU g hα₀)

/-- For `0 < α < 1`, `bellmanOp P admissible hU g α` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
lemma contractingWith_bellmanOp_of_pos {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ContractingWith (⟨α, hα₀.le⟩ : ℝ≥0) (bellmanOp P admissible hU g α) :=
  contractingWith_bellmanOp P admissible hU g hα₀.le hα₁

/-- Infinite-horizon discounted cost function $J_\mu$ of stationary policy $\mu$, defined as the
unique Banach fixed point of `policyBellmanOp P g α μ` for `0 ≤ α < 1`. -/
def policyCost {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) : Fin n → ℝ :=
  (contractingWith_policyBellmanOp P g hα₀ hα₁ μ).fixedPoint (policyBellmanOp P g α μ)

/-- Definitional unfolding of `policyCost`. -/
lemma policyCost_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    policyCost P g hα₀ hα₁ μ =
      (contractingWith_policyBellmanOp P g hα₀ hα₁ μ).fixedPoint
        (policyBellmanOp P g α μ) := (rfl)

/-- Convenience alias for `policyCost` under strict positivity `0 < α`. -/
abbrev policyCostOfPos {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) : Fin n → ℝ :=
  policyCost P g hα₀.le hα₁ μ

/-- Infinite-horizon optimal discounted cost function $J^*$, defined as the unique Banach fixed
point of `bellmanOp P admissible hU g α` for `0 ≤ α < 1`. -/
def optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) : Fin n → ℝ :=
  (contractingWith_bellmanOp P admissible hU g hα₀ hα₁).fixedPoint
    (bellmanOp P admissible hU g α)

/-- Definitional unfolding of `optCost`. -/
lemma optCost_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    optCost P admissible hU g hα₀ hα₁ =
      (contractingWith_bellmanOp P admissible hU g hα₀ hα₁).fixedPoint
        (bellmanOp P admissible hU g α) := (rfl)

/-- Convenience alias for `optCost` under strict positivity `0 < α`. -/
abbrev optCostOfPos {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) : Fin n → ℝ :=
  optCost P admissible hU g hα₀.le hα₁

/-- Bellman equation $T_\mu J_\mu = J_\mu$ for `policyCost`. -/
@[simp, grind =]
theorem policyBellmanOp_policyCost {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    policyBellmanOp P g α μ (policyCost P g hα₀ hα₁ μ) = policyCost P g hα₀ hα₁ μ :=
  (contractingWith_policyBellmanOp P g hα₀ hα₁ μ).fixedPoint_isFixedPt

/-- Pointwise Bellman equation $(T_\mu J_\mu)(i) = J_\mu(i)$ for `policyCost`. -/
lemma policyBellmanOp_policyCost_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) (i : Fin n) :
    policyBellmanOp P g α μ (policyCost P g hα₀ hα₁ μ) i = policyCost P g hα₀ hα₁ μ i :=
  congr_fun (policyBellmanOp_policyCost P g hα₀ hα₁ μ) i

/-- Bellman equation $T_\mu J_\mu = J_\mu$ under `0 < α`. -/
lemma policyBellmanOp_policyCost_of_pos {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    policyBellmanOp P g α μ (policyCost P g hα₀.le hα₁ μ) = policyCost P g hα₀.le hα₁ μ :=
  policyBellmanOp_policyCost P g hα₀.le hα₁ μ

/-- Bellman optimality equation $T J^* = J^*$ for `optCost`. -/
@[simp, grind =]
theorem bellmanOp_optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    bellmanOp P admissible hU g α (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ :=
  (contractingWith_bellmanOp P admissible hU g hα₀ hα₁).fixedPoint_isFixedPt

/-- Pointwise Bellman optimality equation $(T J^*)(i) = J^*(i)$ for `optCost`. -/
lemma bellmanOp_optCost_apply {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i : Fin n) :
    bellmanOp P admissible hU g α (optCost P admissible hU g hα₀ hα₁) i =
      optCost P admissible hU g hα₀ hα₁ i :=
  congr_fun (bellmanOp_optCost P admissible hU g hα₀ hα₁) i

/-- Bellman optimality equation $T J^* = J^*$ under `0 < α`. -/
lemma bellmanOp_optCost_of_pos {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    bellmanOp P admissible hU g α (optCost P admissible hU g hα₀.le hα₁) =
      optCost P admissible hU g hα₀.le hα₁ :=
  bellmanOp_optCost P admissible hU g hα₀.le hα₁

/-- Uniqueness of `policyCost`: any fixed point of `policyBellmanOp P g α μ` equals
`policyCost P g hα₀ hα₁ μ`. -/
theorem eq_policyCost_of_policyBellmanOp_eq {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) {J : Fin n → ℝ} (hJ : policyBellmanOp P g α μ J = J) :
    J = policyCost P g hα₀ hα₁ μ :=
  (contractingWith_policyBellmanOp P g hα₀ hα₁ μ).fixedPoint_unique hJ

/-- Uniqueness of `optCost`: any fixed point of `bellmanOp P admissible hU g α` equals
`optCost P admissible hU g hα₀ hα₁`. -/
theorem eq_optCost_of_bellmanOp_eq {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {J : Fin n → ℝ}
    (hJ : bellmanOp P admissible hU g α J = J) :
    J = optCost P admissible hU g hα₀ hα₁ :=
  (contractingWith_bellmanOp P admissible hU g hα₀ hα₁).fixedPoint_unique hJ

/-- Bridge identity connecting `policyCost` to `-ProbabilityTheory.policyValue`. -/
lemma policyCost_eq_neg_policyValue {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    policyCost P g hα₀ hα₁ μ =
      -ProbabilityTheory.policyValue
        (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
        (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
        hα₀ hα₁ (fun _ ↦ μ) := by
  symm
  refine eq_policyCost_of_policyBellmanOp_eq P g hα₀ hα₁ μ ?_
  rw [policyBellmanOp_eq_neg_horizon, neg_neg, ProbabilityTheory.policyBellmanOp_policyValue]

/-- Bridge identity connecting `optCost` to `-ProbabilityTheory.optValue`. -/
lemma optCost_eq_neg_optValue {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    optCost P admissible hU g hα₀ hα₁ =
      -@ProbabilityTheory.optValue (Fin n) (AdmissiblePolicy n admissible)
        _ _ (nonempty_admissiblePolicy hU)
        (fun i ν ↦ P i (ν.act i)) (-fun i ν ↦ g i (ν.act i)) α hα₀ hα₁ := by
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  symm
  refine eq_optCost_of_bellmanOp_eq P admissible hU g hα₀ hα₁ ?_
  rw [bellmanOp_eq_neg_horizon, neg_neg, ProbabilityTheory.optBellmanOp_optValue]

/-- Picard-Banach value-iteration convergence $\lim_{k \to \infty} T_\mu^k J = J_\mu$. -/
theorem tendsto_iterate_policyBellmanOp_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (policyBellmanOp P g α μ)^[k] J) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ)) :=
  (contractingWith_policyBellmanOp P g hα₀ hα₁ μ).tendsto_iterate_fixedPoint J

/-- Pointwise Picard-Banach convergence $\lim_{k \to \infty} (T_\mu^k J)(i) = J_\mu(i)$. -/
theorem tendsto_iterate_policyBellmanOp_policyCost_apply {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    (J : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun k : ℕ ↦ (policyBellmanOp P g α μ)^[k] J i) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ i)) :=
  (continuous_apply i).tendsto _ |>.comp
    (tendsto_iterate_policyBellmanOp_policyCost P g hα₀ hα₁ μ J)

/-- Picard-Banach value-iteration convergence $\lim_{k \to \infty} T^k J = J^*$. -/
theorem tendsto_iterate_bellmanOp_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (bellmanOp P admissible hU g α)^[k] J) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁)) :=
  (contractingWith_bellmanOp P admissible hU g hα₀ hα₁).tendsto_iterate_fixedPoint J

/-- Pointwise Picard-Banach convergence $\lim_{k \to \infty} (T^k J)(i) = J^*(i)$. -/
theorem tendsto_iterate_bellmanOp_optCost_apply {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (J : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun k : ℕ ↦ (bellmanOp P admissible hU g α)^[k] J i) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁ i)) :=
  (continuous_apply i).tendsto _ |>.comp
    (tendsto_iterate_bellmanOp_optCost P admissible hU g hα₀ hα₁ J)

end BellmanContractions

/-! ### Trajectory Markov Chain and Finite-Horizon Expected Discounted Cost -/

section TrajectoryCost

/-- State distribution at step `t` of the Markov chain induced by policy `μ` starting at `i₀`. -/
def stateMarginal {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) :
    ℕ → PMF (Fin n)
  | 0 => PMF.pure i₀
  | t + 1 => (stateMarginal P μ i₀ t).bind fun i ↦ P i (μ.act i)

/-- Initial state distribution at `t = 0` is `PMF.pure i₀`. -/
@[simp, grind =]
lemma stateMarginal_zero {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) :
    stateMarginal P μ i₀ 0 = PMF.pure i₀ := (rfl)

/-- One-step Markov transition recursion for `stateMarginal`. -/
@[simp, grind =]
lemma stateMarginal_succ {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) (t : ℕ) :
    stateMarginal P μ i₀ (t + 1) = (stateMarginal P μ i₀ t).bind fun i ↦ P i (μ.act i) := (rfl)

/-- Chapman-Kolmogorov backward decomposition of `stateMarginal` at step `t + 1`. -/
lemma stateMarginal_succ_eq_bind {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) (t : ℕ) :
    stateMarginal P μ i₀ (t + 1) =
      (P i₀ (μ.act i₀)).bind fun i₁ ↦ stateMarginal P μ i₁ t := by
  induction t generalizing i₀ with
  | zero =>
    simp [PMF.pure_bind, PMF.bind_pure]
  | succ t ih =>
    rw [stateMarginal_succ, ih i₀, PMF.bind_bind]
    exact congr_arg _ (funext fun i₁ ↦ (stateMarginal_succ P μ i₁ t).symm)

private lemma toReal_stateMarginal_succ {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (μ : AdmissiblePolicy n admissible)
    (i₀ j : Fin n) (t : ℕ) :
    (stateMarginal P μ i₀ (t + 1) j).toReal =
      ∑ i₁ : Fin n, (P i₀ (μ.act i₀) i₁).toReal * (stateMarginal P μ i₁ t j).toReal := by
  rw [stateMarginal_succ_eq_bind, PMF.bind_apply, tsum_fintype]
  rw [ENNReal.toReal_sum fun i₁ _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact Finset.sum_congr rfl fun i₁ _ ↦ ENNReal.toReal_mul

/-- Finite-horizon expected discounted cost over `T` steps under policy `μ` starting from
initial state `i₀`:
$\sum_{t=0}^{T-1} \alpha^t \mathbb{E}_\mu[g(i_t, \mu(i_t)) \mid i_0]$. -/
def finiteHorizonCost {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (T : ℕ) (i₀ : Fin n) : ℝ :=
  ∑ t ∈ Finset.range T,
    α ^ t * ∑ i : Fin n, (stateMarginal P μ i₀ t i).toReal * g i (μ i)

/-- Definitional unfolding of `finiteHorizonCost`. -/
lemma finiteHorizonCost_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (T : ℕ) (i₀ : Fin n) :
    finiteHorizonCost P g α μ T i₀ =
      ∑ t ∈ Finset.range T,
        α ^ t * ∑ i : Fin n, (stateMarginal P μ i₀ t i).toReal * g i (μ.act i) := (rfl)

/-- Zero-horizon expected discounted cost vanishes. -/
@[simp, grind =]
lemma finiteHorizonCost_zero {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) :
    finiteHorizonCost P g α μ 0 i₀ = 0 := by
  simp [finiteHorizonCost_def]

private lemma finiteHorizonCost_succ {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (T : ℕ) (i₀ : Fin n) :
    finiteHorizonCost P g α μ (T + 1) i₀ =
      g i₀ (μ.act i₀) +
        α * ∑ i₁ : Fin n, (P i₀ (μ.act i₀) i₁).toReal * finiteHorizonCost P g α μ T i₁ := by
  classical
  rw [finiteHorizonCost_def, Finset.sum_range_succ']
  have ht0 : α ^ 0 * ∑ i : Fin n, (stateMarginal P μ i₀ 0 i).toReal * g i (μ.act i) =
      g i₀ (μ.act i₀) := by
    simp [PMF.pure_apply, apply_ite ENNReal.toReal]
  have hstep : ∀ t : ℕ,
      α ^ (t + 1) * ∑ j : Fin n, (stateMarginal P μ i₀ (t + 1) j).toReal * g j (μ.act j) =
      ∑ i₁ : Fin n, ∑ j : Fin n,
        α ^ (t + 1) * ((P i₀ (μ.act i₀) i₁).toReal *
          (stateMarginal P μ i₁ t j).toReal * g j (μ.act j)) := by
    intro t
    simp_rw [toReal_stateMarginal_succ, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have htail : ∑ t ∈ Finset.range T,
      α ^ (t + 1) * ∑ j : Fin n, (stateMarginal P μ i₀ (t + 1) j).toReal * g j (μ.act j) =
      α * ∑ i₁ : Fin n, (P i₀ (μ.act i₀) i₁).toReal * finiteHorizonCost P g α μ T i₁ := by
    simp_rw [hstep, finiteHorizonCost_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ']
    ring
  rw [ht0, htail, add_comm]

/-- Finite-horizon expected discounted cost over `T` steps equals the `T`-fold iterate
`(policyBellmanOp P g α μ)^[T] 0 i₀`. -/
theorem finiteHorizonCost_eq_iterate_policyBellmanOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    (α : ℝ) (μ : AdmissiblePolicy n admissible) (T : ℕ) (i₀ : Fin n) :
    finiteHorizonCost P g α μ T i₀ = (policyBellmanOp P g α μ)^[T] 0 i₀ := by
  induction T generalizing i₀ with
  | zero => simp
  | succ T ih =>
    rw [finiteHorizonCost_succ, Function.iterate_succ_apply', policyBellmanOp_apply]
    simp_rw [ih]

/-- Infinite-horizon trajectory limit: as `T → ∞`, the finite-horizon expected discounted cost
converges to `policyCost P g hα₀ hα₁ μ i₀`. -/
theorem tendsto_finiteHorizonCost_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (i₀ : Fin n) :
    Tendsto (fun T ↦ finiteHorizonCost P g α μ T i₀) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ i₀)) := by
  simp_rw [finiteHorizonCost_eq_iterate_policyBellmanOp]
  exact tendsto_iterate_policyBellmanOp_policyCost_apply P g hα₀ hα₁ μ 0 i₀

end TrajectoryCost

/-! ### Optimality of $J^*$ and Greedy Policies -/

section OptimalityAndGreedy

/-- Every stationary admissible policy $\mu$ satisfies $J^* \le J_\mu$. -/
theorem optCost_le_policyCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    optCost P admissible hU g hα₀ hα₁ ≤ policyCost P g hα₀ hα₁ μ := by
  have : Nonempty (AdmissiblePolicy n admissible) := nonempty_admissiblePolicy hU
  rw [optCost_eq_neg_optValue, policyCost_eq_neg_policyValue]
  exact neg_le_neg (ProbabilityTheory.policyValue_le_optValue
    (fun i (ν : AdmissiblePolicy n admissible) ↦ P i (ν.act i))
    (-fun i (ν : AdmissiblePolicy n admissible) ↦ g i (ν.act i))
    hα₀ hα₁ (fun _ ↦ μ))

/-- Predicate asserting that stationary admissible policy `μ` is greedy with respect to `J`:
$T_\mu J = T J$. -/
def IsGreedyPolicy {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ)
    (μ : AdmissiblePolicy n admissible) : Prop :=
  policyBellmanOp P g α μ J = bellmanOp P admissible hU g α J

/-- Definitional unfolding of `IsGreedyPolicy`. -/
lemma isGreedyPolicy_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ)
    (μ : AdmissiblePolicy n admissible) :
    IsGreedyPolicy P admissible hU g α J μ =
      (policyBellmanOp P g α μ J = bellmanOp P admissible hU g α J) := (rfl)

/-- Characterization of `IsGreedyPolicy` as `policyBellmanOp P g α μ J =
bellmanOp P admissible hU g α J`. -/
@[simp, grind =]
lemma isGreedyPolicy_iff {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ)
    (μ : AdmissiblePolicy n admissible) :
    IsGreedyPolicy P admissible hU g α J μ ↔
      policyBellmanOp P g α μ J = bellmanOp P admissible hU g α J :=
  Iff.rfl

/-- Canonical greedy stationary policy selecting an action minimizing
$g(i, u) + \alpha \sum_j p_{ij}(u) J(j)$ over $u \in \mathcal{U}(i)$ at each state $i$. -/
def greedyPolicy {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) : AdmissiblePolicy n admissible :=
  AdmissiblePolicy.mkOfMem
    (fun i ↦ (Finset.exists_mem_eq_inf' (hU i) fun u ↦
      g i u + α * ∑ j : Fin n, (P i u j).toReal * J j).choose)
    (fun i ↦ (Finset.exists_mem_eq_inf' (hU i) fun u ↦
      g i u + α * ∑ j : Fin n, (P i u j).toReal * J j).choose_spec.1)

/-- Definitional unfolding of `greedyPolicy`. -/
lemma greedyPolicy_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    greedyPolicy P admissible hU g α J =
      AdmissiblePolicy.mkOfMem
        (fun i ↦ (Finset.exists_mem_eq_inf' (hU i) fun u ↦
          g i u + α * ∑ j : Fin n, (P i u j).toReal * J j).choose)
        (fun i ↦ (Finset.exists_mem_eq_inf' (hU i) fun u ↦
          g i u + α * ∑ j : Fin n, (P i u j).toReal * J j).choose_spec.1) := (rfl)

/-- `greedyPolicy P admissible hU g α J` is greedy with respect to `J`. -/
theorem isGreedyPolicy_greedyPolicy {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    IsGreedyPolicy P admissible hU g α J (greedyPolicy P admissible hU g α J) := by
  rw [isGreedyPolicy_iff]
  ext i
  rw [policyBellmanOp_apply, bellmanOp_apply, greedyPolicy_def, AdmissiblePolicy.act_mkOfMem]
  exact (Finset.exists_mem_eq_inf' (hU i)
    fun u ↦ g i u + α * ∑ j : Fin n, (P i u j).toReal * J j).choose_spec.2.symm

/-- Any stationary policy greedy with respect to $J^*$ achieves $J_\mu = J^*$. -/
theorem policyCost_eq_optCost_of_isGreedyPolicy {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {μ : AdmissiblePolicy n admissible}
    (hμ : IsGreedyPolicy P admissible hU g α (optCost P admissible hU g hα₀ hα₁) μ) :
    policyCost P g hα₀ hα₁ μ = optCost P admissible hU g hα₀ hα₁ := by
  symm
  refine eq_policyCost_of_policyBellmanOp_eq P g hα₀ hα₁ μ ?_
  rw [isGreedyPolicy_iff] at hμ
  rw [hμ, bellmanOp_optCost]

/-- Existence of an optimal stationary admissible policy attaining $J_\mu = J^*$. -/
theorem exists_policyCost_eq_optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃ μ : AdmissiblePolicy n admissible,
      policyCost P g hα₀ hα₁ μ = optCost P admissible hU g hα₀ hα₁ :=
  ⟨greedyPolicy P admissible hU g α (optCost P admissible hU g hα₀ hα₁),
    policyCost_eq_optCost_of_isGreedyPolicy P admissible hU g hα₀ hα₁
      (isGreedyPolicy_greedyPolicy P admissible hU g α (optCost P admissible hU g hα₀ hα₁))⟩

/-- Pointwise characterization $J^*(i) = \min_{\mu \in \Pi} J_\mu(i)$ over all stationary
admissible policies. -/
theorem optCost_eq_inf'_policyCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (i : Fin n) :
    optCost P admissible hU g hα₀ hα₁ i =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (nonempty_admissiblePolicy hU))
        (fun μ : AdmissiblePolicy n admissible ↦ policyCost P g hα₀ hα₁ μ i) := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun μ _ ↦ ?_
    exact optCost_le_policyCost P admissible hU g hα₀ hα₁ μ i
  · obtain ⟨μ, hμ⟩ := exists_policyCost_eq_optCost P admissible hU g hα₀ hα₁
    calc
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (nonempty_admissiblePolicy hU))
          (fun ν : AdmissiblePolicy n admissible ↦ policyCost P g hα₀ hα₁ ν i)
        ≤ policyCost P g hα₀ hα₁ μ i := Finset.inf'_le _ (Finset.mem_univ μ)
      _ = optCost P admissible hU g hα₀ hα₁ i := by rw [hμ]

end OptimalityAndGreedy

/-! ### Gauss-Seidel Operators -/

section GaussSeidelOperators

private lemma fin_strong_induction {n : ℕ} {P : Fin n → Prop}
    (h : ∀ i : Fin n, (∀ j : Fin n, j < i → P j) → P i) (i : Fin n) : P i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strong_induction_on with
  | ind k ih => exact h ⟨k, hk⟩ fun ⟨j, hj⟩ hjk ↦ ih j hjk hj

/-- Set $\mathcal{M}_F(i) = \{j \in \mathcal{S} \mid j < i\}$ of states already updated when
processing state `i` in Gauss-Seidel order. -/
def gaussSeidelSet (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ j < i)

/-- Definitional unfolding of `gaussSeidelSet`. -/
lemma gaussSeidelSet_def (n : ℕ) (i : Fin n) :
    gaussSeidelSet n i = Finset.univ.filter (fun j : Fin n ↦ j < i) := (rfl)

/-- Membership characterization for `gaussSeidelSet`: `j ∈ gaussSeidelSet n i ↔ j < i`. -/
@[simp, grind =]
lemma mem_gaussSeidelSet_iff (n : ℕ) (i j : Fin n) :
    j ∈ gaussSeidelSet n i ↔ j < i := by
  simp [gaussSeidelSet]

/-- At the initial state `0 : Fin n`, no prior states have been updated:
`gaussSeidelSet n 0 = ∅`. -/
@[simp, grind =]
lemma gaussSeidelSet_zero (n : ℕ) [NeZero n] :
    gaussSeidelSet n 0 = ∅ := by
  ext j
  simp

private def gaussSeidelAux {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) (i : Fin n) : ℝ :=
  (admissible i).inf' (hU i) fun u ↦
    g i u +
      α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i u j).toReal * J j +
      α * ∑ j ∈ (gaussSeidelSet n i).attach,
        (P i u j.1).toReal * gaussSeidelAux P admissible hU g α J j.1
termination_by i.val
decreasing_by
  exact (mem_gaussSeidelSet_iff n i j.1).mp j.2

/-- Optimal Gauss-Seidel operator $F$ updating states sequentially in ascending index order while
incorporating interim updated values for $j \in \mathcal{M}_F(i)$. -/
def gaussSeidelOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ gaussSeidelAux P admissible hU g α J i

/-- Pointwise evaluation of `gaussSeidelOp` at state `i`. -/
@[grind =]
theorem gaussSeidelOp_apply {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) (i : Fin n) :
    gaussSeidelOp P admissible hU g α J i =
      (admissible i).inf' (hU i) fun u ↦
        g i u +
          α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i u j).toReal * J j +
          α * ∑ j ∈ gaussSeidelSet n i,
            (P i u j).toReal * gaussSeidelOp P admissible hU g α J j := by
  change gaussSeidelAux P admissible hU g α J i = _
  rw [gaussSeidelAux]
  congr 1; ext u; congr 2
  exact Finset.sum_attach (gaussSeidelSet n i)
    fun j ↦ (P i u j).toReal * gaussSeidelAux P admissible hU g α J j

/-- Definitional unfolding of `gaussSeidelOp`. -/
theorem gaussSeidelOp_def {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    gaussSeidelOp P admissible hU g α J =
      fun i ↦ (admissible i).inf' (hU i) fun u ↦
        g i u +
          α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i u j).toReal * J j +
          α * ∑ j ∈ gaussSeidelSet n i,
            (P i u j).toReal * gaussSeidelOp P admissible hU g α J j :=
  funext (gaussSeidelOp_apply P admissible hU g α J)

private def policyGaussSeidelAux {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) (i : Fin n) : ℝ :=
  g i (μ.act i) +
    α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i (μ.act i) j).toReal * J j +
    α * ∑ j ∈ (gaussSeidelSet n i).attach,
      (P i (μ.act i) j.1).toReal * policyGaussSeidelAux P g α μ J j.1
termination_by i.val
decreasing_by
  exact (mem_gaussSeidelSet_iff n i j.1).mp j.2

/-- Policy Gauss-Seidel operator $F_\mu$ updating states sequentially in ascending index order
under stationary admissible policy $\mu$. -/
def policyGaussSeidelOp {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ policyGaussSeidelAux P g α μ J i

/-- Pointwise evaluation of `policyGaussSeidelOp` at state `i`. -/
@[grind =]
theorem policyGaussSeidelOp_apply {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) (i : Fin n) :
    policyGaussSeidelOp P g α μ J i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ gaussSeidelSet n i,
          (P i (μ.act i) j).toReal * policyGaussSeidelOp P g α μ J j := by
  change policyGaussSeidelAux P g α μ J i = _
  rw [policyGaussSeidelAux]
  congr 2
  exact Finset.sum_attach (gaussSeidelSet n i)
    fun j ↦ (P i (μ.act i) j).toReal * policyGaussSeidelAux P g α μ J j

/-- Definitional unfolding of `policyGaussSeidelOp`. -/
theorem policyGaussSeidelOp_def {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyGaussSeidelOp P g α μ J =
      fun i ↦ g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ gaussSeidelSet n i,
          (P i (μ.act i) j).toReal * policyGaussSeidelOp P g α μ J j :=
  funext (policyGaussSeidelOp_apply P g α μ J)

/-- Unique characterization of `gaussSeidelOp`: any vector `K` satisfying the Gauss-Seidel
optimality recursion at every state `i` equals `gaussSeidelOp P admissible hU g α J`. -/
theorem eq_gaussSeidelOp_of_forall {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i = (admissible i).inf' (hU i) fun u ↦
      g i u +
        α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i u j).toReal * J j +
        α * ∑ j ∈ gaussSeidelSet n i, (P i u j).toReal * K j) :
    K = gaussSeidelOp P admissible hU g α J := by
  ext i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [hK i, gaussSeidelOp_apply]
    congr 1; ext u; congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j ((mem_gaussSeidelSet_iff n i j).mp hj)]

/-- Unique characterization of `policyGaussSeidelOp`: any vector `K` satisfying the policy
Gauss-Seidel recursion at every state `i` equals `policyGaussSeidelOp P g α μ J`. -/
theorem eq_policyGaussSeidelOp_of_forall {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J K : Fin n → ℝ)
    (hK : ∀ i : Fin n, K i =
      g i (μ.act i) +
        α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i, (P i (μ.act i) j).toReal * J j +
        α * ∑ j ∈ gaussSeidelSet n i, (P i (μ.act i) j).toReal * K j) :
    K = policyGaussSeidelOp P g α μ J := by
  ext i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [hK i, policyGaussSeidelOp_apply]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [ih j ((mem_gaussSeidelSet_iff n i j).mp hj)]

/-- At state `0`, `gaussSeidelOp` agrees with `bellmanOp`. -/
@[simp, grind =]
lemma gaussSeidelOp_zero {n : ℕ} [NeZero n] {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) (α : ℝ) (J : Fin n → ℝ) :
    gaussSeidelOp P admissible hU g α J 0 = bellmanOp P admissible hU g α J 0 := by
  rw [gaussSeidelOp_apply, bellmanOp_apply]
  simp

/-- At state `0`, `policyGaussSeidelOp` agrees with `policyBellmanOp`. -/
@[simp, grind =]
lemma policyGaussSeidelOp_zero {n : ℕ} [NeZero n] {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) (α : ℝ)
    (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    policyGaussSeidelOp P g α μ J 0 = policyBellmanOp P g α μ J 0 := by
  rw [policyGaussSeidelOp_apply, policyBellmanOp_apply]
  simp

private lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f₁ f₂ : ι → ℝ) {b : ℝ} (hb : ∀ x ∈ s, |f₁ x - f₂ x| ≤ b) :
    |s.inf' hs f₁ - s.inf' hs f₂| ≤ b := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h : s.inf' hs f₂ - b ≤ s.inf' hs f₁ := by
      refine Finset.le_inf' hs f₁ fun x hx ↦ ?_
      have hx' := (abs_le.mp (hb x hx)).1
      exact sub_le_iff_le_add.mpr ((Finset.inf'_le f₂ hx).trans (by linarith))
    linarith
  · have h : s.inf' hs f₁ - b ≤ s.inf' hs f₂ := by
      refine Finset.le_inf' hs f₂ fun x hx ↦ ?_
      have hx' := (abs_le.mp (hb x hx)).2
      exact sub_le_iff_le_add.mpr ((Finset.inf'_le f₁ hx).trans (by linarith))
    linarith

private lemma abs_gaussSeidel_step_sub_le {n : ℕ} (p : PMF (Fin n)) (M : Finset (Fin n))
    (gVal : ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {c : ℝ} (hc0 : 0 ≤ c)
    (J J' K K' : Fin n → ℝ)
    (hJ : ∀ j, |J j - J' j| ≤ c) (hK : ∀ j ∈ M, |K j - K' j| ≤ α * c) :
    |(gVal + α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J j +
        α * ∑ j ∈ M, (p j).toReal * K j) -
      (gVal + α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J' j +
        α * ∑ j ∈ M, (p j).toReal * K' j)| ≤ α * c := by
  have h1 : α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J j -
      α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J' j =
      α * ∑ j ∈ Finset.univ \ M, (p j).toReal * (J j - J' j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  have h2 : α * ∑ j ∈ M, (p j).toReal * K j -
      α * ∑ j ∈ M, (p j).toReal * K' j =
      α * ∑ j ∈ M, (p j).toReal * (K j - K' j) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ (mul_sub _ _ _).symm
  have hdiff :
      (gVal + α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J j +
          α * ∑ j ∈ M, (p j).toReal * K j) -
        (gVal + α * ∑ j ∈ Finset.univ \ M, (p j).toReal * J' j +
          α * ∑ j ∈ M, (p j).toReal * K' j) =
      α * (∑ j ∈ Finset.univ \ M, (p j).toReal * (J j - J' j) +
        ∑ j ∈ M, (p j).toReal * (K j - K' j)) := by
    linarith
  rw [hdiff, abs_mul, abs_of_nonneg hα₀]
  refine mul_le_mul_of_nonneg_left ?_ hα₀
  calc
    |∑ j ∈ Finset.univ \ M, (p j).toReal * (J j - J' j) +
        ∑ j ∈ M, (p j).toReal * (K j - K' j)|
      ≤ |∑ j ∈ Finset.univ \ M, (p j).toReal * (J j - J' j)| +
          |∑ j ∈ M, (p j).toReal * (K j - K' j)| := abs_add_le _ _
    _ ≤ ∑ j ∈ Finset.univ \ M, |(p j).toReal * (J j - J' j)| +
          ∑ j ∈ M, |(p j).toReal * (K j - K' j)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ j ∈ Finset.univ \ M, (p j).toReal * |J j - J' j| +
          ∑ j ∈ M, (p j).toReal * |K j - K' j| := by
        simp only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ j ∈ Finset.univ \ M, (p j).toReal * c +
          ∑ j ∈ M, (p j).toReal * (α * c) := by
        gcongr with j _ j hj
        · exact hJ j
        · exact hK j hj
    _ ≤ ∑ j ∈ Finset.univ \ M, (p j).toReal * c +
          ∑ j ∈ M, (p j).toReal * c := by
        gcongr
        nlinarith
    _ = ∑ j : Fin n, (p j).toReal * c :=
        Finset.sum_sdiff (Finset.subset_univ M)
    _ = c := by
        rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]

/-- Monotonicity of `gaussSeidelOp` for `0 ≤ α`. -/
theorem gaussSeidelOp_mono {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) :
    Monotone (gaussSeidelOp P admissible hU g α) := by
  intro J₁ J₂ hJ i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [gaussSeidelOp_apply, gaussSeidelOp_apply]
    refine Finset.le_inf' (hU i) _ fun u hu ↦ (Finset.inf'_le _ hu).trans ?_
    gcongr with j _ j hj
    · exact hJ j
    · exact ih j ((mem_gaussSeidelSet_iff n i j).mp hj)

/-- Monotonicity of `policyGaussSeidelOp` for `0 ≤ α`. -/
theorem policyGaussSeidelOp_mono {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α)
    (μ : AdmissiblePolicy n admissible) :
    Monotone (policyGaussSeidelOp P g α μ) := by
  intro J₁ J₂ hJ i
  induction i using fin_strong_induction with
  | h i ih =>
    rw [policyGaussSeidelOp_apply, policyGaussSeidelOp_apply]
    gcongr with j _ j hj
    · exact hJ j
    · exact ih j ((mem_gaussSeidelSet_iff n i j).mp hj)

/-- Supremum-norm Lipschitz bound $\|F J - F J'\|_\infty \le \alpha \|J - J'\|_\infty$ for
`0 ≤ α ≤ 1`. -/
theorem norm_gaussSeidelOp_sub_le {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (J J' : Fin n → ℝ) :
    ‖gaussSeidelOp P admissible hU g α J - gaussSeidelOp P admissible hU g α J'‖ ≤
      α * ‖J - J'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα₀ (norm_nonneg (J - J')))).mpr fun i ↦ ?_
  induction i using fin_strong_induction with
  | h i ih =>
    rw [Pi.sub_apply, Real.norm_eq_abs, gaussSeidelOp_apply, gaussSeidelOp_apply]
    refine abs_inf'_sub_inf'_le (admissible i) (hU i) _ _ fun u _ ↦ ?_
    refine abs_gaussSeidel_step_sub_le (P i u) (gaussSeidelSet n i) (g i u) hα₀ hα₁
      (norm_nonneg (J - J')) J J' _ _ (fun j ↦ ?_) (fun j hj ↦ ?_)
    · simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (J - J') j
    · exact ih j ((mem_gaussSeidelSet_iff n i j).mp hj)

/-- Supremum-norm Lipschitz bound $\|F_\mu J - F_\mu J'\|_\infty \le \alpha \|J - J'\|_\infty$ for
`0 ≤ α ≤ 1`. -/
theorem norm_policyGaussSeidelOp_sub_le {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (μ : AdmissiblePolicy n admissible) (J J' : Fin n → ℝ) :
    ‖policyGaussSeidelOp P g α μ J - policyGaussSeidelOp P g α μ J'‖ ≤ α * ‖J - J'‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hα₀ (norm_nonneg (J - J')))).mpr fun i ↦ ?_
  induction i using fin_strong_induction with
  | h i ih =>
    rw [Pi.sub_apply, Real.norm_eq_abs, policyGaussSeidelOp_apply, policyGaussSeidelOp_apply]
    refine abs_gaussSeidel_step_sub_le (P i (μ.act i)) (gaussSeidelSet n i) (g i (μ.act i))
      hα₀ hα₁ (norm_nonneg (J - J')) J J' _ _ (fun j ↦ ?_) (fun j hj ↦ ?_)
    · simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (J - J') j
    · exact ih j ((mem_gaussSeidelSet_iff n i j).mp hj)

/-- For `0 ≤ α < 1`, `gaussSeidelOp P admissible hU g α` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_gaussSeidelOp {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (gaussSeidelOp P admissible hU g α) :=
  contractingWith_of_norm_sub_le hα₀ hα₁
    (norm_gaussSeidelOp_sub_le P admissible hU g hα₀ hα₁.le)

/-- For `0 ≤ α < 1`, `policyGaussSeidelOp P g α μ` is an $\alpha$-contraction on
`Fin n → ℝ`. -/
theorem contractingWith_policyGaussSeidelOp {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) :
    ContractingWith (⟨α, hα₀⟩ : ℝ≥0) (policyGaussSeidelOp P g α μ) :=
  contractingWith_of_norm_sub_le hα₀ hα₁
    (norm_policyGaussSeidelOp_sub_le P g hα₀ hα₁.le μ)

/-- Fixed-point equation $F J^* = J^*$ for `gaussSeidelOp`. -/
@[simp, grind =]
theorem gaussSeidelOp_optCost {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    gaussSeidelOp P admissible hU g α (optCost P admissible hU g hα₀ hα₁) =
      optCost P admissible hU g hα₀ hα₁ := by
  symm
  refine eq_gaussSeidelOp_of_forall P admissible hU g α _ _ fun i ↦ ?_
  have hsum : ∀ u : U,
      g i u +
        α * ∑ j ∈ Finset.univ \ gaussSeidelSet n i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j +
        α * ∑ j ∈ gaussSeidelSet n i,
          (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j =
      g i u + α * ∑ j : Fin n, (P i u j).toReal * optCost P admissible hU g hα₀ hα₁ j := by
    intro u
    rw [add_assoc, ← mul_add, Finset.sum_sdiff (Finset.subset_univ (gaussSeidelSet n i))]
  simp_rw [hsum]
  exact (bellmanOp_optCost_apply P admissible hU g hα₀ hα₁ i).symm

/-- Fixed-point equation $F_\mu J_\mu = J_\mu$ for `policyGaussSeidelOp`. -/
@[simp, grind =]
theorem policyGaussSeidelOp_policyCost {n : ℕ} {U : Type*} {admissible : Fin n → Finset U}
    (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : AdmissiblePolicy n admissible) :
    policyGaussSeidelOp P g α μ (policyCost P g hα₀ hα₁ μ) = policyCost P g hα₀ hα₁ μ := by
  symm
  refine eq_policyGaussSeidelOp_of_forall P g α μ _ _ fun i ↦ ?_
  rw [add_assoc, ← mul_add, Finset.sum_sdiff (Finset.subset_univ (gaussSeidelSet n i))]
  exact (policyBellmanOp_policyCost_apply P g hα₀ hα₁ μ i).symm

/-- Uniqueness of fixed point for `gaussSeidelOp`: any fixed point of `gaussSeidelOp` equals
`optCost P admissible hU g hα₀ hα₁`. -/
theorem eq_optCost_of_gaussSeidelOp_eq {n : ℕ} {U : Type*} (P : Fin n → U → PMF (Fin n))
    (admissible : Fin n → Finset U) (hU : ∀ i : Fin n, (admissible i).Nonempty)
    (g : Fin n → U → ℝ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) {J : Fin n → ℝ}
    (hJ : gaussSeidelOp P admissible hU g α J = J) :
    J = optCost P admissible hU g hα₀ hα₁ := by
  have h1 := (contractingWith_gaussSeidelOp P admissible hU g hα₀ hα₁).fixedPoint_unique hJ
  have h2 := (contractingWith_gaussSeidelOp P admissible hU g hα₀ hα₁).fixedPoint_unique
    (gaussSeidelOp_optCost P admissible hU g hα₀ hα₁)
  exact h1.trans h2.symm

/-- Uniqueness of fixed point for `policyGaussSeidelOp`: any fixed point of
`policyGaussSeidelOp` equals `policyCost P g hα₀ hα₁ μ`. -/
theorem eq_policyCost_of_policyGaussSeidelOp_eq {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible)
    {J : Fin n → ℝ} (hJ : policyGaussSeidelOp P g α μ J = J) :
    J = policyCost P g hα₀ hα₁ μ := by
  have h1 := (contractingWith_policyGaussSeidelOp P g hα₀ hα₁ μ).fixedPoint_unique hJ
  have h2 := (contractingWith_policyGaussSeidelOp P g hα₀ hα₁ μ).fixedPoint_unique
    (policyGaussSeidelOp_policyCost P g hα₀ hα₁ μ)
  exact h1.trans h2.symm

/-- Gauss-Seidel value-iteration convergence $\lim_{k \to \infty} F^k J = J^*$. -/
theorem tendsto_iterate_gaussSeidelOp_optCost {n : ℕ} {U : Type*}
    (P : Fin n → U → PMF (Fin n)) (admissible : Fin n → Finset U)
    (hU : ∀ i : Fin n, (admissible i).Nonempty) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (gaussSeidelOp P admissible hU g α)^[k] J) atTop
      (𝓝 (optCost P admissible hU g hα₀ hα₁)) := by
  have hfp :
      (contractingWith_gaussSeidelOp P admissible hU g hα₀ hα₁).fixedPoint
        (gaussSeidelOp P admissible hU g α) =
      optCost P admissible hU g hα₀ hα₁ :=
    ((contractingWith_gaussSeidelOp P admissible hU g hα₀ hα₁).fixedPoint_unique
      (gaussSeidelOp_optCost P admissible hU g hα₀ hα₁)).symm
  rw [← hfp]
  exact (contractingWith_gaussSeidelOp P admissible hU g hα₀ hα₁).tendsto_iterate_fixedPoint J

/-- Policy Gauss-Seidel convergence $\lim_{k \to \infty} F_\mu^k J = J_\mu$. -/
theorem tendsto_iterate_policyGaussSeidelOp_policyCost {n : ℕ} {U : Type*}
    {admissible : Fin n → Finset U} (P : Fin n → U → PMF (Fin n)) (g : Fin n → U → ℝ)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (μ : AdmissiblePolicy n admissible) (J : Fin n → ℝ) :
    Tendsto (fun k : ℕ ↦ (policyGaussSeidelOp P g α μ)^[k] J) atTop
      (𝓝 (policyCost P g hα₀ hα₁ μ)) := by
  have hfp :
      (contractingWith_policyGaussSeidelOp P g hα₀ hα₁ μ).fixedPoint
        (policyGaussSeidelOp P g α μ) =
      policyCost P g hα₀ hα₁ μ :=
    ((contractingWith_policyGaussSeidelOp P g hα₀ hα₁ μ).fixedPoint_unique
      (policyGaussSeidelOp_policyCost P g hα₀ hα₁ μ)).symm
  rw [← hfp]
  exact (contractingWith_policyGaussSeidelOp P g hα₀ hα₁ μ).tendsto_iterate_fixedPoint J

end GaussSeidelOperators

/-! ### Two-State Benchmark Witness -/

section FinTwoWitness

/-- Nontrivial two-state, two-action discounted MDP witness: there exist a transition kernel
constructed via `mkTransitionPMF`, nonempty admissible action sets, stage costs, and stationary
admissible policies `μ₀, μ₁` at discount `1 / 2` such that `μ₀` is greedy and optimal (`J* = 0`),
while `μ₁` incurs strictly higher infinite-horizon cost (`J_{μ₁} = 2`). -/
theorem exists_optCost_lt_policyCost_fin_two :
    ∃ (P : Fin 2 → Fin 2 → PMF (Fin 2)) (admissible : Fin 2 → Finset (Fin 2))
      (hU : ∀ i : Fin 2, (admissible i).Nonempty) (g : Fin 2 → Fin 2 → ℝ)
      (hα₀ : (0 : ℝ) ≤ 1 / 2) (hα₁ : (1 / 2 : ℝ) < 1)
      (μ₀ μ₁ : AdmissiblePolicy 2 admissible),
      IsGreedyPolicy P admissible hU g (1 / 2) (optCost P admissible hU g hα₀ hα₁) μ₀ ∧
      optCost P admissible hU g hα₀ hα₁ 0 < policyCost P g hα₀ hα₁ μ₁ 0 := by
  let p : Fin 2 → Fin 2 → Fin 2 → ℝ := fun _ u j ↦ if j = u then 1 else 0
  have hp0 : ∀ i u j, 0 ≤ p i u j := fun _ u j ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hp1 : ∀ i u, ∑ j : Fin 2, p i u j = 1 := fun _ u ↦ by fin_cases u <;> simp [p]
  let P := mkTransitionPMF p hp0 hp1
  let admissible : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  have hU : ∀ i : Fin 2, (admissible i).Nonempty := fun _ ↦ Finset.univ_nonempty
  let g : Fin 2 → Fin 2 → ℝ := fun _ u ↦ if u = 1 then 1 else 0
  have hα₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  let μ₀ : AdmissiblePolicy 2 admissible :=
    AdmissiblePolicy.mkOfMem (fun _ ↦ 0) (fun _ ↦ Finset.mem_univ _)
  let μ₁ : AdmissiblePolicy 2 admissible :=
    AdmissiblePolicy.mkOfMem (fun _ ↦ 1) (fun _ ↦ Finset.mem_univ _)
  have hbell : bellmanOp P admissible hU g (1 / 2) 0 = 0 := by
    ext i
    rw [bellmanOp_apply, Pi.zero_apply]
    apply le_antisymm
    · refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans ?_
      simp [P, p, g]
    · refine Finset.le_inf' (hU i) _ fun u _ ↦ ?_
      fin_cases u <;> simp [P, p, g]
  have hopt : optCost P admissible hU g hα₀ hα₁ = 0 :=
    (eq_optCost_of_bellmanOp_eq P admissible hU g hα₀ hα₁ hbell).symm
  have hμ₀ : policyBellmanOp P g (1 / 2) μ₀ 0 = 0 := by
    ext i
    fin_cases i <;> simp [P, p, g, μ₀]
  have hμ₁ : policyCost P g hα₀ hα₁ μ₁ = fun _ ↦ 2 := by
    symm
    refine eq_policyCost_of_policyBellmanOp_eq P g hα₀ hα₁ μ₁ ?_
    ext i
    fin_cases i <;> simp [P, p, g, μ₁] <;> norm_num
  refine ⟨P, admissible, hU, g, hα₀, hα₁, μ₀, μ₁, ?_, ?_⟩
  · rw [isGreedyPolicy_iff, hopt, hbell, hμ₀]
  · rw [hopt, hμ₁]
    norm_num

end FinTwoWitness

end Papers.arxiv_2110_02901

end
end
