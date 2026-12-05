module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.Decision.MarkovDecisionProcess.LinearProgramming
public import PaperLib.Probability.Decision.MarkovDecisionProcess.SoftBellman
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Metric

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Agent Markov Decision Processes, Spatial Correlation Decay, and Decentralized NPG

Core mathematical definitions and structural assumptions for cooperative multi-agent reinforcement
learning over an undirected network graph $G = (\mathcal{K}, \mathcal{E})$, built on canonical
`Mathlib` simple-graph metrics (`SimpleGraph.dist`), `Mathlib` Hilbert-space gradients (`gradient`),
`TauCeti` $\delta$-smoothness (`TauCeti.HasLipschitzGrad`), `Mathlib`/`TauCeti`/`PaperLib`
probability mass functions (`PMF`, `ProbabilityTheory.prodPMF`), `PaperLib` single-site
configuration updates and normalized total-variation distance (`ProbabilityTheory.updateCoord`,
`ProbabilityTheory.spliceConfig`, `ProbabilityTheory.probTvDist`), and `PaperLib` discounted
Markov decision process operators (`ProbabilityTheory.randPolicyValue`,
`ProbabilityTheory.bellmanActionVal`, `ProbabilityTheory.stateOccupancy`,
`ProbabilityTheory.gibbsPMF`).

## Main declarations

- `Papers.arxiv_2109_11692.ball`, `Papers.arxiv_2109_11692.ballCompl`,
  `Papers.arxiv_2109_11692.setDist`: closed $r$-neighborhoods $N^r_k$, complements $N^r_{-k}$,
  and point-to-set shortest-path distances $d(\mathcal{J}, i)$ on a `SimpleGraph`.
- `Papers.arxiv_2109_11692.GlobalState`, `Papers.arxiv_2109_11692.GlobalAction`,
  `Papers.arxiv_2109_11692.globalTrans`, `Papers.arxiv_2109_11692.globalPolicy`,
  `Papers.arxiv_2109_11692.softmaxLocalPolicy`, `Papers.arxiv_2109_11692.globalReward`:
  factored global state/action spaces, product transition kernels, product policies, softmax
  parameterized local policies, and network-averaged rewards.
- `Papers.arxiv_2109_11692.localValue`, `Papers.arxiv_2109_11692.globalValue`,
  `Papers.arxiv_2109_11692.expectedGlobalValue`, `Papers.arxiv_2109_11692.localQ`,
  `Papers.arxiv_2109_11692.globalQ`, `Papers.arxiv_2109_11692.localAdvantage`,
  `Papers.arxiv_2109_11692.globalAdvantage`, `Papers.arxiv_2109_11692.stateVisitation`,
  `Papers.arxiv_2109_11692.stateActionVisitation`: local and global value, Q, advantage, and
  discounted state/state-action visitation distributions.
- `Papers.arxiv_2109_11692.DobrushinDynamicsAssm`,
  `Papers.arxiv_2109_11692.DobrushinPolicyAssm`, `Papers.arxiv_2109_11692.LocalPolicyAssm`,
  `Papers.arxiv_2109_11692.QExpDecayProp`, `Papers.arxiv_2109_11692.VExpDecayProp`,
  `Papers.arxiv_2109_11692.MinInfluenceAssm`: Dobrushin spatial correlation decay for dynamics
  and policies, local policy parameter truncation, exponential decay for Q- and value functions,
  and minimum action influence.
- `Papers.arxiv_2109_11692.restrictCoords`, `Papers.arxiv_2109_11692.localizedValue`,
  `Papers.arxiv_2109_11692.localizedQ`, `Papers.arxiv_2109_11692.localizedAdvantage`,
  `Papers.arxiv_2109_11692.localizedLoss`, `Papers.arxiv_2109_11692.fullAgentLoss`,
  `Papers.arxiv_2109_11692.centralizedLoss`, `Papers.arxiv_2109_11692.localScoreCovQuad`,
  `Papers.arxiv_2109_11692.decentralizedNPGStep`: orthogonal parameter-block projections,
  localized value/Q/advantage functions, decentralized and centralized least-squares objectives,
  score covariance quadratic forms, and Decentralized NPG updates.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Section 2: network neighborhoods, factored MDP, softmax policy, value, Q,
  advantage, visitation distributions, and $\delta$-smoothness.
- Section 2.1: spatial decay of
  correlation for dynamics and policies, and local policy parameter structure.
- Section 2.2 (Definitions 4–5, Proposition 6 `\label{prop:decay}`, Assumption 7
  `\label{ass:exp}`): exponential decay properties for Q- and value functions.
- Section 3: centralized NPG least-squares objective.
- Section 4: localized value/Q/advantage,
  localized regression loss, and Decentralized NPG algorithm.
- Appendix C and Appendix G: minimum action influence
  and full per-agent regression loss.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement discrepancies in
Proposition 6, Theorem 9, and Proposition 20.
-/

@[expose] public section

namespace Papers.arxiv_2109_11692

/-- Global joint state space $\mathcal{S} = \prod_{k \in \mathcal{K}} \mathcal{S}_k$. -/
abbrev GlobalState {K : Type*} (S : K → Type*) := ∀ k, S k

/-- Global joint action space $\mathcal{A} = \prod_{k \in \mathcal{K}} \mathcal{A}_k$. -/
abbrev GlobalAction {K : Type*} (A : K → Type*) := ∀ k, A k

end Papers.arxiv_2109_11692

end

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Network Graph Neighborhoods and Set Distances -/

section GraphNeighborhoods

/-- Closed $r$-neighborhood $N^r_k = \{k' \in \mathcal{K} : d(k, k') \le r\}$ of agent $k$ in
the network graph $G$. -/
def ball {K : Type*} [Fintype K] (G : SimpleGraph K) (k : K) (r : ℕ) : Finset K := by
  classical
  exact Finset.univ.filter fun k' ↦ G.dist k k' ≤ r

/-- Membership characterization for the closed $r$-neighborhood `ball G k r`. -/
@[simp, grind =]
lemma mem_ball_iff {K : Type*} [Fintype K] {G : SimpleGraph K} {k k' : K} {r : ℕ} :
    k' ∈ ball G k r ↔ G.dist k k' ≤ r := by
  classical
  simp [ball]

/-- Every agent belongs to its own closed $r$-neighborhood. -/
lemma self_mem_ball {K : Type*} [Fintype K] (G : SimpleGraph K) (k : K) (r : ℕ) :
    k ∈ ball G k r := by
  simp

/-- Monotonicity of closed graph balls in the radius $r$. -/
lemma ball_subset_ball {K : Type*} [Fintype K] (G : SimpleGraph K) (k : K) {r₁ r₂ : ℕ}
    (hr : r₁ ≤ r₂) : ball G k r₁ ⊆ ball G k r₂ := fun _ hj ↦ by
  rw [mem_ball_iff] at hj ⊢
  exact hj.trans hr

/-- Complement $N^r_{-k} = \mathcal{K} \setminus N^r_k$ of the closed $r$-neighborhood of $k$. -/
def ballCompl {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K) (k : K) (r : ℕ) :
    Finset K :=
  Finset.univ \ ball G k r

/-- Definitional unfolding of `ballCompl`. -/
lemma ballCompl_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K) (k : K) (r : ℕ) :
    ballCompl G k r = Finset.univ \ ball G k r := by rfl

/-- Membership characterization for `ballCompl G k r`. -/
@[simp, grind =]
lemma mem_ballCompl_iff {K : Type*} [Fintype K] [DecidableEq K] {G : SimpleGraph K}
    {k k' : K} {r : ℕ} :
    k' ∈ ballCompl G k r ↔ r < G.dist k k' := by
  simp [ballCompl]

/-- Non-membership in `ballCompl G k r` is equivalent to membership in `ball G k r`. -/
lemma notMem_ballCompl_iff {K : Type*} [Fintype K] [DecidableEq K] {G : SimpleGraph K}
    {k k' : K} {r : ℕ} :
    k' ∉ ballCompl G k r ↔ k' ∈ ball G k r := by
  simp [ballCompl]

/-- Shortest-path distance $d(\mathcal{J}, i) = \min_{j \in \mathcal{J}} d(j, i)$ from a nonempty
subset $\mathcal{J} \subseteq \mathcal{K}$ to agent $i$. -/
def setDist {K : Type*} (G : SimpleGraph K) (J : Finset K) (hJ : J.Nonempty) (i : K) : ℕ :=
  J.inf' hJ fun j ↦ G.dist j i

/-- Definitional unfolding of `setDist`. -/
lemma setDist_def {K : Type*} (G : SimpleGraph K) (J : Finset K) (hJ : J.Nonempty) (i : K) :
    setDist G J hJ i = J.inf' hJ fun j ↦ G.dist j i := by rfl

/-- For every $j \in \mathcal{J}$, $d(\mathcal{J}, i) \le d(j, i)$. -/
lemma setDist_le_of_mem {K : Type*} (G : SimpleGraph K) {J : Finset K} (hJ : J.Nonempty)
    {j : K} (hj : j ∈ J) (i : K) :
    setDist G J hJ i ≤ G.dist j i := by
  rw [setDist_def]
  exact Finset.inf'_le (fun u ↦ G.dist u i) hj

/-- Lower bound characterization for `setDist`. -/
lemma le_setDist_iff {K : Type*} (G : SimpleGraph K) {J : Finset K} (hJ : J.Nonempty)
    {i : K} {n : ℕ} :
    n ≤ setDist G J hJ i ↔ ∀ j ∈ J, n ≤ G.dist j i := by
  rw [setDist_def, Finset.le_inf'_iff]

/-- For every $j \in N^r_{-k}$, $r + 1 \le d(j, k)$, hence $r + 1 \le d(N^r_{-k}, k)$. -/
lemma succ_le_setDist_ballCompl {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {k : K} {r : ℕ} (hJ : (ballCompl G k r).Nonempty) :
    r + 1 ≤ setDist G (ballCompl G k r) hJ k := by
  rw [le_setDist_iff]
  intro j hj
  rw [mem_ballCompl_iff, G.dist_comm] at hj
  omega

end GraphNeighborhoods

/-! ### Factored Multi-Agent MDP, Product Transitions, and Softmax Policies -/

section FactoredMDPDefs

/-- Global factorized transition kernel $P(s' \mid s, a) = \prod_{k \in \mathcal{K}}
P_k(s'_k \mid s, a)$. -/
def globalTrans {K : Type*} [Fintype K] {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (s : GlobalState S) (a : GlobalAction A) : PMF (GlobalState S) :=
  ProbabilityTheory.prodPMF fun k ↦ P k s a

/-- Definitional unfolding of `globalTrans`. -/
lemma globalTrans_def {K : Type*} [Fintype K] {S : K → Type*}
    [∀ k, Fintype (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (s : GlobalState S) (a : GlobalAction A) :
    globalTrans P s a = ProbabilityTheory.prodPMF fun k ↦ P k s a := by rfl

/-- Evaluation of `globalTrans P s a s'`. -/
@[simp, grind =]
lemma globalTrans_apply {K : Type*} [Fintype K] {S : K → Type*}
    [∀ k, Fintype (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (s : GlobalState S) (a : GlobalAction A) (s' : GlobalState S) :
    globalTrans P s a s' = ∏ k : K, P k s a (s' k) := by
  rw [globalTrans_def, ProbabilityTheory.prodPMF_apply]

/-- Real-valued point mass of `globalTrans P s a` at `s'`. -/
lemma globalTrans_toReal_apply {K : Type*} [Fintype K] {S : K → Type*}
    [∀ k, Fintype (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (s : GlobalState S) (a : GlobalAction A) (s' : GlobalState S) :
    (globalTrans P s a s').toReal = ∏ k : K, (P k s a (s' k)).toReal := by
  rw [globalTrans_def, ProbabilityTheory.toReal_prodPMF_apply]

/-- Global factorized policy $\pi(a \mid s) = \prod_{k \in \mathcal{K}} \pi_k(a_k \mid s)$. -/
def globalPolicy {K : Type*} [Fintype K] {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)]
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) : PMF (GlobalAction A) :=
  ProbabilityTheory.prodPMF fun k ↦ π k s

/-- Definitional unfolding of `globalPolicy`. -/
lemma globalPolicy_def {K : Type*} [Fintype K] {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)]
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) :
    globalPolicy π s = ProbabilityTheory.prodPMF fun k ↦ π k s := by rfl

/-- Evaluation of `globalPolicy π s a`. -/
@[simp, grind =]
lemma globalPolicy_apply {K : Type*} [Fintype K] {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)]
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) :
    globalPolicy π s a = ∏ k : K, π k s (a k) := by
  rw [globalPolicy_def, ProbabilityTheory.prodPMF_apply]

/-- Real-valued point mass of `globalPolicy π s` at `a`. -/
lemma globalPolicy_toReal_apply {K : Type*} [Fintype K] {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)]
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) :
    (globalPolicy π s a).toReal = ∏ k : K, (π k s (a k)).toReal := by
  rw [globalPolicy_def, ProbabilityTheory.toReal_prodPMF_apply]

/-- Softmax local policy $\pi_{\theta_k}(a_k \mid s) = \frac{\exp(f_{\theta_k}(s, a_k))}
{\sum_{a' \in \mathcal{A}_k} \exp(f_{\theta_k}(s, a'))}$, realized via `ProbabilityTheory.gibbsPMF`
at unit temperature. -/
def softmaxLocalPolicy {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (f : ∀ k, Θ k → GlobalState S → A k → ℝ)
    (θ : ∀ k, Θ k) (k : K) (s : GlobalState S) : PMF (A k) :=
  ProbabilityTheory.gibbsPMF 1 (f k (θ k) s)

/-- Definitional unfolding of `softmaxLocalPolicy`. -/
lemma softmaxLocalPolicy_def {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (f : ∀ k, Θ k → GlobalState S → A k → ℝ)
    (θ : ∀ k, Θ k) (k : K) (s : GlobalState S) :
    softmaxLocalPolicy f θ k s = ProbabilityTheory.gibbsPMF 1 (f k (θ k) s) := by rfl

/-- Evaluation of `softmaxLocalPolicy` in `ℝ`. -/
lemma softmaxLocalPolicy_toReal_apply {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (f : ∀ k, Θ k → GlobalState S → A k → ℝ)
    (θ : ∀ k, Θ k) (k : K) (s : GlobalState S) (a_k : A k) :
    (softmaxLocalPolicy f θ k s a_k).toReal =
      Real.exp (f k (θ k) s a_k) /
        ∑ a' : A k, Real.exp (f k (θ k) s a') := by
  rw [softmaxLocalPolicy_def, toReal_gibbsPMF_apply, gibbsWeight_def]
  simp only [div_one]

/-- Every action receives strictly positive probability under `softmaxLocalPolicy`. -/
lemma softmaxLocalPolicy_ne_zero {K : Type*} {S : K → Type*}
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    {Θ : K → Type*} (f : ∀ k, Θ k → GlobalState S → A k → ℝ)
    (θ : ∀ k, Θ k) (k : K) (s : GlobalState S) (a_k : A k) :
    softmaxLocalPolicy f θ k s a_k ≠ 0 := by
  rw [softmaxLocalPolicy_def, gibbsPMF_apply]
  exact (ENNReal.ofReal_pos.mpr (gibbsWeight_pos 1 (f k (θ k) s) a_k)).ne'

/-- Network-averaged global reward $r(s, a) = \frac{1}{K} \sum_{k \in \mathcal{K}}
r_k(s_k, a_k)$. -/
def globalReward {K : Type*} [Fintype K] {S : K → Type*} {A : K → Type*}
    (r : ∀ k, S k → A k → ℝ) (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ k : K, r k (s k) (a k)

/-- Definitional unfolding of `globalReward`. -/
lemma globalReward_def {K : Type*} [Fintype K] {S : K → Type*} {A : K → Type*}
    (r : ∀ k, S k → A k → ℝ) (s : GlobalState S) (a : GlobalAction A) :
    globalReward r s a = (1 / (Fintype.card K : ℝ)) * ∑ k : K, r k (s k) (a k) := by rfl

end FactoredMDPDefs

/-! ### Value Functions, Q-Functions, Advantage Functions, and Visitation Distributions -/

section ValueAndVisitation

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

/-- Local value function $V^\pi_k(s) = \mathbb{E}[\sum_{t=0}^\infty \gamma^t r_k(s_k(t), a_k(t))
\mid \pi, s(0) = s]$ for agent $k$, defined via `ProbabilityTheory.randPolicyValue`. -/
def localValue (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) : ℝ :=
  ProbabilityTheory.randPolicyValue (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k))
    hγ₀ hγ₁ (globalPolicy π) s

/-- Definitional unfolding of `localValue`. -/
lemma localValue_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) :
    localValue P r hγ₀ hγ₁ π k =
      ProbabilityTheory.randPolicyValue (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k))
        hγ₀ hγ₁ (globalPolicy π) := by rfl

/-- Pointwise evaluation of `localValue`. -/
lemma localValue_apply (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) :
    localValue P r hγ₀ hγ₁ π k s =
      ProbabilityTheory.randPolicyValue (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k))
        hγ₀ hγ₁ (globalPolicy π) s := by rfl

/-- Global value function $V^\pi(s) = \frac{1}{K} \sum_{k \in \mathcal{K}} V^\pi_k(s)$. -/
def globalValue (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (s : GlobalState S) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ k : K, localValue P r hγ₀ hγ₁ π k s

/-- Definitional unfolding of `globalValue`. -/
lemma globalValue_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (s : GlobalState S) :
    globalValue P r hγ₀ hγ₁ π s =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, localValue P r hγ₀ hγ₁ π k s := by rfl

/-- Expected global value $V^\pi(\mu) = \mathbb{E}_{s \sim \mu}[V^\pi(s)]$ under initial state
distribution $\mu$. -/
def expectedGlobalValue (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S)) : ℝ :=
  ∑ s : GlobalState S, (μ s).toReal * globalValue P r hγ₀ hγ₁ π s

/-- Definitional unfolding of `expectedGlobalValue`. -/
lemma expectedGlobalValue_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (μ : PMF (GlobalState S)) :
    expectedGlobalValue P r hγ₀ hγ₁ π μ =
      ∑ s : GlobalState S, (μ s).toReal * globalValue P r hγ₀ hγ₁ π s := by rfl

/-- Local Q-function $Q^\pi_k(s, a) = r_k(s_k, a_k) + \gamma \sum_{s'} P(s' \mid s, a) V^\pi_k(s')$
for agent $k$, defined via `ProbabilityTheory.bellmanActionVal`. -/
def localQ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  ProbabilityTheory.bellmanActionVal (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) γ
    (localValue P r hγ₀ hγ₁ π k) s a

/-- Definitional unfolding of `localQ`. -/
lemma localQ_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    localQ P r hγ₀ hγ₁ π k s a =
      ProbabilityTheory.bellmanActionVal (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) γ
        (localValue P r hγ₀ hγ₁ π k) s a := by rfl

/-- Explicit Bellman expansion of `localQ P r hγ₀ hγ₁ π k s a`. -/
lemma localQ_eq_add_sum (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    localQ P r hγ₀ hγ₁ π k s a =
      r k (s k) (a k) +
        γ * ∑ s' : GlobalState S, (globalTrans P s a s').toReal *
          localValue P r hγ₀ hγ₁ π k s' := by
  rw [localQ_def, bellmanActionVal_def]

/-- Bellman expectation relation $V^\pi_k(s) = \sum_{a} \pi(a \mid s) Q^\pi_k(s, a)$. -/
lemma localValue_eq_sum_localQ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K) (s : GlobalState S) :
    localValue P r hγ₀ hγ₁ π k s =
      ∑ a : GlobalAction A, (globalPolicy π s a).toReal * localQ P r hγ₀ hγ₁ π k s a := by
  have hfp := congr_fun
    (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue
      (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁ (globalPolicy π)) s
  rw [randPolicyBellmanOp_apply] at hfp
  exact hfp.symm

/-- Global Q-function $Q^\pi(s, a) = \frac{1}{K} \sum_{k \in \mathcal{K}} Q^\pi_k(s, a)$. -/
def globalQ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ k : K, localQ P r hγ₀ hγ₁ π k s a

/-- Definitional unfolding of `globalQ`. -/
lemma globalQ_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) :
    globalQ P r hγ₀ hγ₁ π s a =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, localQ P r hγ₀ hγ₁ π k s a := by rfl

/-- Local advantage function $A^\pi_k(s, a) = Q^\pi_k(s, a) - V^\pi_k(s)$. -/
def localAdvantage (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  localQ P r hγ₀ hγ₁ π k s a - localValue P r hγ₀ hγ₁ π k s

/-- Definitional unfolding of `localAdvantage`. -/
lemma localAdvantage_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    localAdvantage P r hγ₀ hγ₁ π k s a =
      localQ P r hγ₀ hγ₁ π k s a - localValue P r hγ₀ hγ₁ π k s := by rfl

/-- Global advantage function $A^\pi(s, a) = \frac{1}{K} \sum_{k \in \mathcal{K}} A^\pi_k(s, a)$. -/
def globalAdvantage (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  (1 / (Fintype.card K : ℝ)) * ∑ k : K, localAdvantage P r hγ₀ hγ₁ π k s a

/-- Definitional unfolding of `globalAdvantage`. -/
lemma globalAdvantage_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (s : GlobalState S) (a : GlobalAction A) :
    globalAdvantage P r hγ₀ hγ₁ π s a =
      (1 / (Fintype.card K : ℝ)) * ∑ k : K, localAdvantage P r hγ₀ hγ₁ π k s a := by rfl

/-- Discounted state visitation weights $d^\pi_\rho(s) = (1 - \gamma) \sum_{t=0}^\infty \gamma^t
\mathbb{P}_\rho(s(t) = s \mid \pi)$, defined via `ProbabilityTheory.stateOccupancy`. -/
def stateVisitation (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (s : GlobalState S) : ℝ :=
  (1 - γ) * ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
    (fun s' ↦ (ρ s').toReal) (globalPolicy π) s

/-- Definitional unfolding of `stateVisitation`. -/
lemma stateVisitation_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ρ : PMF (GlobalState S))
    (s : GlobalState S) :
    stateVisitation P hγ₀ hγ₁ π ρ s =
      (1 - γ) * ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
        (fun s' ↦ (ρ s').toReal) (globalPolicy π) s := by rfl

/-- Discounted state-action visitation weights $d^\pi_\nu(s, a) = (1 - \gamma) \sum_{t=0}^\infty
\gamma^t \mathbb{P}_\nu(s(t) = s, a(t) = a \mid \pi)$. -/
def stateActionVisitation (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) : ℝ :=
  let μ₁ : GlobalState S → ℝ := fun s' ↦
    ∑ s : GlobalState S, ∑ a : GlobalAction A,
      (ν (s, a)).toReal * (globalTrans P s a s').toReal
  (1 - γ) * ((ν sa).toReal +
    γ * ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁ μ₁ (globalPolicy π) sa.1 *
      (globalPolicy π sa.1 sa.2).toReal)

/-- Definitional unfolding of `stateActionVisitation`. -/
lemma stateActionVisitation_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) :
    stateActionVisitation P hγ₀ hγ₁ π ν sa =
      (1 - γ) * ((ν sa).toReal +
        γ * ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁
          (fun s' ↦ ∑ s : GlobalState S, ∑ a : GlobalAction A,
            (ν (s, a)).toReal * (globalTrans P s a s').toReal)
          (globalPolicy π) sa.1 *
        (globalPolicy π sa.1 sa.2).toReal) := by rfl

/-- Lower bound $(1 - \gamma)\nu(s, a) \le d^\pi_\nu(s, a)$ used in the concentrability bound of
Theorem 9. -/
lemma one_sub_mul_le_stateActionVisitation (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (ν : PMF (GlobalState S × GlobalAction A))
    (sa : GlobalState S × GlobalAction A) :
    (1 - γ) * (ν sa).toReal ≤ stateActionVisitation P hγ₀ hγ₁ π ν sa := by
  rw [stateActionVisitation_def]
  have hμ₁ : ∀ s', 0 ≤ ∑ s : GlobalState S, ∑ a : GlobalAction A,
      (ν (s, a)).toReal * (globalTrans P s a s').toReal := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hocc := ProbabilityTheory.stateOccupancy_nonneg (globalTrans P) hγ₀ hγ₁ hμ₁
    (globalPolicy π) sa.1
  have hγpos : 0 ≤ 1 - γ := sub_nonneg.mpr hγ₁.le
  have hterm : 0 ≤ γ * ProbabilityTheory.stateOccupancy (globalTrans P) hγ₀ hγ₁ _
      (globalPolicy π) sa.1 * (globalPolicy π sa.1 sa.2).toReal :=
    mul_nonneg (mul_nonneg hγ₀ hocc) ENNReal.toReal_nonneg
  nlinarith

end ValueAndVisitation

/-! ### Model Assumptions -/

section ModelAssumptions

/-- **Assumption 1** — Spatial decay of correlation for the transition
dynamics: $C \in \mathbb{R}^{K \times K}$ bounds single-agent total-variation sensitivity of
$P_i(\cdot \mid s, a)$ under perturbations at site $j$, with $\beta \ge 0$, $\rho \ge 0$,
$\rho \gamma < 1$, and $\sum_{j \in \mathcal{K}} e^{\beta d(k, j)} C_{kj} \le \rho$. -/
def DobrushinDynamicsAssm {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, MeasurableSpace (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (γ : ℝ) (C : K → K → ℝ) (β ρ : ℝ) : Prop :=
  (∀ i j, 0 ≤ C i j) ∧ 0 ≤ β ∧ 0 ≤ ρ ∧ ρ * γ < 1 ∧
  (∀ (i j : K) (s : GlobalState S) (a : GlobalAction A) (s'_j : S j) (a'_j : A j),
    ProbabilityTheory.probTvDist
      (P i s a).toMeasure
      (P i (ProbabilityTheory.updateCoord s j s'_j)
        (ProbabilityTheory.updateCoord a j a'_j)).toMeasure ≤ C i j) ∧
  (∀ k : K, ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * C k j ≤ ρ)

/-- Definitional unfolding of `DobrushinDynamicsAssm`. -/
lemma dobrushinDynamicsAssm_def {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, MeasurableSpace (S k)] {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (γ : ℝ) (C : K → K → ℝ) (β ρ : ℝ) :
    DobrushinDynamicsAssm G P γ C β ρ =
      ((∀ i j, 0 ≤ C i j) ∧ 0 ≤ β ∧ 0 ≤ ρ ∧ ρ * γ < 1 ∧
      (∀ (i j : K) (s : GlobalState S) (a : GlobalAction A) (s'_j : S j) (a'_j : A j),
        ProbabilityTheory.probTvDist
          (P i s a).toMeasure
          (P i (ProbabilityTheory.updateCoord s j s'_j)
            (ProbabilityTheory.updateCoord a j a'_j)).toMeasure ≤ C i j) ∧
      (∀ k : K, ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * C k j ≤ ρ)) := by rfl

/-- **Assumption 2** — Spatial decay of correlation for the policy:
for every $k \in \mathcal{K}$, $r \in \mathbb{N}$, and global states $s, \widetilde{s}$ agreeing
on $N^r_k$, $d_{\mathrm{TV}}(\pi_k(\cdot \mid s), \pi_k(\cdot \mid \widetilde{s})) \le
\xi e^{-\beta r}$. -/
def DobrushinPolicyAssm {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, MeasurableSpace (A k)]
    (π : ∀ k, GlobalState S → PMF (A k)) (β ξ : ℝ) : Prop :=
  0 ≤ ξ ∧ 0 ≤ β ∧
  ∀ (k : K) (r : ℕ) (s s' : GlobalState S),
    (∀ j ∈ ball G k r, s j = s' j) →
    ProbabilityTheory.probTvDist (π k s).toMeasure (π k s').toMeasure ≤
      ξ * Real.exp (-β * (r : ℝ))

/-- Definitional unfolding of `DobrushinPolicyAssm`. -/
lemma dobrushinPolicyAssm_def {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, MeasurableSpace (A k)]
    (π : ∀ k, GlobalState S → PMF (A k)) (β ξ : ℝ) :
    DobrushinPolicyAssm G π β ξ =
      (0 ≤ ξ ∧ 0 ≤ β ∧
      ∀ (k : K) (r : ℕ) (s s' : GlobalState S),
        (∀ j ∈ ball G k r, s j = s' j) →
        ProbabilityTheory.probTvDist (π k s).toMeasure (π k s').toMeasure ≤
          ξ * Real.exp (-β * (r : ℝ))) := by rfl

/-- **Assumption 3** — Local policy parameter structure at radius $r$:
when the parameter coordinates of agent $k$ outside $N^r_k$ vanish (`isZeroOutside k θ_k`),
both the local policy $\pi_{\theta_k}(a_k \mid s)$ and its local score gradient
$\nabla_{(\theta_k)_{N^r_k}} \log \pi_{\theta_k}(a_k \mid s)$ depend on $s$ only through
$s_{N^r_k}$. -/
def LocalPolicyAssm {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {Θ : K → Type*} {V : K → Type*}
    (π : ∀ k, Θ k → GlobalState S → PMF (A k))
    (localGradLog : ∀ k, Θ k → GlobalState S → A k → V k)
    (isZeroOutside : ∀ k, Θ k → Prop) (r : ℕ) : Prop :=
  (∀ (k : K) (θ : ∀ j, Θ j), isZeroOutside k (θ k) →
    ∀ (s s' : GlobalState S), (∀ j ∈ ball G k r, s j = s' j) →
    π k (θ k) s = π k (θ k) s') ∧
  (∀ (k : K) (θ : ∀ j, Θ j), isZeroOutside k (θ k) →
    ∀ (s s' : GlobalState S) (a_k : A k), (∀ j ∈ ball G k r, s j = s' j) →
    localGradLog k (θ k) s a_k = localGradLog k (θ k) s' a_k)

/-- Definitional unfolding of `LocalPolicyAssm`. -/
lemma localPolicyAssm_def {K : Type*} [Fintype K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} {Θ : K → Type*} {V : K → Type*}
    (π : ∀ k, Θ k → GlobalState S → PMF (A k))
    (localGradLog : ∀ k, Θ k → GlobalState S → A k → V k)
    (isZeroOutside : ∀ k, Θ k → Prop) (r : ℕ) :
    LocalPolicyAssm G π localGradLog isZeroOutside r =
      ((∀ (k : K) (θ : ∀ j, Θ j), isZeroOutside k (θ k) →
        ∀ (s s' : GlobalState S), (∀ j ∈ ball G k r, s j = s' j) →
        π k (θ k) s = π k (θ k) s') ∧
      (∀ (k : K) (θ : ∀ j, Θ j), isZeroOutside k (θ k) →
        ∀ (s s' : GlobalState S) (a_k : A k), (∀ j ∈ ball G k r, s j = s' j) →
        localGradLog k (θ k) s a_k = localGradLog k (θ k) s' a_k)) := by rfl

/-- **Definition 4 (Q-function exponential decay, Assumption 7 `\label{ass:exp}`)** — The
$(c, \psi)$-exponential decay property holds for the Q-functions $Q^\pi_k$ if
$|Q^\pi_k(s, a) - Q^\pi_k(\widetilde{s}, \widetilde{a})| \le c \psi^{r+1}$ whenever $(s, a)$ and
$(\widetilde{s}, \widetilde{a})$ agree on $N^r_k$. -/
def QExpDecayProp {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (c ψ : ℝ) : Prop :=
  ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
    (∀ j ∈ ball G k rad, s j = s' j) →
    (∀ j ∈ ball G k rad, a j = a' j) →
    |localQ P r_rew hγ₀ hγ₁ π k s a - localQ P r_rew hγ₀ hγ₁ π k s' a'| ≤ c * ψ ^ (rad + 1)

/-- Definitional unfolding of `QExpDecayProp`. -/
lemma qExpDecayProp_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (c ψ : ℝ) :
    QExpDecayProp G P r_rew hγ₀ hγ₁ π c ψ =
      ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
        (∀ j ∈ ball G k rad, s j = s' j) →
        (∀ j ∈ ball G k rad, a j = a' j) →
        |localQ P r_rew hγ₀ hγ₁ π k s a - localQ P r_rew hγ₀ hγ₁ π k s' a'| ≤
          c * ψ ^ (rad + 1) := by rfl

/-- **Definition 5 (value-function exponential decay, Assumption 7 `\label{ass:exp}`)** — The
$(c', \phi)$-exponential decay property holds for the value functions $V^\pi_k$ if
$|V^\pi_k(s) - V^\pi_k(\widetilde{s})| \le c' \phi^{r+1}$ whenever $s$ and $\widetilde{s}$ agree
on $N^r_k$. -/
def VExpDecayProp {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (c' φ : ℝ) : Prop :=
  ∀ (k : K) (rad : ℕ) (s s' : GlobalState S),
    (∀ j ∈ ball G k rad, s j = s' j) →
    |localValue P r_rew hγ₀ hγ₁ π k s - localValue P r_rew hγ₀ hγ₁ π k s'| ≤
      c' * φ ^ (rad + 1)

/-- Definitional unfolding of `VExpDecayProp`. -/
lemma vExpDecayProp_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (c' φ : ℝ) :
    VExpDecayProp G P r_rew hγ₀ hγ₁ π c' φ =
      ∀ (k : K) (rad : ℕ) (s s' : GlobalState S),
        (∀ j ∈ ball G k rad, s j = s' j) →
        |localValue P r_rew hγ₀ hγ₁ π k s - localValue P r_rew hγ₀ hγ₁ π k s'| ≤
          c' * φ ^ (rad + 1) := by rfl

/-- **Assumption 16** — Minimum action influence on optimal Q-values:
for every agent $k$ and state $s$, any action $\widetilde{a}$ whose $k$-th component is not
optimal for $Q^\star_k(s, \cdot)$ suffers a suboptimality gap of at least $R > 0$. -/
def MinInfluenceAssm {K : Type*} {S : K → Type*} {A : K → Type*}
    (Q_star : K → GlobalState S → GlobalAction A → ℝ) (R : ℝ) : Prop :=
  0 < R ∧ ∀ (k : K) (s : GlobalState S) (a a' : GlobalAction A),
    (∀ b : GlobalAction A, Q_star k s b ≤ Q_star k s a) →
    (¬ ∃ b : GlobalAction A, b k = a' k ∧ ∀ c : GlobalAction A, Q_star k s c ≤ Q_star k s b) →
    R ≤ |Q_star k s a - Q_star k s a'|

/-- Definitional unfolding of `MinInfluenceAssm`. -/
lemma minInfluenceAssm_def {K : Type*} {S : K → Type*} {A : K → Type*}
    (Q_star : K → GlobalState S → GlobalAction A → ℝ) (R : ℝ) :
    MinInfluenceAssm Q_star R =
      (0 < R ∧ ∀ (k : K) (s : GlobalState S) (a a' : GlobalAction A),
        (∀ b : GlobalAction A, Q_star k s b ≤ Q_star k s a) →
        (¬ ∃ b : GlobalAction A, b k = a' k ∧
          ∀ c : GlobalAction A, Q_star k s c ≤ Q_star k s b) →
        R ≤ |Q_star k s a - Q_star k s a'|) := by rfl

end ModelAssumptions

/-! ### Orthogonal Parameter Projections, Localized Losses, and Decentralized NPG Updates -/

section DecentralizedNPGDefs

/-- Orthogonal coordinate-block projection `(v)_I` on `EuclideanSpace ℝ (Fin d)` zeroing out
coordinates outside `I` (modeling $(\theta_k)_{N^r_k}$ for `I` and $(\theta_k)_{N^r_{-k}}$ for
`Iᶜ`). -/
def restrictCoords {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ if i ∈ I then v.ofLp i else 0

/-- Coordinate evaluation of `restrictCoords I v`. -/
@[simp, grind =]
lemma restrictCoords_ofLp_apply {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (restrictCoords I v).ofLp i = if i ∈ I then v.ofLp i else 0 := by rfl

/-- `restrictCoords` preserves addition. -/
@[simp]
lemma restrictCoords_add {d : ℕ} (I : Finset (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    restrictCoords I (u + v) = restrictCoords I u + restrictCoords I v := by
  ext i
  simp [ite_add_zero]

/-- `restrictCoords` preserves scalar multiplication. -/
@[simp]
lemma restrictCoords_smul {d : ℕ} (I : Finset (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    restrictCoords I (c • v) = c • restrictCoords I v := by
  ext i
  simp [mul_ite]

/-- `restrictCoords` maps `0` to `0`. -/
@[simp]
lemma restrictCoords_zero {d : ℕ} (I : Finset (Fin d)) :
    restrictCoords I (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i
  simp

/-- `restrictCoords` is idempotent. -/
@[simp]
lemma restrictCoords_idem {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    restrictCoords I (restrictCoords I v) = restrictCoords I v := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Orthogonal decomposition `v = (v)_I + (v)_{Iᶜ}`. -/
lemma restrictCoords_add_compl {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    restrictCoords I v + restrictCoords Iᶜ v = v := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Self-adjointness of `restrictCoords`: `⟪restrictCoords I u, v⟫ = ⟪restrictCoords I u,
restrictCoords I v⟫`. -/
lemma inner_restrictCoords_left {d : ℕ} (I : Finset (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (restrictCoords I u) v = inner ℝ (restrictCoords I u) (restrictCoords I v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I <;> simp [hi]

/-- Symmetry of `restrictCoords` in the inner product. -/
lemma inner_restrictCoords_right {d : ℕ} (I : Finset (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u (restrictCoords I v) = inner ℝ (restrictCoords I u) (restrictCoords I v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ I <;> simp [hi]

/-- Orthogonality between `(u)_I` and `(v)_{Iᶜ}`. -/
lemma inner_restrictCoords_compl_eq_zero {d : ℕ} (I : Finset (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (restrictCoords I u) (restrictCoords Iᶜ v) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i ∈ I <;> simp [hi]

/-- Inner-product decomposition `⟪u, v⟫ = ⟪(u)_I, (v)_I⟫ + ⟪(u)_{Iᶜ}, (v)_{Iᶜ}⟫`. -/
lemma inner_eq_restrictCoords_add_compl {d : ℕ} (I : Finset (Fin d))
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ u v =
      inner ℝ (restrictCoords I u) (restrictCoords I v) +
        inner ℝ (restrictCoords Iᶜ u) (restrictCoords Iᶜ v) := by
  conv_lhs => rw [← restrictCoords_add_compl I u, ← restrictCoords_add_compl I v]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_restrictCoords_compl_eq_zero,
    real_inner_comm (restrictCoords I v) (restrictCoords Iᶜ u),
    inner_restrictCoords_compl_eq_zero]
  ring

/-- Norm nonexpansiveness `‖(v)_I‖ ≤ ‖v‖` of coordinate restriction. -/
lemma norm_restrictCoords_le {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖restrictCoords I v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : i ∈ I <;> simp [hi, sq_nonneg]

/-- Localized value function $\widetilde{V}^\pi_k(s_{N^r_k}) = \mathbb{E}_{s'_{N^r_{-k}} \sim
\mu_{\mathrm{ref}}}[V^\pi_k(\mathrm{sp}_{N^r_k}(s, s'))]$ obtained by averaging over coordinates
outside $N^r_k$ against a reference distribution $\mu_{\mathrm{ref}}$. -/
def localizedValue {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (k : K) (s : GlobalState S) : ℝ :=
  ∑ s' : GlobalState S, (μ_ref s').toReal *
    localValue P r_rew hγ₀ hγ₁ π k (ProbabilityTheory.spliceConfig (ball G k rad) s s')

/-- Definitional unfolding of `localizedValue`. -/
lemma localizedValue_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (k : K) (s : GlobalState S) :
    localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s =
      ∑ s' : GlobalState S, (μ_ref s').toReal *
        localValue P r_rew hγ₀ hγ₁ π k (ProbabilityTheory.spliceConfig (ball G k rad) s s') := by
  rfl

/-- Localized Q-function $\widetilde{Q}^\pi_k(s_{N^r_k}, a_{N^r_k}) = \mathbb{E}_{(s', a') \sim
\nu_{\mathrm{ref}}}[Q^\pi_k(\mathrm{sp}_{N^r_k}(s, s'), \mathrm{sp}_{N^r_k}(a, a'))]$ obtained
by averaging over coordinates outside $N^r_k$ against a reference distribution
$\nu_{\mathrm{ref}}$. -/
def localizedQ {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
    localQ P r_rew hγ₀ hγ₁ π k
      (ProbabilityTheory.spliceConfig (ball G k rad) s sa'.1)
      (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2)

/-- Definitional unfolding of `localizedQ`. -/
lemma localizedQ_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν_ref : PMF (GlobalState S × GlobalAction A)) (k : K)
    (s : GlobalState S) (a : GlobalAction A) :
    localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a =
      ∑ sa' : GlobalState S × GlobalAction A, (ν_ref sa').toReal *
        localQ P r_rew hγ₀ hγ₁ π k
          (ProbabilityTheory.spliceConfig (ball G k rad) s sa'.1)
          (ProbabilityTheory.spliceConfig (ball G k rad) a sa'.2) := by rfl

/-- Localized advantage function
$\widetilde{A}^\pi_k(s_{N^r_k}, a_{N^r_k}) = \widetilde{Q}^\pi_k(s_{N^r_k}, a_{N^r_k}) -
\widetilde{V}^\pi_k(s_{N^r_k})$. -/
def localizedAdvantage {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a -
    localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s

/-- Definitional unfolding of `localizedAdvantage`. -/
lemma localizedAdvantage_def {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a =
      localizedQ G P r_rew hγ₀ hγ₁ π rad ν_ref k s a -
        localizedValue G P r_rew hγ₀ hγ₁ π rad μ_ref k s := by rfl

/-- `localizedAdvantage` depends on `(s, a)` only through `(s_{N^r_k}, a_{N^r_k})`. -/
lemma localizedAdvantage_congr {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (k : K) {s s' : GlobalState S} {a a' : GlobalAction A}
    (hs : ∀ j ∈ ball G k rad, s j = s' j) (ha : ∀ j ∈ ball G k rad, a j = a' j) :
    localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s a =
      localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref k s' a' := by
  have hsp_s : ∀ u : GlobalState S,
      ProbabilityTheory.spliceConfig (ball G k rad) s u =
        ProbabilityTheory.spliceConfig (ball G k rad) s' u := fun u ↦ by
    ext j
    by_cases hj : j ∈ ball G k rad
    · simp [hj, hs j hj]
    · simp [hj]
  have hsp_a : ∀ b : GlobalAction A,
      ProbabilityTheory.spliceConfig (ball G k rad) a b =
        ProbabilityTheory.spliceConfig (ball G k rad) a' b := fun b ↦ by
    ext j
    by_cases hj : j ∈ ball G k rad
    · simp [hj, ha j hj]
    · simp [hj]
  simp only [localizedAdvantage_def, localizedQ_def, localizedValue_def, hsp_s, hsp_a]

/-- Localized per-agent least-squares regression loss (Equation `\eqref{eq:loss}`):
$\widetilde{L}^r_k(w, \theta, d) = \mathbb{E}_{s, a \sim d}[(\widetilde{A}^\pi_k(s, a) -
\langle g_k(\theta, s, a_k), w \rangle)^2]$. -/
def localizedLoss {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    dist_sa (s, a) * (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) w) ^ 2

/-- Definitional unfolding of `localizedLoss`. -/
lemma localizedLoss_def {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_tilde : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) :
    localizedLoss A_tilde gradLogLocal dist_sa k w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) w) ^ 2 := by rfl

/-- Non-localized per-agent least-squares regression loss $L_k(w, \theta, d) =
\mathbb{E}_{s, a \sim d}[(A^\pi_k(s, a) -
\langle g_k^{\mathrm{full}}(\theta, s, a_k), w \rangle)^2]$ from Appendix G. -/
def fullAgentLoss {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_full : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogFull : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    dist_sa (s, a) * (A_full k s a - inner ℝ (gradLogFull k s (a k)) w) ^ 2

/-- Definitional unfolding of `fullAgentLoss`. -/
lemma fullAgentLoss_def {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (A_full : K → GlobalState S → GlobalAction A → ℝ)
    (gradLogFull : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) :
    fullAgentLoss A_full gradLogFull dist_sa k w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (A_full k s a - inner ℝ (gradLogFull k s (a k)) w) ^ 2 := by rfl

/-- Centralized network-wide NPG least-squares regression loss (Section 3, Equation
`\eqref{eq:min}`): $L(w, \theta, d) = \mathbb{E}_{s, a \sim d}[(A^{\pi_\theta}(s, a) -
\langle \nabla_\theta \log \pi_\theta(a \mid s), w \rangle)^2]$. -/
def centralizedLoss {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_glob : GlobalState S → GlobalAction A → ℝ)
    (gradLogGlob : GlobalState S → GlobalAction A → E)
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (w : E) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    dist_sa (s, a) * (A_glob s a - inner ℝ (gradLogGlob s a) w) ^ 2

/-- Definitional unfolding of `centralizedLoss`. -/
lemma centralizedLoss_def {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A_glob : GlobalState S → GlobalAction A → ℝ)
    (gradLogGlob : GlobalState S → GlobalAction A → E)
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (w : E) :
    centralizedLoss A_glob gradLogGlob dist_sa w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (A_glob s a - inner ℝ (gradLogGlob s a) w) ^ 2 := by rfl

/-- Quadratic form $w^\top \Sigma_{d, k}^\theta w = \mathbb{E}_{s, a \sim d}
[\langle g_k(\theta, s, a_k), w \rangle^2]$ associated with the local score covariance matrix
$\Sigma_{d, k}^\theta$ in Theorem 9. -/
def localScoreCovQuad {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ s : GlobalState S, ∑ a : GlobalAction A,
    dist_sa (s, a) * (inner ℝ (gradLogLocal k s (a k)) w) ^ 2

/-- Definitional unfolding of `localScoreCovQuad`. -/
lemma localScoreCovQuad_def {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (dist_sa : GlobalState S × GlobalAction A → ℝ)
    (k : K) (w : EuclideanSpace ℝ (Fin d)) :
    localScoreCovQuad gradLogLocal dist_sa k w =
      ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (inner ℝ (gradLogLocal k s (a k)) w) ^ 2 := by rfl

/-- Decentralized Natural Policy Gradient parameter update step (Algorithm `\ref{alg:npg}`):
$\theta^{(t+1)}_k = \theta^{(t)}_k + \frac{\eta}{1 - \gamma} w^{(t)}_k$. -/
def decentralizedNPGStep {K : Type*} {d : ℕ} (η γ : ℝ)
    (θ w : K → EuclideanSpace ℝ (Fin d)) (k : K) : EuclideanSpace ℝ (Fin d) :=
  θ k + (η / (1 - γ)) • w k

/-- Definitional unfolding of `decentralizedNPGStep`. -/
lemma decentralizedNPGStep_def {K : Type*} {d : ℕ} (η γ : ℝ)
    (θ w : K → EuclideanSpace ℝ (Fin d)) (k : K) :
    decentralizedNPGStep η γ θ w k = θ k + (η / (1 - γ)) • w k := by rfl

/-- `decentralizedNPGStep` preserves vanishing coordinates outside $N^r_k$ whenever the update
direction `w k` vanishes outside `activeCoords k`. -/
lemma restrictCoords_compl_decentralizedNPGStep_eq_zero {K : Type*} {d : ℕ} (η γ : ℝ)
    (activeCoords : K → Finset (Fin d))
    {θ w : K → EuclideanSpace ℝ (Fin d)} {k : K}
    (hθ : restrictCoords (activeCoords k)ᶜ (θ k) = 0)
    (hw : restrictCoords (activeCoords k)ᶜ (w k) = 0) :
    restrictCoords (activeCoords k)ᶜ (decentralizedNPGStep η γ θ w k) = 0 := by
  rw [decentralizedNPGStep_def, restrictCoords_add, restrictCoords_smul, hθ, hw, smul_zero,
    add_zero]

end DecentralizedNPGDefs

end Papers.arxiv_2109_11692
