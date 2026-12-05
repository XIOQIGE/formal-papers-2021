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

public import Papers.arxiv_2109_11692.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Independent-Agent Decoupling and Fisher Score Identities

Formalizes the value, Q-function, advantage, marginalization, and Fisher score decoupling identities
from Section 3.1 Remark 8 and Appendix D of Alfano
and Rebeschini (2021), *Dimension-Free Rates for Natural Policy Gradient in Multi-Agent
Reinforcement Learning* (`arXiv:2109.11692v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_11692.IsIndependentAgents`, `sum_prodPMF_smul_eval`,
  `sum_prodPMF_mul_eval`, `sum_pmf_mul_eval`: independent local transition/policy predicate and
  coordinate marginalization lemmas on `ProbabilityTheory.prodPMF` and arbitrary `PMF`s.
- `Papers.arxiv_2109_11692.singleAgentQ`, `singleAgentAdvantage`, `expectedSingleAgentValue`,
  `independentAgents_localValue_eq`, `independentAgents_localQ_eq`,
  `independentAgents_localAdvantage_eq`, `independentAgents_expectedGlobalValue_eq`,
  `independentAgents_expectedGlobalValue_prodPMF_eq`: Bellman decoupling of value, Q, advantage,
  and expected global value over any global initial distribution `ρ : PMF (GlobalState S)`.
- `Papers.arxiv_2109_11692.marginalStateWeight`, `marginalStateWeight_pmf_apply`: state-marginal
  weights and pushforward PMF equivalence.
- `Papers.arxiv_2109_11692.differentiable_expected_score_eq_zero`,
  `differentiable_log_expected_score_eq_zero`, `softmax_expected_score_eq_zero`: Fisher score
  zero-expectation identities on real Hilbert spaces and Boltzmann–Gibbs policies.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`), Section 3.1
Remark 8 and Appendix D.

## Formalization Notes

None in the value decoupling identities themselves; see `IndependentAgentsLoss.lean`,
`IndependentAgentsConvergence.lean`, and `README.md#formalization-notes` for Appendix D block
gradient scaling and convergence proof clarifications.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

section IndependentAgents

/-- **Section 3.1 / Appendix D**: completely
independent agents whose local transition kernels $P_k(s'_k \mid s, a) =
P_{\mathrm{ind}, k}(s'_k \mid s_k, a_k)$ and local policies $\pi_k(a_k \mid s) =
\pi_{\mathrm{ind}, k}(a_k \mid s_k)$ depend only on each agent's own state and action. -/
def IsIndependentAgents {K : Type*} {S : K → Type*} {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (P_ind : ∀ k, S k → A k → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (π_ind : ∀ k, S k → PMF (A k)) : Prop :=
  (∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k)) ∧
  (∀ (k : K) (s : GlobalState S), π k s = π_ind k (s k))

/-- Definitional unfolding of `IsIndependentAgents`. -/
lemma isIndependentAgents_def {K : Type*} {S : K → Type*} {A : K → Type*}
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (P_ind : ∀ k, S k → A k → PMF (S k))
    (π : ∀ k, GlobalState S → PMF (A k))
    (π_ind : ∀ k, S k → PMF (A k)) :
    IsIndependentAgents P P_ind π π_ind =
      ((∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k)) ∧
        (∀ (k : K) (s : GlobalState S), π k s = π_ind k (s k))) := by rfl

/-- Characterization of `IsIndependentAgents`. -/
@[simp, grind =]
lemma isIndependentAgents_iff {K : Type*} {S : K → Type*} {A : K → Type*}
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)} :
    IsIndependentAgents P P_ind π π_ind ↔
      (∀ (k : K) (s : GlobalState S) (a : GlobalAction A), P k s a = P_ind k (s k) (a k)) ∧
      (∀ (k : K) (s : GlobalState S), π k s = π_ind k (s k)) := by rfl

/-- Coordinate splitting equivalence isolating coordinate `k` from all `j ≠ k`. -/
def splitCoordEquiv {K : Type*} [DecidableEq K] (X : K → Type*) (k : K) :
    X k × (∀ j : {j // j ≠ k}, X j.1) ≃ ∀ j, X j where
  toFun p j := if h : j = k then h ▸ p.1 else p.2 ⟨j, h⟩
  invFun x := (x k, fun j ↦ x j.1)
  left_inv p := by
    rcases p with ⟨y, z⟩
    ext j
    · simp
    · simp [j.2]
  right_inv x := by
    ext j
    by_cases h : j = k
    · subst h; simp
    · simp [h]

/-- Evaluating `splitCoordEquiv` at the isolated coordinate `k`. -/
@[simp]
lemma splitCoordEquiv_apply_self {K : Type*} [DecidableEq K] (X : K → Type*) (k : K)
    (y : X k) (z : ∀ j : {j // j ≠ k}, X j.1) :
    splitCoordEquiv X k (y, z) k = y := by
  simp [splitCoordEquiv]

/-- Evaluating `splitCoordEquiv` at a coordinate `j ≠ k`. -/
lemma splitCoordEquiv_apply_of_ne {K : Type*} [DecidableEq K] (X : K → Type*) {j k : K}
    (h : j ≠ k) (y : X k) (z : ∀ i : {i // i ≠ k}, X i.1) :
    splitCoordEquiv X k (y, z) j = z ⟨j, h⟩ := by
  simp [splitCoordEquiv, h]

/-- Marginalizing `ProbabilityTheory.prodPMF` against a module-valued function of coordinate `k`. -/
lemma sum_prodPMF_smul_eval {K : Type*} [Fintype K] [DecidableEq K]
    {X : K → Type*} [∀ j, Fintype (X j)]
    {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : ∀ j, PMF (X j)) (k : K) (g : X k → M) :
    ∑ x : ∀ j, X j, (ProbabilityTheory.prodPMF p x).toReal • g (x k) =
      ∑ y : X k, (p k y).toReal • g y := by
  let e := splitCoordEquiv X k
  rw [← Equiv.sum_comp e (fun x ↦ (ProbabilityTheory.prodPMF p x).toReal • g (x k)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hterm : ∀ z : ∀ j : {j // j ≠ k}, X j.1,
      (ProbabilityTheory.prodPMF p (e (y, z))).toReal • g (e (y, z) k) =
        (∏ j : {j // j ≠ k}, (p j.1 (z j)).toReal) • ((p k y).toReal • g y) := fun z ↦ by
    have hek : e (y, z) k = y := splitCoordEquiv_apply_self X k y z
    have hprod : (ProbabilityTheory.prodPMF p (e (y, z))).toReal =
        (p k y).toReal * ∏ j : {j // j ≠ k}, (p j.1 (z j)).toReal := by
      rw [ProbabilityTheory.toReal_prodPMF_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), hek]
      congr 1
      refine Finset.prod_bij (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun j hj ↦ ?_)
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      rw [splitCoordEquiv_apply_of_ne X hne y z]
    rw [hek, hprod, mul_comm, mul_smul]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum_rest :
      (∑ z : ∀ j : {j // j ≠ k}, X j.1, ∏ j : {j // j ≠ k}, (p j.1 (z j)).toReal) = 1 := by
    rw [← Fintype.prod_sum (fun (j : {j // j ≠ k}) (u : X j.1) ↦ (p j.1 u).toReal)]
    exact Finset.prod_eq_one fun j _ ↦ PMF.sum_toReal_eq_one (p j.1)
  rw [hsum_rest, one_smul]

/-- Marginalizing `ProbabilityTheory.prodPMF` against a real-valued function of coordinate `k`. -/
lemma sum_prodPMF_mul_eval {K : Type*} [Fintype K] [DecidableEq K]
    {X : K → Type*} [∀ j, Fintype (X j)]
    (p : ∀ j, PMF (X j)) (k : K) (g : X k → ℝ) :
    ∑ x : ∀ j, X j, (ProbabilityTheory.prodPMF p x).toReal * g (x k) =
      ∑ y : X k, (p k y).toReal * g y :=
  sum_prodPMF_smul_eval p k g

/-- Marginalizing any global state PMF `ρ : PMF (GlobalState S)` against a function of agent
`k`'s local state `s k`. -/
lemma sum_pmf_mul_eval {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ j, Fintype (S j)]
    (ρ : PMF (GlobalState S)) (k : K) (f : S k → ℝ) :
    ∑ s : GlobalState S, (ρ s).toReal * f (s k) =
      ∑ s_k : S k, ((ρ.map fun s ↦ s k) s_k).toReal * f s_k := by
  classical
  have hmap : ∀ s_k : S k, ((ρ.map fun s ↦ s k) s_k).toReal =
      ∑ s : GlobalState S, if s k = s_k then (ρ s).toReal else 0 := fun s_k ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun s _ ↦ by
      split_ifs; exacts [ρ.apply_ne_top s, ENNReal.zero_ne_top]]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases h : s k = s_k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (s k)]
  · simp
  · intro s_k _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ (s k)) h

/-- Single-agent Q-function $Q^{\pi_k}_k(s_k, a_k) = r_k(s_k, a_k) + \gamma \sum_{s'_k}
P_{\mathrm{ind}, k}(s'_k \mid s_k, a_k) V^{\pi_k}_k(s'_k)$. -/
def singleAgentQ {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (s_k : S_k) (a_k : A_k) : ℝ :=
  ProbabilityTheory.bellmanActionVal P_k r_k γ
    (ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k) s_k a_k

/-- Definitional unfolding of `singleAgentQ`. -/
lemma singleAgentQ_def {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (s_k : S_k) (a_k : A_k) :
    singleAgentQ P_k r_k hγ₀ hγ₁ π_k s_k a_k =
      ProbabilityTheory.bellmanActionVal P_k r_k γ
        (ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k) s_k a_k := by rfl

/-- Single-agent advantage function $A^{\pi_k}_k(s_k, a_k) = Q^{\pi_k}_k(s_k, a_k) -
V^{\pi_k}_k(s_k)$. -/
def singleAgentAdvantage {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (s_k : S_k) (a_k : A_k) : ℝ :=
  singleAgentQ P_k r_k hγ₀ hγ₁ π_k s_k a_k -
    ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k s_k

/-- Definitional unfolding of `singleAgentAdvantage`. -/
lemma singleAgentAdvantage_def {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (s_k : S_k) (a_k : A_k) :
    singleAgentAdvantage P_k r_k hγ₀ hγ₁ π_k s_k a_k =
      singleAgentQ P_k r_k hγ₀ hγ₁ π_k s_k a_k -
        ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k s_k := by rfl

/-- Single-agent expected value $V^{\pi_k}_k(\mu_k) = \mathbb{E}_{s_k \sim \mu_k}
[V^{\pi_k}_k(s_k)]$. -/
def expectedSingleAgentValue {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (μ_k : PMF S_k) : ℝ :=
  ∑ s_k : S_k, (μ_k s_k).toReal * ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k s_k

/-- Definitional unfolding of `expectedSingleAgentValue`. -/
lemma expectedSingleAgentValue_def {S_k A_k : Type*} [Fintype S_k] [Fintype A_k]
    (P_k : S_k → A_k → PMF S_k) (r_k : S_k → A_k → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_k : S_k → PMF A_k) (μ_k : PMF S_k) :
    expectedSingleAgentValue P_k r_k hγ₀ hγ₁ π_k μ_k =
      ∑ s_k : S_k, (μ_k s_k).toReal *
        ProbabilityTheory.randPolicyValue P_k r_k hγ₀ hγ₁ π_k s_k := by rfl

/-- **Appendix D, value decoupling**: under `IsIndependentAgents`, the
local value function `localValue P r hγ₀ hγ₁ π k s` coincides with the single-agent MDP value
`ProbabilityTheory.randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k)`. -/
theorem independentAgents_localValue_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)}
    (hind : IsIndependentAgents P P_ind π π_ind)
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) :
    localValue P r hγ₀ hγ₁ π k s =
      ProbabilityTheory.randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k) := by
  let v_k := ProbabilityTheory.randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k)
  let v : GlobalState S → ℝ := fun s' ↦ v_k (s' k)
  have hfp :
      ProbabilityTheory.randPolicyBellmanOp
          (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) γ (globalPolicy π) v = v := by
    ext s'
    rw [randPolicyBellmanOp_apply]
    have hq : ∀ a' : GlobalAction A,
        ProbabilityTheory.bellmanActionVal
            (globalTrans P) (fun s'' a'' ↦ r k (s'' k) (a'' k)) γ v s' a' =
          ProbabilityTheory.bellmanActionVal (P_ind k) (r k) γ v_k (s' k) (a' k) := fun a' ↦ by
      rw [bellmanActionVal_def, bellmanActionVal_def, globalTrans_def,
        sum_prodPMF_mul_eval (fun j ↦ P j s' a') k v_k, hind.1 k s' a']
    simp_rw [hq]
    rw [globalPolicy_def, sum_prodPMF_mul_eval (fun j ↦ π j s') k
      (fun a_k ↦ ProbabilityTheory.bellmanActionVal (P_ind k) (r k) γ v_k (s' k) a_k),
      hind.2 k s']
    have hfp_k := congr_fun
      (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k))
      (s' k)
    rw [randPolicyBellmanOp_apply] at hfp_k
    exact hfp_k
  rw [localValue_apply]
  exact (congr_fun
    (ProbabilityTheory.randPolicyValue_unique
      (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁ (globalPolicy π) hfp) s).symm

/-- **Appendix D, Q-function decoupling**: under `IsIndependentAgents`,
`localQ P r hγ₀ hγ₁ π k s a` coincides with `singleAgentQ (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k)
(a k)`. -/
theorem independentAgents_localQ_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)}
    (hind : IsIndependentAgents P P_ind π π_ind)
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    localQ P r hγ₀ hγ₁ π k s a =
      singleAgentQ (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k) (a k) := by
  rw [localQ_eq_add_sum, singleAgentQ_def, bellmanActionVal_def, globalTrans_def]
  have hv : ∀ s' : GlobalState S,
      localValue P r hγ₀ hγ₁ π k s' =
        ProbabilityTheory.randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s' k) :=
    independentAgents_localValue_eq hind r hγ₀ hγ₁ k
  simp_rw [hv]
  rw [sum_prodPMF_mul_eval (fun j ↦ P j s a) k _, hind.1 k s a]

/-- **Appendix D, advantage decoupling**: under `IsIndependentAgents`,
`localAdvantage P r hγ₀ hγ₁ π k s a` coincides with
`singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k) (a k)`. -/
theorem independentAgents_localAdvantage_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)}
    (hind : IsIndependentAgents P P_ind π π_ind)
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    localAdvantage P r hγ₀ hγ₁ π k s a =
      singleAgentAdvantage (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k) (a k) := by
  rw [localAdvantage_def, singleAgentAdvantage_def,
    independentAgents_localQ_eq hind r hγ₀ hγ₁ k s a,
    independentAgents_localValue_eq hind r hγ₀ hγ₁ k s]

/-- Under an arbitrary global initial state distribution `ρ : PMF (GlobalState S)` and
`IsIndependentAgents`, the expected global value is the average of single-agent expected values
evaluated on the marginal initial distributions `ρ.map (· k)`. -/
theorem independentAgents_expectedGlobalValue_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)}
    (hind : IsIndependentAgents P P_ind π π_ind)
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (ρ : PMF (GlobalState S)) :
    expectedGlobalValue P r hγ₀ hγ₁ π ρ =
      (1 / (Fintype.card K : ℝ)) *
        ∑ k : K, expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k)
          (ρ.map fun s ↦ s k) := by
  rw [expectedGlobalValue_def]
  simp_rw [globalValue_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : ∀ s : GlobalState S,
      (ρ s).toReal * ((1 / (Fintype.card K : ℝ)) * localValue P r hγ₀ hγ₁ π k s) =
        (1 / (Fintype.card K : ℝ)) *
          ((ρ s).toReal *
            ProbabilityTheory.randPolicyValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (s k)) :=
    fun s ↦ by rw [independentAgents_localValue_eq hind r hγ₀ hγ₁ k s]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_pmf_mul_eval ρ k _, ← expectedSingleAgentValue_def]

/-- Product-distribution specialization of `independentAgents_expectedGlobalValue_eq` for
`ProbabilityTheory.prodPMF μ_ind`. -/
theorem independentAgents_expectedGlobalValue_prodPMF_eq {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)] {A : K → Type*} [∀ k, Fintype (A k)]
    {P : ∀ k, GlobalState S → GlobalAction A → PMF (S k)}
    {P_ind : ∀ k, S k → A k → PMF (S k)}
    {π : ∀ k, GlobalState S → PMF (A k)}
    {π_ind : ∀ k, S k → PMF (A k)}
    (hind : IsIndependentAgents P P_ind π π_ind)
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (μ_ind : ∀ k, PMF (S k)) :
    expectedGlobalValue P r hγ₀ hγ₁ π (ProbabilityTheory.prodPMF μ_ind) =
      (1 / (Fintype.card K : ℝ)) *
        ∑ k : K, expectedSingleAgentValue (P_ind k) (r k) hγ₀ hγ₁ (π_ind k) (μ_ind k) := by
  rw [independentAgents_expectedGlobalValue_eq hind r hγ₀ hγ₁ (ProbabilityTheory.prodPMF μ_ind)]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ProbabilityTheory.map_eval_prodPMF μ_ind k]

/-- State marginal weights $d_{\nu, k}^\pi(s_k) = \sum_{s : s_k \text{ fixed}} d_\nu^\pi(s)$ of a
global state weight function $d_S$. -/
def marginalStateWeight {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    (d_S : GlobalState S → ℝ) (k : K) (s_k : S k) : ℝ := by
  classical
  exact Finset.univ.sum fun s : GlobalState S ↦ if s k = s_k then d_S s else 0

/-- Definitional unfolding of `marginalStateWeight`. -/
lemma marginalStateWeight_def {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    (d_S : GlobalState S → ℝ) (k : K) (s_k : S k) :
    marginalStateWeight d_S k s_k =
      @Finset.sum (GlobalState S) ℝ _ Finset.univ
        (fun s ↦ @ite ℝ (s k = s_k) (Classical.propDecidable _) (d_S s) 0) := by
  rfl

/-- For any PMF `ρ`, `marginalStateWeight (fun s ↦ (ρ s).toReal) k` equals the pushforward
marginal `(ρ.map (· k) ·).toReal`. -/
lemma marginalStateWeight_pmf_apply {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    (ρ : PMF (GlobalState S)) (k : K) (s_k : S k) :
    marginalStateWeight (fun s ↦ (ρ s).toReal) k s_k = ((ρ.map fun s ↦ s k) s_k).toReal := by
  classical
  rw [marginalStateWeight, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun s _ ↦ by split_ifs; exacts [ρ.apply_ne_top s, ENNReal.zero_ne_top]]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : s k = s_k
  · simp [h]
  · simp [h, Ne.symm h]

/-- Fisher score zero-expectation identity for any differentiable strictly positive parameterized
policy `π_k : E → PMF A_k` on a real Hilbert space `E`:
$\mathbb{E}_{a_k \sim \pi_{\theta_k}}[\nabla_\theta \log \pi_{\theta_k}(a_k)] = 0$. -/
theorem differentiable_expected_score_eq_zero {A_k E : Type*} [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (π_k : E → PMF A_k) (θ : E) (hpos : ∀ a_k : A_k, π_k θ a_k ≠ 0)
    (hdiff : ∀ a_k : A_k, DifferentiableAt ℝ (fun θ' ↦ (π_k θ' a_k).toReal) θ) :
    ∑ a_k : A_k, (π_k θ a_k).toReal •
      gradient (fun θ' ↦ Real.log ((π_k θ' a_k).toReal)) θ = 0 := by
  let p : A_k → E → ℝ := fun a_k θ' ↦ (π_k θ' a_k).toReal
  let g : A_k → E := fun a_k ↦ gradient (p a_k) θ
  have hlog_grad : ∀ a_k : A_k,
      gradient (fun θ' ↦ Real.log (p a_k θ')) θ = (p a_k θ)⁻¹ • g a_k := fun a_k ↦ by
    have hp_pos : 0 < p a_k θ := ENNReal.toReal_pos (hpos a_k) ((π_k θ).apply_ne_top a_k)
    have hfd_p : HasFDerivAt (p a_k) (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ) θ :=
      hasGradientAt_iff_hasFDerivAt.mp (hdiff a_k).hasGradientAt
    have hfd_log : HasFDerivAt (fun θ' ↦ Real.log (p a_k θ'))
        ((p a_k θ)⁻¹ • (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ)) θ :=
      hfd_p.log hp_pos.ne'
    have hdual : ((p a_k θ)⁻¹ • (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ)) =
        (InnerProductSpace.toDual ℝ E ((p a_k θ)⁻¹ • g a_k) : E →L[ℝ] ℝ) := by
      ext v
      simp [InnerProductSpace.toDual_apply_apply]
    rw [hdual, ← hasGradientAt_iff_hasFDerivAt] at hfd_log
    exact hfd_log.gradient
  have hterm : ∀ a_k : A_k,
      (p a_k θ) • gradient (fun θ' ↦ Real.log (p a_k θ')) θ = g a_k := fun a_k ↦ by
    have hp_pos : 0 < p a_k θ := ENNReal.toReal_pos (hpos a_k) ((π_k θ).apply_ne_top a_k)
    rw [hlog_grad a_k, smul_smul, mul_inv_cancel₀ hp_pos.ne', one_smul]
  change ∑ a_k : A_k, p a_k θ • gradient (fun θ' ↦ Real.log (p a_k θ')) θ = 0
  simp_rw [hterm]
  have hsum_fd : HasFDerivAt (fun θ' : E ↦ ∑ a_k : A_k, p a_k θ')
      (∑ a_k : A_k, (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ)) θ :=
    HasFDerivAt.fun_sum fun a_k _ ↦ hasGradientAt_iff_hasFDerivAt.mp (hdiff a_k).hasGradientAt
  have hconst_fd : HasFDerivAt (fun θ' : E ↦ ∑ a_k : A_k, p a_k θ') (0 : E →L[ℝ] ℝ) θ := by
    have h1 : (fun θ' : E ↦ ∑ a_k : A_k, p a_k θ') = fun _ ↦ (1 : ℝ) := by
      ext θ'; exact PMF.sum_toReal_eq_one (π_k θ')
    rw [h1]; exact hasFDerivAt_const (1 : ℝ) θ
  have hzero : (∑ a_k : A_k, (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ)) = 0 :=
    hsum_fd.unique hconst_fd
  have hdual_sum : (∑ a_k : A_k, (InnerProductSpace.toDual ℝ E (g a_k) : E →L[ℝ] ℝ)) =
      (InnerProductSpace.toDual ℝ E (∑ a_k : A_k, g a_k) : E →L[ℝ] ℝ) := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  rw [hdual_sum] at hzero
  have hnorm_sq : inner ℝ (∑ a_k : A_k, g a_k) (∑ a_k : A_k, g a_k) = 0 := by
    change (InnerProductSpace.toDual ℝ E (∑ a_k : A_k, g a_k) : E →L[ℝ] ℝ)
      (∑ a_k : A_k, g a_k) = 0
    rw [hzero, zero_apply]
  exact inner_self_eq_zero.mp hnorm_sq

/-- Variant of `differentiable_expected_score_eq_zero` assuming positive `π_k` everywhere and
differentiability of `θ' ↦ Real.log ((π_k θ' a_k).toReal)`. -/
theorem differentiable_log_expected_score_eq_zero {A_k E : Type*} [Fintype A_k]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (π_k : E → PMF A_k) (θ : E) (hpos : ∀ (θ' : E) (a_k : A_k), π_k θ' a_k ≠ 0)
    (hdiff : ∀ a_k : A_k, DifferentiableAt ℝ (fun θ' ↦ Real.log ((π_k θ' a_k).toReal)) θ) :
    ∑ a_k : A_k, (π_k θ a_k).toReal •
      gradient (fun θ' ↦ Real.log ((π_k θ' a_k).toReal)) θ = 0 := by
  refine differentiable_expected_score_eq_zero π_k θ (hpos θ) fun a_k ↦ ?_
  have heq : (fun θ' ↦ (π_k θ' a_k).toReal) =
      fun θ' ↦ Real.exp (Real.log ((π_k θ' a_k).toReal)) := by
    ext θ'
    exact (Real.exp_log (ENNReal.toReal_pos (hpos θ' a_k) ((π_k θ').apply_ne_top a_k))).symm
  rw [heq]
  exact (hdiff a_k).exp

/-- Fisher score zero-expectation identity for any Boltzmann–Gibbs softmax policy:
$\mathbb{E}_{a_k \sim \pi_{\theta_k}(\cdot \mid s_k)}
[\nabla_{\theta_k} \log \pi_{\theta_k}(a_k \mid s_k)] = 0$. -/
lemma softmax_expected_score_eq_zero {A_k : Type*} [Fintype A_k] [Nonempty A_k] {d : ℕ}
    (f_k : A_k → ℝ) (φ_k : A_k → EuclideanSpace ℝ (Fin d)) :
    ∑ a_k : A_k,
      (ProbabilityTheory.gibbsPMF 1 f_k a_k).toReal •
        (φ_k a_k - ∑ a' : A_k, (ProbabilityTheory.gibbsPMF 1 f_k a').toReal • φ_k a') = 0 := by
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, PMF.sum_toReal_eq_one, one_smul,
    sub_self]

end IndependentAgents

end Papers.arxiv_2109_11692
