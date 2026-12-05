module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dilip Arumugam, Benjamin Van Roy, "The
   Value of Information When Deciding What to Learn", arXiv:2110.13973 (v1),
   https://arxiv.org/abs/2110.13973. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fin.Tuple.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite-Horizon Sequential Decision-Making and Target-Policy Distortion

Sequential decision-making environment, agent policy, finite-horizon Bellman value and optimal
value recursions, cumulative advantage sums, and target-policy squared-regret distortion for
`arXiv:2110.13973v1` (*The Value of Information When Deciding What to Learn*, Dilip Arumugam and
Benjamin Van Roy), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_13973.ActionObsHistory`, `Papers.arxiv_2110_13973.appendHistory`.
- `Papers.arxiv_2110_13973.SeqDecisionEnv`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.IsMarkovian`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.IsBandit`,
  `Papers.arxiv_2110_13973.SeqDecisionEnv.ofBandit`.
- `Papers.arxiv_2110_13973.AgentPolicy`, `Papers.arxiv_2110_13973.policyValueFrom`,
  `Papers.arxiv_2110_13973.policyQValueFrom`, `Papers.arxiv_2110_13973.expectedReturn`,
  `Papers.arxiv_2110_13973.optimalClassValue`.
- `Papers.arxiv_2110_13973.optimalValueFrom`, `Papers.arxiv_2110_13973.optimalQValueFrom`,
  `Papers.arxiv_2110_13973.expectedAdvantageSum`, `Papers.arxiv_2110_13973.rlPolicyDistortion`.

## Source correspondence

In `neurips_arxiv.tex` (`arXiv:2110.13973v1`):
- Section 2.1 (``, lines 140–147): `ActionObsHistory`, `appendHistory`,
  `SeqDecisionEnv`, `SeqDecisionEnv.IsMarkovian`, `SeqDecisionEnv.IsBandit`,
  `SeqDecisionEnv.ofBandit`, `AgentPolicy`, `policyValueFrom`, `policyQValueFrom`,
  `expectedReturn`, `optimalClassValue`.
- Section 2.4 (``, ``, lines 231–244):
  `optimalValueFrom`, `optimalQValueFrom`, `expectedAdvantageSum`, `rlPolicyDistortion`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Set

namespace Papers.arxiv_2110_13973

section SeqEnvBasic

variable {A O : Type*}

/-- Action-observation history $H_t = (A_0, O_1, \dots, A_{t-1}, O_t)$ of length `t`. -/
abbrev ActionObsHistory (A O : Type*) (t : ℕ) : Type _ := Fin t → A × O

/-- Append a single action-observation pair `(a, o)` to a length-`t` history. -/
def appendHistory {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    ActionObsHistory A O (t + 1) :=
  Fin.snoc h (a, o)

lemma appendHistory_def {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    appendHistory h a o = Fin.snoc h (a, o) := by rfl

@[simp, grind =]
theorem appendHistory_castSucc {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) (i : Fin t) :
    appendHistory h a o i.castSucc = h i := by
  simp [appendHistory]

@[simp, grind =]
theorem appendHistory_last {t : ℕ} (h : ActionObsHistory A O t) (a : A) (o : O) :
    appendHistory h a o (Fin.last t) = (a, o) := by
  simp [appendHistory]

/-- Sequential decision-making environment $\mathcal{E} = \langle \mathcal{A}, \mathcal{O},
\rho, r \rangle$ specifying history-conditioned next-observation distributions and rewards. -/
@[ext]
structure SeqDecisionEnv (A O : Type*) where
  /-- History-conditioned next-observation kernel $\rho(\cdot \mid H_t, A_t)$. -/
  obsKernel : (t : ℕ) → ActionObsHistory A O t → A → PMF O
  /-- Per-step reward function $r(H_t, A_t, O_{t+1})$. -/
  reward : (t : ℕ) → ActionObsHistory A O t → A → O → ℝ

/-- A sequential environment is Markovian when at every positive step `t + 1`, next-observation
laws and rewards depend on the history `h` only through the most recent observation `O_t`. -/
def SeqDecisionEnv.IsMarkovian (env : SeqDecisionEnv A O) : Prop :=
  ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
    (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
    ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
      ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o

lemma SeqDecisionEnv.isMarkovian_def (env : SeqDecisionEnv A O) :
    env.IsMarkovian =
      ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
        (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
        ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
          ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.isMarkovian_iff (env : SeqDecisionEnv A O) :
    env.IsMarkovian ↔
      ∀ (t : ℕ) (h₁ h₂ : ActionObsHistory A O (t + 1)),
        (h₁ (Fin.last t)).2 = (h₂ (Fin.last t)).2 →
        ∀ a : A, env.obsKernel (t + 1) h₁ a = env.obsKernel (t + 1) h₂ a ∧
          ∀ o : O, env.reward (t + 1) h₁ a o = env.reward (t + 1) h₂ a o := by rfl

/-- A sequential environment is a multi-armed bandit when next-observation laws and rewards
depend exclusively on the most recent action `A_t`, independent of time and history. -/
def SeqDecisionEnv.IsBandit (env : SeqDecisionEnv A O) : Prop :=
  ∃ (ν : A → PMF O) (r : A → O → ℝ),
    (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o)

lemma SeqDecisionEnv.isBandit_def (env : SeqDecisionEnv A O) :
    env.IsBandit =
      ∃ (ν : A → PMF O) (r : A → O → ℝ),
        (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o) := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.isBandit_iff (env : SeqDecisionEnv A O) :
    env.IsBandit ↔
      ∃ (ν : A → PMF O) (r : A → O → ℝ),
        (∀ t h a, env.obsKernel t h a = ν a) ∧ (∀ t h a o, env.reward t h a o = r a o) := by rfl

/-- Every stationary multi-armed bandit environment satisfies the Markovian property. -/
theorem SeqDecisionEnv.IsBandit.isMarkovian {env : SeqDecisionEnv A O} (hb : env.IsBandit) :
    env.IsMarkovian := by
  rcases hb with ⟨ν, r, hν, hr⟩
  intro t h₁ h₂ _ a
  exact ⟨by rw [hν, hν], fun o ↦ by rw [hr, hr]⟩

/-- Construct a stationary multi-armed bandit `SeqDecisionEnv` from an arm observation kernel
`ν : A → PMF O` and reward function `r : A → O → ℝ`. -/
def SeqDecisionEnv.ofBandit (ν : A → PMF O) (r : A → O → ℝ) : SeqDecisionEnv A O where
  obsKernel := fun _ _ a ↦ ν a
  reward := fun _ _ a o ↦ r a o

lemma SeqDecisionEnv.ofBandit_def (ν : A → PMF O) (r : A → O → ℝ) :
    SeqDecisionEnv.ofBandit ν r = ⟨fun _ _ a ↦ ν a, fun _ _ a o ↦ r a o⟩ := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.obsKernel_ofBandit (ν : A → PMF O) (r : A → O → ℝ) (t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    (SeqDecisionEnv.ofBandit ν r).obsKernel t h a = ν a := by rfl

@[simp, grind =]
theorem SeqDecisionEnv.reward_ofBandit (ν : A → PMF O) (r : A → O → ℝ) (t : ℕ)
    (h : ActionObsHistory A O t) (a : A) (o : O) :
    (SeqDecisionEnv.ofBandit ν r).reward t h a o = r a o := by rfl

/-- Any environment built via `SeqDecisionEnv.ofBandit` satisfies `SeqDecisionEnv.IsBandit`. -/
theorem SeqDecisionEnv.isBandit_ofBandit (ν : A → PMF O) (r : A → O → ℝ) :
    (SeqDecisionEnv.ofBandit ν r).IsBandit := by
  exact ⟨ν, r, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- History-dependent stochastic agent policy $\pi : \mathcal{H} \to \Delta(\mathcal{A})$. -/
abbrev AgentPolicy (A O : Type*) : Type _ := (t : ℕ) → ActionObsHistory A O t → PMF A

end SeqEnvBasic

section SeqPolicyEvaluation

variable {A O : Type*} [Fintype A] [Fintype O]

/-- Expected cumulative reward from step `t` at history `h` over `rem` remaining steps under
environment `env` and policy `π`. -/
def policyValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∑ a : A, (π t h a).toReal *
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem policyValueFrom_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (t : ℕ)
    (h : ActionObsHistory A O t) :
    policyValueFrom env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem policyValueFrom_succ (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    policyValueFrom env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal *
        ∑ o : O, (env.obsKernel t h a o).toReal *
          (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Action-value $Q^\pi(H_t, a)$ from step `t` with `rem` steps remaining after the immediate
transition. -/
def policyQValueFrom (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) : ℝ :=
  ∑ o : O, (env.obsKernel t h a o).toReal *
    (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o))

lemma policyQValueFrom_def (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    policyQValueFrom env π rem t h a =
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + policyValueFrom env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Bellman expectation relation expressing `policyValueFrom` at horizon `rem + 1` via
`policyQValueFrom`. -/
theorem policyValueFrom_succ_eq_sum_policyQValueFrom (env : SeqDecisionEnv A O)
    (π : AgentPolicy A O) (rem t : ℕ) (h : ActionObsHistory A O t) :
    policyValueFrom env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal * policyQValueFrom env π rem t h a := by rfl

/-- Finite-horizon expected return $\overline{V}^\pi = \mathbb{E}[\sum_{t=0}^{T-1} R_{t+1}
\mid \mathcal{E}]$ starting from the empty history `Fin.elim0`. -/
def expectedReturn (env : SeqDecisionEnv A O) (T : ℕ) (π : AgentPolicy A O) : ℝ :=
  policyValueFrom env π T 0 Fin.elim0

lemma expectedReturn_def (env : SeqDecisionEnv A O) (T : ℕ) (π : AgentPolicy A O) :
    expectedReturn env T π = policyValueFrom env π T 0 Fin.elim0 := by rfl

@[simp, grind =]
theorem expectedReturn_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    expectedReturn env 0 π = 0 := by rfl

/-- Optimal value $\overline{V}^\star = \sup_{\pi \in \Pi} \overline{V}^\pi$ over a policy class
`policyClass`. -/
def optimalClassValue (env : SeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (AgentPolicy A O)) : ℝ :=
  sSup (expectedReturn env T '' policyClass)

lemma optimalClassValue_def (env : SeqDecisionEnv A O) (T : ℕ)
    (policyClass : Set (AgentPolicy A O)) :
    optimalClassValue env T policyClass = sSup (expectedReturn env T '' policyClass) := by rfl

end SeqPolicyEvaluation

section SeqOptimalValue

variable {A O : Type*} [Fintype A] [Nonempty A] [Fintype O]

/-- Optimal finite-horizon value $V^\star(H_t)$ from step `t` with `rem` remaining steps, defined
by backward Bellman optimality induction. -/
def optimalValueFrom (env : SeqDecisionEnv A O) : (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    Finset.univ.sup' Finset.univ_nonempty fun a ↦
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem optimalValueFrom_zero (env : SeqDecisionEnv A O) (t : ℕ) (h : ActionObsHistory A O t) :
    optimalValueFrom env 0 t h = 0 := by rfl

@[simp, grind =]
theorem optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    optimalValueFrom env (rem + 1) t h =
      Finset.univ.sup' Finset.univ_nonempty fun a ↦
        ∑ o : O, (env.obsKernel t h a o).toReal *
          (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o)) := by rfl

/-- Optimal action-value $Q^\star(H_t, a)$ from step `t` with `rem` steps remaining after the
current transition. -/
def optimalQValueFrom (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (a : A) : ℝ :=
  ∑ o : O, (env.obsKernel t h a o).toReal *
    (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o))

lemma optimalQValueFrom_def (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (a : A) :
    optimalQValueFrom env rem t h a =
      ∑ o : O, (env.obsKernel t h a o).toReal *
        (env.reward t h a o + optimalValueFrom env rem (t + 1) (appendHistory h a o)) := by rfl

/-- Bellman optimality relation expressing `optimalValueFrom` at `rem + 1` as the maximum of
`optimalQValueFrom` over actions. -/
theorem optimalValueFrom_succ_eq_sup_optimalQValueFrom (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    optimalValueFrom env (rem + 1) t h =
      Finset.univ.sup' Finset.univ_nonempty (optimalQValueFrom env rem t h) := by rfl

/-- Every action's `optimalQValueFrom` is bounded above by `optimalValueFrom` at `rem + 1`. -/
theorem optimalQValueFrom_le_optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (a : A) :
    optimalQValueFrom env rem t h a ≤ optimalValueFrom env (rem + 1) t h := by
  rw [optimalValueFrom_succ_eq_sup_optimalQValueFrom]
  exact Finset.le_sup' (optimalQValueFrom env rem t h) (Finset.mem_univ a)

/-- Some action attains `optimalValueFrom env (rem + 1) t h`. -/
theorem exists_optimalQValueFrom_eq_optimalValueFrom_succ (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    ∃ a : A, optimalQValueFrom env rem t h a = optimalValueFrom env (rem + 1) t h := by
  rw [optimalValueFrom_succ_eq_sup_optimalQValueFrom]
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (optimalQValueFrom env rem t h)
  exact ⟨a, ha.symm⟩

/-- Expected cumulative suboptimality gap
$\mathbb{E}_\pi[\sum_{t'=t}^{t + \mathrm{rem} - 1} (V^\star(H_{t'}) - Q^\star(H_{t'}, A_{t'}))
\mid \mathcal{E}, H_t = h]$ along trajectories generated by `π` in `env`. -/
def expectedAdvantageSum (env : SeqDecisionEnv A O) (π : AgentPolicy A O) :
    (rem t : ℕ) → ActionObsHistory A O t → ℝ
  | 0, _, _ => 0
  | rem + 1, t, h =>
    ∑ a : A, (π t h a).toReal *
      ((optimalValueFrom env (rem + 1) t h - optimalQValueFrom env rem t h a) +
        ∑ o : O, (env.obsKernel t h a o).toReal *
          expectedAdvantageSum env π rem (t + 1) (appendHistory h a o))

@[simp, grind =]
theorem expectedAdvantageSum_zero (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (t : ℕ)
    (h : ActionObsHistory A O t) :
    expectedAdvantageSum env π 0 t h = 0 := by rfl

@[simp, grind =]
theorem expectedAdvantageSum_succ (env : SeqDecisionEnv A O) (π : AgentPolicy A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) :
    expectedAdvantageSum env π (rem + 1) t h =
      ∑ a : A, (π t h a).toReal *
        ((optimalValueFrom env (rem + 1) t h - optimalQValueFrom env rem t h a) +
          ∑ o : O, (env.obsKernel t h a o).toReal *
            expectedAdvantageSum env π rem (t + 1) (appendHistory h a o)) := by rfl

/-- Squared value-shortfall distortion $(V^\star(H_t) - V^{\pi_\chi}(H_t))^2$ of a target policy
`π_χ` in environment `env` at history `h` with `rem` steps remaining. -/
def rlPolicyDistortion (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) : ℝ :=
  (optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h) ^ 2

lemma rlPolicyDistortion_def (env : SeqDecisionEnv A O) (rem t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) :
    rlPolicyDistortion env rem t h π_χ =
      (optimalValueFrom env rem t h - policyValueFrom env π_χ rem t h) ^ 2 := by rfl

@[simp, grind =]
theorem rlPolicyDistortion_zero (env : SeqDecisionEnv A O) (t : ℕ) (h : ActionObsHistory A O t)
    (π_χ : AgentPolicy A O) :
    rlPolicyDistortion env 0 t h π_χ = 0 := by
  simp [rlPolicyDistortion]

/-- Reinforcement-learning policy distortion is always nonnegative. -/
theorem rlPolicyDistortion_nonneg (env : SeqDecisionEnv A O) (rem t : ℕ)
    (h : ActionObsHistory A O t) (π_χ : AgentPolicy A O) :
    0 ≤ rlPolicyDistortion env rem t h π_χ := by
  exact sq_nonneg _

end SeqOptimalValue

end Papers.arxiv_2110_13973

end

end
