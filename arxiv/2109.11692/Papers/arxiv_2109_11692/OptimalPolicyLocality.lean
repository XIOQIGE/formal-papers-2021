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

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exponential Decay and Neighborhood Locality for Optimal Policies

Formalization of Appendix C (`\label{app:ass}`: Lemma 15 `\label{lemma:4}` and Proposition 17
`\label{prop:optdecay}`) of Carlo Alfano and Patrick Rebeschini, *"Dimension-Free Rates for Natural
Policy Gradient in Multi-Agent Reinforcement Learning"* (`arXiv:2109.11692v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_11692.optLocalValue`, `Papers.arxiv_2109_11692.optLocalQ`,
  `Papers.arxiv_2109_11692.optLocalValue_eq_sup_optLocalQ`: Bellman-optimal local value and
  Q-functions on the factored multi-agent MDP via `ProbabilityTheory.optValue` and
  `ProbabilityTheory.bellmanActionVal`.
- `Papers.arxiv_2109_11692.optVExpDecay_of_qExpDecay`,
  `Papers.arxiv_2109_11692.optLocalValue_expDecay_of_optLocalQ_expDecay`,
  `Papers.arxiv_2109_11692.vExpDecay_of_qExpDecay_of_localGreedy`
  (**Lemma 15**): $(c, \psi)$-exponential decay of $Q^\star_k$ implies
  $(3c, \psi)$-exponential decay of $V^\star_k(s) = \max_{a \in \mathcal{A}} Q^\star_k(s, a)$.
- `Papers.arxiv_2109_11692.optimal_action_local_of_minInfluence`,
  `Papers.arxiv_2109_11692.optLocalQ_optimal_action_local_of_minInfluence`,
  `Papers.arxiv_2109_11692.localQ_optimal_action_local_of_minInfluence`
  (**Proposition 17**): under $(c, \psi)$-exponential decay and minimum
  action influence (`MinInfluenceAssm`), any action maximizing $Q^\star_k(\widetilde{s}, \cdot)$ has
  $k$-th coordinate optimal for $Q^\star_k(s, \cdot)$ whenever $s_{N^r_k} = \widetilde{s}_{N^r_k}$
  and $r > \log_\psi(R / (4c))$.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix C (`\label{app:ass}`, Lemma 15 `\label{lemma:4}`, Assumption 16 `\label{ass:mininfl}`,
  Proposition 17 `\label{prop:optdecay}`).

## Formalization Notes

None in this module; note that in a cooperative MDP where $\pi^\star$ maximizes the network-averaged
value $V^\pi$, the identity $V_k^\star(s) = \max_{a \in \mathcal{A}} Q_k^\star(s, a)$ on line 647
holds unconditionally for the per-agent Bellman-optimal functions (`optLocalValue`, `optLocalQ`) and
for policies locally greedy with respect to $Q_k^{\pi^\star}$
(`vExpDecay_of_qExpDecay_of_localGreedy`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Bellman-Optimal Local Value and Q-Functions -/

section OptimalLocalMDP

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]

/-- Bellman-optimal local value function $V^\star_k(s)$ of agent $k$'s reward under the global
transition kernel `globalTrans P`, defined via `ProbabilityTheory.optValue`. -/
def optLocalValue (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) : ℝ :=
  ProbabilityTheory.optValue (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁ s

/-- Definitional unfolding of `optLocalValue`. -/
lemma optLocalValue_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (k : K) :
    optLocalValue P r hγ₀ hγ₁ k =
      ProbabilityTheory.optValue (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁ := by
  rfl

/-- Bellman-optimal local Q-function
$Q^\star_k(s, a) = r_k(s_k, a_k) + \gamma \sum_{s'} P(s' \mid s, a) V^\star_k(s')$ for agent $k$. -/
def optLocalQ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) (a : GlobalAction A) : ℝ :=
  ProbabilityTheory.bellmanActionVal (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) γ
    (optLocalValue P r hγ₀ hγ₁ k) s a

/-- Definitional unfolding of `optLocalQ`. -/
lemma optLocalQ_def (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) (a : GlobalAction A) :
    optLocalQ P r hγ₀ hγ₁ k s a =
      ProbabilityTheory.bellmanActionVal (globalTrans P) (fun s' a' ↦ r k (s' k) (a' k)) γ
        (optLocalValue P r hγ₀ hγ₁ k) s a := by
  rfl

/-- Bellman optimality equation $V^\star_k(s) = \max_{a \in \mathcal{A}} Q^\star_k(s, a)$ for
`optLocalValue` and `optLocalQ`. -/
theorem optLocalValue_eq_sup_optLocalQ (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (k : K) (s : GlobalState S) :
    optLocalValue P r hγ₀ hγ₁ k s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ optLocalQ P r hγ₀ hγ₁ k s a) := by
  have hfp := congr_fun
    (ProbabilityTheory.optBellmanOp_optValue (globalTrans P)
      (fun s' a' ↦ r k (s' k) (a' k)) hγ₀ hγ₁) s
  rw [optBellmanOp_apply] at hfp
  simpa only [optLocalValue_def, optLocalQ_def] using hfp.symm

end OptimalLocalMDP

/-! ### Lemma 15 and Proposition 17 -/

section OptimalPolicyDecay

/-- **Lemma 15** — If $Q^\star_k$ satisfies the $(c, \psi)$-exponential decay
property ($c \ge 0, \psi \ge 0$), then $V^\star_k(s) = \max_{a \in \mathcal{A}} Q^\star_k(s, a)$
satisfies the $(3c, \psi)$-exponential decay property:
$|V^\star_k(s) - V^\star_k(\widetilde{s})| \le 3 c \psi^{r + 1}$ whenever
$s_{N^r_k} = \widetilde{s}_{N^r_k}$. -/
theorem optVExpDecay_of_qExpDecay {K : Type*} [Fintype K] [DecidableEq K] (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (Q_star : K → GlobalState S → GlobalAction A → ℝ)
    (V_star : K → GlobalState S → ℝ)
    (hV : ∀ k s, V_star k s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Q_star k s a))
    {c ψ : ℝ} (hc : 0 ≤ c) (hψ : 0 ≤ ψ)
    (hQ : ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ j ∈ ball G k rad, s j = s' j) →
      (∀ j ∈ ball G k rad, a j = a' j) →
      |Q_star k s a - Q_star k s' a'| ≤ c * ψ ^ (rad + 1))
    (k : K) (rad : ℕ) (s s' : GlobalState S)
    (hs : ∀ j ∈ ball G k rad, s j = s' j) :
    |V_star k s - V_star k s'| ≤ 3 * c * ψ ^ (rad + 1) := by
  let a₀ : GlobalAction A := Classical.arbitrary _
  have hhalf : ∀ (x y : GlobalState S),
      (∀ j ∈ ball G k rad, x j = y j) →
      V_star k x ≤ V_star k y + 2 * c * ψ ^ (rad + 1) := by
    intro x y hxy
    rw [hV k x, hV k y]
    obtain ⟨a_max, -, ha_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun a : GlobalAction A ↦ Q_star k x a)
    rw [ha_max]
    let a_sp := ProbabilityTheory.spliceConfig (ball G k rad) a_max a₀
    have ha_agree : ∀ j ∈ ball G k rad, a_max j = a_sp j := fun j hj ↦
      (ProbabilityTheory.spliceConfig_of_mem hj).symm
    have hq1 : Q_star k x a_max ≤ Q_star k x a_sp + c * ψ ^ (rad + 1) := by
      have h := (abs_le.mp (hQ k rad x x a_max a_sp (fun _ _ ↦ rfl) ha_agree)).2
      linarith
    have hq2 : Q_star k x a_sp ≤ Q_star k y a_sp + c * ψ ^ (rad + 1) := by
      have h := (abs_le.mp (hQ k rad x y a_sp a_sp hxy (fun _ _ ↦ rfl))).2
      linarith
    have hq3 : Q_star k y a_sp ≤
        Finset.univ.sup' Finset.univ_nonempty (fun a : GlobalAction A ↦ Q_star k y a) :=
      Finset.le_sup' (fun a : GlobalAction A ↦ Q_star k y a) (Finset.mem_univ a_sp)
    linarith
  have h1 := hhalf s s' hs
  have h2 := hhalf s' s fun j hj ↦ (hs j hj).symm
  have hnonneg : 0 ≤ c * ψ ^ (rad + 1) := mul_nonneg hc (pow_nonneg hψ _)
  rw [abs_le]
  constructor <;> linarith

/-- **Lemma 15 (`\label{lemma:4}`, Bellman-optimal MDP form)** — Exponential decay of `optLocalQ`
implies $(3c, \psi)$-exponential decay of `optLocalValue` without extra optimality assumptions. -/
theorem optLocalValue_expDecay_of_optLocalQ_expDecay {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c ψ : ℝ} (hc : 0 ≤ c) (hψ : 0 ≤ ψ)
    (hQ : ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ j ∈ ball G k rad, s j = s' j) →
      (∀ j ∈ ball G k rad, a j = a' j) →
      |optLocalQ P r hγ₀ hγ₁ k s a - optLocalQ P r hγ₀ hγ₁ k s' a'| ≤ c * ψ ^ (rad + 1))
    (k : K) (rad : ℕ) (s s' : GlobalState S)
    (hs : ∀ j ∈ ball G k rad, s j = s' j) :
    |optLocalValue P r hγ₀ hγ₁ k s - optLocalValue P r hγ₀ hγ₁ k s'| ≤
      3 * c * ψ ^ (rad + 1) :=
  optVExpDecay_of_qExpDecay G (optLocalQ P r hγ₀ hγ₁) (optLocalValue P r hγ₀ hγ₁)
    (optLocalValue_eq_sup_optLocalQ P r hγ₀ hγ₁) hc hψ hQ k rad s s' hs

/-- **Lemma 15 (`\label{lemma:4}`, `QExpDecayProp` → `VExpDecayProp` form)** — For any policy
`π_star` whose local value equals the joint-action maximum of `localQ`, `QExpDecayProp` with
parameters `(c, ψ)` implies `VExpDecayProp` with parameters `(3 * c, ψ)`. -/
theorem vExpDecay_of_qExpDecay_of_localGreedy {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k))
    (hgreedy : ∀ k s, localValue P r hγ₀ hγ₁ π_star k s =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ localQ P r hγ₀ hγ₁ π_star k s a))
    {c ψ : ℝ} (hc : 0 ≤ c) (hψ : 0 ≤ ψ)
    (hQ : QExpDecayProp G P r hγ₀ hγ₁ π_star c ψ) :
    VExpDecayProp G P r hγ₀ hγ₁ π_star (3 * c) ψ := by
  rw [qExpDecayProp_def] at hQ
  rw [vExpDecayProp_def]
  exact optVExpDecay_of_qExpDecay G (localQ P r hγ₀ hγ₁ π_star) (localValue P r hγ₀ hγ₁ π_star)
    hgreedy hc hψ hQ

/-- **Proposition 17** — Under $(c, \psi)$-exponential decay of
$Q^\star_k$ ($c > 0$, $0 < \psi < 1$) and minimum action influence $R > 0$ (`MinInfluenceAssm`),
whenever $r > \log_\psi(R / (4c))$ and $s_{N^r_k} = \widetilde{s}_{N^r_k}$, any optimal joint
action $\widetilde{a} \in \arg\max_{a \in \mathcal{A}} Q^\star_k(\widetilde{s}, a)$ has local
component $\widetilde{a}_k$ optimal for $Q^\star_k(s, \cdot)$. -/
theorem optimal_action_local_of_minInfluence {K : Type*} [Fintype K]
    (G : SimpleGraph K)
    {S : K → Type*} {A : K → Type*} [∀ k, Finite (A k)] [∀ k, Nonempty (A k)]
    (Q_star : K → GlobalState S → GlobalAction A → ℝ)
    {c ψ R : ℝ} (hc : 0 < c) (hψ₀ : 0 < ψ) (hψ₁ : ψ < 1)
    (hQ : ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ j ∈ ball G k rad, s j = s' j) →
      (∀ j ∈ ball G k rad, a j = a' j) →
      |Q_star k s a - Q_star k s' a'| ≤ c * ψ ^ (rad + 1))
    (hmin : MinInfluenceAssm Q_star R)
    {k : K} {rad : ℕ} (hrad : Real.log (R / (4 * c)) / Real.log ψ < (rad : ℝ))
    {s s' : GlobalState S} (hs : ∀ j ∈ ball G k rad, s j = s' j)
    {a' : GlobalAction A} (ha' : ∀ b : GlobalAction A, Q_star k s' b ≤ Q_star k s' a') :
    ∃ b : GlobalAction A, b k = a' k ∧ ∀ d : GlobalAction A, Q_star k s d ≤ Q_star k s b := by
  classical
  have : ∀ j, Fintype (A j) := fun j ↦ Fintype.ofFinite (A j)
  by_contra hnot
  rw [minInfluenceAssm_def] at hmin
  obtain ⟨hR, hgap⟩ := hmin
  let V_star : K → GlobalState S → ℝ := fun m x ↦
    Finset.univ.sup' Finset.univ_nonempty (fun b ↦ Q_star m x b)
  obtain ⟨a, -, ha_sup⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun b : GlobalAction A ↦ Q_star k s b)
  have ha_opt : ∀ d : GlobalAction A, Q_star k s d ≤ Q_star k s a := fun d ↦ by
    rw [← ha_sup]
    exact Finset.le_sup' (fun b : GlobalAction A ↦ Q_star k s b) (Finset.mem_univ d)
  have ha'_sup : V_star k s' = Q_star k s' a' :=
    le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ ha' b)
      (Finset.le_sup' (fun b : GlobalAction A ↦ Q_star k s' b) (Finset.mem_univ a'))
  have hV_diff : |Q_star k s a - Q_star k s' a'| ≤ 3 * c * ψ ^ (rad + 1) := by
    rw [← ha_sup, ← ha'_sup]
    exact optVExpDecay_of_qExpDecay G Q_star V_star (fun _ _ ↦ rfl) hc.le hψ₀.le hQ k rad s s' hs
  have hQ_diff : |Q_star k s a' - Q_star k s' a'| ≤ c * ψ ^ (rad + 1) :=
    hQ k rad s s' a' a' hs (fun _ _ ↦ rfl)
  have hR_le : R ≤ 4 * c * ψ ^ (rad + 1) := by
    have h1 : R ≤ |Q_star k s a - Q_star k s a'| := hgap k s a a' ha_opt hnot
    have h2 : |Q_star k s a - Q_star k s a'| ≤
        |Q_star k s a - Q_star k s' a'| + |Q_star k s' a' - Q_star k s a'| := abs_sub_le _ _ _
    rw [abs_sub_comm (Q_star k s' a') (Q_star k s a')] at h2
    linarith
  have hmul_log : (rad : ℝ) * Real.log ψ < Real.log (R / (4 * c)) :=
    (div_lt_iff_of_neg (Real.log_neg hψ₀ hψ₁)).mp hrad
  have hpow_lt : ψ ^ rad < R / (4 * c) := by
    have hexp := Real.exp_lt_exp.mpr hmul_log
    rw [mul_comm, ← Real.rpow_def_of_pos hψ₀, Real.rpow_natCast,
      Real.exp_log (by positivity)] at hexp
    exact hexp
  have hpow_succ_le : ψ ^ (rad + 1) ≤ ψ ^ rad := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hψ₀.le rad) hψ₁.le
  have hlt : 4 * c * ψ ^ (rad + 1) < R := by
    have h4c : 0 < 4 * c := by positivity
    have h1 : 4 * c * ψ ^ rad < R := (lt_div_iff₀' h4c).mp hpow_lt
    nlinarith
  linarith

/-- **Proposition 17 (`\label{prop:optdecay}`, Bellman-optimal MDP form)** — Specialization of
Proposition 17 to `optLocalQ` on the factored multi-agent MDP. -/
theorem optLocalQ_optimal_action_local_of_minInfluence {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {c ψ R : ℝ} (hc : 0 < c) (hψ₀ : 0 < ψ) (hψ₁ : ψ < 1)
    (hQ : ∀ (k : K) (rad : ℕ) (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ j ∈ ball G k rad, s j = s' j) →
      (∀ j ∈ ball G k rad, a j = a' j) →
      |optLocalQ P r hγ₀ hγ₁ k s a - optLocalQ P r hγ₀ hγ₁ k s' a'| ≤ c * ψ ^ (rad + 1))
    (hmin : MinInfluenceAssm (optLocalQ P r hγ₀ hγ₁) R)
    {k : K} {rad : ℕ} (hrad : Real.log (R / (4 * c)) / Real.log ψ < (rad : ℝ))
    {s s' : GlobalState S} (hs : ∀ j ∈ ball G k rad, s j = s' j)
    {a' : GlobalAction A}
    (ha' : ∀ b : GlobalAction A, optLocalQ P r hγ₀ hγ₁ k s' b ≤ optLocalQ P r hγ₀ hγ₁ k s' a') :
    ∃ b : GlobalAction A, b k = a' k ∧
      ∀ d : GlobalAction A, optLocalQ P r hγ₀ hγ₁ k s d ≤ optLocalQ P r hγ₀ hγ₁ k s b :=
  optimal_action_local_of_minInfluence G (optLocalQ P r hγ₀ hγ₁) hc hψ₀ hψ₁ hQ hmin hrad hs ha'

/-- **Proposition 17 (`\label{prop:optdecay}`, `QExpDecayProp` form)** — Specialization of
Proposition 17 to `localQ P r hγ₀ hγ₁ π_star` under `QExpDecayProp` and `MinInfluenceAssm`. -/
theorem localQ_optimal_action_local_of_minInfluence {K : Type*} [Fintype K] [DecidableEq K]
    (G : SimpleGraph K) {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, Nonempty (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π_star : ∀ k, GlobalState S → PMF (A k))
    {c ψ R : ℝ} (hc : 0 < c) (hψ₀ : 0 < ψ) (hψ₁ : ψ < 1)
    (hQ : QExpDecayProp G P r hγ₀ hγ₁ π_star c ψ)
    (hmin : MinInfluenceAssm (localQ P r hγ₀ hγ₁ π_star) R)
    {k : K} {rad : ℕ} (hrad : Real.log (R / (4 * c)) / Real.log ψ < (rad : ℝ))
    {s s' : GlobalState S} (hs : ∀ j ∈ ball G k rad, s j = s' j)
    {a' : GlobalAction A}
    (ha' : ∀ b : GlobalAction A,
      localQ P r hγ₀ hγ₁ π_star k s' b ≤ localQ P r hγ₀ hγ₁ π_star k s' a') :
    ∃ b : GlobalAction A, b k = a' k ∧
      ∀ d : GlobalAction A,
        localQ P r hγ₀ hγ₁ π_star k s d ≤ localQ P r hγ₀ hγ₁ π_star k s b := by
  rw [qExpDecayProp_def] at hQ
  exact optimal_action_local_of_minInfluence G (localQ P r hγ₀ hγ₁ π_star) hc hψ₀ hψ₁ hQ hmin
    hrad hs ha'

end OptimalPolicyDecay

end Papers.arxiv_2109_11692
