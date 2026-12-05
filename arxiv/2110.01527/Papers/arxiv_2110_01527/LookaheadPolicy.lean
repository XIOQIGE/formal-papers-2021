module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy C. Y. Chan, Douglas S. Fearing,
   Craig Fernandes, Stephanie Kovalchik, "A Markov process approach to untangling intention
   versus execution in tennis", arXiv:2110.01527 (v1), https://arxiv.org/abs/2110.01527. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_01527.AbsorptionLaw
public import Papers.arxiv_2110_01527.PlaystyleScenario

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Greedy Lookahead Rollout Policies and Non-Stationary Absorption Identities

One-period and $n$-step greedy lookahead rollout policies, optimal fixed-point stability,
monotonicity and MRP/MDP sandwich bounds, backward versus chronological non-stationary schedules,
and path-space point-win probability identities formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.IsGreedyRuleFor`, `Papers.arxiv_2110_01527.greedyRuleFor`,
  `Papers.arxiv_2110_01527.nStepLookaheadValue`, `Papers.arxiv_2110_01527.nStepGreedyRule`:
  one-period and $n$-step greedy decision rules and lookahead value functions, optimal baseline
  fixed-point stability (`nStepLookaheadValue_of_isOptimalDetPolicy`,
  `nStepGreedyRule_one_optimalDetPolicy`), horizon monotonicity (`nStepLookaheadValue_mono`),
  pointwise sandwich bounds (`nStepLookaheadValue_sandwich`), and convergence to `mdpOptimalValue`
  (`tendsto_nStepLookaheadValue_mdpOptimalValue`).
- `Papers.arxiv_2110_01527.nStepRolloutSchedule`,
  `Papers.arxiv_2110_01527.chronologicalRolloutSchedule`,
  `Papers.arxiv_2110_01527.evalDetPrefix`, `Papers.arxiv_2110_01527.prependDetRules`,
  `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_winTransition_prob`,
  `Papers.arxiv_2110_01527.nStepLookaheadValue_eq_eventuallyWin_prob`: backward and
  chronological non-stationary rollout schedules, finite-prefix Bellman evaluation, and exact
  equality of `nStepLookaheadValue` with the canonical non-stationary Markov path-law probability
  of winning the point.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.2.2–4.2.3 (Theorem 1, ``):
- Section 4.2.2 (Equations (4)–(7), optimal baseline fixed-point remark, and sandwich inequality):
  `IsGreedyRuleFor`, `nStepLookaheadValue`, `nStepGreedyRule`,
  `nStepGreedyRule_one_optimalDetPolicy`, `nStepLookaheadValue_mono`,
  `nStepLookaheadValue_sandwich`, `tendsto_nStepLookaheadValue_mdpOptimalValue`.
- Section 4.2.3 (Point-win probability interpretation for non-stationary rollout policies):
  `prependDetRules`, `nStepLookaheadValue_eq_winTransition_prob`,
  `nStepLookaheadValue_eq_eventuallyWin_prob`.

## Formalization Notes

In `arXiv:2110.01527v1`, Section 4.2.2 (`main.tex` lines 487–492), writing the $n$-step rollout
policy chronologically as $\pi_\varepsilon^n = (d^1, d^2, \ldots, d^n, \hat d, \hat d, \ldots)$
conflicts for $n \ge 2$ with Equation (7) ($V_\varepsilon^{\pi_\varepsilon^n} = \mathcal{T}^*
V_\varepsilon^{\pi_\varepsilon^{n-1}}$), which is the point-win probability of the
backward-ordered dynamic-programming schedule $(d^n, d^{n-1}, \ldots, d^1, \hat d, \hat d,
\ldots)$ (`nStepRolloutSchedule`); see the calibrated Gaussian court separation theorem in
`Papers/arxiv_2110_01527/SelectiveRollout.lean` and `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Real Topology unitInterval

namespace Papers.arxiv_2110_01527

noncomputable section

/-! ### 1. One-Period and Multi-Step Greedy Lookahead Policies -/

section GreedyLookahead

variable {T A : Type*} [Fintype T]

/-- Permissible deterministic rule maximizing `actionBellmanVal P V s a` over $A_s(s)$. -/
def IsGreedyRuleFor (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (V : PointState T → ℝ) (d : PointState T → A) : Prop :=
  IsPermissibleDetPolicy A_s d ∧
    ∀ s, ∀ a ∈ A_s s, actionBellmanVal P V s a ≤ actionBellmanVal P V s (d s)

/-- Definitional unfolding of `IsGreedyRuleFor`. -/
lemma isGreedyRuleFor_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (V : PointState T → ℝ) (d : PointState T → A) :
    IsGreedyRuleFor P A_s V d = (IsPermissibleDetPolicy A_s d ∧
      ∀ s, ∀ a ∈ A_s s, actionBellmanVal P V s a ≤ actionBellmanVal P V s (d s)) := (rfl)

/-- Logical characterization of `IsGreedyRuleFor`. -/
@[simp, grind =] lemma isGreedyRuleFor_iff {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {V : PointState T → ℝ} {d : PointState T → A} :
    IsGreedyRuleFor P A_s V d ↔ IsPermissibleDetPolicy A_s d ∧
      ∀ s, ∀ a ∈ A_s s, actionBellmanVal P V s a ≤ actionBellmanVal P V s (d s) := Iff.rfl

/-- Every greedy decision rule with respect to $A_s$ is permissible. -/
lemma IsGreedyRuleFor.isPermissible {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {V : PointState T → ℝ} {d : PointState T → A}
    (hd : IsGreedyRuleFor P A_s V d) : IsPermissibleDetPolicy A_s d := hd.1

/-- Characterization of `IsGreedyRuleFor` by attaining `mdpBellmanOp P A_s hA V s` statewise. -/
theorem isGreedyRuleFor_iff_actionBellmanVal_eq {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} (hA : ∀ s, (A_s s).Nonempty) {V : PointState T → ℝ}
    {d : PointState T → A} :
    IsGreedyRuleFor P A_s V d ↔ IsPermissibleDetPolicy A_s d ∧
      ∀ s, actionBellmanVal P V s (d s) = mdpBellmanOp P A_s hA V s := by
  rw [isGreedyRuleFor_iff]
  refine and_congr_right fun hd ↦ ⟨fun hmax s ↦ le_antisymm
    (actionBellmanVal_le_mdpBellmanOp P A_s hA V (isPermissibleDetPolicy_iff.mp hd s)) ?_,
    fun heq s a ha ↦ heq s ▸ actionBellmanVal_le_mdpBellmanOp P A_s hA V ha⟩
  rw [mdpBellmanOp_apply]; exact Finset.sup'_le (hA s) _ fun a ha ↦ hmax s a ha

/-- Strict maximizer uniqueness at state $s$ for any greedy decision rule. -/
theorem IsGreedyRuleFor.eq_of_strict_max {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {V : PointState T → ℝ} {d : PointState T → A}
    (hd : IsGreedyRuleFor P A_s V d) {s : PointState T} {a_star : A} (hmem : a_star ∈ A_s s)
    (hstrict : ∀ a ∈ A_s s, a ≠ a_star →
      actionBellmanVal P V s a < actionBellmanVal P V s a_star) : d s = a_star := by
  by_contra hne; exact not_lt_of_ge (hd.2 s a_star hmem)
    (hstrict (d s) (isPermissibleDetPolicy_iff.mp hd.1 s) hne)

/-- `IsOptimalDetPolicy` is equivalent to `IsGreedyRuleFor` against `mdpOptimalValue`. -/
theorem isOptimalDetPolicy_iff_isGreedyRuleFor {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} {hMDP : IsAbsorbingMDP P A_s} {d : PointState T → A} :
    IsOptimalDetPolicy P A_s hMDP d ↔ IsGreedyRuleFor P A_s (mdpOptimalValue P A_s hMDP) d := by
  rw [isOptimalDetPolicy_iff, isGreedyRuleFor_iff]

/-- On $A_s = \mathrm{univ}$, `IsGreedyRuleFor` matches `ProbabilityTheory.IsGreedyPolicy`. -/
theorem isGreedyRuleFor_univ_iff_isGreedyPolicy [Fintype A] [Nonempty A]
    (P : PointState T → A → PMF (PointState T)) (V : PointState T → ℝ) (d : PointState T → A) :
    IsGreedyRuleFor P (fun _ ↦ Finset.univ) V d ↔
      ProbabilityTheory.IsGreedyPolicy P (expectedPointReward P) 1 V d := by
  rw [isGreedyRuleFor_iff, ProbabilityTheory.isGreedyPolicy_iff_forall]
  simp [actionBellmanVal_eq_bellmanActionVal]

/-- Canonical one-period greedy rule maximizing `actionBellmanVal P V s` over $A_s(s)$. -/
def greedyRuleFor (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) (s : PointState T) : A :=
  (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hA V s).choose

/-- Definitional unfolding of `greedyRuleFor`. -/
lemma greedyRuleFor_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ)
    (s : PointState T) : greedyRuleFor P A_s hA V s =
      (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hA V s).choose := (rfl)

/-- `greedyRuleFor` is a permissible deterministic policy. -/
theorem isPermissibleDetPolicy_greedyRuleFor (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) :
    IsPermissibleDetPolicy A_s (greedyRuleFor P A_s hA V) :=
  isPermissibleDetPolicy_iff.mpr fun s ↦
    (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hA V s).choose_spec.1

/-- Evaluating `actionBellmanVal` along `greedyRuleFor` attains `mdpBellmanOp` statewise. -/
@[simp, grind =] theorem actionBellmanVal_greedyRuleFor
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) (s : PointState T) :
    actionBellmanVal P V s (greedyRuleFor P A_s hA V s) = mdpBellmanOp P A_s hA V s :=
  (exists_mem_actionBellmanVal_eq_mdpBellmanOp P A_s hA V s).choose_spec.2

/-- `greedyRuleFor` satisfies `IsGreedyRuleFor`. -/
theorem isGreedyRuleFor_greedyRuleFor (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) :
    IsGreedyRuleFor P A_s V (greedyRuleFor P A_s hA V) :=
  (isGreedyRuleFor_iff_actionBellmanVal_eq hA).mpr
    ⟨isPermissibleDetPolicy_greedyRuleFor P A_s hA V, actionBellmanVal_greedyRuleFor P A_s hA V⟩

/-- Applying `greedyRuleFor` to `mdpOptimalValue` recovers `optimalDetPolicy`. -/
@[simp] theorem greedyRuleFor_mdpOptimalValue (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hMDP : IsAbsorbingMDP P A_s) :
    greedyRuleFor P A_s hMDP.permissible_nonempty (mdpOptimalValue P A_s hMDP) =
      optimalDetPolicy P A_s hMDP := by ext s; rw [greedyRuleFor_def, optimalDetPolicy_def]

section NStepLookahead

variable [Fintype A] (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
  (hMDP : IsAbsorbingMDP P A_s)

section WithBaseline

variable (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f)

/-- Value function $V_\varepsilon^{\pi_\varepsilon^n}$ of the $n$-step greedy lookahead rollout
policy starting at `mrpValue` ($\pi^0 := \hat\pi$) and iterating `mdpBellmanOp`. -/
def nStepLookaheadValue : ℕ → PointState T → ℝ
  | 0 => mrpValue P A_s hMDP f hf
  | n + 1 => mdpBellmanOp P A_s hMDP.permissible_nonempty (nStepLookaheadValue n)

/-- Definitional unfolding of `nStepLookaheadValue`. -/
lemma nStepLookaheadValue_def (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf n = match n with
      | 0 => mrpValue P A_s hMDP f hf
      | k + 1 => mdpBellmanOp P A_s hMDP.permissible_nonempty
          (nStepLookaheadValue P A_s hMDP f hf k) := by cases n <;> rfl

/-- Boundary condition at $n = 0$: `nStepLookaheadValue` coincides with `mrpValue`. -/
@[simp, grind =] lemma nStepLookaheadValue_zero :
    nStepLookaheadValue P A_s hMDP f hf 0 = mrpValue P A_s hMDP f hf := (rfl)

/-- Recursive Bellman step for `nStepLookaheadValue` at horizon $n + 1$. -/
@[simp, grind =] lemma nStepLookaheadValue_succ (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf (n + 1) = mdpBellmanOp P A_s
      hMDP.permissible_nonempty (nStepLookaheadValue P A_s hMDP f hf n) := (rfl)

/-- `nStepLookaheadValue` equals the $n$-fold iterate of `mdpBellmanOp` applied to `mrpValue`. -/
theorem nStepLookaheadValue_eq_iterate_mdpBellmanOp (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf n =
      (mdpBellmanOp P A_s hMDP.permissible_nonempty)^[n] (mrpValue P A_s hMDP f hf) := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [nStepLookaheadValue_succ, Function.iterate_succ_apply', ih]

/-- `nStepLookaheadValue` vanishes at `win` and `lose` for every $n$. -/
theorem isZeroAtAbsorbing_nStepLookaheadValue (n : ℕ) :
    IsZeroAtAbsorbing (nStepLookaheadValue P A_s hMDP f hf n) := by
  rw [nStepLookaheadValue_eq_iterate_mdpBellmanOp]
  exact isZeroAtAbsorbing_iterate_mdpBellmanOp hMDP.isAbsorbingTransition A_s
    hMDP.permissible_nonempty (isZeroAtAbsorbing_mrpValue P A_s hMDP f hf) n

/-- Boundary evaluation of `nStepLookaheadValue` at `win`. -/
@[simp, grind =] lemma nStepLookaheadValue_win (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf n .win = 0 :=
  (isZeroAtAbsorbing_nStepLookaheadValue P A_s hMDP f hf n).win_eq

/-- Boundary evaluation of `nStepLookaheadValue` at `lose`. -/
@[simp, grind =] lemma nStepLookaheadValue_lose (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf n .lose = 0 :=
  (isZeroAtAbsorbing_nStepLookaheadValue P A_s hMDP f hf n).lose_eq

/-- Canonical $n$-step greedy rule $d^n$ against $V_\varepsilon^{\pi_\varepsilon^{n-1}}$. -/
def nStepGreedyRule : ℕ → PointState T → A
  | 0 => fun s ↦ (hMDP.permissible_nonempty s).choose
  | k + 1 => greedyRuleFor P A_s hMDP.permissible_nonempty (nStepLookaheadValue P A_s hMDP f hf k)

/-- Definitional unfolding of `nStepGreedyRule`. -/
lemma nStepGreedyRule_def (n : ℕ) :
    nStepGreedyRule P A_s hMDP f hf n = match n with
      | 0 => fun s ↦ (hMDP.permissible_nonempty s).choose
      | k + 1 => greedyRuleFor P A_s hMDP.permissible_nonempty
          (nStepLookaheadValue P A_s hMDP f hf k) := by cases n <;> rfl

/-- Evaluation of `nStepGreedyRule` at index `0`. -/
@[simp, grind =] lemma nStepGreedyRule_zero (s : PointState T) :
    nStepGreedyRule P A_s hMDP f hf 0 s = (hMDP.permissible_nonempty s).choose := (rfl)

/-- Evaluation of `nStepGreedyRule` at horizon $k + 1$. -/
@[simp, grind =] lemma nStepGreedyRule_succ (k : ℕ) :
    nStepGreedyRule P A_s hMDP f hf (k + 1) = greedyRuleFor P A_s
      hMDP.permissible_nonempty (nStepLookaheadValue P A_s hMDP f hf k) := (rfl)

/-- `nStepGreedyRule` is a permissible deterministic policy for every $n \in \mathbb{N}$. -/
theorem isPermissibleDetPolicy_nStepGreedyRule (n : ℕ) :
    IsPermissibleDetPolicy A_s (nStepGreedyRule P A_s hMDP f hf n) := by
  cases n with
  | zero => exact isPermissibleDetPolicy_iff.mpr fun s ↦ (hMDP.permissible_nonempty s).choose_spec
  | succ _ => exact isPermissibleDetPolicy_greedyRuleFor P A_s hMDP.permissible_nonempty _

/-- The one-period greedy rule $d^1$ maximizes the one-step Bellman value against `mrpValue`. -/
theorem isGreedyRuleFor_nStepGreedyRule_one :
    IsGreedyRuleFor P A_s (mrpValue P A_s hMDP f hf) (nStepGreedyRule P A_s hMDP f hf 1) :=
  isGreedyRuleFor_greedyRuleFor P A_s hMDP.permissible_nonempty (mrpValue P A_s hMDP f hf)

/-- Explicit Bellman optimality formula for $V_\varepsilon^{\pi_\varepsilon^1}$. -/
theorem nStepLookaheadValue_one_eq_sup_permissible (s : PointState T) :
    nStepLookaheadValue P A_s hMDP f hf 1 s =
      (A_s s).sup' (hMDP.permissible_nonempty s) fun a ↦
        ∑ s' : PointState T, (P s a s').toReal *
          (pointReward s a s' + mrpValue P A_s hMDP f hf s') := by
  rw [nStepLookaheadValue_succ, nStepLookaheadValue_zero, mdpBellmanOp_apply]
  exact Finset.sup'_congr (hMDP.permissible_nonempty s) rfl fun _ _ ↦ by rw [actionBellmanVal_def]

/-- Evaluating `actionBellmanVal` at $d^1(s)$ against `mrpValue` attains $V^1(s)$. -/
theorem actionBellmanVal_nStepGreedyRule_one (s : PointState T) :
    actionBellmanVal P (mrpValue P A_s hMDP f hf) s (nStepGreedyRule P A_s hMDP f hf 1 s) =
      nStepLookaheadValue P A_s hMDP f hf 1 s :=
  actionBellmanVal_greedyRuleFor P A_s hMDP.permissible_nonempty (mrpValue P A_s hMDP f hf) s

/-- For $n \ge 1$, $d^n$ is greedy with respect to $V_\varepsilon^{\pi_\varepsilon^{n-1}}$. -/
theorem isGreedyRuleFor_nStepGreedyRule_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    IsGreedyRuleFor P A_s (nStepLookaheadValue P A_s hMDP f hf (n - 1))
      (nStepGreedyRule P A_s hMDP f hf n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact isGreedyRuleFor_greedyRuleFor P A_s hMDP.permissible_nonempty _

/-- Explicit Bellman recursion formula for $V_\varepsilon^{\pi_\varepsilon^n}(s)$ ($n \ge 1$). -/
theorem nStepLookaheadValue_eq_sup_permissible_of_one_le {n : ℕ} (hn : 1 ≤ n) (s : PointState T) :
    nStepLookaheadValue P A_s hMDP f hf n s =
      (A_s s).sup' (hMDP.permissible_nonempty s) fun a ↦
        ∑ s' : PointState T, (P s a s').toReal *
          (pointReward s a s' + nStepLookaheadValue P A_s hMDP f hf (n - 1) s') := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, nStepLookaheadValue_succ, mdpBellmanOp_apply]
  exact Finset.sup'_congr (hMDP.permissible_nonempty s) rfl fun _ _ ↦ by rw [actionBellmanVal_def]

/-- For $n \ge 1$, evaluating `actionBellmanVal` at $d^n(s)$ yields $V^n(s)$. -/
theorem actionBellmanVal_nStepGreedyRule_of_one_le {n : ℕ} (hn : 1 ≤ n) (s : PointState T) :
    actionBellmanVal P (nStepLookaheadValue P A_s hMDP f hf (n - 1)) s
      (nStepGreedyRule P A_s hMDP f hf n s) = nStepLookaheadValue P A_s hMDP f hf n s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; simp

/-- Monotonicity of `nStepLookaheadValue` with respect to the lookahead horizon $n$. -/
theorem nStepLookaheadValue_mono : Monotone (nStepLookaheadValue P A_s hMDP f hf) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero =>
    exact (mrpBellmanOp_mrpValue P A_s hMDP f hf).symm.le.trans
      (mrpBellmanOp_le_mdpBellmanOp P A_s hMDP.permissible_nonempty hf (mrpValue P A_s hMDP f hf))
  | succ _ ih => exact mdpBellmanOp_mono P A_s hMDP.permissible_nonempty ih

/-- Lower bound of the MRP/MDP sandwich: `mrpValue ≤ nStepLookaheadValue`. -/
theorem mrpValue_le_nStepLookaheadValue (n : ℕ) :
    mrpValue P A_s hMDP f hf ≤ nStepLookaheadValue P A_s hMDP f hf n :=
  nStepLookaheadValue_mono P A_s hMDP f hf (Nat.zero_le n)

/-- Upper bound of the MRP/MDP sandwich: `nStepLookaheadValue ≤ mdpOptimalValue`. -/
theorem nStepLookaheadValue_le_mdpOptimalValue (n : ℕ) :
    nStepLookaheadValue P A_s hMDP f hf n ≤ mdpOptimalValue P A_s hMDP := by
  induction n with
  | zero => exact mrpValue_le_mdpOptimalValue P A_s hMDP hf
  | succ _ ih =>
    exact (mdpBellmanOp_mono P A_s hMDP.permissible_nonempty ih).trans_eq
      (mdpBellmanOp_mdpOptimalValue P A_s hMDP)

/-- Pointwise sandwich $V^{\hat\pi}(s) \le V^{\pi_\varepsilon^n}(s) \le V^*(s)$. -/
theorem nStepLookaheadValue_sandwich (n : ℕ) (s : PointState T) :
    mrpValue P A_s hMDP f hf s ≤ nStepLookaheadValue P A_s hMDP f hf n s ∧
      nStepLookaheadValue P A_s hMDP f hf n s ≤ mdpOptimalValue P A_s hMDP s :=
  ⟨mrpValue_le_nStepLookaheadValue P A_s hMDP f hf n s,
    nStepLookaheadValue_le_mdpOptimalValue P A_s hMDP f hf n s⟩

/-- Every $n$-step lookahead value lies in $[0, 1]$ at every point state. -/
theorem nStepLookaheadValue_bounds (n : ℕ) (s : PointState T) :
    0 ≤ nStepLookaheadValue P A_s hMDP f hf n s ∧ nStepLookaheadValue P A_s hMDP f hf n s ≤ 1 :=
  ⟨(zero_le_mrpValue P A_s hMDP f hf s).trans
      (mrpValue_le_nStepLookaheadValue P A_s hMDP f hf n s),
    (nStepLookaheadValue_le_mdpOptimalValue P A_s hMDP f hf n s).trans
      (mdpOptimalValue_le_one P A_s hMDP s)⟩

/-- As $n \to \infty$, `nStepLookaheadValue` converges to `mdpOptimalValue`. -/
theorem tendsto_nStepLookaheadValue_mdpOptimalValue :
    Tendsto (fun n ↦ nStepLookaheadValue P A_s hMDP f hf n) atTop
      (nhds (mdpOptimalValue P A_s hMDP)) := by
  simp_rw [nStepLookaheadValue_eq_iterate_mdpBellmanOp]
  exact tendsto_iterate_mdpBellmanOp_mdpOptimalValue P A_s hMDP
    (isZeroAtAbsorbing_mrpValue P A_s hMDP f hf)

end WithBaseline

/-- Optimal baseline distribution fixes `nStepLookaheadValue` at `mdpOptimalValue`. -/
theorem nStepLookaheadValue_of_isOptimalDetPolicy {d_opt : PointState T → A}
    (hd_opt : IsOptimalDetPolicy P A_s hMDP d_opt) (n : ℕ) :
    nStepLookaheadValue P A_s hMDP (fun s ↦ PMF.pure (d_opt s))
      (isPermissibleIntentionDist_pure.mpr hd_opt.isPermissible) n =
      mdpOptimalValue P A_s hMDP := by
  induction n with
  | zero =>
    rw [nStepLookaheadValue_zero, ← detPolicyValue_def]
    exact detPolicyValue_eq_mdpOptimalValue_of_isOptimalDetPolicy P A_s hMDP hd_opt
  | succ _ ih => rw [nStepLookaheadValue_succ, ih, mdpBellmanOp_mdpOptimalValue]

/-- Replacing baseline distribution with any optimal deterministic policy makes $d^1$ optimal. -/
theorem isOptimalDetPolicy_nStepGreedyRule_one_of_isOptimalDetPolicy {d_opt : PointState T → A}
    (hd_opt : IsOptimalDetPolicy P A_s hMDP d_opt) :
    IsOptimalDetPolicy P A_s hMDP (nStepGreedyRule P A_s hMDP (fun s ↦ PMF.pure (d_opt s))
      (isPermissibleIntentionDist_pure.mpr hd_opt.isPermissible) 1) := by
  rw [isOptimalDetPolicy_iff_isGreedyRuleFor, nStepGreedyRule_succ,
    nStepLookaheadValue_of_isOptimalDetPolicy P A_s hMDP hd_opt 0]
  exact isGreedyRuleFor_greedyRuleFor P A_s hMDP.permissible_nonempty (mdpOptimalValue P A_s hMDP)

/-- Optimal fixed-point identity: when the baseline is `optimalDetPolicy`, $d^1$ equals it. -/
theorem nStepGreedyRule_one_optimalDetPolicy :
    nStepGreedyRule P A_s hMDP (fun s ↦ PMF.pure (optimalDetPolicy P A_s hMDP s))
      (isPermissibleIntentionDist_pure.mpr
        (isPermissibleDetPolicy_optimalDetPolicy P A_s hMDP)) 1 =
      optimalDetPolicy P A_s hMDP := by
  rw [nStepGreedyRule_succ, nStepLookaheadValue_of_isOptimalDetPolicy P A_s hMDP
    (isOptimalDetPolicy_optimalDetPolicy P A_s hMDP) 0, greedyRuleFor_mdpOptimalValue]

end NStepLookahead
end GreedyLookahead

/-! ### 2. Rollout Policy Schedules and Chronological vs. Backward Ordering -/

section RolloutSchedules

variable {T A : Type*}

section ScheduleDefs

variable (f : PointState T → PMF A) (d_seq : ℕ → PointState T → A)

/-- Backward dynamic-programming rollout schedule $(d^n, d^{n-1}, \ldots, d^1, f, f, \ldots)$. -/
def nStepRolloutSchedule (n k : ℕ) (s : PointState T) : PMF A :=
  if k < n then PMF.pure (d_seq (n - k) s) else f s

/-- Definitional unfolding of `nStepRolloutSchedule`. -/
lemma nStepRolloutSchedule_def (n k : ℕ) (s : PointState T) :
    nStepRolloutSchedule f d_seq n k s =
      if k < n then PMF.pure (d_seq (n - k) s) else f s := (rfl)

/-- Evaluation of `nStepRolloutSchedule` at an optimized epoch `k < n`. -/
@[simp, grind =] lemma nStepRolloutSchedule_of_lt {n k : ℕ} (hk : k < n) (s : PointState T) :
    nStepRolloutSchedule f d_seq n k s = PMF.pure (d_seq (n - k) s) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- Evaluation of `nStepRolloutSchedule` at a rollout tail epoch `n ≤ k`. -/
@[simp, grind =] lemma nStepRolloutSchedule_of_ge {n k : ℕ} (hk : n ≤ k) (s : PointState T) :
    nStepRolloutSchedule f d_seq n k s = f s :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

/-- Forward chronological rollout schedule $(d^1, d^2, \ldots, d^n, f, f, \ldots)$. -/
def chronologicalRolloutSchedule (n k : ℕ) (s : PointState T) : PMF A :=
  if k < n then PMF.pure (d_seq (k + 1) s) else f s

/-- Definitional unfolding of `chronologicalRolloutSchedule`. -/
lemma chronologicalRolloutSchedule_def (n k : ℕ) (s : PointState T) :
    chronologicalRolloutSchedule f d_seq n k s =
      if k < n then PMF.pure (d_seq (k + 1) s) else f s := (rfl)

/-- Evaluation of `chronologicalRolloutSchedule` at an initial epoch `k < n`. -/
@[simp, grind =] lemma chronologicalRolloutSchedule_of_lt {n k : ℕ} (hk : k < n)
    (s : PointState T) :
    chronologicalRolloutSchedule f d_seq n k s = PMF.pure (d_seq (k + 1) s) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hk h

/-- Evaluation of `chronologicalRolloutSchedule` at a rollout tail epoch `n ≤ k`. -/
@[simp, grind =] lemma chronologicalRolloutSchedule_of_ge {n k : ℕ} (hk : n ≤ k)
    (s : PointState T) : chronologicalRolloutSchedule f d_seq n k s = f s :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hk)

/-- At horizon $n = 1$, `nStepRolloutSchedule` and `chronologicalRolloutSchedule` coincide. -/
@[simp] theorem chronologicalRolloutSchedule_one_eq_nStepRolloutSchedule (k : ℕ) :
    chronologicalRolloutSchedule f d_seq 1 k = nStepRolloutSchedule f d_seq 1 k := by
  ext s a; by_cases hk : k < 1
  · obtain rfl : k = 0 := by omega
    simp
  · simp [not_lt.mp hk]

end ScheduleDefs

/-- Every epoch of `nStepRolloutSchedule` preserves `IsPermissibleIntentionDist`. -/
theorem isPermissibleIntentionDist_nStepRolloutSchedule {A_s : PointState T → Finset A}
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f)
    {d_seq : ℕ → PointState T → A} {n : ℕ}
    (hd : ∀ m, 1 ≤ m → m ≤ n → IsPermissibleDetPolicy A_s (d_seq m)) (k : ℕ) :
    IsPermissibleIntentionDist A_s (nStepRolloutSchedule f d_seq n k) := by
  by_cases hk : k < n
  · rw [funext (nStepRolloutSchedule_of_lt f d_seq hk)]
    exact isPermissibleIntentionDist_pure.mpr (hd (n - k) (by omega) (by omega))
  · rwa [funext (nStepRolloutSchedule_of_ge f d_seq (not_lt.mp hk))]

section PrefixEvaluation

variable [Fintype T]

section EvalDetPrefix

variable (P : PointState T → A → PMF (PointState T))

/-- Finite-prefix deterministic rollout value executing `rules` before tail value `V_tail`. -/
def evalDetPrefix : List (PointState T → A) → (PointState T → ℝ) → PointState T → ℝ
  | [], V_tail => V_tail
  | d :: ds, V_tail => fun s ↦ actionBellmanVal P (evalDetPrefix ds V_tail) s (d s)

/-- Definitional unfolding of `evalDetPrefix`. -/
lemma evalDetPrefix_def (rules : List (PointState T → A)) (V_tail : PointState T → ℝ) :
    evalDetPrefix P rules V_tail = match rules with
      | [] => V_tail
      | d :: ds => fun s ↦ actionBellmanVal P (evalDetPrefix P ds V_tail) s (d s) := by
  cases rules <;> rfl

/-- Evaluating an empty deterministic prefix returns `V_tail`. -/
@[simp, grind =] lemma evalDetPrefix_nil (V_tail : PointState T → ℝ) :
    evalDetPrefix P [] V_tail = V_tail := (rfl)

/-- Evaluating `d :: ds` applies `actionBellmanVal` at `d s` to `evalDetPrefix P ds V_tail`. -/
@[simp, grind =] lemma evalDetPrefix_cons (d : PointState T → A) (ds : List (PointState T → A))
    (V_tail : PointState T → ℝ) (s : PointState T) : evalDetPrefix P (d :: ds) V_tail s =
      actionBellmanVal P (evalDetPrefix P ds V_tail) s (d s) := (rfl)

/-- Concatenation law for `evalDetPrefix`. -/
theorem evalDetPrefix_append (l₁ l₂ : List (PointState T → A)) (V_tail : PointState T → ℝ) :
    evalDetPrefix P (l₁ ++ l₂) V_tail = evalDetPrefix P l₁ (evalDetPrefix P l₂ V_tail) := by
  induction l₁ with
  | nil => rfl
  | cons _ _ ih => ext s; simp [ih]

/-- Monotonicity of `evalDetPrefix` in the continuation value `V_tail`. -/
theorem evalDetPrefix_mono (rules : List (PointState T → A)) {V₁ V₂ : PointState T → ℝ}
    (hV : V₁ ≤ V₂) : evalDetPrefix P rules V₁ ≤ evalDetPrefix P rules V₂ := by
  induction rules with
  | nil => exact hV
  | cons d _ ih => intro s; exact actionBellmanVal_mono P ih s (d s)

end EvalDetPrefix

/-- `evalDetPrefix` preserves `IsZeroAtAbsorbing` under `IsAbsorbingTransition`. -/
theorem isZeroAtAbsorbing_evalDetPrefix {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (rules : List (PointState T → A))
    {V_tail : PointState T → ℝ} (hV : IsZeroAtAbsorbing V_tail) :
    IsZeroAtAbsorbing (evalDetPrefix P rules V_tail) := by
  induction rules with
  | nil => exact hV
  | cons d _ ih =>
    exact isZeroAtAbsorbing_iff.mpr
      ⟨actionBellmanVal_win hP ih.win_eq (d .win), actionBellmanVal_lose hP ih.lose_eq (d .lose)⟩

section GreedyPrefixes

variable [Fintype A] (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
  (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A) (hf : IsPermissibleIntentionDist A_s f)

/-- Backward dynamic-programming greedy prefix `[d^n, d^{n-1}, ..., d^1]` of length $n$. -/
def backwardGreedyPrefix : ℕ → List (PointState T → A)
  | 0 => []
  | k + 1 => nStepGreedyRule P A_s hMDP f hf (k + 1) :: backwardGreedyPrefix k

/-- Definitional unfolding of `backwardGreedyPrefix`. -/
lemma backwardGreedyPrefix_def (n : ℕ) :
    backwardGreedyPrefix P A_s hMDP f hf n = match n with
      | 0 => []
      | k + 1 =>
        nStepGreedyRule P A_s hMDP f hf (k + 1) :: backwardGreedyPrefix P A_s hMDP f hf k := by
  cases n <;> rfl

/-- `backwardGreedyPrefix` at horizon `0` is `[]`. -/
@[simp, grind =] lemma backwardGreedyPrefix_zero :
    backwardGreedyPrefix P A_s hMDP f hf 0 = [] := (rfl)

/-- `backwardGreedyPrefix` at horizon $k + 1$ prepends $d^{k+1}$. -/
@[simp, grind =] lemma backwardGreedyPrefix_succ (k : ℕ) :
    backwardGreedyPrefix P A_s hMDP f hf (k + 1) =
      nStepGreedyRule P A_s hMDP f hf (k + 1) :: backwardGreedyPrefix P A_s hMDP f hf k := (rfl)

/-- Forward chronological greedy prefix `[d^1, d^2, ..., d^n]` of length $n$. -/
def chronologicalGreedyPrefix (n : ℕ) : List (PointState T → A) :=
  (List.range n).map fun k ↦ nStepGreedyRule P A_s hMDP f hf (k + 1)

/-- Definitional unfolding of `chronologicalGreedyPrefix`. -/
lemma chronologicalGreedyPrefix_def (n : ℕ) :
    chronologicalGreedyPrefix P A_s hMDP f hf n =
      (List.range n).map fun k ↦ nStepGreedyRule P A_s hMDP f hf (k + 1) := (rfl)

/-- Reversing `backwardGreedyPrefix` recovers `chronologicalGreedyPrefix`. -/
theorem reverse_backwardGreedyPrefix_eq_chronologicalGreedyPrefix (n : ℕ) :
    (backwardGreedyPrefix P A_s hMDP f hf n).reverse =
      chronologicalGreedyPrefix P A_s hMDP f hf n := by
  induction n with
  | zero => simp [chronologicalGreedyPrefix_def]
  | succ _ ih =>
    rw [backwardGreedyPrefix_succ, List.reverse_cons, ih, chronologicalGreedyPrefix_def,
      chronologicalGreedyPrefix_def, List.range_succ, List.map_append, List.map_singleton]

/-- Evaluating `backwardGreedyPrefix` on `mrpValue` recovers `nStepLookaheadValue`. -/
theorem evalDetPrefix_backwardGreedyPrefix_eq_nStepLookaheadValue (n : ℕ) :
    evalDetPrefix P (backwardGreedyPrefix P A_s hMDP f hf n) (mrpValue P A_s hMDP f hf) =
      nStepLookaheadValue P A_s hMDP f hf n := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    ext s; rw [backwardGreedyPrefix_succ, evalDetPrefix_cons, ih, nStepGreedyRule_succ,
      actionBellmanVal_greedyRuleFor, nStepLookaheadValue_succ]

/-- At $n = 1$, `chronologicalGreedyPrefix` and `backwardGreedyPrefix` agree on `mrpValue`. -/
theorem evalDetPrefix_chronologicalGreedyPrefix_one :
    chronologicalGreedyPrefix P A_s hMDP f hf 1 = backwardGreedyPrefix P A_s hMDP f hf 1 ∧
      evalDetPrefix P (chronologicalGreedyPrefix P A_s hMDP f hf 1) (mrpValue P A_s hMDP f hf) =
        nStepLookaheadValue P A_s hMDP f hf 1 := by
  have heq : chronologicalGreedyPrefix P A_s hMDP f hf 1 =
      backwardGreedyPrefix P A_s hMDP f hf 1 := by simp [chronologicalGreedyPrefix_def]
  exact ⟨heq, heq ▸ evalDetPrefix_backwardGreedyPrefix_eq_nStepLookaheadValue P A_s hMDP f hf 1⟩

end GreedyPrefixes

/-- When baseline is `optimalDetPolicy`, `nStepRolloutSchedule` at `1` is stationary optimal. -/
theorem nStepRolloutSchedule_one_optimalDetPolicy [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (k : ℕ) :
    nStepRolloutSchedule (fun s ↦ PMF.pure (optimalDetPolicy P A_s hMDP s))
      (nStepGreedyRule P A_s hMDP (fun s ↦ PMF.pure (optimalDetPolicy P A_s hMDP s))
        (isPermissibleIntentionDist_pure.mpr
          (isPermissibleDetPolicy_optimalDetPolicy P A_s hMDP))) 1 k =
      fun s ↦ PMF.pure (optimalDetPolicy P A_s hMDP s) := by
  by_cases hk : k < 1
  · obtain rfl : k = 0 := by omega
    ext s a; rw [nStepRolloutSchedule_of_lt _ _ (by omega : 0 < 1)]
    simp only [Nat.sub_zero]; rw [nStepGreedyRule_one_optimalDetPolicy]
  · ext s a; rw [nStepRolloutSchedule_of_ge _ _ (not_lt.mp hk)]

end PrefixEvaluation
end RolloutSchedules

/-! ### 3. Canonical Non-Stationary Path-Law Identities for Rollout Schedules -/

section RolloutPathLaw

/-- Non-stationary policy schedule executing a finite deterministic rule list `rules` epoch-by-epoch
before reverting to the stationary intention distribution `f`. -/
def prependDetRules {T A : Type*} (rules : List (PointState T → A))
    (f : PointState T → PMF A) : ℕ → PointState T → PMF A :=
  match rules with
  | [] => fun _ ↦ f
  | d :: ds => consPolicy (fun s ↦ PMF.pure (d s)) (prependDetRules ds f)

/-- Definitional unfolding of `prependDetRules`. -/
lemma prependDetRules_def {T A : Type*} (rules : List (PointState T → A))
    (f : PointState T → PMF A) :
    prependDetRules rules f = match rules with
      | [] => fun _ ↦ f
      | d :: ds => consPolicy (fun s ↦ PMF.pure (d s)) (prependDetRules ds f) := by
  cases rules <;> rfl

/-- Empty deterministic prefix yields the stationary schedule `fun _ ↦ f`. -/
@[simp, grind =] lemma prependDetRules_nil {T A : Type*} (f : PointState T → PMF A) :
    prependDetRules [] f = fun _ ↦ f := (rfl)

/-- Cons deterministic prefix prepends `PMF.pure ∘ d` via `consPolicy`. -/
@[simp, grind =] lemma prependDetRules_cons {T A : Type*} (d : PointState T → A)
    (ds : List (PointState T → A)) (f : PointState T → PMF A) :
    prependDetRules (d :: ds) f =
      consPolicy (fun s ↦ PMF.pure (d s)) (prependDetRules ds f) := (rfl)

/-- Epoch-`k` evaluation of `prependDetRules`: applies `rules[k]` for `k < rules.length` and `f`
otherwise. -/
theorem prependDetRules_apply {T A : Type*} (rules : List (PointState T → A))
    (f : PointState T → PMF A) (k : ℕ) :
    prependDetRules rules f k =
      if hk : k < rules.length then fun s ↦ PMF.pure (rules[k] s) else f := by
  induction rules generalizing k with
  | nil => simp
  | cons d ds ih =>
    cases k with
    | zero => simp
    | succ j => simp [ih j]

section PathLawEval

variable {T A : Type*} [Fintype T] [Fintype A]

/-- Prepending `backwardGreedyPrefix` to `f` equals `nStepRolloutSchedule`. -/
theorem prependDetRules_backwardGreedyPrefix_eq
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (n : ℕ) :
    prependDetRules (backwardGreedyPrefix P A_s hMDP f hf n) f =
      nStepRolloutSchedule f (nStepGreedyRule P A_s hMDP f hf) n := by
  induction n with
  | zero => ext k s a; simp
  | succ m ih =>
    ext k s a
    rw [backwardGreedyPrefix_succ, prependDetRules_cons]
    cases k with
    | zero => simp
    | succ j =>
      rw [consPolicy_succ, ih, nStepRolloutSchedule_def, nStepRolloutSchedule_def]
      by_cases hj : j < m
      · have hj1 : j + 1 < m + 1 := by omega
        have hsub : m + 1 - (j + 1) = m - j := by omega
        simp [hj, hj1, hsub]
      · have hj1 : ¬ j + 1 < m + 1 := by omega
        simp [hj, hj1]

/-- Prepending `chronologicalGreedyPrefix` to `f` equals `chronologicalRolloutSchedule`. -/
theorem prependDetRules_chronologicalGreedyPrefix_eq
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (n : ℕ) :
    prependDetRules (chronologicalGreedyPrefix P A_s hMDP f hf n) f =
      chronologicalRolloutSchedule f (nStepGreedyRule P A_s hMDP f hf) n := by
  ext k s a
  rw [prependDetRules_apply, chronologicalRolloutSchedule_def, chronologicalGreedyPrefix_def]
  by_cases hk : k < n
  · simp [hk]
  · simp [hk]

/-- Exact path-law evaluation of any finite deterministic prefix `rules` followed by stationary
tail `f`: the canonical `winTransitionEvent` probability equals `evalDetPrefix` applied to
`mrpValue`. -/
theorem nonstatPolicyPathLaw_prependDetRules_winTransition_toReal
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (rules : List (PointState T → A))
    (s : PointState T) :
    (nonstatPolicyPathLaw P (prependDetRules rules f) s winTransitionEvent).toReal =
      evalDetPrefix P rules (mrpValue P A_s hMDP f hf) s := by
  induction rules generalizing s with
  | nil =>
    rw [prependDetRules_nil, nonstatPolicyPathLaw_const_eq_policyPathLaw, evalDetPrefix_nil,
      mrpValue_eq_winTransition_prob P A_s hMDP f hf s]
  | cons d ds ih =>
    rw [prependDetRules_cons,
      nonstatPolicyPathLaw_consPolicy_winTransition_toReal hMDP.isAbsorbingTransition,
      show (fun u ↦ (nonstatPolicyPathLaw P (prependDetRules ds f) u winTransitionEvent).toReal) =
        evalDetPrefix P ds (mrpValue P A_s hMDP f hf) from funext ih,
      mrpBellmanOp_pure, evalDetPrefix_cons]

/-- On every non-`win` state $s \neq W$, the `eventuallyWinEvent` probability under
`prependDetRules rules f` equals `evalDetPrefix P rules (mrpValue P A_s hMDP f hf) s`. -/
theorem nonstatPolicyPathLaw_prependDetRules_eventuallyWin_toReal
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (rules : List (PointState T → A))
    {s : PointState T} (hs : s ≠ .win) :
    (nonstatPolicyPathLaw P (prependDetRules rules f) s eventuallyWinEvent).toReal =
      evalDetPrefix P rules (mrpValue P A_s hMDP f hf) s := by
  rw [nonstatPolicyPathLaw_eventuallyWin_eq_winTransition P _ hs]
  exact nonstatPolicyPathLaw_prependDetRules_winTransition_toReal P A_s hMDP f hf rules s

/-- Global point-winning transition probability identity for $n$-step rollout policies: across all
states $s \in \mathrm{PointState}\,T$, `nStepLookaheadValue` equals the canonical non-stationary
path-law probability of `winTransitionEvent` under `nStepRolloutSchedule`. -/
theorem nStepLookaheadValue_eq_winTransition_prob
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (n : ℕ) (s : PointState T) :
    nStepLookaheadValue P A_s hMDP f hf n s =
      (nonstatPolicyPathLaw P
        (nStepRolloutSchedule f (nStepGreedyRule P A_s hMDP f hf) n) s
        winTransitionEvent).toReal := by
  rw [← prependDetRules_backwardGreedyPrefix_eq P A_s hMDP f hf n,
    nonstatPolicyPathLaw_prependDetRules_winTransition_toReal P A_s hMDP f hf,
    evalDetPrefix_backwardGreedyPrefix_eq_nStepLookaheadValue]

/-- State-absorption probability identity for $n$-step rollout policies: for every state $s \neq W$,
`nStepLookaheadValue` equals the canonical non-stationary path-law probability of
`eventuallyWinEvent` under `nStepRolloutSchedule`. -/
theorem nStepLookaheadValue_eq_eventuallyWin_prob
    (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hMDP : IsAbsorbingMDP P A_s) (f : PointState T → PMF A)
    (hf : IsPermissibleIntentionDist A_s f) (n : ℕ) {s : PointState T} (hs : s ≠ .win) :
    nStepLookaheadValue P A_s hMDP f hf n s =
      (nonstatPolicyPathLaw P
        (nStepRolloutSchedule f (nStepGreedyRule P A_s hMDP f hf) n) s
        eventuallyWinEvent).toReal := by
  rw [nonstatPolicyPathLaw_eventuallyWin_eq_winTransition P _ hs]
  exact nStepLookaheadValue_eq_winTransition_prob P A_s hMDP f hf n s

end PathLawEval

end RolloutPathLaw

end

end Papers.arxiv_2110_01527
