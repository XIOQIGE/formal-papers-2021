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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Papers.arxiv_2110_01527.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Absorbing MDP Predicates and Undiscounted Bellman Operators

Absorbing Markov decision process predicates, finite-path absorption reachability, zero boundary
conditions at absorbing point outcomes, and undiscounted Markov reward / Markov decision process
Bellman operators formalized under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2110_01527.IsAbsorbingTransition`,
  `Papers.arxiv_2110_01527.ReachesAbsorbingIn`, `Papers.arxiv_2110_01527.IsAbsorbingMDP`,
  `Papers.arxiv_2110_01527.isAbsorbingMDP_of_pos_terminal`,
  `Papers.arxiv_2110_01527.IsZeroAtAbsorbing`: self-absorbing `win`/`lose` transition kernels,
  finite-step positive-probability absorption paths, absorbing MDP predicate, one-step terminal
  positivity criterion, and zero boundary condition at `win` and `lose`.
- `Papers.arxiv_2110_01527.actionBellmanVal`, `Papers.arxiv_2110_01527.expectedPointReward`,
  `Papers.arxiv_2110_01527.mrpBellmanOp`, `Papers.arxiv_2110_01527.mdpBellmanOp`: state-action,
  Markov reward process, and Markov decision process Bellman operators, monotonicity, absorbing
  boundary preservation, transient decomposition, Lipschitz bound, and bridges to
  `ProbabilityTheory.bellmanActionVal`, `ProbabilityTheory.randPolicyBellmanOp`, and
  `ProbabilityTheory.optBellmanOp`.

## Source correspondence

Corresponds to `arXiv:2110.01527v1`, Sections 4.2.1–4.2.2 (Equations (1)–(2)):
- Section 4.2.1 (Markov reward process Bellman operator, Equation (1)): `IsAbsorbingTransition`,
  `IsZeroAtAbsorbing`, `actionBellmanVal`, `expectedPointReward`, `mrpBellmanOp`.
- Section 4.2.2 (Markov decision process Bellman optimality operator, Equation (2)):
  `ReachesAbsorbingIn`, `IsAbsorbingMDP`, `mdpBellmanOp`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2110_01527

noncomputable section

/-! ### Absorbing MDP Predicates and Bellman Operators -/

/-- Transition kernel predicate requiring both `win` and `lose` to be self-absorbing under every
action. -/
def IsAbsorbingTransition {T A : Type*} (P : PointState T → A → PMF (PointState T)) : Prop :=
  (∀ a, P .win a = PMF.pure .win) ∧ (∀ a, P .lose a = PMF.pure .lose)

/-- Definitional unfolding of `IsAbsorbingTransition`. -/
lemma isAbsorbingTransition_def {T A : Type*} (P : PointState T → A → PMF (PointState T)) :
    IsAbsorbingTransition P =
      ((∀ a, P .win a = PMF.pure .win) ∧ (∀ a, P .lose a = PMF.pure .lose)) := (rfl)

/-- Characterization of `IsAbsorbingTransition` by self-transitions at `win` and `lose`. -/
lemma isAbsorbingTransition_iff {T A : Type*} {P : PointState T → A → PMF (PointState T)} :
    IsAbsorbingTransition P ↔
      (∀ a, P .win a = PMF.pure .win) ∧ (∀ a, P .lose a = PMF.pure .lose) := Iff.rfl

/-- Under `IsAbsorbingTransition`, `win` transitions to `win` with PMF mass `1`. -/
@[simp]
lemma IsAbsorbingTransition.win_apply_win {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) :
    P .win a .win = 1 := by
  rw [hP.1 a, PMF.pure_apply_self]

/-- Under `IsAbsorbingTransition`, `win` transitions to `lose` with PMF mass `0`. -/
@[simp]
lemma IsAbsorbingTransition.win_apply_lose {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) :
    P .win a .lose = 0 := by
  classical
  rw [hP.1 a, PMF.pure_apply]
  simp

/-- Under `IsAbsorbingTransition`, `win` transitions to any transient state with PMF mass `0`. -/
@[simp]
lemma IsAbsorbingTransition.win_apply_transient {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) (t : T) :
    P .win a (.transient t) = 0 := by
  classical
  rw [hP.1 a, PMF.pure_apply]
  simp

/-- Real transition probability out of `win` to an arbitrary state `s'` under
`IsAbsorbingTransition`. -/
@[simp]
lemma IsAbsorbingTransition.win_toReal {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A)
    (s' : PointState T) :
    (P .win a s').toReal = by classical exact if s' = .win then 1 else 0 := by
  classical
  rw [hP.1 a, PMF.pure_apply]
  split_ifs <;> simp

/-- Under `IsAbsorbingTransition`, `lose` transitions to `lose` with PMF mass `1`. -/
@[simp]
lemma IsAbsorbingTransition.lose_apply_lose {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) :
    P .lose a .lose = 1 := by
  rw [hP.2 a, PMF.pure_apply_self]

/-- Under `IsAbsorbingTransition`, `lose` transitions to `win` with PMF mass `0`. -/
@[simp]
lemma IsAbsorbingTransition.lose_apply_win {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) :
    P .lose a .win = 0 := by
  classical
  rw [hP.2 a, PMF.pure_apply]
  simp

/-- Under `IsAbsorbingTransition`, `lose` transitions to any transient state with PMF mass `0`. -/
@[simp]
lemma IsAbsorbingTransition.lose_apply_transient {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A) (t : T) :
    P .lose a (.transient t) = 0 := by
  classical
  rw [hP.2 a, PMF.pure_apply]
  simp

/-- Real transition probability out of `lose` to an arbitrary state `s'` under
`IsAbsorbingTransition`. -/
@[simp]
lemma IsAbsorbingTransition.lose_toReal {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} (hP : IsAbsorbingTransition P) (a : A)
    (s' : PointState T) :
    (P .lose a s').toReal = by classical exact if s' = .lose then 1 else 0 := by
  classical
  rw [hP.2 a, PMF.pure_apply]
  split_ifs <;> simp

/-- Positive-probability $k$-step path from $s_0$ to an absorbing state under deterministic policy
$d$. -/
def ReachesAbsorbingIn {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (d : PointState T → A) (s₀ : PointState T) (k : ℕ) : Prop :=
  ∃ path : Fin (k + 1) → PointState T,
    path 0 = s₀ ∧ (path (Fin.last k)).IsAbsorbing ∧
      ∀ i : Fin k, P (path i.castSucc) (d (path i.castSucc)) (path i.succ) ≠ 0

/-- Definitional unfolding of `ReachesAbsorbingIn`. -/
lemma reachesAbsorbingIn_def {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (d : PointState T → A) (s₀ : PointState T) (k : ℕ) :
    ReachesAbsorbingIn P d s₀ k =
      (∃ path : Fin (k + 1) → PointState T,
        path 0 = s₀ ∧ (path (Fin.last k)).IsAbsorbing ∧
          ∀ i : Fin k, P (path i.castSucc) (d (path i.castSucc)) (path i.succ) ≠ 0) := (rfl)

/-- Logical characterization of `ReachesAbsorbingIn`. -/
lemma reachesAbsorbingIn_iff {T A : Type*} {P : PointState T → A → PMF (PointState T)}
    {d : PointState T → A} {s₀ : PointState T} {k : ℕ} :
    ReachesAbsorbingIn P d s₀ k ↔
      ∃ path : Fin (k + 1) → PointState T,
        path 0 = s₀ ∧ (path (Fin.last k)).IsAbsorbing ∧
          ∀ i : Fin k, P (path i.castSucc) (d (path i.castSucc)) (path i.succ) ≠ 0 := Iff.rfl

/-- Any absorbing state reaches absorption in `0` steps. -/
lemma ReachesAbsorbingIn.of_isAbsorbing {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (d : PointState T → A) {s₀ : PointState T} (hs₀ : s₀.IsAbsorbing) :
    ReachesAbsorbingIn P d s₀ 0 :=
  ⟨fun _ ↦ s₀, rfl, hs₀, fun i ↦ Fin.elim0 i⟩

/-- Absorbing Markov decision process predicate: every state has a nonempty permissible action set,
`win` and `lose` are absorbing, and under every permissible deterministic policy every transient
state has a finite-step positive-probability path to absorption. -/
def IsAbsorbingMDP {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) : Prop :=
  (∀ s, (A_s s).Nonempty) ∧ IsAbsorbingTransition P ∧
    ∀ d, IsPermissibleDetPolicy A_s d → ∀ t : T, ∃ k : ℕ, ReachesAbsorbingIn P d (.transient t) k

/-- Definitional unfolding of `IsAbsorbingMDP`. -/
lemma isAbsorbingMDP_def {T A : Type*} (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) :
    IsAbsorbingMDP P A_s =
      ((∀ s, (A_s s).Nonempty) ∧ IsAbsorbingTransition P ∧
        ∀ d, IsPermissibleDetPolicy A_s d →
          ∀ t : T, ∃ k : ℕ, ReachesAbsorbingIn P d (.transient t) k) := (rfl)

/-- Logical characterization of `IsAbsorbingMDP`. -/
lemma isAbsorbingMDP_iff {T A : Type*} {P : PointState T → A → PMF (PointState T)}
    {A_s : PointState T → Finset A} :
    IsAbsorbingMDP P A_s ↔
      (∀ s, (A_s s).Nonempty) ∧ IsAbsorbingTransition P ∧
        ∀ d, IsPermissibleDetPolicy A_s d →
          ∀ t : T, ∃ k : ℕ, ReachesAbsorbingIn P d (.transient t) k := Iff.rfl

/-- Every state in an `IsAbsorbingMDP` has a nonempty permissible action set. -/
lemma IsAbsorbingMDP.permissible_nonempty {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (h : IsAbsorbingMDP P A_s) (s : PointState T) :
    (A_s s).Nonempty := h.1 s

/-- The transition kernel of an `IsAbsorbingMDP` is absorbing at `win` and `lose`. -/
lemma IsAbsorbingMDP.isAbsorbingTransition {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (h : IsAbsorbingMDP P A_s) :
    IsAbsorbingTransition P := h.2.1

/-- Under any permissible deterministic policy in an `IsAbsorbingMDP`, every transient state has a
finite-step positive-probability path to absorption. -/
lemma IsAbsorbingMDP.reachesAbsorbing {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (h : IsAbsorbingMDP P A_s) {d : PointState T → A} (hd : IsPermissibleDetPolicy A_s d)
    (t : T) :
    ∃ k : ℕ, ReachesAbsorbingIn P d (.transient t) k := h.2.2 d hd t

/-- One-step sufficient criterion for `IsAbsorbingMDP`: if every permissible action from every
transient state has positive probability of immediately winning or losing the point, the MDP is
absorbing in at most `1` step from every transient state. -/
theorem isAbsorbingMDP_of_pos_terminal {T A : Type*}
    {P : PointState T → A → PMF (PointState T)} {A_s : PointState T → Finset A}
    (hA : ∀ s, (A_s s).Nonempty) (hAbs : IsAbsorbingTransition P)
    (hTerm : ∀ t a, a ∈ A_s (.transient t) →
      P (.transient t) a .win ≠ 0 ∨ P (.transient t) a .lose ≠ 0) :
    IsAbsorbingMDP P A_s := by
  refine ⟨hA, hAbs, fun d hd t ↦ ⟨1, ?_⟩⟩
  rcases hTerm t (d (.transient t)) (isPermissibleDetPolicy_iff.mp hd (.transient t)) with
      hwin | hlose
  · refine ⟨fun j ↦ if j = 0 then .transient t else .win, rfl, PointState.isAbsorbing_win, ?_⟩
    intro i
    fin_cases i
    exact hwin
  · refine ⟨fun j ↦ if j = 0 then .transient t else .lose, rfl, PointState.isAbsorbing_lose, ?_⟩
    intro i
    fin_cases i
    exact hlose

/-- Boundary condition requiring a value function $V$ to vanish at both absorbing states `win` and
`lose`. -/
def IsZeroAtAbsorbing {T : Type*} (V : PointState T → ℝ) : Prop :=
  V .win = 0 ∧ V .lose = 0

/-- Definitional unfolding of `IsZeroAtAbsorbing`. -/
lemma isZeroAtAbsorbing_def {T : Type*} (V : PointState T → ℝ) :
    IsZeroAtAbsorbing V = (V .win = 0 ∧ V .lose = 0) := (rfl)

/-- Characterization of `IsZeroAtAbsorbing` by $V(W) = 0$ and $V(L) = 0$. -/
@[simp, grind =]
lemma isZeroAtAbsorbing_iff {T : Type*} {V : PointState T → ℝ} :
    IsZeroAtAbsorbing V ↔ V .win = 0 ∧ V .lose = 0 := Iff.rfl

/-- Evaluation of `V .win` under `IsZeroAtAbsorbing V`. -/
lemma IsZeroAtAbsorbing.win_eq {T : Type*} {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) :
    V .win = 0 := hV.1

/-- Evaluation of `V .lose` under `IsZeroAtAbsorbing V`. -/
lemma IsZeroAtAbsorbing.lose_eq {T : Type*} {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) :
    V .lose = 0 := hV.2

/-- The identically zero value function satisfies `IsZeroAtAbsorbing`. -/
theorem isZeroAtAbsorbing_zero {T : Type*} : IsZeroAtAbsorbing (0 : PointState T → ℝ) :=
  ⟨rfl, rfl⟩

section BellmanOperators

variable {T A : Type*} [Fintype T]

/-- Undiscounted state-action Bellman evaluation
$\sum_{s' \in S} P(s' \mid s, a)\,(r(s, a, s') + V(s'))$. -/
def actionBellmanVal (P : PointState T → A → PMF (PointState T)) (V : PointState T → ℝ)
    (s : PointState T) (a : A) : ℝ :=
  ∑ s' : PointState T, (P s a s').toReal * (pointReward s a s' + V s')

/-- Definitional unfolding of `actionBellmanVal`. -/
lemma actionBellmanVal_def (P : PointState T → A → PMF (PointState T)) (V : PointState T → ℝ)
    (s : PointState T) (a : A) :
    actionBellmanVal P V s a =
      ∑ s' : PointState T, (P s a s').toReal * (pointReward s a s' + V s') := (rfl)

/-- Monotonicity of `actionBellmanVal` in the continuation value vector `V`. -/
theorem actionBellmanVal_mono (P : PointState T → A → PMF (PointState T))
    {V₁ V₂ : PointState T → ℝ} (hV : V₁ ≤ V₂) (s : PointState T) (a : A) :
    actionBellmanVal P V₁ s a ≤ actionBellmanVal P V₂ s a := by
  rw [actionBellmanVal_def, actionBellmanVal_def]
  gcongr with s'
  exact hV s'

/-- Under `IsAbsorbingTransition P` and `V .win = 0`, `actionBellmanVal` vanishes at `win`. -/
theorem actionBellmanVal_win {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) {V : PointState T → ℝ} (hV : V .win = 0) (a : A) :
    actionBellmanVal P V .win a = 0 := by
  rw [actionBellmanVal_def, sum_pointState]
  simp [hP.win_apply_transient, hP.win_apply_lose, hV]

/-- Under `IsAbsorbingTransition P` and `V .lose = 0`, `actionBellmanVal` vanishes at `lose`. -/
theorem actionBellmanVal_lose {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) {V : PointState T → ℝ} (hV : V .lose = 0) (a : A) :
    actionBellmanVal P V .lose a = 0 := by
  rw [actionBellmanVal_def, sum_pointState]
  simp [hP.lose_apply_transient, hP.lose_apply_win, hV]

/-- When `V` vanishes at `win` and `lose`, `actionBellmanVal` at a transient state decomposes into
the immediate win probability plus the continuation expectation over transient next states. -/
theorem actionBellmanVal_transient (P : PointState T → A → PMF (PointState T))
    {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) (t : T) (a : A) :
    actionBellmanVal P V (.transient t) a =
      (P (.transient t) a .win).toReal +
        ∑ t' : T, (P (.transient t) a (.transient t')).toReal * V (.transient t') := by
  rw [actionBellmanVal_def, sum_pointState]
  simp [hV.1, hV.2, add_comm]

/-- Difference of `actionBellmanVal` at a transient state for two value functions vanishing at
absorbing states cancels the immediate win term. -/
theorem actionBellmanVal_transient_sub (P : PointState T → A → PMF (PointState T))
    {V₁ V₂ : PointState T → ℝ} (hV₁ : IsZeroAtAbsorbing V₁) (hV₂ : IsZeroAtAbsorbing V₂)
    (t : T) (a : A) :
    actionBellmanVal P V₁ (.transient t) a - actionBellmanVal P V₂ (.transient t) a =
      ∑ t' : T,
        (P (.transient t) a (.transient t')).toReal *
          (V₁ (.transient t') - V₂ (.transient t')) := by
  rw [actionBellmanVal_transient P hV₁, actionBellmanVal_transient P hV₂, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t' _ ↦ ?_
  ring

/-- Transient Lipschitz bound on `actionBellmanVal` for value functions vanishing at absorbing
states. -/
theorem abs_actionBellmanVal_transient_sub_le (P : PointState T → A → PMF (PointState T))
    {V₁ V₂ : PointState T → ℝ} (hV₁ : IsZeroAtAbsorbing V₁) (hV₂ : IsZeroAtAbsorbing V₂)
    (t : T) (a : A) :
    |actionBellmanVal P V₁ (.transient t) a - actionBellmanVal P V₂ (.transient t) a| ≤
      ∑ t' : T,
        (P (.transient t) a (.transient t')).toReal *
          |V₁ (.transient t') - V₂ (.transient t')| := by
  rw [actionBellmanVal_transient_sub P hV₁ hV₂]
  calc
    |∑ t' : T,
        (P (.transient t) a (.transient t')).toReal *
          (V₁ (.transient t') - V₂ (.transient t'))| ≤
      ∑ t' : T,
        |(P (.transient t) a (.transient t')).toReal *
          (V₁ (.transient t') - V₂ (.transient t'))| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t' : T,
          (P (.transient t) a (.transient t')).toReal *
            |V₁ (.transient t') - V₂ (.transient t')| := by
      refine Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Expected one-step point reward $\sum_{s' \in S} P(s' \mid s, a)\,r(s, a, s')$. -/
def expectedPointReward (P : PointState T → A → PMF (PointState T)) (s : PointState T)
    (a : A) : ℝ :=
  ∑ s' : PointState T, (P s a s').toReal * pointReward s a s'

/-- Definitional unfolding of `expectedPointReward`. -/
lemma expectedPointReward_def (P : PointState T → A → PMF (PointState T)) (s : PointState T)
    (a : A) :
    expectedPointReward P s a =
      ∑ s' : PointState T, (P s a s').toReal * pointReward s a s' := (rfl)

/-- At a transient state, the expected immediate point reward equals the one-step probability of
transitioning to `win`. -/
@[simp, grind =]
lemma expectedPointReward_transient (P : PointState T → A → PMF (PointState T)) (t : T) (a : A) :
    expectedPointReward P (.transient t) a = (P (.transient t) a .win).toReal := by
  rw [expectedPointReward_def, sum_pointState]
  simp

/-- Expected immediate point reward out of `win` vanishes identically. -/
@[simp, grind =]
lemma expectedPointReward_win (P : PointState T → A → PMF (PointState T)) (a : A) :
    expectedPointReward P .win a = 0 := by
  rw [expectedPointReward_def]
  simp

/-- Under `IsAbsorbingTransition P`, expected immediate point reward out of `lose` vanishes. -/
@[simp]
lemma expectedPointReward_lose {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (a : A) :
    expectedPointReward P .lose a = 0 := by
  rw [expectedPointReward_def, sum_pointState]
  simp [hP.lose_apply_win]

/-- `actionBellmanVal` coincides with `ProbabilityTheory.bellmanActionVal` at unit discount factor
$\gamma = 1$ with immediate reward `expectedPointReward P`. -/
theorem actionBellmanVal_eq_bellmanActionVal (P : PointState T → A → PMF (PointState T))
    (V : PointState T → ℝ) (s : PointState T) (a : A) :
    actionBellmanVal P V s a =
      ProbabilityTheory.bellmanActionVal P (expectedPointReward P) 1 V s a := by
  rw [actionBellmanVal_def, ProbabilityTheory.bellmanActionVal_def, expectedPointReward_def,
    one_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  ring

section MRPAndMDPBellman

/-- Markov reward process Bellman operator averaging `actionBellmanVal` against a randomized
intention distribution $f_s$. -/
def mrpBellmanOp [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (V : PointState T → ℝ) (s : PointState T) : ℝ :=
  ∑ a : A, (f s a).toReal * actionBellmanVal P V s a

/-- Definitional unfolding of `mrpBellmanOp` as an operator on `PointState T → ℝ`. -/
lemma mrpBellmanOp_def [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (V : PointState T → ℝ) :
    mrpBellmanOp P f V = fun s ↦ ∑ a : A, (f s a).toReal * actionBellmanVal P V s a := (rfl)

/-- Evaluation formula for `mrpBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma mrpBellmanOp_apply [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) (V : PointState T → ℝ) (s : PointState T) :
    mrpBellmanOp P f V s = ∑ a : A, (f s a).toReal * actionBellmanVal P V s a := (rfl)

/-- Monotonicity of `mrpBellmanOp` in the value vector `V`. -/
theorem mrpBellmanOp_mono [Fintype A] (P : PointState T → A → PMF (PointState T))
    (f : PointState T → PMF A) {V₁ V₂ : PointState T → ℝ} (hV : V₁ ≤ V₂) :
    mrpBellmanOp P f V₁ ≤ mrpBellmanOp P f V₂ := by
  intro s
  rw [mrpBellmanOp_apply, mrpBellmanOp_apply]
  exact Finset.sum_le_sum fun a _ ↦
    mul_le_mul_of_nonneg_left (actionBellmanVal_mono P hV s a) ENNReal.toReal_nonneg

/-- Evaluating `mrpBellmanOp` at a deterministic policy $s \mapsto \delta_{d(s)}$ recovers
`actionBellmanVal P V s (d s)`. -/
theorem mrpBellmanOp_pure [Fintype A] (P : PointState T → A → PMF (PointState T))
    (d : PointState T → A) (V : PointState T → ℝ) (s : PointState T) :
    mrpBellmanOp P (fun s' ↦ PMF.pure (d s')) V s = actionBellmanVal P V s (d s) := by
  classical
  rw [mrpBellmanOp_apply]
  simp [PMF.pure_apply, apply_ite ENNReal.toReal]

/-- Under a permissible intention distribution $f$, `mrpBellmanOp` restricts to the sum over
permissible actions $a \in A_s$. -/
theorem mrpBellmanOp_eq_sum_permissible [Fintype A] (P : PointState T → A → PMF (PointState T))
    {A_s : PointState T → Finset A} {f : PointState T → PMF A}
    (hf : IsPermissibleIntentionDist A_s f) (V : PointState T → ℝ) (s : PointState T) :
    mrpBellmanOp P f V s = ∑ a ∈ A_s s, (f s a).toReal * actionBellmanVal P V s a := by
  rw [mrpBellmanOp_apply]
  symm
  exact Finset.sum_subset (Finset.subset_univ (A_s s)) fun a _ ha ↦ by
    rw [isPermissibleIntentionDist_iff.mp hf s a ha, ENNReal.toReal_zero, zero_mul]

/-- Under `IsAbsorbingTransition P`, `mrpBellmanOp` preserves the zero boundary condition at `win`
and `lose`. -/
theorem isZeroAtAbsorbing_mrpBellmanOp [Fintype A] {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (f : PointState T → PMF A) {V : PointState T → ℝ}
    (hV : IsZeroAtAbsorbing V) :
    IsZeroAtAbsorbing (mrpBellmanOp P f V) := by
  refine ⟨?_, ?_⟩
  · simp [actionBellmanVal_win hP hV.1]
  · simp [actionBellmanVal_lose hP hV.2]

/-- `mrpBellmanOp` coincides with `ProbabilityTheory.randPolicyBellmanOp` at unit discount factor
$\gamma = 1$ with immediate reward `expectedPointReward P`. -/
theorem mrpBellmanOp_eq_randPolicyBellmanOp [Fintype A]
    (P : PointState T → A → PMF (PointState T)) (f : PointState T → PMF A)
    (V : PointState T → ℝ) :
    mrpBellmanOp P f V =
      ProbabilityTheory.randPolicyBellmanOp P (expectedPointReward P) 1 f V := by
  ext s
  rw [mrpBellmanOp_apply, ProbabilityTheory.randPolicyBellmanOp_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [actionBellmanVal_eq_bellmanActionVal]

/-- Markov decision process Bellman optimality operator maximizing `actionBellmanVal` over the
nonempty permissible action set $A_s$. -/
def mdpBellmanOp (P : PointState T → A → PMF (PointState T)) (A_s : PointState T → Finset A)
    (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) (s : PointState T) : ℝ :=
  (A_s s).sup' (hA s) (fun a ↦ actionBellmanVal P V s a)

/-- Definitional unfolding of `mdpBellmanOp` as an operator on `PointState T → ℝ`. -/
lemma mdpBellmanOp_def (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ) :
    mdpBellmanOp P A_s hA V =
      fun s ↦ (A_s s).sup' (hA s) (fun a ↦ actionBellmanVal P V s a) := (rfl)

/-- Evaluation formula for `mdpBellmanOp` at a state `s`. -/
@[simp, grind =]
lemma mdpBellmanOp_apply (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ)
    (s : PointState T) :
    mdpBellmanOp P A_s hA V s = (A_s s).sup' (hA s) (fun a ↦ actionBellmanVal P V s a) := (rfl)

/-- Monotonicity of `mdpBellmanOp` in the value vector `V`. -/
theorem mdpBellmanOp_mono (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    {V₁ V₂ : PointState T → ℝ} (hV : V₁ ≤ V₂) :
    mdpBellmanOp P A_s hA V₁ ≤ mdpBellmanOp P A_s hA V₂ := by
  intro s
  rw [mdpBellmanOp_apply, mdpBellmanOp_apply]
  exact Finset.sup'_le (hA s) _ fun a ha ↦
    (actionBellmanVal_mono P hV s a).trans
      (Finset.le_sup' (fun b ↦ actionBellmanVal P V₂ s b) ha)

/-- Every permissible action's Bellman evaluation is bounded above by `mdpBellmanOp`. -/
theorem actionBellmanVal_le_mdpBellmanOp (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ)
    {s : PointState T} {a : A} (ha : a ∈ A_s s) :
    actionBellmanVal P V s a ≤ mdpBellmanOp P A_s hA V s :=
  Finset.le_sup' (fun b ↦ actionBellmanVal P V s b) ha

/-- In every state `s`, there exists a permissible action attaining `mdpBellmanOp`. -/
theorem exists_mem_actionBellmanVal_eq_mdpBellmanOp (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty) (V : PointState T → ℝ)
    (s : PointState T) :
    ∃ a ∈ A_s s, actionBellmanVal P V s a = mdpBellmanOp P A_s hA V s := by
  obtain ⟨a, ha, hsup⟩ := Finset.exists_mem_eq_sup' (hA s) (fun b ↦ actionBellmanVal P V s b)
  exact ⟨a, ha, hsup.symm⟩

/-- Pointwise upper-bound characterization of `mdpBellmanOp`. -/
theorem mdpBellmanOp_le_iff (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    (V W : PointState T → ℝ) :
    mdpBellmanOp P A_s hA V ≤ W ↔
      ∀ s, ∀ a ∈ A_s s, actionBellmanVal P V s a ≤ W s :=
  ⟨fun h s _ ha ↦ (actionBellmanVal_le_mdpBellmanOp P A_s hA V ha).trans (h s),
    fun h s ↦ Finset.sup'_le (hA s) _ fun a ha ↦ h s a ha⟩

/-- For any permissible intention distribution $f$, `mrpBellmanOp P f V` is bounded above pointwise
by `mdpBellmanOp P A_s hA V`. -/
theorem mrpBellmanOp_le_mdpBellmanOp [Fintype A] (P : PointState T → A → PMF (PointState T))
    (A_s : PointState T → Finset A) (hA : ∀ s, (A_s s).Nonempty)
    {f : PointState T → PMF A} (hf : IsPermissibleIntentionDist A_s f) (V : PointState T → ℝ) :
    mrpBellmanOp P f V ≤ mdpBellmanOp P A_s hA V := by
  intro s
  rw [mrpBellmanOp_eq_sum_permissible P hf V s]
  calc
    ∑ a ∈ A_s s, (f s a).toReal * actionBellmanVal P V s a ≤
      ∑ a ∈ A_s s, (f s a).toReal * mdpBellmanOp P A_s hA V s :=
        Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left
          (actionBellmanVal_le_mdpBellmanOp P A_s hA V ha) ENNReal.toReal_nonneg
    _ = (∑ a ∈ A_s s, (f s a).toReal) * mdpBellmanOp P A_s hA V s := by rw [← Finset.sum_mul]
    _ = mdpBellmanOp P A_s hA V s := by rw [sum_toReal_permissible_eq_one hf s, one_mul]

/-- Under `IsAbsorbingTransition P`, `mdpBellmanOp` preserves the zero boundary condition at `win`
and `lose`. -/
theorem isZeroAtAbsorbing_mdpBellmanOp {P : PointState T → A → PMF (PointState T)}
    (hP : IsAbsorbingTransition P) (A_s : PointState T → Finset A)
    (hA : ∀ s, (A_s s).Nonempty) {V : PointState T → ℝ} (hV : IsZeroAtAbsorbing V) :
    IsZeroAtAbsorbing (mdpBellmanOp P A_s hA V) := by
  refine ⟨?_, ?_⟩
  · simp [actionBellmanVal_win hP hV.1]
  · simp [actionBellmanVal_lose hP hV.2]

/-- When all actions are permissible ($A_s = \mathrm{univ}$), `mdpBellmanOp` coincides with
`ProbabilityTheory.optBellmanOp` at unit discount factor $\gamma = 1$ with immediate reward
`expectedPointReward P`. -/
theorem mdpBellmanOp_univ_eq_optBellmanOp [Fintype A] [Nonempty A]
    (P : PointState T → A → PMF (PointState T))
    (hA : ∀ _ : PointState T, (Finset.univ : Finset A).Nonempty) (V : PointState T → ℝ) :
    mdpBellmanOp P (fun _ ↦ Finset.univ) hA V =
      ProbabilityTheory.optBellmanOp P (expectedPointReward P) 1 V := by
  ext s
  rw [mdpBellmanOp_apply, ProbabilityTheory.optBellmanOp_apply]
  have hne : hA s = Finset.univ_nonempty := Subsingleton.elim _ _
  rw [hne]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun a _ ↦ ?_
  exact actionBellmanVal_eq_bellmanActionVal P V s a

end MRPAndMDPBellman

end BellmanOperators

end

end Papers.arxiv_2110_01527
