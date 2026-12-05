module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Sagar Sudhakara, Dhruva Kartik, Rahul Jain, Ashutosh Nayyar, "Optimal communication and control
   strategies in a multi-agent MDP problem", arXiv:2104.10923 (v1),
   https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2104_10923.CoordinatorBeliefs
public import Papers.arxiv_2104_10923.SimplifiedStrategies

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constrained Communication Model, Counter Dynamics, and Coordinator Strategy Reduction

This module formalizes the communication-constrained multi-agent MDP model, counter dynamics,
coordinator strategy reduction, and one-step noiseless observation and cost decompositions of
Section 6 (`constrained.tex`, lines 8–16) of Sudhakara, Kartik, Jain,
and Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem"
(`arXiv:2104.10923v1`), under standard Lean axioms.

In the constrained noiseless formulation ($p_e = 0$, constant communication cost $\rho \in
\mathbb{R}$), agents minimize total expected cost subject to three pathwise constraints:
1. Minimum silent duration $s_{\min} \ge 0$ before each communication.
2. Maximum silent duration $s_{\max} \ge s_{\min}$ without communication.
3. Maximum total number of communications $N$ over the horizon $T$.

Tracking $(S^a_t, S^b_t) \in \mathbb{N} \times \mathbb{N}$, we establish pathwise bounds on total
communications and silent/inter-communication intervals, prefix inheritance of almost-sure
compliance, and the constrained coordinator strategy reduction showing that every compliant
full-history joint strategy $\sigma$ is matched or improved in expected cost by a compliant
centralized coordinator strategy $d$.

See `Papers.arxiv_2104_10923.ConstrainedVerbatimDP` for the verbatim dynamic program of Theorem 3
and its global optimality when $T \le N \lor T \le s_{\max}$,
`Papers.arxiv_2104_10923.ConstrainedCounterexample` for the horizon-$3$ dead-end counterexample
when $N < T \land s_{\max} < T$, and `Papers.arxiv_2104_10923.ConstrainedComm` for the sharp
repaired extended-real (`EReal`) dynamic program.

## Main declarations

- `Papers.arxiv_2104_10923.CommConstraints`, `Papers.arxiv_2104_10923.stepCommCounters`,
  `Papers.arxiv_2104_10923.commCountersFrom`, `Papers.arxiv_2104_10923.commCounters`:
  constraint bounds and counter evolution.
- `Papers.arxiv_2104_10923.ObeysCommConstraintsFrom`,
  `Papers.arxiv_2104_10923.ObeysCommConstraints`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.IsCommCompliantJoint`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.IsCommCompliantCoord`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_compliantCoordinatorStrategy_le`: pathwise and
  almost-sure compliance and coordinator strategy reduction.
- `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiselessNoneProb`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.noiselessSomeProb`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probCommonAfter_noiseless_none_zero`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.probCommonAfter_noiseless_some_eq`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.stageExpectedCost_coord_eq`: noiseless observation
  probabilities and one-step coordinator transition and cost decompositions.

## Source correspondence

- `constrained.tex`: constraints (1)–(3) and counters $(S^a_t,
  S^b_t)$ (lines 9–16).

## Formalization notes

None in this module.
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### 1. Communication Constraints, Counters, and Strategy Compliance -/

/-- Bounds $(s_{\min}, s_{\max}, N)$ governing inter-communication silence durations and total
communication count over a finite horizon. -/
@[ext]
structure CommConstraints : Type where
  /-- Minimum silent steps $s_{\min} \ge 0$ required before communicating. -/
  sMin : ℕ
  /-- Maximum silent steps $s_{\max} \ge s_{\min}$ permitted without communicating. -/
  sMax : ℕ
  /-- Maximum total number of communications $N$ over the horizon. -/
  maxComms : ℕ
  /-- Ordering hypothesis $s_{\min} \le s_{\max}$. -/
  hsMinLe : sMin ≤ sMax

/-- One-step counter transition $(s^a, s^b) \mapsto (0, s^b + 1)$ on communication (`mOr = 1`) and
$(s^a, s^b) \mapsto (s^a + 1, s^b)$ on silence (`mOr = 0`). -/
def stepCommCounters (cs : ℕ × ℕ) (mOr : CommAct) : ℕ × ℕ :=
  if mOr = 1 then (0, cs.2 + 1) else (cs.1 + 1, cs.2)

/-- Unfolding formula for `stepCommCounters`. -/
lemma stepCommCounters_def (cs : ℕ × ℕ) (mOr : CommAct) :
    stepCommCounters cs mOr = if mOr = 1 then (0, cs.2 + 1) else (cs.1 + 1, cs.2) := rfl

@[simp, grind =]
lemma stepCommCounters_one (cs : ℕ × ℕ) : stepCommCounters cs 1 = (0, cs.2 + 1) := rfl
@[simp, grind =]
lemma stepCommCounters_zero (cs : ℕ × ℕ) : stepCommCounters cs 0 = (cs.1 + 1, cs.2) := rfl

/-- Recursive evolution of communication counters $(S^a_k, S^b_k)$ from initial counters `cs₀`. -/
def commCountersFrom {X : Bool → Type u} (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ}, CommonInfoBefore X k → ℕ × ℕ
  | 0, _ => cs₀
  | k + 1, c => stepCommCounters (commCountersFrom cs₀ (Fin.init c.1, Fin.init c.2))
      (commOr (c.2 (Fin.last k)))

/-- Communication counters $(S^a_k, S^b_k)$ along $c \in C_{k+1}$ initialized at $(0, 0)$. -/
def commCounters {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) : ℕ × ℕ :=
  commCountersFrom (0, 0) c

/-- Unfolding formula for `commCounters`. -/
lemma commCounters_def {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) :
    commCounters c = commCountersFrom (0, 0) c := rfl

@[simp, grind =]
lemma commCountersFrom_zero {X : Bool → Type u} (cs₀ : ℕ × ℕ) (c : CommonInfoBefore X 0) :
    commCountersFrom cs₀ c = cs₀ := rfl

/-- One-step peel formula for `commCountersFrom` at length $k + 1$. -/
lemma commCountersFrom_succ {X : Bool → Type u} (cs₀ : ℕ × ℕ) {k : ℕ}
    (c : CommonInfoBefore X (k + 1)) :
    commCountersFrom cs₀ c = stepCommCounters (commCountersFrom cs₀ (Fin.init c.1, Fin.init c.2))
      (commOr (c.2 (Fin.last k))) := rfl

@[simp, grind =]
lemma commCountersFrom_appendCommonInfo {X : Bool → Type u} (cs₀ : ℕ × ℕ) {k : ℕ}
    (c : CommonInfoBefore X k) (z : CommMsg X) (m : Bool → CommAct) :
    commCountersFrom cs₀ (appendCommonInfo c z m) =
      stepCommCounters (commCountersFrom cs₀ c) (commOr m) := by
  rw [commCountersFrom_succ]; simp [appendCommonInfo_fst, appendCommonInfo_snd]

@[simp, grind =]
lemma commCounters_zero {X : Bool → Type u} (c : CommonInfoBefore X 0) :
    commCounters c = (0, 0) := rfl

@[simp, grind =]
lemma commCounters_appendCommonInfo {X : Bool → Type u} {k : ℕ}
    (c : CommonInfoBefore X k) (z : CommMsg X) (m : Bool → CommAct) :
    commCounters (appendCommonInfo c z m) = stepCommCounters (commCounters c) (commOr m) :=
  commCountersFrom_appendCommonInfo (0, 0) c z m

/-- Along any $k$-step history starting at `cs₀`, each counter increases by at most $k$. -/
lemma commCountersFrom_le_add {X : Bool → Type u} (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} (c : CommonInfoBefore X k),
      (commCountersFrom cs₀ c).1 ≤ cs₀.1 + k ∧ (commCountersFrom cs₀ c).2 ≤ cs₀.2 + k
  | 0, _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | _ + 1, c => by
      obtain ⟨h1, h2⟩ := commCountersFrom_le_add cs₀ (Fin.init c.1, Fin.init c.2)
      rw [commCountersFrom_succ, stepCommCounters_def]; split_ifs <;> constructor <;> omega

/-- At step $k$, `(commCounters c).1 ≤ k`. -/
lemma fst_commCounters_le {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) :
    (commCounters c).1 ≤ k := by simpa [commCounters_def] using (commCountersFrom_le_add (0, 0) c).1

/-- At step $k$, `(commCounters c).2 ≤ k`. -/
lemma snd_commCounters_le {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) :
    (commCounters c).2 ≤ k := by simpa [commCounters_def] using (commCountersFrom_le_add (0, 0) c).2

/-- Total number of communication events recorded in $c \in C_{k+1}$. -/
def totalCommCount {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) : ℕ :=
  ∑ j : Fin k, if commOr (c.2 j) = 1 then 1 else 0

/-- Unfolding formula for `totalCommCount`. -/
lemma totalCommCount_def {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) :
    totalCommCount c = ∑ j : Fin k, if commOr (c.2 j) = 1 then 1 else 0 := rfl

/-- `(commCountersFrom cs₀ c).2` equals `cs₀.2 + totalCommCount c`. -/
lemma snd_commCountersFrom_eq {X : Bool → Type u} (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} (c : CommonInfoBefore X k),
      (commCountersFrom cs₀ c).2 = cs₀.2 + totalCommCount c
  | 0, _ => by simp [totalCommCount_def]
  | k + 1, c => by
      rw [commCountersFrom_succ, totalCommCount_def, Fin.sum_univ_castSucc]
      have ih := snd_commCountersFrom_eq cs₀ (Fin.init c.1, Fin.init c.2)
      rw [totalCommCount_def] at ih
      change (stepCommCounters _ _).2 = cs₀.2 + ((∑ i : Fin k,
        if commOr (Fin.init c.2 i) = 1 then 1 else 0) + _)
      rw [← add_assoc, ← ih, stepCommCounters_def]; split_ifs <;> simp

@[simp, grind =]
lemma snd_commCounters_eq {X : Bool → Type u} {k : ℕ} (c : CommonInfoBefore X k) :
    (commCounters c).2 = totalCommCount c := by
  simpa [commCounters_def] using snd_commCountersFrom_eq (0, 0) c

/-- Stage-wise pathwise compliance of $c \in C_{k+1}$ with `cstr` from initial counters `cs₀`. -/
def ObeysCommConstraintsFrom {X : Bool → Type u} (cstr : CommConstraints) (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ}, CommonInfoBefore X k → Prop
  | 0, _ => cs₀.1 ≤ cstr.sMax ∧ cs₀.2 ≤ cstr.maxComms
  | k + 1, c =>
      let cPrev : CommonInfoBefore X k := (Fin.init c.1, Fin.init c.2)
      let cs := commCountersFrom cs₀ cPrev
      let mOr := commOr (c.2 (Fin.last k))
      ObeysCommConstraintsFrom cstr cs₀ cPrev ∧
        (mOr = 1 → cstr.sMin ≤ cs.1 ∧ cs.2 < cstr.maxComms) ∧ (mOr = 0 → cs.1 < cstr.sMax)

/-- Stage-wise pathwise compliance of $c \in C_{k+1}$ initialized from $(0, 0)$. -/
def ObeysCommConstraints {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    (c : CommonInfoBefore X k) : Prop := ObeysCommConstraintsFrom cstr (0, 0) c

/-- Unfolding formula for `ObeysCommConstraints`. -/
lemma obeysCommConstraints_def {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    (c : CommonInfoBefore X k) :
    ObeysCommConstraints cstr c = ObeysCommConstraintsFrom cstr (0, 0) c := rfl

@[simp, grind =]
lemma obeysCommConstraintsFrom_zero {X : Bool → Type u} (cstr : CommConstraints) (cs₀ : ℕ × ℕ)
    (c : CommonInfoBefore X 0) :
    ObeysCommConstraintsFrom cstr cs₀ c ↔ cs₀.1 ≤ cstr.sMax ∧ cs₀.2 ≤ cstr.maxComms := Iff.rfl

/-- One-step peel characterization of `ObeysCommConstraintsFrom` at step $k + 1$. -/
lemma obeysCommConstraintsFrom_succ {X : Bool → Type u} (cstr : CommConstraints) (cs₀ : ℕ × ℕ)
    {k : ℕ} (c : CommonInfoBefore X (k + 1)) :
    ObeysCommConstraintsFrom cstr cs₀ c ↔
      let cPrev : CommonInfoBefore X k := (Fin.init c.1, Fin.init c.2)
      let cs := commCountersFrom cs₀ cPrev
      let mOr := commOr (c.2 (Fin.last k))
      ObeysCommConstraintsFrom cstr cs₀ cPrev ∧
        (mOr = 1 → cstr.sMin ≤ cs.1 ∧ cs.2 < cstr.maxComms) ∧ (mOr = 0 → cs.1 < cstr.sMax) :=
  Iff.rfl

@[simp, grind =]
lemma obeysCommConstraintsFrom_appendCommonInfo {X : Bool → Type u} (cstr : CommConstraints)
    (cs₀ : ℕ × ℕ) {k : ℕ} (c : CommonInfoBefore X k) (z : CommMsg X) (m : Bool → CommAct) :
    ObeysCommConstraintsFrom cstr cs₀ (appendCommonInfo c z m) ↔
      ObeysCommConstraintsFrom cstr cs₀ c ∧
        (commOr m = 1 →
          cstr.sMin ≤ (commCountersFrom cs₀ c).1 ∧ (commCountersFrom cs₀ c).2 < cstr.maxComms) ∧
        (commOr m = 0 → (commCountersFrom cs₀ c).1 < cstr.sMax) := by
  rw [obeysCommConstraintsFrom_succ]; simp [appendCommonInfo_fst, appendCommonInfo_snd]

@[simp]
lemma obeysCommConstraints_zero {X : Bool → Type u} (cstr : CommConstraints)
    (c : CommonInfoBefore X 0) : ObeysCommConstraints cstr c := ⟨Nat.zero_le _, Nat.zero_le _⟩

@[simp, grind =]
lemma obeysCommConstraints_appendCommonInfo {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    (c : CommonInfoBefore X k) (z : CommMsg X) (m : Bool → CommAct) :
    ObeysCommConstraints cstr (appendCommonInfo c z m) ↔
      ObeysCommConstraints cstr c ∧
        (commOr m = 1 →
          cstr.sMin ≤ (commCounters c).1 ∧ (commCounters c).2 < cstr.maxComms) ∧
        (commOr m = 0 → (commCounters c).1 < cstr.sMax) :=
  obeysCommConstraintsFrom_appendCommonInfo cstr (0, 0) c z m

/-- Any history obeying `ObeysCommConstraintsFrom` maintains $S^a_k \le s_{\max}$ and
$S^b_k \le N$. -/
theorem commCountersFrom_bounds_of_obeys {X : Bool → Type u} (cstr : CommConstraints)
    (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} {c : CommonInfoBefore X k}, ObeysCommConstraintsFrom cstr cs₀ c →
      (commCountersFrom cs₀ c).1 ≤ cstr.sMax ∧ (commCountersFrom cs₀ c).2 ≤ cstr.maxComms
  | 0, _, h => h
  | k + 1, c, ⟨hPrev, h1, h0⟩ => by
      obtain ⟨hb1, hb2⟩ := commCountersFrom_bounds_of_obeys cstr cs₀ hPrev
      rw [commCountersFrom_succ]
      rcases commOr_eq_zero_or_one (c.2 (Fin.last k)) with hm0 | hm1
      · rw [hm0, stepCommCounters_zero]; exact ⟨Nat.succ_le_of_lt (h0 hm0), hb2⟩
      · rw [hm1, stepCommCounters_one]; exact ⟨Nat.zero_le _, Nat.succ_le_of_lt (h1 hm1).2⟩

/-- Any history obeying `ObeysCommConstraints` has `S^a_k ≤ sMax` and `S^b_k ≤ maxComms`. -/
theorem commCounters_bounds_of_obeys {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    {c : CommonInfoBefore X k} (h : ObeysCommConstraints cstr c) :
    (commCounters c).1 ≤ cstr.sMax ∧ (commCounters c).2 ≤ cstr.maxComms :=
  commCountersFrom_bounds_of_obeys cstr (0, 0) h

/-- Under `ObeysCommConstraints`, total communications over the history never exceed `maxComms`. -/
theorem totalCommCount_le_maxComms_of_obeys {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    {c : CommonInfoBefore X k} (h : ObeysCommConstraints cstr c) :
    totalCommCount c ≤ cstr.maxComms := by
  rw [← snd_commCounters_eq]; exact (commCounters_bounds_of_obeys cstr h).2

private lemma suffix_silent_le_fst_commCountersFrom {X : Bool → Type u} (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} (c : CommonInfoBefore X k) {a : ℕ},
      a ≤ k → (∀ j : Fin k, a ≤ j.1 → commOr (c.2 j) = 0) → k - a ≤ (commCountersFrom cs₀ c).1
  | 0, _, _, _, _ => by omega
  | k + 1, c, a, ha, hsil => by
      by_cases hak : a = k + 1
      · omega
      · have hak' : a ≤ k := by omega
        have ih := suffix_silent_le_fst_commCountersFrom cs₀ (Fin.init c.1, Fin.init c.2) hak'
          (fun j hj ↦ hsil (Fin.castSucc j) hj)
        rw [commCountersFrom_succ, hsil (Fin.last k) hak', stepCommCounters_zero]
        dsimp only; omega

/-- Under `ObeysCommConstraintsFrom`, every contiguous silent interval $[a, b)$ has length at most
`cstr.sMax`. -/
theorem silent_run_length_le_sMax_of_obeysFrom {X : Bool → Type u} (cstr : CommConstraints)
    (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} {c : CommonInfoBefore X k}, ObeysCommConstraintsFrom cstr cs₀ c →
      ∀ {a b : ℕ}, a ≤ b → b ≤ k →
        (∀ j : Fin k, a ≤ j.1 → j.1 < b → commOr (c.2 j) = 0) → b - a ≤ cstr.sMax
  | 0, _, _, _, _, _, _, _ => by omega
  | k + 1, c, hc, a, b, hab, hbk, hsil => by
      by_cases hblt : b ≤ k
      · exact silent_run_length_le_sMax_of_obeysFrom cstr cs₀ hc.1 hab hblt
          (fun j hj1 hj2 ↦ hsil (Fin.castSucc j) hj1 hj2)
      · obtain rfl : b = k + 1 := by omega
        exact (suffix_silent_le_fst_commCountersFrom cs₀ c hab
          (fun j hj ↦ hsil j hj j.isLt)).trans (commCountersFrom_bounds_of_obeys cstr cs₀ hc).1

/-- Under `ObeysCommConstraints`, every contiguous silent interval $[a, b)$ has length at most
`cstr.sMax`. -/
theorem silent_run_length_le_sMax_of_obeys {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    {c : CommonInfoBefore X k} (hc : ObeysCommConstraints cstr c) {a b : ℕ}
    (hab : a ≤ b) (hbk : b ≤ k) (hsil : ∀ j : Fin k, a ≤ j.1 → j.1 < b → commOr (c.2 j) = 0) :
    b - a ≤ cstr.sMax :=
  silent_run_length_le_sMax_of_obeysFrom cstr (0, 0) hc hab hbk hsil

private lemma fst_commCountersFrom_le_since_comm {X : Bool → Type u} (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} (c : CommonInfoBefore X k) (i : Fin k),
      commOr (c.2 i) = 1 → (commCountersFrom cs₀ c).1 ≤ k - (i.1 + 1)
  | 0, _, i, _ => Fin.elim0 i
  | k + 1, c, i, hi => by
      rw [commCountersFrom_succ, stepCommCounters_def]
      split_ifs with hm
      · exact Nat.zero_le _
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · have ih := fst_commCountersFrom_le_since_comm cs₀ (Fin.init c.1, Fin.init c.2) i' hi
          have hiLt : i'.1 < k := i'.isLt
          rw [Fin.val_castSucc]; dsimp only at ih ⊢; omega
        · exact absurd hi hm

/-- Under `ObeysCommConstraints`, every communication step $j$ satisfies $s_{\min} \le j$. -/
theorem min_silent_before_comm_of_obeys {X : Bool → Type u} (cstr : CommConstraints) :
    ∀ {k : ℕ} {c : CommonInfoBefore X k},
      ObeysCommConstraints cstr c → ∀ j : Fin k, commOr (c.2 j) = 1 → cstr.sMin ≤ j.1
  | 0, _, _, j, _ => Fin.elim0 j
  | _ + 1, c, hc, j, hj => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact min_silent_before_comm_of_obeys cstr hc.1 j' hj
      · exact (hc.2.1 hj).1.trans (fst_commCounters_le (Fin.init c.1, Fin.init c.2))

/-- Under `ObeysCommConstraintsFrom`, any two communication steps $i < j$ satisfy
$s_{\min} \le j - (i + 1)$. -/
theorem min_silent_between_comms_of_obeysFrom {X : Bool → Type u} (cstr : CommConstraints)
    (cs₀ : ℕ × ℕ) :
    ∀ {k : ℕ} {c : CommonInfoBefore X k}, ObeysCommConstraintsFrom cstr cs₀ c →
      ∀ i j : Fin k, i < j → commOr (c.2 i) = 1 → commOr (c.2 j) = 1 → cstr.sMin ≤ j.1 - (i.1 + 1)
  | 0, _, _, i, _, _, _, _ => Fin.elim0 i
  | _ + 1, c, hc, i, j, hij, hi, hj => by
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · exact min_silent_between_comms_of_obeysFrom cstr cs₀ hc.1 i' j'
            (Fin.castSucc_lt_castSucc_iff.mp hij) hi hj
        · exact absurd hij (Nat.not_lt.mpr (Nat.le_of_lt j'.isLt))
      · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
        · rw [Fin.val_castSucc]
          exact (hc.2.1 hj).1.trans
            (fst_commCountersFrom_le_since_comm cs₀ (Fin.init c.1, Fin.init c.2) i' hi)
        · exact absurd hij (lt_irrefl _)

/-- Under `ObeysCommConstraints`, any two communication steps $i < j$ have at least `cstr.sMin`
silent steps strictly between them ($s_{\min} \le j - (i + 1)$). -/
theorem min_silent_between_comms_of_obeys {X : Bool → Type u} (cstr : CommConstraints) {k : ℕ}
    {c : CommonInfoBefore X k} (hc : ObeysCommConstraints cstr c)
    (i j : Fin k) (hij : i < j) (hi : commOr (c.2 i) = 1) (hj : commOr (c.2 j) = 1) :
    cstr.sMin ≤ j.1 - (i.1 + 1) :=
  min_silent_between_comms_of_obeysFrom cstr (0, 0) hc i j hij hi hj

/-- Both agents choosing $0$ yields `commOr = 0`. -/
@[simp]
lemma commOr_const_zero : commOr (fun _ ↦ 0) = 0 := by decide

/-- Both agents choosing $1$ yields `commOr = 1`. -/
@[simp]
lemma commOr_const_one : commOr (fun _ ↦ 1) = 1 := by decide

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Finite-type instance for communication prescriptions of agent `i`. -/
noncomputable local instance instFintypeConstrainedCommPresc (i : Bool) :
    Fintype (CommPrescription sys.State i) := by classical infer_instance
/-- Finite-type instance for control prescriptions of agent `i`. -/
noncomputable local instance instFintypeConstrainedCtrlPresc (i : Bool) :
    Fintype (CtrlPrescription sys.State sys.Action i) := by classical infer_instance
local instance instNonemptyConstrainedCommPresc (i : Bool) :
    Nonempty (CommPrescription sys.State i) := ⟨fun _ ↦ 0⟩
noncomputable local instance instNonemptyConstrainedCtrlPresc (i : Bool) :
    Nonempty (CtrlPrescription sys.State sys.Action i) :=
  ⟨fun _ ↦ Classical.arbitrary (sys.Action i)⟩

/-- Almost-sure compliance of a full-history joint strategy $\sigma$ in the noiseless model
($p_e = 0$). -/
def IsCommCompliantJoint (cstr : CommConstraints)
    (σ : JointStrategy sys.State sys.Action T) : Prop :=
  ∀ c : CommonInfoBefore sys.State T,
    0 < sys.probCommonBefore 0 le_rfl zero_le_one σ le_rfl c → ObeysCommConstraints cstr c

@[simp, grind =]
lemma isCommCompliantJoint_iff (cstr : CommConstraints)
    (σ : JointStrategy sys.State sys.Action T) :
    sys.IsCommCompliantJoint cstr σ ↔
      ∀ c : CommonInfoBefore sys.State T,
        0 < sys.probCommonBefore 0 le_rfl zero_le_one σ le_rfl c → ObeysCommConstraints cstr c :=
  Iff.rfl

/-- Almost-sure compliance of a centralized coordinator strategy $d$ in the noiseless model. -/
def IsCommCompliantCoord (cstr : CommConstraints)
    (d : CoordinatorStrategy sys.State sys.Action T) : Prop :=
  sys.IsCommCompliantJoint cstr d.toJointStrategy

@[simp, grind =]
lemma isCommCompliantCoord_iff (cstr : CommConstraints)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.IsCommCompliantCoord cstr d ↔ sys.IsCommCompliantJoint cstr d.toJointStrategy := Iff.rfl

/-- **Constrained Coordinator Reduction**: for every full-history joint strategy $\sigma$ obeying
`cstr` almost surely, there exists a compliant centralized coordinator strategy $d$ whose noiseless
expected total cost is at most that of $\sigma$. -/
theorem exists_compliantCoordinatorStrategy_le (cstr : CommConstraints) (ρ : ℝ)
    (σ : JointStrategy sys.State sys.Action T) (hσ : sys.IsCommCompliantJoint cstr σ) :
    ∃ d : CoordinatorStrategy sys.State sys.Action T,
      sys.IsCommCompliantCoord cstr d ∧
      sys.noiselessCoordExpectedCost ρ d ≤ sys.noiselessExpectedTotalCost ρ σ := by
  obtain ⟨s, hsComp, hsCost⟩ := sys.exists_simplifiedJointStrategy_le_stateDep_of_commonPred
    0 le_rfl zero_le_one (fun _ ↦ ρ) (ObeysCommConstraints cstr) σ hσ
  refine ⟨coordinatorEquivSimplified.symm s, ?_, ?_⟩
  · rwa [isCommCompliantCoord_iff, CoordinatorStrategy.toJointStrategy_def, Equiv.apply_symm_apply]
  · rwa [noiselessCoordExpectedCost_def, Equiv.apply_symm_apply, noiselessExpectedTotalCost_def,
      expectedTotalCost_def]

/-! ### Shared Noiseless Observation Probabilities and Bellman Infrastructure -/

/-- Noiseless silent-observation probability
$P(Z_t = \phi \mid \pi^{1,2}, \gamma^{1,2}) = \prod_i \sum_{x^i} \mathbf{1}_{\{\gamma^i(x^i) = 0\}}
\pi^i(x^i)$. -/
noncomputable def noiselessNoneProb (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : ℝ :=
  ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) 0

/-- Unfolding formula for `noiselessNoneProb`. -/
lemma noiselessNoneProb_def (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.noiselessNoneProb π γ = ∏ i : Bool, sys.prescMatchMass i (π i) (γ i) 0 := rfl

/-- Noiseless state-disclosure probability
$P(Z_t = \tilde{x}^{1,2} \mid \pi^{1,2}, \gamma^{1,2}) =
\mathbf{1}_{\{\max(\gamma^1(\tilde{x}^1), \gamma^2(\tilde{x}^2)) = 1\}}
\pi^1(\tilde{x}^1)\pi^2(\tilde{x}^2)$. -/
noncomputable def noiselessSomeProb (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) : ℝ :=
  (if commOr (fun i ↦ γ i (xObs i)) = 1 then 1 else 0) *
    ((π false (xObs false)).toReal * (π true (xObs true)).toReal)

/-- Unfolding formula for `noiselessSomeProb`. -/
lemma noiselessSomeProb_def (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) :
    sys.noiselessSomeProb π γ xObs =
      (if commOr (fun i ↦ γ i (xObs i)) = 1 then 1 else 0) *
        ((π false (xObs false)).toReal * (π true (xObs true)).toReal) := rfl

/-- Nonnegativity of `noiselessNoneProb`. -/
lemma noiselessNoneProb_nonneg (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : 0 ≤ sys.noiselessNoneProb π γ := by
  rw [noiselessNoneProb_def, Fintype.prod_bool]
  exact mul_nonneg (sys.prescMatchMass_nonneg _ _ _ _) (sys.prescMatchMass_nonneg _ _ _ _)

/-- Nonnegativity of `noiselessSomeProb`. -/
lemma noiselessSomeProb_nonneg (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) (xObs : ∀ i : Bool, sys.State i) :
    0 ≤ sys.noiselessSomeProb π γ xObs := by
  rw [noiselessSomeProb_def]
  exact mul_nonneg (by split_ifs <;> norm_num)
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

private lemma sum_jointState_prod_mul {α : Bool → Type u} [∀ i, Fintype (α i)]
    (f0 : α false → ℝ) (f1 : α true → ℝ) :
    (∑ x : ∀ i : Bool, α i, f0 (x false) * f1 (x true)) =
      (∑ x0 : α false, f0 x0) * (∑ x1 : α true, f1 x1) := by
  let e : (∀ i : Bool, α i) ≃ α false × α true :=
    { toFun := fun x ↦ (x false, x true), invFun := fun p i ↦ Bool.rec p.1 p.2 i
      left_inv := fun x ↦ by funext i; cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum]; rfl

/-- Total mass of the product belief $\pi^1 \otimes \pi^2$ over all joint states equals $1$. -/
lemma sum_jointBelief_eq_one (π : ∀ i : Bool, PMF (sys.State i)) :
    (∑ x : ∀ i : Bool, sys.State i,
      (π false (x false)).toReal * (π true (x true)).toReal) = 1 := by
  rw [sum_jointState_prod_mul (fun x0 ↦ (π false x0).toReal) (fun x1 ↦ (π true x1).toReal),
    PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, mul_one]

/-- Expansion of `noiselessNoneProb` as a sum over joint states where `commOr = 0`. -/
lemma noiselessNoneProb_eq_sum (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.noiselessNoneProb π γ =
      ∑ x : ∀ i : Bool, sys.State i,
        (if commOr (fun i ↦ γ i (x i)) = 0 then 1 else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) := by
  let g0 := fun x0 ↦ (if γ false x0 = 0 then (1 : ℝ) else 0) * (π false x0).toReal
  let g1 := fun x1 ↦ (if γ true x1 = 0 then (1 : ℝ) else 0) * (π true x1).toReal
  rw [noiselessNoneProb_def, Fintype.prod_bool, mul_comm, prescMatchMass_def, prescMatchMass_def,
    ← sum_jointState_prod_mul g0 g1]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : commOr (fun i ↦ γ i (x i)) = 0 ↔ γ false (x false) = 0 ∧ γ true (x true) = 0 :=
    commOr_eq_zero_iff
  by_cases h0 : γ false (x false) = 0 <;> by_cases h1 : γ true (x true) = 0 <;>
    simp only [g0, g1, h0, h1, hiff, and_true, and_false, ↓reduceIte] <;> ring

/-- Total noiseless observation probability over $\phi$ and all state disclosures equals $1$. -/
theorem noiselessNoneProb_add_sum_some (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.noiselessNoneProb π γ +
      (∑ xObs : ∀ i : Bool, sys.State i, sys.noiselessSomeProb π γ xObs) = 1 := by
  rw [sys.noiselessNoneProb_eq_sum]; simp_rw [noiselessSomeProb_def, ← Finset.sum_add_distrib]
  have h1 : ∀ x : ∀ i : Bool, sys.State i,
      (if commOr (fun i ↦ γ i (x i)) = 0 then (1 : ℝ) else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) +
        (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
          ((π false (x false)).toReal * (π true (x true)).toReal) =
        (π false (x false)).toReal * (π true (x true)).toReal := fun x ↦ by
    rcases commOr_eq_zero_or_one (fun i ↦ γ i (x i)) with hc0 | hc1
    · simp [hc0]
    · simp [hc1]
  simp_rw [h1]; exact sys.sum_jointBelief_eq_one π

/-- `noiselessNoneProb` never exceeds $1$. -/
lemma noiselessNoneProb_le_one (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) : sys.noiselessNoneProb π γ ≤ 1 := by
  linarith [sys.noiselessNoneProb_add_sum_some π γ,
    Finset.sum_nonneg fun xObs (_ : xObs ∈ Finset.univ) ↦ sys.noiselessSomeProb_nonneg π γ xObs]

/-- Silence probability is strictly less than $1$ iff some state disclosure has positive
probability. -/
lemma noiselessNoneProb_lt_one_iff_exists_some_pos (π : ∀ i : Bool, PMF (sys.State i))
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.noiselessNoneProb π γ < 1 ↔
      ∃ xObs : ∀ i : Bool, sys.State i, 0 < sys.noiselessSomeProb π γ xObs := by
  have hsum := sys.noiselessNoneProb_add_sum_some π γ
  refine ⟨fun hlt ↦ ?_, fun ⟨xObs, hpos⟩ ↦ ?_⟩
  · by_contra! hle
    linarith [Finset.sum_eq_zero fun xObs (_ : xObs ∈ Finset.univ) ↦
      le_antisymm (hle xObs) (sys.noiselessSomeProb_nonneg π γ xObs)]
  · linarith [Finset.single_le_sum (fun x _ ↦ sys.noiselessSomeProb_nonneg π γ x)
      (Finset.mem_univ xObs)]

private lemma prescMatchMass_le_one (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (mi : CommAct) : sys.prescMatchMass i πi γi mi ≤ 1 := by
  rw [prescMatchMass_def]
  refine (Finset.sum_le_sum fun _ _ ↦ ?_).trans_eq (PMF.sum_toReal_eq_one πi)
  split_ifs <;> [rw [one_mul]; simp [ENNReal.toReal_nonneg]]

@[simp]
lemma noiselessNoneProb_zero_presc (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessNoneProb π (fun _ _ ↦ 0) = 1 := by
  rw [noiselessNoneProb_def, Fintype.prod_bool]; simp [prescMatchMass_def, PMF.sum_toReal_eq_one]

@[simp]
lemma noiselessSomeProb_zero_presc (π : ∀ i : Bool, PMF (sys.State i))
    (xObs : ∀ i : Bool, sys.State i) : sys.noiselessSomeProb π (fun _ _ ↦ 0) xObs = 0 := by
  simp [noiselessSomeProb_def]

@[simp]
lemma noiselessNoneProb_one_presc (π : ∀ i : Bool, PMF (sys.State i)) :
    sys.noiselessNoneProb π (fun _ _ ↦ 1) = 0 := by
  rw [noiselessNoneProb_def, Fintype.prod_bool]; simp [prescMatchMass_def]

@[simp]
lemma noiselessSomeProb_one_presc (π : ∀ i : Bool, PMF (sys.State i))
    (xObs : ∀ i : Bool, sys.State i) :
    sys.noiselessSomeProb π (fun _ _ ↦ 1) xObs =
      (π false (xObs false)).toReal * (π true (xObs true)).toReal := by
  simp [noiselessSomeProb_def]

private lemma etaNoiseless_eq_self_of_prescMatchMass_eq_one (i : Bool) (πi : PMF (sys.State i))
    (γi : sys.State i → CommAct) (h1 : sys.prescMatchMass i πi γi 0 = 1) :
    sys.etaNoiseless i πi γi none = πi := by
  have hpos : 0 < sys.prescMatchMass i πi γi 0 := by linarith
  have hsumCompl :
      (∑ x : sys.State i, (1 - if γi x = 0 then (1 : ℝ) else 0) * (πi x).toReal) = 0 := by
    have hexp : ∀ x : sys.State i, (1 - if γi x = 0 then (1 : ℝ) else 0) * (πi x).toReal =
        (πi x).toReal - (if γi x = 0 then (1 : ℝ) else 0) * (πi x).toReal := fun _ ↦ by ring
    simp_rw [hexp]
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one, ← prescMatchMass_def, h1, sub_self]
  have hnn : ∀ x : sys.State i, 0 ≤ (1 - if γi x = 0 then (1 : ℝ) else 0) * (πi x).toReal :=
    fun _ ↦ mul_nonneg (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
  ext xi
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ xi) (PMF.apply_ne_top _ xi)).mp ?_
  rw [sys.toReal_etaNoiseless_none_of_pos i πi γi hpos xi, h1, div_one]
  linarith [le_antisymm
    ((Finset.single_le_sum (fun x _ ↦ hnn x) (Finset.mem_univ xi)).trans_eq hsumCompl) (hnn xi)]

@[simp]
lemma etaNoiseless_zero_presc (i : Bool) (πi : PMF (sys.State i)) :
    sys.etaNoiseless i πi (fun _ ↦ 0) none = πi :=
  etaNoiseless_eq_self_of_prescMatchMass_eq_one sys i πi (fun _ ↦ 0)
    (by simp [prescMatchMass_def, PMF.sum_toReal_eq_one])

/-- When `noiselessNoneProb π γ = 1`, conditioning on silence leaves each belief unchanged. -/
lemma etaNoiseless_eq_self_of_noiselessNoneProb_eq_one
    (π : ∀ i : Bool, PMF (sys.State i)) (γ : ∀ i : Bool, CommPrescription sys.State i)
    (hone : sys.noiselessNoneProb π γ = 1) (i : Bool) :
    sys.etaNoiseless i (π i) (γ i) none = π i := by
  rw [noiselessNoneProb_def, Fintype.prod_bool] at hone
  have h0le := prescMatchMass_le_one sys false (π false) (γ false) 0
  have h1le := prescMatchMass_le_one sys true (π true) (γ true) 0
  have h0nn := sys.prescMatchMass_nonneg false (π false) (γ false) 0
  have h1nn := sys.prescMatchMass_nonneg true (π true) (γ true) 0
  cases i <;>
    exact etaNoiseless_eq_self_of_prescMatchMass_eq_one sys _ _ _ (by nlinarith)

/-- When `noiselessNoneProb π γ = 0`, every state-disclosure probability equals the product prior
probability. -/
lemma noiselessSomeProb_eq_prod_of_noiselessNoneProb_eq_zero
    (π : ∀ i : Bool, PMF (sys.State i)) (γ : ∀ i : Bool, CommPrescription sys.State i)
    (hzero : sys.noiselessNoneProb π γ = 0) (xObs : ∀ i : Bool, sys.State i) :
    sys.noiselessSomeProb π γ xObs =
      (π false (xObs false)).toReal * (π true (xObs true)).toReal := by
  rw [sys.noiselessNoneProb_eq_sum] at hzero
  have hnn : ∀ x : ∀ i : Bool, sys.State i,
      0 ≤ (if commOr (fun i ↦ γ i (x i)) = 0 then (1 : ℝ) else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal) := fun _ ↦
    mul_nonneg (by split_ifs <;> norm_num) (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hterm0 := le_antisymm
    ((Finset.single_le_sum (fun x _ ↦ hnn x) (Finset.mem_univ xObs)).trans_eq hzero) (hnn xObs)
  rw [noiselessSomeProb_def]
  rcases commOr_eq_zero_or_one (fun i ↦ γ i (xObs i)) with hc0 | hc1
  · simp only [hc0, ↓reduceIte, one_mul] at hterm0; simp [hc0, hterm0]
  · simp [hc1]

/-! #### Common-Information Transition Probabilities and Prefix Inheritance -/

private lemma sum_pmf_map_toReal_mul {α β : Type u} [Fintype α] [Fintype β]
    (P : PMF α) (g : α → β) (w : β → ℝ) :
    (∑ b : β, ((P.map g) b).toReal * w b) = ∑ a : α, (P a).toReal * w (g a) := by
  classical
  have hterm : ∀ b : β, ((P.map g) b).toReal * w b =
      ∑ a : α, (if b = g a then (P a).toReal else 0) * w b := fun b ↦ by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [rfl; simp]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_eq_single (g a)]; · simp
  · intro _ _ hne; simp [hne]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Nonnegativity of `probCommonBefore`. -/
lemma probCommonBefore_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (c : CommonInfoBefore sys.State k) :
    0 ≤ sys.probCommonBefore pe hpe0 hpe1 σ hk c :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Nonnegativity of `probCommonAfter`. -/
lemma probCommonAfter_nonneg (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    0 ≤ sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [probCommonAfter_def]
  exact Finset.sum_nonneg fun _ _ ↦ by rw [probAfter_def]; exact ENNReal.toReal_nonneg

private lemma sum_probCommonAfter_mul (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (w : CommonInfoAfter sys.State t.1 → ℝ) :
    (∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter pe hpe0 hpe1 σ t cPlus * w cPlus) =
      ∑ τ : TrajAfter sys.State sys.Action t.1,
        (sys.rolloutAfter pe hpe0 hpe1 σ t τ).toReal * w τ.2 := by
  simp_rw [probCommonAfter_def, probAfter_def, Finset.sum_mul]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']

/-- At initial stage $k = 0$, the unique empty common-information history has probability $1$. -/
lemma probCommonBefore_zero_one (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (c : CommonInfoBefore sys.State 0) :
    sys.probCommonBefore pe hpe0 hpe1 σ (Nat.zero_le T) c = 1 := by
  rw [sys.probCommonBefore_eq_mul_sums, channelTraceWeight_zero, one_mul]
  have hsum1 : ∀ i : Bool, sys.sumLocalWeightBefore i (σ i) (Nat.zero_le T) c = 1 := fun i ↦ by
    rw [sys.sumLocalWeightBefore_eq]
    let e0 : sys.State i ≃ LocalHistBefore sys.State sys.Action i 0 :=
      { toFun := fun x0 ↦ (fun _ ↦ x0, Fin.elim0), invFun := fun hi ↦ hi.1 0
        left_inv := fun _ ↦ rfl
        right_inv := fun hi ↦
          Prod.ext (funext fun j ↦ by fin_cases j; rfl) (funext fun j ↦ Fin.elim0 j) }
    rw [← Equiv.sum_comp e0]; simp_rw [sys.localWeightBefore_zero_eq]
    exact PMF.sum_toReal_eq_one (sys.initDist i)
  rw [hsum1 false, hsum1 true, mul_one]

/-- Pre-communication common-information probability at stage $t + 1$ equals post-communication
common-information probability at stage $t$. -/
lemma probCommonBefore_succ_eq_after (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1) :
    sys.probCommonBefore pe hpe0 hpe1 σ t.isLt cPlus =
      sys.probCommonAfter pe hpe0 hpe1 σ t cPlus := by
  rw [sys.probCommonBefore_eq_mul_sums, sys.probCommonAfter_eq_mul_sums,
    sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter,
    sys.sumLocalWeightBefore_succ_eq_sumLocalWeightAfter]

private def appendCommonInfoEquiv (k : ℕ) :
    CommonInfoBefore sys.State k × CommMsg sys.State × (Bool → CommAct) ≃
      CommonInfoAfter sys.State k where
  toFun p := appendCommonInfo p.1 p.2.1 p.2.2
  invFun cPlus :=
    ((Fin.init cPlus.1, Fin.init cPlus.2), (cPlus.1 (Fin.last k), cPlus.2 (Fin.last k)))
  left_inv := fun ⟨_, _, _⟩ ↦ by simp [appendCommonInfo_fst, appendCommonInfo_snd]
  right_inv := fun cPlus ↦ Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self cPlus.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self cPlus.2)

/-- Reindexing a sum over `CommonInfoAfter` by prefix `c`, message `z`, and joint action `m`. -/
lemma sum_over_appendCommonInfo (k : ℕ) (f : CommonInfoAfter sys.State k → ℝ) :
    (∑ cPlus : CommonInfoAfter sys.State k, f cPlus) =
      ∑ c : CommonInfoBefore sys.State k, ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        f (appendCommonInfo c z m) := by
  rw [← Equiv.sum_comp (appendCommonInfoEquiv sys k), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

/-- Marginalizing `probCommonAfter` over `(z, m)` recovers `probCommonBefore`. -/
lemma sum_probCommonAfter_append_eq_before (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) :
    (∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo c z m)) =
      sys.probCommonBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt) c := by
  have hexpand : ∀ (z : CommMsg sys.State) (m : Bool → CommAct),
      sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo c z m) =
        channelTraceWeight pe c *
          ∑ h0 : LocalHistBefore sys.State sys.Action false t.1,
            ∑ h1 : LocalHistBefore sys.State sys.Action true t.1,
              (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) h0 c *
                sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) h1 c) *
                ((if m false = (σ false).comm t (h0, c) then 1 else 0) *
                  (if m true = (σ true).comm t (h1, c) then 1 else 0) *
                  (channelStepScalar pe z m *
                    msgLocalMatch false z (h0.1 (Fin.last t.1)) *
                    msgLocalMatch true z (h1.1 (Fin.last t.1)))) := fun z m ↦ by
    have hinit : (Fin.init (appendCommonInfo c z m).1, Fin.init (appendCommonInfo c z m).2) = c :=
      by simp [appendCommonInfo_fst, appendCommonInfo_snd]
    have hz : (appendCommonInfo c z m).1 (Fin.last t.1) = z := by simp [appendCommonInfo_fst]
    have hm : (appendCommonInfo c z m).2 (Fin.last t.1) = m := by simp [appendCommonInfo_snd]
    have hmul : ∀ (c0 s : ℝ) (f0 : LocalHistBefore sys.State sys.Action false t.1 → ℝ)
        (f1 : LocalHistBefore sys.State sys.Action true t.1 → ℝ),
        (c0 * s) * (∑ h0, f0 h0) * (∑ h1, f1 h1) =
          c0 * ∑ h0, ∑ h1, s * f0 h0 * f1 h1 := fun c0 s f0 f1 ↦ by
      rw [mul_assoc c0, mul_assoc c0]; congr 1
      rw [Finset.mul_sum _ _ s, Finset.sum_mul]
      refine Finset.sum_congr rfl fun h0 _ ↦ ?_
      rw [Finset.mul_sum]
    rw [sys.probCommonAfter_eq_mul_sums, channelTraceWeight_succ,
      ← sys.sum_localWeightBefore_comm_eq_sumLocalWeightAfter false (σ false) t,
      ← sys.sum_localWeightBefore_comm_eq_sumLocalWeightAfter true (σ true) t,
      hinit, hz, hm, hmul]
    congr 1
    exact Finset.sum_congr rfl fun h0 _ ↦ Finset.sum_congr rfl fun h1 _ ↦ by ring
  simp_rw [hexpand, ← Finset.mul_sum]
  rw [sys.probCommonBefore_eq_mul_sums, mul_assoc]
  congr 1
  have hswap :
      (∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        ∑ h0 : LocalHistBefore sys.State sys.Action false t.1,
          ∑ h1 : LocalHistBefore sys.State sys.Action true t.1,
            (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) h0 c *
              sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) h1 c) *
              ((if m false = (σ false).comm t (h0, c) then 1 else 0) *
                (if m true = (σ true).comm t (h1, c) then 1 else 0) *
                (channelStepScalar pe z m *
                  msgLocalMatch false z (h0.1 (Fin.last t.1)) *
                  msgLocalMatch true z (h1.1 (Fin.last t.1))))) =
      ∑ h0 : LocalHistBefore sys.State sys.Action false t.1,
        ∑ h1 : LocalHistBefore sys.State sys.Action true t.1,
          (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) h0 c *
            sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) h1 c) *
            ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
              (if m false = (σ false).comm t (h0, c) then 1 else 0) *
                (if m true = (σ true).comm t (h1, c) then 1 else 0) *
                (channelStepScalar pe z m *
                  msgLocalMatch false z (h0.1 (Fin.last t.1)) *
                  msgLocalMatch true z (h1.1 (Fin.last t.1))) := by
    have hs1 : ∀ z : CommMsg sys.State,
        (∑ m : Bool → CommAct,
          ∑ h0 : LocalHistBefore sys.State sys.Action false t.1,
            ∑ h1 : LocalHistBefore sys.State sys.Action true t.1,
              (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) h0 c *
                sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) h1 c) *
                ((if m false = (σ false).comm t (h0, c) then 1 else 0) *
                  (if m true = (σ true).comm t (h1, c) then 1 else 0) *
                  (channelStepScalar pe z m *
                    msgLocalMatch false z (h0.1 (Fin.last t.1)) *
                    msgLocalMatch true z (h1.1 (Fin.last t.1))))) =
        ∑ h0 : LocalHistBefore sys.State sys.Action false t.1,
          ∑ h1 : LocalHistBefore sys.State sys.Action true t.1,
            ∑ m : Bool → CommAct,
              (sys.localWeightBefore false (σ false) (Nat.le_of_lt t.isLt) h0 c *
                sys.localWeightBefore true (σ true) (Nat.le_of_lt t.isLt) h1 c) *
                ((if m false = (σ false).comm t (h0, c) then 1 else 0) *
                  (if m true = (σ true).comm t (h1, c) then 1 else 0) *
                  (channelStepScalar pe z m *
                    msgLocalMatch false z (h0.1 (Fin.last t.1)) *
                    msgLocalMatch true z (h1.1 (Fin.last t.1)))) := fun z ↦ by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    simp_rw [hs1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h0 _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h1 _ ↦ ?_
    simp_rw [← Finset.mul_sum]
  rw [hswap]
  have hinner1 : ∀ (h0 : LocalHistBefore sys.State sys.Action false t.1)
      (h1 : LocalHistBefore sys.State sys.Action true t.1),
      (∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        (if m false = (σ false).comm t (h0, c) then (1 : ℝ) else 0) *
          (if m true = (σ true).comm t (h1, c) then 1 else 0) *
          (channelStepScalar pe z m *
            msgLocalMatch false z (h0.1 (Fin.last t.1)) *
            msgLocalMatch true z (h1.1 (Fin.last t.1)))) = 1 := fun h0 h1 ↦ by
    let mChosen : Bool → CommAct :=
      Bool.rec ((σ false).comm t (h0, c)) ((σ true).comm t (h1, c))
    let xJoint : ∀ i : Bool, sys.State i :=
      Bool.rec (h0.1 (Fin.last t.1)) (h1.1 (Fin.last t.1))
    have hmCollapse : ∀ z : CommMsg sys.State,
        (∑ m : Bool → CommAct,
          (if m false = (σ false).comm t (h0, c) then (1 : ℝ) else 0) *
            (if m true = (σ true).comm t (h1, c) then 1 else 0) *
            (channelStepScalar pe z m *
              msgLocalMatch false z (h0.1 (Fin.last t.1)) *
              msgLocalMatch true z (h1.1 (Fin.last t.1)))) =
        (channelPMF pe hpe0 hpe1 xJoint mChosen z).toReal := fun z ↦ by
      rw [Finset.sum_eq_single mChosen]
      · have hf : mChosen false = (σ false).comm t (h0, c) := rfl
        have ht : mChosen true = (σ true).comm t (h1, c) := rfl
        rw [hf, ht, sys.toReal_channelPMF_eq_mul_msgLocalMatch]
        simp [xJoint]
      · intro m _ hmNe
        have hnot : ¬ (m false = (σ false).comm t (h0, c) ∧
            m true = (σ true).comm t (h1, c)) := fun ⟨h0', h1'⟩ ↦
          hmNe (funext fun i ↦ by cases i <;> [exact h0'; exact h1'])
        by_cases h0' : m false = (σ false).comm t (h0, c)
        · have h1' : m true ≠ (σ true).comm t (h1, c) := fun h1' ↦ hnot ⟨h0', h1'⟩
          simp [h0', h1']
        · simp [h0']
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    simp_rw [hmCollapse]
    exact PMF.sum_toReal_eq_one _
  simp_rw [hinner1, mul_one, ← Finset.mul_sum, ← Finset.sum_mul,
    ← sys.sumLocalWeightBefore_eq]

/-- Any positive-probability post-communication history has a positive-probability prefix. -/
lemma probCommonBefore_init_pos (pe : ℝ) (hpe0 : 0 ≤ pe) (hpe1 : pe ≤ 1)
    (σ : JointStrategy sys.State sys.Action T) (t : Fin T)
    (cPlus : CommonInfoAfter sys.State t.1)
    (hpos : 0 < sys.probCommonAfter pe hpe0 hpe1 σ t cPlus) :
    0 < sys.probCommonBefore pe hpe0 hpe1 σ (Nat.le_of_lt t.isLt)
      (Fin.init cPlus.1, Fin.init cPlus.2) := by
  let cPrev := (Fin.init cPlus.1, Fin.init cPlus.2)
  let zt := cPlus.1 (Fin.last t.1); let mt := cPlus.2 (Fin.last t.1)
  have hcEq : appendCommonInfo cPrev zt mt = cPlus := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self cPlus.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self cPlus.2)
  have h1 : 0 < sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo cPrev zt mt) := by rwa [hcEq]
  have hle1 : sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo cPrev zt mt) ≤
      ∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo cPrev zt m) :=
    Finset.single_le_sum
      (fun m _ ↦ sys.probCommonAfter_nonneg pe hpe0 hpe1 σ t (appendCommonInfo cPrev zt m))
      (Finset.mem_univ mt)
  have hle2 :
      (∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo cPrev zt m)) ≤
      ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        sys.probCommonAfter pe hpe0 hpe1 σ t (appendCommonInfo cPrev z m) :=
    Finset.single_le_sum
      (fun z _ ↦ Finset.sum_nonneg fun m _ ↦
        sys.probCommonAfter_nonneg pe hpe0 hpe1 σ t (appendCommonInfo cPrev z m))
      (Finset.mem_univ zt)
  rw [← sys.sum_probCommonAfter_append_eq_before pe hpe0 hpe1 σ t cPrev]
  exact lt_of_lt_of_le h1 (hle1.trans hle2)

private lemma obeysCommConstraints_of_probCommonBefore_pos_aux
    (cstr : CommConstraints) (σ : JointStrategy sys.State sys.Action T)
    (hσ : sys.IsCommCompliantJoint cstr σ) :
    ∀ (r k : ℕ) (_ : k + r = T) (c : CommonInfoBefore sys.State k),
      0 < sys.probCommonBefore 0 le_rfl zero_le_one σ (by omega) c → ObeysCommConstraints cstr c
  | 0, _, rfl, c, hpos => hσ c hpos
  | r + 1, k, _, c, hpos => by
      have hk : k < T := by omega
      rw [← sys.sum_probCommonAfter_append_eq_before 0 le_rfl zero_le_one σ ⟨k, hk⟩ c] at hpos
      by_contra hnot
      have hzero : (∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
          sys.probCommonAfter 0 le_rfl zero_le_one σ ⟨k, hk⟩ (appendCommonInfo c z m)) ≤ 0 := by
        refine Finset.sum_nonpos fun z _ ↦ Finset.sum_nonpos fun m _ ↦ ?_
        by_contra hlt
        have hp' : 0 < sys.probCommonBefore 0 le_rfl zero_le_one σ hk (appendCommonInfo c z m) := by
          rw [sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one σ ⟨k, hk⟩]
          exact not_le.mp hlt
        exact hnot (obeysCommConstraints_appendCommonInfo cstr c z m |>.mp
          (obeysCommConstraints_of_probCommonBefore_pos_aux cstr σ hσ r (k + 1) (by omega) _ hp')).1
      linarith

/-- Under a compliant joint strategy `σ`, every positive-probability common-information prefix at
any intermediate step $k \le T$ satisfies `ObeysCommConstraints cstr`. -/
lemma obeysCommConstraints_of_probCommonBefore_pos (cstr : CommConstraints)
    (σ : JointStrategy sys.State sys.Action T) (hσ : sys.IsCommCompliantJoint cstr σ)
    {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k)
    (hpos : 0 < sys.probCommonBefore 0 le_rfl zero_le_one σ hk c) :
    ObeysCommConstraints cstr c :=
  obeysCommConstraints_of_probCommonBefore_pos_aux sys cstr σ hσ (T - k) k
    (Nat.add_sub_of_le hk) c hpos

/-! #### Noiseless Coordinator One-Step Observation and Cost Decomposition -/

private noncomputable def noiselessStepTraj (d : CoordinatorStrategy sys.State sys.Action T)
    (t : Fin T) (τ₀ : TrajBefore sys.State sys.Action t.1) :
    TrajAfter sys.State sys.Action t.1 :=
  let x := τ₀.currJointState
  let m : Bool → CommAct := fun i ↦ d.commPresc t i τ₀.2 (x i)
  let cPlus : CommonInfoAfter sys.State t.1 := appendCommonInfo τ₀.2 (noiselessMsg x m) m
  (fun i ↦ ((τ₀.1 i).1, Fin.snoc (τ₀.1 i).2 (d.ctrlPresc t i cPlus (x i))), cPlus)

private lemma rolloutAfter_noiseless_coord_eq_map (d : CoordinatorStrategy sys.State sys.Action T)
    (t : Fin T) :
    sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t =
      (sys.rolloutBefore 0 le_rfl zero_le_one d.toJointStrategy t.1
        (Nat.le_of_lt t.isLt)).map (noiselessStepTraj sys d t) := by
  rw [rolloutAfter_def, ← PMF.bind_pure_comp]; congr 1; funext τ₀
  rw [stepCommCtrl_def]; dsimp only; rw [channelPMF_zero, PMF.pure_map]; rfl

private lemma sum_rolloutBefore_stateCommon_mul
    (σ : JointStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (f : (∀ i : Bool, sys.State i) → CommonInfoBefore sys.State k → ℝ) :
    (∑ τ₀ : TrajBefore sys.State sys.Action k,
        (sys.rolloutBefore 0 le_rfl zero_le_one σ k hk τ₀).toReal * f τ₀.currJointState τ₀.2) =
      ∑ c : CommonInfoBefore sys.State k, ∑ x : ∀ i : Bool, sys.State i,
        sys.probJointStateCommonBefore 0 le_rfl zero_le_one σ hk x c * f x c := by
  rw [← sum_pmf_map_toReal_mul (sys.rolloutBefore 0 le_rfl zero_le_one σ k hk)
    (fun τ₀ ↦ (τ₀.currJointState, τ₀.2)) (fun p ↦ f p.1 p.2),
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma pmf_map_pair_le_sum_snd {α β γ : Type u} [Fintype α] [Finite β]
    (P : PMF (α × β)) (f : α × β → γ) (x : γ) (c : β) :
    ((P.map (fun τ ↦ (f τ, τ.2)) (x, c)).toReal) ≤ ∑ a : α, (P (a, c)).toReal := by
  classical
  cases nonempty_fintype β
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]),
    Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · refine Finset.sum_le_sum fun _ _ ↦ ?_; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  · intro _ _ hne; refine Finset.sum_eq_zero fun _ _ ↦ ?_
    split_ifs with heq <;> [exact absurd (Prod.mk.inj heq).2.symm hne; simp]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma probJointStateCommonBefore_coord_eq
    (d : CoordinatorStrategy sys.State sys.Action T) {k : ℕ} (hk : k ≤ T)
    (x : ∀ i : Bool, sys.State i) (c : CommonInfoBefore sys.State k) :
    sys.probJointStateCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk x c =
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk c *
        ((sys.coordBeliefBefore d false k hk c (x false)).toReal *
          (sys.coordBeliefBefore d true k hk c (x true)).toReal) := by
  by_cases hpos : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk c
  · have hcond := sys.condJointStateProbBefore_eq_prod_coordBelief 0 le_rfl zero_le_one d hk x c
      hpos
    rw [condJointStateProbBefore_def, Fintype.prod_bool, div_eq_iff (ne_of_gt hpos)] at hcond
    linarith
  · have hzero := le_antisymm (not_lt.mp hpos)
      (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy hk c)
    have hle : sys.probJointStateCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk x c ≤
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk c := by
      rw [probJointStateCommonBefore_def, probCommonBefore_def]
      exact pmf_map_pair_le_sum_snd _ TrajBefore.currJointState x c
    rw [le_antisymm (hle.trans_eq hzero) ENNReal.toReal_nonneg, hzero, zero_mul]

private lemma probCommonAfter_noiseless_coord_indicator
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (z : CommMsg sys.State) (m : Bool → CommAct)
    [∀ x : ∀ i : Bool, sys.State i,
      Decidable (noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = z ∧
        (fun i ↦ d.commPresc t i c (x i)) = m)] :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c z m) =
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        ∑ x : ∀ i : Bool, sys.State i,
          (if noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = z ∧
              (fun i ↦ d.commPresc t i c (x i)) = m then (1 : ℝ) else 0) *
            ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
              (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal) := by
  classical
  have hLHS :
      sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t (appendCommonInfo c z m) =
        ∑ τ : TrajAfter sys.State sys.Action t.1,
          (sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t τ).toReal *
            (if τ.2 = appendCommonInfo c z m then 1 else 0) := by
    rw [← sum_probCommonAfter_mul sys 0 le_rfl zero_le_one d.toJointStrategy t
      (fun cPlus ↦ if cPlus = appendCommonInfo c z m then 1 else 0),
      Finset.sum_eq_single (appendCommonInfo c z m)]
    · simp
    · intro _ _ hne; simp [hne]
    · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  rw [hLHS, rolloutAfter_noiseless_coord_eq_map sys d t, sum_pmf_map_toReal_mul]
  have hcond : ∀ τ₀ : TrajBefore sys.State sys.Action t.1,
      (if (noiselessStepTraj sys d t τ₀).2 = appendCommonInfo c z m then (1 : ℝ) else 0) =
        if τ₀.2 = c then
          (if noiselessMsg τ₀.currJointState (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = z ∧
              (fun i ↦ d.commPresc t i c (τ₀.currJointState i)) = m then 1 else 0)
        else 0 := by
    intro τ₀
    let x₀ := τ₀.currJointState
    have hsnd : (noiselessStepTraj sys d t τ₀).2 =
        appendCommonInfo τ₀.2 (noiselessMsg x₀ (fun i ↦ d.commPresc t i τ₀.2 (x₀ i)))
          (fun i ↦ d.commPresc t i τ₀.2 (x₀ i)) := rfl
    rw [hsnd]
    by_cases hc : τ₀.2 = c
    · simp only [hc, ↓reduceIte]
      have hiff : appendCommonInfo c (noiselessMsg x₀ (fun i ↦ d.commPresc t i c (x₀ i)))
            (fun i ↦ d.commPresc t i c (x₀ i)) = appendCommonInfo c z m ↔
          noiselessMsg x₀ (fun i ↦ d.commPresc t i c (x₀ i)) = z ∧
            (fun i ↦ d.commPresc t i c (x₀ i)) = m :=
        ⟨fun heq ↦
          ⟨by simpa [appendCommonInfo_fst] using congr_fun (Prod.mk.inj heq).1 (Fin.last t.1),
            by simpa [appendCommonInfo_snd] using congr_fun (Prod.mk.inj heq).2 (Fin.last t.1)⟩,
          fun ⟨hz, hm⟩ ↦ by rw [hz, hm]⟩
      simp only [hiff]
      rfl
    · have hne : appendCommonInfo τ₀.2
          (noiselessMsg x₀ (fun i ↦ d.commPresc t i τ₀.2 (x₀ i)))
          (fun i ↦ d.commPresc t i τ₀.2 (x₀ i)) ≠
          appendCommonInfo c z m := fun heq ↦ hc (Prod.ext
        (by simpa [appendCommonInfo_fst] using congr_arg Fin.init (Prod.mk.inj heq).1)
        (by simpa [appendCommonInfo_snd] using congr_arg Fin.init (Prod.mk.inj heq).2))
      simp only [hc, hne, ↓reduceIte]
  simp_rw [hcond]
  rw [sum_rolloutBefore_stateCommon_mul sys d.toJointStrategy (Nat.le_of_lt t.isLt)
    (fun x c' ↦ if c' = c then
      (if noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = z ∧
          (fun i ↦ d.commPresc t i c (x i)) = m then 1 else 0) else 0),
    Finset.sum_eq_single c
      (fun _ _ hne ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hne])
      (fun habs ↦ absurd (Finset.mem_univ _) habs)]
  simp_rw [ite_true, probJointStateCommonBefore_coord_eq sys, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Noiseless transition probability of appending `(none, 0)` under coordinator strategy `d`. -/
lemma probCommonAfter_noiseless_none_zero
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c none (fun _ ↦ 0)) =
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        sys.noiselessNoneProb
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) := by
  classical
  rw [probCommonAfter_noiseless_coord_indicator sys, sys.noiselessNoneProb_eq_sum]; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1
  let m' : Bool → CommAct := fun i ↦ d.commPresc t i c (x i)
  have hiff : (noiselessMsg x m' = none ∧ m' = fun _ ↦ 0) ↔ commOr m' = 0 := by
    refine ⟨fun ⟨_, hm0⟩ ↦ by rw [hm0]; exact commOr_const_zero, fun hc0 ↦ ?_⟩
    obtain ⟨hf, ht⟩ := commOr_eq_zero_iff.mp hc0
    exact ⟨by rw [noiselessMsg_def, hc0]; rfl, funext fun b ↦ by cases b <;> [exact hf; exact ht]⟩
  simp [m', hiff]

/-- Noiseless transition probability of appending `(none, m)` vanishes whenever `m ≠ 0`. -/
lemma probCommonAfter_noiseless_none_of_ne
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) {m : Bool → CommAct} (hne : m ≠ fun _ ↦ 0) :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
      (appendCommonInfo c none m) = 0 := by
  by_contra hnz
  have hpos := lt_of_le_of_ne
    (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t _) (Ne.symm hnz)
  exact hne (funext fun i ↦ by
    simpa [appendCommonInfo_snd] using
      sys.noiseless_commAct_eq_zero_of_msg_none d.toJointStrategy t
        (appendCommonInfo c none m) hpos (by simp [appendCommonInfo_fst]) i)

/-- Noiseless transition probability of appending `(some xObs, d.commPresc t · c (xObs ·))`. -/
lemma probCommonAfter_noiseless_some_eq
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i) :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c (some xObs) (fun i ↦ d.commPresc t i c (xObs i))) =
      sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
        sys.noiselessSomeProb
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs := by
  classical
  rw [probCommonAfter_noiseless_coord_indicator sys, Finset.sum_eq_single xObs]
  · rw [noiselessSomeProb_def]; congr 1
    rcases commOr_eq_zero_or_one (fun i ↦ d.commPresc t i c (xObs i)) with hc0 | hc1
    · simp [noiselessMsg_def, hc0]
    · simp [noiselessMsg_def, hc1]
  · intro x _ hxNe
    have hnot : ¬ (noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = some xObs ∧
        (fun i ↦ d.commPresc t i c (x i)) = fun i ↦ d.commPresc t i c (xObs i)) := by
      rintro ⟨hz, _⟩; rw [noiselessMsg_def] at hz; split_ifs at hz; exact hxNe (Option.some.inj hz)
    simp [hnot]
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

/-- Noiseless transition probability of appending `(some xObs, m)` vanishes when `m` mismatches. -/
lemma probCommonAfter_noiseless_some_of_ne
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (xObs : ∀ i : Bool, sys.State i)
    {m : Bool → CommAct} (hne : m ≠ fun i ↦ d.commPresc t i c (xObs i)) :
    sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c (some xObs) m) = 0 := by
  classical
  rw [probCommonAfter_noiseless_coord_indicator sys]
  suffices (∑ x : ∀ i : Bool, sys.State i,
      (if noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = some xObs ∧
          (fun i ↦ d.commPresc t i c (x i)) = m then (1 : ℝ) else 0) *
        ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
          (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal)) = 0 by
    rw [this, mul_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have hnot : ¬ (noiselessMsg x (fun i ↦ d.commPresc t i c (x i)) = some xObs ∧
      (fun i ↦ d.commPresc t i c (x i)) = m) := by
    rintro ⟨hz, hm⟩; rw [noiselessMsg_def] at hz; split_ifs at hz
    cases Option.some.inj hz; exact hne hm.symm
  simp [hnot]

/-- Dichotomy for any positive-probability noiseless post-communication step under `d`. -/
lemma pos_probCommonAfter_noiseless_cases
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (c : CommonInfoBefore sys.State t.1) (z : CommMsg sys.State) (m : Bool → CommAct)
    (hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
      (appendCommonInfo c z m)) :
    (z = none ∧ m = (fun _ ↦ 0) ∧ commOr m = 0 ∧
      0 < sys.noiselessNoneProb
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c)) ∨
    ∃ xObs : ∀ i : Bool, sys.State i,
      z = some xObs ∧ m = (fun i ↦ d.commPresc t i c (xObs i)) ∧ commOr m = 1 ∧
      0 < sys.noiselessSomeProb
        (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
        (fun i ↦ d.commPresc t i c) xObs := by
  cases z with
  | none =>
      have hm : m = fun _ ↦ 0 := by
        by_contra hne; linarith [sys.probCommonAfter_noiseless_none_of_ne d t c hne]
      subst hm; rw [sys.probCommonAfter_noiseless_none_zero] at hpos
      refine Or.inl ⟨rfl, rfl, commOr_const_zero, ?_⟩
      by_contra hnp
      rw [le_antisymm (not_lt.mp hnp) (sys.noiselessNoneProb_nonneg _ _), mul_zero] at hpos
      linarith
  | some xObs =>
      have hm : m = fun i ↦ d.commPresc t i c (xObs i) := by
        by_contra hne; linarith [sys.probCommonAfter_noiseless_some_of_ne d t c xObs hne]
      subst hm; rw [sys.probCommonAfter_noiseless_some_eq] at hpos
      have hsp : 0 < sys.noiselessSomeProb
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
          (fun i ↦ d.commPresc t i c) xObs := by
        by_contra hnp
        rw [le_antisymm (not_lt.mp hnp) (sys.noiselessSomeProb_nonneg _ _ _), mul_zero] at hpos
        linarith
      have hm1 : commOr (fun i ↦ d.commPresc t i c (xObs i)) = 1 := by
        rcases commOr_eq_zero_or_one (fun i ↦ d.commPresc t i c (xObs i)) with hc0 | hc1
        · rw [noiselessSomeProb_def, hc0] at hsp; norm_num at hsp
        · exact hc1
      exact Or.inr ⟨xObs, rfl, rfl, hm1, hsp⟩

/-- Stage-$t$ expected cost of a coordinator strategy `d` decomposed into `coordBeliefBefore` and
`coordBeliefAfter`. -/
lemma stageExpectedCost_coord_eq
    (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T) :
    sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy t =
      (∑ c : CommonInfoBefore sys.State t.1,
        sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (ρ * ∑ x : ∀ i : Bool, sys.State i,
            (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0) *
              ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal))) +
      ∑ cPlus : CommonInfoAfter sys.State t.1,
        sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
          ∑ x : ∀ i : Bool, sys.State i,
            sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
              ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                (sys.coordBeliefAfter d true t cPlus (x true)).toReal) := by
  rw [stageExpectedStateDepCost_def]; simp_rw [mul_add, Finset.sum_add_distrib]; rw [add_comm]
  congr 1
  · rw [rolloutAfter_noiseless_coord_eq_map sys d t, sum_pmf_map_toReal_mul]
    have hcomm : ∀ τ₀ : TrajBefore sys.State sys.Action t.1,
        ρ * (if commOr (noiselessStepTraj sys d t τ₀).currCommAct = 1 then (1 : ℝ) else 0) =
          ρ * (if commOr (fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i)) = 1 then 1 else 0) :=
      fun τ₀ ↦ by
        have hact : (noiselessStepTraj sys d t τ₀).currCommAct =
            fun i ↦ d.commPresc t i τ₀.2 (τ₀.currJointState i) :=
          funext fun i ↦ by simp [noiselessStepTraj, TrajAfter.currCommAct_apply]
        rw [hact]
    simp_rw [hcomm]
    rw [sum_rolloutBefore_stateCommon_mul sys d.toJointStrategy (Nat.le_of_lt t.isLt)
      (fun x c ↦ ρ * (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp_rw [probJointStateCommonBefore_coord_eq sys]; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hctrlEq :
        (∑ τ : TrajAfter sys.State sys.Action t.1,
            (sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t τ).toReal *
              sys.controlCost t τ.currJointState τ.currJointAction) =
          ∑ τ : TrajAfter sys.State sys.Action t.1,
            (sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t τ).toReal *
              sys.controlCost t τ.currJointState
                (fun i ↦ d.ctrlPresc t i τ.2 (τ.currJointState i)) := by
      rw [rolloutAfter_noiseless_coord_eq_map sys d t, sum_pmf_map_toReal_mul,
        sum_pmf_map_toReal_mul]
      refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
      congr 2; funext i; simp [noiselessStepTraj, TrajAfter.currJointAction_apply]
    rw [hctrlEq,
      ← sum_pmf_map_toReal_mul (sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t)
        (fun τ ↦ (τ.currJointState, τ.2))
        (fun p ↦ sys.controlCost t p.1 (fun i ↦ d.ctrlPresc t i p.2 (p.1 i))),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
    by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hcond := sys.condJointStateProbAfter_eq_prod_coordBelief 0 le_rfl zero_le_one d t x
        cPlus hpos
      rw [condJointStateProbAfter_def, probJointStateCommonAfter_def, Fintype.prod_bool,
        div_eq_iff (ne_of_gt hpos)] at hcond
      rw [hcond]; ring
    · have hzero := le_antisymm (not_lt.mp hpos)
        (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
      rw [hzero, zero_mul]; refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hle : (((sys.rolloutAfter 0 le_rfl zero_le_one d.toJointStrategy t).map
          (fun τ ↦ (τ.currJointState, τ.2)) (x, cPlus)).toReal) ≤
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus := by
        rw [probCommonAfter_def]
        exact pmf_map_pair_le_sum_snd _ TrajAfter.currJointState x cPlus
      rw [le_antisymm (hle.trans_eq hzero) ENNReal.toReal_nonneg, zero_mul]

end TwoAgentCommMDP

end Papers.arxiv_2104_10923
