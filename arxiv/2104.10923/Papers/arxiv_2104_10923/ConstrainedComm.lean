module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Sudhakara, Dhruva Kartik, Rahul Jain,
   Ashutosh Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem",
   arXiv:2104.10923 (v1), https://arxiv.org/abs/2104.10923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2104_10923.ConstrainedCounterexample
public import Papers.arxiv_2104_10923.DefenderExample

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Extended-Real Constrained Coordinator Dynamic Program and Cyber-Defense Application

This module completes the formalization of Section 6
(`constrained.tex`, lines 8–31) of Sudhakara, Kartik, Jain, and
Nayyar, "Optimal communication and control strategies in a multi-agent MDP problem"
(`arXiv:2104.10923v1`), under standard Lean axioms.

Building on the pathwise communication constraint carriers in `ConstrainedModel`, the verbatim
coordinator dynamic program in `ConstrainedVerbatimDP`, and the horizon-$3$ boundary
counterexample in `ConstrainedCounterexample`, we establish:
1. **Extended-real (`EReal`) constrained coordinator dynamic program**: Minimizing in `EReal` over
   locally admissible prescriptions `IsLocallyAdmissiblePresc` (evaluating to $\top$ via
   `Finset.inf` on infeasible counter states) characterizes strategy-class feasibility via
   `constrainedDPValueBefore < ⊤` (`exists_compliantJoint_iff_constrainedDPValue_lt_top`) and
   yields a compliant, globally optimal coordinator strategy `optConstrainedCoordinatorStrategy`
   across all parameter regimes `(T, sMin, sMax, N)` (`optConstrainedCoordinatorStrategy_optimal`).
2. **Intended-domain cyber-defense instantiation**: Instantiates both
   `paperConstrainedCoordinatorStrategy_optimal` and `optConstrainedCoordinatorStrategy_optimal` on
   the two-stage symmetric cyber-defense model `defenderDetMDP 2 defenderRatesSymmetric` under
   communication constraints, proving compliance, value equality, and explicit quantitative bounds
   against `adaptiveCoordStrategy 2`.

## Main declarations

- `Papers.arxiv_2104_10923.TwoAgentCommMDP.IsLocallyAdmissiblePresc`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.admissiblePrescFinset`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.constrainedDPValueBefore`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.constrainedDPValueAfter`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.optConstrainedCoordinatorStrategy`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.exists_compliantJoint_iff_constrainedDPValue_lt_top`,
  `Papers.arxiv_2104_10923.TwoAgentCommMDP.optConstrainedCoordinatorStrategy_optimal`, and
  `paperConstrainedDPValueBefore_eq_constrainedDPValueBefore_of_horizon_le` (in
  `Papers.arxiv_2104_10923.TwoAgentCommMDP`): sharp `EReal`-valued constrained dynamic program,
  feasibility characterization, global optimality, and exact agreement with the verbatim Theorem 3
  dynamic program when $T \le N \lor T \le s_{\max}$.
- `Papers.arxiv_2104_10923.defenderConstrainedParams`,
  `Papers.arxiv_2104_10923.defenderDetMDP_adaptiveCoord_isCommCompliantJoint`,
  `Papers.arxiv_2104_10923.defenderDetMDP_constrained_optimal`: non-vacuous constrained-DP
  instantiation on the two-agent cyber-defense model.

## Source correspondence

- `constrained.tex`:
  - Constraints (1)–(3) and Theorem 3 (``, eqs. (39)–(40), lines 9–31):
    `IsLocallyAdmissiblePresc`, `constrainedDPValueBefore`, `constrainedDPValueAfter`,
    `optConstrainedCoordinatorStrategy`, `exists_compliantJoint_iff_constrainedDPValue_lt_top`,
    `optConstrainedCoordinatorStrategy_optimal`.
- `experiments.tex`:
  - Section 7 cyber-defense application under communication constraints:
    `defenderConstrainedParams`, `defenderDetMDP_adaptiveCoord_isCommCompliantJoint`,
    `defenderDetMDP_constrained_optimal`.

## Formalization notes

When both $N < T$ and $s_{\max} < T$, the boundary prescription substitution in Theorem 3
(`constrained.tex`, lines 30–31) assigns finite continuation cost at the dead-end counter state
$(s^a, s^b) = (s_{\max}, N)$ (`paperConstrainedDP_deadEnd_counterexample` in
`ConstrainedCounterexample`). Minimizing in `EReal` over `IsLocallyAdmissiblePresc` assigns $\top$
to infeasible counter states and repairs the Bellman recursion across all $(T, s_{\min}, s_{\max},
N)$ (`optConstrainedCoordinatorStrategy_optimal`).
-/

@[expose] public section

open scoped BigOperators ENNReal

universe u

namespace Papers.arxiv_2104_10923

open ProbabilityTheory

/-! ### 1. Extended-Real (`EReal`) Constrained Coordinator Dynamic Program -/

namespace TwoAgentCommMDP

variable {T : ℕ} (sys : TwoAgentCommMDP.{u} T)

/-- Finite-type instance for communication prescriptions of agent `i`. -/
noncomputable local instance instFintypeConstrainedComm (i : Bool) :
    Fintype (CommPrescription sys.State i) := by classical infer_instance
/-- Finite-type instance for control prescriptions of agent `i`. -/
noncomputable local instance instFintypeConstrainedCtrl (i : Bool) :
    Fintype (CtrlPrescription sys.State sys.Action i) := by classical infer_instance
local instance instNonemptyConstrainedComm (i : Bool) :
    Nonempty (CommPrescription sys.State i) := ⟨fun _ ↦ 0⟩
noncomputable local instance instNonemptyConstrainedCtrl (i : Bool) :
    Nonempty (CtrlPrescription sys.State sys.Action i) :=
  ⟨fun _ ↦ Classical.arbitrary (sys.Action i)⟩

/-- Local admissibility of a communication prescription pair $\gamma = (\gamma^1, \gamma^2)$ at
pre-communication belief $\pi$ and counter state `cs = (s^a, s^b)`:
- If communication occurs with positive probability (`noiselessNoneProb π γ < 1`), then
  `sMin ≤ s^a` and `s^b < N`.
- If silence occurs with positive probability (`0 < noiselessNoneProb π γ`), then `s^a < sMax`. -/
def IsLocallyAdmissiblePresc (cstr : CommConstraints)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) : Prop :=
  (sys.noiselessNoneProb π γ < 1 → cstr.sMin ≤ cs.1 ∧ cs.2 < cstr.maxComms) ∧
    (0 < sys.noiselessNoneProb π γ → cs.1 < cstr.sMax)

@[simp, grind =]
lemma isLocallyAdmissiblePresc_iff (cstr : CommConstraints)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    sys.IsLocallyAdmissiblePresc cstr π cs γ ↔
      (sys.noiselessNoneProb π γ < 1 → cstr.sMin ≤ cs.1 ∧ cs.2 < cstr.maxComms) ∧
        (0 < sys.noiselessNoneProb π γ → cs.1 < cstr.sMax) :=
  Iff.rfl

/-- Guarded `EReal` probability-weighted continuation helper: returns `0` when `p = 0` so that
zero-probability branches with infinite continuation cost `⊤` contribute `0`. -/
noncomputable def erealProbMul (p : ℝ) (v : EReal) : EReal :=
  if p = 0 then 0 else (p : EReal) * v

private lemma erealProbMul_zero_left (v : EReal) : erealProbMul 0 v = 0 := by
  simp [erealProbMul]

private lemma erealProbMul_coe (p r : ℝ) : erealProbMul p (r : EReal) = ((p * r : ℝ) : EReal) := by
  unfold erealProbMul
  split_ifs with hp
  · simp [hp]
  · rw [← EReal.coe_mul]

private lemma erealProbMul_ne_bot {p : ℝ} (hp : 0 ≤ p) {v : EReal} (hv : v ≠ ⊥) :
    erealProbMul p v ≠ ⊥ := by
  unfold erealProbMul
  split_ifs with hp0
  · exact EReal.zero_ne_bot
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    cases v using EReal.rec with
    | bot => exact absurd rfl hv
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hp_pos]; simp

private lemma erealProbMul_eq_top_iff {p : ℝ} (hp : 0 < p) {v : EReal} :
    erealProbMul p v = ⊤ ↔ v = ⊤ := by
  have hp0 : p ≠ 0 := ne_of_gt hp
  simp only [erealProbMul, hp0, ↓reduceIte]
  refine ⟨fun h ↦ ?_, fun hv ↦ by rw [hv]; exact EReal.coe_mul_top_of_pos hp⟩
  cases v using EReal.rec with
  | bot =>
      have hle : (p : EReal) * ⊥ ≤ (p : EReal) * 0 :=
        mul_le_mul_of_nonneg_left bot_le (EReal.coe_nonneg.mpr hp.le)
      rw [mul_zero, h] at hle
      simp at hle
  | coe r => rw [← EReal.coe_mul] at h; exact absurd h (EReal.coe_ne_top _)
  | top => rfl

private lemma erealProbMul_mono {p : ℝ} (hp : 0 ≤ p) {v₁ v₂ : EReal} (hle : v₁ ≤ v₂) :
    erealProbMul p v₁ ≤ erealProbMul p v₂ := by
  unfold erealProbMul
  split_ifs with hp0
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left hle (EReal.coe_nonneg.mpr hp)

private lemma erealProbMul_mul_assoc {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {v : EReal} (hv : v ≠ ⊥) :
    erealProbMul p (erealProbMul q v) = erealProbMul (p * q) v := by
  by_cases hp0 : p = 0
  · simp [hp0, erealProbMul]
  · by_cases hq0 : q = 0
    · simp [hq0, erealProbMul]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hpq0 : p * q ≠ 0 := ne_of_gt (mul_pos hp_pos hq_pos)
      simp only [erealProbMul, hp0, hq0, hpq0, ↓reduceIte]
      cases v using EReal.rec with
      | bot => exact absurd rfl hv
      | coe r => simp only [← EReal.coe_mul, mul_assoc]
      | top =>
          rw [EReal.coe_mul_top_of_pos hq_pos, EReal.coe_mul_top_of_pos hp_pos,
            EReal.coe_mul_top_of_pos (mul_pos hp_pos hq_pos)]

private lemma erealProbMul_add_distrib {p : ℝ} (hp : 0 ≤ p)
    {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    erealProbMul p (a + b) = erealProbMul p a + erealProbMul p b := by
  by_cases hp0 : p = 0
  · simp [hp0, erealProbMul]
  · have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hpb_ne_bot : (p : EReal) * b ≠ ⊥ := by
      have h := erealProbMul_ne_bot hp hb
      simpa [erealProbMul, hp0] using h
    simp only [erealProbMul, hp0, ↓reduceIte]
    cases a using EReal.rec with
    | bot => exact absurd rfl ha
    | top =>
        rw [EReal.top_add_of_ne_bot hb, EReal.coe_mul_top_of_pos hp_pos,
          EReal.top_add_of_ne_bot hpb_ne_bot]
    | coe ra =>
        cases b using EReal.rec with
        | bot => exact absurd rfl hb
        | top =>
            rw [EReal.coe_add_top, EReal.coe_mul_top_of_pos hp_pos, ← EReal.coe_mul,
              EReal.coe_add_top]
        | coe rb =>
            simp only [← EReal.coe_add, ← EReal.coe_mul, mul_add]

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (((∑ i ∈ s, f i) : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : (∑ i ∈ s, f i) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact EReal.add_ne_bot_iff.mpr ⟨hf a (Finset.mem_insert_self a s),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_eq_top_iff {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) :
    (∑ i ∈ s, f i) = ⊤ ↔ ∃ i ∈ s, f i = ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_bot := hf a (Finset.mem_insert_self a s)
      have hs_bot := sum_ereal_ne_bot s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [Finset.sum_insert ha]
      refine ⟨fun htop ↦ ?_, fun ⟨i, hi, hitop⟩ ↦ ?_⟩
      · cases ha_eq : f a using EReal.rec with
        | bot => exact absurd ha_eq ha_bot
        | top => exact ⟨a, Finset.mem_insert_self a s, ha_eq⟩
        | coe _ =>
            rw [ha_eq, EReal.coe_add_eq_top_iff] at htop
            obtain ⟨i, hi, hitop⟩ := (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).mp htop
            exact ⟨i, Finset.mem_insert_of_mem hi, hitop⟩
      · rcases Finset.mem_insert.mp hi with rfl | his
        · rw [hitop, EReal.top_add_of_ne_bot hs_bot]
        · have hstop : (∑ j ∈ s, f j) = ⊤ :=
            (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)).mpr ⟨i, his, hitop⟩
          rw [hstop]
          cases ha_eq : f a using EReal.rec with
          | bot => exact absurd ha_eq ha_bot
          | top => rfl
          | coe _ => exact EReal.coe_add_top _

private lemma erealProbMul_finset_sum {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 ≤ p)
    (f : ι → EReal) (hf : ∀ i ∈ s, f i ≠ ⊥) :
    erealProbMul p (∑ i ∈ s, f i) = ∑ i ∈ s, erealProbMul p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [erealProbMul]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        erealProbMul_add_distrib hp (hf a (Finset.mem_insert_self a s))
          (sum_ereal_ne_bot s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma coe_add_le_coe_add_ereal (r : ℝ) {x y : EReal} (h : x ≤ y) :
    (r : EReal) + x ≤ (r : EReal) + y := by
  cases x using EReal.rec with
  | bot =>
      rw [EReal.add_bot]
      exact bot_le
  | top =>
      rw [top_unique h]
  | coe rx =>
      cases y using EReal.rec with
      | bot => exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot rx)
      | top => rw [EReal.coe_add_top]; exact le_top
      | coe ry =>
          rw [← EReal.coe_add, ← EReal.coe_add]
          exact EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp h])

/-- Extended-real Bellman control expression at `πPlus` and `cs` under `lam` and `vNext`. -/
noncomputable def constrainedBellmanCtrlStepEReal (t : Fin T)
    (vNext : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal)
    (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (lam : ∀ i : Bool, CtrlPrescription sys.State sys.Action i) : EReal :=
  (((∑ x : ∀ i : Bool, sys.State i,
      sys.controlCost t x (fun i ↦ lam i (x i)) *
        ((πPlus false (x false)).toReal * (πPlus true (x true)).toReal)) : ℝ) : EReal) +
    vNext (fun i ↦ sys.betaUpdate i t (πPlus i) (lam i)) cs

/-- Extended-real Bellman communication expression at `π` and `cs` under `γ` and `vAfter`. -/
noncomputable def constrainedBellmanCommStepEReal (ρ : ℝ)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) : EReal :=
  (((ρ * ∑ x : ∀ i : Bool, sys.State i,
      (if commOr (fun i ↦ γ i (x i)) = 1 then 1 else 0) *
        ((π false (x false)).toReal * (π true (x true)).toReal)) : ℝ) : EReal) +
    erealProbMul (sys.noiselessNoneProb π γ)
      (vAfter (fun i ↦ sys.etaNoiseless i (π i) (γ i) none) (cs.1 + 1, cs.2)) +
    ∑ xObs : ∀ i : Bool, sys.State i,
      erealProbMul (sys.noiselessSomeProb π γ xObs)
        (vAfter (fun i ↦ PMF.pure (xObs i)) (0, cs.2 + 1))

/-- Finite set of locally admissible communication prescription pairs at `(π, cs)`. -/
noncomputable def admissiblePrescFinset (cstr : CommConstraints)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    Finset (∀ i : Bool, CommPrescription sys.State i) :=
  @Finset.filter _ (sys.IsLocallyAdmissiblePresc cstr π cs)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Membership in `admissiblePrescFinset` characterizes `IsLocallyAdmissiblePresc`. -/
@[simp]
lemma mem_admissiblePrescFinset (cstr : CommConstraints)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (γ : ∀ i : Bool, CommPrescription sys.State i) :
    γ ∈ sys.admissiblePrescFinset cstr π cs ↔ sys.IsLocallyAdmissiblePresc cstr π cs γ := by
  simp [admissiblePrescFinset]

/-- Backward-recursion fuel helper for `constrainedDPValueBefore`. -/
noncomputable def constrainedDPAux (cstr : CommConstraints) (ρ : ℝ) :
    ℕ → ℕ → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal
  | 0, _, _, _ => 0
  | r + 1, k, π, cs =>
      if hk : k < T then
        let t : Fin T := ⟨k, hk⟩
        let vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal := fun πPlus cs' ↦
          Finset.univ.inf
            (sys.constrainedBellmanCtrlStepEReal t (constrainedDPAux cstr ρ r (k + 1)) πPlus cs')
        (sys.admissiblePrescFinset cstr π cs).inf
          (sys.constrainedBellmanCommStepEReal ρ vAfter π cs)
      else 0

/-- Repaired extended-real pre-communication constrained Bellman value function
$V^{\mathrm{cstr}}_{k+1}(\pi^1, \pi^2, s^a, s^b) \in \mathrm{EReal}$, minimizing over locally
admissible prescriptions `IsLocallyAdmissiblePresc` (evaluating to `⊤` when no locally admissible
prescription has finite continuation value) with terminal value `0` at $k = T$. -/
noncomputable def constrainedDPValueBefore (cstr : CommConstraints) (ρ : ℝ)
    (k : ℕ) (_hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) : EReal :=
  sys.constrainedDPAux cstr ρ (T - k) k π cs

/-- Repaired extended-real post-communication constrained Bellman value function
$V^{\mathrm{cstr}}_{(t+1)^+}(\pi^1, \pi^2, s^a, s^b) \in \mathrm{EReal}$. -/
noncomputable def constrainedDPValueAfter (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) : EReal :=
  Finset.univ.inf
    (sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
      πPlus cs)

@[simp]
theorem constrainedDPValueBefore_last (cstr : CommConstraints) (ρ : ℝ)
    (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedDPValueBefore cstr ρ T le_rfl π cs = 0 := by
  rw [constrainedDPValueBefore, Nat.sub_self]; rfl

/-- Exact Bellman recursion of `constrainedDPValueBefore` at stage $k < T$. -/
theorem constrainedDPValueBefore_lt (cstr : CommConstraints) (ρ : ℝ)
    {k : ℕ} (hk : k < T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedDPValueBefore cstr ρ k (Nat.le_of_lt hk) π cs =
      (sys.admissiblePrescFinset cstr π cs).inf
        (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ ⟨k, hk⟩)
          π cs) := by
  have hsub : T - k = (T - (k + 1)) + 1 := by omega
  rw [constrainedDPValueBefore, hsub]
  simp only [constrainedDPAux, hk, ↓reduceDIte]
  rfl

private lemma constrainedDPAux_ne_bot (cstr : CommConstraints) (ρ : ℝ) :
    ∀ (r k : ℕ) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ),
      sys.constrainedDPAux cstr ρ r k π cs ≠ ⊥
  | 0, _, _, _ => EReal.zero_ne_bot
  | r + 1, k, π, cs => by
      rw [constrainedDPAux]
      split_ifs with hk
      · let t : Fin T := ⟨k, hk⟩
        let vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal := fun πPlus cs' ↦
          Finset.univ.inf
            (sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPAux cstr ρ r (k + 1))
              πPlus cs')
        have hvAfter_ne_bot : ∀ πPlus cs', vAfter πPlus cs' ≠ ⊥ := by
          intro πPlus cs'
          obtain ⟨lam, _, hlam⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
            (sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPAux cstr ρ r (k + 1))
              πPlus cs')
          change Finset.univ.inf _ ≠ ⊥
          rw [hlam]
          exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
            constrainedDPAux_ne_bot cstr ρ r (k + 1) _ _⟩
        by_cases hne : (sys.admissiblePrescFinset cstr π cs).Nonempty
        · obtain ⟨γ, _, hγ⟩ := Finset.exists_mem_eq_inf _ hne
            (sys.constrainedBellmanCommStepEReal ρ vAfter π cs)
          change (sys.admissiblePrescFinset cstr π cs).inf _ ≠ ⊥
          rw [hγ]
          exact EReal.add_ne_bot_iff.mpr
            ⟨EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
              erealProbMul_ne_bot (sys.noiselessNoneProb_nonneg π γ) (hvAfter_ne_bot _ _)⟩,
            sum_ereal_ne_bot _ _ fun xObs _ ↦
              erealProbMul_ne_bot (sys.noiselessSomeProb_nonneg π γ xObs) (hvAfter_ne_bot _ _)⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
          simp
      · exact EReal.zero_ne_bot

private lemma constrainedDPValueBefore_ne_bot (cstr : CommConstraints) (ρ : ℝ)
    {k : ℕ} (hk : k ≤ T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedDPValueBefore cstr ρ k hk π cs ≠ ⊥ :=
  sys.constrainedDPAux_ne_bot cstr ρ (T - k) k π cs

private lemma constrainedDPValueAfter_ne_bot (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedDPValueAfter cstr ρ t πPlus cs ≠ ⊥ := by
  obtain ⟨lam, _, hlam⟩ := Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
    (sys.constrainedBellmanCtrlStepEReal t
      (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt) πPlus cs)
  rw [constrainedDPValueAfter, hlam]
  exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
    sys.constrainedDPValueBefore_ne_bot cstr ρ t.isLt _ _⟩

/-- Greedy communication feedback rule for `optConstrainedCoordinatorStrategy`. -/
noncomputable def optConstrainedCommRule (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    ∀ i : Bool, CommPrescription sys.State i :=
  if hne : (sys.admissiblePrescFinset cstr π cs).Nonempty then
    Classical.choose
      (Finset.exists_mem_eq_inf (sys.admissiblePrescFinset cstr π cs) hne
        (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t) π cs))
  else fun _ _ ↦ 0

/-- Greedy control feedback rule for `optConstrainedCoordinatorStrategy`. -/
noncomputable def optConstrainedCtrlRule (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    ∀ i : Bool, CtrlPrescription sys.State sys.Action i :=
  Classical.choose
    (Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
      (sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
        πPlus cs))

/-- Bellman-greedy coordinator strategy induced by the repaired extended-real dynamic program
`constrainedDPValueBefore` and `constrainedDPValueAfter`. -/
noncomputable def optConstrainedCoordinatorStrategy (cstr : CommConstraints) (ρ : ℝ) :
    CoordinatorStrategy sys.State sys.Action T :=
  sys.feedbackCoordinatorStrategy (sys.optConstrainedCommRule cstr ρ)
    (sys.optConstrainedCtrlRule cstr ρ)

private lemma optConstrainedCtrlRule_attains (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (πPlus : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ) :
    sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
        πPlus cs (sys.optConstrainedCtrlRule cstr ρ t πPlus cs) =
      sys.constrainedDPValueAfter cstr ρ t πPlus cs :=
  (Classical.choose_spec
    (Finset.exists_mem_eq_inf Finset.univ Finset.univ_nonempty
      (sys.constrainedBellmanCtrlStepEReal t (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
        πPlus cs))).2.symm

private lemma optConstrainedCommRule_mem_and_attains (cstr : CommConstraints) (ρ : ℝ)
    (t : Fin T) (π : ∀ i : Bool, PMF (sys.State i)) (cs : ℕ × ℕ)
    (hlt : sys.constrainedDPValueBefore cstr ρ t.1 (Nat.le_of_lt t.isLt) π cs < ⊤) :
    sys.IsLocallyAdmissiblePresc cstr π cs (sys.optConstrainedCommRule cstr ρ t π cs) ∧
      sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t) π cs
          (sys.optConstrainedCommRule cstr ρ t π cs) =
        sys.constrainedDPValueBefore cstr ρ t.1 (Nat.le_of_lt t.isLt) π cs := by
  have hne : (sys.admissiblePrescFinset cstr π cs).Nonempty := by
    by_contra hemp
    rw [sys.constrainedDPValueBefore_lt cstr ρ t.isLt π cs,
      Finset.not_nonempty_iff_eq_empty.mp hemp] at hlt
    simp at hlt
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_inf (sys.admissiblePrescFinset cstr π cs) hne
      (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t) π cs))
  have hrule : sys.optConstrainedCommRule cstr ρ t π cs =
      Classical.choose
        (Finset.exists_mem_eq_inf (sys.admissiblePrescFinset cstr π cs) hne
          (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t) π cs)) := by
    simp only [optConstrainedCommRule, hne, ↓reduceDIte]
  rw [hrule, sys.constrainedDPValueBefore_lt cstr ρ t.isLt π cs]
  exact ⟨(sys.mem_admissiblePrescFinset cstr π cs _).mp hspec.1, hspec.2.symm⟩

private lemma sum_probCommonBefore_constrainedBellmanCommStepEReal_eq (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) (t : Fin T)
    (vAfter : (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal)
    (hvAfter : ∀ πPlus cs, vAfter πPlus cs ≠ ⊥) :
    (∑ c : CommonInfoBefore sys.State t.1,
        erealProbMul (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
          (Nat.le_of_lt t.isLt) c)
          (sys.constrainedBellmanCommStepEReal ρ vAfter
            (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
            (fun i ↦ d.commPresc t i c))) =
      (((∑ c : CommonInfoBefore sys.State t.1,
          sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
            (ρ * ∑ x : ∀ i : Bool, sys.State i,
              (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0) *
                ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                  (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal))) :
        ℝ) : EReal) +
      ∑ cPlus : CommonInfoAfter sys.State t.1,
        erealProbMul (sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
          (vAfter (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)) := by
  classical
  have hterm : ∀ c : CommonInfoBefore sys.State t.1,
      erealProbMul (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
          (Nat.le_of_lt t.isLt) c)
        (sys.constrainedBellmanCommStepEReal ρ vAfter
          (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
          (fun i ↦ d.commPresc t i c)) =
      (((sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy (Nat.le_of_lt t.isLt) c *
          (ρ * ∑ x : ∀ i : Bool, sys.State i,
            (if commOr (fun i ↦ d.commPresc t i c (x i)) = 1 then 1 else 0) *
              ((sys.coordBeliefBefore d false t.1 (Nat.le_of_lt t.isLt) c (x false)).toReal *
                (sys.coordBeliefBefore d true t.1 (Nat.le_of_lt t.isLt) c (x true)).toReal))) :
        ℝ) : EReal) +
      ∑ z : CommMsg sys.State, ∑ m : Bool → CommAct,
        erealProbMul (sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
            (appendCommonInfo c z m))
          (vAfter (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c z m))
            (commCounters (appendCommonInfo c z m))) := by
    intro c
    let π := fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c
    let γ := fun i ↦ d.commPresc t i c
    have hp_nn := sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy
      (Nat.le_of_lt t.isLt) c
    dsimp only [constrainedBellmanCommStepEReal]
    rw [erealProbMul_add_distrib hp_nn
        (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
          erealProbMul_ne_bot (sys.noiselessNoneProb_nonneg π γ) (hvAfter _ _)⟩)
        (sum_ereal_ne_bot _ _ fun xObs _ ↦
          erealProbMul_ne_bot (sys.noiselessSomeProb_nonneg π γ xObs) (hvAfter _ _)),
      erealProbMul_add_distrib hp_nn (EReal.coe_ne_bot _)
        (erealProbMul_ne_bot (sys.noiselessNoneProb_nonneg π γ) (hvAfter _ _)),
      erealProbMul_coe, erealProbMul_mul_assoc hp_nn (sys.noiselessNoneProb_nonneg π γ)
        (hvAfter _ _),
      erealProbMul_finset_sum Finset.univ hp_nn _ (fun xObs _ ↦
        erealProbMul_ne_bot (sys.noiselessSomeProb_nonneg π γ xObs) (hvAfter _ _)), add_assoc]
    congr 1
    rw [Fintype.sum_option]
    congr 1
    · rw [Finset.sum_eq_single (fun _ ↦ 0)]
      · rw [← sys.probCommonAfter_noiseless_none_zero d t c]
        by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
            (appendCommonInfo c none (fun _ ↦ 0))
        · have hbel : (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c none (fun _ ↦ 0))) =
              fun i ↦ sys.etaNoiseless i (π i) (γ i) none :=
            funext fun i ↦ by
              simpa [π, γ, appendCommonInfo_fst, appendCommonInfo_snd] using
                sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t i _ hpos
          rw [hbel, commCounters_appendCommonInfo, commOr_const_zero, stepCommCounters_zero]
        · have hz := le_antisymm (not_lt.mp hpos)
            (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t _)
          rw [hz, erealProbMul_zero_left, erealProbMul_zero_left]
      · intro m _ hmNe
        rw [sys.probCommonAfter_noiseless_none_of_ne d t c hmNe, erealProbMul_zero_left]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
    · refine Finset.sum_congr rfl fun xObs _ ↦ ?_
      rw [erealProbMul_mul_assoc hp_nn (sys.noiselessSomeProb_nonneg π γ xObs) (hvAfter _ _)]
      let mObs : Bool → CommAct := fun i ↦ γ i (xObs i)
      rw [Finset.sum_eq_single mObs]
      · rw [← sys.probCommonAfter_noiseless_some_eq d t c xObs]
        by_cases hpos : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
            (appendCommonInfo c (some xObs) mObs)
        · have hbel : (fun i ↦ sys.coordBeliefAfter d i t
              (appendCommonInfo c (some xObs) mObs)) = fun i ↦ PMF.pure (xObs i) :=
            funext fun i ↦ by
              rw [sys.coordBeliefAfter_def, appendCommonInfo_fst, Fin.snoc_last,
                sys.etaErasure_some]
          rcases sys.pos_probCommonAfter_noiseless_cases d t c (some xObs) mObs hpos with
            ⟨habs, _⟩ | ⟨_, _, _, hm1, _⟩
          · cases habs
          · rw [hbel, commCounters_appendCommonInfo, hm1, stepCommCounters_one]
        · have hz := le_antisymm (not_lt.mp hpos)
            (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t _)
          rw [hz, erealProbMul_zero_left, erealProbMul_zero_left]
      · intro m _ hmNe
        rw [sys.probCommonAfter_noiseless_some_of_ne d t c xObs hmNe, erealProbMul_zero_left]
      · exact fun habs ↦ absurd (Finset.mem_univ _) habs
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← ereal_coe_finset_sum]
  congr 1
  let e : (CommonInfoBefore sys.State t.1 × CommMsg sys.State × (Bool → CommAct)) ≃
      CommonInfoAfter sys.State t.1 :=
    { toFun := fun q ↦ appendCommonInfo q.1 q.2.1 q.2.2
      invFun := fun cPlus ↦ ((Fin.init cPlus.1, Fin.init cPlus.2),
        cPlus.1 (Fin.last t.1), cPlus.2 (Fin.last t.1))
      left_inv := fun q ↦ by
        rcases q with ⟨⟨z, m⟩, zt, mt⟩
        simp [appendCommonInfo_fst, appendCommonInfo_snd, Fin.init_snoc, Fin.snoc_last]
      right_inv := fun cPlus ↦ Prod.ext
        (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self cPlus.1)
        (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self cPlus.2) }
  symm
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact Fintype.sum_prod_type fun q ↦
    erealProbMul (sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
        (appendCommonInfo c q.1 q.2))
      (vAfter (fun i ↦ sys.coordBeliefAfter d i t (appendCommonInfo c q.1 q.2))
        (commCounters (appendCommonInfo c q.1 q.2)))

private noncomputable def expValAtStageEReal
    (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal) (k : ℕ) :
    EReal :=
  if hk : k ≤ T then
    ∑ c : CommonInfoBefore sys.State k,
      erealProbMul (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy hk c)
        (vBefore k hk (fun i ↦ sys.coordBeliefBefore d i k hk c) (commCounters c))
  else 0

private lemma expValAtStageEReal_zero
    (d : CoordinatorStrategy sys.State sys.Action T)
    (vBefore : ∀ (k : ℕ), k ≤ T → (∀ i : Bool, PMF (sys.State i)) → ℕ × ℕ → EReal) :
    sys.expValAtStageEReal d vBefore 0 = vBefore 0 (Nat.zero_le T) sys.initDist (0, 0) := by
  classical
  have hcUnique : ∀ c : CommonInfoBefore sys.State 0, c = (Fin.elim0, Fin.elim0) :=
    fun c ↦ Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
  dsimp only [expValAtStageEReal]
  simp only [Nat.zero_le T, ↓reduceDIte]
  rw [Finset.sum_eq_single (Fin.elim0, Fin.elim0)]
  · rw [sys.probCommonBefore_zero_one, commCounters_zero]
    have hbel : (fun i ↦ sys.coordBeliefBefore d i 0 (Nat.zero_le T) (Fin.elim0, Fin.elim0)) =
        sys.initDist := funext fun i ↦ sys.coordBeliefBefore_zero d i _
    rw [hbel]
    simp [erealProbMul]
  · exact fun c _ hcNe ↦ absurd (hcUnique c) hcNe
  · exact fun habs ↦ absurd (Finset.mem_univ _) habs

private lemma expValAtStageEReal_last_zero
    (cstr : CommConstraints) (ρ : ℝ) (d : CoordinatorStrategy sys.State sys.Action T) :
    sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) T = 0 := by
  dsimp only [expValAtStageEReal]
  simp only [le_rfl, ↓reduceDIte]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [sys.constrainedDPValueBefore_last]
  simpa using erealProbMul_coe
    (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy le_rfl c) 0

private noncomputable def stageCostNat (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) (j : ℕ) : ℝ :=
  if hj : j < T then
    sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy ⟨j, hj⟩
  else 0

private lemma sum_Ico_zero_stageCostNat (ρ : ℝ)
    (d : CoordinatorStrategy sys.State sys.Action T) :
    (∑ j ∈ Finset.Ico 0 T, sys.stageCostNat ρ d j) = sys.noiselessCoordExpectedCost ρ d := by
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range, noiselessCoordExpectedCost_def,
    noiselessExpectedTotalCost_def, expectedTotalCost_def, expectedStateDepTotalCost_def,
    ← CoordinatorStrategy.toJointStrategy_def]
  exact Finset.sum_congr rfl fun t _ ↦ by simp [stageCostNat, t.isLt]

/-- Universal lower bound in `EReal`: `constrainedDPValueBefore` at $(0, 0)$ never exceeds the
noiseless expected total cost of any compliant full-history joint strategy $\sigma$. -/
theorem constrainedDPValueBefore_le_noiselessExpectedTotalCost
    (cstr : CommConstraints) (ρ : ℝ) (σ : JointStrategy sys.State sys.Action T)
    (hσ : sys.IsCommCompliantJoint cstr σ) :
    sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) ≤
      (sys.noiselessExpectedTotalCost ρ σ : EReal) := by
  obtain ⟨d, hdComp, hdCost⟩ := sys.exists_compliantCoordinatorStrategy_le cstr ρ σ hσ
  refine le_trans ?_ (EReal.coe_le_coe_iff.mpr hdCost)
  have hstep : ∀ t : Fin T,
      sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) t.1 ≤
        ((sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy t : ℝ) :
          EReal) +
          sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (t.1 + 1) := by
    intro t
    have h1 : sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) t.1 ≤
        ∑ c : CommonInfoBefore sys.State t.1,
          erealProbMul (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
            (Nat.le_of_lt t.isLt) c)
            (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t)
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
              (fun i ↦ d.commPresc t i c)) := by
      dsimp only [expValAtStageEReal]; simp only [Nat.le_of_lt t.isLt, ↓reduceDIte]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
          (Nat.le_of_lt t.isLt) c
      · refine erealProbMul_mono (le_of_lt hp) ?_
        rw [sys.constrainedDPValueBefore_lt cstr ρ t.isLt]
        refine Finset.inf_le ((sys.mem_admissiblePrescFinset cstr _ _ _).mpr ⟨?_, ?_⟩)
        · intro hlt1
          have hsum := sys.noiselessNoneProb_add_sum_some
            (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
            (fun i ↦ d.commPresc t i c)
          obtain ⟨xObs, _, hxObs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by linarith :
            (∑ x, sys.noiselessSomeProb
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c)
              (fun i ↦ d.commPresc t i c) x) ≠ 0)
          have hposSome := lt_of_le_of_ne (sys.noiselessSomeProb_nonneg _ _ xObs) (Ne.symm hxObs)
          let mObs : Bool → CommAct := fun i ↦ d.commPresc t i c (xObs i)
          have hpAfter : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
              (appendCommonInfo c (some xObs) mObs) := by
            rw [sys.probCommonAfter_noiseless_some_eq]; exact mul_pos hp hposSome
          rcases sys.pos_probCommonAfter_noiseless_cases d t c (some xObs) mObs hpAfter with
            ⟨habs, _⟩ | ⟨_, _, _, hm1, _⟩
          · cases habs
          · have hob := sys.obeysCommConstraints_of_probCommonBefore_pos cstr d.toJointStrategy
              hdComp t.isLt _ (by rwa [sys.probCommonBefore_succ_eq_after])
            exact (obeysCommConstraints_appendCommonInfo cstr c _ _ |>.mp hob).2.1 hm1
        · intro hposNone
          have hpAfter : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy t.isLt
              (appendCommonInfo c none (fun _ ↦ 0)) := by
            rw [sys.probCommonBefore_succ_eq_after, sys.probCommonAfter_noiseless_none_zero]
            exact mul_pos hp hposNone
          have hob := sys.obeysCommConstraints_of_probCommonBefore_pos cstr d.toJointStrategy
            hdComp t.isLt _ hpAfter
          exact (obeysCommConstraints_appendCommonInfo cstr c _ _ |>.mp hob).2.2 commOr_const_zero
      · have hz := le_antisymm (not_lt.mp hp)
          (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy _ c)
        rw [hz, erealProbMul_zero_left, erealProbMul_zero_left]
    rw [sys.sum_probCommonBefore_constrainedBellmanCommStepEReal_eq ρ d t
      (sys.constrainedDPValueAfter cstr ρ t) (sys.constrainedDPValueAfter_ne_bot cstr ρ t)] at h1
    have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
        erealProbMul (sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
          (sys.constrainedDPValueAfter cstr ρ t
            (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus))) ≤
      (((∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            ∑ x : ∀ i : Bool, sys.State i,
              sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
                ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                  (sys.coordBeliefAfter d true t cPlus (x true)).toReal)) : ℝ) : EReal) +
        sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (t.1 + 1) := by
      have ht_le : t.1 + 1 ≤ T := t.isLt
      simp only [expValAtStageEReal, ht_le, ↓reduceDIte]
      rw [ereal_coe_finset_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun cPlus _ ↦ ?_
      rw [sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one d.toJointStrategy t cPlus]
      have hsucc : (fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) t.isLt cPlus) =
          fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
            (d.ctrlPresc t i cPlus) := funext fun i ↦ sys.coordBeliefBefore_succ d i t cPlus
      rw [hsucc, ← erealProbMul_coe, ← erealProbMul_add_distrib
        (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
        (EReal.coe_ne_bot _) (sys.constrainedDPValueBefore_ne_bot cstr ρ t.isLt _ _)]
      exact erealProbMul_mono
        (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
        (Finset.inf_le (f := sys.constrainedBellmanCtrlStepEReal t
          (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus))
          (Finset.mem_univ (fun i ↦ d.ctrlPresc t i cPlus)))
    refine le_trans h1 (le_trans (coe_add_le_coe_add_ereal _ h2) ?_)
    rw [← add_assoc, ← EReal.coe_add, ← sys.stageExpectedCost_coord_eq ρ d t]
  have hind : ∀ k : ℕ, k ≤ T →
      sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (T - k) ≤
        (((∑ j ∈ Finset.Ico (T - k) T, sys.stageCostNat ρ d j) : ℝ) : EReal) := by
    intro k hk
    induction k with
    | zero => simp [sys.expValAtStageEReal_last_zero cstr ρ d]
    | succ k ih =>
        have hk_lt : T - (k + 1) < T := by omega
        have hk_eq : T - (k + 1) + 1 = T - k := by omega
        have hst := hstep ⟨T - (k + 1), hk_lt⟩
        dsimp only at hst
        rw [hk_eq] at hst
        refine le_trans hst (le_trans (coe_add_le_coe_add_ereal _ (ih (by omega))) ?_)
        rw [← EReal.coe_add]
        apply EReal.coe_le_coe_iff.mpr
        have hIco : Finset.Ico (T - (k + 1)) T = insert (T - (k + 1)) (Finset.Ico (T - k) T) := by
          have hins := (Finset.insert_Ico_succ_left_eq_Ico hk_lt).symm
          simpa [hk_eq] using hins
        rw [hIco, Finset.sum_insert (by simp; omega)]
        simp [stageCostNat, hk_lt]
  have h0 := hind T le_rfl
  rw [Nat.sub_self, sys.expValAtStageEReal_zero, sys.sum_Ico_zero_stageCostNat] at h0
  exact h0

private lemma obeys_and_lt_top_optConstrainedCoordinatorStrategy
    (cstr : CommConstraints) (ρ : ℝ)
    (hlt0 : sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) < ⊤) :
    ∀ {k : ℕ} (hk : k ≤ T) (c : CommonInfoBefore sys.State k),
      0 < sys.probCommonBefore 0 le_rfl zero_le_one
        (sys.optConstrainedCoordinatorStrategy cstr ρ).toJointStrategy hk c →
      ObeysCommConstraints cstr c ∧
        sys.constrainedDPValueBefore cstr ρ k hk
          (fun i ↦ sys.coordBeliefBefore (sys.optConstrainedCoordinatorStrategy cstr ρ) i k hk c)
          (commCounters c) < ⊤
  | 0, hk, c, _ => by
      have hc0 : c = (Fin.elim0, Fin.elim0) :=
        Prod.ext (funext fun j ↦ Fin.elim0 j) (funext fun j ↦ Fin.elim0 j)
      subst hc0
      have hbel : (fun i ↦ sys.coordBeliefBefore (sys.optConstrainedCoordinatorStrategy cstr ρ)
          i 0 hk (Fin.elim0, Fin.elim0)) = sys.initDist :=
        funext fun i ↦ sys.coordBeliefBefore_zero _ i _
      refine ⟨obeysCommConstraints_zero cstr _, ?_⟩
      rwa [hbel, commCounters_zero]
  | k + 1, hk, cPlus, hpos => by
      let d := sys.optConstrainedCoordinatorStrategy cstr ρ
      let t : Fin T := ⟨k, hk⟩
      let cPrev : CommonInfoBefore sys.State k := (Fin.init cPlus.1, Fin.init cPlus.2)
      let zt := cPlus.1 (Fin.last k); let mt := cPlus.2 (Fin.last k)
      have hcEq : appendCommonInfo cPrev zt mt = cPlus := Prod.ext
        (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self cPlus.1)
        (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self cPlus.2)
      have hpAfter : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
          (appendCommonInfo cPrev zt mt) := by
        rwa [hcEq, ← sys.probCommonBefore_succ_eq_after]
      have hpPrev := sys.probCommonBefore_init_pos 0 le_rfl zero_le_one d.toJointStrategy t cPlus
        (by rwa [← hcEq])
      obtain ⟨ihObeys, ihLt⟩ := obeys_and_lt_top_optConstrainedCoordinatorStrategy cstr ρ hlt0
        (Nat.le_of_lt t.isLt) cPrev hpPrev
      let π := fun i ↦ sys.coordBeliefBefore d i k (Nat.le_of_lt t.isLt) cPrev
      let cs := commCounters cPrev
      have hpresc : (fun i ↦ d.commPresc t i cPrev) = sys.optConstrainedCommRule cstr ρ t π cs :=
        sys.commPresc_feedbackCoordinatorStrategy _ _ t cPrev
      obtain ⟨hadm, hattComm⟩ := sys.optConstrainedCommRule_mem_and_attains cstr ρ t π cs ihLt
      rw [← hpresc] at hadm hattComm
      have hcommLt : sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t)
          π cs (fun i ↦ d.commPresc t i cPrev) < ⊤ := hattComm.trans_lt ihLt
      have hctrl : (fun i ↦ d.ctrlPresc t i cPlus) =
          sys.optConstrainedCtrlRule cstr ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus)
            (commCounters cPlus) :=
        sys.ctrlPresc_feedbackCoordinatorStrategy _ _ t cPlus
      have hattCtrl : sys.constrainedBellmanCtrlStepEReal t
          (sys.constrainedDPValueBefore cstr ρ (k + 1) hk)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
          (fun i ↦ d.ctrlPresc t i cPlus) =
        sys.constrainedDPValueAfter cstr ρ t (fun i ↦ sys.coordBeliefAfter d i t cPlus)
          (commCounters cPlus) := by
        rw [hctrl]; exact sys.optConstrainedCtrlRule_attains cstr ρ t _ _
      have hsuccBel : (fun i ↦ sys.coordBeliefBefore d i (k + 1) hk cPlus) =
          fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
            (d.ctrlPresc t i cPlus) :=
        funext fun i ↦ sys.coordBeliefBefore_succ d i t cPlus
      rcases sys.pos_probCommonAfter_noiseless_cases d t cPrev zt mt hpAfter with
        ⟨hzt, hmt, hm0, hnp_pos⟩ | ⟨xObs, hzt, _, hm1, hsp_pos⟩
      · have hobPlus : ObeysCommConstraints cstr cPlus := by
          rw [← hcEq, obeysCommConstraints_appendCommonInfo]
          exact ⟨ihObeys, fun h1 ↦ absurd (hm0.symm.trans h1) (by decide),
            fun _ ↦ hadm.2 hnp_pos⟩
        have hvAfter_lt : sys.constrainedDPValueAfter cstr ρ t
            (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) < ⊤ := by
          have hpNone : 0 < sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t
              (appendCommonInfo cPrev none (fun _ ↦ 0)) := by
            rwa [← hzt, ← hmt]
          have hbelAfter : (fun i ↦ sys.coordBeliefAfter d i t cPlus) =
              fun i ↦ sys.etaNoiseless i (π i) (d.commPresc t i cPrev) none :=
            funext fun i ↦ by
              rw [← hcEq, hzt, hmt]
              simpa [π, appendCommonInfo_fst, appendCommonInfo_snd] using
                sys.coordBeliefAfter_eq_etaNoiseless_of_pos d t i
                  (appendCommonInfo cPrev none (fun _ ↦ 0)) hpNone
          have hcsPlus : commCounters cPlus = (cs.1 + 1, cs.2) := by
            rw [← hcEq, commCounters_appendCommonInfo, hm0, stepCommCounters_zero]
          rw [hbelAfter, hcsPlus]
          by_contra hge
          have hvTop : sys.constrainedDPValueAfter cstr ρ t
              (fun i ↦ sys.etaNoiseless i (π i) (d.commPresc t i cPrev) none)
              (cs.1 + 1, cs.2) = ⊤ := top_unique (not_lt.mp hge)
          have htermTop : erealProbMul (sys.noiselessNoneProb π (fun i ↦ d.commPresc t i cPrev))
              (sys.constrainedDPValueAfter cstr ρ t
                (fun i ↦ sys.etaNoiseless i (π i) (d.commPresc t i cPrev) none)
                (cs.1 + 1, cs.2)) = ⊤ :=
            (erealProbMul_eq_top_iff hnp_pos).mpr hvTop
          dsimp only [constrainedBellmanCommStepEReal] at hcommLt
          rw [htermTop, EReal.coe_add_top, EReal.top_add_of_ne_bot
            (sum_ereal_ne_bot _ _ fun x _ ↦ erealProbMul_ne_bot
              (sys.noiselessSomeProb_nonneg π _ x)
              (sys.constrainedDPValueAfter_ne_bot cstr ρ t _ _))] at hcommLt
          exact lt_irrefl ⊤ hcommLt
        refine ⟨hobPlus, ?_⟩
        rw [hsuccBel]
        by_contra hge
        have hvNextTop : sys.constrainedDPValueBefore cstr ρ (k + 1) hk
            (fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
              (d.ctrlPresc t i cPlus)) (commCounters cPlus) = ⊤ :=
          top_unique (not_lt.mp hge)
        rw [← hattCtrl] at hvAfter_lt
        dsimp only [constrainedBellmanCtrlStepEReal] at hvAfter_lt
        rw [hvNextTop, EReal.coe_add_top] at hvAfter_lt
        exact lt_irrefl ⊤ hvAfter_lt
      · have hlt1 : sys.noiselessNoneProb π (fun i ↦ d.commPresc t i cPrev) < 1 := by
          have hsum := sys.noiselessNoneProb_add_sum_some π (fun i ↦ d.commPresc t i cPrev)
          have hsum_pos : 0 < ∑ x, sys.noiselessSomeProb π (fun i ↦ d.commPresc t i cPrev) x :=
            lt_of_lt_of_le hsp_pos (Finset.single_le_sum
              (f := fun x ↦ sys.noiselessSomeProb π (fun i ↦ d.commPresc t i cPrev) x)
              (fun x _ ↦ sys.noiselessSomeProb_nonneg π _ x) (Finset.mem_univ xObs))
          linarith
        have hobPlus : ObeysCommConstraints cstr cPlus := by
          rw [← hcEq, obeysCommConstraints_appendCommonInfo]
          exact ⟨ihObeys, fun _ ↦ hadm.1 hlt1, fun h0 ↦ absurd (hm1.symm.trans h0) (by decide)⟩
        have hvAfter_lt : sys.constrainedDPValueAfter cstr ρ t
            (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) < ⊤ := by
          have hbelAfter : (fun i ↦ sys.coordBeliefAfter d i t cPlus) =
              fun i ↦ PMF.pure (xObs i) :=
            funext fun i ↦ by
              rw [← hcEq, hzt, sys.coordBeliefAfter_def, appendCommonInfo_fst, Fin.snoc_last,
                sys.etaErasure_some]
          have hcsPlus : commCounters cPlus = (0, cs.2 + 1) := by
            rw [← hcEq, commCounters_appendCommonInfo, hm1, stepCommCounters_one]
          rw [hbelAfter, hcsPlus]
          by_contra hge
          have hvTop : sys.constrainedDPValueAfter cstr ρ t
              (fun i ↦ PMF.pure (xObs i)) (0, cs.2 + 1) = ⊤ := top_unique (not_lt.mp hge)
          have hsumTop : (∑ x : ∀ i : Bool, sys.State i,
              erealProbMul (sys.noiselessSomeProb π (fun i ↦ d.commPresc t i cPrev) x)
                (sys.constrainedDPValueAfter cstr ρ t (fun i ↦ PMF.pure (x i))
                  (0, cs.2 + 1))) = ⊤ :=
            (sum_ereal_eq_top_iff Finset.univ _ fun x _ ↦
              erealProbMul_ne_bot (sys.noiselessSomeProb_nonneg π _ x)
                (sys.constrainedDPValueAfter_ne_bot cstr ρ t _ _)).mpr
              ⟨xObs, Finset.mem_univ xObs, (erealProbMul_eq_top_iff hsp_pos).mpr hvTop⟩
          dsimp only [constrainedBellmanCommStepEReal] at hcommLt
          have hleft_ne_bot : (((ρ * ∑ x : ∀ i : Bool, sys.State i,
                (if commOr (fun i ↦ d.commPresc t i cPrev (x i)) = 1 then 1 else 0) *
                  ((π false (x false)).toReal * (π true (x true)).toReal)) : ℝ) : EReal) +
              erealProbMul (sys.noiselessNoneProb π (fun i ↦ d.commPresc t i cPrev))
                (sys.constrainedDPValueAfter cstr ρ t
                  (fun i ↦ sys.etaNoiseless i (π i) (d.commPresc t i cPrev) none)
                  (cs.1 + 1, cs.2)) ≠ ⊥ :=
            EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
              erealProbMul_ne_bot (sys.noiselessNoneProb_nonneg π _)
                (sys.constrainedDPValueAfter_ne_bot cstr ρ t _ _)⟩
          rw [hsumTop] at hcommLt
          cases hleft : ((((ρ * ∑ x : ∀ i : Bool, sys.State i,
                (if commOr (fun i ↦ d.commPresc t i cPrev (x i)) = 1 then 1 else 0) *
                  ((π false (x false)).toReal * (π true (x true)).toReal)) : ℝ) : EReal) +
              erealProbMul (sys.noiselessNoneProb π (fun i ↦ d.commPresc t i cPrev))
                (sys.constrainedDPValueAfter cstr ρ t
                  (fun i ↦ sys.etaNoiseless i (π i) (d.commPresc t i cPrev) none)
                  (cs.1 + 1, cs.2))) using EReal.rec with
          | bot => exact absurd hleft hleft_ne_bot
          | top => rw [hleft] at hcommLt; exact lt_irrefl ⊤ hcommLt
          | coe _ => rw [hleft, EReal.coe_add_top] at hcommLt; exact lt_irrefl ⊤ hcommLt
        refine ⟨hobPlus, ?_⟩
        rw [hsuccBel]
        by_contra hge
        have hvNextTop : sys.constrainedDPValueBefore cstr ρ (k + 1) hk
            (fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
              (d.ctrlPresc t i cPlus)) (commCounters cPlus) = ⊤ :=
          top_unique (not_lt.mp hge)
        rw [← hattCtrl] at hvAfter_lt
        dsimp only [constrainedBellmanCtrlStepEReal] at hvAfter_lt
        rw [hvNextTop, EReal.coe_add_top] at hvAfter_lt
        exact lt_irrefl ⊤ hvAfter_lt

/-- Exact value attainment of `optConstrainedCoordinatorStrategy` whenever
`constrainedDPValueBefore` at $(0, 0)$ is finite (`< ⊤`). -/
theorem noiselessCoordExpectedCost_optConstrainedCoordinatorStrategy
    (cstr : CommConstraints) (ρ : ℝ)
    (hlt0 : sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) < ⊤) :
    ((sys.noiselessCoordExpectedCost ρ (sys.optConstrainedCoordinatorStrategy cstr ρ) : ℝ) :
      EReal) =
      sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) := by
  let d := sys.optConstrainedCoordinatorStrategy cstr ρ
  symm
  have hstep : ∀ t : Fin T,
      sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) t.1 =
        ((sys.stageExpectedStateDepCost 0 le_rfl zero_le_one (fun _ ↦ ρ) d.toJointStrategy t : ℝ) :
          EReal) +
          sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (t.1 + 1) := by
    intro t
    have h1 : sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) t.1 =
        ∑ c : CommonInfoBefore sys.State t.1,
          erealProbMul (sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
            (Nat.le_of_lt t.isLt) c)
            (sys.constrainedBellmanCommStepEReal ρ (sys.constrainedDPValueAfter cstr ρ t)
              (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c)
              (fun i ↦ d.commPresc t i c)) := by
      dsimp only [expValAtStageEReal]; simp only [Nat.le_of_lt t.isLt, ↓reduceDIte]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hp : 0 < sys.probCommonBefore 0 le_rfl zero_le_one d.toJointStrategy
          (Nat.le_of_lt t.isLt) c
      · have hlt_c := (sys.obeys_and_lt_top_optConstrainedCoordinatorStrategy cstr ρ hlt0
          (Nat.le_of_lt t.isLt) c hp).2
        have hatt := (sys.optConstrainedCommRule_mem_and_attains cstr ρ t _ _ hlt_c).2
        have hpresc : (fun i ↦ d.commPresc t i c) = sys.optConstrainedCommRule cstr ρ t
            (fun i ↦ sys.coordBeliefBefore d i t.1 (Nat.le_of_lt t.isLt) c) (commCounters c) :=
          sys.commPresc_feedbackCoordinatorStrategy _ _ t c
        rw [hpresc, hatt]
      · have hz := le_antisymm (not_lt.mp hp)
          (sys.probCommonBefore_nonneg 0 le_rfl zero_le_one d.toJointStrategy _ c)
        rw [hz, erealProbMul_zero_left, erealProbMul_zero_left]
    rw [sys.sum_probCommonBefore_constrainedBellmanCommStepEReal_eq ρ d t
      (sys.constrainedDPValueAfter cstr ρ t) (sys.constrainedDPValueAfter_ne_bot cstr ρ t)] at h1
    have h2 : (∑ cPlus : CommonInfoAfter sys.State t.1,
        erealProbMul (sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
          (sys.constrainedDPValueAfter cstr ρ t
            (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus))) =
      (((∑ cPlus : CommonInfoAfter sys.State t.1,
          sys.probCommonAfter 0 le_rfl zero_le_one d.toJointStrategy t cPlus *
            ∑ x : ∀ i : Bool, sys.State i,
              sys.controlCost t x (fun i ↦ d.ctrlPresc t i cPlus (x i)) *
                ((sys.coordBeliefAfter d false t cPlus (x false)).toReal *
                  (sys.coordBeliefAfter d true t cPlus (x true)).toReal)) : ℝ) : EReal) +
        sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (t.1 + 1) := by
      have ht_le : t.1 + 1 ≤ T := t.isLt
      simp only [expValAtStageEReal, ht_le, ↓reduceDIte]
      rw [ereal_coe_finset_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun cPlus _ ↦ ?_
      rw [sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one d.toJointStrategy t cPlus]
      have hsucc : (fun i ↦ sys.coordBeliefBefore d i (t.1 + 1) t.isLt cPlus) =
          fun i ↦ sys.betaUpdate i t (sys.coordBeliefAfter d i t cPlus)
            (d.ctrlPresc t i cPlus) := funext fun i ↦ sys.coordBeliefBefore_succ d i t cPlus
      have hctrl : (fun i ↦ d.ctrlPresc t i cPlus) = sys.optConstrainedCtrlRule cstr ρ t
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) :=
        sys.ctrlPresc_feedbackCoordinatorStrategy _ _ t cPlus
      rw [hsucc, ← erealProbMul_coe, ← erealProbMul_add_distrib
        (sys.probCommonAfter_nonneg 0 le_rfl zero_le_one d.toJointStrategy t cPlus)
        (EReal.coe_ne_bot _) (sys.constrainedDPValueBefore_ne_bot cstr ρ t.isLt _ _)]
      congr 1
      change sys.constrainedDPValueAfter cstr ρ t
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus) =
        sys.constrainedBellmanCtrlStepEReal t
          (sys.constrainedDPValueBefore cstr ρ (t.1 + 1) t.isLt)
          (fun i ↦ sys.coordBeliefAfter d i t cPlus) (commCounters cPlus)
          (fun i ↦ d.ctrlPresc t i cPlus)
      rw [hctrl, sys.optConstrainedCtrlRule_attains cstr ρ t _ _]
    rw [h1, h2, ← add_assoc, ← EReal.coe_add, ← sys.stageExpectedCost_coord_eq ρ d t]
  have hind : ∀ k : ℕ, k ≤ T →
      sys.expValAtStageEReal d (sys.constrainedDPValueBefore cstr ρ) (T - k) =
        (((∑ j ∈ Finset.Ico (T - k) T, sys.stageCostNat ρ d j) : ℝ) : EReal) := by
    intro k hk
    induction k with
    | zero => simp [sys.expValAtStageEReal_last_zero cstr ρ d]
    | succ k ih =>
        have hk_lt : T - (k + 1) < T := by omega
        have hk_eq : T - (k + 1) + 1 = T - k := by omega
        have hst := hstep ⟨T - (k + 1), hk_lt⟩
        dsimp only at hst
        rw [hk_eq] at hst
        rw [hst, ih (by omega), ← EReal.coe_add]
        congr 1
        have hIco : Finset.Ico (T - (k + 1)) T = insert (T - (k + 1)) (Finset.Ico (T - k) T) := by
          have hins := (Finset.insert_Ico_succ_left_eq_Ico hk_lt).symm
          simpa [hk_eq] using hins
        rw [hIco, Finset.sum_insert (by simp; omega)]
        simp [stageCostNat, hk_lt]
  have h0 := hind T le_rfl
  rw [Nat.sub_self, sys.expValAtStageEReal_zero, sys.sum_Ico_zero_stageCostNat] at h0
  exact h0

/-- **Feasibility Characterization via `constrainedDPValueBefore`**: A compliant full-history joint
strategy exists if and only if the extended-real dynamic programming value
`constrainedDPValueBefore` at $(0, 0)$ is strictly less than $\top$. -/
theorem exists_compliantJoint_iff_constrainedDPValue_lt_top
    (cstr : CommConstraints) (ρ : ℝ) :
    (∃ σ : JointStrategy sys.State sys.Action T, sys.IsCommCompliantJoint cstr σ) ↔
      sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) < ⊤ := by
  refine ⟨fun ⟨σ, hσ⟩ ↦ lt_of_le_of_lt
    (sys.constrainedDPValueBefore_le_noiselessExpectedTotalCost cstr ρ σ hσ)
    (EReal.coe_lt_top _), fun hlt ↦ ?_⟩
  exact ⟨(sys.optConstrainedCoordinatorStrategy cstr ρ).toJointStrategy,
    fun c hp ↦ (sys.obeys_and_lt_top_optConstrainedCoordinatorStrategy cstr ρ hlt le_rfl c hp).1⟩

/-- **Global Optimality of Repaired Constrained Coordinator Dynamic Program**: Whenever the
constrained communication problem is feasible (`∃ σ, sys.IsCommCompliantJoint cstr σ`),
`optConstrainedCoordinatorStrategy` satisfies `IsCommCompliantCoord`, attains the `EReal` dynamic
programming value `constrainedDPValueBefore` at $(0, 0)$, and achieves noiseless expected total
cost at most that of every compliant full-history joint strategy $\sigma$. -/
theorem optConstrainedCoordinatorStrategy_optimal
    (cstr : CommConstraints) (ρ : ℝ)
    (hfeas : ∃ σ : JointStrategy sys.State sys.Action T, sys.IsCommCompliantJoint cstr σ) :
    sys.IsCommCompliantCoord cstr (sys.optConstrainedCoordinatorStrategy cstr ρ) ∧
      ((sys.noiselessCoordExpectedCost ρ (sys.optConstrainedCoordinatorStrategy cstr ρ) : ℝ) :
        EReal) =
        sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) ∧
      ∀ σ : JointStrategy sys.State sys.Action T,
        sys.IsCommCompliantJoint cstr σ →
        sys.noiselessExpectedTotalCost ρ
            (sys.optConstrainedCoordinatorStrategy cstr ρ).toJointStrategy ≤
          sys.noiselessExpectedTotalCost ρ σ := by
  have hlt := (sys.exists_compliantJoint_iff_constrainedDPValue_lt_top cstr ρ).mp hfeas
  have hcomp : sys.IsCommCompliantCoord cstr (sys.optConstrainedCoordinatorStrategy cstr ρ) :=
    fun c hp ↦ (sys.obeys_and_lt_top_optConstrainedCoordinatorStrategy cstr ρ hlt le_rfl c hp).1
  have hval := sys.noiselessCoordExpectedCost_optConstrainedCoordinatorStrategy cstr ρ hlt
  refine ⟨hcomp, hval, fun σ hσ ↦ ?_⟩
  have heq : sys.noiselessExpectedTotalCost ρ
      (sys.optConstrainedCoordinatorStrategy cstr ρ).toJointStrategy =
      sys.noiselessCoordExpectedCost ρ (sys.optConstrainedCoordinatorStrategy cstr ρ) := by
    rw [noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
  rw [heq]
  exact EReal.coe_le_coe_iff.mp
    (hval.trans_le (sys.constrainedDPValueBefore_le_noiselessExpectedTotalCost cstr ρ σ hσ))

/-- **Exact Agreement Between Verbatim and Repaired Constrained Dynamic Programs When
$T \le N \lor T \le s_{\max}$**: whenever either the communication budget $N$ or the maximum
silent duration $s_{\max}$ is at least the horizon $T$, the verbatim Theorem 3 value function
`paperConstrainedDPValueBefore` at $(0, 0)$ (cast to `EReal`) coincides with the repaired
extended-real dynamic programming value `constrainedDPValueBefore` at $(0, 0)$. -/
theorem paperConstrainedDPValueBefore_eq_constrainedDPValueBefore_of_horizon_le
    (cstr : CommConstraints) (ρ : ℝ) (hhor : T ≤ cstr.maxComms ∨ T ≤ cstr.sMax) :
    ((sys.paperConstrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) : ℝ) :
        EReal) =
      sys.constrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) := by
  obtain ⟨hpComp, hpVal, hpOpt⟩ := sys.paperConstrainedCoordinatorStrategy_optimal cstr ρ hhor
  obtain ⟨hoComp, hoVal, hoOpt⟩ := sys.optConstrainedCoordinatorStrategy_optimal cstr ρ
    ⟨(sys.paperConstrainedCoordinatorStrategy cstr ρ).toJointStrategy, hpComp⟩
  have hpCost :
      sys.noiselessExpectedTotalCost ρ
          (sys.paperConstrainedCoordinatorStrategy cstr ρ).toJointStrategy =
        sys.noiselessCoordExpectedCost ρ (sys.paperConstrainedCoordinatorStrategy cstr ρ) := by
    rw [noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
  have hoCost :
      sys.noiselessExpectedTotalCost ρ
          (sys.optConstrainedCoordinatorStrategy cstr ρ).toJointStrategy =
        sys.noiselessCoordExpectedCost ρ (sys.optConstrainedCoordinatorStrategy cstr ρ) := by
    rw [noiselessCoordExpectedCost_def, CoordinatorStrategy.toJointStrategy_def]
  have hreal :
      sys.paperConstrainedDPValueBefore cstr ρ 0 (Nat.zero_le T) sys.initDist (0, 0) =
        sys.noiselessCoordExpectedCost ρ (sys.optConstrainedCoordinatorStrategy cstr ρ) := by
    rw [← hpVal]
    apply le_antisymm
    · rw [← hpCost]
      exact hpOpt _ hoComp
    · rw [← hoCost]
      exact hoOpt _ hpComp
  rw [hreal, hoVal]

end TwoAgentCommMDP

/-! ### 2. Cyber-Defense Constrained-DP Instantiation (Non-Vacuity) -/

/-- Communication constraint parameters $(s_{\min}, s_{\max}, N) = (0, 2, 1)$ for the two-stage
cyber-defense benchmark: no minimum silence, maximum silent duration $2$, and at most $1$
communication across the $2$-stage horizon. -/
def defenderConstrainedParams : CommConstraints where
  sMin := 0
  sMax := 2
  maxComms := 1
  hsMinLe := Nat.zero_le 2

/-- On `defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)`, the event-triggered strategy
`adaptiveCoordStrategy 2` (which is silent at stage $0$ from initial safe state $(0, 0)$ and
communicates at most once at stage $1$) satisfies `IsCommCompliantJoint defenderConstrainedParams`.
-/
theorem defenderDetMDP_adaptiveCoord_isCommCompliantJoint :
    (defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)).IsCommCompliantJoint
      defenderConstrainedParams (adaptiveCoordStrategy 2) := by
  let sys := defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)
  intro c hpos
  let c1 : CommonInfoBefore sys.State 1 := (Fin.init c.1, Fin.init c.2)
  let c0 : CommonInfoBefore sys.State 0 := (Fin.init c1.1, Fin.init c1.2)
  have hc1 : appendCommonInfo c1 (c.1 (Fin.last 1)) (c.2 (Fin.last 1)) = c := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c.2)
  have hc0 : appendCommonInfo c0 (c1.1 (Fin.last 0)) (c1.2 (Fin.last 0)) = c1 := Prod.ext
    (by rw [appendCommonInfo_fst]; exact Fin.snoc_init_self c1.1)
    (by rw [appendCommonInfo_snd]; exact Fin.snoc_init_self c1.2)
  have hpAfterc : 0 < sys.probCommonAfter 0 le_rfl zero_le_one (adaptiveCoordStrategy 2)
      ⟨1, by decide⟩ c := by
    have heq := sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      (adaptiveCoordStrategy 2) ⟨1, by decide⟩ c
    linarith
  have hp1 : 0 < sys.probCommonBefore 0 le_rfl zero_le_one (adaptiveCoordStrategy 2)
      (by decide : 1 ≤ 2) c1 :=
    sys.probCommonBefore_init_pos 0 le_rfl zero_le_one (adaptiveCoordStrategy 2)
      ⟨1, by decide⟩ c hpAfterc
  have hpAfter0 : 0 < sys.probCommonAfter 0 le_rfl zero_le_one (adaptiveCoordStrategy 2)
      ⟨0, by decide⟩ c1 := by
    have heq := sys.probCommonBefore_succ_eq_after 0 le_rfl zero_le_one
      (adaptiveCoordStrategy 2) ⟨0, by decide⟩ c1
    linarith
  have hm0 : c1.2 (Fin.last 0) = fun _ ↦ 0 := by
    have hinit : sys.initJointPMF = PMF.pure (Bool.rec 0 0) := by
      rw [TwoAgentCommMDP.initJointPMF_def]
      ext x
      rw [prodPMF_apply, Fintype.prod_bool]
      have hp0 : sys.initDist false (x false) = PMF.pure (0 : Fin 2) (x false) := rfl
      have hp1 : sys.initDist true (x true) = PMF.pure (0 : Fin 2) (x true) := rfl
      rw [hp0, hp1]
      by_cases hx : x = Bool.rec 0 0
      · rw [hx]; simp [PMF.pure_apply]
      · have hne_x : x false ≠ 0 ∨ x true ≠ 0 := by
          by_contra! hboth
          exact hx (funext fun b ↦ Bool.rec hboth.1 hboth.2 b)
        rcases hne_x with h0 | h1
        · simp [PMF.pure_apply, hx, h0]
        · simp [PMF.pure_apply, hx, h1]
    let τ₀ : TrajBefore sys.State sys.Action 0 :=
      (fun i ↦ (fun _ ↦ Bool.rec (0 : Fin 2) (0 : Fin 2) i, Fin.elim0), (Fin.elim0, Fin.elim0))
    have hrb0 : sys.rolloutBefore 0 le_rfl zero_le_one (adaptiveCoordStrategy 2)
        0 (Nat.zero_le 2) = PMF.pure τ₀ := by
      rw [TwoAgentCommMDP.rolloutBefore_zero, TwoAgentCommMDP.initTrajBefore_def, hinit,
        PMF.pure_map]
    rw [TwoAgentCommMDP.probCommonAfter_def] at hpAfter0
    obtain ⟨h, _, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hpAfter0)
    simp only [TwoAgentCommMDP.probAfter_def, TwoAgentCommMDP.rolloutAfter_def, hrb0,
      PMF.pure_bind, TwoAgentCommMDP.stepCommCtrl_def, channelPMF_zero, PMF.pure_map,
      PMF.pure_apply] at hnz
    split_ifs at hnz with heq_τ
    · have hc1_eq : c1 = (appendCommonInfo τ₀.2
          (noiselessMsg τ₀.currJointState
            (fun i ↦ (adaptiveCoordStrategy 2 i).comm ⟨0, by decide⟩ (τ₀.agentInfo i)))
          (fun i ↦ (adaptiveCoordStrategy 2 i).comm ⟨0, by decide⟩ (τ₀.agentInfo i))) :=
        congr_arg Prod.snd heq_τ
      rw [hc1_eq, appendCommonInfo_snd, Fin.snoc_last]
      ext i
      rw [adaptiveCoordStrategy_comm]
      cases i <;> rfl
    · simp at hnz
  have hm0_or : commOr (c1.2 (Fin.last 0)) = 0 := by rw [hm0]; exact commOr_const_zero
  have hcs0 : commCounters c0 = (0, 0) := commCounters_zero c0
  have hcs1 : commCounters c1 = (1, 0) := by
    rw [← hc0, commCounters_appendCommonInfo, hcs0, hm0_or, stepCommCounters_zero]
  have hob0 : ObeysCommConstraints defenderConstrainedParams c0 := obeysCommConstraints_zero _ c0
  have hob1 : ObeysCommConstraints defenderConstrainedParams c1 := by
    rw [← hc0, obeysCommConstraints_appendCommonInfo]
    exact ⟨hob0, fun h1 ↦ absurd (hm0_or.symm.trans h1) (by decide),
      fun _ ↦ by rw [hcs0]; decide⟩
  rw [← hc1, obeysCommConstraints_appendCommonInfo]
  exact ⟨hob1, fun _ ↦ by rw [hcs1]; decide, fun _ ↦ by rw [hcs1]; decide⟩

/-- **Cyber-Defense Constrained Dynamic Program Optimality**: On `defenderDetMDP 2` with symmetric
rates starting at $(0, 0)$ under `defenderConstrainedParams` ($s_{\min} = 0$, $s_{\max} = 2$,
$N = 1$, where $T = 2 \le s_{\max}$), both `paperConstrainedCoordinatorStrategy` and
`optConstrainedCoordinatorStrategy` are compliant, agree in expected cost with both value functions,
and achieve expected cost at most $9.69 + 0.51 \rho$ (the cost of `adaptiveCoordStrategy 2`). -/
theorem defenderDetMDP_constrained_optimal (ρ : ℝ) :
    let sys := defenderDetMDP 2 defenderRatesSymmetric (Bool.rec 0 0)
    sys.IsCommCompliantCoord defenderConstrainedParams
        (sys.paperConstrainedCoordinatorStrategy defenderConstrainedParams ρ) ∧
      sys.IsCommCompliantCoord defenderConstrainedParams
        (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ) ∧
      ((sys.paperConstrainedDPValueBefore defenderConstrainedParams ρ 0 (Nat.zero_le 2)
          sys.initDist (0, 0) : ℝ) : EReal) =
        sys.constrainedDPValueBefore defenderConstrainedParams ρ 0 (Nat.zero_le 2)
          sys.initDist (0, 0) ∧
      sys.noiselessExpectedTotalCost ρ
          (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ).toJointStrategy ≤
        969 / 100 + 51 / 100 * ρ := by
  intro sys
  have hhor : 2 ≤ defenderConstrainedParams.maxComms ∨ 2 ≤ defenderConstrainedParams.sMax :=
    Or.inr le_rfl
  have hfeas : ∃ σ, sys.IsCommCompliantJoint defenderConstrainedParams σ :=
    ⟨adaptiveCoordStrategy 2, defenderDetMDP_adaptiveCoord_isCommCompliantJoint⟩
  obtain ⟨hpComp, hpVal, hpOpt⟩ :=
    sys.paperConstrainedCoordinatorStrategy_optimal defenderConstrainedParams ρ hhor
  obtain ⟨hoComp, hoVal, hoOpt⟩ :=
    sys.optConstrainedCoordinatorStrategy_optimal defenderConstrainedParams ρ hfeas
  have hle1 : sys.noiselessCoordExpectedCost ρ
      (sys.paperConstrainedCoordinatorStrategy defenderConstrainedParams ρ) ≤
      sys.noiselessCoordExpectedCost ρ
        (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ) := by
    have h := hpOpt
      (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ).toJointStrategy hoComp
    simpa [TwoAgentCommMDP.noiselessCoordExpectedCost_def,
      CoordinatorStrategy.toJointStrategy_def] using h
  have hle2 : sys.noiselessCoordExpectedCost ρ
      (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ) ≤
      sys.noiselessCoordExpectedCost ρ
        (sys.paperConstrainedCoordinatorStrategy defenderConstrainedParams ρ) := by
    have h := hoOpt
      (sys.paperConstrainedCoordinatorStrategy defenderConstrainedParams ρ).toJointStrategy hpComp
    simpa [TwoAgentCommMDP.noiselessCoordExpectedCost_def,
      CoordinatorStrategy.toJointStrategy_def] using h
  have hcostEq : sys.noiselessCoordExpectedCost ρ
      (sys.paperConstrainedCoordinatorStrategy defenderConstrainedParams ρ) =
      sys.noiselessCoordExpectedCost ρ
        (sys.optConstrainedCoordinatorStrategy defenderConstrainedParams ρ) :=
    le_antisymm hle1 hle2
  refine ⟨hpComp, hoComp, ?_, ?_⟩
  · rw [← hpVal, hcostEq, hoVal]
  · exact (hoOpt (adaptiveCoordStrategy 2)
      defenderDetMDP_adaptiveCoord_isCommCompliantJoint).trans_eq
      (noiselessExpectedTotalCost_adaptiveCoord_symm ρ)

end Papers.arxiv_2104_10923
