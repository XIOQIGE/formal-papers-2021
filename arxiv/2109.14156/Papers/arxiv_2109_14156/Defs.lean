module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wentao Weng, Yang Yu, "Labor-right
   Protecting Dispatch of Meal Delivery Platforms", arXiv:2109.14156 (v1),
   https://arxiv.org/abs/2109.14156. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.BirthDeath
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Meal Delivery Dispatch Model: State Space, Generators, Stationary Weights, and Algorithms

Canonical definitions for the two-sided meal-delivery queueing system (`arXiv:2109.14156v1`),
connecting the 2D continuous-time Markov chain $(Q_1(t), Q_2(t))$ on
$\mathbb{N} \times \{q_2 \in \mathbb{Z} : q_2 \ge -d\}$ and its decoupled 1D chain $Q^*$ on
$\{q \in \mathbb{Z} : q \ge -d\}$ with `ProbabilityTheory` queueing carriers.

## Main declarations

- **State spaces and information disclosure**: `DispatchState`, `BufferState`,
  `disclosureSignal`.
- **Stability and policy predicates**: `IsStableDispatch`, `IsDispatchPolicy`.
- **Transition rates and generators**: `dispatchOffDiagRate`, `dispatchOutgoingRate`,
  `dispatchGen`, `IsGlobalBalance2D`, `decoupledBirthRate`, `decoupledDeathRate`,
  `decoupledOffDiagRate`, `decoupledOutgoingRate`, `decoupledGen`, `IsGlobalBalance1D`,
  `IsDetailedBalance1D`.
- **Stationary weights and distributions**: `stationaryTailSum`, `stationaryNormConst`,
  `stationaryWeight2D`, `stationaryDist2D`, `decoupledWeight1D`, `decoupledDist1D`.
- **Little's Law expectations and feasibility**: `expectedOrdersInSystem`,
  `expectedWaitingRiders`, `effectiveOrderArrivalRate`, `effectiveRiderArrivalRate`,
  `expectedOrderWait`, `expectedRiderWait`, `IsWaitFeasible`, `decoupledPosMean`,
  `decoupledNegMean`.
- **Optimization and policy-improvement algorithms**: `excessDelay`, `algo1Threshold`,
  `algo1Gamma`, `optimalDispatch`, `policyImproveNormSum`, `policyImproveTau`,
  `literalC1Typo`, `algo1LiteralWrong`.

## Source correspondence

Corresponds to Sections 2, 3, and 4 of Weng–Yu (`arXiv:2109.14156v1`, `main.tex` and
`appendix.tex`), including ``, `\eqref{eq:optimization}`,
``, ``, ``,
``, and ``.

## Formalization Notes

Recorded in `README.md#formalization-notes` (`literalC1Typo` for the Lemma 1 normalization
index typo `\prod_{j=1}^i 1/\lambda_i`, and `algo1LiteralWrong` for the Algorithm 1 branch
condition `\Lambda / (1 - \Lambda) \le T^*`).
-/

@[expose] public section

namespace Papers.arxiv_2109_14156

open scoped BigOperators ENNReal

/-! ### 1. State Spaces and Information Disclosure -/

/-- State space $\mathbb{N} \times \{q_2 \in \mathbb{Z} : -d \le q_2\}$ of the 2D meal-delivery
CTMC $(Q_1, Q_2)$ with rider buffer length $d \in \mathbb{N}$. -/
abbrev DispatchState (d : ℕ) : Type := ℕ × { q₂ : ℤ // -(d : ℤ) ≤ q₂ }

/-- State space $\{q \in \mathbb{Z} : -d \le q\}$ of the decoupled 1D queue $Q^*$ with rider
buffer length $d \in \mathbb{N}$. -/
abbrev BufferState (d : ℕ) : Type := { q : ℤ // -(d : ℤ) ≤ q }

/-- Restaurant information-disclosure signal $\theta(q_2)$ for threshold $M \in \mathbb{N} \cup
\{\infty\}$ (`⊤` represents $M = \infty$, yielding $\theta \equiv 0$). -/
def disclosureSignal (M : WithTop ℕ) (q₂ : ℤ) : ℕ :=
  match M with
  | ⊤ => 0
  | (m : ℕ) => if q₂ ≤ (m : ℤ) then 0 else (q₂ - (m : ℤ)).toNat

lemma disclosureSignal_def (M : WithTop ℕ) (q₂ : ℤ) :
    disclosureSignal M q₂ = match M with
      | ⊤ => 0
      | (m : ℕ) => if q₂ ≤ (m : ℤ) then 0 else (q₂ - (m : ℤ)).toNat := rfl

@[simp, grind =] lemma disclosureSignal_top (q₂ : ℤ) : disclosureSignal ⊤ q₂ = 0 := rfl

@[simp, grind =] lemma disclosureSignal_coe (m : ℕ) (q₂ : ℤ) :
    disclosureSignal (m : WithTop ℕ) q₂ = if q₂ ≤ (m : ℤ) then 0 else (q₂ - (m : ℤ)).toNat :=
  rfl

lemma disclosureSignal_of_le {m : ℕ} {q₂ : ℤ} (hq : q₂ ≤ (m : ℤ)) :
    disclosureSignal (m : WithTop ℕ) q₂ = 0 := by simp [hq]

lemma disclosureSignal_of_gt {m : ℕ} {q₂ : ℤ} (hq : (m : ℤ) < q₂) :
    disclosureSignal (m : WithTop ℕ) q₂ = (q₂ - (m : ℤ)).toNat := by simp [not_le.mpr hq]

/-! ### 2. Stability Assumption 1 and Admissible Policies -/

/-- Tail product term $\prod_{j=1}^{k+1} \frac{1}{\lambda_j}$ indexing the tail series
$\sum_{k=0}^{\infty} \prod_{j=1}^{k+1} \lambda_j^{-1}$. -/
noncomputable def stationaryTailTerm (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (k + 1), (1 / lam j)

lemma stationaryTailTerm_def (lam : ℕ → ℝ) (k : ℕ) :
    stationaryTailTerm lam k = ∏ j ∈ Finset.Icc 1 (k + 1), (1 / lam j) := rfl

@[simp, grind =] lemma stationaryTailTerm_zero (lam : ℕ → ℝ) :
    stationaryTailTerm lam 0 = 1 / lam 1 := by
  simp [stationaryTailTerm_def]

@[simp, grind =] lemma stationaryTailTerm_succ (lam : ℕ → ℝ) (k : ℕ) :
    stationaryTailTerm lam (k + 1) = stationaryTailTerm lam k / lam (k + 2) := by
  simp only [stationaryTailTerm_def, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1 + 1)]
  ring

/-- Tail sum $\sum_{i=1}^{\infty} \prod_{j=1}^i \frac{1}{\lambda_j}$. -/
noncomputable def stationaryTailSum (lam : ℕ → ℝ) : ℝ := ∑' k : ℕ, stationaryTailTerm lam k

lemma stationaryTailSum_def (lam : ℕ → ℝ) :
    stationaryTailSum lam = ∑' k : ℕ, stationaryTailTerm lam k := rfl

/-- Stability condition on the preparation rate $\mu$, rider capacity $\Lambda$, and state-dependent
dispatch rates $\lambda$: $\mu, \Lambda, \lambda_0 > 1$, $\lambda_i > 0$ for all $i > 0$, and
$\sum_{i=1}^{\infty} \prod_{j=1}^i \frac{1}{\lambda_j} < \infty$. -/
def IsStableDispatch (μ Λ : ℝ) (lam : ℕ → ℝ) : Prop :=
  1 < μ ∧ 1 < Λ ∧ 1 < lam 0 ∧ (∀ i : ℕ, 0 < i → 0 < lam i) ∧
    Summable (stationaryTailTerm lam)

lemma isStableDispatch_def (μ Λ : ℝ) (lam : ℕ → ℝ) :
    IsStableDispatch μ Λ lam =
      (1 < μ ∧ 1 < Λ ∧ 1 < lam 0 ∧ (∀ i : ℕ, 0 < i → 0 < lam i) ∧
        Summable (stationaryTailTerm lam)) := rfl

@[simp, grind =] lemma isStableDispatch_iff {μ Λ : ℝ} {lam : ℕ → ℝ} :
    IsStableDispatch μ Λ lam ↔
      1 < μ ∧ 1 < Λ ∧ 1 < lam 0 ∧ (∀ i : ℕ, 0 < i → 0 < lam i) ∧
        Summable (stationaryTailTerm lam) := Iff.rfl

/-- An admissible dispatch policy satisfies the stability condition `IsStableDispatch μ Λ lam`
together with the regional rider availability upper bound $\lambda_i \le \Lambda$ for all
$i \in \mathbb{N}$. -/
def IsDispatchPolicy (μ Λ : ℝ) (lam : ℕ → ℝ) : Prop :=
  IsStableDispatch μ Λ lam ∧ ∀ i : ℕ, lam i ≤ Λ

lemma isDispatchPolicy_def (μ Λ : ℝ) (lam : ℕ → ℝ) :
    IsDispatchPolicy μ Λ lam = (IsStableDispatch μ Λ lam ∧ ∀ i : ℕ, lam i ≤ Λ) := rfl

@[simp, grind =] lemma isDispatchPolicy_iff {μ Λ : ℝ} {lam : ℕ → ℝ} :
    IsDispatchPolicy μ Λ lam ↔ IsStableDispatch μ Λ lam ∧ ∀ i : ℕ, lam i ≤ Λ := Iff.rfl

/-! ### 3. Continuous-Time Markov Chain Generators (2D and Decoupled 1D) -/

/-- Off-diagonal transition rate $r_{P,Q}$ of the 2D meal-delivery CTMC on
`DispatchState d`:
- $(q_1, q_2) \to (q_1 + 1, q_2)$ at rate $1$;
- $(q_1, q_2) \to (q_1 - 1, q_2 + 1)$ at rate $\mu$ if $q_1 > 0$;
- $(q_1, q_2) \to (q_1, q_2 - 1)$ at rate $\lambda_{\theta(q_2)}$ if $q_2 > -d$. -/
def dispatchOffDiagRate (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P Q : DispatchState d) : ℝ :=
  if Q.1 = P.1 + 1 ∧ Q.2.1 = P.2.1 then 1
  else if 0 < P.1 ∧ P.1 = Q.1 + 1 ∧ Q.2.1 = P.2.1 + 1 then μ
  else if -(d : ℤ) < P.2.1 ∧ Q.1 = P.1 ∧ P.2.1 = Q.2.1 + 1 then
    lam (disclosureSignal M P.2.1)
  else 0

lemma dispatchOffDiagRate_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P Q : DispatchState d) :
    dispatchOffDiagRate μ lam M d P Q =
      if Q.1 = P.1 + 1 ∧ Q.2.1 = P.2.1 then 1
      else if 0 < P.1 ∧ P.1 = Q.1 + 1 ∧ Q.2.1 = P.2.1 + 1 then μ
      else if -(d : ℤ) < P.2.1 ∧ Q.1 = P.1 ∧ P.2.1 = Q.2.1 + 1 then
        lam (disclosureSignal M P.2.1)
      else 0 := rfl

@[simp, grind =] lemma dispatchOffDiagRate_self (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) : dispatchOffDiagRate μ lam M d P P = 0 := by
  rw [dispatchOffDiagRate_def, ite_eq_right (fun h ↦ by omega),
    ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega)]

/-- Total outgoing transition rate from state $P = (q_1, q_2)$ in the 2D CTMC. -/
def dispatchOutgoingRate (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) : ℝ :=
  1 + (if 0 < P.1 then μ else 0) +
    (if -(d : ℤ) < P.2.1 then lam (disclosureSignal M P.2.1) else 0)

lemma dispatchOutgoingRate_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) :
    dispatchOutgoingRate μ lam M d P =
      1 + (if 0 < P.1 then μ else 0) +
        (if -(d : ℤ) < P.2.1 then lam (disclosureSignal M P.2.1) else 0) := rfl

@[simp, grind =] lemma dispatchOutgoingRate_apply (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) :
    dispatchOutgoingRate μ lam M d P =
      1 + (if 0 < P.1 then μ else 0) +
        (if -(d : ℤ) < P.2.1 then lam (disclosureSignal M P.2.1) else 0) := rfl

/-- Conservative transition rate kernel $Q$ of the 2D meal-delivery CTMC. -/
def dispatchGen (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P Q : DispatchState d) : ℝ :=
  if P = Q then -dispatchOutgoingRate μ lam M d P else dispatchOffDiagRate μ lam M d P Q

lemma dispatchGen_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P Q : DispatchState d) :
    dispatchGen μ lam M d P Q =
      if P = Q then -dispatchOutgoingRate μ lam M d P else dispatchOffDiagRate μ lam M d P Q := rfl

@[simp, grind =] lemma dispatchGen_self (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) : dispatchGen μ lam M d P P = -dispatchOutgoingRate μ lam M d P := by
  simp [dispatchGen_def]

/-- Global balance $\sum_P \pi_P r_{P,Q} = \pi_Q \sum_P r_{Q,P}$ for a weight function
$\pi : \mathrm{DispatchState}(d) \to \mathbb{R}$. -/
def IsGlobalBalance2D (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (π : DispatchState d → ℝ) : Prop :=
  ∀ Q : DispatchState d,
    HasSum (fun P : DispatchState d ↦ π P * dispatchOffDiagRate μ lam M d P Q)
      (π Q * dispatchOutgoingRate μ lam M d Q)

lemma isGlobalBalance2D_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (π : DispatchState d → ℝ) :
    IsGlobalBalance2D μ lam M d π =
      (∀ Q : DispatchState d,
        HasSum (fun P : DispatchState d ↦ π P * dispatchOffDiagRate μ lam M d P Q)
          (π Q * dispatchOutgoingRate μ lam M d Q)) := rfl

@[simp, grind =] lemma isGlobalBalance2D_iff {μ : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ}
    {π : DispatchState d → ℝ} :
    IsGlobalBalance2D μ lam M d π ↔
      ∀ Q : DispatchState d,
        HasSum (fun P : DispatchState d ↦ π P * dispatchOffDiagRate μ lam M d P Q)
          (π Q * dispatchOutgoingRate μ lam M d Q) := Iff.rfl

/-- Birth rate of the decoupled 1D queue on $\mathbb{Z}$ (`1` at states $q \ge -d$, matching
`ProbabilityTheory.intBirthDeathGen` when embedded on $\mathbb{Z}$). -/
def decoupledBirthRate (d : ℕ) (q : ℤ) : ℝ := if -(d : ℤ) ≤ q then 1 else 0

lemma decoupledBirthRate_def (d : ℕ) (q : ℤ) :
    decoupledBirthRate d q = if -(d : ℤ) ≤ q then 1 else 0 := rfl

@[simp, grind =] lemma decoupledBirthRate_of_ge {d : ℕ} {q : ℤ} (hq : -(d : ℤ) ≤ q) :
    decoupledBirthRate d q = 1 := by simp [decoupledBirthRate_def, hq]

/-- Death rate of the decoupled 1D queue on $\mathbb{Z}$: $\lambda_{\theta(q)}$ for $q > -d$ and
$0$ for $q \le -d$. -/
def decoupledDeathRate (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : ℤ) : ℝ :=
  if -(d : ℤ) < q then lam (disclosureSignal M q) else 0

lemma decoupledDeathRate_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : ℤ) :
    decoupledDeathRate lam M d q = if -(d : ℤ) < q then lam (disclosureSignal M q) else 0 := rfl

@[simp, grind =] lemma decoupledDeathRate_of_gt {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ} {q : ℤ}
    (hq : -(d : ℤ) < q) : decoupledDeathRate lam M d q = lam (disclosureSignal M q) := by
  simp [decoupledDeathRate_def, hq]

@[simp, grind =] lemma decoupledDeathRate_of_le {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ} {q : ℤ}
    (hq : q ≤ -(d : ℤ)) : decoupledDeathRate lam M d q = 0 := by
  simp [decoupledDeathRate_def, not_lt.mpr hq]

/-- Infinitesimal generator of the decoupled 1D queue on $\mathbb{Z}$, defined directly via
`ProbabilityTheory.intBirthDeathGen`. -/
def decoupledIntGen (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : (ℤ → ℝ) → (ℤ → ℝ) :=
  ProbabilityTheory.intBirthDeathGen (decoupledBirthRate d) (decoupledDeathRate lam M d)

lemma decoupledIntGen_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    decoupledIntGen lam M d =
      ProbabilityTheory.intBirthDeathGen (decoupledBirthRate d) (decoupledDeathRate lam M d) := rfl

/-- Detailed balance for a weight function $\nu : \mathrm{BufferState}(d) \to \mathbb{R}$ of the
decoupled 1D Markov chain. -/
def IsDetailedBalance1D (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (ν : BufferState d → ℝ) : Prop :=
  ∀ q : BufferState d,
    ν q = ν ⟨q.1 + 1, by omega⟩ * lam (disclosureSignal M (q.1 + 1))

lemma isDetailedBalance1D_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (ν : BufferState d → ℝ) :
    IsDetailedBalance1D lam M d ν =
      (∀ q : BufferState d,
        ν q = ν ⟨q.1 + 1, by omega⟩ * lam (disclosureSignal M (q.1 + 1))) := rfl

@[simp, grind =] lemma isDetailedBalance1D_iff {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ}
    {ν : BufferState d → ℝ} :
    IsDetailedBalance1D lam M d ν ↔
      ∀ q : BufferState d,
        ν q = ν ⟨q.1 + 1, by omega⟩ * lam (disclosureSignal M (q.1 + 1)) := Iff.rfl

/-- Off-diagonal transition rate of the decoupled 1D CTMC on `BufferState d`. -/
def decoupledOffDiagRate (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (p q : BufferState d) : ℝ :=
  if q.1 = p.1 + 1 then 1
  else if -(d : ℤ) < p.1 ∧ p.1 = q.1 + 1 then lam (disclosureSignal M p.1)
  else 0

lemma decoupledOffDiagRate_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (p q : BufferState d) :
    decoupledOffDiagRate lam M d p q =
      if q.1 = p.1 + 1 then 1
      else if -(d : ℤ) < p.1 ∧ p.1 = q.1 + 1 then lam (disclosureSignal M p.1)
      else 0 := rfl

/-- Outgoing rate of the decoupled 1D CTMC on `BufferState d`. -/
def decoupledOutgoingRate (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : BufferState d) : ℝ :=
  1 + decoupledDeathRate lam M d q.1

lemma decoupledOutgoingRate_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : BufferState d) :
    decoupledOutgoingRate lam M d q = 1 + decoupledDeathRate lam M d q.1 := rfl

/-- Global balance for the decoupled 1D CTMC on `BufferState d`. -/
def IsGlobalBalance1D (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (ν : BufferState d → ℝ) : Prop :=
  ∀ q : BufferState d,
    HasSum (fun p : BufferState d ↦ ν p * decoupledOffDiagRate lam M d p q)
      (ν q * decoupledOutgoingRate lam M d q)

lemma isGlobalBalance1D_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (ν : BufferState d → ℝ) :
    IsGlobalBalance1D lam M d ν =
      (∀ q : BufferState d,
        HasSum (fun p : BufferState d ↦ ν p * decoupledOffDiagRate lam M d p q)
          (ν q * decoupledOutgoingRate lam M d q)) := rfl

@[simp, grind =] lemma isGlobalBalance1D_iff {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ}
    {ν : BufferState d → ℝ} :
    IsGlobalBalance1D lam M d ν ↔
      ∀ q : BufferState d,
        HasSum (fun p : BufferState d ↦ ν p * decoupledOffDiagRate lam M d p q)
          (ν q * decoupledOutgoingRate lam M d q) := Iff.rfl

/-! ### 4. Stationary Weights and Distributions (Lemma 1 and Queue Decoupling) -/

/-- Relative 1D weight $w(q)$ normalized so that $w(q) = \rho^q$ for $-d \le q \le M$ (with $\rho =
1 / \lambda_0$), and $w(q) = \rho^M \prod_{i=1}^{q - M} \frac{1}{\lambda_i}$ for $q > M$. -/
noncomputable def decoupledWeight1D (lam : ℕ → ℝ) (M : WithTop ℕ) (q : ℤ) : ℝ :=
  let ρ := 1 / lam 0
  match M with
  | ⊤ => ρ ^ q
  | (m : ℕ) =>
    if q ≤ (m : ℤ) then ρ ^ q
    else ρ ^ (m : ℤ) * ∏ i ∈ Finset.Icc 1 (q - (m : ℤ)).toNat, (1 / lam i)

lemma decoupledWeight1D_def (lam : ℕ → ℝ) (M : WithTop ℕ) (q : ℤ) :
    decoupledWeight1D lam M q =
      match M with
      | ⊤ => (1 / lam 0) ^ q
      | (m : ℕ) =>
        if q ≤ (m : ℤ) then (1 / lam 0) ^ q
        else (1 / lam 0) ^ (m : ℤ) * ∏ i ∈ Finset.Icc 1 (q - (m : ℤ)).toNat, (1 / lam i) := rfl

@[simp, grind =] lemma decoupledWeight1D_top (lam : ℕ → ℝ) (q : ℤ) :
    decoupledWeight1D lam ⊤ q = (1 / lam 0) ^ q := rfl

@[simp, grind =] lemma decoupledWeight1D_coe_of_le (lam : ℕ → ℝ) (m : ℕ) {q : ℤ}
    (hq : q ≤ (m : ℤ)) : decoupledWeight1D lam (m : WithTop ℕ) q = (1 / lam 0) ^ q := by
  simp [decoupledWeight1D_def, hq]

lemma decoupledWeight1D_coe_of_gt (lam : ℕ → ℝ) (m : ℕ) {q : ℤ} (hq : (m : ℤ) < q) :
    decoupledWeight1D lam (m : WithTop ℕ) q =
      (1 / lam 0) ^ (m : ℤ) * ∏ i ∈ Finset.Icc 1 (q - (m : ℤ)).toNat, (1 / lam i) := by
  simp [decoupledWeight1D_def, not_le.mpr hq]

/-- Normalizing constant $C_1$ of the product-form stationary distribution:
for finite $M \in \mathbb{N}$,
$C_1 = \frac{1 - \rho}{\rho^{-d} - \rho^{M+1} + (1 - \rho)\rho^M S}$, where
$S = \sum_{i=1}^{\infty} \prod_{j=1}^i \frac{1}{\lambda_j}$;
and for $M = \infty$ (`⊤`), $C_1 = (1 - \rho) \rho^d$ (matching the limit $M \to \infty$ since
$\sum_{q=-d}^{\infty} \rho^q = \frac{\rho^{-d}}{1 - \rho}$). -/
noncomputable def stationaryNormConst (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ :=
  let ρ := 1 / lam 0
  match M with
  | ⊤ => (1 - ρ) * ρ ^ (d : ℤ)
  | (m : ℕ) =>
    (1 - ρ) / (ρ ^ (-(d : ℤ)) - ρ ^ (m + 1) + (1 - ρ) * ρ ^ m * stationaryTailSum lam)

lemma stationaryNormConst_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    stationaryNormConst lam M d =
      match M with
      | ⊤ => (1 - 1 / lam 0) * (1 / lam 0) ^ (d : ℤ)
      | (m : ℕ) =>
        (1 - 1 / lam 0) /
          ((1 / lam 0) ^ (-(d : ℤ)) - (1 / lam 0) ^ (m + 1) +
            (1 - 1 / lam 0) * (1 / lam 0) ^ m * stationaryTailSum lam) := rfl

@[simp, grind =] lemma stationaryNormConst_top (lam : ℕ → ℝ) (d : ℕ) :
    stationaryNormConst lam ⊤ d = (1 - 1 / lam 0) * (1 / lam 0) ^ (d : ℤ) := rfl

@[simp, grind =] lemma stationaryNormConst_coe (lam : ℕ → ℝ) (m d : ℕ) :
    stationaryNormConst lam (m : WithTop ℕ) d =
      (1 - 1 / lam 0) /
        ((1 / lam 0) ^ (-(d : ℤ)) - (1 / lam 0) ^ (m + 1) +
          (1 - 1 / lam 0) * (1 / lam 0) ^ m * stationaryTailSum lam) := rfl

/-- Explicit product-form stationary weight on $\mathbb{N} \times \{q_2 \ge -d\}$:
$\pi_{q_1, q_2} = C_1 (1 - \mu^{-1}) \mu^{-q_1} w(q_2)$. -/
noncomputable def stationaryDist2D (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) : ℝ :=
  stationaryNormConst lam M d * (1 - 1 / μ) * (1 / μ) ^ P.1 * decoupledWeight1D lam M P.2.1

lemma stationaryDist2D_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) :
    stationaryDist2D μ lam M d P =
      stationaryNormConst lam M d * (1 - 1 / μ) * (1 / μ) ^ P.1 * decoupledWeight1D lam M P.2.1 :=
  rfl

@[simp, grind =] lemma stationaryDist2D_apply (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (P : DispatchState d) :
    stationaryDist2D μ lam M d P =
      stationaryNormConst lam M d * (1 - 1 / μ) * (1 / μ) ^ P.1 * decoupledWeight1D lam M P.2.1 :=
  rfl

/-- Explicit stationary distribution $\nu_q = C_1 w(q)$ of the decoupled 1D Markov chain $Q^*$ on
$\{q \in \mathbb{Z} : q \ge -d\}$. -/
noncomputable def decoupledDist1D (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : BufferState d) :
    ℝ :=
  stationaryNormConst lam M d * decoupledWeight1D lam M q.1

lemma decoupledDist1D_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) (q : BufferState d) :
    decoupledDist1D lam M d q = stationaryNormConst lam M d * decoupledWeight1D lam M q.1 := rfl

@[simp, grind =] lemma decoupledDist1D_apply (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ)
    (q : BufferState d) :
    decoupledDist1D lam M d q = stationaryNormConst lam M d * decoupledWeight1D lam M q.1 := rfl

/-- Variant normalization constant obtained by replacing the product
$\prod_{j=1}^i \frac{1}{\lambda_j}$ with $\prod_{j=1}^i \frac{1}{\lambda_i} = \lambda_i^{-i}$. -/
noncomputable def literalC1Typo (lam : ℕ → ℝ) (m d : ℕ) : ℝ :=
  let ρ := 1 / lam 0
  (1 - ρ) /
    (ρ ^ (-(d : ℤ)) - ρ ^ (m + 1) +
      (1 - ρ) * ρ ^ m * ∑' k : ℕ, ∏ _j ∈ Finset.Icc 1 (k + 1), (1 / lam (k + 1)))

lemma literalC1Typo_def (lam : ℕ → ℝ) (m d : ℕ) :
    literalC1Typo lam m d =
      (1 - 1 / lam 0) /
        ((1 / lam 0) ^ (-(d : ℤ)) - (1 / lam 0) ^ (m + 1) +
          (1 - 1 / lam 0) * (1 / lam 0) ^ m *
            ∑' k : ℕ, ∏ _j ∈ Finset.Icc 1 (k + 1), (1 / lam (k + 1))) := rfl

/-! ### 5. Stationary Queue Functionals and Little's Law Waiting Times -/

/-- Expected number of unsent orders $\mathbb{E}[Q_1 + \max(Q_2, 0)] \in [0, \infty]$ under the
stationary distribution $\pi$. -/
noncomputable def expectedOrdersInSystem (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ≥0∞ :=
  ∑' P : DispatchState d,
    ENNReal.ofReal (((P.1 : ℝ) + max (P.2.1 : ℝ) 0) * stationaryDist2D μ lam M d P)

lemma expectedOrdersInSystem_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    expectedOrdersInSystem μ lam M d =
      ∑' P : DispatchState d,
        ENNReal.ofReal (((P.1 : ℝ) + max (P.2.1 : ℝ) 0) * stationaryDist2D μ lam M d P) := rfl

/-- Expected number of waiting riders $\mathbb{E}[\max(-Q_2, 0)]$ under the stationary
distribution $\pi$. -/
noncomputable def expectedWaitingRiders (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ :=
  ∑' P : DispatchState d, max (-(P.2.1 : ℝ)) 0 * stationaryDist2D μ lam M d P

lemma expectedWaitingRiders_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    expectedWaitingRiders μ lam M d =
      ∑' P : DispatchState d, max (-(P.2.1 : ℝ)) 0 * stationaryDist2D μ lam M d P := rfl

/-- Effective arrival rate of orders joining the system ($\sum_P \pi_P \cdot 1 \in [0, \infty]$).
-/
noncomputable def effectiveOrderArrivalRate (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    ℝ≥0∞ :=
  ∑' P : DispatchState d, ENNReal.ofReal (stationaryDist2D μ lam M d P * 1)

lemma effectiveOrderArrivalRate_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    effectiveOrderArrivalRate μ lam M d =
      ∑' P : DispatchState d, ENNReal.ofReal (stationaryDist2D μ lam M d P * 1) := rfl

/-- Effective arrival rate $\hat{\lambda} = \sum_{P : q_2 > -d} \pi_P \lambda_{\theta(q_2)}$ of
dispatched riders entering the restaurant. -/
noncomputable def effectiveRiderArrivalRate (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ :=
  ∑' P : DispatchState d,
    stationaryDist2D μ lam M d P * decoupledDeathRate lam M d P.2.1

lemma effectiveRiderArrivalRate_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    effectiveRiderArrivalRate μ lam M d =
      ∑' P : DispatchState d,
        stationaryDist2D μ lam M d P * decoupledDeathRate lam M d P.2.1 := rfl

/-- Mean order waiting time $\mathbb{E}_{\vec{\lambda}, d, M}[T_o] \in [0, \infty]$ via Little's
Law $\mathbb{E}[N_o] / \lambda_{\mathrm{eff}}^o$. -/
noncomputable def expectedOrderWait (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ≥0∞ :=
  expectedOrdersInSystem μ lam M d / effectiveOrderArrivalRate μ lam M d

lemma expectedOrderWait_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    expectedOrderWait μ lam M d =
      expectedOrdersInSystem μ lam M d / effectiveOrderArrivalRate μ lam M d := rfl

/-- Mean rider waiting time $\mathbb{E}_{\vec{\lambda}, d, M}[T_r]$ via Little's Law
$\mathbb{E}[N_r] / \hat{\lambda}$. -/
noncomputable def expectedRiderWait (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ :=
  expectedWaitingRiders μ lam M d / effectiveRiderArrivalRate μ lam M d

lemma expectedRiderWait_def (μ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    expectedRiderWait μ lam M d =
      expectedWaitingRiders μ lam M d / effectiveRiderArrivalRate μ lam M d := rfl

/-- Positive-part expectation $\mathbb{E}[\max(Q^*, 0)] \in [0, \infty]$ under the decoupled 1D
stationary law $\nu$. -/
noncomputable def decoupledPosMean (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ≥0∞ :=
  ∑' q : BufferState d, ENNReal.ofReal (max (q.1 : ℝ) 0 * decoupledDist1D lam M d q)

lemma decoupledPosMean_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    decoupledPosMean lam M d =
      ∑' q : BufferState d, ENNReal.ofReal (max (q.1 : ℝ) 0 * decoupledDist1D lam M d q) := rfl

/-- Negative-part expectation $\mathbb{E}[\min(Q^*, 0)]$ under the decoupled 1D stationary law
$\nu$. -/
noncomputable def decoupledNegMean (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : ℝ :=
  ∑' q : BufferState d, min (q.1 : ℝ) 0 * decoupledDist1D lam M d q

lemma decoupledNegMean_def (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    decoupledNegMean lam M d =
      ∑' q : BufferState d, min (q.1 : ℝ) 0 * decoupledDist1D lam M d q := rfl

/-- Customer order waiting-time feasibility constraint:
$\mathbb{E}_{\vec{\lambda}, d, M}[T_o] \le \frac{1}{\mu - 1} + T^*$ (guarded in $\mathbb{R}_{\ge 0}
\cup \{\infty\}$ so infinite-delay policies are never feasible and nonpositive right-hand sides
cannot clamp to $0$). -/
def IsWaitFeasible (μ : ℝ) (Tstar : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) : Prop :=
  0 ≤ 1 / (μ - 1) + Tstar ∧ expectedOrderWait μ lam M d ≤ ENNReal.ofReal (1 / (μ - 1) + Tstar)

lemma isWaitFeasible_def (μ Tstar : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (d : ℕ) :
    IsWaitFeasible μ Tstar lam M d =
      (0 ≤ 1 / (μ - 1) + Tstar ∧
        expectedOrderWait μ lam M d ≤ ENNReal.ofReal (1 / (μ - 1) + Tstar)) := rfl

@[simp, grind =] lemma isWaitFeasible_iff {μ Tstar : ℝ} {lam : ℕ → ℝ} {M : WithTop ℕ} {d : ℕ} :
    IsWaitFeasible μ Tstar lam M d ↔
      0 ≤ 1 / (μ - 1) + Tstar ∧
        expectedOrderWait μ lam M d ≤ ENNReal.ofReal (1 / (μ - 1) + Tstar) := Iff.rfl

/-! ### 6. Algorithm 1 (Optimal Dispatch without Data) and Algorithm 2 (Policy Improvement) -/

/-- Excess order waiting time $\frac{\rho^{d+1}}{1 - \rho}$ in the $M = \infty$ regime. -/
noncomputable def excessDelay (ρ : ℝ) (d : ℕ) : ℝ := ρ ^ (d + 1) / (1 - ρ)

lemma excessDelay_def (ρ : ℝ) (d : ℕ) : excessDelay ρ d = ρ ^ (d + 1) / (1 - ρ) := rfl

@[simp, grind =] lemma excessDelay_apply (ρ : ℝ) (d : ℕ) :
    excessDelay ρ d = ρ ^ (d + 1) / (1 - ρ) := rfl

/-- Closed-form $M = \infty$ expected rider waiting time $d - \frac{\rho - \rho^{d+1}}{1 - \rho}$
for $\rho = 1 / \lambda_0$. -/
noncomputable def constantRateRiderWait (ρ : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) - (ρ - ρ ^ (d + 1)) / (1 - ρ)

lemma constantRateRiderWait_def (ρ : ℝ) (d : ℕ) :
    constantRateRiderWait ρ d = (d : ℝ) - (ρ - ρ ^ (d + 1)) / (1 - ρ) := rfl

@[simp, grind =] lemma constantRateRiderWait_apply (ρ : ℝ) (d : ℕ) :
    constantRateRiderWait ρ d = (d : ℝ) - (ρ - ρ ^ (d + 1)) / (1 - ρ) := rfl

/-- Smallest nonnegative integer threshold $D(\rho) = \min\{n \in \mathbb{N} :
\rho^{n+1}/(1 - \rho) \le T^*\}$ (totalized to `0` if empty). -/
noncomputable def algo1Threshold (Tstar ρ : ℝ) : ℕ :=
  @dite _ (∃ n : ℕ, excessDelay ρ n ≤ Tstar) (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0)

lemma algo1Threshold_def (Tstar ρ : ℝ) :
    algo1Threshold Tstar ρ =
      @dite _ (∃ n : ℕ, excessDelay ρ n ≤ Tstar) (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (fun _ ↦ Classical.propDecidable _) h) (fun _ ↦ 0) := rfl

/-- Maximum feasible utilization $\gamma(n) = \sup\{r \in (0, 1) : r^{n+1}/(1 - r) \le T^*\}$. -/
noncomputable def algo1Gamma (Tstar : ℝ) (n : ℕ) : ℝ :=
  sSup { r : ℝ | r ∈ Set.Ioo 0 1 ∧ excessDelay r n ≤ Tstar }

lemma algo1Gamma_def (Tstar : ℝ) (n : ℕ) :
    algo1Gamma Tstar n = sSup { r : ℝ | r ∈ Set.Ioo 0 1 ∧ excessDelay r n ≤ Tstar } := rfl

/-- Optimal constant-rate dispatch selection `(d, λ₀)` for patience $T^*$ and rider capacity
$\Lambda$: when `1 / (Λ - 1) ≤ T^*` (equivalently `(1 / Λ) / (1 - 1 / Λ) ≤ T^*`), returns
`(0, Λ)`; otherwise `d₁ = algo1Threshold Tstar (1 / Λ)` and `λ₀ = 1 / algo1Gamma Tstar d₁`. -/
noncomputable def optimalDispatch (Tstar Λ : ℝ) : ℕ × ℝ :=
  if 1 / (Λ - 1) ≤ Tstar then (0, Λ)
  else
    let d₁ := algo1Threshold Tstar (1 / Λ)
    (d₁, 1 / algo1Gamma Tstar d₁)

lemma optimalDispatch_def (Tstar Λ : ℝ) :
    optimalDispatch Tstar Λ =
      if 1 / (Λ - 1) ≤ Tstar then (0, Λ)
      else
        let d₁ := algo1Threshold Tstar (1 / Λ)
        (d₁, 1 / algo1Gamma Tstar d₁) := rfl

/-- Variant dispatch selection replacing the branch guard `1 / (Λ - 1) ≤ T^*` by
$\frac{\Lambda}{1 - \Lambda} \le T^*$. -/
noncomputable def algo1LiteralWrong (Tstar Λ : ℝ) : ℕ × ℝ :=
  if Λ / (1 - Λ) ≤ Tstar then (0, Λ)
  else
    let d₁ := algo1Threshold Tstar (1 / Λ)
    (d₁, 1 / algo1Gamma Tstar d₁)

lemma algo1LiteralWrong_def (Tstar Λ : ℝ) :
    algo1LiteralWrong Tstar Λ =
      if Λ / (1 - Λ) ≤ Tstar then (0, Λ)
      else
        let d₁ := algo1Threshold Tstar (1 / Λ)
        (d₁, 1 / algo1Gamma Tstar d₁) := rfl

/-- Normalization tail mass $C = \sum_{q > m} \pi_A(q)/\pi_A(m)$ for threshold reduction from
$M$ to $m < M$: for finite $M \in \mathbb{N}$,
$C = \frac{\rho - \rho^{M - m + 1}}{1 - \rho} + \rho^{M - m} \sum_{i=1}^\infty \prod_{j=1}^i
\frac{1}{\lambda_j}$; for $M = \infty$, $C = \frac{\rho}{1 - \rho}$. -/
noncomputable def policyImproveNormSum (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) : ℝ :=
  let ρ := 1 / lam 0
  match M with
  | ⊤ => ρ / (1 - ρ)
  | (M₀ : ℕ) =>
    (ρ - ρ ^ (M₀ - m + 1)) / (1 - ρ) + ρ ^ (M₀ - m) * stationaryTailSum lam

lemma policyImproveNormSum_def (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) :
    policyImproveNormSum lam M m =
      match M with
      | ⊤ => (1 / lam 0) / (1 - 1 / lam 0)
      | (M₀ : ℕ) =>
        ((1 / lam 0) - (1 / lam 0) ^ (M₀ - m + 1)) / (1 - 1 / lam 0) +
          (1 / lam 0) ^ (M₀ - m) * stationaryTailSum lam := rfl

@[simp, grind =] lemma policyImproveNormSum_top (lam : ℕ → ℝ) (m : ℕ) :
    policyImproveNormSum lam ⊤ m = (1 / lam 0) / (1 - 1 / lam 0) := rfl

@[simp, grind =] lemma policyImproveNormSum_coe (lam : ℕ → ℝ) (M₀ m : ℕ) :
    policyImproveNormSum lam (M₀ : WithTop ℕ) m =
      ((1 / lam 0) - (1 / lam 0) ^ (M₀ - m + 1)) / (1 - 1 / lam 0) +
        (1 / lam 0) ^ (M₀ - m) * stationaryTailSum lam := rfl

/-- Improved dispatch rate vector $\vec{\tau}$ for threshold reduction from $M$ to $m$:
$\tau_0 = \lambda_0$, $\tau_1 = \frac{1}{(1 - 1/\Lambda) C}$, and $\tau_i = \Lambda$ for
$i > 1$. -/
noncomputable def policyImproveTau (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) : ℕ → ℝ
  | 0 => lam 0
  | 1 => 1 / ((1 - 1 / Λ) * policyImproveNormSum lam M m)
  | _ + 2 => Λ

lemma policyImproveTau_def (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) :
    policyImproveTau Λ lam M m = fun i ↦ match i with
      | 0 => lam 0
      | 1 => 1 / ((1 - 1 / Λ) * policyImproveNormSum lam M m)
      | _ + 2 => Λ := by
  funext i; rcases i with _ | _ | k <;> rfl

@[simp, grind =] lemma policyImproveTau_zero (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) :
    policyImproveTau Λ lam M m 0 = lam 0 := rfl

@[simp, grind =] lemma policyImproveTau_one (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (m : ℕ) :
    policyImproveTau Λ lam M m 1 = 1 / ((1 - 1 / Λ) * policyImproveNormSum lam M m) := rfl

@[simp, grind =] lemma policyImproveTau_add_two (Λ : ℝ) (lam : ℕ → ℝ) (M : WithTop ℕ) (m k : ℕ) :
    policyImproveTau Λ lam M m (k + 2) = Λ := rfl

end Papers.arxiv_2109_14156
