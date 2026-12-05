module

/- Source paper attribution (adapted work):
   Adapted from: Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and Guodong Shi,
   "Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems",
   arXiv:2103.12911 (v1), https://arxiv.org/abs/2103.12911.
   Copyright (c) 2021 Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
   Guodong Shi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Positivity

/-!
# Dynamic Multi-Agent Resource Allocation Equilibria

This module formalizes the finite-horizon dynamic multi-agent resource allocation and trading model
(MAS-DALTD) and the equivalence and existence theory for dynamic competitive and social welfare
equilibria from Section 4 of Yijun Chen, Razibul Islam, Elizabeth Ratnam, Ian R. Petersen, and
Guodong Shi, *Social Shaping of Competitive Equilibriums for Resilient Multi-Agent Systems*
(`arXiv:2103.12911v1`), under standard Lean axioms. Boundary counterexamples for Assumption 2 and
the concrete three-agent linear-quadratic benchmark (Section 5, Example 4) live in
`Papers.arxiv_2103_12911.DynamicExamples`.

## Main declarations

In `namespace Papers.arxiv_2103_12911`:
- **Finite-horizon linear state evolution and agent objectives**: `extendHorizonControl`,
  `extendHorizonControl_coe`, `extendHorizonControl_of_ge`, `extendHorizonControl_add`,
  `extendHorizonControl_smul`, `dynamicStateTrajectory`, `dynamicStateTrajectory_zero`,
  `dynamicStateTrajectory_succ_coe`, `eq_dynamicStateTrajectory_iff`,
  `dynamicStateTrajectory_combo`, `dynamicAgentUtility`, `concaveOn_dynamicAgentUtility`,
  `dynamicAgentPayoff`, `dynamicAgentPayoff_eq_utility_add_sum`.
- **Dynamic competitive and social welfare equilibria**: `IsDynamicCompetitiveEquilibrium`,
  `IsDynamicSocialWelfareEquilibrium`, `nonneg_price_of_dynamicCompetitiveEquilibrium`,
  `isDynamicSocialWelfareEquilibrium_of_competitive`,
  `exists_dynamicCompetitiveEquilibrium_of_socialWelfare`,
  `exists_dynamicCompetitiveEquilibrium_iff_socialWelfare`, `isOpen_sublevel_of_convexOn`,
  `exists_dynamicSocialWelfareEquilibrium`, `exists_dynamicCompetitiveEquilibrium`.

## Source correspondence

Coverage of Section 4 (``) in `Resilient_Networks.tex` (`arXiv:2103.12911v1`),
all inside `namespace Papers.arxiv_2103_12911`:
- Agent dynamics and payoffs (`lines 428–442`): `extendHorizonControl`, `dynamicStateTrajectory`,
  `eq_dynamicStateTrajectory_iff`, `dynamicStateTrajectory_combo`, `dynamicAgentUtility`,
  `concaveOn_dynamicAgentUtility`, `dynamicAgentPayoff`, `dynamicAgentPayoff_eq_utility_add_sum`.
- Definition 5 (``, `lines 445–460`): `IsDynamicCompetitiveEquilibrium`,
  `nonneg_price_of_dynamicCompetitiveEquilibrium`.
- Definition 6 (``–``, `lines 463–472`):
  `IsDynamicSocialWelfareEquilibrium`.
- Assumption 2 and Theorem 4 (``, `lines 482–570`):
  `isDynamicSocialWelfareEquilibrium_of_competitive`,
  `exists_dynamicCompetitiveEquilibrium_of_socialWelfare`,
  `exists_dynamicCompetitiveEquilibrium_iff_socialWelfare`, `isOpen_sublevel_of_convexOn`,
  `exists_dynamicSocialWelfareEquilibrium`, `exists_dynamicCompetitiveEquilibrium`.

## Formalization Notes

Two minor boundary-indexing and nonemptiness statement discrepancies in Assumption 2 (`line 482`)
are resolved here and demonstrated with self-contained counterexamples in
`Papers.arxiv_2103_12911.DynamicExamples`:
1. Assumption 2(iv) writes $\sum_{i=1}^n a_i(t) > 0$ for $t = 1, \dots, T - 1$, omitting step
   $t = 0$ even though controls and trades begin at $t = 0$ (`lines 430, 453, 470`). Requiring
   $\sum_{i=1}^n a_i(t) > 0$ for all $t \in \{0, \dots, T - 1\}$ restores Slater's condition at
   $t = 0$.
2. Assumption 2(iii) requires $\{z \in \mathbb{R}^m \mid h_i(z) < b\}$ to be bounded and open for
   $b > 0$ without explicitly stating that it is nonempty (e.g., $h_i(0) = 0$). Because $\emptyset$
   is bounded and open in $\mathbb{R}^m$, shifted costs such as $h_i(z) = \|z\|^2 + 10$ satisfy the
   literal wording while violating Slater's condition; requiring nonemptiness of
   $\{z \mid h_i(z) < b\}$ for all $b > 0$ resolves this
   (`Papers.arxiv_2103_12911.isOpen_sublevel_of_convexOn` also shows openness is automatic from
   convexity on $\mathbb{R}^m$).
Note also that `line 432` and Example 4 (`line 731`) index terminal utilities as $\Phi_i$ per agent
whereas `lines 438, 451, 467, 482` omit the subscript;
`Papers.arxiv_2103_12911.dynamicAgentUtility` uses agent-indexed `Φ : V → (Fin m → ℝ) → ℝ`,
specializing to shared terminal utilities via `fun _ ↦ Φ₀`.
-/

public section

namespace Papers.arxiv_2103_12911

open scoped Matrix

/-! ### Finite-horizon control extension and linear state trajectories -/

section Trajectory

variable {m T : ℕ}

/-- Zero-extension of a finite-horizon control sequence $u_i : \mathrm{Fin}\, T \to \mathbb{R}^m$
to all discrete time steps $t \in \mathbb{N}$. -/
def extendHorizonControl (ui : Fin T → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  if ht : t < T then ui ⟨t, ht⟩ else 0

theorem extendHorizonControl_def (ui : Fin T → Fin m → ℝ) (t : ℕ) :
    extendHorizonControl ui t = if ht : t < T then ui ⟨t, ht⟩ else 0 := by rfl

@[simp, grind =]
lemma extendHorizonControl_coe (ui : Fin T → Fin m → ℝ) (t : Fin T) :
    extendHorizonControl ui t.val = ui t := by simp [extendHorizonControl]

/-- Beyond the finite horizon $T$, `extendHorizonControl` evaluates to $0$. -/
@[simp, grind =]
lemma extendHorizonControl_of_ge (ui : Fin T → Fin m → ℝ) {t : ℕ} (ht : T ≤ t) :
    extendHorizonControl ui t = 0 := by simp [extendHorizonControl, Nat.not_lt.mpr ht]

@[simp, grind =]
lemma extendHorizonControl_zero : extendHorizonControl (0 : Fin T → Fin m → ℝ) = 0 := by
  ext t j; simp [extendHorizonControl]

/-- Additivity of `extendHorizonControl` with respect to finite-horizon control sequences. -/
@[simp, grind =]
lemma extendHorizonControl_add (ui vi : Fin T → Fin m → ℝ) :
    extendHorizonControl (ui + vi) = extendHorizonControl ui + extendHorizonControl vi := by
  ext t j; by_cases ht : t < T <;> simp [extendHorizonControl, ht]

/-- Scalar homogeneity of `extendHorizonControl` with respect to finite-horizon controls. -/
@[simp, grind =]
lemma extendHorizonControl_smul (c : ℝ) (ui : Fin T → Fin m → ℝ) :
    extendHorizonControl (c • ui) = c • extendHorizonControl ui := by
  ext t j; by_cases ht : t < T <;> simp [extendHorizonControl, ht]

/-- Discrete-time linear state trajectory $y_i : \mathbb{N} \to \mathbb{R}^m$ starting at
$y_{0,i} \in \mathbb{R}^m$ under state matrix $A_i \in M_m(\mathbb{R})$, input matrix
$B_i \in M_m(\mathbb{R})$, and finite-horizon control $u_i : \mathrm{Fin}\, T \to \mathbb{R}^m$. -/
def dynamicStateTrajectory (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui : Fin T → Fin m → ℝ) (t : ℕ) : Fin m → ℝ :=
  Matrix.controlTrajectory Ai Bi y0i (extendHorizonControl ui) t

theorem dynamicStateTrajectory_def (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui : Fin T → Fin m → ℝ) (t : ℕ) :
    dynamicStateTrajectory Ai Bi y0i ui t =
      Matrix.controlTrajectory Ai Bi y0i (extendHorizonControl ui) t := by rfl

@[simp, grind =]
lemma dynamicStateTrajectory_zero (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui : Fin T → Fin m → ℝ) :
    dynamicStateTrajectory Ai Bi y0i ui 0 = y0i :=
  Matrix.controlTrajectory_zero Ai Bi y0i (extendHorizonControl ui)

@[simp, grind =]
lemma dynamicStateTrajectory_succ_coe (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui : Fin T → Fin m → ℝ) (t : Fin T) :
    dynamicStateTrajectory Ai Bi y0i ui (t.val + 1) =
      Ai *ᵥ dynamicStateTrajectory Ai Bi y0i ui t.val + Bi *ᵥ ui t := by
  rw [dynamicStateTrajectory_def, Matrix.controlTrajectory_succ, extendHorizonControl_coe,
    ← dynamicStateTrajectory_def]

/-- Equivalence between satisfying the initial condition $y(0) = y_{0,i}$ together with the
discrete-time state recursion $y(t + 1) = A_i y(t) + B_i u_i(t)$ for all $t \in \mathrm{Fin}\, T$
and agreeing with `dynamicStateTrajectory` at every step $t \le T$. -/
theorem eq_dynamicStateTrajectory_iff (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui : Fin T → Fin m → ℝ) (y : ℕ → Fin m → ℝ) :
    (y 0 = y0i ∧ ∀ t : Fin T, y (t.val + 1) = Ai *ᵥ y t.val + Bi *ᵥ ui t) ↔
      ∀ t ≤ T, y t = dynamicStateTrajectory Ai Bi y0i ui t := by
  constructor
  · rintro ⟨hy0, hys⟩ t ht
    induction t with
    | zero => rw [hy0, dynamicStateTrajectory_zero]
    | succ t ih =>
      let tFin : Fin T := ⟨t, Nat.lt_of_succ_le ht⟩
      calc y (t + 1) = Ai *ᵥ y tFin.val + Bi *ᵥ ui tFin := hys tFin
        _ = Ai *ᵥ dynamicStateTrajectory Ai Bi y0i ui tFin.val + Bi *ᵥ ui tFin := by
          rw [ih (Nat.le_of_lt tFin.is_lt)]
        _ = dynamicStateTrajectory Ai Bi y0i ui (t + 1) :=
          (dynamicStateTrajectory_succ_coe Ai Bi y0i ui tFin).symm
  · intro h
    refine ⟨(h 0 (Nat.zero_le T)).trans (dynamicStateTrajectory_zero Ai Bi y0i ui), fun t ↦ ?_⟩
    rw [h (t.val + 1) t.is_lt, h t.val (Nat.le_of_lt t.is_lt), dynamicStateTrajectory_succ_coe]

/-- Affine combination identity for `dynamicStateTrajectory` under fixed initial state $y_{0,i}$:
whenever $\alpha + \beta = 1$, the trajectory generated by $\alpha u_i + \beta v_i$ equals the
affine combination of the trajectories generated by $u_i$ and $v_i$. -/
theorem dynamicStateTrajectory_combo (Ai Bi : Matrix (Fin m) (Fin m) ℝ) (y0i : Fin m → ℝ)
    (ui vi : Fin T → Fin m → ℝ) {α β : ℝ} (hαβ : α + β = 1) (t : ℕ) :
    dynamicStateTrajectory Ai Bi y0i (α • ui + β • vi) t =
      α • dynamicStateTrajectory Ai Bi y0i ui t +
        β • dynamicStateTrajectory Ai Bi y0i vi t := by
  have hy0 : y0i = α • y0i + β • y0i := by rw [← add_smul, hαβ, one_smul]
  calc dynamicStateTrajectory Ai Bi y0i (α • ui + β • vi) t
      = Matrix.controlTrajectory Ai Bi (α • y0i + β • y0i)
          (α • extendHorizonControl ui + β • extendHorizonControl vi) t := by
        rw [dynamicStateTrajectory_def, ← hy0, extendHorizonControl_add,
          extendHorizonControl_smul, extendHorizonControl_smul]
    _ = Matrix.controlTrajectory Ai Bi (α • y0i) (α • extendHorizonControl ui) t +
          Matrix.controlTrajectory Ai Bi (β • y0i) (β • extendHorizonControl vi) t :=
        Matrix.controlTrajectory_add Ai Bi _ _ _ _ t
    _ = α • dynamicStateTrajectory Ai Bi y0i ui t +
          β • dynamicStateTrajectory Ai Bi y0i vi t := by
        rw [Matrix.controlTrajectory_smul, Matrix.controlTrajectory_smul,
          ← dynamicStateTrajectory_def, ← dynamicStateTrajectory_def]

end Trajectory

/-! ### Dynamic agent utilities, payoffs, and equilibrium predicates -/

section Objectives

variable {V : Type*} {m T : ℕ}

/-- Total finite-horizon stage-plus-terminal utility
$\sum_{t=0}^{T-1} f_i(y_i(t), u_i(t)) + \Phi_i(y_i(T))$ of agent $i$ under control sequence
$u_i : \mathrm{Fin}\, T \to \mathbb{R}^m$. -/
def dynamicAgentUtility (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ)
    (i : V) (ui : Fin T → Fin m → ℝ) : ℝ :=
  (∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t)) +
    Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T)

theorem dynamicAgentUtility_def (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ) (i : V) :
    dynamicAgentUtility A B y₀ f Φ i = fun ui ↦
      (∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t)) +
        Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T) := by rfl

@[simp, grind =]
lemma dynamicAgentUtility_apply (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ)
    (i : V) (ui : Fin T → Fin m → ℝ) :
    dynamicAgentUtility A B y₀ f Φ i ui =
      (∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t)) +
        Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T) := by rfl

/-- If the stage utility $f_i$ on $\mathbb{R}^m \times \mathbb{R}^m$ and terminal utility $\Phi_i$
on $\mathbb{R}^m$ are concave, then the induced finite-horizon control objective
`dynamicAgentUtility A B y₀ f Φ i` is concave on all of $(\mathrm{Fin}\, T \to \mathbb{R}^m)$. -/
theorem concaveOn_dynamicAgentUtility {A B : V → Matrix (Fin m) (Fin m) ℝ}
    {y₀ : V → Fin m → ℝ} {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {Φ : V → (Fin m → ℝ) → ℝ} {i : V}
    (hΦi : ConcaveOn ℝ Set.univ (Φ i)) (hfi : ConcaveOn ℝ Set.univ (f i)) :
    ConcaveOn ℝ (Set.univ : Set (Fin T → Fin m → ℝ)) (dynamicAgentUtility A B y₀ f Φ i) := by
  refine ⟨convex_univ, fun u _ v _ α β hα hβ hαβ ↦ ?_⟩
  simp only [dynamicAgentUtility_apply, smul_eq_mul]
  have hsum :
      α * (∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) u t.val, u t)) +
        β * (∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) v t.val, v t)) ≤
        ∑ t : Fin T, f i (dynamicStateTrajectory (A i) (B i) (y₀ i) (α • u + β • v) t.val,
          (α • u + β • v) t) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hpair :
        (dynamicStateTrajectory (A i) (B i) (y₀ i) (α • u + β • v) t.val, (α • u + β • v) t) =
          α • (dynamicStateTrajectory (A i) (B i) (y₀ i) u t.val, u t) +
            β • (dynamicStateTrajectory (A i) (B i) (y₀ i) v t.val, v t) := by
      rw [dynamicStateTrajectory_combo _ _ _ _ _ hαβ]; rfl
    rw [hpair]
    simpa only [smul_eq_mul] using hfi.2 trivial trivial hα hβ hαβ
  have hterm :
      α * Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) u T) +
        β * Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) v T) ≤
        Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) (α • u + β • v) T) := by
    rw [dynamicStateTrajectory_combo _ _ _ _ _ hαβ]
    simpa only [smul_eq_mul] using hΦi.2 trivial trivial hα hβ hαβ
  linarith

/-- Combined finite-horizon payoff
$\sum_{t=0}^{T-1} (f_i(y_i(t), u_i(t)) + \lambda_t e_i(t)) + \Phi_i(y_i(T))$ of agent $i$ under
price trajectory $\lambda$, control sequence $u_i$, and trading sequence $e_i$. -/
def dynamicAgentPayoff (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ)
    (lam : Fin T → ℝ) (i : V) (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ) : ℝ :=
  (∑ t : Fin T, (f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t) + lam t * ei t)) +
    Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T)

theorem dynamicAgentPayoff_def (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ)
    (lam : Fin T → ℝ) (i : V) :
    dynamicAgentPayoff A B y₀ f Φ lam i = fun ui ei ↦
      (∑ t : Fin T,
        (f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t) + lam t * ei t)) +
        Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T) := by rfl

@[simp, grind =]
lemma dynamicAgentPayoff_apply (A B : V → Matrix (Fin m) (Fin m) ℝ) (y₀ : V → Fin m → ℝ)
    (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (Φ : V → (Fin m → ℝ) → ℝ)
    (lam : Fin T → ℝ) (i : V) (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ) :
    dynamicAgentPayoff A B y₀ f Φ lam i ui ei =
      (∑ t : Fin T,
        (f i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui t.val, ui t) + lam t * ei t)) +
        Φ i (dynamicStateTrajectory (A i) (B i) (y₀ i) ui T) := by rfl

/-- Decomposition of `dynamicAgentPayoff` into `dynamicAgentUtility` plus cumulative trading
revenue $\sum_{t=0}^{T-1} \lambda_t e_i(t)$. -/
theorem dynamicAgentPayoff_eq_utility_add_sum (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (lam : Fin T → ℝ) (i : V)
    (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ) :
    dynamicAgentPayoff A B y₀ f Φ lam i ui ei =
      dynamicAgentUtility A B y₀ f Φ i ui + ∑ t : Fin T, lam t * ei t := by
  rw [dynamicAgentPayoff_apply, dynamicAgentUtility_apply, Finset.sum_add_distrib]; ring

end Objectives

section Equilibria

variable {V : Type*} [Fintype V] {m T : ℕ}

/-- Dynamic competitive equilibrium for a finite-horizon multi-agent dynamical system with control
and resource trading: each agent $i$ maximizes `dynamicAgentPayoff` subject to the pointwise
resource constraint $e_i(t) \le a_i(t) - h_i(u_i(t))$, and total trades balance across the network
($\sum_{i \in V} E_i(t) = 0$) at every time step $t \in \mathrm{Fin}\, T$. -/
def IsDynamicCompetitiveEquilibrium (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (lam : Fin T → ℝ) (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) : Prop :=
  (∀ i : V, (∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
    ∀ (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ),
      (∀ t : Fin T, ei t ≤ a i t - h i (ui t)) →
      dynamicAgentPayoff A B y₀ f Φ lam i ui ei ≤
        dynamicAgentPayoff A B y₀ f Φ lam i (U i) (E i)) ∧
    (∀ t : Fin T, ∑ i : V, E i t = 0)

theorem isDynamicCompetitiveEquilibrium_def (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (lam : Fin T → ℝ) (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) :
    IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E =
      ((∀ i : V, (∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
        ∀ (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ),
          (∀ t : Fin T, ei t ≤ a i t - h i (ui t)) →
          dynamicAgentPayoff A B y₀ f Φ lam i ui ei ≤
            dynamicAgentPayoff A B y₀ f Φ lam i (U i) (E i)) ∧
        (∀ t : Fin T, ∑ i : V, E i t = 0)) := by rfl

@[simp, grind =]
lemma isDynamicCompetitiveEquilibrium_iff (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (lam : Fin T → ℝ) (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) :
    IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E ↔
      (∀ i : V, (∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
        ∀ (ui : Fin T → Fin m → ℝ) (ei : Fin T → ℝ),
          (∀ t : Fin T, ei t ≤ a i t - h i (ui t)) →
          dynamicAgentPayoff A B y₀ f Φ lam i ui ei ≤
            dynamicAgentPayoff A B y₀ f Φ lam i (U i) (E i)) ∧
        (∀ t : Fin T, ∑ i : V, E i t = 0) := Iff.rfl

/-- Dynamic social welfare equilibrium for a finite-horizon multi-agent dynamical system with
control and resource trading: $(U, E)$ maximizes aggregate utility $\sum_{i \in V} J_i(U_i)$ over
all control-trading decisions satisfying $E'_i(t) \le a_i(t) - h_i(U'_i(t))$ and
$\sum_{i \in V} E'_i(t) = 0$ at every time step $t \in \mathrm{Fin}\, T$. -/
def IsDynamicSocialWelfareEquilibrium (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) : Prop :=
  (∀ i : V, ∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
    (∀ t : Fin T, ∑ i : V, E i t = 0) ∧
    ∀ (U' : V → Fin T → Fin m → ℝ) (E' : V → Fin T → ℝ),
      (∀ i : V, ∀ t : Fin T, E' i t ≤ a i t - h i (U' i t)) →
      (∀ t : Fin T, ∑ i : V, E' i t = 0) →
      ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) ≤
        ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i)

theorem isDynamicSocialWelfareEquilibrium_def (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) :
    IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E =
      ((∀ i : V, ∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
        (∀ t : Fin T, ∑ i : V, E i t = 0) ∧
        ∀ (U' : V → Fin T → Fin m → ℝ) (E' : V → Fin T → ℝ),
          (∀ i : V, ∀ t : Fin T, E' i t ≤ a i t - h i (U' i t)) →
          (∀ t : Fin T, ∑ i : V, E' i t = 0) →
          ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) ≤
            ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i)) := by rfl

@[simp, grind =]
lemma isDynamicSocialWelfareEquilibrium_iff (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ)
    (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ) :
    IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E ↔
      (∀ i : V, ∀ t : Fin T, E i t ≤ a i t - h i (U i t)) ∧
        (∀ t : Fin T, ∑ i : V, E i t = 0) ∧
        ∀ (U' : V → Fin T → Fin m → ℝ) (E' : V → Fin T → ℝ),
          (∀ i : V, ∀ t : Fin T, E' i t ≤ a i t - h i (U' i t)) →
          (∀ t : Fin T, ∑ i : V, E' i t = 0) →
          ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) ≤
            ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i) := Iff.rfl

/-! ### Welfare theorems and existence of dynamic equilibria -/

/-- Every dynamic competitive equilibrium on a nonempty agent set has non-negative prices
$\lambda_t \ge 0$ at every time step $t \in \mathrm{Fin}\, T$. -/
theorem nonneg_price_of_dynamicCompetitiveEquilibrium [Nonempty V]
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ} {lam : Fin T → ℝ}
    {U : V → Fin T → Fin m → ℝ} {E : V → Fin T → ℝ}
    (hce : IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E) :
    ∀ t : Fin T, 0 ≤ lam t := by
  obtain ⟨i⟩ := ‹Nonempty V›
  intro t
  have hfeas := (hce.1 i).1
  have hfeas' : ∀ s : Fin T, Function.update (E i) t (E i t - 1) s ≤ a i s - h i (U i s) := by
    intro s
    by_cases hst : s = t
    · subst hst; simp only [Function.update_self]; linarith [hfeas s]
    · simp only [Function.update_of_ne hst]; exact hfeas s
  have hineq := (hce.1 i).2 (U i) (Function.update (E i) t (E i t - 1)) hfeas'
  rw [dynamicAgentPayoff_eq_utility_add_sum, dynamicAgentPayoff_eq_utility_add_sum] at hineq
  have hsum : ∑ s : Fin T, lam s * Function.update (E i) t (E i t - 1) s ≤
      ∑ s : Fin T, lam s * E i s := by linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t), Function.update_self] at hsum
  have herase :
      ∑ s ∈ Finset.univ.erase t, lam s * Function.update (E i) t (E i t - 1) s =
        ∑ s ∈ Finset.univ.erase t, lam s * E i s :=
    Finset.sum_congr rfl fun s hs ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [herase] at hsum; linarith

private lemma sum_sum_price_trade_eq_zero {lam : Fin T → ℝ} {E : V → Fin T → ℝ}
    (hbal : ∀ t : Fin T, ∑ i : V, E i t = 0) :
    ∑ i : V, ∑ t : Fin T, lam t * E i t = 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [← Finset.mul_sum, hbal t, mul_zero]

/-- First welfare direction in the dynamic setting: if $(\lambda, U, E)$ is a dynamic competitive
equilibrium, then $(U, E)$ is a dynamic social welfare equilibrium. -/
theorem isDynamicSocialWelfareEquilibrium_of_competitive
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ} {lam : Fin T → ℝ}
    {U : V → Fin T → Fin m → ℝ} {E : V → Fin T → ℝ}
    (hce : IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E) :
    IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E := by
  rcases hce with ⟨hagent, hbal⟩
  refine ⟨fun i t ↦ (hagent i).1 t, hbal, fun U' E' hfeas' hbal' ↦ ?_⟩
  have hsum :
      ∑ i : V, dynamicAgentPayoff A B y₀ f Φ lam i (U' i) (E' i) ≤
        ∑ i : V, dynamicAgentPayoff A B y₀ f Φ lam i (U i) (E i) :=
    Finset.sum_le_sum fun i _ ↦ (hagent i).2 (U' i) (E' i) (hfeas' i)
  simp_rw [dynamicAgentPayoff_eq_utility_add_sum, Finset.sum_add_distrib,
    sum_sum_price_trade_eq_zero hbal', sum_sum_price_trade_eq_zero hbal, add_zero] at hsum
  exact hsum

private def dynamicEpigraphSet (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ) :
    Set (ℝ × (Fin T → ℝ)) :=
  { rs | ∃ U' : V → Fin T → Fin m → ℝ,
    rs.1 < ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) ∧
    ∀ t : Fin T, rs.2 t < ∑ i : V, a i t - ∑ i : V, h i (U' i t) }

private lemma isOpen_dynamicEpigraphSet (A B : V → Matrix (Fin m) (Fin m) ℝ)
    (y₀ : V → Fin m → ℝ) (f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (Φ : V → (Fin m → ℝ) → ℝ) (h : V → (Fin m → ℝ) → ℝ) (a : V → Fin T → ℝ) :
    IsOpen (dynamicEpigraphSet A B y₀ f Φ h a) := by
  have heq : dynamicEpigraphSet A B y₀ f Φ h a =
      ⋃ U' : V → Fin T → Fin m → ℝ,
        ({rs : ℝ × (Fin T → ℝ) |
            rs.1 < ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i)} ∩
          ⋂ t : Fin T,
            {rs : ℝ × (Fin T → ℝ) |
              rs.2 t < ∑ i : V, a i t - ∑ i : V, h i (U' i t)}) := by
    ext rs; simp [dynamicEpigraphSet]
  rw [heq]
  exact isOpen_iUnion fun _ ↦ IsOpen.inter (isOpen_lt continuous_fst continuous_const)
    (isOpen_iInter_of_finite fun t ↦
      isOpen_lt ((continuous_apply t).comp continuous_snd) continuous_const)

private lemma convex_dynamicEpigraphSet {A B : V → Matrix (Fin m) (Fin m) ℝ}
    {y₀ : V → Fin m → ℝ} {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {Φ : V → (Fin m → ℝ) → ℝ} {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i)) :
    Convex ℝ (dynamicEpigraphSet A B y₀ f Φ h a) := by
  rintro x ⟨Ux, hx1, hx2⟩ y ⟨Uy, hy1, hy2⟩ α β hα hβ hαβ
  refine ⟨α • Ux + β • Uy, ?_, fun t ↦ ?_⟩
  · have hstrict : α * x.1 + β * y.1 <
        α * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (Ux i)) +
          β * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (Uy i)) := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · obtain rfl : β = 1 := by linarith
        simpa using hy1
      · nlinarith
    have hconc :
        α * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (Ux i)) +
          β * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (Uy i)) ≤
          ∑ i : V, dynamicAgentUtility A B y₀ f Φ i ((α • Ux + β • Uy) i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
          (concaveOn_dynamicAgentUtility (T := T) (hΦ i) (hf i)).2 trivial trivial hα hβ hαβ
    exact lt_of_lt_of_le (by simpa only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] using hstrict)
      hconc
  · have hstrict : α * x.2 t + β * y.2 t <
        α * (∑ i : V, a i t - ∑ i : V, h i (Ux i t)) +
          β * (∑ i : V, a i t - ∑ i : V, h i (Uy i t)) := by
      rcases eq_or_lt_of_le hα with rfl | hα'
      · obtain rfl : β = 1 := by linarith
        simpa using hy2 t
      · nlinarith [hx2 t, hy2 t]
    have hconv : ∑ i : V, h i ((α • Ux + β • Uy) i t) ≤
        α * ∑ i : V, h i (Ux i t) + β * ∑ i : V, h i (Uy i t) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        simpa only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] using
          (hh_conv i).2 trivial trivial hα hβ hαβ
    have ha_combo : α * ∑ i : V, a i t + β * ∑ i : V, a i t = ∑ i : V, a i t := by
      rw [← add_mul, hαβ, one_mul]
    change α * x.2 t + β * y.2 t < _
    linarith

private lemma dual_prod_decomp (L : StrongDual ℝ (ℝ × (Fin T → ℝ))) (r : ℝ) (s : Fin T → ℝ) :
    L (r, s) = L (1, 0) * r + ∑ t : Fin T, L (0, Pi.single t 1) * s t := by
  let L2 : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ L (0, x)
      map_add' := fun x y ↦ by rw [← map_add]; congr 1; ext <;> simp
      map_smul' := fun c x ↦ by rw [← map_smul]; congr 1; ext <;> simp }
  have hs : s = ∑ t : Fin T, s t • Pi.single t (1 : ℝ) := by ext t'; simp [Pi.single_apply]
  have hrs : (r, s) = r • ((1 : ℝ), (0 : Fin T → ℝ)) + (0, s) := by ext <;> simp
  rw [hrs, map_add, map_smul, smul_eq_mul, mul_comm r]
  congr 1
  change L2 s = _
  conv_lhs => rw [hs, map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [L2.map_smul, smul_eq_mul, mul_comm]; rfl

private lemma exists_saddle_price_of_socialWelfare {T' : ℕ}
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin (T' + 1) → ℝ}
    {U : V → Fin (T' + 1) → Fin m → ℝ} {E : V → Fin (T' + 1) → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_sublevel : ∀ i, ∀ b : ℝ, 0 < b → {z : Fin m → ℝ | h i z < b}.Nonempty)
    (ha : ∀ t : Fin (T' + 1), 0 < ∑ i : V, a i t)
    (hswe : IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E) :
    ∃ lam : Fin (T' + 1) → ℝ, (∀ t, 0 ≤ lam t) ∧
      ∀ U' : V → Fin (T' + 1) → Fin m → ℝ,
        ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) +
          ∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U' i t))) ≤
          ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i) := by
  classical
  have hV : Nonempty V := by
    by_contra! hE
    exact (lt_irrefl (0 : ℝ)) (by simpa using ha ⟨0, Nat.succ_pos T'⟩)
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let pStar : ℝ := ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i)
  let W := dynamicEpigraphSet A B y₀ f Φ h a
  have hnotMem : (pStar, (0 : Fin (T' + 1) → ℝ)) ∉ W := by
    rintro ⟨U', hU'1, hU'2⟩
    let E' : V → Fin (T' + 1) → ℝ := fun i t ↦
      a i t - h i (U' i t) - (∑ j : V, (a j t - h j (U' j t))) / (Fintype.card V : ℝ)
    have hfeas' : ∀ i t, E' i t ≤ a i t - h i (U' i t) := fun i t ↦ by
      have hpos : 0 < (∑ j : V, (a j t - h j (U' j t))) / (Fintype.card V : ℝ) :=
        div_pos (by rw [Finset.sum_sub_distrib]; exact hU'2 t) hcard
      linarith
    have hbal' : ∀ t, ∑ i : V, E' i t = 0 := fun t ↦ by
      simp only [E', Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard.ne', sub_self]
    exact (hswe.2.2 U' E' hfeas' hbal').not_gt hU'1
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point
    (convex_dynamicEpigraphSet hΦ hf hh_conv)
    (isOpen_dynamicEpigraphSet A B y₀ f Φ h a) hnotMem
  let γ : ℝ := L (1, 0)
  let μ : Fin (T' + 1) → ℝ := fun t ↦ L (0, Pi.single t 1)
  have hLp : L (pStar, 0) = γ * pStar := by rw [dual_prod_decomp]; simp [γ]
  let bt : Fin (T' + 1) → ℝ := fun t ↦ (∑ j : V, a j t) / (Fintype.card V : ℝ)
  have hbt_pos : ∀ t, 0 < bt t := fun t ↦ div_pos (ha t) hcard
  let Uhat : V → Fin (T' + 1) → Fin m → ℝ := fun i t ↦ (hh_sublevel i (bt t) (hbt_pos t)).some
  let δ : Fin (T' + 1) → ℝ := fun t ↦ ∑ j : V, a j t - ∑ i : V, h i (Uhat i t)
  have hδ_pos : ∀ t, 0 < δ t := fun t ↦ by
    have hsum_lt : ∑ i : V, h i (Uhat i t) < ∑ _i : V, bt t :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        (hh_sublevel i (bt t) (hbt_pos t)).some_mem
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bt,
      mul_div_cancel₀ _ hcard.ne'] at hsum_lt
    exact sub_pos.mpr hsum_lt
  let rhat : ℝ := ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (Uhat i)
  have hγ_nonneg : 0 ≤ γ := by
    by_contra! hγ_neg
    let r0 : ℝ := min (rhat - 1) (pStar - 1)
    have hsep := hL (r0, 0) ⟨Uhat, lt_of_le_of_lt (min_le_left _ _) (by linarith), hδ_pos⟩
    rw [dual_prod_decomp, hLp] at hsep
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hsep
    have hr0_lt : r0 < pStar := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    nlinarith
  have hμ_nonneg : ∀ t, 0 ≤ μ t := fun t0 ↦ by
    by_contra! hμ_neg
    let M : ℝ := (max 0 (γ * (pStar - (rhat - 1))) + 1) / (-μ t0)
    have hw : (rhat - 1, Pi.single t0 (-M)) ∈ W := by
      refine ⟨Uhat, by linarith, fun t ↦ ?_⟩
      by_cases htt0 : t = t0
      · subst htt0; simp only [Pi.single_eq_same]
        have : 0 < M := div_pos (by positivity) (neg_pos.mpr hμ_neg)
        linarith [hδ_pos t]
      · simp only [Pi.single_eq_of_ne htt0]; exact hδ_pos t
    have hsep := hL _ hw
    rw [dual_prod_decomp, hLp] at hsep
    simp only [Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hsep
    have hcancel : μ t0 * (-M) = max 0 (γ * (pStar - (rhat - 1))) + 1 := by
      calc μ t0 * (-M) = (-μ t0) * M := by ring
        _ = max 0 (γ * (pStar - (rhat - 1))) + 1 := mul_div_cancel₀ _ (neg_pos.mpr hμ_neg).ne'
    linarith [le_max_right 0 (γ * (pStar - (rhat - 1)))]
  have hγ_pos : 0 < γ := by
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · exfalso
      have hsep := hL (rhat - 1, fun t ↦ δ t / 2)
        ⟨Uhat, by linarith, fun t ↦ half_lt_self (hδ_pos t)⟩
      rw [dual_prod_decomp, hLp] at hsep
      change γ * (rhat - 1) + ∑ t : Fin (T' + 1), μ t * (δ t / 2) < γ * pStar at hsep
      rw [← hγ0] at hsep
      have hsum_nonneg : 0 ≤ ∑ t : Fin (T' + 1), μ t * (δ t / 2) :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (hμ_nonneg t) (half_pos (hδ_pos t)).le
      linarith
    · exact hγ_pos
  let lam : Fin (T' + 1) → ℝ := fun t ↦ μ t / γ
  have hlam_nonneg : ∀ t, 0 ≤ lam t := fun t ↦ div_nonneg (hμ_nonneg t) hγ_pos.le
  refine ⟨lam, hlam_nonneg, fun U' ↦ ?_⟩
  by_contra! hgt
  let Δ : ℝ := ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) +
    ∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U' i t))) - pStar
  let S : ℝ := 1 + ∑ t : Fin (T' + 1), lam t
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ t : Fin (T' + 1), lam t := Finset.sum_nonneg fun t _ ↦ hlam_nonneg t
    linarith
  let ε : ℝ := Δ / (2 * S)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  have hsep := hL (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) - ε,
      fun t ↦ ∑ i : V, (a i t - h i (U' i t)) - ε)
    ⟨U', by linarith, fun t ↦ by dsimp only; rw [Finset.sum_sub_distrib]; linarith⟩
  rw [dual_prod_decomp, hLp] at hsep
  change γ * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) - ε) +
    ∑ t : Fin (T' + 1), μ t * (∑ i : V, (a i t - h i (U' i t)) - ε) < γ * pStar at hsep
  have hμ_eq : ∀ t, μ t = γ * lam t := fun t ↦ (mul_div_cancel₀ (μ t) hγ_pos.ne').symm
  have hlhs : γ * (∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) - ε) +
      ∑ t : Fin (T' + 1), μ t * (∑ i : V, (a i t - h i (U' i t)) - ε) =
      γ * (pStar + Δ - ε * S) := by
    have hsum_γ : ∑ t : Fin (T' + 1), μ t * (∑ i : V, (a i t - h i (U' i t)) - ε) =
        γ * (∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U' i t))) -
          ε * ∑ t : Fin (T' + 1), lam t) := by
      rw [Finset.mul_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hμ_eq t]; ring
    rw [hsum_γ]
    dsimp [Δ, S]
    ring
  rw [hlhs] at hsep
  have hlt : pStar + Δ - ε * S < pStar := (mul_lt_mul_iff_right₀ hγ_pos).mp hsep
  have hεS : ε * S = Δ / 2 := by dsimp [ε]; field_simp [hS_pos.ne']
  have hΔ_pos : 0 < Δ := sub_pos.mpr hgt
  linarith

/-- Second welfare direction in the dynamic setting: under concave stage and terminal utilities,
convex resource costs with nonempty positive strict sublevel sets, and strictly positive aggregate
supply $\sum_{i \in V} a_i(t) > 0$ at every time step $t \in \mathrm{Fin}\, T$, any dynamic social
welfare equilibrium $(U, E)$ admits a supporting price trajectory $\lambda \in \mathbb{R}^T$ making
$(\lambda, U, E)$ a dynamic competitive equilibrium. -/
theorem exists_dynamicCompetitiveEquilibrium_of_socialWelfare
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ}
    {U : V → Fin T → Fin m → ℝ} {E : V → Fin T → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_sublevel : ∀ i, ∀ b : ℝ, 0 < b → {z : Fin m → ℝ | h i z < b}.Nonempty)
    (ha : ∀ t : Fin T, 0 < ∑ i : V, a i t)
    (hswe : IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E) :
    ∃ lam : Fin T → ℝ, IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E := by
  cases T with
  | zero =>
    refine ⟨Fin.elim0, ⟨fun i ↦ ⟨fun t ↦ Fin.elim0 t, fun ui ei _ ↦ ?_⟩, fun t ↦ Fin.elim0 t⟩⟩
    simp [dynamicAgentPayoff_apply]
  | succ T' =>
    classical
    obtain ⟨lam, hlam_nonneg, hSaddle⟩ :=
      exists_saddle_price_of_socialWelfare hΦ hf hh_conv hh_sublevel ha hswe
    have hCS : ∀ i : V,
        ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t)) =
          ∑ t : Fin (T' + 1), lam t * E i t := by
      have hsum_le :
          ∑ i : V, ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t) - E i t) ≤ 0 := by
        have hU := hSaddle U
        have hbal0 := sum_sum_price_trade_eq_zero (lam := lam) hswe.2.1
        have hcomm : ∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U i t))) =
            ∑ i : V, ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t)) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        have hsub : ∑ i : V, ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t) - E i t) =
            (∑ i : V, ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t))) -
              ∑ i : V, ∑ t : Fin (T' + 1), lam t * E i t := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ mul_sub _ _ _
        linarith
      have hterm_nonneg : ∀ i ∈ (Finset.univ : Finset V),
          0 ≤ ∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t) - E i t) :=
        fun i _ ↦ Finset.sum_nonneg fun t _ ↦
          mul_nonneg (hlam_nonneg t) (sub_nonneg.mpr (hswe.1 i t))
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp
        (le_antisymm hsum_le (Finset.sum_nonneg hterm_nonneg))
      intro i
      have hi := hall_zero i (Finset.mem_univ i)
      have hi' : (∑ t : Fin (T' + 1), lam t * (a i t - h i (U i t))) -
          ∑ t : Fin (T' + 1), lam t * E i t = 0 := by
        rw [← Finset.sum_sub_distrib, ← hi]
        exact Finset.sum_congr rfl fun t _ ↦ (mul_sub _ _ _).symm
      exact sub_eq_zero.mp hi'
    refine ⟨lam, ⟨fun k ↦ ⟨hswe.1 k, fun uk ek hek ↦ ?_⟩, hswe.2.1⟩⟩
    let U' : V → Fin (T' + 1) → Fin m → ℝ := Function.update U k uk
    have hU' := hSaddle U'
    have hcomm : ∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U' i t))) =
        ∑ i : V, ∑ t : Fin (T' + 1), lam t * (a i t - h i (U' i t)) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    have hpStar_eq : ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U i) =
        ∑ i : V, (dynamicAgentUtility A B y₀ f Φ i (U i) +
          ∑ t : Fin (T' + 1), lam t * E i t) := by
      rw [Finset.sum_add_distrib, sum_sum_price_trade_eq_zero hswe.2.1, add_zero]
    rw [show ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (U' i) +
          ∑ t : Fin (T' + 1), lam t * (∑ i : V, (a i t - h i (U' i t))) =
        ∑ i : V, (dynamicAgentUtility A B y₀ f Φ i (U' i) +
          ∑ t : Fin (T' + 1), lam t * (a i t - h i (U' i t))) by
        rw [hcomm, Finset.sum_add_distrib],
      hpStar_eq,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hU'
    have herase :
        ∑ i ∈ Finset.univ.erase k,
            (dynamicAgentUtility A B y₀ f Φ i (U' i) +
              ∑ t : Fin (T' + 1), lam t * (a i t - h i (U' i t))) =
          ∑ i ∈ Finset.univ.erase k,
            (dynamicAgentUtility A B y₀ f Φ i (U i) +
              ∑ t : Fin (T' + 1), lam t * E i t) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp only [U', Function.update_of_ne (Finset.ne_of_mem_erase hi), hCS i]
    rw [herase] at hU'
    simp only [U', Function.update_self] at hU'
    have hek_le : ∑ t : Fin (T' + 1), lam t * ek t ≤
        ∑ t : Fin (T' + 1), lam t * (a k t - h k (uk t)) :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hek t) (hlam_nonneg t)
    rw [dynamicAgentPayoff_eq_utility_add_sum, dynamicAgentPayoff_eq_utility_add_sum]
    linarith

/-- Equivalence between dynamic social welfare equilibria and competitive equilibrium allocations
under concave stage and terminal utilities, convex resource costs with nonempty positive strict
sublevel sets, and strictly positive aggregate supply at every time step. -/
theorem exists_dynamicCompetitiveEquilibrium_iff_socialWelfare
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ}
    {U : V → Fin T → Fin m → ℝ} {E : V → Fin T → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_sublevel : ∀ i, ∀ b : ℝ, 0 < b → {z : Fin m → ℝ | h i z < b}.Nonempty)
    (ha : ∀ t : Fin T, 0 < ∑ i : V, a i t) :
    (∃ lam : Fin T → ℝ, IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E) ↔
      IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E :=
  ⟨fun ⟨_, hce⟩ ↦ isDynamicSocialWelfareEquilibrium_of_competitive hce,
    exists_dynamicCompetitiveEquilibrium_of_socialWelfare hΦ hf hh_conv hh_sublevel ha⟩

/-- Every convex function $h_i : \mathbb{R}^m \to \mathbb{R}$ on all of $\mathbb{R}^m$ is
continuous, so every strict sublevel set $\{z \in \mathbb{R}^m \mid h_i(z) < b\}$ is open. -/
theorem isOpen_sublevel_of_convexOn {hi : (Fin m → ℝ) → ℝ}
    (hconv : ConvexOn ℝ Set.univ hi) (b : ℝ) :
    IsOpen {z : Fin m → ℝ | hi z < b} :=
  isOpen_lt hconv.locallyLipschitz.continuous continuous_const

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ} (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Existence of a dynamic social welfare equilibrium under concave stage and terminal utilities,
non-negative convex resource costs with nonempty bounded positive strict sublevel sets, and strictly
positive aggregate supply at every time step on a nonempty finite agent set. -/
theorem exists_dynamicSocialWelfareEquilibrium [Nonempty V]
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_nonneg : ∀ i z, 0 ≤ h i z) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_sublevel : ∀ i, ∀ b : ℝ, 0 < b → {z : Fin m → ℝ | h i z < b}.Nonempty)
    (hh_bdd : ∀ i, ∀ b : ℝ, 0 < b → Bornology.IsBounded {z : Fin m → ℝ | h i z < b})
    (ha : ∀ t : Fin T, 0 < ∑ i : V, a i t) :
    ∃ (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ),
      IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E := by
  classical
  let Feas : Set ((V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ)) :=
    { p | (∀ i t, p.2 i t ≤ a i t - h i (p.1 i t)) ∧ (∀ t, ∑ i : V, p.2 i t = 0) }
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hFeas_nonempty : Feas.Nonempty := by
    let bt : Fin T → ℝ := fun t ↦ (∑ j : V, a j t) / (Fintype.card V : ℝ)
    have hbt_pos : ∀ t, 0 < bt t := fun t ↦ div_pos (ha t) hcard
    let U0 : V → Fin T → Fin m → ℝ := fun i t ↦ (hh_sublevel i (bt t) (hbt_pos t)).some
    let E0 : V → Fin T → ℝ := fun i t ↦
      a i t - h i (U0 i t) - (∑ j : V, (a j t - h j (U0 j t))) / (Fintype.card V : ℝ)
    refine ⟨(U0, E0), ⟨fun i t ↦ ?_, fun t ↦ ?_⟩⟩
    · have hsum_lt : ∑ j : V, h j (U0 j t) < ∑ _j : V, bt t :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
          (hh_sublevel j (bt t) (hbt_pos t)).some_mem
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, bt,
        mul_div_cancel₀ _ hcard.ne'] at hsum_lt
      have hpos : 0 < (∑ j : V, (a j t - h j (U0 j t))) / (Fintype.card V : ℝ) :=
        div_pos (by rw [Finset.sum_sub_distrib]; exact sub_pos.mpr hsum_lt) hcard
      dsimp [E0]; linarith
    · simp only [E0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_div_cancel₀ _ hcard.ne', sub_self]
  have hFeas_closed : IsClosed Feas := by
    have heq : Feas =
        (⋂ i : V, ⋂ t : Fin T,
          {p : (V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ) | p.2 i t + h i (p.1 i t) ≤ a i t}) ∩
          (⋂ t : Fin T,
            {p : (V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ) | ∑ i : V, p.2 i t = 0}) := by
      ext p
      simp only [Feas, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact and_congr_left' (forall₂_congr fun i t ↦ ⟨fun hp ↦ by linarith, fun hp ↦ by linarith⟩)
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun t ↦ ?_)
      (isClosed_iInter fun t ↦ ?_)
    · have hc1 : Continuous (fun p : (V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ) ↦ p.2 i t) :=
        (continuous_apply t).comp ((continuous_apply i).comp continuous_snd)
      have hc2 : Continuous (fun p : (V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ) ↦ h i (p.1 i t)) :=
        (hh_conv i).locallyLipschitz.continuous.comp
          ((continuous_apply t).comp ((continuous_apply i).comp continuous_fst))
      exact isClosed_le (Continuous.add hc1 hc2) continuous_const
    · exact isClosed_eq
        (continuous_sum_finset Finset.univ fun i _ ↦
          (continuous_apply t).comp ((continuous_apply i).comp continuous_snd))
        continuous_const
  let Ct : Fin T → ℝ := fun t ↦ ∑ j : V, a j t + 1
  have hCt_pos : ∀ t, 0 < Ct t := fun t ↦ by have := ha t; dsimp [Ct]; linarith
  let K : Set ((V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ)) :=
    (Set.univ.pi fun i ↦ Set.univ.pi fun t ↦ closure {z : Fin m → ℝ | h i z < Ct t}).prod
      (Set.univ.pi fun i ↦ Set.univ.pi fun t ↦ Set.Icc (a i t - ∑ j : V, a j t) (a i t))
  have hK_compact : IsCompact K :=
    IsCompact.prod
      (isCompact_univ_pi fun i ↦ isCompact_univ_pi fun t ↦
        Metric.isCompact_of_isClosed_isBounded isClosed_closure
          (hh_bdd i (Ct t) (hCt_pos t)).closure)
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hFeas_sub : Feas ⊆ K := by
    rintro ⟨U', E'⟩ ⟨hU'E', hbal'⟩
    refine ⟨fun i _ t _ ↦ subset_closure ?_, fun i _ t _ ↦ ⟨?_, ?_⟩⟩
    · have hsum_le : ∑ j : V, h j (U' j t) ≤ ∑ j : V, a j t := by
        have h1 : ∑ j : V, (E' j t + h j (U' j t)) ≤ ∑ j : V, a j t :=
          Finset.sum_le_sum fun j _ ↦ by linarith [hU'E' j t]
        rw [Finset.sum_add_distrib, hbal' t, zero_add] at h1; exact h1
      have hi_le : h i (U' i t) ≤ ∑ j : V, h j (U' j t) :=
        Finset.single_le_sum (fun j _ ↦ hh_nonneg j (U' j t)) (Finset.mem_univ i)
      change h i (U' i t) < ∑ j : V, a j t + 1; linarith
    · have herase_le :
          ∑ j ∈ Finset.univ.erase i, E' j t ≤ ∑ j ∈ Finset.univ.erase i, a j t :=
        Finset.sum_le_sum fun j _ ↦ by linarith [hU'E' j t, hh_nonneg j (U' j t)]
      have hsumE := Finset.add_sum_erase Finset.univ (fun j ↦ E' j t) (Finset.mem_univ i)
      have hsumA := Finset.add_sum_erase Finset.univ (fun j ↦ a j t) (Finset.mem_univ i)
      rw [hbal' t] at hsumE; linarith
    · linarith [hU'E' i t, hh_nonneg i (U' i t)]
  have hFeas_compact : IsCompact Feas := hK_compact.of_isClosed_subset hFeas_closed hFeas_sub
  have hobj_cont : Continuous (fun p : (V → Fin T → Fin m → ℝ) × (V → Fin T → ℝ) ↦
      ∑ i : V, dynamicAgentUtility A B y₀ f Φ i (p.1 i)) :=
    continuous_sum_finset Finset.univ fun i _ ↦
      (concaveOn_dynamicAgentUtility (T := T) (hΦ i) (hf i)).locallyLipschitz.continuous.comp
        ((continuous_apply i).comp continuous_fst)
  obtain ⟨⟨Ustar, Estar⟩, ⟨hfeas_star, hbal_star⟩, hmax_star⟩ :=
    hFeas_compact.exists_isMaxOn hFeas_nonempty hobj_cont.continuousOn
  exact ⟨Ustar, Estar, hfeas_star, hbal_star, fun U' E' hfeas' hbal' ↦
    isMaxOn_iff.mp hmax_star (U', E') ⟨hfeas', hbal'⟩⟩

/-- Simultaneous existence and coincidence of dynamic competitive and social welfare equilibria
under concave stage and terminal utilities, non-negative convex resource costs with nonempty bounded
positive strict sublevel sets, and strictly positive aggregate supply at every time step on a
nonempty finite agent set. -/
theorem exists_dynamicCompetitiveEquilibrium [Nonempty V]
    {A B : V → Matrix (Fin m) (Fin m) ℝ} {y₀ : V → Fin m → ℝ}
    {f : V → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {Φ : V → (Fin m → ℝ) → ℝ}
    {h : V → (Fin m → ℝ) → ℝ} {a : V → Fin T → ℝ}
    (hΦ : ∀ i, ConcaveOn ℝ Set.univ (Φ i)) (hf : ∀ i, ConcaveOn ℝ Set.univ (f i))
    (hh_nonneg : ∀ i z, 0 ≤ h i z) (hh_conv : ∀ i, ConvexOn ℝ Set.univ (h i))
    (hh_sublevel : ∀ i, ∀ b : ℝ, 0 < b → {z : Fin m → ℝ | h i z < b}.Nonempty)
    (hh_bdd : ∀ i, ∀ b : ℝ, 0 < b → Bornology.IsBounded {z : Fin m → ℝ | h i z < b})
    (ha : ∀ t : Fin T, 0 < ∑ i : V, a i t) :
    ∃ (lam : Fin T → ℝ) (U : V → Fin T → Fin m → ℝ) (E : V → Fin T → ℝ),
      IsDynamicCompetitiveEquilibrium A B y₀ f Φ h a lam U E ∧
      IsDynamicSocialWelfareEquilibrium A B y₀ f Φ h a U E := by
  obtain ⟨U, E, hswe⟩ :=
    exists_dynamicSocialWelfareEquilibrium hΦ hf hh_nonneg hh_conv hh_sublevel hh_bdd ha
  obtain ⟨lam, hce⟩ :=
    exists_dynamicCompetitiveEquilibrium_of_socialWelfare hΦ hf hh_conv hh_sublevel ha hswe
  exact ⟨lam, U, E, hce, hswe⟩

end Equilibria

end Papers.arxiv_2103_12911
