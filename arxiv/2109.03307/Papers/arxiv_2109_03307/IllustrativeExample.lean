module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.RelativeSafety

/-!
# Illustrative Reach-Avoid Example and Intended-Domain Non-Vacuity

This module formalizes Section XI (`\label{Sec.Example}`) of Rafal Wisniewski and Manuela L.
Bujorianu, *Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms,
together with a joint non-vacuity theorem instantiating the main results of the paper on the
5-state, 2-action reach-avoid Markov decision process with explicit rational parameters.

## Main declarations

* `Papers.arxiv_2109_03307.ExampleState`, `Papers.arxiv_2109_03307.ExampleAction`,
  `Papers.arxiv_2109_03307.exampleForbidden`, `Papers.arxiv_2109_03307.exampleTarget`,
  `Papers.arxiv_2109_03307.exampleTaboo`, `Papers.arxiv_2109_03307.exampleKernel`,
  `Papers.arxiv_2109_03307.exampleTabooMatrix_apply`,
  `Papers.arxiv_2109_03307.exampleTabooMatrix_pow_three_eq_zero`,
  `Papers.arxiv_2109_03307.example_isTransientOn`,
  `Papers.arxiv_2109_03307.exampleGreenOp_eq_one_add_q_add_sq`,
  `Papers.arxiv_2109_03307.exampleGreenOp_apply`
* `Papers.arxiv_2109_03307.example_isRelativelySafe_two_iff`,
  `Papers.arxiv_2109_03307.example_isRelativelySafe_two_iff_linear`,
  `Papers.arxiv_2109_03307.discrepancy_example_relSafety_sign_typo`,
  `Papers.arxiv_2109_03307.example_isRelativelySafe_two_of_u1`,
  `Papers.arxiv_2109_03307.example_safetyFun_apply`,
  `Papers.arxiv_2109_03307.example_mem_safePolicies_two_thirds_of_u1`
* `Papers.arxiv_2109_03307.exampleReward`, `Papers.arxiv_2109_03307.example_bellman_iterates`,
  `Papers.arxiv_2109_03307.example_reachAvoidCost_apply`,
  `Papers.arxiv_2109_03307.example_optimal_reachAvoidCost`,
  `Papers.arxiv_2109_03307.example_joint_nonvacuity`

## Source correspondence

* `\label{Sec.Example}` (lines 1025–1038) — `ExampleState`, `ExampleAction`, `exampleForbidden`,
  `exampleTarget`, `exampleTaboo`, `exampleKernel`, `exampleTabooMatrix_apply`,
  `exampleTabooMatrix_pow_three_eq_zero`, `example_isTransientOn`.
* `\label{Sec.Example}` (lines 1039–1064) — `example_isRelativelySafe_two_iff`,
  `example_isRelativelySafe_two_iff_linear`, `example_isRelativelySafe_two_of_u1`,
  `exampleGreenOp_apply`, `example_safetyFun_apply`, `example_mem_safePolicies_two_thirds_of_u1`.
* `\label{Sec.Example}` (lines 1066–1088) — `exampleReward`, `example_reachAvoidCost_apply`,
  `example_optimal_reachAvoidCost`, `example_bellman_iterates`.

## Formalization notes

* In Section XI of `arXiv:2109.03307v1` (line 1049), substituting `\pi_{a u_2} = 1 - \pi_{a u_1}`
  and `p_{ad}(u) = 1 - p_{ae}(u)` into the `q = 2` inequality on line 1045 yields
  `(p_{ae}(u_1) - p_{ae}(u_2)) \pi_{a u_1} \ge 1/3 - p_{ae}(u_2)`
  (`example_isRelativelySafe_two_iff_linear`) rather than the printed
  `(p_{ae}(u_1) + p_{ae}(u_2)) \pi_{a u_1} \ge p_{ae}(u_2) + 1/3`
  (`discrepancy_example_relSafety_sign_typo`). At `\pi_{a u_1} = 1`, `2`-relative safety still
  holds whenever `p_{ae}(u_1) \ge 1/3` (`example_isRelativelySafe_two_of_u1`).
* Minor display typo in line 1086: in `V^3 = \min_\pi [1, 3 + 3 p_{bc}(\pi), 1]^T =
  [1, 3 + 3 p_{bc}(u_2), 4]^T`, the third entry before the equality is `3 + V^2(a) = 4` rather
  than `1`, matching the stated right-hand side (`example_bellman_iterates`).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Section XI.1: 5-State Reach-Avoid MDP, Taboo Matrix, and Green Operator -/

/-- Five-state space `{a, b, c, d, e}` of the Section XI reach-avoid MDP
(`\label{Sec.Example}`). -/
inductive ExampleState | a | b | c | d | e
  deriving DecidableEq
/-- `Fintype` instance for `ExampleState`. -/
instance instFintypeExampleState : Fintype ExampleState :=
  ⟨{.a, .b, .c, .d, .e}, fun x ↦ by cases x <;> simp⟩
/-- Discrete measurable space on `ExampleState`. -/
instance instMeasurableSpaceExampleState : MeasurableSpace ExampleState := ⊤
/-- `DiscreteMeasurableSpace` instance for `ExampleState`. -/
instance instDiscreteMeasurableSpaceExampleState :
    DiscreteMeasurableSpace ExampleState := ⟨fun _ ↦ trivial⟩

/-- Two-action control space `{u_1, u_2}` of the Section XI MDP (`\label{Sec.Example}`). -/
inductive ExampleAction | u1 | u2
  deriving DecidableEq
/-- `Fintype` instance for `ExampleAction`. -/
instance instFintypeExampleAction : Fintype ExampleAction :=
  ⟨{.u1, .u2}, fun u ↦ by cases u <;> simp⟩
/-- Discrete measurable space on `ExampleAction`. -/
instance instMeasurableSpaceExampleAction : MeasurableSpace ExampleAction := ⊤
/-- `DiscreteMeasurableSpace` instance for `ExampleAction`. -/
instance instDiscreteMeasurableSpaceExampleAction :
    DiscreteMeasurableSpace ExampleAction := ⟨fun _ ↦ trivial⟩
/-- `Nonempty` instance for `ExampleAction`. -/
instance instNonemptyExampleAction : Nonempty ExampleAction := ⟨.u1⟩

/-- Forbidden state singleton `U_forb = {d}` (`\label{Sec.Example}`). -/
def exampleForbidden : Set ExampleState := {.d}
/-- Unfolding identity for `exampleForbidden`. -/
theorem exampleForbidden_def : exampleForbidden = ({.d} : Set ExampleState) := by rfl
/-- Membership characterization for `exampleForbidden`. -/
@[simp, grind =] theorem mem_exampleForbidden_iff (x : ExampleState) :
    x ∈ exampleForbidden ↔ x = .d := by rfl
/-- Decidable membership predicate for `exampleForbidden`. -/
local instance instDecidableMemExampleForbidden : DecidablePred (· ∈ exampleForbidden) :=
  fun x ↦ decidable_of_iff (x = .d) (mem_exampleForbidden_iff x).symm

/-- Goal state singleton `E = {e}` (`\label{Sec.Example}`). -/
def exampleTarget : Set ExampleState := {.e}
/-- Unfolding identity for `exampleTarget`. -/
theorem exampleTarget_def : exampleTarget = ({.e} : Set ExampleState) := by rfl
/-- Membership characterization for `exampleTarget`. -/
@[simp, grind =] theorem mem_exampleTarget_iff (x : ExampleState) :
    x ∈ exampleTarget ↔ x = .e := by rfl
/-- Decidable membership predicate for `exampleTarget`. -/
local instance instDecidableMemExampleTarget : DecidablePred (· ∈ exampleTarget) :=
  fun x ↦ decidable_of_iff (x = .e) (mem_exampleTarget_iff x).symm

/-- Taboo state set `H = (exampleForbidden ∪ exampleTarget)ᶜ` (`\label{Sec.Example}`). -/
abbrev exampleTaboo : Set ExampleState := (exampleForbidden ∪ exampleTarget)ᶜ

/-- Disjointness of `exampleForbidden` and `exampleTarget`. -/
theorem disjoint_exampleForbidden_exampleTarget : Disjoint exampleForbidden exampleTarget := by
  rw [Set.disjoint_left]; intro x hxd hxe
  rw [mem_exampleForbidden_iff] at hxd; rw [mem_exampleTarget_iff] at hxe
  cases hxd.symm.trans hxe

/-- Explicit enumeration `x ∈ exampleTaboo ↔ x = .a ∨ x = .b ∨ x = .c` (line 1026). -/
theorem mem_exampleTaboo_iff (x : ExampleState) :
    x ∈ exampleTaboo ↔ x = .a ∨ x = .b ∨ x = .c := by cases x <;> simp [exampleTaboo]

/-- Taboo state `a ∈ exampleTaboo`. -/
def tabooA : ↥exampleTaboo := ⟨.a, (mem_exampleTaboo_iff .a).2 (Or.inl rfl)⟩
/-- Taboo state `b ∈ exampleTaboo`. -/
def tabooB : ↥exampleTaboo := ⟨.b, (mem_exampleTaboo_iff .b).2 (Or.inr (Or.inl rfl))⟩
/-- Taboo state `c ∈ exampleTaboo`. -/
def tabooC : ↥exampleTaboo := ⟨.c, (mem_exampleTaboo_iff .c).2 (Or.inr (Or.inr rfl))⟩
/-- Underlying state of `tabooA`. -/
@[simp, grind =] theorem val_tabooA : tabooA.1 = .a := by rfl
/-- Underlying state of `tabooB`. -/
@[simp, grind =] theorem val_tabooB : tabooB.1 = .b := by rfl
/-- Underlying state of `tabooC`. -/
@[simp, grind =] theorem val_tabooC : tabooC.1 = .c := by rfl

private theorem exampleTaboo_cases (j : ↥exampleTaboo) :
    j = tabooA ∨ j = tabooB ∨ j = tabooC :=
  ((mem_exampleTaboo_iff j.1).1 j.2).imp Subtype.ext fun h ↦ h.imp Subtype.ext Subtype.ext

private theorem sum_exampleTaboo (f : ↥exampleTaboo → ℝ) :
    ∑ j : ↥exampleTaboo, f j = f tabooA + f tabooB + f tabooC := by
  have huniv : (Finset.univ : Finset ↥exampleTaboo) = {tabooA, tabooB, tabooC} := by
    ext j; simp [exampleTaboo_cases j]
  rw [huniv, Finset.sum_insert (by simp [Subtype.ext_iff]),
    Finset.sum_insert (by simp [Subtype.ext_iff]), Finset.sum_singleton, add_assoc]

private theorem sum_exampleAction (f : ExampleAction → ℝ) :
    ∑ u : ExampleAction, f u = f .u1 + f .u2 := by
  rw [show (Finset.univ : Finset ExampleAction) = {.u1, .u2} by ext u; cases u <;> simp,
    Finset.sum_insert (by simp), Finset.sum_singleton]

private theorem sum_exampleState (f : ExampleState → ℝ) :
    ∑ x : ExampleState, f x = f .a + f .b + f .c + f .d + f .e := by
  rw [show (Finset.univ : Finset ExampleState) = {.a, .b, .c, .d, .e} by ext x; cases x <;> simp]
  simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton]; ring

private theorem sum_exampleForbidden (f : ↥exampleForbidden → ℝ) :
    ∑ k : ↥exampleForbidden, f k = f ⟨.d, (mem_exampleForbidden_iff .d).2 rfl⟩ :=
  let kd : ↥exampleForbidden := ⟨.d, (mem_exampleForbidden_iff .d).2 rfl⟩
  Finset.sum_eq_single kd
    (fun k _ hk ↦ False.elim (hk (Subtype.ext ((mem_exampleForbidden_iff k.1).1 k.2))))
    (fun h ↦ False.elim (h (Finset.mem_univ kd)))

private theorem sum_exampleTarget (f : ↥exampleTarget → ℝ) :
    ∑ y : ↥exampleTarget, f y = f ⟨.e, (mem_exampleTarget_iff .e).2 rfl⟩ :=
  let ke : ↥exampleTarget := ⟨.e, (mem_exampleTarget_iff .e).2 rfl⟩
  Finset.sum_eq_single ke
    (fun y _ hy ↦ False.elim (hy (Subtype.ext ((mem_exampleTarget_iff y.1).1 y.2))))
    (fun h ↦ False.elim (h (Finset.mem_univ ke)))

private theorem policyMatrix_u1_add_u2 (π : Policy ExampleState ExampleAction)
    (x : ExampleState) :
    policyMatrix π x .u1 + policyMatrix π x .u2 = 1 := by
  have h := sum_policyMatrix_row π x; rwa [sum_exampleAction] at h

private def pmfOfReal {α : Type*} [Fintype α] (w : α → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a : α, w a = 1) : PMF α :=
  ⟨fun a ↦ ENNReal.ofReal (w a), by
    have h1 : ∑ a : α, ENNReal.ofReal (w a) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw0 a), hw1, ENNReal.ofReal_one]
    simpa [h1] using hasSum_fintype (fun a : α ↦ ENNReal.ofReal (w a))⟩

private theorem pmfOfReal_apply_toReal {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : α, w a = 1) (a : α) :
    (pmfOfReal w hw0 hw1 a).toReal = w a := ENNReal.toReal_ofReal (hw0 a)

private def exampleWeightA (pae : ExampleAction → ℝ) (u : ExampleAction) : ExampleState → ℝ
  | .d => 1 - pae u | .e => pae u | _ => 0
private def exampleWeightB (pbc : ExampleAction → ℝ) (u : ExampleAction) : ExampleState → ℝ
  | .a => 1 - pbc u | .c => pbc u | _ => 0

/-- Controlled Markov kernel of Section XI (`\label{Sec.Example}`, lines 1026–1037):
`a → (1 - pae u) δ_d + pae u δ_e`, `b → (1 - pbc u) δ_a + pbc u δ_c`, `c → δ_a`, with `d, e`
absorbing. -/
def exampleKernel (pae pbc : ExampleAction → ℝ)
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1) :
    ExampleState → ExampleAction → PMF ExampleState
  | .a, u => pmfOfReal (exampleWeightA pae u)
      (fun y ↦ by cases y <;> simp [exampleWeightA] <;> linarith [hpae u])
      (by rw [sum_exampleState]; simp [exampleWeightA])
  | .b, u => pmfOfReal (exampleWeightB pbc u)
      (fun y ↦ by cases y <;> simp [exampleWeightB] <;> linarith [hpbc u])
      (by rw [sum_exampleState]; simp [exampleWeightB])
  | .c, _ => PMF.pure .a | .d, _ => PMF.pure .d | .e, _ => PMF.pure .e

private theorem exampleKernel_toReal_a {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (u : ExampleAction) (y : ExampleState) :
    (exampleKernel pae pbc hpae hpbc .a u y).toReal = exampleWeightA pae u y := by
  simp only [exampleKernel]; exact pmfOfReal_apply_toReal _ _ _ y

private theorem exampleKernel_toReal_b {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (u : ExampleAction) (y : ExampleState) :
    (exampleKernel pae pbc hpae hpbc .b u y).toReal = exampleWeightB pbc u y := by
  simp only [exampleKernel]; exact pmfOfReal_apply_toReal _ _ _ y

/-- Entries of the `3 × 3` taboo matrix `Q(π)` on `{a, b, c}` and the row-sum identity
`p_{ba}(π) + p_{bc}(π) = 1` (`\label{Sec.Example}`, lines 1028–1037). -/
theorem exampleTabooMatrix_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let Q := mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π
    (∀ j : ↥exampleTaboo, Q tabooA j = 0) ∧
    Q tabooB tabooA =
      (1 - pbc .u1) * policyMatrix π .b .u1 + (1 - pbc .u2) * policyMatrix π .b .u2 ∧
    Q tabooB tabooB = 0 ∧
    Q tabooB tabooC = pbc .u1 * policyMatrix π .b .u1 + pbc .u2 * policyMatrix π .b .u2 ∧
    Q tabooC tabooA = 1 ∧ Q tabooC tabooB = 0 ∧ Q tabooC tabooC = 0 ∧
    Q tabooB tabooA + Q tabooB tabooC = 1 := by
  dsimp only
  have hrowA : ∀ j : ↥exampleTaboo,
      mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooA j = 0 := fun j ↦ by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]
    rcases exampleTaboo_cases j with rfl | rfl | rfl <;>
      simp [exampleKernel_toReal_a, exampleWeightA]
  have hBA : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooB tabooA =
      (1 - pbc .u1) * policyMatrix π .b .u1 + (1 - pbc .u2) * policyMatrix π .b .u2 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]
    simp only [val_tabooB, val_tabooA, exampleKernel_toReal_b, exampleWeightB]; ring
  have hBB : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooB tabooB =
      0 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]
    simp [exampleKernel_toReal_b, exampleWeightB]
  have hBC : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooB tabooC =
      pbc .u1 * policyMatrix π .b .u1 + pbc .u2 * policyMatrix π .b .u2 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]
    simp only [val_tabooB, val_tabooC, exampleKernel_toReal_b, exampleWeightB]; ring
  have hCA : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooC tabooA =
      1 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]
    simp only [val_tabooC, val_tabooA, exampleKernel, PMF.pure_apply, ↓reduceIte,
      ENNReal.toReal_one, mul_one]
    exact policyMatrix_u1_add_u2 π .c
  have hCB : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooC tabooB =
      0 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]; simp [exampleKernel, PMF.pure_apply]
  have hCC : mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π tabooC tabooC =
      0 := by
    rw [mdpTabooMatrix_apply_sum, sum_exampleAction]; simp [exampleKernel, PMF.pure_apply]
  refine ⟨hrowA, hBA, hBB, hBC, hCA, hCB, hCC, ?_⟩
  rw [hBA, hBC]; linarith [policyMatrix_u1_add_u2 π .b]

private theorem exampleTabooMatrix_sq_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let Q := mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π
    (∀ j : ↥exampleTaboo, (Q ^ 2) tabooA j = 0) ∧
    (Q ^ 2) tabooB tabooA = pbc .u1 * policyMatrix π .b .u1 + pbc .u2 * policyMatrix π .b .u2 ∧
    (Q ^ 2) tabooB tabooB = 0 ∧ (Q ^ 2) tabooB tabooC = 0 ∧
    (∀ j : ↥exampleTaboo, (Q ^ 2) tabooC j = 0) := by
  obtain ⟨hA, _, hBB, hBC, hCA, hCB, hCC, _⟩ := exampleTabooMatrix_apply hpae hpbc π
  refine ⟨fun j ↦ ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [sq, Matrix.mul_apply, sum_exampleTaboo, hA tabooA, hA tabooB, hA tabooC]; ring
  · rw [sq, Matrix.mul_apply, sum_exampleTaboo, hA tabooA, hBB, hBC, hCA]; ring
  · rw [sq, Matrix.mul_apply, sum_exampleTaboo, hA tabooB, hBB, hCB]; ring
  · rw [sq, Matrix.mul_apply, sum_exampleTaboo, hA tabooC, hBB, hCC]; ring
  · rw [sq, Matrix.mul_apply, sum_exampleTaboo, hA j, hCB, hCC]; ring

/-- Nilpotency `Q(π)^3 = 0` of the taboo transition matrix (`\label{Sec.Example}`, line 1066). -/
theorem exampleTabooMatrix_pow_three_eq_zero {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π ^ 3 = 0 := by
  obtain ⟨hA, _, _, _, _, _, _, _⟩ := exampleTabooMatrix_apply hpae hpbc π
  obtain ⟨hA2, _, hBB2, hBC2, hC2⟩ := exampleTabooMatrix_sq_apply hpae hpbc π
  ext i j; rw [pow_succ _ 2, Matrix.mul_apply, sum_exampleTaboo, Matrix.zero_apply]
  rcases exampleTaboo_cases i with rfl | rfl | rfl
  · rw [hA2 tabooA, hA2 tabooB, hA2 tabooC]; ring
  · rw [hA j, hBB2, hBC2]; ring
  · rw [hC2 tabooA, hC2 tabooB, hC2 tabooC]; ring

/-- Every stationary policy is transient on `exampleTaboo` (`\label{Sec.Example}`). -/
theorem example_isTransientOn {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    IsTransientOn (inducedTransition (exampleKernel pae pbc hpae hpbc) π) exampleTaboo := by
  let P_c := exampleKernel pae pbc hpae hpbc; let P := inducedTransition P_c π
  have hno : ∀ x ∉ exampleTaboo, ∀ y ∈ exampleTaboo, (P x y).toReal = 0 := by
    intro x hx y hy; rw [mem_exampleTaboo_iff] at hx hy; dsimp only [P]
    rw [inducedTransition_toReal_eq_sum, sum_exampleAction]
    cases x <;> rcases hy with rfl | rfl | rfl <;> simp_all [P_c, exampleKernel, PMF.pure_apply]
  have hpow : ∀ (k : ℕ) (i j : ↥exampleTaboo),
      (transitionMatrix P ^ k) i.1 j.1 = (tabooMatrix P exampleTaboo ^ k) i j := by
    intro k i j; induction k generalizing j with
    | zero => simp [Matrix.one_apply, Subtype.ext_iff]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply, sum_exampleState,
        sum_exampleTaboo]
      have hd0 : transitionMatrix P .d j.1 = 0 := by
        rw [transitionMatrix_apply]; exact hno .d (by simp) j.1 j.2
      have he0 : transitionMatrix P .e j.1 = 0 := by
        rw [transitionMatrix_apply]; exact hno .e (by simp) j.1 j.2
      have hAi := ih tabooA; have hBi := ih tabooB; have hCi := ih tabooC
      rw [val_tabooA] at hAi; rw [val_tabooB] at hBi; rw [val_tabooC] at hCi
      rw [hd0, he0, hAi, hBi, hCi]
      simp only [transitionMatrix_apply, tabooMatrix_apply, val_tabooA, val_tabooB, val_tabooC]
      ring
  have hnil : tabooMatrix P exampleTaboo ^ 3 = 0 := by
    simpa [P, mdpTabooMatrix_def] using exampleTabooMatrix_pow_three_eq_zero hpae hpbc π
  rw [isTransientOn_iff]; intro i hi
  have hsub : {ω : ℕ → ExampleState | ∃ᶠ t in atTop, ω t ∈ exampleTaboo} ⊆
      ⋃ (m : ℕ) (j : ↥exampleTaboo), {ω : ℕ → ExampleState | ω (3 + m) = j.1} := fun ω hfreq ↦ by
    obtain ⟨t, ht3, htH⟩ := Filter.Frequently.forall_exists_of_atTop hfreq 3
    exact Set.mem_iUnion.2 ⟨t - 3, Set.mem_iUnion.2 ⟨⟨ω t, htH⟩, by simp [Nat.add_sub_of_le ht3]⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ measure_iUnion_null fun j ↦ ?_)
  have hpow0 : (tabooMatrix P exampleTaboo ^ (3 + m)) ⟨i, hi⟩ j = 0 := by
    rw [pow_add, hnil, zero_mul, Matrix.zero_apply]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 <| by
    rw [chainPointLaw_real_eval_eq_transitionMatrix_pow, hpow (3 + m) ⟨i, hi⟩ j, hpow0]

/-- Truncated Neumann expansion `G(π) = I + Q(π) + Q(π)^2` from `Q(π)^3 = 0` (line 1068). -/
theorem exampleGreenOp_eq_one_add_q_add_sq {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let Q := mdpTabooMatrix (exampleKernel pae pbc hpae hpbc) exampleTaboo π
    mdpGreenOp (exampleKernel pae pbc hpae hpbc) exampleTaboo π = 1 + Q + Q ^ 2 := by
  dsimp only; let P_c := exampleKernel pae pbc hpae hpbc
  let Q := mdpTabooMatrix P_c exampleTaboo π; let G := mdpGreenOp P_c exampleTaboo π
  have hG : G = 1 + Q * G := mdpGreenOp_eq_one_add_mdpTabooMatrix_mul
    (example_isTransientOn hpae hpbc π).isTabooTransientOn
  have hnil : Q ^ 3 = 0 := exampleTabooMatrix_pow_three_eq_zero hpae hpbc π
  have hQG : Q * G = Q + Q ^ 2 * G := by nth_rw 1 [hG]; rw [mul_add, mul_one, ← mul_assoc, ← sq]
  have hQ2G : Q ^ 2 * G = Q ^ 2 := by
    rw [hG, mul_add, mul_one, ← mul_assoc, ← pow_succ, hnil, zero_mul, add_zero]
  change G = 1 + Q + Q ^ 2; rw [hG, hQG, hQ2G, ← add_assoc]

/-- Explicit `3 × 3` Green matrix `G(π)` on `{a, b, c}` (`\label{Sec.Example}`, line 1056):
`a`-row `(1, 0, 0)`, `b`-row `(1, 1, p_{bc}(π))`, and `c`-row `(1, 0, 1)`. -/
theorem exampleGreenOp_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let G := mdpGreenOp (exampleKernel pae pbc hpae hpbc) exampleTaboo π
    G tabooA tabooA = 1 ∧ G tabooA tabooB = 0 ∧ G tabooA tabooC = 0 ∧
    G tabooB tabooA = 1 ∧ G tabooB tabooB = 1 ∧
    G tabooB tabooC = pbc .u1 * policyMatrix π .b .u1 + pbc .u2 * policyMatrix π .b .u2 ∧
    G tabooC tabooA = 1 ∧ G tabooC tabooB = 0 ∧ G tabooC tabooC = 1 := by
  dsimp only; rw [exampleGreenOp_eq_one_add_q_add_sq hpae hpbc π]
  obtain ⟨hA, hBA, hBB, hBC, hCA, hCB, hCC, _⟩ := exampleTabooMatrix_apply hpae hpbc π
  obtain ⟨hA2, hBA2, hBB2, hBC2, hC2⟩ := exampleTabooMatrix_sq_apply hpae hpbc π
  simp only [Matrix.add_apply, Matrix.one_apply, Subtype.ext_iff, val_tabooA, val_tabooB,
    val_tabooC, reduceCtorEq, ↓reduceIte]
  rw [hA tabooA, hA tabooB, hA tabooC, hA2 tabooA, hA2 tabooB, hA2 tabooC, hBA, hBB, hBC, hBA2,
    hBB2, hBC2, hCA, hCB, hCC, hC2 tabooA, hC2 tabooB, hC2 tabooC]
  refine ⟨by ring, by ring, by ring, ?_, by ring, by ring, by ring, by ring, by ring⟩
  linarith [policyMatrix_u1_add_u2 π .b]

/-! ### Section XI.2: `q = 2` Relative Safety and `p = 2/3` Safety -/

private theorem example_stepVecs_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let P_c := exampleKernel pae pbc hpae hpbc
    forbiddenStepVec P_c exampleForbidden exampleTaboo π tabooA =
      (1 - pae .u1) * policyMatrix π .a .u1 + (1 - pae .u2) * policyMatrix π .a .u2 ∧
    forbiddenStepVec P_c exampleForbidden exampleTaboo π tabooB = 0 ∧
    forbiddenStepVec P_c exampleForbidden exampleTaboo π tabooC = 0 ∧
    targetStepVec P_c exampleTarget exampleTaboo π tabooA =
      pae .u1 * policyMatrix π .a .u1 + pae .u2 * policyMatrix π .a .u2 ∧
    targetStepVec P_c exampleTarget exampleTaboo π tabooB = 0 ∧
    targetStepVec P_c exampleTarget exampleTaboo π tabooC = 0 := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [forbiddenStepVec_eq_sum, sum_exampleAction]
    simp only [sum_exampleForbidden, val_tabooA, exampleKernel_toReal_a, exampleWeightA]; ring
  · rw [forbiddenStepVec_eq_sum, sum_exampleAction]
    simp [sum_exampleForbidden, exampleKernel_toReal_b, exampleWeightB]
  · rw [forbiddenStepVec_eq_sum, sum_exampleAction]
    simp [sum_exampleForbidden, exampleKernel, PMF.pure_apply]
  · rw [targetStepVec_eq_sum, sum_exampleAction]
    simp only [sum_exampleTarget, val_tabooA, exampleKernel_toReal_a, exampleWeightA]; ring
  · rw [targetStepVec_eq_sum, sum_exampleAction]
    simp [sum_exampleTarget, exampleKernel_toReal_b, exampleWeightB]
  · rw [targetStepVec_eq_sum, sum_exampleAction]
    simp [sum_exampleTarget, exampleKernel, PMF.pure_apply]

/-- Unfolded `q = 2` relative-safety characterization (`\label{Sec.Example}`, lines 1041–1045):
`p_{ad}(π) ≤ 2 p_{ae}(π)`. -/
theorem example_isRelativelySafe_two_iff {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    IsRelativelySafe (exampleKernel pae pbc hpae hpbc) exampleForbidden exampleTarget 2 π ↔
      (1 - pae .u1) * policyMatrix π .a .u1 + (1 - pae .u2) * policyMatrix π .a .u2 ≤
        2 * (pae .u1 * policyMatrix π .a .u1 + pae .u2 * policyMatrix π .a .u2) := by
  obtain ⟨hKA, hKB, hKC, hLA, hLB, hLC⟩ := example_stepVecs_apply hpae hpbc π
  rw [isRelativelySafe_iff_forall]
  refine ⟨fun h ↦ by have ha := h tabooA; rwa [hKA, hLA] at ha, fun h i ↦ ?_⟩
  rcases exampleTaboo_cases i with rfl | rfl | rfl
  · rwa [hKA, hLA]
  · rw [hKB, hLB]; norm_num
  · rw [hKC, hLC]; norm_num

/-- Repaired linear form of `q = 2` relative safety in terms of `\pi_{a u_1}` (Section XI,
line 1049): `(p_{ae}(u_1) - p_{ae}(u_2)) \pi_{a u_1} ≥ 1/3 - p_{ae}(u_2)`. -/
theorem example_isRelativelySafe_two_iff_linear {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    IsRelativelySafe (exampleKernel pae pbc hpae hpbc) exampleForbidden exampleTarget 2 π ↔
      1 / 3 - pae .u2 ≤ (pae .u1 - pae .u2) * policyMatrix π .a .u1 := by
  rw [example_isRelativelySafe_two_iff hpae hpbc π]
  have hu2 : policyMatrix π .a .u2 = 1 - policyMatrix π .a .u1 := by
    linarith [policyMatrix_u1_add_u2 π .a]
  rw [hu2]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Sign-slip counterexample** (Section XI, line 1049): under valid parameters satisfying all
standing assumptions of Section XI (`pae .u1 = pae .u2 = 1/2 ≥ 1/3`, `pbc .u1 = 3/4 > 1/4 =
pbc .u2`), the pure policy `π(a) = δ_{u_2}` (`\pi_{a u_1} = 0`) is `2`-relatively safe, yet
violates `(p_{ae}(u_1) + p_{ae}(u_2)) \pi_{a u_1} ≥ p_{ae}(u_2) + 1/3`. -/
theorem discrepancy_example_relSafety_sign_typo :
    ∃ (pae pbc : ExampleAction → ℝ) (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1)
      (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1) (π : Policy ExampleState ExampleAction),
      pbc .u2 < pbc .u1 ∧ 1 / 3 ≤ pae .u1 ∧
      IsRelativelySafe (exampleKernel pae pbc hpae hpbc) exampleForbidden exampleTarget 2 π ∧
      (pae .u1 + pae .u2) * policyMatrix π .a .u1 < pae .u2 + 1 / 3 := by
  let pae : ExampleAction → ℝ := fun _ ↦ 1 / 2
  let pbc : ExampleAction → ℝ := fun u ↦ match u with | .u1 => 3 / 4 | .u2 => 1 / 4
  have hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1 := fun u ↦ by cases u <;> norm_num [pae]
  have hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1 := fun u ↦ by cases u <;> norm_num [pbc]
  let π : Policy ExampleState ExampleAction := purePolicy (fun _ ↦ .u2)
  refine ⟨pae, pbc, hpae, hpbc, π, by norm_num [pbc], by norm_num [pae], ?_, ?_⟩
  · rw [example_isRelativelySafe_two_iff_linear]; simp [π, pae]; norm_num
  · simp [π, pae]; norm_num

/-- When `1/3 ≤ pae .u1` and `π(a) = δ_{u_1}`, `π` is `2`-relatively safe (line 1051). -/
theorem example_isRelativelySafe_two_of_u1 {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (ha1 : 1 / 3 ≤ pae .u1) {π : Policy ExampleState ExampleAction} (hπa : π .a = PMF.pure .u1) :
    IsRelativelySafe (exampleKernel pae pbc hpae hpbc) exampleForbidden exampleTarget 2 π := by
  rw [example_isRelativelySafe_two_iff_linear]
  have h1 : policyMatrix π .a .u1 = 1 := by simp [policyMatrix_apply, hπa]
  rw [h1, mul_one]; linarith

/-- Safety function `S_π|_H = G(π) K_π = p_{ad}(π) [1, 1, 1]^T` on `{a, b, c}`
(lines 1055–1062). -/
theorem example_safetyFun_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) (i : ↥exampleTaboo) :
    safetyFun (exampleKernel pae pbc hpae hpbc) exampleForbidden exampleTarget π i.1 =
      (1 - pae .u1) * policyMatrix π .a .u1 + (1 - pae .u2) * policyMatrix π .a .u2 := by
  have hS := congrFun (lemma_matrixSafety (exampleKernel pae pbc hpae hpbc)
    disjoint_exampleForbidden_exampleTarget π (example_isTransientOn hpae hpbc π)).1 i
  rw [hS, Matrix.mulVec, dotProduct, sum_exampleTaboo]
  obtain ⟨hKA, hKB, hKC, _, _, _⟩ := example_stepVecs_apply hpae hpbc π
  obtain ⟨hAA, _, _, hBA, _, _, hCA, _, _⟩ := exampleGreenOp_apply hpae hpbc π
  rw [hKA, hKB, hKC]
  rcases exampleTaboo_cases i with rfl | rfl | rfl <;> [rw [hAA]; rw [hBA]; rw [hCA]] <;> ring

/-- When `1/3 ≤ pae .u1` and `π(a) = δ_{u_1}`, `π` is `(2/3)`-safe (`\label{Sec.Example}`,
line 1064). -/
theorem example_mem_safePolicies_two_thirds_of_u1 {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (ha1 : 1 / 3 ≤ pae .u1) {π : Policy ExampleState ExampleAction} (hπa : π .a = PMF.pure .u1) :
    π ∈ safePolicies (exampleKernel pae pbc hpae hpbc)
      exampleForbidden exampleTarget (2 / 3) := by
  refine lemma_safe_of_isRelativelySafe disjoint_exampleForbidden_exampleTarget (by norm_num)
    (example_isTransientOn hpae hpbc π) ?_
  rw [show (2 / 3 : ℝ) / (1 - 2 / 3) = 2 by norm_num]
  exact example_isRelativelySafe_two_of_u1 hpae hpbc ha1 hπa

/-! ### Section XI.3: Stage Reward, Cost `G(π) R`, Optimal Policy, and Bellman Iterates -/

/-- Stage reward `ρ(u, a) = 1, ρ(u, b) = 2, ρ(u, c) = 3, ρ(u, d) = ρ(u, e) = 0` (line 1066). -/
def exampleReward : ExampleAction → ExampleState → ℝ
  | _, .a => 1 | _, .b => 2 | _, .c => 3 | _, .d => 0 | _, .e => 0
/-- Evaluation of `exampleReward`. -/
@[simp, grind =] theorem exampleReward_apply (u : ExampleAction) (x : ExampleState) :
    exampleReward u x =
      match x with | .a => 1 | .b => 2 | .c => 3 | .d => 0 | .e => 0 := by cases x <;> rfl

private theorem exampleReward_nonneg (u : ExampleAction) (x : ExampleState) :
    0 ≤ exampleReward u x := by cases x <;> norm_num
private theorem exampleReward_eq_zero_on_union (u : ExampleAction) :
    ∀ x ∈ exampleForbidden ∪ exampleTarget, exampleReward u x = 0 := by
  rintro x (hxd | hxe)
  · rw [(mem_exampleForbidden_iff x).1 hxd]; simp
  · rw [(mem_exampleTarget_iff x).1 hxe]; simp

private theorem example_stageCostVec_apply (π : Policy ExampleState ExampleAction) :
    stageCostVec exampleReward exampleTaboo π tabooA = 1 ∧
    stageCostVec exampleReward exampleTaboo π tabooB = 2 ∧
    stageCostVec exampleReward exampleTaboo π tabooC = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (rw [stageCostVec_apply, sum_exampleAction]
     simp only [val_tabooA, val_tabooB, val_tabooC, exampleReward_apply]
     linarith [policyMatrix_u1_add_u2 π .a, policyMatrix_u1_add_u2 π .b,
       policyMatrix_u1_add_u2 π .c])

/-- Reach-avoid expected cost `G(π) R = [1, 3 + 3 p_{bc}(π), 4]^T` on `{a, b, c}` and coincidence
with `stoppedCost ... exampleTarget` (`\label{Sec.Example}`, lines 1068–1075). -/
theorem example_reachAvoidCost_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (π : Policy ExampleState ExampleAction) :
    let P_c := exampleKernel pae pbc hpae hpbc
    (∀ i : ExampleState, reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π i =
      stoppedCost P_c exampleReward exampleTarget π i) ∧
    reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .a = 1 ∧
    reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .b =
      3 + 3 * (pbc .u1 * policyMatrix π .b .u1 + pbc .u2 * policyMatrix π .b .u2) ∧
    reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .c = 4 ∧
    reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .d = 0 ∧
    reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .e = 0 := by
  dsimp only; let P_c := exampleKernel pae pbc hpae hpbc
  have hstop : ∀ i : ExampleState,
      reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π i =
        stoppedCost P_c exampleReward exampleTarget π i :=
    reachAvoidCost_eq_stoppedCost_target_of_absorbing_forbidden P_c
      (fun x hx u ↦ by rw [(mem_exampleForbidden_iff x).1 hx]; rfl)
      (fun u x hx ↦ by rw [(mem_exampleForbidden_iff x).1 hx]; simp)
      (fun u y hy ↦ by rw [(mem_exampleTarget_iff y).1 hy]; simp) π
  have hGR := reachAvoidCost_restrict_eq_mdpGreenOp_mulVec
    (example_isTransientOn hpae hpbc π).isTabooTransientOn exampleReward_eq_zero_on_union
  obtain ⟨hRA, hRB, hRC⟩ := example_stageCostVec_apply π
  obtain ⟨hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC⟩ := exampleGreenOp_apply hpae hpbc π
  have hval : ∀ j : ↥exampleTaboo,
      reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π j.1 =
        mdpGreenOp P_c exampleTaboo π j tabooA * 1 + mdpGreenOp P_c exampleTaboo π j tabooB * 2 +
          mdpGreenOp P_c exampleTaboo π j tabooC * 3 := fun j ↦ by
    rw [congrFun hGR j, Matrix.mulVec, dotProduct, sum_exampleTaboo, hRA, hRB, hRC]
  refine ⟨hstop, ?_, ?_, ?_, ?_, ?_⟩
  · have ha := hval tabooA; rw [val_tabooA, hAA, hAB, hAC] at ha; linarith
  · have hb := hval tabooB; rw [val_tabooB, hBA, hBB, hBC] at hb; linarith
  · have hc := hval tabooC; rw [val_tabooC, hCA, hCB, hCC] at hc; linarith
  · exact reachAvoidCost_eq_zero_of_mem_forbidden P_c exampleReward_eq_zero_on_union π (by simp)
  · exact reachAvoidCost_eq_zero_of_mem_target P_c exampleReward_eq_zero_on_union π (by simp)

/-- Optimal policy `\pi_{b u_2} = 1` minimizing `G(π) R` at `[1, 3 + 3 p_{bc}(u_2), 4]^T` when
`p_{bc}(u_2) < p_{bc}(u_1)` (`\label{Sec.Example}`, lines 1077–1078). -/
theorem example_optimal_reachAvoidCost {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (hpbc_lt : pbc .u2 < pbc .u1) :
    let P_c := exampleKernel pae pbc hpae hpbc
    (∀ π : Policy ExampleState ExampleAction,
      3 + 3 * pbc .u2 ≤ reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .b) ∧
    (∀ πStar : Policy ExampleState ExampleAction, πStar .b = PMF.pure .u2 →
      reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .a = 1 ∧
      reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .b =
        3 + 3 * pbc .u2 ∧
      reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .c = 4 ∧
      ∀ (π : Policy ExampleState ExampleAction) (i : ExampleState),
        reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar i ≤
          reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π i) := by
  dsimp only; let P_c := exampleKernel pae pbc hpae hpbc
  have hlow : ∀ π : Policy ExampleState ExampleAction,
      3 + 3 * pbc .u2 ≤ reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π .b :=
    fun π ↦ by
      rw [(example_reachAvoidCost_apply hpae hpbc π).2.2.1]
      have hu2 : policyMatrix π .b .u2 = 1 - policyMatrix π .b .u1 := by
        linarith [policyMatrix_u1_add_u2 π .b]
      have hnn : 0 ≤ (pbc .u1 - pbc .u2) * policyMatrix π .b .u1 :=
        mul_nonneg (by linarith) (policyMatrix_nonneg π .b .u1)
      rw [hu2]; linarith
  refine ⟨hlow, fun πStar hπb ↦ ?_⟩
  obtain ⟨_, haS, hbS, hcS, hdS, heS⟩ := example_reachAvoidCost_apply hpae hpbc πStar
  have hbStar : reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .b =
      3 + 3 * pbc .u2 := by rw [hbS]; simp [policyMatrix_apply, hπb]
  refine ⟨haS, hbStar, hcS, fun π i ↦ ?_⟩
  obtain ⟨_, ha, _, hc, hd, he⟩ := example_reachAvoidCost_apply hpae hpbc π
  cases i <;> [linarith; exact hbStar.trans_le (hlow π); linarith; linarith; linarith]

private theorem example_bellmanOp_apply {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (V : ↥exampleTaboo → ℝ) :
    let T := bellmanOp (exampleKernel pae pbc hpae hpbc) exampleReward exampleTaboo
    T V tabooA = 1 ∧
    T V tabooB = min (2 + (1 - pbc .u1) * V tabooA + pbc .u1 * V tabooC)
      (2 + (1 - pbc .u2) * V tabooA + pbc .u2 * V tabooC) ∧
    T V tabooC = 3 + V tabooA := by
  dsimp only
  have hmin : ∀ g : ExampleAction → ℝ, (⨅ u : ExampleAction, g u) = min (g .u1) (g .u2) :=
    fun g ↦ le_antisymm
      (le_min (ciInf_le (Set.finite_range g).bddBelow .u1)
        (ciInf_le (Set.finite_range g).bddBelow .u2))
      (le_ciInf fun u ↦ by cases u <;> [exact min_le_left _ _; exact min_le_right _ _])
  refine ⟨?_, ?_, ?_⟩
  · rw [bellmanOp_eq_iInf_action, hmin]
    simp only [val_tabooA, exampleReward_apply, sum_exampleTaboo, val_tabooB, val_tabooC,
      exampleKernel_toReal_a, exampleWeightA]; norm_num
  · rw [bellmanOp_eq_iInf_action, hmin]
    simp only [val_tabooB, exampleReward_apply, sum_exampleTaboo, val_tabooA, val_tabooC,
      exampleKernel_toReal_b, exampleWeightB]; congr 1 <;> ring
  · rw [bellmanOp_eq_iInf_action, hmin]
    simp only [val_tabooC, exampleReward_apply, sum_exampleTaboo, val_tabooA, val_tabooB,
      exampleKernel, PMF.pure_apply, reduceCtorEq, ↓reduceIte]; norm_num

/-- Bellman value-iteration trajectory from `V^0 = 0` (`\label{Sec.Example}`, lines 1081–1088):
`V^1 = (1, 2, 3)`, `V^2 = (1, 3 + 2 p_{bc}(u_2), 4)`, and `V^n = (1, 3 + 3 p_{bc}(u_2), 4)` for
every `n ≥ 3` (in particular `n = 3` and `n = 4`). -/
theorem example_bellman_iterates {pae pbc : ExampleAction → ℝ}
    (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1)
    (hpbc_lt : pbc .u2 < pbc .u1) :
    let T := bellmanOp (exampleKernel pae pbc hpae hpbc) exampleReward exampleTaboo
    (T^[1] 0 tabooA = 1 ∧ T^[1] 0 tabooB = 2 ∧ T^[1] 0 tabooC = 3) ∧
    (T^[2] 0 tabooA = 1 ∧ T^[2] 0 tabooB = 3 + 2 * pbc .u2 ∧ T^[2] 0 tabooC = 4) ∧
    (∀ n ≥ 3, T^[n] 0 tabooA = 1 ∧ T^[n] 0 tabooB = 3 + 3 * pbc .u2 ∧ T^[n] 0 tabooC = 4) := by
  dsimp only; let T := bellmanOp (exampleKernel pae pbc hpae hpbc) exampleReward exampleTaboo
  have h1 : T^[1] 0 tabooA = 1 ∧ T^[1] 0 tabooB = 2 ∧ T^[1] 0 tabooC = 3 := by
    obtain ⟨hA, hB, hC⟩ := example_bellmanOp_apply hpae hpbc 0
    simp only [Function.iterate_one, Pi.zero_apply, mul_zero, add_zero, min_self] at hA hB hC ⊢
    exact ⟨hA, hB, hC⟩
  have h2 : T^[2] 0 tabooA = 1 ∧ T^[2] 0 tabooB = 3 + 2 * pbc .u2 ∧ T^[2] 0 tabooC = 4 := by
    change T (T^[1] 0) tabooA = 1 ∧ T (T^[1] 0) tabooB = 3 + 2 * pbc .u2 ∧ T (T^[1] 0) tabooC = 4
    obtain ⟨hA, hB, hC⟩ := example_bellmanOp_apply hpae hpbc (T^[1] 0)
    rw [h1.1, h1.2.2] at hB; rw [h1.1] at hC
    refine ⟨hA, ?_, by linarith⟩
    change bellmanOp _ _ _ (T^[1] 0) tabooB = _; rw [hB, min_eq_right (by linarith)]; ring
  have h3 : ∀ m : ℕ, T^[m + 3] 0 tabooA = 1 ∧ T^[m + 3] 0 tabooB = 3 + 3 * pbc .u2 ∧
      T^[m + 3] 0 tabooC = 4 := fun m ↦ by
    induction m with
    | zero =>
      change T (T^[2] 0) tabooA = 1 ∧ T (T^[2] 0) tabooB = 3 + 3 * pbc .u2 ∧
        T (T^[2] 0) tabooC = 4
      obtain ⟨hA, hB, hC⟩ := example_bellmanOp_apply hpae hpbc (T^[2] 0)
      rw [h2.1, h2.2.2] at hB; rw [h2.1] at hC
      refine ⟨hA, ?_, by linarith⟩
      change bellmanOp _ _ _ (T^[2] 0) tabooB = _; rw [hB, min_eq_right (by linarith)]; ring
    | succ m ih =>
      rw [show m + 1 + 3 = (m + 3) + 1 by omega, Function.iterate_succ_apply']
      obtain ⟨hA, hB, hC⟩ := example_bellmanOp_apply hpae hpbc (T^[m + 3] 0)
      rw [ih.1, ih.2.2] at hB; rw [ih.1] at hC
      refine ⟨hA, ?_, by linarith⟩
      change bellmanOp _ _ _ (T^[m + 3] 0) tabooB = _; rw [hB, min_eq_right (by linarith)]; ring
  refine ⟨h1, h2, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [Nat.add_comm 3 m] using h3 m

/-! ### Section XI.4: Joint Intended-Domain Non-Vacuity -/

/-- Joint intended-domain non-vacuity check on the 5-state, 2-action Section XI MDP with rational
parameters `pae = (1/2, 1/4)` and `pbc = (3/4, 1/4)`: instantiates `prop_relationGreenAndValue`,
`lemma_rlAlgorithms`, `lemma_supremumValueFunction`, `lemma_matrixSafety`,
`lemma_safe_of_isRelativelySafe` (at `p = 2/3, q = 2`), and `relSafeBellman_spec` (at `q = 2`),
yielding explicit optimal reach-avoid costs `(1, 15/4, 4)` achieved by `d(a) = u_1, d(b) = u_2`
while `d_unsafe ≡ u_2` violates `(2/3)`-safety (`S(a) = 3/4 > 2/3`). -/
theorem example_joint_nonvacuity :
    let pae : ExampleAction → ℝ := fun u ↦ match u with | .u1 => 1 / 2 | .u2 => 1 / 4
    let pbc : ExampleAction → ℝ := fun u ↦ match u with | .u1 => 3 / 4 | .u2 => 1 / 4
    ∃ (hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1) (hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1),
      let P_c := exampleKernel pae pbc hpae hpbc
      let E_stop : Set ExampleState := exampleForbidden ∪ exampleTarget
      let dStar : ExampleState → ExampleAction :=
        fun x ↦ match x with | .a => .u1 | .b => .u2 | _ => .u1
      let πStar : Policy ExampleState ExampleAction := purePolicy dStar
      let VStar : ↥exampleTaboo → ℝ :=
        fun i ↦ relSafeOptimalValue P_c exampleReward exampleForbidden exampleTarget 2 i.1
      ((fun i : ↥E_stopᶜ ↦ stoppedCost P_c exampleReward E_stop πStar i.1) =
          mdpGreenOp P_c E_stopᶜ πStar *ᵥ stageCostVec exampleReward E_stopᶜ πStar ∧
        ∀ y ∈ E_stop, stoppedCost P_c exampleReward E_stop πStar y = 0) ∧
      ((fun i : ↥E_stopᶜ ↦ optimalValue P_c exampleReward E_stop i.1) =
          bellmanOp P_c exampleReward E_stopᶜ
            (fun i : ↥E_stopᶜ ↦ optimalValue P_c exampleReward E_stop i.1) ∧
        IsGreatest {V : ↥E_stopᶜ → ℝ | ∀ π : Policy ExampleState ExampleAction,
            mdpLaplacian P_c E_stopᶜ π *ᵥ V ≤ stageCostVec exampleReward E_stopᶜ π}
          (fun i : ↥E_stopᶜ ↦ optimalValue P_c exampleReward E_stop i.1)) ∧
      ((fun i : ↥exampleTaboo ↦ safetyFun P_c exampleForbidden exampleTarget πStar i.1) =
          mdpGreenOp P_c exampleTaboo πStar *ᵥ
            forbiddenStepVec P_c exampleForbidden exampleTaboo πStar ∧
        safetyFun P_c exampleForbidden exampleTarget πStar .a = 1 / 2 ∧
        safetyFun P_c exampleForbidden exampleTarget (purePolicy (fun _ ↦ .u2)) .a = 3 / 4) ∧
      (IsRelativelySafe P_c exampleForbidden exampleTarget 2 πStar ∧
        πStar ∈ safePolicies P_c exampleForbidden exampleTarget (2 / 3) ∧
        purePolicy (fun _ ↦ .u2) ∉ safePolicies P_c exampleForbidden exampleTarget (2 / 3)) ∧
      (VStar = relSafeBellmanOp P_c exampleReward exampleForbidden exampleTarget 2 VStar ∧
        (∀ V₀ : ↥exampleTaboo → ℝ,
          Tendsto (fun n ↦
            (relSafeBellmanOp P_c exampleReward exampleForbidden exampleTarget 2)^[n] V₀)
            atTop (𝓝 VStar)) ∧
        IsGreatest {V : ↥exampleTaboo → ℝ |
            ∀ π ∈ relativelySafePolicies P_c exampleForbidden exampleTarget 2,
              mdpLaplacian P_c exampleTaboo π *ᵥ V ≤ stageCostVec exampleReward exampleTaboo π}
          VStar ∧
        VStar tabooA = 1 ∧ VStar tabooB = 15 / 4 ∧ VStar tabooC = 4 ∧
        reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .b = 15 / 4) := by
  intro pae pbc
  have hpae : ∀ u, 0 ≤ pae u ∧ pae u ≤ 1 := fun u ↦ by cases u <;> norm_num [pae]
  have hpbc : ∀ u, 0 ≤ pbc u ∧ pbc u ≤ 1 := fun u ↦ by cases u <;> norm_num [pbc]
  refine ⟨hpae, hpbc, ?_⟩
  let P_c := exampleKernel pae pbc hpae hpbc
  let E_stop : Set ExampleState := exampleForbidden ∪ exampleTarget
  let dStar : ExampleState → ExampleAction :=
    fun x ↦ match x with | .a => .u1 | .b => .u2 | _ => .u1
  let πStar : Policy ExampleState ExampleAction := purePolicy dStar
  have hTrans : ∀ π : Policy ExampleState ExampleAction,
      IsTransientOn (inducedTransition P_c π) E_stopᶜ := example_isTransientOn hpae hpbc
  have hprop1 := prop_relationGreenAndValue P_c exampleReward E_stop πStar (hTrans πStar)
    exampleReward_eq_zero_on_union
  have hlem1 := lemma_rlAlgorithms P_c exampleReward E_stop hTrans exampleReward_eq_zero_on_union
  have hlem2 := lemma_supremumValueFunction P_c exampleReward E_stop hTrans
    exampleReward_eq_zero_on_union
  have hlem3 :=
    lemma_matrixSafety P_c disjoint_exampleForbidden_exampleTarget πStar (hTrans πStar)
  have hrelStar : IsRelativelySafe P_c exampleForbidden exampleTarget 2 πStar :=
    example_isRelativelySafe_two_of_u1 hpae hpbc (by norm_num [pae]) (by simp [πStar, dStar])
  have hmemStar : πStar ∈ relativelySafePolicies P_c exampleForbidden exampleTarget 2 :=
    (mem_relativelySafePolicies_iff _ _ _ _ _).2 hrelStar
  have hsafeStar : πStar ∈ safePolicies P_c exampleForbidden exampleTarget (2 / 3) :=
    lemma_safe_of_isRelativelySafe disjoint_exampleForbidden_exampleTarget (by norm_num)
      (hTrans πStar) (by convert hrelStar using 2; norm_num)
  have hSA_star : safetyFun P_c exampleForbidden exampleTarget πStar .a = 1 / 2 := by
    have h := example_safetyFun_apply hpae hpbc πStar tabooA
    simp only [val_tabooA, πStar, dStar, policyMatrix_purePolicy, reduceCtorEq, ↓reduceIte,
      pae] at h; linarith
  have hSA_unsafe :
      safetyFun P_c exampleForbidden exampleTarget (purePolicy (fun _ ↦ .u2)) .a = 3 / 4 := by
    have h := example_safetyFun_apply hpae hpbc (purePolicy (fun _ ↦ .u2)) tabooA
    simp only [val_tabooA, policyMatrix_purePolicy, reduceCtorEq, ↓reduceIte, pae] at h; linarith
  have hnot_safe :
      purePolicy (fun _ ↦ .u2) ∉ safePolicies P_c exampleForbidden exampleTarget (2 / 3) := by
    rw [mem_safePolicies_iff]; intro h; linarith [h .a tabooA.2]
  have hrelSpec := relSafeBellman_spec P_c exampleReward ⟨πStar, hmemStar⟩
    (fun d ↦ (hTrans (purePolicy d)).isTabooTransientOn) exampleReward_eq_zero_on_union
  obtain ⟨_, hopt_att⟩ := example_optimal_reachAvoidCost hpae hpbc (by norm_num [pbc])
  obtain ⟨hca, hcb, hcc, hmin_all⟩ := hopt_att πStar (by simp [πStar, dStar])
  have hcb_val : reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar .b =
      15 / 4 := by rw [hcb]; norm_num [pbc]
  have hV_eq : ∀ i : ExampleState,
      relSafeOptimalValue P_c exampleReward exampleForbidden exampleTarget 2 i =
        reachAvoidCost P_c exampleReward exampleForbidden exampleTarget πStar i := fun i ↦ by
    have : Nonempty ↥(relativelySafePolicies P_c exampleForbidden exampleTarget 2) :=
      ⟨⟨πStar, hmemStar⟩⟩
    have hbd : BddBelow (Set.range fun π :
        ↥(relativelySafePolicies P_c exampleForbidden exampleTarget 2) ↦
          reachAvoidCost P_c exampleReward exampleForbidden exampleTarget π.1 i) :=
      ⟨0, by rintro _ ⟨π, rfl⟩; exact reachAvoidCost_nonneg P_c exampleReward_nonneg _ _ π.1 i⟩
    rw [relSafeOptimalValue_def]
    exact le_antisymm (ciInf_le hbd ⟨πStar, hmemStar⟩) (le_ciInf fun π ↦ hmin_all π.1 i)
  exact ⟨hprop1, ⟨hlem1.1.1, hlem2.1⟩, ⟨hlem3.1, hSA_star, hSA_unsafe⟩,
    ⟨hrelStar, hsafeStar, hnot_safe⟩, hrelSpec.1.1, hrelSpec.2.2.1, hrelSpec.2.2.2,
    (hV_eq .a).trans hca, (hV_eq .b).trans hcb_val, (hV_eq .c).trans hcc, hcb_val⟩

end Papers.arxiv_2109_03307
