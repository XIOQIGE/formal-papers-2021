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
public import Papers.arxiv_2109_03307.ConstrainedProblem
public import Papers.arxiv_2109_03307.CountableBellman
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Safety-Constrained Duality and Constant-Multiplier Bellman Equations

This module formalizes Section VIII and Section IX.A of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
`hadamardLagrangian`, `hadamardDualFun`, `hadamardDualOpt`, multiplier locality, and weak duality;
constant-multiplier Green, Laplacian, and Bellman equations (`constDualBellmanOp`,
`hadamardDualFun_const_bellman`); single-state strong duality (`thm_singleState_strongDuality`),
subsingleton uniform strong duality (`thm_constraintOptimisation_subsingleton`), the scalar pure LP
(`thm_scalarPureLP_strongDuality`), and countable-space multiplier Green representation and LP weak
duality (`hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub`,
`scalarPureLP_le_singleStateConstrainedValue_countable`). Finite and infinite-carrier
counterexamples live in `Papers.arxiv_2109_03307.ConstrainedDualityCounterexamples`.

## Main declarations

* `Papers.arxiv_2109_03307.hadamardLagrangian`, `Papers.arxiv_2109_03307.hadamardDualFun`,
  `Papers.arxiv_2109_03307.hadamardDualOpt`, `Papers.arxiv_2109_03307.constDualBellmanOp`
* `Papers.arxiv_2109_03307.hadamardLagrangian_const_eq_mdpGreenOp`,
  `Papers.arxiv_2109_03307.mdpLaplacian_hadamardLagrangian_const`,
  `Papers.arxiv_2109_03307.hadamardDualFun_const_bellman`
* `Papers.arxiv_2109_03307.thm_singleState_strongDuality`,
  `Papers.arxiv_2109_03307.thm_constraintOptimisation_subsingleton`,
  `Papers.arxiv_2109_03307.thm_scalarPureLP_strongDuality`
* `Papers.arxiv_2109_03307.hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub`,
  `Papers.arxiv_2109_03307.scalarPureLP_le_singleStateConstrainedValue_countable`

## Source correspondence

* `\label{Eq.Saddle}`, `\label{Thm.ConstraintOptimisation}` — `hadamardLagrangian`,
  `hadamardDualFun`, `hadamardDualOpt`, `thm_singleState_strongDuality`,
  `thm_constraintOptimisation_subsingleton`, `hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub`.
* `\label{Eq.SaddleBellman}` — `constDualBellmanOp`, `hadamardDualFun_const_bellman`.
* `\label{Subsection.LP}` — `thm_scalarPureLP_strongDuality`,
  `scalarPureLP_le_singleStateConstrainedValue_countable`.

## Formalization notes

* In Section VIII of `arXiv:2109.03307v1` (`\label{Thm.ConstraintOptimisation}`), `L(π, λ)(i)`
  depends only on `λ(i)` (`hadamardDualOpt_eq_iSup_const`), matching
  `singleStateConstrainedValue(i)` (`thm_singleState_strongDuality`) and
  `constrainedOptimalValue(i)` on subsingleton `H`, while strict duality gaps can occur when
  `|H| ≥ 2` and non-constant `λ` breaks `G(π) (K_π ∘ λ) = λ ∘ (G(π) K_π)`.
* Moreover, finiteness `[Finite X] [Finite U]` is essential in Section VIII / IX.A. See
  `Papers.arxiv_2109_03307.ConstrainedDualityCounterexamples` for both finite multi-state and
  infinite-carrier counterexamples.
-/
public section
noncomputable section
open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

section HadamardDuality
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Hadamard-product Lagrangian `L(π, λ)(i) = V_π(i) + λ(i) (S_π(i) - p)` (`\label{Eq.Saddle}`). -/
def hadamardLagrangian (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (π : Policy X U) (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  reachAvoidCost P_c ρ U_forb E π i.1 + lmb i * (safetyFun P_c U_forb E π i.1 - p)
/-- Unfolding identity for `hadamardLagrangian`. -/
theorem hadamardLagrangian_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (π : Policy X U) (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) : hadamardLagrangian P_c ρ U_forb E p π lmb =
      fun i ↦ reachAvoidCost P_c ρ U_forb E π i.1 + lmb i * (safetyFun P_c U_forb E π i.1 - p) := by
  rfl
/-- Coordinate evaluation of `hadamardLagrangian`. -/
@[simp, grind =] theorem hadamardLagrangian_apply (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (U_forb E : Set X) (p : ℝ) (π : Policy X U) (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    hadamardLagrangian P_c ρ U_forb E p π lmb i =
      reachAvoidCost P_c ρ U_forb E π i.1 + lmb i * (safetyFun P_c U_forb E π i.1 - p) := by rfl
/-- Vector representation `L(π, λ) = V_π|_H + λ ∘ (S_π|_H - p 1_H)` (`\label{Eq.Saddle}`). -/
theorem hadamardLagrangian_eq_add_hadamardProd (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    (U_forb E : Set X) (p : ℝ) (π : Policy X U) (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) :
    hadamardLagrangian P_c ρ U_forb E p π lmb =
      (fun i : ↥(U_forb ∪ E)ᶜ ↦ reachAvoidCost P_c ρ U_forb E π i.1) + hadamardProd lmb
        ((fun i : ↥(U_forb ∪ E)ᶜ ↦ safetyFun P_c U_forb E π i.1) - p • onesVec ↥(U_forb ∪ E)ᶜ) := by
  ext i; simp [hadamardLagrangian_apply]
/-- Hadamard dual function `q(λ)(i) = \inf_π L(π, λ)(i)` (`\label{Thm.ConstraintOptimisation}`). -/
def hadamardDualFun (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  ⨅ π : Policy X U, hadamardLagrangian P_c ρ U_forb E p π lmb i
/-- Unfolding identity for `hadamardDualFun`. -/
theorem hadamardDualFun_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : hadamardDualFun P_c ρ U_forb E p lmb i =
      ⨅ π : Policy X U, hadamardLagrangian P_c ρ U_forb E p π lmb i := by rfl
/-- Hadamard dual optimum `q^*(i) = \sup_{λ ≥ 0} q(λ)(i)` (`\label{Thm.ConstraintOptimisation}`). -/
def hadamardDualOpt (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  ⨆ lmb : {f : ↥(U_forb ∪ E)ᶜ → ℝ // ∀ j, 0 ≤ f j}, hadamardDualFun P_c ρ U_forb E p lmb.1 i
/-- Unfolding identity for `hadamardDualOpt`. -/
theorem hadamardDualOpt_def (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (i : ↥(U_forb ∪ E)ᶜ) : hadamardDualOpt P_c ρ U_forb E p i =
      ⨆ lmb : {f : ↥(U_forb ∪ E)ᶜ → ℝ // ∀ j, 0 ≤ f j},
        hadamardDualFun P_c ρ U_forb E p lmb.1 i := by rfl
/-- Pointwise locality of `hadamardDualFun` in the multiplier: `q(λ)(i)` depends only on `λ(i)`. -/
theorem hadamardDualFun_eq_const (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X) (p : ℝ)
    (lmb : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : hadamardDualFun P_c ρ U_forb E p lmb i =
      hadamardDualFun P_c ρ U_forb E p (fun _ ↦ lmb i) i := by
  rw [hadamardDualFun_def, hadamardDualFun_def]; simp_rw [hadamardLagrangian_apply]
/-- Optimizing `hadamardDualFun` over vector `λ ≥ 0` at `i` reduces to constant `c ≥ 0`. -/
theorem hadamardDualOpt_eq_iSup_const (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ) : hadamardDualOpt P_c ρ U_forb E p i =
      ⨆ c : {c : ℝ // 0 ≤ c}, hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c.1) i := by
  rw [hadamardDualOpt_def, iSup, iSup]; congr 1; ext y; constructor
  · rintro ⟨lmb, rfl⟩; exact ⟨⟨lmb.1 i, lmb.2 i⟩, (hadamardDualFun_eq_const _ _ _ _ _ _ _).symm⟩
  · rintro ⟨c, rfl⟩; exact ⟨⟨fun _ ↦ c.1, fun _ ↦ c.2⟩, rfl⟩
/-- Lower bound and boundedness below of `hadamardLagrangian` under nonnegative costs and
multipliers. -/
theorem bddBelow_hadamardLagrangian (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    (hρ : ∀ u x, 0 ≤ ρ u x) (U_forb E : Set X) (p : ℝ) {lmb : ↥(U_forb ∪ E)ᶜ → ℝ}
    (hlmb : ∀ j, 0 ≤ lmb j) (i : ↥(U_forb ∪ E)ᶜ) :
    (∀ π : Policy X U, -(lmb i * p) ≤ hadamardLagrangian P_c ρ U_forb E p π lmb i) ∧
      BddBelow (Set.range fun π : Policy X U ↦ hadamardLagrangian P_c ρ U_forb E p π lmb i) := by
  have h : ∀ π, -(lmb i * p) ≤ hadamardLagrangian P_c ρ U_forb E p π lmb i := fun π ↦ by
    rw [hadamardLagrangian_apply]; nlinarith [hlmb i,
      reachAvoidCost_nonneg P_c hρ U_forb E π i.1, safetyFun_nonneg P_c U_forb E π i.1]
  exact ⟨h, ⟨-(lmb i * p), by rintro _ ⟨π, rfl⟩; exact h π⟩⟩
/-- Weak duality of `hadamardDualFun` against any single-state feasible policy `S_π(i) ≤ p`. -/
theorem hadamardDualFun_le_of_safety_le (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    (p : ℝ) {lmb : ↥(U_forb ∪ E)ᶜ → ℝ} (hlmb : ∀ j, 0 ≤ lmb j) {π : Policy X U}
    {i : ↥(U_forb ∪ E)ᶜ} (hπ : safetyFun P_c U_forb E π i.1 ≤ p)
    (hb : BddBelow (Set.range fun π' : Policy X U ↦ hadamardLagrangian P_c ρ U_forb E p π' lmb i)) :
    hadamardDualFun P_c ρ U_forb E p lmb i ≤ reachAvoidCost P_c ρ U_forb E π i.1 := by
  rw [hadamardDualFun_def]; refine (ciInf_le hb π).trans ?_
  rw [hadamardLagrangian_apply]; nlinarith [hlmb i, sub_nonpos.2 hπ]
/-- Weak duality against `singleStateConstrainedValue`: `q^*(i) ≤ \inf { V_π(i) | S_π(i) ≤ p }`. -/
theorem hadamardDualOpt_le_singleStateConstrainedValue (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    (hρ : ∀ u x, 0 ≤ ρ u x) {U_forb E : Set X} (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ)
    (hne : (singleStateSafePolicies P_c U_forb E p i.1).Nonempty) :
    hadamardDualOpt P_c ρ U_forb E p i ≤ singleStateConstrainedValue P_c ρ U_forb E p i.1 := by
  have : Nonempty ↥(singleStateSafePolicies P_c U_forb E p i.1) := hne.to_subtype
  have : Nonempty {f : ↥(U_forb ∪ E)ᶜ → ℝ // ∀ j, 0 ≤ f j} := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
  rw [hadamardDualOpt_def]; refine ciSup_le fun lmb ↦ ?_; rw [singleStateConstrainedValue_def]
  exact le_ciInf fun π ↦ hadamardDualFun_le_of_safety_le P_c ρ U_forb E p lmb.2
    ((mem_singleStateSafePolicies_iff _ _ _ _ _ _).1 π.2)
    (bddBelow_hadamardLagrangian P_c hρ U_forb E p lmb.2 i).2
/-- Weak duality against `constrainedOptimalValue` (`\label{Thm.ConstraintOptimisation}`). -/
theorem hadamardDualOpt_le_constrainedOptimalValue (P_c : X → U → PMF X) {ρ : U → X → ℝ}
    (hρ : ∀ u x, 0 ≤ ρ u x) {U_forb E : Set X} (p : ℝ)
    (hne : (safePolicies P_c U_forb E p).Nonempty) (i : ↥(U_forb ∪ E)ᶜ) :
    hadamardDualOpt P_c ρ U_forb E p i ≤ constrainedOptimalValue P_c ρ U_forb E p i.1 :=
  (hadamardDualOpt_le_singleStateConstrainedValue P_c hρ p i ⟨hne.some,
    (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 ((mem_safePolicies_iff _ _ _ _ _).1
      hne.some_mem i.1 i.2)⟩).trans (singleStateConstrainedValue_le_constrainedOptimalValue P_c hρ
        p hne i.2)
end HadamardDuality

/-- Constant-multiplier dual Bellman operator on `(U_forb ∪ E)ᶜ` (`\label{Eq.SaddleBellman}`). -/
def constDualBellmanOp {X U : Type*} [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (p c : ℝ) (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) : ℝ :=
  ⨅ π : Policy X U, (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ V + stageCostVec ρ (U_forb ∪ E)ᶜ π +
    c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π -
    (c * p) • (mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ)) i
/-- Unfolding identity for `constDualBellmanOp`. -/
theorem constDualBellmanOp_def {X U : Type*} [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (p c : ℝ) (V : ↥(U_forb ∪ E)ᶜ → ℝ) (i : ↥(U_forb ∪ E)ᶜ) :
    constDualBellmanOp P_c ρ U_forb E p c V i = ⨅ π : Policy X U,
      (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π *ᵥ V + stageCostVec ρ (U_forb ∪ E)ᶜ π +
        c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π -
        (c * p) • (mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ)) i := by rfl

private theorem constDualStageVec_eq {X U : Type*} [DecidableEq X] [Fintype U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) (U_forb E : Set X)
    [Fintype ↥(U_forb ∪ E)ᶜ] (p c : ℝ) (π : Policy X U) (j : ↥(U_forb ∪ E)ᶜ) :
    (∑ u : U, (π j.1 u).toReal * (ρ u j.1 + c * (∑' k : U_forb, (P_c j.1 u k.1).toReal) -
        c * p * (1 - ∑ m : ↥(U_forb ∪ E)ᶜ, (P_c j.1 u m.1).toReal))) =
      (stageCostVec ρ (U_forb ∪ E)ᶜ π + c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π -
        (c * p) • (mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ)) j := by
  let H := (U_forb ∪ E)ᶜ
  have hlap : (mdpLaplacian P_c H π *ᵥ onesVec ↥H) j = (∑ u : U, policyMatrix π j.1 u) -
      ∑ u : U, policyMatrix π j.1 u * ∑ m : H, (P_c j.1 u m.1).toReal := by
    rw [sum_policyMatrix_row, mdpLaplacian_mulVec, Pi.sub_apply, onesVec_apply, Matrix.mulVec,
      dotProduct]; simp_rw [onesVec_apply, mul_one, mdpTabooMatrix_apply_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  change _ = stageCostVec ρ H π j + c * forbiddenStepVec P_c U_forb H π j -
    (c * p) * (mdpLaplacian P_c H π *ᵥ onesVec ↥H) j
  rw [hlap, stageCostVec_apply, forbiddenStepVec_apply, tsum_fintype, mul_sub, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [policyMatrix_apply]; ring

section ConstantMultiplierBellman
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U]

/-- Constant-multiplier Green representation `L(π, c 1_H) = G(π) (R_π + c K_π) - (c p) 1_H`. -/
theorem hadamardLagrangian_const_eq_mdpGreenOp_sub (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p c : ℝ) (π : Policy X U) (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ c) = mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ
      (stageCostVec ρ (U_forb ∪ E)ᶜ π + c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π) -
        (c * p) • onesVec ↥(U_forb ∪ E)ᶜ := by
  have hV := reachAvoidCost_restrict_eq_mdpGreenOp_mulVec hT hρUE
  have hS := (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π hT).1
  ext i; rw [hadamardLagrangian_apply, congrFun hV i, congrFun hS i, Matrix.mulVec_add,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, onesVec_apply,
    smul_eq_mul, smul_eq_mul]; ring
/-- Constant-multiplier Green identity `L(π, c 1_H) = G(π) (R_π + c K_π - (c p) Δ(π) 1_H)`
(`\label{Thm.ConstraintOptimisation}`). -/
theorem hadamardLagrangian_const_eq_mdpGreenOp (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p c : ℝ) (π : Policy X U) (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ c) = mdpGreenOp P_c (U_forb ∪ E)ᶜ π *ᵥ
      (stageCostVec ρ (U_forb ∪ E)ᶜ π + c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π -
        (c * p) • (mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ)) := by
  cases nonempty_fintype X; rw [hadamardLagrangian_const_eq_mdpGreenOp_sub P_c ρ hUE p c π hT hρUE,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, mdpGreenOp_mul_mdpLaplacian hT,
    Matrix.one_mulVec]
/-- Constant-multiplier Laplacian identity `Δ(π) (L(π, c 1_H) + (c p) 1_H) = R_π + c K_π`
(`\label{Thm.ConstraintOptimisation}`). -/
theorem mdpLaplacian_hadamardLagrangian_const (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p c : ℝ) (π : Policy X U) (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ
      (hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ c) + (c * p) • onesVec ↥(U_forb ∪ E)ᶜ) =
      stageCostVec ρ (U_forb ∪ E)ᶜ π + c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π := by
  cases nonempty_fintype X; rw [hadamardLagrangian_const_eq_mdpGreenOp_sub P_c ρ hUE p c π hT hρUE,
    sub_add_cancel]; exact (mdpLaplacian_mulVec_eq_iff hT).2 rfl

/-- Constant-multiplier Bellman fixed-point uniqueness, simultaneous pure-policy attainment,
value-iteration convergence, and greatest-subsolution characterization (`\label{Eq.SaddleBellman}`).
-/
theorem hadamardDualFun_const_bellman [Nonempty U] (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ]
    (p c : ℝ) (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) :
    let q_c : ↥(U_forb ∪ E)ᶜ → ℝ := hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c)
    (q_c = constDualBellmanOp P_c ρ U_forb E p c q_c ∧
      ∀ V : ↥(U_forb ∪ E)ᶜ → ℝ, V = constDualBellmanOp P_c ρ U_forb E p c V → V = q_c) ∧
    (∃ d : X → U, hadamardLagrangian P_c ρ U_forb E p (purePolicy d) (fun _ ↦ c) = q_c) ∧
    (∀ q₀ : ↥(U_forb ∪ E)ᶜ → ℝ,
      Tendsto (fun n ↦ (constDualBellmanOp P_c ρ U_forb E p c)^[n] q₀) atTop (𝓝 q_c)) ∧
    IsGreatest {V : ↥(U_forb ∪ E)ᶜ → ℝ | ∀ π : Policy X U, mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ V ≤
      stageCostVec ρ (U_forb ∪ E)ᶜ π + c • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π -
        (c * p) • (mdpLaplacian P_c (U_forb ∪ E)ᶜ π *ᵥ onesVec ↥(U_forb ∪ E)ᶜ)} q_c := by
  cases nonempty_fintype X; let H := (U_forb ∪ E)ᶜ
  let r : U → H → ℝ := fun u j ↦ ρ u j.1 + c * (∑' k : U_forb, (P_c j.1 u k.1).toReal) -
    c * p * (1 - ∑ m : H, (P_c j.1 u m.1).toReal)
  have hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H := fun d ↦ hT _
  have hspec := rectBellmanOp_spec P_c r (fun _ ↦ Set.univ_nonempty)
    (fun _ ↦ isClosed_image_pmf_univ U) hd
  let e : ↥(rectPolicySet (X := X) (U := U) (H := H) (fun _ ↦ Set.univ)) ≃ Policy X U :=
    ⟨Subtype.val, fun π ↦ ⟨π, (mem_rectPolicySet_iff _ π).2 fun _ ↦ Set.mem_univ _⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hr : ∀ π : Policy X U, (fun j : H ↦ ∑ u : U, (π j.1 u).toReal * r u j) = stageCostVec ρ H π +
      c • forbiddenStepVec P_c U_forb H π - (c * p) • (mdpLaplacian P_c H π *ᵥ onesVec ↥H) :=
    fun π ↦ funext fun j ↦ constDualStageVec_eq P_c ρ U_forb E p c π j
  have hq : hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c) = fun i : H ↦
      ⨅ π : ↥(rectPolicySet (H := H) (fun _ ↦ Set.univ)),
        (mdpGreenOp P_c H π.1 *ᵥ fun j ↦ ∑ u : U, (π.1 j.1 u).toReal * r u j) i := by
    ext i; rw [hadamardDualFun_def]; refine (e.iInf_congr fun π ↦ ?_).symm
    simp only [e, Equiv.coe_fn_mk]
    rw [hr π.1, ← hadamardLagrangian_const_eq_mdpGreenOp P_c ρ hUE p c π.1 (hT _) hρUE]
  have hb : rectBellmanOp P_c r (fun _ ↦ Set.univ) = constDualBellmanOp P_c ρ U_forb E p c := by
    ext V i; rw [rectBellmanOp_def, constDualBellmanOp_def]; refine e.iInf_congr fun π ↦ ?_
    simp only [e, Equiv.coe_fn_mk]; have hj := congrFun (hr π.1) i
    dsimp only [H] at hj; simp only [Pi.sub_apply, Pi.add_apply] at hj ⊢; linarith
  have hs : {V : H → ℝ | ∀ π : Policy X U, mdpLaplacian P_c H π *ᵥ V ≤ stageCostVec ρ H π +
        c • forbiddenStepVec P_c U_forb H π - (c * p) • (mdpLaplacian P_c H π *ᵥ onesVec ↥H)} =
      {V : H → ℝ | ∀ π ∈ rectPolicySet (H := H) (fun _ ↦ Set.univ),
        mdpLaplacian P_c H π *ᵥ V ≤ fun j ↦ ∑ u : U, (π j.1 u).toReal * r u j} := by
    ext V; simp only [Set.mem_ofPred_eq, mem_rectPolicySet_iff, Set.mem_univ, implies_true,
      forall_const]; exact forall_congr' fun π ↦ by rw [hr π]
  intro q_c; dsimp only [q_c]
  refine ⟨⟨by rw [hq, ← hb]; exact hspec.1.1, fun V hV ↦ by rw [hq]; exact hspec.1.2 V (hb ▸ hV)⟩,
    ?_, fun q₀ ↦ by rw [hq, ← hb]; exact hspec.2.2.1 q₀, by rw [hq, hs]; exact hspec.2.2.2⟩
  obtain ⟨d, hd_att⟩ := exists_pure_policy_attain_rectBellmanOp_univ P_c r hd; refine ⟨d, ?_⟩
  rw [hq, hd_att, hadamardLagrangian_const_eq_mdpGreenOp P_c ρ hUE p c _ (hT _) hρUE]
  congr 1; simpa [policyMatrix_apply] using (hr (purePolicy d)).symm
end ConstantMultiplierBellman

section OccupationPolytopeHelpers
variable {X U : Type*} [DecidableEq X] [Fintype U]
private def occPolytope (P_c : X → U → PMF X) (H : Set X) [Fintype H] (i : H) : Set (H × U → ℝ) :=
  {x | (∀ ju : H × U, 0 ≤ x ju) ∧ ∀ k : H, (∑ u : U, x (k, u)) -
    (∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal) = if k = i then 1 else 0}
private def occMap (P_c : X → U → PMF X) (H : Set X) [Fintype H] (i : H) (π : Policy X U)
    (ju : H × U) : ℝ := mdpGreenOp P_c H π i ju.1 * policyMatrix π ju.1.1 ju.2
private theorem convex_and_isCompact_occPolytope [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] [Nonempty U] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) (i : H) :
    Convex ℝ (occPolytope P_c H i) ∧ IsCompact (occPolytope P_c H i) := by
  refine ⟨fun x hx y hy a b ha hb hab ↦ ⟨fun ju ↦ add_nonneg (mul_nonneg ha (hx.1 ju))
    (mul_nonneg hb (hy.1 ju)), fun k ↦ ?_⟩, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : (∑ u : U, (a * x (k, u) + b * y (k, u))) -
        ∑ j : H, ∑ u : U, (a * x (j, u) + b * y (j, u)) * (P_c j.1 u k.1).toReal =
        a * ((∑ u : U, x (k, u)) - ∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal) +
          b * ((∑ u : U, y (k, u)) - ∑ j : H, ∑ u : U, y (j, u) * (P_c j.1 u k.1).toReal) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
    rw [hlin, hx.2 k, hy.2 k, ← add_mul, hab, one_mul]
  · have hcl : IsClosed (occPolytope P_c H i) := by
      rw [show occPolytope P_c H i = (⋂ ju : H × U, {x : H × U → ℝ | 0 ≤ x ju}) ∩
          ⋂ k : H, {x : H × U → ℝ | (∑ u : U, x (k, u)) -
            (∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal) = if k = i then 1 else 0} by
        ext x; simp [occPolytope]]
      exact (isClosed_iInter fun ju ↦ isClosed_le continuous_const (continuous_apply ju)).inter
        (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) continuous_const)
    obtain ⟨w, γ, hw1, _, hγ1, hlyap⟩ := exists_lyapunov_weight_of_forall_pure P_c H hd
    refine IsCompact.of_isClosed_subset (s := Set.pi Set.univ fun _ : H × U ↦ Set.Icc (0 : ℝ)
      (w i / (1 - γ))) (isCompact_univ_pi fun _ ↦ isCompact_Icc) hcl fun x hx ju _ ↦ ?_
    have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
    have hflow_w : ∑ k : H, ((∑ u : U, x (k, u)) -
        (∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal)) * w k = w i := by simp [hx.2]
    have hdouble : ∑ k : H, (∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal) * w k ≤
        γ * ∑ j : H, (∑ u : U, x (j, u)) * w j := by
      have heq : ∑ k : H, (∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal) * w k =
          ∑ j : H, ∑ u : U, x (j, u) * ∑ k : H, (P_c j.1 u k.1).toReal * w k := by
        simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [heq, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_le_sum fun u _ ↦
        (mul_le_mul_of_nonneg_left (hlyap j u) (hx.1 (j, u))).trans_eq (by ring)
    simp_rw [sub_mul] at hflow_w; rw [Finset.sum_sub_distrib] at hflow_w
    have hju : x ju ≤ ∑ j : H, (∑ u : U, x (j, u)) * w j := by
      rw [show (∑ j : H, (∑ u : U, x (j, u)) * w j) = ∑ kw : H × U, x kw * w kw.1 by
        rw [Fintype.sum_prod_type]; simp_rw [Finset.sum_mul]]
      exact (le_mul_of_one_le_right (hx.1 ju) (hw1 ju.1)).trans
        (Finset.single_le_sum (f := fun kw : H × U ↦ x kw * w kw.1)
          (fun kw _ ↦ mul_nonneg (hx.1 kw) (by linarith [hw1 kw.1])) (Finset.mem_univ ju))
    exact ⟨hx.1 ju, (le_div_iff₀ h1γ).2 (by nlinarith)⟩
private theorem range_occMap_eq_occPolytope [MeasurableSpace X] [DiscreteMeasurableSpace X]
    [Finite X] [Nonempty U] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) H) (i : H) :
    Set.range (occMap P_c H i) = occPolytope P_c H i := by
  classical
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd; ext x; constructor
  · rintro ⟨π, rfl⟩; refine ⟨fun ju ↦ mul_nonneg (mdpGreenOp_nonneg P_c H π i ju.1)
      (policyMatrix_nonneg π ju.1.1 ju.2), fun k ↦ ?_⟩
    have h1 : ∑ u : U, occMap P_c H i π (k, u) = mdpGreenOp P_c H π i k := by
      simp_rw [occMap, ← Finset.mul_sum, sum_policyMatrix_row, mul_one]
    have h2 : ∑ j : H, ∑ u : U, occMap P_c H i π (j, u) * (P_c j.1 u k.1).toReal =
        (mdpGreenOp P_c H π * mdpTabooMatrix P_c H π) i k := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [occMap, mul_assoc, ← Finset.mul_sum, mdpTabooMatrix_apply_sum]
    have hinv := congrFun (congrFun (mdpGreenOp_mul_mdpLaplacian (hTall π)) i) k
    rw [mdpLaplacian_def, mul_sub, mul_one, Matrix.sub_apply, Matrix.one_apply] at hinv
    rw [h1, h2]; by_cases hik : k = i <;> simp_all [eq_comm]
  · intro hx; let s : H → ℝ := fun j ↦ ∑ u : U, x (j, u)
    let π : Policy X U := fun y ↦ if hy : y ∈ H then if hs : 0 < s ⟨y, hy⟩ then
      pmfEquivStdSimplex.symm
        { weights := Finsupp.equivFunOnFinite.symm fun u ↦ x (⟨y, hy⟩, u) / s ⟨y, hy⟩
          nonneg := fun u ↦ by simp [div_nonneg (hx.1 (⟨y, hy⟩, u)) hs.le]
          total := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
            change ∑ u : U, x (⟨y, hy⟩, u) / s ⟨y, hy⟩ = 1
            rw [← Finset.sum_div]; exact div_self hs.ne' }
      else PMF.pure (Classical.arbitrary U) else PMF.pure (Classical.arbitrary U)
    have hsπ : ∀ (j : H) (u : U), s j * policyMatrix π j.1 u = x (j, u) := fun j u ↦ by
      rw [policyMatrix_apply]; simp only [π, j.2, ↓reduceDIte]; split_ifs with hs
      · rw [pmfEquivStdSimplex_symm_apply, show (Finsupp.equivFunOnFinite.symm
            fun v : U ↦ x (j, v) / s j) u = x (j, u) / s j by simp,
          ENNReal.toReal_ofReal (div_nonneg (hx.1 (j, u)) hs.le), mul_div_cancel₀ _ hs.ne']
      · have hs0 : s j = 0 := le_antisymm (not_lt.1 hs) (Finset.sum_nonneg fun v _ ↦ hx.1 (j, v))
        rw [hs0, (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦ hx.1 (j, v)).1 hs0 u
          (Finset.mem_univ u), zero_mul]
    have hvec : s ᵥ* mdpLaplacian P_c H π = fun k : H ↦ if k = i then 1 else 0 := by
      ext k; rw [mdpLaplacian_def, Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply,
        Matrix.vecMul, dotProduct, show ∑ j : H, s j * mdpTabooMatrix P_c H π j k =
          ∑ j : H, ∑ u : U, x (j, u) * (P_c j.1 u k.1).toReal from Finset.sum_congr rfl fun j _ ↦ by
            rw [mdpTabooMatrix_apply_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by rw [← mul_assoc, hsπ j u]]; exact hx.2 k
    have hm := congrArg (· ᵥ* mdpGreenOp P_c H π) hvec
    rw [Matrix.vecMul_vecMul, mdpLaplacian_mul_mdpGreenOp (hTall π), Matrix.vecMul_one] at hm
    refine ⟨π, funext fun ju ↦ ?_⟩; have hsj : s ju.1 = mdpGreenOp P_c H π i ju.1 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hm ju.1
    rw [occMap, ← hsj, hsπ ju.1 ju.2]
end OccupationPolytopeHelpers
section SingleStateStrongDuality
private lemma exists_nonneg_mult_of_compact_convex {Z : Set (ℝ × ℝ)} (hZc : IsCompact Z)
    (hZv : Convex ℝ Z) {vStar p ε : ℝ} (hε : 0 < ε) (hStar : ∃ s ≤ p, (vStar, s) ∈ Z)
    (hmin : ∀ z ∈ Z, z.2 ≤ p → vStar ≤ z.1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ Z, vStar - ε ≤ z.1 + c * (z.2 - p) := by
  by_contra! hno; have hdisj : Disjoint (Set.Iic (vStar - ε) ×ˢ Set.Iic p) Z :=
    Set.disjoint_left.2 fun z hzK hzZ ↦ by
      have hge := hmin z hzZ hzK.2; have hle : z.1 ≤ vStar - ε := hzK.1; linarith
  obtain ⟨f, u, v, hfK, huv, hfZ⟩ := geometric_hahn_banach_closed_compact
    ((convex_Iic (vStar - ε)).prod (convex_Iic p)) (isClosed_Iic.prod isClosed_Iic) hZv hZc hdisj
  let α : ℝ := f (1, 0); let β : ℝ := f (0, 1)
  have hf_eq : ∀ a b : ℝ, f (a, b) = a * α + b * β := fun a b ↦ by
    rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp,
      map_add, map_smul, map_smul]; simp [α, β]
  have hβ_nn : 0 ≤ β := by
    by_contra! hβ_neg; let M : ℝ := (|(vStar - ε) * α + p * β - u| + 1) / (-β)
    have hM_pos : 0 < M := div_pos (by positivity) (neg_pos.2 hβ_neg)
    have hlt_u := hfK (vStar - ε, p - M) ⟨le_rfl, show p - M ≤ p by linarith⟩
    have hMβ : (p - M) * β = p * β + (|(vStar - ε) * α + p * β - u| + 1) := by
      rw [sub_mul, show M * β = -(M * (-β)) by ring, div_mul_cancel₀ _ (neg_pos.2 hβ_neg).ne']; ring
    rw [hf_eq, hMβ] at hlt_u; linarith [neg_le_abs ((vStar - ε) * α + p * β - u)]
  obtain ⟨sStar, hs_le, hzStar⟩ := hStar
  have hK0 := hfK (vStar - ε, p) ⟨le_rfl, le_rfl⟩; have hZS := hfZ _ hzStar; rw [hf_eq] at hK0 hZS
  have hα_pos : 0 < α := by nlinarith [mul_le_mul_of_nonneg_right hs_le hβ_nn]
  obtain ⟨z, hzZ, hz_lt⟩ := hno (β / α) (div_nonneg hβ_nn hα_pos.le); have hz := hfZ z hzZ
  rw [hf_eq] at hz; have hcα : β / α * (z.2 - p) * α = (z.2 - p) * β := by field_simp [hα_pos.ne']
  have hmul := (mul_lt_mul_iff_left₀ hα_pos).2 hz_lt; nlinarith
/-- Single-initial-state CMDP policy attainment and strong duality
(`\label{Thm.ConstraintOptimisation}` at a fixed initial state `i ∈ (U_forb ∪ E)ᶜ`). -/
theorem thm_singleState_strongDuality {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Finite U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) {U_forb E : Set X} (hUE : Disjoint U_forb E) (p : ℝ)
    (i : ↥(U_forb ∪ E)ᶜ)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (hfeas : ∃ π₀ : Policy X U, safetyFun P_c U_forb E π₀ i.1 ≤ p) :
    (∃ πStar ∈ singleStateSafePolicies P_c U_forb E p i.1,
      reachAvoidCost P_c ρ U_forb E πStar i.1 = singleStateConstrainedValue P_c ρ U_forb E p i.1) ∧
    hadamardDualOpt P_c ρ U_forb E p i = singleStateConstrainedValue P_c ρ U_forb E p i.1 := by
  classical
  cases nonempty_fintype X; cases nonempty_fintype U; let H := (U_forb ∪ E)ᶜ
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  let evalPair : (H × U → ℝ) → ℝ × ℝ := fun x ↦ (∑ ju : H × U, x ju * ρ ju.2 ju.1.1,
    ∑ ju : H × U, x ju * ∑ k : U_forb, (P_c ju.1.1 ju.2 k.1).toReal)
  have heval : ∀ π : Policy X U, evalPair (occMap P_c H i π) =
      (reachAvoidCost P_c ρ U_forb E π i.1, safetyFun P_c U_forb E π i.1) := fun π ↦ by
    have hV := congrFun (reachAvoidCost_restrict_eq_mdpGreenOp_mulVec (hTall π) hρUE) i
    have hS := congrFun (lemma_matrixSafety_of_isTabooTransientOn P_c hUE π (hTall π)).1 i
    dsimp only [evalPair]; ext <;> dsimp only
    · rw [hV, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl ?_
      intro j _; rw [stageCostVec_apply, Finset.mul_sum]; simp_rw [occMap, mul_assoc]; rfl
    · rw [hS, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]; refine Finset.sum_congr rfl ?_
      intro j _; rw [forbiddenStepVec_eq_sum, Finset.mul_sum]; simp_rw [occMap, mul_assoc]; rfl
  obtain ⟨hP_conv, hP_comp⟩ := convex_and_isCompact_occPolytope P_c H hd i
  let Z : Set (ℝ × ℝ) := evalPair '' occPolytope P_c H i
  have hZ_range : Z = Set.range fun π : Policy X U ↦
      (reachAvoidCost P_c ρ U_forb E π i.1, safetyFun P_c U_forb E π i.1) := by
    dsimp only [Z]; rw [← range_occMap_eq_occPolytope P_c H hd i, ← Set.range_comp]
    exact congrArg Set.range (funext heval)
  have hZ_comp : IsCompact Z := hP_comp.image (by fun_prop)
  have hZ_conv : Convex ℝ Z := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hP_conv hx hy ha hb hab, ?_⟩
    dsimp only [evalPair]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
      Prod.snd_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  let Zfeas : Set (ℝ × ℝ) := Z ∩ (Set.univ ×ˢ Set.Iic p); obtain ⟨π₀, hπ₀⟩ := hfeas
  have hZfeas_ne : Zfeas.Nonempty := ⟨(reachAvoidCost P_c ρ U_forb E π₀ i.1,
    safetyFun P_c U_forb E π₀ i.1), by rw [hZ_range]; exact ⟨π₀, rfl⟩, Set.mem_univ _, hπ₀⟩
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := (hZ_comp.inter_right
    (isClosed_univ.prod isClosed_Iic)).exists_isMinOn hZfeas_ne continuous_fst.continuousOn
  rw [hZ_range] at hzStar_mem; rcases hzStar_mem with ⟨⟨πStar, rfl⟩, _, hsStar⟩
  have hπStar_mem : πStar ∈ singleStateSafePolicies P_c U_forb E p i.1 :=
    (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 hsStar
  have hmin_all : ∀ π : ↥(singleStateSafePolicies P_c U_forb E p i.1),
      reachAvoidCost P_c ρ U_forb E πStar i.1 ≤ reachAvoidCost P_c ρ U_forb E π.1 i.1 := fun π ↦ by
    have hm : (reachAvoidCost P_c ρ U_forb E π.1 i.1, safetyFun P_c U_forb E π.1 i.1) ∈ Zfeas :=
      ⟨by rw [hZ_range]; exact ⟨π.1, rfl⟩, Set.mem_univ _,
        (mem_singleStateSafePolicies_iff _ _ _ _ _ _).1 π.2⟩; exact hzStar_min hm
  let vStar := reachAvoidCost P_c ρ U_forb E πStar i.1
  have hvStar_eq : vStar = singleStateConstrainedValue P_c ρ U_forb E p i.1 := by
    have : Nonempty ↥(singleStateSafePolicies P_c U_forb E p i.1) := ⟨⟨πStar, hπStar_mem⟩⟩
    have hbd : BddBelow (Set.range fun π : ↥(singleStateSafePolicies P_c U_forb E p i.1) ↦
        reachAvoidCost P_c ρ U_forb E π.1 i.1) := ⟨vStar, by rintro _ ⟨π, rfl⟩; exact hmin_all π⟩
    rw [singleStateConstrainedValue_def]
    exact le_antisymm (le_ciInf hmin_all) (ciInf_le hbd ⟨πStar, hπStar_mem⟩)
  refine ⟨⟨πStar, hπStar_mem, hvStar_eq⟩, ?_⟩; rw [← hvStar_eq]
  have hbd_lag : ∀ lmb : H → ℝ, BddBelow (Set.range fun π : Policy X U ↦
      hadamardLagrangian P_c ρ U_forb E p π lmb i) := fun lmb ↦ by
    rw [show (Set.range fun π : Policy X U ↦ hadamardLagrangian P_c ρ U_forb E p π lmb i) =
      (fun z : ℝ × ℝ ↦ z.1 + lmb i * (z.2 - p)) '' Z by rw [hZ_range, ← Set.range_comp]; rfl]
    exact (hZ_comp.image (by fun_prop)).bddBelow
  have hweak_lmb : ∀ lmb : {f : H → ℝ // ∀ j, 0 ≤ f j},
      hadamardDualFun P_c ρ U_forb E p lmb.1 i ≤ vStar := fun lmb ↦
    hadamardDualFun_le_of_safety_le P_c ρ U_forb E p lmb.2 hsStar (hbd_lag lmb.1)
  have : Nonempty {f : H → ℝ // ∀ j, 0 ≤ f j} := ⟨⟨0, fun _ ↦ le_rfl⟩⟩
  refine le_antisymm (by rw [hadamardDualOpt_def]; exact ciSup_le hweak_lmb) ?_
  by_contra! hlt; let ε : ℝ := (vStar - hadamardDualOpt P_c ρ U_forb E p i) / 2
  obtain ⟨c, hc_nn, hlag_z⟩ := exists_nonneg_mult_of_compact_convex hZ_comp hZ_conv
    (ε := ε) (by dsimp only [ε]; linarith) ⟨_, hsStar, by rw [hZ_range]; exact ⟨πStar, rfl⟩⟩
    (fun z hzZ hs ↦ by
      rw [hZ_range] at hzZ; rcases hzZ with ⟨π, rfl⟩
      exact hmin_all ⟨π, (mem_singleStateSafePolicies_iff _ _ _ _ _ _).2 hs⟩)
  have hdual_ge : vStar - ε ≤ hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c) i := by
    rw [hadamardDualFun_def]; refine le_ciInf fun π ↦ ?_
    rw [hadamardLagrangian_apply]; exact hlag_z _ (by rw [hZ_range]; exact ⟨π, rfl⟩)
  have hbd_sup : BddAbove (Set.range fun lmb : {g : H → ℝ // ∀ j, 0 ≤ g j} ↦
      hadamardDualFun P_c ρ U_forb E p lmb.1 i) :=
    ⟨vStar, by rintro _ ⟨lmb, rfl⟩; exact hweak_lmb lmb⟩
  have hopt_ge : vStar - ε ≤ hadamardDualOpt P_c ρ U_forb E p i := by
    rw [hadamardDualOpt_def]; exact hdual_ge.trans (le_ciSup hbd_sup ⟨fun _ ↦ c, fun _ ↦ hc_nn⟩)
  dsimp only [ε] at hopt_ge; linarith
/-- Subsingleton-taboo uniform strong duality (`\label{Thm.ConstraintOptimisation}` when
`(U_forb ∪ E)ᶜ` has at most one state): `hadamardDualOpt(i) = constrainedOptimalValue(i)`. -/
theorem thm_constraintOptimisation_subsingleton {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Finite U] [Nonempty U]
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    [Subsingleton ↥(U_forb ∪ E)ᶜ] (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) (hne : (safePolicies P_c U_forb E p).Nonempty) :
    hadamardDualOpt P_c ρ U_forb E p i = constrainedOptimalValue P_c ρ U_forb E p i.1 := by
  obtain ⟨π₀, hπ₀⟩ := hne; rw [(thm_singleState_strongDuality P_c ρ hUE p i hd hρUE
      ⟨π₀, (mem_safePolicies_iff _ _ _ _ _).1 hπ₀ i.1 i.2⟩).2,
    singleStateConstrainedValue_eq_constrainedOptimalValue_of_subsingleton P_c ρ U_forb E p i]
/-- Scalar-multiplier pure-policy linear program strong duality (`\label{Subsection.LP}`). -/
theorem thm_scalarPureLP_strongDuality {X U : Type*}
    [MeasurableSpace X] [DiscreteMeasurableSpace X] [Finite X] [DecidableEq X]
    [MeasurableSpace U] [DiscreteMeasurableSpace U] [Fintype U] [Nonempty U]
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    {U_forb E : Set X} (hUE : Disjoint U_forb E) [Fintype ↥(U_forb ∪ E)ᶜ] (p : ℝ)
    (i : ↥(U_forb ∪ E)ᶜ)
    (hd : ∀ d : X → U, IsTabooTransientOn (inducedTransition P_c (purePolicy d)) (U_forb ∪ E)ᶜ)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (hfeas : ∃ π₀ : Policy X U, safetyFun P_c U_forb E π₀ i.1 ≤ p) :
    singleStateConstrainedValue P_c ρ U_forb E p i.1 =
      sSup {val : ℝ | ∃ (l : ↥(U_forb ∪ E)ᶜ → ℝ) (μ : ℝ), (∀ j, 0 ≤ l j) ∧ 0 ≤ μ ∧
        (∀ d : X → U, mdpLaplacian P_c (U_forb ∪ E)ᶜ (purePolicy d) *ᵥ l ≤
          stageCostVec ρ (U_forb ∪ E)ᶜ (purePolicy d) +
            μ • forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ (purePolicy d)) ∧ l i - p * μ = val} := by
  classical
  cases nonempty_fintype X; let H := (U_forb ∪ E)ᶜ
  have hTall := (forall_policy_isTabooTransientOn_iff_forall_pure P_c H).2 hd
  obtain ⟨⟨πStar, hπStar, hvStar⟩, hstrong⟩ :=
    thm_singleState_strongDuality P_c ρ hUE p i hd hρUE hfeas
  let LPset : Set ℝ := {val : ℝ | ∃ (l : H → ℝ) (μ : ℝ), (∀ j, 0 ≤ l j) ∧ 0 ≤ μ ∧
    (∀ d : X → U, mdpLaplacian P_c H (purePolicy d) *ᵥ l ≤
      stageCostVec ρ H (purePolicy d) + μ • forbiddenStepVec P_c U_forb H (purePolicy d)) ∧
    l i - p * μ = val}
  have hLP_ub : ∀ val ∈ LPset, val ≤ singleStateConstrainedValue P_c ρ U_forb E p i.1 := by
    rintro val ⟨l, μ, _, hμ, hl_pure, rfl⟩
    obtain ⟨d, hd_eq⟩ := (hadamardDualFun_const_bellman P_c ρ hUE p μ hTall hρUE).2.1
    have hG := mdpGreenOp_mulVec_mono P_c H (purePolicy d) (hl_pure d) i
    rw [Matrix.mulVec_mulVec, mdpGreenOp_mul_mdpLaplacian (hTall _), Matrix.one_mulVec] at hG
    have hlag := congrFun (hadamardLagrangian_const_eq_mdpGreenOp_sub P_c ρ hUE p μ
      (purePolicy d) (hTall _) hρUE) i
    rw [hd_eq, Pi.sub_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at hlag
    have hweak := hadamardDualFun_le_of_safety_le P_c ρ U_forb E p (fun _ ↦ hμ)
      ((mem_singleStateSafePolicies_iff _ _ _ _ _ _).1 hπStar)
      (bddBelow_hadamardLagrangian P_c hρ U_forb E p (fun _ ↦ hμ) i).2
    dsimp only [H] at hG; linarith [hvStar]
  have hwit : ∀ c : ℝ, 0 ≤ c → hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c) i ∈ LPset :=
    fun c hc ↦ by
      let q_c := hadamardDualFun P_c ρ U_forb E p (fun _ ↦ c)
      let l_c : H → ℝ := q_c + (c * p) • onesVec ↥H
      have hG := (hadamardDualFun_const_bellman P_c ρ hUE p c hTall hρUE).2.2.2.1
      have : Nonempty (Policy X U) := ⟨purePolicy fun _ ↦ Classical.arbitrary U⟩
      refine ⟨l_c, c, fun j ↦ ?_, hc, fun d ↦ ?_, ?_⟩
      · have hge : -(c * p) ≤ q_c j := by
          dsimp only [q_c]; rw [hadamardDualFun_def]
          exact le_ciInf (bddBelow_hadamardLagrangian P_c hρ U_forb E p (fun _ ↦ hc) j).1
        simp only [l_c, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]; linarith
      · have hd_le := hG (purePolicy d); dsimp only [l_c, q_c, H] at hd_le ⊢
        rw [Matrix.mulVec_add, Matrix.mulVec_smul]; intro j; have hj := hd_le j
        simp only [Pi.add_apply, Pi.sub_apply] at hj ⊢; linarith
      · simp only [l_c, Pi.add_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul, mul_one]; ring
  refine le_antisymm ?_ (csSup_le ⟨_, hwit 0 le_rfl⟩ hLP_ub)
  rw [← hstrong, hadamardDualOpt_eq_iSup_const]; have : Nonempty {c : ℝ // 0 ≤ c} := ⟨⟨0, le_rfl⟩⟩
  exact ciSup_le fun c ↦ le_csSup ⟨_, hLP_ub⟩ (hwit c.1 c.2)
end SingleStateStrongDuality

section CountableMultiplierDuality
variable {X U : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X] [DecidableEq X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X] [DecidableEq X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U] in
private lemma abs_stageCostKernel_le {ρ : U → X → ℝ} {C : ℝ}
    (hC : ∀ u x, |ρ u x| ≤ C) (H : Set X) (π : Policy X U) (j : H) :
    |stageCostKernel ρ H π j| ≤ C := by
  have hdom : Summable fun u : U ↦ (π j.1 u).toReal * C := by
    simp_rw [← policyMatrix_apply]
    exact (summable_policyMatrix_row π j.1).mul_right C
  have hterm : Summable fun u : U ↦ (π j.1 u).toReal * ρ u j.1 :=
    Summable.of_norm_bounded hdom fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC u j.1) ENNReal.toReal_nonneg
  rw [stageCostKernel_apply, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hterm.norm).trans ?_
  refine (hterm.norm.tsum_le_tsum (fun u ↦ ?_) hdom).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC u j.1) ENNReal.toReal_nonneg
  · rw [tsum_mul_right]
    simp_rw [← policyMatrix_apply]
    rw [sum_policyMatrix_row_tsum π j.1, one_mul]

omit [DecidableEq X] in
/-- Countable-space constant-multiplier Green-kernel representation
`L(π, c 1_H)(i) = ∑' j ∈ H, G(π)(i, j) (R_π(j) + c K_π(j)) - c p`. -/
theorem hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub
    (P_c : X → U → PMF X) (ρ : U → X → ℝ) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (hbd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0)
    (p c : ℝ) (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hsumG : ∀ x : ↥(U_forb ∪ E)ᶜ, Summable (mdpGreenKernel P_c (U_forb ∪ E)ᶜ π x))
    (i : ↥(U_forb ∪ E)ᶜ) :
    hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ c) i =
      (∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
        (stageCostKernel ρ (U_forb ∪ E)ᶜ π j +
          c * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j)) - c * p := by
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC : ∀ u x, |ρ u x| ≤ C := fun u x ↦ (hC₀ u x).trans (le_max_left C₀ 0)
  have hsum_lt : ∀ x : ↥(U_forb ∪ E)ᶜ, Summable fun t : ℕ ↦
      (chainPointLaw (inducedTransition P_c π) x.1).real
        {w | (t : WithTop ℕ) < firstHitTime (U_forb ∪ E) w} := fun x ↦
    (summable_mdpGreenKernel_iff_summable_prob_lt_firstHitTime P_c π hT x).1 (hsumG x)
  have hV := stoppedCost_eq_tsum_mdpGreenKernel_of_summable_prob_lt P_c ⟨C, hC⟩ hρUE π hsum_lt i
  have hS := safetyFun_eq_tsum_mdpGreenKernel P_c hUE π i
  have hsR : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j * stageCostKernel ρ (U_forb ∪ E)ᶜ π j :=
    Summable.of_norm_bounded ((hsumG i).mul_right C) fun j ↦ by
      rw [norm_mul, Real.norm_of_nonneg (mdpGreenKernel_nonneg _ _ _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_stageCostKernel_le hC _ π j)
        (mdpGreenKernel_nonneg _ _ _ _ _)
  have hsK : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j :=
    (hsumG i).of_nonneg_of_le
      (fun j ↦ mul_nonneg (mdpGreenKernel_nonneg _ _ _ _ _)
        (forbiddenStepVec_nonneg _ _ _ _ _))
      (fun j ↦ mul_le_of_le_one_right (mdpGreenKernel_nonneg _ _ _ _ _)
        (forbiddenStepVec_le_one _ _ _ _ _))
  have hsKc : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
        (c * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j) :=
    (hsK.mul_left c).congr fun j ↦ by ring
  have hsum_eq : (∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
        (stageCostKernel ρ (U_forb ∪ E)ᶜ π j +
          c * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j)) =
      (∑' j : ↥(U_forb ∪ E)ᶜ,
        mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j * stageCostKernel ρ (U_forb ∪ E)ᶜ π j) +
      c * ∑' j : ↥(U_forb ∪ E)ᶜ,
        mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j *
          forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π j := by
    rw [tsum_congr fun j ↦ mul_add _ _ _, hsR.tsum_add hsKc,
      ← tsum_mul_left (a := c)]
    congr 1; exact tsum_congr fun j ↦ by ring
  rw [hadamardLagrangian_apply, reachAvoidCost_def, hV, hS, hsum_eq]
  ring

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X] [DecidableEq X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U] in
private lemma countable_lp_step_of_pure (P_c : X → U → PMF X) (ρ : U → X → ℝ)
    {C : ℝ} (hC : ∀ u x, |ρ u x| ≤ C) (U_forb : Set X) (H : Set X)
    {l : ↥H → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j : ↥H, |l j| ≤ B)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hpure : ∀ (u : U) (m : ↥H), l m - ∑' j : ↥H, (P_c m.1 u j.1).toReal * l j ≤
      ρ u m.1 + μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal)
    (π : Policy X U) (m : ↥H) :
    l m - ∑' j : ↥H, mdpTabooMatrix P_c H π m j * l j ≤
      stageCostKernel ρ H π m + μ * forbiddenStepVec P_c U_forb H π m := by
  have hsπ : Summable fun u : U ↦ (π m.1 u).toReal := by
    simpa [policyMatrix_apply] using summable_policyMatrix_row π m.1
  have hπ1 : ∑' u : U, (π m.1 u).toReal = 1 := by
    simpa [policyMatrix_apply] using sum_policyMatrix_row_tsum π m.1
  have hrowP_le : ∀ u : U, (∑' j : ↥H, (P_c m.1 u j.1).toReal) ≤ 1 := fun u ↦
    ((summable_controlTransition_row P_c m.1 u).comp_injective
      Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
      (summable_controlTransition_row P_c m.1 u) |>.trans_eq
      (sum_controlTransition_row_tsum P_c m.1 u)
  have hrowU_le : ∀ u : U, (∑' k : U_forb, (P_c m.1 u k.1).toReal) ≤ 1 := fun u ↦
    ((summable_controlTransition_row P_c m.1 u).comp_injective
      Subtype.coe_injective).tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
      (fun _ _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ le_rfl)
      (summable_controlTransition_row P_c m.1 u) |>.trans_eq
      (sum_controlTransition_row_tsum P_c m.1 u)
  have hrow_l : ∀ u : U, Summable fun j : ↥H ↦ (P_c m.1 u j.1).toReal * l j := fun u ↦
    Summable.of_norm_bounded
      (((summable_controlTransition_row P_c m.1 u).comp_injective
        Subtype.coe_injective).mul_right B)
      fun j ↦ by
        rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB j) ENNReal.toReal_nonneg
  have hrow_B : ∀ u : U, Summable fun j : ↥H ↦
      (π m.1 u).toReal * ((P_c m.1 u j.1).toReal * B) := fun u ↦
    (((summable_controlTransition_row P_c m.1 u).comp_injective
      Subtype.coe_injective).mul_right B).mul_left (π m.1 u).toReal
  have hcol_B : Summable fun u : U ↦
      ∑' j : ↥H, (π m.1 u).toReal * ((P_c m.1 u j.1).toReal * B) :=
    (hsπ.mul_right B).of_nonneg_of_le
      (fun u ↦ tsum_nonneg fun _ ↦
        mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg hB0))
      fun u ↦ by
        rw [tsum_mul_left, tsum_mul_right]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hB0 (hrowP_le u)) ENNReal.toReal_nonneg
  have hprod_B : Summable fun q : U × ↥H ↦
      (π m.1 q.1).toReal * ((P_c m.1 q.1 q.2.1).toReal * B) :=
    (summable_prod_of_nonneg fun q ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg hB0)).2 ⟨hrow_B, hcol_B⟩
  have hprod_l : Summable fun q : U × ↥H ↦
      (π m.1 q.1).toReal * ((P_c m.1 q.1 q.2.1).toReal * l q.2) :=
    Summable.of_norm_bounded hprod_B fun q ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB q.2) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hL1_sum : Summable fun u : U ↦ (π m.1 u).toReal * l m := hsπ.mul_right (l m)
  have hL2_sum : Summable fun u : U ↦
      (π m.1 u).toReal * ∑' j : ↥H, (P_c m.1 u j.1).toReal * l j :=
    Summable.of_norm_bounded (hsπ.mul_right B) fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine (norm_tsum_le_tsum_norm (hrow_l u).norm).trans ?_
      have hbdj := (hrow_l u).norm.tsum_le_tsum (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hB j) ENNReal.toReal_nonneg)
        (((summable_controlTransition_row P_c m.1 u).comp_injective
          Subtype.coe_injective).mul_right B)
      rw [tsum_mul_right] at hbdj
      exact hbdj.trans (mul_le_of_le_one_left hB0 (hrowP_le u))
  have hR1_sum : Summable fun u : U ↦ (π m.1 u).toReal * ρ u m.1 :=
    Summable.of_norm_bounded (hsπ.mul_right C) fun u ↦ by
      rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hC u m.1) ENNReal.toReal_nonneg
  have hR2_sum : Summable fun u : U ↦
      (π m.1 u).toReal * (μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal) :=
    (hsπ.mul_right μ).of_nonneg_of_le
      (fun u ↦ mul_nonneg ENNReal.toReal_nonneg
        (mul_nonneg hμ (tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg)))
      fun u ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hμ (hrowU_le u)) ENNReal.toReal_nonneg
  have hpt : ∀ u : U,
      (π m.1 u).toReal * l m -
          (π m.1 u).toReal * ∑' j : ↥H, (P_c m.1 u j.1).toReal * l j ≤
        (π m.1 u).toReal * ρ u m.1 +
          (π m.1 u).toReal * (μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal) := fun u ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hpure u m) (ENNReal.toReal_nonneg (a := π m.1 u))
    rwa [mul_sub, mul_add] at h1
  have hmul := (hL1_sum.sub hL2_sum).tsum_le_tsum hpt (hR1_sum.add hR2_sum)
  rw [hL1_sum.tsum_sub hL2_sum, hR1_sum.tsum_add hR2_sum, tsum_mul_right, hπ1, one_mul] at hmul
  have hL2_eq : (∑' u : U, (π m.1 u).toReal * ∑' j : ↥H, (P_c m.1 u j.1).toReal * l j) =
      ∑' j : ↥H, mdpTabooMatrix P_c H π m j * l j := by
    have h1 : ∀ u : U, Summable fun j : ↥H ↦
        (π m.1 u).toReal * ((P_c m.1 u j.1).toReal * l j) := fun u ↦ (hrow_l u).mul_left _
    have h2 : ∀ j : ↥H, Summable fun u : U ↦
        (π m.1 u).toReal * ((P_c m.1 u j.1).toReal * l j) := fun j ↦
      hprod_l.comp_injective (i := fun u : U ↦ (u, j)) fun _ _ h ↦ (Prod.mk.inj h).1
    rw [tsum_congr fun u ↦ ((hrow_l u).tsum_mul_left _).symm, ← hprod_l.tsum_comm' h1 h2]
    refine tsum_congr fun j ↦ ?_
    simp_rw [← mul_assoc]
    rw [tsum_mul_right, mdpTabooMatrix_apply, inducedTransition_toReal_eq_tsum]
  have hR2_eq : (∑' u : U, (π m.1 u).toReal * (μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal)) =
      μ * forbiddenStepVec P_c U_forb H π m := by
    have hfun : (fun u : U ↦ (π m.1 u).toReal * (μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal)) =
        fun u : U ↦ μ * (policyMatrix π m.1 u * ∑' k : U_forb, (P_c m.1 u k.1).toReal) :=
      funext fun u ↦ by rw [policyMatrix_apply]; ring
    rw [hfun, tsum_mul_left, forbiddenStepVec_apply]
  rw [stageCostKernel_apply, ← hL2_eq, ← hR2_eq]
  exact hmul

omit [DecidableEq X] in
private lemma countable_lag_le_of_step
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} {C : ℝ} (hC : ∀ u x, |ρ u x| ≤ C)
    {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ)
    (π : Policy X U)
    (hT : IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hsumG : ∀ x : ↥(U_forb ∪ E)ᶜ, Summable (mdpGreenKernel P_c (U_forb ∪ E)ᶜ π x))
    {l : ↥(U_forb ∪ E)ᶜ → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ j, |l j| ≤ B)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hstep : ∀ m : ↥(U_forb ∪ E)ᶜ,
      l m - ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j ≤
        stageCostKernel ρ (U_forb ∪ E)ᶜ π m +
          μ * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) :
    l i - p * μ ≤ hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ μ) i := by
  classical
  have hG_nn : ∀ m, 0 ≤ mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m := fun m ↦
    mdpGreenKernel_nonneg P_c (U_forb ∪ E)ᶜ π i m
  have hsG : Summable (mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i) := hsumG i
  have hG1_sum : Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m * l m :=
    Summable.of_norm_bounded (hsG.mul_right B) fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hG_nn m), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB m) (hG_nn m)
  have hrow_Ql : ∀ m : ↥(U_forb ∪ E)ᶜ,
      Summable fun j : ↥(U_forb ∪ E)ᶜ ↦ mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j :=
    fun m ↦ Summable.of_norm_bounded
      ((summable_mdpTabooMatrix_row P_c (U_forb ∪ E)ᶜ π m).mul_right B) fun j ↦ by
        rw [norm_mul, Real.norm_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hB j) (mdpTabooMatrix_nonneg _ _ _ _ _)
  have hrow_GB : ∀ m : ↥(U_forb ∪ E)ᶜ, Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * B) := fun m ↦
    ((summable_mdpTabooMatrix_row P_c (U_forb ∪ E)ᶜ π m).mul_right B).mul_left _
  have hcol_GB : Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
      ∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * B) :=
    (hsG.mul_right B).of_nonneg_of_le
      (fun m ↦ tsum_nonneg fun _ ↦
        mul_nonneg (hG_nn m) (mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _) hB0))
      fun m ↦ by
        rw [tsum_mul_left, tsum_mul_right]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left hB0
            (tsum_mdpTabooMatrix_row_le_one P_c (U_forb ∪ E)ᶜ π m))
          (hG_nn m)
  have hprod_GB : Summable fun q : ↥(U_forb ∪ E)ᶜ × ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i q.1 *
        (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π q.1 q.2 * B) :=
    (summable_prod_of_nonneg fun q ↦ mul_nonneg (hG_nn q.1)
      (mul_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _) hB0)).2 ⟨hrow_GB, hcol_GB⟩
  have hprod_GQl : Summable fun q : ↥(U_forb ∪ E)ᶜ × ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i q.1 *
        (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π q.1 q.2 * l q.2) :=
    Summable.of_norm_bounded hprod_GB fun q ↦ by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (hG_nn q.1),
        Real.norm_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hB q.2) (mdpTabooMatrix_nonneg _ _ _ _ _)) (hG_nn q.1)
  have hG2_sum : Summable fun m : ↥(U_forb ∪ E)ᶜ ↦ mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
      ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j :=
    Summable.of_norm_bounded (hsG.mul_right B) fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hG_nn m)]
      refine mul_le_mul_of_nonneg_left ?_ (hG_nn m)
      refine (norm_tsum_le_tsum_norm (hrow_Ql m).norm).trans ?_
      have hbdj := (hrow_Ql m).norm.tsum_le_tsum (fun j ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mdpTabooMatrix_nonneg _ _ _ _ _)]
        exact mul_le_mul_of_nonneg_left (hB j) (mdpTabooMatrix_nonneg _ _ _ _ _))
        ((summable_mdpTabooMatrix_row P_c (U_forb ∪ E)ᶜ π m).mul_right B)
      rw [tsum_mul_right] at hbdj
      exact hbdj.trans
        (mul_le_of_le_one_left hB0 (tsum_mdpTabooMatrix_row_le_one P_c (U_forb ∪ E)ᶜ π m))
  have hGR_sum : Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m * stageCostKernel ρ (U_forb ∪ E)ᶜ π m :=
    Summable.of_norm_bounded (hsG.mul_right C) fun m ↦ by
      rw [norm_mul, Real.norm_of_nonneg (hG_nn m), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_stageCostKernel_le hC _ π m) (hG_nn m)
  have hGK_sum : Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        (μ * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) :=
    (hsG.mul_right μ).of_nonneg_of_le
      (fun m ↦ mul_nonneg (hG_nn m) (mul_nonneg hμ (forbiddenStepVec_nonneg _ _ _ _ _)))
      fun m ↦ mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hμ (forbiddenStepVec_le_one _ _ _ _ _)) (hG_nn m)
  have hpt : ∀ m : ↥(U_forb ∪ E)ᶜ,
      mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m * l m -
          mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
            ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j ≤
        mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m * stageCostKernel ρ (U_forb ∪ E)ᶜ π m +
          mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
            (μ * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m) := fun m ↦ by
    have h1 := mul_le_mul_of_nonneg_left (hstep m) (hG_nn m)
    rwa [mul_sub, mul_add] at h1
  have hsum_ineq := (hG1_sum.sub hG2_sum).tsum_le_tsum hpt (hGR_sum.add hGK_sum)
  rw [hG1_sum.tsum_sub hG2_sum, hGR_sum.tsum_add hGK_sum] at hsum_ineq
  have hG2_eq : (∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
        ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j) =
      (∑' j : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j * l j) - l i := by
    have h1 : ∀ m : ↥(U_forb ∪ E)ᶜ, Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
        mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
          (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j) := fun m ↦ (hrow_Ql m).mul_left _
    have h2 : ∀ j : ↥(U_forb ∪ E)ᶜ, Summable fun m : ↥(U_forb ∪ E)ᶜ ↦
        mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
          (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j) := fun j ↦
      hprod_GQl.comp_injective (i := fun m ↦ (m, j)) fun _ _ h ↦ (Prod.mk.inj h).1
    rw [tsum_congr fun m ↦ ((hrow_Ql m).tsum_mul_left _).symm,
      ← hprod_GQl.tsum_comm' h1 h2]
    have hstep_j : ∀ j : ↥(U_forb ∪ E)ᶜ,
        (∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
            (mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j * l j)) =
          mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j * l j -
            (if i = j then (1 : ℝ) else 0) * l j := fun j ↦ by
      simp_rw [← mul_assoc]
      have hG_eq := mdpGreenKernel_eq_one_add_tsum_right hT i j
      have hsum_eq : (∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
          mdpTabooMatrix P_c (U_forb ∪ E)ᶜ π m j) =
          mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i j - if i = j then 1 else 0 := by linarith
      rw [tsum_mul_right, hsum_eq, sub_mul]
    rw [tsum_congr hstep_j]
    have hdelta : Summable fun j : ↥(U_forb ∪ E)ᶜ ↦
        (if i = j then (1 : ℝ) else 0) * l j :=
      summable_of_ne_finset_zero (s := {i}) fun j hj ↦ by
        have hne_ij : i ≠ j := fun h ↦ hj (Finset.mem_singleton.2 h.symm)
        simp [hne_ij]
    rw [hG1_sum.tsum_sub hdelta]
    congr 1
    rw [tsum_eq_single i fun j hj ↦ by simp [hj.symm]]
    simp
  have hrhs_eq : (∑' m : ↥(U_forb ∪ E)ᶜ,
          mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m * stageCostKernel ρ (U_forb ∪ E)ᶜ π m) +
        (∑' m : ↥(U_forb ∪ E)ᶜ, mdpGreenKernel P_c (U_forb ∪ E)ᶜ π i m *
          (μ * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ π m)) =
      hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ μ) i + μ * p := by
    have hlag := hadamardLagrangian_const_eq_tsum_mdpGreenKernel_sub P_c ρ hUE ⟨C, hC⟩ hρUE
      p μ π hT hsumG i
    rw [hlag, sub_add_cancel, ← hGR_sum.tsum_add hGK_sum]
    exact tsum_congr fun m ↦ (mul_add _ _ _).symm
  rw [hG2_eq, hrhs_eq, sub_sub_cancel] at hsum_ineq
  linarith [hsum_ineq]

omit [DecidableEq X] in
/-- Countable-space weak duality for the scalar-multiplier pure-policy linear program
(`\label{Subsection.LP}`). -/
theorem scalarPureLP_le_singleStateConstrainedValue_countable
    (P_c : X → U → PMF X) {ρ : U → X → ℝ} (hρ : ∀ u x, 0 ≤ ρ u x)
    (hbd : ∃ C : ℝ, ∀ u x, |ρ u x| ≤ C) {U_forb E : Set X} (hUE : Disjoint U_forb E)
    (hρUE : ∀ u : U, ∀ x ∈ U_forb ∪ E, ρ u x = 0) (p : ℝ) (i : ↥(U_forb ∪ E)ᶜ)
    (hT : ∀ π : Policy X U, IsTabooTransientOn (inducedTransition P_c π) (U_forb ∪ E)ᶜ)
    (hsumG : ∀ (π : Policy X U) (x : ↥(U_forb ∪ E)ᶜ),
      Summable (mdpGreenKernel P_c (U_forb ∪ E)ᶜ π x))
    (hne : (singleStateSafePolicies P_c U_forb E p i.1).Nonempty)
    {l : ↥(U_forb ∪ E)ᶜ → ℝ} (hl_bd : ∃ B : ℝ, ∀ j, |l j| ≤ B)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hl_pure : ∀ (d : X → U) (m : ↥(U_forb ∪ E)ᶜ),
      l m - ∑' j : ↥(U_forb ∪ E)ᶜ, mdpTabooMatrix P_c (U_forb ∪ E)ᶜ (purePolicy d) m j * l j ≤
        stageCostKernel ρ (U_forb ∪ E)ᶜ (purePolicy d) m +
          μ * forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ (purePolicy d) m) :
    l i - p * μ ≤ singleStateConstrainedValue P_c ρ U_forb E p i.1 := by
  obtain ⟨B₀, hB₀⟩ := hl_bd
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ j : ↥(U_forb ∪ E)ᶜ, |l j| ≤ B := fun j ↦ (hB₀ j).trans (le_max_left B₀ 0)
  obtain ⟨C₀, hC₀⟩ := hbd
  let C : ℝ := max C₀ 0
  have hC : ∀ u x, |ρ u x| ≤ C := fun u x ↦ (hC₀ u x).trans (le_max_left C₀ 0)
  have hpure_ineq : ∀ (u : U) (m : ↥(U_forb ∪ E)ᶜ),
      l m - ∑' j : ↥(U_forb ∪ E)ᶜ, (P_c m.1 u j.1).toReal * l j ≤
        ρ u m.1 + μ * ∑' k : U_forb, (P_c m.1 u k.1).toReal := fun u m ↦ by
    classical
    have h := hl_pure (fun _ ↦ u) m
    have hQ : (∑' j : ↥(U_forb ∪ E)ᶜ,
        mdpTabooMatrix P_c (U_forb ∪ E)ᶜ (purePolicy fun _ ↦ u) m j * l j) =
        ∑' j : ↥(U_forb ∪ E)ᶜ, (P_c m.1 u j.1).toReal * l j := tsum_congr fun j ↦ by
      rw [mdpTabooMatrix_apply, inducedTransition_purePolicy]
    have hR : stageCostKernel ρ (U_forb ∪ E)ᶜ (purePolicy fun _ ↦ u) m = ρ u m.1 := by
      rw [stageCostKernel_apply,
        tsum_eq_single u fun v hv ↦ by simp [purePolicy_apply, PMF.pure_apply, hv]]
      simp [purePolicy_apply, PMF.pure_apply]
    have hK : forbiddenStepVec P_c U_forb (U_forb ∪ E)ᶜ (purePolicy fun _ ↦ u) m =
        ∑' k : U_forb, (P_c m.1 u k.1).toReal := by
      rw [forbiddenStepVec_apply, tsum_eq_single u fun v hv ↦ by
          simp [policyMatrix_apply, purePolicy_apply, PMF.pure_apply, hv]]
      simp [policyMatrix_apply, purePolicy_apply, PMF.pure_apply]
    rwa [hQ, hR, hK] at h
  have hlag_le : ∀ π : Policy X U,
      l i - p * μ ≤ hadamardLagrangian P_c ρ U_forb E p π (fun _ ↦ μ) i := fun π ↦
    countable_lag_le_of_step P_c hC hUE hρUE p i π (hT π) (hsumG π) hB0 hB hμ
      (countable_lp_step_of_pure P_c ρ hC U_forb (U_forb ∪ E)ᶜ hB0 hB hμ hpure_ineq π)
  have : Nonempty (Policy X U) := ⟨hne.some⟩
  have hdual : l i - p * μ ≤ hadamardDualFun P_c ρ U_forb E p (fun _ ↦ μ) i := by
    rw [hadamardDualFun_def]; exact le_ciInf hlag_le
  have : Nonempty ↥(singleStateSafePolicies P_c U_forb E p i.1) := hne.to_subtype
  rw [singleStateConstrainedValue_def]
  exact le_ciInf fun π ↦ hdual.trans (hadamardDualFun_le_of_safety_le P_c ρ U_forb E p (fun _ ↦ hμ)
    ((mem_singleStateSafePolicies_iff _ _ _ _ _ _).1 π.2)
    (bddBelow_hadamardLagrangian P_c hρ U_forb E p (fun _ ↦ hμ) i).2)
end CountableMultiplierDuality

end Papers.arxiv_2109_03307
