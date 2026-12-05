module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naga V. C. Gudapati, Enrico Malaguti,
   Michele Monaci, "Network Design with Service Requirements: Scaling-up the Size of Solvable
   Problems", arXiv:2107.01101v1, https://arxiv.org/abs/2107.01101. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01101.ColumnGeneration

import Mathlib.Tactic

/-!
# Branching Scheme Integrality and Pricing Invariance for NDSR

This module formalizes Section 3.2 (`lines 883–901`) of `arXiv:2107.01101v1` under standard Lean
axioms:

1. **Branching-node integrality (`lines 885–889`)**: at any branch-and-bound node fixing `z_a = 1`
   on `S₁` and `z_a = 0` on `S₀`, whenever an optimal solution `(z, x)` of the node's path LP
   relaxation has integer `z`, there exists an optimal integer solution `(z, x')` of that node's
   path LP relaxation (`branchNode_exists_optimal_isPathILPFeasible`); moreover, whenever `S₁` and
   `S₀` are disjoint and each commodity admits a feasible path avoiding `S₀`, the `(S₁, S₀)`
   semi-relaxed node problem unconditionally attains an integer optimum
   (`branchNode_exists_isPathILPFeasible_optimal_semiRelaxed`).
2. **Branching `z_a = 1` pricing invariance (`lines 891–897`)**: fixing `z_a = 1` on `S₁` adds rows
   whose path-column entries vanish, leaving reduced costs (`0 ≤ reducedCost I γ ρ k p`) and BCSP
   pricing arc costs (`pricingArcCost I γ k`) identical to the root RMP.
3. **Branching `z_{a₀} = 0` pricing invariance (`lines 897–901`)**: fixing `z_{a₀} = 0` restricts
   BCSP pricing to the deleted-arc subnetwork `I.deleteArc a₀` (`\mathcal{A} \setminus \{a₀\}`)
   without loss of global LP optimality among feasible solutions satisfying `z' a₀.2.2 = 0`.

## Main declarations

* `Papers.arxiv_2107_01101.branchNode_exists_optimal_isPathILPFeasible`,
  `Papers.arxiv_2107_01101.branchNode_exists_isPathILPFeasible_optimal_semiRelaxed`:
  branching-node integrality when `z` attains binary values at an `(S₁, S₀)` node.
* `Papers.arxiv_2107_01101.rmpBranchOneMatrix`,
  `Papers.arxiv_2107_01101.branchOneRMPMatrix`,
  `Papers.arxiv_2107_01101.branchOneRMPRhs`: `z_a = 1` branched RMP blocks.
* `Papers.arxiv_2107_01101.isIneqPrimalFeasible_branchOneRMP_iff`,
  `Papers.arxiv_2107_01101.isIneqDualFeasible_branchOneRMP_iff`,
  `Papers.arxiv_2107_01101.exists_branchOneRMP_dual_optimal_of_primal_optimal`,
  `Papers.arxiv_2107_01101.branchOneRMP_lower_bound_full_lp`,
  `Papers.arxiv_2107_01101.branchOneRMP_stopping_criterion_optimal`: strong LP duality and
  unmodified root BCSP pricing optimality under `z_a = 1` branching.
* `Papers.arxiv_2107_01101.deleteArcFeasiblePathEquiv`,
  `Papers.arxiv_2107_01101.restrictGammaDeleteArc`,
  `Papers.arxiv_2107_01101.pricingArcCost_deleteArc_eq`,
  `Papers.arxiv_2107_01101.reducedCost_deleteArc_eq`,
  `Papers.arxiv_2107_01101.branch_zero_pricing_iff_deleteArc`: bijection between paths avoiding
  `a₀` and feasible paths in `I.deleteArc a₀`, preserving pricing walk costs and reduced costs.
* `Papers.arxiv_2107_01101.rmpBranchZeroMatrix`,
  `Papers.arxiv_2107_01101.branchZeroRMPMatrix`,
  `Papers.arxiv_2107_01101.branchZeroRMPRhs`,
  `Papers.arxiv_2107_01101.branchZeroRMP_lower_bound_of_avoiding`,
  `Papers.arxiv_2107_01101.branchZeroRMP_single_deleteArc_stopping_criterion_optimal`: global
  LP optimality certified solely via pricing on `I.deleteArc a₀`.
* `Papers.arxiv_2107_01101.branching_pricing_witness`: concrete non-degenerate 4-vertex,
  2-commodity witness with non-empty `S₁` and forbidden arc `a₀` confirming joint satisfiability of
  the branching-node integrality and branched pricing theorems.

## Source correspondence

* Section 3.2 (lines 885–901): all declarations above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset
open scoped Matrix

section BranchingPricingInvariance

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Constraint block fixing `z_a ≥ 1` for a branched arc subset `S₁`. Combined with `z_a ≤ 1` in
`rmpUpperMatrix`, this enforces `z_a = 1`. -/
def rmpBranchOneMatrix [DecidableEq V] (S₁ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) : Matrix S₁ (RMPVar I tildeP) ℝ :=
  Matrix.of fun a j ↦ match j with | .inl a' => if a' = a.1 then 1 else 0 | .inr _ => 0

@[simp] lemma rmpBranchOneMatrix_apply_inl [DecidableEq V] (S₁ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : S₁) (a' : I.Arc) :
    rmpBranchOneMatrix I S₁ tildeP a (.inl a') = if a' = a.1 then 1 else 0 := rfl

@[simp] lemma rmpBranchOneMatrix_apply_inr [DecidableEq V] (S₁ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : S₁)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpBranchOneMatrix I S₁ tildeP a (.inr kp) = 0 := rfl

/-- Constraint matrix of the Restricted Master Problem with arcs `S₁` fixed to `z_a = 1`. -/
def branchOneRMPMatrix [DecidableEq V] [DecidableEq K] (S₁ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix (((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ S₁) (RMPVar I tildeP) ℝ :=
  Matrix.fromRows (rmpMatrix I tildeP) (rmpBranchOneMatrix I S₁ tildeP)

lemma branchOneRMPMatrix_def [DecidableEq V] [DecidableEq K] (S₁ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    branchOneRMPMatrix I S₁ tildeP =
      Matrix.fromRows (rmpMatrix I tildeP) (rmpBranchOneMatrix I S₁ tildeP) := rfl

/-- Right-hand side vector of the `z_a = 1` branched Restricted Master Problem. -/
def branchOneRMPRhs (S₁ : Finset I.Arc) : ((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ S₁ → ℝ :=
  Sum.elim (rmpRhs I) (fun _ ↦ 1)

lemma branchOneRMPRhs_def (S₁ : Finset I.Arc) :
    branchOneRMPRhs I S₁ = Sum.elim (rmpRhs I) (fun _ ↦ 1) := rfl

/-- Constraint block fixing `-z_a ≥ 0` (`z_a ≤ 0`) for a branched arc subset `S₀`. Combined with
`z_a ≥ 0`, this enforces `z_a = 0`. -/
def rmpBranchZeroMatrix [DecidableEq V] (S₀ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) : Matrix S₀ (RMPVar I tildeP) ℝ :=
  Matrix.of fun a j ↦ match j with | .inl a' => if a' = a.1 then -1 else 0 | .inr _ => 0

@[simp] lemma rmpBranchZeroMatrix_apply_inl [DecidableEq V] (S₀ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : S₀) (a' : I.Arc) :
    rmpBranchZeroMatrix I S₀ tildeP a (.inl a') = if a' = a.1 then -1 else 0 := rfl

@[simp] lemma rmpBranchZeroMatrix_apply_inr [DecidableEq V] (S₀ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : S₀)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpBranchZeroMatrix I S₀ tildeP a (.inr kp) = 0 := rfl

/-- Constraint matrix of the Restricted Master Problem with arcs `S₀` fixed to `z_a = 0`. -/
def branchZeroRMPMatrix [DecidableEq V] [DecidableEq K] (S₀ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix (((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ S₀) (RMPVar I tildeP) ℝ :=
  Matrix.fromRows (rmpMatrix I tildeP) (rmpBranchZeroMatrix I S₀ tildeP)

lemma branchZeroRMPMatrix_def [DecidableEq V] [DecidableEq K] (S₀ : Finset I.Arc)
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    branchZeroRMPMatrix I S₀ tildeP =
      Matrix.fromRows (rmpMatrix I tildeP) (rmpBranchZeroMatrix I S₀ tildeP) := rfl

/-- Right-hand side vector of the `z_a = 0` branched Restricted Master Problem. -/
def branchZeroRMPRhs (S₀ : Finset I.Arc) : ((K × I.Arc) ⊕ (K ⊕ I.Arc)) ⊕ S₀ → ℝ :=
  Sum.elim (rmpRhs I) (fun _ ↦ 0)

lemma branchZeroRMPRhs_def (S₀ : Finset I.Arc) :
    branchZeroRMPRhs I S₀ = Sum.elim (rmpRhs I) (fun _ ↦ 0) := rfl

section BranchOneDuality

variable [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K]
  {tildeP : ∀ k, Finset (I.FeasiblePath k)}

omit [DecidableEq K] in
private lemma rmpBranchOneMatrix_mulVec (S₁ : Finset I.Arc) (v : RMPVar I tildeP → ℝ) (a : S₁) :
    (rmpBranchOneMatrix I S₁ tildeP *ᵥ v) a = v (.inl a.1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp

omit [Fintype V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K] in
private lemma rmpBranchOneMatrix_transpose_mulVec (S₁ : Finset I.Arc) (μ : S₁ → ℝ) :
    ((rmpBranchOneMatrix I S₁ tildeP)ᵀ *ᵥ μ) = Sum.elim
      (fun a ↦ by classical exact if h : a ∈ S₁ then μ ⟨a, h⟩ else 0) (fun _ ↦ 0) := by
  classical
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inl,
      rmpBranchOneMatrix_apply_inl]
    by_cases h : a ∈ S₁
    · rw [Fintype.sum_eq_single (⟨a, h⟩ : S₁) (fun a' ha' ↦ by
        simp [show a ≠ a'.1 from fun he ↦ ha' (Subtype.ext he.symm)])]
      simp [h]
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun a' _ ↦ by
        simp [show a ≠ a'.1 from fun he ↦ h (he ▸ a'.2)]
  · simp [Matrix.mulVec, dotProduct]

/-- Primal feasibility of the `z_a = 1` branched RMP. -/
theorem isIneqPrimalFeasible_branchOneRMP_iff (S₁ : Finset I.Arc) (v : RMPVar I tildeP → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (branchOneRMPMatrix I S₁ tildeP)
        (branchOneRMPRhs I S₁) v ↔
      LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v ∧
      ∀ a ∈ S₁, v (.inl a) = 1 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff,
    branchOneRMPMatrix_def, branchOneRMPRhs_def]
  constructor
  · rintro ⟨hrow, hnonneg⟩
    have hrmp : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v :=
      ⟨fun i ↦ by simpa using hrow (.inl i), hnonneg⟩
    refine ⟨hrmp, fun a ha ↦ le_antisymm (((isIneqPrimalFeasible_rmp_iff I v).mp hrmp).2.2.1 a).2
      ?_⟩
    simpa [rmpBranchOneMatrix_mulVec] using hrow (.inr ⟨a, ha⟩)
  · rintro ⟨⟨hrmp, hnonneg⟩, hfix⟩; refine ⟨?_, hnonneg⟩; rintro (i | ⟨a, ha⟩)
    · simpa using hrmp i
    · simpa [rmpBranchOneMatrix_mulVec] using (hfix a ha).ge

omit [DecidableEq V] [DecidableEq K] in
lemma branchOneRMPRhs_dotProduct (S₁ : Finset I.Arc) (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (θ : I.Arc → ℝ) (μ : S₁ → ℝ) :
    branchOneRMPRhs I S₁ ⬝ᵥ Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ =
      ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ a : S₁, μ a := by
  rw [branchOneRMPRhs_def, sumElim_dotProduct_sumElim, rmpRhs_dotProduct]; simp [dotProduct]

/-- **Dual pricing invariance for `z_a = 1` branching.** Appending `z_a ≥ 1` rows for `a ∈ S₁`
alters only the arc dual inequalities by `+ μ_a`; path-column dual constraints stay identical to
`0 ≤ reducedCost I γ ρ k p`. -/
theorem isIneqDualFeasible_branchOneRMP_iff (S₁ : Finset I.Arc) (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (θ : I.Arc → ℝ) (μ : S₁ → ℝ) :
    LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix I S₁ tildeP) (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ) ↔
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a +
        (by classical exact if h : a ∈ S₁ then μ ⟨a, h⟩ else 0) ≤ I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ reducedCost I γ ρ k p) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧ (∀ a, 0 ≤ μ a) := by
  classical
  rw [LinearProgramming.isIneqDualFeasible_iff, branchOneRMPMatrix_def,
    LinearProgramming.fromRows_transpose_mulVec, rmpMatrix_transpose_mulVec,
    rmpBranchOneMatrix_transpose_mulVec]
  constructor
  · rintro ⟨hle, hnonneg⟩
    refine ⟨fun a ↦ ?_, fun k p hp ↦ ?_, fun k a ↦ hnonneg (.inl (.inl (k, a))),
      fun k ↦ hnonneg (.inl (.inr (.inl k))), fun a ↦ hnonneg (.inl (.inr (.inr a))),
      fun a ↦ hnonneg (.inr a)⟩
    · simpa [rmpCost_inl] using hle (.inl a)
    · have hkp := hle (.inr ⟨k, ⟨p, hp⟩⟩)
      simp only [Pi.add_apply, Sum.elim_inr, add_zero, rmpCost_inr] at hkp
      rw [reducedCost_def]; linarith
  · rintro ⟨harc, hrc, hγ, hρ, hθ, hμ⟩; refine ⟨?_, ?_⟩
    · rintro (a | ⟨k, p⟩)
      · simpa [rmpCost_inl] using harc a
      · simp only [Pi.add_apply, Sum.elim_inr, add_zero, rmpCost_inr]
        have hp := hrc k p.1 p.2; rw [reducedCost_def] at hp; linarith
    · rintro ((⟨k, a⟩ | (k | a)) | a) <;> [exact hγ k a; exact hρ k; exact hθ a; exact hμ a]

/-- Strong LP duality for the `z_a = 1` branched RMP. -/
theorem exists_branchOneRMP_dual_optimal_of_primal_optimal (S₁ : Finset I.Arc)
    {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (branchOneRMPMatrix I S₁ tildeP)
      (branchOneRMPRhs I S₁) (rmpCost I tildeP) v) :
    ∃ (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ) (μ : S₁ → ℝ),
      LinearProgramming.IsIneqDualOptimal (branchOneRMPMatrix I S₁ tildeP)
        (branchOneRMPRhs I S₁) (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧ (∀ a, 0 ≤ μ a) ∧
      rmpCost I tildeP ⬝ᵥ v = ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ a : S₁, μ a ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ reducedCost I γ ρ k p) := by
  obtain ⟨y, hy_opt, hgap⟩ := LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hv
  let γ : K → I.Arc → ℝ := fun k a ↦ y (.inl (.inl (k, a)))
  let ρ : K → ℝ := fun k ↦ y (.inl (.inr (.inl k)))
  let θ : I.Arc → ℝ := fun a ↦ y (.inl (.inr (.inr a)))
  let μ : S₁ → ℝ := fun a ↦ y (.inr a)
  have hy_eq :
      Sum.elim (Sum.elim (fun ka : K × I.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ = y := by
    ext i; rcases i with (⟨k, a⟩ | (k | a)) | a <;> rfl
  rw [← hy_eq] at hy_opt hgap
  obtain ⟨_, hrc, hγ, hρ, hθ, hμ⟩ :=
    (isIneqDualFeasible_branchOneRMP_iff I S₁ γ ρ θ μ).mp hy_opt.isIneqDualFeasible
  refine ⟨γ, ρ, θ, μ, hy_opt, hγ, hρ, hθ, hμ, ?_, hrc⟩
  rw [← hgap, branchOneRMPRhs_dotProduct]

/-- Full-LP lower bound for `z_a = 1` branching via the unmodified root pricing problem. -/
theorem branchOneRMP_lower_bound_full_lp (S₁ : Finset I.Arc) {v : RMPVar I tildeP → ℝ}
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {μ : S₁ → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix I S₁ tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ))
    (hgap : rmpCost I tildeP ⬝ᵥ v = ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ a : S₁, μ a)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ reducedCost I γ ρ k p)
    {z' : TauCeti.Assignment I.graph.AdjHom ℝ} {x' : ∀ k, I.FeasiblePath k → ℝ}
    (hLP' : I.IsPathLPFeasible z' x') (hfix' : ∀ a ∈ S₁, z' a.2.2 = 1) :
    rmpCost I tildeP ⬝ᵥ v ≤ I.pathObj z' x' := by
  let fullP : ∀ k, Finset (I.FeasiblePath k) := fun k ↦ I.feasiblePaths k
  let v' : RMPVar I fullP → ℝ := toRMPVec I fullP z' (fun kp ↦ x' kp.1 kp.2.1)
  obtain ⟨hv_rmp, _, hobj⟩ := fullP_rmp_primal_feasible I hLP'
  have hv' : LinearProgramming.IsIneqPrimalFeasible (branchOneRMPMatrix I S₁ fullP)
      (branchOneRMPRhs I S₁) v' :=
    (isIneqPrimalFeasible_branchOneRMP_iff I S₁ v').mpr ⟨hv_rmp, fun a ha ↦ hfix' a ha⟩
  obtain ⟨harc, _, hγ, hρ, hθ, hμ⟩ :=
    (isIneqDualFeasible_branchOneRMP_iff I S₁ γ ρ θ μ).mp hdual
  have hy_full : LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix I S₁ fullP)
      (rmpCost I fullP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ) :=
    (isIneqDualFeasible_branchOneRMP_iff I S₁ γ ρ θ μ).mpr
      ⟨harc, fun k p _ ↦ hrc k p, hγ, hρ, hθ, hμ⟩
  have hwd := LinearProgramming.ineq_weak_duality hv' hy_full
  rw [branchOneRMPRhs_dotProduct, ← hgap] at hwd; exact hwd.trans_eq hobj

/-- **Column generation stopping criterion under `z_a = 1` branching.**
Checking nonnegativity of the root `reducedCost I γ ρ k p` (equivalently solving the same
`pricingArcCost I γ k` BCSP pricing problem) certifies optimality over all path-LP feasible
solutions satisfying `∀ a ∈ S₁, z' a.2.2 = 1`. -/
theorem branchOneRMP_stopping_criterion_optimal (hc : ∀ k, 0 ≤ I.flowCost k) (S₁ : Finset I.Arc)
    {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (branchOneRMPMatrix I S₁ tildeP)
      (branchOneRMPRhs I S₁) (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {μ : S₁ → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix I S₁ tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) μ))
    (hgap : rmpCost I tildeP ⬝ᵥ v = ((∑ k : K, ρ k) - ∑ a : I.Arc, θ a) + ∑ a : S₁, μ a)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ reducedCost I γ ρ k p) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      (∀ a ∈ S₁, rmpZ I tildeP v a.2.2 = 1) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → (∀ a ∈ S₁, z' a.2.2 = 1) →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨hv_rmp, hfix⟩ :=
    (isIneqPrimalFeasible_branchOneRMP_iff I S₁ v).mp hv.isIneqPrimalFeasible
  obtain ⟨x_norm, _, hLP, hobj_le⟩ := ineq_rmp_normalizes_of_nonneg_flowCost I hc hv_rmp
  have hfixZ : ∀ a ∈ S₁, rmpZ I tildeP v a.2.2 = 1 := fun a ha ↦ by
    simpa [rmpZ_apply, I.toArc_def] using hfix a ha
  have heq : I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) =
      rmpCost I tildeP ⬝ᵥ v :=
    le_antisymm hobj_le (branchOneRMP_lower_bound_full_lp I S₁ hdual hgap hrc hLP hfixZ)
  exact ⟨x_norm, hLP, hfixZ, heq,
    fun z' x' hLP' hfix' ↦
      heq.le.trans (branchOneRMP_lower_bound_full_lp I S₁ hdual hgap hrc hLP' hfix')⟩

end BranchOneDuality

section BranchZeroPricingAndDuality

/-- Unlift an adjacency proof from `I.deleteArc a` back to `I.graph`. -/
def cgUnliftAdj {a : I.Arc} {u v : V}
    (e : (I.deleteArc a).graph.AdjHom u v) : I.graph.AdjHom u v :=
  ⟨(Digraph.deleteArrows_adj.mp e.down).elim fun a' _ ↦ a'.down⟩

private lemma cgUnliftAdj_ne {a : I.Arc} {u v : V}
    (e : (I.deleteArc a).graph.AdjHom u v) : (⟨u, v, cgUnliftAdj I e⟩ : I.Arc) ≠ a := by
  obtain ⟨a', ha'⟩ := Digraph.deleteArrows_adj.mp e.down
  have heq : cgUnliftAdj I e = a' := Subsingleton.elim _ _; rw [heq]; simpa using ha'

/-- Lift an `a`-avoiding walk in `I` to `I.deleteArc a`. -/
def cgLiftWalkToDelete {a : I.Arc} {s : V} :
    ∀ {t : V} (p : TauCeti.ArrowWalk I.graph.AdjHom s t), a ∉ p.arrows →
      TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _, _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ y z p e, ha =>
    let p' : TauCeti.ArrowWalk I.graph.AdjHom s y := p
    let e' : I.graph.AdjHom y z := e
    have hp : a ∉ p'.arrows := fun h ↦ ha (by
      change a ∈ (p'.cons e').arrows; rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_left _ h)
    have he : (⟨y, z, e'⟩ : I.Arc) ≠ a := fun h ↦ ha (by
      change a ∈ (p'.cons e').arrows; rw [TauCeti.ArrowWalk.arrows_cons]
      exact List.mem_append_right _ (by simp [h]))
    (cgLiftWalkToDelete p' hp).cons ⟨Digraph.deleteArrows_adj.mpr ⟨e', by simpa using he⟩⟩

private lemma cgLiftWalkToDelete_vertices {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk I.graph.AdjHom s t) (ha : a ∉ p.arrows) :
    (cgLiftWalkToDelete I p ha).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (cgLiftWalkToDelete I p _) _).vertices =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

/-- Lower a walk in `I.deleteArc a` back to `I`. -/
def cgLowerWalkFromDelete {a : I.Arc} {s : V} :
    ∀ {t : V}, TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t →
      TauCeti.ArrowWalk I.graph.AdjHom s t
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (cgLowerWalkFromDelete p).cons (cgUnliftAdj I e)

private lemma cgLowerWalkFromDelete_vertices {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    (cgLowerWalkFromDelete I p).vertices = p.vertices := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (TauCeti.ArrowWalk.cons (cgLowerWalkFromDelete I p) _).vertices =
      (TauCeti.ArrowWalk.cons p e).vertices
    rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons, ih]

/-- Every walk lowered from `I.deleteArc a` avoids arc `a`. -/
lemma cg_lower_walk_avoids_arc {a : I.Arc} {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    a ∉ (cgLowerWalkFromDelete I p).arrows := by
  induction p with
  | nil =>
    change a ∉ (TauCeti.ArrowWalk.nil s : TauCeti.ArrowWalk I.graph.AdjHom s s).arrows; simp
  | @cons y z p e ih =>
    change TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s y at p
    change (I.deleteArc a).graph.AdjHom y z at e
    change a ∉ (TauCeti.ArrowWalk.cons (cgLowerWalkFromDelete I p) (cgUnliftAdj I e)).arrows
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton, not_or]
    exact ⟨ih, fun heq ↦ cgUnliftAdj_ne I e heq.symm⟩

private lemma cgWalkCost_lowerWalkFromDelete {a : I.Arc}
    (c : TauCeti.Assignment I.graph.AdjHom ℝ) {s t : V}
    (p : TauCeti.ArrowWalk (I.deleteArc a).graph.AdjHom s t) :
    TauCeti.walkCost (fun _ _ (e : (I.deleteArc a).graph.AdjHom _ _) ↦ c (cgUnliftAdj I e)) p =
      TauCeti.walkCost c (cgLowerWalkFromDelete I p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change TauCeti.walkCost _ (TauCeti.ArrowWalk.cons p e) =
      TauCeti.walkCost c (TauCeti.ArrowWalk.cons (cgLowerWalkFromDelete I p) _)
    rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, ih]

/-- Equivalence between feasible paths on `I.deleteArc a` and feasible paths on `I` avoiding arc
`a`. -/
def deleteArcFeasiblePathEquiv (a : I.Arc) (k : K) :
    (I.deleteArc a).FeasiblePath k ≃ {p : I.FeasiblePath k // a ∉ p.1.1.arrows} where
  toFun p :=
    ⟨⟨⟨cgLowerWalkFromDelete I p.1.1, by
        change (cgLowerWalkFromDelete I p.1.1).IsPath
        rw [TauCeti.ArrowWalk.isPath_def, cgLowerWalkFromDelete_vertices]
        exact (TauCeti.ArrowWalk.isPath_def _).mp p.1.2⟩,
      fun m ↦ by
        change TauCeti.walkCost (I.weight k m) (cgLowerWalkFromDelete I p.1.1) ≤ I.limit k m
        rw [← cgWalkCost_lowerWalkFromDelete I (I.weight k m)]; exact p.2 m⟩,
      cg_lower_walk_avoids_arc I p.1.1⟩
  invFun p :=
    ⟨⟨cgLiftWalkToDelete I p.1.1.1 p.2, by
        change (cgLiftWalkToDelete I p.1.1.1 p.2).IsPath
        rw [TauCeti.ArrowWalk.isPath_def, cgLiftWalkToDelete_vertices]
        exact (TauCeti.ArrowWalk.isPath_def _).mp p.1.1.2⟩,
      fun m ↦ by
        change TauCeti.walkCost (fun _ _ e ↦ I.weight k m (cgUnliftAdj I e))
            (cgLiftWalkToDelete I p.1.1.1 p.2) ≤ I.limit k m
        have hcost : TauCeti.walkCost (I.weight k m)
            (cgLowerWalkFromDelete I (cgLiftWalkToDelete I p.1.1.1 p.2)) =
            TauCeti.walkCost (I.weight k m) p.1.1.1 := by
          congr 1; exact TauCeti.ArrowWalk.vertices_injective
            ((cgLowerWalkFromDelete_vertices I _).trans (cgLiftWalkToDelete_vertices I _ _))
        rw [cgWalkCost_lowerWalkFromDelete, hcost]; exact p.1.2 m⟩
  left_inv p := by
    ext1; ext1; exact TauCeti.ArrowWalk.vertices_injective
      ((cgLiftWalkToDelete_vertices I _ _).trans (cgLowerWalkFromDelete_vertices I _))
  right_inv p := by
    ext1; ext1; ext1; exact TauCeti.ArrowWalk.vertices_injective
      ((cgLowerWalkFromDelete_vertices I _).trans (cgLiftWalkToDelete_vertices I _ _))

/-- Restrict dual multipliers `γ` from `I` to `I.deleteArc a₀`. -/
def restrictGammaDeleteArc (a₀ : I.Arc) (γ : K → I.Arc → ℝ) (k : K)
    (b : (I.deleteArc a₀).Arc) : ℝ :=
  γ k ⟨b.1, b.2.1, cgUnliftAdj I b.2.2⟩

lemma restrictGammaDeleteArc_def (a₀ : I.Arc) (γ : K → I.Arc → ℝ) (k : K)
    (b : (I.deleteArc a₀).Arc) :
    restrictGammaDeleteArc I a₀ γ k b = γ k ⟨b.1, b.2.1, cgUnliftAdj I b.2.2⟩ := rfl

/-- Modified pricing walk cost on `I.deleteArc a₀` agrees with the original pricing walk cost on
`I`. -/
theorem pricingArcCost_deleteArc_eq (a₀ : I.Arc) (γ : K → I.Arc → ℝ) (k : K)
    (p : (I.deleteArc a₀).FeasiblePath k) :
    TauCeti.walkCost (pricingArcCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) k) p.1.1 =
      TauCeti.walkCost (pricingArcCost I γ k) (deleteArcFeasiblePathEquiv I a₀ k p).1.1.1 := by
  change TauCeti.walkCost
      (fun _ _ (e : (I.deleteArc a₀).graph.AdjHom _ _) ↦ pricingArcCost I γ k (cgUnliftAdj I e))
      p.1.1 =
    TauCeti.walkCost (pricingArcCost I γ k) (cgLowerWalkFromDelete I p.1.1)
  exact cgWalkCost_lowerWalkFromDelete I (pricingArcCost I γ k) p.1.1

/-- Reduced cost on `I.deleteArc a₀` agrees with reduced cost on `I` for paths avoiding `a₀`. -/
theorem reducedCost_deleteArc_eq [DecidableEq V] (a₀ : I.Arc) (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (k : K) (p : (I.deleteArc a₀).FeasiblePath k) :
    reducedCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) ρ k p =
      reducedCost I γ ρ k (deleteArcFeasiblePathEquiv I a₀ k p).1 := by
  rw [reducedCost_eq_walkCost_sub, reducedCost_eq_walkCost_sub, pricingArcCost_deleteArc_eq]

/-- **Branching rule `z_{a₀} = 0` pricing equivalence.** Negative reduced-cost paths avoiding `a₀`
in `I` correspond bijectively to negative reduced-cost paths in `I.deleteArc a₀`. -/
theorem branch_zero_pricing_iff_deleteArc [DecidableEq V] (a₀ : I.Arc) (γ : K → I.Arc → ℝ)
    (ρ : K → ℝ) (k : K) :
    (∃ p : I.FeasiblePath k, a₀ ∉ p.1.1.arrows ∧ reducedCost I γ ρ k p < 0) ↔
      ∃ p' : (I.deleteArc a₀).FeasiblePath k,
        reducedCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) ρ k p' < 0 := by
  constructor
  · rintro ⟨p, hp, hlt⟩
    refine ⟨(deleteArcFeasiblePathEquiv I a₀ k).symm ⟨p, hp⟩, ?_⟩
    rw [reducedCost_deleteArc_eq,
      show (deleteArcFeasiblePathEquiv I a₀ k
        ((deleteArcFeasiblePathEquiv I a₀ k).symm ⟨p, hp⟩)).1 = p from
        congrArg Subtype.val ((deleteArcFeasiblePathEquiv I a₀ k).apply_symm_apply ⟨p, hp⟩)]
    exact hlt
  · rintro ⟨p', hlt⟩
    exact ⟨(deleteArcFeasiblePathEquiv I a₀ k p').1, (deleteArcFeasiblePathEquiv I a₀ k p').2,
      (reducedCost_deleteArc_eq I a₀ γ ρ k p').symm.trans_lt hlt⟩

variable [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K]
  {tildeP : ∀ k, Finset (I.FeasiblePath k)}

omit [DecidableEq K] in
private lemma rmpBranchZeroMatrix_mulVec (S₀ : Finset I.Arc) (v : RMPVar I tildeP → ℝ) (a : S₀) :
    (rmpBranchZeroMatrix I S₀ tildeP *ᵥ v) a = -v (.inl a.1) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp

omit [Fintype V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K] in
private lemma rmpBranchZeroMatrix_transpose_mulVec (S₀ : Finset I.Arc) (ν : S₀ → ℝ) :
    ((rmpBranchZeroMatrix I S₀ tildeP)ᵀ *ᵥ ν) = Sum.elim
      (fun a ↦ by classical exact if h : a ∈ S₀ then -ν ⟨a, h⟩ else 0) (fun _ ↦ 0) := by
  classical
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inl,
      rmpBranchZeroMatrix_apply_inl]
    by_cases h : a ∈ S₀
    · rw [Fintype.sum_eq_single (⟨a, h⟩ : S₀) (fun a' ha' ↦ by
        simp [show a ≠ a'.1 from fun he ↦ ha' (Subtype.ext he.symm)])]
      simp [h]
    · simp only [h, ↓reduceDIte]
      exact Finset.sum_eq_zero fun a' _ ↦ by
        simp [show a ≠ a'.1 from fun he ↦ h (he ▸ a'.2)]
  · simp [Matrix.mulVec, dotProduct]

/-- Primal feasibility of the `z_a = 0` branched RMP. -/
theorem isIneqPrimalFeasible_branchZeroRMP_iff (S₀ : Finset I.Arc) (v : RMPVar I tildeP → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (branchZeroRMPMatrix I S₀ tildeP)
        (branchZeroRMPRhs I S₀) v ↔
      LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v ∧
      ∀ a ∈ S₀, v (.inl a) = 0 := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff,
    branchZeroRMPMatrix_def, branchZeroRMPRhs_def]
  constructor
  · rintro ⟨hrow, hnonneg⟩
    refine ⟨⟨fun i ↦ by simpa using hrow (.inl i), hnonneg⟩, fun a ha ↦ le_antisymm ?_
      (hnonneg (.inl a))⟩
    have hi := hrow (.inr ⟨a, ha⟩)
    simp only [Matrix.fromRows_mulVec, Sum.elim_inr, rmpBranchZeroMatrix_mulVec] at hi; linarith
  · rintro ⟨⟨hrmp, hnonneg⟩, hfix⟩; refine ⟨?_, hnonneg⟩; rintro (i | ⟨a, ha⟩)
    · simpa using hrmp i
    · simp only [Matrix.fromRows_mulVec, Sum.elim_inr, rmpBranchZeroMatrix_mulVec, hfix a ha,
        neg_zero, le_rfl]

omit [DecidableEq V] [DecidableEq K] in
lemma branchZeroRMPRhs_dotProduct (S₀ : Finset I.Arc) (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (θ : I.Arc → ℝ) (ν : S₀ → ℝ) :
    branchZeroRMPRhs I S₀ ⬝ᵥ Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν =
      (∑ k : K, ρ k) - ∑ a : I.Arc, θ a := by
  rw [branchZeroRMPRhs_def, sumElim_dotProduct_sumElim, rmpRhs_dotProduct]; simp [dotProduct]

/-- Dual feasibility characterization for the `z_a = 0` branched RMP. -/
theorem isIneqDualFeasible_branchZeroRMP_iff (S₀ : Finset I.Arc) (γ : K → I.Arc → ℝ) (ρ : K → ℝ)
    (θ : I.Arc → ℝ) (ν : S₀ → ℝ) :
    LinearProgramming.IsIneqDualFeasible (branchZeroRMPMatrix I S₀ tildeP) (rmpCost I tildeP)
        (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν) ↔
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a -
        (by classical exact if h : a ∈ S₀ then ν ⟨a, h⟩ else 0) ≤ I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ reducedCost I γ ρ k p) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧ (∀ a, 0 ≤ ν a) := by
  classical
  rw [LinearProgramming.isIneqDualFeasible_iff, branchZeroRMPMatrix_def,
    LinearProgramming.fromRows_transpose_mulVec, rmpMatrix_transpose_mulVec,
    rmpBranchZeroMatrix_transpose_mulVec]
  constructor
  · rintro ⟨hle, hnonneg⟩
    refine ⟨fun a ↦ ?_, fun k p hp ↦ ?_, fun k a ↦ hnonneg (.inl (.inl (k, a))),
      fun k ↦ hnonneg (.inl (.inr (.inl k))), fun a ↦ hnonneg (.inl (.inr (.inr a))),
      fun a ↦ hnonneg (.inr a)⟩
    · have ha := hle (.inl a); simp only [Pi.add_apply, Sum.elim_inl, rmpCost_inl] at ha
      by_cases hs : a ∈ S₀ <;> simp only [hs, ↓reduceDIte] at ha ⊢ <;> linarith
    · have hkp := hle (.inr ⟨k, ⟨p, hp⟩⟩)
      simp only [Pi.add_apply, Sum.elim_inr, add_zero, rmpCost_inr] at hkp
      rw [reducedCost_def]; linarith
  · rintro ⟨harc, hrc, hγ, hρ, hθ, hν⟩; refine ⟨?_, ?_⟩
    · rintro (a | ⟨k, p⟩)
      · have ha := harc a; simp only [Pi.add_apply, Sum.elim_inl, rmpCost_inl]
        by_cases hs : a ∈ S₀ <;> simp only [hs, ↓reduceDIte] at ha ⊢ <;> linarith
      · simp only [Pi.add_apply, Sum.elim_inr, add_zero, rmpCost_inr]
        have hp := hrc k p.1 p.2; rw [reducedCost_def] at hp; linarith
    · rintro ((⟨k, a⟩ | (k | a)) | a) <;> [exact hγ k a; exact hρ k; exact hθ a; exact hν a]

/-- Full-LP lower bound for `z_a = 0` branching requiring nonnegativity of `reducedCost` only on
paths avoiding `S₀`. -/
theorem branchZeroRMP_lower_bound_of_avoiding (S₀ : Finset I.Arc) {v : RMPVar I tildeP → ℝ}
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {ν : S₀ → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchZeroRMPMatrix I S₀ tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (hrc : ∀ k (p : I.FeasiblePath k), (∀ a ∈ S₀, a ∉ p.1.1.arrows) → 0 ≤ reducedCost I γ ρ k p)
    {z' : TauCeti.Assignment I.graph.AdjHom ℝ} {x' : ∀ k, I.FeasiblePath k → ℝ}
    (hLP' : I.IsPathLPFeasible z' x') (hfix' : ∀ a ∈ S₀, z' a.2.2 = 0) :
    rmpCost I tildeP ⬝ᵥ v ≤ I.pathObj z' x' := by
  classical
  let fullP : ∀ k, Finset (I.FeasiblePath k) := fun k ↦ I.feasiblePaths k
  let v' : RMPVar I fullP → ℝ := toRMPVec I fullP z' (fun kp ↦ x' kp.1 kp.2.1)
  obtain ⟨hv_rmp, _, hobj⟩ := fullP_rmp_primal_feasible I hLP'
  have hv' : LinearProgramming.IsIneqPrimalFeasible (branchZeroRMPMatrix I S₀ fullP)
      (branchZeroRMPRhs I S₀) v' :=
    (isIneqPrimalFeasible_branchZeroRMP_iff I S₀ v').mpr ⟨hv_rmp, fun a ha ↦ hfix' a ha⟩
  obtain ⟨harc, _, hγ, hρ, hθ, hν⟩ :=
    (isIneqDualFeasible_branchZeroRMP_iff I S₀ γ ρ θ ν).mp hdual
  let y := Sum.elim (Sum.elim (fun ka : K × I.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν
  have hy0 : ∀ i, 0 ≤ y i := by
    rintro ((⟨k, a⟩ | (k | a)) | a) <;> [exact hγ k a; exact hρ k; exact hθ a; exact hν a]
  have h1 : rmpCost I tildeP ⬝ᵥ v ≤ (branchZeroRMPMatrix I S₀ fullP *ᵥ v') ⬝ᵥ y := by
    rw [hgap, ← branchZeroRMPRhs_dotProduct I S₀ γ ρ θ ν]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hv'.1 i) (hy0 i)
  have h2 : ((branchZeroRMPMatrix I S₀ fullP)ᵀ *ᵥ y) ⬝ᵥ v' ≤ rmpCost I fullP ⬝ᵥ v' := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases j with a | ⟨k, p⟩
    · have harc_a := harc a
      rw [branchZeroRMPMatrix_def, LinearProgramming.fromRows_transpose_mulVec,
        rmpMatrix_transpose_mulVec, rmpBranchZeroMatrix_transpose_mulVec]
      simp only [Pi.add_apply, Sum.elim_inl, rmpCost_inl]
      refine mul_le_mul_of_nonneg_right ?_ (hv'.2 (.inl a))
      by_cases hs : a ∈ S₀ <;> simp only [hs, ↓reduceDIte] at harc_a ⊢ <;> linarith
    · by_cases havoid : ∀ a ∈ S₀, a ∉ p.1.1.1.arrows
      · have hp := hrc k p.1 havoid; rw [reducedCost_def] at hp
        rw [branchZeroRMPMatrix_def, LinearProgramming.fromRows_transpose_mulVec,
          rmpMatrix_transpose_mulVec, rmpBranchZeroMatrix_transpose_mulVec]
        simp only [Pi.add_apply, Sum.elim_inr, add_zero, rmpCost_inr]
        exact mul_le_mul_of_nonneg_right (by linarith) (hv'.2 (.inr ⟨k, p⟩))
      · push Not at havoid; obtain ⟨a, haS, ha_mem⟩ := havoid
        rcases a with ⟨u, w, e⟩
        have hLP_u := (I.isPathLPFeasible_def z' x').mp hLP'
        have hx_le : x' k p.1 ≤ z' e := by
          have hle : x' k p.1 ≤
              ∑ q ∈ (I.feasiblePaths k).filter
                (fun q ↦ (⟨u, w, e⟩ : I.Arc) ∈ q.1.1.arrows), x' k q :=
            Finset.single_le_sum (fun q _ ↦ (hLP_u.2.2.2 k q).1)
              (Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k _, ha_mem⟩)
          have hlink :
              (∑ q ∈ (I.feasiblePaths k).filter
                (fun q ↦ (⟨u, w, e⟩ : I.Arc) ∈ q.1.1.arrows), x' k q) ≤ z' e := by
            convert (I.isPathLinking_def z' x').mp hLP_u.1 k e
          linarith
        have hx_eq0 : v' (.inr ⟨k, p⟩) = 0 :=
          le_antisymm (hx_le.trans_eq (hfix' ⟨u, w, e⟩ haS)) (hLP_u.2.2.2 k p.1).1
        simp [hx_eq0]
  have hmid : (branchZeroRMPMatrix I S₀ fullP *ᵥ v') ⬝ᵥ y =
      ((branchZeroRMPMatrix I S₀ fullP)ᵀ *ᵥ y) ⬝ᵥ v' := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  exact h1.trans (hmid.le.trans (h2.trans_eq hobj))

/-- **Column generation stopping criterion for `z_{a₀} = 0` branching via `I.deleteArc a₀`.**
Solving BCSP pricing strictly on `I.deleteArc a₀` certifies global LP optimality among all feasible
solutions satisfying `z' a₀.2.2 = 0`. -/
theorem branchZeroRMP_single_deleteArc_stopping_criterion_optimal (hc : ∀ k, 0 ≤ I.flowCost k)
    (a₀ : I.Arc) {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (branchZeroRMPMatrix I {a₀} tildeP)
      (branchZeroRMPRhs I {a₀}) (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ} {ν : ({a₀} : Finset I.Arc) → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (branchZeroRMPMatrix I {a₀} tildeP)
      (rmpCost I tildeP) (Sum.elim (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ν))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (hrc_del : ∀ k (p' : (I.deleteArc a₀).FeasiblePath k),
      0 ≤ reducedCost (I.deleteArc a₀) (restrictGammaDeleteArc I a₀ γ) ρ k p') :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      rmpZ I tildeP v a₀.2.2 = 0 ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' → z' a₀.2.2 = 0 →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨hv_rmp, hfix⟩ :=
    (isIneqPrimalFeasible_branchZeroRMP_iff I {a₀} v).mp hv.isIneqPrimalFeasible
  obtain ⟨x_norm, _, hLP, hobj_le⟩ := ineq_rmp_normalizes_of_nonneg_flowCost I hc hv_rmp
  have hfixZ : ∀ a ∈ ({a₀} : Finset I.Arc), rmpZ I tildeP v a.2.2 = 0 := fun a ha ↦ by
    simpa [rmpZ_apply, I.toArc_def] using hfix a ha
  have hrc_avoid : ∀ k (p : I.FeasiblePath k),
      (∀ a ∈ ({a₀} : Finset I.Arc), a ∉ p.1.1.arrows) → 0 ≤ reducedCost I γ ρ k p := by
    intro k p havoid
    have hp_not : a₀ ∉ p.1.1.arrows := havoid a₀ (Finset.mem_singleton_self a₀)
    have hEq := reducedCost_deleteArc_eq I a₀ γ ρ k
      ((deleteArcFeasiblePathEquiv I a₀ k).symm ⟨p, hp_not⟩)
    rw [show (deleteArcFeasiblePathEquiv I a₀ k
        ((deleteArcFeasiblePathEquiv I a₀ k).symm ⟨p, hp_not⟩)).1 = p from
      congrArg Subtype.val ((deleteArcFeasiblePathEquiv I a₀ k).apply_symm_apply ⟨p, hp_not⟩)]
      at hEq
    exact hEq ▸ hrc_del k _
  have heq : I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) =
      rmpCost I tildeP ⬝ᵥ v :=
    le_antisymm hobj_le
      (branchZeroRMP_lower_bound_of_avoiding I {a₀} hdual hgap hrc_avoid hLP hfixZ)
  exact ⟨x_norm, hLP, hfixZ a₀ (Finset.mem_singleton_self a₀), heq,
    fun z' x' hLP' hz0' ↦
      heq.le.trans (branchZeroRMP_lower_bound_of_avoiding I {a₀} hdual hgap hrc_avoid hLP'
        fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact hz0')⟩

end BranchZeroPricingAndDuality

section BranchNodeIntegrality

variable [Fintype V] [Fintype K] [DecidableRel I.graph.Adj]

/-- **Section 3.2 branching-node integrality (`lines 885–889`).**
At any branch-and-bound node fixing `z_a = 1` on `S₁` and `z_a = 0` on `S₀`, if an optimal solution
`(z, x)` of the node's path LP relaxation satisfies `z_a ∈ {0, 1}` on every arc, then `(z, x)` can
be rounded (keeping `z` fixed, so both `S₁` and `S₀` branching constraints are preserved) to a
binary path-ILP solution `(z, x')` of the exact same objective value that is optimal over all
`(S₁, S₀)`-branched path-LP solutions. -/
theorem branchNode_exists_optimal_isPathILPFeasible
    (S₁ S₀ : Finset I.Arc)
    {z : TauCeti.Assignment I.graph.AdjHom ℝ} {x : ∀ k, I.FeasiblePath k → ℝ}
    (hLP : I.IsPathLPFeasible z x)
    (hS₁ : ∀ a ∈ S₁, z a.2.2 = 1) (hS₀ : ∀ a ∈ S₀, z a.2.2 = 0)
    (hz_bin : ∀ ⦃u v : V⦄ (a : I.graph.AdjHom u v), z a = 0 ∨ z a = 1)
    (hopt : ∀ z' x', I.IsPathLPFeasible z' x' →
      (∀ a ∈ S₁, z' a.2.2 = 1) → (∀ a ∈ S₀, z' a.2.2 = 0) →
      I.pathObj z x ≤ I.pathObj z' x') :
    ∃ x' : ∀ k, I.FeasiblePath k → ℝ,
      I.IsPathILPFeasible z x' ∧
      I.pathObj z x' = I.pathObj z x ∧
      ∀ z' x'', I.IsPathLPFeasible z' x'' →
        (∀ a ∈ S₁, z' a.2.2 = 1) → (∀ a ∈ S₀, z' a.2.2 = 0) →
        I.pathObj z x' ≤ I.pathObj z' x'' := by
  have hsr : I.IsPathSemiRelaxedFeasible z x := ⟨hLP.1, hLP.2.1, hz_bin, hLP.2.2.2⟩
  obtain ⟨x', hx'_ilp, hx'_le⟩ := hsr.exists_isPathILPFeasible_le
  have hx'_ge : I.pathObj z x ≤ I.pathObj z x' :=
    hopt z x' hx'_ilp.to_isPathLPFeasible hS₁ hS₀
  have heq : I.pathObj z x' = I.pathObj z x := le_antisymm hx'_le hx'_ge
  exact ⟨x', hx'_ilp, heq,
    fun z' x'' hLP' h1' h0' ↦ heq.le.trans (hopt z' x'' hLP' h1' h0')⟩

/-- **Unconditional branching-node semi-relaxed attainment (`lines 885–889`).**
At any consistent branch-and-bound node (`Disjoint S₁ S₀`) where every commodity admits at least one
metric-feasible path avoiding the forbidden arc set `S₀`, the `(S₁, S₀)`-branched semi-relaxed path
model attains an optimal solution `(z, x)` in which both `z` and `x` are binary. -/
theorem branchNode_exists_isPathILPFeasible_optimal_semiRelaxed
    (S₁ S₀ : Finset I.Arc) (hdisj : Disjoint S₁ S₀)
    (hfeas : ∀ k : K, ∃ p : I.FeasiblePath k, ∀ a ∈ S₀, a ∉ p.1.1.arrows) :
    ∃ (z : TauCeti.Assignment I.graph.AdjHom ℝ) (x : ∀ k, I.FeasiblePath k → ℝ),
      I.IsPathILPFeasible z x ∧
      (∀ a ∈ S₁, z a.2.2 = 1) ∧ (∀ a ∈ S₀, z a.2.2 = 0) ∧
      ∀ z' x', I.IsPathSemiRelaxedFeasible z' x' →
        (∀ a ∈ S₁, z' a.2.2 = 1) → (∀ a ∈ S₀, z' a.2.2 = 0) →
        I.pathObj z x ≤ I.pathObj z' x' := by
  classical
  let ft : ∀ k, Fintype (I.FeasiblePath k) := fun k ↦ Fintype.ofFinite _
  let Z : Type _ := Finset I.Arc × (∀ k : K, I.FeasiblePath k)
  let ftZ : Fintype Z := @instFintypeProd (Finset I.Arc) (∀ k, I.FeasiblePath k) inferInstance
    (@Pi.instFintype K I.FeasiblePath _ inferInstance ft)
  let mkZ (c : Z) : TauCeti.Assignment I.graph.AdjHom ℝ :=
    fun u v e ↦ if (⟨u, v, e⟩ : I.Arc) ∈ c.1 then 1 else 0
  let mkX (c : Z) (k : K) (p : I.FeasiblePath k) : ℝ := if p = c.2 k then 1 else 0
  let P (c : Z) : Prop :=
    S₁ ⊆ c.1 ∧ Disjoint c.1 S₀ ∧
      ∀ (k : K) ⦃u v : V⦄ (e : I.graph.AdjHom u v),
        (⟨u, v, e⟩ : I.Arc) ∈ (c.2 k).1.1.arrows → (⟨u, v, e⟩ : I.Arc) ∈ c.1
  have hc_ilp : ∀ c : Z, P c → I.IsPathILPFeasible (mkZ c) (mkX c) ∧
      (∀ a ∈ S₁, mkZ c a.2.2 = 1) ∧ (∀ a ∈ S₀, mkZ c a.2.2 = 0) := fun c ⟨hsub, hdj, hc⟩ ↦ by
    refine ⟨⟨fun k u v e ↦ ?_, fun k ↦ ?_, fun _ _ _ ↦ by dsimp [mkZ]; split_ifs <;> simp,
      fun _ _ ↦ by dsimp [mkX]; split_ifs <;> simp⟩,
      fun ⟨u, v, e⟩ ha ↦ by simp [mkZ, hsub ha],
      fun ⟨u, v, e⟩ ha ↦ by simp [mkZ, Finset.disjoint_right.mp hdj ha]⟩
    · by_cases hm : (⟨u, v, e⟩ : I.Arc) ∈ (c.2 k).1.1.arrows
      · rw [Finset.sum_filter, Finset.sum_eq_single (c.2 k) (fun _ _ hp ↦ by simp [mkX, hp])
          (fun h ↦ False.elim (h (I.mem_feasiblePaths k _)))]; simp [mkX, mkZ, hm, hc k e hm]
      · rw [Finset.sum_eq_zero fun p hp ↦ by
          simp [mkX, show p ≠ c.2 k from fun h ↦ hm (h ▸ (Finset.mem_filter.mp hp).2)]]
        dsimp [mkZ]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_single (c.2 k) (fun _ _ hp ↦ by simp [mkX, hp])
        (fun h ↦ False.elim (h (I.mem_feasiblePaths k _)))]; simp [mkX]
  choose p₀ hp₀ using hfeas
  let S : Finset Z := (@Finset.univ Z ftZ).filter P
  have hSne : S.Nonempty := ⟨(Finset.univ \ S₀, p₀), Finset.mem_filter.mpr
    ⟨@Finset.mem_univ Z ftZ _, fun a ha ↦ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ a, Finset.disjoint_left.mp hdisj ha⟩,
      Finset.sdiff_disjoint,
      fun k u v e hm ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h0 ↦ hp₀ k _ h0 hm⟩⟩⟩
  obtain ⟨c₀, hc₀S, hc₀_min⟩ := S.exists_min_image (fun c ↦ I.pathObj (mkZ c) (mkX c)) hSne
  obtain ⟨hILP₀, h1₀, h0₀⟩ := hc_ilp c₀ (Finset.mem_filter.mp hc₀S).2
  refine ⟨mkZ c₀, mkX c₀, hILP₀, h1₀, h0₀, fun z' x' hsr h1' h0' ↦ ?_⟩
  obtain ⟨x'', hx''_ilp, hx''_le⟩ := hsr.exists_isPathILPFeasible_le
  have huniq : ∀ k, ∃ p : I.FeasiblePath k, x'' k p = 1 ∧ ∀ q, q ≠ p → x'' k q = 0 := fun k ↦ by
    have hpos : ∃ p ∈ I.feasiblePaths k, 0 < x'' k p := by
      by_contra hn; push Not at hn
      linarith [Finset.sum_nonpos (fun p hp ↦ hn p hp), hx''_ilp.2.1 k]
    obtain ⟨p, _, hp0⟩ := hpos
    have hp1 : x'' k p = 1 := (hx''_ilp.2.2.2 k p).resolve_left hp0.ne'
    refine ⟨p, hp1, fun q hqp ↦ (hx''_ilp.2.2.2 k q).resolve_right fun hq1 ↦ ?_⟩
    have h2 : (2 : ℝ) ≤ ∑ r ∈ I.feasiblePaths k, x'' k r :=
      (by rw [Finset.sum_pair hqp.symm, hp1, hq1]; norm_num :
        (2 : ℝ) = ∑ r ∈ ({p, q} : Finset (I.FeasiblePath k)), x'' k r).trans_le
        (Finset.sum_le_sum_of_subset_of_nonneg (fun r _ ↦ I.mem_feasiblePaths k r)
          fun r _ _ ↦ (hx''_ilp.2.2.2 k r).elim (·.ge) (·.symm ▸ zero_le_one))
    linarith [hx''_ilp.2.1 k]
  choose p₁ hp₁_one hp₁_zero using huniq
  let c₁ : Z := (Finset.univ.filter fun a : I.Arc ↦ z' a.2.2 = 1, p₁)
  have hc₁S : c₁ ∈ S := Finset.mem_filter.mpr ⟨@Finset.mem_univ Z ftZ _,
    fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1' a ha⟩,
    Finset.disjoint_left.mpr fun a ha h0 ↦ by
      have hz1 : z' a.2.2 = 1 := (Finset.mem_filter.mp ha).2
      linarith [h0' a h0],
    fun k u v e hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx''_ilp.2.2.1 e).resolve_left ?_⟩⟩
  · have hmkZ : mkZ c₁ = z' := by
      ext u v e; rcases hx''_ilp.2.2.1 e with h0 | h1
      · simp [mkZ, c₁, h0]
      · simp [mkZ, c₁, h1]
    have hmkX : mkX c₁ = x'' := by
      ext k q; by_cases hq : q = p₁ k <;> [simp [mkX, c₁, hq, hp₁_one k];
        simp [mkX, c₁, hq, hp₁_zero k q hq]]
    exact (hc₀_min c₁ hc₁S).trans (by rw [hmkZ, hmkX]; exact hx''_le)
  · have hle := Finset.single_le_sum
      (s := (I.feasiblePaths k).filter (fun q ↦ (⟨u, v, e⟩ : I.Arc) ∈ q.1.1.arrows)) (f := x'' k)
      (fun q _ ↦ (hx''_ilp.2.2.2 k q).elim (·.ge) (·.symm ▸ zero_le_one))
      (Finset.mem_filter.mpr ⟨I.mem_feasiblePaths k (p₁ k), hm⟩)
    linarith [hp₁_one k, hx''_ilp.1 k e]

end BranchNodeIntegrality

end BranchingPricingInvariance

section Witnesses

private def bpwGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 2)

private instance : DecidableRel bpwGraph.Adj := fun u v ↦ by
  dsimp [bpwGraph]; infer_instance

private def bpwInstance : NDSRInstance (Fin 4) (Fin 2) Unit where
  graph := bpwGraph
  source k := if k = 0 then 0 else 1
  sink _ := 3
  activationCost u v _ := if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 1 else 2
  flowCost _ _ _ _ := 1
  weight _ _ u v _ := if u = 1 ∧ v = 2 then 2 else 1
  limit _ _ := 2

private instance : DecidableRel bpwInstance.graph.Adj := fun u v ↦ by
  dsimp [bpwInstance]; infer_instance

private lemma bpw_adj01 : bpwInstance.graph.Adj 0 1 := by dsimp [bpwInstance, bpwGraph]; decide
private lemma bpw_adj13 : bpwInstance.graph.Adj 1 3 := by dsimp [bpwInstance, bpwGraph]; decide
private lemma bpw_adj02 : bpwInstance.graph.Adj 0 2 := by dsimp [bpwInstance, bpwGraph]; decide
private lemma bpw_adj23 : bpwInstance.graph.Adj 2 3 := by dsimp [bpwInstance, bpwGraph]; decide
private lemma bpw_adj12 : bpwInstance.graph.Adj 1 2 := by dsimp [bpwInstance, bpwGraph]; decide

private def bpwArc01 : bpwInstance.Arc := ⟨0, 1, ⟨bpw_adj01⟩⟩
private def bpwArc13 : bpwInstance.Arc := ⟨1, 3, ⟨bpw_adj13⟩⟩
private def bpwArc02 : bpwInstance.Arc := ⟨0, 2, ⟨bpw_adj02⟩⟩
private def bpwArc23 : bpwInstance.Arc := ⟨2, 3, ⟨bpw_adj23⟩⟩
private def bpwArc12 : bpwInstance.Arc := ⟨1, 2, ⟨bpw_adj12⟩⟩

private def bpwWalk0A : TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨bpw_adj01⟩).cons ⟨bpw_adj13⟩
private def bpwWalk0B : TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨bpw_adj02⟩).cons ⟨bpw_adj23⟩
private def bpwWalk1A : TauCeti.ArrowWalk bpwInstance.graph.AdjHom 1 3 :=
  (TauCeti.ArrowWalk.nil (1 : Fin 4)).cons ⟨bpw_adj13⟩

private def bpwPath0A : bpwInstance.FeasiblePath 0 :=
  ⟨⟨(rfl : bpwInstance.source 0 = 0) ▸ (rfl : bpwInstance.sink 0 = 3) ▸ bpwWalk0A, by
      change bpwWalk0A.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, bpwWalk0A, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (bpwInstance.weight 0 _) bpwWalk0A ≤ 2
      simp [bpwWalk0A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]; norm_num⟩

private def bpwPath0B : bpwInstance.FeasiblePath 0 :=
  ⟨⟨(rfl : bpwInstance.source 0 = 0) ▸ (rfl : bpwInstance.sink 0 = 3) ▸ bpwWalk0B, by
      change bpwWalk0B.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, bpwWalk0B, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (bpwInstance.weight 0 _) bpwWalk0B ≤ 2
      simp [bpwWalk0B, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]; norm_num⟩

private def bpwPath1A : bpwInstance.FeasiblePath 1 :=
  ⟨⟨(rfl : bpwInstance.source 1 = 1) ▸ (rfl : bpwInstance.sink 1 = 3) ▸ bpwWalk1A, by
      change bpwWalk1A.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, bpwWalk1A, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (bpwInstance.weight 1 _) bpwWalk1A ≤ 2
      simp [bpwWalk1A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]⟩

private lemma bpw_arc_cases (a : bpwInstance.Arc) :
    a = bpwArc01 ∨ a = bpwArc13 ∨ a = bpwArc02 ∨ a = bpwArc23 ∨ a = bpwArc12 := by
  rcases a with ⟨u, w, e⟩; have h := e.down
  fin_cases u <;> fin_cases w <;> simp [bpwInstance, bpwGraph] at h
  · exact .inl (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))))
  · exact .inr (.inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))))))
  · exact .inr (.inr (.inr (.inr (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))))
  · exact .inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))
  · exact .inr (.inr (.inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))))

private lemma bpw_walkCost_nonneg {k : Fin 2} {s t : Fin 4}
    (w : TauCeti.ArrowWalk bpwInstance.graph.AdjHom s t) :
    0 ≤ TauCeti.walkCost (bpwInstance.weight k ()) w := by
  rw [TauCeti.walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx
    dsimp [bpwInstance]; split_ifs <;> norm_num

private lemma bpw_path0_cases (p : bpwInstance.FeasiblePath 0) :
    p = bpwPath0A ∨ p = bpwPath0B := by
  obtain ⟨⟨w, hw⟩, hfeas⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 u at q
    change bpwInstance.graph.AdjHom u 3 at e
    have hu : u = 1 ∨ u = 2 := by
      have hed := e.down; fin_cases u <;> simp [bpwInstance, bpwGraph] at hed ⊢
    rcases hu with rfl | rfl
    · left; ext1; ext1; cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 y at q'
        change bpwInstance.graph.AdjHom y 1 at e'
        have hy : y = 0 := by
          have hed := e'.down; fin_cases y <;> simp [bpwInstance, bpwGraph] at hed ⊢
        subst hy
        have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q', hw.of_cons.of_cons⟩)
        subst hnil; have he' : e' = ⟨bpw_adj01⟩ := Subsingleton.elim _ _
        have he : e = ⟨bpw_adj13⟩ := Subsingleton.elim _ _; subst he'; subst he; rfl
    · cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 y at q'
        change bpwInstance.graph.AdjHom y 2 at e'
        have hy : y = 0 ∨ y = 1 := by
          have hed := e'.down; fin_cases y <;> simp [bpwInstance, bpwGraph] at hed ⊢
        rcases hy with rfl | rfl
        · right; ext1; ext1
          have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q', hw.of_cons.of_cons⟩)
          subst hnil; have he' : e' = ⟨bpw_adj02⟩ := Subsingleton.elim _ _
          have he : e = ⟨bpw_adj23⟩ := Subsingleton.elim _ _; subst he'; subst he; rfl
        · exfalso; cases q' with
          | @cons z _ q'' e'' =>
            change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 0 z at q''
            change bpwInstance.graph.AdjHom z 1 at e''
            have hz : z = 0 := by
              have hed := e''.down; fin_cases z <;> simp [bpwInstance, bpwGraph] at hed ⊢
            subst hz; have hm := hfeas ()
            change TauCeti.walkCost (bpwInstance.weight 0 ())
              (((TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e'') e').cons e)) ≤ 2 at hm
            rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_cons] at hm
            have hwt := bpw_walkCost_nonneg (k := 0) q''
            dsimp [bpwInstance] at hm hwt; linarith

private lemma bpw_path1_unique (p : bpwInstance.FeasiblePath 1) : p = bpwPath1A := by
  obtain ⟨⟨w, hw⟩, hfeas⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 1 u at q
    change bpwInstance.graph.AdjHom u 3 at e
    have hu : u = 1 ∨ u = 2 := by
      have hed := e.down; fin_cases u <;> simp [bpwInstance, bpwGraph] at hed ⊢
    rcases hu with rfl | rfl
    · ext1; ext1
      have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q, hw.of_cons⟩)
      subst hnil; have he : e = ⟨bpw_adj13⟩ := Subsingleton.elim _ _; subst he; rfl
    · exfalso; cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk bpwInstance.graph.AdjHom 1 y at q'
        change bpwInstance.graph.AdjHom y 2 at e'
        have hy : y = 0 ∨ y = 1 := by
          have hed := e'.down; fin_cases y <;> simp [bpwInstance, bpwGraph] at hed ⊢
        rcases hy with rfl | rfl
        · exfalso; cases q' with
          | @cons z _ q'' e'' =>
            have hed := e''.down; fin_cases z <;> simp [bpwInstance, bpwGraph] at hed
        · have hm := hfeas ()
          change TauCeti.walkCost (bpwInstance.weight 1 ())
            ((TauCeti.ArrowWalk.cons q' e').cons e) ≤ 2 at hm
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons] at hm
          have hwt := bpw_walkCost_nonneg (k := 1) q'
          dsimp [bpwInstance] at hm hwt; linarith

private lemma bpw_activation_cost_sum (z : TauCeti.Assignment bpwInstance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost bpwInstance.activationCost z =
      z ⟨bpw_adj01⟩ + 2 * z ⟨bpw_adj13⟩ + 2 * z ⟨bpw_adj02⟩ + 2 * z ⟨bpw_adj23⟩ +
        z ⟨bpw_adj12⟩ := by
  classical
  rw [TauCeti.assignmentCost_def, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four]
  have hz : ∀ (u v : Fin 4) (h : ¬bpwInstance.graph.Adj u v),
      (∑ e : bpwInstance.graph.AdjHom u v, z e • bpwInstance.activationCost e) = 0 :=
    fun u v h ↦ Finset.sum_eq_zero fun e _ ↦ False.elim (h e.down)
  rw [hz 0 0 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 0 3 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 1 0 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 1 1 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 2 0 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 2 1 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 2 2 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 3 0 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 3 1 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 3 2 (by dsimp [bpwInstance, bpwGraph]; decide),
    hz 3 3 (by dsimp [bpwInstance, bpwGraph]; decide),
    Fintype.sum_eq_single ⟨bpw_adj01⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨bpw_adj02⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨bpw_adj12⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨bpw_adj13⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨bpw_adj23⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _)))]
  simp [bpwInstance, smul_eq_mul]; ring

/-- Non-degenerate 4-vertex, 2-commodity, 1-metric branching witness with non-empty forced arc set
`S₁ = {0 → 2, 2 → 3}` (`S₁.Nonempty`), forbidden arc `a₀ = (0 → 1)` (`{a₀}` disjoint from `S₁`),
and strict column subset `tildeP 0 = {0 → 2 → 3} ⊂ feasiblePaths 0` (forcing commodity `0` onto
the detour `0 → 2 → 3` of branched optimal value `9 > 6`), jointly witnessing:
1. `branchOneRMP_stopping_criterion_optimal` on `S₁` (with strictly positive branch duals `μ > 0`),
2. `branchZeroRMP_single_deleteArc_stopping_criterion_optimal` on `a₀` (with strictly positive
   branch dual `ν > 0` and pricing restricted to `I.deleteArc a₀`), and
3. `branchNode_exists_optimal_isPathILPFeasible` producing an optimal binary solution `(z, x')` at
   the `(S₁, {a₀})` branching node. -/
theorem branching_pricing_witness :
    ∃ (I : NDSRInstance (Fin 4) (Fin 2) Unit) (_ : DecidableRel I.graph.Adj)
      (S₁ : Finset I.Arc) (a₀ : I.Arc)
      (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ),
      S₁.Nonempty ∧ Disjoint S₁ {a₀} ∧ (∀ k, 0 ≤ I.flowCost k) ∧
      (tildeP 0 ⊂ I.feasiblePaths 0) ∧
      LinearProgramming.IsIneqPrimalOptimal (branchOneRMPMatrix I S₁ tildeP)
        (branchOneRMPRhs I S₁) (rmpCost I tildeP) v ∧
      LinearProgramming.IsIneqPrimalOptimal (branchZeroRMPMatrix I {a₀} tildeP)
        (branchZeroRMPRhs I {a₀}) (rmpCost I tildeP) v ∧
      (∃ z x, I.IsPathILPFeasible z x ∧
        (∀ a ∈ S₁, z a.2.2 = 1) ∧ z a₀.2.2 = 0 ∧ I.pathObj z x = 9 ∧
        (∀ z' x', I.IsPathLPFeasible z' x' → (∀ a ∈ S₁, z' a.2.2 = 1) →
          9 ≤ I.pathObj z' x') ∧
        (∀ z' x', I.IsPathLPFeasible z' x' → z' a₀.2.2 = 0 →
          9 ≤ I.pathObj z' x')) := by
  classical
  let S₁ : Finset bpwInstance.Arc := {bpwArc02, bpwArc23}
  let a₀ : bpwInstance.Arc := bpwArc01
  have hne02_01 : bpwArc02 ≠ bpwArc01 := fun h ↦ by
    have := congrArg (fun a : bpwInstance.Arc ↦ a.2.1) h; simp [bpwArc02, bpwArc01] at this
  have hne23_01 : bpwArc23 ≠ bpwArc01 := fun h ↦ by
    have := congrArg Sigma.fst h; simp [bpwArc23, bpwArc01] at this
  have hne01_13 : bpwArc01 ≠ bpwArc13 := fun h ↦ by
    have := congrArg Sigma.fst h; simp [bpwArc01, bpwArc13] at this
  have hne02_23 : bpwArc02 ≠ bpwArc23 := fun h ↦ by
    have := congrArg Sigma.fst h; simp [bpwArc02, bpwArc23] at this
  have hdisj : Disjoint S₁ {a₀} := Finset.disjoint_singleton_right.mpr fun h ↦ by
    rcases Finset.mem_insert.mp h with h1 | h2
    · exact hne02_01 h1.symm
    · exact hne23_01 (Finset.mem_singleton.mp h2).symm
  let tildeP : ∀ k : Fin 2, Finset (bpwInstance.FeasiblePath k) := fun k ↦ match k with
    | 0 => {bpwPath0B} | 1 => {bpwPath1A}
  have hne_0BA : bpwPath0B ≠ bpwPath0A := fun h ↦ by
    have hv := congrArg (fun p : bpwInstance.FeasiblePath 0 ↦ p.1.1.vertices) h
    change bpwWalk0B.vertices = bpwWalk0A.vertices at hv; simp [bpwWalk0A, bpwWalk0B] at hv
  have hssub : tildeP 0 ⊂ bpwInstance.feasiblePaths 0 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun p _ ↦ bpwInstance.mem_feasiblePaths 0 p, fun h ↦ by
      have hm := h ▸ bpwInstance.mem_feasiblePaths 0 bpwPath0A
      exact hne_0BA (Finset.mem_singleton.mp hm).symm⟩
  let v : RMPVar bpwInstance tildeP → ℝ := fun j ↦ match j with
    | .inl a => if a = bpwArc02 ∨ a = bpwArc23 ∨ a = bpwArc13 then 1 else 0 | .inr _ => 1
  have hp0A_arr : bpwPath0A.1.1.arrows = [bpwArc01, bpwArc13] := by
    change bpwWalk0A.arrows = [bpwArc01, bpwArc13]
    rw [bpwWalk0A, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil]; rfl
  have hp0B_arr : bpwPath0B.1.1.arrows = [bpwArc02, bpwArc23] := by
    change bpwWalk0B.arrows = [bpwArc02, bpwArc23]
    rw [bpwWalk0B, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil]; rfl
  have hp1A_arr : bpwPath1A.1.1.arrows = [bpwArc13] := by
    change bpwWalk1A.arrows = [bpwArc13]
    rw [bpwWalk1A, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]; rfl
  have hfc0A : bpwInstance.pathFlowCost 0 bpwPath0A = 2 := by
    rw [bpwInstance.pathFlowCost_def]
    change TauCeti.walkCost (bpwInstance.flowCost 0) bpwWalk0A = 2
    simp [bpwWalk0A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]; norm_num
  have hfc0B : bpwInstance.pathFlowCost 0 bpwPath0B = 2 := by
    rw [bpwInstance.pathFlowCost_def]
    change TauCeti.walkCost (bpwInstance.flowCost 0) bpwWalk0B = 2
    simp [bpwWalk0B, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]; norm_num
  have hfc1A : bpwInstance.pathFlowCost 1 bpwPath1A = 1 := by
    rw [bpwInstance.pathFlowCost_def]
    change TauCeti.walkCost (bpwInstance.flowCost 1) bpwWalk1A = 1
    simp [bpwWalk1A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, bpwInstance]
  have hv_rmp : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix bpwInstance tildeP)
      (rmpRhs bpwInstance) v := by
    refine (isIneqPrimalFeasible_rmp_iff bpwInstance v).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro k a
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [Fintype.sum_eq_single ⟨bpwPath0B, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
        dsimp [v]; rw [hp0B_arr]
        rcases bpw_arc_cases a with rfl | rfl | rfl | rfl | rfl <;>
          simp [bpwArc01, bpwArc13, bpwArc02, bpwArc23, bpwArc12]
      · rw [Fintype.sum_eq_single ⟨bpwPath1A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
        dsimp [v]; rw [hp1A_arr]
        rcases bpw_arc_cases a with rfl | rfl | rfl | rfl | rfl <;>
          simp [bpwArc01, bpwArc13, bpwArc02, bpwArc23, bpwArc12]
    · intro k
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [Fintype.sum_eq_single ⟨bpwPath0B, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
      · rw [Fintype.sum_eq_single ⟨bpwPath1A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
    · intro a; constructor <;> (dsimp [v]; split_ifs <;> norm_num)
    · intro ⟨_, _⟩; dsimp [v]; norm_num
  have hv_b1 : LinearProgramming.IsIneqPrimalFeasible (branchOneRMPMatrix bpwInstance S₁ tildeP)
      (branchOneRMPRhs bpwInstance S₁) v :=
    (isIneqPrimalFeasible_branchOneRMP_iff bpwInstance S₁ v).mpr
      ⟨hv_rmp, fun a ha ↦ by
        rcases Finset.mem_insert.mp ha with rfl | h2
        · simp [v]
        · rw [Finset.mem_singleton.mp h2]; simp [v]⟩
  have hv_b0 : LinearProgramming.IsIneqPrimalFeasible (branchZeroRMPMatrix bpwInstance {a₀} tildeP)
      (branchZeroRMPRhs bpwInstance {a₀}) v :=
    (isIneqPrimalFeasible_branchZeroRMP_iff bpwInstance {a₀} v).mpr
      ⟨hv_rmp, fun a ha ↦ by
        rw [Finset.mem_singleton.mp ha]; simp [v, a₀, bpwArc01, bpwArc02, bpwArc23, bpwArc13]⟩
  have hprimal_val : rmpCost bpwInstance tildeP ⬝ᵥ v = 9 := by
    rw [rmpCost_dotProduct_eq_pathObj, bpwInstance.pathObj_def, bpw_activation_cost_sum,
      Fin.sum_univ_two]
    have hs0 : ∑ p ∈ bpwInstance.feasiblePaths 0,
        bpwInstance.pathFlowCost 0 p * extendRMPFlow bpwInstance tildeP
          (rmpX bpwInstance tildeP v) 0 p = 2 := by
      rw [Finset.sum_eq_single bpwPath0B]
      · rw [extendRMPFlow_of_mem _ _ _ 0 (Finset.mem_singleton_self _), hfc0B]; simp [v]
      · intro p _ hp
        have hn : p ∉ tildeP 0 := by simpa [tildeP] using hp
        rw [extendRMPFlow_of_notMem _ _ _ 0 hn, mul_zero]
      · intro hm; exact False.elim (hm (bpwInstance.mem_feasiblePaths 0 _))
    have hs1 : ∑ p ∈ bpwInstance.feasiblePaths 1,
        bpwInstance.pathFlowCost 1 p * extendRMPFlow bpwInstance tildeP
          (rmpX bpwInstance tildeP v) 1 p = 1 := by
      rw [Finset.sum_eq_single bpwPath1A]
      · rw [extendRMPFlow_of_mem _ _ _ 1 (Finset.mem_singleton_self _), hfc1A]; simp [v]
      · intro p _ hp; exact False.elim (hp (bpw_path1_unique p))
      · intro hm; exact False.elim (hm (bpwInstance.mem_feasiblePaths 1 _))
    rw [hs0, hs1]
    simp only [rmpZ_apply, NDSRInstance.toArc_def, v, bpwArc13, bpwArc02, bpwArc23]; norm_num
  -- Dual witness for S₁ = {02, 23}: γ = 0, ρ_0 = 2, ρ_1 = 3, γ_1(13) = 2, μ = 2 (value 5 + 4 = 9)
  let γ₁ : Fin 2 → bpwInstance.Arc → ℝ := fun k a ↦ match k with
    | 0 => 0
    | 1 => if a = bpwArc13 then 2 else 0
  let ρ₁ : Fin 2 → ℝ := fun k ↦ match k with | 0 => 2 | 1 => 3
  let θ₁ : bpwInstance.Arc → ℝ := fun _ ↦ 0
  let μ₁ : S₁ → ℝ := fun _ ↦ 2
  have hrc₁_0A : 0 ≤ reducedCost bpwInstance γ₁ ρ₁ 0 bpwPath0A := by
    rw [reducedCost_def, hfc0A, hp0A_arr, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.sum_pair hne01_13]
    simp [γ₁, ρ₁]
  have hrc₁_0B : 0 ≤ reducedCost bpwInstance γ₁ ρ₁ 0 bpwPath0B := by
    rw [reducedCost_def, hfc0B, hp0B_arr, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.sum_pair hne02_23]
    simp [γ₁, ρ₁]
  have hrc₁_1A : 0 ≤ reducedCost bpwInstance γ₁ ρ₁ 1 bpwPath1A := by
    rw [reducedCost_def, hfc1A, hp1A_arr]; simp [γ₁, ρ₁]; norm_num
  have hrc₁ : ∀ k (p : bpwInstance.FeasiblePath k), 0 ≤ reducedCost bpwInstance γ₁ ρ₁ k p := by
    intro k p; fin_cases k
    · rcases bpw_path0_cases p with rfl | rfl <;> [exact hrc₁_0A; exact hrc₁_0B]
    · rw [bpw_path1_unique p]; exact hrc₁_1A
  let y₁ := Sum.elim (Sum.elim (fun ka : Fin 2 × bpwInstance.Arc ↦ γ₁ ka.1 ka.2)
    (Sum.elim ρ₁ θ₁)) μ₁
  have hy₁_feas : LinearProgramming.IsIneqDualFeasible (branchOneRMPMatrix bpwInstance S₁ tildeP)
      (rmpCost bpwInstance tildeP) y₁ := by
    refine (isIneqDualFeasible_branchOneRMP_iff bpwInstance S₁ γ₁ ρ₁ θ₁ μ₁).mpr
      ⟨?_, fun k p _ ↦ hrc₁ k p, ?_, fun k ↦ by fin_cases k <;> norm_num [ρ₁],
        fun _ ↦ le_rfl, fun _ ↦ by norm_num [μ₁]⟩
    · intro a; rw [Fin.sum_univ_two]; simp only [θ₁, sub_zero]
      rcases bpw_arc_cases a with rfl | rfl | rfl | rfl | rfl
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (by
          rcases Finset.mem_insert.mp h with h1 | h2
          · exact hne02_01 h1.symm
          · exact hne23_01 (Finset.mem_singleton.mp h2).symm)]
        simp [bpwInstance, γ₁, bpwArc01, bpwArc13]
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (by
          rcases Finset.mem_insert.mp h with h1 | h2
          · have := congrArg Sigma.fst h1; simp [bpwArc13, bpwArc02] at this
          · have := congrArg Sigma.fst (Finset.mem_singleton.mp h2)
            simp [bpwArc13, bpwArc23] at this)]
        simp [bpwInstance, γ₁, bpwArc13]
      · rw [dite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_insert_self _ _))]
        simp [bpwInstance, γ₁, bpwArc02, bpwArc13]
      · rw [dite_eq_left_iff.mpr fun h ↦ False.elim
          (h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))]
        simp [bpwInstance, γ₁, bpwArc23, bpwArc13]
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (by
          rcases Finset.mem_insert.mp h with h1 | h2
          · have := congrArg Sigma.fst h1; simp [bpwArc12, bpwArc02] at this
          · have := congrArg Sigma.fst (Finset.mem_singleton.mp h2)
            simp [bpwArc12, bpwArc23] at this)]
        simp [bpwInstance, γ₁, bpwArc12, bpwArc13]
    · intro k a; fin_cases k
      · exact le_rfl
      · dsimp [γ₁]; split_ifs <;> norm_num
  have hy₁_val : branchOneRMPRhs bpwInstance S₁ ⬝ᵥ y₁ = 9 := by
    dsimp [y₁]; rw [branchOneRMPRhs_dotProduct, Fin.sum_univ_two]
    have hs : (∑ a : S₁, μ₁ a) = 4 := by
      simp only [μ₁, Finset.sum_const, Finset.card_univ, Fintype.card_coe, S₁,
        Finset.card_pair hne02_23, nsmul_eq_mul]
      norm_num
    rw [hs]; simp [ρ₁, θ₁]; norm_num
  have hv_opt1 : LinearProgramming.IsIneqPrimalOptimal (branchOneRMPMatrix bpwInstance S₁ tildeP)
      (branchOneRMPRhs bpwInstance S₁) (rmpCost bpwInstance tildeP) v :=
    LinearProgramming.isIneqPrimalOptimal_iff.mpr
      ⟨hv_b1, fun _ hv' ↦ (hprimal_val.trans hy₁_val.symm).trans_le
        (LinearProgramming.ineq_weak_duality hv' hy₁_feas)⟩
  -- Dual witness for z_{01} = 0: γ_0(01)=3, γ_0(02)=2, γ_0(23)=2, γ_1(13)=2, ρ_0=6, ρ_1=3, ν_{01}=2
  let γ₀ : Fin 2 → bpwInstance.Arc → ℝ := fun k a ↦ match k with
    | 0 => if a = bpwArc01 then 3 else if a = bpwArc02 ∨ a = bpwArc23 then 2 else 0
    | 1 => if a = bpwArc13 then 2 else 0
  let ρ₀ : Fin 2 → ℝ := fun k ↦ match k with | 0 => 6 | 1 => 3
  let θ₀ : bpwInstance.Arc → ℝ := fun _ ↦ 0
  let ν₀ : ({a₀} : Finset bpwInstance.Arc) → ℝ := fun _ ↦ 2
  have hrc₀_0B : 0 ≤ reducedCost bpwInstance γ₀ ρ₀ 0 bpwPath0B := by
    rw [reducedCost_def, hfc0B, hp0B_arr, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.sum_pair hne02_23]
    simp [γ₀, ρ₀, bpwArc01, bpwArc02, bpwArc23]; norm_num
  have hrc₀_1A : 0 ≤ reducedCost bpwInstance γ₀ ρ₀ 1 bpwPath1A := by
    rw [reducedCost_def, hfc1A, hp1A_arr]; simp [γ₀, ρ₀]; norm_num
  have hrc₀_del : ∀ k (p' : (bpwInstance.deleteArc a₀).FeasiblePath k),
      0 ≤ reducedCost (bpwInstance.deleteArc a₀)
        (restrictGammaDeleteArc bpwInstance a₀ γ₀) ρ₀ k p' := by
    intro k p'; rw [reducedCost_deleteArc_eq]
    have havoid := (deleteArcFeasiblePathEquiv bpwInstance a₀ k p').2
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases bpw_path0_cases (deleteArcFeasiblePathEquiv bpwInstance a₀ 0 p').1 with hA | hB
      · exfalso; apply havoid; rw [hA, hp0A_arr]; simp [a₀]
      · rw [hB]; exact hrc₀_0B
    · rw [bpw_path1_unique (deleteArcFeasiblePathEquiv bpwInstance a₀ 1 p').1]; exact hrc₀_1A
  let y₀ := Sum.elim (Sum.elim (fun ka : Fin 2 × bpwInstance.Arc ↦ γ₀ ka.1 ka.2)
    (Sum.elim ρ₀ θ₀)) ν₀
  have hy₀_feas : LinearProgramming.IsIneqDualFeasible
      (branchZeroRMPMatrix bpwInstance {a₀} tildeP) (rmpCost bpwInstance tildeP) y₀ := by
    refine (isIneqDualFeasible_branchZeroRMP_iff bpwInstance {a₀} γ₀ ρ₀ θ₀ ν₀).mpr
      ⟨?_, ?_, ?_, fun k ↦ by fin_cases k <;> norm_num [ρ₀],
        fun _ ↦ le_rfl, fun _ ↦ by norm_num [ν₀]⟩
    · intro a; rw [Fin.sum_univ_two]; simp only [θ₀, sub_zero]
      rcases bpw_arc_cases a with rfl | rfl | rfl | rfl | rfl
      · rw [dite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_singleton_self _))]
        simp [bpwInstance, γ₀, bpwArc01, bpwArc13]; norm_num
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim
          (hne01_13 (Finset.mem_singleton.mp h).symm)]
        simp [bpwInstance, γ₀, bpwArc13, bpwArc01, bpwArc02, bpwArc23]
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hne02_01 (Finset.mem_singleton.mp h))]
        simp [bpwInstance, γ₀, bpwArc02, bpwArc01, bpwArc13]
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (hne23_01 (Finset.mem_singleton.mp h))]
        simp [bpwInstance, γ₀, bpwArc23, bpwArc01, bpwArc13]
      · rw [dite_eq_right_iff.mpr fun h ↦ False.elim (by
          have := congrArg Sigma.fst (Finset.mem_singleton.mp h)
          simp [a₀, bpwArc12, bpwArc01] at this)]
        simp [bpwInstance, γ₀, bpwArc12, bpwArc01, bpwArc02, bpwArc23, bpwArc13]
    · intro k p hp
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [Finset.mem_singleton.mp hp]; exact hrc₀_0B
      · rw [bpw_path1_unique p]; exact hrc₀_1A
    · intro k a; fin_cases k <;> dsimp [γ₀] <;> split_ifs <;> norm_num
  have hy₀_val : branchZeroRMPRhs bpwInstance {a₀} ⬝ᵥ y₀ = 9 := by
    dsimp [y₀]; rw [branchZeroRMPRhs_dotProduct, Fin.sum_univ_two]; simp [ρ₀, θ₀]; norm_num
  have hv_opt0 : LinearProgramming.IsIneqPrimalOptimal
      (branchZeroRMPMatrix bpwInstance {a₀} tildeP)
      (branchZeroRMPRhs bpwInstance {a₀}) (rmpCost bpwInstance tildeP) v :=
    LinearProgramming.isIneqPrimalOptimal_iff.mpr
      ⟨hv_b0, fun _ hv' ↦ (hprimal_val.trans hy₀_val.symm).trans_le
        (LinearProgramming.ineq_weak_duality hv' hy₀_feas)⟩
  have hc0 : ∀ k, 0 ≤ bpwInstance.flowCost k := fun _ _ _ _ ↦ zero_le_one
  obtain ⟨x_norm1, hLP1, hfixS₁, hobj1, hmin1⟩ :=
    branchOneRMP_stopping_criterion_optimal bpwInstance hc0 S₁ hv_opt1 hy₁_feas
      (hprimal_val.trans (by rw [← hy₁_val, branchOneRMPRhs_dotProduct])) hrc₁
  obtain ⟨x_norm0, _, hfixA₀, hobj0, hmin0⟩ :=
    branchZeroRMP_single_deleteArc_stopping_criterion_optimal bpwInstance hc0 a₀ hv_opt0 hy₀_feas
      (hprimal_val.trans (by rw [← hy₀_val, branchZeroRMPRhs_dotProduct])) hrc₀_del
  have hz_bin : ∀ ⦃u w : Fin 4⦄ (e : bpwInstance.graph.AdjHom u w),
      rmpZ bpwInstance tildeP v e = 0 ∨ rmpZ bpwInstance tildeP v e = 1 := fun u w e ↦ by
    rw [rmpZ_apply]; dsimp [v]; split_ifs <;> [exact .inr rfl; exact .inl rfl]
  have hS₀_mem : ∀ a ∈ ({a₀} : Finset bpwInstance.Arc), rmpZ bpwInstance tildeP v a.2.2 = 0 :=
    fun a ha ↦ by rw [Finset.mem_singleton.mp ha]; exact hfixA₀
  obtain ⟨x_int, hILP, hobj_int, _⟩ :=
    branchNode_exists_optimal_isPathILPFeasible bpwInstance S₁ {a₀} hLP1 hfixS₁ hS₀_mem hz_bin
      fun z' x' hLP' h1' _ ↦ hmin1 z' x' hLP' h1'
  have hval9 : bpwInstance.pathObj (rmpZ bpwInstance tildeP v) x_int = 9 :=
    hobj_int.trans (hobj1.trans hprimal_val)
  refine ⟨bpwInstance, inferInstance, S₁, a₀, tildeP, v, ⟨bpwArc02, Finset.mem_insert_self _ _⟩,
    hdisj, hc0, hssub, hv_opt1, hv_opt0, rmpZ bpwInstance tildeP v, x_int, hILP, hfixS₁, hfixA₀,
    hval9, fun z' x' hLP' h1' ↦ ?_, fun z' x' hLP' h0' ↦ ?_⟩
  · have hle := hmin1 z' x' hLP' h1'; linarith [hobj1, hprimal_val]
  · have hle := hmin0 z' x' hLP' h0'; linarith [hobj0, hprimal_val]

end Witnesses

end Papers.arxiv_2107_01101
