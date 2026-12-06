module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.NonlinearProgramming.EpsilonFeasibility
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# Carriers, Equivalences, and Problem Structures for Piecewise Constant Mayer Control

Canonical mathematical carriers, coordinate equivalences, weighted Euclidean norms, plateaus,
generic singular nonlinear programs, two-phase numerical subproblems, continuous Bolza optimal
control problems, and discrete optimal control problems with fixed-endpoint block subproblems.

## Main declarations

- **Euclidean maps, norms, and plateaus**: `splitEuclideanCLE`, `splitEuclideanEquiv`,
  `finFunEuclideanCLE`, `weightedEuclidNorm`, `plateaus`.
- **Singular nonlinear programs**: `SingularNLP`, `SingularNLP.objEReal`, `SingularNLP.conFamily`,
  `SingularNLP.violation`, `SingularNLP.feasibleSetEps`, `SingularNLP.IsEpsF`,
  `SingularNLP.IsEpsFD`, `SingularNLP.IsEpsFWD`, `SingularNLP.IsEpsOpt`, `SingularNLP.IsF`,
  `SingularNLP.IsInfeasible`, `SingularNLP.IsFD`, `SingularNLP.IsFWD`, `SingularNLP.IsOpt`,
  `SingularNLP.HasMinInfeasibility`, `SingularNLP.partitionObj`, `SingularNLP.partitionCon`,
  `SingularNLP.subproblem`, `SingularNLP.subproblemVal`, `SingularNLP.reformFeasibleSet`,
  `SingularNLP.IsReformF`, `SingularNLP.IsReformFD`, `SingularNLP.IsReformFWD`,
  `SingularNLP.IsReformOpt`, `SingularNLP.phase1ViolationObj`, `SingularNLP.IsPhase1Opt`,
  `SingularNLP.phase2ConFamily`, `SingularNLP.phase2FeasibleSet`, `SingularNLP.phase2Subproblem`.
- **Continuous Bolza control**: `BolzaControlProblem`, `BolzaControlProblem.bolzaObj`,
  `BolzaControlProblem.IsAdmissible`, `BolzaControlProblem.IsOptimal`.
- **Discrete control & block subproblems**: `DiscreteControlProblem`,
  `DiscreteControlProblem.stateAt`, `DiscreteControlProblem.obj`,
  `DiscreteControlProblem.IsFeasible`, `DiscreteControlProblem.IsOptimal`,
  `DiscreteControlProblem.IsFD`, `DiscreteControlProblem.IsFWD`,
  `DiscreteControlProblem.uncontrolledTraj`, `blockStateAt`,
  `DiscreteControlProblem.subproblemObj`, `DiscreteControlProblem.IsSubproblemFeasible`,
  `DiscreteControlProblem.subproblemLowerBound`, `DiscreteControlProblem.IsSubproblemFD`,
  `DiscreteControlProblem.IsSubproblemFWD`, `DiscreteControlProblem.IsSubproblemOpt`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 1 (`Problem (P_Motiv)`, `Problem (P_Generic)`) & Section 4 notation:
  `plateaus`, `BolzaControlProblem`, `bolzaObj`, `IsAdmissible`, `IsOptimal`, `weightedEuclidNorm`.
- Section 2 (`(P)`, `(R)`, `(S(y))`, Def. 2.1–2.2, `(H_y)`, `(\tilde{S}_y)`):
  `splitEuclideanCLE`, `splitEuclideanEquiv`, `SingularNLP` and its API.
- Section 3 (`(P)` discrete control, `(S(i, x_i, j, x_j))`, `T_uncontrolled`):
  `finFunEuclideanCLE`,
  `DiscreteControlProblem` (taking `\ell_k : \mathbb{R}^n \times \mathbb{R}^m \to \mathbb{R}` as
  in Problem `(P)`, and `\Lambda` indexed over `1..r`), `stateAt`, `obj`, `IsFeasible`,
  `IsOptimal`, `IsFD`, `IsFWD`, `uncontrolledTraj`, `blockStateAt`, `subproblemObj`,
  `IsSubproblemFeasible`, `subproblemLowerBound`, `IsSubproblemFD`, `IsSubproblemFWD`,
  `IsSubproblemOpt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open MeasureTheory Set PaperLib
open scoped BigOperators ENNReal

/-! ### 1. Euclidean Splitting, Flattening, Weighted Norms, and Plateaus -/

section EuclideanEquivs

/-- Continuous linear equivalence splitting `EuclideanSpace ℝ (Fin (p + q))` into
`EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)`. -/
@[expose] noncomputable def splitEuclideanCLE (p q : ℕ) :
    EuclideanSpace ℝ (Fin (p + q)) ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) where
  toFun x := (WithLp.toLp 2 (fun i : Fin p ↦ x (Fin.castAdd q i)),
    WithLp.toLp 2 (fun j : Fin q ↦ x (Fin.natAdd p j)))
  invFun yz := WithLp.toLp 2 (fun k : Fin (p + q) ↦
    match finSumFinEquiv.symm k with | .inl i => yz.1 i | .inr j => yz.2 j)
  left_inv x := by
    ext k; obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective k
    cases s with
    | inl i => simp [finSumFinEquiv_apply_left]
    | inr j => simp [finSumFinEquiv_apply_right]
  right_inv _ := by ext i <;> simp
  map_add' _ _ := by ext i <;> rfl
  map_smul' _ _ := by ext i <;> rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (p + q) ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun k ↦ ?_)
    cases finSumFinEquiv.symm k with
    | inl i => exact (PiLp.continuous_apply 2 _ i).comp continuous_fst
    | inr j => exact (PiLp.continuous_apply 2 _ j).comp continuous_snd

@[simp, grind =] theorem splitEuclideanCLE_apply_fst (p q : ℕ) (x : EuclideanSpace ℝ (Fin (p + q)))
    (i : Fin p) : (splitEuclideanCLE p q x).1 i = x (Fin.castAdd q i) := rfl
@[simp, grind =] theorem splitEuclideanCLE_apply_snd (p q : ℕ) (x : EuclideanSpace ℝ (Fin (p + q)))
    (j : Fin q) : (splitEuclideanCLE p q x).2 j = x (Fin.natAdd p j) := rfl
@[simp, grind =] theorem splitEuclideanCLE_symm_apply_castAdd (p q : ℕ)
    (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) (i : Fin p) :
    (splitEuclideanCLE p q).symm (y, z) (Fin.castAdd q i) = y i := by
  change (match finSumFinEquiv.symm (Fin.castAdd q i) with
    | .inl i' => y i' | .inr j' => z j') = y i
  rw [finSumFinEquiv_symm_apply_castAdd]
@[simp, grind =] theorem splitEuclideanCLE_symm_apply_natAdd (p q : ℕ)
    (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) (j : Fin q) :
    (splitEuclideanCLE p q).symm (y, z) (Fin.natAdd p j) = z j := by
  change (match finSumFinEquiv.symm (Fin.natAdd p j) with
    | .inl i' => y i' | .inr j' => z j') = z j
  rw [finSumFinEquiv_symm_apply_natAdd]

/-- Underlying type equivalence induced by `splitEuclideanCLE`. -/
@[expose] noncomputable def splitEuclideanEquiv (p q : ℕ) :
    EuclideanSpace ℝ (Fin (p + q)) ≃ EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) :=
  (splitEuclideanCLE p q).toEquiv
theorem splitEuclideanEquiv_def (p q : ℕ) :
    splitEuclideanEquiv p q = (splitEuclideanCLE p q).toEquiv := rfl
@[simp, grind =] theorem splitEuclideanEquiv_apply (p q : ℕ) (x : EuclideanSpace ℝ (Fin (p + q))) :
    splitEuclideanEquiv p q x = splitEuclideanCLE p q x := rfl
@[simp, grind =] theorem splitEuclideanEquiv_symm_apply (p q : ℕ)
    (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    (splitEuclideanEquiv p q).symm yz = (splitEuclideanCLE p q).symm yz := rfl

/-- Continuous linear equivalence flattening `Fin k → EuclideanSpace ℝ (Fin n)` into
`EuclideanSpace ℝ (Fin (k * n))` via `finProdFinEquiv`. -/
@[expose] noncomputable def finFunEuclideanCLE (k n : ℕ) :
    (Fin k → EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k * n)) where
  toFun f := WithLp.toLp 2 (fun p : Fin (k * n) ↦ let ij := finProdFinEquiv.symm p; f ij.1 ij.2)
  invFun x i := WithLp.toLp 2 (fun j : Fin n ↦ x (finProdFinEquiv (i, j)))
  left_inv f := by
    funext i; ext j
    exact congrArg (fun p : Fin k × Fin n ↦ f p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv x := by ext p; exact congrArg x (finProdFinEquiv.apply_symm_apply p)
  map_add' _ _ := by ext p; rfl
  map_smul' _ _ := by ext p; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] theorem finFunEuclideanCLE_apply (k n : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin n))
    (p : Fin (k * n)) :
    finFunEuclideanCLE k n f p = f (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 := rfl
@[simp, grind =] theorem finFunEuclideanCLE_symm_apply (k n : ℕ)
    (x : EuclideanSpace ℝ (Fin (k * n))) (i : Fin k) (j : Fin n) :
    (finFunEuclideanCLE k n).symm x i j = x (finProdFinEquiv (i, j)) := rfl
/-- Evaluation of `finFunEuclideanCLE` at paired indices. -/
theorem finFunEuclideanCLE_apply_finProdFinEquiv (k n : ℕ)
    (f : Fin k → EuclideanSpace ℝ (Fin n)) (i : Fin k) (j : Fin n) :
    finFunEuclideanCLE k n f (finProdFinEquiv (i, j)) = f i j := by simp

end EuclideanEquivs

section WeightedNormAndPlateaus

/-- Weighted Euclidean norm `‖(α₁ X₁, ..., αₙ Xₙ)‖` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def weightedEuclidNorm {n : ℕ} (α X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖WithLp.toLp 2 (fun i ↦ α i * X i)‖
theorem weightedEuclidNorm_def {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm α = fun X ↦ ‖WithLp.toLp 2 (fun i ↦ α i * X i)‖ := rfl
@[simp, grind =] theorem weightedEuclidNorm_apply {n : ℕ} (α X : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm α X = ‖WithLp.toLp 2 (fun i ↦ α i * X i)‖ := rfl
/-- Nonnegativity of `weightedEuclidNorm`. -/
theorem weightedEuclidNorm_nonneg {n : ℕ} (α X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ weightedEuclidNorm α X := norm_nonneg _
/-- Squared weighted Euclidean norm formula `∑ i, (α i * X i) ^ 2`. -/
theorem weightedEuclidNorm_sq {n : ℕ} (α X : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm α X ^ 2 = ∑ i : Fin n, (α i * X i) ^ 2 := by
  rw [weightedEuclidNorm_apply, EuclideanSpace.real_norm_sq_eq]
/-- Evaluating `weightedEuclidNorm` at zero vector returns `0`. -/
theorem weightedEuclidNorm_zero_right {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm α 0 = 0 := by
  have h : WithLp.toLp 2 (fun i : Fin n ↦ α i * (0 : EuclideanSpace ℝ (Fin n)) i) = 0 := by
    ext i; simp
  rw [weightedEuclidNorm_apply, h, norm_zero]
/-- Positive homogeneity of `weightedEuclidNorm` under scalar multiplication.
-/
theorem weightedEuclidNorm_smul {n : ℕ} (α : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (X : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm α (c • X) = |c| * weightedEuclidNorm α X := by
  have h : WithLp.toLp 2 (fun i ↦ α i * (c • X) i) = c • WithLp.toLp 2 (fun i ↦ α i * X i) := by
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  rw [weightedEuclidNorm_apply, h, norm_smul, Real.norm_eq_abs, weightedEuclidNorm_apply]
/-- When all weights equal `1`, `weightedEuclidNorm` reduces to `‖X‖`. -/
theorem weightedEuclidNorm_ones {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    weightedEuclidNorm (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) X = ‖X‖ := by
  have h : WithLp.toLp 2 (fun i : Fin n ↦ (WithLp.toLp 2 fun _ : Fin n ↦ (1 : ℝ)) i * X i) = X := by
    ext i; simp
  rw [weightedEuclidNorm_apply, h]

/-- Plateau (level set) `{z | M z = v}` of a map `M : α → β` at value `v : β`. -/
@[expose] def plateaus {α β : Type*} (M : α → β) (v : β) : Set α := {z | M z = v}
theorem plateaus_def {α β : Type*} (M : α → β) (v : β) : plateaus M v = {z | M z = v} := rfl
@[simp, grind =] theorem mem_plateaus_iff {α β : Type*} (M : α → β) (v : β) {z : α} :
    z ∈ plateaus M v ↔ M z = v := Iff.rfl

end WeightedNormAndPlateaus

/-! ### 2. Generic Singular Nonlinear Programs and Variable-Partition Reformulation -/

/-- Finite-dimensional inequality-constrained nonlinear optimization problem minimizing
`obj : ℝⁿ → ℝ` subject to `con x ≤ 0` (`con : ℝⁿ → ℝᵈ`). -/
@[ext]
structure SingularNLP (n d : ℕ) where
  /-- Objective function `φ : ℝⁿ → ℝ`. -/
  obj : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Inequality constraint map `c : ℝⁿ → ℝᵈ` representing `c(x) ≤ 0`. -/
  con : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)

namespace SingularNLP

section Basic

variable {n d : ℕ} (P : SingularNLP n d)

/-- Extended-real valued objective `x ↦ (P.obj x : EReal)`. -/
@[expose] def objEReal (x : EuclideanSpace ℝ (Fin n)) : EReal := (P.obj x : EReal)
theorem objEReal_def : P.objEReal = fun x ↦ (P.obj x : EReal) := rfl
@[simp, grind =] theorem objEReal_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.objEReal x = (P.obj x : EReal) := rfl

/-- Indexed family of scalar inequality constraint functions `k ↦ fun x ↦ P.con x k`. -/
@[expose] def conFamily : Fin d → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦ P.con x k
theorem conFamily_def : P.conFamily = fun k x ↦ P.con x k := rfl
@[simp, grind =] theorem conFamily_apply (k : Fin d) (x : EuclideanSpace ℝ (Fin n)) :
    P.conFamily k x = P.con x k := rfl

/-- Squared `ℓ₂` constraint violation `∑ k, max (P.con x k) 0 ^ 2`. -/
@[expose] def violation (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Optimization.l2SqViolation P.conFamily x
theorem violation_def : P.violation = Optimization.l2SqViolation P.conFamily := rfl
@[simp, grind =] theorem violation_apply (x : EuclideanSpace ℝ (Fin n)) :
    P.violation x = Optimization.l2SqViolation P.conFamily x := rfl
theorem violation_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ P.violation x :=
  Optimization.l2SqViolation_nonneg P.conFamily x
theorem violation_eq_zero_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.violation x = 0 ↔ ∀ k : Fin d, P.con x k ≤ 0 := by
  rw [violation_apply, Optimization.l2SqViolation_eq_zero_iff]; rfl

/-- The `ε`-feasible set `{x | ENNReal.ofReal (P.violation x) ≤ ε}` for `ε : ℝ≥0∞`. -/
@[expose] def feasibleSetEps (ε : ℝ≥0∞) : Set (EuclideanSpace ℝ (Fin n)) :=
  Optimization.epsilonFeasibleSet P.conFamily ε
theorem feasibleSetEps_def (ε : ℝ≥0∞) :
    P.feasibleSetEps ε = Optimization.epsilonFeasibleSet P.conFamily ε := rfl
@[simp, grind =] theorem mem_feasibleSetEps_iff (ε : ℝ≥0∞) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSetEps ε ↔ ENNReal.ofReal (P.violation x) ≤ ε :=
  Optimization.mem_epsilonFeasibleSet_iff P.conFamily ε
theorem mem_feasibleSetEps_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSetEps 0 ↔ ∀ k : Fin d, P.con x k ≤ 0 :=
  Optimization.mem_epsilonFeasibleSet_zero_iff P.conFamily
theorem feasibleSetEps_zero : P.feasibleSetEps 0 = {x | ∀ k : Fin d, P.con x k ≤ 0} :=
  Optimization.epsilonFeasibleSet_zero P.conFamily
theorem feasibleSetEps_top : P.feasibleSetEps ⊤ = Set.univ :=
  Optimization.epsilonFeasibleSet_top P.conFamily

/-- `ε`-feasibility (`ε`-F): `P.feasibleSetEps ε` is nonempty. -/
@[expose] def IsEpsF (ε : ℝ≥0∞) : Prop := Optimization.IsEpsilonFeasible P.conFamily ε
theorem isEpsF_def (ε : ℝ≥0∞) : P.IsEpsF ε = Optimization.IsEpsilonFeasible P.conFamily ε := rfl
@[simp, grind =] theorem isEpsF_iff (ε : ℝ≥0∞) :
    P.IsEpsF ε ↔ Optimization.IsEpsilonFeasible P.conFamily ε := Iff.rfl

/-- `ε`-feasible-definedness (`ε`-FD) of `P`. -/
@[expose] def IsEpsFD (ε : ℝ≥0∞) : Prop :=
  Optimization.IsEpsilonFeasibleDefined P.objEReal P.conFamily ε
theorem isEpsFD_def (ε : ℝ≥0∞) :
    P.IsEpsFD ε = Optimization.IsEpsilonFeasibleDefined P.objEReal P.conFamily ε := rfl
@[simp, grind =] theorem isEpsFD_iff (ε : ℝ≥0∞) :
    P.IsEpsFD ε ↔ Optimization.IsEpsilonFeasibleDefined P.objEReal P.conFamily ε := Iff.rfl
theorem isEpsFD_iff_bddBelow (ε : ℝ≥0∞) :
    P.IsEpsFD ε ↔ P.IsEpsF ε ∧ BddBelow (P.obj '' P.feasibleSetEps ε) := by
  rw [isEpsFD_iff, objEReal_def, Optimization.isEpsilonFeasibleDefined_coe_iff]; rfl

/-- `ε`-feasible-well-definedness (`ε`-FWD) of `P`. -/
@[expose] def IsEpsFWD (ε : ℝ≥0∞) : Prop :=
  Optimization.IsEpsilonFeasibleWellDefined P.objEReal P.conFamily ε
theorem isEpsFWD_def (ε : ℝ≥0∞) :
    P.IsEpsFWD ε = Optimization.IsEpsilonFeasibleWellDefined P.objEReal P.conFamily ε := rfl
@[simp, grind =] theorem isEpsFWD_iff (ε : ℝ≥0∞) :
    P.IsEpsFWD ε ↔ Optimization.IsEpsilonFeasibleWellDefined P.objEReal P.conFamily ε := Iff.rfl
theorem IsEpsFWD.isEpsFD {ε : ℝ≥0∞} (h : P.IsEpsFWD ε) : P.IsEpsFD ε :=
  Optimization.IsEpsilonFeasibleWellDefined.isEpsilonFeasibleDefined h

/-- `ε`-optimality of `x` for `P`. -/
@[expose] def IsEpsOpt (ε : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.IsEpsilonOptimalSol P.objEReal P.conFamily ε x
theorem isEpsOpt_def (ε : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsEpsOpt ε x = Optimization.IsEpsilonOptimalSol P.objEReal P.conFamily ε x := rfl
@[simp, grind =] theorem isEpsOpt_iff (ε : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsEpsOpt ε x ↔ Optimization.IsEpsilonOptimalSol P.objEReal P.conFamily ε x := Iff.rfl
theorem isEpsOpt_iff_mem_and_le (ε : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsEpsOpt ε x ↔ x ∈ P.feasibleSetEps ε ∧ ∀ y ∈ P.feasibleSetEps ε, P.obj x ≤ P.obj y := by
  rw [isEpsOpt_iff, objEReal_def, Optimization.isEpsilonOptimalSol_coe_iff]; rfl
theorem isEpsOpt_iff_isMinOn (ε : ℝ≥0∞) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsEpsOpt ε x ↔ x ∈ P.feasibleSetEps ε ∧ IsMinOn P.obj (P.feasibleSetEps ε) x := by
  rw [isEpsOpt_iff, objEReal_def, Optimization.isEpsilonOptimalSol_coe_iff_isMinOn]; rfl
theorem isEpsFWD_iff_exists_isEpsOpt (ε : ℝ≥0∞) : P.IsEpsFWD ε ↔ ∃ x, P.IsEpsOpt ε x :=
  Optimization.isEpsilonFeasibleWellDefined_iff_exists_isEpsilonOptimalSol _ _ _
theorem IsEpsOpt.mem {ε : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin n)} (h : P.IsEpsOpt ε x) :
    x ∈ P.feasibleSetEps ε := (P.isEpsOpt_iff_mem_and_le ε x).mp h |>.1
theorem IsEpsOpt.le_of_mem {ε : ℝ≥0∞} {x y : EuclideanSpace ℝ (Fin n)} (h : P.IsEpsOpt ε x)
    (hy : y ∈ P.feasibleSetEps ε) : P.obj x ≤ P.obj y :=
  (P.isEpsOpt_iff_mem_and_le ε x).mp h |>.2 y hy
theorem IsEpsOpt.isEpsFWD {ε : ℝ≥0∞} {x : EuclideanSpace ℝ (Fin n)} (h : P.IsEpsOpt ε x) :
    P.IsEpsFWD ε := (P.isEpsFWD_iff_exists_isEpsOpt ε).mpr ⟨x, h⟩

/-- Exact feasibility (F) of `P`: `P.IsEpsF 0`. -/
@[expose] def IsF : Prop := Optimization.IsFeasible P.conFamily
theorem isF_def : P.IsF = Optimization.IsFeasible P.conFamily := rfl
@[simp, grind =] theorem isF_iff : P.IsF ↔ Optimization.IsFeasible P.conFamily := Iff.rfl
theorem isF_iff_exists : P.IsF ↔ ∃ x : EuclideanSpace ℝ (Fin n), ∀ k : Fin d, P.con x k ≤ 0 :=
  Optimization.isFeasible_iff_exists P.conFamily

/-- Exact infeasibility of `P`: `¬ P.IsF`. -/
@[expose] def IsInfeasible : Prop := Optimization.IsInfeasible P.conFamily
theorem isInfeasible_def : P.IsInfeasible = Optimization.IsInfeasible P.conFamily := rfl
@[simp, grind =] theorem isInfeasible_iff :
    P.IsInfeasible ↔ Optimization.IsInfeasible P.conFamily := Iff.rfl
theorem isInfeasible_iff_not_isF : P.IsInfeasible ↔ ¬ P.IsF := by
  rw [isInfeasible_iff, isF_iff, Optimization.isFeasible_iff_not_isInfeasible, not_not]

/-- Exact feasible-definedness (FD) of `P`. -/
@[expose] def IsFD : Prop := Optimization.IsFeasibleDefined P.objEReal P.conFamily
theorem isFD_def : P.IsFD = Optimization.IsFeasibleDefined P.objEReal P.conFamily := rfl
@[simp, grind =] theorem isFD_iff :
    P.IsFD ↔ Optimization.IsFeasibleDefined P.objEReal P.conFamily := Iff.rfl
theorem isFD_iff_bddBelow : P.IsFD ↔ P.IsF ∧ BddBelow (P.obj '' P.feasibleSetEps 0) := by
  rw [isFD_iff, objEReal_def, Optimization.isFeasibleDefined_coe_iff]; rfl

/-- Exact feasible-well-definedness (FWD) of `P`. -/
@[expose] def IsFWD : Prop := Optimization.IsFeasibleWellDefined P.objEReal P.conFamily
theorem isFWD_def : P.IsFWD = Optimization.IsFeasibleWellDefined P.objEReal P.conFamily := rfl
@[simp, grind =] theorem isFWD_iff :
    P.IsFWD ↔ Optimization.IsFeasibleWellDefined P.objEReal P.conFamily := Iff.rfl
theorem IsFWD.isFD (h : P.IsFWD) : P.IsFD :=
  Optimization.IsEpsilonFeasibleWellDefined.isEpsilonFeasibleDefined h

/-- Exact optimality of `x` for `P`. -/
@[expose] def IsOpt (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  Optimization.IsOptimalSol P.objEReal P.conFamily x
theorem isOpt_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsOpt x = Optimization.IsOptimalSol P.objEReal P.conFamily x := rfl
@[simp, grind =] theorem isOpt_iff (x : EuclideanSpace ℝ (Fin n)) :
    P.IsOpt x ↔ Optimization.IsOptimalSol P.objEReal P.conFamily x := Iff.rfl
theorem isFWD_iff_exists_isOpt : P.IsFWD ↔ ∃ x, P.IsOpt x :=
  Optimization.isFeasibleWellDefined_iff_exists_isOptimalSol _ _
/-- Componentwise constraint characterization of `SingularNLP.IsOpt`. -/
theorem isOpt_iff_forall (x : EuclideanSpace ℝ (Fin n)) :
    P.IsOpt x ↔ (∀ k : Fin d, P.con x k ≤ 0) ∧
      ∀ y : EuclideanSpace ℝ (Fin n), (∀ k : Fin d, P.con y k ≤ 0) → P.obj x ≤ P.obj y := by
  rw [isOpt_iff, objEReal_def, Optimization.isOptimalSol_coe_iff]
  simp only [Optimization.mem_epsilonFeasibleSet_zero_iff, conFamily_apply]
theorem isOpt_iff_isMinOn (x : EuclideanSpace ℝ (Fin n)) :
    P.IsOpt x ↔ x ∈ P.feasibleSetEps 0 ∧ IsMinOn P.obj (P.feasibleSetEps 0) x := by
  rw [isOpt_iff, objEReal_def, Optimization.isOptimalSol_coe_iff_isMinOn]; rfl
theorem IsOpt.mem {x : EuclideanSpace ℝ (Fin n)} (h : P.IsOpt x) : x ∈ P.feasibleSetEps 0 :=
  ((P.isOpt_iff_isMinOn x).mp h).1
theorem IsOpt.con_le {x : EuclideanSpace ℝ (Fin n)} (h : P.IsOpt x) (k : Fin d) :
    P.con x k ≤ 0 := ((P.isOpt_iff_forall x).mp h).1 k
theorem IsOpt.le_of_mem {x y : EuclideanSpace ℝ (Fin n)} (h : P.IsOpt x)
    (hy : y ∈ P.feasibleSetEps 0) : P.obj x ≤ P.obj y := ((P.isOpt_iff_isMinOn x).mp h).2 hy
theorem IsOpt.le_of_con_le {x y : EuclideanSpace ℝ (Fin n)} (h : P.IsOpt x)
    (hy : ∀ k : Fin d, P.con y k ≤ 0) : P.obj x ≤ P.obj y := ((P.isOpt_iff_forall x).mp h).2 y hy
theorem IsOpt.isFWD {x : EuclideanSpace ℝ (Fin n)} (h : P.IsOpt x) : P.IsFWD :=
  P.isFWD_iff_exists_isOpt.mpr ⟨x, h⟩

/-- Minimal infeasibility predicate `μ : ℝ≥0∞` for `P`. -/
@[expose] def HasMinInfeasibility (μ : ℝ≥0∞) : Prop :=
  Optimization.HasMinimalInfeasibility P.conFamily μ
theorem hasMinInfeasibility_def (μ : ℝ≥0∞) :
    P.HasMinInfeasibility μ = Optimization.HasMinimalInfeasibility P.conFamily μ := rfl
@[simp, grind =] theorem hasMinInfeasibility_iff (μ : ℝ≥0∞) :
    P.HasMinInfeasibility μ ↔ Optimization.HasMinimalInfeasibility P.conFamily μ := Iff.rfl
/-- Minimal infeasibility holds at `μ` iff `P.violation` attains a global minimum on `Set.univ`
whose `ENNReal.ofReal` image equals `μ`. -/
theorem hasMinInfeasibility_iff_isMinOn_violation (μ : ℝ≥0∞) :
    P.HasMinInfeasibility μ ↔ ∃ x : EuclideanSpace ℝ (Fin n),
      IsMinOn P.violation Set.univ x ∧ μ = ENNReal.ofReal (P.violation x) := by
  rw [hasMinInfeasibility_iff, Optimization.hasMinimalInfeasibility_iff_isMinOn_l2SqViolation]; rfl

end Basic

section Partition

variable {p q d : ℕ} (P : SingularNLP (p + q) d)

/-- Objective of `P : SingularNLP (p + q) d` on partitioned coordinates `(y, z)`. -/
@[expose] noncomputable def partitionObj
    (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) : ℝ :=
  P.obj ((splitEuclideanCLE p q).symm yz)
theorem partitionObj_def : P.partitionObj = fun yz ↦ P.obj ((splitEuclideanCLE p q).symm yz) := rfl
@[simp, grind =] theorem partitionObj_apply
    (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    P.partitionObj yz = P.obj ((splitEuclideanCLE p q).symm yz) := rfl

/-- Constraint family of `P : SingularNLP (p + q) d` on partitioned coordinates `(y, z)`. -/
@[expose] noncomputable def partitionCon :
    Fin d → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) → ℝ :=
  fun k yz ↦ P.conFamily k ((splitEuclideanCLE p q).symm yz)
theorem partitionCon_def :
    P.partitionCon = fun k yz ↦ P.conFamily k ((splitEuclideanCLE p q).symm yz) := rfl
@[simp, grind =] theorem partitionCon_apply (k : Fin d)
    (yz : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    P.partitionCon k yz = P.conFamily k ((splitEuclideanCLE p q).symm yz) := rfl

/-- Parametric subproblem `(S(y))` fixing the singular block `y : EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def subproblem (y : EuclideanSpace ℝ (Fin p)) : SingularNLP q d where
  obj z := P.obj ((splitEuclideanCLE p q).symm (y, z))
  con z := P.con ((splitEuclideanCLE p q).symm (y, z))
@[simp, grind =] theorem subproblem_obj (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : (P.subproblem y).obj z = P.partitionObj (y, z) := rfl
@[simp, grind =] theorem subproblem_con (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    (P.subproblem y).con z = P.con ((splitEuclideanCLE p q).symm (y, z)) := rfl
theorem subproblem_conFamily (y : EuclideanSpace ℝ (Fin p)) :
    (P.subproblem y).conFamily = Optimization.partitionSubConstraint P.partitionCon y := rfl
theorem subproblem_objEReal (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    (P.subproblem y).objEReal z = (P.partitionObj (y, z) : EReal) := rfl
theorem subproblem_violation (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    (P.subproblem y).violation z = P.violation ((splitEuclideanCLE p q).symm (y, z)) := rfl
theorem mem_subproblem_feasibleSetEps_iff (y : EuclideanSpace ℝ (Fin p)) (ε : ℝ≥0∞)
    (z : EuclideanSpace ℝ (Fin q)) : z ∈ (P.subproblem y).feasibleSetEps ε ↔
      (splitEuclideanCLE p q).symm (y, z) ∈ P.feasibleSetEps ε := Iff.rfl

/-- Extended-real value function `y ↦ inf {P.partitionObj (y, z) | z feasible for S(y)}`. -/
@[expose] noncomputable def subproblemVal (y : EuclideanSpace ℝ (Fin p)) : EReal :=
  Optimization.partitionSubValue (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon y
theorem subproblemVal_def (y : EuclideanSpace ℝ (Fin p)) : P.subproblemVal y =
    Optimization.partitionSubValue (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon y := rfl
theorem subproblemVal_eq_sInf (y : EuclideanSpace ℝ (Fin p)) :
    P.subproblemVal y = sInf ((P.subproblem y).objEReal '' (P.subproblem y).feasibleSetEps 0) := by
  rw [subproblemVal_def, Optimization.partitionSubValue_def]; rfl
theorem subproblemVal_le_of_mem {y : EuclideanSpace ℝ (Fin p)} {z : EuclideanSpace ℝ (Fin q)}
    (hz : z ∈ (P.subproblem y).feasibleSetEps 0) :
    P.subproblemVal y ≤ (P.subproblem y).objEReal z := Optimization.partitionSubValue_le_of_mem hz
theorem le_subproblemVal_iff {y : EuclideanSpace ℝ (Fin p)} {v : EReal} : v ≤ P.subproblemVal y ↔
    ∀ z ∈ (P.subproblem y).feasibleSetEps 0, v ≤ (P.subproblem y).objEReal z :=
  Optimization.le_partitionSubValue_iff

/-- Outer feasible set `{y | (P.subproblem y).IsF}` of the reformulated problem `(R)`. -/
@[expose] noncomputable def reformFeasibleSet : Set (EuclideanSpace ℝ (Fin p)) :=
  Optimization.partitionFeasibleSet P.partitionCon
theorem reformFeasibleSet_def :
    P.reformFeasibleSet = Optimization.partitionFeasibleSet P.partitionCon := rfl
@[simp, grind =] theorem mem_reformFeasibleSet_iff {y : EuclideanSpace ℝ (Fin p)} :
    y ∈ P.reformFeasibleSet ↔ (P.subproblem y).IsF := Iff.rfl
theorem subproblemVal_eq_top_of_not_mem {y : EuclideanSpace ℝ (Fin p)}
    (hy : y ∉ P.reformFeasibleSet) : P.subproblemVal y = ⊤ :=
  Optimization.partitionSubValue_eq_top_of_not_mem _ hy

/-- Feasibility (F) of the variable-partition reformulation `(R)`. -/
@[expose] noncomputable def IsReformF : Prop :=
  Optimization.IsPartitionReformFeasible P.partitionCon
theorem isReformF_def : P.IsReformF = Optimization.IsPartitionReformFeasible P.partitionCon := rfl
@[simp, grind =] theorem isReformF_iff :
    P.IsReformF ↔ Optimization.IsPartitionReformFeasible P.partitionCon := Iff.rfl
theorem isReformF_iff_exists_subproblem_isF :
    P.IsReformF ↔ ∃ y : EuclideanSpace ℝ (Fin p), (P.subproblem y).IsF := Iff.rfl

/-- Feasible-definedness (FD) of the variable-partition reformulation `(R)`. -/
@[expose] noncomputable def IsReformFD : Prop :=
  Optimization.IsPartitionReformFeasibleDefined
    (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon
theorem isReformFD_def : P.IsReformFD = Optimization.IsPartitionReformFeasibleDefined
    (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon := rfl
@[simp, grind =] theorem isReformFD_iff : P.IsReformFD ↔
    Optimization.IsPartitionReformFeasibleDefined
      (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon := Iff.rfl

/-- Feasible-well-definedness (FWD) of the variable-partition reformulation `(R)`. -/
@[expose] noncomputable def IsReformFWD : Prop := Optimization.IsPartitionReformFeasibleWellDefined
  (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon
theorem isReformFWD_def : P.IsReformFWD = Optimization.IsPartitionReformFeasibleWellDefined
    (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon := rfl
@[simp, grind =] theorem isReformFWD_iff : P.IsReformFWD ↔
    Optimization.IsPartitionReformFeasibleWellDefined
      (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon := Iff.rfl

/-- Optimality of `y` for the variable-partition reformulation `(R)`. -/
@[expose] noncomputable def IsReformOpt (y : EuclideanSpace ℝ (Fin p)) : Prop :=
  Optimization.IsPartitionReformOptimalSol (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon y
theorem isReformOpt_def (y : EuclideanSpace ℝ (Fin p)) :
    P.IsReformOpt y = Optimization.IsPartitionReformOptimalSol
      (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon y := rfl
@[simp, grind =] theorem isReformOpt_iff (y : EuclideanSpace ℝ (Fin p)) :
    P.IsReformOpt y ↔ Optimization.IsPartitionReformOptimalSol
      (fun yz ↦ (P.partitionObj yz : EReal)) P.partitionCon y := Iff.rfl
theorem isReformFWD_iff_exists_isReformOpt : P.IsReformFWD ↔ ∃ y, P.IsReformOpt y :=
  Optimization.isPartitionReformFeasibleWellDefined_iff_exists_isPartitionReformOptimalSol _ _
theorem isReformOpt_iff_mem_and_le (y : EuclideanSpace ℝ (Fin p)) :
    P.IsReformOpt y ↔ y ∈ P.reformFeasibleSet ∧ ⊥ < P.subproblemVal y ∧
      ∀ y' ∈ P.reformFeasibleSet, P.subproblemVal y ≤ P.subproblemVal y' :=
  Optimization.isPartitionReformOptimalSol_iff _ _ _

/-! #### Two-Phase Numerical Subproblems `(H_y)` and `(S~_y)` -/

/-- Phase-1 constraint-violation objective `z ↦ (P.subproblem y).violation z` for `(H_y)`. -/
@[expose] noncomputable def phase1ViolationObj (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : ℝ := (P.subproblem y).violation z
theorem phase1ViolationObj_def (y : EuclideanSpace ℝ (Fin p)) :
    P.phase1ViolationObj y = (P.subproblem y).violation := rfl
@[simp, grind =] theorem phase1ViolationObj_apply (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : P.phase1ViolationObj y z = (P.subproblem y).violation z := rfl

/-- Global optimality predicate `IsMinOn (P.phase1ViolationObj y) Set.univ z` for `(H_y)`. -/
@[expose] noncomputable def IsPhase1Opt (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) : Prop := IsMinOn (P.phase1ViolationObj y) Set.univ z
theorem isPhase1Opt_def (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    P.IsPhase1Opt y z = IsMinOn (P.phase1ViolationObj y) Set.univ z := rfl
@[simp, grind =] theorem isPhase1Opt_iff (y : EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin q)) :
    P.IsPhase1Opt y z ↔ IsMinOn (P.phase1ViolationObj y) Set.univ z := Iff.rfl
theorem isPhase1Opt_iff_forall (y : EuclideanSpace ℝ (Fin p)) (z : EuclideanSpace ℝ (Fin q)) :
    P.IsPhase1Opt y z ↔ ∀ z' : EuclideanSpace ℝ (Fin q),
      (P.subproblem y).violation z ≤ (P.subproblem y).violation z' := isMinOn_univ_iff

/-- Phase-2 scalar constraint family `z ↦ (P.subproblem y).violation z - μtilde` for `(S~_y)`. -/
@[expose] noncomputable def phase2ConFamily (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    Fin 1 → EuclideanSpace ℝ (Fin q) → ℝ := fun _ z ↦ (P.subproblem y).violation z - μtilde
theorem phase2ConFamily_def (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    P.phase2ConFamily y μtilde = fun _ z ↦ (P.subproblem y).violation z - μtilde := rfl
@[simp, grind =] theorem phase2ConFamily_apply (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ)
    (k : Fin 1) (z : EuclideanSpace ℝ (Fin q)) :
    P.phase2ConFamily y μtilde k z = (P.subproblem y).violation z - μtilde := rfl

/-- Phase-2 feasible set `{z | (P.subproblem y).violation z ≤ μtilde}` of `(S~_y)`. -/
@[expose] noncomputable def phase2FeasibleSet (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  Optimization.epsilonFeasibleSet (P.phase2ConFamily y μtilde) 0
theorem phase2FeasibleSet_def (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    P.phase2FeasibleSet y μtilde = Optimization.epsilonFeasibleSet (P.phase2ConFamily y μtilde) 0 :=
  rfl
@[simp, grind =] theorem mem_phase2FeasibleSet_iff (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ)
    {z : EuclideanSpace ℝ (Fin q)} :
    z ∈ P.phase2FeasibleSet y μtilde ↔ (P.subproblem y).violation z ≤ μtilde := by
  rw [phase2FeasibleSet_def, Optimization.mem_epsilonFeasibleSet_zero_iff]; simp
/-- For `0 ≤ μtilde`, `P.phase2FeasibleSet y μtilde` equals the `ENNReal.ofReal μtilde`-feasible
set of `P.subproblem y`. -/
theorem phase2FeasibleSet_eq_epsilonFeasibleSet (y : EuclideanSpace ℝ (Fin p)) {μtilde : ℝ}
    (hμ : 0 ≤ μtilde) :
    P.phase2FeasibleSet y μtilde = (P.subproblem y).feasibleSetEps (ENNReal.ofReal μtilde) := by
  ext z; rw [mem_phase2FeasibleSet_iff, feasibleSetEps_def,
    Optimization.mem_epsilonFeasibleSet_ofReal_iff _ hμ]; rfl

/-- Phase-2 numerical subproblem `(S~_y)` minimizing `(P.subproblem y).obj z` subject to
`(P.subproblem y).violation z - μtilde ≤ 0`. -/
@[expose] noncomputable def phase2Subproblem (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    SingularNLP q 1 where
  obj z := (P.subproblem y).obj z
  con z := WithLp.toLp 2 (fun _ : Fin 1 ↦ (P.subproblem y).violation z - μtilde)
@[simp, grind =] theorem phase2Subproblem_obj (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ)
    (z : EuclideanSpace ℝ (Fin q)) :
    (P.phase2Subproblem y μtilde).obj z = (P.subproblem y).obj z := rfl
@[simp, grind =] theorem phase2Subproblem_con (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ)
    (z : EuclideanSpace ℝ (Fin q)) (k : Fin 1) :
    (P.phase2Subproblem y μtilde).con z k = (P.subproblem y).violation z - μtilde := rfl
theorem phase2Subproblem_conFamily (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    (P.phase2Subproblem y μtilde).conFamily = P.phase2ConFamily y μtilde := rfl
theorem phase2Subproblem_feasibleSetEps_zero (y : EuclideanSpace ℝ (Fin p)) (μtilde : ℝ) :
    (P.phase2Subproblem y μtilde).feasibleSetEps 0 = P.phase2FeasibleSet y μtilde := rfl

end Partition

end SingularNLP

/-! ### 3. Continuous Bolza Optimal Control Problem -/

/-- Generic continuous-time Bolza optimal control problem on `[0, T]` with Mayer cost on finite
time set `Ω : Finset ℝ`, Lagrange cost, ODE dynamics, path constraints, and terminal constraints. -/
@[ext]
structure BolzaControlProblem (n m : ℕ) (Ω : Finset ℝ) (dc dT : ℕ) where
  /-- Terminal time horizon `T`. -/
  horizon : ℝ
  /-- Fixed initial state `x₀ ∈ ℝⁿ`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Mayer cost `g({x(t)}_{t ∈ Ω})` depending on the state at times in `Ω`. -/
  mayer : (↥(Ω : Set ℝ) → EuclideanSpace ℝ (Fin n)) → ℝ
  /-- Running Lagrange cost `ℓ(t, x, u)`. -/
  lagrange : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Controlled vector field `f(t, x, u)`. -/
  dynamics : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Mixed path inequality constraint map `c(t, x, u) ≤ 0`. -/
  pathCon : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin dc)
  /-- Terminal inequality constraint map `c_T(x(T)) ≤ 0`. -/
  termCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dT)

namespace BolzaControlProblem

variable {n m : ℕ} {Ω : Finset ℝ} {dc dT : ℕ} (P : BolzaControlProblem n m Ω dc dT)

/-- Bolza objective `P.mayer (fun t ↦ x t.1) + ∫ t in 0..P.horizon, P.lagrange t (x t) (u t)`. -/
@[expose] noncomputable def bolzaObj (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.mayer (fun t ↦ x t.1) + ∫ t in (0 : ℝ)..P.horizon, P.lagrange t (x t) (u t)
theorem bolzaObj_def : P.bolzaObj = fun x u ↦
    P.mayer (fun t ↦ x t.1) + ∫ t in (0 : ℝ)..P.horizon, P.lagrange t (x t) (u t) := rfl
@[simp, grind =] theorem bolzaObj_apply (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : P.bolzaObj x u =
    P.mayer (fun t ↦ x t.1) + ∫ t in (0 : ℝ)..P.horizon, P.lagrange t (x t) (u t) := rfl

/-- Admissibility of `(x, u)` for `P`: `x ∈ AC([0, T], ℝⁿ)`, `u ∈ L^∞([0, T], ℝᵐ)`,
`ẋ = P.dynamics` a.e., `x 0 = P.x₀`, `P.pathCon ≤ 0` a.e., and `P.termCon (x P.horizon) ≤ 0`. -/
@[expose] def IsAdmissible (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 P.horizon ∧
    MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 P.horizon)) ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
      HasDerivAt x (P.dynamics t (x t) (u t)) t) ∧ x 0 = P.x₀ ∧
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
      ∀ i : Fin dc, P.pathCon t (x t) (u t) i ≤ 0) ∧
    (∀ j : Fin dT, P.termCon (x P.horizon) j ≤ 0)
theorem isAdmissible_def (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsAdmissible x u = (AbsolutelyContinuousOnInterval x 0 P.horizon ∧
      MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 P.horizon)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
        HasDerivAt x (P.dynamics t (x t) (u t)) t) ∧ x 0 = P.x₀ ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
        ∀ i : Fin dc, P.pathCon t (x t) (u t) i ≤ 0) ∧
      (∀ j : Fin dT, P.termCon (x P.horizon) j ≤ 0)) := rfl
@[grind =] theorem isAdmissible_iff (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsAdmissible x u ↔ AbsolutelyContinuousOnInterval x 0 P.horizon ∧
      MeasureTheory.MemLp u ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 P.horizon)) ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
        HasDerivAt x (P.dynamics t (x t) (u t)) t) ∧ x 0 = P.x₀ ∧
      (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 P.horizon),
        ∀ i : Fin dc, P.pathCon t (x t) (u t) i ≤ 0) ∧
      (∀ j : Fin dT, P.termCon (x P.horizon) j ≤ 0) := Iff.rfl

/-- Global optimality of `(x, u)` for `P` among admissible pairs with interval-integrable running
Lagrange cost. -/
@[expose] def IsOptimal (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsAdmissible x u ∧
    IntervalIntegrable (fun t ↦ P.lagrange t (x t) (u t)) volume 0 P.horizon ∧
    ∀ x' u', P.IsAdmissible x' u' →
      IntervalIntegrable (fun t ↦ P.lagrange t (x' t) (u' t)) volume 0 P.horizon →
      P.bolzaObj x u ≤ P.bolzaObj x' u'
theorem isOptimal_def (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimal x u = (P.IsAdmissible x u ∧
      IntervalIntegrable (fun t ↦ P.lagrange t (x t) (u t)) volume 0 P.horizon ∧
      ∀ x' u', P.IsAdmissible x' u' →
        IntervalIntegrable (fun t ↦ P.lagrange t (x' t) (u' t)) volume 0 P.horizon →
        P.bolzaObj x u ≤ P.bolzaObj x' u') := rfl
@[grind =] theorem isOptimal_iff (x : ℝ → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    P.IsOptimal x u ↔ P.IsAdmissible x u ∧
      IntervalIntegrable (fun t ↦ P.lagrange t (x t) (u t)) volume 0 P.horizon ∧
      ∀ x' u', P.IsAdmissible x' u' →
        IntervalIntegrable (fun t ↦ P.lagrange t (x' t) (u' t)) volume 0 P.horizon →
        P.bolzaObj x u ≤ P.bolzaObj x' u' := Iff.rfl

end BolzaControlProblem

/-! ### 4. Discrete Optimal Control Problem and Block Subproblems -/

/-- Discrete-time optimal control problem on horizon `N` with initial state `x₀`, Mayer cost on
`Ω : Finset ℕ`, step-dependent Lagrange costs, dynamics, path constraints, and terminal constraints.
-/
@[ext]
structure DiscreteControlProblem (n m N : ℕ) (Ω : Finset ℕ) (d : ℕ → ℕ) (dN : ℕ) where
  /-- Fixed initial state `x₀ ∈ ℝⁿ`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Mayer cost `g({x_k}_{k ∈ Ω})` depending on states indexed by `Ω`. -/
  mayer : (↥(Ω : Set ℕ) → EuclideanSpace ℝ (Fin n)) → ℝ
  /-- Step-`k` Lagrange cost `ℓ_k(x_k, u_k)`. -/
  lagrange : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ
  /-- Step-`k` discrete dynamics `f_k(x_k, u_k)`. -/
  dynamics : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)
  /-- Step-`k` mixed state-control inequality constraints `c_k(x_k, u_k) ≤ 0`. -/
  pathCon :
    (k : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (d k))
  /-- Terminal state inequality constraints `c_N(x_N) ≤ 0`. -/
  termCon : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin dN)

/-- State trajectory indexing for a fixed-endpoint block `[i, j]` with endpoints `x_i`, `x_j` and
interior states `xMid : Fin (j - i - 1) → ℝⁿ`. -/
@[expose] def blockStateAt {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if h0 : t = 0 then x_i else if h : t < j - i then xMid ⟨t - 1, by omega⟩
  else if t = j - i then x_j else 0
theorem blockStateAt_def {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) :
    blockStateAt x_i x_j xMid = fun t ↦ if h0 : t = 0 then x_i else if h : t < j - i then
      xMid ⟨t - 1, by omega⟩ else if t = j - i then x_j else 0 := rfl
@[simp, grind =] theorem blockStateAt_zero {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) :
    blockStateAt x_i x_j xMid 0 = x_i := rfl
@[simp, grind =] theorem blockStateAt_last {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (hij : i < j) (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) :
    blockStateAt x_i x_j xMid (j - i) = x_j := by
  have hne : j - i ≠ 0 := by omega
  simp [blockStateAt, hne]
/-- Interior evaluation of `blockStateAt` for `1 ≤ t < j - i`. -/
theorem blockStateAt_mid {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht1 : 1 ≤ t)
    (ht2 : t < j - i) : blockStateAt x_i x_j xMid t = xMid ⟨t - 1, by omega⟩ := by
  have hne : t ≠ 0 := by omega
  simp [blockStateAt, hne, ht2]
/-- Out-of-range evaluation of `blockStateAt` for `j - i < t`. -/
theorem blockStateAt_of_gt {n : ℕ} (x_i x_j : EuclideanSpace ℝ (Fin n)) {i j : ℕ}
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) {t : ℕ} (ht : j - i < t) :
    blockStateAt x_i x_j xMid t = 0 := by
  have h1 : t ≠ 0 := by omega
  have h2 : ¬ t < j - i := by omega
  have h3 : t ≠ j - i := by omega
  simp [blockStateAt, h1, h2, h3]

namespace DiscreteControlProblem

variable {n m N : ℕ} {Ω : Finset ℕ} {d : ℕ → ℕ} {dN : ℕ}
  (P : DiscreteControlProblem n m N Ω d dN)

/-- Full discrete state sequence indexed on `ℕ`: `0 ↦ P.x₀`, `k + 1 ↦ xVec ⟨k, hk⟩` (`k < N`),
and `0` otherwise. -/
@[expose] def stateAt (xVec : Fin N → EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => P.x₀
  | k + 1 => if h : k < N then xVec ⟨k, h⟩ else 0
theorem stateAt_def (xVec : Fin N → EuclideanSpace ℝ (Fin n)) :
    P.stateAt xVec = fun k ↦ match k with
      | 0 => P.x₀ | k + 1 => if h : k < N then xVec ⟨k, h⟩ else 0 := rfl
@[simp, grind =] theorem stateAt_zero (xVec : Fin N → EuclideanSpace ℝ (Fin n)) :
    P.stateAt xVec 0 = P.x₀ := rfl
theorem stateAt_succ (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    P.stateAt xVec (k + 1) = if h : k < N then xVec ⟨k, h⟩ else 0 := rfl
@[simp, grind =] theorem stateAt_succ_of_lt (xVec : Fin N → EuclideanSpace ℝ (Fin n)) {k : ℕ}
    (hk : k < N) : P.stateAt xVec (k + 1) = xVec ⟨k, hk⟩ := dite_eq_left hk
theorem stateAt_succ_of_ge (xVec : Fin N → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : N ≤ k) :
    P.stateAt xVec (k + 1) = 0 := dite_eq_right (Nat.not_lt_of_ge hk)
/-- Positive-index evaluation `P.stateAt xVec k = xVec ⟨k - 1, _⟩` for `1 ≤ k ≤ N`. -/
theorem stateAt_of_pos_le (xVec : Fin N → EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ N) : P.stateAt xVec k = xVec ⟨k - 1, by omega⟩ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact P.stateAt_succ_of_lt xVec (by omega)
/-- Terminal-state evaluation `P.stateAt xVec N = xVec ⟨N - 1, _⟩` when `0 < N`. -/
theorem stateAt_last (xVec : Fin N → EuclideanSpace ℝ (Fin n)) (hN : 0 < N) :
    P.stateAt xVec N = xVec ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
  P.stateAt_of_pos_le xVec hN le_rfl

/-- Total objective of `P` at `(xVec, uVec)`: Mayer cost on `Ω` plus Lagrange sum. -/
@[expose] def obj (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : ℝ :=
  P.mayer (fun k ↦ P.stateAt xVec k.1) + ∑ k : Fin N, P.lagrange k.1 (P.stateAt xVec k.1) (uVec k)
theorem obj_def : P.obj = fun xVec uVec ↦ P.mayer (fun k ↦ P.stateAt xVec k.1) +
    ∑ k : Fin N, P.lagrange k.1 (P.stateAt xVec k.1) (uVec k) := rfl
@[simp, grind =] theorem obj_apply (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) :
    P.obj xVec uVec = P.mayer (fun k ↦ P.stateAt xVec k.1) +
      ∑ k : Fin N, P.lagrange k.1 (P.stateAt xVec k.1) (uVec k) := rfl

/-- Feasibility of `(xVec, uVec)` for `P`. -/
@[expose] def IsFeasible (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin N, P.stateAt xVec (k.1 + 1) = P.dynamics k.1 (P.stateAt xVec k.1) (uVec k)) ∧
  (∀ k : Fin N, ∀ q : Fin (d k.1), P.pathCon k.1 (P.stateAt xVec k.1) (uVec k) q ≤ 0) ∧
  (∀ q : Fin dN, P.termCon (P.stateAt xVec N) q ≤ 0)
theorem isFeasible_def (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : P.IsFeasible xVec uVec =
      ((∀ k : Fin N, P.stateAt xVec (k.1 + 1) = P.dynamics k.1 (P.stateAt xVec k.1) (uVec k)) ∧
      (∀ k : Fin N, ∀ q : Fin (d k.1), P.pathCon k.1 (P.stateAt xVec k.1) (uVec k) q ≤ 0) ∧
      (∀ q : Fin dN, P.termCon (P.stateAt xVec N) q ≤ 0)) := rfl
@[grind =] theorem isFeasible_iff (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : P.IsFeasible xVec uVec ↔
      (∀ k : Fin N, P.stateAt xVec (k.1 + 1) = P.dynamics k.1 (P.stateAt xVec k.1) (uVec k)) ∧
      (∀ k : Fin N, ∀ q : Fin (d k.1), P.pathCon k.1 (P.stateAt xVec k.1) (uVec k) q ≤ 0) ∧
      (∀ q : Fin dN, P.termCon (P.stateAt xVec N) q ≤ 0) := Iff.rfl

/-- Global optimality of `(xVec, uVec)` for `P`. -/
@[expose] def IsOptimal (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsFeasible xVec uVec ∧
    ∀ xVec' uVec', P.IsFeasible xVec' uVec' → P.obj xVec uVec ≤ P.obj xVec' uVec'
theorem isOptimal_def (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : P.IsOptimal xVec uVec = (P.IsFeasible xVec uVec ∧
      ∀ xVec' uVec', P.IsFeasible xVec' uVec' → P.obj xVec uVec ≤ P.obj xVec' uVec') := rfl
@[grind =] theorem isOptimal_iff (xVec : Fin N → EuclideanSpace ℝ (Fin n))
    (uVec : Fin N → EuclideanSpace ℝ (Fin m)) : P.IsOptimal xVec uVec ↔ P.IsFeasible xVec uVec ∧
      ∀ xVec' uVec', P.IsFeasible xVec' uVec' → P.obj xVec uVec ≤ P.obj xVec' uVec' := Iff.rfl

/-- Feasible-definedness (FD) of `P`. -/
@[expose] def IsFD : Prop := (∃ xVec uVec, P.IsFeasible xVec uVec) ∧
  BddBelow ((fun p : (Fin N → EuclideanSpace ℝ (Fin n)) ×
      (Fin N → EuclideanSpace ℝ (Fin m)) ↦ P.obj p.1 p.2) '' {p | P.IsFeasible p.1 p.2})
theorem isFD_def : P.IsFD = ((∃ xVec uVec, P.IsFeasible xVec uVec) ∧
    BddBelow ((fun p : (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) ↦
      P.obj p.1 p.2) '' {p | P.IsFeasible p.1 p.2})) := rfl
@[grind =] theorem isFD_iff : P.IsFD ↔ (∃ xVec uVec, P.IsFeasible xVec uVec) ∧
    BddBelow ((fun p : (Fin N → EuclideanSpace ℝ (Fin n)) × (Fin N → EuclideanSpace ℝ (Fin m)) ↦
      P.obj p.1 p.2) '' {p | P.IsFeasible p.1 p.2}) := Iff.rfl

/-- Feasible-well-definedness (FWD) of `P`. -/
@[expose] def IsFWD : Prop := P.IsFD ∧ ∃ xVec uVec, P.IsOptimal xVec uVec
theorem isFWD_def : P.IsFWD = (P.IsFD ∧ ∃ xVec uVec, P.IsOptimal xVec uVec) := rfl
@[grind =] theorem isFWD_iff :
    P.IsFWD ↔ P.IsFD ∧ ∃ xVec uVec, P.IsOptimal xVec uVec := Iff.rfl
/-- `P` is FWD iff it admits an optimal pair `(xVec, uVec)`. -/
theorem isFWD_iff_exists_isOptimal : P.IsFWD ↔ ∃ xVec uVec, P.IsOptimal xVec uVec := by
  refine ⟨fun h ↦ h.2, fun ⟨xVec, uVec, hopt⟩ ↦ ⟨⟨⟨xVec, uVec, hopt.1⟩, ?_⟩, xVec, uVec, hopt⟩⟩
  exact ⟨P.obj xVec uVec, fun _ ⟨⟨x', u'⟩, hfeas, heq⟩ ↦ heq ▸ hopt.2 x' u' hfeas⟩

/-- Uncontrolled initialization trajectory `T_uncontrolled` driven by zero controls `u_k = 0`. -/
@[expose] def uncontrolledTraj : ℕ → EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout P.dynamics P.x₀ (fun _ ↦ 0)
theorem uncontrolledTraj_def :
    P.uncontrolledTraj = Dynamics.stateRollout P.dynamics P.x₀ (fun _ ↦ 0) := rfl
@[simp, grind =] theorem uncontrolledTraj_zero : P.uncontrolledTraj 0 = P.x₀ :=
  Dynamics.stateRollout_zero P.dynamics P.x₀ (fun _ ↦ 0)
@[simp, grind =] theorem uncontrolledTraj_succ (k : ℕ) :
    P.uncontrolledTraj (k + 1) = P.dynamics k (P.uncontrolledTraj k) 0 :=
  Dynamics.stateRollout_succ P.dynamics P.x₀ (fun _ ↦ 0) k

/-! #### Fixed-Endpoint Subproblem `S(i, x_i, j, x_j)` -/

/-- Partial Lagrange objective `∑_{k=i}^{j-1} ℓ_k(x_k, u_k)` of subproblem `S(i, x_i, j, x_j)`.
-/
@[expose] def subproblemObj (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ t : Fin (j - i), P.lagrange (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t)
theorem subproblemObj_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.subproblemObj i j x_i x_j = fun xMid uBlock ↦
      ∑ t : Fin (j - i), P.lagrange (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) := rfl
@[simp, grind =] theorem subproblemObj_apply (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) :
    P.subproblemObj i j x_i x_j xMid uBlock =
      ∑ t : Fin (j - i), P.lagrange (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) := rfl

/-- Feasibility of `(xMid, uBlock)` for subproblem `S(i, x_i, j, x_j)`. -/
@[expose] def IsSubproblemFeasible (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t : Fin (j - i), blockStateAt x_i x_j xMid (t.1 + 1) =
      P.dynamics (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) ∧
    ∀ q : Fin (d (i + t.1)), P.pathCon (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) q ≤ 0
theorem isSubproblemFeasible_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) :
    P.IsSubproblemFeasible i j x_i x_j xMid uBlock = (∀ t : Fin (j - i),
      blockStateAt x_i x_j xMid (t.1 + 1) =
        P.dynamics (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) ∧
      ∀ q : Fin (d (i + t.1)),
        P.pathCon (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) q ≤ 0) := rfl
@[grind =] theorem isSubproblemFeasible_iff (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) :
    P.IsSubproblemFeasible i j x_i x_j xMid uBlock ↔ ∀ t : Fin (j - i),
      blockStateAt x_i x_j xMid (t.1 + 1) =
        P.dynamics (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) ∧
      ∀ q : Fin (d (i + t.1)),
        P.pathCon (i + t.1) (blockStateAt x_i x_j xMid t.1) (uBlock t) q ≤ 0 := Iff.rfl

/-- Extended-real lower bound `S̲(i, x_i, j, x_j)` of `P.subproblemObj` over feasible block pairs
`(xMid, uBlock)` (equal to `⊤` when infeasible). -/
@[expose] noncomputable def subproblemLowerBound (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    EReal :=
  sInf ((fun p : (Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (j - i) → EuclideanSpace ℝ (Fin m)) ↦ (P.subproblemObj i j x_i x_j p.1 p.2 : EReal)) ''
    {p | P.IsSubproblemFeasible i j x_i x_j p.1 p.2})
theorem subproblemLowerBound_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.subproblemLowerBound i j x_i x_j = sInf ((fun p : (Fin (j - i - 1) →
        EuclideanSpace ℝ (Fin n)) × (Fin (j - i) → EuclideanSpace ℝ (Fin m)) ↦
      (P.subproblemObj i j x_i x_j p.1 p.2 : EReal)) ''
      {p | P.IsSubproblemFeasible i j x_i x_j p.1 p.2}) := rfl
/-- Any feasible block pair `(xMid, uBlock)` upper-bounds `P.subproblemLowerBound`. -/
theorem subproblemLowerBound_le_of_isSubproblemFeasible {i j : ℕ}
    {x_i x_j : EuclideanSpace ℝ (Fin n)} {xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)}
    {uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)}
    (h : P.IsSubproblemFeasible i j x_i x_j xMid uBlock) :
    P.subproblemLowerBound i j x_i x_j ≤ (P.subproblemObj i j x_i x_j xMid uBlock : EReal) :=
  sInf_le ⟨(xMid, uBlock), h, rfl⟩
/-- Universal lower-bound characterization of `DiscreteControlProblem.subproblemLowerBound`. -/
theorem le_subproblemLowerBound_iff {i j : ℕ} {x_i x_j : EuclideanSpace ℝ (Fin n)} {v : EReal} :
    v ≤ P.subproblemLowerBound i j x_i x_j ↔ ∀ xMid uBlock,
      P.IsSubproblemFeasible i j x_i x_j xMid uBlock →
        v ≤ (P.subproblemObj i j x_i x_j xMid uBlock : EReal) := by
  rw [subproblemLowerBound_def, le_sInf_iff, Set.forall_mem_image]
  exact ⟨fun h xMid uBlock hfeas ↦ @h (xMid, uBlock) hfeas,
    fun h ⟨xMid, uBlock⟩ hfeas ↦ h xMid uBlock hfeas⟩
/-- When `S(i, x_i, j, x_j)` is infeasible, `P.subproblemLowerBound i j x_i x_j = ⊤`. -/
theorem subproblemLowerBound_eq_top_of_not_feasible {i j : ℕ} {x_i x_j : EuclideanSpace ℝ (Fin n)}
    (h : ¬ ∃ xMid uBlock, P.IsSubproblemFeasible i j x_i x_j xMid uBlock) :
    P.subproblemLowerBound i j x_i x_j = ⊤ := by
  have hempty : {p : (Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (j - i) → EuclideanSpace ℝ (Fin m)) |
      P.IsSubproblemFeasible i j x_i x_j p.1 p.2} = ∅ := by
    ext ⟨xMid, uBlock⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun hfeas ↦ h ⟨xMid, uBlock, hfeas⟩
  rw [subproblemLowerBound_def, hempty, Set.image_empty, sInf_empty]

/-- Feasible-definedness (FD) of subproblem `S(i, x_i, j, x_j)`. -/
@[expose] def IsSubproblemFD (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∃ xMid uBlock, P.IsSubproblemFeasible i j x_i x_j xMid uBlock) ∧
    BddBelow ((fun p : (Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) ×
      (Fin (j - i) → EuclideanSpace ℝ (Fin m)) ↦ P.subproblemObj i j x_i x_j p.1 p.2) ''
      {p | P.IsSubproblemFeasible i j x_i x_j p.1 p.2})
theorem isSubproblemFD_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.IsSubproblemFD i j x_i x_j =
      ((∃ xMid uBlock, P.IsSubproblemFeasible i j x_i x_j xMid uBlock) ∧
      BddBelow ((fun p : (Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) ×
        (Fin (j - i) → EuclideanSpace ℝ (Fin m)) ↦ P.subproblemObj i j x_i x_j p.1 p.2) ''
        {p | P.IsSubproblemFeasible i j x_i x_j p.1 p.2})) := rfl
@[grind =] theorem isSubproblemFD_iff (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.IsSubproblemFD i j x_i x_j ↔ (∃ xMid uBlock, P.IsSubproblemFeasible i j x_i x_j xMid uBlock) ∧
      BddBelow ((fun p : (Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)) ×
        (Fin (j - i) → EuclideanSpace ℝ (Fin m)) ↦ P.subproblemObj i j x_i x_j p.1 p.2) ''
        {p | P.IsSubproblemFeasible i j x_i x_j p.1 p.2}) := Iff.rfl
/-- Under `IsSubproblemFD`, `P.subproblemLowerBound i j x_i x_j ≠ ⊥`. -/
theorem IsSubproblemFD.subproblemLowerBound_ne_bot {i j : ℕ} {x_i x_j : EuclideanSpace ℝ (Fin n)}
    (h : P.IsSubproblemFD i j x_i x_j) : P.subproblemLowerBound i j x_i x_j ≠ ⊥ := by
  obtain ⟨m, hm⟩ := h.2
  have hle : (m : EReal) ≤ P.subproblemLowerBound i j x_i x_j := by
    rw [P.le_subproblemLowerBound_iff]
    exact fun xMid uBlock hfeas ↦ EReal.coe_le_coe_iff.mpr (hm ⟨(xMid, uBlock), hfeas, rfl⟩)
  exact ne_of_gt ((EReal.bot_lt_coe m).trans_le hle)
/-- Under `IsSubproblemFD`, `P.subproblemLowerBound i j x_i x_j < ⊤`. -/
theorem IsSubproblemFD.subproblemLowerBound_lt_top {i j : ℕ} {x_i x_j : EuclideanSpace ℝ (Fin n)}
    (h : P.IsSubproblemFD i j x_i x_j) : P.subproblemLowerBound i j x_i x_j < ⊤ := by
  obtain ⟨xMid, uBlock, hfeas⟩ := h.1
  exact (P.subproblemLowerBound_le_of_isSubproblemFeasible hfeas).trans_lt (EReal.coe_lt_top _)
/-- Under `IsSubproblemFD`, `P.subproblemLowerBound i j x_i x_j` is a finite real value. -/
theorem IsSubproblemFD.exists_real_eq_subproblemLowerBound {i j : ℕ}
    {x_i x_j : EuclideanSpace ℝ (Fin n)} (h : P.IsSubproblemFD i j x_i x_j) :
    ∃ r : ℝ, P.subproblemLowerBound i j x_i x_j = (r : EReal) :=
  ⟨(P.subproblemLowerBound i j x_i x_j).toReal,
    (EReal.coe_toReal h.subproblemLowerBound_lt_top.ne h.subproblemLowerBound_ne_bot).symm⟩

/-- Optimality of `(xMid, uBlock)` for subproblem `S(i, x_i, j, x_j)`. -/
@[expose] def IsSubproblemOpt (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) : Prop :=
  P.IsSubproblemFeasible i j x_i x_j xMid uBlock ∧
    ∀ xMid' uBlock', P.IsSubproblemFeasible i j x_i x_j xMid' uBlock' →
      P.subproblemObj i j x_i x_j xMid uBlock ≤ P.subproblemObj i j x_i x_j xMid' uBlock'
theorem isSubproblemOpt_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) :
    P.IsSubproblemOpt i j x_i x_j xMid uBlock = (P.IsSubproblemFeasible i j x_i x_j xMid uBlock ∧
      ∀ xMid' uBlock', P.IsSubproblemFeasible i j x_i x_j xMid' uBlock' →
        P.subproblemObj i j x_i x_j xMid uBlock ≤ P.subproblemObj i j x_i x_j xMid' uBlock') := rfl
@[grind =] theorem isSubproblemOpt_iff (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n))
    (xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n))
    (uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)) :
    P.IsSubproblemOpt i j x_i x_j xMid uBlock ↔ P.IsSubproblemFeasible i j x_i x_j xMid uBlock ∧
      ∀ xMid' uBlock', P.IsSubproblemFeasible i j x_i x_j xMid' uBlock' →
        P.subproblemObj i j x_i x_j xMid uBlock ≤ P.subproblemObj i j x_i x_j xMid' uBlock' :=
  Iff.rfl
/-- Any optimal pair `(xMid, uBlock)` attains `P.subproblemLowerBound i j x_i x_j`. -/
theorem subproblemLowerBound_eq_of_isSubproblemOpt {i j : ℕ}
    {x_i x_j : EuclideanSpace ℝ (Fin n)} {xMid : Fin (j - i - 1) → EuclideanSpace ℝ (Fin n)}
    {uBlock : Fin (j - i) → EuclideanSpace ℝ (Fin m)}
    (h : P.IsSubproblemOpt i j x_i x_j xMid uBlock) :
    P.subproblemLowerBound i j x_i x_j = (P.subproblemObj i j x_i x_j xMid uBlock : EReal) := by
  refine le_antisymm (P.subproblemLowerBound_le_of_isSubproblemFeasible h.1) ?_
  rw [P.le_subproblemLowerBound_iff]
  exact fun xMid' uBlock' hfeas ↦ EReal.coe_le_coe_iff.mpr (h.2 xMid' uBlock' hfeas)

/-- Feasible-well-definedness (FWD) of subproblem `S(i, x_i, j, x_j)`. -/
@[expose] def IsSubproblemFWD (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsSubproblemFD i j x_i x_j ∧ ∃ xMid uBlock, P.IsSubproblemOpt i j x_i x_j xMid uBlock
theorem isSubproblemFWD_def (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.IsSubproblemFWD i j x_i x_j =
      (P.IsSubproblemFD i j x_i x_j ∧ ∃ xMid uBlock, P.IsSubproblemOpt i j x_i x_j xMid uBlock) :=
  rfl
@[grind =] theorem isSubproblemFWD_iff (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.IsSubproblemFWD i j x_i x_j ↔
      P.IsSubproblemFD i j x_i x_j ∧ ∃ xMid uBlock, P.IsSubproblemOpt i j x_i x_j xMid uBlock :=
  Iff.rfl
/-- `S(i, x_i, j, x_j)` is FWD iff it admits an optimal block pair `(xMid, uBlock)`. -/
theorem isSubproblemFWD_iff_exists_isSubproblemOpt (i j : ℕ) (x_i x_j : EuclideanSpace ℝ (Fin n)) :
    P.IsSubproblemFWD i j x_i x_j ↔
      ∃ xMid uBlock, P.IsSubproblemOpt i j x_i x_j xMid uBlock := by
  refine ⟨fun h ↦ h.2, fun ⟨xMid, uBlock, hopt⟩ ↦ ?_⟩
  refine ⟨⟨⟨xMid, uBlock, hopt.1⟩, ?_⟩, xMid, uBlock, hopt⟩
  exact ⟨P.subproblemObj i j x_i x_j xMid uBlock, fun _ ⟨⟨xMid', uBlock'⟩, hfeas, heq⟩ ↦
    heq ▸ hopt.2 xMid' uBlock' hfeas⟩

end DiscreteControlProblem

end Papers.arxiv_2112_00413
