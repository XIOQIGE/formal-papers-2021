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

public import Papers.arxiv_2107_01101.Formulations
public import PaperLib.Optimization.LinearProgramming.UnrestrictedDual

import Mathlib.Tactic.FinCases

/-!
# Column Generation and Restricted Master LP Duality for NDSR

This module formalizes Section 3.1 (Restricted Master Problem formulation, LP duality, and the
budget-constrained shortest path pricing subproblem) of `arXiv:2107.01101v1` under standard Lean
axioms. Section 3.2 branching pricing invariance (`z_a = 1` and `z_a = 0` via `I.deleteArc a₀`)
is formalized in `Papers.arxiv_2107_01101.BranchingPricing`.

## Main declarations

* `Papers.arxiv_2107_01101.RMPVar`, `Papers.arxiv_2107_01101.rmpMatrix`,
  `Papers.arxiv_2107_01101.rmpRhs`, `Papers.arxiv_2107_01101.rmpCost`,
  `Papers.arxiv_2107_01101.extendRMPFlow`,
  `Papers.arxiv_2107_01101.exists_rmp_feasible_of_nonempty`: inequality-form Restricted Master
  Problem (RMP) and feasibility when all path subsets are nonempty.
* `Papers.arxiv_2107_01101.reducedCost`, `Papers.arxiv_2107_01101.pricingArcCost`,
  `Papers.arxiv_2107_01101.reducedCost_eq_walkCost_sub`,
  `Papers.arxiv_2107_01101.reducedCost_lt_zero_iff`,
  `Papers.arxiv_2107_01101.exists_rmp_dual_optimal_of_primal_optimal`,
  `Papers.arxiv_2107_01101.rmp_lower_bound_full_lp`,
  `Papers.arxiv_2107_01101.ineq_rmp_normalizes_of_nonneg_flowCost`,
  `Papers.arxiv_2107_01101.rmp_stopping_criterion_optimal`: strong LP duality, BCSP pricing
  equivalence, and exact column-generation stopping criterion.
* `Papers.arxiv_2107_01101.rmp_stopping_criterion_witness`: non-degenerate 4-vertex,
  2-commodity, 1-metric witness confirming joint satisfiability of
  `rmp_stopping_criterion_optimal`.

## Source correspondence

* Section 3.1 (lines 787–823): `RMPVar`, `rmpMatrix`, `rmpRhs`, `rmpCost`, `extendRMPFlow`,
  `rmpObj_eq_pathObj`, `exists_rmp_feasible_of_nonempty`, `reducedCost`, `pricingArcCost`,
  `reducedCost_eq_walkCost_sub`, `reducedCost_lt_zero_iff`,
  `exists_rmp_dual_optimal_of_primal_optimal`, `rmp_lower_bound_full_lp`,
  `ineq_rmp_normalizes_of_nonneg_flowCost`, `rmp_stopping_criterion_optimal`.

## Formalization Notes

None (Erratum 3 on line 944 vs. line 952 is proved in `Papers.arxiv_2107_01101.ValidCuts`).
-/

@[expose] public section

namespace Papers.arxiv_2107_01101

open Finset
open scoped Matrix

private lemma sum_toFinset_eq_map_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ {l : List α}, l.Nodup → (∑ a ∈ l.toFinset, f a) = (l.map f).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1),
      sum_toFinset_eq_map_sum f h.2, List.map_cons, List.sum_cons]

private lemma list_map_add_sum {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (l.map fun a ↦ f a + g a).sum = (l.map f).sum + (l.map g).sum
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      list_map_add_sum f g l]; ring

private lemma sum_univ_arc_ite_mem {V K M : Type*} [Fintype V] [DecidableEq V]
    (I : NDSRInstance V K M) [DecidableRel I.graph.Adj] (l : List I.Arc) (f : I.Arc → ℝ) :
    (∑ a : I.Arc, if a ∈ l then f a else 0) = ∑ a ∈ l.toFinset, f a := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext a; simp

private lemma pathFlowCost_nonneg {V K M : Type*} (I : NDSRInstance V K M)
    (hc : ∀ k, 0 ≤ I.flowCost k) (k : K) (p : I.FeasiblePath k) : 0 ≤ I.pathFlowCost k p := by
  rw [I.pathFlowCost_def, TauCeti.walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx; exact hc k a.1 a.2.1 a.2.2

section RMPDefinitions

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Variable index type of the Restricted Master Problem (RMP): `z_a` and `x_p` for `p ∈ tildeP k`.
-/
abbrev RMPVar (tildeP : ∀ k, Finset (I.FeasiblePath k)) : Type _ :=
  I.Arc ⊕ (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k})

/-- Extract the arc activation assignment `z` from an RMP variable vector. -/
def rmpZ (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    TauCeti.Assignment I.graph.AdjHom ℝ := fun _ _ e ↦ v (.inl (I.toArc e))
lemma rmpZ_def (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    rmpZ I tildeP v = fun _ _ e ↦ v (.inl (I.toArc e)) := rfl
@[simp] lemma rmpZ_apply (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ)
    {u w : V} (e : I.graph.AdjHom u w) : rmpZ I tildeP v e = v (.inl (I.toArc e)) := rfl

/-- Extract the restricted path flow vector `x` from an RMP variable vector. -/
def rmpX (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ := fun kp ↦ v (.inr kp)
lemma rmpX_def (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    rmpX I tildeP v = fun kp ↦ v (.inr kp) := rfl
@[simp] lemma rmpX_apply (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) : rmpX I tildeP v kp = v (.inr kp) := rfl

/-- Combine `z` and restricted path flow `x` into an RMP vector. -/
def toRMPVec (tildeP : ∀ k, Finset (I.FeasiblePath k)) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) : RMPVar I tildeP → ℝ :=
  Sum.elim (fun a ↦ z a.2.2) x
lemma toRMPVec_def (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    toRMPVec I tildeP z x = Sum.elim (fun a ↦ z a.2.2) x := rfl
@[simp] lemma toRMPVec_inl (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) (a : I.Arc) :
    toRMPVec I tildeP z x (.inl a) = z a.2.2 := rfl
@[simp] lemma toRMPVec_inr (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    toRMPVec I tildeP z x (.inr kp) = x kp := rfl
@[simp] lemma rmpZ_toRMPVec (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    rmpZ I tildeP (toRMPVec I tildeP z x) = z := rfl
@[simp] lemma rmpX_toRMPVec (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    rmpX I tildeP (toRMPVec I tildeP z x) = x := rfl

/-- Extend a restricted path flow `x` on `tildeP` by zero outside `tildeP k`. -/
noncomputable def extendRMPFlow (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) (k : K)
    (p : I.FeasiblePath k) : ℝ := by
  classical exact if h : p ∈ tildeP k then x ⟨k, ⟨p, h⟩⟩ else 0
lemma extendRMPFlow_def (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) (k : K)
    (p : I.FeasiblePath k) : extendRMPFlow I tildeP x k p =
      (by classical exact if h : p ∈ tildeP k then x ⟨k, ⟨p, h⟩⟩ else 0) := rfl
@[simp] lemma extendRMPFlow_of_mem (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) (k : K)
    {p : I.FeasiblePath k} (hp : p ∈ tildeP k) :
    extendRMPFlow I tildeP x k p = x ⟨k, ⟨p, hp⟩⟩ := by classical simp [extendRMPFlow_def, hp]
@[simp] lemma extendRMPFlow_of_notMem (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) (k : K)
    {p : I.FeasiblePath k} (hp : p ∉ tildeP k) :
    extendRMPFlow I tildeP x k p = 0 := by classical simp [extendRMPFlow_def, hp]
lemma extendRMPFlow_nonneg (tildeP : ∀ k, Finset (I.FeasiblePath k))
    {x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ} (hx : ∀ kp, 0 ≤ x kp) (k : K)
    (p : I.FeasiblePath k) : 0 ≤ extendRMPFlow I tildeP x k p := by
  classical by_cases hp : p ∈ tildeP k
  · simpa [hp] using hx ⟨k, ⟨p, hp⟩⟩
  · simp [hp]

/-- Objective cost vector of the Restricted Master Problem. -/
def rmpCost (tildeP : ∀ k, Finset (I.FeasiblePath k)) : RMPVar I tildeP → ℝ :=
  Sum.elim (fun a ↦ I.activationCost a.2.2) (fun kp ↦ I.pathFlowCost kp.1 kp.2.1)
lemma rmpCost_def (tildeP : ∀ k, Finset (I.FeasiblePath k)) : rmpCost I tildeP =
    Sum.elim (fun a ↦ I.activationCost a.2.2) (fun kp ↦ I.pathFlowCost kp.1 kp.2.1) := rfl
@[simp] lemma rmpCost_inl (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : I.Arc) :
    rmpCost I tildeP (.inl a) = I.activationCost a.2.2 := rfl
@[simp] lemma rmpCost_inr (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpCost I tildeP (.inr kp) = I.pathFlowCost kp.1 kp.2.1 := rfl

/-- Objective function of the Restricted Master Problem on `(z, x)`. -/
def rmpObj [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) : ℝ :=
  TauCeti.assignmentCost I.activationCost z +
    ∑ k : K, ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, I.pathFlowCost k p.1 * x ⟨k, p⟩
lemma rmpObj_def [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    rmpObj I tildeP z x = TauCeti.assignmentCost I.activationCost z +
      ∑ k : K, ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, I.pathFlowCost k p.1 * x ⟨k, p⟩ :=
  rfl

lemma sum_subtype_tildeP_eq [Finite V] (tildeP : ∀ k, Finset (I.FeasiblePath k)) (k : K)
    (P : I.FeasiblePath k → Prop) [DecidablePred P] (f : I.FeasiblePath k → ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    (∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, if P p.1 then f p.1 * x ⟨k, p⟩ else 0) =
      (by
        classical
        exact ∑ p ∈ (I.feasiblePaths k).filter P, f p * extendRMPFlow I tildeP x k p) := by
  classical
  have h1 :
      (∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, if P p.1 then f p.1 * x ⟨k, p⟩ else 0) =
        ∑ p ∈ tildeP k,
          if h : p ∈ tildeP k then (if P p then f p * x ⟨k, ⟨p, h⟩⟩ else 0) else 0 := by
    rw [← Finset.sum_coe_sort (tildeP k)]; exact Finset.sum_congr rfl fun p _ ↦ by simp [p.2]
  have h2 :
      (∑ p ∈ (I.feasiblePaths k).filter P, f p * extendRMPFlow I tildeP x k p) =
        ∑ p ∈ I.feasiblePaths k,
          if h : p ∈ tildeP k then (if P p then f p * x ⟨k, ⟨p, h⟩⟩ else 0) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by
      by_cases hp : p ∈ tildeP k <;> by_cases hP : P p <;> simp [hp, hP]
  rw [h1, h2]
  exact Finset.sum_subset (fun p _ ↦ I.mem_feasiblePaths k p) fun p _ hpnot ↦ by simp [hpnot]

/-- Objective of the RMP agrees with `I.pathObj z (extendRMPFlow I tildeP x)`. -/
theorem rmpObj_eq_pathObj [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (z : TauCeti.Assignment I.graph.AdjHom ℝ)
    (x : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ) :
    rmpObj I tildeP z x = I.pathObj z (extendRMPFlow I tildeP x) := by
  classical rw [rmpObj_def, I.pathObj_def]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa using sum_subtype_tildeP_eq I tildeP k (fun _ ↦ True) (I.pathFlowCost k) x

/-- Dot-product objective `rmpCost ⬝ᵥ v` equals `rmpObj` on `(rmpZ v, rmpX v)`. -/
theorem rmpCost_dotProduct_eq_rmpObj [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    rmpCost I tildeP ⬝ᵥ v = rmpObj I tildeP (rmpZ I tildeP v) (rmpX I tildeP v) := by
  rw [dotProduct, Fintype.sum_sum_type, rmpObj_def, TauCeti.assignmentCost_def]; congr 1
  · rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    simp [rmpCost_inl, smul_eq_mul, mul_comm, I.toArc_def]
  · rw [Fintype.sum_sigma]; rfl

/-- Dot-product objective `rmpCost ⬝ᵥ v` equals `I.pathObj` on `(rmpZ v, extendRMPFlow (rmpX v))`.
-/
theorem rmpCost_dotProduct_eq_pathObj [Fintype V] [DecidableRel I.graph.Adj] [Fintype K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ) :
    rmpCost I tildeP ⬝ᵥ v =
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP (rmpX I tildeP v)) := by
  rw [rmpCost_dotProduct_eq_rmpObj, rmpObj_eq_pathObj]

/-- Linking constraint block of the RMP: `z_a - ∑_{p ∈ tildeP k : a ∈ p} x_p ≥ 0`. -/
def rmpLinkingMatrix [DecidableEq V] [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix (K × I.Arc) (RMPVar I tildeP) ℝ :=
  Matrix.of fun ka j ↦ match j with
    | .inl a' => if a' = ka.2 then 1 else 0
    | .inr kp => if kp.1 = ka.1 ∧ ka.2 ∈ kp.2.1.1.1.arrows then -1 else 0
@[simp] lemma rmpLinkingMatrix_apply_inl [DecidableEq V] [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (ka : K × I.Arc) (a' : I.Arc) :
    rmpLinkingMatrix I tildeP ka (.inl a') = if a' = ka.2 then 1 else 0 := rfl
@[simp] lemma rmpLinkingMatrix_apply_inr [DecidableEq V] [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (ka : K × I.Arc)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpLinkingMatrix I tildeP ka (.inr kp) =
      if kp.1 = ka.1 ∧ ka.2 ∈ kp.2.1.1.1.arrows then -1 else 0 := rfl

/-- Demand constraint block of the RMP: `∑_{p ∈ tildeP k} x_p ≥ 1`. -/
def rmpDemandMatrix [DecidableEq K] (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix K (RMPVar I tildeP) ℝ :=
  Matrix.of fun k j ↦ match j with
    | .inl _ => 0 | .inr kp => if kp.1 = k then 1 else 0
@[simp] lemma rmpDemandMatrix_apply_inl [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (k : K) (a : I.Arc) :
    rmpDemandMatrix I tildeP k (.inl a) = 0 := rfl
@[simp] lemma rmpDemandMatrix_apply_inr [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (k : K)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpDemandMatrix I tildeP k (.inr kp) = if kp.1 = k then 1 else 0 := rfl

/-- Activation upper-bound constraint block of the RMP: `-z_a ≥ -1` (i.e., `z_a ≤ 1`). -/
def rmpUpperMatrix [DecidableEq V] (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix I.Arc (RMPVar I tildeP) ℝ :=
  Matrix.of fun a j ↦ match j with
    | .inl a' => if a' = a then -1 else 0 | .inr _ => 0
@[simp] lemma rmpUpperMatrix_apply_inl [DecidableEq V]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a a' : I.Arc) :
    rmpUpperMatrix I tildeP a (.inl a') = if a' = a then -1 else 0 := rfl
@[simp] lemma rmpUpperMatrix_apply_inr [DecidableEq V]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (a : I.Arc)
    (kp : Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) :
    rmpUpperMatrix I tildeP a (.inr kp) = 0 := rfl

/-- Full constraint matrix of the inequality-form Restricted Master Problem. -/
def rmpMatrix [DecidableEq V] [DecidableEq K] (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    Matrix ((K × I.Arc) ⊕ (K ⊕ I.Arc)) (RMPVar I tildeP) ℝ :=
  Matrix.fromRows (rmpLinkingMatrix I tildeP)
    (Matrix.fromRows (rmpDemandMatrix I tildeP) (rmpUpperMatrix I tildeP))
lemma rmpMatrix_def [DecidableEq V] [DecidableEq K] (tildeP : ∀ k, Finset (I.FeasiblePath k)) :
    rmpMatrix I tildeP = Matrix.fromRows (rmpLinkingMatrix I tildeP)
      (Matrix.fromRows (rmpDemandMatrix I tildeP) (rmpUpperMatrix I tildeP)) := rfl

/-- Right-hand side vector of the inequality-form Restricted Master Problem. -/
def rmpRhs : (K × I.Arc) ⊕ (K ⊕ I.Arc) → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1))
lemma rmpRhs_def : rmpRhs I = Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)) := rfl

section RMPLPAlgebra

variable [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K]
  {tildeP : ∀ k, Finset (I.FeasiblePath k)}

lemma rmpLinkingMatrix_mulVec (v : RMPVar I tildeP → ℝ) (k : K) (a : I.Arc) :
    (rmpLinkingMatrix I tildeP *ᵥ v) (k, a) = v (.inl a) -
      ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
        if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0 := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ a' : I.Arc, rmpLinkingMatrix I tildeP (k, a) (.inl a') * v (.inl a')) =
      v (.inl a) := by
    rw [Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'])]; simp
  have h2 :
      (∑ kp : (Σ k' : K, {p : I.FeasiblePath k' // p ∈ tildeP k'}),
          rmpLinkingMatrix I tildeP (k, a) (.inr kp) * v (.inr kp)) =
        -∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
          if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0 := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single k
      (fun k' hk' ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hk']), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [rmpLinkingMatrix_apply_inr, true_and]
    by_cases hm : a ∈ p.1.1.1.arrows <;> simp [hm]
  rw [h1, h2, sub_eq_add_neg]

omit [DecidableEq V] in
lemma rmpDemandMatrix_mulVec (v : RMPVar I tildeP → ℝ) (k : K) :
    (rmpDemandMatrix I tildeP *ᵥ v) k =
      ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, v (.inr ⟨k, p⟩) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ a : I.Arc, rmpDemandMatrix I tildeP k (.inl a) * v (.inl a)) = 0 := by simp
  have h2 :
      (∑ kp : (Σ k' : K, {p : I.FeasiblePath k' // p ∈ tildeP k'}),
          rmpDemandMatrix I tildeP k (.inr kp) * v (.inr kp)) =
        ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, v (.inr ⟨k, p⟩) := by
    rw [Fintype.sum_sigma, Fintype.sum_eq_single k
      (fun k' hk' ↦ Finset.sum_eq_zero fun p _ ↦ by simp [hk'])]
    exact Finset.sum_congr rfl fun p _ ↦ by simp
  rw [h1, h2, zero_add]

omit [DecidableEq K] in
lemma rmpUpperMatrix_mulVec (v : RMPVar I tildeP → ℝ) (a : I.Arc) :
    (rmpUpperMatrix I tildeP *ᵥ v) a = -v (.inl a) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have h1 : (∑ a' : I.Arc, rmpUpperMatrix I tildeP a (.inl a') * v (.inl a')) = -v (.inl a) := by
    rw [Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'])]; simp
  have h2 : (∑ kp : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}),
      rmpUpperMatrix I tildeP a (.inr kp) * v (.inr kp)) = 0 := by simp
  rw [h1, h2, add_zero]

/-- Characterization of primal feasibility for the inequality-form RMP. -/
theorem isIneqPrimalFeasible_rmp_iff (v : RMPVar I tildeP → ℝ) :
    LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v ↔
      (∀ k (a : I.Arc),
        (∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
          if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0) ≤ v (.inl a)) ∧
      (∀ k, 1 ≤ ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, v (.inr ⟨k, p⟩)) ∧
      (∀ a : I.Arc, 0 ≤ v (.inl a) ∧ v (.inl a) ≤ 1) ∧ (∀ kp, 0 ≤ v (.inr kp)) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, rmpMatrix_def, rmpRhs_def]; constructor
  · rintro ⟨hrow, hnonneg⟩
    refine ⟨fun k a ↦ ?_, fun k ↦ ?_, fun a ↦ ⟨hnonneg (.inl a), ?_⟩, fun kp ↦ hnonneg (.inr kp)⟩
    · have hk := hrow (.inl (k, a)); simp only [Matrix.fromRows_mulVec, Sum.elim_inl] at hk
      rw [rmpLinkingMatrix_mulVec] at hk; linarith
    · have hk := hrow (.inr (.inl k))
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inl] at hk
      rw [rmpDemandMatrix_mulVec] at hk; exact hk
    · have ha := hrow (.inr (.inr a))
      simp only [Matrix.fromRows_mulVec, Sum.elim_inr] at ha; rw [rmpUpperMatrix_mulVec] at ha
      linarith
  · rintro ⟨hlink, hdem, hz, hx⟩
    refine ⟨?_, ?_⟩
    · rintro (⟨k, a⟩ | (k | a))
      · simp only [Matrix.fromRows_mulVec, Sum.elim_inl]; rw [rmpLinkingMatrix_mulVec]
        linarith [hlink k a]
      · simp only [Matrix.fromRows_mulVec, Sum.elim_inr, Sum.elim_inl]
        rw [rmpDemandMatrix_mulVec]; exact hdem k
      · simp only [Matrix.fromRows_mulVec, Sum.elim_inr]; rw [rmpUpperMatrix_mulVec]
        linarith [(hz a).2]
    · rintro (a | kp)
      · exact (hz a).1
      · exact hx kp

/-- **RMP feasibility.** Whenever every commodity has at least one path in `tildeP k`, the
Restricted Master Problem admits a binary feasible solution. -/
theorem exists_rmp_feasible_of_nonempty (hne : ∀ k, (tildeP k).Nonempty) :
    ∃ v : RMPVar I tildeP → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v ∧
      ∀ j, v j = 0 ∨ v j = 1 := by
  classical choose p₀ hp₀ using hne
  let _ : ∀ k, DecidableEq (I.FeasiblePath k) := fun _ ↦ Classical.decEq _
  let v : RMPVar I tildeP → ℝ := fun j ↦ match j with
    | .inl _ => 1
    | .inr kp => if kp.2.1 = p₀ kp.1 then 1 else 0
  refine ⟨v, (isIneqPrimalFeasible_rmp_iff I v).mpr ⟨?_, ?_, fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩, ?_⟩
  · intro k a
    change (∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
        if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0) ≤ 1
    rw [Fintype.sum_eq_single ⟨p₀ k, hp₀ k⟩ (fun p hp ↦ by
      have hne' : p.1 ≠ p₀ k := fun he ↦ hp (Subtype.ext he)
      simp [v, hne'])]
    dsimp [v]; simp only [ite_true]; split_ifs <;> norm_num
  · intro k
    rw [Fintype.sum_eq_single ⟨p₀ k, hp₀ k⟩ (fun p hp ↦ by
      have hne' : p.1 ≠ p₀ k := fun he ↦ hp (Subtype.ext he)
      simp [v, hne'])]
    dsimp [v]; simp
  · rintro ⟨k, p⟩; dsimp [v]; split_ifs <;> [exact zero_le_one; exact le_rfl]
  · rintro (a | ⟨k, p⟩)
    · right; rfl
    · dsimp [v]; split_ifs <;> [right; left] <;> rfl

end RMPLPAlgebra

end RMPDefinitions

section ReducedCostAndDuality

variable {V K M : Type*} (I : NDSRInstance V K M)

/-- Modified arc costs `c̃_a^k = c_a^k + γ_a^k` for the BCSP pricing subproblem. -/
def pricingArcCost (γ : K → I.Arc → ℝ) (k : K) : TauCeti.Assignment I.graph.AdjHom ℝ :=
  fun _ _ e ↦ I.flowCost k e + γ k (I.toArc e)
lemma pricingArcCost_def (γ : K → I.Arc → ℝ) (k : K) :
    pricingArcCost I γ k = fun _ _ e ↦ I.flowCost k e + γ k (I.toArc e) := rfl
@[simp] lemma pricingArcCost_apply (γ : K → I.Arc → ℝ) (k : K) {u w : V}
    (e : I.graph.AdjHom u w) : pricingArcCost I γ k e = I.flowCost k e + γ k (I.toArc e) := rfl

/-- Reduced cost `\overline c_p = c_p + ∑_{a ∈ p} γ_a^k - ρ^k` of a feasible path `p`. -/
def reducedCost [DecidableEq V] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K)
    (p : I.FeasiblePath k) : ℝ :=
  I.pathFlowCost k p + (∑ a ∈ p.1.1.arrows.toFinset, γ k a) - ρ k
lemma reducedCost_def [DecidableEq V] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    reducedCost I γ ρ k p = I.pathFlowCost k p + (∑ a ∈ p.1.1.arrows.toFinset, γ k a) - ρ k := rfl

/-- Equivalence between path reduced cost and modified-arc-cost walk length minus `ρ^k`. -/
theorem reducedCost_eq_walkCost_sub [DecidableEq V] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    reducedCost I γ ρ k p = TauCeti.walkCost (pricingArcCost I γ k) p.1.1 - ρ k := by
  rw [reducedCost_def, TauCeti.walkCost_def, I.pathFlowCost_def, TauCeti.walkCost_def]
  simp only [pricingArcCost_apply, show ∀ a : I.Arc, I.toArc a.2.2 = a from fun _ ↦ rfl]
  rw [list_map_add_sum (fun a : I.Arc ↦ I.flowCost k a.2.2) (fun a : I.Arc ↦ γ k a)
    p.1.1.arrows, sum_toFinset_eq_map_sum (γ k) p.1.2.nodup_arrows]

/-- Negative reduced cost holds if and only if the modified-arc-cost walk length is strictly less
than `ρ^k`. -/
theorem reducedCost_lt_zero_iff [DecidableEq V] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    reducedCost I γ ρ k p < 0 ↔ TauCeti.walkCost (pricingArcCost I γ k) p.1.1 < ρ k := by
  rw [reducedCost_eq_walkCost_sub, sub_lt_zero]

/-- Nonnegative reduced cost equivalence. -/
theorem reducedCost_nonneg_iff [DecidableEq V] (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (k : K)
    (p : I.FeasiblePath k) :
    0 ≤ reducedCost I γ ρ k p ↔ ρ k ≤ TauCeti.walkCost (pricingArcCost I γ k) p.1.1 := by
  rw [reducedCost_eq_walkCost_sub, sub_nonneg]

section RMPDuality

lemma rmpLinkingMatrix_transpose_mulVec [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj]
    [Fintype K] [DecidableEq K] (tildeP : ∀ k, Finset (I.FeasiblePath k))
    (γ : K → I.Arc → ℝ) :
    ((rmpLinkingMatrix I tildeP)ᵀ *ᵥ (fun ka ↦ γ ka.1 ka.2)) =
      Sum.elim (fun a ↦ ∑ k : K, γ k a)
        (fun kp ↦ -∑ a ∈ kp.2.1.1.1.arrows.toFinset, γ kp.1 a) := by
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inl,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'.symm])]; simp
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inr,
      Fintype.sum_prod_type, rmpLinkingMatrix_apply_inr]
    rw [Fintype.sum_eq_single k (fun k' hk' ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hk'.symm])]
    rw [← sum_univ_arc_ite_mem I p.1.1.1.arrows (γ k), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [true_and]; split_ifs <;> ring

lemma rmpDemandMatrix_transpose_mulVec [Fintype K] [DecidableEq K]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (ρ : K → ℝ) :
    ((rmpDemandMatrix I tildeP)ᵀ *ᵥ ρ) = Sum.elim (fun _ ↦ 0) (fun kp ↦ ρ kp.1) := by
  ext j; rcases j with a | ⟨k, p⟩
  · simp [Matrix.mulVec, dotProduct]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inr,
      rmpDemandMatrix_apply_inr]
    rw [Fintype.sum_eq_single k (fun k' hk' ↦ by simp [hk'.symm])]; simp

lemma rmpUpperMatrix_transpose_mulVec [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj]
    (tildeP : ∀ k, Finset (I.FeasiblePath k)) (θ : I.Arc → ℝ) :
    ((rmpUpperMatrix I tildeP)ᵀ *ᵥ θ) = Sum.elim (fun a ↦ -θ a) (fun _ ↦ 0) := by
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Sum.elim_inl,
      rmpUpperMatrix_apply_inl]
    rw [Fintype.sum_eq_single a (fun a' ha' ↦ by simp [ha'.symm])]; simp
  · simp [Matrix.mulVec, dotProduct]

variable [Fintype V] [DecidableEq V] [DecidableRel I.graph.Adj] [Fintype K] [DecidableEq K]
  {tildeP : ∀ k, Finset (I.FeasiblePath k)}

lemma rmpMatrix_transpose_mulVec (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ) :
    ((rmpMatrix I tildeP)ᵀ *ᵥ Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) =
      Sum.elim (fun a ↦ (∑ k : K, γ k a) - θ a)
        (fun kp ↦ ρ kp.1 - ∑ a ∈ kp.2.1.1.1.arrows.toFinset, γ kp.1 a) := by
  rw [rmpMatrix_def, LinearProgramming.fromRows_transpose_mulVec,
    LinearProgramming.fromRows_transpose_mulVec, rmpLinkingMatrix_transpose_mulVec,
    rmpDemandMatrix_transpose_mulVec, rmpUpperMatrix_transpose_mulVec]
  ext j; rcases j with a | ⟨k, p⟩
  · simp only [Pi.add_apply, Sum.elim_inl, zero_add, sub_eq_add_neg]
  · dsimp only [Pi.add_apply, Sum.elim_inr]; ring

omit [DecidableEq V] [DecidableEq K] in
lemma rmpRhs_dotProduct (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ) :
    rmpRhs I ⬝ᵥ Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ) =
      (∑ k : K, ρ k) - ∑ a : I.Arc, θ a := by
  rw [rmpRhs_def, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
  simp [dotProduct, sub_eq_add_neg]

/-- Characterization of dual feasibility for the inequality-form RMP. -/
theorem isIneqDualFeasible_rmp_iff (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ) :
    LinearProgramming.IsIneqDualFeasible (rmpMatrix I tildeP) (rmpCost I tildeP)
        (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ↔
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a ≤ I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ reducedCost I γ ρ k p) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, rmpMatrix_transpose_mulVec]; constructor
  · rintro ⟨hle, hnonneg⟩
    refine ⟨fun a ↦ ?_, fun k p hp ↦ ?_, fun k a ↦ hnonneg (.inl (k, a)),
      fun k ↦ hnonneg (.inr (.inl k)), fun a ↦ hnonneg (.inr (.inr a))⟩
    · simpa [rmpCost_inl] using hle (.inl a)
    · have hkp := hle (.inr ⟨k, ⟨p, hp⟩⟩); simp only [Sum.elim_inr, rmpCost_inr] at hkp
      rw [reducedCost_def]; linarith
  · rintro ⟨harc, hrc, hγ, hρ, hθ⟩; refine ⟨?_, ?_⟩
    · rintro (a | ⟨k, p⟩)
      · simpa [rmpCost_inl] using harc a
      · simp only [Sum.elim_inr, rmpCost_inr]
        have hp := hrc k p.1 p.2; rw [reducedCost_def] at hp; linarith
    · rintro (⟨k, a⟩ | (k | a)) <;> [exact hγ k a; exact hρ k; exact hθ a]

/-- **RMP strong LP duality.** Any optimal primal solution to the inequality-form RMP admits optimal
nonnegative dual multipliers `(γ, ρ, θ)` with zero duality gap and nonnegative reduced costs on
`tildeP`. -/
theorem exists_rmp_dual_optimal_of_primal_optimal {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (rmpMatrix I tildeP) (rmpRhs I)
      (rmpCost I tildeP) v) :
    ∃ (γ : K → I.Arc → ℝ) (ρ : K → ℝ) (θ : I.Arc → ℝ),
      LinearProgramming.IsIneqDualOptimal (rmpMatrix I tildeP) (rmpRhs I) (rmpCost I tildeP)
        (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ∧
      (∀ k a, 0 ≤ γ k a) ∧ (∀ k, 0 ≤ ρ k) ∧ (∀ a, 0 ≤ θ a) ∧
      rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a ∧
      (∀ a : I.Arc, (∑ k : K, γ k a) - θ a ≤ I.activationCost a.2.2) ∧
      (∀ k (p : I.FeasiblePath k), p ∈ tildeP k → 0 ≤ reducedCost I γ ρ k p) := by
  obtain ⟨y, hy_opt, hgap⟩ := LinearProgramming.exists_isIneqDualOptimal_of_isIneqPrimalOptimal hv
  let γ : K → I.Arc → ℝ := fun k a ↦ y (.inl (k, a))
  let ρ : K → ℝ := fun k ↦ y (.inr (.inl k))
  let θ : I.Arc → ℝ := fun a ↦ y (.inr (.inr a))
  have hy_eq : Sum.elim (fun ka : K × I.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ) = y := by
    ext i; rcases i with ⟨k, a⟩ | (k | a) <;> rfl
  rw [← hy_eq] at hy_opt hgap
  obtain ⟨harc, hrc, hγ, hρ, hθ⟩ :=
    (isIneqDualFeasible_rmp_iff I γ ρ θ).mp hy_opt.isIneqDualFeasible
  refine ⟨γ, ρ, θ, hy_opt, hγ, hρ, hθ, ?_, harc, hrc⟩; rw [← hgap, rmpRhs_dotProduct]

lemma fullP_rmp_primal_feasible {z' : TauCeti.Assignment I.graph.AdjHom ℝ}
    {x' : ∀ k, I.FeasiblePath k → ℝ} (hLP' : I.IsPathLPFeasible z' x') :
    let fullP : ∀ k, Finset (I.FeasiblePath k) := fun k ↦ I.feasiblePaths k
    let v' : RMPVar I fullP → ℝ := toRMPVec I fullP z' (fun kp ↦ x' kp.1 kp.2.1)
    LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I fullP) (rmpRhs I) v' ∧
      extendRMPFlow I fullP (rmpX I fullP v') = x' ∧
      rmpCost I fullP ⬝ᵥ v' = I.pathObj z' x' := by
  classical intro fullP v'
  have hx_ext : extendRMPFlow I fullP (rmpX I fullP v') = x' := by
    ext k p; simp [v', fullP, I.mem_feasiblePaths k p]
  have hLP_u := (I.isPathLPFeasible_def z' x').mp hLP'
  refine ⟨(isIneqPrimalFeasible_rmp_iff I v').mpr ⟨?_, ?_, fun a ↦ hLP_u.2.2.1 a.2.2,
      fun kp ↦ (hLP_u.2.2.2 kp.1 kp.2.1).1⟩, hx_ext, ?_⟩
  · intro k a
    have hlink := (I.isPathLinking_def z' x').mp hLP_u.1 k a.2.2
    rw [Finset.sum_filter] at hlink
    have hsum :
        (∑ p : {p : I.FeasiblePath k // p ∈ fullP k},
            if a ∈ p.1.1.1.arrows then v' (.inr ⟨k, p⟩) else 0) =
          ∑ p ∈ I.feasiblePaths k, if a ∈ p.1.1.arrows then x' k p else 0 := by
      simp only [v', toRMPVec_inr]
      exact Finset.sum_coe_sort (fullP k) (fun p ↦ if a ∈ p.1.1.arrows then x' k p else 0)
    dsimp only [v']; rw [toRMPVec_inl, hsum]
    exact (Finset.sum_congr rfl fun p _ ↦ by
      by_cases hm : a ∈ p.1.1.arrows <;> simp [hm]).trans_le hlink
  · intro k
    have hdem := (I.isPathDemandMet_def x').mp hLP_u.2.1 k
    have hsum : (∑ p : {p : I.FeasiblePath k // p ∈ fullP k}, v' (.inr ⟨k, p⟩)) =
        ∑ p ∈ I.feasiblePaths k, x' k p := by
      simp only [v', toRMPVec_inr]; exact Finset.sum_coe_sort (fullP k) (fun p ↦ x' k p)
    linarith [hdem, hsum]
  · rw [rmpCost_dotProduct_eq_pathObj, rmpZ_toRMPVec, hx_ext]

/-- **Full-LP lower bound.** When dual multipliers `(γ, ρ, θ)` satisfy `0 ≤ reducedCost I γ ρ k p`
for every feasible path `p` across all commodities, the RMP objective lower-bounds every feasible
solution to the full path-based LP relaxation. -/
theorem rmp_lower_bound_full_lp {v : RMPVar I tildeP → ℝ}
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (rmpMatrix I tildeP) (rmpCost I tildeP)
      (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ reducedCost I γ ρ k p)
    {z' : TauCeti.Assignment I.graph.AdjHom ℝ} {x' : ∀ k, I.FeasiblePath k → ℝ}
    (hLP' : I.IsPathLPFeasible z' x') : rmpCost I tildeP ⬝ᵥ v ≤ I.pathObj z' x' := by
  obtain ⟨hv', _, hobj⟩ := fullP_rmp_primal_feasible I hLP'
  obtain ⟨harc, _, hγ, hρ, hθ⟩ := (isIneqDualFeasible_rmp_iff I γ ρ θ).mp hdual
  have hy_full : LinearProgramming.IsIneqDualFeasible
      (rmpMatrix I (fun k ↦ I.feasiblePaths k)) (rmpCost I (fun k ↦ I.feasiblePaths k))
      (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) :=
    (isIneqDualFeasible_rmp_iff I γ ρ θ).mpr ⟨harc, fun k p _ ↦ hrc k p, hγ, hρ, hθ⟩
  have hwd := LinearProgramming.ineq_weak_duality hv' hy_full
  rw [rmpRhs_dotProduct, ← hgap] at hwd; exact hwd.trans_eq hobj

lemma normalize_rmp_explicit (hc : ∀ k, 0 ≤ I.flowCost k) {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v) :
    let S : K → ℝ := fun k ↦ ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k}, v (.inr ⟨k, p⟩)
    let x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ :=
      fun kp ↦ v (.inr kp) / S kp.1
    (∀ kp, 0 ≤ x_norm kp) ∧ (∀ kp, x_norm kp ≤ v (.inr kp)) ∧
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ rmpCost I tildeP ⬝ᵥ v := by
  classical intro S x_norm
  obtain ⟨hlink, hdem, hz, hx⟩ := (isIneqPrimalFeasible_rmp_iff I v).mp hv
  have hS_pos : ∀ k, 0 < S k := fun k ↦ lt_of_lt_of_le zero_lt_one (hdem k)
  have hx_nonneg : ∀ kp, 0 ≤ x_norm kp := fun kp ↦ div_nonneg (hx kp) (hS_pos kp.1).le
  have hx_le : ∀ kp, x_norm kp ≤ v (.inr kp) := fun kp ↦ div_le_self (hx kp) (hdem kp.1)
  refine ⟨hx_nonneg, hx_le, ?_, ?_⟩
  · rw [I.isPathLPFeasible_def]; refine ⟨?_, ?_, fun _ _ e ↦ hz (I.toArc e), fun k p ↦ ?_⟩
    · rw [I.isPathLinking_def]; intro k u w e; let a : I.Arc := ⟨u, w, e⟩
      have hsub := sum_subtype_tildeP_eq I tildeP k (fun p ↦ a ∈ p.1.1.arrows) (fun _ ↦ 1) x_norm
      simp only [one_mul] at hsub
      rw [Finset.sum_filter] at hsub
      have hsum_le :
          (∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
              if a ∈ p.1.1.1.arrows then x_norm ⟨k, p⟩ else 0) ≤
            ∑ p : {p : I.FeasiblePath k // p ∈ tildeP k},
              if a ∈ p.1.1.1.arrows then v (.inr ⟨k, p⟩) else 0 :=
        Finset.sum_le_sum fun p _ ↦ by
          by_cases hm : a ∈ p.1.1.1.arrows
          · simp [hm, hx_le ⟨k, p⟩]
          · simp [hm]
      rw [Finset.sum_filter, rmpZ_apply, show I.toArc e = a from rfl]
      exact (Finset.sum_congr rfl fun p _ ↦ by
        by_cases hm : a ∈ p.1.1.arrows <;> simp [hm, a]).trans_le
        (hsub.symm.trans_le (hsum_le.trans (hlink k a)))
    · rw [I.isPathDemandMet_def]; intro k
      have hsub := sum_subtype_tildeP_eq I tildeP k (fun _ ↦ True) (fun _ ↦ 1) x_norm
      simp only [one_mul, ite_true, Finset.filter_true] at hsub
      rw [← hsub]; dsimp only [x_norm]; rw [← Finset.sum_div]; exact div_self (hS_pos k).ne'
    · refine ⟨extendRMPFlow_nonneg I tildeP hx_nonneg k p, ?_⟩
      by_cases hp : p ∈ tildeP k
      · rw [extendRMPFlow_of_mem I tildeP x_norm k hp]
        exact div_le_one_of_le₀ (Finset.single_le_sum (f := fun q ↦ v (.inr ⟨k, q⟩))
          (fun q _ ↦ hx ⟨k, q⟩)
          (Finset.mem_univ (⟨p, hp⟩ : {q : I.FeasiblePath k // q ∈ tildeP k}))) (hS_pos k).le
      · rw [extendRMPFlow_of_notMem I tildeP x_norm k hp]; exact zero_le_one
  · rw [← rmpObj_eq_pathObj, rmpCost_dotProduct_eq_rmpObj, rmpObj_def, rmpObj_def]
    exact add_le_add_right (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun p _ ↦
      mul_le_mul_of_nonneg_left (hx_le ⟨k, p⟩) (pathFlowCost_nonneg I hc k p.1)) _

/-- **Normalization of `≥ 1` RMP solutions.** Under nonnegative flow costs, normalizing commodity
flows to sum to `1` yields a feasible path-LP solution of at most the RMP objective cost. -/
theorem ineq_rmp_normalizes_of_nonneg_flowCost (hc : ∀ k, 0 ≤ I.flowCost k)
    {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix I tildeP) (rmpRhs I) v) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      (∀ kp, 0 ≤ x_norm kp) ∧
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ rmpCost I tildeP ⬝ᵥ v :=
  have ⟨hx0, _, hLP, hle⟩ := normalize_rmp_explicit I hc hv
  ⟨_, hx0, hLP, hle⟩

/-- **Exact column generation stopping criterion.** If an optimal RMP solution `v` and dual
multipliers `(γ, ρ, θ)` satisfy `0 ≤ reducedCost I γ ρ k p` for every feasible path `p`, its
normalized zero-extended flow is globally optimal for the full path-based LP relaxation. -/
theorem rmp_stopping_criterion_optimal (hc : ∀ k, 0 ≤ I.flowCost k) {v : RMPVar I tildeP → ℝ}
    (hv : LinearProgramming.IsIneqPrimalOptimal (rmpMatrix I tildeP) (rmpRhs I)
      (rmpCost I tildeP) v)
    {γ : K → I.Arc → ℝ} {ρ : K → ℝ} {θ : I.Arc → ℝ}
    (hdual : LinearProgramming.IsIneqDualFeasible (rmpMatrix I tildeP) (rmpCost I tildeP)
      (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)))
    (hgap : rmpCost I tildeP ⬝ᵥ v = (∑ k : K, ρ k) - ∑ a : I.Arc, θ a)
    (hrc : ∀ k (p : I.FeasiblePath k), 0 ≤ reducedCost I γ ρ k p) :
    ∃ x_norm : (Σ k : K, {p : I.FeasiblePath k // p ∈ tildeP k}) → ℝ,
      I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
      I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = rmpCost I tildeP ⬝ᵥ v ∧
      ∀ z' x', I.IsPathLPFeasible z' x' →
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ≤ I.pathObj z' x' := by
  obtain ⟨x_norm, _, hLP, hobj_le⟩ :=
    ineq_rmp_normalizes_of_nonneg_flowCost I hc hv.isIneqPrimalFeasible
  have heq : I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) =
      rmpCost I tildeP ⬝ᵥ v :=
    le_antisymm hobj_le (rmp_lower_bound_full_lp I hdual hgap hrc hLP)
  exact ⟨x_norm, hLP, heq,
    fun z' x' hLP' ↦ heq.le.trans (rmp_lower_bound_full_lp I hdual hgap hrc hLP')⟩

end RMPDuality

end ReducedCostAndDuality

section Witnesses

private def cgWitnessGraph : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 3) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 1 ∧ v = 2)

private instance : DecidableRel cgWitnessGraph.Adj := fun u v ↦ by
  dsimp [cgWitnessGraph]; infer_instance

private def cgWitnessInstance : NDSRInstance (Fin 4) (Fin 2) Unit where
  graph := cgWitnessGraph
  source k := if k = 0 then 0 else 1
  sink _ := 3
  activationCost u v _ :=
    if u = 0 ∧ v = 1 then 1 else if u = 1 ∧ v = 2 then 1 else 2
  flowCost _ _ _ _ := 1
  weight _ _ u v _ := if u = 1 ∧ v = 2 then 2 else 1
  limit _ _ := 2

private instance : DecidableRel cgWitnessInstance.graph.Adj := fun u v ↦ by
  dsimp [cgWitnessInstance]; infer_instance

private lemma cgw_adj01 : cgWitnessInstance.graph.Adj 0 1 := by
  dsimp [cgWitnessInstance, cgWitnessGraph]; decide
private lemma cgw_adj13 : cgWitnessInstance.graph.Adj 1 3 := by
  dsimp [cgWitnessInstance, cgWitnessGraph]; decide
private lemma cgw_adj02 : cgWitnessInstance.graph.Adj 0 2 := by
  dsimp [cgWitnessInstance, cgWitnessGraph]; decide
private lemma cgw_adj23 : cgWitnessInstance.graph.Adj 2 3 := by
  dsimp [cgWitnessInstance, cgWitnessGraph]; decide
private lemma cgw_adj12 : cgWitnessInstance.graph.Adj 1 2 := by
  dsimp [cgWitnessInstance, cgWitnessGraph]; decide

private def cgwArc01 : cgWitnessInstance.Arc := ⟨0, 1, ⟨cgw_adj01⟩⟩
private def cgwArc13 : cgWitnessInstance.Arc := ⟨1, 3, ⟨cgw_adj13⟩⟩
private def cgwArc02 : cgWitnessInstance.Arc := ⟨0, 2, ⟨cgw_adj02⟩⟩
private def cgwArc23 : cgWitnessInstance.Arc := ⟨2, 3, ⟨cgw_adj23⟩⟩
private def cgwArc12 : cgWitnessInstance.Arc := ⟨1, 2, ⟨cgw_adj12⟩⟩

private def cgwWalk0A : TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨cgw_adj01⟩).cons ⟨cgw_adj13⟩

private def cgwWalk0B : TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 3 :=
  ((TauCeti.ArrowWalk.nil (0 : Fin 4)).cons ⟨cgw_adj02⟩).cons ⟨cgw_adj23⟩

private def cgwWalk1A : TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 1 3 :=
  (TauCeti.ArrowWalk.nil (1 : Fin 4)).cons ⟨cgw_adj13⟩

private def cgwPath0A : cgWitnessInstance.FeasiblePath 0 :=
  ⟨⟨(rfl : cgWitnessInstance.source 0 = 0) ▸ (rfl : cgWitnessInstance.sink 0 = 3) ▸ cgwWalk0A, by
      change cgwWalk0A.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, cgwWalk0A, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (cgWitnessInstance.weight 0 _) cgwWalk0A ≤ 2
      simp [cgwWalk0A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]; norm_num⟩

private def cgwPath0B : cgWitnessInstance.FeasiblePath 0 :=
  ⟨⟨(rfl : cgWitnessInstance.source 0 = 0) ▸ (rfl : cgWitnessInstance.sink 0 = 3) ▸ cgwWalk0B, by
      change cgwWalk0B.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, cgwWalk0B, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (cgWitnessInstance.weight 0 _) cgwWalk0B ≤ 2
      simp [cgwWalk0B, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]; norm_num⟩

private def cgwPath1A : cgWitnessInstance.FeasiblePath 1 :=
  ⟨⟨(rfl : cgWitnessInstance.source 1 = 1) ▸ (rfl : cgWitnessInstance.sink 1 = 3) ▸ cgwWalk1A, by
      change cgwWalk1A.IsPath
      rw [TauCeti.ArrowWalk.isPath_def, cgwWalk1A, TauCeti.ArrowWalk.vertices_cons,
        TauCeti.ArrowWalk.vertices_nil]; decide⟩,
    fun _ ↦ by
      change TauCeti.walkCost (cgWitnessInstance.weight 1 _) cgwWalk1A ≤ 2
      simp [cgwWalk1A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]⟩

private lemma cgw_arc_cases (a : cgWitnessInstance.Arc) :
    a = cgwArc01 ∨ a = cgwArc13 ∨ a = cgwArc02 ∨ a = cgwArc23 ∨ a = cgwArc12 := by
  rcases a with ⟨u, w, e⟩; have h := e.down
  fin_cases u <;> fin_cases w <;> simp [cgWitnessInstance, cgWitnessGraph] at h
  · exact .inl (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))))
  · exact .inr (.inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))))))
  · exact .inr (.inr (.inr (.inr (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))))
  · exact .inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))
  · exact .inr (.inr (.inr (.inl (Sigma.ext rfl (heq_of_eq
      (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))))))))

private lemma cgw_walkCost_nonneg {k : Fin 2} {s t : Fin 4}
    (w : TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom s t) :
    0 ≤ TauCeti.walkCost (cgWitnessInstance.weight k ()) w := by
  rw [TauCeti.walkCost_def]
  exact List.sum_nonneg fun x hx ↦ by
    rw [List.mem_map] at hx; obtain ⟨a, _, rfl⟩ := hx
    dsimp [cgWitnessInstance]; split_ifs <;> norm_num

private lemma cgw_path0_cases (p : cgWitnessInstance.FeasiblePath 0) :
    p = cgwPath0A ∨ p = cgwPath0B := by
  obtain ⟨⟨w, hw⟩, hfeas⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 u at q
    change cgWitnessInstance.graph.AdjHom u 3 at e
    have hu : u = 1 ∨ u = 2 := by
      have hed := e.down; fin_cases u <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
    rcases hu with rfl | rfl
    · left; ext1; ext1; cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 y at q'
        change cgWitnessInstance.graph.AdjHom y 1 at e'
        have hy : y = 0 := by
          have hed := e'.down; fin_cases y <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
        subst hy
        have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q', hw.of_cons.of_cons⟩)
        subst hnil; have he' : e' = ⟨cgw_adj01⟩ := Subsingleton.elim _ _
        have he : e = ⟨cgw_adj13⟩ := Subsingleton.elim _ _; subst he'; subst he; rfl
    · cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 y at q'
        change cgWitnessInstance.graph.AdjHom y 2 at e'
        have hy : y = 0 ∨ y = 1 := by
          have hed := e'.down; fin_cases y <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
        rcases hy with rfl | rfl
        · right; ext1; ext1
          have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q', hw.of_cons.of_cons⟩)
          subst hnil; have he' : e' = ⟨cgw_adj02⟩ := Subsingleton.elim _ _
          have he : e = ⟨cgw_adj23⟩ := Subsingleton.elim _ _; subst he'; subst he; rfl
        · exfalso; cases q' with
          | @cons z _ q'' e'' =>
            change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 0 z at q''
            change cgWitnessInstance.graph.AdjHom z 1 at e''
            have hz : z = 0 := by
              have hed := e''.down
              fin_cases z <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
            subst hz; have hm := hfeas ()
            change TauCeti.walkCost (cgWitnessInstance.weight 0 ())
              (((TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons q'' e'') e').cons e)) ≤ 2 at hm
            rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons, TauCeti.walkCost_cons] at hm
            have hwt := cgw_walkCost_nonneg (k := 0) q''
            dsimp [cgWitnessInstance] at hm hwt; linarith

private lemma cgw_path1_unique (p : cgWitnessInstance.FeasiblePath 1) : p = cgwPath1A := by
  obtain ⟨⟨w, hw⟩, hfeas⟩ := p
  cases w with
  | @cons u _ q e =>
    change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 1 u at q
    change cgWitnessInstance.graph.AdjHom u 3 at e
    have hu : u = 1 ∨ u = 2 := by
      have hed := e.down; fin_cases u <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
    rcases hu with rfl | rfl
    · ext1; ext1
      have hnil := congrArg Subtype.val (TauCeti.SimplePath.eq_nil ⟨q, hw.of_cons⟩)
      subst hnil; have he : e = ⟨cgw_adj13⟩ := Subsingleton.elim _ _; subst he; rfl
    · exfalso; cases q with
      | @cons y _ q' e' =>
        change TauCeti.ArrowWalk cgWitnessInstance.graph.AdjHom 1 y at q'
        change cgWitnessInstance.graph.AdjHom y 2 at e'
        have hy : y = 0 ∨ y = 1 := by
          have hed := e'.down; fin_cases y <;> simp [cgWitnessInstance, cgWitnessGraph] at hed ⊢
        rcases hy with rfl | rfl
        · exfalso; cases q' with
          | @cons z _ q'' e'' =>
            have hed := e''.down; fin_cases z <;> simp [cgWitnessInstance, cgWitnessGraph] at hed
        · have hm := hfeas ()
          change TauCeti.walkCost (cgWitnessInstance.weight 1 ())
            ((TauCeti.ArrowWalk.cons q' e').cons e) ≤ 2 at hm
          rw [TauCeti.walkCost_cons, TauCeti.walkCost_cons] at hm
          have hwt := cgw_walkCost_nonneg (k := 1) q'
          dsimp [cgWitnessInstance] at hm hwt; linarith

private lemma cgw_activation_cost_sum (z : TauCeti.Assignment cgWitnessInstance.graph.AdjHom ℝ) :
    TauCeti.assignmentCost cgWitnessInstance.activationCost z =
      z ⟨cgw_adj01⟩ + 2 * z ⟨cgw_adj13⟩ + 2 * z ⟨cgw_adj02⟩ + 2 * z ⟨cgw_adj23⟩ +
        z ⟨cgw_adj12⟩ := by
  classical
  rw [TauCeti.assignmentCost_def, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four,
    Fin.sum_univ_four, Fin.sum_univ_four]
  have hz : ∀ (u v : Fin 4) (h : ¬cgWitnessInstance.graph.Adj u v),
      (∑ e : cgWitnessInstance.graph.AdjHom u v, z e • cgWitnessInstance.activationCost e) = 0 :=
    fun u v h ↦ Finset.sum_eq_zero fun e _ ↦ False.elim (h e.down)
  rw [hz 0 0 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 0 3 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 1 0 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 1 1 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 2 0 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 2 1 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 2 2 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 3 0 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 3 1 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 3 2 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    hz 3 3 (by dsimp [cgWitnessInstance, cgWitnessGraph]; decide),
    Fintype.sum_eq_single ⟨cgw_adj01⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨cgw_adj02⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨cgw_adj12⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨cgw_adj13⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _))),
    Fintype.sum_eq_single ⟨cgw_adj23⟩ (fun e he ↦ False.elim (he (Subsingleton.elim _ _)))]
  simp [cgWitnessInstance, smul_eq_mul]; ring

/-- Non-degenerate 4-vertex, 2-commodity, 1-metric witness confirming joint satisfiability of
`rmp_stopping_criterion_optimal` on a proper path subset `tildeP 0 ⊂ feasiblePaths 0` (excluding
an ungenerated path `cgwPath0B` as well as metric-infeasible paths through `1 → 2`) with shared arc
`1 → 3`, positive flow costs, and positive weights. -/
theorem rmp_stopping_criterion_witness :
    ∃ (I : NDSRInstance (Fin 4) (Fin 2) Unit) (_ : DecidableRel I.graph.Adj)
      (tildeP : ∀ k, Finset (I.FeasiblePath k)) (v : RMPVar I tildeP → ℝ)
      (γ : Fin 2 → I.Arc → ℝ) (ρ : Fin 2 → ℝ) (θ : I.Arc → ℝ),
      (∀ k, 0 ≤ I.flowCost k) ∧ (tildeP 0 ⊂ I.feasiblePaths 0) ∧
      LinearProgramming.IsIneqPrimalOptimal (rmpMatrix I tildeP) (rmpRhs I) (rmpCost I tildeP) v ∧
      LinearProgramming.IsIneqDualOptimal (rmpMatrix I tildeP) (rmpRhs I) (rmpCost I tildeP)
        (Sum.elim (fun ka ↦ γ ka.1 ka.2) (Sum.elim ρ θ)) ∧
      (∀ k (p : I.FeasiblePath k), 0 ≤ reducedCost I γ ρ k p) ∧
      (∃ x_norm, I.IsPathLPFeasible (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) ∧
        I.pathObj (rmpZ I tildeP v) (extendRMPFlow I tildeP x_norm) = 6 ∧
        ∀ z' x', I.IsPathLPFeasible z' x' → 6 ≤ I.pathObj z' x') := by
  classical
  let tildeP : ∀ k : Fin 2, Finset (cgWitnessInstance.FeasiblePath k) := fun k ↦ match k with
    | 0 => {cgwPath0A} | 1 => {cgwPath1A}
  have hne_0AB : cgwPath0A ≠ cgwPath0B := fun h ↦ by
    have hv := congrArg (fun p : cgWitnessInstance.FeasiblePath 0 ↦ p.1.1.vertices) h
    change cgwWalk0A.vertices = cgwWalk0B.vertices at hv
    simp [cgwWalk0A, cgwWalk0B] at hv
  have hssub : tildeP 0 ⊂ cgWitnessInstance.feasiblePaths 0 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨fun p _ ↦ cgWitnessInstance.mem_feasiblePaths 0 p, fun h ↦ by
      have hm := h ▸ cgWitnessInstance.mem_feasiblePaths 0 cgwPath0B
      exact hne_0AB (Finset.mem_singleton.mp hm).symm⟩
  let v : RMPVar cgWitnessInstance tildeP → ℝ := fun j ↦ match j with
    | .inl a => if a = cgwArc01 ∨ a = cgwArc13 then 1 else 0 | .inr _ => 1
  let γ : Fin 2 → cgWitnessInstance.Arc → ℝ := fun k a ↦ match k with
    | 0 => if a = cgwArc01 ∨ a = cgwArc13 then 1
           else if a = cgwArc02 ∨ a = cgwArc23 then 2 else 0
    | 1 => if a = cgwArc13 then 1 else 0
  let ρ : Fin 2 → ℝ := fun k ↦ match k with | 0 => 4 | 1 => 2
  let θ : cgWitnessInstance.Arc → ℝ := fun _ ↦ 0
  have hp0A_arr : cgwPath0A.1.1.arrows = [cgwArc01, cgwArc13] := by
    change cgwWalk0A.arrows = [cgwArc01, cgwArc13]
    rw [cgwWalk0A, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil]; rfl
  have hp0B_arr : cgwPath0B.1.1.arrows = [cgwArc02, cgwArc23] := by
    change cgwWalk0B.arrows = [cgwArc02, cgwArc23]
    rw [cgwWalk0B, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil]; rfl
  have hp1A_arr : cgwPath1A.1.1.arrows = [cgwArc13] := by
    change cgwWalk1A.arrows = [cgwArc13]
    rw [cgwWalk1A, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil]; rfl
  have hfc0A : cgWitnessInstance.pathFlowCost 0 cgwPath0A = 2 := by
    rw [cgWitnessInstance.pathFlowCost_def]
    change TauCeti.walkCost (cgWitnessInstance.flowCost 0) cgwWalk0A = 2
    simp [cgwWalk0A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]; norm_num
  have hfc0B : cgWitnessInstance.pathFlowCost 0 cgwPath0B = 2 := by
    rw [cgWitnessInstance.pathFlowCost_def]
    change TauCeti.walkCost (cgWitnessInstance.flowCost 0) cgwWalk0B = 2
    simp [cgwWalk0B, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]; norm_num
  have hfc1A : cgWitnessInstance.pathFlowCost 1 cgwPath1A = 1 := by
    rw [cgWitnessInstance.pathFlowCost_def]
    change TauCeti.walkCost (cgWitnessInstance.flowCost 1) cgwWalk1A = 1
    simp [cgwWalk1A, TauCeti.walkCost_cons, TauCeti.walkCost_nil, cgWitnessInstance]
  have hv_feas : LinearProgramming.IsIneqPrimalFeasible (rmpMatrix cgWitnessInstance tildeP)
      (rmpRhs cgWitnessInstance) v := by
    refine (isIneqPrimalFeasible_rmp_iff cgWitnessInstance v).mpr ⟨?_, ?_, ?_, ?_⟩
    · intro k a
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [Fintype.sum_eq_single ⟨cgwPath0A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
        dsimp [v]; rw [hp0A_arr]
        rcases cgw_arc_cases a with rfl | rfl | rfl | rfl | rfl <;>
          simp [cgwArc01, cgwArc13, cgwArc02, cgwArc23, cgwArc12]
      · rw [Fintype.sum_eq_single ⟨cgwPath1A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
        dsimp [v]; rw [hp1A_arr]
        rcases cgw_arc_cases a with rfl | rfl | rfl | rfl | rfl <;>
          simp [cgwArc01, cgwArc13, cgwArc02, cgwArc23, cgwArc12]
    · intro k
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · rw [Fintype.sum_eq_single ⟨cgwPath0A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
      · rw [Fintype.sum_eq_single ⟨cgwPath1A, Finset.mem_singleton_self _⟩
          (fun p hp ↦ False.elim (hp (Subsingleton.elim _ _)))]
    · intro a; constructor <;> (dsimp [v]; split_ifs <;> norm_num)
    · intro ⟨_, _⟩; dsimp [v]; norm_num
  have hne01_13 : cgwArc01 ≠ cgwArc13 := fun h ↦ by
    have := congrArg Sigma.fst h; simp [cgwArc01, cgwArc13] at this
  have hne02_23 : cgwArc02 ≠ cgwArc23 := fun h ↦ by
    have := congrArg Sigma.fst h; simp [cgwArc02, cgwArc23] at this
  have hrc_all : ∀ k (p : cgWitnessInstance.FeasiblePath k),
      0 ≤ reducedCost cgWitnessInstance γ ρ k p := by
    intro k p
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    rcases hk with rfl | rfl
    · rcases cgw_path0_cases p with rfl | rfl
      · rw [reducedCost_def, hfc0A, hp0A_arr, sum_toFinset_eq_map_sum _
          (List.nodup_cons.mpr ⟨by simp [hne01_13], List.nodup_singleton _⟩)]
        simp [γ, ρ]; norm_num
      · rw [reducedCost_def, hfc0B, hp0B_arr, sum_toFinset_eq_map_sum _
          (List.nodup_cons.mpr ⟨by simp [hne02_23], List.nodup_singleton _⟩)]
        simp [γ, ρ, cgwArc01, cgwArc13, cgwArc02, cgwArc23]; norm_num
    · rw [cgw_path1_unique p, reducedCost_def, hfc1A, hp1A_arr,
        sum_toFinset_eq_map_sum _ (List.nodup_singleton _)]
      simp [γ, ρ]; norm_num
  let y := Sum.elim (fun ka : Fin 2 × cgWitnessInstance.Arc ↦ γ ka.1 ka.2) (Sum.elim ρ θ)
  have hy_feas : LinearProgramming.IsIneqDualFeasible (rmpMatrix cgWitnessInstance tildeP)
      (rmpCost cgWitnessInstance tildeP) y := by
    refine (isIneqDualFeasible_rmp_iff cgWitnessInstance γ ρ θ).mpr
      ⟨?_, fun k p _ ↦ hrc_all k p, ?_, fun k ↦ by fin_cases k <;> norm_num [ρ], fun _ ↦ le_rfl⟩
    · intro a; rw [Fin.sum_univ_two]; simp only [θ, sub_zero]
      rcases cgw_arc_cases a with rfl | rfl | rfl | rfl | rfl <;>
        simp [cgWitnessInstance, γ, cgwArc01, cgwArc13, cgwArc02, cgwArc23, cgwArc12]; norm_num
    · intro k a; fin_cases k <;> dsimp [γ] <;> split_ifs <;> norm_num
  have hdual_val : rmpRhs cgWitnessInstance ⬝ᵥ y = 6 := by
    dsimp [y]; rw [rmpRhs_dotProduct, Fin.sum_univ_two]; simp [ρ, θ]; norm_num
  have hprimal_val : rmpCost cgWitnessInstance tildeP ⬝ᵥ v = 6 := by
    rw [rmpCost_dotProduct_eq_pathObj, cgWitnessInstance.pathObj_def, cgw_activation_cost_sum,
      Fin.sum_univ_two]
    have hs0 : ∑ p ∈ cgWitnessInstance.feasiblePaths 0,
        cgWitnessInstance.pathFlowCost 0 p * extendRMPFlow cgWitnessInstance tildeP
          (rmpX cgWitnessInstance tildeP v) 0 p = 2 := by
      rw [Finset.sum_eq_single cgwPath0A]
      · rw [extendRMPFlow_of_mem _ _ _ 0 (Finset.mem_singleton_self _), hfc0A]; simp [v]
      · intro p _ hp
        have hn : p ∉ tildeP 0 := by simpa [tildeP] using hp
        rw [extendRMPFlow_of_notMem _ _ _ 0 hn, mul_zero]
      · intro hm; exact False.elim (hm (cgWitnessInstance.mem_feasiblePaths 0 _))
    have hs1 : ∑ p ∈ cgWitnessInstance.feasiblePaths 1,
        cgWitnessInstance.pathFlowCost 1 p * extendRMPFlow cgWitnessInstance tildeP
          (rmpX cgWitnessInstance tildeP v) 1 p = 1 := by
      rw [Finset.sum_eq_single cgwPath1A]
      · rw [extendRMPFlow_of_mem _ _ _ 1 (Finset.mem_singleton_self _), hfc1A]; simp [v]
      · intro p _ hp; exact False.elim (hp (cgw_path1_unique p))
      · intro hm; exact False.elim (hm (cgWitnessInstance.mem_feasiblePaths 1 _))
    rw [hs0, hs1]
    simp only [rmpZ_apply, NDSRInstance.toArc_def, v, cgwArc01, cgwArc13]; norm_num
  have hgap : rmpCost cgWitnessInstance tildeP ⬝ᵥ v = rmpRhs cgWitnessInstance ⬝ᵥ y := by
    rw [hprimal_val, hdual_val]
  have hv_opt : LinearProgramming.IsIneqPrimalOptimal (rmpMatrix cgWitnessInstance tildeP)
      (rmpRhs cgWitnessInstance) (rmpCost cgWitnessInstance tildeP) v :=
    (LinearProgramming.isIneqPrimalOptimal_iff).mpr
      ⟨hv_feas, fun _ hv' ↦ hgap.trans_le (LinearProgramming.ineq_weak_duality hv' hy_feas)⟩
  have hy_opt : LinearProgramming.IsIneqDualOptimal (rmpMatrix cgWitnessInstance tildeP)
      (rmpRhs cgWitnessInstance) (rmpCost cgWitnessInstance tildeP) y :=
    (LinearProgramming.isIneqDualOptimal_iff).mpr
      ⟨hy_feas, fun _ hy' ↦ (LinearProgramming.ineq_weak_duality hv_feas hy').trans_eq hgap⟩
  have hc0 : ∀ k, 0 ≤ cgWitnessInstance.flowCost k := fun _ _ _ _ ↦ zero_le_one
  obtain ⟨x_norm, hLP, hobj_eq, hmin⟩ := rmp_stopping_criterion_optimal cgWitnessInstance hc0 hv_opt
    hy_feas (hprimal_val.trans (by rw [← hdual_val, rmpRhs_dotProduct])) hrc_all
  refine ⟨cgWitnessInstance, inferInstance, tildeP, v, γ, ρ, θ, hc0, hssub, hv_opt, hy_opt,
    hrc_all, x_norm, hLP, hobj_eq.trans hprimal_val, fun z' x' hLP' ↦ ?_⟩
  have hle := hmin z' x' hLP'; linarith [hobj_eq, hprimal_val]

end Witnesses

end Papers.arxiv_2107_01101
