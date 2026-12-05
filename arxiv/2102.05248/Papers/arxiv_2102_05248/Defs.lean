module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hemanshu Kaul, Adam Rumpf, "A linear input
   dependence model for interdependent networks", arXiv:2102.05248 (arXiv:2102.05248v2),
   https://arxiv.org/abs/2102.05248, DOI: https://doi.org/10.1016/j.ejor.2022.01.020. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Directed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Input Dependence Model (`LIDM`) and Block Matrix Form (`LIDM-B`)

Foundational carrier definitions, incidence and linking matrices, and primal feasibility
equivalences for the minimum-cost network flow problem with linear interdependencies (`MCNFLI`)
from Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*,
`arXiv:2102.05248v2` (*European Journal of Operational Research* 302(2):781–797, 2022),
formalized under standard Lean axioms:

- `LidNetwork`: finite directed flow network on `DirectedMultigraph V E` with balanced node
  supplies `supply`, arc unit costs `cost`, nonnegative extended-real arc capacities
  `cap : E → WithTop ℝ` (`u_{ij} ∈ [0, ∞]`), and pairwise arc-to-arc linear interdependencies `I`
  whose participating parent and child arcs are pairwise disjoint and satisfy
  `0 ≤ alpha t * x + beta t` for all `x ∈ [0, cap (parent t)]`.
- Interdependent/independent arc and variable predicates (`IsParentArc`, `IsChildArc`,
  `IsInterdepArc`, `IsIndepArc`, `IsInterdepVar`, `IsIndepVar`) and linking coefficient
  `linkCoeff` (`\hat{a}_{ij}`).
- Node–arc incidence matrix `incMatrix` (`\mathbf{\hat{A}}`), linking matrix `linkingMatrix`
  (`\mathbf{\hat{Q}}`), block constraint matrix `constraintMatrix` (`\mathbf{A}`), right-hand side
  `rhs`, extended cost `extCost`, and objective functional `obj`.
- Primal feasibility predicates `IsLidFeasible` and `IsLidBFeasible` together with their exact
  slack-projection equivalence `isLidFeasible_iff_exists_isLidBFeasible`.

## Main declarations

- `Papers.«arxiv-2102.05248».LidNetwork`, `Papers.«arxiv-2102.05248».Var`,
  `Papers.«arxiv-2102.05248».LidNetwork.finCap`,
  `Papers.«arxiv-2102.05248».LidNetwork.linkCoeff`.
- `Papers.«arxiv-2102.05248».LidNetwork.incMatrix`,
  `Papers.«arxiv-2102.05248».LidNetwork.linkingMatrix`,
  `Papers.«arxiv-2102.05248».LidNetwork.constraintMatrix`.
- `Papers.«arxiv-2102.05248».LidNetwork.IsLidFeasible`,
  `Papers.«arxiv-2102.05248».LidNetwork.IsLidBFeasible`,
  `Papers.«arxiv-2102.05248».LidNetwork.isLidFeasible_iff_exists_isLidBFeasible`.

## Source correspondence

- `sec_formulation.tex` (`\label{sec:formulation}`, eqs. `\ref{eqn:mcnfliobjective}`–
  `\ref{eqn:mcnflilinking}`): `LidNetwork`, `LidNetwork.obj`, `LidNetwork.IsLidFeasible`.
- `sec_structure.tex` (`\label{sec:structure}`, `\label{subsec:notation}`, eqs.
  `\ref{eqn:mcnflilinking2}`, `\ref{eqn:matobjective}`–`\ref{eqn:matlowerslack}`): `Var`,
  `LidNetwork.IsParentArc`, `LidNetwork.IsChildArc`, `LidNetwork.IsInterdepArc`,
  `LidNetwork.IsIndepArc`, `LidNetwork.IsInterdepVar`, `LidNetwork.IsIndepVar`,
  `LidNetwork.linkCoeff`, `LidNetwork.incMatrix`, `LidNetwork.linkingMatrix`,
  `LidNetwork.constraintMatrix`, `LidNetwork.rhs`, `LidNetwork.extCost`,
  `LidNetwork.IsLidBFeasible`, `LidNetwork.isLidFeasible_iff_exists_isLidBFeasible`.

## Formalization notes

None in this module (the inverted capacity ratio in `sec_formulation.tex`, line 18 is treated in
`Papers.«arxiv-2102.05248».BidModel` and `README.md#formalization-notes`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix

namespace Papers.arxiv_2102_05248

/-! ### 1. Linear Input Dependence Network Carrier (`LidNetwork`) -/

/-- A directed flow network equipped with arc-to-arc linear input dependencies.
Vertices `V`, arcs `E`, and interdependencies `I` are finite types. Each arc `e : E` has source
`graph.src e`, target `graph.tgt e`, unit cost `cost e`, and upper capacity `cap e ∈ [0, ∞]`
represented in `WithTop ℝ`. Each interdependence `t : I` links a parent arc `parent t` to a child
arc `child t` via `x (child t) ≤ alpha t * x (parent t) + beta t`, with all participating parent
and child arcs pairwise disjoint and `0 ≤ alpha t * x + beta t` across `[0, cap (parent t)]`. -/
@[ext]
structure LidNetwork (V E I : Type*) [Fintype V] [Fintype E] [Fintype I] where
  /-- Underlying directed multigraph `(V, E)`. -/
  graph : DirectedMultigraph V E
  /-- Supply (`> 0`), demand (`< 0`), or transshipment (`= 0`) value at each node. -/
  supply : V → ℝ
  /-- Balanced total supply across all nodes: `∑ i : V, supply i = 0`. -/
  sum_supply_eq_zero : ∑ i : V, supply i = 0
  /-- Unit flow cost on each arc. -/
  cost : E → ℝ
  /-- Upper capacity bound `u_e ∈ [0, ∞]` on each arc (`⊤` denotes infinite capacity). -/
  cap : E → WithTop ℝ
  /-- Nonnegativity of arc capacities. -/
  cap_nonneg : ∀ e : E, 0 ≤ cap e
  /-- Parent arc of each interdependence. -/
  parent : I → E
  /-- Child arc of each interdependence. -/
  child : I → E
  /-- Distinct interdependencies have distinct parent arcs. -/
  parent_injective : Function.Injective parent
  /-- Distinct interdependencies have distinct child arcs. -/
  child_injective : Function.Injective child
  /-- No arc is simultaneously a parent and a child. -/
  parent_ne_child : ∀ t₁ t₂ : I, parent t₁ ≠ child t₂
  /-- Linear slope `α_t` of interdependence `t`. -/
  alpha : I → ℝ
  /-- Linear intercept `β_t` of interdependence `t`. -/
  beta : I → ℝ
  /-- Nonnegativity of `α_t x + β_t` for every admissible parent flow `x ∈ [0, cap (parent t)]`. -/
  bound_nonneg :
    ∀ (t : I) (x : ℝ), 0 ≤ x → (x : WithTop ℝ) ≤ cap (parent t) → 0 ≤ alpha t * x + beta t

/-- Variable index type of the block-matrix form `LIDM-B`: either an arc flow variable
`Sum.inl e` (`e : E`) or a slack variable `Sum.inr t` (`t : I`). -/
abbrev Var (E I : Type*) := E ⊕ I

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-- Finite real capacity extracted from `N.cap e` (defaulting to `0` when `N.cap e = ⊤`).
Whenever `N.cap e ≠ ⊤`, `(N.finCap e : WithTop ℝ) = N.cap e`. -/
def finCap (N : LidNetwork V E I) (e : E) : ℝ :=
  (N.cap e).untopD 0

theorem finCap_def (N : LidNetwork V E I) (e : E) :
    N.finCap e = (N.cap e).untopD 0 := by rfl

@[simp]
theorem finCap_of_cap_eq_coe {N : LidNetwork V E I} {e : E} {u : ℝ} (h : N.cap e = u) :
    N.finCap e = u := by
  rw [finCap_def, h, WithTop.untopD_coe]

@[simp]
theorem finCap_of_cap_eq_top {N : LidNetwork V E I} {e : E} (h : N.cap e = ⊤) :
    N.finCap e = 0 := by
  rw [finCap_def, h, WithTop.untopD_top]

/-- Coercing `N.finCap e` back to `WithTop ℝ` recovers `N.cap e` whenever `N.cap e ≠ ⊤`. -/
theorem coe_finCap_of_ne_top {N : LidNetwork V E I} {e : E} (h : N.cap e ≠ ⊤) :
    (N.finCap e : WithTop ℝ) = N.cap e := by
  rw [finCap_def]
  cases hc : N.cap e with
  | top => exact absurd hc h
  | coe _ => rfl

/-- Positive extracted capacity implies finite extended-real capacity `N.cap e ≠ ⊤`. -/
theorem cap_ne_top_of_finCap_pos {N : LidNetwork V E I} {e : E} (h : 0 < N.finCap e) :
    N.cap e ≠ ⊤ := by
  intro htop
  rw [N.finCap_of_cap_eq_top htop] at h
  exact lt_irrefl 0 h

/-- Extracted finite capacity `N.finCap e` is always nonnegative. -/
theorem finCap_nonneg (N : LidNetwork V E I) (e : E) : 0 ≤ N.finCap e := by
  rw [finCap_def]
  cases hc : N.cap e with
  | top => simp
  | coe u =>
    have h0 : ((0 : ℝ) : WithTop ℝ) ≤ (u : WithTop ℝ) := hc ▸ N.cap_nonneg e
    simpa using WithTop.coe_le_coe.mp h0

/-- For any finite-capacity arc `N.cap e ≠ ⊤`, `(x : WithTop ℝ) ≤ N.cap e ↔ x ≤ N.finCap e`. -/
theorem coe_le_cap_iff_of_ne_top {N : LidNetwork V E I} {e : E} (h : N.cap e ≠ ⊤) (x : ℝ) :
    (x : WithTop ℝ) ≤ N.cap e ↔ x ≤ N.finCap e := by
  rw [← N.coe_finCap_of_ne_top h, WithTop.coe_le_coe]

/-! ### 2. Interdependent / Independent Classification and Linking Coefficients -/

/-- An arc `e` is a parent arc if `e = N.parent t` for some interdependence `t`. -/
def IsParentArc (N : LidNetwork V E I) (e : E) : Prop :=
  ∃ t : I, N.parent t = e

theorem isParentArc_def (N : LidNetwork V E I) (e : E) :
    N.IsParentArc e = ∃ t : I, N.parent t = e := by rfl

@[simp, grind =]
theorem isParentArc_iff (N : LidNetwork V E I) (e : E) :
    N.IsParentArc e ↔ ∃ t : I, N.parent t = e := by rfl

/-- An arc `e` is a child arc if `e = N.child t` for some interdependence `t`. -/
def IsChildArc (N : LidNetwork V E I) (e : E) : Prop :=
  ∃ t : I, N.child t = e

theorem isChildArc_def (N : LidNetwork V E I) (e : E) :
    N.IsChildArc e = ∃ t : I, N.child t = e := by rfl

@[simp, grind =]
theorem isChildArc_iff (N : LidNetwork V E I) (e : E) :
    N.IsChildArc e ↔ ∃ t : I, N.child t = e := by rfl

/-- An arc `e` is interdependent if it is either a parent arc or a child arc. -/
def IsInterdepArc (N : LidNetwork V E I) (e : E) : Prop :=
  N.IsParentArc e ∨ N.IsChildArc e

theorem isInterdepArc_def (N : LidNetwork V E I) (e : E) :
    N.IsInterdepArc e = (N.IsParentArc e ∨ N.IsChildArc e) := by rfl

@[simp, grind =]
theorem isInterdepArc_iff (N : LidNetwork V E I) (e : E) :
    N.IsInterdepArc e ↔ N.IsParentArc e ∨ N.IsChildArc e := by rfl

/-- An arc `e` is independent if it is neither a parent arc nor a child arc. -/
def IsIndepArc (N : LidNetwork V E I) (e : E) : Prop :=
  ¬ N.IsInterdepArc e

theorem isIndepArc_def (N : LidNetwork V E I) (e : E) :
    N.IsIndepArc e = ¬ N.IsInterdepArc e := by rfl

@[simp, grind =]
theorem isIndepArc_iff (N : LidNetwork V E I) (e : E) :
    N.IsIndepArc e ↔ ¬ N.IsInterdepArc e := by rfl

/-- A variable `v : Var E I` is interdependent if it is either an interdependent arc or a slack
variable. -/
def IsInterdepVar (N : LidNetwork V E I) : Var E I → Prop
  | .inl e => N.IsInterdepArc e
  | .inr _ => True

@[simp, grind =]
theorem isInterdepVar_inl (N : LidNetwork V E I) (e : E) :
    N.IsInterdepVar (.inl e) ↔ N.IsInterdepArc e := by rfl

@[simp]
theorem isInterdepVar_inr (N : LidNetwork V E I) (t : I) :
    N.IsInterdepVar (.inr t) := by trivial

/-- A variable `v : Var E I` is independent if it is an independent arc. -/
def IsIndepVar (N : LidNetwork V E I) (v : Var E I) : Prop :=
  ¬ N.IsInterdepVar v

@[simp, grind =]
theorem isIndepVar_inl (N : LidNetwork V E I) (e : E) :
    N.IsIndepVar (.inl e) ↔ N.IsIndepArc e := by
  simp [IsIndepVar]

@[simp]
theorem isIndepVar_inr (N : LidNetwork V E I) (t : I) :
    ¬ N.IsIndepVar (.inr t) := by
  simp [IsIndepVar]

/-- No arc is simultaneously a parent arc and a child arc. -/
theorem not_isChildArc_of_isParentArc (N : LidNetwork V E I) {e : E} (hp : N.IsParentArc e) :
    ¬ N.IsChildArc e := by
  rw [isParentArc_iff] at hp
  rw [isChildArc_iff]
  rintro ⟨t₂, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hp
  exact N.parent_ne_child t₁ t₂ ht₁

/-- Every parent arc is interdependent. -/
theorem isInterdepArc_parent (N : LidNetwork V E I) (t : I) :
    N.IsInterdepArc (N.parent t) := by
  rw [isInterdepArc_iff, isParentArc_iff]
  exact .inl ⟨t, rfl⟩

/-- Every child arc is interdependent. -/
theorem isInterdepArc_child (N : LidNetwork V E I) (t : I) :
    N.IsInterdepArc (N.child t) := by
  rw [isInterdepArc_iff, isChildArc_iff]
  exact .inr ⟨t, rfl⟩

/-- Linking coefficient `\hat{a}_e` of an arc `e` in its unique linking equation
`x (child t) - α_t x (parent t) + s_t = β_t`: equals `-α_t` if `e = parent t`, `1` if
`e = child t`, and `0` if `e` is independent. -/
noncomputable def linkCoeff (N : LidNetwork V E I) (e : E) : ℝ := by
  classical
  exact if h : ∃ t : I, N.parent t = e then -N.alpha h.choose
    else if ∃ t : I, N.child t = e then 1 else 0

@[simp, grind =]
theorem linkCoeff_parent (N : LidNetwork V E I) (t : I) :
    N.linkCoeff (N.parent t) = -N.alpha t := by
  classical
  have h : ∃ t' : I, N.parent t' = N.parent t := ⟨t, rfl⟩
  simp only [linkCoeff, h, ↓reduceDIte]
  rw [N.parent_injective h.choose_spec]

@[simp, grind =]
theorem linkCoeff_child (N : LidNetwork V E I) (t : I) :
    N.linkCoeff (N.child t) = 1 := by
  classical
  have hp : ¬ ∃ t' : I, N.parent t' = N.child t := fun ⟨t', ht'⟩ ↦ N.parent_ne_child t' t ht'
  have hc : ∃ t' : I, N.child t' = N.child t := ⟨t, rfl⟩
  simp [linkCoeff, hp, hc]

/-- Every independent arc has zero linking coefficient. -/
theorem linkCoeff_of_isIndepArc (N : LidNetwork V E I) {e : E} (h : N.IsIndepArc e) :
    N.linkCoeff e = 0 := by
  classical
  rw [isIndepArc_iff, isInterdepArc_iff, isParentArc_iff, isChildArc_iff] at h
  push Not at h
  have hp : ¬ ∃ t : I, N.parent t = e := fun ⟨t, ht⟩ ↦ h.1 t ht
  have hc : ¬ ∃ t : I, N.child t = e := fun ⟨t, ht⟩ ↦ h.2 t ht
  simp [linkCoeff, hp, hc]

/-! ### 3. Incidence, Linking, and Block Constraint Matrices (`LIDM-B`) -/

/-- Node–arc incidence matrix `Â ∈ ℝ^{V × E}` under the network-flow outflow-minus-inflow
convention: entry `(i, e)` is `+1` if `i` is the source of `e` (and not target), `-1` if `i` is
the target of `e` (and not source), and `0` otherwise. -/
noncomputable def incMatrix (N : LidNetwork V E I) : Matrix V E ℝ := by
  classical
  exact Matrix.of fun i e ↦
    (if N.graph.src e = i then (1 : ℝ) else 0) - (if N.graph.tgt e = i then (1 : ℝ) else 0)

/-- Entrywise evaluation of `N.incMatrix i e`. -/
theorem incMatrix_apply [DecidableEq V] (N : LidNetwork V E I) (i : V) (e : E) :
    N.incMatrix i e =
      (if N.graph.src e = i then (1 : ℝ) else 0) - (if N.graph.tgt e = i then (1 : ℝ) else 0) := by
  classical
  simp only [incMatrix, Matrix.of_apply]
  congr 1 <;> split_ifs <;> rfl

/-- Every column of `N.incMatrix` sums to `0`. -/
@[simp]
theorem sum_incMatrix_col (N : LidNetwork V E I) (e : E) :
    ∑ i : V, N.incMatrix i e = 0 := by
  classical
  simp_rw [incMatrix_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, sub_self]

/-- Right multiplication `N.incMatrix *ᵥ x` computes net outflow minus inflow at each node `i`. -/
theorem incMatrix_mulVec_apply [DecidableEq V] (N : LidNetwork V E I) (x : E → ℝ) (i : V) :
    (N.incMatrix *ᵥ x) i =
      (∑ e ∈ Finset.univ.filter (fun e ↦ N.graph.src e = i), x e) -
        ∑ e ∈ Finset.univ.filter (fun e ↦ N.graph.tgt e = i), x e := by
  simp only [Matrix.mulVec, dotProduct, incMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
    one_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Left multiplication `π ᵥ* N.incMatrix` evaluates the node-potential difference
`π (src e) - π (tgt e)` on each arc `e`. -/
@[simp]
theorem vecMul_incMatrix_apply (N : LidNetwork V E I) (π : V → ℝ) (e : E) :
    (π ᵥ* N.incMatrix) e = π (N.graph.src e) - π (N.graph.tgt e) := by
  classical
  simp only [Matrix.vecMul, dotProduct, incMatrix_apply, mul_sub, Finset.sum_sub_distrib, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Linking matrix `Q̂ ∈ ℝ^{I × E}`: in row `t`, entry `parent t` is `-α_t`, entry `child t` is
`1`, and all other entries are `0`. -/
noncomputable def linkingMatrix (N : LidNetwork V E I) : Matrix I E ℝ := by
  classical
  exact Matrix.of fun t e ↦
    (if e = N.child t then (1 : ℝ) else 0) - (if e = N.parent t then N.alpha t else 0)

/-- Entrywise evaluation of `N.linkingMatrix t e`. -/
theorem linkingMatrix_apply [DecidableEq E] (N : LidNetwork V E I) (t : I) (e : E) :
    N.linkingMatrix t e =
      (if e = N.child t then (1 : ℝ) else 0) - (if e = N.parent t then N.alpha t else 0) := by
  classical
  simp only [linkingMatrix, Matrix.of_apply]
  congr 1 <;> split_ifs <;> rfl

@[simp, grind =]
theorem linkingMatrix_apply_parent (N : LidNetwork V E I) (t : I) :
    N.linkingMatrix t (N.parent t) = -N.alpha t := by
  classical
  simp [linkingMatrix_apply, N.parent_ne_child t t]

@[simp, grind =]
theorem linkingMatrix_apply_child (N : LidNetwork V E I) (t : I) :
    N.linkingMatrix t (N.child t) = 1 := by
  classical
  simp [linkingMatrix_apply, (N.parent_ne_child t t).symm]

/-- `N.linkingMatrix t e = 0` whenever `e` is neither `N.parent t` nor `N.child t`. -/
theorem linkingMatrix_apply_of_ne (N : LidNetwork V E I) {t : I} {e : E}
    (hp : e ≠ N.parent t) (hc : e ≠ N.child t) :
    N.linkingMatrix t e = 0 := by
  classical
  simp [linkingMatrix_apply, hp, hc]

/-- Every column of `N.linkingMatrix` indexed by an independent arc is identically `0`. -/
theorem linkingMatrix_apply_of_isIndepArc (N : LidNetwork V E I) {e : E}
    (h : N.IsIndepArc e) (t : I) :
    N.linkingMatrix t e = 0 := by
  rw [isIndepArc_iff, isInterdepArc_iff, isParentArc_iff, isChildArc_iff] at h
  exact N.linkingMatrix_apply_of_ne
    (fun hp ↦ h (.inl ⟨t, hp.symm⟩)) (fun hc ↦ h (.inr ⟨t, hc.symm⟩))

@[simp]
theorem linkingMatrix_mulVec_apply (N : LidNetwork V E I) (x : E → ℝ) (t : I) :
    (N.linkingMatrix *ᵥ x) t = x (N.child t) - N.alpha t * x (N.parent t) := by
  classical
  simp only [Matrix.mulVec, dotProduct, linkingMatrix_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

@[simp]
theorem vecMul_linkingMatrix_parent (N : LidNetwork V E I) (μ : I → ℝ) (t : I) :
    (μ ᵥ* N.linkingMatrix) (N.parent t) = -N.alpha t * μ t := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single t]
  · simp [mul_comm]
  · intro t' _ ht'
    have hp : N.parent t ≠ N.parent t' := fun h ↦ ht' (N.parent_injective h).symm
    have hc : N.parent t ≠ N.child t' := N.parent_ne_child t t'
    rw [N.linkingMatrix_apply_of_ne hp hc, mul_zero]
  · intro h; exact (h (Finset.mem_univ t)).elim

@[simp]
theorem vecMul_linkingMatrix_child (N : LidNetwork V E I) (μ : I → ℝ) (t : I) :
    (μ ᵥ* N.linkingMatrix) (N.child t) = μ t := by
  classical
  simp only [Matrix.vecMul, dotProduct]
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ ht'
    have hp : N.child t ≠ N.parent t' := (N.parent_ne_child t' t).symm
    have hc : N.child t ≠ N.child t' := fun h ↦ ht' (N.child_injective h).symm
    rw [N.linkingMatrix_apply_of_ne hp hc, mul_zero]
  · intro h; exact (h (Finset.mem_univ t)).elim

/-- Left multiplication `μ ᵥ* N.linkingMatrix` vanishes on every independent arc. -/
theorem vecMul_linkingMatrix_of_isIndepArc (N : LidNetwork V E I) (μ : I → ℝ) {e : E}
    (h : N.IsIndepArc e) :
    (μ ᵥ* N.linkingMatrix) e = 0 := by
  simp only [Matrix.vecMul, dotProduct]
  exact Finset.sum_eq_zero fun t _ ↦ by rw [N.linkingMatrix_apply_of_isIndepArc h t, mul_zero]

/-- Block constraint matrix `A = [[Â, 0], [Q̂, I]] ∈ ℝ^{(V ⊕ I) × (E ⊕ I)}` of `LIDM-B`. -/
noncomputable def constraintMatrix (N : LidNetwork V E I) : Matrix (V ⊕ I) (Var E I) ℝ := by
  classical
  exact Matrix.fromBlocks N.incMatrix 0 N.linkingMatrix (1 : Matrix I I ℝ)

/-- Block representation of `N.constraintMatrix`. -/
theorem constraintMatrix_def [DecidableEq I] (N : LidNetwork V E I) :
    N.constraintMatrix = Matrix.fromBlocks N.incMatrix 0 N.linkingMatrix (1 : Matrix I I ℝ) := by
  classical
  ext (i | t) (e | t') <;> simp [constraintMatrix, Matrix.one_apply]

@[simp]
theorem constraintMatrix_inl_inl (N : LidNetwork V E I) (i : V) (e : E) :
    N.constraintMatrix (.inl i) (.inl e) = N.incMatrix i e := by
  classical simp [constraintMatrix]

@[simp]
theorem constraintMatrix_inl_inr (N : LidNetwork V E I) (i : V) (t : I) :
    N.constraintMatrix (.inl i) (.inr t) = 0 := by
  classical simp [constraintMatrix]

@[simp]
theorem constraintMatrix_inr_inl (N : LidNetwork V E I) (t : I) (e : E) :
    N.constraintMatrix (.inr t) (.inl e) = N.linkingMatrix t e := by
  classical simp [constraintMatrix]

@[simp]
theorem constraintMatrix_inr_inr [DecidableEq I] (N : LidNetwork V E I) (t t' : I) :
    N.constraintMatrix (.inr t) (.inr t') = if t = t' then 1 else 0 := by
  classical
  simp only [constraintMatrix, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
  split_ifs <;> rfl

/-- Right-hand side vector `[b; β] : V ⊕ I → ℝ` of `LIDM-B`. -/
def rhs (N : LidNetwork V E I) : V ⊕ I → ℝ :=
  Sum.elim N.supply N.beta

theorem rhs_def (N : LidNetwork V E I) : N.rhs = Sum.elim N.supply N.beta := by rfl

@[simp]
theorem rhs_inl (N : LidNetwork V E I) (i : V) : N.rhs (.inl i) = N.supply i := by rfl

@[simp]
theorem rhs_inr (N : LidNetwork V E I) (t : I) : N.rhs (.inr t) = N.beta t := by rfl

/-- Extended cost vector `[c; 0] : Var E I → ℝ` of `LIDM-B` (slack variables have cost `0`). -/
def extCost (N : LidNetwork V E I) : Var E I → ℝ :=
  Sum.elim N.cost 0

theorem extCost_def (N : LidNetwork V E I) : N.extCost = Sum.elim N.cost 0 := by rfl

@[simp]
theorem extCost_inl (N : LidNetwork V E I) (e : E) : N.extCost (.inl e) = N.cost e := by rfl

@[simp]
theorem extCost_inr (N : LidNetwork V E I) (t : I) : N.extCost (.inr t) = 0 := by rfl

/-- Objective value `∑ e : E, cost e * x e` of an arc flow `x : E → ℝ`. -/
def obj (N : LidNetwork V E I) (x : E → ℝ) : ℝ :=
  ∑ e : E, N.cost e * x e

theorem obj_def (N : LidNetwork V E I) (x : E → ℝ) :
    N.obj x = ∑ e : E, N.cost e * x e := by rfl

@[simp]
theorem extCost_dotProduct_elim (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ) :
    N.extCost ⬝ᵥ Sum.elim x s = N.obj x := by
  simp [extCost_def, obj_def, dotProduct, Fintype.sum_sum_type]

/-! ### 4. Primal Feasibility and Equivalence of `LIDM` and `LIDM-B` -/

/-- Primal feasibility of an arc flow `x : E → ℝ` for the linear input dependence model:
flow conservation `incMatrix *ᵥ x = supply`, capacity bounds `0 ≤ x e` and `(x e : WithTop ℝ) ≤
cap e`, and linear linking bounds `x (child t) ≤ alpha t * x (parent t) + beta t`. -/
def IsLidFeasible (N : LidNetwork V E I) (x : E → ℝ) : Prop :=
  N.incMatrix *ᵥ x = N.supply ∧
    (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
    (∀ t : I, x (N.child t) ≤ N.alpha t * x (N.parent t) + N.beta t)

theorem isLidFeasible_def (N : LidNetwork V E I) (x : E → ℝ) :
    N.IsLidFeasible x =
      (N.incMatrix *ᵥ x = N.supply ∧
        (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
        (∀ t : I, x (N.child t) ≤ N.alpha t * x (N.parent t) + N.beta t)) := by rfl

@[simp, grind =]
theorem isLidFeasible_iff (N : LidNetwork V E I) (x : E → ℝ) :
    N.IsLidFeasible x ↔
      N.incMatrix *ᵥ x = N.supply ∧
        (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
        (∀ t : I, x (N.child t) ≤ N.alpha t * x (N.parent t) + N.beta t) := by rfl

/-- Primal feasibility of `(x, s)` for the block-matrix form `LIDM-B`. -/
def IsLidBFeasible (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ) : Prop :=
  N.constraintMatrix *ᵥ Sum.elim x s = N.rhs ∧
    (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
    (∀ t : I, 0 ≤ s t)

theorem isLidBFeasible_def (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ) :
    N.IsLidBFeasible x s =
      (N.constraintMatrix *ᵥ Sum.elim x s = N.rhs ∧
        (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
        (∀ t : I, 0 ≤ s t)) := by rfl

@[simp, grind =]
theorem isLidBFeasible_iff (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ) :
    N.IsLidBFeasible x s ↔
      N.constraintMatrix *ᵥ Sum.elim x s = N.rhs ∧
        (∀ e : E, 0 ≤ x e ∧ (x e : WithTop ℝ) ≤ N.cap e) ∧
        (∀ t : I, 0 ≤ s t) := by rfl

/-- Block multiplication of `constraintMatrix` decomposes into node flow conservation and linking
equalities `x (child t) - α_t x (parent t) + s t = β_t`. -/
theorem constraintMatrix_mulVec_elim_eq_rhs_iff (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ) :
    N.constraintMatrix *ᵥ Sum.elim x s = N.rhs ↔
      N.incMatrix *ᵥ x = N.supply ∧
        ∀ t : I, x (N.child t) - N.alpha t * x (N.parent t) + s t = N.beta t := by
  classical
  rw [constraintMatrix_def, rhs_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    Matrix.one_mulVec]
  constructor
  · intro h
    refine ⟨?_, fun t ↦ ?_⟩
    · ext i; simpa using congrFun h (.inl i)
    · simpa [linkingMatrix_mulVec_apply] using congrFun h (.inr t)
  · rintro ⟨h1, h2⟩
    ext (i | t)
    · simpa using congrFun h1 i
    · simpa [linkingMatrix_mulVec_apply] using h2 t

/-- Exact projection equivalence between `LIDM` feasibility and `LIDM-B` feasibility with
nonnegative slack variables. -/
theorem isLidFeasible_iff_exists_isLidBFeasible (N : LidNetwork V E I) (x : E → ℝ) :
    N.IsLidFeasible x ↔ ∃ s : I → ℝ, N.IsLidBFeasible x s := by
  rw [isLidFeasible_iff]
  constructor
  · rintro ⟨hflow, hbounds, hlink⟩
    refine ⟨fun t ↦ N.beta t + N.alpha t * x (N.parent t) - x (N.child t), ?_⟩
    rw [isLidBFeasible_iff, constraintMatrix_mulVec_elim_eq_rhs_iff]
    exact ⟨⟨hflow, fun t ↦ by ring⟩, hbounds, fun t ↦ by linarith [hlink t]⟩
  · rintro ⟨s, hs_feas⟩
    rw [isLidBFeasible_iff, constraintMatrix_mulVec_elim_eq_rhs_iff] at hs_feas
    rcases hs_feas with ⟨⟨hflow, hlink⟩, hbounds, hs⟩
    exact ⟨hflow, hbounds, fun t ↦ by linarith [hlink t, hs t]⟩

end LidNetwork

end Papers.arxiv_2102_05248
