module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloš Chromý, Markus Sinnl, "On Solving the
   Minimum Common String Partition Problem by Decision Diagrams", arXiv:2110.05168,
   https://arxiv.org/abs/2110.05168. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Common

/-!
# Boolean Minimization Problems, Dynamic Programs, and Decision Diagrams

This module formalizes the foundational optimization framework from Section 2 (``,
lines 110–150) of Chromý and Sinnl (`arXiv:2110.05168`), following Bergman et al. (2016):

- Boolean minimization problems over `n` Boolean variables (`Cslib.BitString n`), feasible sets
  `Sol(P)`, and optimal solution sets `Opt(P)` (§2.1).
- Stage-partitioned dynamic programs (`DynamicProgram`) with partial transition functions,
  transition costs, root value `v_r`, feasible state-decision trajectories, and validity (§2.2).
- Arc-weighted layered directed acyclic multigraph decision diagrams (`DecisionDiagram`) with
  `0`/`1`-labeled deterministic outgoing arcs, partial and complete root-to-terminal paths,
  encoded feasible and optimal assignments `Sol(D)` and `Opt(D)`, exactness, node equivalence,
  reducedness, and restrictedness (§2.3).
- The canonical conversion `DynamicProgram.toDD` from a dynamic program to a decision diagram and
  the general layer-restriction construction `DecisionDiagram.restrict` preserving restrictedness.
-/

public section

namespace Papers.arxiv_2110_05168

open Cslib

/-! ## §2.1 Boolean Minimization Problem -/

/-- A Boolean minimization problem over `n` variables with objective codomain `W` and
`numConstraints` constraints (`main.tex:114-117`). -/
structure MinimizationProblem (n : ℕ) (W : Type*) where
  /-- Number of constraints `m`. -/
  numConstraints : ℕ
  /-- The constraint family `C_i : {0,1}^n → Prop` for `i = 0, ..., m - 1`. -/
  constraint : Fin numConstraints → BitString n → Prop
  /-- The objective function `f : {0,1}^n → W` to minimize. -/
  obj : BitString n → W

namespace MinimizationProblem

variable {n : ℕ} {W : Type*}

/-- The set `Sol(P)` of feasible solutions satisfying all constraints `C_i(x)`. -/
def sol (P : MinimizationProblem n W) : Set (BitString n) :=
  {x | ∀ i : Fin P.numConstraints, P.constraint i x}

lemma mem_sol_iff (P : MinimizationProblem n W) {x : BitString n} :
    x ∈ P.sol ↔ ∀ i : Fin P.numConstraints, P.constraint i x :=
  Iff.rfl

/-- The set `Opt(P)` of optimal solutions minimizing `P.obj` over `P.sol`. -/
def opt [LE W] (P : MinimizationProblem n W) : Set (BitString n) :=
  {x | x ∈ P.sol ∧ ∀ y ∈ P.sol, P.obj x ≤ P.obj y}

lemma mem_opt_iff [LE W] (P : MinimizationProblem n W) {x : BitString n} :
    x ∈ P.opt ↔ x ∈ P.sol ∧ ∀ y ∈ P.sol, P.obj x ≤ P.obj y :=
  Iff.rfl

lemma opt_subset_sol [LE W] (P : MinimizationProblem n W) : P.opt ⊆ P.sol :=
  fun _ hx ↦ hx.1

lemma obj_eq_of_mem_opt [PartialOrder W] (P : MinimizationProblem n W)
    {x y : BitString n} (hx : x ∈ P.opt) (hy : y ∈ P.opt) : P.obj x = P.obj y :=
  le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)

end MinimizationProblem

/-! ## §2.2 Dynamic Program -/

/-- A stage-partitioned dynamic program for a problem over `n` Boolean variables with transition
costs in `W` (`main.tex:118-138`). Each stage `j ∈ {0, ..., n}` has state set `State j`, with
unique root state `root : State 0` and unique terminal state `terminal : State (Fin.last n)`. -/
structure DynamicProgram (n : ℕ) (W : Type*) where
  /-- State set `S_j` at stage `j = 0, ..., n`. -/
  State : Fin (n + 1) → Type*
  /-- The unique root state `r̂ ∈ S_0`. -/
  root : State 0
  /-- Stage `S_0` contains only the root state. -/
  root_unique : ∀ s : State 0, s = root
  /-- The unique terminal state `t̂ ∈ S_n`. -/
  terminal : State (Fin.last n)
  /-- Stage `S_n` contains only the terminal state. -/
  terminal_unique : ∀ s : State (Fin.last n), s = terminal
  /-- Partial transition function `t_j : S_j × {0,1} ⇀ S_{j+1}`. -/
  trans : (j : Fin n) → State j.castSucc → Bool → Option (State j.succ)
  /-- Every state at stage `j < n` has a defined transition for at least one decision. -/
  trans_total : ∀ (j : Fin n) (s : State j.castSucc),
    (trans j s false).isSome ∨ (trans j s true).isSome
  /-- Transition cost function `h_j(s, d)` (evaluated on defined transitions). -/
  cost : (j : Fin n) → State j.castSucc → Bool → W
  /-- Root constant `v_r` added to the sum of transition costs. -/
  rootVal : W

namespace DynamicProgram

variable {n : ℕ} {W : Type*}

/-- Feasibility of a state-decision pair `(s, x)` in the dynamic program `dp`. -/
def IsFeasibleTrajectory (dp : DynamicProgram n W)
    (s : (j : Fin (n + 1)) → dp.State j) (x : BitString n) : Prop :=
  s 0 = dp.root ∧ s (Fin.last n) = dp.terminal ∧
    ∀ j : Fin n, dp.trans j (s j.castSucc) (x j) = some (s j.succ)

lemma IsFeasibleTrajectory.eq_of_assignment (dp : DynamicProgram n W)
    {s₁ s₂ : (j : Fin (n + 1)) → dp.State j} {x : BitString n}
    (h₁ : dp.IsFeasibleTrajectory s₁ x) (h₂ : dp.IsFeasibleTrajectory s₂ x) :
    s₁ = s₂ := by
  funext j
  refine Fin.induction ?_ ?_ j
  · rw [h₁.1, h₂.1]
  · intro k ih
    have ht1 := h₁.2.2 k
    have ht2 := h₂.2.2 k
    rw [ih] at ht1
    exact Option.some.inj (ht1.symm.trans ht2)

/-- Objective value `f̂(s, x) = v_r + ∑_{j=0}^{n-1} h_j(s^j, x_j)` of a DP trajectory. -/
def evalTrajectory [AddCommMonoid W] (dp : DynamicProgram n W)
    (s : (j : Fin (n + 1)) → dp.State j) (x : BitString n) : W :=
  dp.rootVal + ∑ j : Fin n, dp.cost j (s j.castSucc) (x j)

lemma evalTrajectory_eq [AddCommMonoid W] (dp : DynamicProgram n W)
    (s : (j : Fin (n + 1)) → dp.State j) (x : BitString n) :
    dp.evalTrajectory s x = dp.rootVal + ∑ j : Fin n, dp.cost j (s j.castSucc) (x j) := by
  rfl

/-- The set of Boolean assignments admitting a feasible DP trajectory. -/
def sol (dp : DynamicProgram n W) : Set (BitString n) :=
  {x | ∃ s, dp.IsFeasibleTrajectory s x}

/-- Validity of a DP formulation for a Boolean minimization problem `P` (`main.tex:137`),
requiring exact correspondence of feasible sets (`dp.sol = P.sol`) and objective values. -/
def IsValidFor [AddCommMonoid W] (dp : DynamicProgram n W)
    (P : MinimizationProblem n W) : Prop :=
  (∀ x, x ∈ P.sol ↔ x ∈ dp.sol) ∧
    ∀ x s, dp.IsFeasibleTrajectory s x → dp.evalTrajectory s x = P.obj x

lemma isValidFor_iff [AddCommMonoid W] (dp : DynamicProgram n W)
    (P : MinimizationProblem n W) :
    dp.IsValidFor P ↔
      (∀ x, x ∈ P.sol ↔ x ∈ dp.sol) ∧
      ∀ x s, dp.IsFeasibleTrajectory s x → dp.evalTrajectory s x = P.obj x :=
  Iff.rfl

/-- Validity implies the one-sided condition explicitly stated at `main.tex:137`. -/
theorem IsValidFor.exists_feasible_eq_obj [AddCommMonoid W] {dp : DynamicProgram n W}
    {P : MinimizationProblem n W} (hvalid : dp.IsValidFor P) {x : BitString n} (hx : x ∈ P.sol) :
    ∃ s, dp.IsFeasibleTrajectory s x ∧ dp.evalTrajectory s x = P.obj x := by
  obtain ⟨s, hs⟩ := (hvalid.1 x).mp hx
  exact ⟨s, hs, hvalid.2 x s hs⟩

end DynamicProgram

/-! ## §2.3 Decision Diagrams -/

/-- An arc-weighted layered directed acyclic multigraph decision diagram `D = (U, A, h)` over `n`
Boolean variables with arc weights in `W` (`main.tex:139-150`).

The node set is partitioned into layers `Node 0, ..., Node n`, with unique root `root ∈ Node 0`
and unique terminal `terminal ∈ Node n`. Each node `u` in layer `j < n` has at most one outgoing
`0`-arc (`arcTarget j u false`) and at most one outgoing `1`-arc (`arcTarget j u true`), which may
share the same target node (capturing the multigraph structure) and carry independent weights
`arcWeight j u d`. -/
structure DecisionDiagram (n : ℕ) (W : Type*) where
  /-- Node set `L_j` of layer `j = 0, ..., n`. -/
  Node : Fin (n + 1) → Type*
  /-- The unique root node `r ∈ L_0`. -/
  root : Node 0
  /-- Layer `L_0` contains only the root node. -/
  root_unique : ∀ u : Node 0, u = root
  /-- The unique terminal node `T ∈ L_n`. -/
  terminal : Node (Fin.last n)
  /-- Layer `L_n` contains only the terminal node. -/
  terminal_unique : ∀ u : Node (Fin.last n), u = terminal
  /-- Target node `u[x_j = d]` of the `d`-arc leaving `u ∈ L_j`, if present. -/
  arcTarget : (j : Fin n) → Node j.castSucc → Bool → Option (Node j.succ)
  /-- Weight `h(a)` of the `d`-arc leaving `u ∈ L_j`. -/
  arcWeight : (j : Fin n) → Node j.castSucc → Bool → W
  /-- Weight `v_r` of the root node. -/
  rootWeight : W

namespace DecisionDiagram

variable {n : ℕ} {W : Type*}

/-- A partial arc-specified path from the root `r` to a node `u` in layer `k` of `D`. -/
inductive PartialPath (D : DecisionDiagram n W) : (k : Fin (n + 1)) → D.Node k → Type _
  | nil : PartialPath D 0 D.root
  | snoc {j : Fin n} {u : D.Node j.castSucc} {v : D.Node j.succ}
      (p : PartialPath D j.castSucc u) (d : Bool)
      (harc : D.arcTarget j u d = some v) : PartialPath D j.succ v

namespace PartialPath

/-- Weight of a partial path from `r` to `u`, starting from `D.rootWeight`. -/
def weight [Add W] {D : DecisionDiagram n W} :
    ∀ {k : Fin (n + 1)} {u : D.Node k}, D.PartialPath k u → W
  | _, _, .nil => D.rootWeight
  | _, _, .snoc (j := j) (u := u) p d _ => p.weight + D.arcWeight j u d

@[simp]
lemma weight_nil [Add W] (D : DecisionDiagram n W) :
    (PartialPath.nil : D.PartialPath 0 D.root).weight = D.rootWeight := by
  rfl

@[simp]
lemma weight_snoc [Add W] {D : DecisionDiagram n W} {j : Fin n} {u : D.Node j.castSucc}
    {v : D.Node j.succ} (p : D.PartialPath j.castSucc u) (d : Bool)
    (harc : D.arcTarget j u d = some v) :
    (PartialPath.snoc p d harc).weight = p.weight + D.arcWeight j u d := by
  rfl

/-- Boolean decision taken at step `i < k` along a partial path ending at layer `k`. -/
def decision {D : DecisionDiagram n W} :
    ∀ {k : Fin (n + 1)} {u : D.Node k}, D.PartialPath k u → (i : Fin n) → i.1 < k.1 → Bool
  | _, _, .nil, _, hi => absurd hi (Nat.not_lt_zero _)
  | _, _, .snoc (j := j) p d _, i, _ =>
    if hlt : i.1 < j.1 then p.decision i hlt else d

lemma decision_snoc_lt {D : DecisionDiagram n W} {j : Fin n} {u : D.Node j.castSucc}
    {v : D.Node j.succ} (p : D.PartialPath j.castSucc u) (d : Bool)
    (harc : D.arcTarget j u d = some v) {i : Fin n} (hlt : i.1 < j.1) :
    (PartialPath.snoc p d harc).decision i (by rw [Fin.val_succ]; omega) =
      p.decision i hlt := by
  simp [decision, hlt]

lemma decision_snoc_self {D : DecisionDiagram n W} {j : Fin n} {u : D.Node j.castSucc}
    {v : D.Node j.succ} (p : D.PartialPath j.castSucc u) (d : Bool)
    (harc : D.arcTarget j u d = some v) :
    (PartialPath.snoc p d harc).decision j (by rw [Fin.val_succ]; omega) = d := by
  simp [decision]

lemma decision_snoc_eq {D : DecisionDiagram n W} {j : Fin n} {u : D.Node j.castSucc}
    {v : D.Node j.succ} (p : D.PartialPath j.castSucc u) (d : Bool)
    (harc : D.arcTarget j u d = some v) {i : Fin n} (hi : i.1 < j.succ.1) (hge : ¬ i.1 < j.1) :
    (PartialPath.snoc p d harc).decision i hi = d := by
  simp [decision, hge]

/-- Node visited at layer `m ≤ k` along a partial path ending at layer `k`. -/
def nodeAt {D : DecisionDiagram n W} :
    ∀ {k : Fin (n + 1)} {u : D.Node k}, D.PartialPath k u →
      (m : Fin (n + 1)) → m.1 ≤ k.1 → D.Node m
  | _, _, .nil, m, hm => by
    have hm0 : m = 0 := Fin.ext (Nat.eq_zero_of_le_zero hm)
    exact hm0 ▸ D.root
  | _, _, .snoc (j := j) (v := v) p _ _, m, hm =>
    if hle : m.1 ≤ j.1 then p.nodeAt m hle
    else
      have hmeq : m = j.succ := Fin.ext (by
        rw [Fin.val_succ]
        have h1 : m.1 ≤ j.1 + 1 := by simpa [Fin.val_succ] using hm
        omega)
      hmeq ▸ v

lemma nodeAt_self {D : DecisionDiagram n W} {k : Fin (n + 1)} {u : D.Node k}
    (p : D.PartialPath k u) : p.nodeAt k (le_refl k.1) = u := by
  cases p with
  | nil => rfl
  | @snoc j _ v p d harc =>
    simp [nodeAt, Nat.not_le.mpr (Nat.lt_succ_self j.1)]

lemma nodeAt_zero {D : DecisionDiagram n W} {k : Fin (n + 1)} {u : D.Node k}
    (p : D.PartialPath k u) : p.nodeAt 0 (Nat.zero_le k.1) = D.root := by
  induction p with
  | nil => rfl
  | @snoc j _ _ p d harc ih =>
    simp [nodeAt, Nat.zero_le j.1, ih]

lemma nodeAt_step {D : DecisionDiagram n W} {k : Fin (n + 1)} {u : D.Node k}
    (p : D.PartialPath k u) (i : Fin n) (hi : i.1 < k.1) :
    D.arcTarget i (p.nodeAt i.castSucc (Nat.le_of_lt hi)) (p.decision i hi) =
      some (p.nodeAt i.succ hi) := by
  induction p with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | @snoc j u' v p d harc ih =>
    by_cases hlt : i.1 < j.1
    · have hle1 : i.castSucc.1 ≤ j.1 := Nat.le_of_lt hlt
      have hle2 : i.succ.1 ≤ j.1 := hlt
      simp only [decision, hlt, ↓reduceDIte, nodeAt, hle1, hle2]
      exact ih hlt
    · have hij : i = j := Fin.ext (by
        have h1 : i.1 < j.1 + 1 := by simpa [Fin.val_succ] using hi
        omega)
      subst hij
      have hnotle : ¬ (i.succ.1 ≤ i.1) := by
        rw [Fin.val_succ]; omega
      have hle : i.castSucc.1 ≤ i.1 := le_refl i.1
      simp only [decision, Nat.lt_irrefl, ↓reduceDIte, nodeAt, hle, hnotle]
      rw [nodeAt_self]
      exact harc

lemma weight_eq_sum [AddCommMonoid W] {D : DecisionDiagram n W} {k : Fin (n + 1)} {u : D.Node k}
    (p : D.PartialPath k u) :
    p.weight = D.rootWeight +
      ∑ i : Fin n, if hi : i.1 < k.1 then
        D.arcWeight i (p.nodeAt i.castSucc (Nat.le_of_lt hi)) (p.decision i hi)
      else 0 := by
  induction p with
  | nil =>
    simp
  | @snoc j u' v p d harc ih =>
    rw [weight_snoc, ih, add_assoc]
    congr 1
    have hsplit :
        (∑ i : Fin n, if hi : i.1 < j.succ.1 then
          D.arcWeight i ((PartialPath.snoc p d harc).nodeAt i.castSucc (Nat.le_of_lt hi))
            ((PartialPath.snoc p d harc).decision i hi) else 0) =
        (∑ i ∈ Finset.univ.erase j, if hi : i.1 < j.castSucc.1 then
          D.arcWeight i (p.nodeAt i.castSucc (Nat.le_of_lt hi)) (p.decision i hi) else 0) +
          D.arcWeight j u' d := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi_erase
        have hne : i ≠ j := Finset.ne_of_mem_erase hi_erase
        by_cases hlt : i.1 < j.1
        · have hlt_cast : i.1 < j.castSucc.1 := hlt
          have hlt' : i.1 < j.succ.1 := by rw [Fin.val_succ]; omega
          have hle : i.castSucc.1 ≤ j.1 := Nat.le_of_lt hlt
          simp only [hlt', hlt_cast, ↓reduceDIte, decision, hlt, nodeAt, hle]
        · have hnot_cast : ¬ i.1 < j.castSucc.1 := hlt
          have hnot' : ¬ i.1 < j.succ.1 := by
            rw [Fin.val_succ]
            intro h
            apply hne
            exact Fin.ext (by omega)
          simp only [hnot', hnot_cast, ↓reduceDIte]
      · have hlt' : j.1 < j.succ.1 := by rw [Fin.val_succ]; omega
        have hnot : ¬ j.1 < j.1 := Nat.lt_irrefl j.1
        have hle : j.castSucc.1 ≤ j.1 := le_refl j.1
        simp only [hlt', ↓reduceDIte, decision, hnot, nodeAt, hle, nodeAt_self]
    rw [hsplit]
    congr 1
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hj_nlt : ¬ j.1 < j.castSucc.1 := Nat.lt_irrefl j.1
    simp only [hj_nlt, ↓reduceDIte, add_zero]

/-- Every partial path ending at layer `0` is the empty path `nil`. -/
lemma eq_nil {D : DecisionDiagram n W} (p : D.PartialPath 0 D.root) :
    p = PartialPath.nil := by
  have h : ∀ (k : Fin (n + 1)) (w : D.Node k) (r : D.PartialPath k w),
      k = 0 → HEq r (PartialPath.nil : D.PartialPath 0 D.root) := by
    intro k w r
    cases r with
    | nil => intro _; exact HEq.rfl
    | @snoc j _ _ _ _ _ =>
      intro h0
      exact absurd (congrArg Fin.val h0) (by simp)
  exact eq_of_heq (h 0 D.root p rfl)

/-- Every partial path reaching a successor layer `j.succ` ends with a single arc from layer
`j.castSucc`. -/
lemma cases_succ {D : DecisionDiagram n W} {j : Fin n} {v : D.Node j.succ}
    (p : D.PartialPath j.succ v) :
    ∃ (u : D.Node j.castSucc) (q : D.PartialPath j.castSucc u) (d : Bool)
      (harc : D.arcTarget j u d = some v),
      p = PartialPath.snoc q d harc := by
  have h : ∀ (k : Fin (n + 1)) (w : D.Node k) (r : D.PartialPath k w)
      (j' : Fin n) (hj : k = j'.succ) (v' : D.Node j'.succ),
      HEq w v' →
      ∃ (u : D.Node j'.castSucc) (q : D.PartialPath j'.castSucc u) (d : Bool)
        (harc : D.arcTarget j' u d = some v'),
        HEq r (PartialPath.snoc q d harc) := by
    intro k w r
    cases r with
    | nil =>
      intro j' hj _ _
      exact absurd (congrArg Fin.val hj) (by simp)
    | @snoc j₀ u w₀ q d harc =>
      intro j' hj v' hw
      have hjj : j₀ = j' := Fin.succ_injective _ hj
      subst hjj
      have hvw : w₀ = v' := eq_of_heq hw
      subst hvw
      exact ⟨u, q, d, harc, HEq.rfl⟩
  obtain ⟨u, q, d, harc, hheq⟩ := h j.succ v p j rfl v HEq.rfl
  exact ⟨u, q, d, harc, eq_of_heq hheq⟩

end PartialPath

/-- A complete arc-specified `r`-`T` path in a decision diagram `D` (`main.tex:141`), represented
by its encoded Boolean assignment `assignment` and sequence of visited nodes `node`. -/
@[ext]
structure Path (D : DecisionDiagram n W) where
  /-- The encoded Boolean variable assignment `x = (x_0, ..., x_{n-1})`. -/
  assignment : BitString n
  /-- Node visited at each layer `j = 0, ..., n`. -/
  node : (j : Fin (n + 1)) → D.Node j
  /-- Path starts at the root node `r`. -/
  node_zero : node 0 = D.root
  /-- Path ends at the terminal node `T`. -/
  node_last : node (Fin.last n) = D.terminal
  /-- Consecutive nodes follow the `assignment j`-labeled arc. -/
  step : ∀ j : Fin n, D.arcTarget j (node j.castSucc) (assignment j) = some (node j.succ)

namespace Path

/-- Two `r`-`T` paths encoding the same Boolean assignment are identical (determinism of labeled
outgoing arcs). -/
theorem ext_assignment {D : DecisionDiagram n W} {p q : D.Path}
    (h : p.assignment = q.assignment) : p = q := by
  ext
  · exact congrFun h _
  · rename_i j
    refine Fin.induction ?_ ?_ j
    · rw [p.node_zero, q.node_zero]
    · intro k ih
      have hp := p.step k
      have hq := q.step k
      rw [ih, h] at hp
      exact Option.some.inj (hp.symm.trans hq)

/-- The weight `h(p) = v_r + ∑_{j=0}^{n-1} h(a^j)` of an `r`-`T` path `p` (`main.tex:141`). -/
def weight [AddCommMonoid W] {D : DecisionDiagram n W} (p : D.Path) : W :=
  D.rootWeight + ∑ j : Fin n, D.arcWeight j (p.node j.castSucc) (p.assignment j)

/-- Convert a complete partial path `r → T` into a `D.Path`. -/
def ofPartialPath {D : DecisionDiagram n W} (p : D.PartialPath (Fin.last n) D.terminal) :
    D.Path where
  assignment i := p.decision i i.2
  node m := p.nodeAt m (Nat.le_of_lt_succ m.2)
  node_zero := p.nodeAt_zero
  node_last := p.nodeAt_self
  step i := p.nodeAt_step i i.2

lemma ofPartialPath_assignment {D : DecisionDiagram n W}
    (p : D.PartialPath (Fin.last n) D.terminal) (i : Fin n) :
    (ofPartialPath p).assignment i = p.decision i i.2 := by
  rfl

/-- Weight preservation under `ofPartialPath`. -/
theorem weight_ofPartialPath [AddCommMonoid W] {D : DecisionDiagram n W}
    (p : D.PartialPath (Fin.last n) D.terminal) :
    (ofPartialPath p).weight = p.weight := by
  rw [PartialPath.weight_eq_sum]
  unfold weight ofPartialPath
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]

/-- Build the prefix partial path of a complete `r`-`T` path up to layer `k`. -/
def toPartialPathPrefix {D : DecisionDiagram n W} (p : D.Path) :
    (k : Fin (n + 1)) → D.PartialPath k (p.node k) :=
  Fin.induction
    (p.node_zero.symm ▸ PartialPath.nil)
    (fun j ih ↦ PartialPath.snoc ih (p.assignment j) (p.step j))

/-- Convert a complete `r`-`T` path into a partial path to `D.terminal`. -/
def toPartialPath {D : DecisionDiagram n W} (p : D.Path) :
    D.PartialPath (Fin.last n) D.terminal :=
  p.node_last ▸ p.toPartialPathPrefix (Fin.last n)

lemma toPartialPathPrefix_succ {D : DecisionDiagram n W} (p : D.Path) (j : Fin n) :
    p.toPartialPathPrefix j.succ =
      PartialPath.snoc (p.toPartialPathPrefix j.castSucc) (p.assignment j) (p.step j) := by
  simp [toPartialPathPrefix]

lemma toPartialPathPrefix_weight [AddCommMonoid W] {D : DecisionDiagram n W} (p : D.Path)
    (k : Fin (n + 1)) :
    (p.toPartialPathPrefix k).weight =
      D.rootWeight + ∑ i : Fin n, if i.1 < k.1 then
        D.arcWeight i (p.node i.castSucc) (p.assignment i) else 0 := by
  refine Fin.induction ?_ ?_ k
  · have h0 : ∀ {u : D.Node 0} (h : D.root = u),
        (h ▸ (PartialPath.nil : D.PartialPath 0 D.root)).weight = D.rootWeight := by
      intro u h; subst h; rfl
    have hzero : p.toPartialPathPrefix 0 = p.node_zero.symm ▸ PartialPath.nil := rfl
    rw [hzero, h0 p.node_zero.symm]
    simp
  · intro j ih
    rw [toPartialPathPrefix_succ, PartialPath.weight_snoc, ih, add_assoc]
    congr 1
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hj_lt : j.1 < j.succ.1 := Nat.lt_succ_self j.1
    simp only [hj_lt, ↓reduceIte]
    congr 1
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have hj_nlt : ¬ j.1 < j.castSucc.1 := Nat.lt_irrefl j.1
    simp only [hj_nlt, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ j := Finset.ne_of_mem_erase hi
    have hiff : i.1 < j.succ.1 ↔ i.1 < j.castSucc.1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]
      constructor
      · intro h
        have : i.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq)
        omega
      · intro h; omega
    simp only [hiff]

theorem weight_toPartialPath [AddCommMonoid W] {D : DecisionDiagram n W} (p : D.Path) :
    p.toPartialPath.weight = p.weight := by
  unfold toPartialPath
  have hcast : ∀ {u : D.Node (Fin.last n)} (h : u = D.terminal)
      (q : D.PartialPath (Fin.last n) u), (h ▸ q).weight = q.weight := by
    intro u h q; subst h; rfl
  rw [hcast, toPartialPathPrefix_weight]
  unfold weight
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]

/-- Split a complete `r`-`T` path weight in an `(m + 1)`-variable DD into the prefix weight up to
layer `m` plus the final arc weight. -/
theorem weight_eq_prefix_add_last [AddCommMonoid W] {m : ℕ} {D : DecisionDiagram (m + 1) W}
    (p : D.Path) :
    p.weight = (p.toPartialPathPrefix (Fin.last m).castSucc).weight +
      D.arcWeight (Fin.last m) (p.node (Fin.last m).castSucc) (p.assignment (Fin.last m)) := by
  rw [toPartialPathPrefix_weight, add_assoc]
  unfold weight
  congr 1
  rw [Fin.sum_univ_castSucc]
  congr 1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, ↓reduceIte, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  simp [i.2]

end Path

/-- The set `Sol(D)` of assignments encoded by `r`-`T` paths in `D` (`main.tex:143`). -/
def sol (D : DecisionDiagram n W) : Set (BitString n) :=
  {x | ∃ p : D.Path, p.assignment = x}

lemma mem_sol_iff (D : DecisionDiagram n W) {x : BitString n} :
    x ∈ D.sol ↔ ∃ p : D.Path, p.assignment = x :=
  Iff.rfl

/-- Weight of a feasible assignment `x ∈ D.sol` (well-defined by determinism of labeled arcs). -/
def HasPathWeight [AddCommMonoid W] (D : DecisionDiagram n W) (x : BitString n) (w : W) : Prop :=
  ∃ p : D.Path, p.assignment = x ∧ p.weight = w

lemma HasPathWeight.unique [AddCommMonoid W] {D : DecisionDiagram n W} {x : BitString n}
    {w₁ w₂ : W} (h₁ : D.HasPathWeight x w₁) (h₂ : D.HasPathWeight x w₂) : w₁ = w₂ := by
  obtain ⟨p₁, hp₁, hw₁⟩ := h₁
  obtain ⟨p₂, hp₂, hw₂⟩ := h₂
  have hp : p₁ = p₂ := Path.ext_assignment (hp₁.trans hp₂.symm)
  rw [← hw₁, hp, hw₂]

/-- The set `Opt(D)` of assignments encoded by minimum-weight `r`-`T` paths (`main.tex:143`). -/
def opt [AddCommMonoid W] [LE W] (D : DecisionDiagram n W) : Set (BitString n) :=
  {x | ∃ p : D.Path, p.assignment = x ∧ ∀ q : D.Path, p.weight ≤ q.weight}

lemma mem_opt_iff [AddCommMonoid W] [LE W] (D : DecisionDiagram n W) {x : BitString n} :
    x ∈ D.opt ↔ ∃ p : D.Path, p.assignment = x ∧ ∀ q : D.Path, p.weight ≤ q.weight :=
  Iff.rfl

lemma opt_subset_sol [AddCommMonoid W] [LE W] (D : DecisionDiagram n W) : D.opt ⊆ D.sol :=
  fun _ ⟨p, hp, _⟩ ↦ ⟨p, hp⟩

/-- Exactness of a decision diagram `D` for a Boolean minimization problem `P` (`main.tex:145`):
`Sol(D) = Sol(P)`. -/
def IsExactFor (D : DecisionDiagram n W) (P : MinimizationProblem n W) : Prop :=
  D.sol = P.sol

lemma isExactFor_iff (D : DecisionDiagram n W) (P : MinimizationProblem n W) :
    D.IsExactFor P ↔ D.sol = P.sol :=
  Iff.rfl

/-- Exactness with matching objective weights: `Sol(D) = Sol(P)` and every `r`-`T` path weight
equals `P.obj`. -/
def IsExactWeightedFor [AddCommMonoid W] (D : DecisionDiagram n W)
    (P : MinimizationProblem n W) : Prop :=
  D.sol = P.sol ∧ ∀ p : D.Path, p.weight = P.obj p.assignment

lemma IsExactWeightedFor.isExactFor [AddCommMonoid W] {D : DecisionDiagram n W}
    {P : MinimizationProblem n W} (h : D.IsExactWeightedFor P) : D.IsExactFor P :=
  h.1

lemma IsExactWeightedFor.sol_eq [AddCommMonoid W] {D : DecisionDiagram n W}
    {P : MinimizationProblem n W} (h : D.IsExactWeightedFor P) : D.sol = P.sol :=
  h.1

lemma IsExactWeightedFor.path_weight_eq [AddCommMonoid W] {D : DecisionDiagram n W}
    {P : MinimizationProblem n W} (h : D.IsExactWeightedFor P) (p : D.Path) :
    p.weight = P.obj p.assignment :=
  h.2 p

/-- An exact weight-preserving DD has the exact same optimal solution set `Opt(D) = Opt(P)`. -/
theorem IsExactWeightedFor.opt_eq [AddCommMonoid W] [LE W] {D : DecisionDiagram n W}
    {P : MinimizationProblem n W} (h : D.IsExactWeightedFor P) : D.opt = P.opt := by
  ext x
  constructor
  · rintro ⟨p, rfl, hmin⟩
    refine ⟨?_, ?_⟩
    · rw [← h.1]; exact ⟨p, rfl⟩
    · intro y hy
      rw [← h.1] at hy
      obtain ⟨q, rfl⟩ := hy
      rw [← h.2 p, ← h.2 q]
      exact hmin q
  · rintro ⟨hx, hmin⟩
    have hxD : x ∈ D.sol := h.1.symm ▸ hx
    obtain ⟨p, rfl⟩ := hxD
    refine ⟨p, rfl, ?_⟩
    intro q
    rw [h.2 p, h.2 q]
    apply hmin
    rw [← h.1]
    exact ⟨q, rfl⟩

/-- Suffix assignments completing a node `u ∈ L_k` to the terminal node `T` (`main.tex:145`). -/
def completions (D : DecisionDiagram n W) (k : Fin (n + 1)) (u : D.Node k) :
    Set (BitString n) :=
  {x | ∃ (nodes : (j : Fin (n + 1)) → D.Node j),
    nodes k = u ∧ nodes (Fin.last n) = D.terminal ∧
    ∀ j : Fin n, k.1 ≤ j.1 → D.arcTarget j (nodes j.castSucc) (x j) = some (nodes j.succ)}

/-- Two nodes in the same layer are equivalent if they have the same set of completions
(`main.tex:145`). -/
def NodeEquiv (D : DecisionDiagram n W) {k : Fin (n + 1)} (u v : D.Node k) : Prop :=
  D.completions k u = D.completions k v

/-- A decision diagram is reduced if no two distinct nodes in any layer are equivalent
(`main.tex:145`). -/
def IsReduced (D : DecisionDiagram n W) : Prop :=
  ∀ (k : Fin (n + 1)) (u v : D.Node k), D.NodeEquiv u v → u = v

/-- A decision diagram `D` is restricted for `P` (`main.tex:148`) if `Sol(D) ⊆ Sol(P)` and every
optimal `r`-`T` path in `D` has weight at least the optimal objective value of `P`. -/
def IsRestrictedFor [AddCommMonoid W] [LE W] (D : DecisionDiagram n W)
    (P : MinimizationProblem n W) : Prop :=
  D.sol ⊆ P.sol ∧
    ∀ (p : D.Path), p.assignment ∈ D.opt → ∀ xP ∈ P.opt, P.obj xP ≤ p.weight

lemma isRestrictedFor_iff [AddCommMonoid W] [LE W] (D : DecisionDiagram n W)
    (P : MinimizationProblem n W) :
    D.IsRestrictedFor P ↔
      D.sol ⊆ P.sol ∧
      ∀ (p : D.Path), p.assignment ∈ D.opt → ∀ xP ∈ P.opt, P.obj xP ≤ p.weight :=
  Iff.rfl

/-! ### General Node-Removal Restriction of a Decision Diagram (§3.3) -/

/-- Restrict a decision diagram `D` by keeping only nodes satisfying `keep j u = true` on each
layer `j`, preserving all surviving arcs and their weights (`main.tex:229-231`). -/
@[expose]
def restrict (D : DecisionDiagram n W)
    (keep : (j : Fin (n + 1)) → D.Node j → Bool)
    (hroot : keep 0 D.root = true) (hterm : keep (Fin.last n) D.terminal = true) :
    DecisionDiagram n W where
  Node j := {u : D.Node j // keep j u = true}
  root := ⟨D.root, hroot⟩
  root_unique u := Subtype.ext (D.root_unique u.1)
  terminal := ⟨D.terminal, hterm⟩
  terminal_unique u := Subtype.ext (D.terminal_unique u.1)
  arcTarget j u d :=
    match D.arcTarget j u.1 d with
    | none => none
    | some v => if hv : keep j.succ v = true then some ⟨v, hv⟩ else none
  arcWeight j u d := D.arcWeight j u.1 d
  rootWeight := D.rootWeight

lemma restrict_arcTarget_eq_some_iff {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    {j : Fin n} {u : (D.restrict keep hroot hterm).Node j.castSucc}
    {v : (D.restrict keep hroot hterm).Node j.succ} {d : Bool} :
    (D.restrict keep hroot hterm).arcTarget j u d = some v ↔
      D.arcTarget j u.1 d = some v.1 := by
  dsimp only [restrict]
  cases h : D.arcTarget j u.1 d with
  | none => simp
  | some w =>
    simp only [Option.some.injEq]
    split_ifs with hw
    · constructor
      · intro heq
        exact congrArg Subtype.val (Option.some.inj heq)
      · intro heq
        congr 1
        exact Subtype.ext heq
    · constructor
      · intro hfalse; cases hfalse
      · intro heq; subst heq; exact absurd v.2 hw

lemma restrict_arcWeight {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    (j : Fin n) (u : (D.restrict keep hroot hterm).Node j.castSucc) (d : Bool) :
    (D.restrict keep hroot hterm).arcWeight j u d = D.arcWeight j u.1 d := by
  rfl

lemma restrict_terminal {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true} :
    (D.restrict keep hroot hterm).terminal = ⟨D.terminal, hterm⟩ := by
  rfl

/-- Embed a partial path of a restricted sub-DD into the parent DD `D`. -/
def restrictPartialPathEmbed {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true} :
    ∀ {k : Fin (n + 1)} {u : (D.restrict keep hroot hterm).Node k},
      (D.restrict keep hroot hterm).PartialPath k u → D.PartialPath k u.1
  | _, _, .nil => .nil
  | _, _, .snoc (j := j) (u := u) (v := v) p d harc =>
    PartialPath.snoc (restrictPartialPathEmbed p) d (by
      dsimp [restrict] at harc
      cases h : D.arcTarget j u.1 d with
      | none => simp [h] at harc
      | some w =>
        simp only [h] at harc
        split at harc
        · have hw := Option.some.inj harc
          have : w = v.1 := congrArg Subtype.val hw
          rw [this]
        · simp at harc)

lemma restrictPartialPathEmbed_weight [Add W] {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    {k : Fin (n + 1)} {u : (D.restrict keep hroot hterm).Node k}
    (p : (D.restrict keep hroot hterm).PartialPath k u) :
    (restrictPartialPathEmbed p).weight = p.weight := by
  induction p with
  | nil => rfl
  | snoc p d harc ih =>
    simp only [restrictPartialPathEmbed, PartialPath.weight_snoc, ih]
    rfl

/-- Embed an `r`-`T` path of a restricted sub-DD into the parent DD `D`. -/
def restrictPathEmbed {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    (p : (D.restrict keep hroot hterm).Path) : D.Path where
  assignment := p.assignment
  node j := (p.node j).1
  node_zero := congrArg Subtype.val p.node_zero
  node_last := congrArg Subtype.val p.node_last
  step j := by
    have hstep := p.step j
    dsimp [restrict] at hstep
    cases h : D.arcTarget j (p.node j.castSucc).1 (p.assignment j) with
    | none => simp [h] at hstep
    | some v =>
      simp only [h] at hstep
      split at hstep
      · have hv := Option.some.inj hstep
        have : v = (p.node j.succ).1 := congrArg Subtype.val hv
        rw [this]
      · simp at hstep

lemma restrictPathEmbed_assignment {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    (p : (D.restrict keep hroot hterm).Path) :
    (restrictPathEmbed p).assignment = p.assignment := by
  rfl

lemma restrictPathEmbed_weight [AddCommMonoid W] {D : DecisionDiagram n W}
    {keep : (j : Fin (n + 1)) → D.Node j → Bool}
    {hroot : keep 0 D.root = true} {hterm : keep (Fin.last n) D.terminal = true}
    (p : (D.restrict keep hroot hterm).Path) :
    (restrictPathEmbed p).weight = p.weight := by
  rfl

/-- Removing nodes from a decision diagram removes some `r`-`T` paths without adding any new ones
(`Sol(D') ⊆ Sol(D)`). -/
theorem restrict_sol_subset (D : DecisionDiagram n W)
    (keep : (j : Fin (n + 1)) → D.Node j → Bool)
    (hroot : keep 0 D.root = true) (hterm : keep (Fin.last n) D.terminal = true) :
    (D.restrict keep hroot hterm).sol ⊆ D.sol := by
  rintro x ⟨p, rfl⟩
  exact ⟨restrictPathEmbed p, rfl⟩

/-- Any node-removal restriction of an exact weight-preserving DD is a restricted DD for `P`
(`main.tex:229-231`). -/
theorem restrict_isRestrictedFor [AddCommMonoid W] [LE W] {D : DecisionDiagram n W}
    {P : MinimizationProblem n W} (hexact : D.IsExactWeightedFor P)
    (keep : (j : Fin (n + 1)) → D.Node j → Bool)
    (hroot : keep 0 D.root = true) (hterm : keep (Fin.last n) D.terminal = true) :
    (D.restrict keep hroot hterm).IsRestrictedFor P := by
  refine ⟨(restrict_sol_subset D keep hroot hterm).trans hexact.1.subset, ?_⟩
  intro p _ xP hxP
  have hmem : p.assignment ∈ P.sol := by
    rw [← hexact.1]
    exact ⟨restrictPathEmbed p, rfl⟩
  have hw : p.weight = P.obj p.assignment := by
    rw [← restrictPathEmbed_weight p, hexact.2 (restrictPathEmbed p), restrictPathEmbed_assignment]
  rw [hw]
  exact hxP.2 p.assignment hmem

/-- Every optimal assignment of a restricted sub-DD of an exact weight-preserving DD has objective
value at least that of any optimal assignment of `D` (and hence of `P`). -/
theorem restrict_opt_ge [AddCommMonoid W] [LE W] {D : DecisionDiagram n W}
    (keep : (j : Fin (n + 1)) → D.Node j → Bool)
    (hroot : keep 0 D.root = true) (hterm : keep (Fin.last n) D.terminal = true)
    {p' : (D.restrict keep hroot hterm).Path} {p : D.Path}
    (hp : ∀ q : D.Path, p.weight ≤ q.weight) :
    p.weight ≤ p'.weight := by
  rw [← restrictPathEmbed_weight p']
  exact hp (restrictPathEmbed p')

end DecisionDiagram

/-! ### Canonical Decision Diagram of a Dynamic Program (§3.2) -/

namespace DynamicProgram

variable {n : ℕ} {W : Type*}

/-- Construct the decision diagram associated with a dynamic program (`main.tex:204-207`). -/
@[expose]
def toDD (dp : DynamicProgram n W) : DecisionDiagram n W where
  Node := dp.State
  root := dp.root
  root_unique := dp.root_unique
  terminal := dp.terminal
  terminal_unique := dp.terminal_unique
  arcTarget := dp.trans
  arcWeight := dp.cost
  rootWeight := dp.rootVal

lemma toDD_root (dp : DynamicProgram n W) : dp.toDD.root = dp.root := by
  rfl

lemma toDD_terminal (dp : DynamicProgram n W) : dp.toDD.terminal = dp.terminal := by
  rfl

lemma toDD_arcTarget (dp : DynamicProgram n W) (j : Fin n) (u : dp.State j.castSucc) (d : Bool) :
    dp.toDD.arcTarget j u d = dp.trans j u d := by
  rfl

lemma toDD_arcWeight (dp : DynamicProgram n W) (j : Fin n) (u : dp.State j.castSucc) (d : Bool) :
    dp.toDD.arcWeight j u d = dp.cost j u d := by
  rfl

lemma toDD_rootWeight (dp : DynamicProgram n W) : dp.toDD.rootWeight = dp.rootVal := by
  rfl

lemma toDD_sol (dp : DynamicProgram n W) : dp.toDD.sol = dp.sol := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.node, p.node_zero, p.node_last, p.step⟩
  · rintro ⟨s, h0, hlast, hstep⟩
    exact ⟨⟨x, s, h0, hlast, hstep⟩, rfl⟩

lemma toDD_path_weight [AddCommMonoid W] (dp : DynamicProgram n W) (p : dp.toDD.Path) :
    p.weight = dp.evalTrajectory p.node p.assignment := by
  rfl

/-- If `dp` is a valid dynamic program for `P`, then `dp.toDD` is an exact weight-preserving
decision diagram for `P`, and `Opt(dp.toDD) = Opt(P)`. -/
theorem toDD_isExactWeightedFor [AddCommMonoid W] {dp : DynamicProgram n W}
    {P : MinimizationProblem n W} (hvalid : dp.IsValidFor P) :
    dp.toDD.IsExactWeightedFor P := by
  refine ⟨?_, ?_⟩
  · rw [dp.toDD_sol]
    ext x
    exact (hvalid.1 x).symm
  · intro p
    exact hvalid.2 p.assignment p.node ⟨p.node_zero, p.node_last, p.step⟩

end DynamicProgram

end Papers.arxiv_2110_05168
