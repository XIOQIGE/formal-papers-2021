module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Nikitin, Carlos Canudas-de-Wit, Paolo
   Frasca, "A Continuation Method for Large-Scale Modeling and Control: from ODEs to PDE, a
   Round Trip", arXiv:2101.10060 (v1), https://arxiv.org/abs/2101.10060. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2101_10060.LinearContinuation
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Nonlinear Computational-Graph Continuation and Multidimensional/Boundary Extensions

This module formalizes Section III and Section IV of Nikitin, Canudas-de-Wit, and Frasca,
`arXiv:2101.10060v1` (`ODE_to_PDE_paper.tex`, lines 616–938),
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.10060».nonlinearOdeRhs`, `Papers.«arxiv-2101.10060».CompGraph`,
  `Papers.«arxiv-2101.10060».ShiftEquivalent`, `Papers.«arxiv-2101.10060».AreSimilarInputs`,
  `Papers.«arxiv-2101.10060».similarInputSetoid`, `Papers.«arxiv-2101.10060».CompGraph.avgPosition`:
  nonlinear spatially invariant ODEs, rooted computational graphs, similar subgraph classes, and
  average leaf positions.
* `Papers.«arxiv-2101.10060».kuramotoGraph`, `Papers.«arxiv-2101.10060».kuramotoPdeRhs`,
  `Papers.«arxiv-2101.10060».CompGraph.SameStructure`, `Papers.«arxiv-2101.10060».commonRootLeft`,
  `Papers.«arxiv-2101.10060».commonRootRight`: Kuramoto oscillator graph continuation, structural
  equivalence of computational graphs, and universal common-root embedding.
* `Papers.«arxiv-2101.10060».periodicIndexLift`, `Papers.«arxiv-2101.10060».timeDepOdeRhs`,
  `Papers.«arxiv-2101.10060».timeDepPdeRhs`: periodic `ZMod n` and time-varying extensions.
* `Papers.«arxiv-2101.10060».multiIndexAbs`, `Papers.«arxiv-2101.10060».multiIndexPow`,
  `Papers.«arxiv-2101.10060».multiIndexFactorial`, `Papers.«arxiv-2101.10060».multidimPaperPdePoly`,
  `Papers.«arxiv-2101.10060».multidimExactPdePoly`, `Papers.«arxiv-2101.10060».spaceDepPdeRhs`,
  `Papers.«arxiv-2101.10060».unequalSpacingPdeRhs`, `Papers.«arxiv-2101.10060».heatOdeInterior`,
  `Papers.«arxiv-2101.10060».heatOdeRobinBc`, `Papers.«arxiv-2101.10060».indexDiffOdeRhs`:
  multidimensional, space-dependent, unequally spaced, ghost-cell boundary, and continuous-index
  extensions.

## Source correspondence

* `\label{nonlinear_ODE}`, Section III-A..C, Definitions 4–5, `\label{Kuramoto_ex}`,
  `\label{FIG_graph_sin}`, `\label{Kuramoto_PDE}` (`L616–724`): `nonlinearOdeRhs`, `CompGraph`,
  `CompGraph.eval`, `CompGraph.shift`, `ShiftEquivalent`, `shiftEquivalent_equivalence`,
  `AreSimilarInputs`, `similarInputSetoid`, `CompGraph.leaves`, `CompGraph.avgPosition`,
  `kuramotoLeftSin`, `kuramotoRightSin`, `kuramotoGraph`, `kuramotoGraph_eval`,
  `kuramotoGraph_eval_eq_nonlinearOdeRhs`, `kuramoto_left_leaves_similar`,
  `kuramoto_right_leaves_similar`, `kuramotoRightSin_eq_shift`, `kuramoto_sin_subgraphs_similar`,
  `kuramoto_leaf_succ_avgPosition`, `kuramotoLeftSin_avgPosition`, `kuramotoRightSin_avgPosition`,
  `kuramotoGraph_avgPosition`, `kuramotoSinSubexpr`, `kuramotoPdeRhs`,
  `linearPdeRhs_half_step_diff`, `kuramoto_step1_continuation`, `kuramoto_step2_continuation`,
  `kuramoto_step3_continuation`, `kuramotoPdeRhs_eq_second_order`.
* Section IV intro (`L729`, `L731`): `periodicIndexLift`, `linearOdeRhs_periodicIndexLift`,
  `nonlinearOdeRhs_periodicIndexLift`, `linearPdeRhs_periodic`, `timeDepOdeRhs`,
  `timeDepPointwiseCoeffs`, `timeDepPdeRhs`, `sum_mul_taylor_poly_eq_timeDepPdeRhs`,
  `timeDep_forall_isValidContinuation`.
* Section IV-A, `\label{pde_LTI_ND}` (`L736–753`): `multiIndexAbs`, `multiIndexPow`,
  `multiIndexPow_zero_zero`, `multiIndexFactorial`,
  `multiIndexFactorial_eq_abs_factorial_of_le_one`, `multidimContinuationCoeff`,
  `boundedMultiIndices`, `multiIndexPDeriv`, `multidimPaperPdePoly`, `multidimExactPdePoly`,
  `multidimPaperPdePoly_eq_exact_of_le_one`, `eval_multidimExactPdePoly_eq_sum_shift`,
  `multidimPaperPdePoly_ne_shift_sum_mixed_bilinear`.
* Section IV-B..E, Definition 6, Remark 1, `\label{FIG_graph_def6}`,
  `\label{linear_space_dependent_ODE}`, `\label{linear_space_dependent_PDE}`,
  `\label{linear_space_step_dependent_PDE}`, `\label{Heat_PDE}`..`\label{Heat_ODE_BC_continuation}`,
  `\label{FIG_boundary}`, `\label{SEC_pde_index}` (`L755–938`): `CompGraph.SameStructure`,
  `CompGraph.sameStructure_equivalence`, `CompGraph.sameStructure_shift`, `sameStructure_fig_def6`,
  `commonRootLeft`, `commonRootRight`, `sameStructure_commonRoot`, `spaceDepOdeRhs`,
  `spaceDepPointwiseCoeffs`, `spaceDepPdeRhs`, `spaceDepPdeRhs_eq_linearPdeRhs_at_node`,
  `spaceDep_forall_isValidContinuation`, `unequalSpacingPointwiseCoeffs`, `unequalSpacingPdeRhs`,
  `sum_mul_taylor_poly_eq_unequalSpacingPdeRhs`, `unequalSpacingPointwiseCoeffs_uniform`,
  `unequalSpacingPdeRhs_uniform`, `spaceDepPdeRhs_omit_zero_ne_ode`, `heatPdeRhs`,
  `heatOdeInterior`, `discretizeDerivGains_heat`, `heatOdeInterior_eq_linearOdeRhs`,
  `linearPdeRhs_heat`, `DirichletBc`, `NeumannBc`, `RobinBc`, `heatOdeDirichletBc`,
  `heatOdeNeumannBc`, `heatOdeRobinBc`, `heatOdeInterior_dirichlet_ghost`,
  `heatOdeInterior_eq_dirichlet_iff`, `linearPdeRhs_dirichlet_ghost_iff`,
  `heatOdeInterior_neumann_ghost`, `heatOdeInterior_eq_neumann_iff`,
  `linearPdeRhs_neumann_ghost_iff`, `heatOdeInterior_eq_robin_iff`,
  `heatOdeRobinBc_dirichlet`, `heatOdeRobinBc_neumann`, `linearPdeRhs_robin_ghost_iff`,
  `IsContinuousIndexInterpolation`, `indexDiffOdeRhs`, `linearPdeRhs_index_diff`.

## Formalization notes

* In Section IV-A, equation `(19)` (`\label{pde_LTI_ND}`, `L750`) divides the $h$-th
  multidimensional Taylor term by $|h|! = (\sum_{k=1}^n h_k)!$ (matching `L746`), whereas
  multivariate Taylor expansion divides by the multi-index factorial $h! = \prod_{k=1}^n h_k!$.
  They coincide whenever $|h| \le 1$ (`multiIndexFactorial_eq_abs_factorial_of_le_one`,
  `multidimPaperPdePoly_eq_exact_of_le_one`), but for $n = 2$, $d = 2$, $p(x_1, x_2) = x_1 x_2$,
  $s_1 = (1, 1)$, $a_1 = 1$, and $\Delta x = (1, 1)$ at $x = 0$, dividing by $|h|! = 2$ gives
  $1 / 2 \ne 1 = p(1, 1)$ (`multidimPaperPdePoly_ne_shift_sum_mixed_bilinear`), whereas dividing by
  $h!$ is exact for all multivariate polynomials of total degree at most $d$
  (`eval_multidimExactPdePoly_eq_sum_shift`).
* In Section IV-B (`\label{linear_space_dependent_PDE}`, `L767`) and Section IV-C
  (`\label{linear_space_step_dependent_PDE}`, `L853`), the PDE sums start at $k = 1$, omitting
  the $k = 0$ reaction term $c_0(x)\rho(x)$ (`spaceDepPdeRhs_omit_zero_ne_ode` proves the
  omitted sum fails on $\dot\rho_i = -\rho_i$ with $\rho \equiv 1$, giving $0 \ne -1$, whereas
  `spaceDepPdeRhs` and `unequalSpacingPdeRhs` give $-1$).
-/

public section

namespace Papers.arxiv_2101_10060

/-! ### Nonlinear Spatially Invariant Systems and Computational Graphs -/

/-- Right-hand side $F(\rho_{i+s_1}, \dots, \rho_{i+s_N})$ of a 1D spatially invariant nonlinear
ODE on `ℤ`. -/
def nonlinearOdeRhs {N : ℕ} (s : Fin N → ℤ) (F : (Fin N → ℝ) → ℝ) (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  F (fun j ↦ ρ (i + s j))
theorem nonlinearOdeRhs_def {N : ℕ} (s : Fin N → ℤ) (F : (Fin N → ℝ) → ℝ) :
    nonlinearOdeRhs s F = fun ρ i ↦ F (fun j ↦ ρ (i + s j)) := by rfl
@[simp] theorem nonlinearOdeRhs_apply {N : ℕ} (s : Fin N → ℤ) (F : (Fin N → ℝ) → ℝ)
    (ρ : ℤ → ℝ) (i : ℤ) : nonlinearOdeRhs s F ρ i = F (fun j ↦ ρ (i + s j)) := by rfl

/-- `nonlinearOdeRhs` specializes to `linearOdeRhs` for linear combinations of shifted states. -/
theorem nonlinearOdeRhs_linear {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    nonlinearOdeRhs s (fun v ↦ ∑ j : Fin N, a j * v j) ρ i = linearOdeRhs s a ρ i := by simp

/-- Rooted computational graph whose leaves sample spatial coordinates on `ℝ` and whose internal
nodes apply a scalar nonlinearity `op : ℝ → ℝ` to a weighted sum of child subgraphs. -/
inductive CompGraph : Type where
  | leaf (pos : ℝ) : CompGraph
  | node (op : ℝ → ℝ) (inputs : List (ℝ × CompGraph)) : CompGraph

private theorem CompGraph.induct {P : CompGraph → Prop} (hleaf : ∀ pos, P (.leaf pos))
    (hnode : ∀ op inputs, (∀ wg ∈ inputs, P wg.2) → P (.node op inputs)) : ∀ g, P g
  | .leaf pos => hleaf pos
  | .node op inputs => hnode op inputs (inductList inputs)
where
  inductList : ∀ inputs : List (ℝ × CompGraph), ∀ wg ∈ inputs, P wg.2
    | [], _, h => nomatch h
    | (_, g) :: rest, wg, h =>
      (List.mem_cons.mp h).elim (fun heq ↦ heq ▸ CompGraph.induct hleaf hnode g)
        (inductList rest wg)

/-- Evaluate a computational graph on a spatial profile `ρ : ℝ → ℝ`. -/
def CompGraph.eval (ρ : ℝ → ℝ) : CompGraph → ℝ
  | .leaf pos => ρ pos
  | .node op inputs => op (evalInputs ρ inputs)
where
  evalInputs (ρ : ℝ → ℝ) : List (ℝ × CompGraph) → ℝ
    | [] => 0
    | (w, g) :: rest => w * eval ρ g + evalInputs ρ rest

private lemma evalInputs_eq_foldr (ρ : ℝ → ℝ) : ∀ inputs : List (ℝ × CompGraph),
    CompGraph.eval.evalInputs ρ inputs = inputs.foldr (fun wg acc ↦ wg.1 * wg.2.eval ρ + acc) 0
  | [] => rfl
  | (_, _) :: rest => by simp [CompGraph.eval.evalInputs, evalInputs_eq_foldr ρ rest]

@[simp] theorem CompGraph.eval_leaf (ρ : ℝ → ℝ) (pos : ℝ) : (CompGraph.leaf pos).eval ρ = ρ pos :=
  by rfl
@[simp] theorem CompGraph.eval_node (ρ : ℝ → ℝ) (op : ℝ → ℝ) (inputs : List (ℝ × CompGraph)) :
    (CompGraph.node op inputs).eval ρ =
      op (inputs.foldr (fun wg acc ↦ wg.1 * wg.2.eval ρ + acc) 0) := by
  change op (CompGraph.eval.evalInputs ρ inputs) = _; rw [evalInputs_eq_foldr]

/-- Translate all leaf positions in a computational graph by a spatial shift `δ`. -/
def CompGraph.shift (δ : ℝ) : CompGraph → CompGraph
  | .leaf pos => .leaf (pos + δ)
  | .node op inputs => .node op (shiftInputs δ inputs)
where
  shiftInputs (δ : ℝ) : List (ℝ × CompGraph) → List (ℝ × CompGraph)
    | [] => []
    | (w, g) :: rest => (w, g.shift δ) :: shiftInputs δ rest

private lemma shiftInputs_eq_map (δ : ℝ) : ∀ inputs : List (ℝ × CompGraph),
    CompGraph.shift.shiftInputs δ inputs = inputs.map fun wg ↦ (wg.1, wg.2.shift δ)
  | [] => rfl
  | (_, _) :: rest => by simp [CompGraph.shift.shiftInputs, shiftInputs_eq_map δ rest]

@[simp] theorem CompGraph.shift_leaf (δ pos : ℝ) :
    (CompGraph.leaf pos).shift δ = .leaf (pos + δ) := by rfl
@[simp] theorem CompGraph.shift_node (δ : ℝ) (op : ℝ → ℝ) (inputs : List (ℝ × CompGraph)) :
    (CompGraph.node op inputs).shift δ = .node op (inputs.map fun wg ↦ (wg.1, wg.2.shift δ)) := by
  change CompGraph.node op (CompGraph.shift.shiftInputs δ inputs) = _; rw [shiftInputs_eq_map]

/-- Shifting a computational graph by `0` is the identity. -/
@[simp] theorem CompGraph.shift_zero (g : CompGraph) : g.shift 0 = g := by
  refine CompGraph.induct (P := fun g ↦ g.shift 0 = g) (by simp) (fun op inputs ih ↦ ?_) g
  suffices inputs.map (fun wg ↦ (wg.1, wg.2.shift 0)) = inputs by simp [this]
  induction inputs with
  | nil => rfl
  | cons wg rest ihL =>
    simp [ih wg List.mem_cons_self, ihL fun u hu ↦ ih u (List.mem_cons_of_mem _ hu)]

/-- Successive shifts of a computational graph add their displacements. -/
@[simp] theorem CompGraph.shift_shift (g : CompGraph) (δ₁ δ₂ : ℝ) :
    (g.shift δ₁).shift δ₂ = g.shift (δ₁ + δ₂) := by
  refine CompGraph.induct (P := fun g ↦ (g.shift δ₁).shift δ₂ = g.shift (δ₁ + δ₂))
    (fun pos ↦ by simp [add_assoc]) (fun op inputs ih ↦ ?_) g
  simp only [CompGraph.shift_node, List.map_map, CompGraph.node.injEq, true_and]
  exact List.map_congr_left fun wg hwg ↦ by simp [ih wg hwg]

/-- Evaluating a shifted computational graph equals evaluating the original graph on a shifted
spatial profile. -/
theorem CompGraph.eval_shift (g : CompGraph) (δ : ℝ) (ρ : ℝ → ℝ) :
    (g.shift δ).eval ρ = g.eval (fun x ↦ ρ (x + δ)) := by
  refine CompGraph.induct (P := fun g ↦ (g.shift δ).eval ρ = g.eval (fun x ↦ ρ (x + δ)))
    (by simp) (fun op inputs ih ↦ ?_) g
  simp only [CompGraph.shift_node, CompGraph.eval_node]; congr 1
  induction inputs with
  | nil => rfl
  | cons wg rest ihL =>
    simp [ih wg List.mem_cons_self, ihL fun u hu ↦ ih u (List.mem_cons_of_mem _ hu)]

/-! ### Similar Subgraphs and Subgraph Positions -/

/-- Two computational graphs are shift-equivalent if one is a uniform leaf shift of the other. -/
def ShiftEquivalent (g₁ g₂ : CompGraph) : Prop := ∃ δ : ℝ, g₂ = g₁.shift δ
@[simp] theorem shiftEquivalent_iff (g₁ g₂ : CompGraph) :
    ShiftEquivalent g₁ g₂ ↔ ∃ δ : ℝ, g₂ = g₁.shift δ := by rfl
theorem shiftEquivalent_refl (g : CompGraph) : ShiftEquivalent g g := ⟨0, by simp⟩
theorem shiftEquivalent_symm {g₁ g₂ : CompGraph} (h : ShiftEquivalent g₁ g₂) :
    ShiftEquivalent g₂ g₁ := by rcases h with ⟨δ, rfl⟩; exact ⟨-δ, by simp⟩
theorem shiftEquivalent_trans {g₁ g₂ g₃ : CompGraph} (h₁₂ : ShiftEquivalent g₁ g₂)
    (h₂₃ : ShiftEquivalent g₂ g₃) : ShiftEquivalent g₁ g₃ := by
  rcases h₁₂ with ⟨δ₁, rfl⟩; rcases h₂₃ with ⟨δ₂, rfl⟩; exact ⟨δ₁ + δ₂, by simp⟩

/-- `ShiftEquivalent` is an equivalence relation on `CompGraph`. -/
theorem shiftEquivalent_equivalence : Equivalence ShiftEquivalent :=
  ⟨shiftEquivalent_refl, shiftEquivalent_symm, shiftEquivalent_trans⟩

/-- Two subgraphs `g₁` and `g₂` are similar inputs to `inputs` if both appear as weighted inputs in
`inputs` and differ by a single uniform leaf shift. -/
def AreSimilarInputs (inputs : List (ℝ × CompGraph)) (g₁ g₂ : CompGraph) : Prop :=
  (∃ w₁ : ℝ, (w₁, g₁) ∈ inputs) ∧ (∃ w₂ : ℝ, (w₂, g₂) ∈ inputs) ∧ ShiftEquivalent g₁ g₂
@[simp] theorem areSimilarInputs_iff (inputs : List (ℝ × CompGraph)) (g₁ g₂ : CompGraph) :
    AreSimilarInputs inputs g₁ g₂ ↔
      (∃ w₁ : ℝ, (w₁, g₁) ∈ inputs) ∧ (∃ w₂ : ℝ, (w₂, g₂) ∈ inputs) ∧ ShiftEquivalent g₁ g₂ := by
  rfl

/-- Equivalence relation (`Setoid`) partitioning child subgraphs of a parent node into sets of
similar subgraphs. -/
def similarInputSetoid (inputs : List (ℝ × CompGraph)) :
    Setoid {g : CompGraph // ∃ w : ℝ, (w, g) ∈ inputs} where
  r u v := AreSimilarInputs inputs u.1 v.1
  iseqv := ⟨fun u ↦ ⟨u.2, u.2, shiftEquivalent_refl u.1⟩,
    fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, shiftEquivalent_symm h⟩,
    fun ⟨hu, _, h₁₂⟩ ⟨_, hw, h₂₃⟩ ↦ ⟨hu, hw, shiftEquivalent_trans h₁₂ h₂₃⟩⟩
@[simp] theorem similarInputSetoid_rel_iff (inputs : List (ℝ × CompGraph))
    (u v : {g : CompGraph // ∃ w : ℝ, (w, g) ∈ inputs}) :
    similarInputSetoid inputs u v ↔ ShiftEquivalent u.1 v.1 :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨u.2, v.2, h⟩⟩

/-- Left-to-right list of leaf positions of a computational graph. -/
def CompGraph.leaves : CompGraph → List ℝ
  | .leaf pos => [pos]
  | .node _ inputs => leavesInputs inputs
where
  leavesInputs : List (ℝ × CompGraph) → List ℝ
    | [] => []
    | (_, g) :: rest => g.leaves ++ leavesInputs rest

private lemma leavesInputs_eq_flatMap : ∀ inputs : List (ℝ × CompGraph),
    CompGraph.leaves.leavesInputs inputs = inputs.flatMap fun wg ↦ wg.2.leaves
  | [] => rfl
  | (_, _) :: rest => by simp [CompGraph.leaves.leavesInputs, leavesInputs_eq_flatMap rest]

@[simp] theorem CompGraph.leaves_leaf (pos : ℝ) : (CompGraph.leaf pos).leaves = [pos] := by rfl
@[simp] theorem CompGraph.leaves_node (op : ℝ → ℝ) (inputs : List (ℝ × CompGraph)) :
    (CompGraph.node op inputs).leaves = inputs.flatMap fun wg ↦ wg.2.leaves := by
  change CompGraph.leaves.leavesInputs inputs = _; rw [leavesInputs_eq_flatMap]

/-- Shifting a computational graph shifts every entry in its leaf list by `δ`. -/
theorem CompGraph.leaves_shift (g : CompGraph) (δ : ℝ) :
    (g.shift δ).leaves = g.leaves.map (· + δ) := by
  refine CompGraph.induct (P := fun g ↦ (g.shift δ).leaves = g.leaves.map (· + δ))
    (by simp) (fun op inputs ih ↦ ?_) g
  simp only [CompGraph.shift_node, CompGraph.leaves_node]
  induction inputs with
  | nil => rfl
  | cons wg rest ihL =>
    simp [ih wg List.mem_cons_self, ihL fun u hu ↦ ih u (List.mem_cons_of_mem _ hu)]

/-- Spatial position of a subgraph defined as the arithmetic mean of its leaf positions. -/
noncomputable def CompGraph.avgPosition (g : CompGraph) : ℝ :=
  g.leaves.sum / (g.leaves.length : ℝ)
theorem CompGraph.avgPosition_def (g : CompGraph) :
    g.avgPosition = g.leaves.sum / (g.leaves.length : ℝ) := by rfl
@[simp] theorem CompGraph.avgPosition_leaf (pos : ℝ) : (CompGraph.leaf pos).avgPosition = pos := by
  simp [CompGraph.avgPosition]

private lemma list_map_add_sum (δ : ℝ) :
    ∀ l : List ℝ, (l.map (· + δ)).sum = l.sum + (l.length : ℝ) * δ
  | [] => by simp
  | _ :: rest => by simp [list_map_add_sum δ rest]; ring

/-- Shifting a computational graph with at least one leaf shifts `avgPosition` by `δ`. -/
theorem CompGraph.avgPosition_shift {g : CompGraph} (hg : g.leaves ≠ []) (δ : ℝ) :
    (g.shift δ).avgPosition = g.avgPosition + δ := by
  have hlen : (g.leaves.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hg).ne'
  rw [CompGraph.avgPosition_def, CompGraph.avgPosition_def, CompGraph.leaves_shift,
    list_map_add_sum, List.length_map]
  field_simp [hlen]

/-! ### Kuramoto Computational Graph and Nonlinear PDE Continuation -/

/-- Left sine subgraph $\sin(\rho_i - \rho_{i-1})$ of the coupled Kuramoto oscillator system. -/
noncomputable def kuramotoLeftSin (i : ℝ) : CompGraph :=
  .node Real.sin [(-1, .leaf (i - 1)), (1, .leaf i)]
theorem kuramotoLeftSin_def (i : ℝ) :
    kuramotoLeftSin i = .node Real.sin [(-1, .leaf (i - 1)), (1, .leaf i)] := by rfl

/-- Right sine subgraph $\sin(\rho_{i+1} - \rho_i)$ of the coupled Kuramoto oscillator system. -/
noncomputable def kuramotoRightSin (i : ℝ) : CompGraph :=
  .node Real.sin [(-1, .leaf i), (1, .leaf (i + 1))]
theorem kuramotoRightSin_def (i : ℝ) :
    kuramotoRightSin i = .node Real.sin [(-1, .leaf i), (1, .leaf (i + 1))] := by rfl

/-- Rooted computational graph for $\sin(\rho_{i+1} - \rho_i) - \sin(\rho_i - \rho_{i-1})$. -/
noncomputable def kuramotoGraph (i : ℝ) : CompGraph :=
  .node id [(-1, kuramotoLeftSin i), (1, kuramotoRightSin i)]
theorem kuramotoGraph_def (i : ℝ) :
    kuramotoGraph i = .node id [(-1, kuramotoLeftSin i), (1, kuramotoRightSin i)] := by rfl

/-- Evaluating `kuramotoGraph i` yields $\sin(\rho(i+1) - \rho(i)) - \sin(\rho(i) - \rho(i-1))$. -/
@[simp] theorem kuramotoGraph_eval (ρ : ℝ → ℝ) (i : ℝ) :
    (kuramotoGraph i).eval ρ = Real.sin (ρ (i + 1) - ρ i) - Real.sin (ρ i - ρ (i - 1)) := by
  simp only [kuramotoGraph, kuramotoLeftSin, kuramotoRightSin, CompGraph.eval_node,
    CompGraph.eval_leaf, List.foldr_cons, List.foldr_nil, id_eq]
  have h1 : -1 * ρ (i - 1) + (1 * ρ i + 0) = ρ i - ρ (i - 1) := by ring
  have h2 : -1 * ρ i + (1 * ρ (i + 1) + 0) = ρ (i + 1) - ρ i := by ring
  rw [h1, h2]; ring

/-- At integer nodes, `kuramotoGraph` agrees with `nonlinearOdeRhs` on stencil `(-1, 0, 1)`. -/
theorem kuramotoGraph_eval_eq_nonlinearOdeRhs (ρ : ℝ → ℝ) (i : ℤ) :
    (kuramotoGraph (i : ℝ)).eval ρ =
      nonlinearOdeRhs ![-1, 0, 1] (fun v ↦ Real.sin (v 2 - v 1) - Real.sin (v 1 - v 0))
        (fun m : ℤ ↦ ρ (m : ℝ)) i := by
  simp [sub_eq_add_neg, add_comm]

/-- Similarity of the leaf subgraphs $\rho_{i-1}$ and $\rho_i$ inside `kuramotoLeftSin i`. -/
theorem kuramoto_left_leaves_similar (i : ℝ) :
    ShiftEquivalent (.leaf (i - 1)) (.leaf i) ∧
      AreSimilarInputs [(-1, .leaf (i - 1)), (1, .leaf i)] (.leaf (i - 1)) (.leaf i) := by
  have hs : ShiftEquivalent (.leaf (i - 1)) (.leaf i) := ⟨1, by simp⟩
  exact ⟨hs, ⟨-1, by simp⟩, ⟨1, by simp⟩, hs⟩

/-- Similarity of the leaf subgraphs $\rho_i$ and $\rho_{i+1}$ inside `kuramotoRightSin i`. -/
theorem kuramoto_right_leaves_similar (i : ℝ) :
    ShiftEquivalent (.leaf i) (.leaf (i + 1)) ∧
      AreSimilarInputs [(-1, .leaf i), (1, .leaf (i + 1))] (.leaf i) (.leaf (i + 1)) := by
  have hs : ShiftEquivalent (.leaf i) (.leaf (i + 1)) := ⟨1, by simp⟩
  exact ⟨hs, ⟨-1, by simp⟩, ⟨1, by simp⟩, hs⟩

/-- `kuramotoRightSin i` is obtained from `kuramotoLeftSin i` by shifting leaves by `1`. -/
theorem kuramotoRightSin_eq_shift (i : ℝ) :
    kuramotoRightSin i = (kuramotoLeftSin i).shift 1 := by simp [kuramotoRightSin, kuramotoLeftSin]

/-- Similarity of the two sine subgraphs as inputs to the root of `kuramotoGraph i`. -/
theorem kuramoto_sin_subgraphs_similar (i : ℝ) :
    ShiftEquivalent (kuramotoLeftSin i) (kuramotoRightSin i) ∧
      AreSimilarInputs [(-1, kuramotoLeftSin i), (1, kuramotoRightSin i)]
        (kuramotoLeftSin i) (kuramotoRightSin i) :=
  let hs : ShiftEquivalent (kuramotoLeftSin i) (kuramotoRightSin i) :=
    ⟨1, kuramotoRightSin_eq_shift i⟩
  ⟨hs, ⟨-1, by simp⟩, ⟨1, by simp⟩, hs⟩

/-- Position of leaf $\rho_{i+1}$ equals $i + 1$. -/
theorem kuramoto_leaf_succ_avgPosition (i : ℝ) :
    (CompGraph.leaf (i + 1)).avgPosition = i + 1 := by simp

/-- Average leaf position of `kuramotoLeftSin i` equals $i - 1 / 2$. -/
theorem kuramotoLeftSin_avgPosition (i : ℝ) : (kuramotoLeftSin i).avgPosition = i - 1 / 2 := by
  simp [kuramotoLeftSin, CompGraph.avgPosition]; ring

/-- Average leaf position of `kuramotoRightSin i` equals $i + 1 / 2$. -/
theorem kuramotoRightSin_avgPosition (i : ℝ) : (kuramotoRightSin i).avgPosition = i + 1 / 2 := by
  simp [kuramotoRightSin, CompGraph.avgPosition]; ring

/-- Average leaf position of `kuramotoGraph i` equals the root coordinate $i$. -/
theorem kuramotoGraph_avgPosition (i : ℝ) : (kuramotoGraph i).avgPosition = i := by
  simp [kuramotoGraph, kuramotoLeftSin, kuramotoRightSin, CompGraph.avgPosition]; ring

/-- Intermediate continued sine subexpression $\sin(\Delta x \, \partial_x \rho(y))$. -/
noncomputable def kuramotoSinSubexpr (Δx : ℝ) (ρ : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.sin (Δx * deriv ρ y)
theorem kuramotoSinSubexpr_def (Δx : ℝ) :
    kuramotoSinSubexpr Δx = fun ρ y ↦ Real.sin (Δx * deriv ρ y) := by rfl
@[simp] theorem kuramotoSinSubexpr_apply (Δx : ℝ) (ρ : ℝ → ℝ) (y : ℝ) :
    kuramotoSinSubexpr Δx ρ y = Real.sin (Δx * deriv ρ y) := by rfl

/-- Right-hand side $\Delta x \, \partial_x (\sin(\Delta x \, \partial_x \rho))(x)$ of the
continued nonlinear Kuramoto PDE. -/
noncomputable def kuramotoPdeRhs (Δx : ℝ) (ρ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Δx * deriv (fun y ↦ Real.sin (Δx * deriv ρ y)) x
theorem kuramotoPdeRhs_def (Δx : ℝ) :
    kuramotoPdeRhs Δx = fun ρ x ↦ Δx * deriv (fun y ↦ Real.sin (Δx * deriv ρ y)) x := by rfl
@[simp] theorem kuramotoPdeRhs_apply (Δx : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    kuramotoPdeRhs Δx ρ x = Δx * deriv (fun y ↦ Real.sin (Δx * deriv ρ y)) x := by rfl

/-- Order-1 linear continuation of $f(y + \Delta x / 2) - f(y - \Delta x / 2)$ (shifts $(1, -1)$ in
half-step units $\Delta x / 2$) produces $\Delta x \, \partial_x f(y)$. -/
theorem linearPdeRhs_half_step_diff (Δx : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    linearPdeRhs 1 (Δx / 2) (continuationCoeffs 1 ![1, -1] ![1, -1]) f y = Δx * deriv f y := by
  rw [linearPdeRhs_apply, Fin.sum_univ_two, continuationCoeffs_apply, continuationCoeffs_apply,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg,
    Fin.val_zero, pow_zero, Fin.val_one, pow_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- First step of Kuramoto continuation: composing `Real.sin` with the order-1 continuation of
$\rho_{i+1} - \rho_i$ at $x_{i + 1/2}$ produces `kuramotoSinSubexpr`. -/
theorem kuramoto_step1_continuation (Δx : ℝ) (ρ : ℝ → ℝ) (xHalfRight : ℝ) :
    Real.sin (linearPdeRhs 1 (Δx / 2) (continuationCoeffs 1 ![1, -1] ![1, -1]) ρ xHalfRight) =
      kuramotoSinSubexpr Δx ρ xHalfRight := by
  rw [linearPdeRhs_half_step_diff, kuramotoSinSubexpr_apply]

/-- Second step of Kuramoto continuation: composing `Real.sin` with the order-1 continuation of
$\rho_i - \rho_{i-1}$ at $x_{i - 1/2}$ produces `kuramotoSinSubexpr`. -/
theorem kuramoto_step2_continuation (Δx : ℝ) (ρ : ℝ → ℝ) (xHalfLeft : ℝ) :
    Real.sin (linearPdeRhs 1 (Δx / 2) (continuationCoeffs 1 ![1, -1] ![1, -1]) ρ xHalfLeft) =
      kuramotoSinSubexpr Δx ρ xHalfLeft := by
  rw [linearPdeRhs_half_step_diff, kuramotoSinSubexpr_apply]

/-- Third step of Kuramoto continuation: order-1 continuation of the half-shifted difference of
`kuramotoSinSubexpr` around $x$ yields `kuramotoPdeRhs Δx ρ x`. -/
theorem kuramoto_step3_continuation (Δx : ℝ) (ρ : ℝ → ℝ) (x : ℝ) :
    linearPdeRhs 1 (Δx / 2) (continuationCoeffs 1 ![1, -1] ![1, -1])
      (kuramotoSinSubexpr Δx ρ) x = kuramotoPdeRhs Δx ρ x := by
  rw [linearPdeRhs_half_step_diff, kuramotoSinSubexpr_def, kuramotoPdeRhs_apply]

/-- Explicit second-order diffusive form $\Delta x^2 \cos(\Delta x \, \rho'(x)) \rho''(x)$ of
`kuramotoPdeRhs` for $C^2$ profiles. -/
theorem kuramotoPdeRhs_eq_second_order {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (Δx x : ℝ) :
    kuramotoPdeRhs Δx ρ x = Δx ^ 2 * Real.cos (Δx * deriv ρ x) * iteratedDeriv 2 ρ x := by
  have hdiff1 : Differentiable ℝ (iteratedDeriv 1 ρ) :=
    hρ.differentiable_iteratedDeriv 1 (by norm_num)
  have hd1 : HasDerivAt (deriv ρ) (iteratedDeriv 2 ρ x) x := by
    rw [show iteratedDeriv 2 ρ x = deriv (deriv ρ) x by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (iteratedDeriv_one (f := ρ) ▸ hdiff1 x).hasDerivAt
  rw [kuramotoPdeRhs_apply, ((hd1.const_mul Δx).sin).deriv]; ring

/-! ### Computational Graphs with the Same Structure -/

/-- Structural equivalence of computational graphs: leaves match leaves, and internal nodes carry
the same scalar nonlinearity with mutually matching child subgraph structures. -/
def CompGraph.SameStructure : CompGraph → CompGraph → Prop
  | .leaf _, .leaf _ => True
  | .leaf _, .node _ _ => False
  | .node _ _, .leaf _ => False
  | .node op₁ ins₁, .node op₂ ins₂ => op₁ = op₂ ∧ allMatchFwd ins₁ ins₂ ∧ allMatchBwd ins₁ ins₂
where
  hasMatchR (g₁ : CompGraph) : List (ℝ × CompGraph) → Prop
    | [] => False
    | (_, g₂) :: rest => SameStructure g₁ g₂ ∨ hasMatchR g₁ rest
  allMatchFwd : List (ℝ × CompGraph) → List (ℝ × CompGraph) → Prop
    | [], _ => True
    | (_, g₁) :: rest, ins₂ => hasMatchR g₁ ins₂ ∧ allMatchFwd rest ins₂
  hasMatchL : List (ℝ × CompGraph) → CompGraph → Prop
    | [], _ => False
    | (_, g₁) :: rest, g₂ => SameStructure g₁ g₂ ∨ hasMatchL rest g₂
  allMatchBwd (ins₁ : List (ℝ × CompGraph)) : List (ℝ × CompGraph) → Prop
    | [] => True
    | (_, g₂) :: rest => hasMatchL ins₁ g₂ ∧ allMatchBwd ins₁ rest

private lemma hasMatchR_iff (g₁ : CompGraph) : ∀ ins₂ : List (ℝ × CompGraph),
    CompGraph.SameStructure.hasMatchR g₁ ins₂ ↔ ∃ wg₂ ∈ ins₂, CompGraph.SameStructure g₁ wg₂.2
  | [] => by rw [CompGraph.SameStructure.hasMatchR]; simp
  | (_, _) :: rest => by rw [CompGraph.SameStructure.hasMatchR, hasMatchR_iff g₁ rest]; simp

private lemma allMatchFwd_iff (ins₂ : List (ℝ × CompGraph)) : ∀ ins₁ : List (ℝ × CompGraph),
    CompGraph.SameStructure.allMatchFwd ins₁ ins₂ ↔
      ∀ wg₁ ∈ ins₁, ∃ wg₂ ∈ ins₂, CompGraph.SameStructure wg₁.2 wg₂.2
  | [] => by rw [CompGraph.SameStructure.allMatchFwd]; simp
  | (_, _) :: rest => by
    rw [CompGraph.SameStructure.allMatchFwd, hasMatchR_iff, allMatchFwd_iff ins₂ rest]; simp

private lemma hasMatchL_iff (g₂ : CompGraph) : ∀ ins₁ : List (ℝ × CompGraph),
    CompGraph.SameStructure.hasMatchL ins₁ g₂ ↔ ∃ wg₁ ∈ ins₁, CompGraph.SameStructure wg₁.2 g₂
  | [] => by rw [CompGraph.SameStructure.hasMatchL]; simp
  | (_, _) :: rest => by rw [CompGraph.SameStructure.hasMatchL, hasMatchL_iff g₂ rest]; simp

private lemma allMatchBwd_iff (ins₁ : List (ℝ × CompGraph)) : ∀ ins₂ : List (ℝ × CompGraph),
    CompGraph.SameStructure.allMatchBwd ins₁ ins₂ ↔
      ∀ wg₂ ∈ ins₂, ∃ wg₁ ∈ ins₁, CompGraph.SameStructure wg₁.2 wg₂.2
  | [] => by rw [CompGraph.SameStructure.allMatchBwd]; simp
  | (_, _) :: rest => by
    rw [CompGraph.SameStructure.allMatchBwd, hasMatchL_iff, allMatchBwd_iff ins₁ rest]; simp

@[simp] theorem CompGraph.sameStructure_leaf (p₁ p₂ : ℝ) :
    CompGraph.SameStructure (.leaf p₁) (.leaf p₂) := by rw [CompGraph.SameStructure]; trivial
@[simp] theorem CompGraph.not_sameStructure_leaf_node (p : ℝ) (op : ℝ → ℝ)
    (ins : List (ℝ × CompGraph)) : ¬ CompGraph.SameStructure (.leaf p) (.node op ins) := by
  rw [CompGraph.SameStructure]; exact not_false
@[simp] theorem CompGraph.not_sameStructure_node_leaf (op : ℝ → ℝ)
    (ins : List (ℝ × CompGraph)) (p : ℝ) : ¬ CompGraph.SameStructure (.node op ins) (.leaf p) := by
  rw [CompGraph.SameStructure]; exact not_false
@[simp] theorem CompGraph.sameStructure_node_iff (op₁ op₂ : ℝ → ℝ)
    (ins₁ ins₂ : List (ℝ × CompGraph)) :
    CompGraph.SameStructure (.node op₁ ins₁) (.node op₂ ins₂) ↔
      op₁ = op₂ ∧ (∀ wg₁ ∈ ins₁, ∃ wg₂ ∈ ins₂, CompGraph.SameStructure wg₁.2 wg₂.2) ∧
        (∀ wg₂ ∈ ins₂, ∃ wg₁ ∈ ins₁, CompGraph.SameStructure wg₁.2 wg₂.2) := by
  rw [CompGraph.SameStructure, allMatchFwd_iff, allMatchBwd_iff]

theorem CompGraph.sameStructure_refl (g : CompGraph) : g.SameStructure g := by
  refine CompGraph.induct (P := fun g ↦ g.SameStructure g) (by simp) (fun _ _ ih ↦ ?_) g
  rw [CompGraph.sameStructure_node_iff]
  exact ⟨rfl, fun wg h ↦ ⟨wg, h, ih wg h⟩, fun wg h ↦ ⟨wg, h, ih wg h⟩⟩

theorem CompGraph.sameStructure_symm {g₁ g₂ : CompGraph} (h : g₁.SameStructure g₂) :
    g₂.SameStructure g₁ := by
  refine CompGraph.induct (P := fun g₁ ↦ ∀ g₂, g₁.SameStructure g₂ → g₂.SameStructure g₁)
    (fun _ g₂ h ↦ by cases g₂ <;> simp_all) (fun op₁ ins₁ ih g₂ h ↦ ?_) g₁ g₂ h
  cases g₂ with
  | leaf _ => simp at h
  | node op₂ ins₂ =>
    rcases (CompGraph.sameStructure_node_iff _ _ _ _).mp h with ⟨rfl, hfwd, hbwd⟩
    rw [CompGraph.sameStructure_node_iff]
    exact ⟨rfl, fun wg₂ h₂ ↦ let ⟨wg₁, h₁, hs⟩ := hbwd wg₂ h₂; ⟨wg₁, h₁, ih wg₁ h₁ wg₂.2 hs⟩,
      fun wg₁ h₁ ↦ let ⟨wg₂, h₂, hs⟩ := hfwd wg₁ h₁; ⟨wg₂, h₂, ih wg₁ h₁ wg₂.2 hs⟩⟩

theorem CompGraph.sameStructure_trans {g₁ g₂ g₃ : CompGraph}
    (h₁₂ : g₁.SameStructure g₂) (h₂₃ : g₂.SameStructure g₃) : g₁.SameStructure g₃ := by
  refine CompGraph.induct
    (P := fun g₁ ↦ ∀ g₂ g₃, g₁.SameStructure g₂ → g₂.SameStructure g₃ → g₁.SameStructure g₃)
    (fun _ g₂ g₃ h₁₂ h₂₃ ↦ by cases g₂ <;> cases g₃ <;> simp_all)
    (fun op₁ ins₁ ih g₂ g₃ h₁₂ h₂₃ ↦ ?_) g₁ g₂ g₃ h₁₂ h₂₃
  cases g₂ with
  | leaf _ => simp at h₁₂
  | node op₂ ins₂ =>
    cases g₃ with
    | leaf _ => simp at h₂₃
    | node op₃ ins₃ =>
      rcases (CompGraph.sameStructure_node_iff _ _ _ _).mp h₁₂ with ⟨rfl, hfwd₁₂, hbwd₁₂⟩
      rcases (CompGraph.sameStructure_node_iff _ _ _ _).mp h₂₃ with ⟨rfl, hfwd₂₃, hbwd₂₃⟩
      rw [CompGraph.sameStructure_node_iff]
      refine ⟨rfl, fun wg₁ h₁ ↦ ?_, fun wg₃ h₃ ↦ ?_⟩
      · obtain ⟨wg₂, h₂, hs₁₂⟩ := hfwd₁₂ wg₁ h₁; obtain ⟨wg₃, h₃, hs₂₃⟩ := hfwd₂₃ wg₂ h₂
        exact ⟨wg₃, h₃, ih wg₁ h₁ wg₂.2 wg₃.2 hs₁₂ hs₂₃⟩
      · obtain ⟨wg₂, h₂, hs₂₃⟩ := hbwd₂₃ wg₃ h₃; obtain ⟨wg₁, h₁, hs₁₂⟩ := hbwd₁₂ wg₂ h₂
        exact ⟨wg₁, h₁, ih wg₁ h₁ wg₂.2 wg₃.2 hs₁₂ hs₂₃⟩

/-- `CompGraph.SameStructure` is an equivalence relation. -/
theorem CompGraph.sameStructure_equivalence : Equivalence CompGraph.SameStructure :=
  ⟨CompGraph.sameStructure_refl, CompGraph.sameStructure_symm, CompGraph.sameStructure_trans⟩

/-- Shifting leaf positions preserves `SameStructure`. -/
theorem CompGraph.sameStructure_shift (g : CompGraph) (δ : ℝ) : g.SameStructure (g.shift δ) := by
  refine CompGraph.induct (P := fun g ↦ g.SameStructure (g.shift δ)) (by simp)
    (fun op inputs ih ↦ ?_) g
  rw [CompGraph.shift_node, CompGraph.sameStructure_node_iff]
  refine ⟨rfl, fun wg h ↦ ⟨(wg.1, wg.2.shift δ), List.mem_map_of_mem h, ih wg h⟩, fun wg' h' ↦ ?_⟩
  rcases List.mem_map.mp h' with ⟨wg, h, rfl⟩; exact ⟨wg, h, ih wg h⟩

/-- Shift-equivalent computational graphs have the same structure. -/
theorem ShiftEquivalent.sameStructure {g₁ g₂ : CompGraph} (h : ShiftEquivalent g₁ g₂) :
    g₁.SameStructure g₂ := by rcases h with ⟨δ, rfl⟩; exact g₁.sameStructure_shift δ

/-- Structural equivalence when two child subgraphs of the same kind merge into one in the second
graph, regardless of edge weights or multiplicity. -/
theorem sameStructure_fig_def6 (F : ℝ → ℝ) (a₁₁ a₁₂ a₁₃ a₂₁ a₂₂ : ℝ)
    {g₁ g₂ h₁ hh₁ h₂ : CompGraph} (hg : g₁.SameStructure g₂) (hh : h₁.SameStructure h₂)
    (hhh : hh₁.SameStructure h₂) :
    CompGraph.SameStructure (.node F [(a₁₁, g₁), (a₁₂, h₁), (a₁₃, hh₁)])
      (.node F [(a₂₁, g₂), (a₂₂, h₂)]) := by
  rw [CompGraph.sameStructure_node_iff]; refine ⟨rfl, fun wg₁ h₁ ↦ ?_, fun wg₂ h₂ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
    rcases h₁ with rfl | rfl | rfl
    · exact ⟨(a₂₁, g₂), by simp, hg⟩
    · exact ⟨(a₂₂, h₂), by simp, hh⟩
    · exact ⟨(a₂₂, h₂), by simp, hhh⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₂
    rcases h₂ with rfl | rfl
    · exact ⟨(a₁₁, g₁), by simp, hg⟩
    · exact ⟨(a₁₂, h₁), by simp, hh⟩

/-- Common-root embedding $1 \cdot g_1 + 0 \cdot g_2$ preserving the value of `g₁`. -/
def commonRootLeft (g₁ g₂ : CompGraph) : CompGraph := .node id [(1, g₁), (0, g₂)]
theorem commonRootLeft_def (g₁ g₂ : CompGraph) :
    commonRootLeft g₁ g₂ = .node id [(1, g₁), (0, g₂)] := by rfl

/-- Common-root embedding $0 \cdot g_1 + 1 \cdot g_2$ preserving the value of `g₂`. -/
def commonRootRight (g₁ g₂ : CompGraph) : CompGraph := .node id [(0, g₁), (1, g₂)]
theorem commonRootRight_def (g₁ g₂ : CompGraph) :
    commonRootRight g₁ g₂ = .node id [(0, g₁), (1, g₂)] := by rfl

/-- Any two computational graphs become structurally equivalent under `commonRootLeft` and
`commonRootRight`. -/
theorem sameStructure_commonRoot (g₁ g₂ : CompGraph) :
    CompGraph.SameStructure (commonRootLeft g₁ g₂) (commonRootRight g₁ g₂) := by
  rw [commonRootLeft, commonRootRight, CompGraph.sameStructure_node_iff]
  refine ⟨rfl, fun wg₁ h₁ ↦ ?_, fun wg₂ h₂ ↦ ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
    rcases h₁ with rfl | rfl
    · exact ⟨(0, g₁), by simp, g₁.sameStructure_refl⟩
    · exact ⟨(1, g₂), by simp, g₂.sameStructure_refl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₂
    rcases h₂ with rfl | rfl
    · exact ⟨(1, g₁), by simp, g₁.sameStructure_refl⟩
    · exact ⟨(0, g₂), by simp, g₂.sameStructure_refl⟩

@[simp] theorem commonRootLeft_eval (g₁ g₂ : CompGraph) (ρ : ℝ → ℝ) :
    (commonRootLeft g₁ g₂).eval ρ = g₁.eval ρ := by simp [commonRootLeft]
@[simp] theorem commonRootRight_eval (g₁ g₂ : CompGraph) (ρ : ℝ → ℝ) :
    (commonRootRight g₁ g₂).eval ρ = g₂.eval ρ := by simp [commonRootRight]

/-! ### Multidimensional Linear Continuation -/

/-- Multi-index length $|h| = \sum_{k=1}^n h_k$. -/
def multiIndexAbs {n : ℕ} (h : Fin n → ℕ) : ℕ := ∑ k : Fin n, h k
theorem multiIndexAbs_def (n : ℕ) : multiIndexAbs (n := n) = fun h ↦ ∑ k : Fin n, h k := by rfl
@[simp] theorem multiIndexAbs_apply {n : ℕ} (h : Fin n → ℕ) :
    multiIndexAbs h = ∑ k : Fin n, h k := by rfl
theorem multiIndexAbs_zero (n : ℕ) : multiIndexAbs (0 : Fin n → ℕ) = 0 := by simp

/-- Multi-index power $x^h = \prod_{k=1}^n x_k^{h_k}$ with $0^0 = 1$. -/
def multiIndexPow {n : ℕ} (x : Fin n → ℝ) (h : Fin n → ℕ) : ℝ := ∏ k : Fin n, x k ^ h k
theorem multiIndexPow_def (n : ℕ) :
    multiIndexPow (n := n) = fun x h ↦ ∏ k : Fin n, x k ^ h k := by rfl
@[simp] theorem multiIndexPow_apply {n : ℕ} (x : Fin n → ℝ) (h : Fin n → ℕ) :
    multiIndexPow x h = ∏ k : Fin n, x k ^ h k := by rfl
theorem multiIndexPow_zero_right {n : ℕ} (x : Fin n → ℝ) : multiIndexPow x 0 = 1 := by simp

/-- Convention $0^0 = 1$ for `multiIndexPow` at the zero vector and zero multi-index. -/
theorem multiIndexPow_zero_zero (n : ℕ) : multiIndexPow (0 : Fin n → ℝ) 0 = 1 := by simp

theorem multiIndexPow_mul {n : ℕ} (x y : Fin n → ℝ) (h : Fin n → ℕ) :
    multiIndexPow (fun k ↦ x k * y k) h = multiIndexPow x h * multiIndexPow y h := by
  simp [mul_pow, Finset.prod_mul_distrib]

/-- Multi-index factorial $h! = \prod_{k=1}^n h_k!$. -/
def multiIndexFactorial {n : ℕ} (h : Fin n → ℕ) : ℕ := ∏ k : Fin n, (h k).factorial
theorem multiIndexFactorial_def (n : ℕ) :
    multiIndexFactorial (n := n) = fun h ↦ ∏ k : Fin n, (h k).factorial := by rfl
@[simp] theorem multiIndexFactorial_apply {n : ℕ} (h : Fin n → ℕ) :
    multiIndexFactorial h = ∏ k : Fin n, (h k).factorial := by rfl

private lemma factorial_eq_one_of_le_one {m : ℕ} (hm : m ≤ 1) : m.factorial = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl <;> rfl

/-- When $|h| \le 1$, the multi-index factorial $h!$ agrees with $(|h|)!$. -/
theorem multiIndexFactorial_eq_abs_factorial_of_le_one {n : ℕ} {h : Fin n → ℕ}
    (hh : multiIndexAbs h ≤ 1) : multiIndexFactorial h = (multiIndexAbs h).factorial := by
  rw [factorial_eq_one_of_le_one hh, multiIndexFactorial_apply]
  exact Finset.prod_eq_one fun k _ ↦ factorial_eq_one_of_le_one
    (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) hh)

/-- Multidimensional continuation moment $c_h = \sum_{j=1}^N a_j s_j^h$. -/
def multidimContinuationCoeff {n N : ℕ} (s : Fin N → Fin n → ℤ) (a : Fin N → ℝ)
    (h : Fin n → ℕ) : ℝ := ∑ j : Fin N, a j * multiIndexPow (fun k ↦ (s j k : ℝ)) h
theorem multidimContinuationCoeff_def {n N : ℕ} (s : Fin N → Fin n → ℤ) (a : Fin N → ℝ) :
    multidimContinuationCoeff s a =
      fun h ↦ ∑ j : Fin N, a j * multiIndexPow (fun k ↦ (s j k : ℝ)) h := by rfl
@[simp] theorem multidimContinuationCoeff_apply {n N : ℕ} (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (h : Fin n → ℕ) :
    multidimContinuationCoeff s a h =
      ∑ j : Fin N, a j * multiIndexPow (fun k ↦ (s j k : ℝ)) h := by rfl

/-- Finite set of nonnegative multi-indices $h \in \mathbb{N}^n$ with $|h| \le d$. -/
def boundedMultiIndices (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter fun h ↦ multiIndexAbs h ≤ d
theorem boundedMultiIndices_def (n d : ℕ) :
    boundedMultiIndices n d =
      (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).filter
        fun h ↦ multiIndexAbs h ≤ d := by rfl
@[simp] theorem mem_boundedMultiIndices {n d : ℕ} {h : Fin n → ℕ} :
    h ∈ boundedMultiIndices n d ↔ multiIndexAbs h ≤ d := by
  simp only [boundedMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun hh k ↦ Nat.lt_succ_of_le
    (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)) hh)

/-- Iterated partial derivative $\partial^{|h|} p / \partial x^h$ of a multivariate polynomial. -/
noncomputable def multiIndexPDeriv {n : ℕ} (h : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  (List.finRange n).foldr (fun k q ↦ (MvPolynomial.pderiv k)^[h k] q) p
theorem multiIndexPDeriv_def {n : ℕ} (h : Fin n → ℕ) :
    multiIndexPDeriv h = fun p ↦
      (List.finRange n).foldr (fun k q ↦ (MvPolynomial.pderiv k)^[h k] q) p := by rfl
theorem multiIndexPDeriv_apply {n : ℕ} (h : Fin n → ℕ) (p : MvPolynomial (Fin n) ℝ) :
    multiIndexPDeriv h p =
      (List.finRange n).foldr (fun k q ↦ (MvPolynomial.pderiv k)^[h k] q) p := by rfl

@[simp] theorem multiIndexPDeriv_zero_index {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    multiIndexPDeriv (0 : Fin n → ℕ) p = p := by
  dsimp only [multiIndexPDeriv]
  induction (List.finRange n) with
  | nil => rfl
  | cons _ _ _ => simp

private lemma iterate_pderiv_add {n : ℕ} (k : Fin n) : ∀ (r : ℕ) (p q : MvPolynomial (Fin n) ℝ),
    (MvPolynomial.pderiv k)^[r] (p + q) =
      (MvPolynomial.pderiv k)^[r] p + (MvPolynomial.pderiv k)^[r] q
  | 0, _, _ => rfl
  | r + 1, p, q => by simp [Function.iterate_succ_apply', iterate_pderiv_add k r p q]

private lemma iterate_pderiv_zero {n : ℕ} (k : Fin n) :
    ∀ r : ℕ, (MvPolynomial.pderiv k)^[r] (0 : MvPolynomial (Fin n) ℝ) = 0
  | 0 => rfl
  | r + 1 => by simp [Function.iterate_succ_apply', iterate_pderiv_zero k r]

private lemma multiIndexPDeriv_sum {n : ℕ} {ι : Type*} (h : Fin n → ℕ) (S : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    multiIndexPDeriv h (∑ i ∈ S, f i) = ∑ i ∈ S, multiIndexPDeriv h (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]; dsimp only [multiIndexPDeriv]
    induction (List.finRange n) with
    | nil => rfl
    | cons k _ ih => rw [List.foldr_cons, ih, iterate_pderiv_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; dsimp only [multiIndexPDeriv]
    induction (List.finRange n) with
    | nil => rfl
    | cons k _ ihr =>
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, ihr, iterate_pderiv_add]

private lemma iterate_pderiv_monomial {n : ℕ} (k : Fin n) :
    ∀ (r : ℕ) (m : Fin n →₀ ℕ) (c : ℝ),
      (MvPolynomial.pderiv k)^[r] (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (m - Finsupp.single k r) (c * ((m k).descFactorial r : ℝ))
  | 0, _, _ => by simp
  | r + 1, m, c => by
    rw [Function.iterate_succ_apply', iterate_pderiv_monomial k r m c, MvPolynomial.pderiv_monomial,
      tsub_tsub, ← Finsupp.single_add, Finsupp.tsub_apply, Finsupp.single_eq_same,
      Nat.descFactorial_succ, Nat.cast_mul]; ring_nf

private noncomputable def listFinsupp {n : ℕ} (h : Fin n → ℕ) (l : List (Fin n)) : Fin n →₀ ℕ :=
  l.foldr (fun k acc ↦ Finsupp.single k (h k) + acc) 0
@[simp] private lemma listFinsupp_nil {n : ℕ} (h : Fin n → ℕ) : listFinsupp h [] = 0 := rfl
@[simp] private lemma listFinsupp_cons {n : ℕ} (h : Fin n → ℕ) (k : Fin n) (rest : List (Fin n)) :
    listFinsupp h (k :: rest) = Finsupp.single k (h k) + listFinsupp h rest := rfl

private lemma listFinsupp_apply_of_not_mem {n : ℕ} (h : Fin n → ℕ) {k : Fin n} :
    ∀ {l : List (Fin n)}, k ∉ l → listFinsupp h l k = 0
  | [], _ => rfl
  | j :: rest, hk => by
    simp only [List.mem_cons, not_or] at hk
    rw [listFinsupp_cons, Finsupp.add_apply, Finsupp.single_eq_of_ne (show k ≠ j from hk.1),
      zero_add, listFinsupp_apply_of_not_mem h hk.2]

private lemma listFinsupp_apply_of_mem {n : ℕ} (h : Fin n → ℕ) {j : Fin n} :
    ∀ {l : List (Fin n)}, l.Nodup → j ∈ l → listFinsupp h l j = h j
  | [], _, hj => nomatch hj
  | k :: rest, hnodup, hj => by
    rcases List.nodup_cons.mp hnodup with ⟨hk_not_mem, hrest⟩
    rcases List.mem_cons.mp hj with rfl | hjrest
    · rw [listFinsupp_cons, Finsupp.add_apply, Finsupp.single_eq_same,
        listFinsupp_apply_of_not_mem h hk_not_mem, add_zero]
    · rw [listFinsupp_cons, Finsupp.add_apply,
        Finsupp.single_eq_of_ne (fun heq : j = k ↦ hk_not_mem (heq ▸ hjrest)), zero_add,
        listFinsupp_apply_of_mem h hrest hjrest]

private lemma foldr_pderiv_monomial {n : ℕ} (h : Fin n → ℕ) (m : Fin n →₀ ℕ) (c : ℝ) :
    ∀ {l : List (Fin n)}, l.Nodup →
      l.foldr (fun k q ↦ (MvPolynomial.pderiv k)^[h k] q) (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (m - listFinsupp h l)
          (c * (l.map fun k ↦ ((m k).descFactorial (h k) : ℝ)).prod)
  | [], _ => by simp
  | k :: rest, hnodup => by
    rcases List.nodup_cons.mp hnodup with ⟨hk_not_mem, hrest⟩
    rw [List.foldr_cons, foldr_pderiv_monomial h m c hrest, iterate_pderiv_monomial, tsub_tsub,
      add_comm (listFinsupp h rest), ← listFinsupp_cons, Finsupp.tsub_apply,
      listFinsupp_apply_of_not_mem h hk_not_mem, tsub_zero, List.map_cons, List.prod_cons]; ring_nf

private lemma eval_multiIndexPDeriv_monomial {n : ℕ} (h : Fin n → ℕ) (m : Fin n →₀ ℕ) (c : ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (multiIndexPDeriv h (MvPolynomial.monomial m c)) =
      c * (∏ k : Fin n, ((m k).descFactorial (h k) : ℝ)) * ∏ k : Fin n, x k ^ (m k - h k) := by
  dsimp only [multiIndexPDeriv]
  rw [foldr_pderiv_monomial h m c (List.nodup_finRange n),
    ← Fin.prod_univ_def (fun k ↦ ((m k).descFactorial (h k) : ℝ)), MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset (m - listFinsupp h (List.finRange n)) (Finset.subset_univ _)
      (fun k e ↦ x k ^ e) (fun k _ ↦ pow_zero (x k))]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by
    rw [Finsupp.tsub_apply,
      listFinsupp_apply_of_mem h (List.nodup_finRange n) (List.mem_finRange k)]

/-- Paper-stated $|h|!$-scaled multidimensional continued polynomial operator. -/
noncomputable def multidimPaperPdePoly {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ h ∈ boundedMultiIndices n d,
    MvPolynomial.C (multidimContinuationCoeff s a h *
      (multiIndexPow Δx h / ((multiIndexAbs h).factorial : ℝ))) * multiIndexPDeriv h p
theorem multidimPaperPdePoly_def {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) :
    multidimPaperPdePoly d s a Δx = fun p ↦
      ∑ h ∈ boundedMultiIndices n d,
        MvPolynomial.C (multidimContinuationCoeff s a h *
          (multiIndexPow Δx h / ((multiIndexAbs h).factorial : ℝ))) * multiIndexPDeriv h p := by rfl
@[simp] theorem multidimPaperPdePoly_apply {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    multidimPaperPdePoly d s a Δx p =
      ∑ h ∈ boundedMultiIndices n d,
        MvPolynomial.C (multidimContinuationCoeff s a h *
          (multiIndexPow Δx h / ((multiIndexAbs h).factorial : ℝ))) * multiIndexPDeriv h p := by rfl

/-- Multi-index-factorial $h!$-scaled multidimensional continued polynomial operator. -/
noncomputable def multidimExactPdePoly {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ h ∈ boundedMultiIndices n d,
    MvPolynomial.C (multidimContinuationCoeff s a h *
      (multiIndexPow Δx h / (multiIndexFactorial h : ℝ))) * multiIndexPDeriv h p
theorem multidimExactPdePoly_def {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) :
    multidimExactPdePoly d s a Δx = fun p ↦
      ∑ h ∈ boundedMultiIndices n d,
        MvPolynomial.C (multidimContinuationCoeff s a h *
          (multiIndexPow Δx h / (multiIndexFactorial h : ℝ))) * multiIndexPDeriv h p := by rfl
@[simp] theorem multidimExactPdePoly_apply {n N : ℕ} (d : ℕ) (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    multidimExactPdePoly d s a Δx p =
      ∑ h ∈ boundedMultiIndices n d,
        MvPolynomial.C (multidimContinuationCoeff s a h *
          (multiIndexPow Δx h / (multiIndexFactorial h : ℝ))) * multiIndexPDeriv h p := by rfl

/-- Whenever $d \le 1$, `multidimPaperPdePoly` and `multidimExactPdePoly` coincide identically. -/
theorem multidimPaperPdePoly_eq_exact_of_le_one {n N d : ℕ} (hd : d ≤ 1)
    (s : Fin N → Fin n → ℤ) (a : Fin N → ℝ) (Δx : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) :
    multidimPaperPdePoly d s a Δx p = multidimExactPdePoly d s a Δx p :=
  Finset.sum_congr rfl fun _ hh ↦ by
    rw [multiIndexFactorial_eq_abs_factorial_of_le_one
      (le_trans (mem_boundedMultiIndices.mp hh) hd)]

private lemma eval_add_eq_sum_multiIndexPDeriv {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ d) (x y : Fin n → ℝ) :
    MvPolynomial.eval (fun k ↦ x k + y k) p =
      ∑ h ∈ boundedMultiIndices n d,
        (multiIndexPow y h / (multiIndexFactorial h : ℝ)) *
          MvPolynomial.eval x (multiIndexPDeriv h p) := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => arg 2; ext h; rw [p.as_sum, multiIndexPDeriv_sum, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : (∑ k : Fin n, m k) ≤ d := by
    have hle := le_trans (MvPolynomial.le_totalDegree hm) hp
    rwa [Finsupp.sum_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ rfl)] at hle
  rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset m (Finset.subset_univ _)
    (fun k e ↦ (x k + y k) ^ e) (fun _ _ ↦ pow_zero _)]
  have h1d : ∀ k : Fin n, (x k + y k) ^ m k = ∑ r ∈ Finset.range (d + 1),
      (((m k).descFactorial r : ℝ) / (r.factorial : ℝ)) * y k ^ r * x k ^ (m k - r) := fun k ↦ by
    have hmk : m k + 1 ≤ d + 1 := Nat.succ_le_succ (le_trans
      (Finset.single_le_sum (f := fun j : Fin n ↦ m j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ k)) hm_deg)
    rw [add_comm (x k) (y k), add_pow, ← Finset.sum_subset (Finset.range_mono hmk)]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfac : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfac]
      ring
    · intro r _ hr; rw [Finset.mem_range, not_lt] at hr
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_div, zero_mul,
        zero_mul]
  simp_rw [h1d]; rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [(Finset.sum_subset (Finset.filter_subset _ _) fun h _ hnot ↦ by
    change h ∉ boundedMultiIndices n d at hnot; rw [mem_boundedMultiIndices, not_le] at hnot
    obtain ⟨k, hk⟩ : ∃ k : Fin n, m k < h k := by
      by_contra hall; push Not at hall
      have hsum : multiIndexAbs h ≤ ∑ k : Fin n, m k := Finset.sum_le_sum fun k _ ↦ hall k
      omega
    rw [Finset.prod_eq_zero (Finset.mem_univ k), mul_zero]
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_div, zero_mul, zero_mul]).symm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [eval_multiIndexPDeriv_monomial, multiIndexPow_apply, multiIndexFactorial_apply, Nat.cast_prod]
  simp_rw [mul_assoc, Finset.prod_mul_distrib, Finset.prod_div_distrib]; ring

/-- For every multivariate polynomial `p` of total degree at most `d`, `multidimExactPdePoly`
reproduces the exact weighted sum of shifted evaluations $\sum_j a_j p(x + s_j \odot \Delta x)$. -/
theorem eval_multidimExactPdePoly_eq_sum_shift {n N d : ℕ} (s : Fin N → Fin n → ℤ)
    (a : Fin N → ℝ) (Δx x : Fin n → ℝ) {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ d) :
    MvPolynomial.eval x (multidimExactPdePoly d s a Δx p) =
      ∑ j : Fin N, a j * MvPolynomial.eval (fun k ↦ x k + (s j k : ℝ) * Δx k) p := by
  simp only [multidimExactPdePoly_apply, map_sum, map_mul, MvPolynomial.eval_C]
  simp_rw [fun j ↦ eval_add_eq_sum_multiIndexPDeriv hp x (fun k ↦ (s j k : ℝ) * Δx k),
    Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [multidimContinuationCoeff_apply, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [multiIndexPow_mul]; ring

/-- Genuine 2D quadratic counterexample ($p(x_1, x_2) = x_1 x_2$) showing that dividing by $|h|!$
instead of $h!$ yields $1 / 2$ rather than the exact shifted value $1$. -/
theorem multidimPaperPdePoly_ne_shift_sum_mixed_bilinear :
    let p : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 * MvPolynomial.X 1
    let s : Fin 1 → Fin 2 → ℤ := ![![1, 1]]
    let a : Fin 1 → ℝ := ![1]
    let Δx : Fin 2 → ℝ := ![1, 1]
    p.totalDegree ≤ 2 ∧ MvPolynomial.eval 0 (multidimPaperPdePoly 2 s a Δx p) = 1 / 2 ∧
      (∑ j : Fin 1,
        a j * MvPolynomial.eval (fun k ↦ (0 : Fin 2 → ℝ) k + (s j k : ℝ) * Δx k) p) = 1 ∧
      MvPolynomial.eval 0 (multidimPaperPdePoly 2 s a Δx p) ≠
        ∑ j : Fin 1,
          a j * MvPolynomial.eval (fun k ↦ (0 : Fin 2 → ℝ) k + (s j k : ℝ) * Δx k) p := by
  intro p s a Δx
  have hdeg : p.totalDegree ≤ 2 := by
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  have hshift : (∑ j : Fin 1,
      a j * MvPolynomial.eval (fun k ↦ (0 : Fin 2 → ℝ) k + (s j k : ℝ) * Δx k) p) = 1 := by
    simp [p, s, a, Δx]
  have hp_mon : p = MvPolynomial.monomial (listFinsupp (![1, 1] : Fin 2 → ℕ) [0, 1]) 1 := by
    rw [show p = MvPolynomial.monomial (Finsupp.single 0 1) 1 *
        MvPolynomial.monomial (Finsupp.single 1 1) 1 by simp [p, MvPolynomial.X],
      MvPolynomial.monomial_mul_monomial, one_mul]; simp
  have h11_mem : (![1, 1] : Fin 2 → ℕ) ∈ boundedMultiIndices 2 2 := by
    rw [mem_boundedMultiIndices, multiIndexAbs_apply, Fin.sum_univ_two]; norm_num
  have hm_val : ∀ k : Fin 2, listFinsupp (![1, 1] : Fin 2 → ℕ) [0, 1] k = 1 := fun k ↦ by
    fin_cases k <;> simp
  have hpaper : MvPolynomial.eval 0 (multidimPaperPdePoly 2 s a Δx p) = 1 / 2 := by
    simp only [multidimPaperPdePoly_apply, map_sum, map_mul, MvPolynomial.eval_C]
    rw [Finset.sum_eq_single (![1, 1] : Fin 2 → ℕ)]
    · rw [hp_mon, eval_multiIndexPDeriv_monomial, multidimContinuationCoeff_apply,
        Fin.sum_univ_one, multiIndexPow_apply, multiIndexPow_apply, multiIndexAbs_apply,
        Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two,
        Fin.sum_univ_two, hm_val 0, hm_val 1, Pi.zero_apply, Pi.zero_apply]
      norm_num [s, a, Δx, Nat.factorial, Nat.descFactorial]
    · intro h _ hne
      rw [hp_mon, eval_multiIndexPDeriv_monomial, Fin.prod_univ_two, Fin.prod_univ_two,
        hm_val 0, hm_val 1, Pi.zero_apply, Pi.zero_apply]
      have hzero : ((Nat.descFactorial 1 (h 0) : ℝ) * (Nat.descFactorial 1 (h 1) : ℝ)) *
          ((0 : ℝ) ^ (1 - h 0) * (0 : ℝ) ^ (1 - h 1)) = 0 := by
        rcases eq_or_ne (h 0) 1 with h0 | h0
        · have h1 : h 1 ≠ 1 := fun h1 ↦ hne (by ext k; fin_cases k <;> simp_all)
          rcases Nat.lt_or_ge 1 (h 1) with hlt | hle
          · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
          · simp [show h 1 = 0 by omega]
        · rcases Nat.lt_or_ge 1 (h 0) with hlt | hle
          · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]
          · simp [show h 0 = 0 by omega]
      rw [one_mul, hzero, mul_zero]
    · exact fun hnot ↦ False.elim (hnot h11_mem)
  exact ⟨hdeg, hpaper, hshift, by linarith⟩

/-! ### Space-Dependent and Unequally Spaced Linear Systems -/

/-- Right-hand side $\sum_{j=1}^{N_i} a_{i,j} \rho_{i + s_{i,j}}$ of a space-dependent 1D linear
ODE. -/
def spaceDepOdeRhs (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ)
    (ρ : ℤ → ℝ) (i : ℤ) : ℝ := linearOdeRhs (s i) (a i) ρ i
theorem spaceDepOdeRhs_def (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) :
    spaceDepOdeRhs N s a = fun ρ i ↦ linearOdeRhs (s i) (a i) ρ i := by rfl
@[simp] theorem spaceDepOdeRhs_apply (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    spaceDepOdeRhs N s a ρ i = ∑ j : Fin (N i), a i j * ρ (i + s i j) := by simp [spaceDepOdeRhs]

/-- Pointwise continuation coefficients $c_{i,k} = \sum_{j=1}^{N_i} a_{i,j} s_{i,j}^k$ at node `i`.
-/
def spaceDepPointwiseCoeffs (d : ℕ) (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) (i : ℤ) : Fin (d + 1) → ℝ := continuationCoeffs d (s i) (a i)
theorem spaceDepPointwiseCoeffs_def (d : ℕ) (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) (i : ℤ) :
    spaceDepPointwiseCoeffs d N s a i = continuationCoeffs d (s i) (a i) := by rfl
@[simp] theorem spaceDepPointwiseCoeffs_apply (d : ℕ) (N : ℤ → ℕ)
    (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ) (i : ℤ) (k : Fin (d + 1)) :
    spaceDepPointwiseCoeffs d N s a i k = ∑ j : Fin (N i), a i j * (s i j : ℝ) ^ (k : ℕ) := by
  simp [spaceDepPointwiseCoeffs]

/-- Continued linear PDE operator with space-dependent coefficient functions `c k : ℝ → ℝ`. -/
noncomputable def spaceDepPdeRhs (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ) (ρ : ℝ → ℝ)
    (y : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), c k y * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y
theorem spaceDepPdeRhs_def (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ) :
    spaceDepPdeRhs d Δx c = fun ρ y ↦
      ∑ k : Fin (d + 1), c k y * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y :=
  by rfl
@[simp] theorem spaceDepPdeRhs_apply (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ) (ρ : ℝ → ℝ)
    (y : ℝ) :
    spaceDepPdeRhs d Δx c ρ y =
      ∑ k : Fin (d + 1), c k y * (Δx ^ (k : ℕ) / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y :=
  by rfl

/-- When $c_0(y) = 0$, `spaceDepPdeRhs` reduces to the pure spatial-derivative sum over
$k \in \{1, \dots, d\}$. -/
theorem spaceDepPdeRhs_of_zero_first {d : ℕ} (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ) (ρ : ℝ → ℝ)
    (y : ℝ) (hc0 : c 0 y = 0) :
    spaceDepPdeRhs d Δx c ρ y =
      ∑ r : Fin d, c r.succ y * (Δx ^ (r.succ : ℕ) / (r.succ : ℕ).factorial) *
        iteratedDeriv (r.succ : ℕ) ρ y := by
  rw [spaceDepPdeRhs_apply, Fin.sum_univ_succ, hc0]; simp

/-- Exact coefficient interpolation $c_k(x_i) = c_{i,k}$ recovers the local `linearPdeRhs` at every
grid coordinate $x_i$. -/
theorem spaceDepPdeRhs_eq_linearPdeRhs_at_node {d : ℕ} (Δx : ℝ) (N : ℤ → ℕ)
    (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ) (x : ℤ → ℝ)
    (c : Fin (d + 1) → ℝ → ℝ) (i : ℤ)
    (hinterp : ∀ k : Fin (d + 1), c k (x i) = spaceDepPointwiseCoeffs d N s a i k)
    (ρ : ℝ → ℝ) :
    spaceDepPdeRhs d Δx c ρ (x i) =
      linearPdeRhs d Δx (continuationCoeffs d (s i) (a i)) ρ (x i) := by
  rw [spaceDepPdeRhs_apply, linearPdeRhs_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hinterp k, spaceDepPointwiseCoeffs_def]

/-- Choosing a uniform order `d` with $N_i \le d + 1$ gives valid continuation at every node. -/
theorem spaceDep_forall_isValidContinuation {d : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) (N : ℤ → ℕ)
    {s : (i : ℤ) → Fin (N i) → ℤ} (hs : ∀ i, Function.Injective (s i))
    (a : (i : ℤ) → Fin (N i) → ℝ) (hd : ∀ i, N i ≤ d + 1) :
    ∀ i : ℤ, IsValidContinuation Δx (s i) (a i) d :=
  fun i ↦ isValidContinuation_of_le hΔx (hs i) (a i) (hd i)

/-- Pointwise continuation moments $c_{i,k} = \sum_{j=1}^{N_i} a_{i,j} (x_{i + s_{i,j}} - x_i)^k$
for unequally spaced nodes. -/
def unequalSpacingPointwiseCoeffs (d : ℕ) (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) (x : ℤ → ℝ) (i : ℤ) (k : Fin (d + 1)) : ℝ :=
  ∑ j : Fin (N i), a i j * (x (i + s i j) - x i) ^ (k : ℕ)
theorem unequalSpacingPointwiseCoeffs_def (d : ℕ) (N : ℤ → ℕ) (s : (i : ℤ) → Fin (N i) → ℤ)
    (a : (i : ℤ) → Fin (N i) → ℝ) (x : ℤ → ℝ) (i : ℤ) :
    unequalSpacingPointwiseCoeffs d N s a x i =
      fun (k : Fin (d + 1)) ↦ ∑ j : Fin (N i), a i j * (x (i + s i j) - x i) ^ (k : ℕ) := by rfl
@[simp] theorem unequalSpacingPointwiseCoeffs_apply (d : ℕ) (N : ℤ → ℕ)
    (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ) (x : ℤ → ℝ) (i : ℤ)
    (k : Fin (d + 1)) :
    unequalSpacingPointwiseCoeffs d N s a x i k =
      ∑ j : Fin (N i), a i j * (x (i + s i j) - x i) ^ (k : ℕ) := by rfl

/-- Continued linear PDE operator $\sum_{k=0}^d \frac{c_k(y)}{k!} \partial_y^k \rho(y)$ for
unequally spaced systems. -/
noncomputable def unequalSpacingPdeRhs (d : ℕ) (c : Fin (d + 1) → ℝ → ℝ) (ρ : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∑ k : Fin (d + 1), (c k y / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y
theorem unequalSpacingPdeRhs_def (d : ℕ) (c : Fin (d + 1) → ℝ → ℝ) :
    unequalSpacingPdeRhs d c = fun ρ y ↦
      ∑ k : Fin (d + 1), (c k y / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y := by rfl
@[simp] theorem unequalSpacingPdeRhs_apply (d : ℕ) (c : Fin (d + 1) → ℝ → ℝ) (ρ : ℝ → ℝ) (y : ℝ) :
    unequalSpacingPdeRhs d c ρ y =
      ∑ k : Fin (d + 1), (c k y / (k : ℕ).factorial) * iteratedDeriv (k : ℕ) ρ y := by rfl

/-- Weighting the $d$-th degree Taylor polynomials around $x_i$ at unequally spaced stencil points
$x_{i + s_{i,j}}$ by $a_{i,j}$ yields `unequalSpacingPdeRhs` at $x_i$. -/
theorem sum_mul_taylor_poly_eq_unequalSpacingPdeRhs (d : ℕ) (N : ℤ → ℕ)
    (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ) (x : ℤ → ℝ)
    (c : Fin (d + 1) → ℝ → ℝ) (i : ℤ)
    (hc : ∀ k : Fin (d + 1), c k (x i) = unequalSpacingPointwiseCoeffs d N s a x i k)
    (ρ : ℝ → ℝ) :
    (∑ j : Fin (N i), a i j * ∑ k : Fin (d + 1),
      iteratedDeriv (k : ℕ) ρ (x i) * (x (i + s i j) - x i) ^ (k : ℕ) / (k : ℕ).factorial) =
      unequalSpacingPdeRhs d c ρ (x i) := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm, unequalSpacingPdeRhs_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc k, unequalSpacingPointwiseCoeffs_apply, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring

/-- Under uniform spacing $x_{i+m} - x_i = m \Delta x$, `unequalSpacingPointwiseCoeffs` reduces to
$\Delta x^k \cdot c_{i,k}$. -/
theorem unequalSpacingPointwiseCoeffs_uniform (d : ℕ) (N : ℤ → ℕ)
    (s : (i : ℤ) → Fin (N i) → ℤ) (a : (i : ℤ) → Fin (N i) → ℝ) {x : ℤ → ℝ} {Δx : ℝ}
    (hunif : ∀ i m : ℤ, x (i + m) - x i = (m : ℝ) * Δx) (i : ℤ) (k : Fin (d + 1)) :
    unequalSpacingPointwiseCoeffs d N s a x i k =
      Δx ^ (k : ℕ) * spaceDepPointwiseCoeffs d N s a i k := by
  rw [unequalSpacingPointwiseCoeffs_apply, spaceDepPointwiseCoeffs_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hunif i (s i j), mul_pow]; ring

/-- Scaling $c_k^{\mathrm{unif}}(y) = \Delta x^k c_k(y)$ reduces `unequalSpacingPdeRhs` to
`spaceDepPdeRhs`. -/
theorem unequalSpacingPdeRhs_uniform (d : ℕ) (Δx : ℝ) (c cUnif : Fin (d + 1) → ℝ → ℝ)
    (hunif : ∀ k y, cUnif k y = Δx ^ (k : ℕ) * c k y) (ρ : ℝ → ℝ) (y : ℝ) :
    unequalSpacingPdeRhs d cUnif ρ y = spaceDepPdeRhs d Δx c ρ y := by
  rw [unequalSpacingPdeRhs_apply, spaceDepPdeRhs_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hunif k y]; ring

/-! ### Boundary Conditions and Ghost Cells for the Heat Equation -/

/-- Spatial second-derivative right-hand side $\partial_x^2 \rho(x)$ of the 1D heat PDE. -/
noncomputable def heatPdeRhs (ρ : ℝ → ℝ) (x : ℝ) : ℝ := iteratedDeriv 2 ρ x
theorem heatPdeRhs_def : heatPdeRhs = fun ρ x ↦ iteratedDeriv 2 ρ x := by rfl
@[simp] theorem heatPdeRhs_apply (ρ : ℝ → ℝ) (x : ℝ) : heatPdeRhs ρ x = iteratedDeriv 2 ρ x := by
  rfl

/-- Three-point finite-difference discretization $(\rho_{i-1} - 2\rho_i + \rho_{i+1}) / \Delta x^2$
of the 1D heat equation. -/
noncomputable def heatOdeInterior (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) : ℝ :=
  (ρ (i - 1) - 2 * ρ i + ρ (i + 1)) / Δx ^ 2
theorem heatOdeInterior_def (Δx : ℝ) :
    heatOdeInterior Δx = fun ρ i ↦ (ρ (i - 1) - 2 * ρ i + ρ (i + 1)) / Δx ^ 2 := by rfl
@[simp] theorem heatOdeInterior_apply (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    heatOdeInterior Δx ρ i = (ρ (i - 1) - 2 * ρ i + ρ (i + 1)) / Δx ^ 2 := by rfl

private lemma injective_heat_stencil : Function.Injective ![-1, 0, (1 : ℤ)] := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- Second-derivative finite-difference discretization on stencil `(-1, 0, 1)` produces gains
`(1 / Δx^2, -2 / Δx^2, 1 / Δx^2)`. -/
theorem discretizeDerivGains_heat (Δx : ℝ) :
    discretizeDerivGains ![-1, 0, 1] 2 Δx = ![1 / Δx ^ 2, -2 / Δx ^ 2, 1 / Δx ^ 2] := by
  rw [discretizeDerivGains_eq_iff injective_heat_stencil]; ext k; fin_cases k
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Nat.factorial]; ring

/-- Evaluating `linearOdeRhs` with `discretizeDerivGains ![-1, 0, 1] 2 Δx` recovers
`heatOdeInterior`. -/
theorem heatOdeInterior_eq_linearOdeRhs (Δx : ℝ) (ρ : ℤ → ℝ) (i : ℤ) :
    linearOdeRhs ![-1, 0, 1] (discretizeDerivGains ![-1, 0, 1] 2 Δx) ρ i =
      heatOdeInterior Δx ρ i := by
  rw [discretizeDerivGains_heat Δx, linearOdeRhs_apply, Fin.sum_univ_three, heatOdeInterior_apply]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_zero]
  rw [show i + -1 = i - 1 by omega]; ring

/-- Order-2 continuation of the interior heat ODE recovers `heatPdeRhs`. -/
theorem linearPdeRhs_heat {Δx : ℝ} (hΔx : Δx ≠ 0) (ρ : ℝ → ℝ) (x : ℝ) :
    linearPdeRhs 2 Δx
      (continuationCoeffs 2 ![-1, 0, 1] ![1 / Δx ^ 2, -2 / Δx ^ 2, 1 / Δx ^ 2]) ρ x =
      heatPdeRhs ρ x := by
  rw [linearPdeRhs_apply, Fin.sum_univ_three]
  simp only [continuationCoeffs_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.factorial, Nat.cast_one,
    heatPdeRhs_apply]
  field_simp [hΔx]; ring

/-- Continuous Dirichlet boundary condition $\rho(0) = a$. -/
def DirichletBc (a : ℝ) (ρ : ℝ → ℝ) : Prop := ρ 0 = a
@[simp] theorem dirichletBc_iff (a : ℝ) (ρ : ℝ → ℝ) : DirichletBc a ρ ↔ ρ 0 = a := by rfl

/-- Continuous Neumann boundary condition $\partial_x \rho(0) = a$. -/
def NeumannBc (a : ℝ) (ρ : ℝ → ℝ) : Prop := deriv ρ 0 = a
@[simp] theorem neumannBc_iff (a : ℝ) (ρ : ℝ → ℝ) : NeumannBc a ρ ↔ deriv ρ 0 = a := by rfl

/-- Continuous Robin boundary condition $\alpha \rho(0) + \beta \partial_x \rho(0) = c$. -/
def RobinBc (α β c : ℝ) (ρ : ℝ → ℝ) : Prop := α * ρ 0 + β * deriv ρ 0 = c
@[simp] theorem robinBc_iff (α β c : ℝ) (ρ : ℝ → ℝ) :
    RobinBc α β c ρ ↔ α * ρ 0 + β * deriv ρ 0 = c := by rfl

/-- Boundary ODE right-hand side $(a - 2\rho_1 + \rho_2) / \Delta x^2$ at $i = 1$ under Dirichlet
boundary condition $\rho(0) = a$. -/
noncomputable def heatOdeDirichletBc (Δx a ρ₁ ρ₂ : ℝ) : ℝ := (a - 2 * ρ₁ + ρ₂) / Δx ^ 2
theorem heatOdeDirichletBc_def :
    heatOdeDirichletBc = fun Δx a ρ₁ ρ₂ ↦ (a - 2 * ρ₁ + ρ₂) / Δx ^ 2 := by rfl
@[simp] theorem heatOdeDirichletBc_apply (Δx a ρ₁ ρ₂ : ℝ) :
    heatOdeDirichletBc Δx a ρ₁ ρ₂ = (a - 2 * ρ₁ + ρ₂) / Δx ^ 2 := by rfl

/-- Boundary ODE right-hand side $(\rho_2 - \rho_1) / \Delta x^2 - a / \Delta x$ at $i = 1$ under
Neumann boundary condition $\partial_x \rho(0) = a$. -/
noncomputable def heatOdeNeumannBc (Δx a ρ₁ ρ₂ : ℝ) : ℝ := (ρ₂ - ρ₁) / Δx ^ 2 - a / Δx
theorem heatOdeNeumannBc_def :
    heatOdeNeumannBc = fun Δx a ρ₁ ρ₂ ↦ (ρ₂ - ρ₁) / Δx ^ 2 - a / Δx := by rfl
@[simp] theorem heatOdeNeumannBc_apply (Δx a ρ₁ ρ₂ : ℝ) :
    heatOdeNeumannBc Δx a ρ₁ ρ₂ = (ρ₂ - ρ₁) / Δx ^ 2 - a / Δx := by rfl

/-- Substituting the Dirichlet ghost cell $\rho_0 = a$ into `heatOdeInterior` at $i = 1$ yields
`heatOdeDirichletBc`. -/
theorem heatOdeInterior_dirichlet_ghost (Δx a : ℝ) {ρ : ℤ → ℝ} (hghost : ρ 0 = a) :
    heatOdeInterior Δx ρ 1 = heatOdeDirichletBc Δx a (ρ 1) (ρ 2) := by simp [hghost]

/-- For $\Delta x \ne 0$, the interior stencil at $i = 1$ equals `heatOdeDirichletBc` if and only
if the ghost cell satisfies $\rho_0 = a$. -/
theorem heatOdeInterior_eq_dirichlet_iff {Δx : ℝ} (hΔx : Δx ≠ 0) (a : ℝ) (ρ : ℤ → ℝ) :
    heatOdeInterior Δx ρ 1 = heatOdeDirichletBc Δx a (ρ 1) (ρ 2) ↔ ρ 0 = a := by
  rw [heatOdeInterior_apply, heatOdeDirichletBc_apply, show (1 - 1 : ℤ) = 0 by rfl,
    show (1 + 1 : ℤ) = 2 by rfl, div_left_inj₀ (pow_ne_zero 2 hΔx)]
  constructor <;> intro h <;> linarith

/-- Order-0 continuation of the Dirichlet ghost-cell equation $\rho_0 = a$ at $x = 0$ recovers
`DirichletBc a ρ`. -/
theorem linearPdeRhs_dirichlet_ghost_iff (Δx a : ℝ) (ρ : ℝ → ℝ) :
    linearPdeRhs 0 Δx (continuationCoeffs 0 ![0] ![1]) ρ 0 = a ↔ DirichletBc a ρ := by simp

/-- Substituting the Neumann ghost cell $\rho_0 = \rho_1 - a \Delta x$ into `heatOdeInterior` at
$i = 1$ yields `heatOdeNeumannBc` when $\Delta x \ne 0$. -/
theorem heatOdeInterior_neumann_ghost {Δx : ℝ} (hΔx : Δx ≠ 0) (a : ℝ) {ρ : ℤ → ℝ}
    (hghost : ρ 0 = ρ 1 - a * Δx) :
    heatOdeInterior Δx ρ 1 = heatOdeNeumannBc Δx a (ρ 1) (ρ 2) := by
  rw [heatOdeInterior_apply, heatOdeNeumannBc_apply, show (1 - 1 : ℤ) = 0 by rfl,
    show (1 + 1 : ℤ) = 2 by rfl, hghost]
  field_simp [hΔx]; ring

/-- For $\Delta x \ne 0$, the interior stencil at $i = 1$ equals `heatOdeNeumannBc` if and only if
the ghost cell satisfies $\rho_0 = \rho_1 - a \Delta x$. -/
theorem heatOdeInterior_eq_neumann_iff {Δx : ℝ} (hΔx : Δx ≠ 0) (a : ℝ) (ρ : ℤ → ℝ) :
    heatOdeInterior Δx ρ 1 = heatOdeNeumannBc Δx a (ρ 1) (ρ 2) ↔ ρ 0 = ρ 1 - a * Δx := by
  refine ⟨fun h ↦ ?_, heatOdeInterior_neumann_ghost hΔx a⟩
  rw [heatOdeInterior_apply, heatOdeNeumannBc_apply, show (1 - 1 : ℤ) = 0 by rfl,
    show (1 + 1 : ℤ) = 2 by rfl] at h
  have hmul : ρ 0 - 2 * ρ 1 + ρ 2 = ρ 2 - ρ 1 - a * Δx := by field_simp [hΔx] at h; linarith
  linarith

/-- Order-1 continuation of the rearranged Neumann ghost-cell relation $(\rho_1 - \rho_0) / \Delta x
= a$ at $x = 0$ recovers the continuous Neumann boundary condition $\partial_x \rho(0) = a$. -/
theorem linearPdeRhs_neumann_ghost_iff {Δx : ℝ} (hΔx : Δx ≠ 0) (a : ℝ) (ρ : ℝ → ℝ) :
    linearPdeRhs 1 Δx (continuationCoeffs 1 transportStencil (transportGains Δx)) ρ 0 = a ↔
      NeumannBc a ρ := by
  rw [linearPdeRhs_transport hΔx, transportPdeRhs_apply, neumannBc_iff]

/-! ### PDE with Continuous Index Derivatives -/

/-- A continuous profile `ρ : ℝ → ℝ` interpolates discrete agent states `ρDisc : ℤ → ℝ` along the
continuous index variable `M` when $\rho(i) = \rho_i$ for every integer index `i`. -/
def IsContinuousIndexInterpolation (ρ : ℝ → ℝ) (ρDisc : ℤ → ℝ) : Prop :=
  ∀ i : ℤ, ρ (i : ℝ) = ρDisc i
@[simp] theorem isContinuousIndexInterpolation_iff (ρ : ℝ → ℝ) (ρDisc : ℤ → ℝ) :
    IsContinuousIndexInterpolation ρ ρDisc ↔ ∀ i : ℤ, ρ (i : ℝ) = ρDisc i := by rfl

/-- Discrete adjacent-agent state difference $\rho_{i+1} - \rho_i$. -/
def indexDiffOdeRhs (ρ : ℤ → ℝ) (i : ℤ) : ℝ := linearOdeRhs transportStencil ![1, -1] ρ i
theorem indexDiffOdeRhs_def : indexDiffOdeRhs = linearOdeRhs transportStencil ![1, -1] := by rfl
@[simp] theorem indexDiffOdeRhs_apply (ρ : ℤ → ℝ) (i : ℤ) :
    indexDiffOdeRhs ρ i = ρ (i + 1) - ρ i := by
  rw [indexDiffOdeRhs, linearOdeRhs_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, transportStencil_zero, one_mul,
    Matrix.cons_val_one, transportStencil_one, add_zero]
  ring

/-- Order-1 continuation of $\rho_{i+1} - \rho_i$ with unit agent spacing $\Delta M = 1$ yields the
continuous index derivative $\partial \rho / \partial M$. -/
theorem linearPdeRhs_index_diff (ρ : ℝ → ℝ) (M : ℝ) :
    linearPdeRhs 1 1 (continuationCoeffs 1 transportStencil ![1, -1]) ρ M = deriv ρ M := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hgains : (![1, -1] : Fin 2 → ℝ) = transportGains 1 := by ext j; fin_cases j <;> simp
  rw [hgains, linearPdeRhs_transport h1, transportPdeRhs_apply]

/-! ### Periodic, Time-Dependent, Zero-Order Reaction, and Robin Extensions -/

/-- Index lift of a cyclic state array `ρBar : ZMod n → ℝ` onto `ℤ` via residue modulo `n`. -/
def periodicIndexLift {n : ℕ} (ρBar : ZMod n → ℝ) (i : ℤ) : ℝ := ρBar (i : ZMod n)

theorem periodicIndexLift_def {n : ℕ} (ρBar : ZMod n → ℝ) :
    periodicIndexLift ρBar = fun i : ℤ ↦ ρBar (i : ZMod n) := by rfl

@[simp] theorem periodicIndexLift_apply {n : ℕ} (ρBar : ZMod n → ℝ) (i : ℤ) :
    periodicIndexLift ρBar i = ρBar (i : ZMod n) := by rfl

/-- Shifting an integer index by `n` leaves `periodicIndexLift` invariant. -/
theorem periodicIndexLift_add_nat {n : ℕ} (ρBar : ZMod n → ℝ) (i : ℤ) :
    periodicIndexLift ρBar (i + n) = periodicIndexLift ρBar i := by
  rw [periodicIndexLift_apply, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero,
    periodicIndexLift_apply]

/-- Linear spatially invariant ODE RHS lifted from `ZMod n` is `n`-periodic on `ℤ`. -/
theorem linearOdeRhs_periodicIndexLift {n N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ)
    (ρBar : ZMod n → ℝ) (i : ℤ) :
    linearOdeRhs s a (periodicIndexLift ρBar) (i + n) =
      linearOdeRhs s a (periodicIndexLift ρBar) i := by
  simp only [linearOdeRhs_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_right_comm, periodicIndexLift_add_nat]

/-- Nonlinear spatially invariant ODE RHS lifted from `ZMod n` is `n`-periodic on `ℤ`. -/
theorem nonlinearOdeRhs_periodicIndexLift {n N : ℕ} (s : Fin N → ℤ) (F : (Fin N → ℝ) → ℝ)
    (ρBar : ZMod n → ℝ) (i : ℤ) :
    nonlinearOdeRhs s F (periodicIndexLift ρBar) (i + n) =
      nonlinearOdeRhs s F (periodicIndexLift ρBar) i := by
  simp only [nonlinearOdeRhs_apply]
  congr 1; ext j; rw [add_right_comm, periodicIndexLift_add_nat]

private lemma periodic_add_nat_mul {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) (x : ℝ) :
    ∀ m : ℕ, f (x + (m : ℝ) * c) = f x
  | 0 => by simp
  | m + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hf, periodic_add_nat_mul hf x m]

private lemma periodic_add_int_mul {f : ℝ → ℝ} {c : ℝ} (hf : Function.Periodic f c) (x : ℝ) :
    ∀ m : ℤ, f (x + (m : ℝ) * c) = f x
  | Int.ofNat m => by simpa using periodic_add_nat_mul hf x m
  | Int.negSucc m => by
    have h := periodic_add_nat_mul hf (x + (Int.negSucc m : ℝ) * c) (m + 1)
    have h0 : ((Int.negSucc m : ℤ) : ℝ) + ((m + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [add_assoc, ← add_mul, h0, zero_mul, add_zero] at h
    exact h.symm

/-- Sampling a `(n * Δx)`-periodic continuous profile on `{0, ..., n - 1}` extends uniquely to
`periodicIndexLift ρBar` across all `ℤ`. -/
theorem periodic_profile_eq_periodicIndexLift {n : ℕ} (hn : 0 < n) (Δx : ℝ) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ ((n : ℝ) * Δx)) (ρBar : ZMod n → ℝ)
    (hsamp : ∀ k : ℕ, k < n → ρ ((k : ℝ) * Δx) = ρBar (k : ZMod n)) (i : ℤ) :
    ρ ((i : ℝ) * Δx) = periodicIndexLift ρBar i := by
  have hn_pos : (0 : ℤ) < n := Int.natCast_pos.mpr hn
  let q : ℤ := i / (n : ℤ)
  let r : ℕ := (i % (n : ℤ)).toNat
  have hr_nonneg : 0 ≤ i % (n : ℤ) := Int.emod_nonneg i hn_pos.ne'
  have hr_lt : r < n := by
    have h1 : i % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos i hn_pos
    omega
  have hr_cast : (r : ℤ) = i % (n : ℤ) := Int.toNat_of_nonneg hr_nonneg
  have hi_decomp : i = (r : ℤ) + q * (n : ℤ) := by
    have h := Int.emod_add_mul_ediv i (n : ℤ)
    rw [← hr_cast, mul_comm] at h
    exact h.symm
  have hreal : (i : ℝ) * Δx = (r : ℝ) * Δx + (q : ℝ) * ((n : ℝ) * Δx) := by
    have h := congrArg (Int.cast (R := ℝ)) hi_decomp
    push_cast at h
    rw [h]; ring
  have hzmod : (i : ZMod n) = (r : ZMod n) := by
    have h := congrArg (Int.cast (R := ZMod n)) hi_decomp
    push_cast at h
    simpa [ZMod.natCast_self] using h
  rw [hreal, periodic_add_int_mul hper, hsamp r hr_lt, periodicIndexLift_apply, hzmod]

/-- Continuation of a `(n * Δx)`-periodic function via `linearPdeRhs` preserves `(n * Δx)`-
periodicity. -/
theorem linearPdeRhs_periodic {n d : ℕ} {Δx : ℝ} (c : Fin (d + 1) → ℝ) {ρ : ℝ → ℝ}
    (hper : Function.Periodic ρ ((n : ℝ) * Δx)) :
    Function.Periodic (linearPdeRhs d Δx c ρ) ((n : ℝ) * Δx) := by
  intro x
  simp only [linearPdeRhs_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [(hper.iteratedDeriv (k : ℕ)) x]

/-- Time-dependent linear ODE RHS $\sum_{j=1}^N a_j(t) \rho_{i + s_j}(t)$ at time `t`. -/
def timeDepOdeRhs {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ) (ρ : ℤ → ℝ → ℝ)
    (t : ℝ) (i : ℤ) : ℝ :=
  linearOdeRhs s (fun j ↦ a j t) (fun m ↦ ρ m t) i

theorem timeDepOdeRhs_def {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ) :
    timeDepOdeRhs s a = fun ρ t i ↦ linearOdeRhs s (fun j ↦ a j t) (fun m ↦ ρ m t) i := by rfl

@[simp] theorem timeDepOdeRhs_apply {N : ℕ} (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ)
    (ρ : ℤ → ℝ → ℝ) (t : ℝ) (i : ℤ) :
    timeDepOdeRhs s a ρ t i = ∑ j : Fin N, a j t * ρ (i + s j) t := by simp [timeDepOdeRhs]

/-- Time-dependent continuation moments $c_k(t) = \sum_{j=1}^N a_j(t) s_j^k$. -/
def timeDepPointwiseCoeffs {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ)
    (t : ℝ) : Fin (d + 1) → ℝ :=
  continuationCoeffs d s (fun j ↦ a j t)

theorem timeDepPointwiseCoeffs_def {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ) :
    timeDepPointwiseCoeffs d s a = fun t ↦ continuationCoeffs d s (fun j ↦ a j t) := by rfl

@[simp] theorem timeDepPointwiseCoeffs_apply {N : ℕ} (d : ℕ) (s : Fin N → ℤ) (a : Fin N → ℝ → ℝ)
    (t : ℝ) (k : Fin (d + 1)) :
    timeDepPointwiseCoeffs d s a t k = ∑ j : Fin N, a j t * (s j : ℝ) ^ (k : ℕ) := by
  simp [timeDepPointwiseCoeffs]

/-- Time-dependent continued linear PDE operator evaluated independently at each fixed `t`. -/
noncomputable def timeDepPdeRhs (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ)
    (ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  linearPdeRhs d Δx (fun k ↦ c k t) (fun y ↦ ρ y t) x

theorem timeDepPdeRhs_def (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ) :
    timeDepPdeRhs d Δx c = fun ρ t x ↦ linearPdeRhs d Δx (fun k ↦ c k t) (fun y ↦ ρ y t) x :=
  by rfl

@[simp] theorem timeDepPdeRhs_apply (d : ℕ) (Δx : ℝ) (c : Fin (d + 1) → ℝ → ℝ)
    (ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    timeDepPdeRhs d Δx c ρ t x =
      ∑ k : Fin (d + 1), c k t * (Δx ^ (k : ℕ) / (k : ℕ).factorial) *
        iteratedDeriv (k : ℕ) (fun y ↦ ρ y t) x := by rw [timeDepPdeRhs, linearPdeRhs_apply]

/-- At each fixed time `t`, weighting the $d$-th order Taylor polynomials around `x` by `a_j(t)`
recovers `timeDepPdeRhs`. -/
theorem sum_mul_taylor_poly_eq_timeDepPdeRhs {N : ℕ} (d : ℕ) (Δx : ℝ) (s : Fin N → ℤ)
    (a : Fin N → ℝ → ℝ) (c : Fin (d + 1) → ℝ → ℝ) (t : ℝ)
    (hc : ∀ k : Fin (d + 1), c k t = timeDepPointwiseCoeffs d s a t k) (ρ : ℝ → ℝ → ℝ) (x : ℝ) :
    (∑ j : Fin N, a j t * ∑ k : Fin (d + 1),
      iteratedDeriv (k : ℕ) (fun y ↦ ρ y t) x * ((s j : ℝ) * Δx) ^ (k : ℕ) /
        (k : ℕ).factorial) =
      timeDepPdeRhs d Δx c ρ t x := by
  rw [timeDepPdeRhs_apply]
  have hfun : (fun k ↦ c k t) = continuationCoeffs d s (fun j ↦ a j t) :=
    funext fun k ↦ by rw [hc k, timeDepPointwiseCoeffs_def]
  calc
    (∑ j : Fin N, a j t * ∑ k : Fin (d + 1),
      iteratedDeriv (k : ℕ) (fun y ↦ ρ y t) x * ((s j : ℝ) * Δx) ^ (k : ℕ) /
        (k : ℕ).factorial)
        = linearPdeRhs d Δx (continuationCoeffs d s (fun j ↦ a j t)) (fun y ↦ ρ y t) x :=
      sum_mul_taylor_poly_eq_linearPdeRhs d s (fun j ↦ a j t) Δx (fun y ↦ ρ y t) x
    _ = ∑ k : Fin (d + 1), c k t * (Δx ^ (k : ℕ) / (k : ℕ).factorial) *
          iteratedDeriv (k : ℕ) (fun y ↦ ρ y t) x := by
      rw [linearPdeRhs_apply, ← hfun]

/-- Pointwise continuation in time is valid at every `t` whenever `Δx ≠ 0`, `s` is injective, and
`N ≤ d + 1`. -/
theorem timeDep_forall_isValidContinuation {N d : ℕ} {Δx : ℝ} (hΔx : Δx ≠ 0) {s : Fin N → ℤ}
    (hs : Function.Injective s) (a : Fin N → ℝ → ℝ) (hd : N ≤ d + 1) :
    ∀ t : ℝ, IsValidContinuation Δx s (fun j ↦ a j t) d :=
  fun t ↦ isValidContinuation_of_le hΔx hs (fun j ↦ a j t) hd

/-- Omitting the $k = 0$ reaction term $c_0(x)\rho(x)$ in Section IV-B
(`\label{linear_space_dependent_PDE}`, `L767`) and Section IV-C
(`\label{linear_space_step_dependent_PDE}`, `L853`) fails on the scalar decay ODE
$\dot\rho_i = -\rho_i$ with $\rho \equiv 1$, yielding $0 \ne -1$, whereas both `spaceDepPdeRhs` and
`unequalSpacingPdeRhs` yield $-1$. -/
theorem spaceDepPdeRhs_omit_zero_ne_ode :
    let N : ℤ → ℕ := fun _ ↦ 1
    let s : (i : ℤ) → Fin (N i) → ℤ := fun _ _ ↦ 0
    let a : (i : ℤ) → Fin (N i) → ℝ := fun _ _ ↦ -1
    let x : ℤ → ℝ := fun i ↦ (i : ℝ)
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ → ℝ := ![fun _ ↦ -1, fun _ ↦ 0]
    (∀ i : ℤ, ∀ k : Fin 2, c k (x i) = spaceDepPointwiseCoeffs 1 N s a i k) ∧
      (∀ i : ℤ, ∀ k : Fin 2, c k (x i) = unequalSpacingPointwiseCoeffs 1 N s a x i k) ∧
      (∀ i : ℤ, spaceDepOdeRhs N s a (fun m ↦ ρ (x m)) i = -1) ∧
      (∀ y : ℝ, spaceDepPdeRhs 1 1 c ρ y = -1) ∧
      (∀ y : ℝ, unequalSpacingPdeRhs 1 c ρ y = -1) ∧
      (∀ y : ℝ, (∑ r : Fin 1, c r.succ y *
        ((1 : ℝ) ^ (r.succ : ℕ) / (r.succ : ℕ).factorial) *
          iteratedDeriv (r.succ : ℕ) ρ y) = 0) ∧
      (∀ i : ℤ, (∑ r : Fin 1, c r.succ (x i) *
        ((1 : ℝ) ^ (r.succ : ℕ) / (r.succ : ℕ).factorial) *
          iteratedDeriv (r.succ : ℕ) ρ (x i)) ≠
        spaceDepOdeRhs N s a (fun m ↦ ρ (x m)) i) := by
  intro N s a x ρ c
  refine ⟨fun i k ↦ ?_, fun i k ↦ ?_, fun i ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_, fun i ↦ ?_⟩
  · fin_cases k <;> simp [c, N, s, a]
  · fin_cases k <;> simp [c, N, s, a]
  · simp [N, a, ρ]
  · simp [c, ρ, Fin.sum_univ_two]
  · simp [c, ρ, Fin.sum_univ_two]
  · simp [c]
  · simp [c, N, a, ρ]

/-- Boundary ODE right-hand side at $i = 1$ under the Robin boundary condition
$\alpha \rho(0) + \beta \partial_x \rho(0) = c$, obtained by substituting the ghost cell
$\rho_0 = (\beta \rho_1 - c \Delta x) / (\beta - \alpha \Delta x)$. -/
noncomputable def heatOdeRobinBc (Δx α β c ρ₁ ρ₂ : ℝ) : ℝ :=
  ((β * ρ₁ - c * Δx) / (β - α * Δx) - 2 * ρ₁ + ρ₂) / Δx ^ 2

theorem heatOdeRobinBc_def :
    heatOdeRobinBc = fun Δx α β c ρ₁ ρ₂ ↦
      ((β * ρ₁ - c * Δx) / (β - α * Δx) - 2 * ρ₁ + ρ₂) / Δx ^ 2 := by rfl

@[simp] theorem heatOdeRobinBc_apply (Δx α β c ρ₁ ρ₂ : ℝ) :
    heatOdeRobinBc Δx α β c ρ₁ ρ₂ =
      ((β * ρ₁ - c * Δx) / (β - α * Δx) - 2 * ρ₁ + ρ₂) / Δx ^ 2 := by rfl

/-- Specializing `heatOdeRobinBc` to $\alpha = 1, \beta = 0$ ($\Delta x \ne 0$) recovers
`heatOdeDirichletBc`. -/
theorem heatOdeRobinBc_dirichlet {Δx : ℝ} (hΔx : Δx ≠ 0) (c ρ₁ ρ₂ : ℝ) :
    heatOdeRobinBc Δx 1 0 c ρ₁ ρ₂ = heatOdeDirichletBc Δx c ρ₁ ρ₂ := by
  rw [heatOdeRobinBc_apply, heatOdeDirichletBc_apply]
  field_simp [hΔx]; ring

/-- Specializing `heatOdeRobinBc` to $\alpha = 0, \beta = 1$ recovers `heatOdeNeumannBc`. -/
theorem heatOdeRobinBc_neumann (Δx c ρ₁ ρ₂ : ℝ) :
    heatOdeRobinBc Δx 0 1 c ρ₁ ρ₂ = heatOdeNeumannBc Δx c ρ₁ ρ₂ := by
  rw [heatOdeRobinBc_apply, heatOdeNeumannBc_apply]
  by_cases hΔx : Δx = 0
  · subst hΔx; simp
  · field_simp [hΔx]; ring

/-- For $\Delta x \ne 0$ and $\beta - \alpha \Delta x \ne 0$, the discrete Robin constraint
$\alpha \rho_0 + \beta (\rho_1 - \rho_0) / \Delta x = c$ holds if and only if
$\rho_0 = (\beta \rho_1 - c \Delta x) / (\beta - \alpha \Delta x)$. -/
theorem robin_ghost_solve_iff {Δx α β : ℝ} (hΔx : Δx ≠ 0) (hden : β - α * Δx ≠ 0)
    (c ρ₀ ρ₁ : ℝ) :
    α * ρ₀ + β * ((ρ₁ - ρ₀) / Δx) = c ↔ ρ₀ = (β * ρ₁ - c * Δx) / (β - α * Δx) := by
  constructor
  · intro h
    have hmul : α * Δx * ρ₀ + β * (ρ₁ - ρ₀) = c * Δx := by
      field_simp [hΔx] at h; linarith
    have hlin : (β - α * Δx) * ρ₀ = β * ρ₁ - c * Δx := by linarith
    exact (eq_div_iff_mul_eq hden).mpr (by linarith)
  · rintro rfl; field_simp [hΔx, hden]; ring

/-- For $\Delta x \ne 0$ and $\beta - \alpha \Delta x \ne 0$, `heatOdeInterior` at $i = 1$ equals
`heatOdeRobinBc` if and only if the ghost cell satisfies the discrete Robin condition
$\alpha \rho_0 + \beta (\rho_1 - \rho_0) / \Delta x = c$. -/
theorem heatOdeInterior_eq_robin_iff {Δx α β : ℝ} (hΔx : Δx ≠ 0) (hden : β - α * Δx ≠ 0)
    (c : ℝ) (ρ : ℤ → ℝ) :
    heatOdeInterior Δx ρ 1 = heatOdeRobinBc Δx α β c (ρ 1) (ρ 2) ↔
      α * ρ 0 + β * ((ρ 1 - ρ 0) / Δx) = c := by
  rw [robin_ghost_solve_iff hΔx hden, heatOdeInterior_apply, heatOdeRobinBc_apply,
    show (1 - 1 : ℤ) = 0 by rfl, show (1 + 1 : ℤ) = 2 by rfl,
    div_left_inj₀ (pow_ne_zero 2 hΔx)]
  constructor <;> intro h <;> linarith

/-- Order-0 + order-1 continuation of the Robin ghost-cell algebraic constraint
$\alpha \rho_0 + \beta (\rho_1 - \rho_0) / \Delta x = c$ at $x = 0$ ($\Delta x \ne 0$) recovers
`RobinBc α β c ρ`. -/
theorem linearPdeRhs_robin_ghost_iff {Δx : ℝ} (hΔx : Δx ≠ 0) (α β c : ℝ) (ρ : ℝ → ℝ) :
    α * linearPdeRhs 0 Δx (continuationCoeffs 0 ![0] ![1]) ρ 0 +
        β * linearPdeRhs 1 Δx (continuationCoeffs 1 transportStencil (transportGains Δx)) ρ 0 =
      c ↔ RobinBc α β c ρ := by
  rw [linearPdeRhs_transport hΔx, transportPdeRhs_apply, robinBc_iff]; simp

end Papers.arxiv_2101_10060
