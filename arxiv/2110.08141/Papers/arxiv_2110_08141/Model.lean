module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncheng Li, Trivikram Dokka, Guglielmo
   Lulli, Fabrizio Lacalandra, "Data-driven Heuristics for DC optimal transmission switching
   problem", arXiv:2110.08141, https://arxiv.org/abs/2110.08141. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DC Optimal Transmission Switching and DC Optimal Power Flow Models

This module formalizes the mathematical programming formulations of the DC Optimal
Transmission Switching (DC OTS) problem, its big-$M$ mixed-integer linear reformulation, the
cardinality-constrained DC OTS variant, and the underlying DC Optimal Power Flow (DC OPF)
subproblem on a finite directed power network $D = (N, E)$.

## Main declarations

- `DCOTSNetwork`: directed power grid parameters $(N, E, G, d, c, B, \bar{f}, p^{\min}, p^{\max})$.
- `DCOTSState`: decision variables $(p, f, \theta, x)$ of the DC OTS formulation.
- `DCOTSNetwork.IsFeasible`, `DCOTSNetwork.IsOptimal`: feasibility and optimality for the
  nonlinear DC OTS problem.
- `DCOTSNetwork.IsLinearizedFeasible`, `DCOTSNetwork.IsValidBigM`, `DCOTSNetwork.optBigM`:
  big-$M$ linearized Kirchhoff constraints, valid big-$M$ vectors, and the theoretical
  minimum big-$M$ parameter $M_e^{\mathrm{opt}}$.
- `DCOTSNetwork.IsCardFeasible`, `DCOTSNetwork.IsCardFeasible.mono_budget`: cardinality-constrained
  DC OTS with at most $L$ switched-off branches and monotonicity in $L$.
- `DCOTSNetwork.baseGraph`, `DCOTSNetwork.activeGraph`, `DCOTSNetwork.IsConnectedSolution`:
  underlying and active undirected network connectivity.
- `DCOPFState`, `DCOTSNetwork.IsOPFFeasible`, `DCOTSNetwork.opfToOTSState`: DC OPF subproblem
  and its exact equivalence with all-lines-on-service DC OTS.

## Source correspondence

- `OTS_paper.tex` (`arXiv:2110.08141`):
  - DC OTS formulation (Section 2, Eq. (2.1a)--(2.1g)).
  - Big-$M$ linearized Kirchhoff constraints (Eq. (2.2)).
  - Theoretical minimum big-$M$ (`M_{ij}^{opt}`, Section 2).
  - DC OPF formulation (Section 3.1, Eq. (3.1a)--(3.1e)).
  - Cardinality-constrained DC OTS ($\sum_{(i,j) \in E} (1 - x_{ij}) \leq L$, Section 4.3).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2110_08141

open Finset

public section

section CoreTypes

universe u v

/-- A finite directed power network $D = (N, E)$ with generator bus subset $G \subseteq N$,
nodal power demands $d_i$, generator marginal costs $c_i$, branch susceptances $B_e$,
thermal branch flow capacities $\bar{f}_e$, and generation bounds $[p_i^{\min}, p_i^{\max}]$. -/
@[ext]
structure DCOTSNetwork (N : Type u) (E : Type v) where
  /-- Source bus of each directed branch. -/
  src : E → N
  /-- Target bus of each directed branch. -/
  dst : E → N
  /-- Subset of buses equipped with power generators. -/
  generators : Finset N
  /-- Nodal active power demand $d_i$ at each bus. -/
  demand : N → ℝ
  /-- Marginal active power production cost $c_i$ at each generator bus. -/
  cost : N → ℝ
  /-- Branch susceptance $B_{ij}$ for each branch. -/
  susceptance : E → ℝ
  /-- Maximum active power flow capacity $\bar{f}_{ij}$ for each branch. -/
  flowLimit : E → ℝ
  /-- Minimum active power generation limit $p_i^{\min}$. -/
  genMin : N → ℝ
  /-- Maximum active power generation limit $p_i^{\max}$. -/
  genMax : N → ℝ

/-- Decision variables $(p, f, \theta, x)$ for the DC Optimal Transmission Switching problem. -/
@[ext]
structure DCOTSState (N : Type u) (E : Type v) where
  /-- Active power production $p_i$ at each bus. -/
  power : N → ℝ
  /-- Active power flow $f_e$ across each branch. -/
  flow : E → ℝ
  /-- Voltage phase angle $\theta_i$ at each bus. -/
  angle : N → ℝ
  /-- Binary on/off switching status $x_e \in \{0, 1\}$ of each branch. -/
  switch : E → ℝ

/-- Decision variables $(p, f, \theta)$ for the DC Optimal Power Flow problem (all branches
fixed in service). -/
@[ext]
structure DCOPFState (N : Type u) (E : Type v) where
  /-- Active power production $p_i$ at each bus. -/
  power : N → ℝ
  /-- Active power flow $f_e$ across each branch. -/
  flow : E → ℝ
  /-- Voltage phase angle $\theta_i$ at each bus. -/
  angle : N → ℝ

/-- Integrality condition $x_e \in \{0, 1\}$ for all branches $e \in E$. -/
@[expose] def isBinarySwitch {E : Type v} (x : E → ℝ) : Prop :=
  ∀ e : E, x e = 0 ∨ x e = 1

lemma isBinarySwitch_def {E : Type v} (x : E → ℝ) :
    isBinarySwitch x = ∀ e : E, x e = 0 ∨ x e = 1 :=
  rfl

end CoreTypes

section BranchConstraints

universe u v

variable {N : Type u} {E : Type v}

/-- Nonlinear switching DC Kirchhoff law on branch $e$:
$f_e = B_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{dst}(e)}) x_e$. -/
@[expose] def DCOTSNetwork.switchingKirchhoffAt (net : DCOTSNetwork N E)
    (st : DCOTSState N E) (e : E) : Prop :=
  st.flow e = net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) * st.switch e

lemma DCOTSNetwork.switchingKirchhoffAt_def (net : DCOTSNetwork N E)
    (st : DCOTSState N E) (e : E) :
    net.switchingKirchhoffAt st e =
      (st.flow e =
        net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) * st.switch e) :=
  rfl

/-- Thermal power flow limit on branch $e$: $-\bar{f}_e x_e \leq f_e \leq \bar{f}_e x_e$. -/
@[expose] def DCOTSNetwork.flowLimitAt (net : DCOTSNetwork N E) (st : DCOTSState N E)
    (e : E) : Prop :=
  -net.flowLimit e * st.switch e ≤ st.flow e ∧ st.flow e ≤ net.flowLimit e * st.switch e

lemma DCOTSNetwork.flowLimitAt_def (net : DCOTSNetwork N E) (st : DCOTSState N E) (e : E) :
    net.flowLimitAt st e =
      (-net.flowLimit e * st.switch e ≤ st.flow e ∧ st.flow e ≤ net.flowLimit e * st.switch e) :=
  rfl

/-- Active power generation bounds at generator bus $i \in G$:
$p_i^{\min} \leq p_i \leq p_i^{\max}$. -/
@[expose] def DCOTSNetwork.genLimitAt (net : DCOTSNetwork N E) (st : DCOTSState N E)
    (i : N) : Prop :=
  net.genMin i ≤ st.power i ∧ st.power i ≤ net.genMax i

lemma DCOTSNetwork.genLimitAt_def (net : DCOTSNetwork N E) (st : DCOTSState N E) (i : N) :
    net.genLimitAt st i = (net.genMin i ≤ st.power i ∧ st.power i ≤ net.genMax i) :=
  rfl

/-- Big-$M$ linearized Kirchhoff constraint on branch $e$:
$-(1 - x_e) M_e \leq f_e - B_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{dst}(e)})
\leq (1 - x_e) M_e$. -/
@[expose] def DCOTSNetwork.linearizedKirchhoffAt (net : DCOTSNetwork N E) (M : E → ℝ)
    (st : DCOTSState N E) (e : E) : Prop :=
  -(1 - st.switch e) * M e ≤
    st.flow e - net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) ∧
  st.flow e - net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) ≤
    (1 - st.switch e) * M e

lemma DCOTSNetwork.linearizedKirchhoffAt_def (net : DCOTSNetwork N E) (M : E → ℝ)
    (st : DCOTSState N E) (e : E) :
    net.linearizedKirchhoffAt M st e =
      (-(1 - st.switch e) * M e ≤
        st.flow e - net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) ∧
      st.flow e - net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e)) ≤
        (1 - st.switch e) * M e) :=
  rfl

/-- When a branch is on service ($x_e = 1$), the big-$M$ linearized Kirchhoff constraint is
equivalent to the nonlinear Kirchhoff constraint for any $M_e \in \mathbb{R}$. -/
theorem DCOTSNetwork.linearizedKirchhoffAt_iff_of_switch_one (net : DCOTSNetwork N E)
    (M : E → ℝ) (st : DCOTSState N E) {e : E} (hx : st.switch e = 1) :
    net.linearizedKirchhoffAt M st e ↔ net.switchingKirchhoffAt st e := by
  simp only [DCOTSNetwork.linearizedKirchhoffAt, DCOTSNetwork.switchingKirchhoffAt, hx,
    sub_self, neg_zero, zero_mul, mul_one]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    rw [h]
    exact ⟨by ring_nf; exact le_rfl, by ring_nf; exact le_rfl⟩

/-- When a branch is off service ($x_e = 0$) and has nonnegative flow capacity $\bar{f}_e \geq 0$,
any state obeying the flow limit satisfies the linearized Kirchhoff constraint if and only if
$|B_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{dst}(e)})| \leq M_e$. -/
theorem DCOTSNetwork.linearizedKirchhoffAt_iff_of_switch_zero (net : DCOTSNetwork N E)
    (M : E → ℝ) (st : DCOTSState N E) {e : E} (hx : st.switch e = 0)
    (hfl : net.flowLimitAt st e) :
    net.linearizedKirchhoffAt M st e ↔
      |net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e))| ≤ M e := by
  obtain ⟨hfl1, hfl2⟩ := hfl
  simp only [hx, mul_zero] at hfl1 hfl2
  have hf0 : st.flow e = 0 := le_antisymm hfl2 hfl1
  simp only [DCOTSNetwork.linearizedKirchhoffAt, hx, sub_zero, one_mul, hf0, zero_sub, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Underlying undirected simple graph of the power network $(N, E)$. -/
@[expose] def DCOTSNetwork.baseGraph (net : DCOTSNetwork N E) : SimpleGraph N where
  Adj u v := u ≠ v ∧ ∃ e : E,
    (net.src e = u ∧ net.dst e = v) ∨ (net.src e = v ∧ net.dst e = u)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ he ↦ he.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma DCOTSNetwork.baseGraph_adj_iff (net : DCOTSNetwork N E) (u v : N) :
    net.baseGraph.Adj u v ↔
      u ≠ v ∧ ∃ e : E, (net.src e = u ∧ net.dst e = v) ∨ (net.src e = v ∧ net.dst e = u) := by rfl

/-- Undirected simple graph formed by the branches switched on ($x_e = 1$) in state `st`. -/
@[expose] def DCOTSNetwork.activeGraph (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    SimpleGraph N where
  Adj u v := u ≠ v ∧ ∃ e : E, st.switch e = 1 ∧
    ((net.src e = u ∧ net.dst e = v) ∨ (net.src e = v ∧ net.dst e = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp fun _ ⟨hx, he⟩ ↦ ⟨hx, he.symm⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma DCOTSNetwork.activeGraph_adj_iff (net : DCOTSNetwork N E) (st : DCOTSState N E) (u v : N) :
    (net.activeGraph st).Adj u v ↔
      u ≠ v ∧ ∃ e : E, st.switch e = 1 ∧
        ((net.src e = u ∧ net.dst e = v) ∨ (net.src e = v ∧ net.dst e = u)) := by rfl

/-- The active graph of any switching configuration is a subgraph of the underlying network. -/
theorem DCOTSNetwork.activeGraph_le_baseGraph (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    net.activeGraph st ≤ net.baseGraph := by
  intro _ _ ⟨hne, e, _, he⟩
  exact ⟨hne, e, he⟩

/-- Predicate stating that the lines switched on in `st` form a connected network. -/
@[expose] def DCOTSNetwork.IsConnectedSolution (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    Prop :=
  (net.activeGraph st).Connected

lemma DCOTSNetwork.isConnectedSolution_iff (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    net.IsConnectedSolution st ↔ (net.activeGraph st).Connected := by rfl

/-- Embedding a DC OPF state $(p, f, \theta)$ into DC OTS by switching all lines on ($x_e = 1$). -/
@[expose] def DCOTSNetwork.opfToOTSState (_net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    DCOTSState N E where
  power := opf.power
  flow := opf.flow
  angle := opf.angle
  switch := fun _ ↦ 1

@[simp]
lemma DCOTSNetwork.opfToOTSState_power (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    (net.opfToOTSState opf).power = opf.power := rfl

@[simp]
lemma DCOTSNetwork.opfToOTSState_flow (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    (net.opfToOTSState opf).flow = opf.flow := rfl

@[simp]
lemma DCOTSNetwork.opfToOTSState_angle (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    (net.opfToOTSState opf).angle = opf.angle := rfl

@[simp]
lemma DCOTSNetwork.opfToOTSState_switch (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    (net.opfToOTSState opf).switch = fun _ ↦ 1 := rfl

/-- Total power generation cost $\sum_{i \in G} p_i c_i$. -/
@[expose] def DCOTSNetwork.objective (net : DCOTSNetwork N E) (p : N → ℝ) : ℝ :=
  ∑ i ∈ net.generators, p i * net.cost i

lemma DCOTSNetwork.objective_def (net : DCOTSNetwork N E) (p : N → ℝ) :
    net.objective p = ∑ i ∈ net.generators, p i * net.cost i :=
  rfl

end BranchConstraints

section Formulations

universe u v

variable {N : Type u} {E : Type v} [DecidableEq N] [Fintype E]

/-- Net active power flow entering bus $i$: $\sum_{e : \mathrm{dst}(e) = i} f_e -
\sum_{e : \mathrm{src}(e) = i} f_e$. -/
@[expose] def netInflow (net : DCOTSNetwork N E) (f : E → ℝ) (i : N) : ℝ :=
  (∑ e ∈ univ.filter (fun e ↦ net.dst e = i), f e) -
    (∑ e ∈ univ.filter (fun e ↦ net.src e = i), f e)

lemma netInflow_def (net : DCOTSNetwork N E) (f : E → ℝ) (i : N) :
    netInflow net f i =
      (∑ e ∈ univ.filter (fun e ↦ net.dst e = i), f e) -
        (∑ e ∈ univ.filter (fun e ↦ net.src e = i), f e) :=
  rfl

/-- Nodal power balance at bus $i$ in DC OTS: net inflow equals $d_i$ when $i \notin G$, and
net inflow plus $p_i$ equals $d_i$ when $i \in G$. -/
@[expose] def DCOTSNetwork.powerBalanceAt (net : DCOTSNetwork N E) (st : DCOTSState N E) (i : N) :
    Prop :=
  if i ∈ net.generators then
    netInflow net st.flow i + st.power i = net.demand i
  else
    netInflow net st.flow i = net.demand i

lemma DCOTSNetwork.powerBalanceAt_of_mem (net : DCOTSNetwork N E) (st : DCOTSState N E)
    {i : N} (hi : i ∈ net.generators) :
    net.powerBalanceAt st i ↔ netInflow net st.flow i + st.power i = net.demand i := by
  simp [DCOTSNetwork.powerBalanceAt, show i ∈ net.generators from hi]

lemma DCOTSNetwork.powerBalanceAt_of_notMem (net : DCOTSNetwork N E) (st : DCOTSState N E)
    {i : N} (hi : i ∉ net.generators) :
    net.powerBalanceAt st i ↔ netInflow net st.flow i = net.demand i := by
  simp [DCOTSNetwork.powerBalanceAt, show i ∉ net.generators from hi]

/-- Feasibility of a state $(p, f, \theta, x)$ for the nonlinear DC OTS problem. -/
@[expose] def DCOTSNetwork.IsFeasible (net : DCOTSNetwork N E) (st : DCOTSState N E) : Prop :=
  (∀ i : N, net.powerBalanceAt st i) ∧
  (∀ e : E, net.switchingKirchhoffAt st e) ∧
  (∀ e : E, net.flowLimitAt st e) ∧
  (∀ i ∈ net.generators, net.genLimitAt st i) ∧
  isBinarySwitch st.switch

lemma DCOTSNetwork.isFeasible_iff (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    net.IsFeasible st ↔
      (∀ i : N, net.powerBalanceAt st i) ∧
      (∀ e : E, net.switchingKirchhoffAt st e) ∧
      (∀ e : E, net.flowLimitAt st e) ∧
      (∀ i ∈ net.generators, net.genLimitAt st i) ∧
      isBinarySwitch st.switch := by rfl

/-- Global optimality of a feasible DC OTS state $(p, f, \theta, x)$. -/
@[expose] def DCOTSNetwork.IsOptimal (net : DCOTSNetwork N E) (st : DCOTSState N E) : Prop :=
  net.IsFeasible st ∧
    ∀ st' : DCOTSState N E, net.IsFeasible st' → net.objective st.power ≤ net.objective st'.power

lemma DCOTSNetwork.isOptimal_iff (net : DCOTSNetwork N E) (st : DCOTSState N E) :
    net.IsOptimal st ↔
      net.IsFeasible st ∧
        ∀ st' : DCOTSState N E, net.IsFeasible st' →
          net.objective st.power ≤ net.objective st'.power := by rfl

/-- Feasibility of a state $(p, f, \theta, x)$ for the big-$M$ linearized DC OTS MILP. -/
@[expose] def DCOTSNetwork.IsLinearizedFeasible (net : DCOTSNetwork N E) (M : E → ℝ)
    (st : DCOTSState N E) : Prop :=
  (∀ i : N, net.powerBalanceAt st i) ∧
  (∀ e : E, net.linearizedKirchhoffAt M st e) ∧
  (∀ e : E, net.flowLimitAt st e) ∧
  (∀ i ∈ net.generators, net.genLimitAt st i) ∧
  isBinarySwitch st.switch

lemma DCOTSNetwork.isLinearizedFeasible_iff (net : DCOTSNetwork N E) (M : E → ℝ)
    (st : DCOTSState N E) :
    net.IsLinearizedFeasible M st ↔
      (∀ i : N, net.powerBalanceAt st i) ∧
      (∀ e : E, net.linearizedKirchhoffAt M st e) ∧
      (∀ e : E, net.flowLimitAt st e) ∧
      (∀ i ∈ net.generators, net.genLimitAt st i) ∧
      isBinarySwitch st.switch := by rfl

/-- A big-$M$ vector $M : E \to \mathbb{R}$ is valid on a subset $S$ of feasible DC OTS
solutions if every state in $S$ satisfies the linearized DC OTS formulation with $M$. -/
@[expose] def DCOTSNetwork.IsValidBigMOn (net : DCOTSNetwork N E) (S : Set (DCOTSState N E))
    (M : E → ℝ) : Prop :=
  ∀ st ∈ S, net.IsLinearizedFeasible M st

/-- A big-$M$ vector $M : E \to \mathbb{R}$ is globally valid for DC OTS if it does not cut off
any feasible solution of DC OTS. -/
@[expose] def DCOTSNetwork.IsValidBigM (net : DCOTSNetwork N E) (M : E → ℝ) : Prop :=
  ∀ st : DCOTSState N E, net.IsFeasible st → net.IsLinearizedFeasible M st

/-- Theoretically smallest big-$M$ value
$M_e^{\mathrm{opt}} = B_e \cdot \sup_{x \in F_{\mathrm{conn}}} |\theta_{\mathrm{src}(e)} -
\theta_{\mathrm{dst}(e)}|$ over the connected DC OTS feasible set $F_{\mathrm{conn}}$
(incorporating the Section 2 standing connectivity assumption). -/
@[expose] noncomputable def DCOTSNetwork.optBigM (net : DCOTSNetwork N E) (e : E) : ℝ :=
  net.susceptance e *
    sSup { δ : ℝ | ∃ st : DCOTSState N E, net.IsFeasible st ∧ net.IsConnectedSolution st ∧
      δ = |st.angle (net.src e) - st.angle (net.dst e)| }

lemma DCOTSNetwork.optBigM_def (net : DCOTSNetwork N E) (e : E) :
    net.optBigM e =
      net.susceptance e *
        sSup { δ : ℝ | ∃ st : DCOTSState N E, net.IsFeasible st ∧ net.IsConnectedSolution st ∧
          δ = |st.angle (net.src e) - st.angle (net.dst e)| } :=
  rfl

/-- A big-$M$ vector $M$ is valid for any feasible DC OTS state satisfying
$|B_e (\theta_{\mathrm{src}(e)} - \theta_{\mathrm{dst}(e)})| \leq M_e$ on every switched-off
branch $e$. -/
theorem DCOTSNetwork.isLinearizedFeasible_of_isFeasible (net : DCOTSNetwork N E)
    (M : E → ℝ) {st : DCOTSState N E} (hfeas : net.IsFeasible st)
    (hbound : ∀ e : E, st.switch e = 0 →
      |net.susceptance e * (st.angle (net.src e) - st.angle (net.dst e))| ≤ M e) :
    net.IsLinearizedFeasible M st := by
  rcases hfeas with ⟨hbal, hkir, hfl, hgen, hbin⟩
  refine ⟨hbal, fun e ↦ ?_, hfl, hgen, hbin⟩
  rcases hbin e with hx0 | hx1
  · exact (net.linearizedKirchhoffAt_iff_of_switch_zero M st hx0 (hfl e)).mpr (hbound e hx0)
  · exact (net.linearizedKirchhoffAt_iff_of_switch_one M st hx1).mpr (hkir e)

/-- Cardinality-constrained DC OTS feasibility: DC OTS feasibility together with the switching
budget $\sum_{e \in E} (1 - x_e) \leq L$. -/
@[expose] def DCOTSNetwork.IsCardFeasible (net : DCOTSNetwork N E) (L : ℝ) (st : DCOTSState N E) :
    Prop :=
  net.IsFeasible st ∧ (∑ e : E, (1 - st.switch e)) ≤ L

lemma DCOTSNetwork.isCardFeasible_iff (net : DCOTSNetwork N E) (L : ℝ) (st : DCOTSState N E) :
    net.IsCardFeasible L st ↔ net.IsFeasible st ∧ (∑ e : E, (1 - st.switch e)) ≤ L := by rfl

/-- Increasing the switching cardinality budget $L$ enlarges the feasible region of
cardinality-constrained DC OTS. -/
theorem DCOTSNetwork.IsCardFeasible.mono_budget {net : DCOTSNetwork N E} {L₁ L₂ : ℝ}
    (hL : L₁ ≤ L₂) {st : DCOTSState N E} (h : net.IsCardFeasible L₁ st) :
    net.IsCardFeasible L₂ st :=
  ⟨h.1, h.2.trans hL⟩

/-- Feasibility of $(p, f, \theta)$ for the DC Optimal Power Flow (DC OPF) problem on $(N, E)$,
corresponding to fixing $x_e = 1$ for every branch $e \in E$ (with $p_i = 0$ outside $G$). -/
@[expose] def DCOTSNetwork.IsOPFFeasible (net : DCOTSNetwork N E) (opf : DCOPFState N E) : Prop :=
  (∀ i : N, netInflow net opf.flow i + opf.power i = net.demand i) ∧
  (∀ i ∉ net.generators, opf.power i = 0) ∧
  (∀ e : E, opf.flow e = net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
  (∀ e : E, -net.flowLimit e ≤ opf.flow e ∧ opf.flow e ≤ net.flowLimit e) ∧
  (∀ i ∈ net.generators, net.genMin i ≤ opf.power i ∧ opf.power i ≤ net.genMax i)

lemma DCOTSNetwork.isOPFFeasible_iff (net : DCOTSNetwork N E) (opf : DCOPFState N E) :
    net.IsOPFFeasible opf ↔
      (∀ i : N, netInflow net opf.flow i + opf.power i = net.demand i) ∧
      (∀ i ∉ net.generators, opf.power i = 0) ∧
      (∀ e : E, opf.flow e =
        net.susceptance e * (opf.angle (net.src e) - opf.angle (net.dst e))) ∧
      (∀ e : E, -net.flowLimit e ≤ opf.flow e ∧ opf.flow e ≤ net.flowLimit e) ∧
      (∀ i ∈ net.generators, net.genMin i ≤ opf.power i ∧ opf.power i ≤ net.genMax i) := by rfl

/-- Any feasible DC OPF solution yields a feasible DC OTS solution with all branches on service
and the exact same objective value. -/
theorem DCOTSNetwork.IsOPFFeasible.toOTSFeasible {net : DCOTSNetwork N E} {opf : DCOPFState N E}
    (hopf : net.IsOPFFeasible opf) :
    net.IsFeasible (net.opfToOTSState opf) := by
  rcases hopf with ⟨hbal, hp0, hkir, hfl, hgen⟩
  refine ⟨fun i ↦ ?_, fun e ↦ ?_, fun e ↦ ?_, fun i hi ↦ hgen i hi, fun _ ↦ Or.inr rfl⟩
  · by_cases hi : i ∈ net.generators
    · simp [DCOTSNetwork.powerBalanceAt, hi, hbal i]
    · have h0 := hbal i
      rw [hp0 i hi, add_zero] at h0
      simp [DCOTSNetwork.powerBalanceAt, hi, h0]
  · simp [DCOTSNetwork.switchingKirchhoffAt, hkir e]
  · simp [DCOTSNetwork.flowLimitAt, hfl e]

end Formulations

end

end Papers.arxiv_2110_08141
