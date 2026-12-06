module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hannah Scanlon and John Gemmer, "Epidemic Conditions with Temporary Link Deactivation on a
Network SIR Disease Model", arXiv:2107.10940 (v1, 2021-07-22), https://arxiv.org/abs/2107.10940.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adaptive Network SIR Model with Temporary Link Deactivation: Core Definitions

Core types, state space, moment-closure approximation, 14-ODE vector fields, initial conditions,
and epidemic threshold quantities for the adaptive network SIR model with temporary link
deactivation of Scanlon and Gemmer (`arXiv:2107.10940v1`, 2021-07-22).

## Main declarations

- **Moment closure**: `Papers.arxiv_2107_10940.momentClosure`, `momentClosure_comm`,
  `momentClosure_nonneg`, `momentClosure_scale`.
- **Model parameters**: `Papers.arxiv_2107_10940.Params`,
  `Papers.arxiv_2107_10940.tableOneParams`.
- **14-compartment Euclidean state space**: `Papers.arxiv_2107_10940.Compartment`,
  `Papers.arxiv_2107_10940.State`, `card_compartment`, `nodeCompartments`,
  `activeEdgeCompartments`, `deactivatedEdgeCompartments`, `edgeCompartments`, `totalNodes`,
  `totalActiveEdges`, `totalDeactivatedEdges`, `totalEdges`, `posS`, `isOpen_posS`.
- **Triple links and 14-ODE vector fields**: `Papers.arxiv_2107_10940.TripleLinks`,
  `closedTriples`, `cutoffTriples`, `unclosedVectorField`, `vectorField`, `cutoffVectorField`,
  `vectorField_SI_momentClosure_form`.
- **Initial conditions**: `Papers.arxiv_2107_10940.simInitState`,
  `Papers.arxiv_2107_10940.initState`.
- **Epidemic thresholds**: `Papers.arxiv_2107_10940.basicReproNumber`,
  `Papers.arxiv_2107_10940.criticalBeta`, `Papers.arxiv_2107_10940.critDeactRate1`,
  `Papers.arxiv_2107_10940.critDeactRate2`.

## Source correspondence

- Moment closure approximation: Equation (4) and unnumbered Appendix equation.
- Network and ODE simulation parameters: Table 1.
- 14-compartment ODE system: Equations (10) and (11), with numerical
  cutoff when `S < 0.001` and initial conditions in Section 2.3 and Section 3.3.
- Basic reproduction number and critical deactivation rates: Equations (13), (5), (17), and (19).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_10940

/-! ### Moment closure approximation -/

/-- Pairwise moment closure approximation `((k - 1) / k) * (ab * bc / b)` for the expected
density of `[ABC]` triple links centered at a node of status `B` in a network of average degree
`k`. -/
noncomputable def momentClosure (k ab bc b : ℝ) : ℝ :=
  ((k - 1) / k) * (ab * bc / b)

theorem momentClosure_def (k ab bc b : ℝ) :
    momentClosure k ab bc b = ((k - 1) / k) * (ab * bc / b) :=
  rfl

/-- Symmetry of `momentClosure` in its two incident edge densities `ab` and `bc`. -/
theorem momentClosure_comm (k ab bc b : ℝ) :
    momentClosure k ab bc b = momentClosure k bc ab b := by
  simp only [momentClosure_def, mul_comm ab bc]

@[simp, grind =]
theorem momentClosure_zero_left (k bc b : ℝ) : momentClosure k 0 bc b = 0 := by
  simp [momentClosure_def]

@[simp, grind =]
theorem momentClosure_zero_right (k ab b : ℝ) : momentClosure k ab 0 b = 0 := by
  simp [momentClosure_def]

@[simp, grind =]
theorem momentClosure_one_degree (ab bc b : ℝ) : momentClosure 1 ab bc b = 0 := by
  simp [momentClosure_def]

/-- Nonnegativity of the moment closure when `1 ≤ k` and all state densities are nonnegative. -/
theorem momentClosure_nonneg {k ab bc b : ℝ}
    (hk : 1 ≤ k) (hab : 0 ≤ ab) (hbc : 0 ≤ bc) (hb : 0 ≤ b) :
    0 ≤ momentClosure k ab bc b := by
  rw [momentClosure_def]
  have hk1 : 0 ≤ k - 1 := sub_nonneg.mpr hk
  have hk0 : 0 ≤ k := by linarith
  positivity

/-- First-degree homogeneity of `momentClosure` in `(ab, bc, b)` for nonzero degree `k ≠ 0`,
center-compartment count `b ≠ 0`, and scale `c ≠ 0`. -/
theorem momentClosure_scale {k : ℝ} (hk : k ≠ 0) (ab bc : ℝ) {b : ℝ} (hb : b ≠ 0)
    {c : ℝ} (hc : c ≠ 0) :
    momentClosure k (c * ab) (c * bc) (c * b) = c * momentClosure k ab bc b := by
  simp only [momentClosure_def]
  field_simp

/-! ### Model parameters -/

/-- Parameters of the 14-ODE adaptive network SIR model with temporary link deactivation. -/
@[ext]
structure Params where
  /-- Force of infection along active `SI` edges. -/
  β : ℝ
  /-- Recovery rate of infected individuals. -/
  γ : ℝ
  /-- Temporary deactivation rate of active `SI` edges. -/
  p : ℝ
  /-- Reconnection rate of deactivated `SR` and `RR` edges. -/
  r : ℝ
  /-- Average node degree `\langle k \rangle` of the underlying contact network. -/
  avgDeg : ℝ

/-- Benchmark parameter configuration (`γ = 1 / 5`, `r = 9 / 10`, `\langle k \rangle = 12`)
parametrized by `(β, p)`. -/
noncomputable def tableOneParams (β p : ℝ) : Params :=
  ⟨β, 1 / 5, p, 9 / 10, 12⟩

theorem tableOneParams_def (β p : ℝ) :
    tableOneParams β p = ⟨β, 1 / 5, p, 9 / 10, 12⟩ :=
  rfl

@[simp, grind =]
theorem tableOneParams_β (β p : ℝ) : (tableOneParams β p).β = β := rfl

@[simp, grind =]
theorem tableOneParams_γ (β p : ℝ) : (tableOneParams β p).γ = 1 / 5 := rfl

@[simp, grind =]
theorem tableOneParams_p (β p : ℝ) : (tableOneParams β p).p = p := rfl

@[simp, grind =]
theorem tableOneParams_r (β p : ℝ) : (tableOneParams β p).r = 9 / 10 := rfl

@[simp, grind =]
theorem tableOneParams_avgDeg (β p : ℝ) : (tableOneParams β p).avgDeg = 12 := rfl

/-! ### 14-compartment index type and Euclidean state space -/

/-- The 14 compartments of the adaptive network SIR ODE model: 3 node compartments, 6 active edge
compartments, and 5 deactivated edge compartments. -/
inductive Compartment : Type
  /-- Susceptible nodes (`S`). -/
  | S
  /-- Infected nodes (`I`). -/
  | I
  /-- Recovered nodes (`R`). -/
  | R
  /-- Active susceptible-susceptible edges (`[SS]`). -/
  | SS
  /-- Active susceptible-infected edges (`[SI]`). -/
  | SI
  /-- Active susceptible-recovered edges (`[SR]`). -/
  | SR
  /-- Active infected-infected edges (`[II]`). -/
  | II
  /-- Active infected-recovered edges (`[IR]`). -/
  | IR
  /-- Active recovered-recovered edges (`[RR]`). -/
  | RR
  /-- Temporarily deactivated susceptible-infected edges (`[\widehat{SI}]`). -/
  | dSI
  /-- Temporarily deactivated susceptible-recovered edges (`[\widehat{SR}]`). -/
  | dSR
  /-- Temporarily deactivated infected-infected edges (`[\widehat{II}]`). -/
  | dII
  /-- Temporarily deactivated infected-recovered edges (`[\widehat{IR}]`). -/
  | dIR
  /-- Temporarily deactivated recovered-recovered edges (`[\widehat{RR}]`). -/
  | dRR
  deriving DecidableEq

/-- Finite enumeration of the 14 compartments of the adaptive SIR model. -/
instance instFintypeCompartment : Fintype Compartment where
  elems :=
    ⟨([.S, .I, .R, .SS, .SI, .SR, .II, .IR, .RR, .dSI, .dSR, .dII, .dIR, .dRR] :
        List Compartment), by decide⟩
  complete c := by cases c <;> decide

/-- 14-dimensional Euclidean state space `ℝ^{14}` indexed by `Compartment`. -/
abbrev State := EuclideanSpace ℝ Compartment

/-- There are exactly 14 compartments in the adaptive SIR ODE model. -/
@[simp]
theorem card_compartment : Fintype.card Compartment = 14 := rfl

/-- The 3 node compartments `{S, I, R}`. -/
def nodeCompartments : Finset Compartment := {.S, .I, .R}

theorem nodeCompartments_def : nodeCompartments = {.S, .I, .R} := rfl

/-- The 6 active edge compartments `{SS, SI, SR, II, IR, RR}`. -/
def activeEdgeCompartments : Finset Compartment := {.SS, .SI, .SR, .II, .IR, .RR}

theorem activeEdgeCompartments_def :
    activeEdgeCompartments = {.SS, .SI, .SR, .II, .IR, .RR} :=
  rfl

/-- The 5 deactivated edge compartments `{dSI, dSR, dII, dIR, dRR}`. -/
def deactivatedEdgeCompartments : Finset Compartment := {.dSI, .dSR, .dII, .dIR, .dRR}

theorem deactivatedEdgeCompartments_def :
    deactivatedEdgeCompartments = {.dSI, .dSR, .dII, .dIR, .dRR} :=
  rfl

/-- The 11 edge compartments (active and deactivated combined). -/
def edgeCompartments : Finset Compartment :=
  activeEdgeCompartments ∪ deactivatedEdgeCompartments

theorem edgeCompartments_def :
    edgeCompartments = activeEdgeCompartments ∪ deactivatedEdgeCompartments :=
  rfl

/-- There are 3 node compartments. -/
@[simp]
theorem card_nodeCompartments : nodeCompartments.card = 3 := by decide

/-- There are 6 active edge compartments. -/
@[simp]
theorem card_activeEdgeCompartments : activeEdgeCompartments.card = 6 := by decide

/-- There are 5 deactivated edge compartments. -/
@[simp]
theorem card_deactivatedEdgeCompartments : deactivatedEdgeCompartments.card = 5 := by decide

/-- There are 11 total edge compartments. -/
@[simp]
theorem card_edgeCompartments : edgeCompartments.card = 11 := by decide

/-- Node compartments are disjoint from active edge compartments. -/
theorem disjoint_node_activeEdge : Disjoint nodeCompartments activeEdgeCompartments := by
  decide

/-- Node compartments are disjoint from deactivated edge compartments. -/
theorem disjoint_node_deactivatedEdge :
    Disjoint nodeCompartments deactivatedEdgeCompartments := by
  decide

/-- Active edge compartments are disjoint from deactivated edge compartments. -/
theorem disjoint_activeEdge_deactivatedEdge :
    Disjoint activeEdgeCompartments deactivatedEdgeCompartments := by
  decide

/-- Node compartments are disjoint from all edge compartments. -/
theorem disjoint_node_edge : Disjoint nodeCompartments edgeCompartments := by
  decide

/-- The node and edge compartments partition all 14 compartments. -/
theorem nodeCompartments_union_edgeCompartments :
    nodeCompartments ∪ edgeCompartments = Finset.univ := by
  ext c
  cases c <;>
    simp [nodeCompartments_def, edgeCompartments_def,
      activeEdgeCompartments_def, deactivatedEdgeCompartments_def]

/-- Sum of a function over the 3 node compartments. -/
theorem sum_nodeCompartments {α : Type*} [AddCommMonoid α] (f : Compartment → α) :
    ∑ c ∈ nodeCompartments, f c = f .S + f .I + f .R := by
  simp [nodeCompartments_def, add_assoc]

/-- Sum of a function over the 6 active edge compartments. -/
theorem sum_activeEdgeCompartments {α : Type*} [AddCommMonoid α] (f : Compartment → α) :
    ∑ c ∈ activeEdgeCompartments, f c =
      f .SS + f .SI + f .SR + f .II + f .IR + f .RR := by
  simp [activeEdgeCompartments_def, add_assoc]

/-- Sum of a function over the 5 deactivated edge compartments. -/
theorem sum_deactivatedEdgeCompartments {α : Type*} [AddCommMonoid α] (f : Compartment → α) :
    ∑ c ∈ deactivatedEdgeCompartments, f c =
      f .dSI + f .dSR + f .dII + f .dIR + f .dRR := by
  simp [deactivatedEdgeCompartments_def, add_assoc]

/-- Sum of a function over all 11 edge compartments splits into active and deactivated sums. -/
theorem sum_edgeCompartments {α : Type*} [AddCommMonoid α] (f : Compartment → α) :
    ∑ c ∈ edgeCompartments, f c =
      (∑ c ∈ activeEdgeCompartments, f c) + ∑ c ∈ deactivatedEdgeCompartments, f c := by
  rw [edgeCompartments_def, Finset.sum_union disjoint_activeEdge_deactivatedEdge]

/-- Total node count `S + I + R`. -/
noncomputable def totalNodes (x : State) : ℝ :=
  x .S + x .I + x .R

theorem totalNodes_def (x : State) : totalNodes x = x .S + x .I + x .R := rfl

/-- Total active edge count `[SS] + [SI] + [SR] + [II] + [IR] + [RR]`. -/
noncomputable def totalActiveEdges (x : State) : ℝ :=
  x .SS + x .SI + x .SR + x .II + x .IR + x .RR

theorem totalActiveEdges_def (x : State) :
    totalActiveEdges x = x .SS + x .SI + x .SR + x .II + x .IR + x .RR :=
  rfl

/-- Total deactivated edge count `[\widehat{SI}] + [\widehat{SR}] + [\widehat{II}] +
[\widehat{IR}] + [\widehat{RR}]`. -/
noncomputable def totalDeactivatedEdges (x : State) : ℝ :=
  x .dSI + x .dSR + x .dII + x .dIR + x .dRR

theorem totalDeactivatedEdges_def (x : State) :
    totalDeactivatedEdges x = x .dSI + x .dSR + x .dII + x .dIR + x .dRR :=
  rfl

/-- Total edge count (active plus deactivated). -/
noncomputable def totalEdges (x : State) : ℝ :=
  totalActiveEdges x + totalDeactivatedEdges x

theorem totalEdges_def (x : State) :
    totalEdges x = totalActiveEdges x + totalDeactivatedEdges x :=
  rfl

/-- `totalNodes x` equals the sum over `nodeCompartments`. -/
theorem totalNodes_eq_sum (x : State) :
    totalNodes x = ∑ c ∈ nodeCompartments, x c := by
  rw [totalNodes_def, sum_nodeCompartments]

/-- `totalActiveEdges x` equals the sum over `activeEdgeCompartments`. -/
theorem totalActiveEdges_eq_sum (x : State) :
    totalActiveEdges x = ∑ c ∈ activeEdgeCompartments, x c := by
  rw [totalActiveEdges_def, sum_activeEdgeCompartments]

/-- `totalDeactivatedEdges x` equals the sum over `deactivatedEdgeCompartments`. -/
theorem totalDeactivatedEdges_eq_sum (x : State) :
    totalDeactivatedEdges x = ∑ c ∈ deactivatedEdgeCompartments, x c := by
  rw [totalDeactivatedEdges_def, sum_deactivatedEdgeCompartments]

/-- `totalEdges x` equals the sum over `edgeCompartments`. -/
theorem totalEdges_eq_sum (x : State) :
    totalEdges x = ∑ c ∈ edgeCompartments, x c := by
  rw [totalEdges_def, totalActiveEdges_eq_sum, totalDeactivatedEdges_eq_sum, sum_edgeCompartments]

@[simp]
theorem totalNodes_zero : totalNodes 0 = 0 := by
  simp [totalNodes_def]

@[simp]
theorem totalNodes_add (x y : State) : totalNodes (x + y) = totalNodes x + totalNodes y := by
  simp only [totalNodes_def, PiLp.add_apply]
  ring

@[simp]
theorem totalNodes_sub (x y : State) : totalNodes (x - y) = totalNodes x - totalNodes y := by
  simp only [totalNodes_def, PiLp.sub_apply]
  ring

@[simp]
theorem totalNodes_neg (x : State) : totalNodes (-x) = -totalNodes x := by
  simp only [totalNodes_def, PiLp.neg_apply]
  ring

@[simp]
theorem totalNodes_smul (a : ℝ) (x : State) : totalNodes (a • x) = a * totalNodes x := by
  simp only [totalNodes_def, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem totalActiveEdges_zero : totalActiveEdges 0 = 0 := by
  simp [totalActiveEdges_def]

@[simp]
theorem totalActiveEdges_add (x y : State) :
    totalActiveEdges (x + y) = totalActiveEdges x + totalActiveEdges y := by
  simp only [totalActiveEdges_def, PiLp.add_apply]
  ring

@[simp]
theorem totalActiveEdges_sub (x y : State) :
    totalActiveEdges (x - y) = totalActiveEdges x - totalActiveEdges y := by
  simp only [totalActiveEdges_def, PiLp.sub_apply]
  ring

@[simp]
theorem totalActiveEdges_neg (x : State) :
    totalActiveEdges (-x) = -totalActiveEdges x := by
  simp only [totalActiveEdges_def, PiLp.neg_apply]
  ring

@[simp]
theorem totalActiveEdges_smul (a : ℝ) (x : State) :
    totalActiveEdges (a • x) = a * totalActiveEdges x := by
  simp only [totalActiveEdges_def, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem totalDeactivatedEdges_zero : totalDeactivatedEdges 0 = 0 := by
  simp [totalDeactivatedEdges_def]

@[simp]
theorem totalDeactivatedEdges_add (x y : State) :
    totalDeactivatedEdges (x + y) = totalDeactivatedEdges x + totalDeactivatedEdges y := by
  simp only [totalDeactivatedEdges_def, PiLp.add_apply]
  ring

@[simp]
theorem totalDeactivatedEdges_sub (x y : State) :
    totalDeactivatedEdges (x - y) = totalDeactivatedEdges x - totalDeactivatedEdges y := by
  simp only [totalDeactivatedEdges_def, PiLp.sub_apply]
  ring

@[simp]
theorem totalDeactivatedEdges_neg (x : State) :
    totalDeactivatedEdges (-x) = -totalDeactivatedEdges x := by
  simp only [totalDeactivatedEdges_def, PiLp.neg_apply]
  ring

@[simp]
theorem totalDeactivatedEdges_smul (a : ℝ) (x : State) :
    totalDeactivatedEdges (a • x) = a * totalDeactivatedEdges x := by
  simp only [totalDeactivatedEdges_def, PiLp.smul_apply, smul_eq_mul]
  ring

@[simp]
theorem totalEdges_zero : totalEdges 0 = 0 := by
  simp [totalEdges_def]

@[simp]
theorem totalEdges_add (x y : State) :
    totalEdges (x + y) = totalEdges x + totalEdges y := by
  simp only [totalEdges_def, totalActiveEdges_add, totalDeactivatedEdges_add]
  ring

@[simp]
theorem totalEdges_sub (x y : State) :
    totalEdges (x - y) = totalEdges x - totalEdges y := by
  simp only [totalEdges_def, totalActiveEdges_sub, totalDeactivatedEdges_sub]
  ring

@[simp]
theorem totalEdges_neg (x : State) : totalEdges (-x) = -totalEdges x := by
  simp only [totalEdges_def, totalActiveEdges_neg, totalDeactivatedEdges_neg]
  ring

@[simp]
theorem totalEdges_smul (a : ℝ) (x : State) :
    totalEdges (a • x) = a * totalEdges x := by
  simp only [totalEdges_def, totalActiveEdges_smul, totalDeactivatedEdges_smul]
  ring

/-- Open regular domain `{x : State | 0 < x .S}` where the moment closure is smooth. -/
def posS : Set State := {x | 0 < x .S}

theorem posS_def : posS = {x : State | 0 < x .S} := rfl

@[simp, grind =]
theorem mem_posS_iff (x : State) : x ∈ posS ↔ 0 < x .S := Iff.rfl

/-- The positive-susceptible domain `posS` is open in `State`. -/
theorem isOpen_posS : IsOpen posS :=
  isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Compartment) .S).continuous

/-! ### Triple links and 14-ODE vector fields -/

/-- Bundle of the five triple-link quantities appearing in the unclosed edge ODEs. -/
@[ext]
structure TripleLinks where
  /-- Triple links of type `[SSI]`. -/
  tSSI : ℝ
  /-- Triple links of type `[ISI]`. -/
  tISI : ℝ
  /-- Triple links of type `[ISR]`. -/
  tISR : ℝ
  /-- Triple links of type `[I\widehat{SI}]`. -/
  tIdSI : ℝ
  /-- Triple links of type `[I\widehat{SR}]`. -/
  tIdSR : ℝ

/-- Moment-closed triple-link bundle at average degree `k` and state `x`. -/
noncomputable def closedTriples (k : ℝ) (x : State) : TripleLinks where
  tSSI := momentClosure k (x .SS) (x .SI) (x .S)
  tISI := momentClosure k (x .SI) (x .SI) (x .S)
  tISR := momentClosure k (x .SI) (x .SR) (x .S)
  tIdSI := momentClosure k (x .SI) (x .dSI) (x .S)
  tIdSR := momentClosure k (x .SI) (x .dSR) (x .S)

theorem closedTriples_def (k : ℝ) (x : State) :
    closedTriples k x =
      ⟨momentClosure k (x .SS) (x .SI) (x .S),
       momentClosure k (x .SI) (x .SI) (x .S),
       momentClosure k (x .SI) (x .SR) (x .S),
       momentClosure k (x .SI) (x .dSI) (x .S),
       momentClosure k (x .SI) (x .dSR) (x .S)⟩ :=
  rfl

@[simp, grind =]
theorem closedTriples_tSSI (k : ℝ) (x : State) :
    (closedTriples k x).tSSI = momentClosure k (x .SS) (x .SI) (x .S) := rfl

@[simp, grind =]
theorem closedTriples_tISI (k : ℝ) (x : State) :
    (closedTriples k x).tISI = momentClosure k (x .SI) (x .SI) (x .S) := rfl

@[simp, grind =]
theorem closedTriples_tISR (k : ℝ) (x : State) :
    (closedTriples k x).tISR = momentClosure k (x .SI) (x .SR) (x .S) := rfl

@[simp, grind =]
theorem closedTriples_tIdSI (k : ℝ) (x : State) :
    (closedTriples k x).tIdSI = momentClosure k (x .SI) (x .dSI) (x .S) := rfl

@[simp, grind =]
theorem closedTriples_tIdSR (k : ℝ) (x : State) :
    (closedTriples k x).tIdSR = momentClosure k (x .SI) (x .dSR) (x .S) := rfl

/-- Regularized triple-link bundle setting all moment closures to `0` when `x .S < ε`. -/
noncomputable def cutoffTriples (ε k : ℝ) (x : State) : TripleLinks :=
  if x .S < ε then ⟨0, 0, 0, 0, 0⟩ else closedTriples k x

theorem cutoffTriples_def (ε k : ℝ) (x : State) :
    cutoffTriples ε k x = if x .S < ε then ⟨0, 0, 0, 0, 0⟩ else closedTriples k x :=
  rfl

/-- Below the threshold `x .S < ε`, `cutoffTriples` vanishes identically. -/
theorem cutoffTriples_of_lt {ε k : ℝ} {x : State} (hx : x .S < ε) :
    cutoffTriples ε k x = ⟨0, 0, 0, 0, 0⟩ := by
  simp [cutoffTriples_def, hx]

/-- At or above the threshold `ε ≤ x .S`, `cutoffTriples` agrees with `closedTriples`. -/
theorem cutoffTriples_of_le {ε k : ℝ} {x : State} (hx : ε ≤ x .S) :
    cutoffTriples ε k x = closedTriples k x := by
  simp [cutoffTriples_def, not_lt.mpr hx]

/-- Unclosed 14-ODE vector field driven by parameters `P` and triple-link bundle `T`. -/
noncomputable def unclosedVectorField (P : Params) (T : TripleLinks) (x : State) : State :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => -P.β * x .SI
    | .I => P.β * x .SI - P.γ * x .I
    | .R => P.γ * x .I
    | .SS => -P.β * T.tSSI
    | .SI => P.β * T.tSSI - P.β * (x .SI + T.tISI) - P.γ * x .SI - P.p * x .SI
    | .SR => -P.β * T.tISR + P.γ * x .SI + P.r * x .dSR
    | .II => P.β * (x .SI + T.tISI) - 2 * P.γ * x .II
    | .IR => 2 * P.γ * x .II - P.γ * x .IR + P.β * T.tISR
    | .RR => P.γ * x .IR + P.r * x .dRR
    | .dSI => P.p * x .SI - P.γ * x .dSI - P.β * T.tIdSI
    | .dSR => P.γ * x .dSI - P.r * x .dSR - P.β * T.tIdSR
    | .dII => P.β * T.tIdSI - 2 * P.γ * x .dII
    | .dIR => 2 * P.γ * x .dII + P.β * T.tIdSR - P.γ * x .dIR
    | .dRR => P.γ * x .dIR - P.r * x .dRR

theorem unclosedVectorField_def (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x = WithLp.toLp 2 (fun c ↦ match c with
      | .S => -P.β * x .SI
      | .I => P.β * x .SI - P.γ * x .I
      | .R => P.γ * x .I
      | .SS => -P.β * T.tSSI
      | .SI => P.β * T.tSSI - P.β * (x .SI + T.tISI) - P.γ * x .SI - P.p * x .SI
      | .SR => -P.β * T.tISR + P.γ * x .SI + P.r * x .dSR
      | .II => P.β * (x .SI + T.tISI) - 2 * P.γ * x .II
      | .IR => 2 * P.γ * x .II - P.γ * x .IR + P.β * T.tISR
      | .RR => P.γ * x .IR + P.r * x .dRR
      | .dSI => P.p * x .SI - P.γ * x .dSI - P.β * T.tIdSI
      | .dSR => P.γ * x .dSI - P.r * x .dSR - P.β * T.tIdSR
      | .dII => P.β * T.tIdSI - 2 * P.γ * x .dII
      | .dIR => 2 * P.γ * x .dII + P.β * T.tIdSR - P.γ * x .dIR
      | .dRR => P.γ * x .dIR - P.r * x .dRR) :=
  rfl

@[simp, grind =]
theorem unclosedVectorField_S (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .S = -P.β * x .SI := rfl

@[simp, grind =]
theorem unclosedVectorField_I (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .I = P.β * x .SI - P.γ * x .I := rfl

@[simp, grind =]
theorem unclosedVectorField_R (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .R = P.γ * x .I := rfl

@[simp, grind =]
theorem unclosedVectorField_SS (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .SS = -P.β * T.tSSI := rfl

@[simp, grind =]
theorem unclosedVectorField_SI (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .SI =
      P.β * T.tSSI - P.β * (x .SI + T.tISI) - P.γ * x .SI - P.p * x .SI := rfl

@[simp, grind =]
theorem unclosedVectorField_SR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .SR = -P.β * T.tISR + P.γ * x .SI + P.r * x .dSR := rfl

@[simp, grind =]
theorem unclosedVectorField_II (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .II = P.β * (x .SI + T.tISI) - 2 * P.γ * x .II := rfl

@[simp, grind =]
theorem unclosedVectorField_IR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .IR = 2 * P.γ * x .II - P.γ * x .IR + P.β * T.tISR := rfl

@[simp, grind =]
theorem unclosedVectorField_RR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .RR = P.γ * x .IR + P.r * x .dRR := rfl

@[simp, grind =]
theorem unclosedVectorField_dSI (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .dSI = P.p * x .SI - P.γ * x .dSI - P.β * T.tIdSI := rfl

@[simp, grind =]
theorem unclosedVectorField_dSR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .dSR = P.γ * x .dSI - P.r * x .dSR - P.β * T.tIdSR := rfl

@[simp, grind =]
theorem unclosedVectorField_dII (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .dII = P.β * T.tIdSI - 2 * P.γ * x .dII := rfl

@[simp, grind =]
theorem unclosedVectorField_dIR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .dIR = 2 * P.γ * x .dII + P.β * T.tIdSR - P.γ * x .dIR := rfl

@[simp, grind =]
theorem unclosedVectorField_dRR (P : Params) (T : TripleLinks) (x : State) :
    unclosedVectorField P T x .dRR = P.γ * x .dIR - P.r * x .dRR := rfl

/-- Moment-closed 14-ODE vector field of the adaptive network SIR model. -/
noncomputable def vectorField (P : Params) (x : State) : State :=
  unclosedVectorField P (closedTriples P.avgDeg x) x

theorem vectorField_def (P : Params) (x : State) :
    vectorField P x = unclosedVectorField P (closedTriples P.avgDeg x) x :=
  rfl

@[simp, grind =]
theorem vectorField_S (P : Params) (x : State) :
    vectorField P x .S = -P.β * x .SI := rfl

@[simp, grind =]
theorem vectorField_I (P : Params) (x : State) :
    vectorField P x .I = P.β * x .SI - P.γ * x .I := rfl

@[simp, grind =]
theorem vectorField_R (P : Params) (x : State) :
    vectorField P x .R = P.γ * x .I := rfl

@[simp, grind =]
theorem vectorField_SS (P : Params) (x : State) :
    vectorField P x .SS = -P.β * momentClosure P.avgDeg (x .SS) (x .SI) (x .S) := rfl

@[simp, grind =]
theorem vectorField_SI (P : Params) (x : State) :
    vectorField P x .SI =
      P.β * momentClosure P.avgDeg (x .SS) (x .SI) (x .S) -
        P.β * (x .SI + momentClosure P.avgDeg (x .SI) (x .SI) (x .S)) -
        P.γ * x .SI - P.p * x .SI :=
  rfl

@[simp, grind =]
theorem vectorField_SR (P : Params) (x : State) :
    vectorField P x .SR =
      -P.β * momentClosure P.avgDeg (x .SI) (x .SR) (x .S) + P.γ * x .SI + P.r * x .dSR :=
  rfl

@[simp, grind =]
theorem vectorField_II (P : Params) (x : State) :
    vectorField P x .II =
      P.β * (x .SI + momentClosure P.avgDeg (x .SI) (x .SI) (x .S)) - 2 * P.γ * x .II :=
  rfl

@[simp, grind =]
theorem vectorField_IR (P : Params) (x : State) :
    vectorField P x .IR =
      2 * P.γ * x .II - P.γ * x .IR + P.β * momentClosure P.avgDeg (x .SI) (x .SR) (x .S) :=
  rfl

@[simp, grind =]
theorem vectorField_RR (P : Params) (x : State) :
    vectorField P x .RR = P.γ * x .IR + P.r * x .dRR := rfl

@[simp, grind =]
theorem vectorField_dSI (P : Params) (x : State) :
    vectorField P x .dSI =
      P.p * x .SI - P.γ * x .dSI - P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S) :=
  rfl

@[simp, grind =]
theorem vectorField_dSR (P : Params) (x : State) :
    vectorField P x .dSR =
      P.γ * x .dSI - P.r * x .dSR - P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S) :=
  rfl

@[simp, grind =]
theorem vectorField_dII (P : Params) (x : State) :
    vectorField P x .dII =
      P.β * momentClosure P.avgDeg (x .SI) (x .dSI) (x .S) - 2 * P.γ * x .dII :=
  rfl

@[simp, grind =]
theorem vectorField_dIR (P : Params) (x : State) :
    vectorField P x .dIR =
      2 * P.γ * x .dII + P.β * momentClosure P.avgDeg (x .SI) (x .dSR) (x .S) - P.γ * x .dIR :=
  rfl

@[simp, grind =]
theorem vectorField_dRR (P : Params) (x : State) :
    vectorField P x .dRR = P.γ * x .dIR - P.r * x .dRR := rfl

/-- Expanded moment-closure identity for the `[SI]`-component of `vectorField`. -/
theorem vectorField_SI_momentClosure_form (P : Params) (x : State) :
    vectorField P x .SI =
      P.β * (((P.avgDeg - 1) / P.avgDeg) * ((x .SS * x .SI - x .SI ^ 2) / x .S) - x .SI) -
        (P.γ + P.p) * x .SI := by
  simp only [vectorField_SI, momentClosure_def]
  rw [sub_div, sq]
  ring

/-- Regularized 14-ODE vector field setting moment closures to `0` when `x .S < ε`. -/
noncomputable def cutoffVectorField (ε : ℝ) (P : Params) (x : State) : State :=
  unclosedVectorField P (cutoffTriples ε P.avgDeg x) x

theorem cutoffVectorField_def (ε : ℝ) (P : Params) (x : State) :
    cutoffVectorField ε P x = unclosedVectorField P (cutoffTriples ε P.avgDeg x) x :=
  rfl

/-- Below the threshold `x .S < ε`, `cutoffVectorField` uses zero triple links. -/
theorem cutoffVectorField_of_lt {ε : ℝ} {P : Params} {x : State} (hx : x .S < ε) :
    cutoffVectorField ε P x = unclosedVectorField P ⟨0, 0, 0, 0, 0⟩ x := by
  rw [cutoffVectorField_def, cutoffTriples_of_lt hx]

/-- When `ε ≤ x .S`, `cutoffVectorField` coincides with `vectorField`. -/
theorem cutoffVectorField_eq_vectorField_of_le {ε : ℝ} {P : Params} {x : State}
    (hx : ε ≤ x .S) :
    cutoffVectorField ε P x = vectorField P x := by
  rw [cutoffVectorField_def, vectorField_def, cutoffTriples_of_le hx]

/-! ### Initial conditions -/

/-- Simulation initial condition (`S = 90`, `I = 10`, `SS = 485`, `SI = 110`, `II = 5`, all
other compartments `0`). -/
noncomputable def simInitState : State :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => 90
    | .I => 10
    | .R => 0
    | .SS => 485
    | .SI => 110
    | .SR => 0
    | .II => 5
    | .IR => 0
    | .RR => 0
    | .dSI => 0
    | .dSR => 0
    | .dII => 0
    | .dIR => 0
    | .dRR => 0

theorem simInitState_def :
    simInitState = WithLp.toLp 2 (fun c ↦ match c with
      | .S => 90
      | .I => 10
      | .R => 0
      | .SS => 485
      | .SI => 110
      | .SR => 0
      | .II => 5
      | .IR => 0
      | .RR => 0
      | .dSI => 0
      | .dSR => 0
      | .dII => 0
      | .dIR => 0
      | .dRR => 0) :=
  rfl

@[simp, grind =] theorem simInitState_S : simInitState .S = 90 := rfl
@[simp, grind =] theorem simInitState_I : simInitState .I = 10 := rfl
@[simp, grind =] theorem simInitState_R : simInitState .R = 0 := rfl
@[simp, grind =] theorem simInitState_SS : simInitState .SS = 485 := rfl
@[simp, grind =] theorem simInitState_SI : simInitState .SI = 110 := rfl
@[simp, grind =] theorem simInitState_SR : simInitState .SR = 0 := rfl
@[simp, grind =] theorem simInitState_II : simInitState .II = 5 := rfl
@[simp, grind =] theorem simInitState_IR : simInitState .IR = 0 := rfl
@[simp, grind =] theorem simInitState_RR : simInitState .RR = 0 := rfl
@[simp, grind =] theorem simInitState_dSI : simInitState .dSI = 0 := rfl
@[simp, grind =] theorem simInitState_dSR : simInitState .dSR = 0 := rfl
@[simp, grind =] theorem simInitState_dII : simInitState .dII = 0 := rfl
@[simp, grind =] theorem simInitState_dIR : simInitState .dIR = 0 := rfl
@[simp, grind =] theorem simInitState_dRR : simInitState .dRR = 0 := rfl

/-- The simulation initial condition has `100` total nodes. -/
theorem totalNodes_simInitState : totalNodes simInitState = 100 := by
  rw [totalNodes_def]
  simp only [simInitState_S, simInitState_I, simInitState_R]
  norm_num

/-- The simulation initial condition has `600` total active edges. -/
theorem totalActiveEdges_simInitState : totalActiveEdges simInitState = 600 := by
  rw [totalActiveEdges_def]
  simp only [simInitState_SS, simInitState_SI, simInitState_SR,
    simInitState_II, simInitState_IR, simInitState_RR]
  norm_num

/-- The simulation initial condition has `0` deactivated edges. -/
theorem totalDeactivatedEdges_simInitState : totalDeactivatedEdges simInitState = 0 := by
  rw [totalDeactivatedEdges_def]
  simp only [simInitState_dSI, simInitState_dSR, simInitState_dII,
    simInitState_dIR, simInitState_dRR]
  norm_num

/-- The simulation initial condition has `600` total edges. -/
theorem totalEdges_simInitState : totalEdges simInitState = 600 := by
  rw [totalEdges_def, totalActiveEdges_simInitState, totalDeactivatedEdges_simInitState]
  norm_num

/-- The simulation initial condition lies in `posS`. -/
theorem simInitState_mem_posS : simInitState ∈ posS := by
  rw [mem_posS_iff, simInitState_S]
  norm_num

/-- Analytic family of initial states with `N` total nodes, average degree `k`, and `I₀`
initially infected nodes (`S = N - I₀`, `I = I₀`, `SS = k * N / 2 - k * I₀`, `SI = k * I₀`,
all other compartments `0`). -/
noncomputable def initState (N k I₀ : ℝ) : State :=
  WithLp.toLp 2 fun c ↦ match c with
    | .S => N - I₀
    | .I => I₀
    | .R => 0
    | .SS => k * N / 2 - k * I₀
    | .SI => k * I₀
    | .SR => 0
    | .II => 0
    | .IR => 0
    | .RR => 0
    | .dSI => 0
    | .dSR => 0
    | .dII => 0
    | .dIR => 0
    | .dRR => 0

theorem initState_def (N k I₀ : ℝ) :
    initState N k I₀ = WithLp.toLp 2 (fun c ↦ match c with
      | .S => N - I₀
      | .I => I₀
      | .R => 0
      | .SS => k * N / 2 - k * I₀
      | .SI => k * I₀
      | .SR => 0
      | .II => 0
      | .IR => 0
      | .RR => 0
      | .dSI => 0
      | .dSR => 0
      | .dII => 0
      | .dIR => 0
      | .dRR => 0) :=
  rfl

@[simp, grind =] theorem initState_S (N k I₀ : ℝ) : initState N k I₀ .S = N - I₀ := rfl
@[simp, grind =] theorem initState_I (N k I₀ : ℝ) : initState N k I₀ .I = I₀ := rfl
@[simp, grind =] theorem initState_R (N k I₀ : ℝ) : initState N k I₀ .R = 0 := rfl

@[simp, grind =]
theorem initState_SS (N k I₀ : ℝ) : initState N k I₀ .SS = k * N / 2 - k * I₀ := rfl

@[simp, grind =] theorem initState_SI (N k I₀ : ℝ) : initState N k I₀ .SI = k * I₀ := rfl
@[simp, grind =] theorem initState_SR (N k I₀ : ℝ) : initState N k I₀ .SR = 0 := rfl
@[simp, grind =] theorem initState_II (N k I₀ : ℝ) : initState N k I₀ .II = 0 := rfl
@[simp, grind =] theorem initState_IR (N k I₀ : ℝ) : initState N k I₀ .IR = 0 := rfl
@[simp, grind =] theorem initState_RR (N k I₀ : ℝ) : initState N k I₀ .RR = 0 := rfl
@[simp, grind =] theorem initState_dSI (N k I₀ : ℝ) : initState N k I₀ .dSI = 0 := rfl
@[simp, grind =] theorem initState_dSR (N k I₀ : ℝ) : initState N k I₀ .dSR = 0 := rfl
@[simp, grind =] theorem initState_dII (N k I₀ : ℝ) : initState N k I₀ .dII = 0 := rfl
@[simp, grind =] theorem initState_dIR (N k I₀ : ℝ) : initState N k I₀ .dIR = 0 := rfl
@[simp, grind =] theorem initState_dRR (N k I₀ : ℝ) : initState N k I₀ .dRR = 0 := rfl

/-- The initial state `initState N k I₀` has total node count `N`. -/
theorem totalNodes_initState (N k I₀ : ℝ) : totalNodes (initState N k I₀) = N := by
  rw [totalNodes_def]
  simp only [initState_S, initState_I, initState_R]
  ring

/-- The initial state `initState N k I₀` has total active edge count `k * N / 2`. -/
theorem totalActiveEdges_initState (N k I₀ : ℝ) :
    totalActiveEdges (initState N k I₀) = k * N / 2 := by
  rw [totalActiveEdges_def]
  simp only [initState_SS, initState_SI, initState_SR, initState_II, initState_IR, initState_RR]
  ring

/-- The initial state `initState N k I₀` has `0` deactivated edges. -/
theorem totalDeactivatedEdges_initState (N k I₀ : ℝ) :
    totalDeactivatedEdges (initState N k I₀) = 0 := by
  rw [totalDeactivatedEdges_def]
  simp only [initState_dSI, initState_dSR, initState_dII, initState_dIR, initState_dRR]
  ring

/-- The initial state `initState N k I₀` has total edge count `k * N / 2`. -/
theorem totalEdges_initState (N k I₀ : ℝ) : totalEdges (initState N k I₀) = k * N / 2 := by
  rw [totalEdges_def, totalActiveEdges_initState, totalDeactivatedEdges_initState, add_zero]

/-- `initState N k I₀` lies in `posS` if and only if `I₀ < N`. -/
theorem initState_mem_posS_iff (N k I₀ : ℝ) : initState N k I₀ ∈ posS ↔ I₀ < N := by
  rw [mem_posS_iff, initState_S, sub_pos]

/-! ### Epidemic threshold quantities -/

/-- Basic reproduction number `R₀ = β * \langle k \rangle / γ`. -/
noncomputable def basicReproNumber (P : Params) : ℝ :=
  P.β * P.avgDeg / P.γ

theorem basicReproNumber_def (P : Params) :
    basicReproNumber P = P.β * P.avgDeg / P.γ :=
  rfl

/-- Critical infection rate `β* = γ / \langle k \rangle` corresponding to `R₀ = 1`. -/
noncomputable def criticalBeta (P : Params) : ℝ :=
  P.γ / P.avgDeg

theorem criticalBeta_def (P : Params) :
    criticalBeta P = P.γ / P.avgDeg :=
  rfl

/-- First critical deactivation rate `p₁* = β * (\langle k \rangle / 2 - 3 / 2) - γ`
for the concavity sign change of `S` at `t = 0`. -/
noncomputable def critDeactRate1 (P : Params) : ℝ :=
  P.β * (P.avgDeg / 2 - 3 / 2) - P.γ

theorem critDeactRate1_def (P : Params) :
    critDeactRate1 P = P.β * (P.avgDeg / 2 - 3 / 2) - P.γ :=
  rfl

/-- Second critical deactivation rate `p₂* = p₁* - γ + γ² / (β * \langle k \rangle)`
for the concavity sign change of `I` at `t = 0`. -/
noncomputable def critDeactRate2 (P : Params) : ℝ :=
  critDeactRate1 P - P.γ + P.γ ^ 2 / (P.β * P.avgDeg)

theorem critDeactRate2_def (P : Params) :
    critDeactRate2 P = critDeactRate1 P - P.γ + P.γ ^ 2 / (P.β * P.avgDeg) :=
  rfl

end Papers.arxiv_2107_10940
