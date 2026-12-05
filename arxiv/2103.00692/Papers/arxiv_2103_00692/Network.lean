module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Ranjan Jha, Anamika Dubey,
   "Network-Level Optimization for Unbalanced Power Distribution System: Approximation and
   Relaxation", arXiv:2103.00692v1, https://arxiv.org/abs/2103.00692v1. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.OutForest
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Radial Three-Phase Distribution Networks and Variable Space

Formalizes the radial three-phase distribution feeder topology, balanced 120-degree phase geometry,
branch structure, and reduced Euclidean coordinate space `DistOPFVec` from Section II of Rahul
Ranjan Jha and Anamika Dubey, *Network-Level Optimization for Unbalanced Power Distribution System:
Approximation and Relaxation* (`arXiv:2103.00692v1`, 2021-02-28).

## Main declarations

- `Papers.arxiv_2103_00692.nominalPhaseAngle`,
  `Papers.arxiv_2103_00692.phaseShiftFactor`,
  `Papers.arxiv_2103_00692.RadialDistNetwork`,
  `Papers.arxiv_2103_00692.Branch`,
  `Papers.arxiv_2103_00692.outBranches`,
  `Papers.arxiv_2103_00692.substationBranches`,
  `Papers.arxiv_2103_00692.card_branch_eq_card_sub_one`.
- `Papers.arxiv_2103_00692.DistOPFIdx`,
  `Papers.arxiv_2103_00692.DistOPFIdx.isBranchFlowIdx`,
  `Papers.arxiv_2103_00692.DistOPFIdx.card_branchFlowIdx_threePhase`,
  `Papers.arxiv_2103_00692.DistOPFVec`,
  `Papers.arxiv_2103_00692.qDGProj`, `Papers.arxiv_2103_00692.vProj`,
  `Papers.arxiv_2103_00692.PProj`, `Papers.arxiv_2103_00692.QProj`,
  `Papers.arxiv_2103_00692.lDiagProj`, `Papers.arxiv_2103_00692.lCrossProj`,
  `Papers.arxiv_2103_00692.flowReCLM`, `Papers.arxiv_2103_00692.flowImCLM`,
  `Papers.arxiv_2103_00692.branchPowerFlow`.

## Source correspondence

Anchored to `main.tex`:
- Nomenclature and Section II-A (lines 86–153): `RadialDistNetwork`, `Branch`, `outBranches`,
  `substationBranches`, `card_branch_eq_card_sub_one`.
- Section II-B (lines 188–240): `nominalPhaseAngle`, `phaseShiftFactor`, `DistOPFIdx`,
  `DistOPFVec`, `DistOPFIdx.card_branchFlowIdx_threePhase`, `flowReCLM`, `flowImCLM`,
  `branchPowerFlow`.

## Formalization notes

None in this module; see `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2103_00692

/-! ### 1. Phase Geometry and Radial Three-Phase Distribution Networks -/

section NetworkTopology

/-- Balanced three-phase nominal voltage angles in radians: `a ↦ 0`, `b ↦ -2π/3`, `c ↦ 2π/3`. -/
noncomputable def nominalPhaseAngle : Fin 3 → ℝ
  | 0 => 0
  | 1 => -(2 * Real.pi / 3)
  | 2 => 2 * Real.pi / 3

lemma nominalPhaseAngle_def :
    nominalPhaseAngle =
      fun p : Fin 3 ↦ match p with | 0 => 0 | 1 => -(2 * Real.pi / 3) | 2 => 2 * Real.pi / 3 :=
  rfl

@[simp, grind =] lemma nominalPhaseAngle_zero : nominalPhaseAngle 0 = 0 := rfl
@[simp, grind =] lemma nominalPhaseAngle_one : nominalPhaseAngle 1 = -(2 * Real.pi / 3) := rfl
@[simp, grind =] lemma nominalPhaseAngle_two : nominalPhaseAngle 2 = 2 * Real.pi / 3 := rfl

/-- Complex phase-shift ratio `exp (I * (θ_p - θ_q))` expressing off-diagonal branch power flow
`S_{ij}^{pq}` linearly in terms of `S_{ij}^{qq}` under 120-degree phase separation. -/
noncomputable def phaseShiftFactor (p q : Fin 3) : ℂ :=
  Complex.exp (((nominalPhaseAngle p - nominalPhaseAngle q : ℝ) : ℂ) * Complex.I)

lemma phaseShiftFactor_def (p q : Fin 3) :
    phaseShiftFactor p q =
      Complex.exp (((nominalPhaseAngle p - nominalPhaseAngle q : ℝ) : ℂ) * Complex.I) := rfl

@[simp, grind =] lemma phaseShiftFactor_self (p : Fin 3) : phaseShiftFactor p p = 1 := by
  simp [phaseShiftFactor_def]

/-- A radial three-phase unbalanced distribution feeder `G = (N, E)` rooted at `substation`,
equipped with active bus phases `Φ_i ⊆ {a, b, c}`, complex branch impedance matrices `z_{ij}`,
precomputed constant-impedance current angle differences `δ_{ij}^{pq}`, CVR load parameters,
smart-inverter DG capability ratings, and voltage/thermal bounds. -/
structure RadialDistNetwork (V : Type*) where
  /-- Directed parent-to-child feeder graph `G = (N, E)`. -/
  graph : Digraph V
  /-- Out-forest condition (acyclic, at most one parent per bus). -/
  isOutForest : graph.IsOutForest
  /-- Designated substation root bus `s ∈ N`. -/
  substation : V
  /-- Every bus is reachable by a directed path from the substation root. -/
  reachable_from_substation : ∀ j : V, Relation.ReflTransGen graph.Adj substation j
  /-- Active phases `Φ_i ⊆ {0, 1, 2}` (`{a, b, c}`) present at bus `i`. -/
  phases : V → Finset (Fin 3)
  /-- Single- and two-phase laterals only carry phases present at their parent bus. -/
  phases_mono : ∀ ⦃i j : V⦄, graph.Adj i j → phases j ⊆ phases i
  /-- Complex three-phase line impedance matrix `z_{ij}` for branch `(i, j)`. -/
  impedance : V → V → Matrix (Fin 3) (Fin 3) ℂ
  /-- Constant-impedance current phase angle differences `δ_{ij}^{pq}` (in radians). -/
  currentAngleDiff : V → V → Fin 3 → Fin 3 → ℝ
  /-- Nominal active power demand `p_{i,0}^p` at bus `i`, phase `p`. -/
  pLoadNominal : V → Fin 3 → ℝ
  /-- Nominal reactive power demand `q_{i,0}^p` at bus `i`, phase `p`. -/
  qLoadNominal : V → Fin 3 → ℝ
  /-- Active-power Conservation Voltage Reduction (CVR) factor `CVR_p`. -/
  cvrP : ℝ
  /-- Reactive-power CVR factor `CVR_q`. -/
  cvrQ : ℝ
  /-- Active power injection `p_{DG,i}^p` from DG at bus `i`, phase `p`. -/
  pDG : V → Fin 3 → ℝ
  /-- Apparent-power rating `s_{DG,i}^{rated, p}` (`0` at buses/phases without controllable DG). -/
  sDGRated : V → Fin 3 → ℝ
  /-- Active DG power does not exceed apparent rating: `|p_{DG,i}^p| ≤ s_{DG,i}^{rated, p}`. -/
  abs_pDG_le_sDGRated : ∀ i p, |pDG i p| ≤ sDGRated i p
  /-- Minimum allowed voltage magnitude `V_min` (e.g. `0.95` pu). -/
  vMin : ℝ
  /-- Maximum allowed voltage magnitude `V_max` (e.g. `1.05` pu). -/
  vMax : ℝ
  vMin_pos : 0 < vMin
  vMin_le_vMax : vMin ≤ vMax
  /-- Thermal branch current magnitude rating `I_{ij}^{rated}`. -/
  iRated : V → V → ℝ
  iRated_nonneg : ∀ i j, 0 ≤ iRated i j

/-- Directed branch (edge) `e = (i, j)` of `net`, with `net.graph.Adj i j`. -/
abbrev Branch {V : Type*} (net : RadialDistNetwork V) := {e : V × V // net.graph.Adj e.1 e.2}

namespace Branch

variable {V : Type*} {net : RadialDistNetwork V}

/-- Parent (sending) bus `i` of branch `(i, j)`. -/
def parent (e : Branch net) : V := e.1.1

/-- Child (receiving) bus `j` of branch `(i, j)`. -/
def child (e : Branch net) : V := e.1.2

@[simp, grind =] lemma parent_def (e : Branch net) : e.parent = e.1.1 := rfl
@[simp, grind =] lemma child_def (e : Branch net) : e.child = e.1.2 := rfl

lemma adj (e : Branch net) : net.graph.Adj e.parent e.child := e.2

/-- Finiteness of `Branch net` on a finite bus type. -/
noncomputable instance instFintype [Finite V] : Fintype (Branch net) := by
  classical exact Fintype.ofFinite _

end Branch

/-- The substation root has no incoming branches in `net.graph`. -/
theorem RadialDistNetwork.isSource_substation {V : Type*} (net : RadialDistNetwork V) :
    net.graph.IsSource net.substation := by
  intro u hu
  have hreach := net.reachable_from_substation u
  exact net.isOutForest.isAcyclic net.substation (Relation.TransGen.tail' hreach hu)

/-- Every non-substation bus has a unique parent bus in `net.graph`. -/
theorem RadialDistNetwork.existsUnique_parent {V : Type*} (net : RadialDistNetwork V)
    {j : V} (hj : j ≠ net.substation) : ∃! i : V, net.graph.Adj i j := by
  have hreach := net.reachable_from_substation j
  rcases Relation.ReflTransGen.cases_tail hreach with rfl | ⟨i, _, hij⟩
  · exact absurd rfl hj
  · exact ⟨i, hij, fun i' hi' ↦ net.isOutForest.eq_of_adj_right hi' hij⟩

/-- Finite set of outgoing branches `e : Branch net` leaving bus `j` (`e.parent = j`). -/
noncomputable def outBranches {V : Type*} [Finite V] (net : RadialDistNetwork V) (j : V) :
    Finset (Branch net) := by
  classical
  exact Finset.univ.filter fun e : Branch net ↦ e.parent = j

@[simp, grind =] lemma mem_outBranches_iff {V : Type*} [Finite V]
    {net : RadialDistNetwork V} {j : V} {e : Branch net} :
    e ∈ outBranches net j ↔ e.parent = j := by
  simp only [outBranches, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Outgoing branches from the substation root (`s → j`). -/
noncomputable def substationBranches {V : Type*} [Finite V] (net : RadialDistNetwork V) :
    Finset (Branch net) :=
  outBranches net net.substation

lemma substationBranches_def {V : Type*} [Finite V] (net : RadialDistNetwork V) :
    substationBranches net = outBranches net net.substation := rfl

/-- Injectivity of `Branch.child` on a radial out-forest: distinct branches have distinct child
buses. -/
theorem Branch.child_injective {V : Type*} {net : RadialDistNetwork V} :
    Function.Injective (Branch.child (net := net)) := by
  intro e₁ e₂ hchild
  have hpar : e₁.parent = e₂.parent :=
    net.isOutForest.eq_of_adj_right e₁.adj (hchild ▸ e₂.adj)
  exact Subtype.ext (Prod.ext hpar hchild)

/-- On a finite radial network, `Branch.child` identifies `Branch net` with `{j | j ≠ substation}`,
giving `Fintype.card (Branch net) = Fintype.card V - 1` whenever `V` is nonempty. -/
theorem card_branch_eq_card_sub_one {V : Type*} [Fintype V] (net : RadialDistNetwork V) :
    Fintype.card (Branch net) = Fintype.card V - 1 := by
  classical
  let NonSubV := {j : V // j ≠ net.substation}
  let equiv : Branch net ≃ NonSubV :=
    { toFun := fun e ↦ ⟨e.child, fun hsub ↦ net.isSource_substation e.parent (hsub ▸ e.adj)⟩
      invFun := fun j ↦
        ⟨((net.existsUnique_parent j.2).choose, j.1),
          (net.existsUnique_parent j.2).choose_spec.1⟩
      left_inv := fun e ↦ by
        have hne : e.child ≠ net.substation :=
          fun h ↦ net.isSource_substation e.parent (h ▸ e.adj)
        have hpar := (net.existsUnique_parent hne).choose_spec.2 e.parent e.adj
        exact Subtype.ext (Prod.ext hpar.symm rfl)
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hNonSub : Fintype.card NonSubV = Fintype.card V - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne']
    simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [Fintype.card_congr equiv, hNonSub]

end NetworkTopology

/-! ### 2. Reduced Per-Phase Decision Vector `DistOPFVec` and Linear Projections -/

section ReducedCoordinates

/-- Index type for the reduced per-phase OPF decision vector `x_{OPF}` on `net`:
`qDG`, `v`, `P`, `Q`, `lDiag`, and symmetric unordered off-diagonal `lCross` (`p < q`). -/
inductive DistOPFIdx {V : Type*} (net : RadialDistNetwork V) : Type _
  | qDG (i : V) (p : Fin 3) (hp : p ∈ net.phases i)
  | v (i : V) (p : Fin 3) (hp : p ∈ net.phases i)
  | P (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | Q (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | lDiag (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
  | lCross (e : Branch net) (p q : Fin 3) (hpq : p < q)
      (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child)
  deriving DecidableEq

namespace DistOPFIdx

variable {V : Type*} (net : RadialDistNetwork V)

/-- Sum representation of `DistOPFIdx net` used to witness finiteness. -/
abbrev SumRepr :=
  (Σ i : V, {p : Fin 3 // p ∈ net.phases i}) ⊕
  (Σ i : V, {p : Fin 3 // p ∈ net.phases i}) ⊕
  (Σ e : Branch net, {p : Fin 3 // p ∈ net.phases e.child}) ⊕
  (Σ e : Branch net, {p : Fin 3 // p ∈ net.phases e.child}) ⊕
  (Σ e : Branch net, {p : Fin 3 // p ∈ net.phases e.child}) ⊕
  (Σ e : Branch net,
    {pq : Fin 3 × Fin 3 // pq.1 < pq.2 ∧ pq.1 ∈ net.phases e.child ∧ pq.2 ∈ net.phases e.child})

/-- Explicit equivalence between `DistOPFIdx net` and its sigma-sum normal form `SumRepr net`. -/
def toSumEquiv : DistOPFIdx net ≃ SumRepr net where
  toFun
    | .qDG i p hp => Sum.inl ⟨i, ⟨p, hp⟩⟩
    | .v i p hp => Sum.inr (Sum.inl ⟨i, ⟨p, hp⟩⟩)
    | .P e p hp => Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩))
    | .Q e p hp => Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩)))
    | .lDiag e p hp => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩))))
    | .lCross e p q hpq hp hq =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e, ⟨(p, q), hpq, hp, hq⟩⟩))))
  invFun
    | Sum.inl ⟨i, ⟨p, hp⟩⟩ => .qDG i p hp
    | Sum.inr (Sum.inl ⟨i, ⟨p, hp⟩⟩) => .v i p hp
    | Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩)) => .P e p hp
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩))) => .Q e p hp
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨e, ⟨p, hp⟩⟩)))) => .lDiag e p hp
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨e, ⟨(p, q), hpq, hp, hq⟩⟩)))) =>
        .lCross e p q hpq hp hq
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩⟩ |
      ⟨_, ⟨⟨_, _⟩, _, _, _⟩⟩ <;> rfl

/-- Finiteness of `DistOPFIdx net` when `V` is finite. -/
noncomputable instance instFintype [Finite V] : Fintype (DistOPFIdx net) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Fintype.ofEquiv _ (toSumEquiv net).symm

/-- Predicate selecting the `15(n - 1)` reduced per-phase branch power-flow variables
(`v_j^p`, `P_{ij}^{pp}`, `Q_{ij}^{pp}`, `l_{ij}^{pp}`, `l_{ij}^{pq}`) on a network where every
bus carries all three phases. -/
def isBranchFlowIdx : DistOPFIdx net → Prop
  | .qDG _ _ _ => False
  | .v i _ _ => i ≠ net.substation
  | .P _ _ _ => True
  | .Q _ _ _ => True
  | .lDiag _ _ _ => True
  | .lCross _ _ _ _ _ _ => True

/-- On a three-phase radial feeder with `Fintype.card V` buses, the reduced branch-flow variable
count equals `15 * (Fintype.card V - 1)`. -/
theorem card_branchFlowIdx_threePhase [Fintype V] (h3 : ∀ i : V, net.phases i = Finset.univ) :
    let _ : DecidablePred (isBranchFlowIdx net) := Classical.decPred _
    #{idx : DistOPFIdx net | isBranchFlowIdx net idx} = 15 * (Fintype.card V - 1) := by
  classical
  dsimp only
  have hpair_lt : Fintype.card {pq : Fin 3 × Fin 3 // pq.1 < pq.2} = 3 := by decide
  let B := Branch net
  let NonSubV := {i : V // i ≠ net.substation}
  have hNonSub : Fintype.card NonSubV = Fintype.card V - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne']
    simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
  let equiv : {idx : DistOPFIdx net // isBranchFlowIdx net idx} ≃
      (NonSubV × Fin 3) ⊕ (B × Fin 3) ⊕ (B × Fin 3) ⊕ (B × Fin 3) ⊕
        (B × {pq : Fin 3 × Fin 3 // pq.1 < pq.2}) :=
    { toFun := fun ⟨idx, h⟩ ↦ match idx with
        | .qDG _ _ _ => False.elim h
        | .v i p _ => Sum.inl (⟨i, h⟩, p)
        | .P e p _ => Sum.inr (Sum.inl (e, p))
        | .Q e p _ => Sum.inr (Sum.inr (Sum.inl (e, p)))
        | .lDiag e p _ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, p))))
        | .lCross e p q hpq _ _ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, ⟨(p, q), hpq⟩))))
      invFun := fun
        | Sum.inl (⟨i, hi⟩, p) => ⟨.v i p (by simp [h3]), hi⟩
        | Sum.inr (Sum.inl (e, p)) => ⟨.P e p (by simp [h3]), trivial⟩
        | Sum.inr (Sum.inr (Sum.inl (e, p))) => ⟨.Q e p (by simp [h3]), trivial⟩
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl (e, p)))) => ⟨.lDiag e p (by simp [h3]), trivial⟩
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (e, ⟨(p, q), hpq⟩)))) =>
            ⟨.lCross e p q hpq (by simp [h3]) (by simp [h3]), trivial⟩
      left_inv := fun ⟨idx, h⟩ ↦ by cases idx with
        | qDG => exact False.elim h
        | v => rfl
        | P => rfl
        | Q => rfl
        | lDiag => rfl
        | lCross => rfl
      right_inv := fun x ↦ by
        rcases x with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, ⟨⟨_, _⟩, _⟩⟩ <;> rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr equiv]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hpair_lt, hNonSub,
    B, card_branch_eq_card_sub_one net]
  ring

end DistOPFIdx

/-- Canonical Euclidean decision-variable carrier `EuclideanSpace ℝ (DistOPFIdx net)` for the
three-phase distribution OPF problem. -/
abbrev DistOPFVec {V : Type*} (net : RadialDistNetwork V) :=
  EuclideanSpace ℝ (DistOPFIdx net)

section VariableAccessors

variable {V : Type*} {net : RadialDistNetwork V}

/-- Continuous linear coordinate projection for `q_{DG,i}^p`. -/
noncomputable def qDGProj (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    DistOPFVec net →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.qDG i p hp)

/-- Continuous linear coordinate projection for squared bus voltage `v_i^p`. -/
noncomputable def vProj (i : V) (p : Fin 3) (hp : p ∈ net.phases i) :
    DistOPFVec net →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.v i p hp)

/-- Continuous linear coordinate projection for diagonal active power flow `P_{ij}^{pp}`. -/
noncomputable def PProj (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.P e p hp)

/-- Continuous linear coordinate projection for diagonal reactive power flow `Q_{ij}^{pp}`. -/
noncomputable def QProj (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.Q e p hp)

/-- Continuous linear coordinate projection for diagonal squared branch current `l_{ij}^{pp}`. -/
noncomputable def lDiagProj (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.lDiag e p hp)

/-- Symmetric continuous linear projection for `l_{ij}^{pq}`: returns `l_{ij}^{pp}` when `p = q`
and the symmetric off-diagonal coordinate `l_{ij}^{\min(p,q),\max(p,q)}` when `p ≠ q`. -/
noncomputable def lCrossProj (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  if hpq : p < q then
    EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.lCross e p q hpq hp hq)
  else if hqp : q < p then
    EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.lCross e q p hqp hq hp)
  else
    EuclideanSpace.proj (𝕜 := ℝ) (ι := DistOPFIdx net) (.lDiag e p hp)

@[simp, grind =] lemma qDGProj_apply (i : V) (p : Fin 3) (hp : p ∈ net.phases i)
    (x : DistOPFVec net) : qDGProj i p hp x = x (.qDG i p hp) := rfl

@[simp, grind =] lemma vProj_apply (i : V) (p : Fin 3) (hp : p ∈ net.phases i)
    (x : DistOPFVec net) : vProj i p hp x = x (.v i p hp) := rfl

@[simp, grind =] lemma PProj_apply (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) : PProj e p hp x = x (.P e p hp) := rfl

@[simp, grind =] lemma QProj_apply (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) : QProj e p hp x = x (.Q e p hp) := rfl

@[simp, grind =] lemma lDiagProj_apply (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child)
    (x : DistOPFVec net) : lDiagProj e p hp x = x (.lDiag e p hp) := rfl

@[simp, grind =] lemma lCrossProj_self (e : Branch net) (p : Fin 3) (hp : p ∈ net.phases e.child) :
    lCrossProj e p p hp hp = lDiagProj e p hp := by
  ext x
  simp [lCrossProj]

lemma lCrossProj_symm (e : Branch net) (p q : Fin 3)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) :
    lCrossProj e p q hp hq = lCrossProj e q p hq hp := by
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have hnot : ¬ q < p := by omega
    simp [lCrossProj, hpq, hnot]
  · rfl
  · have hnot : ¬ p < q := by omega
    simp [lCrossProj, hqp, hnot]

@[simp, grind =] lemma lCrossProj_apply_lt (e : Branch net) {p q : Fin 3} (hpq : p < q)
    (hp : p ∈ net.phases e.child) (hq : q ∈ net.phases e.child) (x : DistOPFVec net) :
    lCrossProj e p q hp hq x = x (.lCross e p q hpq hp hq) := by
  simp [lCrossProj, hpq]

/-- Real part of `S_{ij}^{pq}` expressed linearly in `P_{ij}^{qq}, Q_{ij}^{qq}` via 120-degree
phase separation (`phaseShiftFactor p q`). -/
noncomputable def flowReCLM (e : Branch net) (p q : Fin 3) (hq : q ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  (phaseShiftFactor p q).re • PProj e q hq - (phaseShiftFactor p q).im • QProj e q hq

@[simp] lemma flowReCLM_apply (e : Branch net) (p q : Fin 3) (hq : q ∈ net.phases e.child)
    (x : DistOPFVec net) :
    flowReCLM e p q hq x =
      (phaseShiftFactor p q).re * PProj e q hq x - (phaseShiftFactor p q).im * QProj e q hq x :=
  rfl

/-- Imaginary part of `S_{ij}^{pq}` expressed linearly in `P_{ij}^{qq}, Q_{ij}^{qq}` via
120-degree phase separation (`phaseShiftFactor p q`). -/
noncomputable def flowImCLM (e : Branch net) (p q : Fin 3) (hq : q ∈ net.phases e.child) :
    DistOPFVec net →L[ℝ] ℝ :=
  (phaseShiftFactor p q).im • PProj e q hq + (phaseShiftFactor p q).re • QProj e q hq

@[simp] lemma flowImCLM_apply (e : Branch net) (p q : Fin 3) (hq : q ∈ net.phases e.child)
    (x : DistOPFVec net) :
    flowImCLM e p q hq x =
      (phaseShiftFactor p q).im * PProj e q hq x + (phaseShiftFactor p q).re * QProj e q hq x :=
  rfl

/-- Complex branch flow `S_{ij}^{pq}` as a complex-valued function of `x : DistOPFVec net`. -/
noncomputable def branchPowerFlow (e : Branch net) (p q : Fin 3)
    (hq : q ∈ net.phases e.child) (x : DistOPFVec net) : ℂ :=
  phaseShiftFactor p q * ⟨PProj e q hq x, QProj e q hq x⟩

lemma branchPowerFlow_def (e : Branch net) (p q : Fin 3)
    (hq : q ∈ net.phases e.child) (x : DistOPFVec net) :
    branchPowerFlow e p q hq x = phaseShiftFactor p q * ⟨PProj e q hq x, QProj e q hq x⟩ := rfl

theorem branchPowerFlow_re_im (e : Branch net) (p q : Fin 3)
    (hq : q ∈ net.phases e.child) (x : DistOPFVec net) :
    (branchPowerFlow e p q hq x).re = flowReCLM e p q hq x ∧
      (branchPowerFlow e p q hq x).im = flowImCLM e p q hq x := by
  simp only [branchPowerFlow, flowReCLM, flowImCLM, Complex.mul_re, Complex.mul_im,
    sub_apply, add_apply, smul_apply, smul_eq_mul, true_and]
  ring

end VariableAccessors

end ReducedCoordinates

end Papers.arxiv_2103_00692
