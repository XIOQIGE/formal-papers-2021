module

/- Source paper attribution (adapted work):
Title: Online Distributed Optimization in Radial Power Distribution Systems:
  Closed-Form Expressions
Authors: Rabayet Sadnan, Tom Asaki, Anamika Dubey
Source: arXiv:2109.01208 (v1), https://arxiv.org/abs/2109.01208
Copyright: Copyright (c) 2021 Rabayet Sadnan, Tom Asaki, Anamika Dubey
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Optimization.BranchFlow.Basic

/-!
# Radial Distribution Network Model, DER Inverter Limits, and ENDiCO Problem P1

Formalization of the system modeling and distributed real-time optimal power flow (OPF) problem
formulation from Rabayet Sadnan, Tom Asaki, and Anamika Dubey, *Online Distributed Optimization in
Radial Power Distribution Systems: Closed-Form Expressions* (`arXiv:2109.01208v1`, Section II,
with Section III-A/III-B local constant aggregations and Section IV-A benchmark parameters):

1. **Radial unique-parent branch-flow model**: `IsUniqueParentEdge`, `isUniqueParentEdge_radial`,
   `nodalNetBranchFlow_of_isUniqueParentEdge`, `nodalNetBranchFlow_eq_neg_inj_iff`,
   `IsRadialDistFlow`, `isRadialDistFlow_iff_branchFlow`, and
   `IsRadialDistFlow.isSOCPDistFlowFeasible`.
2. **Smart-inverter DER capability sets**: `vvcReactiveLimit`, `vvcReactiveLimit_six_fifths_mul`,
   `IsVVCInverterFeasible`, `isVVCInverterFeasible_iff_sq`,
   `isVVCInverterFeasible_iff_mem_secondOrderCone`, `IsVWCInverterFeasible`, and
   `IsVWCInverterFeasible.isVVCInverterFeasible`.
3. **Local ENDiCO five-variable OPF subproblem P1**: `stdVoltageMin`, `stdVoltageMax`,
   `IsP1VVCFeasible`, `IsP1VWCFeasible`, two-bus `Optimization.IsSOCPDistFlowFeasible` bridges,
   `vvcAggActive`, `vwcAggActive`, `aggReactive`, `isP1VVCFeasible_iff_p2`,
   `isP1VWCFeasible_iff_p3`, `IsP1VVCOptimal`, and `IsP1VWCOptimal`.
4. **Fixed-point iteration (FPI) boundary update and benchmark witnesses**: `fpiUpdate`,
   `fpiUpdate_mem_Icc`, `iterate_fpiUpdate_sub`, `tendsto_iterate_fpiUpdate`,
   `abs_iterate_fpiUpdate_ten_sub`, `p1VVC_benchmark_feasible_witness`, and
   `p1VWC_benchmark_feasible_witness`.

## Main declarations

- `Papers.arxiv_2109_01208.IsUniqueParentEdge`,
  `Papers.arxiv_2109_01208.isUniqueParentEdge_radial`,
  `Papers.arxiv_2109_01208.nodalNetBranchFlow_of_isUniqueParentEdge`,
  `Papers.arxiv_2109_01208.nodalNetBranchFlow_eq_neg_inj_iff`,
  `Papers.arxiv_2109_01208.IsRadialDistFlow`,
  `Papers.arxiv_2109_01208.isRadialDistFlow_iff_branchFlow`,
  `Papers.arxiv_2109_01208.IsRadialDistFlow.isSOCPDistFlowFeasible`.
- `Papers.arxiv_2109_01208.vvcReactiveLimit`,
  `Papers.arxiv_2109_01208.vvcReactiveLimit_six_fifths_mul`,
  `Papers.arxiv_2109_01208.IsVVCInverterFeasible`,
  `Papers.arxiv_2109_01208.isVVCInverterFeasible_iff_sq`,
  `Papers.arxiv_2109_01208.isVVCInverterFeasible_iff_mem_secondOrderCone`,
  `Papers.arxiv_2109_01208.IsVWCInverterFeasible`,
  `Papers.arxiv_2109_01208.IsVWCInverterFeasible.isVVCInverterFeasible`.
- `Papers.arxiv_2109_01208.stdVoltageMin`, `Papers.arxiv_2109_01208.stdVoltageMax`,
  `Papers.arxiv_2109_01208.IsP1VVCFeasible`, `Papers.arxiv_2109_01208.IsP1VWCFeasible`,
  `Papers.arxiv_2109_01208.vvcAggActive`, `Papers.arxiv_2109_01208.vwcAggActive`,
  `Papers.arxiv_2109_01208.aggReactive`, `Papers.arxiv_2109_01208.isP1VVCFeasible_iff_p2`,
  `Papers.arxiv_2109_01208.isP1VWCFeasible_iff_p3`, `Papers.arxiv_2109_01208.IsP1VVCOptimal`,
  `Papers.arxiv_2109_01208.IsP1VWCOptimal`.
- `Papers.arxiv_2109_01208.fpiUpdate`, `Papers.arxiv_2109_01208.fpiUpdate_mem_Icc`,
  `Papers.arxiv_2109_01208.iterate_fpiUpdate_sub`,
  `Papers.arxiv_2109_01208.tendsto_iterate_fpiUpdate`,
  `Papers.arxiv_2109_01208.abs_iterate_fpiUpdate_ten_sub`,
  `Papers.arxiv_2109_01208.p1VVC_benchmark_feasible_witness`,
  `Papers.arxiv_2109_01208.p1VWC_benchmark_feasible_witness`.

## Source correspondence

Anchored to `SGC2021.tex` (`arXiv:2109.01208v1`):
- Section II-A, Equations (1a)--(1d):
  `IsUniqueParentEdge`, `nodalNetBranchFlow_of_isUniqueParentEdge`,
  `nodalNetBranchFlow_eq_neg_inj_iff`, `IsRadialDistFlow`, `isRadialDistFlow_iff_branchFlow`,
  `IsRadialDistFlow.isSOCPDistFlowFeasible`.
- Section II-A, Equations (2)--(3) and Section IV-A ($120\%$
  kVA inverter sizing, line 515): `vvcReactiveLimit`, `vvcReactiveLimit_six_fifths_mul`,
  `IsVVCInverterFeasible`, `isVVCInverterFeasible_iff_sq`,
  `isVVCInverterFeasible_iff_mem_secondOrderCone`, `IsVWCInverterFeasible`.
- Section II-B, Problem P1, Equations (4a)--(4h), IEEE voltage limits ($0.95^2, 1.05^2$ pu, line
  195),
  Equations (6a)--(6b),
  and Section III-A/III-B Problem P2/P3 reductions:
  `stdVoltageMin`, `stdVoltageMax`, `IsP1VVCFeasible`, `IsP1VWCFeasible`, `vvcAggActive`,
  `vwcAggActive`, `aggReactive`, `isP1VVCFeasible_iff_p2`, `isP1VWCFeasible_iff_p3`,
  `IsP1VVCOptimal`, `IsP1VWCOptimal`.
- Section II-B, Equation (5) and Section IV-A ($\alpha \in \{0, 10\}$, line
  515): `fpiUpdate`, `fpiUpdate_zero`, `fpiUpdate_mem_Icc`, `iterate_fpiUpdate_sub`,
  `tendsto_iterate_fpiUpdate`, `abs_iterate_fpiUpdate_ten_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2109_01208

/-! ### 1. Radial Unique-Parent Branch-Flow Equations -/

section RadialBranchFlow

/-- Edge `eParent : E` is the unique incoming parent branch of bus `j : V` from a distinct upstream
bus `fromNode eParent ≠ j` in the directed network `(fromNode, toNode : E → V)`. -/
def IsUniqueParentEdge {V E : Type*} (fromNode toNode : E → V) (eParent : E) (j : V) : Prop :=
  fromNode eParent ≠ j ∧ toNode eParent = j ∧ ∀ e : E, toNode e = j → e = eParent
theorem isUniqueParentEdge_def {V E : Type*} (fromNode toNode : E → V) (eParent : E) (j : V) :
    IsUniqueParentEdge fromNode toNode eParent j =
      (fromNode eParent ≠ j ∧ toNode eParent = j ∧ ∀ e : E, toNode e = j → e = eParent) := rfl
@[simp, grind =] theorem isUniqueParentEdge_iff {V E : Type*} (fromNode toNode : E → V)
    (eParent : E) (j : V) : IsUniqueParentEdge fromNode toNode eParent j ↔
      fromNode eParent ≠ j ∧ toNode eParent = j ∧ ∀ e : E, toNode e = j → e = eParent := .rfl

/-- The upstream sending bus `fromNode eParent` of a unique parent edge of `j` is distinct from `j`.
-/
theorem IsUniqueParentEdge.fromNode_ne {V E : Type*} {fromNode toNode : E → V} {eParent : E}
    {j : V} (h : IsUniqueParentEdge fromNode toNode eParent j) : fromNode eParent ≠ j := h.1

/-- A unique parent edge `eParent` of `j` has receiving bus `toNode eParent = j`. -/
theorem IsUniqueParentEdge.toNode_eq {V E : Type*} {fromNode toNode : E → V} {eParent : E} {j : V}
    (h : IsUniqueParentEdge fromNode toNode eParent j) : toNode eParent = j := h.2.1

/-- Every edge entering `j` coincides with `eParent` under `IsUniqueParentEdge`. -/
theorem IsUniqueParentEdge.eq_of_toNode_eq {V E : Type*} {fromNode toNode : E → V} {eParent e : E}
    {j : V} (h : IsUniqueParentEdge fromNode toNode eParent j) (he : toNode e = j) : e = eParent :=
  h.2.2 e he

/-- At most one branch can satisfy `IsUniqueParentEdge` at a given bus `j`. -/
theorem IsUniqueParentEdge.unique {V E : Type*} {fromNode toNode : E → V} {e₁ e₂ : E} {j : V}
    (h₁ : IsUniqueParentEdge fromNode toNode e₁ j)
    (h₂ : IsUniqueParentEdge fromNode toNode e₂ j) : e₁ = e₂ :=
  h₂.2.2 e₁ h₁.2.1

/-- Every non-slack bus `m.succ` on the canonical `(n + 1)`-bus radial line feeder `0 → 1 → ⋯ → n`
admits `m` as its unique incoming parent branch. -/
theorem isUniqueParentEdge_radial (n : ℕ) (m : Fin n) :
    IsUniqueParentEdge (Optimization.radialFrom n) (Optimization.radialTo n) m m.succ := by
  rw [isUniqueParentEdge_iff, Optimization.radialFrom_apply, Optimization.radialTo_apply]
  exact ⟨Fin.ne_of_lt Fin.castSucc_lt_succ, rfl, fun _ he ↦ Fin.succ_inj.mp he⟩

section FiniteEdges
variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- The unique incoming parent branch `eParent` of bus `j` does not belong to the set of outgoing
child branches `{e : E | fromNode e = j}`. -/
theorem IsUniqueParentEdge.notMem_childEdges {fromNode toNode : E → V} {eParent : E} {j : V}
    (h : IsUniqueParentEdge fromNode toNode eParent j) :
    eParent ∉ Finset.univ.filter (fun e : E ↦ fromNode e = j) := by
  simp [h.1]

/-- At any bus `j` with unique parent branch `eParent`, net incoming branch power equals receiving
parent flow `P eParent - r eParent * l eParent` minus total outgoing child flow
`∑ e : E with fromNode e = j, P e`. -/
theorem nodalNetBranchFlow_of_isUniqueParentEdge {fromNode toNode : E → V} {eParent : E} {j : V}
    (h : IsUniqueParentEdge fromNode toNode eParent j) (r P l : E → ℝ) :
    Optimization.nodalNetBranchFlow fromNode toNode r P l j =
      (P eParent - r eParent * l eParent) - ∑ e : E with fromNode e = j, P e := by
  classical
  rw [Optimization.nodalNetBranchFlow_apply, Finset.sum_sub_distrib]
  congr 1
  · have hite : ∀ e : E, (if j = toNode e then P e - r e * l e else 0) =
        if e = eParent then P e - r e * l e else 0 := fun e ↦ by
      have heq : (j = toNode e) ↔ (e = eParent) :=
        ⟨fun hj ↦ h.2.2 e hj.symm, fun he ↦ he ▸ h.2.1.symm⟩
      simp [heq]
    simp [hite]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp [eq_comm]

/-- Under `IsUniqueParentEdge fromNode toNode eParent j`, nodal net branch-flow conservation
`nodalNetBranchFlow fromNode toNode r P l j = -(pDER - pLoad)` is equivalent to the radial nodal
balance `P eParent - r eParent * l eParent - pLoad + pDER = ∑ e : E with fromNode e = j, P e`. -/
theorem nodalNetBranchFlow_eq_neg_inj_iff {fromNode toNode : E → V} {eParent : E} {j : V}
    (h : IsUniqueParentEdge fromNode toNode eParent j) (r P l : E → ℝ) (pLoad pDER : ℝ) :
    Optimization.nodalNetBranchFlow fromNode toNode r P l j = -(pDER - pLoad) ↔
      P eParent - r eParent * l eParent - pLoad + pDER = ∑ e : E with fromNode e = j, P e := by
  rw [nodalNetBranchFlow_of_isUniqueParentEdge h]
  constructor <;> intro heq <;> linarith

/-- Non-root bus-indexed nonlinear Baran--Wu DistFlow system on a radial network with parent-edge
map `eParent : V → E`, nodal loads `pLoad, qLoad : V → ℝ`, and DER outputs `pDER, qDER : V → ℝ`. -/
def IsRadialDistFlow (fromNode : E → V) (i₀ : V) (eParent : V → E) (r x : E → ℝ)
    (pLoad qLoad pDER qDER : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) : Prop :=
  ∀ j : V, j ≠ i₀ →
    P (eParent j) - r (eParent j) * l (eParent j) - pLoad j + pDER j =
      (∑ e : E with fromNode e = j, P e) ∧
    Q (eParent j) - x (eParent j) * l (eParent j) - qLoad j + qDER j =
      (∑ e : E with fromNode e = j, Q e) ∧
    v j = v (fromNode (eParent j)) -
      2 * (r (eParent j) * P (eParent j) + x (eParent j) * Q (eParent j)) +
      ((r (eParent j)) ^ 2 + (x (eParent j)) ^ 2) * l (eParent j) ∧
    v (fromNode (eParent j)) * l (eParent j) = (P (eParent j)) ^ 2 + (Q (eParent j)) ^ 2
theorem isRadialDistFlow_def (fromNode : E → V) (i₀ : V) (eParent : V → E) (r x : E → ℝ)
    (pLoad qLoad pDER qDER : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsRadialDistFlow fromNode i₀ eParent r x pLoad qLoad pDER qDER P Q v l = ∀ j : V, j ≠ i₀ →
      P (eParent j) - r (eParent j) * l (eParent j) - pLoad j + pDER j =
        (∑ e : E with fromNode e = j, P e) ∧
      Q (eParent j) - x (eParent j) * l (eParent j) - qLoad j + qDER j =
        (∑ e : E with fromNode e = j, Q e) ∧
      v j = v (fromNode (eParent j)) -
        2 * (r (eParent j) * P (eParent j) + x (eParent j) * Q (eParent j)) +
        ((r (eParent j)) ^ 2 + (x (eParent j)) ^ 2) * l (eParent j) ∧
      v (fromNode (eParent j)) * l (eParent j) = (P (eParent j)) ^ 2 + (Q (eParent j)) ^ 2 := rfl
@[simp, grind =] theorem isRadialDistFlow_iff (fromNode : E → V) (i₀ : V) (eParent : V → E)
    (r x : E → ℝ) (pLoad qLoad pDER qDER : V → ℝ) (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) :
    IsRadialDistFlow fromNode i₀ eParent r x pLoad qLoad pDER qDER P Q v l ↔ ∀ j : V, j ≠ i₀ →
      P (eParent j) - r (eParent j) * l (eParent j) - pLoad j + pDER j =
        (∑ e : E with fromNode e = j, P e) ∧
      Q (eParent j) - x (eParent j) * l (eParent j) - qLoad j + qDER j =
        (∑ e : E with fromNode e = j, Q e) ∧
      v j = v (fromNode (eParent j)) -
        2 * (r (eParent j) * P (eParent j) + x (eParent j) * Q (eParent j)) +
        ((r (eParent j)) ^ 2 + (x (eParent j)) ^ 2) * l (eParent j) ∧
      v (fromNode (eParent j)) * l (eParent j) = (P (eParent j)) ^ 2 + (Q (eParent j)) ^ 2 := .rfl

/-- On a directed radial network where every non-root bus `j ≠ i₀` has unique parent branch
`eParent j` and no branch enters the root `i₀`, the non-root `IsRadialDistFlow` equations together
with `v i₀ = v₀`, `∀ i, 0 ≤ v i`, and `∀ e, 0 ≤ l e` are equivalent to nodal active and reactive
`Optimization.nodalNetBranchFlow` conservation, `Optimization.IsDistFlowOhm`, and
`Optimization.IsBranchACExact`. -/
theorem isRadialDistFlow_iff_branchFlow {fromNode toNode : E → V} {i₀ : V} {eParent : V → E}
    (hParent : ∀ j : V, j ≠ i₀ → IsUniqueParentEdge fromNode toNode (eParent j) j)
    (hNoRootIn : ∀ e : E, toNode e ≠ i₀) (r x : E → ℝ) (pLoad qLoad pDER qDER : V → ℝ)
    (P Q : E → ℝ) (v : V → ℝ) (l : E → ℝ) (v₀ : ℝ) :
    (v i₀ = v₀ ∧ (∀ i : V, 0 ≤ v i) ∧ (∀ e : E, 0 ≤ l e) ∧
      IsRadialDistFlow fromNode i₀ eParent r x pLoad qLoad pDER qDER P Q v l) ↔
      v i₀ = v₀ ∧
        (∀ j : V, j ≠ i₀ →
          Optimization.nodalNetBranchFlow fromNode toNode r P l j = -(pDER j - pLoad j)) ∧
        (∀ j : V, j ≠ i₀ →
          Optimization.nodalNetBranchFlow fromNode toNode x Q l j = -(qDER j - qLoad j)) ∧
        Optimization.IsDistFlowOhm fromNode toNode r x P Q v l ∧
        Optimization.IsBranchACExact fromNode P Q v l := by
  rw [isRadialDistFlow_iff, Optimization.isDistFlowOhm_iff, Optimization.isBranchACExact_iff]
  constructor
  · rintro ⟨hv₀, hv, hl, hrad⟩
    refine ⟨hv₀, fun j hj ↦ ?_, fun j hj ↦ ?_, fun e ↦ ?_, hv, fun e ↦ ⟨hl e, ?_⟩⟩
    · exact (nodalNetBranchFlow_eq_neg_inj_iff (hParent j hj) r P l (pLoad j) (pDER j)).mpr
        (hrad j hj).1
    · exact (nodalNetBranchFlow_eq_neg_inj_iff (hParent j hj) x Q l (qLoad j) (qDER j)).mpr
        (hrad j hj).2.1
    · have hj : toNode e ≠ i₀ := hNoRootIn e
      have he : e = eParent (toNode e) := (hParent (toNode e) hj).2.2 e rfl
      have hohm := (hrad (toNode e) hj).2.2.1
      rwa [← he] at hohm
    · have hj : toNode e ≠ i₀ := hNoRootIn e
      have he : e = eParent (toNode e) := (hParent (toNode e) hj).2.2 e rfl
      have hac := (hrad (toNode e) hj).2.2.2.symm
      rwa [← he] at hac
  · rintro ⟨hv₀, hp, hq, hohm, hv, hac⟩
    refine ⟨hv₀, hv, fun e ↦ (hac e).1, fun j hj ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · exact (nodalNetBranchFlow_eq_neg_inj_iff (hParent j hj) r P l (pLoad j) (pDER j)).mp (hp j hj)
    · exact (nodalNetBranchFlow_eq_neg_inj_iff (hParent j hj) x Q l (qLoad j) (qDER j)).mp (hq j hj)
    · have hj_eq : toNode (eParent j) = j := (hParent j hj).2.1
      simpa only [hj_eq] using hohm (eParent j)
    · exact (hac (eParent j)).2.symm

/-- Every solution of `IsRadialDistFlow` with `v i₀ = v₀`, nonnegative nodal voltages and squared
currents, nodal voltage bounds `Optimization.IsVoltageBounded`, and branch thermal bounds
`Optimization.IsBranchThermalBounded` satisfies `Optimization.IsSOCPDistFlowFeasible`. -/
theorem IsRadialDistFlow.isSOCPDistFlowFeasible {fromNode toNode : E → V} {i₀ : V}
    {eParent : V → E}
    (hParent : ∀ j : V, j ≠ i₀ → IsUniqueParentEdge fromNode toNode (eParent j) j)
    (hNoRootIn : ∀ e : E, toNode e ≠ i₀)
    {r x sMax : E → ℝ} {vMin vMax pLoad qLoad pDER qDER : V → ℝ}
    {P Q : E → ℝ} {v : V → ℝ} {l : E → ℝ} {v₀ : ℝ}
    (hv₀ : v i₀ = v₀) (hv : ∀ i : V, 0 ≤ v i) (hl : ∀ e : E, 0 ≤ l e)
    (hrad : IsRadialDistFlow fromNode i₀ eParent r x pLoad qLoad pDER qDER P Q v l)
    (hvb : Optimization.IsVoltageBounded vMin vMax v)
    (hth : Optimization.IsBranchThermalBounded sMax P Q) :
    Optimization.IsSOCPDistFlowFeasible fromNode toNode i₀ v₀ r x sMax vMin vMax
      (fun i ↦ pDER i - pLoad i) (fun i ↦ qDER i - qLoad i) P Q v l := by
  obtain ⟨_, hp, hq, hohm, hac⟩ :=
    (isRadialDistFlow_iff_branchFlow hParent hNoRootIn r x pLoad qLoad pDER qDER P Q v l v₀).mp
      ⟨hv₀, hv, hl, hrad⟩
  rw [Optimization.isSOCPDistFlowFeasible_iff]
  exact ⟨hv₀, hp, hq, hohm, hac.isBranchSOCPRelaxed, hvb, hth⟩

end FiniteEdges
end RadialBranchFlow

/-! ### 2. Smart-Inverter DER Capability Sets (VVC and VWC) -/

section InverterCapability

/-- Maximum Volt-Var Control (VVC) reactive power magnitude `√(sDR^2 - pD^2)` available from a
smart inverter with apparent-power rating `sDR` and real-power output `pD`. -/
noncomputable def vvcReactiveLimit (sDR pD : ℝ) : ℝ := Real.sqrt (sDR ^ 2 - pD ^ 2)
theorem vvcReactiveLimit_def (sDR pD : ℝ) :
    vvcReactiveLimit sDR pD = Real.sqrt (sDR ^ 2 - pD ^ 2) := rfl

/-- `vvcReactiveLimit sDR pD` is always nonnegative. -/
theorem vvcReactiveLimit_nonneg (sDR pD : ℝ) : 0 ≤ vvcReactiveLimit sDR pD := Real.sqrt_nonneg _

@[simp, grind =]
theorem vvcReactiveLimit_zero_right (sDR : ℝ) : vvcReactiveLimit sDR 0 = |sDR| := by
  rw [vvcReactiveLimit_def, show sDR ^ 2 - 0 ^ 2 = sDR ^ 2 by ring, Real.sqrt_sq_eq_abs]

/-- At zero active power and `0 ≤ sDR`, `vvcReactiveLimit sDR 0` equals the full rating `sDR`. -/
theorem vvcReactiveLimit_zero_right_of_nonneg {sDR : ℝ} (hs : 0 ≤ sDR) :
    vvcReactiveLimit sDR 0 = sDR := by
  rw [vvcReactiveLimit_zero_right, abs_of_nonneg hs]

@[simp, grind =] theorem vvcReactiveLimit_self (sDR : ℝ) : vvcReactiveLimit sDR sDR = 0 := by
  rw [vvcReactiveLimit_def, sub_self, Real.sqrt_zero]

@[simp, grind =] theorem vvcReactiveLimit_neg_right (sDR pD : ℝ) :
    vvcReactiveLimit sDR (-pD) = vvcReactiveLimit sDR pD := by
  rw [vvcReactiveLimit_def, vvcReactiveLimit_def, neg_sq]

/-- Squaring `vvcReactiveLimit sDR pD` recovers `sDR ^ 2 - pD ^ 2` whenever `|pD| ≤ sDR`. -/
theorem sq_vvcReactiveLimit {sDR pD : ℝ} (hp : |pD| ≤ sDR) :
    (vvcReactiveLimit sDR pD) ^ 2 = sDR ^ 2 - pD ^ 2 := by
  rw [vvcReactiveLimit_def]; refine Real.sq_sqrt ?_
  have hp_sq : pD ^ 2 ≤ sDR ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg pD) hp 2
  linarith

/-- Strict positivity of `vvcReactiveLimit sDR pD` when `|pD| < sDR`. -/
theorem vvcReactiveLimit_pos {sDR pD : ℝ} (hp : |pD| < sDR) : 0 < vvcReactiveLimit sDR pD := by
  rw [vvcReactiveLimit_def]; refine Real.sqrt_pos.mpr ?_
  have hp_sq : pD ^ 2 < sDR ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hp (abs_nonneg pD) (by decide)
  linarith

/-- Monotonicity of `vvcReactiveLimit sDR pD` for `0 ≤ sDR₁ ≤ sDR₂`. -/
theorem vvcReactiveLimit_mono_left {sDR₁ sDR₂ : ℝ} (hs₁ : 0 ≤ sDR₁) (hs : sDR₁ ≤ sDR₂) (pD : ℝ) :
    vvcReactiveLimit sDR₁ pD ≤ vvcReactiveLimit sDR₂ pD := by
  rw [vvcReactiveLimit_def, vvcReactiveLimit_def]
  exact Real.sqrt_le_sqrt (sub_le_sub_right (pow_le_pow_left₀ hs₁ hs 2) _)

/-- Anti-monotonicity of `vvcReactiveLimit sDR pD` with respect to `|pD|`. -/
theorem vvcReactiveLimit_anti_abs_right (sDR : ℝ) {pD₁ pD₂ : ℝ} (hp : |pD₁| ≤ |pD₂|) :
    vvcReactiveLimit sDR pD₂ ≤ vvcReactiveLimit sDR pD₁ := by
  rw [vvcReactiveLimit_def, vvcReactiveLimit_def]; refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ _)
  rw [← sq_abs pD₁, ← sq_abs pD₂]; exact pow_le_pow_left₀ (abs_nonneg pD₁) hp 2

/-- Closed-form reactive headroom under $120\%$ inverter sizing (`sDR = (6 / 5) * pRated`): at full
rated active output `pRated ≥ 0`, `vvcReactiveLimit ((6 / 5) * pRated) pRated` equals
`(√11 / 5) * pRated`. -/
theorem vvcReactiveLimit_six_fifths_mul {pRated : ℝ} (hp : 0 ≤ pRated) :
    vvcReactiveLimit ((6 / 5) * pRated) pRated = (Real.sqrt 11 / 5) * pRated := by
  rw [vvcReactiveLimit_def,
    show ((6 / 5) * pRated) ^ 2 - pRated ^ 2 = 11 * (pRated / 5) ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (div_nonneg hp (by norm_num))]; ring

/-- Strict reactive headroom at full active output under $120\%$ sizing for `0 < pRated`. -/
theorem vvcReactiveLimit_six_fifths_mul_pos {pRated : ℝ} (hp : 0 < pRated) :
    0 < vvcReactiveLimit ((6 / 5) * pRated) pRated := by
  rw [vvcReactiveLimit_six_fifths_mul hp.le]; positivity

/-- Smart-inverter Volt-Var Control (VVC) capability constraint at apparent-power rating `sDR`,
active generation `pD`, and controllable reactive generation `qD`. -/
def IsVVCInverterFeasible (sDR pD qD : ℝ) : Prop :=
  0 ≤ sDR ∧ |pD| ≤ sDR ∧ -vvcReactiveLimit sDR pD ≤ qD ∧ qD ≤ vvcReactiveLimit sDR pD
theorem isVVCInverterFeasible_def (sDR pD qD : ℝ) : IsVVCInverterFeasible sDR pD qD =
    (0 ≤ sDR ∧ |pD| ≤ sDR ∧ -vvcReactiveLimit sDR pD ≤ qD ∧ qD ≤ vvcReactiveLimit sDR pD) := rfl
@[simp, grind =] theorem isVVCInverterFeasible_iff (sDR pD qD : ℝ) :
    IsVVCInverterFeasible sDR pD qD ↔
      0 ≤ sDR ∧ |pD| ≤ sDR ∧ -vvcReactiveLimit sDR pD ≤ qD ∧ qD ≤ vvcReactiveLimit sDR pD := .rfl

/-- Exact equivalence between the radical VVC inverter bounds `IsVVCInverterFeasible sDR pD qD` and
the quadratic apparent-power disk `0 ≤ sDR ∧ pD ^ 2 + qD ^ 2 ≤ sDR ^ 2`. -/
theorem isVVCInverterFeasible_iff_sq (sDR pD qD : ℝ) :
    IsVVCInverterFeasible sDR pD qD ↔ 0 ≤ sDR ∧ pD ^ 2 + qD ^ 2 ≤ sDR ^ 2 := by
  rw [isVVCInverterFeasible_iff]
  constructor
  · rintro ⟨hs, hp, hq_lo, hq_hi⟩
    have hq_abs : |qD| ≤ vvcReactiveLimit sDR pD := abs_le.mpr ⟨hq_lo, hq_hi⟩
    have hq_sq : qD ^ 2 ≤ (vvcReactiveLimit sDR pD) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg qD) hq_abs 2
    rw [sq_vvcReactiveLimit hp] at hq_sq
    exact ⟨hs, by linarith⟩
  · rintro ⟨hs, hpq⟩
    have hp : |pD| ≤ sDR :=
      (sq_le_sq₀ (abs_nonneg pD) hs).mp (by nlinarith [sq_abs pD, sq_nonneg qD])
    have hq_sq : |qD| ^ 2 ≤ (vvcReactiveLimit sDR pD) ^ 2 := by
      rw [sq_abs, sq_vvcReactiveLimit hp]
      linarith
    have hq_abs : |qD| ≤ vvcReactiveLimit sDR pD :=
      (sq_le_sq₀ (abs_nonneg qD) (vvcReactiveLimit_nonneg sDR pD)).mp hq_sq
    exact ⟨hs, hp, (abs_le.mp hq_abs).1, (abs_le.mp hq_abs).2⟩

/-- Exact characterization of `IsVVCInverterFeasible sDR pD qD` as membership of `(sDR, (pD, qD))`
in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
theorem isVVCInverterFeasible_iff_mem_secondOrderCone (sDR pD qD : ℝ) :
    IsVVCInverterFeasible sDR pD qD ↔
      WithLp.toLp 2 (sDR, (!₂[pD, qD] : EuclideanSpace ℝ (Fin 2))) ∈
        ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2)) := by
  rw [isVVCInverterFeasible_iff_sq, ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  have hnorm : ‖(!₂[pD, qD] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = pD ^ 2 + qD ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  refine ⟨fun ⟨hs, hpq⟩ ↦ (sq_le_sq₀ (norm_nonneg _) hs).mp (by rwa [hnorm]),
    fun hle ↦ ⟨(norm_nonneg _).trans hle, ?_⟩⟩
  rw [← hnorm]; exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- Negation symmetry of `IsVVCInverterFeasible` in reactive power `qD`. -/
theorem isVVCInverterFeasible_neg_right (sDR pD qD : ℝ) :
    IsVVCInverterFeasible sDR pD (-qD) ↔ IsVVCInverterFeasible sDR pD qD := by
  rw [isVVCInverterFeasible_iff_sq, isVVCInverterFeasible_iff_sq, neg_sq]

/-- Joint convexity of the VVC inverter capability disk in `(pD, qD)`. -/
theorem convex_isVVCInverterFeasible (sDR : ℝ) :
    Convex ℝ {pq : ℝ × ℝ | IsVVCInverterFeasible sDR pq.1 pq.2} := by
  intro pq₁ h₁ pq₂ h₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isVVCInverterFeasible_iff_sq] at h₁ h₂ ⊢
  refine ⟨h₁.1, ?_⟩
  change (a * pq₁.1 + b * pq₂.1) ^ 2 + (a * pq₁.2 + b * pq₂.2) ^ 2 ≤ sDR ^ 2
  have hid : (a * pq₁.1 + b * pq₂.1) ^ 2 + (a * pq₁.2 + b * pq₂.2) ^ 2 =
      (a + b) * (a * (pq₁.1 ^ 2 + pq₁.2 ^ 2) + b * (pq₂.1 ^ 2 + pq₂.2 ^ 2)) -
        a * b * ((pq₁.1 - pq₂.1) ^ 2 + (pq₁.2 - pq₂.2) ^ 2) := by ring
  have hnonneg : 0 ≤ a * b * ((pq₁.1 - pq₂.1) ^ 2 + (pq₁.2 - pq₂.2) ^ 2) :=
    mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hbound : a * (pq₁.1 ^ 2 + pq₁.2 ^ 2) + b * (pq₂.1 ^ 2 + pq₂.2 ^ 2) ≤ sDR ^ 2 := by
    calc
      a * (pq₁.1 ^ 2 + pq₁.2 ^ 2) + b * (pq₂.1 ^ 2 + pq₂.2 ^ 2) ≤ a * sDR ^ 2 + b * sDR ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = (a + b) * sDR ^ 2 := by ring
      _ = sDR ^ 2 := by rw [hab, one_mul]
  rw [hid, hab, one_mul]
  linarith

/-- Interval convexity of `{qD | IsVVCInverterFeasible sDR pD qD}` at fixed `(sDR, pD)`. -/
theorem convex_isVVCInverterFeasible_right (sDR pD : ℝ) :
    Convex ℝ {qD : ℝ | IsVVCInverterFeasible sDR pD qD} := by
  intro q₁ h₁ q₂ h₂ a b ha hb hab
  have hcomb : IsVVCInverterFeasible sDR (a * pD + b * pD) (a * q₁ + b * q₂) :=
    convex_isVVCInverterFeasible sDR (x := (pD, q₁)) h₁ (y := (pD, q₂)) h₂ ha hb hab
  rwa [← add_mul, hab, one_mul] at hcomb

/-- Smart-inverter Volt-Watt Control (VWC) capability constraint at apparent-power rating `sDR`:
reactive output is fixed to `qD = 0` and real power satisfies `0 ≤ pD ≤ sDR`. -/
def IsVWCInverterFeasible (sDR pD qD : ℝ) : Prop := qD = 0 ∧ 0 ≤ pD ∧ pD ≤ sDR
theorem isVWCInverterFeasible_def (sDR pD qD : ℝ) :
    IsVWCInverterFeasible sDR pD qD = (qD = 0 ∧ 0 ≤ pD ∧ pD ≤ sDR) := rfl
@[simp, grind =] theorem isVWCInverterFeasible_iff (sDR pD qD : ℝ) :
    IsVWCInverterFeasible sDR pD qD ↔ qD = 0 ∧ 0 ≤ pD ∧ pD ≤ sDR := .rfl

/-- Any VWC-feasible inverter operating point implies `0 ≤ sDR`. -/
theorem IsVWCInverterFeasible.sDR_nonneg {sDR pD qD : ℝ} (h : IsVWCInverterFeasible sDR pD qD) :
    0 ≤ sDR := h.2.1.trans h.2.2

/-- Every VWC-feasible inverter dispatch `(pD, qD)` lies inside the VVC capability set
`IsVVCInverterFeasible sDR pD qD`. -/
theorem IsVWCInverterFeasible.isVVCInverterFeasible {sDR pD qD : ℝ}
    (h : IsVWCInverterFeasible sDR pD qD) : IsVVCInverterFeasible sDR pD qD := by
  rw [isVVCInverterFeasible_iff_sq]
  rcases h with ⟨rfl, hp₀, hps⟩
  exact ⟨hp₀.trans hps, by simpa using pow_le_pow_left₀ hp₀ hps 2⟩

/-- Joint convexity of the VWC capability segment in `(pD, qD)`. -/
theorem convex_isVWCInverterFeasible (sDR : ℝ) :
    Convex ℝ {pq : ℝ × ℝ | IsVWCInverterFeasible sDR pq.1 pq.2} := by
  intro pq₁ ⟨hq₁, hp₁₀, hp₁s⟩ pq₂ ⟨hq₂, hp₂₀, hp₂s⟩ a b ha hb hab
  refine ⟨by change a * pq₁.2 + b * pq₂.2 = 0; rw [hq₁, hq₂]; ring,
    add_nonneg (mul_nonneg ha hp₁₀) (mul_nonneg hb hp₂₀), ?_⟩
  change a * pq₁.1 + b * pq₂.1 ≤ sDR
  calc
    a * pq₁.1 + b * pq₂.1 ≤ a * sDR + b * sDR :=
      add_le_add (mul_le_mul_of_nonneg_left hp₁s ha) (mul_le_mul_of_nonneg_left hp₂s hb)
    _ = (a + b) * sDR := by ring
    _ = sDR := by rw [hab, one_mul]

end InverterCapability

/-! ### 3. Local ENDiCO OPF Problem P1 and Reduced P2/P3 Equivalents -/

section LocalOPF

/-- Standard lower bus squared-voltage limit `(19 / 20) ^ 2 = 0.95 ^ 2` per unit. -/
noncomputable def stdVoltageMin : ℝ := (19 / 20 : ℝ) ^ 2
theorem stdVoltageMin_def : stdVoltageMin = (19 / 20 : ℝ) ^ 2 := rfl

/-- Standard upper bus squared-voltage limit `(21 / 20) ^ 2 = 1.05 ^ 2` per unit. -/
noncomputable def stdVoltageMax : ℝ := (21 / 20 : ℝ) ^ 2
theorem stdVoltageMax_def : stdVoltageMax = (21 / 20 : ℝ) ^ 2 := rfl

/-- Exact rational value `stdVoltageMin = 361 / 400`. -/
theorem stdVoltageMin_eq : stdVoltageMin = 361 / 400 := by rw [stdVoltageMin_def]; norm_num

/-- Exact rational value `stdVoltageMax = 441 / 400`. -/
theorem stdVoltageMax_eq : stdVoltageMax = 441 / 400 := by rw [stdVoltageMax_def]; norm_num

/-- Strict positivity of the lower per-unit squared voltage bound `stdVoltageMin`. -/
theorem stdVoltageMin_pos : 0 < stdVoltageMin := by rw [stdVoltageMin_eq]; norm_num

/-- Nominal squared voltage `1` lies strictly inside `(stdVoltageMin, stdVoltageMax)`. -/
theorem stdVoltageMin_lt_one_and_one_lt_stdVoltageMax :
    stdVoltageMin < 1 ∧ 1 < stdVoltageMax := by
  rw [stdVoltageMin_eq, stdVoltageMax_eq]; norm_num

/-- Local five-variable feasibility predicate for ENDiCO Volt-Var Control (VVC) Problem P1 on
`x : Fin 5 → ℝ`, with `x 0 = P_{ij}`, `x 1 = Q_{ij}`, `x 2 = v_j`, `x 3 = l_{ij}`, and
`x 4 = q_{Dj}`. -/
def IsP1VVCFeasible (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (x : Fin 5 → ℝ) : Prop :=
  0 < vParent ∧ x 0 - r * x 3 - pLoad + pDER = pChildSum ∧
    x 1 - xImp * x 3 - qLoad + x 4 = qChildSum ∧
    x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
    x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
    vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVVCInverterFeasible sDR pDER (x 4)
theorem isP1VVCFeasible_def
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (x : Fin 5 → ℝ) :
    IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated x =
      (0 < vParent ∧ x 0 - r * x 3 - pLoad + pDER = pChildSum ∧
        x 1 - xImp * x 3 - qLoad + x 4 = qChildSum ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVVCInverterFeasible sDR pDER (x 4)) := rfl
@[simp, grind =] theorem isP1VVCFeasible_iff
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (x : Fin 5 → ℝ) :
    IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated x ↔
      0 < vParent ∧ x 0 - r * x 3 - pLoad + pDER = pChildSum ∧
        x 1 - xImp * x 3 - qLoad + x 4 = qChildSum ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVVCInverterFeasible sDR pDER (x 4) := .rfl

/-- Local five-variable feasibility predicate for ENDiCO Volt-Watt Control (VWC) Problem P1 on
`x : Fin 5 → ℝ`, with `x 0 = P_{ij}`, `x 1 = Q_{ij}`, `x 2 = v_j`, `x 3 = l_{ij}`, and
`x 4 = p_{Dj}`. -/
def IsP1VWCFeasible (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ)
    (x : Fin 5 → ℝ) : Prop :=
  0 < vParent ∧ x 0 - r * x 3 - pLoad + x 4 = pChildSum ∧
    x 1 - xImp * x 3 - qLoad = qChildSum ∧
    x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
    x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
    vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVWCInverterFeasible sDR (x 4) 0
theorem isP1VWCFeasible_def
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ) (x : Fin 5 → ℝ) :
    IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x =
      (0 < vParent ∧ x 0 - r * x 3 - pLoad + x 4 = pChildSum ∧
        x 1 - xImp * x 3 - qLoad = qChildSum ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVWCInverterFeasible sDR (x 4) 0) := rfl
@[simp, grind =] theorem isP1VWCFeasible_iff
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ) (x : Fin 5 → ℝ) :
    IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x ↔
      0 < vParent ∧ x 0 - r * x 3 - pLoad + x 4 = pChildSum ∧
        x 1 - xImp * x 3 - qLoad = qChildSum ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVWCInverterFeasible sDR (x 4) 0 := .rfl

private lemma current_nonneg_of_div {vParent p q l : ℝ} (hv : 0 < vParent)
    (hl : l = (p ^ 2 + q ^ 2) / vParent) : 0 ≤ l := by
  rw [hl]; exact div_nonneg (add_nonneg (sq_nonneg p) (sq_nonneg q)) hv.le

private lemma ac_exact_of_div {vParent p q l : ℝ} (hv : 0 < vParent)
    (hl : l = (p ^ 2 + q ^ 2) / vParent) : vParent * l = p ^ 2 + q ^ 2 := by
  rw [hl, mul_div_cancel₀ _ hv.ne']

private lemma vParent_mul_voltage_sq_sum {r xImp vParent p q vj l : ℝ}
    (hohm : vj = vParent - 2 * (r * p + xImp * q) + (r ^ 2 + xImp ^ 2) * l)
    (hac : vParent * l = p ^ 2 + q ^ 2) :
    vParent * vj = (vParent - r * p - xImp * q) ^ 2 + (xImp * p - r * q) ^ 2 := by
  calc
    vParent * vj = vParent ^ 2 - 2 * vParent * (r * p + xImp * q) +
        (r ^ 2 + xImp ^ 2) * (vParent * l) := by rw [hohm]; ring
    _ = (vParent - r * p - xImp * q) ^ 2 + (xImp * p - r * q) ^ 2 := by rw [hac]; ring

private lemma voltage_nonneg_of_ohm_ac {r xImp vParent p q vj l : ℝ} (hv : 0 < vParent)
    (hohm : vj = vParent - 2 * (r * p + xImp * q) + (r ^ 2 + xImp ^ 2) * l)
    (hac : vParent * l = p ^ 2 + q ^ 2) : 0 ≤ vj := by
  have hprod : 0 ≤ vParent * vj := by
    rw [vParent_mul_voltage_sq_sum hohm hac]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact nonneg_of_mul_nonneg_right hprod hv

private lemma twoBus_reduced_socp_acExact
    {r xImp vParent vMin vMax iRated sMax pInj₁ qInj₁ : ℝ} {x : Fin 5 → ℝ}
    (hvp : 0 < vParent) (hp : x 0 - r * x 3 = -pInj₁) (hq : x 1 - xImp * x 3 = -qInj₁)
    (hohm : x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3)
    (hl_eq : x 3 = ((x 0) ^ 2 + (x 1) ^ 2) / vParent)
    (hv_lo : vMin ≤ x 2) (hv_hi : x 2 ≤ vMax) (hl_hi : x 3 ≤ iRated ^ 2)
    (hsMax : 0 ≤ sMax) (hth : vParent * iRated ^ 2 ≤ sMax ^ 2) :
    Optimization.IsBranchACExact (Optimization.radialFrom 1) ![x 0] ![x 1] ![vParent, x 2]
      ![x 3] ∧
      Optimization.IsSOCPDistFlowFeasible (Optimization.radialFrom 1) (Optimization.radialTo 1)
        0 vParent ![r] ![xImp] ![sMax] ![vParent, vMin] ![vParent, vMax]
        ![0, pInj₁] ![0, qInj₁] ![x 0] ![x 1] ![vParent, x 2] ![x 3] := by
  have hac_eq : vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2 := ac_exact_of_div hvp hl_eq
  have hl_nn : 0 ≤ x 3 := current_nonneg_of_div hvp hl_eq
  have hv_nn : 0 ≤ x 2 := voltage_nonneg_of_ohm_ac hvp hohm hac_eq
  have hac : Optimization.IsBranchACExact (Optimization.radialFrom 1) ![x 0] ![x 1]
      ![vParent, x 2] ![x 3] := by
    rw [Optimization.isBranchACExact_iff]
    refine ⟨fun i ↦ by fin_cases i <;> simp [hvp.le, hv_nn], fun e ↦ ?_⟩
    fin_cases e; simp [hl_nn, hac_eq.symm]
  refine ⟨hac, ?_⟩
  rw [Optimization.isSOCPDistFlowFeasible_iff]
  refine ⟨rfl, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, hac.isBranchSOCPRelaxed, ?_, ?_⟩
  · fin_cases i
    · exact absurd rfl hi
    · simp [Optimization.nodalNetBranchFlow_apply, hp]
  · fin_cases i
    · exact absurd rfl hi
    · simp [Optimization.nodalNetBranchFlow_apply, hq]
  · rw [Optimization.isDistFlowOhm_iff]; intro e; fin_cases e; simpa using hohm
  · rw [Optimization.isVoltageBounded_iff]; intro i; fin_cases i <;> simp [hv_lo, hv_hi]
  · rw [Optimization.isBranchThermalBounded_iff]
    intro e; fin_cases e
    refine ⟨hsMax, ?_⟩
    calc
      (x 0) ^ 2 + (x 1) ^ 2 = vParent * x 3 := hac_eq.symm
      _ ≤ vParent * iRated ^ 2 := mul_le_mul_of_nonneg_left hl_hi hvp.le
      _ ≤ sMax ^ 2 := hth

section P1Consequences
variable {r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated sMax : ℝ}
  {x : Fin 5 → ℝ}

/-- Squared branch current `x 3` is nonnegative for every `IsP1VVCFeasible` point `x`. -/
theorem IsP1VVCFeasible.current_nonneg
    (h : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated x) : 0 ≤ x 3 := current_nonneg_of_div h.1 h.2.2.2.2.1

/-- Product AC branch identity `vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2` for `IsP1VVCFeasible`. -/
theorem IsP1VVCFeasible.ac_exact_eq
    (h : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated x) : vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2 := ac_exact_of_div h.1 h.2.2.2.2.1

/-- Complex voltage-phasor norm-square identity
`vParent * x 2 = (vParent - r * x 0 - xImp * x 1) ^ 2 + (xImp * x 0 - r * x 1) ^ 2` for
`IsP1VVCFeasible`. -/
theorem IsP1VVCFeasible.vParent_mul_voltage_eq
    (h : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated x) :
    vParent * x 2 = (vParent - r * x 0 - xImp * x 1) ^ 2 + (xImp * x 0 - r * x 1) ^ 2 :=
  vParent_mul_voltage_sq_sum h.2.2.2.1 h.ac_exact_eq

/-- Local bus squared voltage `x 2` is automatically nonnegative for every `IsP1VVCFeasible` point.
-/
theorem IsP1VVCFeasible.voltage_nonneg
    (h : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated x) : 0 ≤ x 2 := voltage_nonneg_of_ohm_ac h.1 h.2.2.2.1 h.ac_exact_eq

/-- Squared branch current `x 3` is nonnegative for every `IsP1VWCFeasible` point `x`. -/
theorem IsP1VWCFeasible.current_nonneg
    (h : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x) :
    0 ≤ x 3 := current_nonneg_of_div h.1 h.2.2.2.2.1

/-- Product AC branch identity `vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2` for `IsP1VWCFeasible`. -/
theorem IsP1VWCFeasible.ac_exact_eq
    (h : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x) :
    vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2 := ac_exact_of_div h.1 h.2.2.2.2.1

/-- Complex voltage-phasor norm-square identity
`vParent * x 2 = (vParent - r * x 0 - xImp * x 1) ^ 2 + (xImp * x 0 - r * x 1) ^ 2` for
`IsP1VWCFeasible`. -/
theorem IsP1VWCFeasible.vParent_mul_voltage_eq
    (h : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x) :
    vParent * x 2 = (vParent - r * x 0 - xImp * x 1) ^ 2 + (xImp * x 0 - r * x 1) ^ 2 :=
  vParent_mul_voltage_sq_sum h.2.2.2.1 h.ac_exact_eq

/-- Local bus squared voltage `x 2` is automatically nonnegative for every `IsP1VWCFeasible` point.
-/
theorem IsP1VWCFeasible.voltage_nonneg
    (h : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x) :
    0 ≤ x 2 := voltage_nonneg_of_ohm_ac h.1 h.2.2.2.1 h.ac_exact_eq

/-- Every `IsP1VVCFeasible` point induces an AC-exact `Optimization.IsSOCPDistFlowFeasible`
two-bus state on `(Optimization.radialFrom 1, Optimization.radialTo 1)` whenever
`0 ≤ sMax` and `vParent * iRated ^ 2 ≤ sMax ^ 2`. -/
theorem IsP1VVCFeasible.twoBus_isSOCPDistFlowFeasible
    (h : IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
      iRated x)
    (hsMax : 0 ≤ sMax) (hth : vParent * iRated ^ 2 ≤ sMax ^ 2) :
    Optimization.IsBranchACExact (Optimization.radialFrom 1) ![x 0] ![x 1] ![vParent, x 2]
      ![x 3] ∧
      Optimization.IsSOCPDistFlowFeasible (Optimization.radialFrom 1) (Optimization.radialTo 1)
        0 vParent ![r] ![xImp] ![sMax] ![vParent, vMin] ![vParent, vMax]
        ![0, pDER - pLoad - pChildSum] ![0, x 4 - qLoad - qChildSum]
        ![x 0] ![x 1] ![vParent, x 2] ![x 3] :=
  twoBus_reduced_socp_acExact h.1 (by linarith [h.2.1]) (by linarith [h.2.2.1])
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hsMax hth

/-- Every `IsP1VWCFeasible` point induces an AC-exact `Optimization.IsSOCPDistFlowFeasible`
two-bus state on `(Optimization.radialFrom 1, Optimization.radialTo 1)` whenever
`0 ≤ sMax` and `vParent * iRated ^ 2 ≤ sMax ^ 2`. -/
theorem IsP1VWCFeasible.twoBus_isSOCPDistFlowFeasible
    (h : IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x)
    (hsMax : 0 ≤ sMax) (hth : vParent * iRated ^ 2 ≤ sMax ^ 2) :
    Optimization.IsBranchACExact (Optimization.radialFrom 1) ![x 0] ![x 1] ![vParent, x 2]
      ![x 3] ∧
      Optimization.IsSOCPDistFlowFeasible (Optimization.radialFrom 1) (Optimization.radialTo 1)
        0 vParent ![r] ![xImp] ![sMax] ![vParent, vMin] ![vParent, vMax]
        ![0, x 4 - pLoad - pChildSum] ![0, -qLoad - qChildSum]
        ![x 0] ![x 1] ![vParent, x 2] ![x 3] :=
  twoBus_reduced_socp_acExact h.1 (by linarith [h.2.1]) (by linarith [h.2.2.1])
    h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 hsMax hth

end P1Consequences

/-- Aggregated active-power constant `pChildSum + pLoad - pDER` for the reduced VVC Problem P2. -/
def vvcAggActive (pChildSum pLoad pDER : ℝ) : ℝ := pChildSum + pLoad - pDER
theorem vvcAggActive_def : vvcAggActive = fun pChildSum pLoad pDER ↦ pChildSum + pLoad - pDER := rfl
@[simp, grind =] theorem vvcAggActive_apply (pChildSum pLoad pDER : ℝ) :
    vvcAggActive pChildSum pLoad pDER = pChildSum + pLoad - pDER := rfl

/-- Aggregated active-power constant `pChildSum + pLoad` for the reduced VWC Problem P3. -/
def vwcAggActive (pChildSum pLoad : ℝ) : ℝ := pChildSum + pLoad
theorem vwcAggActive_def : vwcAggActive = fun pChildSum pLoad ↦ pChildSum + pLoad := rfl
@[simp, grind =] theorem vwcAggActive_apply (pChildSum pLoad : ℝ) :
    vwcAggActive pChildSum pLoad = pChildSum + pLoad := rfl

/-- Aggregated reactive-power constant `qChildSum + qLoad` shared by Problems P2 and P3. -/
def aggReactive (qChildSum qLoad : ℝ) : ℝ := qChildSum + qLoad
theorem aggReactive_def : aggReactive = fun qChildSum qLoad ↦ qChildSum + qLoad := rfl
@[simp, grind =] theorem aggReactive_apply (qChildSum qLoad : ℝ) :
    aggReactive qChildSum qLoad = qChildSum + qLoad := rfl

/-- Equivalence between the P1 VVC active balance and the reduced P2 form
`x 0 = r * x 3 + vvcAggActive pChildSum pLoad pDER`. -/
theorem vvc_active_balance_iff (r pChildSum pLoad pDER : ℝ) (x : Fin 5 → ℝ) :
    x 0 - r * x 3 - pLoad + pDER = pChildSum ↔
      x 0 = r * x 3 + vvcAggActive pChildSum pLoad pDER := by
  rw [vvcAggActive_apply]; constructor <;> intro h <;> linarith

/-- Equivalence between the P1 VVC reactive balance and the reduced P2 form
`x 1 = xImp * x 3 + aggReactive qChildSum qLoad - x 4`. -/
theorem vvc_reactive_balance_iff (xImp qChildSum qLoad : ℝ) (x : Fin 5 → ℝ) :
    x 1 - xImp * x 3 - qLoad + x 4 = qChildSum ↔
      x 1 = xImp * x 3 + aggReactive qChildSum qLoad - x 4 := by
  rw [aggReactive_apply]; constructor <;> intro h <;> linarith

/-- Equivalence between the P1 VWC active balance and the reduced P3 form
`x 0 = r * x 3 + vwcAggActive pChildSum pLoad - x 4`. -/
theorem vwc_active_balance_iff (r pChildSum pLoad : ℝ) (x : Fin 5 → ℝ) :
    x 0 - r * x 3 - pLoad + x 4 = pChildSum ↔
      x 0 = r * x 3 + vwcAggActive pChildSum pLoad - x 4 := by
  rw [vwcAggActive_apply]; constructor <;> intro h <;> linarith

/-- Equivalence between the P1 VWC reactive balance and the reduced P3 form
`x 1 = xImp * x 3 + aggReactive qChildSum qLoad`. -/
theorem vwc_reactive_balance_iff (xImp qChildSum qLoad : ℝ) (x : Fin 5 → ℝ) :
    x 1 - xImp * x 3 - qLoad = qChildSum ↔
      x 1 = xImp * x 3 + aggReactive qChildSum qLoad := by
  rw [aggReactive_apply]; constructor <;> intro h <;> linarith

/-- Exact equivalence between Problem P1 VVC feasibility `IsP1VVCFeasible` and the reduced
Problem P2 system written in terms of `vvcAggActive` and `aggReactive`. -/
theorem isP1VVCFeasible_iff_p2
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (x : Fin 5 → ℝ) :
    IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated x ↔
      0 < vParent ∧ x 0 = r * x 3 + vvcAggActive pChildSum pLoad pDER ∧
        x 1 = xImp * x 3 + aggReactive qChildSum qLoad - x 4 ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVVCInverterFeasible sDR pDER (x 4) := by
  rw [isP1VVCFeasible_iff, vvc_active_balance_iff, vvc_reactive_balance_iff]
  refine and_congr_right fun hvp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [eq_div_iff hvp.ne', mul_comm]

/-- Exact equivalence between Problem P1 VWC feasibility `IsP1VWCFeasible` and the reduced
Problem P3 system written in terms of `vwcAggActive` and `aggReactive`. -/
theorem isP1VWCFeasible_iff_p3
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ) (x : Fin 5 → ℝ) :
    IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated x ↔
      0 < vParent ∧ x 0 = r * x 3 + vwcAggActive pChildSum pLoad - x 4 ∧
        x 1 = xImp * x 3 + aggReactive qChildSum qLoad ∧
        x 2 = vParent - 2 * (r * x 0 + xImp * x 1) + (r ^ 2 + xImp ^ 2) * x 3 ∧
        vParent * x 3 = (x 0) ^ 2 + (x 1) ^ 2 ∧
        vMin ≤ x 2 ∧ x 2 ≤ vMax ∧ x 3 ≤ iRated ^ 2 ∧ IsVWCInverterFeasible sDR (x 4) 0 := by
  rw [isP1VWCFeasible_iff, vwc_active_balance_iff, vwc_reactive_balance_iff]
  refine and_congr_right fun hvp ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [eq_div_iff hvp.ne', mul_comm]

/-- Local ENDiCO Volt-Var Control (VVC) optimality predicate: `xStar` is feasible for Problem P1
and minimizes `obj` over the P1 VVC feasible set. -/
def IsP1VVCOptimal (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) : Prop :=
  IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated xStar ∧
    IsMinOn obj {x | IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin
      vMax iRated x} xStar
theorem isP1VVCOptimal_def (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VVCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated
      xStar = (IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
        iRated xStar ∧ IsMinOn obj {x | IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad
          qLoad pDER sDR vMin vMax iRated x} xStar) := rfl
@[simp, grind =] theorem isP1VVCOptimal_iff (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VVCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated
      xStar ↔ IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
        iRated xStar ∧ IsMinOn obj {x | IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad
          qLoad pDER sDR vMin vMax iRated x} xStar := .rfl

/-- Pointwise characterization of `IsP1VVCOptimal` without filter wrappers. -/
theorem isP1VVCOptimal_iff_forall_le (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VVCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax iRated
      xStar ↔ IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR vMin vMax
        iRated xStar ∧ ∀ x : Fin 5 → ℝ, IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad
          qLoad pDER sDR vMin vMax iRated x → obj xStar ≤ obj x := by
  rw [isP1VVCOptimal_iff, isMinOn_iff]; rfl

/-- Local ENDiCO Volt-Watt Control (VWC) optimality predicate: `xStar` is feasible for Problem P1
and minimizes `obj` over the P1 VWC feasible set. -/
def IsP1VWCOptimal (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) : Prop :=
  IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ∧
    IsMinOn obj {x | IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax
      iRated x} xStar
theorem isP1VWCOptimal_def (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VWCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar =
      (IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ∧
        IsMinOn obj {x | IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin
          vMax iRated x} xStar) := rfl
@[simp, grind =] theorem isP1VWCOptimal_iff (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VWCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ↔
      IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ∧
        IsMinOn obj {x | IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin
          vMax iRated x} xStar := .rfl

/-- Pointwise characterization of `IsP1VWCOptimal` without filter wrappers. -/
theorem isP1VWCOptimal_iff_forall_le (obj : (Fin 5 → ℝ) → ℝ)
    (r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated : ℝ)
    (xStar : Fin 5 → ℝ) :
    IsP1VWCOptimal obj r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ↔
      IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin vMax iRated xStar ∧
        ∀ x : Fin 5 → ℝ, IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR vMin
          vMax iRated x → obj xStar ≤ obj x := by
  rw [isP1VWCOptimal_iff, isMinOn_iff]; rfl

end LocalOPF

/-! ### 4. Fixed-Point Iteration (FPI) Boundary Update and Convergence -/

section FPIUpdate

/-- Fixed-point iteration (FPI) damped boundary update `(xCurr + α * xPrev) / (1 + α)`. -/
noncomputable def fpiUpdate (α xCurr xPrev : ℝ) : ℝ := (xCurr + α * xPrev) / (1 + α)
theorem fpiUpdate_def (α xCurr xPrev : ℝ) :
    fpiUpdate α xCurr xPrev = (xCurr + α * xPrev) / (1 + α) := rfl
@[simp, grind =] theorem fpiUpdate_zero (xCurr xPrev : ℝ) : fpiUpdate 0 xCurr xPrev = xCurr := by
  rw [fpiUpdate_def]; ring

/-- Any point `x` is a fixed point of `fpiUpdate α x` whenever `1 + α ≠ 0`. -/
theorem fpiUpdate_self {α : ℝ} (hα : 1 + α ≠ 0) (x : ℝ) : fpiUpdate α x x = x := by
  rw [fpiUpdate_def, show x + α * x = x * (1 + α) by ring, mul_div_cancel_right₀ x hα]

/-- Interval invariance of `fpiUpdate α` for nonnegative damping `0 ≤ α`. -/
theorem fpiUpdate_mem_Icc {α a b xCurr xPrev : ℝ} (hα : 0 ≤ α)
    (hCurr : xCurr ∈ Set.Icc a b) (hPrev : xPrev ∈ Set.Icc a b) :
    fpiUpdate α xCurr xPrev ∈ Set.Icc a b := by
  rw [fpiUpdate_def]; have h1α : 0 < 1 + α := by linarith
  refine ⟨(le_div_iff₀ h1α).mpr ?_, (div_le_iff₀ h1α).mpr ?_⟩
  · calc
      a * (1 + α) = a + α * a := by ring
      _ ≤ xCurr + α * xPrev := add_le_add hCurr.1 (mul_le_mul_of_nonneg_left hPrev.1 hα)
  · calc
      xCurr + α * xPrev ≤ b + α * b := add_le_add hCurr.2 (mul_le_mul_of_nonneg_left hPrev.2 hα)
      _ = b * (1 + α) := by ring

/-- Strict positivity of `fpiUpdate α xCurr xPrev` for `0 ≤ α` and positive inputs. -/
theorem fpiUpdate_pos {α xCurr xPrev : ℝ} (hα : 0 ≤ α) (hCurr : 0 < xCurr) (hPrev : 0 < xPrev) :
    0 < fpiUpdate α xCurr xPrev := by
  rw [fpiUpdate_def]
  exact div_pos (add_pos_of_pos_of_nonneg hCurr (mul_nonneg hα hPrev.le)) (by linarith)

/-- One-step error contraction `fpiUpdate α xStar xPrev - xStar = (α / (1 + α)) * (xPrev - xStar)`
for `0 ≤ α`. -/
theorem fpiUpdate_sub_right {α : ℝ} (hα : 0 ≤ α) (xStar xPrev : ℝ) :
    fpiUpdate α xStar xPrev - xStar = (α / (1 + α)) * (xPrev - xStar) := by
  have h1α : 1 + α ≠ 0 := by linarith
  rw [fpiUpdate_def, div_sub' h1α, div_mul_eq_mul_div]; congr 1; ring

/-- Absolute one-step error contraction for `fpiUpdate α xStar` under `0 ≤ α`. -/
theorem abs_fpiUpdate_sub {α : ℝ} (hα : 0 ≤ α) (xStar xPrev : ℝ) :
    |fpiUpdate α xStar xPrev - xStar| = (α / (1 + α)) * |xPrev - xStar| := by
  rw [fpiUpdate_sub_right hα, abs_mul, abs_of_nonneg (div_nonneg hα (by linarith))]

/-- Closed-form `k`-step error formula for iterated `fpiUpdate α xStar` under `0 ≤ α`. -/
theorem iterate_fpiUpdate_sub {α : ℝ} (hα : 0 ≤ α) (xStar x₀ : ℝ) (k : ℕ) :
    (fpiUpdate α xStar)^[k] x₀ - xStar = (α / (1 + α)) ^ k * (x₀ - xStar) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', fpiUpdate_sub_right hα, ih, pow_succ']; ring

/-- Absolute `k`-step geometric contraction for iterated `fpiUpdate α xStar` under `0 ≤ α`. -/
theorem abs_iterate_fpiUpdate_sub {α : ℝ} (hα : 0 ≤ α) (xStar x₀ : ℝ) (k : ℕ) :
    |(fpiUpdate α xStar)^[k] x₀ - xStar| = (α / (1 + α)) ^ k * |x₀ - xStar| := by
  rw [iterate_fpiUpdate_sub hα, abs_mul,
    abs_of_nonneg (pow_nonneg (div_nonneg hα (by linarith)) k)]

/-- Asymptotic convergence `(fpiUpdate α xStar)^[k] x₀ → xStar` as `k → ∞` for every `0 ≤ α` and
every initial boundary value `x₀`. -/
theorem tendsto_iterate_fpiUpdate {α : ℝ} (hα : 0 ≤ α) (xStar x₀ : ℝ) :
    Filter.Tendsto (fun k ↦ (fpiUpdate α xStar)^[k] x₀) Filter.atTop (nhds xStar) := by
  have h1α : 0 < 1 + α := by linarith
  have hpow : Filter.Tendsto (fun k : ℕ ↦ (α / (1 + α)) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hα h1α.le)
      ((div_lt_one h1α).mpr (by linarith))
  have hlin : Filter.Tendsto (fun k : ℕ ↦ (α / (1 + α)) ^ k * (x₀ - xStar) + xStar)
      Filter.atTop (nhds xStar) := by simpa using (hpow.mul_const (x₀ - xStar)).add_const xStar
  exact hlin.congr fun k ↦ by linarith [iterate_fpiUpdate_sub hα xStar x₀ k]

/-- One-step error contraction at VWC damping `α = 10` (`10 / (1 + 10 : ℝ) = 10 / 11`). -/
theorem fpiUpdate_ten_sub_right (xStar xPrev : ℝ) :
    fpiUpdate 10 xStar xPrev - xStar = (10 / 11) * (xPrev - xStar) := by
  rw [fpiUpdate_sub_right (by norm_num : (0 : ℝ) ≤ 10)]; norm_num

/-- Exact `k`-step absolute error decay `(10 / 11) ^ k * |x₀ - xStar|` at `α = 10`. -/
theorem abs_iterate_fpiUpdate_ten_sub (xStar x₀ : ℝ) (k : ℕ) :
    |(fpiUpdate 10 xStar)^[k] x₀ - xStar| = (10 / 11) ^ k * |x₀ - xStar| := by
  rw [abs_iterate_fpiUpdate_sub (by norm_num : (0 : ℝ) ≤ 10)]; norm_num

end FPIUpdate

/-! ### 5. Non-Degenerate Benchmark Inhabitation and Sharpness Checks -/

section BenchmarkWitnesses

/-- Concrete non-degenerate per-unit VVC operating point inhabiting `IsP1VVCFeasible` on
`[stdVoltageMin, stdVoltageMax]` with strictly positive line impedance, load, child flows, branch
current, inverter dispatch, and $120\%$ apparent-power sizing `sDR = (6 / 5) * pRated`. -/
theorem p1VVC_benchmark_feasible_witness :
    let r : ℝ := 1 / 20; let xImp : ℝ := 1 / 20; let vParent : ℝ := 1
    let pChildSum : ℝ := 9 / 80; let qChildSum : ℝ := 9 / 80
    let pLoad : ℝ := 3 / 8; let qLoad : ℝ := 3 / 8
    let pRated : ℝ := 1 / 4; let pDER : ℝ := 1 / 5; let sDR : ℝ := (6 / 5) * pRated
    let iRated : ℝ := 1; let x : Fin 5 → ℝ := ![3 / 10, 4 / 10, 149 / 160, 1 / 4, 1 / 10]
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧ 0 < pRated ∧ 0 < iRated ∧ 0 < x 3 ∧ 0 < x 4 ∧
      stdVoltageMin < x 2 ∧ x 2 < stdVoltageMax ∧
      IsP1VVCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad pDER sDR
        stdVoltageMin stdVoltageMax iRated x := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad pRated pDER sDR iRated x
  have hv_lo : stdVoltageMin < x 2 := by rw [stdVoltageMin_eq]; simp [x]; norm_num
  have hv_hi : x 2 < stdVoltageMax := by rw [stdVoltageMax_eq]; simp [x]; norm_num
  have hinv : IsVVCInverterFeasible sDR pDER (x 4) := by
    rw [isVVCInverterFeasible_iff_sq]; simp [sDR, pRated, pDER, x]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [x], by simp [x], hv_lo, hv_hi, ?_⟩
  rw [isP1VVCFeasible_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, hv_lo.le, hv_hi.le, ?_, hinv⟩ <;>
    (simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, pDER, iRated, x]; norm_num)

/-- Concrete non-degenerate per-unit VWC operating point inhabiting `IsP1VWCFeasible` on
`[stdVoltageMin, stdVoltageMax]` with strictly positive line impedance, load, child flows, branch
current, active DER generation, and $120\%$ apparent-power sizing `sDR = (6 / 5) * pRated`. -/
theorem p1VWC_benchmark_feasible_witness :
    let r : ℝ := 1 / 20; let xImp : ℝ := 1 / 20; let vParent : ℝ := 1
    let pChildSum : ℝ := 9 / 80; let qChildSum : ℝ := 11 / 80
    let pLoad : ℝ := 3 / 8; let qLoad : ℝ := 1 / 4
    let pRated : ℝ := 1 / 4; let sDR : ℝ := (6 / 5) * pRated
    let iRated : ℝ := 1; let x : Fin 5 → ℝ := ![3 / 10, 4 / 10, 149 / 160, 1 / 4, 1 / 5]
    0 < r ∧ 0 < xImp ∧ 0 < pLoad ∧ 0 < qLoad ∧ 0 < pRated ∧ 0 < iRated ∧ 0 < x 3 ∧ 0 < x 4 ∧
      stdVoltageMin < x 2 ∧ x 2 < stdVoltageMax ∧
      IsP1VWCFeasible r xImp vParent pChildSum qChildSum pLoad qLoad sDR
        stdVoltageMin stdVoltageMax iRated x := by
  intro r xImp vParent pChildSum qChildSum pLoad qLoad pRated sDR iRated x
  have hv_lo : stdVoltageMin < x 2 := by rw [stdVoltageMin_eq]; simp [x]; norm_num
  have hv_hi : x 2 < stdVoltageMax := by rw [stdVoltageMax_eq]; simp [x]; norm_num
  have hinv : IsVWCInverterFeasible sDR (x 4) 0 := by
    rw [isVWCInverterFeasible_iff]; simp [sDR, pRated, x]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by simp [x], by simp [x], hv_lo, hv_hi, ?_⟩
  rw [isP1VWCFeasible_iff]
  refine ⟨by norm_num, ?_, ?_, ?_, ?_, hv_lo.le, hv_hi.le, ?_, hinv⟩ <;>
    (simp [r, xImp, vParent, pChildSum, qChildSum, pLoad, qLoad, iRated, x]; norm_num)

/-- Negative benchmark check: `IsVVCInverterFeasible` rejects reactive dispatches `qD` outside the
apparent-power disk `pD ^ 2 + qD ^ 2 ≤ sDR ^ 2` even when `|pD| > sDR` would make totalized
`Real.sqrt (sDR ^ 2 - pD ^ 2)` evaluate to `0`. -/
theorem not_isVVCInverterFeasible_of_abs_gt {sDR pD : ℝ} (hp : sDR < |pD|) (qD : ℝ) :
    ¬ IsVVCInverterFeasible sDR pD qD := fun h ↦ not_lt_of_ge h.2.1 hp

end BenchmarkWitnesses

end Papers.arxiv_2109_01208
