module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.EquilibriaClassification
public import PaperLib.Dynamics.Flow.PoincareSection
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Data.Set.Prod
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Phase-Space Regions, Energy Shell, Poincaré Section, and Saddle Ensemble

This module formalizes the configuration-space boxes around the reactant, product, intermediate,
and index-2 saddle equilibria, their topological closedness and pairwise disjointness, the
five-dimensional constant-energy shell, the two-dimensional Poincaré section `Σ_{X_s P_s}^+` with
its bridge to `Dynamics.poincareSection` and `Dynamics.IsPosTransverseTo`, and the initial
index-2 saddle ensemble under standard Lean axioms.

## Main declarations

- `reactantBox`, `productBox`, `intermediateBox1`, `intermediateBox2`, `saddleBox`: the five
  configuration-space rectangles in `(X_s, X_a)`, with closedness, equilibrium center membership,
  and pairwise disjointness theorems (including unconditional `benchmark_boxes_pairwiseDisjoint`).
- `InReactantRegion`, `InProductRegion`, `InIntermediateRegion`, `InSaddleRegion`: phase-space
  region membership predicates, mutual exclusion lemmas, and trajectory closedness lemmas.
- `energyShell`, `poincareSectionPlus`, `sectionLift`: the 5D energy shell, the 2D Poincaré
  section `Σ_{X_s P_s}^+`, explicit lift maps, and benchmark nonemptiness at `(-1, 0)`.
- `xaCoordCLM`, `yCoordCLM`, `pyCoordCLM`, `vectorField3DVec`,
  `mem_poincareSectionPlus_iff_isPosTransverseTo`, `poincareSectionPlus_crossing`: canonical
  bridge to `PaperLib.Dynamics.Flow.PoincareSection`.
- `InSaddleEnsemble`, `saddleEnsemble_nonempty`, `benchmark_saddleEnsemble_nonempty`: the initial
  index-2 saddle ensemble on the energy shell.

## Source correspondence

- `manuscript.tex`, Section 3.1 (`subsect:compdetails`),
  Section 3.4 (`subsect:LD_delaytime`, Eq. `eqn:2dsection_3dof`), and Fig. `fig:2Dpes`.
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

open scoped Topology

/-! ### Configuration-Space Boxes, Closedness, and Phase-Space Regions -/

/-- Reactant configuration box centered at `(-ΔX_s, 0)` with half-widths
`(0.1 ΔX_s, 0.15)` in `(X_s, X_a)`. -/
def reactantBox (p : DptParameters) : Set (ℝ × ℝ) :=
  Set.Icc (-p.deltaXs - 0.1 * p.deltaXs) (-p.deltaXs + 0.1 * p.deltaXs) ×ˢ Set.Icc (-0.15) 0.15

theorem reactantBox_def (p : DptParameters) :
    reactantBox p =
      Set.Icc (-p.deltaXs - 0.1 * p.deltaXs) (-p.deltaXs + 0.1 * p.deltaXs) ×ˢ
        Set.Icc (-0.15) 0.15 := by
  cases p; unfold reactantBox; rfl

@[simp]
theorem mem_reactantBox_iff (p : DptParameters) (q : ℝ × ℝ) :
    q ∈ reactantBox p ↔
      (-p.deltaXs - 0.1 * p.deltaXs ≤ q.1 ∧ q.1 ≤ -p.deltaXs + 0.1 * p.deltaXs) ∧
        (-0.15 ≤ q.2 ∧ q.2 ≤ 0.15) := by
  rw [reactantBox_def p, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

theorem isClosed_reactantBox (p : DptParameters) : IsClosed (reactantBox p) := by
  rw [reactantBox_def p]
  exact isClosed_Icc.prod isClosed_Icc

/-- Product configuration box centered at `(ΔX_s, 0)` with half-widths
`(0.1 ΔX_s, 0.15)` in `(X_s, X_a)`. -/
def productBox (p : DptParameters) : Set (ℝ × ℝ) :=
  Set.Icc (p.deltaXs - 0.1 * p.deltaXs) (p.deltaXs + 0.1 * p.deltaXs) ×ˢ Set.Icc (-0.15) 0.15

theorem productBox_def (p : DptParameters) :
    productBox p =
      Set.Icc (p.deltaXs - 0.1 * p.deltaXs) (p.deltaXs + 0.1 * p.deltaXs) ×ˢ
        Set.Icc (-0.15) 0.15 := by
  cases p; unfold productBox; rfl

@[simp]
theorem mem_productBox_iff (p : DptParameters) (q : ℝ × ℝ) :
    q ∈ productBox p ↔
      (p.deltaXs - 0.1 * p.deltaXs ≤ q.1 ∧ q.1 ≤ p.deltaXs + 0.1 * p.deltaXs) ∧
        (-0.15 ≤ q.2 ∧ q.2 ≤ 0.15) := by
  rw [productBox_def p, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

theorem isClosed_productBox (p : DptParameters) : IsClosed (productBox p) := by
  rw [productBox_def p]
  exact isClosed_Icc.prod isClosed_Icc

/-- First intermediate configuration box centered at `(0, ΔX_a)` with half-widths
`(0.40, 0.33 ΔX_a)` in `(X_s, X_a)`. -/
def intermediateBox1 (p : DptParameters) : Set (ℝ × ℝ) :=
  Set.Icc (-0.40) 0.40 ×ˢ Set.Icc (p.deltaXa - 0.33 * p.deltaXa) (p.deltaXa + 0.33 * p.deltaXa)

theorem intermediateBox1_def (p : DptParameters) :
    intermediateBox1 p =
      Set.Icc (-0.40) 0.40 ×ˢ
        Set.Icc (p.deltaXa - 0.33 * p.deltaXa) (p.deltaXa + 0.33 * p.deltaXa) := by
  cases p; unfold intermediateBox1; rfl

@[simp]
theorem mem_intermediateBox1_iff (p : DptParameters) (q : ℝ × ℝ) :
    q ∈ intermediateBox1 p ↔
      (-0.40 ≤ q.1 ∧ q.1 ≤ 0.40) ∧
        (p.deltaXa - 0.33 * p.deltaXa ≤ q.2 ∧ q.2 ≤ p.deltaXa + 0.33 * p.deltaXa) := by
  rw [intermediateBox1_def p, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

theorem isClosed_intermediateBox1 (p : DptParameters) : IsClosed (intermediateBox1 p) := by
  rw [intermediateBox1_def p]
  exact isClosed_Icc.prod isClosed_Icc

/-- Second intermediate configuration box centered at `(0, -ΔX_a)` with half-widths
`(0.40, 0.33 ΔX_a)` in `(X_s, X_a)`. -/
def intermediateBox2 (p : DptParameters) : Set (ℝ × ℝ) :=
  Set.Icc (-0.40) 0.40 ×ˢ Set.Icc (-p.deltaXa - 0.33 * p.deltaXa) (-p.deltaXa + 0.33 * p.deltaXa)

theorem intermediateBox2_def (p : DptParameters) :
    intermediateBox2 p =
      Set.Icc (-0.40) 0.40 ×ˢ
        Set.Icc (-p.deltaXa - 0.33 * p.deltaXa) (-p.deltaXa + 0.33 * p.deltaXa) := by
  cases p; unfold intermediateBox2; rfl

@[simp]
theorem mem_intermediateBox2_iff (p : DptParameters) (q : ℝ × ℝ) :
    q ∈ intermediateBox2 p ↔
      (-0.40 ≤ q.1 ∧ q.1 ≤ 0.40) ∧
        (-p.deltaXa - 0.33 * p.deltaXa ≤ q.2 ∧ q.2 ≤ -p.deltaXa + 0.33 * p.deltaXa) := by
  rw [intermediateBox2_def p, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

theorem isClosed_intermediateBox2 (p : DptParameters) : IsClosed (intermediateBox2 p) := by
  rw [intermediateBox2_def p]
  exact isClosed_Icc.prod isClosed_Icc

/-- Index-2 saddle configuration box centered at `(0, 0)` with half-widths `(0.05, 0.05)`. -/
def saddleBox : Set (ℝ × ℝ) :=
  Set.Icc (-0.05) 0.05 ×ˢ Set.Icc (-0.05) 0.05

theorem saddleBox_def :
    saddleBox = Set.Icc (-0.05) 0.05 ×ˢ Set.Icc (-0.05) 0.05 := by
  unfold saddleBox; rfl

@[simp]
theorem mem_saddleBox_iff (q : ℝ × ℝ) :
    q ∈ saddleBox ↔ (-0.05 ≤ q.1 ∧ q.1 ≤ 0.05) ∧ (-0.05 ≤ q.2 ∧ q.2 ≤ 0.05) := by
  rw [saddleBox_def, Set.mem_prod, Set.mem_Icc, Set.mem_Icc]

theorem isClosed_saddleBox : IsClosed saddleBox := by
  rw [saddleBox_def]
  exact isClosed_Icc.prod isClosed_Icc

/-- Phase-space membership in the reactant region `R`. -/
def InReactantRegion (p : DptParameters) (z : PhasePoint) : Prop :=
  (z.Xs, z.Xa) ∈ reactantBox p

@[simp]
theorem inReactantRegion_iff (p : DptParameters) (z : PhasePoint) :
    InReactantRegion p z ↔ (z.Xs, z.Xa) ∈ reactantBox p := by
  cases p; cases z; unfold InReactantRegion; exact Iff.rfl

/-- Phase-space membership in the product region `P`. -/
def InProductRegion (p : DptParameters) (z : PhasePoint) : Prop :=
  (z.Xs, z.Xa) ∈ productBox p

@[simp]
theorem inProductRegion_iff (p : DptParameters) (z : PhasePoint) :
    InProductRegion p z ↔ (z.Xs, z.Xa) ∈ productBox p := by
  cases p; cases z; unfold InProductRegion; exact Iff.rfl

/-- Phase-space membership in the union `I_1 ∪ I_2` of the two intermediate regions. -/
def InIntermediateRegion (p : DptParameters) (z : PhasePoint) : Prop :=
  (z.Xs, z.Xa) ∈ intermediateBox1 p ∨ (z.Xs, z.Xa) ∈ intermediateBox2 p

@[simp]
theorem inIntermediateRegion_iff (p : DptParameters) (z : PhasePoint) :
    InIntermediateRegion p z ↔
      (z.Xs, z.Xa) ∈ intermediateBox1 p ∨ (z.Xs, z.Xa) ∈ intermediateBox2 p := by
  cases p; cases z; unfold InIntermediateRegion; exact Iff.rfl

/-- Phase-space membership in the index-2 saddle region. -/
def InSaddleRegion (z : PhasePoint) : Prop :=
  (z.Xs, z.Xa) ∈ saddleBox

@[simp]
theorem inSaddleRegion_iff (z : PhasePoint) :
    InSaddleRegion z ↔ (z.Xs, z.Xa) ∈ saddleBox := by
  cases z; unfold InSaddleRegion; exact Iff.rfl

/-! #### Trajectory Coordinate Continuity and Entry-Set Closedness -/

theorem continuous_phasePoint_Xs_of_continuous {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    Continuous (fun t ↦ (γ t).Xs) := by
  have hc : Continuous (fun t ↦ phasePointEquiv (γ t) 0) := (continuous_apply 0).comp hγ
  simpa only [phasePointEquiv_apply_zero] using hc

theorem continuous_phasePoint_Xa_of_continuous {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    Continuous (fun t ↦ (γ t).Xa) := by
  have hc : Continuous (fun t ↦ phasePointEquiv (γ t) 1) := (continuous_apply 1).comp hγ
  simpa only [phasePointEquiv_apply_one] using hc

private theorem continuous_phasePoint_XsXa {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    Continuous (fun t ↦ ((γ t).Xs, (γ t).Xa)) :=
  (continuous_phasePoint_Xs_of_continuous hγ).prodMk
    (continuous_phasePoint_Xa_of_continuous hγ)

theorem isClosed_nonneg_inReactantRegion (p : DptParameters) {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    IsClosed { t : ℝ | 0 ≤ t ∧ InReactantRegion p (γ t) } := by
  simp only [inReactantRegion_iff]
  exact isClosed_Ici.inter ((isClosed_reactantBox p).preimage (continuous_phasePoint_XsXa hγ))

theorem isClosed_nonneg_inProductRegion (p : DptParameters) {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    IsClosed { t : ℝ | 0 ≤ t ∧ InProductRegion p (γ t) } := by
  simp only [inProductRegion_iff]
  exact isClosed_Ici.inter ((isClosed_productBox p).preimage (continuous_phasePoint_XsXa hγ))

theorem isClosed_nonneg_inIntermediateRegion (p : DptParameters) {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    IsClosed { t : ℝ | 0 ≤ t ∧ InIntermediateRegion p (γ t) } := by
  simp only [inIntermediateRegion_iff]
  have h1 := (isClosed_intermediateBox1 p).preimage (continuous_phasePoint_XsXa hγ)
  have h2 := (isClosed_intermediateBox2 p).preimage (continuous_phasePoint_XsXa hγ)
  exact isClosed_Ici.inter (h1.union h2)

theorem isClosed_nonneg_inSaddleRegion {γ : ℝ → PhasePoint}
    (hγ : Continuous (fun t ↦ phasePointEquiv (γ t))) :
    IsClosed { t : ℝ | 0 ≤ t ∧ InSaddleRegion (γ t) } := by
  simp only [inSaddleRegion_iff]
  exact isClosed_Ici.inter (isClosed_saddleBox.preimage (continuous_phasePoint_XsXa hγ))

/-! #### Equilibrium Center Membership and Pairwise Disjointness -/

/-- The reactant minimum `(-ΔX_s, 0)` lies in `reactantBox p` for admissible parameters. -/
theorem reactantCenter_mem_reactantBox {p : DptParameters} (ha : p.IsAdmissible) :
    (-p.deltaXs, 0) ∈ reactantBox p := by
  have hxs := ha.deltaXs_pos
  rw [mem_reactantBox_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The product minimum `(ΔX_s, 0)` lies in `productBox p` for admissible parameters. -/
theorem productCenter_mem_productBox {p : DptParameters} (ha : p.IsAdmissible) :
    (p.deltaXs, 0) ∈ productBox p := by
  have hxs := ha.deltaXs_pos
  rw [mem_productBox_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The first intermediate minimum `(0, ΔX_a)` lies in `intermediateBox1 p` for admissible
parameters. -/
theorem intermediateCenter1_mem_intermediateBox1 {p : DptParameters} (ha : p.IsAdmissible) :
    (0, p.deltaXa) ∈ intermediateBox1 p := by
  have hxa := ha.deltaXa_pos
  rw [mem_intermediateBox1_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The second intermediate minimum `(0, -ΔX_a)` lies in `intermediateBox2 p` for admissible
parameters. -/
theorem intermediateCenter2_mem_intermediateBox2 {p : DptParameters} (ha : p.IsAdmissible) :
    (0, -p.deltaXa) ∈ intermediateBox2 p := by
  have hxa := ha.deltaXa_pos
  rw [mem_intermediateBox2_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The index-2 saddle `(0, 0)` lies in `saddleBox`. -/
theorem saddleCenter_mem_saddleBox : (0, 0) ∈ saddleBox := by
  rw [mem_saddleBox_iff]
  norm_num

/-- The reactant equilibrium `reactantMin p` lies in `InReactantRegion p`. -/
theorem reactantMin_inReactantRegion {p : DptParameters} (ha : p.IsAdmissible) :
    InReactantRegion p (reactantMin p) := by
  rw [inReactantRegion_iff, reactantMin_def]
  exact reactantCenter_mem_reactantBox ha

/-- The product equilibrium `productMin p` lies in `InProductRegion p`. -/
theorem productMin_inProductRegion {p : DptParameters} (ha : p.IsAdmissible) :
    InProductRegion p (productMin p) := by
  rw [inProductRegion_iff, productMin_def]
  exact productCenter_mem_productBox ha

/-- The first intermediate equilibrium `intermediateMin1 p` lies in `InIntermediateRegion p`. -/
theorem intermediateMin1_inIntermediateRegion {p : DptParameters} (ha : p.IsAdmissible) :
    InIntermediateRegion p (intermediateMin1 p) := by
  rw [inIntermediateRegion_iff, intermediateMin1_def]
  exact Or.inl (intermediateCenter1_mem_intermediateBox1 ha)

/-- The second intermediate equilibrium `intermediateMin2 p` lies in `InIntermediateRegion p`. -/
theorem intermediateMin2_inIntermediateRegion {p : DptParameters} (ha : p.IsAdmissible) :
    InIntermediateRegion p (intermediateMin2 p) := by
  rw [inIntermediateRegion_iff, intermediateMin2_def]
  exact Or.inr (intermediateCenter2_mem_intermediateBox2 ha)

/-- The index-2 saddle equilibrium `index2Saddle p` lies in `InSaddleRegion`. -/
theorem index2Saddle_inSaddleRegion (p : DptParameters) :
    InSaddleRegion (index2Saddle p) := by
  rw [inSaddleRegion_iff, index2Saddle_def p]
  exact saddleCenter_mem_saddleBox

theorem disjoint_reactantBox_productBox {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (reactantBox p) (productBox p) := by
  rw [Set.disjoint_left]
  intro q hR hP
  rw [mem_reactantBox_iff] at hR; rw [mem_productBox_iff] at hP; linarith [hR.1.2, hP.1.1]

theorem disjoint_reactantBox_intermediateBox1 {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (reactantBox p) (intermediateBox1 p) := by
  rw [Set.disjoint_left]
  intro q hR hI
  rw [mem_reactantBox_iff] at hR; rw [mem_intermediateBox1_iff] at hI; linarith [hR.1.2, hI.1.1]

theorem disjoint_reactantBox_intermediateBox2 {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (reactantBox p) (intermediateBox2 p) := by
  rw [Set.disjoint_left]
  intro q hR hI
  rw [mem_reactantBox_iff] at hR; rw [mem_intermediateBox2_iff] at hI; linarith [hR.1.2, hI.1.1]

theorem disjoint_reactantBox_saddleBox {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (reactantBox p) saddleBox := by
  rw [Set.disjoint_left]
  intro q hR hS
  rw [mem_reactantBox_iff] at hR; rw [mem_saddleBox_iff] at hS; linarith [hR.1.2, hS.1.1]

theorem disjoint_productBox_intermediateBox1 {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (productBox p) (intermediateBox1 p) := by
  rw [Set.disjoint_left]
  intro q hP hI
  rw [mem_productBox_iff] at hP; rw [mem_intermediateBox1_iff] at hI; linarith [hP.1.1, hI.1.2]

theorem disjoint_productBox_intermediateBox2 {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (productBox p) (intermediateBox2 p) := by
  rw [Set.disjoint_left]
  intro q hP hI
  rw [mem_productBox_iff] at hP; rw [mem_intermediateBox2_iff] at hI; linarith [hP.1.1, hI.1.2]

theorem disjoint_productBox_saddleBox {p : DptParameters} (hxs : 0.40 < 0.9 * p.deltaXs) :
    Disjoint (productBox p) saddleBox := by
  rw [Set.disjoint_left]
  intro q hP hS
  rw [mem_productBox_iff] at hP; rw [mem_saddleBox_iff] at hS; linarith [hP.1.1, hS.1.2]

theorem disjoint_intermediateBox1_intermediateBox2 {p : DptParameters}
    (hxa : 0.15 < 0.67 * p.deltaXa) :
    Disjoint (intermediateBox1 p) (intermediateBox2 p) := by
  rw [Set.disjoint_left]
  intro q h1 h2
  rw [mem_intermediateBox1_iff] at h1
  rw [mem_intermediateBox2_iff] at h2
  linarith [h1.2.1, h2.2.2]

theorem disjoint_intermediateBox1_saddleBox {p : DptParameters} (hxa : 0.15 < 0.67 * p.deltaXa) :
    Disjoint (intermediateBox1 p) saddleBox := by
  rw [Set.disjoint_left]
  intro q h1 hS
  rw [mem_intermediateBox1_iff] at h1
  rw [mem_saddleBox_iff] at hS
  linarith [h1.2.1, hS.2.2]

theorem disjoint_intermediateBox2_saddleBox {p : DptParameters} (hxa : 0.15 < 0.67 * p.deltaXa) :
    Disjoint (intermediateBox2 p) saddleBox := by
  rw [Set.disjoint_left]
  intro q h2 hS
  rw [mem_intermediateBox2_iff] at h2
  rw [mem_saddleBox_iff] at hS
  linarith [h2.2.2, hS.2.1]

/-- All five configuration-space boxes (`R`, `P`, `I_1`, `I_2`, and the index-2 saddle box) are
pairwise disjoint whenever `0.40 < 0.9 * ΔX_s` and `0.15 < 0.67 * ΔX_a`. -/
theorem boxes_pairwiseDisjoint {p : DptParameters}
    (hsep : 0.40 < 0.9 * p.deltaXs ∧ 0.15 < 0.67 * p.deltaXa) :
    Disjoint (reactantBox p) (productBox p) ∧
      Disjoint (reactantBox p) (intermediateBox1 p) ∧
      Disjoint (reactantBox p) (intermediateBox2 p) ∧
      Disjoint (reactantBox p) saddleBox ∧
      Disjoint (productBox p) (intermediateBox1 p) ∧
      Disjoint (productBox p) (intermediateBox2 p) ∧
      Disjoint (productBox p) saddleBox ∧
      Disjoint (intermediateBox1 p) (intermediateBox2 p) ∧
      Disjoint (intermediateBox1 p) saddleBox ∧
      Disjoint (intermediateBox2 p) saddleBox :=
  ⟨disjoint_reactantBox_productBox hsep.1,
    disjoint_reactantBox_intermediateBox1 hsep.1,
    disjoint_reactantBox_intermediateBox2 hsep.1,
    disjoint_reactantBox_saddleBox hsep.1,
    disjoint_productBox_intermediateBox1 hsep.1,
    disjoint_productBox_intermediateBox2 hsep.1,
    disjoint_productBox_saddleBox hsep.1,
    disjoint_intermediateBox1_intermediateBox2 hsep.2,
    disjoint_intermediateBox1_saddleBox hsep.2,
    disjoint_intermediateBox2_saddleBox hsep.2⟩

/-- Admissible parameters with total mass `M ≥ 1` satisfy the strict box-separation thresholds
`0.40 < 0.9 * ΔX_s` and `0.15 < 0.67 * ΔX_a`. -/
theorem boxSeparation_of_isAdmissible {p : DptParameters} (ha : p.IsAdmissible)
    (hM : 1 ≤ p.totalMass) :
    0.40 < 0.9 * p.deltaXs ∧ 0.15 < 0.67 * p.deltaXa := by
  rw [DptParameters.isAdmissible_iff] at ha
  rcases ha with ⟨_, _, hG_pos, hG_half, hD_abs, _⟩
  have hD := abs_lt.mp hD_abs
  have h1D_pos : 0 < 1 - p.D := by linarith
  have h1D_lt2 : 1 - p.D < 2 := by linarith
  constructor
  · have h49 : (4 / 9 : ℝ) = Real.sqrt ((4 / 9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    have hlt : (4 / 9 : ℝ) ^ 2 < p.totalMass * (1 + p.G) / (1 - p.D) := by
      rw [lt_div_iff₀ h1D_pos]; nlinarith
    have hsqrt : (4 / 9 : ℝ) < p.deltaXs := by
      rw [h49, DptParameters.deltaXs_eq]; exact Real.sqrt_lt_sqrt (by norm_num) hlt
    linarith
  · have h1567 : (15 / 67 : ℝ) = Real.sqrt ((15 / 67 : ℝ) ^ 2) :=
      (Real.sqrt_sq (by norm_num)).symm
    have hlt : (15 / 67 : ℝ) ^ 2 < p.totalMass * (1 - p.G) / (1 - p.D) := by
      rw [lt_div_iff₀ h1D_pos]; nlinarith
    have hsqrt : (15 / 67 : ℝ) < p.deltaXa := by
      rw [h1567, DptParameters.deltaXa_eq]; exact Real.sqrt_lt_sqrt (by norm_num) hlt
    linarith

/-- Pairwise disjointness of all five configuration-space boxes for admissible parameters with
`1 ≤ M`. -/
theorem boxes_pairwiseDisjoint_of_isAdmissible {p : DptParameters} (ha : p.IsAdmissible)
    (hM : 1 ≤ p.totalMass) :
    Disjoint (reactantBox p) (productBox p) ∧
      Disjoint (reactantBox p) (intermediateBox1 p) ∧
      Disjoint (reactantBox p) (intermediateBox2 p) ∧
      Disjoint (reactantBox p) saddleBox ∧
      Disjoint (productBox p) (intermediateBox1 p) ∧
      Disjoint (productBox p) (intermediateBox2 p) ∧
      Disjoint (productBox p) saddleBox ∧
      Disjoint (intermediateBox1 p) (intermediateBox2 p) ∧
      Disjoint (intermediateBox1 p) saddleBox ∧
      Disjoint (intermediateBox2 p) saddleBox :=
  boxes_pairwiseDisjoint (boxSeparation_of_isAdmissible ha hM)

/-- Pairwise disjointness of all five configuration-space boxes at `benchmarkParameters`
(`M = 2 ≥ 1`). -/
theorem benchmark_boxes_pairwiseDisjoint :
    Disjoint (reactantBox benchmarkParameters) (productBox benchmarkParameters) ∧
      Disjoint (reactantBox benchmarkParameters) (intermediateBox1 benchmarkParameters) ∧
      Disjoint (reactantBox benchmarkParameters) (intermediateBox2 benchmarkParameters) ∧
      Disjoint (reactantBox benchmarkParameters) saddleBox ∧
      Disjoint (productBox benchmarkParameters) (intermediateBox1 benchmarkParameters) ∧
      Disjoint (productBox benchmarkParameters) (intermediateBox2 benchmarkParameters) ∧
      Disjoint (productBox benchmarkParameters) saddleBox ∧
      Disjoint (intermediateBox1 benchmarkParameters) (intermediateBox2 benchmarkParameters) ∧
      Disjoint (intermediateBox1 benchmarkParameters) saddleBox ∧
      Disjoint (intermediateBox2 benchmarkParameters) saddleBox := by
  have hM : 1 ≤ benchmarkParameters.totalMass := by
    simp only [DptParameters.totalMass_eq, benchmarkParameters_m1, benchmarkParameters_m2]
    norm_num
  exact boxes_pairwiseDisjoint_of_isAdmissible benchmarkParameters_isAdmissible hM

theorem not_inProductRegion_of_inReactantRegion {p : DptParameters}
    (hxs : 0.40 < 0.9 * p.deltaXs) {z : PhasePoint} (hR : InReactantRegion p z) :
    ¬ InProductRegion p z := by
  rw [inReactantRegion_iff] at hR; rw [inProductRegion_iff]
  exact Set.disjoint_left.mp (disjoint_reactantBox_productBox hxs) hR

theorem not_inIntermediateRegion_of_inReactantRegion {p : DptParameters}
    (hxs : 0.40 < 0.9 * p.deltaXs) {z : PhasePoint} (hR : InReactantRegion p z) :
    ¬ InIntermediateRegion p z := by
  rw [inReactantRegion_iff] at hR; rw [inIntermediateRegion_iff]
  rintro (h1 | h2)
  · exact Set.disjoint_left.mp (disjoint_reactantBox_intermediateBox1 hxs) hR h1
  · exact Set.disjoint_left.mp (disjoint_reactantBox_intermediateBox2 hxs) hR h2

theorem not_inIntermediateRegion_of_inProductRegion {p : DptParameters}
    (hxs : 0.40 < 0.9 * p.deltaXs) {z : PhasePoint} (hP : InProductRegion p z) :
    ¬ InIntermediateRegion p z := by
  rw [inProductRegion_iff] at hP; rw [inIntermediateRegion_iff]
  rintro (h1 | h2)
  · exact Set.disjoint_left.mp (disjoint_productBox_intermediateBox1 hxs) hP h1
  · exact Set.disjoint_left.mp (disjoint_productBox_intermediateBox2 hxs) hP h2

theorem not_inSaddleRegion_of_inReactantRegion {p : DptParameters}
    (hxs : 0.40 < 0.9 * p.deltaXs) {z : PhasePoint} (hR : InReactantRegion p z) :
    ¬ InSaddleRegion z := by
  rw [inReactantRegion_iff] at hR; rw [inSaddleRegion_iff]
  exact Set.disjoint_left.mp (disjoint_reactantBox_saddleBox hxs) hR

theorem not_inSaddleRegion_of_inProductRegion {p : DptParameters}
    (hxs : 0.40 < 0.9 * p.deltaXs) {z : PhasePoint} (hP : InProductRegion p z) :
    ¬ InSaddleRegion z := by
  rw [inProductRegion_iff] at hP; rw [inSaddleRegion_iff]
  exact Set.disjoint_left.mp (disjoint_productBox_saddleBox hxs) hP

theorem not_inSaddleRegion_of_inIntermediateRegion {p : DptParameters}
    (hxa : 0.15 < 0.67 * p.deltaXa) {z : PhasePoint} (hI : InIntermediateRegion p z) :
    ¬ InSaddleRegion z := by
  rw [inIntermediateRegion_iff] at hI; rw [inSaddleRegion_iff]
  rcases hI with h1 | h2
  · exact Set.disjoint_left.mp (disjoint_intermediateBox1_saddleBox hxa) h1
  · exact Set.disjoint_left.mp (disjoint_intermediateBox2_saddleBox hxa) h2

/-! ### Five-Dimensional Energy Shell and Two-Dimensional Poincaré Section -/

/-- Five-dimensional constant-energy surface `{ z | H(z) = E }` in six-dimensional phase space. -/
def energyShell (p : DptParameters) (E : ℝ) : Set PhasePoint :=
  { z | ham3D p z = E }

theorem energyShell_def (p : DptParameters) (E : ℝ) :
    energyShell p E = { z | ham3D p z = E } := by
  cases p; unfold energyShell; rfl

@[simp]
theorem mem_energyShell_iff (p : DptParameters) (E : ℝ) (z : PhasePoint) :
    z ∈ energyShell p E ↔ ham3D p z = E := by
  cases z; rw [energyShell_def p, Set.mem_ofPred_eq]

/-- Two-dimensional Poincaré surface of section `Σ_{X_s P_s}^+` on the symmetric-mass energy
shell `H = E`, defined by `X_a = 0`, `Y = 0`, `P_y = 0`, and `Ẋ_a = P_a + (δm / M) P_s > 0`
(Eq. `eqn:2dsection_3dof` and Eq. (B.1); under the paper's standing assumption `m_1 = m_2`,
`δm = 0` so `Ẋ_a = P_a > 0`). -/
def poincareSectionPlus (p : DptParameters) (E : ℝ) : Set PhasePoint :=
  { z | ham3D p z = E ∧ z.Xa = 0 ∧ z.Y = 0 ∧ z.Py = 0 ∧
      0 < z.Pa + (p.massDiff / p.totalMass) * z.Ps }

theorem poincareSectionPlus_def (p : DptParameters) (E : ℝ) :
    poincareSectionPlus p E =
      { z | ham3D p z = E ∧ z.Xa = 0 ∧ z.Y = 0 ∧ z.Py = 0 ∧
          0 < z.Pa + (p.massDiff / p.totalMass) * z.Ps } := by
  cases p; unfold poincareSectionPlus; rfl

@[simp]
theorem mem_poincareSectionPlus_iff (p : DptParameters) (E : ℝ) (z : PhasePoint) :
    z ∈ poincareSectionPlus p E ↔
      ham3D p z = E ∧ z.Xa = 0 ∧ z.Y = 0 ∧ z.Py = 0 ∧
        0 < z.Pa + (p.massDiff / p.totalMass) * z.Ps := by
  cases z; rw [poincareSectionPlus_def p, Set.mem_ofPred_eq]

/-- Under the paper's standing symmetric-mass condition `m_1 = m_2` (`δm = 0`), membership in
`poincareSectionPlus p E` simplifies to `ham3D p z = E`, `X_a = 0`, `Y = 0`, `P_y = 0`, and
`0 < P_a`. -/
theorem mem_poincareSectionPlus_iff_of_isSymmetricMass {p : DptParameters}
    (hs : p.IsSymmetricMass) (E : ℝ) (z : PhasePoint) :
    z ∈ poincareSectionPlus p E ↔
      ham3D p z = E ∧ z.Xa = 0 ∧ z.Y = 0 ∧ z.Py = 0 ∧ 0 < z.Pa := by
  rw [mem_poincareSectionPlus_iff p E z, hs.massDiff_eq_zero]
  simp

/-- The Poincaré section `Σ_{X_s P_s}^+` is contained in the constant-energy shell `H = E`. -/
theorem poincareSectionPlus_subset_energyShell (p : DptParameters) (E : ℝ) :
    poincareSectionPlus p E ⊆ energyShell p E := by
  intro z hz
  rw [mem_poincareSectionPlus_iff p E z] at hz
  rw [mem_energyShell_iff p E z]
  exact hz.1

/-- The potential energy `V(0, 0, 0)` at the index-2 saddle equals `1` for every parameter
choice. -/
theorem potential3D_origin (p : DptParameters) : potential3D p 0 0 0 = 1 := by
  simp only [potential3D_def, potential2D_def, DptParameters.energyShift_eq]
  ring

/-- Canonical lift of `(X_s, P_s)` onto the positive Poincaré section `Σ_{X_s P_s}^+` at energy
`E` via `P_a = √(2 (E - P_s^2 / 2 - V(X_s, 0, 0)))`. -/
def sectionLift (p : DptParameters) (E Xs Ps : ℝ) : PhasePoint :=
  ⟨Xs, 0, 0, Ps, Real.sqrt (2 * (E - Ps ^ 2 / 2 - potential3D p Xs 0 0)), 0⟩

theorem sectionLift_def (p : DptParameters) (E Xs Ps : ℝ) :
    sectionLift p E Xs Ps =
      ⟨Xs, 0, 0, Ps, Real.sqrt (2 * (E - Ps ^ 2 / 2 - potential3D p Xs 0 0)), 0⟩ := by
  cases p; unfold sectionLift; rfl

/-- For symmetric proton masses (`δm = 0`), whenever `(X_s, P_s)` lies strictly inside the
energetically allowed region `P_s^2 / 2 + V(X_s, 0, 0) < E`, its lift `sectionLift p E Xs Ps`
belongs to `poincareSectionPlus p E`. -/
theorem sectionLift_mem_poincareSectionPlus {p : DptParameters} {E Xs Ps : ℝ}
    (hs : p.IsSymmetricMass) (hE : Ps ^ 2 / 2 + potential3D p Xs 0 0 < E) :
    sectionLift p E Xs Ps ∈ poincareSectionPlus p E := by
  rw [sectionLift_def, mem_poincareSectionPlus_iff]
  have hrem : 0 < 2 * (E - Ps ^ 2 / 2 - potential3D p Xs 0 0) := by linarith
  have hsq : Real.sqrt (2 * (E - Ps ^ 2 / 2 - potential3D p Xs 0 0)) ^ 2 =
      2 * (E - Ps ^ 2 / 2 - potential3D p Xs 0 0) := Real.sq_sqrt (le_of_lt hrem)
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · simp only [ham3D_def, hsq]
    ring
  · rw [hs.massDiff_eq_zero]
    simpa using Real.sqrt_pos.mpr hrem

/-- Concrete inhabitation of `poincareSectionPlus benchmarkParameters (11 / 10)` at `(X_s, P_s) =
(0, 0)`. -/
theorem benchmark_poincareSectionPlus_nonempty :
    (poincareSectionPlus benchmarkParameters (11 / 10)).Nonempty := by
  refine ⟨sectionLift benchmarkParameters (11 / 10) 0 0, ?_⟩
  refine sectionLift_mem_poincareSectionPlus benchmarkParameters_isSymmetricMass ?_
  rw [potential3D_origin]
  norm_num

/-- Exact value `V(-1, 0, 0) = 41 / 80` at the benchmark parameters. -/
theorem potential3D_benchmark_neg_one :
    potential3D benchmarkParameters (-1) 0 0 = 41 / 80 := by
  have ha := benchmarkParameters_isAdmissible
  have hxs4 : benchmarkParameters.deltaXs ^ 4 = (benchmarkParameters.deltaXs ^ 2) ^ 2 := by ring
  have hxa4 : benchmarkParameters.deltaXa ^ 4 = (benchmarkParameters.deltaXa ^ 2) ^ 2 := by ring
  simp only [potential3D_def, potential2D_def, DptParameters.energyShift_eq,
    DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq, hxs4, hxa4, ha.deltaXs_sq,
    ha.deltaXa_sq, DptParameters.totalMass_eq]
  simp only [benchmarkParameters_m1, benchmarkParameters_m2, benchmarkParameters_G,
    benchmarkParameters_D, benchmarkParameters_ωY, benchmarkParameters_lam,
    benchmarkParameters_lam']
  norm_num

/-- At `(X_s, P_s) = (-1, 0)` and `E = 1.1`, `sectionLift benchmarkParameters (11 / 10) (-1) 0`
belongs to `poincareSectionPlus benchmarkParameters (11 / 10)`. -/
theorem benchmark_sectionLift_neg_one_mem :
    sectionLift benchmarkParameters (11 / 10) (-1) 0 ∈
      poincareSectionPlus benchmarkParameters (11 / 10) := by
  refine sectionLift_mem_poincareSectionPlus benchmarkParameters_isSymmetricMass ?_
  rw [potential3D_benchmark_neg_one]
  norm_num

/-! ### Canonical `PaperLib.Dynamics.Flow.PoincareSection` Bridge -/

/-- Continuous linear coordinate functional `v ↦ v 1` extracting `X_a` on `Fin 6 → ℝ`. -/
def xaCoordCLM : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1

@[simp]
theorem xaCoordCLM_apply (v : Fin 6 → ℝ) : xaCoordCLM v = v 1 := by
  unfold xaCoordCLM; rfl

/-- Continuous linear coordinate functional `v ↦ v 2` extracting `Y` on `Fin 6 → ℝ`. -/
def yCoordCLM : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2

@[simp]
theorem yCoordCLM_apply (v : Fin 6 → ℝ) : yCoordCLM v = v 2 := by
  unfold yCoordCLM; rfl

/-- Continuous linear coordinate functional `v ↦ v 5` extracting `P_y` on `Fin 6 → ℝ`. -/
def pyCoordCLM : (Fin 6 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5

@[simp]
theorem pyCoordCLM_apply (v : Fin 6 → ℝ) : pyCoordCLM v = v 5 := by
  unfold pyCoordCLM; rfl

/-- Transport of `vectorField3D p` to `Fin 6 → ℝ` via `phasePointEquiv`. -/
def vectorField3DVec (p : DptParameters) (v : Fin 6 → ℝ) : Fin 6 → ℝ :=
  phasePointEquiv (vectorField3D p (phasePointEquiv.symm v))

theorem vectorField3DVec_def (p : DptParameters) (v : Fin 6 → ℝ) :
    vectorField3DVec p v = phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) := by
  cases p; unfold vectorField3DVec; rfl

@[simp]
theorem vectorField3DVec_phasePointEquiv (p : DptParameters) (z : PhasePoint) :
    vectorField3DVec p (phasePointEquiv z) = phasePointEquiv (vectorField3D p z) := by
  rw [vectorField3DVec_def p, phasePointEquiv.symm_apply_apply z]

/-- Characterization of `poincareSectionPlus p E` in terms of `energyShell` and canonical positive
transversality `Dynamics.IsPosTransverseTo xaCoordCLM.toLinearMap 0 (vectorField3DVec p)`. -/
theorem mem_poincareSectionPlus_iff_isPosTransverseTo (p : DptParameters) (E : ℝ)
    (z : PhasePoint) :
    z ∈ poincareSectionPlus p E ↔
      z ∈ energyShell p E ∧ z.Y = 0 ∧ z.Py = 0 ∧
        Dynamics.IsPosTransverseTo xaCoordCLM.toLinearMap 0 (vectorField3DVec p)
          (phasePointEquiv z) := by
  simp only [mem_poincareSectionPlus_iff, mem_energyShell_iff, Dynamics.isPosTransverseTo_iff,
    ContinuousLinearMap.coe_coe, xaCoordCLM_apply, phasePointEquiv_apply_one,
    vectorField3DVec_phasePointEquiv, vectorField3D_Xa]
  tauto

/-- The `X_a = 0` Poincaré hyperplane in `Fin 6 → ℝ` is closed. -/
theorem isClosed_xaPoincareSection :
    IsClosed (Dynamics.poincareSection xaCoordCLM.toLinearMap 0) :=
  Dynamics.isClosed_poincareSection xaCoordCLM 0

/-- Any integral curve of `vectorField3D p` crossing `poincareSectionPlus p E` at `t₀` satisfies
`X_a(γ(t)) < 0` immediately before `t₀` and `0 < X_a(γ(t))` immediately after `t₀`. -/
theorem poincareSectionPlus_crossing {p : DptParameters} {E : ℝ} {γ : ℝ → PhasePoint} {t₀ : ℝ}
    (hγ : HasDerivAt (fun s ↦ phasePointEquiv (γ s)) (phasePointEquiv (vectorField3D p (γ t₀))) t₀)
    (hz : γ t₀ ∈ poincareSectionPlus p E) :
    (∀ᶠ t in 𝓝[<] t₀, (γ t).Xa < 0) ∧ (∀ᶠ t in 𝓝[>] t₀, 0 < (γ t).Xa) := by
  have htrans : Dynamics.IsPosTransverseTo xaCoordCLM.toLinearMap 0 (vectorField3DVec p)
      (phasePointEquiv (γ t₀)) :=
    ((mem_poincareSectionPlus_iff_isPosTransverseTo p E (γ t₀)).mp hz).2.2.2
  have hγ' : HasDerivAt (fun s ↦ phasePointEquiv (γ s))
      (vectorField3DVec p (phasePointEquiv (γ t₀))) t₀ := by
    simpa only [vectorField3DVec_phasePointEquiv] using hγ
  simpa only [xaCoordCLM_apply, phasePointEquiv_apply_one] using
    Dynamics.eventually_lt_and_gt_of_isPosTransverseTo hγ' htrans

/-! ### Initial Index-2 Saddle Ensemble -/

/-- Membership in the initial ensemble at the index-2 saddle: `(X_s, X_a)` lies in the saddle
box, `Y = 0`, `P_y = 0`, `P_s > 0` (directed toward the product well), and `H(z) = E`. -/
def InSaddleEnsemble (p : DptParameters) (E : ℝ) (z : PhasePoint) : Prop :=
  InSaddleRegion z ∧ z.Y = 0 ∧ z.Py = 0 ∧ 0 < z.Ps ∧ ham3D p z = E

@[simp]
theorem inSaddleEnsemble_iff (p : DptParameters) (E : ℝ) (z : PhasePoint) :
    InSaddleEnsemble p E z ↔
      InSaddleRegion z ∧ z.Y = 0 ∧ z.Py = 0 ∧ 0 < z.Ps ∧ ham3D p z = E := by
  cases p; cases z; unfold InSaddleEnsemble; exact Iff.rfl

theorem InSaddleEnsemble.mem_energyShell {p : DptParameters} {E : ℝ} {z : PhasePoint}
    (hz : InSaddleEnsemble p E z) : z ∈ energyShell p E := by
  rw [inSaddleEnsemble_iff p E z] at hz
  rw [mem_energyShell_iff p E z]
  exact hz.2.2.2.2

/-- For every energy `E > 1` strictly above the index-2 saddle energy `E_s = 1`, the initial
saddle ensemble is nonempty. -/
theorem saddleEnsemble_nonempty {p : DptParameters} {E : ℝ} (hE : 1 < E) :
    ∃ z, InSaddleEnsemble p E z := by
  refine ⟨⟨0, 0, 0, Real.sqrt (2 * (E - 1)), 0, 0⟩, ?_⟩
  rw [inSaddleEnsemble_iff]
  have hrem : 0 < 2 * (E - 1) := by linarith
  have hsq : Real.sqrt (2 * (E - 1)) ^ 2 = 2 * (E - 1) := Real.sq_sqrt (le_of_lt hrem)
  refine ⟨saddleCenter_mem_saddleBox, rfl, rfl, Real.sqrt_pos.mpr hrem, ?_⟩
  simp only [ham3D_def, potential3D_origin, hsq]
  ring

/-- The benchmark initial saddle ensemble at `E = 1.1` is nonempty. -/
theorem benchmark_saddleEnsemble_nonempty :
    ∃ z, InSaddleEnsemble benchmarkParameters (11 / 10) z :=
  saddleEnsemble_nonempty (by norm_num)

end

end

end Papers.arxiv_2108_02398
