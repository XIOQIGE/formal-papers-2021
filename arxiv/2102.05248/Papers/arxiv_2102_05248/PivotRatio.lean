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

public import Papers.arxiv_2102_05248.BasicValues
public import Papers.arxiv_2102_05248.ReducedCosts

import PaperLib.Combinatorics.Graph.Tree
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Simplex Ratio Test, Forest Walk Circulations, and Basis Updates

Maximum step size (`varStepBound`, `maxPivotStep`), exact feasibility interval along a pivot
direction, forest walk circulations (`walkFlow`), unit pivot direction uniqueness
(`IsPivotDirection`), blocking variable selection (`IsBlockingVar`), and basis updates
(`updateBasis`) from Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for
Interdependent Networks*, `arXiv:2102.05248v2` (*European Journal of Operational Research*
302(2):781–797, 2022), formalized under standard Lean axioms.

## Main declarations

- `LidNetwork`: `varStepBound`, `maxPivotStep`, `isLidBFeasible_add_smul_iff_le_maxPivotStep`,
  `maxPivotStep_nonneg`, `maxPivotStep_eq_top_iff`, `walkFlow`, `walkFlow_eq_zero_of_notMem_edges`,
  `incMatrix_submatrix_mulVec_walkFlow`, `existsUnique_isPath_of_same_component`.
- `LidNetwork.BasisPartition`: `IsPivotDirection`,
  `IsPivotDirection.constraintMatrix_mulVec_add_smul`,
  `IsPivotDirection.exists_arc_ne_zero`, `IsPivotDirection.unique`, `IsBlockingVar`,
  `exists_isBlockingVar_of_cap_ne_top`, `updateBasis`, `updateBasis_B`, `card_B_updateBasis`,
  `isBasicAssignment_updateBasis`.

## Source correspondence

- `sec_simplex.tex` (`\label{subsubsec:changeofbasis}`, lines 103–105, 116): `varStepBound`,
  `maxPivotStep`, `isLidBFeasible_add_smul_iff_le_maxPivotStep`, `maxPivotStep_eq_top_iff`,
  `walkFlow`, `IsPivotDirection`, `IsBlockingVar`, `exists_isBlockingVar_of_cap_ne_top`,
  `updateBasis`, `card_B_updateBasis`, `isBasicAssignment_updateBasis`.

## Formalization notes

None in this module.
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I]

/-! ### 1. Ratio Test (`varStepBound`, `maxPivotStep`) and Forest Walk Circulations -/

/-- Extended-real step bound on `θ ≥ 0` imposed by variable `v : Var E I` along direction
`(Δx, Δs)` from `(x, s)`. Returns `⊤` when `v` imposes no upper bound on `θ ≥ 0`. -/
noncomputable def varStepBound (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) : Var E I → WithTop ℝ
  | .inl e =>
      if Δx e < 0 then ((-x e / Δx e : ℝ) : WithTop ℝ)
      else if 0 < Δx e then
        if N.cap e = ⊤ then ⊤ else (((N.finCap e - x e) / Δx e : ℝ) : WithTop ℝ)
      else ⊤
  | .inr t =>
      if Δs t < 0 then ((-s t / Δs t : ℝ) : WithTop ℝ) else ⊤

@[simp]
theorem varStepBound_inl_of_neg (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) {e : E} (h : Δx e < 0) :
    N.varStepBound x s Δx Δs (.inl e) = ((-x e / Δx e : ℝ) : WithTop ℝ) := by
  simp [varStepBound, h]

@[simp]
theorem varStepBound_inl_of_pos_of_ne_top (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) {e : E} (h : 0 < Δx e) (hcap : N.cap e ≠ ⊤) :
    N.varStepBound x s Δx Δs (.inl e) = (((N.finCap e - x e) / Δx e : ℝ) : WithTop ℝ) := by
  simp [varStepBound, not_lt_of_gt h, h, hcap]

@[simp]
theorem varStepBound_inl_of_pos_of_eq_top (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) {e : E} (h : 0 < Δx e) (hcap : N.cap e = ⊤) :
    N.varStepBound x s Δx Δs (.inl e) = ⊤ := by
  simp [varStepBound, not_lt_of_gt h, h, hcap]

@[simp]
theorem varStepBound_of_eq_zero (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) {v : Var E I} (h : Sum.elim Δx Δs v = 0) :
    N.varStepBound x s Δx Δs v = ⊤ := by
  rcases v with e | t
  · change Δx e = 0 at h; simp [varStepBound, h]
  · change Δs t = 0 at h; simp [varStepBound, h]

/-- Maximum feasible pivot step size `θ* ∈ [0, ∞]` along direction `(Δx, Δs)` from `(x, s)`. -/
noncomputable def maxPivotStep (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) : WithTop ℝ :=
  Finset.univ.inf (N.varStepBound x s Δx Δs)

theorem maxPivotStep_def (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) :
    N.maxPivotStep x s Δx Δs = Finset.univ.inf (N.varStepBound x s Δx Δs) := by rfl

/-- Exact ratio-test equivalence: from any `LIDM-B`-feasible `(x, s)` along a homogeneous
equality-preserving direction `(Δx, Δs)`, step `θ ≥ 0` maintains `LIDM-B` feasibility if and only
if `(θ : WithTop ℝ) ≤ N.maxPivotStep x s Δx Δs`. -/
theorem isLidBFeasible_add_smul_iff_le_maxPivotStep (N : LidNetwork V E I)
    {x : E → ℝ} {s : I → ℝ} (hfeas : N.IsLidBFeasible x s)
    {Δx : E → ℝ} {Δs : I → ℝ} (hdir : N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    N.IsLidBFeasible (x + θ • Δx) (s + θ • Δs) ↔
      (θ : WithTop ℝ) ≤ N.maxPivotStep x s Δx Δs := by
  rcases (N.isLidBFeasible_iff x s).mp hfeas with ⟨hAx, hbds, hslack⟩
  have hsum_elim : Sum.elim (x + θ • Δx) (s + θ • Δs) = Sum.elim x s + θ • Sum.elim Δx Δs := by
    ext (e | t) <;> simp
  have hAx' : N.constraintMatrix *ᵥ Sum.elim (x + θ • Δx) (s + θ • Δs) = N.rhs := by
    rw [hsum_elim, Matrix.mulVec_add, Matrix.mulVec_smul, hAx, hdir, smul_zero, add_zero]
  rw [N.isLidBFeasible_iff, maxPivotStep_def, Finset.le_inf_iff]
  have harc (e : E) :
      (0 ≤ x e + θ * Δx e ∧ ((x e + θ * Δx e : ℝ) : WithTop ℝ) ≤ N.cap e) ↔
        (θ : WithTop ℝ) ≤ N.varStepBound x s Δx Δs (.inl e) := by
    rcases lt_trichotomy (Δx e) 0 with hneg | hzero | hpos
    · rw [N.varStepBound_inl_of_neg x s Δx Δs hneg, WithTop.coe_le_coe,
        le_div_iff_of_neg hneg]
      refine ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h1 ↦ ⟨by linarith, ?_⟩⟩
      have hle : x e + θ * Δx e ≤ x e := by nlinarith
      exact (WithTop.coe_le_coe.mpr hle).trans (hbds e).2
    · simp [varStepBound, hzero, hbds e]
    · by_cases hcap : N.cap e = ⊤
      · rw [N.varStepBound_inl_of_pos_of_eq_top x s Δx Δs hpos hcap, hcap]
        exact ⟨fun _ ↦ le_top, fun _ ↦ ⟨by nlinarith [(hbds e).1], le_top⟩⟩
      · rw [N.varStepBound_inl_of_pos_of_ne_top x s Δx Δs hpos hcap, WithTop.coe_le_coe,
          le_div_iff₀ hpos, N.coe_le_cap_iff_of_ne_top hcap]
        exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h2 ↦ ⟨by nlinarith [(hbds e).1], by linarith⟩⟩
  have hslk (t : I) :
      0 ≤ s t + θ * Δs t ↔ (θ : WithTop ℝ) ≤ N.varStepBound x s Δx Δs (.inr t) := by
    by_cases hneg : Δs t < 0
    · simp only [varStepBound, hneg, ↓reduceIte, WithTop.coe_le_coe, le_div_iff_of_neg hneg]
      constructor <;> intro h <;> linarith
    · have hnn : 0 ≤ Δs t := not_lt.mp hneg
      simp only [varStepBound, hneg, ↓reduceIte, le_top, iff_true]
      nlinarith [hslack t]
  refine ⟨fun ⟨_, hb', hs'⟩ v _ ↦ ?_, fun hall ↦ ⟨hAx', fun e ↦ ?_, fun t ↦ ?_⟩⟩
  · rcases v with e | t
    · exact (harc e).mp (hb' e)
    · exact (hslk t).mp (hs' t)
  · exact (harc e).mpr (hall (.inl e) (Finset.mem_univ _))
  · exact (hslk t).mpr (hall (.inr t) (Finset.mem_univ _))

/-- `maxPivotStep` is nonnegative at any `LIDM-B`-feasible solution `(x, s)`. -/
theorem maxPivotStep_nonneg (N : LidNetwork V E I) {x : E → ℝ} {s : I → ℝ}
    (hfeas : N.IsLidBFeasible x s) (Δx : E → ℝ) (Δs : I → ℝ) :
    0 ≤ N.maxPivotStep x s Δx Δs := by
  rw [maxPivotStep_def, Finset.le_inf_iff]
  rcases (N.isLidBFeasible_iff x s).mp hfeas with ⟨_, hbds, hslack⟩
  rintro (e | t) _
  · rcases lt_trichotomy (Δx e) 0 with hneg | hzero | hpos
    · rw [N.varStepBound_inl_of_neg x s Δx Δs hneg]
      exact WithTop.coe_le_coe.mpr (div_nonneg_of_nonpos (by linarith [(hbds e).1]) hneg.le)
    · simp [varStepBound, hzero]
    · by_cases hcap : N.cap e = ⊤
      · simp [hpos, hcap]
      · rw [N.varStepBound_inl_of_pos_of_ne_top x s Δx Δs hpos hcap]
        have hxle : x e ≤ N.finCap e := (N.coe_le_cap_iff_of_ne_top hcap (x e)).mp (hbds e).2
        exact WithTop.coe_le_coe.mpr (div_nonneg (by linarith) hpos.le)
  · by_cases hneg : Δs t < 0
    · simp only [varStepBound, hneg, ↓reduceIte]
      exact WithTop.coe_le_coe.mpr (div_nonneg_of_nonpos (by linarith [hslack t]) hneg.le)
    · simp [varStepBound, hneg]

/-- Characterization of an unbounded pivot ray (`maxPivotStep = ⊤`): no arc decreases, every
strictly increasing arc has infinite capacity `⊤`, and no slack decreases. -/
theorem maxPivotStep_eq_top_iff (N : LidNetwork V E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) :
    N.maxPivotStep x s Δx Δs = ⊤ ↔
      (∀ e : E, 0 ≤ Δx e ∧ (0 < Δx e → N.cap e = ⊤)) ∧ ∀ t : I, 0 ≤ Δs t := by
  rw [maxPivotStep_def, Finset.inf_eq_top_iff]
  refine ⟨fun h ↦ ⟨fun e ↦ ?_, fun t ↦ ?_⟩, fun ⟨he, ht⟩ v _ ↦ ?_⟩
  · have he_top := h (.inl e) (Finset.mem_univ _)
    by_cases hneg : Δx e < 0
    · simp [varStepBound, hneg] at he_top
    · refine ⟨not_lt.mp hneg, fun hpos ↦ by_contra fun hcap ↦ ?_⟩
      simp [varStepBound, hneg, hpos, hcap] at he_top
  · have ht_top := h (.inr t) (Finset.mem_univ _)
    by_contra hlt; simp [varStepBound, not_le.mp hlt] at ht_top
  · rcases v with e | t
    · rcases lt_or_eq_of_le (he e).1 with hpos | hzero
      · exact N.varStepBound_inl_of_pos_of_eq_top x s Δx Δs hpos ((he e).2 hpos)
      · exact N.varStepBound_of_eq_zero x s Δx Δs hzero.symm
    · simp [varStepBound, not_lt.mpr (ht t)]

/-- Signed unit flow along a walk `w` in `N.arcSubgraph S`: traverses forward arcs with `+1` and
reverse arcs with `-1`. -/
noncomputable def walkFlow (N : LidNetwork V E I) {S : Finset E} :
    ∀ {u v : V}, (N.arcSubgraph S).Walk u v → (S → ℝ)
  | _, _, .nil => 0
  | x, _, @Graph.Walk.cons _ _ _ _ y _ e _ rest => by
      classical
      exact N.walkFlow rest + fun a ↦
        if a.1 = e then (if N.graph.src e = x ∧ N.graph.tgt e = y then 1 else -1) else 0

/-- `N.walkFlow w` vanishes on every arc in `S` outside `w.edges`. -/
theorem walkFlow_eq_zero_of_notMem_edges (N : LidNetwork V E I) {S : Finset E}
    {u v : V} (w : (N.arcSubgraph S).Walk u v) {a : S} (ha : a.1 ∉ w.edges) :
    N.walkFlow w a = 0 := by
  induction w with
  | nil => rfl
  | @cons x y z e hadj rest ih =>
    simp only [Graph.Walk.edges_cons, List.mem_cons, not_or] at ha
    classical
    simp [walkFlow, ih ha.2, ha.1]

/-- Node outflow-minus-inflow of `N.walkFlow w` equals `+1` at start vertex `u` minus `+1` at end
vertex `v`. -/
theorem incMatrix_submatrix_mulVec_walkFlow [DecidableEq V] (N : LidNetwork V E I) {S : Finset E}
    {u v : V} (w : (N.arcSubgraph S).Walk u v) (i : V) :
    ((N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ N.walkFlow w) i =
      (if u = i then 1 else 0) - (if v = i then 1 else 0) := by
  induction w with
  | nil => simp [walkFlow]
  | @cons x y z e hadj rest ih =>
    classical
    have heS : e ∈ S := by simpa [edgeSet_arcSubgraph] using hadj.edge_mem
    have hlink : (N.graph.src e = x ∧ N.graph.tgt e = y) ∨
        (N.graph.src e = y ∧ N.graph.tgt e = x) :=
      ((N.graph.restrictGraph_isLink S e x y).mp hadj).2
    let step : S → ℝ := fun a ↦
      if a.1 = e then (if N.graph.src e = x ∧ N.graph.tgt e = y then 1 else -1) else 0
    have hdef : N.walkFlow (Graph.Walk.cons e hadj rest) = N.walkFlow rest + step := by
      ext a
      simp only [walkFlow, Pi.add_apply, step]
      congr 1; split_ifs <;> rfl
    have hstep : ((N.incMatrix.submatrix id (Subtype.val : S → E)) *ᵥ step) i =
        (if x = i then 1 else 0) - (if y = i then 1 else 0) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, step]
      rw [Finset.sum_eq_single ⟨e, heS⟩]
      · rw [N.incMatrix_apply]
        rcases hlink with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · by_cases hxy : x = y
          · subst hxy; simp [hs, ht]
          · simp [hs, ht]
        · by_cases hxy : x = y
          · subst hxy; simp [hs, ht]
          · have hnot : ¬ (N.graph.src e = x ∧ N.graph.tgt e = y) :=
              fun ⟨h1, _⟩ ↦ hxy (h1.symm.trans hs)
            simp only [hs, ht, hxy, Ne.symm hxy, ↓reduceIte, and_false]
            ring
      · intro a _ ha
        have hne : a.1 ≠ e := fun h ↦ ha (Subtype.ext h)
        simp [hne]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    rw [hdef, Matrix.mulVec_add, Pi.add_apply, ih, hstep]
    ring

/-- Every pair of vertices in the same connected component `C` of a forest `N.arcSubgraph S` is
joined by a unique path in `N.arcSubgraph S`. -/
theorem existsUnique_isPath_of_same_component (N : LidNetwork V E I) {S : Finset E}
    (hforest : (N.arcSubgraph S).IsForest) (C : (N.arcSubgraph S).ConnectedComponent)
    {u v : V} (hu : u ∈ V(C.1)) (hv : v ∈ V(C.1)) :
    ∃! p : (N.arcSubgraph S).Walk u v, p.IsPath := by
  have hcomp : (N.arcSubgraph S).connectedComponentOf u (Set.mem_univ u) =
      (N.arcSubgraph S).connectedComponentOf v (Set.mem_univ v) :=
    (Graph.ConnectedComponent.eq_connectedComponentOf hu).symm.trans
      (Graph.ConnectedComponent.eq_connectedComponentOf hv)
  have hreach : (N.arcSubgraph S).Reachable u v :=
    (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp hcomp
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  exact ⟨p, hp, fun q hq ↦ hforest.eq_of_isPath hq hp⟩

/-! ### 2. Pivot Directions, Blocking Variables, and Basis Updates (`BasisPartition`) -/

namespace BasisPartition

variable {N : LidNetwork V E I}

/-- `(Δx, Δs)` is a unit simplex pivot direction for entering variable `v_in` at basis partition
`P` if `(Δx, Δs)` lies in the right nullspace of `N.constraintMatrix`, moves `v_in` at unit rate
`+1`, and fixes all other nonbasic variables `v ∉ P.B`. -/
def IsPivotDirection (P : N.BasisPartition) (v_in : Var E I) (Δx : E → ℝ) (Δs : I → ℝ) : Prop :=
  N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 ∧
    Sum.elim Δx Δs v_in = 1 ∧
    ∀ v : Var E I, v ∉ P.B → v ≠ v_in → Sum.elim Δx Δs v = 0

theorem isPivotDirection_def (P : N.BasisPartition) (v_in : Var E I) (Δx : E → ℝ) (Δs : I → ℝ) :
    P.IsPivotDirection v_in Δx Δs =
      (N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 ∧
        Sum.elim Δx Δs v_in = 1 ∧
        ∀ v : Var E I, v ∉ P.B → v ≠ v_in → Sum.elim Δx Δs v = 0) := by rfl

@[simp, grind =]
theorem isPivotDirection_iff (P : N.BasisPartition) (v_in : Var E I) (Δx : E → ℝ) (Δs : I → ℝ) :
    P.IsPivotDirection v_in Δx Δs ↔
      N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 ∧
        Sum.elim Δx Δs v_in = 1 ∧
        ∀ v : Var E I, v ∉ P.B → v ≠ v_in → Sum.elim Δx Δs v = 0 := by rfl

theorem IsPivotDirection.constraintMatrix_mulVec_eq_zero {P : N.BasisPartition}
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs) :
    N.constraintMatrix *ᵥ Sum.elim Δx Δs = 0 := (isPivotDirection_iff P v_in Δx Δs).mp hdir |>.1

theorem IsPivotDirection.entering_eq_one {P : N.BasisPartition}
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs) :
    Sum.elim Δx Δs v_in = 1 := (isPivotDirection_iff P v_in Δx Δs).mp hdir |>.2.1

theorem IsPivotDirection.other_nonbasic_eq_zero {P : N.BasisPartition}
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {v : Var E I} (hv : v ∉ P.B) (hne : v ≠ v_in) : Sum.elim Δx Δs v = 0 :=
  ((isPivotDirection_iff P v_in Δx Δs).mp hdir).2.2 v hv hne

/-- Along any `P.IsPivotDirection v_in Δx Δs`, equality constraints are preserved for all
`θ : ℝ`. -/
theorem IsPivotDirection.constraintMatrix_mulVec_add_smul {P : N.BasisPartition} {v_in : Var E I}
    {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {x : E → ℝ} {s : I → ℝ} (hfeas : N.constraintMatrix *ᵥ Sum.elim x s = N.rhs) (θ : ℝ) :
    N.constraintMatrix *ᵥ Sum.elim (x + θ • Δx) (s + θ • Δs) = N.rhs := by
  have hsum : Sum.elim (x + θ • Δx) (s + θ • Δs) = Sum.elim x s + θ • Sum.elim Δx Δs := by
    ext (e | t) <;> simp
  rw [hsum, Matrix.mulVec_add, Matrix.mulVec_smul, hdir.constraintMatrix_mulVec_eq_zero,
    hfeas, smul_zero, add_zero]

/-- Every `P.IsPivotDirection` has at least one nonzero arc-flow component `Δx e ≠ 0`. -/
theorem IsPivotDirection.exists_arc_ne_zero {P : N.BasisPartition} {v_in : Var E I}
    {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs) :
    ∃ e : E, Δx e ≠ 0 := by
  rcases v_in with e_in | t_in
  · have h1 : Δx e_in = 1 := hdir.entering_eq_one
    exact ⟨e_in, by rw [h1]; norm_num⟩
  · by_contra hall
    push Not at hall
    have hrow : (N.constraintMatrix *ᵥ Sum.elim Δx Δs) (.inr t_in) = 0 :=
      congrFun hdir.constraintMatrix_mulVec_eq_zero (.inr t_in)
    have hexp : (N.constraintMatrix *ᵥ Sum.elim Δx Δs) (.inr t_in) =
        Δx (N.child t_in) - N.alpha t_in * Δx (N.parent t_in) + Δs t_in := by
      classical
      rw [N.constraintMatrix_def, Matrix.fromBlocks_mulVec, Sum.elim_inr, Pi.add_apply,
        Sum.elim_comp_inl, Sum.elim_comp_inr, N.linkingMatrix_mulVec_apply, Matrix.one_mulVec]
    have hds : Δs t_in = 1 := hdir.entering_eq_one
    rw [hexp, hall (N.child t_in), hall (N.parent t_in), hds] at hrow
    norm_num at hrow

/-- Uniqueness of the unit pivot direction `(Δx, Δs)` on any valid basis `P.IsValidBasis`. -/
theorem IsPivotDirection.unique {P : N.BasisPartition} (hvalid : P.IsValidBasis)
    {v_in : Var E I} {Δx₁ Δx₂ : E → ℝ} {Δs₁ Δs₂ : I → ℝ}
    (h₁ : P.IsPivotDirection v_in Δx₁ Δs₁) (h₂ : P.IsPivotDirection v_in Δx₂ Δs₂) :
    Δx₁ = Δx₂ ∧ Δs₁ = Δs₂ := by
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  have hinj : Function.Injective P.basisMatrix.mulVec := by
    rw [← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
    have hfin : Fintype.card P.B = P.basisMatrix.rank := by rw [Fintype.card_coe, hcard, hrank]
    have hker : Module.finrank ℝ (LinearMap.ker P.basisMatrix.mulVecLin) = 0 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker P.basisMatrix.mulVecLin
      change P.basisMatrix.rank + Module.finrank ℝ (LinearMap.ker P.basisMatrix.mulVecLin) =
        Module.finrank ℝ (P.B → ℝ) at hrn
      rw [Module.finrank_fintype_fun_eq_card, hfin] at hrn
      omega
    intro y hy
    have hyk : y ∈ LinearMap.ker P.basisMatrix.mulVecLin := hy
    rw [Submodule.finrank_eq_zero.mp hker, Submodule.mem_bot] at hyk
    exact hyk
  let δ : Var E I → ℝ := Sum.elim Δx₁ Δs₁ - Sum.elim Δx₂ Δs₂
  have hδ_nonB (v : Var E I) (hv : v ∉ P.B) : δ v = 0 := by
    by_cases hvin : v = v_in
    · subst hvin; simp [δ, h₁.2.1, h₂.2.1]
    · simp [δ, h₁.2.2 v hv hvin, h₂.2.2 v hv hvin]
  have hmul : P.basisMatrix *ᵥ (fun b : P.B ↦ δ b.1) = 0 := by
    have hA : N.constraintMatrix *ᵥ δ = 0 := by
      rw [Matrix.mulVec_sub, h₁.1, h₂.1, sub_self]
    ext row
    have hr := congrFun hA row
    simp only [Matrix.mulVec, dotProduct, basisMatrix_apply, Pi.zero_apply] at hr ⊢
    classical
    have huniv : (Finset.univ : Finset (Var E I)) = P.B ∪ (Finset.univ \ P.B) := by
      ext v; simp
    have hdisj : Disjoint P.B (Finset.univ \ P.B) := Finset.disjoint_sdiff
    rw [huniv, Finset.sum_union hdisj] at hr
    have hrest : ∑ v ∈ Finset.univ \ P.B, N.constraintMatrix row v * δ v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by rw [hδ_nonB v (Finset.mem_sdiff.mp hv).2, mul_zero]
    rw [hrest, add_zero, ← Finset.sum_coe_sort P.B] at hr
    exact hr
  have hB0 : (fun b : P.B ↦ δ b.1) = 0 := hinj (hmul.trans (Matrix.mulVec_zero _).symm)
  have hall (v : Var E I) : δ v = 0 := by
    by_cases hv : v ∈ P.B
    · exact congrFun hB0 ⟨v, hv⟩
    · exact hδ_nonB v hv
  refine ⟨funext fun e ↦ sub_eq_zero.mp (hall (.inl e)),
    funext fun t ↦ sub_eq_zero.mp (hall (.inr t))⟩

/-- Blocking-variable predicate at step `θ_star : ℝ`: `θ_star` achieves `maxPivotStep`, `v_out` is
either basic or `v_in`, and `v_out` reaches its lower bound `0` (`toUpper = false`) or its finite
upper capacity `finCap` (`toUpper = true`). -/
def IsBlockingVar (P : N.BasisPartition) (v_in : Var E I) (x : E → ℝ) (s : I → ℝ)
    (Δx : E → ℝ) (Δs : I → ℝ) (θ_star : ℝ) (v_out : Var E I) (toUpper : Bool) : Prop :=
  (θ_star : WithTop ℝ) = N.maxPivotStep x s Δx Δs ∧
    (v_out = v_in ∨ v_out ∈ P.B) ∧
    match toUpper with
    | false => Sum.elim (x + θ_star • Δx) (s + θ_star • Δs) v_out = 0
    | true => ∃ e_out : E, v_out = .inl e_out ∧ N.cap e_out ≠ ⊤ ∧
        (x + θ_star • Δx) e_out = N.finCap e_out

/-- Under finite arc capacities (`∀ e, N.cap e ≠ ⊤`), every pivot direction from a `LIDM-B`-feasible
solution attains a finite nonnegative step `θ_star` and at least one blocking variable `v_out`. -/
theorem exists_isBlockingVar_of_cap_ne_top (P : N.BasisPartition)
    (hcap : ∀ e : E, N.cap e ≠ ⊤) {x : E → ℝ} {s : I → ℝ} (hfeas : N.IsLidBFeasible x s)
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs) :
    ∃ (θ_star : ℝ) (v_out : Var E I) (toUpper : Bool),
      0 ≤ θ_star ∧ P.IsBlockingVar v_in x s Δx Δs θ_star v_out toUpper := by
  classical
  have hnot_top : N.maxPivotStep x s Δx Δs ≠ ⊤ := by
    intro htop
    obtain ⟨he, _⟩ := (N.maxPivotStep_eq_top_iff x s Δx Δs).mp htop
    obtain ⟨e, he0⟩ := hdir.exists_arc_ne_zero
    have hpos : 0 < Δx e := lt_of_le_of_ne (he e).1 he0.symm
    exact hcap e ((he e).2 hpos)
  cases hm : N.maxPivotStep x s Δx Δs with
  | top => exact absurd hm hnot_top
  | coe θ_star =>
    have hθ_nn : 0 ≤ θ_star := by
      have h0 := N.maxPivotStep_nonneg hfeas Δx Δs
      rw [hm] at h0; exact WithTop.coe_le_coe.mp h0
    have hne_univ : (Finset.univ : Finset (Var E I)).Nonempty := by
      obtain ⟨e, _⟩ := hdir.exists_arc_ne_zero
      exact ⟨.inl e, Finset.mem_univ _⟩
    obtain ⟨v_out, _, hv_eq⟩ :=
      Finset.exists_mem_eq_inf Finset.univ hne_univ (N.varStepBound x s Δx Δs)
    rw [← maxPivotStep_def, hm] at hv_eq
    have hv_mem : v_out = v_in ∨ v_out ∈ P.B := by
      by_contra hnot
      push Not at hnot
      have hz := hdir.2.2 v_out hnot.2 hnot.1
      rw [N.varStepBound_of_eq_zero x s Δx Δs hz] at hv_eq
      exact WithTop.coe_ne_top hv_eq
    rcases v_out with e_out | t_out
    · rcases lt_trichotomy (Δx e_out) 0 with hneg | hzero | hpos
      · rw [N.varStepBound_inl_of_neg x s Δx Δs hneg] at hv_eq
        have hθ_eq : θ_star = -x e_out / Δx e_out := WithTop.coe_inj.mp hv_eq
        refine ⟨θ_star, .inl e_out, false, hθ_nn, hm.symm, hv_mem, ?_⟩
        change x e_out + θ_star * Δx e_out = 0
        rw [hθ_eq, div_mul_cancel₀ _ hneg.ne]; ring
      · rw [N.varStepBound_of_eq_zero x s Δx Δs (by simpa using hzero)] at hv_eq
        exact (WithTop.coe_ne_top hv_eq).elim
      · rw [N.varStepBound_inl_of_pos_of_ne_top x s Δx Δs hpos (hcap e_out)] at hv_eq
        have hθ_eq : θ_star = (N.finCap e_out - x e_out) / Δx e_out :=
          WithTop.coe_inj.mp hv_eq
        refine ⟨θ_star, .inl e_out, true, hθ_nn, hm.symm, hv_mem, e_out, rfl, hcap e_out, ?_⟩
        change x e_out + θ_star * Δx e_out = N.finCap e_out
        rw [hθ_eq, div_mul_cancel₀ _ hpos.ne']; ring
    · by_cases hneg : Δs t_out < 0
      · simp only [varStepBound, hneg, ↓reduceIte] at hv_eq
        have hθ_eq : θ_star = -s t_out / Δs t_out := WithTop.coe_inj.mp hv_eq
        refine ⟨θ_star, .inr t_out, false, hθ_nn, hm.symm, hv_mem, ?_⟩
        change s t_out + θ_star * Δs t_out = 0
        rw [hθ_eq, div_mul_cancel₀ _ hneg.ne]; ring
      · simp [varStepBound, hneg] at hv_eq

/-- Updated simplex basis partition `(B', L', U')` obtained when nonbasic entering variable
`v_in ∉ P.B` enters and blocking variable `v_out ∈ insert v_in P.B` moves to `L` (`toUpper = false`)
or `U` (`toUpper = true`). Covers both true basis exchanges (`v_out ∈ P.B`) and bound-to-bound
flips (`v_out = v_in`). -/
@[expose]
def updateBasis [DecidableEq E] [DecidableEq I] (P : N.BasisPartition)
    (v_in v_out : Var E I) (toUpper : Bool) (hv_in : v_in ∉ P.B)
    (hv_out : v_out ∈ insert v_in P.B)
    (hU : toUpper = true → ∃ e : E, v_out = .inl e ∧ N.cap e ≠ ⊤) : N.BasisPartition where
  B := (insert v_in P.B).erase v_out
  L := if toUpper then P.L.erase v_in else insert v_out (P.L.erase v_in)
  U := if toUpper then insert v_out (P.U.erase v_in) else P.U.erase v_in
  disjoint_BL := by
    rw [Finset.disjoint_left]
    intro v hvB hvL
    rcases Finset.mem_erase.mp hvB with ⟨hne_out, hvinB⟩
    cases toUpper <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_erase] at hvL
    · rcases hvL with hv_eq | ⟨hne_in, hvPL⟩
      · exact hne_out hv_eq
      · rcases Finset.mem_insert.mp hvinB with rfl | hvPB
        · exact hne_in rfl
        · exact Finset.disjoint_left.mp P.disjoint_BL hvPB hvPL
    · rcases Finset.mem_insert.mp hvinB with rfl | hvPB
      · exact hvL.1 rfl
      · exact Finset.disjoint_left.mp P.disjoint_BL hvPB hvL.2
  disjoint_BU := by
    rw [Finset.disjoint_left]
    intro v hvB hvU
    rcases Finset.mem_erase.mp hvB with ⟨hne_out, hvinB⟩
    cases toUpper <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_erase] at hvU
    · rcases Finset.mem_insert.mp hvinB with rfl | hvPB
      · exact hvU.1 rfl
      · exact Finset.disjoint_left.mp P.disjoint_BU hvPB hvU.2
    · rcases hvU with hv_eq | ⟨hne_in, hvPU⟩
      · exact hne_out hv_eq
      · rcases Finset.mem_insert.mp hvinB with rfl | hvPB
        · exact hne_in rfl
        · exact Finset.disjoint_left.mp P.disjoint_BU hvPB hvPU
  disjoint_LU := by
    rw [Finset.disjoint_left]
    intro v hvL hvU
    have hv_out_notL (hneq : v_out ≠ v_in) : v_out ∉ P.L :=
      Finset.disjoint_left.mp P.disjoint_BL
        (Finset.mem_of_mem_insert_of_ne hv_out hneq)
    have hv_out_notU (hneq : v_out ≠ v_in) : v_out ∉ P.U :=
      Finset.disjoint_left.mp P.disjoint_BU
        (Finset.mem_of_mem_insert_of_ne hv_out hneq)
    cases toUpper <;> simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_erase] at hvL hvU
    · rcases hvL with rfl | ⟨_, hvPL⟩
      · by_cases h : v = v_in
        · exact hvU.1 h
        · exact hv_out_notU h hvU.2
      · exact Finset.disjoint_left.mp P.disjoint_LU hvPL hvU.2
    · rcases hvU with rfl | ⟨_, hvPU⟩
      · by_cases h : v = v_in
        · exact hvL.1 h
        · exact hv_out_notL h hvL.2
      · exact Finset.disjoint_left.mp P.disjoint_LU hvL.2 hvPU
  cover := fun v ↦ by
    by_cases hvo : v = v_out
    · subst hvo
      cases toUpper <;> simp
    · by_cases hvi : v = v_in
      · subst hvi
        exact .inl (Finset.mem_erase.mpr ⟨hvo, Finset.mem_insert_self _ _⟩)
      · rcases P.cover v with hvB | hvL | hvU
        · exact .inl (Finset.mem_erase.mpr ⟨hvo, Finset.mem_insert_of_mem hvB⟩)
        · cases toUpper <;> simp [hvi, hvL]
        · cases toUpper <;> simp [hvi, hvU]
  slack_notMem_U := fun t htU ↦ by
    cases htu : toUpper
    · simp only [htu, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase] at htU
      exact P.slack_notMem_U t htU.2
    · simp only [htu, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at htU
      rcases htU with heq | ⟨_, htPU⟩
      · obtain ⟨e, he, _⟩ := hU htu
        exact absurd (heq.trans he) (by simp)
      · exact P.slack_notMem_U t htPU
  uncap_notMem_U := fun e htop heU ↦ by
    cases htu : toUpper
    · simp only [htu, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase] at heU
      exact P.uncap_notMem_U e htop heU.2
    · simp only [htu, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at heU
      rcases heU with heq | ⟨_, hePU⟩
      · obtain ⟨e', he', hne_top⟩ := hU htu
        have hee' : e = e' := Sum.inl.inj (heq.trans he')
        exact hne_top (hee' ▸ htop)
      · exact P.uncap_notMem_U e htop hePU

@[simp]
theorem updateBasis_B [DecidableEq E] [DecidableEq I] (P : N.BasisPartition)
    (v_in v_out : Var E I) (toUpper : Bool) (hv_in : v_in ∉ P.B)
    (hv_out : v_out ∈ insert v_in P.B)
    (hU : toUpper = true → ∃ e : E, v_out = .inl e ∧ N.cap e ≠ ⊤) :
    (P.updateBasis v_in v_out toUpper hv_in hv_out hU).B = (insert v_in P.B).erase v_out := rfl

/-- `updateBasis` preserves basic set cardinality `|B'| = |B|`. -/
theorem card_B_updateBasis [DecidableEq E] [DecidableEq I] (P : N.BasisPartition)
    (v_in v_out : Var E I) (toUpper : Bool) (hv_in : v_in ∉ P.B)
    (hv_out : v_out ∈ insert v_in P.B)
    (hU : toUpper = true → ∃ e : E, v_out = .inl e ∧ N.cap e ≠ ⊤) :
    (P.updateBasis v_in v_out toUpper hv_in hv_out hU).B.card = P.B.card := by
  rw [updateBasis_B, Finset.card_erase_of_mem hv_out, Finset.card_insert_of_notMem hv_in]
  omega

/-- Stepping to a blocking variable `v_out` at `θ_star` preserves `IsBasicAssignment` with respect
to `P.updateBasis`. -/
theorem isBasicAssignment_updateBasis [DecidableEq E] [DecidableEq I] (P : N.BasisPartition)
    {x : E → ℝ} {s : I → ℝ} (hbasic : P.IsBasicAssignment x s)
    {v_in v_out : Var E I} {toUpper : Bool} (hv_in : v_in ∉ P.B)
    (hv_out : v_out ∈ insert v_in P.B)
    {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {θ_star : ℝ} (hblock : P.IsBlockingVar v_in x s Δx Δs θ_star v_out toUpper) :
    (P.updateBasis v_in v_out toUpper hv_in hv_out
      (fun htu ↦ by
        have hb := hblock.2.2; rw [htu] at hb
        obtain ⟨e, he, hcap, _⟩ := hb; exact ⟨e, he, hcap⟩)).IsBasicAssignment
      (x + θ_star • Δx) (s + θ_star • Δs) := by
  have hsum (v : Var E I) :
      Sum.elim (x + θ_star • Δx) (s + θ_star • Δs) v =
        Sum.elim x s v + θ_star * Sum.elim Δx Δs v := by
    rcases v with e | t <;> simp
  rw [isBasicAssignment_iff]
  refine ⟨fun v hvL ↦ ?_, fun e heU ↦ ?_⟩
  · cases htu : toUpper
    · simp only [updateBasis, htu, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_erase] at hvL
      rcases hvL with rfl | ⟨hne_in, hvPL⟩
      · have hb := hblock.2.2; rw [htu] at hb; exact hb
      · have hnotB : v ∉ P.B := Finset.disjoint_right.mp P.disjoint_BL hvPL
        rw [hsum, (P.isBasicAssignment_iff x s).mp hbasic |>.1 v hvPL,
          hdir.2.2 v hnotB hne_in, mul_zero, add_zero]
    · simp only [updateBasis, htu, ↓reduceIte, Finset.mem_erase] at hvL
      have hnotB : v ∉ P.B := Finset.disjoint_right.mp P.disjoint_BL hvL.2
      rw [hsum, (P.isBasicAssignment_iff x s).mp hbasic |>.1 v hvL.2,
        hdir.2.2 v hnotB hvL.1, mul_zero, add_zero]
  · rw [mem_upperArcs] at heU
    cases htu : toUpper
    · simp only [updateBasis, htu, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase] at heU
      have hnotB : (.inl e : Var E I) ∉ P.B := Finset.disjoint_right.mp P.disjoint_BU heU.2
      have h0 : Δx e = 0 := hdir.2.2 (.inl e) hnotB heU.1
      change x e + θ_star * Δx e = N.finCap e
      rw [hbasic.flow_eq_finCap_of_mem_U heU.2, h0, mul_zero, add_zero]
    · simp only [updateBasis, htu, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at heU
      rcases heU with heq | ⟨hne_in, hePU⟩
      · have hb := hblock.2.2; rw [htu] at hb
        obtain ⟨e', he', _, hval⟩ := hb
        have hee' : e = e' := Sum.inl.inj (heq.trans he')
        exact hee' ▸ hval
      · have hnotB : (.inl e : Var E I) ∉ P.B := Finset.disjoint_right.mp P.disjoint_BU hePU
        have h0 : Δx e = 0 := hdir.2.2 (.inl e) hnotB hne_in
        change x e + θ_star * Δx e = N.finCap e
        rw [hbasic.flow_eq_finCap_of_mem_U hePU, h0, mul_zero, add_zero]

end BasisPartition

end LidNetwork

end Papers.arxiv_2102_05248
