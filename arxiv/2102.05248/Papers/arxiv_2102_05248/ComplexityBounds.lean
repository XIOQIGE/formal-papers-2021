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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2102_05248.SimplexPivot

import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced `\hat{D}` Pivots, Objective Improvement, Incremental Potentials, and Complexity Bounds

Reduced `\hat{D}` pivot system equivalence, objective improvement and unbounded rays, incremental
node-potential preservation across basis updates, single-iteration memory and worst-case operation
bounds (`O(m + n + p^2)`, `O(m + n + p^3)`, and sparse `O(m + n)` regime), and the sharp
characterization of `r_a = 0` (`\hat{D}` is `0 × 0`) with its genuine-carrier counterexample from
Hemanshu Kaul and Adam Rumpf, *A Linear Input Dependence Model for Interdependent Networks*,
`arXiv:2102.05248v2` (*European Journal of Operational Research* 302(2):781–797, 2022), formalized
under standard Lean axioms.

## Main declarations

- `LidNetwork.BasisPartition`: `reducedPivotPerturbVec`,
  `mulVec_basisDMatrix_eq_iff_reducedDMatrix`, `mulVec_basisDMatrix_eq_pivotPerturbVec_iff`,
  `obj_add_smul_sub_obj_eq_mul_reducedCost`, `obj_strict_decrease_of_pivot`,
  `tendsto_obj_atBot_of_maxPivotStep_eq_top`, `reducedCost_updateBasis_of_not_indep_enter`,
  `reducedCost_shiftTarget_updateBasis_eq_zero`, `card_interdep_bounds_of_isValidBasis`,
  `card_basicInterdepArcs_eq_zero_iff`, `memory_bound_basisDMatrix`, `time_bound_basisDMatrix`,
  `time_bound_linear_of_cube_le`.
- Counterexamples: `counterexampleLooseBasis`,
  `exists_isValidBasis_card_basicSlacks_eq_and_basicInterdepArcs_pos`, `counterexamplePivotNetwork`,
  `counterexamplePivotBasis`, `exists_case2_pivot_basicSlack_ne_linkCoeff`.

## Source correspondence

- `sec_simplex.tex` (`\label{subsec:reducedcosts}`, lines 41–44; `\label{subsubsec:changeofbasis}`,
  line 103; `\label{subsec:complexity}`, lines 119–138, `\label{table:complexity}`).
- `app_basis.tex` (`\label{app:dhat}`, lines 47, 59, 63–65).

## Formalization notes

- `app_basis.tex`, line 47 states that `\hat{D}` is `0 × 0` (`r_t + r_l = 0`) "when there are no
  basic interdependent arcs, or equivalently when all `p` slack variables are basic". While
  `basicInterdepArcs.card = 0` implies `basicSlacks.card = |I|` on every valid basis, the converse
  needs `basicIndepArcs` to be connected (`IsTree`): when all `p` slacks are basic (`r_t = 0`),
  loose interdependent arcs (`r_l > 0`) can still bridge forest components
  (`exists_isValidBasis_card_basicSlacks_eq_and_basicInterdepArcs_pos`; sharp equivalence in
  `card_basicInterdepArcs_eq_zero_iff`).
- `app_basis.tex`, line 63 writes `\Delta s_{ij}^{kl} = \hat{a}_{ij} \theta` (omitting the minus
  sign of `sec_simplex.tex`, line 107 and eq. `\ref{eqn:xtildeperturbed}`, as well as partner-arc
  contributions when the partner arc is basic); the exact slack increment is
  `-\hat{a}_{ij} \theta - \sum_e \hat{Q}_{t,e} \Delta x_e`
  (`mulVec_basisDMatrix_eq_iff_reducedDMatrix`, `exists_case2_pivot_basicSlack_ne_linkCoeff`).
-/

public section

open Finset Matrix
open scoped BigOperators Matrix Graph

namespace Papers.arxiv_2102_05248

namespace LidNetwork

namespace BasisPartition

variable {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] {N : LidNetwork V E I}

/-! ### 1. Reduced `\hat{D}` System Equivalence and Upper-Bound Pivot Symmetry -/

/-- Subvector `Δ\hat{b}` of `pivotPerturbVec` retaining component rows and tight interdependence
rows (dropping rows whose linked slack variable is basic). -/
noncomputable def reducedPivotPerturbVec (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (v_in : Var E I) :
    (P.otherComponents C₀ ⊕ P.tightInterdeps) → ℝ :=
  Sum.elim (fun C ↦ P.pivotPerturbVec C₀ v_in (.inl C))
    (fun t ↦ P.pivotPerturbVec C₀ v_in (.inr t.1))

@[simp]
theorem reducedPivotPerturbVec_inl (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (v_in : Var E I) (C : P.otherComponents C₀) :
    P.reducedPivotPerturbVec C₀ v_in (.inl C) = P.pivotPerturbVec C₀ v_in (.inl C) := by rfl

@[simp]
theorem reducedPivotPerturbVec_inr (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (v_in : Var E I) (t : P.tightInterdeps) :
    P.reducedPivotPerturbVec C₀ v_in (.inr t) = P.pivotPerturbVec C₀ v_in (.inr t.1) := by rfl

/-- Block-triangular elimination equivalence between `D *ᵥ z = b` and the smaller `r_a × r_a`
system `\hat{D} *ᵥ \hat{z} = \hat{b}` paired with explicit basic-slack recovery. -/
theorem mulVec_basisDMatrix_eq_iff_reducedDMatrix (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent)
    (z : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ)
    (b : (P.otherComponents C₀ ⊕ I) → ℝ) :
    (P.basisDMatrix C₀) *ᵥ z = b ↔
      (P.reducedDMatrix C₀) *ᵥ (fun e ↦ z (.inl e)) =
          Sum.elim (fun C ↦ b (.inl C)) (fun t ↦ b (.inr t.1)) ∧
        ∀ s : P.basicSlacks,
          z (.inr s) = b (.inr s.1) -
            ∑ e : P.basicInterdepArcs, N.linkingMatrix s.1 e.1 * z (.inl e) := by
  classical
  have hinr_row (t : I) :
      ((P.basisDMatrix C₀) *ᵥ z) (.inr t) =
        (∑ e : P.basicInterdepArcs, N.linkingMatrix t e.1 * z (.inl e)) +
          if ht : t ∈ P.basicSlacks then z (.inr ⟨t, ht⟩) else 0 := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, basisDMatrix_apply₂₁,
      basisDMatrix_apply₂₂, ite_mul, one_mul, zero_mul]
    congr 1
    by_cases ht : t ∈ P.basicSlacks
    · rw [dite_eq_left ht, Finset.sum_eq_single ⟨t, ht⟩]
      · simp
      · intro s _ hs; simp [show t ≠ s.1 from fun h ↦ hs (Subtype.ext h.symm)]
      · exact fun h ↦ (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right ht]
      exact Finset.sum_eq_zero fun s _ ↦ by simp [show t ≠ s.1 from fun h ↦ ht (h ▸ s.2)]
  refine ⟨fun hD ↦ ⟨?_, fun s ↦ ?_⟩, fun ⟨hred, hslk⟩ ↦ ?_⟩
  · ext (C | t)
    · have hC := congrFun hD (.inl C)
      rw [P.basisDMatrix_mulVec_inl] at hC
      simpa [Matrix.mulVec, dotProduct] using hC
    · have ht := congrFun hD (.inr t.1)
      have ht_not : t.1 ∉ P.basicSlacks := (P.mem_tightInterdeps t.1).mp t.2
      rw [hinr_row t.1, dite_eq_right ht_not, add_zero] at ht
      simpa [Matrix.mulVec, dotProduct] using ht
  · have hs := congrFun hD (.inr s.1)
    rw [hinr_row s.1, dite_eq_left s.2] at hs
    linarith
  · ext (C | t)
    · have hC := congrFun hred (.inl C)
      rw [P.basisDMatrix_mulVec_inl]
      simpa [Matrix.mulVec, dotProduct] using hC
    · rw [hinr_row t]
      by_cases ht : t ∈ P.basicSlacks
      · rw [dite_eq_left ht, hslk ⟨t, ht⟩]; ring
      · rw [dite_eq_right ht, add_zero]
        have ht' := congrFun hred (.inr ⟨t, (P.mem_tightInterdeps t).mpr ht⟩)
        simpa [Matrix.mulVec, dotProduct] using ht'

/-- Reduced `\hat{D}` characterization of Case 2 pivot increments: `D *ᵥ Δx_tilde =
pivotPerturbVec C₀ v_in` holds iff `\hat{D} *ᵥ Δx_hat = reducedPivotPerturbVec C₀ v_in` and each
basic slack increment equals `pivotPerturbVec C₀ v_in (.inr s.1) - ∑_e linkingMatrix s.1 e *
Δx_hat e` (i.e. `-linkCoeff e_in` from an incoming linked arc plus `α_s Δx_{parent} - Δx_{child}`
from basic linked arcs). -/
theorem mulVec_basisDMatrix_eq_pivotPerturbVec_iff (P : N.BasisPartition)
    (C₀ : (N.arcSubgraph P.basicIndepArcs).ConnectedComponent) (v_in : Var E I)
    (Δx_tilde : P.basicInterdepArcs ⊕ P.basicSlacks → ℝ) :
    (P.basisDMatrix C₀) *ᵥ Δx_tilde = P.pivotPerturbVec C₀ v_in ↔
      (P.reducedDMatrix C₀) *ᵥ (fun e ↦ Δx_tilde (.inl e)) = P.reducedPivotPerturbVec C₀ v_in ∧
        ∀ s : P.basicSlacks,
          Δx_tilde (.inr s) = P.pivotPerturbVec C₀ v_in (.inr s.1) -
            ∑ e : P.basicInterdepArcs, N.linkingMatrix s.1 e.1 * Δx_tilde (.inl e) :=
  P.mulVec_basisDMatrix_eq_iff_reducedDMatrix C₀ Δx_tilde (P.pivotPerturbVec C₀ v_in)

/-! ### 2. Objective Improvement, Unbounded Rays, and Incremental Basis-Update Potentials -/

/-- Exact objective change along any pivot direction `P.IsPivotDirection v_in Δx Δs`: whenever
potentials `(π_V, π_I)` give zero reduced cost on `P.B`, increasing `(x, s)` by `θ • (Δx, Δs)`
changes `N.obj` by `θ * N.reducedCost π_V π_I v_in`. -/
theorem obj_add_smul_sub_obj_eq_mul_reducedCost (P : N.BasisPartition)
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {π_V : V → ℝ} {π_I : I → ℝ} (hrcB : ∀ v ∈ P.B, N.reducedCost π_V π_I v = 0)
    (x : E → ℝ) (θ : ℝ) :
    N.obj (x + θ • Δx) - N.obj x = θ * N.reducedCost π_V π_I v_in := by
  have hlin : N.obj (x + θ • Δx) - N.obj x = θ * (N.extCost ⬝ᵥ Sum.elim Δx Δs) := by
    rw [← N.extCost_dotProduct_elim (x + θ • Δx) (θ • Δs), ← N.extCost_dotProduct_elim x 0]
    have hsum : Sum.elim (x + θ • Δx) (θ • Δs) - Sum.elim x 0 = θ • Sum.elim Δx Δs := by
      ext (e | t) <;> simp
    rw [← dotProduct_sub, hsum, dotProduct_smul, smul_eq_mul]
  rw [hlin, N.extCost_dotProduct_eq_reducedCost_dotProduct_of_mulVec_eq_zero π_V π_I
      hdir.constraintMatrix_mulVec_eq_zero]
  congr 1
  rw [dotProduct, Finset.sum_eq_single v_in]
  · rw [hdir.entering_eq_one, mul_one]
  · intro v _ hne
    by_cases hvB : v ∈ P.B
    · rw [hrcB v hvB, zero_mul]
    · rw [hdir.other_nonbasic_eq_zero hvB hne, mul_zero]
  · exact fun h ↦ (h (Finset.mem_univ v_in)).elim

/-- Strict objective decrease on any positive step `θ > 0` for a lower-bound entering variable
with negative reduced cost, and symmetrically along `(x - θ • Δx, s - θ • Δs)` for an upper-bound
entering variable with positive reduced cost. -/
theorem obj_strict_decrease_of_pivot (P : N.BasisPartition)
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {π_V : V → ℝ} {π_I : I → ℝ} (hrcB : ∀ v ∈ P.B, N.reducedCost π_V π_I v = 0)
    (x : E → ℝ) {θ : ℝ} (hθ : 0 < θ) :
    (N.reducedCost π_V π_I v_in < 0 → N.obj (x + θ • Δx) < N.obj x) ∧
      (0 < N.reducedCost π_V π_I v_in → N.obj (x - θ • Δx) < N.obj x) := by
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have h := P.obj_add_smul_sub_obj_eq_mul_reducedCost hdir hrcB x θ
    have hlt : θ * N.reducedCost π_V π_I v_in < 0 := mul_neg_of_pos_of_neg hθ hneg
    linarith
  · have hsub : x - θ • Δx = x + (-θ) • Δx := by ext e; simp [sub_eq_add_neg]
    rw [hsub]
    have h := P.obj_add_smul_sub_obj_eq_mul_reducedCost hdir hrcB x (-θ)
    have hlt : (-θ) * N.reducedCost π_V π_I v_in < 0 :=
      mul_neg_of_neg_of_pos (neg_lt_zero.mpr hθ) hpos
    linarith

/-- Unbounded ray certificate: if `(x, s)` is `LIDM-B`-feasible, `v_in` has negative reduced cost,
and no blocking variable exists (`maxPivotStep = ⊤`), then `(x + θ • Δx, s + θ • Δs)` is feasible
for all `θ ≥ 0` and `N.obj (x + θ • Δx) → -∞` as `θ → +∞`. -/
theorem tendsto_obj_atBot_of_maxPivotStep_eq_top (P : N.BasisPartition)
    {x : E → ℝ} {s : I → ℝ} (hfeas : N.IsLidBFeasible x s)
    {v_in : Var E I} {Δx : E → ℝ} {Δs : I → ℝ} (hdir : P.IsPivotDirection v_in Δx Δs)
    {π_V : V → ℝ} {π_I : I → ℝ} (hrcB : ∀ v ∈ P.B, N.reducedCost π_V π_I v = 0)
    (hrc_neg : N.reducedCost π_V π_I v_in < 0)
    (htop : N.maxPivotStep x s Δx Δs = ⊤) :
    (∀ θ : ℝ, 0 ≤ θ → N.IsLidBFeasible (x + θ • Δx) (s + θ • Δs)) ∧
      Filter.Tendsto (fun θ : ℝ ↦ N.obj (x + θ • Δx)) Filter.atTop Filter.atBot := by
  refine ⟨fun θ hθ ↦ (N.isLidBFeasible_add_smul_iff_le_maxPivotStep hfeas
    hdir.constraintMatrix_mulVec_eq_zero hθ).mpr (htop ▸ le_top),
    Filter.tendsto_atTop_atBot.mpr fun b ↦ ?_⟩
  let rc := N.reducedCost π_V π_I v_in
  refine ⟨(b - N.obj x) / rc, fun θ hθ ↦ ?_⟩
  have hobj := P.obj_add_smul_sub_obj_eq_mul_reducedCost hdir hrcB x θ
  have hmul : θ * rc ≤ ((b - N.obj x) / rc) * rc :=
    mul_le_mul_of_nonpos_right hθ hrc_neg.le
  rw [div_mul_cancel₀ _ hrc_neg.ne] at hmul
  change N.obj (x + θ • Δx) ≤ b
  change N.obj (x + θ • Δx) - N.obj x = θ * rc at hobj
  linarith

/-- Incremental potential preservation across `updateBasis` when no independent arc enters `B`
(either `v_in` is interdependent or `v_out = v_in`): all existing node potentials continue to give
zero reduced cost on `(P.updateBasis ...).basicIndepArcs` without recomputation. -/
theorem reducedCost_updateBasis_of_not_indep_enter [DecidableEq E] [DecidableEq I]
    (P : N.BasisPartition) {v_in v_out : Var E I} {toUpper : Bool}
    (hv_in : v_in ∉ P.B) (hv_out : v_out ∈ insert v_in P.B)
    (hU : toUpper = true → ∃ e : E, v_out = .inl e ∧ N.cap e ≠ ⊤)
    (hno_indep : N.IsInterdepVar v_in ∨ v_out = v_in)
    {π_V : V → ℝ} (π_I' : I → ℝ) {π_I : I → ℝ}
    (hIndep : ∀ e ∈ P.basicIndepArcs, N.reducedCost π_V π_I (.inl e) = 0) :
    ∀ e ∈ (P.updateBasis v_in v_out toUpper hv_in hv_out hU).basicIndepArcs,
      N.reducedCost π_V π_I' (.inl e) = 0 := by
  intro e he
  rcases ((P.updateBasis v_in v_out toUpper hv_in hv_out hU).mem_basicIndepArcs e).mp he with
    ⟨heB, heInd⟩
  rw [updateBasis_B, Finset.mem_erase, Finset.mem_insert] at heB
  have hePB : Sum.inl e ∈ P.B := by
    rcases heB.2 with heq | hPB
    · rcases hno_indep with hinter | hvout
      · rw [← heq, N.isInterdepVar_inl] at hinter
        exact absurd hinter ((N.isIndepArc_iff e).mp heInd)
      · exact absurd (heq.trans hvout.symm) heB.1
    · exact hPB
  have he_old : e ∈ P.basicIndepArcs := (P.mem_basicIndepArcs e).mpr ⟨hePB, heInd⟩
  rw [N.reducedCost_of_isIndepArc π_V π_I' heInd, ← N.reducedCost_of_isIndepArc π_V π_I heInd]
  exact hIndep e he_old

/-- Incremental component-merge node potential update across `updateBasis`: when an independent arc
`e_in` enters `B` (`v_out ≠ .inl e_in`) and merges components `C_src ≠ C_tgt` of the remaining
forest `S_rem = P.basicIndepArcs.filter (fun e ↦ .inl e ≠ v_out)`, shifting `C_tgt` by
`(π_V (src e_in) - cost e_in) - π_V (tgt e_in)` leaves all other components untouched and achieves
zero reduced cost on every basic independent arc of the updated basis. -/
theorem reducedCost_shiftTarget_updateBasis_eq_zero [DecidableEq E] [DecidableEq I]
    (P : N.BasisPartition) {e_in : E} (he_ind : N.IsIndepArc e_in)
    {v_out : Var E I} {toUpper : Bool}
    (hv_in : (.inl e_in : Var E I) ∉ P.B) (hv_out : v_out ∈ insert (.inl e_in) P.B)
    (hne_io : v_out ≠ .inl e_in)
    (hU : toUpper = true → ∃ e : E, v_out = .inl e ∧ N.cap e ≠ ⊤)
    {C_src C_tgt : (N.arcSubgraph (P.basicIndepArcs.filter
      (fun e ↦ (.inl e : Var E I) ≠ v_out))).ConnectedComponent}
    (hne : C_src ≠ C_tgt) (hsrc : N.graph.src e_in ∈ V(C_src.1))
    (htgt : N.graph.tgt e_in ∈ V(C_tgt.1))
    {π_V : V → ℝ} (π_I' : I → ℝ) {π_I : I → ℝ}
    (hIndep : ∀ e ∈ P.basicIndepArcs, N.reducedCost π_V π_I (.inl e) = 0) :
    ∀ e ∈ (P.updateBasis (.inl e_in) v_out toUpper hv_in hv_out hU).basicIndepArcs,
      N.reducedCost (N.shiftComponentPotential
        (P.basicIndepArcs.filter (fun e ↦ (.inl e : Var E I) ≠ v_out)) C_tgt π_V
        ((π_V (N.graph.src e_in) - N.cost e_in) - π_V (N.graph.tgt e_in))) π_I' (.inl e) = 0 := by
  let S_rem := P.basicIndepArcs.filter fun e ↦ (.inl e : Var E I) ≠ v_out
  have hS_rem : ∀ e ∈ S_rem, N.reducedCost π_V π_I' (.inl e) = 0 := fun e he ↦ by
    have heP : e ∈ P.basicIndepArcs := (Finset.mem_filter.mp he).1
    have hind : N.IsIndepArc e := ((P.mem_basicIndepArcs e).mp heP).2
    rw [N.reducedCost_of_isIndepArc π_V π_I' hind, ← N.reducedCost_of_isIndepArc π_V π_I hind]
    exact hIndep e heP
  have hupd : (P.updateBasis (.inl e_in) v_out toUpper hv_in hv_out hU).basicIndepArcs =
      insert e_in S_rem := by
    ext e
    simp only [mem_basicIndepArcs, updateBasis_B, Finset.mem_erase, Finset.mem_insert,
      Sum.inl.injEq, S_rem, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hne_v, rfl | heB⟩, hind⟩
      · exact .inl rfl
      · exact .inr ⟨⟨heB, hind⟩, hne_v⟩
    · rintro (rfl | ⟨⟨heB, hind⟩, hne_v⟩)
      · exact ⟨⟨hne_io.symm, .inl rfl⟩, he_ind⟩
      · exact ⟨⟨hne_v, .inr heB⟩, hind⟩
  rw [hupd]
  exact N.reducedCost_shiftTargetComponent_insert_eq_zero he_ind hne hsrc htgt hS_rem

/-! ### 3. Computational Complexity and Dimension Bounds -/

/-- Dimension bounds `p ≤ r ≤ 3 p` on `D` and `0 ≤ r_a ≤ 2 p` on `\hat{D}` on any valid basis. -/
theorem card_interdep_bounds_of_isValidBasis (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) :
    (Fintype.card I ≤ P.basicInterdepVars.card ∧ P.basicInterdepVars.card ≤ 3 * Fintype.card I) ∧
      (0 ≤ P.basicInterdepArcs.card ∧ P.basicInterdepArcs.card ≤ 2 * Fintype.card I) := by
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  exact ⟨⟨(P.card_interdep_ge_and_componentCount_eq hcard hforest).1,
    P.card_interdep_le_three_mul⟩, ⟨Nat.zero_le _, P.card_interdepArcs_le_two_mul⟩⟩

/-- Sharp characterization of when `\hat{D}` is `0 × 0` (`basicInterdepArcs.card = 0`) on a valid
basis: all `|I|` slack variables are basic *and* `basicIndepArcs` forms a single spanning tree. -/
theorem card_basicInterdepArcs_eq_zero_iff (P : N.BasisPartition) [Nonempty V]
    (hvalid : P.IsValidBasis) :
    P.basicInterdepArcs.card = 0 ↔
      P.basicSlacks.card = Fintype.card I ∧ (N.arcSubgraph P.basicIndepArcs).IsTree := by
  rcases P.isValidBasis_iff.mp hvalid with ⟨hcard, hrank⟩
  have hforest := P.isForest_basicIndepArcs_of_rank_eq hcard hrank
  obtain ⟨hge, hcomp⟩ := P.card_interdep_ge_and_componentCount_eq hcard hforest
  have hsum := P.card_basicInterdepVars_eq_arcs_add_slacks
  have hslk_le : P.basicSlacks.card ≤ Fintype.card I := by
    simpa using Finset.card_le_univ P.basicSlacks
  rw [Graph.isTree_def, ← Graph.componentCount_eq_one_iff]
  exact ⟨fun h0 ↦ ⟨by omega, by omega, hforest⟩, fun ⟨hs, hc, _⟩ ↦ by omega⟩

/-- Memory bound `|V| + |basicArcs| + |basicInterdepVars|^2 ≤ |V| + |E| + 9 |I|^2` (`O(m + n + p^2)`
in Table 1 of the paper). -/
theorem memory_bound_basisDMatrix (P : N.BasisPartition) :
    Fintype.card V + P.basicArcs.card + P.basicInterdepVars.card ^ 2 ≤
      Fintype.card V + Fintype.card E + 9 * Fintype.card I ^ 2 := by
  have he : P.basicArcs.card ≤ Fintype.card E := by simpa using Finset.card_le_univ P.basicArcs
  have hd := P.sq_card_interdep_le
  omega

/-- Single-iteration dominating operation bound `|V| + |basicArcs| + |basicInterdepVars|^3 ≤
|V| + |E| + 27 |I|^3` (`O(m + n + p^3)` in Table 1), alongside `\hat{D}` bound `≤ |V| + |E| +
8 |I|^3` which collapses to `≤ |V| + |E|` (`O(m + n)`) when `basicInterdepArcs.card = 0`. -/
theorem time_bound_basisDMatrix (P : N.BasisPartition) :
    Fintype.card V + P.basicArcs.card + P.basicInterdepVars.card ^ 3 ≤
        Fintype.card V + Fintype.card E + 27 * Fintype.card I ^ 3 ∧
      Fintype.card V + P.basicArcs.card + P.basicInterdepArcs.card ^ 3 ≤
        Fintype.card V + Fintype.card E + 8 * Fintype.card I ^ 3 := by
  have he : P.basicArcs.card ≤ Fintype.card E := by simpa using Finset.card_le_univ P.basicArcs
  have hd := P.cube_card_interdep_le
  have ha := P.card_interdepArcs_le_two_mul
  have ha2 : P.basicInterdepArcs.card ^ 2 ≤ 4 * Fintype.card I ^ 2 := by nlinarith
  have ha3 : P.basicInterdepArcs.card ^ 3 ≤ 8 * Fintype.card I ^ 3 := by nlinarith
  exact ⟨by omega, by omega⟩

/-- Linear scaling `O(m + n)` in the sparse-interdependence regime `|I|^3 ≤ c * |E|`
(`p = O(n^{1/3})`), contrasted with full-tableau dimension `(|V| + |I|) * (|E| + |I|)`. -/
theorem time_bound_linear_of_cube_le (P : N.BasisPartition) {c : ℕ}
    (hp : Fintype.card I ^ 3 ≤ c * Fintype.card E) :
    Fintype.card V + P.basicArcs.card + P.basicInterdepVars.card ^ 3 ≤
        Fintype.card V + (1 + 27 * c) * Fintype.card E ∧
      Fintype.card (V ⊕ I) * Fintype.card (Var E I) =
        (Fintype.card V + Fintype.card I) * (Fintype.card E + Fintype.card I) := by
  have ht := (P.time_bound_basisDMatrix).1
  refine ⟨?_, by simp [Fintype.card_sum]⟩
  calc Fintype.card V + P.basicArcs.card + P.basicInterdepVars.card ^ 3
      ≤ Fintype.card V + Fintype.card E + 27 * Fintype.card I ^ 3 := ht
    _ ≤ Fintype.card V + Fintype.card E + 27 * (c * Fintype.card E) := by nlinarith
    _ = Fintype.card V + (1 + 27 * c) * Fintype.card E := by ring

end BasisPartition

end LidNetwork

/-! ### 4. Genuine-Carrier Counterexample to Unqualified Converse in Appendix A (`r_a = 0`) -/

/-- Valid simplex basis on `counterexampleLidNetwork` (`m = 4, n = 5, p = 1`, standing assumptions
verified in `counterexampleLidNetwork_standing_assumptions`) with `B = {.inl 0, .inl 2, .inl 3,
.inr 0}`: all `p = 1` slack variables are basic (`basicSlacks = {0}`), yet loose parent arc `3`
bridges `{0, 1}` and `{2, 3}` so `basicInterdepArcs = {3}` is nonempty (`\hat{D}` is `1 × 1`). -/
def counterexampleLooseBasis : counterexampleLidNetwork.BasisPartition where
  B := {.inl 0, .inl 2, .inl 3, .inr 0}
  L := {.inl 1, .inl 4}
  U := ∅
  disjoint_BL := by decide
  disjoint_BU := by decide
  disjoint_LU := by decide
  cover := by
    rintro (e | t)
    · fin_cases e <;> decide
    · fin_cases t; decide
  slack_notMem_U := fun _ ↦ by simp
  uncap_notMem_U := fun _ _ ↦ by simp

/-- On `counterexampleLidNetwork`, `counterexampleLooseBasis` is a valid basis whose basic slack
count equals `Fintype.card (Fin 1)` (`= 1`, all `p` slacks basic) while `basicInterdepArcs.card =
1 ≠ 0` (so `\hat{D}` is `1 × 1`, not `0 × 0`). -/
theorem exists_isValidBasis_card_basicSlacks_eq_and_basicInterdepArcs_pos :
    counterexampleLooseBasis.IsValidBasis ∧
      counterexampleLooseBasis.basicSlacks.card = Fintype.card (Fin 1) ∧
      counterexampleLooseBasis.basicInterdepArcs.card = 1 := by
  have hBcard : counterexampleLooseBasis.B.card = 4 := by decide
  have hvalid : counterexampleLooseBasis.IsValidBasis := by
    rw [counterexampleLooseBasis.isValidBasis_iff]
    refine ⟨hBcard, ?_⟩; trans Fintype.card counterexampleLooseBasis.B
    · rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
        LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
      intro y hy
      let b0 : counterexampleLooseBasis.B := ⟨.inl 0, by decide⟩
      let b2 : counterexampleLooseBasis.B := ⟨.inl 2, by decide⟩
      let b3 : counterexampleLooseBasis.B := ⟨.inl 3, by decide⟩
      let bs : counterexampleLooseBasis.B := ⟨.inr 0, by decide⟩
      have huniv : (Finset.univ : Finset counterexampleLooseBasis.B) = {b0, b2, b3, bs} := by decide
      have hsum (r : Fin 4 ⊕ Fin 1) : (counterexampleLooseBasis.basisMatrix *ᵥ y) r =
          counterexampleLooseBasis.basisMatrix r b0 * y b0 +
            (counterexampleLooseBasis.basisMatrix r b2 * y b2 +
              (counterexampleLooseBasis.basisMatrix r b3 * y b3 +
                counterexampleLooseBasis.basisMatrix r bs * y bs)) := by
        simp only [Matrix.mulVec, dotProduct, huniv]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide)]
      have hr0 := (hsum (.inl 0)).symm.trans (congrFun hy (.inl 0))
      have hr1 := (hsum (.inl 1)).symm.trans (congrFun hy (.inl 1))
      have hr2' := (hsum (.inl 2)).symm.trans (congrFun hy (.inl 2))
      have hri := (hsum (.inr 0)).symm.trans (congrFun hy (.inr 0))
      simp only [LidNetwork.BasisPartition.basisMatrix_apply, b0, b2, b3, bs,
        LidNetwork.constraintMatrix_inl_inl, LidNetwork.constraintMatrix_inl_inr,
        LidNetwork.incMatrix_apply, LidNetwork.constraintMatrix_inr_inl,
        LidNetwork.constraintMatrix_inr_inr, LidNetwork.linkingMatrix_apply] at hr0 hr1 hr2' hri
      rw [counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] at hr0 hr1 hr2'
      rw [counterexampleLidNetwork_parent, counterexampleLidNetwork_child,
        counterexampleLidNetwork_alpha] at hri
      norm_num at hr0 hr1 hr2' hri
      have hy0 : y b0 = 0 := by linarith
      have hy2 : y b2 = 0 := by linarith
      have hy3 : y b3 = 0 := by linarith
      have hys : y bs = 0 := by linarith
      ext ⟨e | t, hv⟩
      · fin_cases e <;> first | exact hy0 | exact hy2 | exact hy3 |
          (simp [counterexampleLooseBasis] at hv)
      · fin_cases t; exact hys
    · rw [Fintype.card_coe, hBcard]; decide
  have hslk : counterexampleLooseBasis.basicSlacks = ({0} : Finset (Fin 1)) := by
    ext t; rw [LidNetwork.BasisPartition.mem_basicSlacks]; fin_cases t; decide
  have hint : counterexampleLooseBasis.basicInterdepArcs = ({3} : Finset (Fin 5)) := by
    ext e
    rw [LidNetwork.BasisPartition.mem_basicInterdepArcs, LidNetwork.isInterdepArc_iff,
      LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
    simp only [counterexampleLidNetwork_parent, counterexampleLidNetwork_child]
    fin_cases e <;> simp [counterexampleLooseBasis]
  exact ⟨hvalid, by rw [hslk]; decide, by rw [hint]; decide⟩

/-! ### 5. Genuine-Carrier Counterexample to Appendix A `\Delta s_{ij}^{kl}` Formula -/

/-- `4`-node, `5`-arc, `1`-interdependence network (`5 > 4 > 1`) sharing the graph and linking
constraint (`x 4 ≤ x 3`) of `counterexampleLidNetwork`, with balanced supply `![3, -1, 1, -3]` and
costs `![2, 2, 2, 2, 0]` admitting a strictly feasible basic solution for `B = {0, 2, 3, s_0}` in
which entering child arc `4` is an eligible Case-2 pivot with basic linked slack `0`. -/
def counterexamplePivotNetwork : LidNetwork (Fin 4) (Fin 5) (Fin 1) where
  graph := counterexampleLidNetwork.graph
  supply := ![3, -1, 1, -3]
  sum_supply_eq_zero := by simp [Fin.sum_univ_four]
  cost := ![2, 2, 2, 2, 0]
  cap := fun _ ↦ (10 : ℝ)
  cap_nonneg := fun _ ↦ WithTop.coe_le_coe.mpr (by norm_num)
  parent := fun _ ↦ 3
  child := fun _ ↦ 4
  parent_injective := fun i j _ ↦ Subsingleton.elim i j
  child_injective := fun i j _ ↦ Subsingleton.elim i j
  parent_ne_child := fun _ _ ↦ by decide
  alpha := fun _ ↦ 1
  beta := fun _ ↦ 0
  bound_nonneg := fun _ _ hx _ ↦ by linarith

/-- Valid simplex basis on `counterexamplePivotNetwork` with `B = {.inl 0, .inl 2, .inl 3,
.inr 0}`, `L = {.inl 1, .inl 4}`, and `U = ∅`. -/
def counterexamplePivotBasis : counterexamplePivotNetwork.BasisPartition where
  B := {.inl 0, .inl 2, .inl 3, .inr 0}
  L := {.inl 1, .inl 4}
  U := ∅
  disjoint_BL := by decide
  disjoint_BU := by decide
  disjoint_LU := by decide
  cover := by
    rintro (e | t)
    · fin_cases e <;> decide
    · fin_cases t; decide
  slack_notMem_U := fun _ ↦ by simp
  uncap_notMem_U := fun _ _ ↦ by simp

/-- Genuine-carrier Case-2 pivot counterexample to `app_basis.tex` line 63: on
`counterexamplePivotNetwork` (`5 > 4 > 1`, connected graph with independent spanning tree
`{0, 1, 2}`), `counterexamplePivotBasis` is a valid basis with feasible basic solution
`(![1, 0, 3, 2, 0], ![2])`, potentials `(![2, 0, 0, -2], ![0])` vanish on `B` and give negative
reduced cost `-2` on entering child arc `4`, `4 : 1 → 3` crosses distinct components of
`basicIndepArcs = {0, 2}`, linked slack `0` is basic (`0 ∈ basicSlacks`), `(x + 1 • Δx, s + 1 •
Δs)` remains `LIDM-B`-feasible with lower objective, and the unique unit pivot direction has
`Δs 0 = -2 ≠ counterexamplePivotNetwork.linkCoeff 4 = 1` (and `≠ -1`). -/
theorem exists_case2_pivot_basicSlack_ne_linkCoeff :
    Fintype.card (Fin 5) > Fintype.card (Fin 4) ∧ Fintype.card (Fin 4) > Fintype.card (Fin 1) ∧
      (∀ e ∈ ({0, 1, 2} : Finset (Fin 5)), counterexamplePivotNetwork.IsIndepArc e) ∧
      (counterexamplePivotNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))).IsTree ∧
      (counterexamplePivotNetwork.arcSubgraph Finset.univ).Connected ∧
      counterexamplePivotBasis.IsValidBasis ∧
      (0 : Fin 1) ∈ counterexamplePivotBasis.basicSlacks ∧
      counterexamplePivotNetwork.IsLidBFeasible ![1, 0, 3, 2, 0] ![2] ∧
      counterexamplePivotBasis.IsBasicAssignment ![1, 0, 3, 2, 0] ![2] ∧
      (∀ v ∈ counterexamplePivotBasis.B,
        counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0] v = 0) ∧
      counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0] (.inl 4) = -2 ∧
      ((counterexamplePivotNetwork.arcSubgraph
        counterexamplePivotBasis.basicIndepArcs).connectedComponentOf
          (counterexamplePivotNetwork.graph.src 4) (Set.mem_univ _) ≠
        (counterexamplePivotNetwork.arcSubgraph
          counterexamplePivotBasis.basicIndepArcs).connectedComponentOf
          (counterexamplePivotNetwork.graph.tgt 4) (Set.mem_univ _)) ∧
      ∃! Δxs : (Fin 5 → ℝ) × (Fin 1 → ℝ),
        counterexamplePivotBasis.IsPivotDirection (.inl 4) Δxs.1 Δxs.2 ∧
          counterexamplePivotNetwork.IsLidBFeasible
            (![1, 0, 3, 2, 0] + (1 : ℝ) • Δxs.1) (![2] + (1 : ℝ) • Δxs.2) ∧
          counterexamplePivotNetwork.obj (![1, 0, 3, 2, 0] + (1 : ℝ) • Δxs.1) <
            counterexamplePivotNetwork.obj ![1, 0, 3, 2, 0] ∧
          Δxs.2 0 = -2 ∧ Δxs.2 0 ≠ counterexamplePivotNetwork.linkCoeff 4 ∧
          Δxs.2 0 ≠ -counterexamplePivotNetwork.linkCoeff 4 := by
  have hind_iff (e : Fin 5) :
      counterexamplePivotNetwork.IsIndepArc e ↔ (e = 0 ∨ e = 1 ∨ e = 2) := by
    rw [LidNetwork.isIndepArc_iff, LidNetwork.isInterdepArc_iff,
      LidNetwork.isParentArc_iff, LidNetwork.isChildArc_iff]
    fin_cases e <;> simp [counterexamplePivotNetwork]
  have htree : (counterexamplePivotNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))).IsTree := by
    change (counterexampleLidNetwork.arcSubgraph ({0, 1, 2} : Finset (Fin 5))).IsTree
    exact counterexampleLidNetwork_standing_assumptions.2.2.2.1
  have hconn : (counterexamplePivotNetwork.arcSubgraph Finset.univ).Connected := by
    change (counterexampleLidNetwork.arcSubgraph Finset.univ).Connected
    exact counterexampleLidNetwork_standing_assumptions.2.2.2.2.1
  have hBcard : counterexamplePivotBasis.B.card = 4 := by decide
  have hvalid : counterexamplePivotBasis.IsValidBasis := by
    rw [counterexamplePivotBasis.isValidBasis_iff]
    refine ⟨hBcard, ?_⟩; trans Fintype.card counterexamplePivotBasis.B
    · rw [Matrix.rank_eq_card_iff_mulVec_injective, ← Matrix.coe_mulVecLin,
        LinearMap.ker_eq_bot.symm, LinearMap.ker_eq_bot']
      intro y hy
      let b0 : counterexamplePivotBasis.B := ⟨.inl 0, by decide⟩
      let b2 : counterexamplePivotBasis.B := ⟨.inl 2, by decide⟩
      let b3 : counterexamplePivotBasis.B := ⟨.inl 3, by decide⟩
      let bs : counterexamplePivotBasis.B := ⟨.inr 0, by decide⟩
      have huniv : (Finset.univ : Finset counterexamplePivotBasis.B) = {b0, b2, b3, bs} := by
        decide
      have hsum (r : Fin 4 ⊕ Fin 1) : (counterexamplePivotBasis.basisMatrix *ᵥ y) r =
          counterexamplePivotBasis.basisMatrix r b0 * y b0 +
            (counterexamplePivotBasis.basisMatrix r b2 * y b2 +
              (counterexamplePivotBasis.basisMatrix r b3 * y b3 +
                counterexamplePivotBasis.basisMatrix r bs * y bs)) := by
        simp only [Matrix.mulVec, dotProduct, huniv]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_pair (by decide)]
      have hr0 := (hsum (.inl 0)).symm.trans (congrFun hy (.inl 0))
      have hr1 := (hsum (.inl 1)).symm.trans (congrFun hy (.inl 1))
      have hr2' := (hsum (.inl 2)).symm.trans (congrFun hy (.inl 2))
      have hri := (hsum (.inr 0)).symm.trans (congrFun hy (.inr 0))
      simp only [LidNetwork.BasisPartition.basisMatrix_apply, b0, b2, b3, bs,
        LidNetwork.constraintMatrix_inl_inl, LidNetwork.constraintMatrix_inl_inr,
        LidNetwork.incMatrix_apply, LidNetwork.constraintMatrix_inr_inl,
        LidNetwork.constraintMatrix_inr_inr, LidNetwork.linkingMatrix_apply] at hr0 hr1 hr2' hri
      change _ = 0 at hr0 hr1 hr2' hri
      simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt] at hr0 hr1 hr2' hri
      norm_num at hr0 hr1 hr2' hri
      have hy0 : y b0 = 0 := by linarith
      have hy2 : y b2 = 0 := by linarith
      have hy3 : y b3 = 0 := by linarith
      have hys : y bs = 0 := by linarith
      ext ⟨e | t, hv⟩
      · fin_cases e <;> first | exact hy0 | exact hy2 | exact hy3 |
          (simp [counterexamplePivotBasis] at hv)
      · fin_cases t; exact hys
    · rw [Fintype.card_coe, hBcard]; decide
  have hbas_ind : counterexamplePivotBasis.basicIndepArcs = ({0, 2} : Finset (Fin 5)) := by
    ext e; rw [LidNetwork.BasisPartition.mem_basicIndepArcs, hind_iff]; fin_cases e <;> decide
  have hne_comp :
      (counterexamplePivotNetwork.arcSubgraph
        counterexamplePivotBasis.basicIndepArcs).connectedComponentOf
          (counterexamplePivotNetwork.graph.src 4) (Set.mem_univ _) ≠
        (counterexamplePivotNetwork.arcSubgraph
          counterexamplePivotBasis.basicIndepArcs).connectedComponentOf
          (counterexamplePivotNetwork.graph.tgt 4) (Set.mem_univ _) := by
    intro hcomp
    have hreach := (Graph.connectedComponentOf_eq_connectedComponentOf_iff _ _).mp hcomp
    have hwalk : ∀ {u v : Fin 4},
        (counterexamplePivotNetwork.arcSubgraph
          counterexamplePivotBasis.basicIndepArcs).Walk u v →
          (u = 0 ∨ u = 1) → (v = 0 ∨ v = 1) := by
      intro u v w hu
      induction w with
      | nil => exact hu
      | @cons a b c e hlink _ ih =>
        rw [LidNetwork.arcSubgraph_def] at hlink
        obtain ⟨hmem, hpair⟩ :=
          (counterexamplePivotNetwork.graph.restrictGraph_isLink _ e a b).mp hlink
        rw [hbas_ind] at hmem
        have hstep : b = 0 ∨ b = 1 := by
          rcases Finset.mem_insert.mp hmem with rfl | he2
          · change (counterexampleLidNetwork.graph.src 0 = a ∧
                counterexampleLidNetwork.graph.tgt 0 = b) ∨
                (counterexampleLidNetwork.graph.src 0 = b ∧
                counterexampleLidNetwork.graph.tgt 0 = a) at hpair
            rw [counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] at hpair
            rcases hpair with ⟨_, rfl⟩ | ⟨rfl, _⟩
            · exact .inr rfl
            · exact .inl rfl
          · rw [Finset.mem_singleton.mp he2] at hpair
            change (counterexampleLidNetwork.graph.src 2 = a ∧
                counterexampleLidNetwork.graph.tgt 2 = b) ∨
                (counterexampleLidNetwork.graph.src 2 = b ∧
                counterexampleLidNetwork.graph.tgt 2 = a) at hpair
            rw [counterexampleLidNetwork_src, counterexampleLidNetwork_tgt] at hpair
            rcases hpair with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
              (rcases hu with h0 | h0 <;> simp at h0)
        exact ih hstep
    exact hreach.elim fun w ↦ by
      have h1 : (counterexamplePivotNetwork.graph.src 4 = 0 ∨
          counterexamplePivotNetwork.graph.src 4 = 1) := by
        change counterexampleLidNetwork.graph.src 4 = 0 ∨
          counterexampleLidNetwork.graph.src 4 = 1
        rw [counterexampleLidNetwork_src]; exact .inr rfl
      have h3 := hwalk w h1
      have htgt : counterexamplePivotNetwork.graph.tgt 4 = 3 := by
        change counterexampleLidNetwork.graph.tgt 4 = 3
        rw [counterexampleLidNetwork_tgt]; rfl
      rw [htgt] at h3
      rcases h3 with h30 | h30 <;> simp at h30
  have hslk : (0 : Fin 1) ∈ counterexamplePivotBasis.basicSlacks := by
    rw [LidNetwork.BasisPartition.mem_basicSlacks]; decide
  have hfeas : counterexamplePivotNetwork.IsLidBFeasible ![1, 0, 3, 2, 0] ![2] := by
    rw [LidNetwork.isLidBFeasible_iff, LidNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff]
    refine ⟨⟨?_, fun t ↦ by fin_cases t; simp [counterexamplePivotNetwork]⟩,
      fun e ↦ ?_, fun t ↦ by fin_cases t; norm_num⟩
    · ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply]
      fin_cases i <;> simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt] <;> norm_num
    · change 0 ≤ ![1, 0, 3, 2, 0] e ∧ ((![1, 0, 3, 2, 0] e : ℝ) : WithTop ℝ) ≤ (10 : ℝ)
      fin_cases e <;> exact ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num)⟩
  have hbas : counterexamplePivotBasis.IsBasicAssignment ![1, 0, 3, 2, 0] ![2] := by
    rw [LidNetwork.BasisPartition.isBasicAssignment_iff]
    refine ⟨fun v hv ↦ ?_, fun e he ↦ ?_⟩
    · have hv' : v = .inl 1 ∨ v = .inl 4 := by
        simpa [counterexamplePivotBasis] using hv
      rcases hv' with rfl | rfl <;> rfl
    · rw [LidNetwork.BasisPartition.mem_upperArcs] at he; simp [counterexamplePivotBasis] at he
  have hrcB : ∀ v ∈ counterexamplePivotBasis.B,
      counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0] v = 0 := by
    intro v hv
    have hv' : v = .inl 0 ∨ v = .inl 2 ∨ v = .inl 3 ∨ v = .inr 0 := by
      simpa [counterexamplePivotBasis] using hv
    rcases hv' with rfl | rfl | rfl | rfl
    · rw [counterexamplePivotNetwork.reducedCost_of_isIndepArc _ _ ((hind_iff 0).mpr (.inl rfl))]
      simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt]
      norm_num
    · rw [counterexamplePivotNetwork.reducedCost_of_isIndepArc _ _
        ((hind_iff 2).mpr (.inr (.inr rfl)))]
      simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt]
      norm_num
    · change counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0]
        (.inl (counterexamplePivotNetwork.parent 0)) = 0
      rw [counterexamplePivotNetwork.reducedCost_parent]
      simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt]
      norm_num
    · rw [counterexamplePivotNetwork.reducedCost_inr]; simp
  have hrc4 : counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0] (.inl 4) = -2 := by
    change counterexamplePivotNetwork.reducedCost ![2, 0, 0, -2] ![0]
      (.inl (counterexamplePivotNetwork.child 0)) = -2
    rw [counterexamplePivotNetwork.reducedCost_child]
    simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
      counterexampleLidNetwork_tgt]
    norm_num
  have hdir : counterexamplePivotBasis.IsPivotDirection (.inl 4) ![1, 0, -1, -1, 1] ![-2] := by
    rw [counterexamplePivotBasis.isPivotDirection_iff]
    refine ⟨?_, rfl, fun v hv hne ↦ ?_⟩
    · rw [counterexamplePivotNetwork.constraintMatrix_def, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, add_zero, Matrix.one_mulVec]
      ext (i | t)
      · simp only [Sum.elim_inl, Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
          LidNetwork.incMatrix_apply]
        fin_cases i <;> simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
          counterexampleLidNetwork_tgt] <;> norm_num
      · fin_cases t
        simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
          LidNetwork.linkingMatrix_mulVec_apply, counterexamplePivotNetwork]
        norm_num
    · rcases v with e | t
      · have heL : e = 1 := by
          have hv' : (.inl e : Var (Fin 5) (Fin 1)) ∈ counterexamplePivotBasis.L ∨
              (.inl e : Var (Fin 5) (Fin 1)) ∈ counterexamplePivotBasis.U := by
            rcases counterexamplePivotBasis.cover (.inl e) with hB | hL | hU
            · exact absurd hB hv
            · exact .inl hL
            · exact .inr hU
          rcases hv' with hL | hU
          · have : (.inl e : Var (Fin 5) (Fin 1)) = .inl 1 ∨
                (.inl e : Var (Fin 5) (Fin 1)) = .inl 4 := by
              simpa [counterexamplePivotBasis] using hL
            rcases this with h | h
            · exact Sum.inl.inj h
            · exact absurd h hne
          · simp [counterexamplePivotBasis] at hU
        subst heL; rfl
      · fin_cases t; exact absurd (by decide : (.inr 0 : Var (Fin 5) (Fin 1)) ∈
          counterexamplePivotBasis.B) hv
  have hadd_x : (![1, 0, 3, 2, 0] + (1 : ℝ) • ![1, 0, -1, -1, 1] : Fin 5 → ℝ) =
      ![2, 0, 2, 1, 1] := by
    ext e; fin_cases e <;> norm_num
  have hadd_s : (![2] + (1 : ℝ) • ![-2] : Fin 1 → ℝ) = ![0] := by
    ext t; fin_cases t; norm_num
  have hstep_feas : counterexamplePivotNetwork.IsLidBFeasible
      (![1, 0, 3, 2, 0] + (1 : ℝ) • ![1, 0, -1, -1, 1]) (![2] + (1 : ℝ) • ![-2]) := by
    rw [hadd_x, hadd_s, LidNetwork.isLidBFeasible_iff,
      LidNetwork.constraintMatrix_mulVec_elim_eq_rhs_iff]
    refine ⟨⟨?_, fun t ↦ by fin_cases t; simp [counterexamplePivotNetwork]⟩,
      fun e ↦ ?_, fun t ↦ by fin_cases t; norm_num⟩
    · ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, LidNetwork.incMatrix_apply]
      fin_cases i <;> simp only [counterexamplePivotNetwork, counterexampleLidNetwork_src,
        counterexampleLidNetwork_tgt] <;> norm_num
    · change 0 ≤ ![2, 0, 2, 1, 1] e ∧ ((![2, 0, 2, 1, 1] e : ℝ) : WithTop ℝ) ≤ (10 : ℝ)
      fin_cases e <;> exact ⟨by norm_num, WithTop.coe_le_coe.mpr (by norm_num)⟩
  have hobj_lt : counterexamplePivotNetwork.obj
      (![1, 0, 3, 2, 0] + (1 : ℝ) • ![1, 0, -1, -1, 1]) <
      counterexamplePivotNetwork.obj ![1, 0, 3, 2, 0] := by
    rw [hadd_x, LidNetwork.obj_def, LidNetwork.obj_def]
    simp [Fin.sum_univ_five, counterexamplePivotNetwork]
    norm_num
  have hlink4 : counterexamplePivotNetwork.linkCoeff 4 = 1 := by
    change counterexamplePivotNetwork.linkCoeff (counterexamplePivotNetwork.child 0) = 1
    exact counterexamplePivotNetwork.linkCoeff_child 0
  refine ⟨by decide, by decide, fun e he ↦ ?_, htree, hconn, hvalid, hslk, hfeas, hbas, hrcB,
    hrc4, hne_comp, ⟨(![1, 0, -1, -1, 1], ![-2]), ⟨hdir, hstep_feas, hobj_lt, rfl, ?_, ?_⟩, ?_⟩⟩
  · rw [hind_iff]; fin_cases e <;> simp at he ⊢
  · rw [hlink4]; norm_num
  · rw [hlink4]; norm_num
  · rintro ⟨Δx', Δs'⟩ ⟨hd', _⟩
    obtain ⟨hx_eq, hs_eq⟩ := hd'.unique hvalid hdir
    exact Prod.ext hx_eq hs_eq

end Papers.arxiv_2102_05248
