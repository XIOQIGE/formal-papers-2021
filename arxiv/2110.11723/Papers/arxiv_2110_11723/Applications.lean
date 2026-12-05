module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goran Zuzic, "A Simple Boosting Framework
   for Transshipment", arXiv:2110.11723, https://arxiv.org/abs/2110.11723. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11723.Boosting
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications: Emulators, Spanners, and Linear Cost Approximators

This module formalizes Section 4 (`sec:applications`) of Goran Zuzic,
*A Simple Boosting Framework for Transshipment* (`arXiv:2110.11723`):

* Section 4.1 (`sec:application-spanners-emulators`): emulators, spanners, Theorem 4.1
  (`theorem:preconditioning-by-spanners`, lifting a dual-only preconditioner across an emulator),
  and both extensions in the Remark (`main.tex:423`: primal-dual lifting across a spanner and
  primal-dual lifting across an emulator equipped with an explicit edge-to-walk embedding).
* Section 4.2 (`sec:linear-cost-approximators`): Definition 4.2 (`def:linear-cost-approximator`),
  the column-norm subclaim (`main.tex:450`), Theorem 4.3 (`main.tex:446-458`, converting any linear
  cost approximator `P` into a dual-only preconditioner `φ(d) = Pᵀ sign(P d)`), and Corollary 4.4
  (`corollary:linear-cost-approximator-gives-algorithms`).
* Concrete non-degenerate joint non-vacuity witnesses (`joint_nonvacuity_witness`) on a weighted
  triangle `K₃` with non-uniform edge weights `(1, 1, 3/2)`, distortion `β = 4/3 > 1`,
  approximation factor `α = 4/3 > 1`, and optimal transshipment cost `3/2 > 0`.

## Main definitions

* `Papers.arxiv_2110_11723.IsEmulator`, `IsSpanner`: weighted emulators and spanners on
  `SimpleGraph.WeightedGraph V`.
* `Papers.arxiv_2110_11723.DualOnlyPreconditioner.ofEmulator`, `Preconditioner.ofSpanner`,
  `Preconditioner.ofEmulatorWithEmbedding`: preconditioner lifting constructions.
* `Papers.arxiv_2110_11723.IsLinearCostApproximator`,
  `dualOnlyPreconditionerOfLinearCostApproximator`: Definition 4.2 and Theorem 4.3.

## Main results

* `Papers.arxiv_2110_11723.DualOnlyPreconditioner.ofEmulator` (Theorem 4.1,
  `theorem:preconditioning-by-spanners`).
* `Papers.arxiv_2110_11723.Preconditioner.ofSpanner` and
  `Preconditioner.ofEmulatorWithEmbedding` (Section 4.1 Remark, `main.tex:423`).
* `Papers.arxiv_2110_11723.dualNorm_transpose_mulVec_le_of_linearCostApproximator`
  (Section 4.2 subclaim, `main.tex:450`).
* `Papers.arxiv_2110_11723.dualOnlyPreconditionerOfLinearCostApproximator`
  (Theorem 4.3, `main.tex:446-458`).
* `Papers.arxiv_2110_11723.linearCostApproximator_ts_booster`
  (Corollary 4.4, `corollary:linear-cost-approximator-gives-algorithms`).
* `Papers.arxiv_2110_11723.joint_nonvacuity_witness`: concrete non-degenerate witness inhabiting
  all structures and main theorems jointly on a non-isometric weighted triangle.
-/

public section

open Finset Matrix Real
open SimpleGraph

namespace Papers.arxiv_2110_11723

section EmulatorDefs

variable {V : Type*}

/-- A weighted graph `H` on the same vertex set `V` is a `β`-approximate **emulator** of `G`
(`main.tex:406`) if `dist_G(u, v) ≤ dist_H(u, v) ≤ β · dist_G(u, v)` for all `u, v ∈ V`. -/
def IsEmulator (G H : WeightedGraph V) (β : ℝ) : Prop :=
  ∀ u v : V,
    SimpleGraph.vertexDist G.graph G.weight u v ≤ SimpleGraph.vertexDist H.graph H.weight u v ∧
      SimpleGraph.vertexDist H.graph H.weight u v ≤
        β * SimpleGraph.vertexDist G.graph G.weight u v

/-- A weighted graph `H` is a `β`-approximate **spanner** of `G` (`main.tex:406, 423`) if `H` is
a subgraph of `G` with matching edge weights on `E_H` and a `β`-approximate emulator of `G`. -/
def IsSpanner (G H : WeightedGraph V) (β : ℝ) : Prop :=
  H.graph ≤ G.graph ∧
    (∀ u v : V, H.graph.Adj u v → H.weight s(u, v) = G.weight s(u, v)) ∧
    IsEmulator G H β

/-- Every `β`-approximate spanner is a `β`-approximate emulator. -/
theorem IsSpanner.isEmulator {G H : WeightedGraph V} {β : ℝ} (h : IsSpanner G H β) :
    IsEmulator G H β :=
  h.2.2

/-- On a finite nontrivial vertex set, every `β`-approximate emulator has distortion `1 ≤ β`. -/
theorem IsEmulator.one_le_beta [Finite V] [Nontrivial V] {G H : WeightedGraph V} {β : ℝ}
    (h : IsEmulator G H β) : 1 ≤ β := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hpos : 0 < SimpleGraph.vertexDist G.graph G.weight u v :=
    SimpleGraph.vertexDist_pos_of_ne (fun _ _ hadj ↦ G.weight_pos hadj) (G.connected u v) huv
  rcases h u v with ⟨h1, h2⟩
  nlinarith

end EmulatorDefs

section EmulatorsAndSpanners

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Dual Lipschitz transfer across a `β`-approximate emulator (`main.tex:418-421`):
if `‖W_H⁻¹ B_Hᵀ φ‖_∞ ≤ α` and `H` is a `β`-approximate emulator of `G`, then
`‖W_G⁻¹ B_Gᵀ φ‖_∞ ≤ α · β`. -/
theorem dualNorm_le_mul_of_isEmulator [Nontrivial V]
    (G H : WeightedGraph V) [DecidableRel G.graph.Adj] [DecidableRel H.graph.Adj]
    {α β : ℝ} (hEm : IsEmulator G H β) {φ : V → ℝ} (hφ : dualNorm H φ ≤ α) :
    dualNorm G φ ≤ α * β := by
  have hα : 0 ≤ α := (dualNorm_nonneg H φ).trans hφ
  have hβ1 : 1 ≤ β := hEm.one_le_beta
  have hβ : 0 ≤ β := by linarith
  rw [dualNorm_le_iff G (mul_nonneg hα hβ)]
  intro e
  obtain ⟨q, _, hq_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (fun _ _ hadj ↦ H.weight_nonneg hadj) (H.connected e.src e.dst)
  have hlip : |φ e.src - φ e.dst| ≤ dualNorm H φ * SimpleGraph.walkLength H.weight q :=
    abs_sub_le_dualNorm_mul_walkLength H φ q
  have hdist_H : SimpleGraph.vertexDist H.graph H.weight e.src e.dst ≤
      β * SimpleGraph.vertexDist G.graph G.weight e.src e.dst := (hEm e.src e.dst).2
  have hdist_G : SimpleGraph.vertexDist G.graph G.weight e.src e.dst ≤ e.weight := by
    rw [DirectedEdge.weight_eq]
    exact SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ G.weight_nonneg hadj) e.adj
  calc
    |φ e.src - φ e.dst| ≤ dualNorm H φ * SimpleGraph.walkLength H.weight q := hlip
    _ = dualNorm H φ * SimpleGraph.vertexDist H.graph H.weight e.src e.dst := by rw [hq_len]
    _ ≤ α * SimpleGraph.vertexDist H.graph H.weight e.src e.dst :=
        mul_le_mul_of_nonneg_right hφ
          (SimpleGraph.vertexDist_nonneg (fun _ _ hadj ↦ H.weight_nonneg hadj) _ _)
    _ ≤ α * (β * SimpleGraph.vertexDist G.graph G.weight e.src e.dst) :=
        mul_le_mul_of_nonneg_left hdist_H hα
    _ ≤ α * (β * e.weight) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist_G hβ) hα
    _ = α * β * e.weight := by ring

/-- Pushing a flow `f_H` on `H` along an explicit embedding of every directed edge `e` of `H`
into a walk in `G` (`main.tex:416, 423`). -/
def embedFlow (G H : WeightedGraph V) [DecidableRel H.graph.Adj]
    (embed : (e : DirectedEdge H) → G.graph.Walk e.src e.dst)
    (fH : DirectedEdge H → ℝ) : DirectedEdge G → ℝ :=
  ∑ e : DirectedEdge H, fH e • walkFlow G (embed e)

/-- `embedFlow` preserves the routed demand: if `B_H f_H = d`, then
`B_G (embedFlow G H embed f_H) = d`. -/
theorem routes_embedFlow (G H : WeightedGraph V) [DecidableRel G.graph.Adj]
    [DecidableRel H.graph.Adj]
    (embed : (e : DirectedEdge H) → G.graph.Walk e.src e.dst)
    {fH : DirectedEdge H → ℝ} {d : V → ℝ} (hroute : Routes H fH d) :
    Routes G (embedFlow G H embed fH) d := by
  have hsum : Routes G (embedFlow G H embed fH)
      (∑ e : DirectedEdge H, fH e • (Pi.single e.src (1 : ℝ) - Pi.single e.dst 1)) :=
    routes_sum G univ (fun e ↦ fH e • walkFlow G (embed e))
      (fun e ↦ fH e • (Pi.single e.src 1 - Pi.single e.dst 1))
      fun e _ ↦ routes_smul G (routes_walkFlow G (embed e)) (fH e)
  have heq : ∑ e : DirectedEdge H, fH e • (Pi.single e.src (1 : ℝ) - Pi.single e.dst 1) = d := by
    rw [← (routes_iff H).mp hroute]
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply,
      Matrix.mulVec, dotProduct, incidenceMatrix_apply]
    refine sum_congr rfl fun e _ ↦ ?_
    ring
  rwa [heq] at hsum

/-- If every embedded walk in `G` has length at most the edge weight in `H`, then `embedFlow`
does not increase flow cost (`main.tex:416`). -/
theorem flowCost_embedFlow_le (G H : WeightedGraph V) [DecidableRel G.graph.Adj]
    [DecidableRel H.graph.Adj]
    (embed : (e : DirectedEdge H) → G.graph.Walk e.src e.dst)
    (hlen : ∀ e : DirectedEdge H, SimpleGraph.walkLength G.weight (embed e) ≤ e.weight)
    (fH : DirectedEdge H → ℝ) :
    flowCost G (embedFlow G H embed fH) ≤ flowCost H fH := by
  calc
    flowCost G (embedFlow G H embed fH)
        ≤ ∑ e : DirectedEdge H, flowCost G (fH e • walkFlow G (embed e)) :=
          flowCost_sum_le G univ _
    _ = ∑ e : DirectedEdge H, |fH e| * flowCost G (walkFlow G (embed e)) :=
          sum_congr rfl fun e _ ↦ flowCost_smul G (fH e) _
    _ ≤ ∑ e : DirectedEdge H, |fH e| * SimpleGraph.walkLength G.weight (embed e) :=
          sum_le_sum fun e _ ↦
            mul_le_mul_of_nonneg_left (flowCost_walkFlow_le G (embed e)) (abs_nonneg _)
    _ ≤ ∑ e : DirectedEdge H, |fH e| * e.weight :=
          sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hlen e) (abs_nonneg _)
    _ = flowCost H fH := by
          rw [flowCost_eq]
          exact sum_congr rfl fun e _ ↦ mul_comm _ _

/-- **Theorem 4.1 (`theorem:preconditioning-by-spanners`, `main.tex:410-422`)**:
Let `H` be a `β`-approximate emulator of `G`. Any `α`-approximate dual-only preconditioner on `H`
is an `(α · β)`-approximate dual-only preconditioner on `G` (using the exact same potential map). -/
def DualOnlyPreconditioner.ofEmulator [Nontrivial V]
    (G H : WeightedGraph V) [DecidableRel G.graph.Adj] [DecidableRel H.graph.Adj]
    {α β : ℝ} (hEm : IsEmulator G H β) (P : DualOnlyPreconditioner H α) :
    DualOnlyPreconditioner G (α * β) where
  potential := P.potential
  dual_feas d hd := dualNorm_le_mul_of_isEmulator G H hEm (P.dual_feas d hd)
  exists_primal d hd := by
    obtain ⟨fH, hfH_route, hfH_sd⟩ := P.exists_primal d hd
    have hpath : ∀ e : DirectedEdge H,
        ∃ p : G.graph.Walk e.src e.dst, SimpleGraph.walkLength G.weight p ≤ e.weight := by
      intro e
      obtain ⟨p, _, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
        (fun _ _ hadj ↦ G.weight_nonneg hadj) (G.connected e.src e.dst)
      refine ⟨p, ?_⟩
      rw [hp_len]
      have h1 : SimpleGraph.vertexDist G.graph G.weight e.src e.dst ≤
          SimpleGraph.vertexDist H.graph H.weight e.src e.dst := (hEm e.src e.dst).1
      have h2 : SimpleGraph.vertexDist H.graph H.weight e.src e.dst ≤ e.weight := by
        rw [DirectedEdge.weight_eq]
        exact SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ H.weight_nonneg hadj) e.adj
      exact h1.trans h2
    let embed : (e : DirectedEdge H) → G.graph.Walk e.src e.dst := fun e ↦ (hpath e).choose
    have hlen : ∀ e : DirectedEdge H, SimpleGraph.walkLength G.weight (embed e) ≤ e.weight :=
      fun e ↦ (hpath e).choose_spec
    exact ⟨embedFlow G H embed fH, routes_embedFlow G H embed hfH_route,
      (flowCost_embedFlow_le G H embed hlen fH).trans hfH_sd⟩

/-- **Section 4.1 Remark (`main.tex:423`, spanner extension)**:
Given a primal-dual `α`-approximate preconditioner on a `β`-approximate spanner `H` of `G`,
zero-extending the returned flow `f_H` to `E_G` produces a primal-dual `(α · β)`-approximate
preconditioner on `G`. -/
def Preconditioner.ofSpanner [Nontrivial V]
    (G H : WeightedGraph V) [DecidableRel G.graph.Adj] [DecidableRel H.graph.Adj]
    {α β : ℝ} (hSp : IsSpanner G H β) (P : Preconditioner H α) :
    Preconditioner G (α * β) where
  flow d e :=
    if h : H.graph.Adj e.src e.dst then
      P.flow d ⟨e.src, e.dst, e.lt, h⟩
    else
      0
  potential := P.potential
  routes d hd := by
    let lift : DirectedEdge H → DirectedEdge G :=
      fun e ↦ ⟨e.src, e.dst, e.lt, hSp.1 e.adj⟩
    rw [routes_iff]
    refine Eq.trans ?_ ((routes_iff H).mp (P.routes d hd))
    funext v
    simp only [Matrix.mulVec, dotProduct]
    have hfilt :
        ∑ e : DirectedEdge G, incidenceMatrix G v e *
            (if h : H.graph.Adj e.src e.dst then P.flow d ⟨e.src, e.dst, e.lt, h⟩ else 0) =
          ∑ e ∈ univ.filter (fun e : DirectedEdge G ↦ H.graph.Adj e.src e.dst),
            incidenceMatrix G v e *
              (if h : H.graph.Adj e.src e.dst then P.flow d ⟨e.src, e.dst, e.lt, h⟩ else 0) := by
      symm
      refine sum_subset (filter_subset _ _) fun e _ hnot ↦ ?_
      have hn : ¬ H.graph.Adj e.src e.dst := by
        simpa only [mem_filter, mem_univ, true_and] using hnot
      simp [hn]
    rw [hfilt]
    symm
    refine sum_nbij' (fun eH ↦ lift eH)
      (fun eG ↦ if h : H.graph.Adj eG.src eG.dst then ⟨eG.src, eG.dst, eG.lt, h⟩ else
        (nonempty_directedEdge H).some)
      (fun eH _ ↦ mem_filter.mpr ⟨mem_univ _, eH.adj⟩) (fun _ _ ↦ mem_univ _)
      (fun eH _ ↦ by simp [lift, eH.adj])
      (fun eG heG ↦ by
        have hadj : H.graph.Adj eG.src eG.dst := (mem_filter.mp heG).2
        simp [lift, hadj])
      (fun eH _ ↦ by simp only [lift, eH.adj, ↓reduceDIte, incidenceMatrix_apply])
  dual_feas d hd := dualNorm_le_mul_of_isEmulator G H hSp.isEmulator (P.dual_feas d hd)
  strong_duality d hd := by
    let lift : DirectedEdge H → DirectedEdge G :=
      fun e ↦ ⟨e.src, e.dst, e.lt, hSp.1 e.adj⟩
    have hcost_eq :
        flowCost G (fun e : DirectedEdge G ↦
            if h : H.graph.Adj e.src e.dst then P.flow d ⟨e.src, e.dst, e.lt, h⟩ else 0) =
          flowCost H (P.flow d) := by
      rw [flowCost_eq, flowCost_eq]
      have hfilt :
          ∑ e : DirectedEdge G, e.weight *
              |if h : H.graph.Adj e.src e.dst then P.flow d ⟨e.src, e.dst, e.lt, h⟩ else 0| =
            ∑ e ∈ univ.filter (fun e : DirectedEdge G ↦ H.graph.Adj e.src e.dst),
              e.weight *
                |if h : H.graph.Adj e.src e.dst then P.flow d ⟨e.src, e.dst, e.lt, h⟩ else 0| := by
        symm
        refine sum_subset (filter_subset _ _) fun e _ hnot ↦ ?_
        have hn : ¬ H.graph.Adj e.src e.dst := by
          simpa only [mem_filter, mem_univ, true_and] using hnot
        simp [hn]
      rw [hfilt]
      symm
      refine sum_nbij' (fun eH ↦ lift eH)
        (fun eG ↦ if h : H.graph.Adj eG.src eG.dst then ⟨eG.src, eG.dst, eG.lt, h⟩ else
          (nonempty_directedEdge H).some)
        (fun eH _ ↦ mem_filter.mpr ⟨mem_univ _, eH.adj⟩) (fun _ _ ↦ mem_univ _)
        (fun eH _ ↦ by simp [lift, eH.adj])
        (fun eG heG ↦ by
          have hadj : H.graph.Adj eG.src eG.dst := (mem_filter.mp heG).2
          simp [lift, hadj])
        (fun eH _ ↦ by
          simp only [lift, eH.adj, ↓reduceDIte, DirectedEdge.weight_eq]
          rw [hSp.2.1 _ _ eH.adj])
    rw [hcost_eq]
    exact P.strong_duality d hd

/-- **Section 4.1 Remark (`main.tex:423`, emulator-with-embedding extension)**:
Given a primal-dual `α`-approximate preconditioner on a `β`-approximate emulator `H` of `G`
together with an explicit walk embedding of each edge `e` of `H` into `G` of length at most
`e.weight`, `embedFlow` yields an explicit primal-dual `(α · β)`-approximate preconditioner
on `G`. -/
def Preconditioner.ofEmulatorWithEmbedding [Nontrivial V]
    (G H : WeightedGraph V) [DecidableRel G.graph.Adj] [DecidableRel H.graph.Adj]
    {α β : ℝ} (hEm : IsEmulator G H β) (P : Preconditioner H α)
    (embed : (e : DirectedEdge H) → G.graph.Walk e.src e.dst)
    (hlen : ∀ e : DirectedEdge H, SimpleGraph.walkLength G.weight (embed e) ≤ e.weight) :
    Preconditioner G (α * β) where
  flow d := embedFlow G H embed (P.flow d)
  potential := P.potential
  routes d hd := routes_embedFlow G H embed (P.routes d hd)
  dual_feas d hd := dualNorm_le_mul_of_isEmulator G H hEm (P.dual_feas d hd)
  strong_duality d hd :=
    (flowCost_embedFlow_le G H embed hlen (P.flow d)).trans (P.strong_duality d hd)

end EmulatorsAndSpanners

section LinearCostApproximators

variable {V K : Type*} [Fintype V] [LinearOrder V] [Fintype K]
variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- **Definition 4.2 (`def:linear-cost-approximator`, `main.tex:437-439`)**:
A matrix `P ∈ ℝ^{K × V}` is an `α`-approximate linear cost approximator for `G` if for every
proper demand `d ∈ ℝ^V`, `‖d‖_OPT ≤ ‖P d‖₁ ≤ α ‖d‖_OPT`. -/
def IsLinearCostApproximator (P : Matrix K V ℝ) (α : ℝ) : Prop :=
  ∀ d : V → ℝ, IsProperDemand d →
    optCost G d ≤ l1Norm (P *ᵥ d) ∧ l1Norm (P *ᵥ d) ≤ α * optCost G d

/-- On a nontrivial weighted graph, every `α`-approximate linear cost approximator has `1 ≤ α`. -/
theorem IsLinearCostApproximator.one_le_alpha [Nontrivial V] {P : Matrix K V ℝ} {α : ℝ}
    (hP : IsLinearCostApproximator G P α) : 1 ≤ α := by
  obtain ⟨e⟩ := nonempty_directedEdge G
  let d : V → ℝ := Pi.single e.src 1 - Pi.single e.dst 1
  have hd : IsProperDemand d := isProperDemand_single_sub_single e.src e.dst
  have hpos : 0 < optCost G d := by
    obtain ⟨f, hf_route, hf_opt⟩ := exists_optFlow G hd
    rw [← hf_opt]
    have hne : f ≠ 0 := by
      intro hf0
      have h0 : d = 0 := by
        have hr := (routes_iff G).mp hf_route
        rw [hf0, Matrix.mulVec_zero] at hr
        exact hr.symm
      have hsrc : d e.src = 0 := congrFun h0 e.src
      have hne_st : e.src ≠ e.dst := ne_of_lt e.lt
      simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne_st, sub_zero] at hsrc
      norm_num at hsrc
    obtain ⟨e', he'⟩ := Function.ne_iff.mp hne
    rw [flowCost_eq]
    exact lt_of_lt_of_le (mul_pos e'.weight_pos (abs_pos.mpr he'))
      (single_le_sum (fun e'' _ ↦ mul_nonneg e''.weight_pos.le (abs_nonneg _)) (mem_univ e'))
  rcases hP d hd with ⟨h1, h2⟩
  nlinarith

/-- **Section 4.2 Subclaim (`main.tex:450`)**:
If `P` is an `α`-approximate linear cost approximator for `G` (on a nontrivial graph), then
`‖W⁻¹ Bᵀ Pᵀ y‖_∞ ≤ α` for every vector `y : K → ℝ` satisfying `‖y‖_∞ ≤ 1`. -/
theorem dualNorm_transpose_mulVec_le_of_linearCostApproximator [Nontrivial V]
    {P : Matrix K V ℝ} {α : ℝ} (hP : IsLinearCostApproximator G P α)
    {y : K → ℝ} (hy : ‖y‖ ≤ 1) :
    dualNorm G (Pᵀ *ᵥ y) ≤ α := by
  have hα : 0 ≤ α := le_trans zero_le_one (hP.one_le_alpha G)
  rw [dualNorm_le_iff G hα]
  intro e
  let de : V → ℝ := Pi.single e.src 1 - Pi.single e.dst 1
  have hde : IsProperDemand de := isProperDemand_single_sub_single e.src e.dst
  have hopt_le : optCost G de ≤ e.weight := optCost_edgeDemand_le_weight G e
  have hPde : l1Norm (P *ᵥ de) ≤ α * e.weight :=
    (hP de hde).2.trans (mul_le_mul_of_nonneg_left hopt_le hα)
  have hdiff : (Pᵀ *ᵥ y) e.src - (Pᵀ *ᵥ y) e.dst = (P *ᵥ de) ⬝ᵥ y := by
    have h1 : (Pᵀ *ᵥ y) e.src - (Pᵀ *ᵥ y) e.dst = de ⬝ᵥ (Pᵀ *ᵥ y) := by
      simp only [de, sub_dotProduct, single_dotProduct, one_mul]
    rw [h1, Matrix.mulVec_transpose, dotProduct_comm de, ← Matrix.dotProduct_mulVec,
      dotProduct_comm]
  rw [hdiff]
  calc
    |(P *ᵥ de) ⬝ᵥ y| ≤ l1Norm (P *ᵥ de) * ‖y‖ := abs_dotProduct_le_l1Norm_mul_norm _ _
    _ ≤ l1Norm (P *ᵥ de) * 1 := mul_le_mul_of_nonneg_left hy (l1Norm_nonneg _)
    _ = l1Norm (P *ᵥ de) := mul_one _
    _ ≤ α * e.weight := hPde

/-- **Theorem 4.3 (`main.tex:446-458`)**:
Let `P` be an `α`-approximate linear cost approximator for `G`. The potential map
`φ(d) := Pᵀ *ᵥ (Real.sign ∘ (P *ᵥ d))` is an `α`-approximate dual-only preconditioner for `G`. -/
noncomputable def dualOnlyPreconditionerOfLinearCostApproximator [Nontrivial V]
    {P : Matrix K V ℝ} {α : ℝ} (hP : IsLinearCostApproximator G P α) :
    DualOnlyPreconditioner G α where
  potential d := Pᵀ *ᵥ (fun k ↦ Real.sign ((P *ᵥ d) k))
  dual_feas d _ := by
    apply dualNorm_transpose_mulVec_le_of_linearCostApproximator G hP
    rw [norm_le_iff_forall_abs_le zero_le_one]
    intro k
    rcases lt_trichotomy ((P *ᵥ d) k) 0 with h | h | h
    · simp [Real.sign_of_neg h]
    · simp [h]
    · simp [Real.sign_of_pos h]
  exists_primal d hd := by
    obtain ⟨f, hf_route, hf_opt⟩ := exists_optFlow G hd
    refine ⟨f, hf_route, ?_⟩
    have hdot : d ⬝ᵥ (Pᵀ *ᵥ (fun k ↦ Real.sign ((P *ᵥ d) k))) = l1Norm (P *ᵥ d) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm d, ← Matrix.dotProduct_mulVec, dotProduct_comm]
      rw [l1Norm_eq]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp only
      rcases lt_trichotomy ((P *ᵥ d) k) 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [hf_opt, hdot]
    exact (hP d hd).1

/-- **Corollary 4.4 (`corollary:linear-cost-approximator-gives-algorithms`, `main.tex:461-463`)**:
Given an `α`-approximate linear cost approximator `P` on `G`, boosting the induced dual-only
preconditioner `φ(d) = Pᵀ sign(P d)` via `dualOnlyBoost` yields `(f, φ)` satisfying all
approximation guarantees of Corollary 3.5. -/
theorem linearCostApproximator_ts_booster [Nontrivial V]
    {P : Matrix K V ℝ} {α : ℝ} (hP : IsLinearCostApproximator G P α)
    {d : V → ℝ} (hd : IsProperDemand d) {ε : ℝ} (hε : 0 < ε) :
    IsDualFeasible G (dualOnlyBoost G
        (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).2 ∧
      (1 + ε)⁻¹ * optCost G d ≤
        d ⬝ᵥ (dualOnlyBoost G
          (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).2 ∧
      d ⬝ᵥ (dualOnlyBoost G
          (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).2 ≤
        flowCost G (dualOnlyBoost G
          (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).1 ∧
      flowCost G (dualOnlyBoost G
          (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).1 ≤ optCost G d ∧
      optCost G (d - incidenceMatrix G *ᵥ (dualOnlyBoost G
          (dualOnlyPreconditionerOfLinearCostApproximator G hP) d ε).1) ≤
        ε * optCost G d :=
  dualOnly_ts_booster G (dualOnlyPreconditionerOfLinearCostApproximator G hP) hd hε

end LinearCostApproximators

section NonVacuityWitness

/-! ### Joint Non-Vacuity Witness on a Non-Uniform Weighted Triangle `K₃`

We construct a concrete 3-vertex weighted triangle `G` with edge weights `w(0,1) = 1`,
`w(1,2) = 1`, `w(0,2) = 3/2`, its 2-edge spanning-path spanner `H` (distortion `β = 4/3 > 1`),
and a `2 × 3` linear cost approximator `P` with approximation factor `α = 4/3 > 1`. On the proper
demand `d = ![1, 0, -1]`, `optCost G d = 3/2 > 0`, verifying that every definition, structure, and
headline theorem is jointly inhabited on a non-degenerate intended-domain instance.
-/

/-- The complete graph `K₃` with non-uniform weights `w(0,1) = 1`, `w(1,2) = 1`, `w(0,2) = 3/2`. -/
private noncomputable def triangleGraph : WeightedGraph (Fin 3) where
  graph := ⊤
  weight e := if e = s(0, 2) then 3 / 2 else 1
  weight_pos _ _ _ := by split_ifs <;> norm_num
  connected := SimpleGraph.connected_top

private local instance instDecidableRelTriangle : DecidableRel triangleGraph.graph.Adj :=
  fun u v ↦ show Decidable (u ≠ v) from inferInstance

/-- The 2-edge path `0 - 1 - 2` with unit weights, forming a `(4/3)`-approximate spanner of
`triangleGraph`. -/
private def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)⟩

private local instance instDecidableRelPath3 : DecidableRel pathGraph3.Adj :=
  fun u v ↦ show Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
    (u = 2 ∧ v = 1)) from inferInstance

/-- The unit-weight path spanner `0 - 1 - 2` on `Fin 3`. -/
private def pathSpanner : WeightedGraph (Fin 3) where
  graph := pathGraph3
  weight _ := 1
  weight_pos _ _ _ := zero_lt_one
  connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01 : pathGraph3.Adj 0 1 := by simp [pathGraph3]
    have h12 : pathGraph3.Adj 1 2 := by simp [pathGraph3]
    fin_cases u <;> fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨h01.toWalk⟩
    · exact ⟨h01.toWalk.append h12.toWalk⟩
    · exact ⟨h01.symm.toWalk⟩
    · exact ⟨.nil⟩
    · exact ⟨h12.toWalk⟩
    · exact ⟨h12.symm.toWalk.append h01.symm.toWalk⟩
    · exact ⟨h12.symm.toWalk⟩
    · exact ⟨.nil⟩

private local instance instDecidableRelPathSpanner : DecidableRel pathSpanner.graph.Adj :=
  instDecidableRelPath3

/-- Dual lower bound on shortest-path distance: any dual-feasible potential `φ` satisfies
`|φ u - φ v| ≤ vertexDist G.graph G.weight u v`. -/
private theorem abs_sub_le_vertexDist_of_isDualFeasible
    {V : Type*} [Fintype V] [LinearOrder V]
    (G : WeightedGraph V) [DecidableRel G.graph.Adj]
    {φ : V → ℝ} (hφ : IsDualFeasible G φ) (u v : V) :
    |φ u - φ v| ≤ SimpleGraph.vertexDist G.graph G.weight u v := by
  obtain ⟨p, _, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (fun _ _ hadj ↦ G.weight_nonneg hadj) (G.connected u v)
  rw [← hp_len]
  calc
    |φ u - φ v| ≤ dualNorm G φ * SimpleGraph.walkLength G.weight p :=
      abs_sub_le_dualNorm_mul_walkLength G φ p
    _ ≤ 1 * SimpleGraph.walkLength G.weight p :=
      mul_le_mul_of_nonneg_right ((isDualFeasible_iff G).mp hφ)
        (SimpleGraph.walkLength_nonneg (w := G.weight) (fun _ _ hadj ↦ G.weight_nonneg hadj) p)
    _ = SimpleGraph.walkLength G.weight p := one_mul _

/-- Helper: every directed edge of `triangleGraph` is one of `(0, 1)`, `(0, 2)`, or `(1, 2)`. -/
private theorem triangle_edge_cases (e : DirectedEdge triangleGraph) :
    (e.src = 0 ∧ e.dst = 1) ∨ (e.src = 0 ∧ e.dst = 2) ∨ (e.src = 1 ∧ e.dst = 2) := by
  rcases e with ⟨s, t, hlt, _⟩
  fin_cases s <;> fin_cases t <;> first | exact absurd hlt (by decide) | simp

/-- Helper: every directed edge of `pathSpanner` is `(0, 1)` or `(1, 2)`. -/
private theorem pathSpanner_edge_cases (e : DirectedEdge pathSpanner) :
    (e.src = 0 ∧ e.dst = 1) ∨ (e.src = 1 ∧ e.dst = 2) := by
  rcases e with ⟨s, t, hlt, hadj⟩
  fin_cases s <;> fin_cases t <;>
    first
    | (simp; done)
    | exact absurd hlt (by decide)
    | (simp [pathSpanner, pathGraph3] at hadj)

/-- `pathSpanner` is a `(4/3)`-approximate spanner of `triangleGraph`. -/
private theorem isSpanner_pathSpanner_triangleGraph :
    IsSpanner triangleGraph pathSpanner (4 / 3) := by
  have hsub : pathSpanner.graph ≤ triangleGraph.graph := fun _ _ hadj ↦
    pathSpanner.graph.ne_of_adj hadj
  have hwt : ∀ u v : Fin 3, pathSpanner.graph.Adj u v →
      pathSpanner.weight s(u, v) = triangleGraph.weight s(u, v) := by
    intro u v hadj
    fin_cases u <;> fin_cases v <;> simp_all [pathSpanner, pathGraph3, triangleGraph]
  have h01_G : triangleGraph.graph.Adj 0 1 := by decide
  have h12_G : triangleGraph.graph.Adj 1 2 := by decide
  have h02_G : triangleGraph.graph.Adj 0 2 := by decide
  have h01_H : pathSpanner.graph.Adj 0 1 := by simp [pathSpanner, pathGraph3]
  have h12_H : pathSpanner.graph.Adj 1 2 := by simp [pathSpanner, pathGraph3]
  have hφ01 : IsDualFeasible triangleGraph ![1, 0, 0] := by
    rw [isDualFeasible_iff, dualNorm_le_iff triangleGraph zero_le_one]
    intro e
    rw [one_mul, DirectedEdge.weight_eq]
    rcases triangle_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> norm_num [triangleGraph]
  have hφ12 : IsDualFeasible triangleGraph ![0, 0, 1] := by
    rw [isDualFeasible_iff, dualNorm_le_iff triangleGraph zero_le_one]
    intro e
    rw [one_mul, DirectedEdge.weight_eq]
    rcases triangle_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> norm_num [triangleGraph]
  have hφ02 : IsDualFeasible triangleGraph ![3 / 2, 1 / 2, 0] := by
    rw [isDualFeasible_iff, dualNorm_le_iff triangleGraph zero_le_one]
    intro e
    rw [one_mul, DirectedEdge.weight_eq]
    rcases triangle_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> norm_num [triangleGraph]
  have hdistG_01 : SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 0 1 = 1 := by
    apply le_antisymm
    · simpa [triangleGraph] using
        SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj) h01_G
    · simpa using abs_sub_le_vertexDist_of_isDualFeasible triangleGraph hφ01 0 1
  have hdistG_12 : SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 1 2 = 1 := by
    apply le_antisymm
    · simpa [triangleGraph] using
        SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj) h12_G
    · simpa using abs_sub_le_vertexDist_of_isDualFeasible triangleGraph hφ12 1 2
  have hdistG_02 :
      SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 0 2 = 3 / 2 := by
    apply le_antisymm
    · simpa [triangleGraph] using
        SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj) h02_G
    · have h := abs_sub_le_vertexDist_of_isDualFeasible triangleGraph hφ02 0 2
      norm_num at h
      exact h
  have hdistH_01_le : SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 0 1 ≤ 1 := by
    simpa [pathSpanner] using
      SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj) h01_H
  have hdistH_12_le : SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 1 2 ≤ 1 := by
    simpa [pathSpanner] using
      SimpleGraph.vertexDist_adj_le (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj) h12_H
  have hdistH_02_le : SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 0 2 ≤ 2 := by
    have hwalk := SimpleGraph.vertexDist_le (G := pathSpanner.graph)
      (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj) (h01_H.toWalk.append h12_H.toWalk)
    rw [SimpleGraph.walkLength_append, SimpleGraph.walkLength_toWalk,
      SimpleGraph.walkLength_toWalk] at hwalk
    change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 0 2 ≤ 1 + 1 at hwalk
    linarith
  have hG_le_H : ∀ u v : Fin 3,
      SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight u v ≤
        SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight u v := by
    intro u v
    obtain ⟨p, _, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj) (pathSpanner.connected u v)
    rw [← hp_len]
    have hmap_len : ∀ {a b : Fin 3} (q : pathSpanner.graph.Walk a b),
        SimpleGraph.walkLength triangleGraph.weight (q.mapLe hsub) =
          SimpleGraph.walkLength pathSpanner.weight q := by
      intro a b q
      induction q with
      | nil => simp
      | @cons x y z hxy r ih =>
        simp [SimpleGraph.walkLength_cons, hwt x y hxy, ih]
    rw [← hmap_len p]
    exact SimpleGraph.vertexDist_le (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj) (p.mapLe hsub)
  refine ⟨hsub, hwt, fun u v ↦ ⟨hG_le_H u v, ?_⟩⟩
  fin_cases u <;> fin_cases v
  · simp [SimpleGraph.vertexDist_self (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj),
      SimpleGraph.vertexDist_self (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj)]
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 0 1 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 0 1
    rw [hdistG_01]; linarith
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 0 2 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 0 2
    rw [hdistG_02]; linarith
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 1 0 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 1 0
    rw [SimpleGraph.vertexDist_comm 1 0, SimpleGraph.vertexDist_comm 1 0, hdistG_01]
    linarith
  · simp [SimpleGraph.vertexDist_self (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj),
      SimpleGraph.vertexDist_self (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj)]
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 1 2 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 1 2
    rw [hdistG_12]; linarith
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 2 0 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 2 0
    rw [SimpleGraph.vertexDist_comm 2 0, SimpleGraph.vertexDist_comm 2 0, hdistG_02]
    linarith
  · change SimpleGraph.vertexDist pathSpanner.graph pathSpanner.weight 2 1 ≤
      (4 / 3) * SimpleGraph.vertexDist triangleGraph.graph triangleGraph.weight 2 1
    rw [SimpleGraph.vertexDist_comm 2 1, SimpleGraph.vertexDist_comm 2 1, hdistG_12]
    linarith
  · simp [SimpleGraph.vertexDist_self (fun _ _ hadj ↦ pathSpanner.weight_nonneg hadj),
      SimpleGraph.vertexDist_self (fun _ _ hadj ↦ triangleGraph.weight_nonneg hadj)]

/-- Exact primal-dual `1`-approximate preconditioner on `pathSpanner`: routes any proper demand
`d` across edges `(0, 1)` and `(1, 2)` with cost `|d 0| + |d 2|`. -/
private noncomputable def pathSpannerPreconditioner : Preconditioner pathSpanner 1 where
  flow d e := if e.src = 0 then d 0 else -d 2
  potential d := ![Real.sign (d 0), 0, Real.sign (d 2)]
  routes d hd := by
    have h01 : pathSpanner.graph.Adj 0 1 := by simp [pathSpanner, pathGraph3]
    have h12 : pathSpanner.graph.Adj 1 2 := by simp [pathSpanner, pathGraph3]
    let e01 : DirectedEdge pathSpanner := ⟨0, 1, by decide, h01⟩
    let e12 : DirectedEdge pathSpanner := ⟨1, 2, by decide, h12⟩
    have hne : e01 ≠ e12 := fun h ↦ by
      have hsrc : (0 : Fin 3) = 1 := congrArg DirectedEdge.src h
      exact absurd hsrc (by decide)
    have huniv : (univ : Finset (DirectedEdge pathSpanner)) = {e01, e12} := by
      ext e
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases pathSpanner_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact DirectedEdge.ext h1 h2
      · right; exact DirectedEdge.ext h1 h2
    have hsum : d 0 + d 1 + d 2 = 0 := by
      simpa only [isProperDemand_iff, Fin.sum_univ_three] using hd
    rw [routes_iff]
    funext v
    simp only [Matrix.mulVec, dotProduct, huniv, sum_pair hne, incidenceMatrix_apply]
    fin_cases v
    · change ((if (0 : Fin 3) = 0 then (1 : ℝ) else 0) - if (0 : Fin 3) = 1 then 1 else 0) *
          (if (0 : Fin 3) = 0 then d 0 else -d 2) +
        ((if (0 : Fin 3) = 1 then (1 : ℝ) else 0) - if (0 : Fin 3) = 2 then 1 else 0) *
          (if (1 : Fin 3) = 0 then d 0 else -d 2) = d 0
      norm_num
    · change ((if (1 : Fin 3) = 0 then (1 : ℝ) else 0) - if (1 : Fin 3) = 1 then 1 else 0) *
          (if (0 : Fin 3) = 0 then d 0 else -d 2) +
        ((if (1 : Fin 3) = 1 then (1 : ℝ) else 0) - if (1 : Fin 3) = 2 then 1 else 0) *
          (if (1 : Fin 3) = 0 then d 0 else -d 2) = d 1
      norm_num
      linarith
    · change ((if (2 : Fin 3) = 0 then (1 : ℝ) else 0) - if (2 : Fin 3) = 1 then 1 else 0) *
          (if (0 : Fin 3) = 0 then d 0 else -d 2) +
        ((if (2 : Fin 3) = 1 then (1 : ℝ) else 0) - if (2 : Fin 3) = 2 then 1 else 0) *
          (if (1 : Fin 3) = 0 then d 0 else -d 2) = d 2
      norm_num
  dual_feas d _ := by
    rw [dualNorm_le_iff pathSpanner zero_le_one]
    intro e
    rw [one_mul, DirectedEdge.weight_eq]
    have hsign_le : ∀ x : ℝ, |Real.sign x| ≤ 1 := fun x ↦ by
      rcases lt_trichotomy x 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    rcases pathSpanner_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · simpa [pathSpanner] using hsign_le (d 0)
    · simpa [pathSpanner, abs_neg] using hsign_le (d 2)
  strong_duality d _ := by
    have h01 : pathSpanner.graph.Adj 0 1 := by simp [pathSpanner, pathGraph3]
    have h12 : pathSpanner.graph.Adj 1 2 := by simp [pathSpanner, pathGraph3]
    let e01 : DirectedEdge pathSpanner := ⟨0, 1, by decide, h01⟩
    let e12 : DirectedEdge pathSpanner := ⟨1, 2, by decide, h12⟩
    have hne : e01 ≠ e12 := fun h ↦ by
      have hsrc : (0 : Fin 3) = 1 := congrArg DirectedEdge.src h
      exact absurd hsrc (by decide)
    have huniv : (univ : Finset (DirectedEdge pathSpanner)) = {e01, e12} := by
      ext e
      simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      rcases pathSpanner_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact DirectedEdge.ext h1 h2
      · right; exact DirectedEdge.ext h1 h2
    have hw01 : e01.weight = 1 := DirectedEdge.weight_eq e01
    have hw12 : e12.weight = 1 := DirectedEdge.weight_eq e12
    rw [flowCost_eq, huniv, sum_pair hne, hw01, hw12, one_mul, one_mul]
    simp only [dotProduct, Fin.sum_univ_three]
    have hmul_sign : ∀ x : ℝ, x * Real.sign x = |x| := fun x ↦ by
      rcases lt_trichotomy x 0 with h | h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    change |if (0 : Fin 3) = 0 then d 0 else -d 2| + |if (1 : Fin 3) = 0 then d 0 else -d 2| ≤
      d 0 * Real.sign (d 0) + d 1 * 0 + d 2 * Real.sign (d 2)
    norm_num [hmul_sign]

/-- The `2 × 3` linear cost approximator `P` with `‖P d‖₁ = |d 0| + |d 2|`. -/
private def pathLCA : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 1, 2 => 1
    | _, _ => 0

/-- `pathLCA` is a `(4/3)`-approximate linear cost approximator for `triangleGraph`. -/
private theorem isLinearCostApproximator_pathLCA :
    IsLinearCostApproximator triangleGraph pathLCA (4 / 3) := by
  intro d hd
  have hPd : l1Norm (pathLCA *ᵥ d) = |d 0| + |d 2| := by
    rw [l1Norm_eq, Fin.sum_univ_two]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, pathLCA]
  rw [hPd]
  constructor
  · let Q := Preconditioner.ofSpanner triangleGraph pathSpanner
      isSpanner_pathSpanner_triangleGraph pathSpannerPreconditioner
    have hcost_le : optCost triangleGraph d ≤ d ⬝ᵥ Q.potential d :=
      (optCost_le_flowCost triangleGraph (Q.routes d hd)).trans (Q.strong_duality d hd)
    have hdot : d ⬝ᵥ Q.potential d = |d 0| + |d 2| := by
      have hmul_sign : ∀ x : ℝ, x * Real.sign x = |x| := fun x ↦ by
        rcases lt_trichotomy x 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · simp [h]
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      change d ⬝ᵥ ![Real.sign (d 0), 0, Real.sign (d 2)] = |d 0| + |d 2|
      simp [dotProduct, Fin.sum_univ_three, hmul_sign]
    linarith
  · let φ : Fin 3 → ℝ := ![3 / 4 * Real.sign (d 0), 0, 3 / 4 * Real.sign (d 2)]
    have hsign_le : ∀ x : ℝ, |Real.sign x| ≤ 1 := fun x ↦ by
      rcases lt_trichotomy x 0 with h | h | h
      · simp [Real.sign_of_neg h]
      · simp [h]
      · simp [Real.sign_of_pos h]
    have hφ_feas : IsDualFeasible triangleGraph φ := by
      rw [isDualFeasible_iff, dualNorm_le_iff triangleGraph zero_le_one]
      intro e
      rw [one_mul, DirectedEdge.weight_eq]
      rcases triangle_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · change |3 / 4 * Real.sign (d 0) - 0| ≤ triangleGraph.weight s(0, 1)
        have hw : triangleGraph.weight s(0, 1) = 1 := by simp [triangleGraph]
        rw [hw, sub_zero, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        linarith [hsign_le (d 0)]
      · change |3 / 4 * Real.sign (d 0) - 3 / 4 * Real.sign (d 2)| ≤ triangleGraph.weight s(0, 2)
        have hw : triangleGraph.weight s(0, 2) = 3 / 2 := by simp [triangleGraph]
        rw [hw]
        have htri : |3 / 4 * Real.sign (d 0) - 3 / 4 * Real.sign (d 2)| ≤
            |3 / 4 * Real.sign (d 0)| + |3 / 4 * Real.sign (d 2)| := abs_sub _ _
        have ha : |3 / 4 * Real.sign (d 0)| ≤ 3 / 4 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith [hsign_le (d 0)]
        have hb : |3 / 4 * Real.sign (d 2)| ≤ 3 / 4 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]; linarith [hsign_le (d 2)]
        linarith
      · change |0 - 3 / 4 * Real.sign (d 2)| ≤ triangleGraph.weight s(1, 2)
        have hw : triangleGraph.weight s(1, 2) = 1 := by simp [triangleGraph]
        rw [hw, zero_sub, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
        linarith [hsign_le (d 2)]
    have hweak : d ⬝ᵥ φ ≤ optCost triangleGraph d :=
      dotProduct_le_optCost triangleGraph hd hφ_feas
    have hdot : d ⬝ᵥ φ = (3 / 4) * (|d 0| + |d 2|) := by
      have hmul_sign : ∀ x : ℝ, x * Real.sign x = |x| := fun x ↦ by
        rcases lt_trichotomy x 0 with h | h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · simp [h]
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      simp only [dotProduct, Fin.sum_univ_three, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      have h0 : d 0 * (3 / 4 * Real.sign (d 0)) = (3 / 4) * |d 0| := by
        rw [← hmul_sign (d 0)]; ring
      have h2 : d 2 * (3 / 4 * Real.sign (d 2)) = (3 / 4) * |d 2| := by
        rw [← hmul_sign (d 2)]; ring
      linarith
    linarith

/-- **Joint Non-Vacuity Witness**: Exhibits a concrete non-degenerate weighted triangle `G` on
`Fin 3` (`w(0,1) = w(1,2) = 1`, `w(0,2) = 3/2`), its `(4/3)`-approximate spanner `H`, a
`(4/3)`-approximate primal-dual preconditioner on `G`, a `(4/3)`-approximate linear cost
approximator `P` on `G`, and a nonzero proper demand `d = ![1, 0, -1]` with `optCost G d = 3/2 > 0`,
simultaneously inhabiting all main structures and boosting theorems (`primalDual_ts_booster`,
`dualOnly_ts_booster`, `reducing_residual_error`, `linearCostApproximator_ts_booster`). -/
theorem joint_nonvacuity_witness :
    ∃ (G H : WeightedGraph (Fin 3))
      (_ : DecidableRel G.graph.Adj) (_ : DecidableRel H.graph.Adj)
      (Ppd : Preconditioner G (4 / 3))
      (Plca : Matrix (Fin 2) (Fin 3) ℝ)
      (d : Fin 3 → ℝ),
      IsSpanner G H (4 / 3) ∧
      IsLinearCostApproximator G Plca (4 / 3) ∧
      IsProperDemand d ∧
      optCost G d = 3 / 2 ∧
      Routes G (primalDualBoost G Ppd d (1 / 4)).1 d ∧
      flowCost G (primalDualBoost G Ppd d (1 / 4)).1 ≤ (1 + 1 / 4) * optCost G d ∧
      IsDualFeasible G (residualBoost G (Ppd.toDualOnly G) d (1 / 4) 2).2 ∧
      optCost G (d - incidenceMatrix G *ᵥ (residualBoost G (Ppd.toDualOnly G) d (1 / 4) 2).1) ≤
        ((Fintype.card (Fin 3) : ℝ) ^ (-(2 : ℝ))) * optCost G d := by
  let Ppd : Preconditioner triangleGraph (4 / 3) := by
    have hmul : (1 : ℝ) * (4 / 3) = 4 / 3 := one_mul _
    rw [← hmul]
    exact Preconditioner.ofSpanner triangleGraph pathSpanner
      isSpanner_pathSpanner_triangleGraph pathSpannerPreconditioner
  let d : Fin 3 → ℝ := ![1, 0, -1]
  have hd : IsProperDemand d := by
    rw [isProperDemand_iff, Fin.sum_univ_three]
    norm_num [d]
  have hopt : optCost triangleGraph d = 3 / 2 := by
    apply le_antisymm
    · have h02 : triangleGraph.graph.Adj 0 2 := by decide
      have he : d = Pi.single (0 : Fin 3) 1 - Pi.single 2 1 := by
        ext i; fin_cases i <;> norm_num [d]
      rw [he]
      calc
        optCost triangleGraph (Pi.single 0 1 - Pi.single 2 1)
            ≤ flowCost triangleGraph (edgeUnitFlow triangleGraph h02) :=
              optCost_le_flowCost triangleGraph (routes_edgeUnitFlow triangleGraph h02)
        _ = triangleGraph.weight s(0, 2) := flowCost_edgeUnitFlow triangleGraph h02
        _ = 3 / 2 := by simp [triangleGraph]
    · have hφ02 : IsDualFeasible triangleGraph ![3 / 2, 1 / 2, 0] := by
        rw [isDualFeasible_iff, dualNorm_le_iff triangleGraph zero_le_one]
        intro e
        rw [one_mul, DirectedEdge.weight_eq]
        rcases triangle_edge_cases e with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [h1, h2] <;> norm_num [triangleGraph]
      have hweak := dotProduct_le_optCost triangleGraph hd hφ02
      have hdot : d ⬝ᵥ ![3 / 2, 1 / 2, 0] = 3 / 2 := by
        simp [d, dotProduct, Fin.sum_univ_three]
      linarith
  have hpd := primalDual_ts_booster triangleGraph Ppd hd (by norm_num : (0 : ℝ) < 1 / 4)
  have hres := reducing_residual_error triangleGraph (Ppd.toDualOnly triangleGraph) hd 2
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  exact ⟨triangleGraph, pathSpanner, inferInstance, inferInstance, Ppd, pathLCA, d,
    isSpanner_pathSpanner_triangleGraph, isLinearCostApproximator_pathLCA, hd, hopt,
    hpd.1, hpd.2.2.2.2.2, hres.1, hres.2.2.2.2⟩

end NonVacuityWitness

end Papers.arxiv_2110_11723
