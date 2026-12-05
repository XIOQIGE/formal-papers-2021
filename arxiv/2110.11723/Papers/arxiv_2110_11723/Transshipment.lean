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

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Papers.arxiv_2110_11723.SmoothMax
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Graphs, Transshipment LP, and Preconditioners

This module formalizes Section 2 (`sec:prelims`, graph notation and transshipment LP) and
Section 3 Definition 3.1 (`def:preconditioner`, primal-dual and dual-only preconditioners) from
Goran Zuzic, *A Simple Boosting Framework for Transshipment* (`arXiv:2110.11723`).

We represent a connected positively-weighted undirected graph `G` using the upstream carrier
`SimpleGraph.WeightedGraph V` from
`CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic`, which provides the
underlying `SimpleGraph V`, positive edge weights `weight : Sym2 V → ℝ`, connectivity, and
shortest-path distance `SimpleGraph.vertexDist`.

## Main definitions

* `Papers.arxiv_2110_11723.DirectedEdge`: oriented edges `e = (src, dst)` of `G` with
  `src < dst`.
* `Papers.arxiv_2110_11723.incidenceMatrix`, `weightMatrix`, `invWeightMatrix`: the node-edge
  incidence matrix `B`, diagonal weight matrix `W`, and inverse weight matrix `W⁻¹`.
* `Papers.arxiv_2110_11723.IsProperDemand`, `Routes`, `flowCost`, `dualNorm`, `IsDualFeasible`,
  `optCost`: proper demands (`∑ v, d v = 0`), flow routing (`B f = d`), flow cost `‖W f‖₁`,
  dual norm `‖W⁻¹ Bᵀ φ‖_∞`, and optimal transshipment cost `‖d‖_OPT`.
* `Papers.arxiv_2110_11723.edgeUnitFlow`, `walkFlow`: unit flows along single edges and walks.
* `Papers.arxiv_2110_11723.Preconditioner`, `DualOnlyPreconditioner`: Definition 3.1
  (`def:preconditioner`).

## Main results

* `Papers.arxiv_2110_11723.isProperDemand_of_routes` and `exists_routes_of_isProperDemand`:
  properness characterizes routable demands on a connected graph.
* `Papers.arxiv_2110_11723.exists_optFlow`: every proper demand attains `optCost G d`.
* `Papers.arxiv_2110_11723.dotProduct_le_flowCost` and `dotProduct_le_optCost`: weak LP duality.
* `Papers.arxiv_2110_11723.Preconditioner.approx_chain` and
  `DualOnlyPreconditioner.approx_chain`: the approximation chain
  `‖d‖_OPT ≤ ‖W f‖₁ ≤ ⟨d, φ⟩ ≤ α ‖d‖_OPT` (`main.tex:323`).
-/

public section

open Finset Matrix Real
open SimpleGraph

namespace Papers.arxiv_2110_11723

section Demands

variable {V : Type*} [Fintype V]

/-- A demand vector `d ∈ ℝ^V` is *proper* if `∑ v, d v = 0` (`main.tex:262`). -/
def IsProperDemand (d : V → ℝ) : Prop :=
  ∑ v, d v = 0

/-- Characterization of proper demands. -/
theorem isProperDemand_iff {d : V → ℝ} : IsProperDemand d ↔ ∑ v, d v = 0 := by
  rfl

/-- The zero demand is proper. -/
theorem isProperDemand_zero : IsProperDemand (0 : V → ℝ) := by
  simp [IsProperDemand]

/-- The sum of two proper demands is proper. -/
theorem IsProperDemand.add {d₁ d₂ : V → ℝ} (h₁ : IsProperDemand d₁) (h₂ : IsProperDemand d₂) :
    IsProperDemand (d₁ + d₂) := by
  rw [IsProperDemand] at h₁ h₂ ⊢
  simp only [Pi.add_apply, sum_add_distrib]
  linarith

/-- The difference of two proper demands is proper. -/
theorem IsProperDemand.sub {d₁ d₂ : V → ℝ} (h₁ : IsProperDemand d₁) (h₂ : IsProperDemand d₂) :
    IsProperDemand (d₁ - d₂) := by
  rw [IsProperDemand] at h₁ h₂ ⊢
  simp only [Pi.sub_apply, sum_sub_distrib]
  linarith

/-- Scalar multiples of a proper demand are proper. -/
theorem IsProperDemand.smul {d : V → ℝ} (h : IsProperDemand d) (c : ℝ) :
    IsProperDemand (c • d) := by
  rw [IsProperDemand] at h ⊢
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h, mul_zero]

/-- A unit `s`-to-`t` demand `1_s - 1_t` is proper. -/
theorem isProperDemand_single_sub_single [DecidableEq V] (s t : V) :
    IsProperDemand (Pi.single s (1 : ℝ) - Pi.single t 1) := by
  simp [IsProperDemand, sum_sub_distrib]

end Demands

section DirectedEdges

variable {V : Type*} [LinearOrder V]

/-- An oriented edge `e = (src, dst)` of a weighted graph `G` with canonical orientation
`src < dst` (`main.tex:251`). -/
@[ext]
structure DirectedEdge (G : WeightedGraph V) where
  /-- Source vertex of the oriented edge. -/
  src : V
  /-- Target vertex of the oriented edge. -/
  dst : V
  /-- Canonical orientation `src < dst`. -/
  lt : src < dst
  /-- Adjacency in the underlying simple graph. -/
  adj : G.graph.Adj src dst

/-- Computable decidable equality on `DirectedEdge G`. -/
instance instDecidableEqDirectedEdge (G : WeightedGraph V) : DecidableEq (DirectedEdge G) :=
  fun e₁ e₂ ↦
    if h₁ : e₁.src = e₂.src then
      if h₂ : e₁.dst = e₂.dst then
        isTrue (DirectedEdge.ext h₁ h₂)
      else
        isFalse fun h ↦ h₂ (congrArg DirectedEdge.dst h)
    else
      isFalse fun h ↦ h₁ (congrArg DirectedEdge.src h)

/-- Equivalence between `DirectedEdge G` and ordered adjacent vertex pairs. -/
def DirectedEdge.equivSubtype (G : WeightedGraph V) :
    DirectedEdge G ≃ { p : V × V // p.1 < p.2 ∧ G.graph.Adj p.1 p.2 } where
  toFun e := ⟨(e.src, e.dst), e.lt, e.adj⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Computable `Fintype` instance on `DirectedEdge G` when `V` is finite and `G.graph.Adj` is
decidable. -/
instance instFintypeDirectedEdge [Fintype V] (G : WeightedGraph V) [DecidableRel G.graph.Adj] :
    Fintype (DirectedEdge G) :=
  Fintype.ofEquiv _ (DirectedEdge.equivSubtype G).symm

/-- Weight `w(e) = G.weight s(e.src, e.dst)` of a directed edge `e`. -/
def DirectedEdge.weight {G : WeightedGraph V} (e : DirectedEdge G) : ℝ :=
  G.weight s(e.src, e.dst)

/-- Value of a directed edge's weight in terms of `G.weight`. -/
theorem DirectedEdge.weight_eq {G : WeightedGraph V} (e : DirectedEdge G) :
    e.weight = G.weight s(e.src, e.dst) := by
  rfl

/-- Every directed edge has strictly positive weight. -/
theorem DirectedEdge.weight_pos {G : WeightedGraph V} (e : DirectedEdge G) :
    0 < e.weight :=
  G.weight_pos e.adj

/-- A connected weighted graph on a nontrivial vertex set has at least one directed edge. -/
theorem nonempty_directedEdge [Nontrivial V] (G : WeightedGraph V) :
    Nonempty (DirectedEdge G) := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨p⟩ := G.connected u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ b _ hab _ =>
    rcases lt_or_gt_of_ne (G.graph.ne_of_adj hab) with hlt | hgt
    · exact ⟨⟨u, b, hlt, hab⟩⟩
    · exact ⟨⟨b, u, hgt, hab.symm⟩⟩

/-- Node-edge incidence matrix `B ∈ {-1, 0, 1}^{V × E}` (`main.tex:253`):
`B_{s, e} = 1`, `B_{t, e} = -1`, and `B_{u, e} = 0` for `u ∉ {s, t}`. -/
def incidenceMatrix (G : WeightedGraph V) : Matrix V (DirectedEdge G) ℝ :=
  Matrix.of fun v e ↦ (if v = e.src then (1 : ℝ) else 0) - (if v = e.dst then 1 else 0)

/-- Entry formula for the incidence matrix `B`. -/
theorem incidenceMatrix_apply (G : WeightedGraph V) (v : V) (e : DirectedEdge G) :
    incidenceMatrix G v e =
      (if v = e.src then (1 : ℝ) else 0) - (if v = e.dst then 1 else 0) := by
  rfl

/-- Diagonal edge-weight matrix `W` (`main.tex:255`). -/
def weightMatrix (G : WeightedGraph V) : Matrix (DirectedEdge G) (DirectedEdge G) ℝ :=
  Matrix.diagonal fun e ↦ e.weight

/-- Diagonal inverse edge-weight matrix `W⁻¹` (`main.tex:271`). -/
noncomputable def invWeightMatrix (G : WeightedGraph V) :
    Matrix (DirectedEdge G) (DirectedEdge G) ℝ :=
  Matrix.diagonal fun e ↦ e.weight⁻¹

end DirectedEdges

section MatricesAndFlows

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Each column of `B` sums to `0`. -/
theorem sum_incidenceMatrix_col (G : WeightedGraph V) (e : DirectedEdge G) :
    ∑ v : V, incidenceMatrix G v e = 0 := by
  simp [incidenceMatrix_apply, sum_sub_distrib]

/-- `(Bᵀ *ᵥ φ) e = φ e.src - φ e.dst`. -/
theorem incidenceMatrix_transpose_mulVec_apply (G : WeightedGraph V) (φ : V → ℝ)
    (e : DirectedEdge G) :
    ((incidenceMatrix G)ᵀ *ᵥ φ) e = φ e.src - φ e.dst := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, incidenceMatrix_apply, sub_mul,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]

variable (G : WeightedGraph V) [DecidableRel G.graph.Adj]

/-- `W *ᵥ f` scales each coordinate `f e` by `e.weight`. -/
@[simp]
theorem weightMatrix_mulVec_apply (f : DirectedEdge G → ℝ) (e : DirectedEdge G) :
    (weightMatrix G *ᵥ f) e = e.weight * f e := by
  simp [weightMatrix, Matrix.mulVec_diagonal]

/-- `W⁻¹ *ᵥ g` scales each coordinate `g e` by `e.weight⁻¹`. -/
@[simp]
theorem invWeightMatrix_mulVec_apply (g : DirectedEdge G → ℝ) (e : DirectedEdge G) :
    (invWeightMatrix G *ᵥ g) e = e.weight⁻¹ * g e := by
  simp [invWeightMatrix, Matrix.mulVec_diagonal]

/-- `W *ᵥ (W⁻¹ *ᵥ p) = p`. -/
theorem weightMatrix_mulVec_invWeightMatrix (p : DirectedEdge G → ℝ) :
    weightMatrix G *ᵥ (invWeightMatrix G *ᵥ p) = p := by
  funext e
  simp only [weightMatrix_mulVec_apply, invWeightMatrix_mulVec_apply]
  field_simp [e.weight_pos.ne']

/-- `W⁻¹ *ᵥ (W *ᵥ f) = f`. -/
theorem invWeightMatrix_mulVec_weightMatrix (f : DirectedEdge G → ℝ) :
    invWeightMatrix G *ᵥ (weightMatrix G *ᵥ f) = f := by
  funext e
  simp only [invWeightMatrix_mulVec_apply, weightMatrix_mulVec_apply]
  field_simp [e.weight_pos.ne']

/-- `(W⁻¹ *ᵥ (Bᵀ *ᵥ φ)) e = (φ e.src - φ e.dst) / e.weight`. -/
theorem invWeightMatrix_mulVec_incidenceMatrix_transpose_apply (φ : V → ℝ) (e : DirectedEdge G) :
    (invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)) e = (φ e.src - φ e.dst) / e.weight := by
  rw [invWeightMatrix_mulVec_apply, incidenceMatrix_transpose_mulVec_apply, div_eq_inv_mul]

/-- The `e`-th column of `B` equals `1_{e.src} - 1_{e.dst}`. -/
theorem incidenceMatrix_mulVec_single (e : DirectedEdge G) :
    incidenceMatrix G *ᵥ Pi.single e (1 : ℝ) = Pi.single e.src 1 - Pi.single e.dst 1 := by
  funext v
  simp only [Matrix.mulVec_single_one, Pi.sub_apply, Pi.single_apply]
  change incidenceMatrix G v e = _
  rw [incidenceMatrix_apply]

/-- Every demand `B *ᵥ f` routed by a flow `f` is proper (`main.tex:262`). -/
theorem isProperDemand_incidenceMatrix_mulVec (f : DirectedEdge G → ℝ) :
    IsProperDemand (incidenceMatrix G *ᵥ f) := by
  simp only [IsProperDemand, Matrix.mulVec, dotProduct]
  rw [sum_comm]
  refine sum_eq_zero fun e _ ↦ ?_
  rw [← sum_mul, sum_incidenceMatrix_col, zero_mul]

/-- Flow routing predicate: `f` routes demand `d` iff `B *ᵥ f = d` (`main.tex:262`). -/
def Routes (f : DirectedEdge G → ℝ) (d : V → ℝ) : Prop :=
  incidenceMatrix G *ᵥ f = d

/-- Characterization of flow routing. -/
theorem routes_iff {f : DirectedEdge G → ℝ} {d : V → ℝ} :
    Routes G f d ↔ incidenceMatrix G *ᵥ f = d := by
  rfl

/-- Every flow `f` routes its induced demand `B *ᵥ f`. -/
theorem routes_self (f : DirectedEdge G → ℝ) :
    Routes G f (incidenceMatrix G *ᵥ f) := by
  rfl

/-- Only proper demands can be routed by flows (`main.tex:262`). -/
theorem isProperDemand_of_routes {f : DirectedEdge G → ℝ} {d : V → ℝ} (h : Routes G f d) :
    IsProperDemand d := by
  rw [← h]
  exact isProperDemand_incidenceMatrix_mulVec G f

/-- The zero flow routes the zero demand. -/
theorem routes_zero : Routes G 0 0 := by
  simp [Routes]

/-- Routing is additive in flows and demands. -/
theorem routes_add {f₁ f₂ : DirectedEdge G → ℝ} {d₁ d₂ : V → ℝ}
    (h₁ : Routes G f₁ d₁) (h₂ : Routes G f₂ d₂) : Routes G (f₁ + f₂) (d₁ + d₂) := by
  rw [Routes] at h₁ h₂ ⊢
  rw [Matrix.mulVec_add, h₁, h₂]

/-- Routing is linear under scalar multiplication. -/
theorem routes_smul {f : DirectedEdge G → ℝ} {d : V → ℝ}
    (h : Routes G f d) (c : ℝ) : Routes G (c • f) (c • d) := by
  rw [Routes] at h ⊢
  rw [Matrix.mulVec_smul, h]

/-- Routing is additive over finite sums. -/
theorem routes_sum {κ : Type*} (s : Finset κ) (f : κ → DirectedEdge G → ℝ) (d : κ → V → ℝ)
    (h : ∀ k ∈ s, Routes G (f k) (d k)) :
    Routes G (∑ k ∈ s, f k) (∑ k ∈ s, d k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [routes_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact routes_add G (h a (mem_insert_self a s)) (ih fun k hk ↦ h k (mem_insert_of_mem hk))

/-- Cost `‖W f‖₁` of a flow `f` (`main.tex:262`). -/
def flowCost (f : DirectedEdge G → ℝ) : ℝ :=
  l1Norm (weightMatrix G *ᵥ f)

/-- Explicit sum formula `flowCost G f = ∑ e, e.weight * |f e|`. -/
theorem flowCost_eq (f : DirectedEdge G → ℝ) :
    flowCost G f = ∑ e : DirectedEdge G, e.weight * |f e| := by
  rw [flowCost, l1Norm_eq]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [weightMatrix_mulVec_apply, abs_mul, abs_of_pos e.weight_pos]

/-- Flow cost is nonnegative. -/
theorem flowCost_nonneg (f : DirectedEdge G → ℝ) : 0 ≤ flowCost G f :=
  l1Norm_nonneg _

/-- The zero flow has zero cost. -/
@[simp]
theorem flowCost_zero : flowCost G 0 = 0 := by
  simp [flowCost]

/-- Triangle inequality for flow cost. -/
theorem flowCost_add_le (f₁ f₂ : DirectedEdge G → ℝ) :
    flowCost G (f₁ + f₂) ≤ flowCost G f₁ + flowCost G f₂ := by
  simpa only [flowCost, Matrix.mulVec_add] using
    l1Norm_add_le (weightMatrix G *ᵥ f₁) (weightMatrix G *ᵥ f₂)

/-- Scaling a flow scales its cost by `|c|`. -/
theorem flowCost_smul (c : ℝ) (f : DirectedEdge G → ℝ) :
    flowCost G (c • f) = |c| * flowCost G f := by
  simpa only [flowCost, Matrix.mulVec_smul] using l1Norm_smul c (weightMatrix G *ᵥ f)

/-- Triangle inequality for finite sums of flows. -/
theorem flowCost_sum_le {κ : Type*} (s : Finset κ) (f : κ → DirectedEdge G → ℝ) :
    flowCost G (∑ k ∈ s, f k) ≤ ∑ k ∈ s, flowCost G (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (flowCost_add_le G (f a) (∑ k ∈ s, f k)).trans (by linarith)

/-- Flow cost of `W⁻¹ *ᵥ p` equals `l1Norm p` (`main.tex:364, 389`). -/
theorem flowCost_invWeight_mulVec (p : DirectedEdge G → ℝ) :
    flowCost G (invWeightMatrix G *ᵥ p) = l1Norm p := by
  rw [flowCost, weightMatrix_mulVec_invWeightMatrix]

/-- Dual norm `‖W⁻¹ Bᵀ φ‖_∞` of a potential vector `φ : V → ℝ` (`main.tex:271`). -/
noncomputable def dualNorm (φ : V → ℝ) : ℝ :=
  ‖invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)‖

/-- Formula for `dualNorm G φ`. -/
theorem dualNorm_eq (φ : V → ℝ) :
    dualNorm G φ = ‖invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)‖ := by
  rfl

/-- `dualNorm G φ` is nonnegative. -/
theorem dualNorm_nonneg (φ : V → ℝ) : 0 ≤ dualNorm G φ :=
  norm_nonneg _

/-- The zero potential has zero dual norm. -/
@[simp]
theorem dualNorm_zero : dualNorm G 0 = 0 := by
  simp [dualNorm]

/-- Scaling a potential scales its dual norm by `|c|`. -/
theorem dualNorm_smul (c : ℝ) (φ : V → ℝ) :
    dualNorm G (c • φ) = |c| * dualNorm G φ := by
  simp only [dualNorm, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs]

/-- Characterization of `dualNorm G φ ≤ α` for `0 ≤ α`: every edge satisfies
`|φ e.src - φ e.dst| ≤ α * e.weight`. -/
theorem dualNorm_le_iff {φ : V → ℝ} {α : ℝ} (hα : 0 ≤ α) :
    dualNorm G φ ≤ α ↔ ∀ e : DirectedEdge G, |φ e.src - φ e.dst| ≤ α * e.weight := by
  rw [dualNorm, norm_le_iff_forall_abs_le hα]
  refine forall_congr' fun e ↦ ?_
  rw [invWeightMatrix_mulVec_incidenceMatrix_transpose_apply, abs_div, abs_of_pos e.weight_pos,
    div_le_iff₀ e.weight_pos]

/-- Edge Lipschitz bound: for any adjacent `u, v`,
`|φ u - φ v| ≤ dualNorm G φ * G.weight s(u, v)`. -/
theorem abs_sub_le_dualNorm_mul_weight (φ : V → ℝ) {u v : V} (hadj : G.graph.Adj u v) :
    |φ u - φ v| ≤ dualNorm G φ * G.weight s(u, v) := by
  have hle := (dualNorm_le_iff G (dualNorm_nonneg G φ)).mp le_rfl
  rcases lt_or_gt_of_ne (G.graph.ne_of_adj hadj) with hlt | hgt
  · exact hle ⟨u, v, hlt, hadj⟩
  · have h := hle ⟨v, u, hgt, hadj.symm⟩
    rw [abs_sub_comm] at h
    simpa only [DirectedEdge.weight, Sym2.eq_swap] using h

/-- Walk Lipschitz bound: along any walk `p` from `u` to `v`,
`|φ u - φ v| ≤ dualNorm G φ * walkLength G.weight p` (`main.tex:420`). -/
theorem abs_sub_le_dualNorm_mul_walkLength (φ : V → ℝ) {u v : V} (p : G.graph.Walk u v) :
    |φ u - φ v| ≤ dualNorm G φ * SimpleGraph.walkLength G.weight p := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [SimpleGraph.walkLength_cons, mul_add]
    have htri : |φ a - φ c| ≤ |φ a - φ b| + |φ b - φ c| := by
      have h := abs_add_le (φ a - φ b) (φ b - φ c)
      rwa [sub_add_sub_cancel] at h
    have hedge := abs_sub_le_dualNorm_mul_weight G φ hab
    linarith

/-- Dual feasibility predicate: `‖W⁻¹ Bᵀ φ‖_∞ ≤ 1` (`main.tex:271`). -/
def IsDualFeasible (φ : V → ℝ) : Prop :=
  dualNorm G φ ≤ 1

/-- Characterization of dual feasibility. -/
theorem isDualFeasible_iff {φ : V → ℝ} :
    IsDualFeasible G φ ↔ dualNorm G φ ≤ 1 := by
  rfl

/-- The zero potential is dual feasible. -/
theorem isDualFeasible_zero : IsDualFeasible G 0 := by
  simp [IsDualFeasible]

/-- **Weak LP duality** (`main.tex:321`): for any flow `f` routing `d` and any potential `φ`,
`⟨d, φ⟩ ≤ flowCost G f * dualNorm G φ`; in particular, if `φ` is dual feasible then
`⟨d, φ⟩ ≤ flowCost G f`. -/
theorem dotProduct_le_flowCost_mul_dualNorm {f : DirectedEdge G → ℝ} {d : V → ℝ}
    (hroute : Routes G f d) (φ : V → ℝ) :
    d ⬝ᵥ φ ≤ flowCost G f * dualNorm G φ := by
  have hadj : d ⬝ᵥ φ =
      (weightMatrix G *ᵥ f) ⬝ᵥ (invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)) := by
    have hmul : (weightMatrix G *ᵥ f) ⬝ᵥ (invWeightMatrix G *ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ)) =
        f ⬝ᵥ ((incidenceMatrix G)ᵀ *ᵥ φ) := by
      simp only [dotProduct, weightMatrix_mulVec_apply, invWeightMatrix_mulVec_apply]
      refine sum_congr rfl fun e _ ↦ ?_
      field_simp [e.weight_pos.ne']
    rw [hmul, ← hroute, Matrix.mulVec_transpose, dotProduct_comm f,
      ← Matrix.dotProduct_mulVec, dotProduct_comm]
  rw [hadj]
  exact dotProduct_le_l1Norm_mul_norm _ _

/-- **Weak LP duality** for dual-feasible potentials (`main.tex:321`):
`IsDualFeasible G φ → Routes G f d → ⟨d, φ⟩ ≤ flowCost G f`. -/
theorem dotProduct_le_flowCost {f : DirectedEdge G → ℝ} {d φ : V → ℝ}
    (hφ : IsDualFeasible G φ) (hroute : Routes G f d) :
    d ⬝ᵥ φ ≤ flowCost G f := by
  calc
    d ⬝ᵥ φ ≤ flowCost G f * dualNorm G φ := dotProduct_le_flowCost_mul_dualNorm G hroute φ
    _ ≤ flowCost G f * 1 := mul_le_mul_of_nonneg_left hφ (flowCost_nonneg G f)
    _ = flowCost G f := mul_one _

/-- Unit flow sending `1` unit from `u` to `v` across an edge `hadj : G.graph.Adj u v`. -/
def edgeUnitFlow {u v : V} (hadj : G.graph.Adj u v) : DirectedEdge G → ℝ :=
  if h : u < v then
    Pi.single ⟨u, v, h, hadj⟩ 1
  else
    have hgt : v < u := lt_of_le_of_ne (not_lt.mp h) (G.graph.ne_of_adj hadj).symm
    Pi.single ⟨v, u, hgt, hadj.symm⟩ (-1)

/-- `edgeUnitFlow G hadj` routes `1_u - 1_v`. -/
theorem routes_edgeUnitFlow {u v : V} (hadj : G.graph.Adj u v) :
    Routes G (edgeUnitFlow G hadj) (Pi.single u 1 - Pi.single v 1) := by
  unfold Routes edgeUnitFlow
  split_ifs with h
  · exact incidenceMatrix_mulVec_single G ⟨u, v, h, hadj⟩
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp h) (G.graph.ne_of_adj hadj).symm
    have hneg : Pi.single (⟨v, u, hgt, hadj.symm⟩ : DirectedEdge G) (-1 : ℝ) =
        (-1 : ℝ) • Pi.single (⟨v, u, hgt, hadj.symm⟩ : DirectedEdge G) (1 : ℝ) := by
      ext e
      by_cases he : e = ⟨v, u, hgt, hadj.symm⟩ <;> simp [he]
    rw [hneg, Matrix.mulVec_smul, incidenceMatrix_mulVec_single G ⟨v, u, hgt, hadj.symm⟩]
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- The cost of `edgeUnitFlow G hadj` equals `G.weight s(u, v)`. -/
theorem flowCost_edgeUnitFlow {u v : V} (hadj : G.graph.Adj u v) :
    flowCost G (edgeUnitFlow G hadj) = G.weight s(u, v) := by
  rw [flowCost_eq]
  unfold edgeUnitFlow
  split_ifs with h
  · let e₀ : DirectedEdge G := ⟨u, v, h, hadj⟩
    have hsum :
        ∑ e : DirectedEdge G, e.weight * |(Pi.single e₀ (1 : ℝ) : DirectedEdge G → ℝ) e| =
          e₀.weight * |(Pi.single e₀ (1 : ℝ) : DirectedEdge G → ℝ) e₀| :=
      sum_eq_single e₀
        (fun e _ hne ↦ by rw [Pi.single_eq_of_ne hne, abs_zero, mul_zero])
        (fun hmem ↦ (hmem (mem_univ e₀)).elim)
    rw [hsum]
    simp [e₀, DirectedEdge.weight]
  · have hgt : v < u := lt_of_le_of_ne (not_lt.mp h) (G.graph.ne_of_adj hadj).symm
    let e₀ : DirectedEdge G := ⟨v, u, hgt, hadj.symm⟩
    have hsum :
        ∑ e : DirectedEdge G, e.weight * |(Pi.single e₀ (-1 : ℝ) : DirectedEdge G → ℝ) e| =
          e₀.weight * |(Pi.single e₀ (-1 : ℝ) : DirectedEdge G → ℝ) e₀| :=
      sum_eq_single e₀
        (fun e _ hne ↦ by rw [Pi.single_eq_of_ne hne, abs_zero, mul_zero])
        (fun hmem ↦ (hmem (mem_univ e₀)).elim)
    rw [hsum]
    simp [e₀, DirectedEdge.weight, Sym2.eq_swap]

/-- Unit flow sending `1` unit along a walk `p : G.graph.Walk u v`. -/
def walkFlow : ∀ {u v : V}, G.graph.Walk u v → (DirectedEdge G → ℝ)
  | _, _, .nil => 0
  | _, _, .cons hadj q => edgeUnitFlow G hadj + walkFlow q

/-- `walkFlow G p` routes `1_u - 1_v`. -/
theorem routes_walkFlow {u v : V} (p : G.graph.Walk u v) :
    Routes G (walkFlow G p) (Pi.single u 1 - Pi.single v 1) := by
  induction p with
  | nil =>
    rw [walkFlow]
    simpa only [sub_self] using routes_zero G
  | @cons a b c hab q ih =>
    have hadd := routes_add G (routes_edgeUnitFlow G hab) ih
    have hcancel :
        ((Pi.single a (1 : ℝ) : V → ℝ) - Pi.single b 1) +
            ((Pi.single b (1 : ℝ) : V → ℝ) - Pi.single c 1) =
          (Pi.single a (1 : ℝ) : V → ℝ) - Pi.single c 1 := by
      ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    rwa [hcancel] at hadd

/-- The cost of `walkFlow G p` is at most `SimpleGraph.walkLength G.weight p`. -/
theorem flowCost_walkFlow_le {u v : V} (p : G.graph.Walk u v) :
    flowCost G (walkFlow G p) ≤ SimpleGraph.walkLength G.weight p := by
  induction p with
  | nil => simp [walkFlow]
  | @cons a b c hab q ih =>
    rw [walkFlow, SimpleGraph.walkLength_cons]
    have hadd := flowCost_add_le G (edgeUnitFlow G hab) (walkFlow G q)
    rw [flowCost_edgeUnitFlow G hab] at hadd
    linarith

/-- Every proper demand on a connected weighted graph `G` is routable by some flow `f`. -/
theorem exists_routes_of_isProperDemand {d : V → ℝ} (hd : IsProperDemand d) :
    ∃ f : DirectedEdge G → ℝ, Routes G f d := by
  obtain ⟨r⟩ := G.connected.nonempty
  let walk : ∀ v : V, G.graph.Walk v r := fun v ↦ (G.connected v r).some
  let f : DirectedEdge G → ℝ := ∑ v : V, d v • walkFlow G (walk v)
  refine ⟨f, ?_⟩
  have hroute : Routes G f (∑ v : V, d v • (Pi.single v (1 : ℝ) - Pi.single r 1)) :=
    routes_sum G univ (fun v ↦ d v • walkFlow G (walk v))
      (fun v ↦ d v • (Pi.single v 1 - Pi.single r 1))
      fun v _ ↦ routes_smul G (routes_walkFlow G (walk v)) (d v)
  have hsum_eq : ∑ v : V, d v • (Pi.single v (1 : ℝ) - Pi.single r 1) = d := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      sum_sub_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ,
      ↓reduceIte]
    have hzero : (∑ v : V, if x = r then d v else 0) = 0 := by
      split_ifs
      · exact hd
      · simp
    linarith
  rwa [hsum_eq] at hroute

/-- Optimal transshipment cost `‖d‖_OPT = inf { ‖W f‖₁ | B f = d }` (`main.tex:264`). -/
noncomputable def optCost (d : V → ℝ) : ℝ :=
  sInf { c : ℝ | ∃ f : DirectedEdge G → ℝ, Routes G f d ∧ flowCost G f = c }

/-- Existence of an optimal routing flow attaining `optCost G d` for every proper demand `d`
(via compactness of bounded flow sublevel sets in finite-dimensional `ℝ^{E}`). -/
theorem exists_optFlow {d : V → ℝ} (hd : IsProperDemand d) :
    ∃ f : DirectedEdge G → ℝ, Routes G f d ∧ flowCost G f = optCost G d := by
  obtain ⟨f₀, hf₀⟩ := exists_routes_of_isProperDemand G hd
  let S : Set (DirectedEdge G → ℝ) := { f | Routes G f d ∧ flowCost G f ≤ flowCost G f₀ }
  have hne : S.Nonempty := ⟨f₀, hf₀, le_rfl⟩
  have hcont_route : Continuous (fun f : DirectedEdge G → ℝ ↦ incidenceMatrix G *ᵥ f) := by
    refine continuous_pi fun v ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hcont_cost : Continuous (fun f : DirectedEdge G → ℝ ↦ flowCost G f) := by
    have heq : (fun f : DirectedEdge G → ℝ ↦ flowCost G f) =
        fun f ↦ ∑ e : DirectedEdge G, e.weight * |f e| := funext (flowCost_eq G)
    rw [heq]
    fun_prop
  have hclosed : IsClosed S :=
    (isClosed_eq hcont_route continuous_const).inter
      (isClosed_le hcont_cost continuous_const)
  have hbdd : Bornology.IsBounded S := by
    let R : ℝ := ∑ e : DirectedEdge G, flowCost G f₀ / e.weight
    refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨R, fun f hf ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hR_nonneg : 0 ≤ R :=
      sum_nonneg fun e _ ↦ div_nonneg (flowCost_nonneg G f₀) e.weight_pos.le
    rw [norm_le_iff_forall_abs_le hR_nonneg]
    intro e
    have hterm : e.weight * |f e| ≤ flowCost G f₀ := by
      calc
        e.weight * |f e| ≤ ∑ e' : DirectedEdge G, e'.weight * |f e'| :=
          single_le_sum (fun e' _ ↦ mul_nonneg e'.weight_pos.le (abs_nonneg _)) (mem_univ e)
        _ = flowCost G f := (flowCost_eq G f).symm
        _ ≤ flowCost G f₀ := hf.2
    have hle_div : |f e| ≤ flowCost G f₀ / e.weight := by
      rw [le_div_iff₀ e.weight_pos, mul_comm]
      exact hterm
    exact hle_div.trans (single_le_sum
      (fun e' _ ↦ div_nonneg (flowCost_nonneg G f₀) e'.weight_pos.le) (mem_univ e))
  have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨fstar, hfstar_mem, hfstar_min⟩ := hcompact.exists_isMinOn hne hcont_cost.continuousOn
  refine ⟨fstar, hfstar_mem.1, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨flowCost G f₀, f₀, hf₀, rfl⟩ ?_
    rintro c ⟨f, hf_route, rfl⟩
    by_cases hle : flowCost G f ≤ flowCost G f₀
    · exact hfstar_min ⟨hf_route, hle⟩
    · push Not at hle
      exact hfstar_mem.2.trans hle.le
  · exact csInf_le ⟨0, by rintro _ ⟨f, _, rfl⟩; exact flowCost_nonneg G f⟩
      ⟨fstar, hfstar_mem.1, rfl⟩

/-- `optCost G d` is nonnegative for every demand `d`. -/
theorem optCost_nonneg (d : V → ℝ) : 0 ≤ optCost G d := by
  by_cases hne : { c : ℝ | ∃ f : DirectedEdge G → ℝ, Routes G f d ∧ flowCost G f = c }.Nonempty
  · exact le_csInf hne fun c ⟨f, _, hc⟩ ↦ hc ▸ flowCost_nonneg G f
  · rw [optCost, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- Any flow routing `d` upper-bounds `optCost G d`. -/
theorem optCost_le_flowCost {f : DirectedEdge G → ℝ} {d : V → ℝ} (h : Routes G f d) :
    optCost G d ≤ flowCost G f :=
  csInf_le ⟨0, by rintro _ ⟨f', _, rfl⟩; exact flowCost_nonneg G f'⟩ ⟨f, h, rfl⟩

/-- The zero demand has optimal transshipment cost `0`. -/
@[simp]
theorem optCost_zero : optCost G 0 = 0 :=
  le_antisymm (by simpa only [flowCost_zero] using optCost_le_flowCost G (routes_zero G))
    (optCost_nonneg G 0)

/-- **Weak LP duality** (`main.tex:321`): for any proper demand `d` and dual-feasible potential `φ`,
`⟨d, φ⟩ ≤ ‖d‖_OPT`. -/
theorem dotProduct_le_optCost {d φ : V → ℝ} (hd : IsProperDemand d) (hφ : IsDualFeasible G φ) :
    d ⬝ᵥ φ ≤ optCost G d := by
  obtain ⟨f, hf_route, hf_opt⟩ := exists_optFlow G hd
  rw [← hf_opt]
  exact dotProduct_le_flowCost G hφ hf_route

/-- Subadditivity (triangle inequality) of `optCost` on proper demands. -/
theorem optCost_add_le {d₁ d₂ : V → ℝ} (h₁ : IsProperDemand d₁) (h₂ : IsProperDemand d₂) :
    optCost G (d₁ + d₂) ≤ optCost G d₁ + optCost G d₂ := by
  obtain ⟨f₁, hr₁, hc₁⟩ := exists_optFlow G h₁
  obtain ⟨f₂, hr₂, hc₂⟩ := exists_optFlow G h₂
  calc
    optCost G (d₁ + d₂) ≤ flowCost G (f₁ + f₂) := optCost_le_flowCost G (routes_add G hr₁ hr₂)
    _ ≤ flowCost G f₁ + flowCost G f₂ := flowCost_add_le G f₁ f₂
    _ = optCost G d₁ + optCost G d₂ := by rw [hc₁, hc₂]

/-- Homogeneity `‖c • d‖_OPT = |c| * ‖d‖_OPT` on proper demands. -/
theorem optCost_smul (c : ℝ) {d : V → ℝ} (hd : IsProperDemand d) :
    optCost G (c • d) = |c| * optCost G d := by
  by_cases hc : c = 0
  · subst hc
    simp
  · apply le_antisymm
    · obtain ⟨f, hr, hcost⟩ := exists_optFlow G hd
      calc
        optCost G (c • d) ≤ flowCost G (c • f) := optCost_le_flowCost G (routes_smul G hr c)
        _ = |c| * flowCost G f := flowCost_smul G c f
        _ = |c| * optCost G d := by rw [hcost]
    · obtain ⟨g, hr, hcost⟩ := exists_optFlow G (hd.smul c)
      have hr' : Routes G (c⁻¹ • g) d := by
        have h := routes_smul G hr c⁻¹
        rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
      have hle : optCost G d ≤ |c⁻¹| * optCost G (c • d) := by
        calc
          optCost G d ≤ flowCost G (c⁻¹ • g) := optCost_le_flowCost G hr'
          _ = |c⁻¹| * flowCost G g := flowCost_smul G c⁻¹ g
          _ = |c⁻¹| * optCost G (c • d) := by rw [hcost]
      have habs : 0 < |c| := abs_pos.mpr hc
      rw [abs_inv] at hle
      calc
        |c| * optCost G d ≤ |c| * (|c|⁻¹ * optCost G (c • d)) :=
          mul_le_mul_of_nonneg_left hle habs.le
        _ = optCost G (c • d) := by field_simp [habs.ne']

/-- Optimal cost of routing a unit `s`-to-`t` demand is at most
`SimpleGraph.vertexDist G.graph G.weight s t`. -/
theorem optCost_unitDemand_le_vertexDist (s t : V) :
    optCost G (Pi.single s 1 - Pi.single t 1) ≤ SimpleGraph.vertexDist G.graph G.weight s t := by
  obtain ⟨p, _, hp_len⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
    (fun _ _ h ↦ G.weight_nonneg h) (G.connected s t)
  rw [← hp_len]
  exact (optCost_le_flowCost G (routes_walkFlow G p)).trans (flowCost_walkFlow_le G p)

/-- Optimal cost of routing a single edge's unit demand `1_{e.src} - 1_{e.dst}` is at most
`e.weight` (`main.tex:450`). -/
theorem optCost_edgeDemand_le_weight (e : DirectedEdge G) :
    optCost G (Pi.single e.src 1 - Pi.single e.dst 1) ≤ e.weight := by
  calc
    optCost G (Pi.single e.src 1 - Pi.single e.dst 1)
        ≤ flowCost G (edgeUnitFlow G e.adj) := optCost_le_flowCost G (routes_edgeUnitFlow G e.adj)
    _ = e.weight := flowCost_edgeUnitFlow G e.adj

/-! ### Definition 3.1: Preconditioners (`def:preconditioner`) -/

/-- **Definition 3.1 (`def:preconditioner`)**: An `α`-approximate (primal-dual) preconditioner for
a weighted graph `G` maps every proper demand `d` to a primal-dual pair `(f, φ)` satisfying
primal feasibility (`B f = d`), approximate dual feasibility (`‖W⁻¹ Bᵀ φ‖_∞ ≤ α`), and strong
duality (`‖W f‖₁ ≤ ⟨d, φ⟩`). -/
structure Preconditioner (α : ℝ) where
  /-- Primal flow returned for a demand `d`. -/
  flow : (V → ℝ) → (DirectedEdge G → ℝ)
  /-- Dual potential vector returned for a demand `d`. -/
  potential : (V → ℝ) → (V → ℝ)
  /-- Primal feasibility: `B (flow d) = d` for every proper demand `d`. -/
  routes : ∀ d, IsProperDemand d → Routes G (flow d) d
  /-- Approximate dual feasibility: `‖W⁻¹ Bᵀ (potential d)‖_∞ ≤ α` for every proper demand `d`. -/
  dual_feas : ∀ d, IsProperDemand d → dualNorm G (potential d) ≤ α
  /-- Strong duality: `‖W (flow d)‖₁ ≤ ⟨d, potential d⟩` for every proper demand `d`. -/
  strong_duality : ∀ d, IsProperDemand d → flowCost G (flow d) ≤ d ⬝ᵥ potential d

/-- **Definition 3.1 (`def:preconditioner`, dual-only)**: An `α`-approximate dual-only
preconditioner for `G` maps every proper demand `d` to potentials `φ` such that
`‖W⁻¹ Bᵀ φ‖_∞ ≤ α` and there exists some (non-returned) flow `f` with `B f = d` and
`‖W f‖₁ ≤ ⟨d, φ⟩`. -/
structure DualOnlyPreconditioner (α : ℝ) where
  /-- Dual potential vector returned for a demand `d`. -/
  potential : (V → ℝ) → (V → ℝ)
  /-- Approximate dual feasibility: `‖W⁻¹ Bᵀ (potential d)‖_∞ ≤ α` for every proper demand `d`. -/
  dual_feas : ∀ d, IsProperDemand d → dualNorm G (potential d) ≤ α
  /-- Existence of a primal certificate `f` with `B f = d` and `‖W f‖₁ ≤ ⟨d, potential d⟩`. -/
  exists_primal : ∀ d, IsProperDemand d →
    ∃ f : DirectedEdge G → ℝ, Routes G f d ∧ flowCost G f ≤ d ⬝ᵥ potential d

/-- Every primal-dual preconditioner induces a dual-only preconditioner with the same potential map
and approximation factor `α`. -/
def Preconditioner.toDualOnly {α : ℝ} (P : Preconditioner G α) : DualOnlyPreconditioner G α where
  potential := P.potential
  dual_feas := P.dual_feas
  exists_primal d hd := ⟨P.flow d, P.routes d hd, P.strong_duality d hd⟩

/-- The induced dual-only preconditioner preserves the potential map. -/
@[simp]
theorem Preconditioner.toDualOnly_potential {α : ℝ} (P : Preconditioner G α) :
    (P.toDualOnly G).potential = P.potential := by
  rfl

/-- Scaling `P.potential d` by `α⁻¹` (for `α > 0`) gives a dual-feasible potential. -/
theorem DualOnlyPreconditioner.isDualFeasible_inv_smul {α : ℝ} (hα : 0 < α)
    (P : DualOnlyPreconditioner G α) {d : V → ℝ} (hd : IsProperDemand d) :
    IsDualFeasible G (α⁻¹ • P.potential d) := by
  rw [IsDualFeasible, dualNorm_smul, abs_of_pos (inv_pos.mpr hα)]
  calc
    α⁻¹ * dualNorm G (P.potential d) ≤ α⁻¹ * α :=
      mul_le_mul_of_nonneg_left (P.dual_feas d hd) (inv_nonneg.mpr hα.le)
    _ = 1 := inv_mul_cancel₀ hα.ne'

/-- Approximation chain (`main.tex:323`) for a dual-only preconditioner:
`‖d‖_OPT ≤ ⟨d, φ⟩ ≤ α · ‖d‖_OPT` whenever `α > 0`. -/
theorem DualOnlyPreconditioner.approx_chain {α : ℝ} (hα : 0 < α)
    (P : DualOnlyPreconditioner G α) {d : V → ℝ} (hd : IsProperDemand d) :
    optCost G d ≤ d ⬝ᵥ P.potential d ∧ d ⬝ᵥ P.potential d ≤ α * optCost G d := by
  obtain ⟨f, hroute, hsd⟩ := P.exists_primal d hd
  have hlower : optCost G d ≤ d ⬝ᵥ P.potential d :=
    (optCost_le_flowCost G hroute).trans hsd
  have hdual : d ⬝ᵥ (α⁻¹ • P.potential d) ≤ optCost G d :=
    dotProduct_le_optCost G hd (P.isDualFeasible_inv_smul G hα hd)
  rw [dotProduct_smul, smul_eq_mul] at hdual
  have hupper : d ⬝ᵥ P.potential d ≤ α * optCost G d := by
    calc
      d ⬝ᵥ P.potential d = α * (α⁻¹ * (d ⬝ᵥ P.potential d)) := by field_simp [hα.ne']
      _ ≤ α * optCost G d := mul_le_mul_of_nonneg_left hdual hα.le
  exact ⟨hlower, hupper⟩

/-- Approximation chain (`main.tex:323`) for a primal-dual preconditioner:
`‖d‖_OPT ≤ ‖W f‖₁ ≤ ⟨d, φ⟩ ≤ α · ‖d‖_OPT` whenever `α > 0`. -/
theorem Preconditioner.approx_chain {α : ℝ} (hα : 0 < α)
    (P : Preconditioner G α) {d : V → ℝ} (hd : IsProperDemand d) :
    optCost G d ≤ flowCost G (P.flow d) ∧
      flowCost G (P.flow d) ≤ d ⬝ᵥ P.potential d ∧
      d ⬝ᵥ P.potential d ≤ α * optCost G d :=
  ⟨optCost_le_flowCost G (P.routes d hd), P.strong_duality d hd,
    ((P.toDualOnly G).approx_chain G hα hd).2⟩

/-- On any nontrivial weighted graph, every dual-only `α`-approximate preconditioner automatically
satisfies `1 ≤ α`. -/
theorem DualOnlyPreconditioner.one_le_alpha [Nontrivial V] {α : ℝ}
    (P : DualOnlyPreconditioner G α) : 1 ≤ α := by
  obtain ⟨e⟩ := nonempty_directedEdge G
  let d : V → ℝ := Pi.single e.src 1 - Pi.single e.dst 1
  have hd : IsProperDemand d := isProperDemand_single_sub_single e.src e.dst
  obtain ⟨f, hroute, hsd⟩ := P.exists_primal d hd
  have hpos : 0 < flowCost G f := by
    have hne : f ≠ 0 := by
      intro hf0
      have h0 : d = 0 := by simpa only [Routes, hf0, Matrix.mulVec_zero] using hroute.symm
      have hsrc : d e.src = 0 := congrFun h0 e.src
      have hne_st : e.src ≠ e.dst := ne_of_lt e.lt
      simp only [d, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne_st, sub_zero] at hsrc
      norm_num at hsrc
    obtain ⟨e', he'⟩ : ∃ e', f e' ≠ 0 := Function.ne_iff.mp hne
    rw [flowCost_eq]
    have hterm : 0 < e'.weight * |f e'| := mul_pos e'.weight_pos (abs_pos.mpr he')
    exact lt_of_lt_of_le hterm (single_le_sum
      (fun e'' _ ↦ mul_nonneg e''.weight_pos.le (abs_nonneg _)) (mem_univ e'))
  have hweak := dotProduct_le_flowCost_mul_dualNorm G hroute (P.potential d)
  have hdn : 1 ≤ dualNorm G (P.potential d) := by nlinarith
  exact hdn.trans (P.dual_feas d hd)

end MatricesAndFlows

end Papers.arxiv_2110_11723
