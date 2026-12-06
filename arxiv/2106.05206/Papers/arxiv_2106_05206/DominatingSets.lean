module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Deyo and Veit Elser, "Avoiding Traps in
   Nonconvex Problems", arXiv:2106.05206 (v2), https://arxiv.org/abs/2106.05206. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Dominating Set Constraint Splitting, Feasible Bijection, and Projection $P_B$

Formalization of Section 4 (`Experiments with dominating sets`, lines 251–283) of Sean Deyo and
Veit Elser, *Avoiding Traps in Nonconvex Problems* (`arXiv:2106.05206v2`), covering the two-type
edge-and-vertex Euclidean state space `DomStateSpace G`, the discrete domination/budget constraint
`domSetA G η k` and linear agreement subspace `domSetB G η`, the bijection `domFeasibleEquiv`
between `domSetA G η k ∩ domSetB G η` and dominating sets of size at most $k$, and the exact
weighted-average orthogonal projection `domProjB`. The three-step discrete projection $P_A$ and
the Douglas–Rachford / metric-tuning / queens' graph benchmarks continue in
`Papers.arxiv_2106_05206.DominatingSetsProjA` and
`Papers.arxiv_2106_05206.DominatingSetsQueens`.

## Main declarations

- **Directed edges, state space, and constraints $A, B$**: `Papers.arxiv_2106_05206.inEdges`,
  `Papers.arxiv_2106_05206.DomDirectedEdge`, `Papers.arxiv_2106_05206.outEdges`,
  `Papers.arxiv_2106_05206.card_domDirectedEdge`, `Papers.arxiv_2106_05206.DomStateSpace`,
  `Papers.arxiv_2106_05206.domEdgeCoord`, `Papers.arxiv_2106_05206.domVertCoord`,
  `Papers.arxiv_2106_05206.dist_domStateSpace`, `Papers.arxiv_2106_05206.domSetA`,
  `Papers.arxiv_2106_05206.finite_domSetA`, `Papers.arxiv_2106_05206.isClosed_domSetA`,
  `Papers.arxiv_2106_05206.nonempty_domSetA`, `Papers.arxiv_2106_05206.domSetB`,
  `Papers.arxiv_2106_05206.domSubspaceB`, `Papers.arxiv_2106_05206.isClosed_domSetB`,
  `Papers.arxiv_2106_05206.convex_domSetB`, `Papers.arxiv_2106_05206.nonempty_domSetB`.
- **Feasible-point bijection**: `Papers.arxiv_2106_05206.domEncodeSet`,
  `Papers.arxiv_2106_05206.domDecodeSet`,
  `Papers.arxiv_2106_05206.domEncodeSet_mem_domSetB`,
  `Papers.arxiv_2106_05206.domEncodeSet_mem_domSetA_iff`,
  `Papers.arxiv_2106_05206.domFeasibleEquiv`,
  `Papers.arxiv_2106_05206.nonempty_domSetA_inter_domSetB_iff`,
  `Papers.arxiv_2106_05206.domSetA_inter_domSetB_eq_empty_iff`.
- **Weighted-average projection $P_B$**: `Papers.arxiv_2106_05206.domAvgB`,
  `Papers.arxiv_2106_05206.domProjB`, `Papers.arxiv_2106_05206.domProjB_mem_domSetB`,
  `Papers.arxiv_2106_05206.sub_domProjB_mem_orthogonal`,
  `Papers.arxiv_2106_05206.isMetricProj_domProjB`,
  `Papers.arxiv_2106_05206.nearestPts_domSetB_eq_singleton`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2106.05206v2`):

- Section 4, lines 251–270 (state space and constraints $A, B$): `DomDirectedEdge`,
  `card_domDirectedEdge`, `DomStateSpace`, `dist_domStateSpace`, `domSetA`, `domSetB`,
  `domSubspaceB`, `domEncodeSet`, `domFeasibleEquiv`, `nonempty_domSetA_inter_domSetB_iff`.
- Section 4, lines 280–283 (weighted-average projection $P_B$): `domAvgB`, `domProjB`,
  `sub_domProjB_mem_orthogonal`, `isMetricProj_domProjB`, `nearestPts_domSetB_eq_singleton`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2106_05206

open Finset Function Set SimpleGraph
open scoped RealInnerProductSpace

/-! ### Doubled Directed Edges, Product Euclidean Space, and Constraint Sets $A, B$ -/

section DirectedEdges

variable {V : Type*}

/-- Doubled (directed) edge type $E_2$ of a simple graph $G$: ordered pairs $(j, i)$ with
$G.\mathrm{Adj}\;j\;i$, representing directed edges $j \to i$ (tail $e.1.1 = j$, head $e.1.2 = i$).
-/
abbrev DomDirectedEdge (G : SimpleGraph V) : Type _ := {e : V × V // G.Adj e.1 e.2}

section FiniteDirectedEdges

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Incoming directed edges $j \to i$ in $E_2$ with head $e.1.2 = i$. -/
def inEdges (i : V) : Finset (DomDirectedEdge G) :=
  Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.2 = i)
theorem inEdges_def (i : V) :
    inEdges G i = Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.2 = i) := by rfl
@[simp, grind =] theorem mem_inEdges_iff {i : V} {e : DomDirectedEdge G} :
    e ∈ inEdges G i ↔ e.1.2 = i := by simp [inEdges_def]

/-- Outgoing directed edges $j \to i$ in $E_2$ with tail $e.1.1 = j$. -/
def outEdges (j : V) : Finset (DomDirectedEdge G) :=
  Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.1 = j)
theorem outEdges_def (j : V) :
    outEdges G j = Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.1 = j) := by rfl
@[simp, grind =] theorem mem_outEdges_iff {j : V} {e : DomDirectedEdge G} :
    e ∈ outEdges G j ↔ e.1.1 = j := by simp [outEdges_def]

/-- The number of outgoing directed edges leaving vertex $j$ equals `G.degree j`. -/
@[simp, grind =] theorem card_outEdges (j : V) : (outEdges G j).card = G.degree j := by
  rw [← G.card_neighborFinset_eq_degree j]
  refine Finset.card_bij (fun (e : DomDirectedEdge G) _ ↦ e.1.2)
    (fun e he ↦ (SimpleGraph.mem_neighborFinset G j e.1.2).mpr (((mem_outEdges_iff G).mp he) ▸ e.2))
    (fun e₁ he₁ e₂ he₂ h2 ↦ Subtype.ext (Prod.ext
      (((mem_outEdges_iff G).mp he₁).trans ((mem_outEdges_iff G).mp he₂).symm) h2))
    fun i hi ↦ ⟨⟨(j, i), (SimpleGraph.mem_neighborFinset G j i).mp hi⟩,
      (mem_outEdges_iff G).mpr rfl, rfl⟩

/-- The number of incoming directed edges entering vertex $i$ equals `G.degree i`. -/
@[simp, grind =] theorem card_inEdges (i : V) : (inEdges G i).card = G.degree i := by
  rw [← G.card_neighborFinset_eq_degree i]
  refine Finset.card_bij (fun (e : DomDirectedEdge G) _ ↦ e.1.1)
    (fun e he ↦ (SimpleGraph.mem_neighborFinset G i e.1.1).mpr
      (((mem_inEdges_iff G).mp he) ▸ e.2).symm)
    (fun e₁ he₁ e₂ he₂ h1 ↦ Subtype.ext (Prod.ext h1
      (((mem_inEdges_iff G).mp he₁).trans ((mem_inEdges_iff G).mp he₂).symm)))
    fun j hj ↦ ⟨⟨(j, i), ((SimpleGraph.mem_neighborFinset G i j).mp hj).symm⟩,
      (mem_inEdges_iff G).mpr rfl, rfl⟩

/-- When every vertex $i$ has at least one incoming edge $j \to i$, `inEdges G i` is nonempty. -/
theorem inEdges_nonempty (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (i : V) :
    (inEdges G i).Nonempty :=
  let ⟨j, hj⟩ := hIso i; ⟨⟨(j, i), hj⟩, (mem_inEdges_iff G).mpr rfl⟩

/-- Partition of a sum over `DomDirectedEdge G` by outgoing tail vertex $j = e.1.1$. -/
theorem sum_domDirectedEdge_eq_sum_outEdges {M : Type*} [AddCommMonoid M]
    (f : DomDirectedEdge G → M) :
    (∑ e : DomDirectedEdge G, f e) = ∑ j : V, ∑ e ∈ outEdges G j, f e := by
  simp only [outEdges_def]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm

/-- Partition of a sum over `DomDirectedEdge G` by incoming head vertex $i = e.1.2$. -/
theorem sum_domDirectedEdge_eq_sum_inEdges {M : Type*} [AddCommMonoid M]
    (f : DomDirectedEdge G → M) :
    (∑ e : DomDirectedEdge G, f e) = ∑ i : V, ∑ e ∈ inEdges G i, f e := by
  simp only [inEdges_def]
  exact (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) f).symm

end FiniteDirectedEdges

/-- The cardinality of `DomDirectedEdge G` equals twice `G.edgeFinset.card`. -/
theorem card_domDirectedEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (DomDirectedEdge G) = 2 * G.edgeFinset.card := by
  classical
  calc Fintype.card (DomDirectedEdge G)
      = ∑ _e : DomDirectedEdge G, 1 := by simp
    _ = ∑ j : V, ∑ _e ∈ outEdges G j, 1 := sum_domDirectedEdge_eq_sum_outEdges G _
    _ = ∑ j : V, G.degree j := by simp [card_outEdges]
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges

end DirectedEdges

section StateSpace

variable {V : Type*}

/-- Ambient two-type `L²` Euclidean state space
`WithLp 2 (EuclideanSpace ℝ (DomDirectedEdge G) × EuclideanSpace ℝ V)` of edge variables $x$ and
vertex variables $y$ for the dominating-set problem on $G$. -/
abbrev DomStateSpace (G : SimpleGraph V) : Type _ :=
  WithLp 2 (EuclideanSpace ℝ (DomDirectedEdge G) × EuclideanSpace ℝ V)

/-- Edge-coordinate projection $z \mapsto x \in \mathbb{R}^{E_2}$ on `DomStateSpace G`. -/
@[expose] def domEdgeCoord {G : SimpleGraph V} (z : DomStateSpace G) :
    EuclideanSpace ℝ (DomDirectedEdge G) := z.ofLp.1
theorem domEdgeCoord_def {G : SimpleGraph V} (z : DomStateSpace G) :
    domEdgeCoord z = z.ofLp.1 := rfl

/-- Vertex-coordinate projection $z \mapsto y \in \mathbb{R}^V$ on `DomStateSpace G`. -/
@[expose] def domVertCoord {G : SimpleGraph V} (z : DomStateSpace G) :
    EuclideanSpace ℝ V := z.ofLp.2
theorem domVertCoord_def {G : SimpleGraph V} (z : DomStateSpace G) :
    domVertCoord z = z.ofLp.2 := rfl

/-- Constructor pairing an edge vector $x$ and a vertex vector $y$ into `DomStateSpace G`. -/
@[expose] def domMkState {G : SimpleGraph V} (x : EuclideanSpace ℝ (DomDirectedEdge G))
    (y : EuclideanSpace ℝ V) : DomStateSpace G := WithLp.toLp 2 (x, y)
theorem domMkState_def {G : SimpleGraph V} (x : EuclideanSpace ℝ (DomDirectedEdge G))
    (y : EuclideanSpace ℝ V) : domMkState x y = WithLp.toLp 2 (x, y) := rfl

@[simp, grind =] theorem domEdgeCoord_domMkState {G : SimpleGraph V}
    (x : EuclideanSpace ℝ (DomDirectedEdge G)) (y : EuclideanSpace ℝ V) :
    domEdgeCoord (domMkState x y) = x := rfl
@[simp, grind =] theorem domVertCoord_domMkState {G : SimpleGraph V}
    (x : EuclideanSpace ℝ (DomDirectedEdge G)) (y : EuclideanSpace ℝ V) :
    domVertCoord (domMkState x y) = y := rfl

/-- Coordinatewise extensionality on `DomStateSpace G`. -/
theorem domStateSpace_ext {G : SimpleGraph V} {z₁ z₂ : DomStateSpace G}
    (he : ∀ e : DomDirectedEdge G, domEdgeCoord z₁ e = domEdgeCoord z₂ e)
    (hv : ∀ i : V, domVertCoord z₁ i = domVertCoord z₂ i) : z₁ = z₂ := by
  have hx : domEdgeCoord z₁ = domEdgeCoord z₂ := by ext e; exact he e
  have hy : domVertCoord z₁ = domVertCoord z₂ := by ext i; exact hv i
  calc z₁ = domMkState (domEdgeCoord z₁) (domVertCoord z₁) := rfl
    _ = domMkState (domEdgeCoord z₂) (domVertCoord z₂) := by rw [hx, hy]
    _ = z₂ := rfl

@[simp, grind =] theorem domEdgeCoord_zero {G : SimpleGraph V} :
    domEdgeCoord (0 : DomStateSpace G) = 0 := rfl
@[simp, grind =] theorem domVertCoord_zero {G : SimpleGraph V} :
    domVertCoord (0 : DomStateSpace G) = 0 := rfl
@[simp, grind =] theorem domEdgeCoord_add {G : SimpleGraph V} (z₁ z₂ : DomStateSpace G) :
    domEdgeCoord (z₁ + z₂) = domEdgeCoord z₁ + domEdgeCoord z₂ := rfl
@[simp, grind =] theorem domVertCoord_add {G : SimpleGraph V} (z₁ z₂ : DomStateSpace G) :
    domVertCoord (z₁ + z₂) = domVertCoord z₁ + domVertCoord z₂ := rfl
@[simp, grind =] theorem domEdgeCoord_sub {G : SimpleGraph V} (z₁ z₂ : DomStateSpace G) :
    domEdgeCoord (z₁ - z₂) = domEdgeCoord z₁ - domEdgeCoord z₂ := rfl
@[simp, grind =] theorem domVertCoord_sub {G : SimpleGraph V} (z₁ z₂ : DomStateSpace G) :
    domVertCoord (z₁ - z₂) = domVertCoord z₁ - domVertCoord z₂ := rfl
@[simp, grind =] theorem domEdgeCoord_smul {G : SimpleGraph V} (c : ℝ) (z : DomStateSpace G) :
    domEdgeCoord (c • z) = c • domEdgeCoord z := rfl
@[simp, grind =] theorem domVertCoord_smul {G : SimpleGraph V} (c : ℝ) (z : DomStateSpace G) :
    domVertCoord (c • z) = c • domVertCoord z := rfl

section NormAndDist

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Squared Euclidean norm `‖z‖ ^ 2 = ‖domEdgeCoord z‖ ^ 2 + ‖domVertCoord z‖ ^ 2`. -/
theorem norm_domStateSpace_sq (z : DomStateSpace G) :
    ‖z‖ ^ 2 = ‖domEdgeCoord z‖ ^ 2 + ‖domVertCoord z‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; rfl

/-- Inner product decomposition on `DomStateSpace G` over directed edges and vertices. -/
theorem inner_domStateSpace (z₁ z₂ : DomStateSpace G) :
    ⟪z₁, z₂⟫ = (∑ e : DomDirectedEdge G, domEdgeCoord z₁ e * domEdgeCoord z₂ e) +
      (∑ i : V, domVertCoord z₁ i * domVertCoord z₂ i) := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]; rfl

/-- Exact Euclidean distance formula
$d((x_1, y_1), (x_2, y_2)) = \sqrt{\|x_1 - x_2\|^2 + \|y_1 - y_2\|^2}$ on `DomStateSpace G`. -/
theorem dist_domStateSpace (z₁ z₂ : DomStateSpace G) :
    dist z₁ z₂ =
      √(‖domEdgeCoord z₁ - domEdgeCoord z₂‖ ^ 2 + ‖domVertCoord z₁ - domVertCoord z₂‖ ^ 2) := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), norm_domStateSpace_sq,
    domEdgeCoord_sub, domVertCoord_sub]

/-- Coordinatewise squared Euclidean distance on `DomStateSpace G`. -/
theorem dist_domStateSpace_sq (z₁ z₂ : DomStateSpace G) :
    dist z₁ z₂ ^ 2 = (∑ e : DomDirectedEdge G, (domEdgeCoord z₁ e - domEdgeCoord z₂ e) ^ 2) +
      (∑ i : V, (domVertCoord z₁ i - domVertCoord z₂ i) ^ 2) := by
  rw [dist_eq_norm, norm_domStateSpace_sq, domEdgeCoord_sub, domVertCoord_sub,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]

end NormAndDist

end StateSpace

section ConstraintSets

variable {V : Type*}

section SetBGeneral

variable (G : SimpleGraph V) (η : ℝ)

/-- Agreement constraint set $B = \{z \mid \forall (j \to i) \in E_2,\; x_{j \to i} = y_j / \eta\}$.
-/
def domSetB : Set (DomStateSpace G) :=
  {z : DomStateSpace G | ∀ e : DomDirectedEdge G, domEdgeCoord z e = domVertCoord z e.1.1 / η}
theorem domSetB_def :
    domSetB G η = {z : DomStateSpace G |
      ∀ e : DomDirectedEdge G, domEdgeCoord z e = domVertCoord z e.1.1 / η} := by rfl
@[simp, grind =] theorem mem_domSetB_iff {z : DomStateSpace G} :
    z ∈ domSetB G η ↔
      ∀ e : DomDirectedEdge G, domEdgeCoord z e = domVertCoord z e.1.1 / η := Iff.rfl

/-- Linear subspace of `DomStateSpace G` whose carrier is `domSetB G η`. -/
def domSubspaceB : Submodule ℝ (DomStateSpace G) where
  carrier := domSetB G η
  zero_mem' := fun _ ↦ by simp
  add_mem' := fun {z₁ z₂} hz₁ hz₂ e ↦ by
    simp only [domEdgeCoord_add, domVertCoord_add, PiLp.add_apply, hz₁ e, hz₂ e, add_div]
  smul_mem' := fun c {z} hz e ↦ by
    simp only [domEdgeCoord_smul, domVertCoord_smul, PiLp.smul_apply, smul_eq_mul, hz e,
      mul_div_assoc]
@[simp, grind =] theorem coe_domSubspaceB :
    (domSubspaceB G η : Set (DomStateSpace G)) = domSetB G η := by rfl
@[simp, grind =] theorem mem_domSubspaceB_iff {z : DomStateSpace G} :
    z ∈ domSubspaceB G η ↔ z ∈ domSetB G η := Iff.rfl

/-- The origin belongs to `domSetB G η`. -/
theorem zero_mem_domSetB : (0 : DomStateSpace G) ∈ domSetB G η := (domSubspaceB G η).zero_mem
/-- The agreement constraint set `domSetB G η` is nonempty. -/
theorem nonempty_domSetB : (domSetB G η).Nonempty := ⟨0, zero_mem_domSetB G η⟩
/-- The agreement constraint set `domSetB G η` is convex. -/
theorem convex_domSetB : Convex ℝ (domSetB G η) := (domSubspaceB G η).convex

/-- The agreement constraint set `domSetB G η` is closed in `DomStateSpace G`. -/
theorem isClosed_domSetB : IsClosed (domSetB G η) := by
  have heq : domSetB G η = ⋂ e : DomDirectedEdge G,
      {z : DomStateSpace G | domEdgeCoord z e = domVertCoord z e.1.1 / η} := by
    ext z; simp [domSetB_def]
  rw [heq]
  refine isClosed_iInter fun e ↦ isClosed_eq
    ((PiLp.continuous_apply 2 _ e).comp (continuous_fst.comp (WithLp.prod_continuous_ofLp (p := 2)
      (α := EuclideanSpace ℝ (DomDirectedEdge G)) (β := EuclideanSpace ℝ V))))
    (((PiLp.continuous_apply 2 _ e.1.1).comp (continuous_snd.comp (WithLp.prod_continuous_ofLp
      (p := 2) (α := EuclideanSpace ℝ (DomDirectedEdge G)) (β := EuclideanSpace ℝ V)))).div_const η)

end SetBGeneral

section SetAFinite

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Discrete local domination and cardinality constraint set `domSetA G η k` requiring:
`(A1)` $x_{j \to i} \in \{0, 1\}$, `(A2)` $y_i \in \{0, \eta\}$ and
$y_i / \eta + \sum_{j \to i} x_{j \to i} \ge 1$, and `(A3)` $\sum_{i \in V} y_i / \eta \le k$. -/
def domSetA (η : ℝ) (k : ℕ) : Set (DomStateSpace G) :=
  {z : DomStateSpace G |
    (∀ e : DomDirectedEdge G, domEdgeCoord z e = 0 ∨ domEdgeCoord z e = 1) ∧
    (∀ i : V, (domVertCoord z i = 0 ∨ domVertCoord z i = η) ∧
      domVertCoord z i / η +
        ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.2 = i),
          domEdgeCoord z e ≥ 1) ∧
    (∑ i : V, domVertCoord z i / η ≤ (k : ℝ))}
theorem domSetA_def (η : ℝ) (k : ℕ) :
    domSetA G η k = {z : DomStateSpace G |
      (∀ e : DomDirectedEdge G, domEdgeCoord z e = 0 ∨ domEdgeCoord z e = 1) ∧
      (∀ i : V, (domVertCoord z i = 0 ∨ domVertCoord z i = η) ∧
        domVertCoord z i / η +
          ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.2 = i),
            domEdgeCoord z e ≥ 1) ∧
      (∑ i : V, domVertCoord z i / η ≤ (k : ℝ))} := by rfl
@[simp, grind =] theorem mem_domSetA_iff {η : ℝ} {k : ℕ} {z : DomStateSpace G} :
    z ∈ domSetA G η k ↔
      (∀ e : DomDirectedEdge G, domEdgeCoord z e = 0 ∨ domEdgeCoord z e = 1) ∧
      (∀ i : V, (domVertCoord z i = 0 ∨ domVertCoord z i = η) ∧
        domVertCoord z i / η +
          ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.2 = i),
            domEdgeCoord z e ≥ 1) ∧
      (∑ i : V, domVertCoord z i / η ≤ (k : ℝ)) := Iff.rfl

/-- `domSetA G η k` is finite for every $\eta \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem finite_domSetA (η : ℝ) (k : ℕ) : (domSetA G η k).Finite := by
  have hSx : (Set.pi Set.univ (fun _ : DomDirectedEdge G ↦ ({0, 1} : Set ℝ))).Finite :=
    Set.Finite.pi fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert (0 : ℝ)
  have hSy : (Set.pi Set.univ (fun _ : V ↦ ({0, η} : Set ℝ))).Finite :=
    Set.Finite.pi fun _ ↦ (Set.finite_singleton η).insert (0 : ℝ)
  refine (hSx.prod hSy |>.image fun p ↦ domMkState (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2)).subset
    fun z hz ↦ ?_
  obtain ⟨hA1, hA2, _⟩ := (mem_domSetA_iff G).mp hz
  refine ⟨(fun e ↦ domEdgeCoord z e, fun i ↦ domVertCoord z i), ⟨?_, ?_⟩,
    domStateSpace_ext (fun _ ↦ rfl) (fun _ ↦ rfl)⟩
  · intro e _; simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hA1 e
  · intro i _; simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using (hA2 i).1

/-- `domSetA G η k` is closed in `DomStateSpace G`. -/
theorem isClosed_domSetA (η : ℝ) (k : ℕ) : IsClosed (domSetA G η k) :=
  (finite_domSetA G η k).isClosed

/-- When every vertex $i \in V$ has an incoming edge $j \to i$, `domSetA G η k` is nonempty for
every $\eta \in \mathbb{R}$ and $k \in \mathbb{N}$ (witnessed by $x \equiv 1, y \equiv 0$). -/
theorem nonempty_domSetA (hIso : ∀ i : V, ∃ j : V, G.Adj j i) (η : ℝ) (k : ℕ) :
    (domSetA G η k).Nonempty := by
  let z₀ : DomStateSpace G := domMkState (WithLp.toLp 2 (fun _ : DomDirectedEdge G ↦ (1 : ℝ))) 0
  refine ⟨z₀, (mem_domSetA_iff G).mpr ⟨fun _ ↦ Or.inr rfl, fun i ↦ ⟨Or.inl rfl, ?_⟩, ?_⟩⟩
  · have hposR : (1 : ℝ) ≤ ((inEdges G i).card : ℝ) :=
      by exact_mod_cast Finset.card_pos.mpr (inEdges_nonempty G hIso i)
    change (0 : ℝ) / η + ∑ _e ∈ inEdges G i, (1 : ℝ) ≥ 1
    rw [zero_div, zero_add, show (∑ _e ∈ inEdges G i, (1 : ℝ)) = (inEdges G i).card by simp]
    exact hposR
  · simp [z₀]

end SetAFinite

end ConstraintSets

/-! ### Exact Bijection Between $A \cap B$ and Bounded-Size Dominating Sets -/

section FeasibleEquiv

variable {V : Type*}

section EncodeGeneral

variable [DecidableEq V] (G : SimpleGraph V)

/-- Encoding of $S \subseteq V$ into `DomStateSpace G` with $y_i = \eta \mathbf{1}_{i \in S}$ and
$x_{j \to i} = \mathbf{1}_{j \in S}$. -/
def domEncodeSet (η : ℝ) (S : Finset V) : DomStateSpace G :=
  domMkState (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦ if e.1.1 ∈ S then (1 : ℝ) else 0))
    (WithLp.toLp 2 (fun i : V ↦ if i ∈ S then η else 0))
theorem domEncodeSet_def (η : ℝ) (S : Finset V) :
    domEncodeSet G η S =
      domMkState (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦ if e.1.1 ∈ S then (1 : ℝ) else 0))
        (WithLp.toLp 2 (fun i : V ↦ if i ∈ S then η else 0)) := by rfl
@[simp, grind =] theorem domEdgeCoord_domEncodeSet (η : ℝ) (S : Finset V) (e : DomDirectedEdge G) :
    domEdgeCoord (domEncodeSet G η S) e = if e.1.1 ∈ S then 1 else 0 := by rfl
@[simp, grind =] theorem domVertCoord_domEncodeSet (η : ℝ) (S : Finset V) (i : V) :
    domVertCoord (domEncodeSet G η S) i = if i ∈ S then η else 0 := by rfl

/-- For $\eta \ne 0$, `domEncodeSet G η S` belongs to `domSetB G η`. -/
theorem domEncodeSet_mem_domSetB {η : ℝ} (hη : η ≠ 0) (S : Finset V) :
    domEncodeSet G η S ∈ domSetB G η := fun e ↦ by
  rw [domEdgeCoord_domEncodeSet, domVertCoord_domEncodeSet]
  by_cases he : e.1.1 ∈ S <;> simp [he, div_self hη]

end EncodeGeneral

section DecodeGeneral

variable [Fintype V] {G : SimpleGraph V}

/-- Decoding map extracting $\{i \in V \mid y_i = \eta\}$ from $z \in \mathrm{DomStateSpace}\;G$. -/
def domDecodeSet (η : ℝ) (z : DomStateSpace G) : Finset V :=
  Finset.univ.filter (fun i : V ↦ domVertCoord z i = η)
theorem domDecodeSet_def (η : ℝ) (z : DomStateSpace G) :
    domDecodeSet η z = Finset.univ.filter (fun i : V ↦ domVertCoord z i = η) := by rfl
@[simp, grind =] theorem mem_domDecodeSet_iff {η : ℝ} {z : DomStateSpace G} {i : V} :
    i ∈ domDecodeSet η z ↔ domVertCoord z i = η := by simp [domDecodeSet_def]

end DecodeGeneral

/-- For $\eta \ne 0$, decoding `domEncodeSet G η S` recovers $S$. -/
@[simp, grind =] theorem domDecodeSet_domEncodeSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {η : ℝ} (hη : η ≠ 0) (S : Finset V) : domDecodeSet η (domEncodeSet G η S) = S := by
  ext i; by_cases hi : i ∈ S <;> simp [hi, hη.symm]

section FiniteFeasibleEquiv

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma sum_ite_eta_div {η : ℝ} (hη : η ≠ 0) (S : Finset V) :
    (∑ i : V, (if i ∈ S then η else 0) / η) = (S.card : ℝ) := by
  have hdiv : ∀ i : V, (if i ∈ S then η else 0) / η = if i ∈ S then (1 : ℝ) else 0 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi, div_self hη]
  simp only [hdiv, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- For $0 < \eta$, `domEncodeSet G η S ∈ domSetA G η k` iff $S$ dominates $G$ and $|S| \le k$. -/
theorem domEncodeSet_mem_domSetA_iff {η : ℝ} (hη : 0 < η) (k : ℕ) (S : Finset V) :
    domEncodeSet G η S ∈ domSetA G η k ↔ G.IsDominatingSet (S : Set V) ∧ S.card ≤ k := by
  have hη_ne : η ≠ 0 := hη.ne'
  have hdiv : ∀ i : V, domVertCoord (domEncodeSet G η S) i / η =
      if i ∈ S then 1 else 0 := fun i ↦ by
    rw [domVertCoord_domEncodeSet]; by_cases hi : i ∈ S <;> simp [hi, div_self hη_ne]
  rw [mem_domSetA_iff, show (∑ i : V, domVertCoord (domEncodeSet G η S) i / η) = (S.card : ℝ) from
    sum_ite_eta_div hη_ne S, Nat.cast_le, G.isDominatingSet_iff]
  constructor
  · rintro ⟨_, hA2, hcard⟩
    refine ⟨fun i hiS ↦ ?_, hcard⟩
    have hineq := (hA2 i).2
    rw [hdiv i, ← inEdges_def G i] at hineq
    simp only [Finset.mem_coe.not.mp hiS, ↓reduceIte, zero_add] at hineq
    obtain ⟨e, he_in, he_pos⟩ : ∃ e ∈ inEdges G i, 0 < domEdgeCoord (domEncodeSet G η S) e := by
      by_contra! hall; linarith [Finset.sum_nonpos hall]
    rw [domEdgeCoord_domEncodeSet] at he_pos
    have hjS : e.1.1 ∈ S := by by_contra hj; simp [hj] at he_pos
    exact ⟨e.1.1, Finset.mem_coe.mpr hjS, (((mem_inEdges_iff G).mp he_in) ▸ e.2).symm⟩
  · rintro ⟨hdom, hcard⟩
    refine ⟨fun e ↦ by rw [domEdgeCoord_domEncodeSet]; by_cases h : e.1.1 ∈ S <;> simp [h],
      fun i ↦ ⟨by rw [domVertCoord_domEncodeSet]; by_cases hi : i ∈ S <;> simp [hi], ?_⟩, hcard⟩
    rw [hdiv i, ← inEdges_def G i]
    have hnonneg : ∀ e ∈ inEdges G i, 0 ≤ domEdgeCoord (domEncodeSet G η S) e := fun e _ ↦ by
      rw [domEdgeCoord_domEncodeSet]; by_cases he : e.1.1 ∈ S <;> simp [he]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; linarith [Finset.sum_nonneg hnonneg]
    · obtain ⟨j, hjS, hadj⟩ := hdom i (Finset.mem_coe.not.mpr hi)
      let e₀ : DomDirectedEdge G := ⟨(j, i), hadj.symm⟩
      have he₀_val : domEdgeCoord (domEncodeSet G η S) e₀ = 1 :=
        by simp [e₀, Finset.mem_coe.mp hjS]
      simp only [hi, ↓reduceIte, zero_add]
      exact he₀_val.symm.trans_le (Finset.single_le_sum hnonneg ((mem_inEdges_iff G).mpr rfl))

/-- For $\eta \ne 0$ and $z \in \mathrm{domSetA}\;G\;\eta\;k$, `(domDecodeSet η z).card ≤ k`. -/
theorem card_domDecodeSet_le_of_mem_domSetA {η : ℝ} (hη : η ≠ 0) {k : ℕ}
    {z : DomStateSpace G} (hz : z ∈ domSetA G η k) : (domDecodeSet η z).card ≤ k := by
  obtain ⟨_, hA2, hA3⟩ := (mem_domSetA_iff G).mp hz
  have hy : ∀ i : V, domVertCoord z i = if i ∈ domDecodeSet η z then η else 0 := fun i ↦ by
    rcases (hA2 i).1 with h0 | hηi
    · simp [h0, show i ∉ domDecodeSet η z by rw [mem_domDecodeSet_iff, h0]; exact hη.symm]
    · simp [hηi, mem_domDecodeSet_iff.mpr hηi]
  simp_rw [hy] at hA3; rw [sum_ite_eta_div hη] at hA3; exact_mod_cast hA3

/-- Every feasible $z \in A \cap B$ ($\eta \ne 0$) equals `domEncodeSet G η (domDecodeSet η z)`. -/
theorem domEncodeSet_domDecodeSet_eq_self {η : ℝ} (hη : η ≠ 0) {k : ℕ}
    {z : DomStateSpace G} (hz : z ∈ domSetA G η k ∩ domSetB G η) :
    domEncodeSet G η (domDecodeSet η z) = z := by
  obtain ⟨hzA, hzB⟩ := hz
  obtain ⟨_, hA2, _⟩ := (mem_domSetA_iff G).mp hzA
  refine domStateSpace_ext (fun e ↦ ?_) (fun i ↦ ?_)
  · rw [domEdgeCoord_domEncodeSet, (mem_domSetB_iff G η).mp hzB e]
    rcases (hA2 e.1.1).1 with h0 | hηj
    · simp [h0, show e.1.1 ∉ domDecodeSet η z by rw [mem_domDecodeSet_iff, h0]; exact hη.symm]
    · simp [hηj, mem_domDecodeSet_iff.mpr hηj, div_self hη]
  · rw [domVertCoord_domEncodeSet]
    rcases (hA2 i).1 with h0 | hηi
    · simp [h0, show i ∉ domDecodeSet η z by rw [mem_domDecodeSet_iff, h0]; exact hη.symm]
    · simp [hηi, mem_domDecodeSet_iff.mpr hηi]

/-- Explicit equivalence between dominating subsets $S \subseteq V$ with $|S| \le k$ and feasible
points in `domSetA G η k ∩ domSetB G η` for $0 < \eta$. -/
def domFeasibleEquiv {η : ℝ} (hη : 0 < η) (k : ℕ) :
    {S : Finset V // G.IsDominatingSet (S : Set V) ∧ S.card ≤ k} ≃
      ↑(domSetA G η k ∩ domSetB G η) where
  toFun S := ⟨domEncodeSet G η S.1, (domEncodeSet_mem_domSetA_iff G hη k S.1).mpr S.2,
    domEncodeSet_mem_domSetB G hη.ne' S.1⟩
  invFun z := ⟨domDecodeSet η z.1, (domEncodeSet_mem_domSetA_iff G hη k _).mp
    ((domEncodeSet_domDecodeSet_eq_self G hη.ne' z.2).symm ▸ z.2.1)⟩
  left_inv S := Subtype.ext (domDecodeSet_domEncodeSet G hη.ne' S.1)
  right_inv z := Subtype.ext (domEncodeSet_domDecodeSet_eq_self G hη.ne' z.2)

@[simp, grind =] theorem domFeasibleEquiv_apply_coe {η : ℝ} (hη : 0 < η) (k : ℕ)
    (S : {S : Finset V // G.IsDominatingSet (S : Set V) ∧ S.card ≤ k}) :
    ((domFeasibleEquiv G hη k S : ↑(domSetA G η k ∩ domSetB G η)) : DomStateSpace G) =
      domEncodeSet G η S.1 := by rfl

@[simp, grind =] theorem domFeasibleEquiv_symm_apply_coe {η : ℝ} (hη : 0 < η) (k : ℕ)
    (z : ↑(domSetA G η k ∩ domSetB G η)) :
    ((domFeasibleEquiv G hη k).symm z).1 = domDecodeSet η z.1 := by rfl

/-- Exact feasibility characterization: for $0 < \eta$, `domSetA G η k ∩ domSetB G η` is nonempty
if and only if `G.dominationNumber ≤ k`. -/
theorem nonempty_domSetA_inter_domSetB_iff {η : ℝ} (hη : 0 < η) (k : ℕ) :
    (domSetA G η k ∩ domSetB G η).Nonempty ↔ G.dominationNumber ≤ k := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hle ↦ ?_⟩
  · let S := (domFeasibleEquiv G hη k).symm ⟨z, hz⟩
    exact (G.dominationNumber_le_of_isDominatingSet S.2.1).trans S.2.2
  · obtain ⟨S, hdom, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    exact ⟨_, (domFeasibleEquiv G hη k ⟨S, hdom, hcard.trans_le hle⟩).2⟩

/-- Infeasibility characterization: for $0 < \eta$, `domSetA G η k ∩ domSetB G η = ∅` iff
$k < G.\mathrm{dominationNumber}$. -/
theorem domSetA_inter_domSetB_eq_empty_iff {η : ℝ} (hη : 0 < η) (k : ℕ) :
    domSetA G η k ∩ domSetB G η = ∅ ↔ k < G.dominationNumber := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_domSetA_inter_domSetB_iff G hη k, not_le]

end FiniteFeasibleEquiv

end FeasibleEquiv

/-! ### Exact Weighted-Average Orthogonal Projection $P_B$ onto `domSetB` -/

section ProjB

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Per-vertex weighted average
$\bar{a}_j(z) = (\eta y_j + \sum_{j \to i} x_{j \to i}) / (\eta^2 + \deg(j))$ for $P_B$. -/
def domAvgB (η : ℝ) (z : DomStateSpace G) (j : V) : ℝ :=
  (η * domVertCoord z j +
    ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.1 = j), domEdgeCoord z e) /
    (η ^ 2 + (G.degree j : ℝ))
theorem domAvgB_def (η : ℝ) (z : DomStateSpace G) :
    domAvgB G η z = fun j ↦ (η * domVertCoord z j +
      ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.1 = j), domEdgeCoord z e) /
      (η ^ 2 + (G.degree j : ℝ)) := by rfl
@[grind =] theorem domAvgB_apply (η : ℝ) (z : DomStateSpace G) (j : V) :
    domAvgB G η z j = (η * domVertCoord z j +
      ∑ e ∈ Finset.univ.filter (fun e : DomDirectedEdge G ↦ e.1.1 = j), domEdgeCoord z e) /
      (η ^ 2 + (G.degree j : ℝ)) := by rfl

/-- Weighted-average orthogonal projection $P_B$ onto `domSetB G η`. -/
def domProjB (η : ℝ) (z : DomStateSpace G) : DomStateSpace G :=
  domMkState (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦ domAvgB G η z e.1.1))
    (WithLp.toLp 2 (fun j : V ↦ η * domAvgB G η z j))
theorem domProjB_def (η : ℝ) (z : DomStateSpace G) :
    domProjB G η z = domMkState (WithLp.toLp 2 (fun e : DomDirectedEdge G ↦ domAvgB G η z e.1.1))
      (WithLp.toLp 2 (fun j : V ↦ η * domAvgB G η z j)) := by rfl
@[simp, grind =] theorem domEdgeCoord_domProjB (η : ℝ) (z : DomStateSpace G)
    (e : DomDirectedEdge G) : domEdgeCoord (domProjB G η z) e = domAvgB G η z e.1.1 := by rfl
@[simp, grind =] theorem domVertCoord_domProjB (η : ℝ) (z : DomStateSpace G) (j : V) :
    domVertCoord (domProjB G η z) j = η * domAvgB G η z j := by rfl

/-- For $\eta \ne 0$, `domProjB G η z` lies in `domSetB G η` on any graph $G$. -/
theorem domProjB_mem_domSetB {η : ℝ} (hη : η ≠ 0) (z : DomStateSpace G) :
    domProjB G η z ∈ domSetB G η := fun e ↦ by
  rw [domEdgeCoord_domProjB, domVertCoord_domProjB, mul_div_cancel_left₀ _ hη]

/-- Orthogonal residual property: for $0 < \eta$ and any graph $G$ (even with isolated vertices),
`z - domProjB G η z ∈ (domSubspaceB G η)ᗮ`. -/
theorem sub_domProjB_mem_orthogonal {η : ℝ} (hη : 0 < η) (z : DomStateSpace G) :
    z - domProjB G η z ∈ (domSubspaceB G η)ᗮ := by
  have hη_ne : η ≠ 0 := hη.ne'
  refine (Submodule.mem_orthogonal' (domSubspaceB G η) (z - domProjB G η z)).2 fun w hw ↦ ?_
  have hwB : ∀ e : DomDirectedEdge G, domEdgeCoord w e = domVertCoord w e.1.1 / η := hw
  rw [inner_domStateSpace]
  simp only [domEdgeCoord_sub, domVertCoord_sub, PiLp.sub_apply, domEdgeCoord_domProjB,
    domVertCoord_domProjB]
  rw [sum_domDirectedEdge_eq_sum_outEdges G, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hden : 0 < η ^ 2 + (G.degree j : ℝ) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hη) (Nat.cast_nonneg _)
  have hout_eq :
      (∑ e ∈ outEdges G j, (domEdgeCoord z e - domAvgB G η z e.1.1) * domEdgeCoord w e) =
        ((∑ e ∈ outEdges G j, domEdgeCoord z e) - (G.degree j : ℝ) * domAvgB G η z j) *
          (domVertCoord w j / η) := by
    calc (∑ e ∈ outEdges G j, (domEdgeCoord z e - domAvgB G η z e.1.1) * domEdgeCoord w e)
        = ∑ e ∈ outEdges G j, (domEdgeCoord z e - domAvgB G η z j) * (domVertCoord w j / η) :=
          Finset.sum_congr rfl fun e he ↦ by rw [hwB e, (mem_outEdges_iff G).mp he]
      _ = ((∑ e ∈ outEdges G j, domEdgeCoord z e) - (G.degree j : ℝ) * domAvgB G η z j) *
            (domVertCoord w j / η) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, card_outEdges,
            nsmul_eq_mul]
  have hvert_eq : (domVertCoord z j - η * domAvgB G η z j) * domVertCoord w j =
      (η * domVertCoord z j - η ^ 2 * domAvgB G η z j) * (domVertCoord w j / η) := by
    field_simp [hη_ne]
  have havg_mul : (η ^ 2 + (G.degree j : ℝ)) * domAvgB G η z j =
      η * domVertCoord z j + ∑ e ∈ outEdges G j, domEdgeCoord z e := by
    rw [domAvgB_apply, ← outEdges_def G j, mul_div_cancel₀ _ hden.ne']
  rw [hout_eq, hvert_eq, ← add_mul]
  have hcoeff : ((∑ e ∈ outEdges G j, domEdgeCoord z e) - (G.degree j : ℝ) * domAvgB G η z j) +
      (η * domVertCoord z j - η ^ 2 * domAvgB G η z j) = 0 := by linarith [havg_mul]
  rw [hcoeff, zero_mul]

private lemma domProjB_affine_spec {η : ℝ} (hη : 0 < η) (z : DomStateSpace G) :
    domProjB G η z ∈ (((domSubspaceB G η).toAffineSubspace : AffineSubspace ℝ _) : Set _) ∧
      z - domProjB G η z ∈ (domSubspaceB G η).toAffineSubspace.directionᗮ := by
  rw [Submodule.coe_toAffineSubspace, Submodule.toAffineSubspace_direction]
  exact ⟨domProjB_mem_domSetB G hη.ne' z, sub_domProjB_mem_orthogonal G hη z⟩

/-- For any graph $G$ (including isolated vertices) and $0 < \eta$, `domProjB G η` is a metric
projection selector onto `domSetB G η`. -/
theorem isMetricProj_domProjB {η : ℝ} (hη : 0 < η) :
    VariationalAnalysis.IsMetricProj (domSetB G η) (domProjB G η) := by
  rw [← coe_domSubspaceB, ← Submodule.coe_toAffineSubspace]
  exact VariationalAnalysis.isMetricProj_affineSubspace_of_orthogonal (domProjB_affine_spec G hη)

/-- For any graph $G$ and $0 < \eta$, `domProjB G η z` is the unique nearest point in
`domSetB G η` to $z$. -/
theorem nearestPts_domSetB_eq_singleton {η : ℝ} (hη : 0 < η) (z : DomStateSpace G) :
    VariationalAnalysis.nearestPts (domSetB G η) z = {domProjB G η z} := by
  rw [← coe_domSubspaceB, ← Submodule.coe_toAffineSubspace]
  exact VariationalAnalysis.nearestPts_affineSubspace_eq_singleton (domProjB_affine_spec G hη) z

end ProjB

end Papers.arxiv_2106_05206

end
