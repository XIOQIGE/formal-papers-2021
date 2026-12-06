module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.AsynchronousConvergence

/-!
# Graph Optimization Problem and Two Block-Separable Reformulations

This module formalizes Sections 4.1–4.2 of `arXiv:2103.13560v1`: the graph-regularized convex
optimization problem (`eq: P_graph`), its $\omega = 0$ vertex decoupling and spatial
neighbor interpolation problem, Problem Reformulation 1 (`eq: Convex P_graph`) and the
failure of strong convexity on its edge copy-pair blocks, and Problem Reformulation 2
(`eq: Strongly Convex P_graph`) together with block strong convexity, Slater's constraint
qualification, and end-to-end $O(1/K)$ asynchronous PCPM convergence, under standard Lean axioms.

## Main declarations

- **Graph optimization problem (`eq: P_graph`), consensus limit, and interpolation**:
  - `Papers.arxiv_2103_13560.traditionalRegObj`,
    `Papers.arxiv_2103_13560.graphObj`,
    `Papers.arxiv_2103_13560.graphObj_const_eq`,
    `Papers.arxiv_2103_13560.IsGraphOptimal`,
    `Papers.arxiv_2103_13560.isGraphOptimal_zero_iff`,
    `Papers.arxiv_2103_13560.tendsto_edgePenalty_zero_of_isGraphOptimal_atTop`,
    `Papers.arxiv_2103_13560.graphInterpObj`,
    `Papers.arxiv_2103_13560.existsUnique_isMinOn_graphInterpObj`.
- **Problem Reformulation 1 (`eq: Convex P_graph`)**:
  - `Papers.arxiv_2103_13560.graphRef1Dim`,
    `Papers.arxiv_2103_13560.graphRef1X`,
    `Papers.arxiv_2103_13560.graphRef1F`,
    `Papers.arxiv_2103_13560.graphRef1A`,
    `Papers.arxiv_2103_13560.graphRef1_feasible_iff`,
    `Papers.arxiv_2103_13560.graphRef1_isLinearPrimalOptimal_iff`,
    `Papers.arxiv_2103_13560.graphRef1_edgeObj_not_strongConvexOn`.
- **Problem Reformulation 2 (`eq: Strongly Convex P_graph`)**:
  - `Papers.arxiv_2103_13560.graphRef2Dim`,
    `Papers.arxiv_2103_13560.graphRef2X`,
    `Papers.arxiv_2103_13560.graphRef2F`,
    `Papers.arxiv_2103_13560.graphRef2A`,
    `Papers.arxiv_2103_13560.graphRef2_feasible_iff`,
    `Papers.arxiv_2103_13560.graphRef2_isLinearPrimalOptimal_iff`,
    `Papers.arxiv_2103_13560.graphRef2_hasStrongConvexObjectives`,
    `Papers.arxiv_2103_13560.graphRef2_hasLinearSlaterCQ`,
    `Papers.arxiv_2103_13560.graphRef2_asyncPCPM_sublinear_convergence`.

## Source correspondence

- Traditional regressor (Equation (30)), graph optimization problem `eq: P_graph`
  (Equation (31)), $\omega = 0$ local decoupling, $\omega \to +\infty$ consensus penalty vanishing,
  and new-node spatial interpolation (Equation (32), `main.tex` Section 4.1):
  `traditionalRegObj`, `graphObj`, `graphObj_const_eq`, `IsGraphOptimal`, `isGraphOptimal_zero_iff`,
  `tendsto_edgePenalty_zero_of_isGraphOptimal_atTop`, `graphInterpObj`,
  `existsUnique_isMinOn_graphInterpObj`.
- Problem Reformulation 1 `eq: Convex P_graph` (Equation (33)) and lack of edge strong
  convexity: `graphRef1_isLinearPrimalOptimal_iff`, `graphRef1_edgeObj_not_strongConvexOn`.
- Problem Reformulation 2 `eq: Strongly Convex P_graph` (Equation (34)) and strong
  convexity: `graphRef2_isLinearPrimalOptimal_iff`, `graphRef2_hasStrongConvexObjectives`,
  `graphRef2_hasLinearSlaterCQ`, `graphRef2_asyncPCPM_sublinear_convergence`.
-/

public noncomputable section

namespace Papers.arxiv_2103_13560

open Set Filter
open scoped RealInnerProductSpace

section GraphOptimizationProblem

/-! ### 1. Graph Optimization Problem (`eq: P_graph`) -/

/-- Objective value of the graph-regularized convex optimization problem (`eq: P_graph`,
`main.tex:578-583`):
$\sum_{i \in \mathcal{V}} h_i(\mathbf{x}_i) +
\omega \sum_{e \in \mathcal{E}} w_e \|\mathbf{x}_{j_e} - \mathbf{x}_{k_e}\|_2^2$,
where $h_i$ denotes the local vertex objective. -/
@[nolint defsWithUnderscore]
def graphObj {V p d : ℕ} (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (x : Fin V → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ i : Fin V, h i (x i)) + ω * ∑ e : Fin p, w e * ‖x (edges e).1 - x (edges e).2‖ ^ 2

@[simp, grind =]
theorem graphObj_def {V p d : ℕ} (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (x : Fin V → EuclideanSpace ℝ (Fin d)) :
    graphObj h ω w edges x =
      (∑ i : Fin V, h i (x i)) + ω * ∑ e : Fin p, w e * ‖x (edges e).1 - x (edges e).2‖ ^ 2 := by
  unfold graphObj; rfl

/-- Feasibility and global optimality for `graphObj` (`eq: P_graph`, `main.tex:578-583`)
over $\prod_{i} \mathcal{X}_i$. -/
@[nolint defsWithUnderscore]
def IsGraphOptimal {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d)))
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (xStar : Fin V → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i : Fin V, xStar i ∈ X i) ∧
    ∀ x : Fin V → EuclideanSpace ℝ (Fin d), (∀ i : Fin V, x i ∈ X i) →
      graphObj h ω w edges xStar ≤ graphObj h ω w edges x

theorem isGraphOptimal_def {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d)))
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (xStar : Fin V → EuclideanSpace ℝ (Fin d)) :
    IsGraphOptimal X h ω w edges xStar ↔
      (∀ i : Fin V, xStar i ∈ X i) ∧
        ∀ x : Fin V → EuclideanSpace ℝ (Fin d), (∀ i : Fin V, x i ∈ X i) →
          graphObj h ω w edges xStar ≤ graphObj h ω w edges x := by
  unfold IsGraphOptimal; rfl

/-- **Local vertex decoupling at $\omega = 0$**:
when $\omega = 0$, `graphObj` decouples completely across vertices, so $\mathbf{x}^*$ is globally
optimal if and only if each $\mathbf{x}_i^*$ minimizes $h_i$ locally over $\mathcal{X}_i$. -/
theorem isGraphOptimal_zero_iff {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d)))
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (xStar : Fin V → EuclideanSpace ℝ (Fin d)) :
    IsGraphOptimal X h 0 w edges xStar ↔
      ∀ i : Fin V, xStar i ∈ X i ∧ IsMinOn (h i) (X i) (xStar i) := by
  classical
  rw [isGraphOptimal_def]
  constructor
  · rintro ⟨hxStar, hmin⟩ i
    refine ⟨hxStar i, fun yi hyi ↦ ?_⟩
    let y : Fin V → EuclideanSpace ℝ (Fin d) := Function.update xStar i yi
    have hy : ∀ v : Fin V, y v ∈ X v := fun v ↦ by
      by_cases hv : v = i
      · subst hv; simpa [y] using hyi
      · simpa [y, hv] using hxStar v
    have hle := hmin y hy
    simp only [graphObj_def, zero_mul, add_zero] at hle
    have hsplit_star :
        (∑ v : Fin V, h v (xStar v)) =
          h i (xStar i) + ∑ v ∈ Finset.univ.erase i, h v (xStar v) :=
      (Finset.add_sum_erase Finset.univ (fun v ↦ h v (xStar v)) (Finset.mem_univ i)).symm
    have hsplit_y :
        (∑ v : Fin V, h v (y v)) =
          h i yi + ∑ v ∈ Finset.univ.erase i, h v (xStar v) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v ↦ h v (y v)) (Finset.mem_univ i)]
      congr 1
      · simp [y]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp [y, Finset.ne_of_mem_erase hv]
    change h i (xStar i) ≤ h i yi
    linarith
  · intro hloc
    refine ⟨fun i ↦ (hloc i).1, fun x hx ↦ ?_⟩
    simp only [graphObj_def, zero_mul, add_zero]
    exact Finset.sum_le_sum fun i _ ↦ (hloc i).2 (hx i)

/-- Pooled regressor objective without spatial clustering:
$\sum_{i=1}^V h_i(\mathbf{x})$ evaluated at a shared parameter vector $\mathbf{x} \in \mathbb{R}^d$.
-/
@[nolint defsWithUnderscore]
def traditionalRegObj {V d : ℕ} (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin V, h i x

@[simp, grind =]
theorem traditionalRegObj_def {V d : ℕ} (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    traditionalRegObj h x = ∑ i : Fin V, h i x := by
  unfold traditionalRegObj; rfl

/-- On consensus profiles $\mathbf{x}_1 = \dots = \mathbf{x}_V = \mathbf{x}$, the edge penalty in
`graphObj` vanishes identically and `graphObj` reduces to `traditionalRegObj`. -/
theorem graphObj_const_eq {V p d : ℕ} (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (x : EuclideanSpace ℝ (Fin d)) :
    graphObj h ω w edges (fun _ ↦ x) = traditionalRegObj h x := by
  simp [graphObj_def, traditionalRegObj_def]

/-- **Consensus reduction as $\omega \to +\infty$**:
when vertex objectives $h_i$ are bounded below on $\mathcal{X}_i$, edge weights $w_e \ge 0$, and
there exists a common feasible parameter $\mathbf{c} \in \bigcap_i \mathcal{X}_i$, any sequence of
graph-optimal solutions $\mathbf{x}^{(k)}$ for trade-off weights $\omega_k \to +\infty$ has
vanishing weighted edge discrepancy
$\sum_{e \in \mathcal{E}} w_e \|\mathbf{x}^{(k)}_{j_e} - \mathbf{x}^{(k)}_{k_e}\|_2^2 \to 0$. -/
theorem tendsto_edgePenalty_zero_of_isGraphOptimal_atTop {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))}
    {h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : Fin p → ℝ} (hw : ∀ e : Fin p, 0 ≤ w e)
    (edges : Fin p → Fin V × Fin V)
    {B : Fin V → ℝ} (hB : ∀ i : Fin V, ∀ xi ∈ X i, B i ≤ h i xi)
    {c : EuclideanSpace ℝ (Fin d)} (hc : ∀ i : Fin V, c ∈ X i)
    {ωSeq : ℕ → ℝ} (hω : Tendsto ωSeq atTop atTop)
    {xSeq : ℕ → Fin V → EuclideanSpace ℝ (Fin d)}
    (hopt : ∀ k : ℕ, IsGraphOptimal X h (ωSeq k) w edges (xSeq k)) :
    Tendsto (fun k ↦ ∑ e : Fin p, w e * ‖xSeq k (edges e).1 - xSeq k (edges e).2‖ ^ 2)
      atTop (nhds 0) := by
  let C : ℝ := traditionalRegObj h c - ∑ i : Fin V, B i
  have hpen_nn : ∀ k : ℕ,
      0 ≤ ∑ e : Fin p, w e * ‖xSeq k (edges e).1 - xSeq k (edges e).2‖ ^ 2 :=
    fun k ↦ Finset.sum_nonneg fun e _ ↦ mul_nonneg (hw e) (sq_nonneg _)
  have hω_pos : ∀ᶠ k in atTop, 0 < ωSeq k := hω.eventually_gt_atTop 0
  have hpen_le : ∀ᶠ k in atTop,
      (∑ e : Fin p, w e * ‖xSeq k (edges e).1 - xSeq k (edges e).2‖ ^ 2) ≤ C / ωSeq k := by
    filter_upwards [hω_pos] with k hk_pos
    obtain ⟨hxk, hmink⟩ := (isGraphOptimal_def X h (ωSeq k) w edges (xSeq k)).mp (hopt k)
    have hle_c : graphObj h (ωSeq k) w edges (xSeq k) ≤ traditionalRegObj h c := by
      simpa only [graphObj_const_eq] using hmink (fun _ ↦ c) fun i ↦ hc i
    have hlow : ∑ i : Fin V, B i ≤ ∑ i : Fin V, h i (xSeq k i) :=
      Finset.sum_le_sum fun i _ ↦ hB i (xSeq k i) (hxk i)
    rw [graphObj_def] at hle_c
    rw [le_div_iff₀ hk_pos]
    dsimp only [C]
    linarith [mul_comm (ωSeq k) (∑ e : Fin p, w e * ‖xSeq k (edges e).1 - xSeq k (edges e).2‖ ^ 2)]
  have hzero : Tendsto (fun k ↦ C / ωSeq k) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Filter.Eventually.of_forall hpen_nn) hpen_le

/-- **New-node spatial interpolation objective**:
for a new node with neighbor set $\mathcal{N} \subseteq \mathcal{V}$ and weights $w_j$, evaluates
$\sum_{j \in \mathcal{N}} w_j \|\mathbf{x}_{i'} - \mathbf{x}_j^*\|_2^2$. -/
@[nolint defsWithUnderscore]
def graphInterpObj {V d : ℕ} (nbrs : Finset (Fin V)) (w : Fin V → ℝ)
    (xStar : Fin V → EuclideanSpace ℝ (Fin d)) (xi : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j ∈ nbrs, w j * ‖xi - xStar j‖ ^ 2

@[simp, grind =]
theorem graphInterpObj_def {V d : ℕ} (nbrs : Finset (Fin V)) (w : Fin V → ℝ)
    (xStar : Fin V → EuclideanSpace ℝ (Fin d)) (xi : EuclideanSpace ℝ (Fin d)) :
    graphInterpObj nbrs w xStar xi = ∑ j ∈ nbrs, w j * ‖xi - xStar j‖ ^ 2 := by
  unfold graphInterpObj; rfl

/-- Strong convexity and unique solvability of `graphInterpObj` over any nonempty closed convex
constraint set $\mathcal{X}_{i'}$ whenever the neighbor set is nonempty and has positive weights. -/
theorem existsUnique_isMinOn_graphInterpObj {V d : ℕ}
    {X_new : Set (EuclideanSpace ℝ (Fin d))} {nbrs : Finset (Fin V)}
    {w : Fin V → ℝ} (xStar : Fin V → EuclideanSpace ℝ (Fin d))
    (hX_ne : X_new.Nonempty) (hX_closed : IsClosed X_new) (hX_conv : Convex ℝ X_new)
    (hnbrs : nbrs.Nonempty) (hw : ∀ j ∈ nbrs, 0 < w j) :
    ∃! xiHat : EuclideanSpace ℝ (Fin d),
      xiHat ∈ X_new ∧ IsMinOn (graphInterpObj nbrs w xStar) X_new xiHat := by
  let W : ℝ := ∑ j ∈ nbrs, w j
  have hW_pos : 0 < W := Finset.sum_pos hw hnbrs
  have hsc : StrongConvexOn X_new (2 * W) (graphInterpObj nbrs w xStar) := by
    refine ⟨hX_conv, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [graphInterpObj_def, smul_eq_mul]
    have hterm : ∀ j ∈ nbrs,
        w j * ‖(a • x + b • y) - xStar j‖ ^ 2 =
          a * (w j * ‖x - xStar j‖ ^ 2) + b * (w j * ‖y - xStar j‖ ^ 2) -
            a * b * (w j * ‖x - y‖ ^ 2) := by
      intro j _
      let u := x - xStar j
      let v := y - xStar j
      have huv : (a • x + b • y) - xStar j = a • u + b • v := by
        calc (a • x + b • y) - xStar j
            = a • x + b • y - (a + b) • xStar j := by rw [hab, one_smul]
          _ = a • (x - xStar j) + b • (y - xStar j) := by module
      have hdiff : u - v = x - y := sub_sub_sub_cancel_right x y (xStar j)
      have hid : ‖a • u + b • v‖ ^ 2 = a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - a * b * ‖u - v‖ ^ 2 := by
        have hs := norm_sub_sq_real u v
        have h1 : ‖a • u + b • v‖ ^ 2 =
            a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
            Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
          ring
        have hmul : (a + b) * (a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2) -
            a * b * (‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2) =
            a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * inner ℝ u v + b ^ 2 * ‖v‖ ^ 2 := by ring
        rw [← hs, hab, one_mul] at hmul
        linarith
      rw [huv, hid, hdiff]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum_w : (∑ j ∈ nbrs, w j * ‖x - y‖ ^ 2) = W * ‖x - y‖ ^ 2 := by
      rw [← Finset.sum_mul]
    rw [hsum_w]
    linarith [show a * b * (W * ‖x - y‖ ^ 2) = a * b * ((2 * W) / 2 * ‖x - y‖ ^ 2) by ring]
  have hcont : ContinuousOn (graphInterpObj nbrs w xStar) X_new := by
    unfold graphInterpObj
    exact Continuous.continuousOn (by fun_prop)
  exact existsUnique_isMinOn_of_strongConvexOn hX_ne hX_closed (by positivity) hsc hcont

end GraphOptimizationProblem

section Reformulation1

/-! ### 2. Problem Reformulation 1 (`eq: Convex P_graph`) -/

/-- Block dimensions for the edge copy-pair graph reformulation: `V` vertex blocks of dimension
`d`, followed by `p` edge copy-pair blocks `(z_{jk}, z_{kj})` of dimension `d + d`. -/
@[nolint defsWithUnderscore]
def graphRef1Dim (d V p : ℕ) : Fin (V + p) → ℕ := fun i ↦ if i.1 < V then d else d + d

@[simp]
theorem graphRef1Dim_castAdd (d V p : ℕ) (v : Fin V) :
    graphRef1Dim d V p (Fin.castAdd p v) = d := by
  dsimp only [graphRef1Dim]; simp [v.isLt]

@[simp]
theorem graphRef1Dim_natAdd (d V p : ℕ) (e : Fin p) :
    graphRef1Dim d V p (Fin.natAdd V e) = d + d := by
  dsimp only [graphRef1Dim]
  have h : ¬ (V + e.1 < V) := by omega
  simp [h]

/-- Extract vertex block `v : Fin V` from a `BlockVec (graphRef1Dim d V p)`. -/
@[nolint defsWithUnderscore]
def graphRef1V {d V p : ℕ} (x : BlockVec (graphRef1Dim d V p)) (v : Fin V) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦
    (x (Fin.castAdd p v)).ofLp (Fin.cast (graphRef1Dim_castAdd d V p v).symm r))

/-- Extract the first copy `z_{j_e k_e}` from edge block `e : Fin p`. -/
@[nolint defsWithUnderscore]
def graphRef1Z0 {d V p : ℕ} (x : BlockVec (graphRef1Dim d V p)) (e : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦
    (x (Fin.natAdd V e)).ofLp
      (Fin.cast (graphRef1Dim_natAdd d V p e).symm (Fin.castAdd d r)))

/-- Extract the second copy `z_{k_e j_e}` from edge block `e : Fin p`. -/
@[nolint defsWithUnderscore]
def graphRef1Z1 {d V p : ℕ} (x : BlockVec (graphRef1Dim d V p)) (e : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦
    (x (Fin.natAdd V e)).ofLp
      (Fin.cast (graphRef1Dim_natAdd d V p e).symm (Fin.natAdd d r)))

/-- Pack vertex blocks `x` and edge copy pairs `(z0, z1)` into `BlockVec (graphRef1Dim d V p)`. -/
@[nolint defsWithUnderscore]
def graphRef1Pack {d V p : ℕ}
    (x : Fin V → EuclideanSpace ℝ (Fin d))
    (z0 z1 : Fin p → EuclideanSpace ℝ (Fin d)) : BlockVec (graphRef1Dim d V p) :=
  fun i ↦
    if h : i.1 < V then
      WithLp.toLp 2 (fun r ↦ (x ⟨i.1, h⟩).ofLp (Fin.cast (by simp [graphRef1Dim, h]) r))
    else
      WithLp.toLp 2 (fun r ↦
        let r' : Fin (d + d) := Fin.cast (by simp [graphRef1Dim, h]) r
        if hr : r'.1 < d then (z0 ⟨i.1 - V, by omega⟩).ofLp ⟨r'.1, hr⟩
        else (z1 ⟨i.1 - V, by omega⟩).ofLp ⟨r'.1 - d, by omega⟩)

@[simp]
theorem graphRef1V_pack {d V p : ℕ}
    (x : Fin V → EuclideanSpace ℝ (Fin d)) (z0 z1 : Fin p → EuclideanSpace ℝ (Fin d)) (v : Fin V) :
    graphRef1V (graphRef1Pack x z0 z1) v = x v := by
  ext r
  simp [graphRef1V, graphRef1Pack, v.isLt]

@[simp]
theorem graphRef1Z0_pack {d V p : ℕ}
    (x : Fin V → EuclideanSpace ℝ (Fin d)) (z0 z1 : Fin p → EuclideanSpace ℝ (Fin d)) (e : Fin p) :
    graphRef1Z0 (graphRef1Pack x z0 z1) e = z0 e := by
  ext r
  have h : ¬ (V + e.1 < V) := by omega
  simp [graphRef1Z0, graphRef1Pack, h]

@[simp]
theorem graphRef1Z1_pack {d V p : ℕ}
    (x : Fin V → EuclideanSpace ℝ (Fin d)) (z0 z1 : Fin p → EuclideanSpace ℝ (Fin d)) (e : Fin p) :
    graphRef1Z1 (graphRef1Pack x z0 z1) e = z1 e := by
  ext r
  have h1 : ¬ (V + e.1 < V) := by omega
  simp [graphRef1Z1, graphRef1Pack, h1]

/-- Block constraint sets for the edge copy-pair graph reformulation (`\mathcal{X}_i` on vertices,
`Set.univ` on edge pairs). -/
@[nolint defsWithUnderscore]
def graphRef1X {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d))) :
    ∀ i : Fin (V + p), Set (EuclideanSpace ℝ (Fin (graphRef1Dim d V p i))) :=
  fun i ↦
    if h : i.1 < V then
      {w | WithLp.toLp 2 (fun r ↦ w.ofLp (Fin.cast (by simp [graphRef1Dim, h]) r)) ∈ X ⟨i.1, h⟩}
    else Set.univ

theorem mem_graphRef1X_iff {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))} {x : BlockVec (graphRef1Dim d V p)} :
    (∀ i : Fin (V + p), x i ∈ graphRef1X X i) ↔ ∀ v : Fin V, graphRef1V x v ∈ X v := by
  constructor
  · intro hx v
    have hv := hx (Fin.castAdd p v)
    simpa [graphRef1X, graphRef1V, v.isLt] using hv
  · intro hx i
    by_cases h : i.1 < V
    · have hv := hx ⟨i.1, h⟩
      simpa [graphRef1X, graphRef1V, h] using hv
    · simp [graphRef1X, h]

/-- Block objectives for the edge copy-pair graph reformulation: `h_i` on vertex `i`, and
`ω * w_e * ‖z_{e,0} - z_{e,1}‖^2` on edge `e`. -/
@[nolint defsWithUnderscore]
def graphRef1F {V p d : ℕ}
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ) (w : Fin p → ℝ) :
    ∀ i : Fin (V + p), EuclideanSpace ℝ (Fin (graphRef1Dim d V p i)) → ℝ :=
  fun i z ↦
    if hi : i.1 < V then
      h ⟨i.1, hi⟩ (WithLp.toLp 2 (fun r ↦ z.ofLp (Fin.cast (by simp [graphRef1Dim, hi]) r)))
    else
      let e : Fin p := ⟨i.1 - V, by omega⟩
      let z0 : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun r ↦ z.ofLp (Fin.cast (by simp [graphRef1Dim, hi]) (Fin.castAdd d r)))
      let z1 : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 (fun r ↦ z.ofLp (Fin.cast (by simp [graphRef1Dim, hi]) (Fin.natAdd d r)))
      ω * w e * ‖z0 - z1‖ ^ 2

theorem graphRef1F_sum {V p d : ℕ}
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ) (w : Fin p → ℝ)
    (x : BlockVec (graphRef1Dim d V p)) :
    (∑ i : Fin (V + p), graphRef1F h ω w i (x i)) =
      (∑ v : Fin V, h v (graphRef1V x v)) +
        ω * ∑ e : Fin p, w e * ‖graphRef1Z0 x e - graphRef1Z1 x e‖ ^ 2 := by
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [graphRef1F, graphRef1V, v.isLt]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hnot : ¬ (V + e.1 < V) := by omega
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left, graphRef1F, graphRef1Z0, graphRef1Z1,
      dite_eq_right hnot]
    ring

/-- Coupling matrices for the edge copy-pair graph reformulation (`p * (d + d)` equations):
for each edge `e = (j, k)` and coordinate `r`, `x_{j,r} - z_{e,0,r} = 0` and
`x_{k,r} - z_{e,1,r} = 0`. -/
@[nolint defsWithUnderscore]
def graphRef1A (d : ℕ) {V p : ℕ} (edges : Fin p → Fin V × Fin V) :
    ∀ i : Fin (V + p), Matrix (Fin (p * (d + d))) (Fin (graphRef1Dim d V p i)) ℝ :=
  fun i row col ↦
    let er := finProdFinEquiv.symm row
    let e := er.1
    let s := er.2
    if hi : i.1 < V then
      let v : Fin V := ⟨i.1, hi⟩
      let c : Fin d := Fin.cast (by simp [graphRef1Dim, hi]) col
      if hs : s.1 < d then
        if (edges e).1 = v ∧ s.1 = c.1 then 1 else 0
      else
        if (edges e).2 = v ∧ s.1 - d = c.1 then 1 else 0
    else
      let e' : Fin p := ⟨i.1 - V, by omega⟩
      let s' : Fin (d + d) := Fin.cast (by simp [graphRef1Dim, hi]) col
      if e = e' ∧ s = s' then -1 else 0

private lemma graphRef1A_eval {d V p : ℕ} (edges : Fin p → Fin V × Fin V)
    (x : BlockVec (graphRef1Dim d V p)) (e : Fin p) (s : Fin (d + d)) :
    (linearCoupling (graphRef1A d edges) x).ofLp (finProdFinEquiv (e, s)) =
      if hs : s.1 < d then
        (graphRef1V x (edges e).1).ofLp ⟨s.1, hs⟩ -
          (graphRef1Z0 x e).ofLp ⟨s.1, hs⟩
      else
        (graphRef1V x (edges e).2).ofLp ⟨s.1 - d, by omega⟩ -
          (graphRef1Z1 x e).ofLp ⟨s.1 - d, by omega⟩ := by
  rw [linearCoupling_def, WithLp.ofLp_sum, Finset.sum_apply]
  have h1 : ∀ i : Fin (V + p), (toEuclideanCLM (graphRef1A d edges i) (x i)).ofLp
      (finProdFinEquiv (e, s)) =
      ∑ c : Fin (graphRef1Dim d V p i),
        graphRef1A d edges i (finProdFinEquiv (e, s)) c * (x i).ofLp c := by
    intro i; simp [toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  simp_rw [h1, Fin.sum_univ_add]
  have hv_sum :
      (∑ v : Fin V, ∑ c : Fin (graphRef1Dim d V p (Fin.castAdd p v)),
          graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s)) c *
            (x (Fin.castAdd p v)).ofLp c) =
        if hs : s.1 < d then (graphRef1V x (edges e).1).ofLp ⟨s.1, hs⟩
        else (graphRef1V x (edges e).2).ofLp ⟨s.1 - d, by omega⟩ := by
    have hinner : ∀ v : Fin V,
        (∑ c : Fin (graphRef1Dim d V p (Fin.castAdd p v)),
          graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s)) c *
            (x (Fin.castAdd p v)).ofLp c) =
          if hs : s.1 < d then
            if (edges e).1 = v then (graphRef1V x v).ofLp ⟨s.1, hs⟩ else 0
          else
            if (edges e).2 = v then (graphRef1V x v).ofLp ⟨s.1 - d, by omega⟩ else 0 := by
      intro v
      let heqv := finCongr (graphRef1Dim_castAdd d V p v).symm
      rw [← Equiv.sum_comp heqv]
      by_cases hs : s.1 < d
      · rw [dite_eq_left hs]
        have hsing : ∀ r : Fin d,
            graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s))
              (heqv r) * (x (Fin.castAdd p v)).ofLp (heqv r) =
            if r = ⟨s.1, hs⟩ then
              if (edges e).1 = v then (graphRef1V x v).ofLp ⟨s.1, hs⟩ else 0
            else 0 := by
          intro r
          simp only [graphRef1A, Equiv.symm_apply_apply, Fin.val_castAdd,
            dite_eq_left v.isLt, dite_eq_left hs]
          have hcv : (Fin.cast (by simp [graphRef1Dim, v.isLt]) (heqv r) : Fin d) = r := by
            ext; rfl
          rw [hcv]
          by_cases hr : r = ⟨s.1, hs⟩
          · subst hr
            simp only [ite_true, graphRef1V]
            by_cases hev : (edges e).1 = v
            · simp [hev]; rfl
            · simp [hev]
          · have hne : s.1 ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hr, hne]
        simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · rw [dite_eq_right hs]
        have hsing : ∀ r : Fin d,
            graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s))
              (heqv r) * (x (Fin.castAdd p v)).ofLp (heqv r) =
            if r = ⟨s.1 - d, by omega⟩ then
              if (edges e).2 = v then (graphRef1V x v).ofLp ⟨s.1 - d, by omega⟩ else 0
            else 0 := by
          intro r
          simp only [graphRef1A, Equiv.symm_apply_apply, Fin.val_castAdd,
            dite_eq_left v.isLt, dite_eq_right hs]
          have hcv : (Fin.cast (by simp [graphRef1Dim, v.isLt]) (heqv r) : Fin d) = r := by
            ext; rfl
          rw [hcv]
          by_cases hr : r = ⟨s.1 - d, by omega⟩
          · rw [hr]
            simp only [ite_true, graphRef1V]
            by_cases hev : (edges e).2 = v
            · simp [hev]; rfl
            · simp [hev]
          · have hne : s.1 - d ≠ r.1 := fun h ↦ hr (Fin.ext h.symm)
            simp [hr, hne]
        simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    by_cases hs : s.1 < d
    · have hinner' : ∀ v : Fin V,
          (∑ c : Fin (graphRef1Dim d V p (Fin.castAdd p v)),
            graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s)) c *
              (x (Fin.castAdd p v)).ofLp c) =
            if (edges e).1 = v then (graphRef1V x v).ofLp ⟨s.1, hs⟩ else 0 := by
        intro v; rw [hinner v, dite_eq_left hs]
      simp_rw [hinner']
      rw [dite_eq_left hs]
      simp
    · have hinner' : ∀ v : Fin V,
          (∑ c : Fin (graphRef1Dim d V p (Fin.castAdd p v)),
            graphRef1A d edges (Fin.castAdd p v) (finProdFinEquiv (e, s)) c *
              (x (Fin.castAdd p v)).ofLp c) =
            if (edges e).2 = v then (graphRef1V x v).ofLp ⟨s.1 - d, by omega⟩ else 0 := by
        intro v; rw [hinner v, dite_eq_right hs]
      simp_rw [hinner']
      rw [dite_eq_right hs]
      simp
  have hz_sum :
      (∑ e' : Fin p, ∑ c : Fin (graphRef1Dim d V p (Fin.natAdd V e')),
          graphRef1A d edges (Fin.natAdd V e') (finProdFinEquiv (e, s)) c *
            (x (Fin.natAdd V e')).ofLp c) =
        -(if hs : s.1 < d then (graphRef1Z0 x e).ofLp ⟨s.1, hs⟩
          else (graphRef1Z1 x e).ofLp ⟨s.1 - d, by omega⟩) := by
    have hinner : ∀ e' : Fin p,
        (∑ c : Fin (graphRef1Dim d V p (Fin.natAdd V e')),
          graphRef1A d edges (Fin.natAdd V e') (finProdFinEquiv (e, s)) c *
            (x (Fin.natAdd V e')).ofLp c) =
          if e = e' then
            -(if hs : s.1 < d then (graphRef1Z0 x e').ofLp ⟨s.1, hs⟩
              else (graphRef1Z1 x e').ofLp ⟨s.1 - d, by omega⟩)
          else 0 := by
      intro e'
      let heqv := finCongr (graphRef1Dim_natAdd d V p e').symm
      rw [← Equiv.sum_comp heqv]
      have hnot : ¬ (V + e'.1 < V) := by omega
      have hsing : ∀ r : Fin (d + d),
          graphRef1A d edges (Fin.natAdd V e') (finProdFinEquiv (e, s))
            (heqv r) * (x (Fin.natAdd V e')).ofLp (heqv r) =
          if r = s then
            if e = e' then -((x (Fin.natAdd V e')).ofLp (heqv s)) else 0
          else 0 := by
        intro r
        simp only [graphRef1A, Equiv.symm_apply_apply, Fin.val_natAdd, dite_eq_right hnot,
          Nat.add_sub_cancel_left]
        have hce : (Fin.cast (by simp [graphRef1Dim, hnot]) (heqv r) : Fin (d + d)) = r := by
          ext; rfl
        rw [hce]
        by_cases hrs : r = s
        · subst hrs
          by_cases hee : e = e' <;> simp [hee]
        · have hne : s ≠ r := fun h ↦ hrs h.symm
          simp [hrs, hne]
      simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      by_cases hee : e = e'
      · subst hee; simp only [ite_true]
        by_cases hs : s.1 < d
        · rw [dite_eq_left hs]; congr 1
        · rw [dite_eq_right hs]; congr 1
          simp only [graphRef1Z1, WithLp.ofLp_toLp]
          apply congrArg (x (Fin.natAdd V e)).ofLp; ext
          change (heqv s).1 = d + (s.1 - d)
          have hhs : (heqv s).1 = s.1 := rfl
          omega
      · simp [hee]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hv_sum, hz_sum]
  by_cases hs : s.1 < d <;> simp [hs, sub_eq_add_neg]

/-- Feasibility equivalence between the graph problem and its edge copy-pair linearly coupled
reformulation (Problem Reformulation 1, `eq: Convex P_graph`, `main.tex:598-604`). -/
theorem graphRef1_feasible_iff {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d))) (edges : Fin p → Fin V × Fin V)
    (xz : BlockVec (graphRef1Dim d V p)) :
    xz ∈ linearFeasibleSet (graphRef1X X) (graphRef1A d edges) 0 ↔
      (∀ v : Fin V, graphRef1V xz v ∈ X v) ∧
        (∀ e : Fin p, graphRef1Z0 xz e = graphRef1V xz (edges e).1 ∧
          graphRef1Z1 xz e = graphRef1V xz (edges e).2) := by
  rw [mem_linearFeasibleSet_iff, mem_graphRef1X_iff]
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, fun e ↦ ⟨?_, ?_⟩⟩
    · ext r
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (p * (d + d))) ↦
        v.ofLp (finProdFinEquiv (e, Fin.castAdd d r))) hc
      rw [graphRef1A_eval] at h0
      simp only [Fin.val_castAdd, dite_eq_left r.isLt, WithLp.ofLp_zero, Pi.zero_apply] at h0
      linarith
    · ext r
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (p * (d + d))) ↦
        v.ofLp (finProdFinEquiv (e, Fin.natAdd d r))) hc
      have hnot : ¬ (d + r.1 < d) := by omega
      rw [graphRef1A_eval] at h1
      simp only [Fin.val_natAdd, dite_eq_right hnot, WithLp.ofLp_zero, Pi.zero_apply,
        Nat.add_sub_cancel_left] at h1
      linarith
  · rintro ⟨hx, hcopy⟩
    refine ⟨hx, ?_⟩
    ext row
    obtain ⟨⟨e, s⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [graphRef1A_eval]
    by_cases hs : s.1 < d
    · rw [dite_eq_left hs, (hcopy e).1, sub_self, WithLp.ofLp_zero, Pi.zero_apply]
    · rw [dite_eq_right hs, (hcopy e).2, sub_self, WithLp.ofLp_zero, Pi.zero_apply]

/-- Primal optimality equivalence between `IsGraphOptimal` and the edge copy-pair linearly coupled
reformulation (Problem Reformulation 1, `eq: Convex P_graph`, `main.tex:598-604`). -/
theorem graphRef1_isLinearPrimalOptimal_iff {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d)))
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (xzStar : BlockVec (graphRef1Dim d V p)) :
    IsLinearPrimalOptimal (graphRef1X X) (graphRef1F h ω w) (graphRef1A d edges) 0 xzStar ↔
      (∀ e : Fin p, graphRef1Z0 xzStar e = graphRef1V xzStar (edges e).1 ∧
        graphRef1Z1 xzStar e = graphRef1V xzStar (edges e).2) ∧
        IsGraphOptimal X h ω w edges (graphRef1V xzStar) := by
  rw [isLinearPrimalOptimal_iff, graphRef1_feasible_iff, isGraphOptimal_def]
  constructor
  · rintro ⟨⟨hx, hcopy⟩, hmin⟩
    refine ⟨hcopy, hx, fun y hy ↦ ?_⟩
    let yz := graphRef1Pack y (fun e ↦ y (edges e).1) (fun e ↦ y (edges e).2)
    have hyz_feas : yz ∈ linearFeasibleSet (graphRef1X X) (graphRef1A d edges) 0 := by
      rw [graphRef1_feasible_iff]
      refine ⟨fun v ↦ ?_, fun e ↦ by simp [yz]⟩
      rw [graphRef1V_pack]; exact hy v
    have hle := hmin hyz_feas
    change (∑ i : Fin (V + p), graphRef1F h ω w i (xzStar i)) ≤
        ∑ i : Fin (V + p), graphRef1F h ω w i (yz i) at hle
    rw [graphRef1F_sum, graphRef1F_sum] at hle
    have hs1 : ∑ e : Fin p, w e * ‖graphRef1Z0 xzStar e - graphRef1Z1 xzStar e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef1V xzStar (edges e).1 - graphRef1V xzStar (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [(hcopy e).1, (hcopy e).2]
    have hs2 : ∑ e : Fin p, w e * ‖graphRef1Z0 yz e - graphRef1Z1 yz e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖y (edges e).1 - y (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      simp [yz]
    have hy_eq : (∑ v : Fin V, h v (graphRef1V yz v)) = ∑ v : Fin V, h v (y v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [yz]
    rw [hs1, hs2, hy_eq] at hle
    rw [graphObj_def, graphObj_def]
    exact hle
  · rintro ⟨hcopy, hx, hopt⟩
    refine ⟨⟨hx, hcopy⟩, fun yz hyz ↦ ?_⟩
    rw [graphRef1_feasible_iff] at hyz
    have hle := hopt (graphRef1V yz) hyz.1
    change (∑ i : Fin (V + p), graphRef1F h ω w i (xzStar i)) ≤
        ∑ i : Fin (V + p), graphRef1F h ω w i (yz i)
    rw [graphRef1F_sum, graphRef1F_sum]
    have hs1 : ∑ e : Fin p, w e * ‖graphRef1Z0 xzStar e - graphRef1Z1 xzStar e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef1V xzStar (edges e).1 - graphRef1V xzStar (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [(hcopy e).1, (hcopy e).2]
    have hs2 : ∑ e : Fin p, w e * ‖graphRef1Z0 yz e - graphRef1Z1 yz e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef1V yz (edges e).1 - graphRef1V yz (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [(hyz.2 e).1, (hyz.2 e).2]
    rw [hs1, hs2]
    rw [graphObj_def, graphObj_def] at hle
    exact hle

/-- Whenever `0 < d`, every edge copy-pair subproblem objective
`z ↦ ω * w_e * ‖z₀ - z₁‖^2` on `ℝ^{d + d}` fails to be `σ`-strongly convex for any `σ > 0`,
because diagonal perturbations `(u, u)` leave the difference `z₀ - z₁` unchanged. -/
theorem graphRef1_edgeObj_not_strongConvexOn {V p d : ℕ} (hd : 0 < d)
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ) (w : Fin p → ℝ)
    (e : Fin p) {σ : ℝ} (hσ : 0 < σ) :
    ¬ StrongConvexOn Set.univ σ (graphRef1F h ω w (Fin.natAdd V e)) := by
  intro hsc
  have hnot : ¬ (V + e.1 < V) := by omega
  have hdim : graphRef1Dim d V p (Fin.natAdd V e) = d + d := graphRef1Dim_natAdd d V p e
  let u : EuclideanSpace ℝ (Fin (graphRef1Dim d V p (Fin.natAdd V e))) :=
    WithLp.toLp 2 (fun r ↦ if r.1 % d = 0 then (1 : ℝ) else 0)
  have hu_sq : ‖u‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    let heqv := finCongr hdim.symm
    rw [← Equiv.sum_comp heqv, Fin.sum_univ_add]
    have hs0 : ∑ r : Fin d, ‖u.ofLp (heqv (Fin.castAdd d r))‖ ^ 2 = 1 := by
      have heq : ∀ r : Fin d, ‖u.ofLp (heqv (Fin.castAdd d r))‖ ^ 2 =
          if r = ⟨0, hd⟩ then 1 else 0 := by
        intro r
        have hval : (heqv (Fin.castAdd d r)).1 = r.1 := rfl
        by_cases hr : r = ⟨0, hd⟩
        · subst hr
          have hm : (heqv (Fin.castAdd d ⟨0, hd⟩)).1 % d = 0 := by rw [hval]; simp
          rw [show (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (1 : ℝ) else 0) = 1 from rfl]
          change ‖(if (heqv (Fin.castAdd d ⟨0, hd⟩)).1 % d = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1
          rw [ite_eq_left hm]; norm_num
        · have hm : (heqv (Fin.castAdd d r)).1 % d ≠ 0 := by
            rw [hval, Nat.mod_eq_of_lt r.isLt]; exact fun h0 ↦ hr (Fin.ext h0)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          change ‖(if (heqv (Fin.castAdd d r)).1 % d = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
          rw [ite_eq_right hm]; norm_num
      simp_rw [heq]; simp
    have hs1 : ∑ r : Fin d, ‖u.ofLp (heqv (Fin.natAdd d r))‖ ^ 2 = 1 := by
      have heq : ∀ r : Fin d, ‖u.ofLp (heqv (Fin.natAdd d r))‖ ^ 2 =
          if r = ⟨0, hd⟩ then 1 else 0 := by
        intro r
        have hval : (heqv (Fin.natAdd d r)).1 = d + r.1 := rfl
        by_cases hr : r = ⟨0, hd⟩
        · subst hr
          have hm : (heqv (Fin.natAdd d ⟨0, hd⟩)).1 % d = 0 := by rw [hval]; simp
          rw [show (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then (1 : ℝ) else 0) = 1 from rfl]
          change ‖(if (heqv (Fin.natAdd d ⟨0, hd⟩)).1 % d = 0 then (1 : ℝ) else 0)‖ ^ 2 = 1
          rw [ite_eq_left hm]; norm_num
        · have hm : (heqv (Fin.natAdd d r)).1 % d ≠ 0 := by
            rw [hval, Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt]
            exact fun h0 ↦ hr (Fin.ext h0)
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
          change ‖(if (heqv (Fin.natAdd d r)).1 % d = 0 then (1 : ℝ) else 0)‖ ^ 2 = 0
          rw [ite_eq_right hm]; norm_num
      simp_rw [heq]; simp
    rw [hs0, hs1]; norm_num
  have hval0 : graphRef1F h ω w (Fin.natAdd V e) 0 = 0 := by
    simp [graphRef1F, hnot]
  have hval_u : graphRef1F h ω w (Fin.natAdd V e) u = 0 := by
    simp only [graphRef1F, Fin.val_natAdd, dite_eq_right hnot]
    have hsub0 : WithLp.toLp 2 (fun r : Fin d ↦
        u.ofLp (Fin.cast (by simp [graphRef1Dim, hnot]) (Fin.castAdd d r))) -
        WithLp.toLp 2 (fun r : Fin d ↦
          u.ofLp (Fin.cast (by simp [graphRef1Dim, hnot]) (Fin.natAdd d r))) = 0 := by
      ext r; simp [u]
    rw [hsub0, norm_zero, sq, mul_zero, mul_zero]
  have hval_half : graphRef1F h ω w (Fin.natAdd V e) ((1 / 2 : ℝ) • u) = 0 := by
    simp only [graphRef1F, Fin.val_natAdd, dite_eq_right hnot]
    have hsub0 : WithLp.toLp 2 (fun r : Fin d ↦
        ((1 / 2 : ℝ) • u).ofLp (Fin.cast (by simp [graphRef1Dim, hnot]) (Fin.castAdd d r))) -
        WithLp.toLp 2 (fun r : Fin d ↦
          ((1 / 2 : ℝ) • u).ofLp (Fin.cast (by simp [graphRef1Dim, hnot]) (Fin.natAdd d r))) =
        0 := by
      ext r; simp [u]
    rw [hsub0, norm_zero, sq, mul_zero, mul_zero]
  have hineq := hsc.2 (Set.mem_univ u)
    (Set.mem_univ (0 : EuclideanSpace ℝ (Fin (graphRef1Dim d V p (Fin.natAdd V e)))))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hsmul : (1 / 2 : ℝ) • u +
      (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin (graphRef1Dim d V p (Fin.natAdd V e)))) =
      (1 / 2 : ℝ) • u := by simp
  dsimp only at hineq
  have hu_sq2 : ‖u - 0‖ ^ 2 = 2 := by simpa using hu_sq
  rw [hsmul, hval_half, hval_u, hval0, hu_sq2] at hineq
  norm_num at hineq
  linarith

end Reformulation1

section Reformulation2

/-! ### 3. Problem Reformulation 2 (`eq: Strongly Convex P_graph`) -/

/-- Block dimensions for the edge-slack graph reformulation (`V` vertex blocks + `p` edge slack
blocks, all of dimension `d`). -/
@[nolint defsWithUnderscore]
abbrev graphRef2Dim (d V p : ℕ) : Fin (V + p) → ℕ := fun _ ↦ d

/-- Extract vertex block `v : Fin V` from an edge-slack graph block vector. -/
@[nolint defsWithUnderscore]
def graphRef2V {d V p : ℕ} (x : BlockVec (graphRef2Dim d V p)) (v : Fin V) :
    EuclideanSpace ℝ (Fin d) :=
  x (Fin.castAdd p v)

/-- Extract edge slack block `e : Fin p` from an edge-slack graph block vector. -/
@[nolint defsWithUnderscore]
def graphRef2Z {d V p : ℕ} (x : BlockVec (graphRef2Dim d V p)) (e : Fin p) :
    EuclideanSpace ℝ (Fin d) :=
  x (Fin.natAdd V e)

/-- Pack vertex blocks `x` and edge slack variables `z` into `BlockVec (graphRef2Dim d V p)`. -/
@[nolint defsWithUnderscore]
def graphRef2Pack {d V p : ℕ} (x : Fin V → EuclideanSpace ℝ (Fin d))
    (z : Fin p → EuclideanSpace ℝ (Fin d)) : BlockVec (graphRef2Dim d V p) :=
  fun i ↦ if hi : i.1 < V then x ⟨i.1, hi⟩ else z ⟨i.1 - V, by omega⟩

@[simp]
theorem graphRef2V_pack {d V p : ℕ} (x : Fin V → EuclideanSpace ℝ (Fin d))
    (z : Fin p → EuclideanSpace ℝ (Fin d)) (v : Fin V) :
    graphRef2V (graphRef2Pack x z) v = x v := by
  simp [graphRef2V, graphRef2Pack, v.isLt]

@[simp]
theorem graphRef2Z_pack {d V p : ℕ} (x : Fin V → EuclideanSpace ℝ (Fin d))
    (z : Fin p → EuclideanSpace ℝ (Fin d)) (e : Fin p) :
    graphRef2Z (graphRef2Pack x z) e = z e := by
  have h : ¬ (V + e.1 < V) := by omega
  simp [graphRef2Z, graphRef2Pack, h]

/-- Block constraint sets for the edge-slack graph reformulation (`\mathcal{X}_i` on vertices,
`Set.univ` on edge slack variables). -/
@[nolint defsWithUnderscore]
def graphRef2X {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d))) :
    ∀ i : Fin (V + p), Set (EuclideanSpace ℝ (Fin (graphRef2Dim d V p i))) :=
  fun i ↦ if hi : i.1 < V then X ⟨i.1, hi⟩ else Set.univ

theorem mem_graphRef2X_iff {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))} {xz : BlockVec (graphRef2Dim d V p)} :
    (∀ i : Fin (V + p), xz i ∈ graphRef2X X i) ↔ ∀ v : Fin V, graphRef2V xz v ∈ X v := by
  constructor
  · intro hx v
    have hv := hx (Fin.castAdd p v)
    simpa [graphRef2X, graphRef2V, v.isLt] using hv
  · intro hx i
    dsimp only [graphRef2X]
    split_ifs with hi
    · exact hx ⟨i.1, hi⟩
    · exact Set.mem_univ _

/-- Block objectives for the edge-slack graph reformulation: `h_v` on vertex `v`, and
`ω * w_e * ‖z_e‖^2` on edge slack block `e`. -/
@[nolint defsWithUnderscore]
def graphRef2F {V p d : ℕ}
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ) (w : Fin p → ℝ) :
    ∀ i : Fin (V + p), EuclideanSpace ℝ (Fin (graphRef2Dim d V p i)) → ℝ :=
  fun i y ↦
    if hi : i.1 < V then h ⟨i.1, hi⟩ y else ω * w ⟨i.1 - V, by omega⟩ * ‖y‖ ^ 2

theorem graphRef2F_sum {V p d : ℕ}
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ) (ω : ℝ) (w : Fin p → ℝ)
    (xz : BlockVec (graphRef2Dim d V p)) :
    (∑ i : Fin (V + p), graphRef2F h ω w i (xz i)) =
      (∑ v : Fin V, h v (graphRef2V xz v)) +
        ω * ∑ e : Fin p, w e * ‖graphRef2Z xz e‖ ^ 2 := by
  rw [Fin.sum_univ_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [graphRef2F, graphRef2V, v.isLt]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hnot : ¬ (V + e.1 < V) := by omega
    simp [graphRef2F, graphRef2Z, hnot, mul_assoc]

/-- Coupling matrices for the edge-slack graph reformulation (`p * d` equations):
for each edge `e = (j, k)`, `x_j - x_k - z_e = 0`. -/
@[nolint defsWithUnderscore]
def graphRef2A (d : ℕ) {V p : ℕ} (edges : Fin p → Fin V × Fin V) :
    ∀ i : Fin (V + p), Matrix (Fin (p * d)) (Fin (graphRef2Dim d V p i)) ℝ :=
  fun i row col ↦
    let er := finProdFinEquiv.symm row
    let e := er.1
    let r := er.2
    if hi : i.1 < V then
      let v : Fin V := ⟨i.1, hi⟩
      if r.1 = col.1 then
        (if (edges e).1 = v then 1 else 0) - (if (edges e).2 = v then 1 else 0)
      else 0
    else
      let e' : Fin p := ⟨i.1 - V, by omega⟩
      if e = e' ∧ r.1 = col.1 then -1 else 0

theorem graphRef2A_apply (d : ℕ) {V p : ℕ} (edges : Fin p → Fin V × Fin V)
    (i : Fin (V + p)) (row : Fin (p * d)) (col : Fin (graphRef2Dim d V p i)) :
    graphRef2A d edges i row col =
      let er := finProdFinEquiv.symm row
      let e := er.1
      let r := er.2
      if hi : i.1 < V then
        let v : Fin V := ⟨i.1, hi⟩
        if r.1 = col.1 then
          (if (edges e).1 = v then 1 else 0) - (if (edges e).2 = v then 1 else 0)
        else 0
      else
        let e' : Fin p := ⟨i.1 - V, by omega⟩
        if e = e' ∧ r.1 = col.1 then -1 else 0 := by
  unfold graphRef2A; rfl

private lemma graphRef2A_eval {d V p : ℕ} (edges : Fin p → Fin V × Fin V)
    (xz : BlockVec (graphRef2Dim d V p)) (e : Fin p) (r : Fin d) :
    (linearCoupling (graphRef2A d edges) xz).ofLp (finProdFinEquiv (e, r)) =
      (graphRef2V xz (edges e).1).ofLp r - (graphRef2V xz (edges e).2).ofLp r -
        (graphRef2Z xz e).ofLp r := by
  rw [linearCoupling_def, WithLp.ofLp_sum, Finset.sum_apply]
  have h1 : ∀ i : Fin (V + p), (toEuclideanCLM (graphRef2A d edges i) (xz i)).ofLp
      (finProdFinEquiv (e, r)) =
      ∑ c : Fin d, graphRef2A d edges i (finProdFinEquiv (e, r)) c * (xz i).ofLp c := by
    intro i; simp [toEuclideanCLM_apply, Matrix.mulVec, dotProduct]
  simp_rw [h1, Fin.sum_univ_add]
  have hv_sum :
      (∑ v : Fin V, ∑ c : Fin d,
          graphRef2A d edges (Fin.castAdd p v) (finProdFinEquiv (e, r)) c *
            (xz (Fin.castAdd p v)).ofLp c) =
        (graphRef2V xz (edges e).1).ofLp r - (graphRef2V xz (edges e).2).ofLp r := by
    have hinner : ∀ v : Fin V,
        (∑ c : Fin d, graphRef2A d edges (Fin.castAdd p v) (finProdFinEquiv (e, r)) c *
            (xz (Fin.castAdd p v)).ofLp c) =
          (if (edges e).1 = v then (graphRef2V xz v).ofLp r else 0) -
            (if (edges e).2 = v then (graphRef2V xz v).ofLp r else 0) := by
      intro v
      have hsing : ∀ c : Fin d,
          graphRef2A d edges (Fin.castAdd p v) (finProdFinEquiv (e, r)) c *
            (xz (Fin.castAdd p v)).ofLp c =
          if c = r then
            ((if (edges e).1 = v then (graphRef2V xz v).ofLp r else 0) -
              (if (edges e).2 = v then (graphRef2V xz v).ofLp r else 0))
          else 0 := by
        intro c
        simp only [graphRef2A, Equiv.symm_apply_apply, Fin.val_castAdd, dite_eq_left v.isLt]
        by_cases hcr : c = r
        · subst hcr
          simp only [ite_true, graphRef2V]
          by_cases h1 : (edges e).1 = v <;> by_cases h2 : (edges e).2 = v <;> simp [h1, h2]
        · have hrc : r.1 ≠ c.1 := fun h ↦ hcr (Fin.ext h.symm)
          simp [hcr, hrc]
      simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_sub_distrib]
    simp
  have hz_sum :
      (∑ e' : Fin p, ∑ c : Fin d,
          graphRef2A d edges (Fin.natAdd V e') (finProdFinEquiv (e, r)) c *
            (xz (Fin.natAdd V e')).ofLp c) =
        -((graphRef2Z xz e).ofLp r) := by
    have hnot : ∀ e' : Fin p, ¬ (V + e'.1 < V) := fun _ ↦ by omega
    have hinner : ∀ e' : Fin p,
        (∑ c : Fin d, graphRef2A d edges (Fin.natAdd V e') (finProdFinEquiv (e, r)) c *
            (xz (Fin.natAdd V e')).ofLp c) =
          if e = e' then -((graphRef2Z xz e').ofLp r) else 0 := by
      intro e'
      have hsing : ∀ c : Fin d,
          graphRef2A d edges (Fin.natAdd V e') (finProdFinEquiv (e, r)) c *
            (xz (Fin.natAdd V e')).ofLp c =
          if c = r then if e = e' then -((graphRef2Z xz e').ofLp r) else 0 else 0 := by
        intro c
        simp only [graphRef2A, Equiv.symm_apply_apply, Fin.val_natAdd, dite_eq_right (hnot e'),
          Nat.add_sub_cancel_left]
        by_cases hcr : c = r
        · subst hcr
          by_cases hee : e = e' <;> simp [hee, graphRef2Z]
        · have hrc : r.1 ≠ c.1 := fun h ↦ hcr (Fin.ext h.symm)
          simp [hcr, hrc]
      simp_rw [hsing, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp_rw [hinner, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hv_sum, hz_sum]; ring

/-- Feasibility equivalence between the graph problem and its edge-slack linearly coupled
reformulation (Problem Reformulation 2, `eq: Strongly Convex P_graph`,
`main.tex:611-617`). -/
theorem graphRef2_feasible_iff {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d))) (edges : Fin p → Fin V × Fin V)
    (xz : BlockVec (graphRef2Dim d V p)) :
    xz ∈ linearFeasibleSet (graphRef2X X) (graphRef2A d edges) 0 ↔
      (∀ v : Fin V, graphRef2V xz v ∈ X v) ∧
        (∀ e : Fin p, graphRef2Z xz e = graphRef2V xz (edges e).1 - graphRef2V xz (edges e).2) := by
  rw [mem_linearFeasibleSet_iff, mem_graphRef2X_iff]
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨hx, fun e ↦ ?_⟩
    ext r
    have hr := congrArg (fun v : EuclideanSpace ℝ (Fin (p * d)) ↦
      v.ofLp (finProdFinEquiv (e, r))) hc
    rw [graphRef2A_eval] at hr
    simp only [WithLp.ofLp_zero, Pi.zero_apply] at hr
    change (graphRef2Z xz e).ofLp r =
      (graphRef2V xz (edges e).1).ofLp r - (graphRef2V xz (edges e).2).ofLp r
    linarith
  · rintro ⟨hx, hslack⟩
    refine ⟨hx, ?_⟩
    ext row
    obtain ⟨⟨e, r⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [graphRef2A_eval, hslack e]
    simp

/-- Primal optimality equivalence between `IsGraphOptimal` and the edge-slack linearly coupled
reformulation (Problem Reformulation 2, `eq: Strongly Convex P_graph`,
`main.tex:611-617`). -/
theorem graphRef2_isLinearPrimalOptimal_iff {V p d : ℕ}
    (X : Fin V → Set (EuclideanSpace ℝ (Fin d)))
    (h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ)
    (ω : ℝ) (w : Fin p → ℝ) (edges : Fin p → Fin V × Fin V)
    (xzStar : BlockVec (graphRef2Dim d V p)) :
    IsLinearPrimalOptimal (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0 xzStar ↔
      (∀ e : Fin p,
        graphRef2Z xzStar e = graphRef2V xzStar (edges e).1 - graphRef2V xzStar (edges e).2) ∧
        IsGraphOptimal X h ω w edges (graphRef2V xzStar) := by
  rw [isLinearPrimalOptimal_iff, graphRef2_feasible_iff, isGraphOptimal_def]
  constructor
  · rintro ⟨⟨hx, hslack⟩, hmin⟩
    refine ⟨hslack, hx, fun y hy ↦ ?_⟩
    let yz := graphRef2Pack y (fun e ↦ y (edges e).1 - y (edges e).2)
    have hyz_feas : yz ∈ linearFeasibleSet (graphRef2X X) (graphRef2A d edges) 0 := by
      rw [graphRef2_feasible_iff]
      refine ⟨fun v ↦ ?_, fun e ↦ by simp [yz]⟩
      rw [graphRef2V_pack]; exact hy v
    have hle := hmin hyz_feas
    change (∑ i : Fin (V + p), graphRef2F h ω w i (xzStar i)) ≤
        ∑ i : Fin (V + p), graphRef2F h ω w i (yz i) at hle
    rw [graphRef2F_sum, graphRef2F_sum] at hle
    have hs1 : ∑ e : Fin p, w e * ‖graphRef2Z xzStar e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef2V xzStar (edges e).1 - graphRef2V xzStar (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [hslack e]
    have hs2 : ∑ e : Fin p, w e * ‖graphRef2Z yz e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖y (edges e).1 - y (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; simp [yz]
    have hy_eq : (∑ v : Fin V, h v (graphRef2V yz v)) = ∑ v : Fin V, h v (y v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [yz]
    rw [hs1, hs2, hy_eq] at hle
    rw [graphObj_def, graphObj_def]
    exact hle
  · rintro ⟨hslack, hx, hopt⟩
    refine ⟨⟨hx, hslack⟩, fun yz hyz ↦ ?_⟩
    rw [graphRef2_feasible_iff] at hyz
    have hle := hopt (graphRef2V yz) hyz.1
    change (∑ i : Fin (V + p), graphRef2F h ω w i (xzStar i)) ≤
        ∑ i : Fin (V + p), graphRef2F h ω w i (yz i)
    rw [graphRef2F_sum, graphRef2F_sum]
    have hs1 : ∑ e : Fin p, w e * ‖graphRef2Z xzStar e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef2V xzStar (edges e).1 - graphRef2V xzStar (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [hslack e]
    have hs2 : ∑ e : Fin p, w e * ‖graphRef2Z yz e‖ ^ 2 =
        ∑ e : Fin p, w e * ‖graphRef2V yz (edges e).1 - graphRef2V yz (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; rw [hyz.2 e]
    rw [hs1, hs2]
    rw [graphObj_def, graphObj_def] at hle
    exact hle

private lemma strongConvexOn_const_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) :
    StrongConvexOn Set.univ (2 * c) (fun y : E ↦ c * ‖y‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hid : ‖a • x + b • y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    have hs := norm_sub_sq_real x y
    have h1 : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]
      ring
    have hab1 : a + b = 1 := hab
    have hmul : (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) -
        a * b * (‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2) =
        a ^ 2 * ‖x‖ ^ 2 + 2 * a * b * inner ℝ x y + b ^ 2 * ‖y‖ ^ 2 := by ring
    rw [← hs] at hmul
    rw [hab1, one_mul] at hmul
    linarith
  dsimp only
  rw [hid]
  simp only [smul_eq_mul]
  linarith [show c * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2) =
    a * (c * ‖x‖ ^ 2) + b * (c * ‖y‖ ^ 2) - a * b * ((2 * c) / 2 * ‖x - y‖ ^ 2) by ring]

/-- Blockwise strong convexity of the edge-slack graph reformulation: when each vertex objective
`h_v` is `σ_v`-strongly convex and `ω > 0`, `w_e > 0`, every vertex and edge-slack block is
strongly convex with explicit positive moduli `σ_v` and `2 * ω * w_e`. -/
theorem graphRef2_hasStrongConvexObjectives {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))}
    {h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : ℝ} {w : Fin p → ℝ} {σV : Fin V → ℝ}
    (hstrong : HasStrongConvexObjectives X h σV)
    (hω : 0 < ω) (hw : ∀ e : Fin p, 0 < w e) :
    let σRef : Fin (V + p) → ℝ := fun i ↦
      if hi : i.1 < V then σV ⟨i.1, hi⟩ else 2 * ω * w ⟨i.1 - V, by omega⟩
    HasStrongConvexObjectives (graphRef2X X) (graphRef2F h ω w) σRef := by
  intro σRef i
  by_cases hi : i.1 < V
  · have hsi := hstrong ⟨i.1, hi⟩
    have hX_eq : graphRef2X X i = X ⟨i.1, hi⟩ := by simp [graphRef2X, hi]
    have hF_eq : graphRef2F h ω w i = h ⟨i.1, hi⟩ := by ext y; simp [graphRef2F, hi]
    have hS_eq : σRef i = σV ⟨i.1, hi⟩ := by simp [σRef, hi]
    rw [hX_eq, hF_eq, hS_eq]
    exact hsi
  · have hwe : 0 < ω * w ⟨i.1 - V, by omega⟩ := mul_pos hω (hw ⟨i.1 - V, by omega⟩)
    have hX_eq : graphRef2X X i = Set.univ := by simp [graphRef2X, hi]
    have hF_eq : graphRef2F h ω w i = fun y ↦ (ω * w ⟨i.1 - V, by omega⟩) * ‖y‖ ^ 2 := by
      ext y; simp [graphRef2F, hi]
    have hS_eq : σRef i = 2 * (ω * w ⟨i.1 - V, by omega⟩) := by simp [σRef, hi]; ring
    rw [hX_eq, hF_eq, hS_eq]
    exact ⟨by positivity,
      strongConvexOn_const_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) (ω * w ⟨i.1 - V, by omega⟩),
      Continuous.continuousOn (by fun_prop)⟩

/-- Automatic `HasLinearSlaterCQ` for the edge-slack graph reformulation whenever every vertex
constraint set `X_v` has a point in its intrinsic interior (`x_v ∈ intrinsicInterior ℝ (X_v)`),
because the unconstrained slack variables `z_e = x_{j_e} - x_{k_e}` lie in
`intrinsicInterior ℝ Set.univ = Set.univ`. -/
theorem graphRef2_hasLinearSlaterCQ {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))} (edges : Fin p → Fin V × Fin V)
    (hx_int : ∃ x₀ : Fin V → EuclideanSpace ℝ (Fin d),
      ∀ v : Fin V, x₀ v ∈ intrinsicInterior ℝ (X v)) :
    HasLinearSlaterCQ (graphRef2X X) (graphRef2A d edges) 0 := by
  obtain ⟨x₀, hx₀⟩ := hx_int
  refine ⟨graphRef2Pack x₀ (fun e ↦ x₀ (edges e).1 - x₀ (edges e).2), fun i ↦ ?_, ?_⟩
  · dsimp only [graphRef2X, graphRef2Pack]
    split_ifs with hi
    · exact hx₀ ⟨i.1, hi⟩
    · exact interior_subset_intrinsicInterior (by simp)
  · ext row
    obtain ⟨⟨e, r⟩, rfl⟩ := finProdFinEquiv.surjective row
    rw [graphRef2A_eval]
    simp

/-- **End-to-end asynchronous $N$-block PCPM sublinear convergence on the edge-slack graph
reformulation** (`eq: Strongly Convex P_graph`, `main.tex:611-619`): combining
`graphRef2_isLinearPrimalOptimal_iff`, `graphRef2_hasStrongConvexObjectives`,
`graphRef2_hasLinearSlaterCQ`, and `asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ` gives the
$O(1/K)$ ergodic convergence guarantee for asynchronous $N$-block PCPM applied directly to the
$(V + p)$-block edge-slack system. -/
theorem graphRef2_asyncPCPM_sublinear_convergence {V p d : ℕ}
    {X : Fin V → Set (EuclideanSpace ℝ (Fin d))}
    {h : Fin V → EuclideanSpace ℝ (Fin d) → ℝ}
    {ω : ℝ} {w : Fin p → ℝ} {edges : Fin p → Fin V × Fin V} {σV : Fin V → ℝ}
    {xOpt : Fin V → EuclideanSpace ℝ (Fin d)}
    {τ : ℕ} {active : ℕ → Finset (Fin (V + p))} {ρ : ℝ}
    (hX_closed : ∀ v : Fin V, IsClosed (X v))
    (hx_int : ∃ xInt : Fin V → EuclideanSpace ℝ (Fin d),
      ∀ v : Fin V, xInt v ∈ intrinsicInterior ℝ (X v))
    (hopt : IsGraphOptimal X h ω w edges xOpt)
    (hstrong : HasStrongConvexObjectives X h σV)
    (hω : 0 < ω) (hw : ∀ e : Fin p, 0 < w e)
    (hnd : HasNonincreasingDelays τ active) (hρ : 0 < ρ)
    (hstep :
      let σRef : Fin (V + p) → ℝ := fun i ↦
        if hi : i.1 < V then σV ⟨i.1, hi⟩ else 2 * ω * w ⟨i.1 - V, by omega⟩
      (max (3 * (τ : ℝ) - 2) 2 ^ 2 * ((V + p : ℕ) : ℝ) * aMax (graphRef2A d edges) ^ 2) * ρ ≤
        sigmaMin σRef)
    (x₀ : Fin V → EuclideanSpace ℝ (Fin d)) (hx₀ : ∀ v : Fin V, x₀ v ∈ X v)
    (z₀ : Fin p → EuclideanSpace ℝ (Fin d)) (lam₀ : EuclideanSpace ℝ (Fin (p * d))) :
    let xzOpt := graphRef2Pack xOpt (fun e ↦ xOpt (edges e).1 - xOpt (edges e).2)
    let xz₀ := graphRef2Pack x₀ z₀
    ∃ lamStar : EuclideanSpace ℝ (Fin (p * d)),
      IsLinearSaddlePoint (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0 xzOpt lamStar ∧
      let s₀ := asyncPCPMInit (graphRef2A d edges) 0 ρ xz₀ lam₀
      let C₀ := (τ : ℝ) / (2 * ρ) * blockNormSq (xz₀ - xzOpt) +
        (τ : ℝ) * ((V + p : ℕ) : ℝ) * ρ * ‖linearCoupling (graphRef2A d edges) xz₀ - 0‖ ^ 2 / 2
      let C₁ := (1 / (2 * ρ)) * (‖lam₀ - lamStar‖ + 1) ^ 2 + C₀
      let C₂ := (1 / (2 * ρ)) * ‖lam₀ - lamStar‖ ^ 2 + C₀
      ∀ K : ℕ, 0 < K →
        (∀ i : Fin (V + p),
          asyncErgodicAvg (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0 ρ
            active s₀ K i ∈ graphRef2X X i) ∧
          ‖linearCoupling (graphRef2A d edges)
            (asyncErgodicAvg (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0 ρ
              active s₀ K) - 0‖ ≤ C₁ / (K : ℝ) ∧
          |(∑ i : Fin (V + p), graphRef2F h ω w i
              (asyncErgodicAvg (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0 ρ
                active s₀ K i)) -
              graphObj h ω w edges xOpt| ≤
            (‖lamStar‖ * C₁ + C₂) / (K : ℝ) := by
  intro xzOpt xz₀
  have hX_cl2 : ∀ i : Fin (V + p), IsClosed (graphRef2X X i) := by
    intro i; dsimp only [graphRef2X]
    split_ifs with hi
    · exact hX_closed ⟨i.1, hi⟩
    · exact isClosed_univ
  have hslater := graphRef2_hasLinearSlaterCQ edges hx_int
  have hopt2 : IsLinearPrimalOptimal (graphRef2X X) (graphRef2F h ω w) (graphRef2A d edges) 0
      xzOpt := by
    rw [graphRef2_isLinearPrimalOptimal_iff]
    refine ⟨fun e ↦ by simp [xzOpt], ?_⟩
    have hv : graphRef2V xzOpt = xOpt := funext (graphRef2V_pack _ _)
    rw [hv]; exact hopt
  have hstrong2 := graphRef2_hasStrongConvexObjectives hstrong hω hw
  have hxz0_mem : ∀ i : Fin (V + p), xz₀ i ∈ graphRef2X X i := by
    rw [mem_graphRef2X_iff]
    intro v
    have heq : graphRef2V xz₀ v = x₀ v := graphRef2V_pack _ _ _
    rw [heq]; exact hx₀ v
  obtain ⟨lamStar, hsaddle, hconv⟩ := asyncPCPM_sublinear_convergence_of_hasLinearSlaterCQ
    hX_cl2 hstrong2 hslater hopt2 hnd hρ hstep xz₀ hxz0_mem lam₀
  refine ⟨lamStar, hsaddle, fun K hK ↦ ?_⟩
  obtain ⟨hm, hr, hg⟩ := hconv K hK
  rw [asyncSublinearC1_def, asyncSublinearC0_def] at hr
  rw [asyncSublinearC1_def, asyncSublinearC2_def, asyncSublinearC0_def] at hg
  have hopt_sum :
      (∑ i : Fin (V + p), graphRef2F h ω w i (xzOpt i)) = graphObj h ω w edges xOpt := by
    rw [graphRef2F_sum, graphObj_def]
    have hV : (∑ v : Fin V, h v (graphRef2V xzOpt v)) = ∑ v : Fin V, h v (xOpt v) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_; simp [xzOpt]
    have hE : (∑ e : Fin p, w e * ‖graphRef2Z xzOpt e‖ ^ 2) =
        ∑ e : Fin p, w e * ‖xOpt (edges e).1 - xOpt (edges e).2‖ ^ 2 := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_; simp [xzOpt]
    rw [hV, hE]
  rw [hopt_sum] at hg
  exact ⟨hm, hr, hg⟩

end Reformulation2

end Papers.arxiv_2103_13560
