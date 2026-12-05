module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jessica K. Thompson, Ojas Parekh, Kunal
   Marwaha, "An explicit vector algorithm for high-girth MaxCut", arXiv:2108.12477,
   https://arxiv.org/abs/2108.12477, DOI: https://doi.org/10.1137/1.9781611977066.17. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxCut.GoemansWilliamson
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Vector Algorithm for High-Girth MaxCut: Core Definitions

Core mathematical objects for the formalization of Jessica K. Thompson, Ojas Parekh, and
Kunal Marwaha, *"An explicit vector algorithm for high-girth MaxCut"* (`arXiv:2108.12477`).

## Main definitions

* `Papers.arxiv_2108_12477.graphEdgeEnds`, `graphCutSize`, `graphSdpValue`, `graphExpectedCut`:
  unweighted MaxCut cut size, SDP relaxation value, and Goemans–Williamson expected hyperplane-cut
  size on a finite `SimpleGraph V`, built directly on `Cslib.Algorithms.Lean.MaxCut`.
* `Papers.arxiv_2108_12477.paramA`, `paramB`, `matrixA`, `matrixB`: the off-diagonal weights
  `a = 1 / √d`, `b = √(d - 1) / d` and the `k × k` symmetric tridiagonal matrices `A_k` and `B_k`
  of Section 2 (`main.tex`, lines 317–356).
* `Papers.arxiv_2108_12477.sigma`, `closedFormVec`, `closedFormInner`, `pathBoundInner`: the
  minimum eigenvalue `σ_{d,k} = λ_min(A_k)`, the closed-form path eigenvector `w` of `B_k`, its
  Rayleigh quotient `wᵀ A_k w`, and the upper bound `-(2 √(d - 1) / d) cos(π / (k + 1))`.
* `Papers.arxiv_2108_12477.betaToAlpha`, `explicitVec`, `explicitVecFromBeta`, `carlsonVec`:
  the distance-dependent explicit vector assignments of Sections 1.1 and 2.
* `Papers.arxiv_2108_12477.relativeExpectation`, `lyonsRelativeExpectation`,
  `explicitCutFraction`, `closedFormCutFraction`, `lyonsCutFraction`: performance comparison
  quantities of Section 4 (`main.tex`, lines 417–431).
-/

public section

open MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped RealInnerProductSpace

namespace Papers.arxiv_2108_12477

/-! ### Graph MaxCut interface via `Cslib.Algorithms.Lean.MaxCut` -/

/-- Canonical choice of ordered endpoints for each undirected edge of `G`, used to interface
`SimpleGraph V` with `Cslib.Algorithms.Lean.MaxCut`. All cut, SDP, and rounding quantities are
independent of edge orientation. -/
noncomputable def graphEdgeEnds {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset → V × V :=
  fun e ↦ e.1.out

/-- The unweighted cut size of a vertex bipartition `side : V → Bool` on a finite simple graph `G`:
the number of edges of `G` whose endpoints lie on opposite sides of the cut. -/
noncomputable def graphCutSize {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (side : V → Bool) : ℝ :=
  Cslib.Algorithms.Lean.MaxCut.cutValue (graphEdgeEnds G) (fun _ ↦ 1) side

/-- The unweighted MaxCut SDP objective `∑ e ∈ E, (1 - ⟪v i, v j⟫) / 2` on a finite simple graph
`G`. -/
noncomputable def graphSdpValue {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v : V → F) : ℝ :=
  Cslib.Algorithms.Lean.MaxCut.sdpValue (graphEdgeEnds G) (fun _ ↦ 1) v

/-- Expected cut size `E[W]` obtained by applying Goemans–Williamson random-hyperplane rounding
under `ProbabilityTheory.stdGaussian F` to a vector assignment `v : V → F` on `G`. -/
noncomputable def graphExpectedCut {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [FiniteDimensional ℝ F]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v : V → F) : ℝ :=
  ∫ r, graphCutSize G (Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r) ∂stdGaussian F

/-- Boolean indicator of whether an undirected edge `e : Sym2 V` crosses the cut
`side : V → Bool`. -/
def isCutEdgeBool {V : Type*} (side : V → Bool) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v ↦ side u != side v, fun _ _ ↦ bne_comm⟩

/-- Whether an undirected edge `e : Sym2 V` crosses the cut `side : V → Bool`. -/
def isCutEdge {V : Type*} (side : V → Bool) (e : Sym2 V) : Prop :=
  isCutEdgeBool side e = true

instance instDecidablePredIsCutEdge {V : Type*} (side : V → Bool) :
    DecidablePred (isCutEdge side) :=
  fun e ↦ inferInstanceAs (Decidable (isCutEdgeBool side e = true))

@[simp]
theorem isCutEdge_mk {V : Type*} (side : V → Bool) (u v : V) :
    isCutEdge side s(u, v) ↔ side u ≠ side v := by
  simp [isCutEdge, isCutEdgeBool]

/-- `graphEdgeEnds G e` always yields an adjacent pair of vertices in `G`. -/
theorem adj_graphEdgeEnds {V : Type*} {G : SimpleGraph V} [Fintype G.edgeSet]
    (e : G.edgeFinset) : G.Adj (graphEdgeEnds G e).1 (graphEdgeEnds G e).2 := by
  have he : e.1 ∈ G.edgeSet := mem_edgeFinset.mp e.2
  have hout : s((graphEdgeEnds G e).1, (graphEdgeEnds G e).2) = e.1 := Quot.out_eq e.1
  rw [← hout] at he
  exact he

/-- `graphCutSize G side` equals the exact cardinality of `{e ∈ G.edgeFinset | isCutEdge side e}`,
confirming orientation independence. -/
theorem graphCutSize_eq_card_filter {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (side : V → Bool) :
    graphCutSize G side = ((G.edgeFinset.filter (isCutEdge side)).card : ℝ) := by
  unfold graphCutSize Cslib.Algorithms.Lean.MaxCut.cutValue
  have hcond : ∀ e : G.edgeFinset,
      (side (graphEdgeEnds G e).1 ≠ side (graphEdgeEnds G e).2) ↔ isCutEdge side e.1 := by
    intro e
    have hout : s((graphEdgeEnds G e).1, (graphEdgeEnds G e).2) = e.1 := Quot.out_eq e.1
    rw [← hout, isCutEdge_mk]
  calc
    (∑ e : G.edgeFinset,
        if side (graphEdgeEnds G e).1 ≠ side (graphEdgeEnds G e).2 then (1 : ℝ) else 0)
      = ∑ e : G.edgeFinset, if isCutEdge side e.1 then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          simp only [hcond e]
    _ = ∑ e ∈ G.edgeFinset, if isCutEdge side e then (1 : ℝ) else 0 := by
          exact Finset.sum_coe_sort G.edgeFinset (fun e ↦ if isCutEdge side e then (1 : ℝ) else 0)
    _ = ((G.edgeFinset.filter (isCutEdge side)).card : ℝ) := by
          rw [Finset.sum_boole]

/-- `graphExpectedCut` evaluates to `(1 / π) * ∑ e ∈ E, arccos ⟪v i, v j⟫` for any unit-vector
assignment `v` (Goemans–Williamson Theorem 3.1 via `Cslib.Algorithms.Lean.MaxCut`). -/
theorem graphExpectedCut_eq_sum_arccos {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (G : SimpleGraph V) [Fintype G.edgeSet] {v : V → F} (hv : ∀ i, ‖v i‖ = 1) :
    graphExpectedCut G v =
      ∑ e : G.edgeFinset, arccos ⟪v (graphEdgeEnds G e).1, v (graphEdgeEnds G e).2⟫ / π := by
  unfold graphExpectedCut graphCutSize
  simpa only [one_mul] using
    Cslib.Algorithms.Lean.MaxCut.integral_cutValue_hyperplaneSide (graphEdgeEnds G)
      (fun _ ↦ (1 : ℝ)) hv

/-- If every adjacent pair of vertices has the same inner product `c`, then Goemans–Williamson
hyperplane rounding produces expected cut size `(m / π) * arccos c`. -/
theorem graphExpectedCut_eq_of_const_inner {V F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (G : SimpleGraph V) [Fintype G.edgeSet] {v : V → F} (hv : ∀ i, ‖v i‖ = 1) {c : ℝ}
    (hconst : ∀ u w, G.Adj u w → ⟪v u, v w⟫ = c) :
    graphExpectedCut G v = (G.edgeFinset.card : ℝ) / π * arccos c := by
  rw [graphExpectedCut_eq_sum_arccos G hv]
  have hterm : ∀ e : G.edgeFinset,
      arccos ⟪v (graphEdgeEnds G e).1, v (graphEdgeEnds G e).2⟫ / π = arccos c / π := fun e ↦ by
    rw [hconst _ _ (adj_graphEdgeEnds e)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  ring

/-- Existence of a deterministic edge cut achieving at least the Goemans–Williamson expected cut
size. -/
theorem exists_graphCutSize_ge_expectedCut {V F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v : V → F) :
    ∃ side : V → Bool, graphExpectedCut G v ≤ graphCutSize G side := by
  obtain ⟨r, hr⟩ := MeasureTheory.exists_integral_le
    (Cslib.Algorithms.Lean.MaxCut.integrable_cutValue_hyperplaneSide
      (graphEdgeEnds G) (fun _ ↦ (1 : ℝ)) v (stdGaussian F))
  exact ⟨Cslib.Algorithms.Lean.MaxCut.hyperplaneSide v r, hr⟩

/-! ### Matrices `A_k`, `B_k`, minimum eigenvalue `σ_{d,k}`, and closed-form vector `w` -/

/-- The `(0, 1)` off-diagonal entry `a = 1 / √d` of the tridiagonal matrix `A_k`
(`main.tex`, line 323). -/
noncomputable def paramA (d : ℕ) : ℝ :=
  1 / √(d : ℝ)

/-- The remaining off-diagonal entry `b = √(d - 1) / d` of `A_k` and `B_k`
(`main.tex`, line 323). -/
noncomputable def paramB (d : ℕ) : ℝ :=
  √((d : ℝ) - 1) / (d : ℝ)

/-- Formula for `paramA`. -/
theorem paramA_eq (d : ℕ) : paramA d = 1 / √(d : ℝ) := by rfl

/-- Formula for `paramB`. -/
theorem paramB_eq (d : ℕ) : paramB d = √((d : ℝ) - 1) / (d : ℝ) := by rfl

/-- Positivity of `paramA d` for `1 ≤ d`. -/
theorem paramA_pos {d : ℕ} (hd : 1 ≤ d) : 0 < paramA d := by
  rw [paramA_eq]
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

/-- Positivity of `paramB d` for `2 ≤ d`. -/
theorem paramB_pos {d : ℕ} (hd : 2 ≤ d) : 0 < paramB d := by
  rw [paramB_eq]
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd0 : (0 : ℝ) < d := by linarith
  positivity

/-- Strict inequality `paramB d < paramA d` for `1 ≤ d`. -/
theorem paramB_lt_paramA {d : ℕ} (hd : 1 ≤ d) : paramB d < paramA d := by
  rw [paramA_eq, paramB_eq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hsqrt_lt : √((d : ℝ) - 1) < √(d : ℝ) := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1 : 1 / √(d : ℝ) = √(d : ℝ) / (d : ℝ) := by
    rw [div_eq_div_iff (Real.sqrt_ne_zero'.mpr hd_pos) hd_pos.ne', one_mul,
      Real.mul_self_sqrt hd_pos.le]
  rw [h1]
  exact div_lt_div_of_pos_right hsqrt_lt hd_pos

/-- Upper bound `2 * paramB d ≤ 1` for all `d ≥ 1`. -/
theorem two_mul_paramB_le_one {d : ℕ} (hd : 1 ≤ d) : 2 * paramB d ≤ 1 := by
  rw [paramB_eq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  rw [mul_div_assoc', div_le_one hd_pos]
  have hsq : (2 * √((d : ℝ) - 1)) ^ 2 ≤ (d : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    nlinarith [sq_nonneg ((d : ℝ) - 2)]
  nlinarith [Real.sqrt_nonneg ((d : ℝ) - 1)]

/-- The `k × k` symmetric weighted-path matrix `A_k` (`main.tex`, lines 317–323), whose
`(0, 1)` and `(1, 0)` entries equal `a = 1 / √d` and whose other adjacent entries equal
`b = √(d - 1) / d`. -/
noncomputable def matrixA (d k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then paramA d
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then paramB d
    else 0

/-- Entry formula for `matrixA`. -/
theorem matrixA_apply (d k : ℕ) (i j : Fin k) :
    matrixA d k i j =
      if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) then paramA d
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then paramB d
      else 0 := by rfl

/-- The `k × k` hollow tridiagonal Toeplitz matrix `B_k = b • (pathGraph k).adjMatrix ℝ`
(`main.tex`, lines 350–356). -/
noncomputable def matrixB (d k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  paramB d • (pathGraph k).adjMatrix ℝ

/-- Entry formula for `matrixB`. -/
theorem matrixB_apply (d k : ℕ) (i j : Fin k) :
    matrixB d k i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then paramB d else 0 := by
  simp only [matrixB, Matrix.smul_apply, smul_eq_mul, adjMatrix_apply, pathGraph_adj]
  split_ifs <;> ring

/-- `matrixA d k` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_matrixA (d k : ℕ) : (matrixA d k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, matrixA_apply]
  by_cases h1 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0)
  · have h1' : (j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0) := by omega
    simp [h1, h1']
  · have h1' : ¬ ((j.1 = 0 ∧ i.1 = 1) ∨ (j.1 = 1 ∧ i.1 = 0)) := by omega
    by_cases h2 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · have h2' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by omega
      simp [h1, h1', h2, h2']
    · have h2' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by omega
      simp [h1, h1', h2, h2']

/-- `matrixB d k` is real symmetric (`Matrix.IsHermitian`). -/
theorem isHermitian_matrixB (d k : ℕ) : (matrixB d k).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, matrixB_apply]
  by_cases h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  · have h' : j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by omega
    simp [h, h']
  · have h' : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by omega
    simp [h, h']

/-- The minimum eigenvalue `σ_{d,k} = λ_min(A_k)` of `matrixA d k` (for `k = 0`, defaults to `0`).
-/
noncomputable def sigma (d k : ℕ) : ℝ :=
  if hk : 0 < k then
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    Finset.univ.inf' Finset.univ_nonempty (isHermitian_matrixA d k).eigenvalues
  else 0

/-- Evaluation of `sigma d k` when `0 < k`. -/
theorem sigma_eq_inf' {d k : ℕ} (hk : 0 < k) :
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    sigma d k = Finset.univ.inf' Finset.univ_nonempty (isHermitian_matrixA d k).eigenvalues := by
  simp [sigma, hk]

/-- The explicit closed-form unit eigenvector `w` of `B_k` associated with its minimum eigenvalue,
with `ℓ`-th coordinate `√(2 / (k + 1)) * sin ((ℓ + 1) k π / (k + 1))` (`main.tex`, line 345). -/
noncomputable def closedFormVec (k : ℕ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun ℓ : Fin k ↦
    √(2 / ((k : ℝ) + 1)) * sin (((ℓ.1 : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1))

/-- Coordinate evaluation of `closedFormVec`. -/
theorem closedFormVec_apply (k : ℕ) (ℓ : Fin k) :
    closedFormVec k ℓ =
      √(2 / ((k : ℝ) + 1)) * sin (((ℓ.1 : ℝ) + 1) * (k : ℝ) * π / ((k : ℝ) + 1)) := by rfl

/-- The closed-form upper bound on `σ_{d,k}` obtained from `wᵀ A_k w` in Theorem 1
(`main.tex`, lines 335–338). -/
noncomputable def closedFormInner (d k : ℕ) : ℝ :=
  (-2 * √((d : ℝ) - 1) / (d : ℝ)) *
    (cos (π / ((k : ℝ) + 1)) +
      (√((d : ℝ) / ((d : ℝ) - 1)) - 1) * (2 / ((k : ℝ) + 1)) *
        sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1)))

/-- Formula for `closedFormInner`. -/
theorem closedFormInner_eq (d k : ℕ) :
    closedFormInner d k =
      (-2 * √((d : ℝ) - 1) / (d : ℝ)) *
        (cos (π / ((k : ℝ) + 1)) +
          (√((d : ℝ) / ((d : ℝ) - 1)) - 1) * (2 / ((k : ℝ) + 1)) *
            sin (π / ((k : ℝ) + 1)) * sin (2 * π / ((k : ℝ) + 1))) := by rfl

/-- The weaker path-eigenvalue upper bound `-(2 √(d - 1) / d) cos(π / (k + 1))` in Theorem 1
(`main.tex`, lines 339–340). -/
noncomputable def pathBoundInner (d k : ℕ) : ℝ :=
  (-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1))

/-- Formula for `pathBoundInner`. -/
theorem pathBoundInner_eq (d k : ℕ) :
    pathBoundInner d k = (-2 * √((d : ℝ) - 1) / (d : ℝ)) * cos (π / ((k : ℝ) + 1)) := by rfl

/-! ### Explicit distance-dependent vector assignments (Sections 1.1 and 2) -/

/-- Rescaling from `β : Fin k → ℝ` to distance weights `α : Fin k → ℝ` (`main.tex`, lines 311–315):
`α_0 = β_0` and `α_ℓ = β_ℓ / √(d (d - 1)^(ℓ - 1))` for `ℓ ≥ 1`. -/
noncomputable def betaToAlpha (d k : ℕ) (β : Fin k → ℝ) : Fin k → ℝ :=
  fun ℓ ↦
    if ℓ.1 = 0 then β ℓ
    else β ℓ / √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1))

/-- Coordinate evaluation of `betaToAlpha`. -/
theorem betaToAlpha_apply (d k : ℕ) (β : Fin k → ℝ) (ℓ : Fin k) :
    betaToAlpha d k β ℓ =
      if ℓ.1 = 0 then β ℓ
      else β ℓ / √((d : ℝ) * ((d : ℝ) - 1) ^ (ℓ.1 - 1)) := by rfl

/-- The explicit distance-dependent vector assignment `v_i ∈ ℝ^V` defined by `v_{ij} = α_ℓ` when
`G.edist i j = ℓ < k` and `0` otherwise (`main.tex`, lines 292–299). Using `G.edist` rather than
`G.dist` ensures unreachable vertex pairs in disconnected graphs receive entry `0`. -/
noncomputable def explicitVec {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (α : Fin k → ℝ) (i : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun j : V ↦
    match G.edist i j with
    | ⊤ => 0
    | (ℓ : ℕ) => if h : ℓ < k then α ⟨ℓ, h⟩ else 0

/-- Coordinate evaluation of `explicitVec`. -/
theorem explicitVec_apply {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (α : Fin k → ℝ) (i j : V) :
    explicitVec G k α i j =
      match G.edist i j with
      | ⊤ => 0
      | (ℓ : ℕ) => if h : ℓ < k then α ⟨ℓ, h⟩ else 0 := by rfl

/-- Explicit vector assignment parametrized directly by `β : Fin k → ℝ` via `betaToAlpha`. -/
noncomputable def explicitVecFromBeta {V : Type*} (G : SimpleGraph V) (d k : ℕ)
    (β : Fin k → ℝ) : V → EuclideanSpace ℝ V :=
  explicitVec G k (betaToAlpha d k β)

/-- Evaluation of `explicitVecFromBeta`. -/
theorem explicitVecFromBeta_eq {V : Type*} (G : SimpleGraph V) (d k : ℕ)
    (β : Fin k → ℝ) (i : V) :
    explicitVecFromBeta G d k β i = explicitVec G k (betaToAlpha d k β) i := by rfl

/-- The motivating triangle-free vector assignment of Carlson et al. (2020) from Section 1.1
(`main.tex`, lines 268–273): `1 / √2` on the diagonal, `-1 / √(2d)` on edges, and `0` otherwise. -/
noncomputable def carlsonVec {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (i : V) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun j : V ↦
    if i = j then 1 / √2
    else if G.Adj i j then -1 / √(2 * (d : ℝ))
    else 0

/-- Coordinate evaluation of `carlsonVec`. -/
theorem carlsonVec_apply {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (d : ℕ) (i j : V) :
    carlsonVec G d i j =
      if i = j then 1 / √2
      else if G.Adj i j then -1 / √(2 * (d : ℝ))
      else 0 := by rfl

/-! ### Performance comparison quantities (Section 4) -/

/-- Relative expectation `ξ = σ / (-2 b)` corresponding to edge inner product `σ = -2 b ξ`
(`main.tex`, lines 418–422). -/
noncomputable def relativeExpectation (d : ℕ) (σ : ℝ) : ℝ :=
  σ / (-2 * paramB d)

/-- Formula for `relativeExpectation`. -/
theorem relativeExpectation_eq (d : ℕ) (σ : ℝ) :
    relativeExpectation d σ = σ / (-2 * paramB d) := by rfl

/-- Relative expectation `ξ_L = (1 + (d - 1) / (d (k - 1)))⁻¹` of the algorithm of Lyons (2017)
(`main.tex`, line 430). -/
noncomputable def lyonsRelativeExpectation (d k : ℕ) : ℝ :=
  (1 + ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) - 1)))⁻¹

/-- Formula for `lyonsRelativeExpectation`. -/
theorem lyonsRelativeExpectation_eq_inv (d k : ℕ) :
    lyonsRelativeExpectation d k = (1 + ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) - 1)))⁻¹ := by rfl

/-- Expected cut fraction `(1 / π) arccos(σ_{d,k})` of the optimal explicit vector solution. -/
noncomputable def explicitCutFraction (d k : ℕ) : ℝ :=
  arccos (sigma d k) / π

/-- Formula for `explicitCutFraction`. -/
theorem explicitCutFraction_eq (d k : ℕ) :
    explicitCutFraction d k = arccos (sigma d k) / π := by rfl

/-- Expected cut fraction `(1 / π) arccos(wᵀ A_k w)` of the closed-form explicit vector solution.
-/
noncomputable def closedFormCutFraction (d k : ℕ) : ℝ :=
  arccos (closedFormInner d k) / π

/-- Formula for `closedFormCutFraction`. -/
theorem closedFormCutFraction_eq (d k : ℕ) :
    closedFormCutFraction d k = arccos (closedFormInner d k) / π := by rfl

/-- Expected cut fraction `(1 / π) arccos(-2 b ξ_L)` of the algorithm of Lyons (2017)
(`main.tex`, lines 419, 430). -/
noncomputable def lyonsCutFraction (d k : ℕ) : ℝ :=
  arccos (-2 * paramB d * lyonsRelativeExpectation d k) / π

/-- Formula for `lyonsCutFraction`. -/
theorem lyonsCutFraction_eq (d k : ℕ) :
    lyonsCutFraction d k = arccos (-2 * paramB d * lyonsRelativeExpectation d k) / π := by rfl

end Papers.arxiv_2108_12477
