module

public import Papers.arxiv_2108_12142.LyapunovAccuracy

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gehui Xu, Guanpu Chen, Hongsheng Qi,
   Yiguang Hong, "Efficient algorithm for approximating Nash equilibrium of distributed
   aggregative games", arXiv:2108.12142, https://arxiv.org/abs/2108.12142. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Section 6.1 Concrete Witness: 4-Player Cournot Ellipsoid Ring Game

Formalizes the exact 4-player Nash–Cournot aggregative game over the 4-node directed ring graph
from Section 6.1 of `arXiv:2108.12142` (`eps_NE.tex`), verifying every standing
assumption, parameter, gain condition, inscribed-polytope approximation bound, Lyapunov
certificate, global exponential convergence trajectory, and Theorem 2 outer-ball perturbed-system
accuracy inside `namespace Papers.arxiv_2108_12142` under standard Lean axioms:

1. **4-node directed ring graph (`1 → 2 → 3 → 4 → 1`)**: `directedRing4`, nonnegativity,
   weight balance, strong connectivity, and exact spectral gap
   `directedRing4.outLaplacianSymGap = 1`.
2. **Elliptical action sets $\Omega_i = \mathbf{E}_{4,3}(0, 0)$ and inscribed diamond polytope**:
   `cournot4Axes`, `cournot4Omega`, `cournot4DiamondVertices`, `cournot4Diamond`,
   `cournot4ApproxSet`, boundary inscription `cournot4Diamond_isInscribedPolytope`, and
   quantitative Hausdorff distance bound
   `Metric.hausdorffDist cournot4Diamond (aggEllipsoid 0 cournot4Axes) ≤ 6 / 5`.
3. **Section 6.1 Cournot payoff, extended map, pseudo-gradient, Standing Assumption 1, and gain
   condition**: `cournot4Ones`, `cournot4PayoffFn`, `cournot4AggMap`, exact closed
   forms for `aggExtendedMapCoord` and `aggPseudoGrad`, `cournot4_isAggGameAssumption` with
   `κ = 1`, `c₁ = 401 / 400`, `c₂ = 1 / 100`, `c₃ = 1`, `ς_i = 20`, and `cournot4_aggGainCondition`
   with `β₁ = 1 / 10`, `β₂ = 1`.
4. **Joint non-vacuity instantiation**: `cournot4_joint_main_theorems_witness` and
   `cournot4_theorem2_witness`, simultaneously instantiating exact and approximate Nash equilibrium
   uniqueness, quantitative Theorem `\label{t1}` $\varepsilon$-Nash approximation, explicit smooth
   weighted quadratic Lyapunov certificate, global `HasDerivAt` trajectory existence from `(0, 0)`,
   global exponential convergence to `(x*(D), 1_4 ⊗ Q(x*(D)))`, ellipsoid outer-ball support
   `ν_i = 3 / 16`, perturbation bound `\label{e24}`, perturbed ultimate boundedness `\label{l7}`,
   and Theorem `\label{t2}` $\varepsilon$-Nash accuracy.

## Main declarations

- `directedRing4`, `directedRing4_def`, `directedRing4_apply`,
  `directedRing4_isNonnegWeightMatrix`, `directedRing4_isWeightBalanced`,
  `directedRing4_isStronglyConnected`, `directedRing4_symOutLaplacianGap_eq`.
- `cournot4Axes`, `cournot4Axes_def`, `cournot4Axes_zero`, `cournot4Axes_one`,
  `cournot4Omega`, `cournot4Omega_def`, `cournot4Omega_apply`, `mem_cournot4Ellipsoid_iff`,
  `cournot4_norm_le_of_mem_ellipsoid`, `cournot4DiamondVertices`, `cournot4DiamondVertices_def`,
  `cournot4Diamond`, `cournot4Diamond_def`, `cournot4ApproxSet`, `cournot4ApproxSet_def`,
  `cournot4ApproxSet_apply`, `cournot4Diamond_isInscribedPolytope`, `cournot4Diamond_subset`,
  `cournot4Diamond_nonempty`, `cournot4Diamond_isCompact`, `cournot4Diamond_convex`,
  `cournot4Diamond_hausdorffDist_le`.
- `cournot4Ones`, `cournot4Ones_def`, `cournot4Ones_zero`, `cournot4Ones_one`,
  `cournot4PayoffFn`, `cournot4PayoffFn_def`, `cournot4AggMap`, `cournot4AggMap_def`,
  `cournot4AggMap_apply`, `cournot4PayoffFn_eq`, `cournot4_aggExtendedMapCoord_eq`,
  `cournot4_aggPseudoGrad_apply`, `cournot4_isAggGameAssumption`, `cournot4_aggGainCondition`.
- `cournot4_joint_main_theorems_witness`, `cournot4_theorem2_witness`.

## Source correspondence

Anchored to `eps_NE.tex` (`arXiv:2108.12142`, Section 6.1):
- Section 6.1 ring network `1 → 2 → 3 → 4 → 1`: `directedRing4`,
  `directedRing4_isNonnegWeightMatrix`, `directedRing4_isWeightBalanced`,
  `directedRing4_isStronglyConnected`, `directedRing4_symOutLaplacianGap_eq`.
- Section 6.1 elliptical action sets $\Omega_i = \mathbf{E}_{4,3}(0, 0)$ and inscribed polytope:
  `cournot4Axes`, `cournot4Omega`, `cournot4DiamondVertices`, `cournot4Diamond`,
  `cournot4ApproxSet`, `cournot4Diamond_isInscribedPolytope`, `cournot4Diamond_hausdorffDist_le`.
- Equation `(\ref{51})` and Section 6.1 Assumption 1 / gain parameters (`κ = 1`, `c₁ = 1.0025`,
  `c₂ = 0.01`, `c₃ = 1`, `β₁ = 0.1`, `β₂ = 1`): `cournot4Ones`, `cournot4PayoffFn`,
  `cournot4AggMap`, `cournot4_isAggGameAssumption`, `cournot4_aggGainCondition`,
  `cournot4_joint_main_theorems_witness`, `cournot4_theorem2_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12142

open Filter Set Topology
open scoped ContDiff Matrix Polynomial RealInnerProductSpace

/-! ### 1. 4-Node Directed Ring Graph (`1 → 2 → 3 → 4 → 1`) -/

section DirectedRing4

/-- Adjacency matrix of the 4-node directed ring graph `0 → 1 → 2 → 3 → 0` (`1 → 2 → 3 → 4 → 1`
in 1-based indexing) under `(j, i) ∈ E ⇒ a_{ij} > 0` from Section 6.1. -/
def directedRing4 : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if i = j + 1 then 1 else 0

/-- Definitional unfolding of `directedRing4`. -/
theorem directedRing4_def :
    directedRing4 = Matrix.of fun i j ↦ if i = j + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `directedRing4`. -/
@[simp, grind =]
theorem directedRing4_apply (i j : Fin 4) :
    directedRing4 i j = if i = j + 1 then 1 else 0 := by rfl

/-- `directedRing4` is a nonnegative weight matrix. -/
theorem directedRing4_isNonnegWeightMatrix : directedRing4.IsNonnegWeightMatrix := by
  intro i j
  simp only [directedRing4_apply]
  split_ifs <;> norm_num

/-- `directedRing4` is weight-balanced (every vertex has out-degree and in-degree `1`). -/
theorem directedRing4_isWeightBalanced : directedRing4.IsWeightBalanced := by
  intro i
  rw [Matrix.outWeight_def, Matrix.inWeight_def, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> simp

/-- `directedRing4` is strongly connected. -/
theorem directedRing4_isStronglyConnected : directedRing4.IsStronglyConnected := by
  have h10 : directedRing4.supportDigraph.Adj 1 0 := by simp [Matrix.supportDigraph_adj]
  have h21 : directedRing4.supportDigraph.Adj 2 1 := by simp [Matrix.supportDigraph_adj]
  have h32 : directedRing4.supportDigraph.Adj 3 2 := by simp [Matrix.supportDigraph_adj]
  have h03 : directedRing4.supportDigraph.Adj 0 3 := by simp [Matrix.supportDigraph_adj]
  intro i j
  fin_cases i <;> fin_cases j
  exacts [.refl, .tail (.tail (.single h03) h32) h21, .tail (.single h03) h32, .single h03,
    .single h10, .refl, .tail (.tail (.single h10) h03) h32, .tail (.single h10) h03,
    .tail (.single h21) h10, .single h21, .refl, .tail (.tail (.single h21) h10) h03,
    .tail (.tail (.single h32) h21) h10, .tail (.single h32) h21, .single h32, .refl]

/-- The 4-node directed ring graph `directedRing4` has exact symmetric out-Laplacian spectral
gap `1`. -/
theorem directedRing4_symOutLaplacianGap_eq : directedRing4.outLaplacianSymGap = 1 := by
  let C4 : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of
      ![![(1 : ℝ), -(2 : ℝ)⁻¹, 0, -(2 : ℝ)⁻¹],
        ![-(2 : ℝ)⁻¹, 1, -(2 : ℝ)⁻¹, 0],
        ![0, -(2 : ℝ)⁻¹, 1, -(2 : ℝ)⁻¹],
        ![-(2 : ℝ)⁻¹, 0, -(2 : ℝ)⁻¹, 1]]
  have hwt : ∀ i : Fin 4, directedRing4.outWeight i = 1 := fun i ↦ by
    rw [Matrix.outWeight_def, Fin.sum_univ_four]
    fin_cases i <;> simp
  have hsym_eq : directedRing4.symOutLaplacian = C4 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C4, Matrix.symOutLaplacian_apply, hwt]
  have hchar :
      directedRing4.symOutLaplacian.charpoly =
        Polynomial.X * (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 *
          (Polynomial.X - Polynomial.C (2 : ℝ)) := by
    rw [hsym_eq, Matrix.charpoly]
    have hcm : ∀ i j : Fin 4,
        C4.charmatrix i j =
          if i = j then Polynomial.X - Polynomial.C (1 : ℝ)
          else if j = i + 1 ∨ i = j + 1 then Polynomial.C (2 : ℝ)⁻¹
          else 0 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [C4, Matrix.charmatrix]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have ht2 : (-1 : ℝ[X]) ^ (2 : Fin 4).val * C4.charmatrix 0 2 *
        (C4.charmatrix.submatrix Fin.succ (Fin.succAbove 2)).det = 0 := by
      have h02 : C4.charmatrix 0 2 = 0 := by rw [hcm]; simp
      rw [h02, mul_zero, zero_mul]
    rw [ht2, add_zero]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_one_mul,
      show (-1 : ℝ[X]) ^ (3 : Fin 4).val = -1 from by norm_num,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      show (2 : Fin 3).succ = (3 : Fin 4) from rfl,
      show Fin.succAbove (0 : Fin 4) 0 = 1 from rfl,
      show Fin.succAbove (0 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (0 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (1 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (1 : Fin 4) 1 = 2 from rfl,
      show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl,
      show Fin.succAbove (3 : Fin 4) 0 = 0 from rfl,
      show Fin.succAbove (3 : Fin 4) 1 = 1 from rfl,
      show Fin.succAbove (3 : Fin 4) 2 = 2 from rfl]
    simp only [hcm, Fin.isValue, Fin.reduceEq, Fin.reduceAdd, ↓reduceIte, or_true,
      or_false, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    have hp : ∀ x : ℝ[X], ∀ u : ℝ,
        (x - Polynomial.C (2 * u)) *
          ((x - Polynomial.C (2 * u)) * (x - Polynomial.C (2 * u)) * (x - Polynomial.C (2 * u)) -
            (x - Polynomial.C (2 * u)) * Polynomial.C u * Polynomial.C u -
            Polynomial.C u * Polynomial.C u * (x - Polynomial.C (2 * u))) +
        -Polynomial.C u *
          (Polynomial.C u * (x - Polynomial.C (2 * u)) * (x - Polynomial.C (2 * u)) -
            Polynomial.C u * Polynomial.C u * Polynomial.C u +
            Polynomial.C u * Polynomial.C u * Polynomial.C u) +
        -Polynomial.C u *
          (Polynomial.C u * Polynomial.C u * Polynomial.C u +
            (x - Polynomial.C (2 * u)) * (x - Polynomial.C (2 * u)) * Polynomial.C u -
            Polynomial.C u * Polynomial.C u * Polynomial.C u) =
        x * (x - Polynomial.C (2 * u)) ^ 2 * (x - Polynomial.C (4 * u)) := fun x u ↦ by
      simp only [Polynomial.C_mul, Polynomial.C_ofNat]
      ring
    simpa only [show (2 : ℝ) * (2 : ℝ)⁻¹ = 1 by norm_num,
      show (4 : ℝ) * (2 : ℝ)⁻¹ = 2 by norm_num] using hp Polynomial.X (2 : ℝ)⁻¹
  have hroots :
      directedRing4.symOutLaplacian.charpoly.roots = {(2 : ℝ), 1, 1, 0} := by
    have hX1 : Polynomial.X - Polynomial.C (1 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hX2 : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [hchar, sq, mul_assoc, mul_assoc, Polynomial.roots_mul, Polynomial.roots_mul,
      Polynomial.roots_mul]
    · simp only [Polynomial.roots_X, Polynomial.roots_X_sub_C]
      change 0 ::ₘ 1 ::ₘ 1 ::ₘ {(2 : ℝ)} = (2 : ℝ) ::ₘ 1 ::ₘ 1 ::ₘ {0}
      rw [Multiset.cons_swap (0 : ℝ) 1 (1 ::ₘ {2})]
      rw [show (1 : ℝ) ::ₘ 0 ::ₘ 1 ::ₘ {(2 : ℝ)} = 1 ::ₘ 1 ::ₘ 0 ::ₘ {(2 : ℝ)} from by
        congr 1; exact Multiset.cons_swap (0 : ℝ) 1 {2}]
      rw [show (1 : ℝ) ::ₘ 1 ::ₘ 0 ::ₘ {(2 : ℝ)} = 1 ::ₘ 1 ::ₘ (2 : ℝ) ::ₘ {0} from by
        congr 2; exact Multiset.cons_swap (0 : ℝ) 2 ∅]
      rw [show (1 : ℝ) ::ₘ 1 ::ₘ (2 : ℝ) ::ₘ {0} = 1 ::ₘ (2 : ℝ) ::ₘ 1 ::ₘ {0} from by
        congr 1; exact Multiset.cons_swap (1 : ℝ) 2 {0}]
      exact Multiset.cons_swap (1 : ℝ) 2 (1 ::ₘ {0})
    · exact mul_ne_zero hX1 hX2
    · exact mul_ne_zero hX1 (mul_ne_zero hX1 hX2)
    · exact mul_ne_zero Polynomial.X_ne_zero (mul_ne_zero hX1 (mul_ne_zero hX1 hX2))
  have hsort := directedRing4.isHermitian_symOutLaplacian.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots] at hsort
  have hlist :
      (({(2 : ℝ), 1, 1, 0} : Multiset ℝ).map RCLike.re).sort (· ≥ ·) =
        [(2 : ℝ), 1, 1, 0] := by
    have hmap : ({(2 : ℝ), 1, 1, 0} : Multiset ℝ).map RCLike.re =
        ([(2 : ℝ), 1, 1, 0] : List ℝ) := by
      simp [RCLike.re_to_real]
      rfl
    rw [hmap, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, decide_eq_true_eq]
    norm_num
  rw [hlist] at hsort
  have h2 : directedRing4.isHermitian_symOutLaplacian.eigenvalues₀ 2 = (1 : ℝ) := by
    have hget := congrArg (fun l : List ℝ ↦ l[2]?) hsort
    simp at hget
    exact hget.symm
  rw [Matrix.outLaplacianSymGap_def,
    dite_eq_left (by decide : 1 < Fintype.card (Fin 4)),
    Matrix.outLaplacianSymAscEig_apply]
  exact h2

end DirectedRing4

/-! ### 2. Elliptical Action Sets $\Omega_i = \mathbf{E}_{4,3}(0, 0)$ and Inscribed Diamond -/

section CournotGeometry

/-- Semiaxes `(4, 3)` of the Section 6.1 elliptical action set $\mathbf{E}_{4,3}(0, 0)$. -/
def cournot4Axes : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![4, 3]

/-- Definitional unfolding of `cournot4Axes`. -/
theorem cournot4Axes_def : cournot4Axes = WithLp.toLp 2 ![4, 3] := by rfl

/-- First semiaxis coordinate `cournot4Axes 0 = 4`. -/
@[simp, grind =]
theorem cournot4Axes_zero : cournot4Axes 0 = 4 := by rfl

/-- Second semiaxis coordinate `cournot4Axes 1 = 3`. -/
@[simp, grind =]
theorem cournot4Axes_one : cournot4Axes 1 = 3 := by rfl

/-- Player action sets $\Omega_i = \mathbf{E}_{4,3}(0, 0)$ for the 4-player Cournot game
(Section 6.1). -/
def cournot4Omega : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ aggEllipsoid 0 cournot4Axes

/-- Definitional unfolding of `cournot4Omega`. -/
theorem cournot4Omega_def : cournot4Omega = fun _ ↦ aggEllipsoid 0 cournot4Axes := by rfl

/-- Evaluation of `cournot4Omega` at player `i`. -/
@[simp, grind =]
theorem cournot4Omega_apply (i : Fin 4) : cournot4Omega i = aggEllipsoid 0 cournot4Axes := by rfl

/-- Membership characterization for `aggEllipsoid 0 cournot4Axes`. -/
theorem mem_cournot4Ellipsoid_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ aggEllipsoid 0 cournot4Axes ↔ (x 0) ^ 2 / 16 + (x 1) ^ 2 / 9 ≤ 1 := by
  rw [mem_aggEllipsoid_iff, Fin.sum_univ_two]
  simp only [PiLp.zero_apply, sub_zero, Fin.isValue, cournot4Axes_zero, cournot4Axes_one]
  norm_num

/-- Every point in $\mathbf{E}_{4,3}(0, 0)$ has Euclidean norm at most `4`. -/
theorem cournot4_norm_le_of_mem_ellipsoid {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ aggEllipsoid 0 cournot4Axes) : ‖x‖ ≤ 4 := by
  rw [mem_cournot4Ellipsoid_iff] at hx
  have hsq : ‖x‖ ^ 2 ≤ 16 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 1)]
  nlinarith [norm_nonneg x]

/-- The 4 axis vertices `(±4, 0)` and `(0, ±3)` of the diamond inscribed in
$\mathbf{E}_{4,3}(0, 0)$. -/
noncomputable def cournot4DiamondVertices : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0], WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![0, -3]}

/-- Definitional unfolding of `cournot4DiamondVertices`. -/
theorem cournot4DiamondVertices_def :
    cournot4DiamondVertices =
      {WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0],
        WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![0, -3]} := by rfl

/-- Inscribed 4-vertex diamond polytope inside $\mathbf{E}_{4,3}(0, 0)$. -/
noncomputable def cournot4Diamond : Set (EuclideanSpace ℝ (Fin 2)) :=
  convexHull ℝ (cournot4DiamondVertices : Set (EuclideanSpace ℝ (Fin 2)))

/-- Definitional unfolding of `cournot4Diamond`. -/
theorem cournot4Diamond_def :
    cournot4Diamond =
      convexHull ℝ (cournot4DiamondVertices : Set (EuclideanSpace ℝ (Fin 2))) := by rfl

/-- Playerwise inscribed diamond approximation sets for the 4-player Cournot game. -/
noncomputable def cournot4ApproxSet : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ ↦ cournot4Diamond

/-- Definitional unfolding of `cournot4ApproxSet`. -/
theorem cournot4ApproxSet_def : cournot4ApproxSet = fun _ ↦ cournot4Diamond := by rfl

/-- Evaluation of `cournot4ApproxSet` at player `i`. -/
@[simp, grind =]
theorem cournot4ApproxSet_apply (i : Fin 4) : cournot4ApproxSet i = cournot4Diamond := by rfl

private lemma mem_frontier_cournot4Ellipsoid_of_eq_one {v : EuclideanSpace ℝ (Fin 2)}
    (hv : (v 0) ^ 2 / 16 + (v 1) ^ 2 / 9 = 1) :
    v ∈ frontier (aggEllipsoid 0 cournot4Axes) := by
  have hv_mem : v ∈ aggEllipsoid 0 cournot4Axes := mem_cournot4Ellipsoid_iff.mpr hv.le
  refine ⟨subset_closure hv_mem, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hnorm_le : ‖v‖ ≤ 4 := cournot4_norm_le_of_mem_ellipsoid hv_mem
  let z : EuclideanSpace ℝ (Fin 2) := (1 + r / 8) • v
  have hr8_nn : 0 ≤ r / 8 := by positivity
  have hz_ball : z ∈ Metric.ball v r := by
    rw [Metric.mem_ball, dist_eq_norm, show z - v = (r / 8) • v by dsimp [z]; module, norm_smul,
      Real.norm_of_nonneg hr8_nn]
    linarith [mul_le_mul_of_nonneg_left hnorm_le hr8_nn]
  have hz_mem : z ∈ aggEllipsoid 0 cournot4Axes := hball hz_ball
  rw [mem_cournot4Ellipsoid_iff] at hz_mem
  have hcalc : (z 0) ^ 2 / 16 + (z 1) ^ 2 / 9 =
      (1 + r / 8) ^ 2 * ((v 0) ^ 2 / 16 + (v 1) ^ 2 / 9) := by
    simp only [z, PiLp.smul_apply, smul_eq_mul]; ring
  rw [hcalc, hv, mul_one] at hz_mem
  nlinarith [sq_nonneg (r / 8)]

/-- `cournot4Diamond` is an inscribed polytope of $\mathbf{E}_{4,3}(0, 0)$. -/
theorem cournot4Diamond_isInscribedPolytope :
    Convex.IsInscribedPolytope (aggEllipsoid 0 cournot4Axes) cournot4Diamond := by
  refine Convex.isInscribedPolytope_iff.mpr ⟨cournot4DiamondVertices, ?_, ?_, cournot4Diamond_def⟩
  · exact ⟨WithLp.toLp 2 ![4, 0], by simp [cournot4DiamondVertices_def]⟩
  · intro v hv
    simp only [cournot4DiamondVertices_def, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      exact mem_frontier_cournot4Ellipsoid_of_eq_one (by norm_num)

/-- `cournot4Diamond` is a subset of $\mathbf{E}_{4,3}(0, 0)$. -/
theorem cournot4Diamond_subset : cournot4Diamond ⊆ aggEllipsoid 0 cournot4Axes :=
  cournot4Diamond_isInscribedPolytope.subset (isClosed_aggEllipsoid 0 cournot4Axes)
    (convex_aggEllipsoid 0 cournot4Axes)

/-- `cournot4Diamond` is nonempty. -/
theorem cournot4Diamond_nonempty : cournot4Diamond.Nonempty :=
  cournot4Diamond_isInscribedPolytope.nonempty

/-- `cournot4Diamond` is compact. -/
theorem cournot4Diamond_isCompact : IsCompact cournot4Diamond :=
  cournot4Diamond_isInscribedPolytope.isCompact

/-- `cournot4Diamond` is convex over `ℝ`. -/
theorem cournot4Diamond_convex : Convex ℝ cournot4Diamond :=
  cournot4Diamond_isInscribedPolytope.convex

private lemma mem_cournot4Diamond_of_l1_le_one {y : EuclideanSpace ℝ (Fin 2)}
    (hy : |y 0| / 4 + |y 1| / 3 ≤ 1) : y ∈ cournot4Diamond := by
  have hv_mem : ∀ v ∈ ({WithLp.toLp 2 ![4, 0], WithLp.toLp 2 ![-4, 0],
      WithLp.toLp 2 ![0, 3], WithLp.toLp 2 ![0, -3]} : Set (EuclideanSpace ℝ (Fin 2))),
      v ∈ cournot4Diamond := fun v hv ↦ by
    rw [cournot4Diamond_def]
    exact subset_convexHull ℝ _ (by simpa [cournot4DiamondVertices_def] using hv)
  have hpX : WithLp.toLp 2 ![(4 : ℝ), 0] ∈ cournot4Diamond := hv_mem _ (by simp)
  have hnX : WithLp.toLp 2 ![(-4 : ℝ), 0] ∈ cournot4Diamond := hv_mem _ (by simp)
  have hpY : WithLp.toLp 2 ![(0 : ℝ), 3] ∈ cournot4Diamond := hv_mem _ (by simp)
  have hnY : WithLp.toLp 2 ![(0 : ℝ), -3] ∈ cournot4Diamond := hv_mem _ (by simp)
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ cournot4Diamond := by
    have hc := cournot4Diamond_convex hpX hnX (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    convert hc using 1
    ext k; fin_cases k <;> norm_num
  have hd0 : 0 ≤ |y 0| / 4 := div_nonneg (abs_nonneg _) (by norm_num)
  have hd1 : 0 ≤ |y 1| / 3 := div_nonneg (abs_nonneg _) (by norm_num)
  rcases eq_or_lt_of_le (add_nonneg hd0 hd1) with hs0 | hs_pos
  · have hy0 : y = 0 := by
      have hy0_abs : |y 0| = 0 := by linarith [hs0.symm, abs_nonneg (y 0)]
      have hy1_abs : |y 1| = 0 := by linarith [hs0.symm, abs_nonneg (y 1)]
      ext k
      fin_cases k
      · exact abs_eq_zero.mp hy0_abs
      · exact abs_eq_zero.mp hy1_abs
    exact hy0 ▸ h0
  · set s : ℝ := |y 0| / 4 + |y 1| / 3
    let vx : EuclideanSpace ℝ (Fin 2) :=
      if 0 ≤ y 0 then WithLp.toLp 2 ![4, 0] else WithLp.toLp 2 ![-4, 0]
    let vy : EuclideanSpace ℝ (Fin 2) :=
      if 0 ≤ y 1 then WithLp.toLp 2 ![0, 3] else WithLp.toLp 2 ![0, -3]
    have hvx : vx ∈ cournot4Diamond := by dsimp [vx]; split_ifs <;> assumption
    have hvy : vy ∈ cournot4Diamond := by dsimp [vy]; split_ifs <;> assumption
    have hvx0 : vx 0 = if 0 ≤ y 0 then 4 else -4 := by dsimp [vx]; split_ifs <;> rfl
    have hvx1 : vx 1 = 0 := by dsimp [vx]; split_ifs <;> rfl
    have hvy0 : vy 0 = 0 := by dsimp [vy]; split_ifs <;> rfl
    have hvy1 : vy 1 = if 0 ≤ y 1 then 3 else -3 := by dsimp [vy]; split_ifs <;> rfl
    let ax : ℝ := (|y 0| / 4) / s
    let ay : ℝ := (|y 1| / 3) / s
    have hax : 0 ≤ ax := div_nonneg hd0 hs_pos.le
    have hay : 0 ≤ ay := div_nonneg hd1 hs_pos.le
    have hsum_a : ax + ay = 1 := by dsimp only [ax, ay]; rw [← add_div, div_self hs_pos.ne']
    let w : EuclideanSpace ℝ (Fin 2) := ax • vx + ay • vy
    have hw : w ∈ cournot4Diamond := cournot4Diamond_convex hvx hvy hax hay hsum_a
    have hcomb := cournot4Diamond_convex hw h0 hs_pos.le (sub_nonneg.mpr hy) (add_sub_cancel s 1)
    have hyeq : s • w + (1 - s) • (0 : EuclideanSpace ℝ (Fin 2)) = y := by
      ext k
      fin_cases k
      · change s * (ax * vx 0 + ay * vy 0) + (1 - s) * 0 = y 0
        rw [hvx0, hvy0]
        dsimp only [ax, ay]
        split_ifs with h0le
        · rw [abs_of_nonneg h0le]; field_simp [hs_pos.ne']; ring
        · rw [abs_of_neg (not_le.mp h0le)]; field_simp [hs_pos.ne']; ring
      · change s * (ax * vx 1 + ay * vy 1) + (1 - s) * 0 = y 1
        rw [hvx1, hvy1]
        dsimp only [ax, ay]
        split_ifs with h1le
        · rw [abs_of_nonneg h1le]; field_simp [hs_pos.ne']; ring
        · rw [abs_of_neg (not_le.mp h1le)]; field_simp [hs_pos.ne']; ring
    rwa [hyeq] at hcomb

/-- Quantitative Hausdorff distance bound: `cournot4Diamond` approximates $\mathbf{E}_{4,3}(0, 0)$
within Hausdorff distance `6 / 5`. -/
theorem cournot4Diamond_hausdorffDist_le :
    Metric.hausdorffDist cournot4Diamond (aggEllipsoid 0 cournot4Axes) ≤ 6 / 5 := by
  refine Metric.hausdorffDist_le_of_mem_dist (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (fun x hx ↦ ⟨x, cournot4Diamond_subset hx, by rw [dist_self]; norm_num⟩)
    (fun x hx ↦ ?_)
  let y : EuclideanSpace ℝ (Fin 2) := (7 / 10 : ℝ) • x
  have hy_mem : y ∈ cournot4Diamond := by
    refine mem_cournot4Diamond_of_l1_le_one ?_
    have hx' : (x 0) ^ 2 / 16 + (x 1) ^ 2 / 9 ≤ 1 := mem_cournot4Ellipsoid_iff.mp hx
    have hsq : (|y 0| / 4 + |y 1| / 3) ^ 2 ≤ 1 := by
      have hy0 : |y 0| = (7 / 10 : ℝ) * |x 0| := by
        simp [y, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
      have hy1 : |y 1| = (7 / 10 : ℝ) * |x 1| := by
        simp [y, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
      rw [hy0, hy1]
      have hcs : (|x 0| / 4 + |x 1| / 3) ^ 2 ≤ 2 * ((x 0) ^ 2 / 16 + (x 1) ^ 2 / 9) := by
        have hdiff : 2 * ((x 0) ^ 2 / 16 + (x 1) ^ 2 / 9) - (|x 0| / 4 + |x 1| / 3) ^ 2 =
            (|x 0| / 4 - |x 1| / 3) ^ 2 := by
          rw [show (x 0) ^ 2 = |x 0| ^ 2 from (sq_abs _).symm,
            show (x 1) ^ 2 = |x 1| ^ 2 from (sq_abs _).symm]
          ring
        nlinarith [sq_nonneg (|x 0| / 4 - |x 1| / 3)]
      nlinarith
    have hnn : 0 ≤ |y 0| / 4 + |y 1| / 3 := by positivity
    nlinarith
  refine ⟨y, hy_mem, ?_⟩
  rw [dist_eq_norm, show x - y = (3 / 10 : ℝ) • x by dsimp [y]; module, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10)]
  have hx_norm : ‖x‖ ≤ 4 := cournot4_norm_le_of_mem_ellipsoid hx
  linarith

end CournotGeometry

/-! ### 3. Section 6.1 Cournot Payoff, Extended Map, Standing Assumption 1, and Gain Condition -/

section CournotModel

/-- The all-ones vector $\mathbf{1}_2 \in \mathbb{R}^2$ appearing in equation `(\ref{51})`. -/
def cournot4Ones : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Definitional unfolding of `cournot4Ones`. -/
theorem cournot4Ones_def : cournot4Ones = WithLp.toLp 2 ![1, 1] := by rfl

/-- First coordinate `cournot4Ones 0 = 1`. -/
@[simp, grind =]
theorem cournot4Ones_zero : cournot4Ones 0 = 1 := by rfl

/-- Second coordinate `cournot4Ones 1 = 1`. -/
@[simp, grind =]
theorem cournot4Ones_one : cournot4Ones 1 = 1 := by rfl

private lemma norm_cournot4Ones_le_two : ‖cournot4Ones‖ ≤ 2 := by
  have hsq : ‖cournot4Ones‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, cournot4Ones_zero, cournot4Ones_one, Real.norm_eq_abs]
    norm_num
  nlinarith [norm_nonneg cournot4Ones]

/-- Player `i`'s Cournot payoff function $f_i(x_i, \zeta) = x_i^\top (d_i(x_i) - p(\zeta))$ from
equation `(\ref{51})` of `eps_NE.tex`, with
$d_i(x_i) = \frac{1}{2}(x_i + (13 - (i + 1))\mathbf{1}_2)$ and
$p(\zeta) = 4\mathbf{1}_2 - 0.01 \zeta$. -/
noncomputable def cournot4PayoffFn (i : Fin 4) (x ζ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, (1 / 2 : ℝ) • (x + (13 - ((i : ℕ) + 1 : ℝ)) • cournot4Ones) -
    ((4 : ℝ) • cournot4Ones - (1 / 100 : ℝ) • ζ)⟫

/-- Definitional unfolding of `cournot4PayoffFn`. -/
theorem cournot4PayoffFn_def (i : Fin 4) (x ζ : EuclideanSpace ℝ (Fin 2)) :
    cournot4PayoffFn i x ζ =
      ⟪x, (1 / 2 : ℝ) • (x + (13 - ((i : ℕ) + 1 : ℝ)) • cournot4Ones) -
        ((4 : ℝ) • cournot4Ones - (1 / 100 : ℝ) • ζ)⟫ := by rfl

/-- Local aggregation contribution map $q_i(x_i) = x_i$ for the Section 6.1 Cournot game
(`Q(x) = (1/4) ∑_j x_j`). -/
def cournot4AggMap : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ id

/-- Definitional unfolding of `cournot4AggMap`. -/
theorem cournot4AggMap_def : cournot4AggMap = fun _ ↦ id := by rfl

/-- Evaluation of `cournot4AggMap` at player `i` and strategy `x`. -/
@[simp, grind =]
theorem cournot4AggMap_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    cournot4AggMap i x = x := by rfl

/-- Algebraic simplification of `cournot4PayoffFn`:
$f_i(x, \zeta) = \frac{1}{2}\|x\|^2 + \frac{4 - i}{2}\langle \mathbf{1}_2, x \rangle +
\frac{1}{100}\langle x, \zeta \rangle$. -/
theorem cournot4PayoffFn_eq (i : Fin 4) (x ζ : EuclideanSpace ℝ (Fin 2)) :
    cournot4PayoffFn i x ζ =
      (1 / 2 : ℝ) * ‖x‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x⟫ +
        (1 / 100 : ℝ) * ⟪x, ζ⟫ := by
  rw [cournot4PayoffFn_def, smul_add, smul_smul, inner_sub_right, inner_add_right, inner_sub_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm x cournot4Ones]
  ring

private lemma hasGradientAt_cournot4PayoffFn_x (i : Fin 4)
    (x ζ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y ↦ cournot4PayoffFn i y ζ)
      (x + ((4 - (i : ℝ)) / 2) • cournot4Ones + (1 / 100 : ℝ) • ζ) x := by
  have heq : (fun y ↦ cournot4PayoffFn i y ζ) = fun y ↦
      (1 / 2 : ℝ) * ‖y‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, y⟫ +
        (1 / 100 : ℝ) * ⟪ζ, y⟫ := by
    ext y; rw [cournot4PayoffFn_eq, real_inner_comm y ζ]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have h1 := ((hasFDerivAt_id x).norm_sq).const_mul (1 / 2 : ℝ)
  have h2 := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) cournot4Ones).hasFDerivAt
    (x := x)).const_mul ((4 - (i : ℝ)) / 2)
  have h3 := ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ζ).hasFDerivAt
    (x := x)).const_mul (1 / 100 : ℝ)
  refine ((h1.add h2).add h3).congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq,
    smul_eq_mul, inner_add_left, real_inner_smul_left]
  ring

private lemma hasGradientAt_cournot4PayoffFn_ζ (i : Fin 4)
    (x ζ : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun w ↦ cournot4PayoffFn i x w) ((1 / 100 : ℝ) • x) ζ := by
  have heq : (fun w ↦ cournot4PayoffFn i x w) = fun w ↦
      ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x⟫) +
        (1 / 100 : ℝ) * ⟪x, w⟫ := by
    ext w; rw [cournot4PayoffFn_eq]
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  have hlin := (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x).hasFDerivAt
    (x := ζ)).const_mul (1 / 100 : ℝ)).const_add
    ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x⟫)
  refine hlin.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply, smul_eq_mul,
    real_inner_smul_left]

/-- Exact closed form of the extended pseudo-gradient coordinate map for the Section 6.1
Cournot game:
$U_i(x, \zeta) = \frac{401}{400} x + \frac{4 - i}{2}\mathbf{1}_2 + \frac{1}{100}\zeta$. -/
theorem cournot4_aggExtendedMapCoord_eq (i : Fin 4) (x ζ : EuclideanSpace ℝ (Fin 2)) :
    aggExtendedMapCoord cournot4PayoffFn cournot4AggMap i x ζ =
      (401 / 400 : ℝ) • x + ((4 - (i : ℝ)) / 2) • cournot4Ones + (1 / 100 : ℝ) • ζ := by
  rw [aggExtendedMapCoord_def, (hasGradientAt_cournot4PayoffFn_x i x ζ).gradient,
    (hasGradientAt_cournot4PayoffFn_ζ i x ζ).gradient]
  have hfq : fderiv ℝ (cournot4AggMap i) x = ContinuousLinearMap.id ℝ _ := by
    rw [cournot4AggMap_def]
    exact (hasFDerivAt_id x).fderiv
  rw [hfq, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  norm_num [smul_smul]
  module

private lemma contDiff_cournot4PayoffFn (i : Fin 4) :
    ContDiff ℝ 1 (Function.uncurry (cournot4PayoffFn i)) := by
  have heq : Function.uncurry (cournot4PayoffFn i) = fun p : EuclideanSpace ℝ (Fin 2) ×
      EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ⟪p.1, p.1⟫ + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, p.1⟫ +
        (1 / 100 : ℝ) * ⟪p.1, p.2⟫ := by
    ext ⟨x, ζ⟩
    simp only [Function.uncurry_apply_pair, cournot4PayoffFn_eq, real_inner_self_eq_norm_sq]
  rw [heq]
  have h1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.1⟫) := contDiff_fst.inner ℝ contDiff_fst
  have h2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪cournot4Ones, p.1⟫) := contDiff_const.inner ℝ contDiff_fst
  have h3 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ⟪p.1, p.2⟫) := contDiff_fst.inner ℝ contDiff_snd
  exact ((contDiff_const.mul h1).add (contDiff_const.mul h2)).add (contDiff_const.mul h3)

/-- Exact closed form of the Section 6.1 Cournot pseudo-gradient coordinates:
$F(x)_i = \frac{401}{400} x_i + \frac{4 - i}{2}\mathbf{1}_2 + \frac{1}{100}\mathcal{Q}(x)$. -/
theorem cournot4_aggPseudoGrad_apply
    (x : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) (i : Fin 4) :
    aggPseudoGrad cournot4PayoffFn cournot4AggMap x i =
      (401 / 400 : ℝ) • x i + ((4 - (i : ℝ)) / 2) • cournot4Ones +
        (1 / 100 : ℝ) • aggTerm cournot4AggMap x := by
  have hU := aggExtendedMap_aggConsensusVec (f := cournot4PayoffFn) (q := cournot4AggMap) (x := x)
    (fun j ↦ (contDiff_cournot4PayoffFn j).differentiable one_ne_zero _)
    (fun j ↦ by rw [cournot4AggMap_def]; exact differentiableAt_id)
  have hcoord : aggPseudoGrad cournot4PayoffFn cournot4AggMap x i =
      aggExtendedMapCoord cournot4PayoffFn cournot4AggMap i (x i) (aggTerm cournot4AggMap x) := by
    simpa only [aggExtendedMap_apply, aggConsensusVec_apply] using congrArg (fun v ↦ v i) hU.symm
  exact hcoord.trans (cournot4_aggExtendedMapCoord_eq i (x i) (aggTerm cournot4AggMap x))

/-- Verification of Standing Assumption 1 (`IsAggGameAssumption`) for the exact Section 6.1
4-player Cournot ellipsoid ring game with the paper's constants
`κ = 1`, `c₁ = 401 / 400 = 1.0025`, `c₂ = 1 / 100 = 0.01`, `c₃ = 1`, and `ς_i = 20`. -/
theorem cournot4_isAggGameAssumption :
    IsAggGameAssumption cournot4Omega cournot4PayoffFn cournot4AggMap directedRing4
      (fun _ ↦ 20) 1 (401 / 400) (1 / 100) 1 where
  hΩ_ne i := by rw [cournot4Omega_apply]; exact nonempty_aggEllipsoid 0 cournot4Axes
  hΩ_comp i := by
    rw [cournot4Omega_apply]
    refine isCompact_aggEllipsoid fun k ↦ ?_
    fin_cases k
    · simp [cournot4Axes_zero]
    · simp [cournot4Axes_one]
  hΩ_conv i := by rw [cournot4Omega_apply]; exact convex_aggEllipsoid 0 cournot4Axes
  hJ_lip i := by
    refine ⟨by norm_num, fun x hx y hy ↦ ?_⟩
    have hx_le : ∀ j : Fin 4, ‖x j‖ ≤ 4 := fun j ↦
      cournot4_norm_le_of_mem_ellipsoid (cournot4Omega_apply j ▸ hx j)
    have hy_le : ∀ j : Fin 4, ‖y j‖ ≤ 4 := fun j ↦
      cournot4_norm_le_of_mem_ellipsoid (cournot4Omega_apply j ▸ hy j)
    have hxi_sub : ‖x i - y i‖ ≤ ‖x - y‖ := by
      simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i
    have hQy_norm : ‖aggTerm cournot4AggMap y‖ ≤ 4 := by
      rw [aggTerm_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      simp only [cournot4AggMap_apply]
      calc ((4 : ℕ) : ℝ)⁻¹ * ‖∑ j : Fin 4, y j‖
          ≤ ((4 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 4, ‖y j‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ ((4 : ℕ) : ℝ)⁻¹ * ∑ _j : Fin 4, (4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hy_le j) (by positivity)
        _ = 4 := by norm_num
    have hQ_sub : ‖aggTerm cournot4AggMap x - aggTerm cournot4AggMap y‖ ≤ ‖x - y‖ := by
      have hsq : ‖aggTerm cournot4AggMap x - aggTerm cournot4AggMap y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have hrew : aggTerm cournot4AggMap x - aggTerm cournot4AggMap y =
            (4 : ℝ)⁻¹ • ∑ j : Fin 4, (x j - y j) := by
          simp only [aggTerm_def, cournot4AggMap_apply, ← smul_sub, ← Finset.sum_sub_distrib]
          norm_num
        rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
        have hcs : ‖∑ j : Fin 4, (x j - y j)‖ ^ 2 ≤ (4 : ℝ) * ∑ j : Fin 4, ‖x j - y j‖ ^ 2 := by
          have htri : ‖∑ j : Fin 4, (x j - y j)‖ ≤ ∑ j : Fin 4, ‖x j - y j‖ := norm_sum_le _ _
          have hsq1 : (∑ j : Fin 4, ‖x j - y j‖) ^ 2 ≤
              (∑ _j : Fin 4, (1 : ℝ) ^ 2) * ∑ j : Fin 4, ‖x j - y j‖ ^ 2 := by
            simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 4))
              (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖x j - y j‖)
          have hcard : (∑ _j : Fin 4, (1 : ℝ) ^ 2) = 4 := by norm_num
          rw [hcard] at hsq1
          exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq1
        have hpi : ‖x - y‖ ^ 2 = ∑ j : Fin 4, ‖x j - y j‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]; rfl
        have hsum_sq_nn : 0 ≤ ∑ j : Fin 4, ‖x j - y j‖ ^ 2 :=
          Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        rw [hpi]
        nlinarith
      nlinarith [norm_nonneg (aggTerm cournot4AggMap x - aggTerm cournot4AggMap y),
        norm_nonneg (x - y)]
    rw [aggPayoff_def, aggPayoff_def, cournot4PayoffFn_eq, cournot4PayoffFn_eq]
    have hsplit :
        ((1 / 2 : ℝ) * ‖x i‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x i⟫ +
            (1 / 100 : ℝ) * ⟪x i, aggTerm cournot4AggMap x⟫) -
          ((1 / 2 : ℝ) * ‖y i‖ ^ 2 + ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, y i⟫ +
            (1 / 100 : ℝ) * ⟪y i, aggTerm cournot4AggMap y⟫) =
        (1 / 2 : ℝ) * (‖x i‖ ^ 2 - ‖y i‖ ^ 2) +
          ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x i - y i⟫ +
          (1 / 100 : ℝ) * (⟪x i, aggTerm cournot4AggMap x - aggTerm cournot4AggMap y⟫ +
            ⟪x i - y i, aggTerm cournot4AggMap y⟫) := by
      rw [inner_sub_right, inner_sub_right, inner_sub_left]; ring
    rw [hsplit]
    set t1 : ℝ := (1 / 2 : ℝ) * (‖x i‖ ^ 2 - ‖y i‖ ^ 2)
    set t2 : ℝ := ((4 - (i : ℝ)) / 2) * ⟪cournot4Ones, x i - y i⟫
    set t3 : ℝ := (1 / 100 : ℝ) *
      (⟪x i, aggTerm cournot4AggMap x - aggTerm cournot4AggMap y⟫ +
        ⟪x i - y i, aggTerm cournot4AggMap y⟫)
    have ht1 : |t1| ≤ 4 * ‖x - y‖ := by
      dsimp only [t1]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show ‖x i‖ ^ 2 - ‖y i‖ ^ 2 = (‖x i‖ + ‖y i‖) * (‖x i‖ - ‖y i‖) by ring, abs_mul,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hrev : |‖x i‖ - ‖y i‖| ≤ ‖x i - y i‖ := abs_norm_sub_norm_le (x i) (y i)
      nlinarith [hx_le i, hy_le i, hxi_sub, norm_nonneg (x i), norm_nonneg (y i),
        abs_nonneg (‖x i‖ - ‖y i‖)]
    have ht2 : |t2| ≤ 4 * ‖x - y‖ := by
      dsimp only [t2]
      rw [abs_mul]
      have hcoef : |(4 - (i : ℝ)) / 2| ≤ 2 := by
        have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
        have hi4 : (i : ℝ) ≤ 4 := by exact_mod_cast i.isLt.le
        rw [abs_of_nonneg (by linarith)]; linarith
      have hcs : |⟪cournot4Ones, x i - y i⟫| ≤ 2 * ‖x - y‖ := by
        calc |⟪cournot4Ones, x i - y i⟫|
            ≤ ‖cournot4Ones‖ * ‖x i - y i‖ := abs_real_inner_le_norm _ _
          _ ≤ 2 * ‖x - y‖ :=
            mul_le_mul norm_cournot4Ones_le_two hxi_sub (norm_nonneg _) (by norm_num)
      calc |(4 - (i : ℝ)) / 2| * |⟪cournot4Ones, x i - y i⟫|
          ≤ 2 * (2 * ‖x - y‖) := mul_le_mul hcoef hcs (abs_nonneg _) (by positivity)
        _ = 4 * ‖x - y‖ := by ring
    have ht3 : |t3| ≤ 1 * ‖x - y‖ := by
      dsimp only [t3]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]
      have h3a : |⟪x i, aggTerm cournot4AggMap x - aggTerm cournot4AggMap y⟫| ≤ 4 * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          mul_le_mul (hx_le i) hQ_sub (norm_nonneg _) (by norm_num)
      have h3b : |⟪x i - y i, aggTerm cournot4AggMap y⟫| ≤ 4 * ‖x - y‖ :=
        (abs_real_inner_le_norm _ _).trans <|
          (mul_le_mul hxi_sub hQy_norm (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
      have h3ab := (abs_add_le _ _).trans (add_le_add h3a h3b)
      linarith [norm_nonneg (x - y)]
    have htri : |t1 + t2 + t3| ≤ |t1| + |t2| + |t3| :=
      (abs_add_le (t1 + t2) t3).trans (add_le_add (abs_add_le t1 t2) le_rfl)
    linarith [norm_nonneg (x - y)]
  hf_c1 := contDiff_cournot4PayoffFn
  hq_c1 i := by rw [cournot4AggMap_def]; exact contDiff_id
  hκ_pos := one_pos
  hF_strong := by
    intro x _ y _
    rw [PiLp.inner_apply, one_mul]
    have hcoord : ∀ i : Fin 4,
        ⟪aggPseudoGrad cournot4PayoffFn cournot4AggMap x i -
            aggPseudoGrad cournot4PayoffFn cournot4AggMap y i, x i - y i⟫ =
          (401 / 400 : ℝ) * ‖x i - y i‖ ^ 2 +
            (1 / 100 : ℝ) * ⟪aggTerm cournot4AggMap x - aggTerm cournot4AggMap y, x i - y i⟫ := by
      intro i
      rw [cournot4_aggPseudoGrad_apply, cournot4_aggPseudoGrad_apply]
      have hsub : ((401 / 400 : ℝ) • x i + ((4 - (i : ℝ)) / 2) • cournot4Ones +
            (1 / 100 : ℝ) • aggTerm cournot4AggMap x) -
          ((401 / 400 : ℝ) • y i + ((4 - (i : ℝ)) / 2) • cournot4Ones +
            (1 / 100 : ℝ) • aggTerm cournot4AggMap y) =
          (401 / 400 : ℝ) • (x i - y i) +
            (1 / 100 : ℝ) • (aggTerm cournot4AggMap x - aggTerm cournot4AggMap y) := by
        rw [smul_sub, smul_sub]; abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    simp_rw [PiLp.sub_apply, hcoord, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum]
    have hsum_eq : ∑ i : Fin 4, (x i - y i) =
        (4 : ℝ) • (aggTerm cournot4AggMap x - aggTerm cournot4AggMap y) := by
      simp only [aggTerm_def, cournot4AggMap_apply, ← smul_sub, ← Finset.sum_sub_distrib,
        smul_smul]
      norm_num
    rw [hsum_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
    have hsum_nn : 0 ≤ ∑ i : Fin 4, ‖x i - y i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hq_nn : 0 ≤ ‖aggTerm cournot4AggMap x - aggTerm cournot4AggMap y‖ ^ 2 := sq_nonneg _
    have hpi : ∑ i : Fin 4, ‖(x - y) i‖ ^ 2 = ∑ i : Fin 4, ‖x i - y i‖ ^ 2 := rfl
    rw [hpi]
    nlinarith
  hc₁_pos := by norm_num
  hc₂_pos := by norm_num
  hc₃_pos := one_pos
  hU_lip_x ζ x₁ _ x₂ _ := by
    have hsub : aggExtendedMap cournot4PayoffFn cournot4AggMap x₁ ζ -
        aggExtendedMap cournot4PayoffFn cournot4AggMap x₂ ζ = (401 / 400 : ℝ) • (x₁ - x₂) := by
      ext i k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, aggExtendedMap_apply,
        cournot4_aggExtendedMapCoord_eq, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 401 / 400)]
  hU_lip_ζ x _ ζ₁ ζ₂ := by
    have hsub : aggExtendedMap cournot4PayoffFn cournot4AggMap x ζ₁ -
        aggExtendedMap cournot4PayoffFn cournot4AggMap x ζ₂ = (1 / 100 : ℝ) • (ζ₁ - ζ₂) := by
      ext i k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, aggExtendedMap_apply,
        cournot4_aggExtendedMapCoord_eq, smul_eq_mul]
      ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
  hq_lip _ x₁ _ x₂ _ := by simp
  hA_nn := directedRing4_isNonnegWeightMatrix
  hA_bal := directedRing4_isWeightBalanced
  hA_conn := directedRing4_isStronglyConnected

/-- Verification of gain condition `(\ref{12})` (`AggGainCondition`) for the exact Section 6.1
Cournot parameters `κ = 1`, `c₁ = 401 / 400`, `c₂ = 1 / 100`, `c₃ = 1`,
`λ₂ = directedRing4.outLaplacianSymGap = 1`, `β₁ = 1 / 10`, and `β₂ = 1`. -/
theorem cournot4_aggGainCondition :
    AggGainCondition 1 (401 / 400) (1 / 100) 1 directedRing4.outLaplacianSymGap (1 / 10) 1 := by
  rw [directedRing4_symOutLaplacianGap_eq, aggGainCondition_iff]
  norm_num

end CournotModel

/-! ### 4. Joint Non-Vacuity Instantiation of Main Theorems on the Section 6.1 Cournot Game -/

section JointWitness

/-- Joint non-vacuity witness on the exact Section 6.1 4-player Cournot ellipsoid ring game
(`Ω_i = E_{4,3}(0, 0)`, inscribed diamond `D_i = cournot4Diamond`, `β₁ = 1 / 10`, `β₂ = 1`):
simultaneously instantiates exact and approximate Nash uniqueness, quantitative Theorem `\label{t1}`
$\varepsilon$-Nash approximation, the explicit smooth weighted quadratic Lyapunov certificate,
global `HasDerivAt` trajectory existence for Algorithm 1 from `(0, 0)`, and exponential
convergence of that trajectory to `(x*(D), 1_4 ⊗ Q(x*(D)))`. -/
theorem cournot4_joint_main_theorems_witness :
    let h := cournot4_isAggGameAssumption
    let hD_sub : ∀ i, cournot4ApproxSet i ⊆ cournot4Omega i := fun i ↦ by
      rw [cournot4ApproxSet_apply, cournot4Omega_apply]; exact cournot4Diamond_subset
    let hD_ne : ∀ i, (cournot4ApproxSet i).Nonempty := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_nonempty
    let hD_comp : ∀ i, IsCompact (cournot4ApproxSet i) := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_isCompact
    let hD_conv : ∀ i, Convex ℝ (cournot4ApproxSet i) := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_convex
    let xΩ := aggUniqueNE cournot4Omega h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let xD := aggUniqueNE cournot4ApproxSet h hD_sub hD_ne hD_comp hD_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) := WithLp.toLp 2 (xD, 0)
    let M₀ := ‖aggPseudoGrad cournot4PayoffFn cournot4AggMap xΩ‖ +
      ((401 / 400 : ℝ) + (1 / 100 : ℝ) * 1) *
        Metric.diam (GameTheory.piLpStrategySet cournot4Omega)
    let ε := 2 * (((Finset.univ : Finset (Fin 4)).sup
        (fun _ ↦ Real.toNNReal (20 : ℝ)) : NNReal) : ℝ) *
      Real.sqrt (2 * M₀ * Real.sqrt (∑ _i : Fin 4, (6 / 5 : ℝ) ^ 2) / 1)
    (∃! x, IsAggNashEquilibrium cournot4Omega cournot4PayoffFn cournot4AggMap x) ∧
    (∃! x, IsAggNashEquilibrium cournot4ApproxSet cournot4PayoffFn cournot4AggMap x) ∧
    IsAggEpsNashEquilibrium cournot4Omega cournot4PayoffFn cournot4AggMap ε xD ∧
    (∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      ContDiff ℝ ∞ (ODE.weightedQuadLyapunov θ zStar) ∧
      (∀ z, HasFDerivAt (ODE.weightedQuadLyapunov θ zStar)
        (ODE.weightedQuadLyapunovFDeriv θ zStar z) z) ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet cournot4ApproxSet,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS cournot4ApproxSet hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
            cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 z) ≤
              -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖)) ∧
    (∃ (x : ℝ → PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)))
      (ζ : ℝ → PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))),
      x 0 = 0 ∧ ζ 0 = 0 ∧ Continuous x ∧ Continuous ζ ∧
      (∀ t ≥ 0, x t ∈ GameTheory.piLpStrategySet cournot4ApproxSet ∧
        ((4 : ℕ) : ℝ)⁻¹ • ∑ i, ζ t i = aggTerm cournot4AggMap (x t)) ∧
      (∀ t ≥ 0, HasDerivAt (fun u ↦ WithLp.toLp 2 (x u, ζ u))
        (aggAlgorithmRHS cournot4ApproxSet hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
          cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 (WithLp.toLp 2 (x t, ζ t))) t) ∧
      ∃ (C rate : ℝ), 0 < C ∧ 0 < rate ∧
        ∀ t ≥ 0,
          ‖x t - xD‖ ≤ C * Real.exp (-rate * t) *
            ‖WithLp.toLp 2 ((0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) - xD,
              (0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) -
                aggConsensusVec (aggTerm cournot4AggMap 0))‖ ∧
          ‖ζ t - aggConsensusVec (aggTerm cournot4AggMap xD)‖ ≤
            (1 + (1 : ℝ)) * C * Real.exp (-rate * t) *
              ‖WithLp.toLp 2 ((0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) - xD,
                (0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) -
                  aggConsensusVec (aggTerm cournot4AggMap 0))‖) := by
  intro h hD_sub hD_ne hD_comp hD_conv xΩ xD zStar M₀ ε
  have h0_D : (0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) ∈
      GameTheory.piLpStrategySet cournot4ApproxSet := fun i ↦ by
    rw [cournot4ApproxSet_apply]
    exact mem_cournot4Diamond_of_l1_le_one (by norm_num)
  have hζ0_sum : ∑ i : Fin 4, (0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) i =
      ∑ i : Fin 4,
        cournot4AggMap i ((0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) i) := by
    simp
  have hH : ∀ i : Fin 4, Metric.hausdorffDist (cournot4ApproxSet i) (cournot4Omega i) ≤ 6 / 5 :=
    fun i ↦ by
      rw [cournot4ApproxSet_apply, cournot4Omega_apply]
      exact cournot4Diamond_hausdorffDist_le
  have hGain := cournot4_aggGainCondition
  rcases aggGainCondition_iff.mp hGain with ⟨hβ₁_pos, hβ₁_lt, hβ₂_pos, _⟩
  refine ⟨existsUnique_isAggNashEquilibrium h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv,
    (existsUnique_approxGame_ne h hD_sub hD_ne hD_comp hD_conv).1,
    approxGameNE_isAggEpsNashEquilibrium_of_hausdorffDist h hD_sub hD_ne hD_comp hD_conv hH,
    aggSystem_weightedQuadLyapunov_certificate_of_aggGainCondition h (by decide) hD_sub hD_ne
      hD_comp hD_conv hGain,
    ?_⟩
  obtain ⟨x, ζ, hx0, hζ0, hx_cont, hζ_cont, hinv, hderiv⟩ :=
    exists_global_traj_aggAlgorithmRHS h (by decide) hD_sub hD_ne hD_comp hD_conv
      (fun i ↦ by rw [cournot4AggMap_def]; exact contDiff_id) (1 / 10) 1 0 h0_D hζ0_sum
  obtain ⟨_, C, rate, hC, hrate, hconv⟩ :=
    aggAlgorithm_exp_convergence h (by decide) hD_sub hD_ne hD_comp hD_conv
      hβ₁_pos hβ₁_lt hβ₂_pos (fun _ ↦ hGain) hx_cont.continuousOn hζ_cont.continuousOn
      (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) (hx0.symm ▸ h0_D) (by simp [hx0, hζ0])
  refine ⟨x, ζ, hx0, hζ0, hx_cont, hζ_cont, hinv, hderiv, C, rate, hC, hrate, fun t ht ↦ ?_⟩
  simpa only [hx0, hζ0, sub_zero] using hconv t ht

/-- Concrete Section 6.1 Cournot witness for Theorem `\label{t2}`, Lemma `\label{t3}`, and
Lemma `\label{l7}`: proves ellipsoid outer-ball support `ν_i = 3 / 16` via
`hasOuterBallSupport_aggEllipsoid`, checks `(3 / 16) * (6 / 5) = 9 / 40 ≤ 2`, instantiates
`norm_aggPerturbationTerm_le_aggErrorBoundDelta`, certifies Theorem `\label{t2}` per-player regret
and `IsAggEpsNashEquilibrium`, and verifies perturbed ultimate boundedness
(`aggSystem_perturbed_ultimate_bound_weightedQuad`) for the global perturbed system trajectory from
`0 ∈ aggInvariantSet cournot4ApproxSet`. -/
theorem cournot4_theorem2_witness :
    let h := cournot4_isAggGameAssumption
    let hD_sub : ∀ i, cournot4ApproxSet i ⊆ cournot4Omega i := fun i ↦ by
      rw [cournot4ApproxSet_apply, cournot4Omega_apply]; exact cournot4Diamond_subset
    let hD_ne : ∀ i, (cournot4ApproxSet i).Nonempty := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_nonempty
    let hD_comp : ∀ i, IsCompact (cournot4ApproxSet i) := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_isCompact
    let hD_conv : ∀ i, Convex ℝ (cournot4ApproxSet i) := fun i ↦ by
      rw [cournot4ApproxSet_apply]; exact cournot4Diamond_convex
    let xΩ := aggUniqueNE cournot4Omega h (fun _ ↦ subset_rfl) h.hΩ_ne h.hΩ_comp h.hΩ_conv
    let zStar : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) := WithLp.toLp 2 (xΩ, 0)
    let xD := aggUniqueNE cournot4ApproxSet h hD_sub hD_ne hD_comp hD_conv
    let ν : Fin 4 → ℝ := fun _ ↦ 3 / 16
    let h_dist : Fin 4 → ℝ := fun _ ↦ 6 / 5
    let δ : ℝ := aggErrorBoundDelta 1 ν h_dist
    let Lmax : ℝ := (((Finset.univ : Finset (Fin 4)).sup
        (fun _ ↦ Real.toNNReal (20 : ℝ)) : NNReal) : ℝ)
    let μ : ℝ := 1 / 2
    (∀ i : Fin 4, Convex.HasOuterBallSupport (3 / 16) (cournot4Omega i)) ∧
    (∀ i : Fin 4, ν i * h_dist i ≤ 2) ∧
    (∀ z : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))),
      z.fst ∈ GameTheory.piLpStrategySet cournot4Omega →
      ‖aggPerturbationTerm cournot4ApproxSet cournot4Omega hD_ne
          (fun i ↦ (hD_comp i).isComplete) hD_conv h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete)
          h.hΩ_conv cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 z‖ ≤ δ) ∧
    ∃ (θ a₁ a₂ a₃ a₄ : ℝ), 0 < θ ∧ 0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧
      ContDiff ℝ ∞ (ODE.weightedQuadLyapunov θ zStar) ∧
      (∀ z, HasFDerivAt (ODE.weightedQuadLyapunov θ zStar)
        (ODE.weightedQuadLyapunovFDeriv θ zStar z) z) ∧
      (∀ z, a₁ * ‖z - zStar‖ ^ 2 ≤ ODE.weightedQuadLyapunov θ zStar z) ∧
      (∀ z, ODE.weightedQuadLyapunov θ zStar z ≤ a₂ * ‖z - zStar‖ ^ 2) ∧
      (∀ z ∈ aggInvariantSet cournot4Omega,
        ODE.weightedQuadLyapunovFDeriv θ zStar z
          (aggSystemRHS cournot4Omega h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete) h.hΩ_conv
            cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 z) ≤
              -a₃ * ‖z - zStar‖ ^ 2) ∧
      (∀ z, ‖ODE.weightedQuadLyapunovFDeriv θ zStar z‖ ≤ a₄ * ‖z - zStar‖) ∧
      (∀ i, ∀ y ∈ cournot4Omega i,
        aggPayoff cournot4PayoffFn cournot4AggMap i xD ≤
          aggPayoff cournot4PayoffFn cournot4AggMap i (piLpUpdate xD i y) +
            (2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (20 / μ) * δ) ∧
      IsAggEpsNashEquilibrium cournot4Omega cournot4PayoffFn cournot4AggMap
        ((2 * a₄ / a₃) * Real.sqrt (a₂ / a₁) * (Lmax / μ) * δ) xD ∧
      ∃ (r : ℝ)
        (z : ℝ → WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
          PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)))),
        0 < r ∧ z 0 = 0 ∧ Continuous z ∧
        (∀ t ≥ 0, HasDerivAt z
          (aggSystemRHS cournot4ApproxSet hD_ne (fun i ↦ (hD_comp i).isComplete) hD_conv
            cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 (z t)) t) ∧
        (∀ t ≥ 0, z t ∈ aggInvariantSet cournot4ApproxSet ∩ Metric.closedBall zStar r) ∧
        ∃ T ≥ 0,
          (a₂ * (δ * a₄ / (μ * a₃)) ^ 2 < ODE.weightedQuadLyapunov θ zStar (z 0) → 0 < T) ∧
          (∀ t, 0 ≤ t → t < T →
            ‖z t - zStar‖ ≤
              Real.sqrt (a₂ / a₁) * Real.exp (-((1 - μ) * a₃ / (2 * a₂)) * t) * ‖z 0 - zStar‖) ∧
          (∀ t, T ≤ t →
            ‖z t - zStar‖ ≤ (a₄ / (μ * a₃)) * Real.sqrt (a₂ / a₁) * δ) := by
  intro h hD_sub hD_ne hD_comp hD_conv xΩ zStar xD ν h_dist δ Lmax μ
  have hobs : ∀ i : Fin 4, Convex.HasOuterBallSupport (ν i) (cournot4Omega i) := by
    intro i
    rw [cournot4Omega_apply]
    have hv_pos : ∀ j : Fin 2, 0 < cournot4Axes j := fun j ↦ by
      fin_cases j
      · simp
      · simp
    have hraw := hasOuterBallSupport_aggEllipsoid (by decide : 1 ≤ 2) 0 cournot4Axes hv_pos
    dsimp only at hraw
    have hmin : Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
        (fun j : Fin 2 ↦ cournot4Axes j) = 3 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun j _ ↦ ?_)
      · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq cournot4Axes_one
      · fin_cases j
        · change (3 : ℝ) ≤ cournot4Axes 0; rw [cournot4Axes_zero]; norm_num
        · change (3 : ℝ) ≤ cournot4Axes 1; rw [cournot4Axes_one]
    have hmax : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
        (fun j : Fin 2 ↦ cournot4Axes j) = 4 := by
      refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
      · fin_cases j
        · change cournot4Axes 0 ≤ (4 : ℝ); rw [cournot4Axes_zero]
        · change cournot4Axes 1 ≤ (4 : ℝ); rw [cournot4Axes_one]; norm_num
      · exact cournot4Axes_zero.symm.trans_le (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 2)))
    rw [hmin, hmax] at hraw
    simpa only [show (3 : ℝ) / 4 ^ 2 = 3 / 16 by norm_num] using hraw
  have hH : ∀ i : Fin 4, Metric.hausdorffDist (cournot4ApproxSet i) (cournot4Omega i) ≤ h_dist i :=
    fun i ↦ by
      rw [cournot4ApproxSet_apply, cournot4Omega_apply]
      exact cournot4Diamond_hausdorffDist_le
  have hh_nn : ∀ i : Fin 4, 0 ≤ h_dist i := fun _ ↦ by norm_num
  have hνh : ∀ i : Fin 4, ν i * h_dist i ≤ 2 := fun _ ↦ by norm_num
  have he_bd : ∀ z : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
        PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))),
      z.fst ∈ GameTheory.piLpStrategySet cournot4Omega →
      ‖aggPerturbationTerm cournot4ApproxSet cournot4Omega hD_ne
          (fun i ↦ (hD_comp i).isComplete) hD_conv h.hΩ_ne (fun i ↦ (h.hΩ_comp i).isComplete)
          h.hΩ_conv cournot4PayoffFn cournot4AggMap directedRing4 (1 / 10) 1 z‖ ≤ δ :=
    fun z hz ↦ norm_aggPerturbationTerm_le_aggErrorBoundDelta h hobs hD_sub hD_ne hD_comp hD_conv
      hH hh_nn hνh (1 / 10) 1 hz
  have hGain := cournot4_aggGainCondition
  rcases aggGainCondition_iff.mp hGain with ⟨hβ₁_pos, hβ₁_lt, hβ₂_pos, _⟩
  have hμ₀ : 0 < μ := by norm_num
  have hμ₁ : μ < 1 := by norm_num
  obtain ⟨θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄, hlow, hup, hdec, hgrad, hreg, heps⟩ :=
    approxGameNE_isAggEpsNashEquilibrium_of_hasOuterBallSupport h (by decide) hobs hD_sub hD_ne
      hD_comp hD_conv hH hh_nn hνh hβ₁_pos hβ₁_lt hβ₂_pos (fun _ ↦ hGain) hμ₀ hμ₁
  have h0_D : (0 : PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2))) ∈
      GameTheory.piLpStrategySet cournot4ApproxSet := fun i ↦ by
    rw [cournot4ApproxSet_apply]
    exact mem_cournot4Diamond_of_l1_le_one (by norm_num)
  have hz₀_inv : (0 : WithLp 2 (PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)) ×
      PiLp 2 (fun _ : Fin 4 ↦ EuclideanSpace ℝ (Fin 2)))) ∈ aggInvariantSet cournot4ApproxSet :=
    mem_aggInvariantSet_iff.mpr ⟨h0_D, by simp⟩
  obtain ⟨z, hz_t0, hz_cont, _, hz_deriv⟩ :=
    exists_global_traj_aggSystemRHS h (by decide) hD_sub hD_ne hD_comp hD_conv
      (fun i ↦ by rw [cournot4AggMap_def]; exact contDiff_id) (1 / 10) 1 0 hz₀_inv
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [aggErrorBoundDelta_def]
    have hterm_pos : ∀ i : Fin 4,
        0 < ((2 / ν i) * Real.arccos (1 - ν i * h_dist i) + h_dist i) ^ 2 := fun i ↦ by
      have harc : 0 ≤ Real.arccos (1 - ν i * h_dist i) := Real.arccos_nonneg _
      have h2ν : 0 < 2 / ν i := by dsimp [ν]; norm_num
      have hh : 0 < h_dist i := by dsimp [h_dist]; norm_num
      positivity
    have hsum_pos : 0 < ∑ i : Fin 4,
        ((2 / ν i) * Real.arccos (1 - ν i * h_dist i) + h_dist i) ^ 2 :=
      Finset.sum_pos (fun i _ ↦ hterm_pos i) Finset.univ_nonempty
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr hsum_pos)
  have hsqrt_pos : 0 < Real.sqrt (a₁ / a₂) := Real.sqrt_pos.mpr (div_pos ha₁ ha₂)
  let r : ℝ := (δ + 1) * a₄ / (a₃ * Real.sqrt (a₁ / a₂) * μ) +
    (‖z 0 - zStar‖ + 1) / Real.sqrt (a₁ / a₂)
  have hr : 0 < r := by
    have h1 : 0 < (δ + 1) * a₄ / (a₃ * Real.sqrt (a₁ / a₂) * μ) := by positivity
    have h2 : 0 < (‖z 0 - zStar‖ + 1) / Real.sqrt (a₁ / a₂) := by positivity
    exact add_pos h1 h2
  have hδ_lt : δ < (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ * r := by
    have h1 : (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ *
        ((δ + 1) * a₄ / (a₃ * Real.sqrt (a₁ / a₂) * μ)) = δ + 1 := by
      field_simp [ha₃.ne', ha₄.ne', hsqrt_pos.ne', hμ₀.ne']
    have h2 : 0 ≤ (a₃ / a₄) * Real.sqrt (a₁ / a₂) * μ *
        ((‖z 0 - zStar‖ + 1) / Real.sqrt (a₁ / a₂)) := by positivity
    dsimp only [r]; rw [mul_add, h1]; linarith
  have hz₀_norm : ‖z 0 - zStar‖ ≤ Real.sqrt (a₁ / a₂) * r := by
    have h1 : 0 ≤ Real.sqrt (a₁ / a₂) * ((δ + 1) * a₄ / (a₃ * Real.sqrt (a₁ / a₂) * μ)) := by
      positivity
    have h2 : Real.sqrt (a₁ / a₂) * ((‖z 0 - zStar‖ + 1) / Real.sqrt (a₁ / a₂)) =
        ‖z 0 - zStar‖ + 1 := by field_simp [hsqrt_pos.ne']
    dsimp only [r]; rw [mul_add, h2]; linarith
  obtain ⟨hstay, T, hT_nn, hT_pos, hT_lt, hT_ge⟩ :=
    aggSystem_perturbed_ultimate_bound_weightedQuad (by decide : 0 < 4) hD_sub
      directedRing4_isWeightBalanced hr ha₁ ha₂ ha₃ ha₄ hμ₀ hμ₁ hδ_pos hδ_lt
      (fun w _ ↦ hlow w) (fun w _ ↦ hup w) (fun w hw ↦ hdec w hw.1) (fun w _ ↦ hgrad w)
      (fun w hw ↦ he_bd w (mem_aggInvariantSet_iff.mp hw.1).1) hz_cont.continuousOn
      (fun t ht ↦ (hz_deriv t ht).hasDerivWithinAt) (hz_t0.symm ▸ hz₀_inv) hz₀_norm
  refine ⟨hobs, hνh, he_bd, θ, a₁, a₂, a₃, a₄, hθ, ha₁, ha₂, ha₃, ha₄,
    ODE.contDiff_weightedQuadLyapunov θ zStar,
    fun z ↦ ODE.hasFDerivAt_weightedQuadLyapunov θ zStar z,
    hlow, hup, hdec, hgrad, hreg, heps,
    r, z, hr, hz_t0, hz_cont, hz_deriv, hstay, T, hT_nn, hT_pos,
    fun t ht0 hlt ↦ by simpa only [zero_add, sub_zero] using hT_lt t ht0 (by linarith),
    fun t ht ↦ hT_ge t (by linarith)⟩

end JointWitness

end Papers.arxiv_2108_12142
