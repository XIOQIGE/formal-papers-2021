module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroaki Nishikawa, "Improved Wall-Normal
   Derivative Formulae for Anisotropic Adaptive Simplex-Element Grids", arXiv:2101.11475 (v1),
   https://arxiv.org/abs/2101.11475. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Combination
public import Papers.arxiv_2101_11475.SimplexFVM

import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Finite-Difference Wall-Normal Derivative Formulae and Face-Area-Weighted Centroids

This module formalizes the four one-sided finite-difference wall-normal derivative approximations
studied by Nishikawa for irregular anisotropic simplex-element grids, together with their exact
boundary-projection interpretations, linear exactness properties, step-length perturbation
sensitivity on quadratic boundary-layer profiles, and face-area-weighted centroid geometry, under
standard Lean axioms.

Working over an arbitrary real inner product space `E` (requiring `[CompleteSpace E]` only where
Riesz-represented scalar `gradient`s are invoked, and imposing no finite-dimensionality assumption
on `E`), we establish:

1. **Finite-Difference I (`fdOneWallNormalDeriv`, `simplexFdOneWallNormalDeriv`)**:
   - Wall-normal step-length `normalStepLength x_c x_j n_hat_j = ⟪x_c - x_j, n_hat_j⟫` and wall
     hyperplane projection `wallProjectedPoint x_c x_j n_hat_j`, with orthogonal decomposition,
     Euclidean distance `|normalStepLength|`, simplex positivity `s.height i / (d + 1) > 0`, and
     exact identification with `(s.faceOpposite i).orthogonalProjectionSpan s.centroid` (as well as
     simplex median colinearity between `s.altitudeFoot i` and `s.faceOppositeCentroid i`).
   - Boundary-projection interpretation: when `u (wallProjectedPoint ...) = u_b`, FD-I equals the
     exact wall-normal difference quotient rooted at `wallProjectedPoint` rather than `x_j`; for
     continuous affine fields `u : E →ᴬ[ℝ] ℝ`, its discrepancy at `x_j` equals the tangential
     skewness term `⟪gradient u x_j, wallProjectedPoint ... - x_j⟫ / normalStepLength ...`, so
     universal linear exactness holds if and only if `wallProjectedPoint ... = x_j` (on a simplex,
     if and only if `s.altitudeFoot i = s.faceOppositeCentroid i`).
2. **Finite-Difference II (`fdTwoWallNormalDeriv`, `simplexFdTwoWallNormalDeriv`)**:
   - Normal-shifted evaluation point `fdTwoPoint`, linear extrapolation `fdTwoExtrapolatedVal`,
     tangential shift anti-equality `fdTwoPoint ... - x_c = -(wallProjectedPoint ... - x_j)`,
     orthogonality to `n_hat_j`, skewness-correction relation to FD-I, and unconditional exactness
     for continuous affine scalar fields `E →ᴬ[ℝ] ℝ` at the face centroid (both in general and with
     zero extra geometric hypotheses on any `d`-simplex `s` with `d ≥ 1`).
3. **Finite-Difference III (`fdThreeWallNormalDeriv`, `simplexFdThreeWallNormalDeriv`)**:
   - Prescribed common step-length evaluation point `fdThreePoint`, extrapolated value
     `fdThreeExtrapolatedVal`, exact reduction to FD-II when `h_bar = normalStepLength ...`,
     algebraic decomposition into `⟪grad_c, n_hat_j⟫ + (u_c - u_b - ⟪grad_c, x_c - x_j⟫) / h_bar`,
     and linear exactness at `x_j` for arbitrary `h_bar ≠ 0`.
   - Quadratic boundary-layer profile analysis (`quadraticWallProfile`): on
     `u(x) = u_b + α ⟪x - x_0, n̂⟫ + (1 / 2) β ⟪x - x_0, n̂⟫²`, both FD-I and FD-II evaluate to
     `α + (1 / 2) β h_c` (exhibiting first-order linear sensitivity `(1 / 2) β (h_{c,1} - h_{c,2})`
     to random cell-height variations), whereas FD-III with common step-length `h_bar ≠ 0`
     evaluates to `α + (1 / 2) β h_bar - (β / (2 h_bar)) (h_c - h_bar)²`, which has zero first
     derivative at `h_c = h_bar` and reduces cell-height perturbation sensitivity from linear
     `O(|h_c - h_bar|)` to quadratic `O((h_c - h_bar)² / h_bar)`.
4. **Face-Area-Weighted Centroids (`faceAreaWeightedCentroid`, `simplexFaceAreaWeightedCentroid`,
   `fawcWallNormalDeriv`)**:
   - Maximum face measure `maxFaceArea`, normalized face measure `normalizedFaceArea` (`∈ (0, 1]`),
     scale-invariant cancellation of `maxFaceArea` for positive face areas, reduction to the
     geometric simplex centroid `s.centroid` at `p = 0` or under equal facet volumes (via
     Commandino's theorem that the arithmetic mean of opposite-facet centroids equals `s.centroid`),
     convex-hull membership
     `simplexFaceAreaWeightedCentroid s p ∈ convexHull ℝ (Set.range s.points)`,
     closed-form wall-normal height
     `((∑_{k ≠ i} V_k^p) / ∑_k V_k^p) * (s.height i / d) ∈ (0, s.height i / d)` for `d ≥ 2`
     (covering both 2D triangles and 3D tetrahedra), and linear exactness of `fawcWallNormalDeriv`
     along constant-value boundary facets on `d`-simplices (`d ≥ 2`), together with the alternative
     denominator variant dividing by `normalStepLength x_c x_j n_hat_j`.

## Main declarations

* `Papers.arxiv_2101_11475.normalStepLength`, `Papers.arxiv_2101_11475.wallProjectedPoint`,
  `Papers.arxiv_2101_11475.fdOneWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexFdOneWallNormalDeriv`,
  `Papers.arxiv_2101_11475.wallProjectedPoint_centroid_eq_orthogonalProjectionSpan`,
  `Papers.arxiv_2101_11475.fdOneWallNormalDeriv_eq_projected_diffQuotient`,
  `Papers.arxiv_2101_11475.fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv`,
  `Papers.arxiv_2101_11475.forall_fdOneWallNormalDeriv_eq_fderiv_iff`,
  `Papers.arxiv_2101_11475.forall_simplexFdOneWallNormalDeriv_eq_fderiv_iff`
* `Papers.arxiv_2101_11475.fdTwoPoint`, `Papers.arxiv_2101_11475.fdTwoExtrapolatedVal`,
  `Papers.arxiv_2101_11475.fdTwoWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexFdTwoWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fdTwoWallNormalDeriv_continuousAffineMap`,
  `Papers.arxiv_2101_11475.simplexFdTwoWallNormalDeriv_continuousAffineMap`
* `Papers.arxiv_2101_11475.fdThreePoint`, `Papers.arxiv_2101_11475.fdThreeExtrapolatedVal`,
  `Papers.arxiv_2101_11475.fdThreeWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexFdThreeWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fdThreeWallNormalDeriv_eq_fdTwoWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fdThreeWallNormalDeriv_continuousAffineMap`,
  `Papers.arxiv_2101_11475.simplexFdThreeWallNormalDeriv_continuousAffineMap`
* `Papers.arxiv_2101_11475.quadraticWallProfile`,
  `Papers.arxiv_2101_11475.fdOneWallNormalDeriv_quadraticWallProfile`,
  `Papers.arxiv_2101_11475.fdTwoWallNormalDeriv_quadraticWallProfile`,
  `Papers.arxiv_2101_11475.fdThreeWallNormalDeriv_quadraticWallProfile`,
  `Papers.arxiv_2101_11475.deriv_fdThreeQuadraticFormula_self`
* `Papers.arxiv_2101_11475.maxFaceArea`, `Papers.arxiv_2101_11475.normalizedFaceArea`,
  `Papers.arxiv_2101_11475.faceAreaWeightedCentroid`,
  `Papers.arxiv_2101_11475.simplexFaceAreaWeightedCentroid`,
  `Papers.arxiv_2101_11475.fawcExtrapolatedVal`,
  `Papers.arxiv_2101_11475.fawcWallNormalDeriv`,
  `Papers.arxiv_2101_11475.fawcCellStepWallNormalDeriv`,
  `Papers.arxiv_2101_11475.simplexFawcWallNormalDeriv`,
  `Papers.arxiv_2101_11475.faceAreaWeightedCentroid_eq_unnormalized`,
  `Papers.arxiv_2101_11475.simplexFaceAreaWeightedCentroid_zero`,
  `Papers.arxiv_2101_11475.simplexFaceAreaWeightedCentroid_eq_centroid_of_const_volume`,
  `Papers.arxiv_2101_11475.simplexFaceAreaWeightedCentroid_mem_convexHull`,
  `Papers.arxiv_2101_11475.normalStepLength_simplexFaceAreaWeightedCentroid`,
  `Papers.arxiv_2101_11475.normalStepLength_simplexFaceAreaWeightedCentroid_pos`,
  `Papers.arxiv_2101_11475.normalStepLength_simplexFaceAreaWeightedCentroid_lt`,
  `Papers.arxiv_2101_11475.simplexFawcWallNormalDeriv_continuousAffineMap`

## Source correspondence

* Hiroaki Nishikawa, *Improved Wall-Normal Derivative Formulae for Anisotropic Adaptive
  Simplex-Element Grids*, `arXiv:2101.11475v1`:
  - Section 3.4 (``), Eq. (3.4) and lines 368–370: Finite-difference I
    formula `fdOneWallNormalDeriv`, `simplexFdOneWallNormalDeriv`, boundary-projected evaluation
    point `wallProjectedPoint`, exact normal difference quotient at `wallProjectedPoint`, skewness
    error, and linear-exactness characterization (`forall_fdOneWallNormalDeriv_eq_fderiv_iff`).
  - Section 3.5 (``), Eqs. (3.5)–(3.6) and line 387: Finite-difference
    II formula `fdTwoPoint`, `fdTwoExtrapolatedVal`, `fdTwoWallNormalDeriv`,
    `simplexFdTwoWallNormalDeriv`, and exactness for continuous affine functions at the face
    centroid (`fdTwoWallNormalDeriv_continuousAffineMap`,
    `simplexFdTwoWallNormalDeriv_continuousAffineMap`).
  - Section 3.6 (``), Eqs. (3.7)–(3.8) and lines 393–396, 408, 410–411:
    Finite-difference III formula `fdThreePoint`, `fdThreeExtrapolatedVal`,
    `fdThreeWallNormalDeriv`, `simplexFdThreeWallNormalDeriv`, specialization to FD-II when
    `h_bar = normalStepLength`, exactness for continuous affine functions
    (`fdThreeWallNormalDeriv_continuousAffineMap`), and cell-height fluctuation smoothing on
    quadratic boundary-layer profiles (`quadraticWallProfile`).
  - Section 3.7 (``), Eq. (3.9)
    (``) and line 420: normalized face area `normalizedFaceArea`,
    face-area-weighted centroid `faceAreaWeightedCentroid` / `simplexFaceAreaWeightedCentroid`
    (with `p = 2` default specialization), scale-invariance, equal-area centroid reduction,
    convex-hull containment, exact positive normal height, and FAWC finite-difference wall-normal
    derivatives (`fawcWallNormalDeriv`, `fawcCellStepWallNormalDeriv`,
    `simplexFawcWallNormalDeriv`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_11475

open scoped RealInnerProductSpace

/-! ### Private Calculus Helpers for Continuous Affine Scalar Fields -/

section PrivateHelpers

private lemma fderiv_continuousAffineMap_sub {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (w : F →ᴬ[ℝ] W) (x p q : F) :
    fderiv ℝ w x (p - q) = w p - w q := by
  rw [w.fderiv]
  simpa [vsub_eq_sub] using w.contLinear_apply_vsub p q

private lemma fderiv_continuousAffineMap_eq {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (w : F →ᴬ[ℝ] W) (x y : F) :
    fderiv ℝ w x = fderiv ℝ w y := by
  rw [w.fderiv, w.fderiv]

private lemma inner_gradient_continuousAffineMap_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x p q : E) :
    ⟪gradient u x, p - q⟫ = u p - u q := by
  rw [inner_gradient_left, fderiv_continuousAffineMap_sub]

private lemma inner_gradient_continuousAffineMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ) (x y v : E) :
    ⟪gradient u x, v⟫ = fderiv ℝ u y v := by
  rw [inner_gradient_left, fderiv_continuousAffineMap_eq u x y]

private lemma continuousAffineMap_inner_const_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (w x : E) :
    gradient (innerSL ℝ w).toContinuousAffineMap x = w := by
  apply ext_inner_right ℝ
  intro z
  rw [inner_gradient_left]
  change fderiv ℝ (innerSL ℝ w).toContinuousAffineMap x z = ⟪w, z⟫
  rw [ContinuousAffineMap.fderiv]
  rfl

end PrivateHelpers

/-! ### 1. Finite-Difference I and Boundary-Projection Geometry -/

section FiniteDifferenceOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Wall-normal step-length `⟪x_c - x_j, n_hat_j⟫` measuring the signed projection of the
displacement from boundary face centroid `x_j` to cell centroid `x_c` along the inward wall normal
`n_hat_j`. -/
def normalStepLength (x_c x_j n_hat_j : E) : ℝ :=
  ⟪x_c - x_j, n_hat_j⟫

theorem normalStepLength_def (x_c x_j n_hat_j : E) :
    normalStepLength x_c x_j n_hat_j = ⟪x_c - x_j, n_hat_j⟫ :=
  rfl

@[simp, grind =]
theorem normalStepLength_self (x n_hat_j : E) :
    normalStepLength x x n_hat_j = 0 := by
  rw [normalStepLength_def, sub_self, inner_zero_left]

@[simp, grind =]
theorem normalStepLength_zero_normal (x_c x_j : E) :
    normalStepLength x_c x_j 0 = 0 := by
  rw [normalStepLength_def, inner_zero_right]

theorem normalStepLength_neg_normal (x_c x_j n_hat_j : E) :
    normalStepLength x_c x_j (-n_hat_j) = -normalStepLength x_c x_j n_hat_j := by
  rw [normalStepLength_def, normalStepLength_def, inner_neg_right]

theorem normalStepLength_anticomm (x_c x_j n_hat_j : E) :
    normalStepLength x_j x_c n_hat_j = -normalStepLength x_c x_j n_hat_j := by
  rw [normalStepLength_def, normalStepLength_def, ← neg_sub x_c x_j, inner_neg_left]

theorem normalStepLength_add_smul_normal {x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) (h : ℝ) :
    normalStepLength (x_j + h • n_hat_j) x_j n_hat_j = h := by
  rw [normalStepLength_def, add_sub_cancel_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

theorem normalStepLength_vadd_orthogonal {x_c x_j v n_hat_j : E} (hv : ⟪v, n_hat_j⟫ = 0) :
    normalStepLength (x_c + v) x_j n_hat_j = normalStepLength x_c x_j n_hat_j := by
  rw [normalStepLength_def, normalStepLength_def, add_sub_right_comm, inner_add_left, hv, add_zero]

/-- Orthogonal projection `x_c - ⟪x_c - x_j, n_hat_j⟫ • n_hat_j` of the cell centroid `x_c` onto
the boundary hyperplane passing through `x_j` with unit normal `n_hat_j`. -/
def wallProjectedPoint (x_c x_j n_hat_j : E) : E :=
  x_c - normalStepLength x_c x_j n_hat_j • n_hat_j

theorem wallProjectedPoint_def (x_c x_j n_hat_j : E) :
    wallProjectedPoint x_c x_j n_hat_j = x_c - normalStepLength x_c x_j n_hat_j • n_hat_j :=
  rfl

@[simp, grind =]
theorem wallProjectedPoint_self (x_j n_hat_j : E) :
    wallProjectedPoint x_j x_j n_hat_j = x_j := by
  rw [wallProjectedPoint_def, normalStepLength_self, zero_smul, sub_zero]

/-- Decomposition of the cell centroid `x_c` into its boundary projection `wallProjectedPoint` plus
the normal displacement `normalStepLength • n_hat_j`. -/
theorem eq_wallProjectedPoint_add_smul (x_c x_j n_hat_j : E) :
    x_c = wallProjectedPoint x_c x_j n_hat_j + normalStepLength x_c x_j n_hat_j • n_hat_j := by
  rw [wallProjectedPoint_def, sub_add_cancel]

@[simp, grind =]
theorem sub_wallProjectedPoint (x_c x_j n_hat_j : E) :
    x_c - wallProjectedPoint x_c x_j n_hat_j = normalStepLength x_c x_j n_hat_j • n_hat_j := by
  rw [wallProjectedPoint_def, sub_sub_cancel]

/-- For a unit normal `‖n_hat_j‖ = 1`, the displacement from `x_j` to `wallProjectedPoint` lies in
the boundary tangent hyperplane `⟪·, n_hat_j⟫ = 0`. -/
theorem inner_wallProjectedPoint_sub_normal {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) :
    ⟪wallProjectedPoint x_c x_j n_hat_j - x_j, n_hat_j⟫ = 0 := by
  have hsplit : wallProjectedPoint x_c x_j n_hat_j - x_j =
      (x_c - x_j) - normalStepLength x_c x_j n_hat_j • n_hat_j := by
    rw [wallProjectedPoint_def, sub_right_comm]
  rw [hsplit, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one, ← normalStepLength_def, sub_self]

/-- For a unit normal `‖n_hat_j‖ = 1`, the Euclidean distance between `x_c` and its boundary
projection `wallProjectedPoint` equals `|normalStepLength x_c x_j n_hat_j|`. -/
theorem norm_sub_wallProjectedPoint {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) :
    ‖x_c - wallProjectedPoint x_c x_j n_hat_j‖ = |normalStepLength x_c x_j n_hat_j| := by
  rw [sub_wallProjectedPoint, norm_smul, Real.norm_eq_abs, hn, mul_one]

/-- Pythagorean decomposition of the cell-to-face centroid distance into tangential skewness and
wall-normal step-length when `‖n_hat_j‖ = 1`. -/
theorem norm_sub_sq_eq_wallProjectedPoint_add_normalStepLength_sq {x_c x_j n_hat_j : E}
    (hn : ‖n_hat_j‖ = 1) :
    ‖x_c - x_j‖ ^ 2 =
      ‖wallProjectedPoint x_c x_j n_hat_j - x_j‖ ^ 2 + normalStepLength x_c x_j n_hat_j ^ 2 := by
  have hsplit : x_c - x_j =
      (wallProjectedPoint x_c x_j n_hat_j - x_j) +
        normalStepLength x_c x_j n_hat_j • n_hat_j := by
    rw [wallProjectedPoint_def]
    abel
  have horth : ⟪wallProjectedPoint x_c x_j n_hat_j - x_j,
      normalStepLength x_c x_j n_hat_j • n_hat_j⟫ = 0 := by
    rw [inner_smul_right, inner_wallProjectedPoint_sub_normal hn, mul_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, hn,
    mul_one, sq_abs]

/-- Finite-difference I wall-normal derivative formula `(u_c - u_b) / ⟪x_c - x_j, n_hat_j⟫`,
dividing the difference between the cell value `u_c` and known wall value `u_b` by the projected
normal distance `normalStepLength x_c x_j n_hat_j`. -/
def fdOneWallNormalDeriv (u_c u_b : ℝ) (x_c x_j n_hat_j : E) : ℝ :=
  (u_c - u_b) / normalStepLength x_c x_j n_hat_j

theorem fdOneWallNormalDeriv_def (u_c u_b : ℝ) (x_c x_j n_hat_j : E) :
    fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j =
      (u_c - u_b) / normalStepLength x_c x_j n_hat_j :=
  rfl

@[simp, grind =]
theorem fdOneWallNormalDeriv_self (u : ℝ) (x_c x_j n_hat_j : E) :
    fdOneWallNormalDeriv u u x_c x_j n_hat_j = 0 := by
  rw [fdOneWallNormalDeriv_def, sub_self, zero_div]

theorem fdOneWallNormalDeriv_const_add (u_c u_b c : ℝ) (x_c x_j n_hat_j : E) :
    fdOneWallNormalDeriv (u_c + c) (u_b + c) x_c x_j n_hat_j =
      fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j := by
  rw [fdOneWallNormalDeriv_def, fdOneWallNormalDeriv_def, add_sub_add_right_eq_sub]

theorem fdOneWallNormalDeriv_smul (r u_c u_b : ℝ) (x_c x_j n_hat_j : E) :
    fdOneWallNormalDeriv (r * u_c) (r * u_b) x_c x_j n_hat_j =
      r * fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j := by
  rw [fdOneWallNormalDeriv_def, fdOneWallNormalDeriv_def, ← mul_sub, mul_div_assoc]

/-- Simplex specialization of the Finite-Difference I wall-normal derivative on facet `i` of a
`d`-simplex `s` (`d ≥ 1`). -/
noncomputable def simplexFdOneWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) : ℝ :=
  fdOneWallNormalDeriv u_c u_b s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i)

theorem simplexFdOneWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) :
    simplexFdOneWallNormalDeriv s i u_c u_b =
      fdOneWallNormalDeriv u_c u_b s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  rfl

/-- On a `d`-simplex `s` (`d ≥ 1`), the wall-normal step-length from `s.faceOppositeCentroid i` to
`s.centroid` equals `s.height i / (d + 1)`. -/
theorem normalStepLength_simplex_centroid {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    normalStepLength s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) =
      s.height i / (d + 1) := by
  rw [normalStepLength_def, inner_centroid_sub_faceOppositeCentroid_unitInwardNormal]

/-- On a `d`-simplex `s` (`d ≥ 1`), the wall-normal step-length from `s.faceOppositeCentroid i` to
`s.centroid` is strictly positive. -/
theorem normalStepLength_simplex_centroid_pos {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    0 < normalStepLength s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) := by
  rw [normalStepLength_def]
  exact inner_centroid_sub_faceOppositeCentroid_unitInwardNormal_pos s i

theorem normalStepLength_simplex_centroid_ne_zero {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) :
    normalStepLength s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) ≠ 0 :=
  (normalStepLength_simplex_centroid_pos s i).ne'

/-- Explicit closed form for `wallProjectedPoint` of a simplex centroid along the facet median line
connecting `s.faceOppositeCentroid i` and `s.altitudeFoot i`: the tangential skewness vector is
`((d + 1)⁻¹) • (s.altitudeFoot i - s.faceOppositeCentroid i)`. -/
theorem wallProjectedPoint_centroid_sub_faceOppositeCentroid {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    wallProjectedPoint s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) -
      s.faceOppositeCentroid i =
      ((d : ℝ) + 1)⁻¹ • (s.altitudeFoot i - s.faceOppositeCentroid i) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  have hmed : s.centroid - s.faceOppositeCentroid i =
      ((d : ℝ) + 1)⁻¹ • (s.points i - s.faceOppositeCentroid i) := by
    have h := s.point_vsub_faceOppositeCentroid_eq_smul_vsub i
    simp only [vsub_eq_sub] at h
    rw [h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hn : normalStepLength s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) •
      unitInwardNormal s i =
      ((d : ℝ) + 1)⁻¹ • (s.points i - s.altitudeFoot i) := by
    rw [normalStepLength_simplex_centroid, div_eq_inv_mul, ← smul_smul,
      height_smul_unitInwardNormal]
  rw [wallProjectedPoint_def, sub_right_comm, hmed, hn, ← smul_sub]
  congr 1
  abel

/-- On any `d`-simplex `s` (`d ≥ 1`), the wall-projected cell centroid lies in the affine span of
the opposite facet `s.faceOpposite i`. -/
theorem wallProjectedPoint_centroid_mem_affineSpan_faceOpposite {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    wallProjectedPoint s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) ∈
      affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
  have heq : wallProjectedPoint s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) =
      AffineMap.lineMap (s.faceOppositeCentroid i) (s.altitudeFoot i) (((d : ℝ) + 1)⁻¹) := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← sub_eq_iff_eq_add]
    exact wallProjectedPoint_centroid_sub_faceOppositeCentroid s i
  rw [heq]
  exact AffineMap.lineMap_mem _ (s.faceOppositeCentroid_mem_affineSpan_face i)
    (s.altitudeFoot_mem_affineSpan_faceOpposite i)

/-- On any `d`-simplex `s` (`d ≥ 1`), `wallProjectedPoint` of `s.centroid` coincides identically
with the Euclidean orthogonal projection `(s.faceOpposite i).orthogonalProjectionSpan s.centroid`
onto the affine span of the opposite facet. -/
theorem wallProjectedPoint_centroid_eq_orthogonalProjectionSpan {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    wallProjectedPoint s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) =
      (s.faceOpposite i).orthogonalProjectionSpan s.centroid := by
  symm
  rw [Affine.Simplex.orthogonalProjectionSpan,
    EuclideanGeometry.coe_orthogonalProjection_eq_iff_mem]
  refine ⟨wallProjectedPoint_centroid_mem_affineSpan_faceOpposite s i, ?_⟩
  rw [vsub_eq_sub, sub_wallProjectedPoint]
  exact Submodule.smul_mem _ _ (unitInwardNormal_mem_direction_faceOpposite_orthogonal s i)

/-- Boundary-projection interpretation of Finite-Difference I: for any scalar field `u : E → ℝ`
taking the prescribed wall value `u_b` at `wallProjectedPoint x_c x_j n_hat_j` (in particular, under
any spatially constant Dirichlet wall condition `u = u_b` along the boundary hyperplane), FD-I
equals the exact wall-normal difference quotient rooted at `wallProjectedPoint` rather than `x_j`.
-/
theorem fdOneWallNormalDeriv_eq_projected_diffQuotient {u : E → ℝ} {u_b : ℝ} {x_c x_j n_hat_j : E}
    (hub : u (wallProjectedPoint x_c x_j n_hat_j) = u_b) :
    fdOneWallNormalDeriv (u x_c) u_b x_c x_j n_hat_j =
      (u (wallProjectedPoint x_c x_j n_hat_j + normalStepLength x_c x_j n_hat_j • n_hat_j) -
        u (wallProjectedPoint x_c x_j n_hat_j)) / normalStepLength x_c x_j n_hat_j := by
  rw [fdOneWallNormalDeriv_def, ← hub, ← eq_wallProjectedPoint_add_smul x_c x_j n_hat_j]

/-- When a continuous affine scalar field `u : E →ᴬ[ℝ] ℝ` takes the value `u_b` at
`wallProjectedPoint x_c x_j n_hat_j` (for instance, when `u` is constant along the wall), FD-I
recovers the exact directional derivative `fderiv ℝ u (wallProjectedPoint ...) n_hat_j`. -/
theorem fdOneWallNormalDeriv_continuousAffineMap_at_wallProjectedPoint
    (u : E →ᴬ[ℝ] ℝ) {u_b : ℝ} {x_c x_j n_hat_j : E}
    (hub : u (wallProjectedPoint x_c x_j n_hat_j) = u_b)
    (hh : normalStepLength x_c x_j n_hat_j ≠ 0) :
    fdOneWallNormalDeriv (u x_c) u_b x_c x_j n_hat_j =
      fderiv ℝ u (wallProjectedPoint x_c x_j n_hat_j) n_hat_j := by
  rw [fdOneWallNormalDeriv_eq_projected_diffQuotient hub, ← fderiv_continuousAffineMap_sub u
    (wallProjectedPoint x_c x_j n_hat_j), add_sub_cancel_left, ContinuousLinearMap.map_smul,
    smul_eq_mul, mul_div_cancel_left₀ _ hh]

/-- Skewness error formula for Finite-Difference I on continuous affine scalar fields: for a unit
normal `‖n_hat_j‖ = 1` and `normalStepLength x_c x_j n_hat_j ≠ 0`, when `u_b` is taken as the
face-centroid value `u x_j`, the error of FD-I relative to the exact wall-normal derivative
`fderiv ℝ u x_j n_hat_j` equals the orthogonal tangential skewness projection
`⟪gradient u x_j, wallProjectedPoint x_c x_j n_hat_j - x_j⟫ / normalStepLength x_c x_j n_hat_j`. -/
theorem fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv [CompleteSpace E]
    (u : E →ᴬ[ℝ] ℝ) {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1)
    (hh : normalStepLength x_c x_j n_hat_j ≠ 0) :
    fdOneWallNormalDeriv (u x_c) (u x_j) x_c x_j n_hat_j - fderiv ℝ u x_j n_hat_j =
      ⟪gradient u x_j, wallProjectedPoint x_c x_j n_hat_j - x_j⟫ /
        normalStepLength x_c x_j n_hat_j := by
  have horth := inner_wallProjectedPoint_sub_normal (x_c := x_c) (x_j := x_j) hn
  rw [fdOneWallNormalDeriv_def, ← inner_gradient_continuousAffineMap_sub u x_j x_c x_j,
    ← inner_gradient_left]
  have hsplit : x_c - x_j =
      (wallProjectedPoint x_c x_j n_hat_j - x_j) +
        (normalStepLength x_c x_j n_hat_j +
          ⟪wallProjectedPoint x_c x_j n_hat_j - x_j, n_hat_j⟫) • n_hat_j := by
    rw [horth, add_zero, wallProjectedPoint_def]
    abel
  rw [hsplit, horth, add_zero, inner_add_right, inner_smul_right, add_div,
    mul_div_cancel_left₀ _ hh, add_sub_cancel_right]

/-- Necessary and sufficient geometric condition for universal linear exactness of FD-I: for
`‖n_hat_j‖ = 1` and `normalStepLength x_c x_j n_hat_j ≠ 0`, `fdOneWallNormalDeriv` reproduces
`fderiv ℝ u x_j n_hat_j` for every continuous affine scalar field `u : E →ᴬ[ℝ] ℝ` if and only if
the cell centroid lies orthogonally above `x_j` (`wallProjectedPoint x_c x_j n_hat_j = x_j`). -/
theorem forall_fdOneWallNormalDeriv_eq_fderiv_iff [CompleteSpace E]
    {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) (hh : normalStepLength x_c x_j n_hat_j ≠ 0) :
    (∀ u : E →ᴬ[ℝ] ℝ,
      fdOneWallNormalDeriv (u x_c) (u x_j) x_c x_j n_hat_j = fderiv ℝ u x_j n_hat_j) ↔
      wallProjectedPoint x_c x_j n_hat_j = x_j := by
  constructor
  · intro hall
    set w := wallProjectedPoint x_c x_j n_hat_j - x_j
    have herr := fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv
      (innerSL ℝ w).toContinuousAffineMap hn hh
    rw [hall (innerSL ℝ w).toContinuousAffineMap, sub_self,
      continuousAffineMap_inner_const_gradient] at herr
    have hw0 : ⟪w, w⟫ = 0 := (div_eq_zero_iff.mp herr.symm).resolve_right hh
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hw0)
  · intro hproj u
    have herr := fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv u hn hh
    rw [hproj, sub_self, inner_zero_right, zero_div] at herr
    exact sub_eq_zero.mp herr

/-- Simplex skewness characterization for FD-I: on a `d`-simplex `s` (`d ≥ 1`), the projected cell
centroid coincides with the facet centroid `s.faceOppositeCentroid i` if and only if the altitude
foot `s.altitudeFoot i` coincides with `s.faceOppositeCentroid i`. -/
theorem wallProjectedPoint_centroid_eq_faceOppositeCentroid_iff {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    wallProjectedPoint s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i) =
      s.faceOppositeCentroid i ↔
      s.altitudeFoot i = s.faceOppositeCentroid i := by
  have hd : ((d : ℝ) + 1)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  rw [← sub_eq_zero, wallProjectedPoint_centroid_sub_faceOppositeCentroid,
    smul_eq_zero_iff_right hd, sub_eq_zero]

/-- On a `d`-simplex `s` (`d ≥ 1`), FD-I is exact for all continuous affine scalar fields
`u : E →ᴬ[ℝ] ℝ` at `s.faceOppositeCentroid i` if and only if the simplex is non-skewed at facet `i`,
meaning `s.altitudeFoot i = s.faceOppositeCentroid i`. -/
theorem forall_simplexFdOneWallNormalDeriv_eq_fderiv_iff [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) :
    (∀ u : E →ᴬ[ℝ] ℝ,
      simplexFdOneWallNormalDeriv s i (u s.centroid) (u (s.faceOppositeCentroid i)) =
        fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i)) ↔
      s.altitudeFoot i = s.faceOppositeCentroid i := by
  simp_rw [simplexFdOneWallNormalDeriv_def]
  rw [forall_fdOneWallNormalDeriv_eq_fderiv_iff (norm_unitInwardNormal s i)
    (normalStepLength_simplex_centroid_ne_zero s i),
    wallProjectedPoint_centroid_eq_faceOppositeCentroid_iff]

end FiniteDifferenceOne

/-! ### 2. Finite-Difference II and Unconditional Linear Exactness -/

section FiniteDifferenceTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary evaluation point `x_{c'} = x_j + ⟪x_c - x_j, n_hat_j⟫ • n_hat_j` located directly
above the boundary face centroid `x_j` at the normal height of the cell centroid `x_c`. -/
def fdTwoPoint (x_c x_j n_hat_j : E) : E :=
  x_j + normalStepLength x_c x_j n_hat_j • n_hat_j

theorem fdTwoPoint_def (x_c x_j n_hat_j : E) :
    fdTwoPoint x_c x_j n_hat_j = x_j + normalStepLength x_c x_j n_hat_j • n_hat_j :=
  rfl

@[simp, grind =]
theorem fdTwoPoint_self (x_j n_hat_j : E) :
    fdTwoPoint x_j x_j n_hat_j = x_j := by
  rw [fdTwoPoint_def, normalStepLength_self, zero_smul, add_zero]

@[simp, grind =]
theorem fdTwoPoint_sub_face (x_c x_j n_hat_j : E) :
    fdTwoPoint x_c x_j n_hat_j - x_j = normalStepLength x_c x_j n_hat_j • n_hat_j := by
  rw [fdTwoPoint_def, add_sub_cancel_left]

/-- Tangential shift anti-equality: the extrapolation offset `fdTwoPoint ... - x_c` is the exact
negation of the wall-projection skewness vector `wallProjectedPoint ... - x_j`. -/
theorem fdTwoPoint_sub_cell_eq_neg_wallProjectedPoint_sub (x_c x_j n_hat_j : E) :
    fdTwoPoint x_c x_j n_hat_j - x_c = -(wallProjectedPoint x_c x_j n_hat_j - x_j) := by
  rw [fdTwoPoint_def, wallProjectedPoint_def]
  abel

/-- For a unit normal `‖n_hat_j‖ = 1`, the extrapolation shift `fdTwoPoint ... - x_c` is purely
tangential (`⟪fdTwoPoint ... - x_c, n_hat_j⟫ = 0`). -/
theorem inner_fdTwoPoint_sub_cell_normal {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) :
    ⟪fdTwoPoint x_c x_j n_hat_j - x_c, n_hat_j⟫ = 0 := by
  rw [fdTwoPoint_sub_cell_eq_neg_wallProjectedPoint_sub, inner_neg_left,
    inner_wallProjectedPoint_sub_normal hn, neg_zero]

theorem fdTwoPoint_eq_cell_iff (x_c x_j n_hat_j : E) :
    fdTwoPoint x_c x_j n_hat_j = x_c ↔ wallProjectedPoint x_c x_j n_hat_j = x_j := by
  rw [← sub_eq_zero, fdTwoPoint_sub_cell_eq_neg_wallProjectedPoint_sub, neg_eq_zero, sub_eq_zero]

/-- Linearly extrapolated solution value `u_{c'} = u_c + ⟪grad_c, fdTwoPoint ... - x_c⟫` from the
cell centroid `x_c` to the point `fdTwoPoint x_c x_j n_hat_j` directly above `x_j`. -/
def fdTwoExtrapolatedVal (u_c : ℝ) (grad_c x_c x_j n_hat_j : E) : ℝ :=
  u_c + ⟪grad_c, fdTwoPoint x_c x_j n_hat_j - x_c⟫

theorem fdTwoExtrapolatedVal_def (u_c : ℝ) (grad_c x_c x_j n_hat_j : E) :
    fdTwoExtrapolatedVal u_c grad_c x_c x_j n_hat_j =
      u_c + ⟪grad_c, fdTwoPoint x_c x_j n_hat_j - x_c⟫ :=
  rfl

@[simp, grind =]
theorem fdTwoExtrapolatedVal_zero_grad (u_c : ℝ) (x_c x_j n_hat_j : E) :
    fdTwoExtrapolatedVal u_c 0 x_c x_j n_hat_j = u_c := by
  rw [fdTwoExtrapolatedVal_def, inner_zero_left, add_zero]

/-- Exact reproduction of `u (fdTwoPoint ...)` by `fdTwoExtrapolatedVal` for any continuous affine
scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem fdTwoExtrapolatedVal_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_c x_j n_hat_j : E) :
    fdTwoExtrapolatedVal (u x_c) (gradient u x_c) x_c x_j n_hat_j =
      u (fdTwoPoint x_c x_j n_hat_j) := by
  rw [fdTwoExtrapolatedVal_def, inner_gradient_continuousAffineMap_sub, add_sub_cancel]

/-- Finite-difference II wall-normal derivative formula `(u_{c'} - u_b) / ⟪x_c - x_j, n_hat_j⟫`
evaluated at the boundary face centroid `x_j`. -/
def fdTwoWallNormalDeriv (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E) : ℝ :=
  (fdTwoExtrapolatedVal u_c grad_c x_c x_j n_hat_j - u_b) / normalStepLength x_c x_j n_hat_j

theorem fdTwoWallNormalDeriv_def (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E) :
    fdTwoWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j =
      (fdTwoExtrapolatedVal u_c grad_c x_c x_j n_hat_j - u_b) / normalStepLength x_c x_j n_hat_j :=
  rfl

@[simp, grind =]
theorem fdTwoWallNormalDeriv_zero_grad (u_c u_b : ℝ) (x_c x_j n_hat_j : E) :
    fdTwoWallNormalDeriv u_c u_b 0 x_c x_j n_hat_j =
      fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j := by
  rw [fdTwoWallNormalDeriv_def, fdTwoExtrapolatedVal_zero_grad, fdOneWallNormalDeriv_def]

/-- Skewness-correction relation between Finite-Difference II and Finite-Difference I: FD-II equals
FD-I plus the tangential gradient correction
`⟪grad_c, fdTwoPoint x_c x_j n_hat_j - x_c⟫ / normalStepLength x_c x_j n_hat_j`. -/
theorem fdTwoWallNormalDeriv_eq_fdOne_add (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E) :
    fdTwoWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j =
      fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j +
        ⟪grad_c, fdTwoPoint x_c x_j n_hat_j - x_c⟫ / normalStepLength x_c x_j n_hat_j := by
  rw [fdTwoWallNormalDeriv_def, fdTwoExtrapolatedVal_def, fdOneWallNormalDeriv_def]
  ring

/-- When the cell gradient `grad_c` is purely wall-normal (`grad_c = γ • n_hat_j`) and
`‖n_hat_j‖ = 1`, the tangential extrapolation term vanishes and FD-II coincides with FD-I. -/
theorem fdTwoWallNormalDeriv_smul_normal_eq_fdOne (u_c u_b γ : ℝ) {x_c x_j n_hat_j : E}
    (hn : ‖n_hat_j‖ = 1) :
    fdTwoWallNormalDeriv u_c u_b (γ • n_hat_j) x_c x_j n_hat_j =
      fdOneWallNormalDeriv u_c u_b x_c x_j n_hat_j := by
  rw [fdTwoWallNormalDeriv_eq_fdOne_add, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm _ n_hat_j, inner_fdTwoPoint_sub_cell_normal hn, mul_zero, zero_div, add_zero]

/-- Algebraic decomposition of FD-II for any nonzero normal step-length `normalStepLength ≠ 0`. -/
theorem fdTwoWallNormalDeriv_eq_inner_add_residual (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E)
    (hh : normalStepLength x_c x_j n_hat_j ≠ 0) :
    fdTwoWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j =
      ⟪grad_c, n_hat_j⟫ +
        (u_c - u_b - ⟪grad_c, x_c - x_j⟫) / normalStepLength x_c x_j n_hat_j := by
  rw [fdTwoWallNormalDeriv_def, fdTwoExtrapolatedVal_def, fdTwoPoint_def]
  have hsplit : x_j + normalStepLength x_c x_j n_hat_j • n_hat_j - x_c =
      normalStepLength x_c x_j n_hat_j • n_hat_j - (x_c - x_j) := by abel
  rw [hsplit, inner_sub_right, inner_smul_right]
  have h1 : (u_c + (normalStepLength x_c x_j n_hat_j * ⟪grad_c, n_hat_j⟫ - ⟪grad_c, x_c - x_j⟫) -
      u_b) / normalStepLength x_c x_j n_hat_j =
      (normalStepLength x_c x_j n_hat_j * ⟪grad_c, n_hat_j⟫) /
        normalStepLength x_c x_j n_hat_j +
        (u_c - u_b - ⟪grad_c, x_c - x_j⟫) / normalStepLength x_c x_j n_hat_j := by ring
  rw [h1, mul_div_cancel_left₀ _ hh]

/-- Simplex specialization of the Finite-Difference II wall-normal derivative on facet `i` of a
`d`-simplex `s` (`d ≥ 1`). -/
noncomputable def simplexFdTwoWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) : ℝ :=
  fdTwoWallNormalDeriv u_c u_b grad_c s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i)

theorem simplexFdTwoWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) :
    simplexFdTwoWallNormalDeriv s i u_c u_b grad_c =
      fdTwoWallNormalDeriv u_c u_b grad_c s.centroid (s.faceOppositeCentroid i)
        (unitInwardNormal s i) :=
  rfl

/-- Linear exactness of Finite-Difference II at the boundary face centroid: for any continuous
affine scalar field `u : E →ᴬ[ℝ] ℝ`, unit normal `‖n_hat_j‖ = 1`, and nonzero normal step-length
`normalStepLength x_c x_j n_hat_j ≠ 0`, `fdTwoWallNormalDeriv` cancels the skewness error of FD-I
and reproduces `fderiv ℝ u x_j n_hat_j` exactly. -/
theorem fdTwoWallNormalDeriv_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    {x_c x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1) (hh : normalStepLength x_c x_j n_hat_j ≠ 0) :
    fdTwoWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_j n_hat_j =
      fderiv ℝ u x_j n_hat_j := by
  have herr := fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv u hn hh
  rw [fdTwoWallNormalDeriv_eq_fdOne_add, fdTwoPoint_sub_cell_eq_neg_wallProjectedPoint_sub,
    inner_neg_right, inner_gradient_continuousAffineMap_apply u x_c x_j,
    ← inner_gradient_left, neg_div]
  linarith

/-- Unconditional linear exactness of Finite-Difference II on any `d`-simplex `s` (`d ≥ 1`): for
every continuous affine scalar field `u : E →ᴬ[ℝ] ℝ` and facet `i`, `simplexFdTwoWallNormalDeriv`
equals the exact inward normal derivative
`fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i)` with zero extra geometric or
skewness assumptions. -/
theorem simplexFdTwoWallNormalDeriv_continuousAffineMap [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) :
    simplexFdTwoWallNormalDeriv s i (u s.centroid) (u (s.faceOppositeCentroid i))
        (gradient u s.centroid) =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  fdTwoWallNormalDeriv_continuousAffineMap u (norm_unitInwardNormal s i)
    (normalStepLength_simplex_centroid_ne_zero s i)

end FiniteDifferenceTwo

/-! ### 3. Finite-Difference III and Quadratic Boundary-Layer Sensitivity -/

section FiniteDifferenceThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Common-distance auxiliary evaluation point `x_p = x_j + h_bar • n_hat_j` located at prescribed
distance `h_bar` from the face centroid `x_j` along the inward wall normal `n_hat_j`. -/
def fdThreePoint (x_j n_hat_j : E) (h_bar : ℝ) : E :=
  x_j + h_bar • n_hat_j

theorem fdThreePoint_def (x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreePoint x_j n_hat_j h_bar = x_j + h_bar • n_hat_j :=
  rfl

@[simp, grind =]
theorem fdThreePoint_zero (x_j n_hat_j : E) :
    fdThreePoint x_j n_hat_j 0 = x_j := by
  rw [fdThreePoint_def, zero_smul, add_zero]

@[simp, grind =]
theorem fdThreePoint_sub_face (x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreePoint x_j n_hat_j h_bar - x_j = h_bar • n_hat_j := by
  rw [fdThreePoint_def, add_sub_cancel_left]

/-- Linearly extrapolated solution value
`u_p = u_c + ⟪grad_c, fdThreePoint x_j n_hat_j h_bar - x_c⟫` from the cell centroid `x_c` to the
common-step evaluation point `fdThreePoint`. -/
def fdThreeExtrapolatedVal (u_c : ℝ) (grad_c x_c x_j n_hat_j : E) (h_bar : ℝ) : ℝ :=
  u_c + ⟪grad_c, fdThreePoint x_j n_hat_j h_bar - x_c⟫

theorem fdThreeExtrapolatedVal_def (u_c : ℝ) (grad_c x_c x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreeExtrapolatedVal u_c grad_c x_c x_j n_hat_j h_bar =
      u_c + ⟪grad_c, fdThreePoint x_j n_hat_j h_bar - x_c⟫ :=
  rfl

@[simp, grind =]
theorem fdThreeExtrapolatedVal_zero_grad (u_c : ℝ) (x_c x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreeExtrapolatedVal u_c 0 x_c x_j n_hat_j h_bar = u_c := by
  rw [fdThreeExtrapolatedVal_def, inner_zero_left, add_zero]

/-- Exact reproduction of `u (fdThreePoint x_j n_hat_j h_bar)` by `fdThreeExtrapolatedVal` for any
continuous affine scalar field `u : E →ᴬ[ℝ] ℝ`. -/
theorem fdThreeExtrapolatedVal_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_c x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreeExtrapolatedVal (u x_c) (gradient u x_c) x_c x_j n_hat_j h_bar =
      u (fdThreePoint x_j n_hat_j h_bar) := by
  rw [fdThreeExtrapolatedVal_def, inner_gradient_continuousAffineMap_sub, add_sub_cancel]

/-- Finite-difference III wall-normal derivative formula `(u_p - u_b) / h_bar` using a prescribed
step-length `h_bar`. -/
def fdThreeWallNormalDeriv (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E) (h_bar : ℝ) : ℝ :=
  (fdThreeExtrapolatedVal u_c grad_c x_c x_j n_hat_j h_bar - u_b) / h_bar

theorem fdThreeWallNormalDeriv_def (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E) (h_bar : ℝ) :
    fdThreeWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j h_bar =
      (fdThreeExtrapolatedVal u_c grad_c x_c x_j n_hat_j h_bar - u_b) / h_bar :=
  rfl

/-- Simplex specialization of the Finite-Difference III wall-normal derivative on facet `i` of a
`d`-simplex `s` (`d ≥ 1`) with prescribed step-length `h_bar`. -/
noncomputable def simplexFdThreeWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) (h_bar : ℝ) : ℝ :=
  fdThreeWallNormalDeriv u_c u_b grad_c s.centroid (s.faceOppositeCentroid i)
    (unitInwardNormal s i) h_bar

theorem simplexFdThreeWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) (h_bar : ℝ) :
    simplexFdThreeWallNormalDeriv s i u_c u_b grad_c h_bar =
      fdThreeWallNormalDeriv u_c u_b grad_c s.centroid (s.faceOppositeCentroid i)
        (unitInwardNormal s i) h_bar :=
  rfl

/-- Specialization of `fdThreePoint` to `fdTwoPoint` when
`h_bar = normalStepLength x_c x_j n_hat_j`. -/
@[simp, grind =]
theorem fdThreePoint_normalStepLength (x_c x_j n_hat_j : E) :
    fdThreePoint x_j n_hat_j (normalStepLength x_c x_j n_hat_j) = fdTwoPoint x_c x_j n_hat_j :=
  rfl

/-- Specialization of `fdThreeExtrapolatedVal` to `fdTwoExtrapolatedVal` when
`h_bar = normalStepLength x_c x_j n_hat_j`. -/
@[simp, grind =]
theorem fdThreeExtrapolatedVal_normalStepLength (u_c : ℝ) (grad_c x_c x_j n_hat_j : E) :
    fdThreeExtrapolatedVal u_c grad_c x_c x_j n_hat_j (normalStepLength x_c x_j n_hat_j) =
      fdTwoExtrapolatedVal u_c grad_c x_c x_j n_hat_j :=
  rfl

/-- Finite-Difference III strictly generalizes Finite-Difference II: setting
`h_bar = normalStepLength x_c x_j n_hat_j` recovers `fdTwoWallNormalDeriv` identically. -/
@[simp, grind =]
theorem fdThreeWallNormalDeriv_eq_fdTwoWallNormalDeriv (u_c u_b : ℝ)
    (grad_c x_c x_j n_hat_j : E) :
    fdThreeWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j (normalStepLength x_c x_j n_hat_j) =
      fdTwoWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j :=
  rfl

/-- Simplex specialization of FD-III to FD-II when `h_bar` equals the cell's own normal step-length.
-/
theorem simplexFdThreeWallNormalDeriv_eq_simplexFdTwoWallNormalDeriv {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) :
    simplexFdThreeWallNormalDeriv s i u_c u_b grad_c
        (normalStepLength s.centroid (s.faceOppositeCentroid i) (unitInwardNormal s i)) =
      simplexFdTwoWallNormalDeriv s i u_c u_b grad_c :=
  rfl

/-- Exact algebraic decomposition of Finite-Difference III for any `h_bar ≠ 0`: FD-III splits into
the direct normal projection `⟪grad_c, n_hat_j⟫` of the cell gradient plus the linear-extrapolation
mismatch `(u_c - u_b - ⟪grad_c, x_c - x_j⟫) / h_bar`. -/
theorem fdThreeWallNormalDeriv_eq_inner_add_residual (u_c u_b : ℝ) (grad_c x_c x_j n_hat_j : E)
    {h_bar : ℝ} (hh : h_bar ≠ 0) :
    fdThreeWallNormalDeriv u_c u_b grad_c x_c x_j n_hat_j h_bar =
      ⟪grad_c, n_hat_j⟫ + (u_c - u_b - ⟪grad_c, x_c - x_j⟫) / h_bar := by
  rw [fdThreeWallNormalDeriv_def, fdThreeExtrapolatedVal_def, fdThreePoint_def]
  have hsplit : x_j + h_bar • n_hat_j - x_c = h_bar • n_hat_j - (x_c - x_j) := by abel
  rw [hsplit, inner_sub_right, inner_smul_right]
  have hdiv : (u_c + (h_bar * ⟪grad_c, n_hat_j⟫ - ⟪grad_c, x_c - x_j⟫) - u_b) / h_bar =
      (h_bar * ⟪grad_c, n_hat_j⟫) / h_bar + (u_c - u_b - ⟪grad_c, x_c - x_j⟫) / h_bar := by ring
  rw [hdiv, mul_div_cancel_left₀ _ hh]

/-- Linear exactness of Finite-Difference III at the boundary face centroid for arbitrary nonzero
step-length `h_bar ≠ 0`, unit normal `‖n_hat_j‖ = 1`, and arbitrary cell center `x_c`: FD-III is
invariant under `x_c` on affine fields and coincides with the FD-II value at `fdThreePoint`. -/
theorem fdThreeWallNormalDeriv_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_c x_j : E) {n_hat_j : E} {h_bar : ℝ} (hn : ‖n_hat_j‖ = 1) (hh : h_bar ≠ 0) :
    fdThreeWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_j n_hat_j h_bar =
      fderiv ℝ u x_j n_hat_j := by
  have hstep : normalStepLength (fdThreePoint x_j n_hat_j h_bar) x_j n_hat_j = h_bar :=
    normalStepLength_add_smul_normal hn h_bar
  have hindep : fdThreeWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_j n_hat_j h_bar =
      fdTwoWallNormalDeriv (u (fdThreePoint x_j n_hat_j h_bar)) (u x_j)
        (gradient u (fdThreePoint x_j n_hat_j h_bar))
        (fdThreePoint x_j n_hat_j h_bar) x_j n_hat_j := by
    rw [fdThreeWallNormalDeriv_def, fdThreeExtrapolatedVal_continuousAffineMap,
      fdTwoWallNormalDeriv_def, fdTwoExtrapolatedVal_continuousAffineMap, hstep]
    congr 2
    rw [fdTwoPoint_def, hstep, ← fdThreePoint_def]
  rw [hindep]
  exact fdTwoWallNormalDeriv_continuousAffineMap u hn (hstep.symm ▸ hh)

/-- Simplex linear exactness of Finite-Difference III for any `h_bar ≠ 0`. -/
theorem simplexFdThreeWallNormalDeriv_continuousAffineMap [CompleteSpace E] {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) {h_bar : ℝ} (hh : h_bar ≠ 0) :
    simplexFdThreeWallNormalDeriv s i (u s.centroid) (u (s.faceOppositeCentroid i))
        (gradient u s.centroid) h_bar =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  fdThreeWallNormalDeriv_continuousAffineMap u s.centroid (s.faceOppositeCentroid i)
    (norm_unitInwardNormal s i) hh

/-- Canonical quadratic wall-normal boundary-layer profile
`u(x) = u_b + α ⟪x - x_0, n_hat⟫ + (1 / 2) β ⟪x - x_0, n_hat⟫²` with wall value `u_b`, exact wall
normal derivative `α`, and wall-normal curvature `β`. -/
def quadraticWallProfile (u_b α β : ℝ) (x_0 n_hat x : E) : ℝ :=
  u_b + α * ⟪x - x_0, n_hat⟫ + (1 / 2 : ℝ) * β * ⟪x - x_0, n_hat⟫ ^ 2

theorem quadraticWallProfile_def (u_b α β : ℝ) (x_0 n_hat x : E) :
    quadraticWallProfile u_b α β x_0 n_hat x =
      u_b + α * ⟪x - x_0, n_hat⟫ + (1 / 2 : ℝ) * β * ⟪x - x_0, n_hat⟫ ^ 2 :=
  rfl

/-- Exact gradient vector `(α + β ⟪x - x_0, n_hat⟫) • n_hat` of `quadraticWallProfile`. -/
def quadraticWallProfileGrad (α β : ℝ) (x_0 n_hat x : E) : E :=
  (α + β * ⟪x - x_0, n_hat⟫) • n_hat

theorem quadraticWallProfileGrad_def (α β : ℝ) (x_0 n_hat x : E) :
    quadraticWallProfileGrad α β x_0 n_hat x = (α + β * ⟪x - x_0, n_hat⟫) • n_hat :=
  rfl

/-- At any boundary point `x_j` on the wall hyperplane `⟪x_j - x_0, n_hat⟫ = 0`,
`quadraticWallProfile` takes the wall value `u_b`. -/
theorem quadraticWallProfile_at_wall (u_b α β : ℝ) {x_0 x_j n_hat : E}
    (hxj : ⟪x_j - x_0, n_hat⟫ = 0) :
    quadraticWallProfile u_b α β x_0 n_hat x_j = u_b := by
  rw [quadraticWallProfile_def, hxj]
  ring

/-- When `⟪x_j - x_0, n_hat⟫ = 0`, the wall-normal coordinate `⟪x_c - x_0, n_hat⟫` of a cell point
`x_c` equals `normalStepLength x_c x_j n_hat`. -/
private lemma inner_sub_wall_eq_normalStepLength {x_0 x_j n_hat : E}
    (hxj : ⟪x_j - x_0, n_hat⟫ = 0) (x_c : E) :
    ⟪x_c - x_0, n_hat⟫ = normalStepLength x_c x_j n_hat := by
  have hsplit : x_c - x_0 = (x_c - x_j) + (x_j - x_0) := by abel
  rw [hsplit, inner_add_left, hxj, add_zero, normalStepLength_def]

/-- On `quadraticWallProfile`, Finite-Difference I evaluates to
`α + (1 / 2) β * normalStepLength x_c x_j n_hat`, which depends linearly on the cell height. -/
theorem fdOneWallNormalDeriv_quadraticWallProfile (u_b α β : ℝ) {x_0 x_c x_j n_hat : E}
    (hxj : ⟪x_j - x_0, n_hat⟫ = 0) (hh : normalStepLength x_c x_j n_hat ≠ 0) :
    fdOneWallNormalDeriv (quadraticWallProfile u_b α β x_0 n_hat x_c) u_b x_c x_j n_hat =
      α + (1 / 2 : ℝ) * β * normalStepLength x_c x_j n_hat := by
  rw [fdOneWallNormalDeriv_def, quadraticWallProfile_def, inner_sub_wall_eq_normalStepLength hxj]
  field_simp [hh]
  ring

/-- On `quadraticWallProfile`, Finite-Difference II with exact cell gradient also evaluates to
`α + (1 / 2) β * normalStepLength x_c x_j n_hat` (removing tangential skewness error, while
retaining the full first-order sensitivity to cell-height variations). -/
theorem fdTwoWallNormalDeriv_quadraticWallProfile (u_b α β : ℝ) {x_0 x_c x_j n_hat : E}
    (hn : ‖n_hat‖ = 1) (hxj : ⟪x_j - x_0, n_hat⟫ = 0)
    (hh : normalStepLength x_c x_j n_hat ≠ 0) :
    fdTwoWallNormalDeriv (quadraticWallProfile u_b α β x_0 n_hat x_c) u_b
        (quadraticWallProfileGrad α β x_0 n_hat x_c) x_c x_j n_hat =
      α + (1 / 2 : ℝ) * β * normalStepLength x_c x_j n_hat := by
  rw [quadraticWallProfileGrad_def, fdTwoWallNormalDeriv_smul_normal_eq_fdOne _ _ _ hn,
    fdOneWallNormalDeriv_quadraticWallProfile u_b α β hxj hh]

/-- First-order linear jump `(1 / 2) β (h_{c,1} - h_{c,2})` of FD-I and FD-II across two adjacent
boundary cells with distinct normal heights `h_{c,1}, h_{c,2}` on a quadratic boundary-layer
profile. -/
theorem fdTwoWallNormalDeriv_quadraticWallProfile_jump (u_b α β : ℝ)
    {x_0 x_c1 x_c2 x_j1 x_j2 n_hat : E} (hn : ‖n_hat‖ = 1)
    (hxj1 : ⟪x_j1 - x_0, n_hat⟫ = 0) (hxj2 : ⟪x_j2 - x_0, n_hat⟫ = 0)
    (hh1 : normalStepLength x_c1 x_j1 n_hat ≠ 0) (hh2 : normalStepLength x_c2 x_j2 n_hat ≠ 0) :
    fdTwoWallNormalDeriv (quadraticWallProfile u_b α β x_0 n_hat x_c1) u_b
        (quadraticWallProfileGrad α β x_0 n_hat x_c1) x_c1 x_j1 n_hat -
      fdTwoWallNormalDeriv (quadraticWallProfile u_b α β x_0 n_hat x_c2) u_b
        (quadraticWallProfileGrad α β x_0 n_hat x_c2) x_c2 x_j2 n_hat =
      (1 / 2 : ℝ) * β *
        (normalStepLength x_c1 x_j1 n_hat - normalStepLength x_c2 x_j2 n_hat) := by
  rw [fdTwoWallNormalDeriv_quadraticWallProfile u_b α β hn hxj1 hh1,
    fdTwoWallNormalDeriv_quadraticWallProfile u_b α β hn hxj2 hh2]
  ring

/-- Closed-form scalar response `h_c ↦ α + (1 / 2) β h_bar - (β / (2 h_bar)) (h_c - h_bar)²` of
Finite-Difference III with common step-length `h_bar` as a function of cell height `h_c`. -/
def fdThreeQuadraticFormula (α β h_bar h_c : ℝ) : ℝ :=
  α + (1 / 2 : ℝ) * β * h_bar - (β / (2 * h_bar)) * (h_c - h_bar) ^ 2

theorem fdThreeQuadraticFormula_def (α β h_bar h_c : ℝ) :
    fdThreeQuadraticFormula α β h_bar h_c =
      α + (1 / 2 : ℝ) * β * h_bar - (β / (2 * h_bar)) * (h_c - h_bar) ^ 2 :=
  rfl

/-- On `quadraticWallProfile`, Finite-Difference III with common step-length `h_bar ≠ 0` evaluates
to `fdThreeQuadraticFormula α β h_bar h_c`, isolating cell-height fluctuations inside the quadratic
perturbation `-(β / (2 * h_bar)) * (h_c - h_bar) ^ 2`. -/
theorem fdThreeWallNormalDeriv_quadraticWallProfile (u_b α β : ℝ) {x_0 x_c x_j n_hat : E}
    {h_bar : ℝ} (hn : ‖n_hat‖ = 1) (hxj : ⟪x_j - x_0, n_hat⟫ = 0) (hh : h_bar ≠ 0) :
    fdThreeWallNormalDeriv (quadraticWallProfile u_b α β x_0 n_hat x_c) u_b
        (quadraticWallProfileGrad α β x_0 n_hat x_c) x_c x_j n_hat h_bar =
      fdThreeQuadraticFormula α β h_bar (normalStepLength x_c x_j n_hat) := by
  rw [fdThreeWallNormalDeriv_eq_inner_add_residual _ _ _ _ _ _ hh, quadraticWallProfile_def,
    quadraticWallProfileGrad_def, inner_sub_wall_eq_normalStepLength hxj, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn,
    one_pow, mul_one, real_inner_comm (x_c - x_j) n_hat, ← normalStepLength_def,
    fdThreeQuadraticFormula_def]
  field_simp [hh]
  ring

/-- Derivative of `fdThreeQuadraticFormula α β h_bar` with respect to the cell height `h_c`. -/
theorem deriv_fdThreeQuadraticFormula (α β h_bar h_c : ℝ) :
    deriv (fdThreeQuadraticFormula α β h_bar) h_c = -(β / h_bar) * (h_c - h_bar) := by
  have hd : HasDerivAt (fdThreeQuadraticFormula α β h_bar) (-(β / h_bar) * (h_c - h_bar)) h_c := by
    unfold fdThreeQuadraticFormula
    have hsub : HasDerivAt (fun t : ℝ ↦ t - h_bar) 1 h_c := (hasDerivAt_id h_c).sub_const h_bar
    have hpow : HasDerivAt (fun t : ℝ ↦ (t - h_bar) ^ 2) ((2 : ℝ) * (h_c - h_bar) ^ 1 * 1) h_c :=
      hsub.pow 2
    have hmul : HasDerivAt (fun t : ℝ ↦ (β / (2 * h_bar)) * (t - h_bar) ^ 2)
        ((β / (2 * h_bar)) * ((2 : ℝ) * (h_c - h_bar) ^ 1 * 1)) h_c :=
      HasDerivAt.const_mul (β / (2 * h_bar)) hpow
    have htot := (hasDerivAt_const h_c (α + (1 / 2 : ℝ) * β * h_bar)).sub hmul
    convert htot using 1
    by_cases hh : h_bar = 0
    · subst hh
      simp
    · field_simp [hh]
      ring
  exact hd.deriv

/-- Stationarity of Finite-Difference III with respect to cell-height perturbations: at
`h_c = h_bar`, the first derivative of `fdThreeQuadraticFormula α β h_bar` vanishes identically
(`deriv = 0`), explaining why unifying the finite-difference step-length suppresses first-order
grid-irregularity noise. -/
@[simp, grind =]
theorem deriv_fdThreeQuadraticFormula_self (α β h_bar : ℝ) :
    deriv (fdThreeQuadraticFormula α β h_bar) h_bar = 0 := by
  rw [deriv_fdThreeQuadraticFormula, sub_self, mul_zero]

/-- Exact perturbation magnitude for FD-III around `h_bar > 0`: variations in cell height `h_c`
shift the FD-III wall-normal derivative by `(|β| / (2 * h_bar)) * (h_c - h_bar) ^ 2`. -/
theorem abs_fdThreeQuadraticFormula_sub_self_eq (α β : ℝ) {h_bar : ℝ} (hh : 0 < h_bar)
    (h_c : ℝ) :
    |fdThreeQuadraticFormula α β h_bar h_c - fdThreeQuadraticFormula α β h_bar h_bar| =
      (|β| / (2 * h_bar)) * (h_c - h_bar) ^ 2 := by
  rw [fdThreeQuadraticFormula_def, fdThreeQuadraticFormula_def, sub_self, zero_pow two_ne_zero,
    mul_zero, sub_zero, sub_sub_cancel_left, abs_neg, abs_mul, abs_div,
    abs_of_pos (mul_pos zero_lt_two hh), abs_sq]

end FiniteDifferenceThree

/-! ### 4. Face-Area-Weighted Centroids and Finite-Difference Formulae -/

section FaceAreaWeightedCentroid

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Maximum face area (or edge length in 2D) `max_{k ∈ faces} area k` across a nonempty finite set
of cell faces. -/
noncomputable def maxFaceArea (faces : Finset ι) (hfaces : faces.Nonempty) (area : ι → ℝ) : ℝ :=
  faces.sup' hfaces area

theorem maxFaceArea_def (faces : Finset ι) (hfaces : faces.Nonempty) (area : ι → ℝ) :
    maxFaceArea faces hfaces area = faces.sup' hfaces area :=
  rfl

theorem le_maxFaceArea {faces : Finset ι} (hfaces : faces.Nonempty) (area : ι → ℝ)
    {k : ι} (hk : k ∈ faces) :
    area k ≤ maxFaceArea faces hfaces area :=
  Finset.le_sup' area hk

theorem maxFaceArea_pos {faces : Finset ι} (hfaces : faces.Nonempty) {area : ι → ℝ}
    (harea : ∀ k ∈ faces, 0 < area k) :
    0 < maxFaceArea faces hfaces area := by
  rcases hfaces with ⟨k₀, hk₀⟩
  exact lt_of_lt_of_le (harea k₀ hk₀) (le_maxFaceArea ⟨k₀, hk₀⟩ area hk₀)

/-- Normalized face area `Â_{jk} = A_{jk} / max_{m ∈ faces} A_{jm}`. -/
noncomputable def normalizedFaceArea (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (k : ι) : ℝ :=
  area k / maxFaceArea faces hfaces area

theorem normalizedFaceArea_def (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (k : ι) :
    normalizedFaceArea faces hfaces area k = area k / maxFaceArea faces hfaces area :=
  rfl

theorem normalizedFaceArea_pos {faces : Finset ι} (hfaces : faces.Nonempty) {area : ι → ℝ}
    (harea : ∀ m ∈ faces, 0 < area m) {k : ι} (hk : k ∈ faces) :
    0 < normalizedFaceArea faces hfaces area k :=
  div_pos (harea k hk) (maxFaceArea_pos hfaces harea)

theorem normalizedFaceArea_le_one {faces : Finset ι} (hfaces : faces.Nonempty) {area : ι → ℝ}
    (harea : ∀ m ∈ faces, 0 < area m) {k : ι} (hk : k ∈ faces) :
    normalizedFaceArea faces hfaces area k ≤ 1 :=
  (div_le_one (maxFaceArea_pos hfaces harea)).mpr (le_maxFaceArea hfaces area hk)

/-- Face-area-weighted centroid `(∑_{k ∈ faces} Â_k^p)⁻¹ • ∑_{k ∈ faces} Â_k^p • faceCentroid k`
with exponent `p : ℕ` (`p = 2` in Nishikawa's default specification). -/
noncomputable def faceAreaWeightedCentroid (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (faceCentroid : ι → E) (p : ℕ) : E :=
  (∑ k ∈ faces, normalizedFaceArea faces hfaces area k ^ p)⁻¹ •
    ∑ k ∈ faces, (normalizedFaceArea faces hfaces area k ^ p) • faceCentroid k

theorem faceAreaWeightedCentroid_def (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (faceCentroid : ι → E) (p : ℕ) :
    faceAreaWeightedCentroid faces hfaces area faceCentroid p =
      (∑ k ∈ faces, normalizedFaceArea faces hfaces area k ^ p)⁻¹ •
        ∑ k ∈ faces, (normalizedFaceArea faces hfaces area k ^ p) • faceCentroid k :=
  rfl

/-- Bridge between `faceAreaWeightedCentroid` and `Finset.centerMass`. -/
theorem faceAreaWeightedCentroid_eq_centerMass (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (faceCentroid : ι → E) (p : ℕ) :
    faceAreaWeightedCentroid faces hfaces area faceCentroid p =
      faces.centerMass (fun k ↦ normalizedFaceArea faces hfaces area k ^ p) faceCentroid :=
  rfl

/-- Max-normalization cancellation invariance: whenever all face areas are strictly positive,
dividing by `maxFaceArea` cancels identically between numerator and denominator, so
`faceAreaWeightedCentroid` equals
`(∑_{k ∈ faces} area k ^ p)⁻¹ • ∑_{k ∈ faces} (area k ^ p) • faceCentroid k`. -/
theorem faceAreaWeightedCentroid_eq_unnormalized {faces : Finset ι} (hfaces : faces.Nonempty)
    {area : ι → ℝ} (harea : ∀ k ∈ faces, 0 < area k) (faceCentroid : ι → E) (p : ℕ) :
    faceAreaWeightedCentroid faces hfaces area faceCentroid p =
      (∑ k ∈ faces, area k ^ p)⁻¹ • ∑ k ∈ faces, (area k ^ p) • faceCentroid k := by
  set M := maxFaceArea faces hfaces area
  have hM : M ≠ 0 := (maxFaceArea_pos hfaces harea).ne'
  have hMp : (M ^ p)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero p hM)
  rw [faceAreaWeightedCentroid_eq_centerMass]
  have hw : (fun k ↦ normalizedFaceArea faces hfaces area k ^ p) =
      (M ^ p)⁻¹ • fun k ↦ area k ^ p := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, normalizedFaceArea_def, div_pow, div_eq_inv_mul]
  rw [hw, Finset.centerMass_smul_left _ _ hMp]
  rfl

/-- At `p = 0`, `faceAreaWeightedCentroid` reduces to the unweighted arithmetic mean of the face
centroids. -/
theorem faceAreaWeightedCentroid_zero (faces : Finset ι) (hfaces : faces.Nonempty)
    (area : ι → ℝ) (faceCentroid : ι → E) :
    faceAreaWeightedCentroid faces hfaces area faceCentroid 0 =
      (faces.card : ℝ)⁻¹ • ∑ k ∈ faces, faceCentroid k := by
  rw [faceAreaWeightedCentroid_def]
  simp only [pow_zero, one_smul, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- When all faces have equal positive area `A`, `faceAreaWeightedCentroid` reduces to the
arithmetic mean of the face centroids for every exponent `p : ℕ`. -/
theorem faceAreaWeightedCentroid_of_const_area {faces : Finset ι} (hfaces : faces.Nonempty)
    {area : ι → ℝ} {A : ℝ} (hA : 0 < A) (hconst : ∀ k ∈ faces, area k = A)
    (faceCentroid : ι → E) (p : ℕ) :
    faceAreaWeightedCentroid faces hfaces area faceCentroid p =
      (faces.card : ℝ)⁻¹ • ∑ k ∈ faces, faceCentroid k := by
  have hpos : ∀ k ∈ faces, 0 < area k := fun k hk ↦ (hconst k hk).symm ▸ hA
  have hAp : A ^ p ≠ 0 := pow_ne_zero p hA.ne'
  rw [faceAreaWeightedCentroid_eq_unnormalized hfaces hpos]
  have hnum : ∑ k ∈ faces, (area k ^ p) • faceCentroid k =
      (A ^ p) • ∑ k ∈ faces, faceCentroid k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [hconst k hk]
  have hden : ∑ k ∈ faces, area k ^ p = (faces.card : ℝ) * A ^ p := by
    rw [Finset.sum_congr rfl fun k hk ↦ by rw [hconst k hk], Finset.sum_const, nsmul_eq_mul]
  have hscalar : ((faces.card : ℝ) * A ^ p)⁻¹ * A ^ p = (faces.card : ℝ)⁻¹ := by
    field_simp [hAp]
  rw [hnum, hden, smul_smul, hscalar]

/-- Simplex specialization of the face-area-weighted centroid on a `d`-simplex `s` (`d ≥ 1`),
weighting each opposite-facet centroid `s.faceOppositeCentroid k` by the `p`-th power of its
normalized `(d - 1)`-dimensional facet measure `(s.faceOpposite k).volume`. -/
noncomputable def simplexFaceAreaWeightedCentroid {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (p : ℕ) : E :=
  faceAreaWeightedCentroid Finset.univ Finset.univ_nonempty (fun k ↦ (s.faceOpposite k).volume)
    (fun k ↦ s.faceOppositeCentroid k) p

theorem simplexFaceAreaWeightedCentroid_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (p : ℕ) :
    simplexFaceAreaWeightedCentroid s p =
      faceAreaWeightedCentroid Finset.univ Finset.univ_nonempty
        (fun k ↦ (s.faceOpposite k).volume) (fun k ↦ s.faceOppositeCentroid k) p :=
  rfl

/-- Unnormalized closed form of `simplexFaceAreaWeightedCentroid`: because every simplex facet has
strictly positive volume (`Affine.Simplex.volume_pos`), the maximum-area normalization cancels
identically. -/
theorem simplexFaceAreaWeightedCentroid_eq_unnormalized {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (p : ℕ) :
    simplexFaceAreaWeightedCentroid s p =
      (∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p)⁻¹ •
        ∑ k : Fin (d + 1), ((s.faceOpposite k).volume ^ p) • s.faceOppositeCentroid k :=
  faceAreaWeightedCentroid_eq_unnormalized Finset.univ_nonempty
    (fun k _ ↦ (s.faceOpposite k).volume_pos) _ p

private lemma sum_simplex_faceOpposite_volume_pow_pos {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (p : ℕ) :
    0 < ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p :=
  Finset.sum_pos (fun k _ ↦ pow_pos (s.faceOpposite k).volume_pos p) Finset.univ_nonempty

/-- Commandino mean-of-facet-centroids identity: on any `d`-simplex `s` (`d ≥ 1`), the unweighted
arithmetic mean of the `d + 1` opposite-facet centroids equals the geometric centroid `s.centroid`.
-/
theorem mean_faceOppositeCentroid_eq_centroid {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    ((d : ℝ) + 1)⁻¹ • ∑ k : Fin (d + 1), s.faceOppositeCentroid k = s.centroid := by
  have hsum_zero : ∑ k : Fin (d + 1), (s.faceOppositeCentroid k - s.centroid) = 0 := by
    have hcomm : ∀ k : Fin (d + 1),
        s.faceOppositeCentroid k - s.centroid = -(d : ℝ)⁻¹ • (s.points k - s.centroid) := by
      intro k
      have hc := s.faceOppositeCentroid_vsub_centroid_eq_smul_vsub k
      simp only [vsub_eq_sub] at hc
      rw [hc, show s.centroid - s.points k = -(s.points k - s.centroid) by abel, smul_neg, neg_smul]
    simp_rw [hcomm, ← Finset.smul_sum]
    have hw : ∑ k : Fin (d + 1), (s.points k - s.centroid) = 0 := by
      simpa [vsub_eq_sub] using s.centroid_weighted_vsub_eq_zero
    rw [hw, smul_zero]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one, sub_eq_zero] at hsum_zero
  rw [hsum_zero, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-- At `p = 0`, `simplexFaceAreaWeightedCentroid s 0` equals the geometric centroid `s.centroid`. -/
theorem simplexFaceAreaWeightedCentroid_zero {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d) :
    simplexFaceAreaWeightedCentroid s 0 = s.centroid := by
  rw [simplexFaceAreaWeightedCentroid_def, faceAreaWeightedCentroid_zero, Finset.card_univ,
    Fintype.card_fin, Nat.cast_add, Nat.cast_one, mean_faceOppositeCentroid_eq_centroid]

/-- Equifacet-simplex symmetry: whenever all `d + 1` facets of `s` have equal volume `A`, the
face-area-weighted centroid `simplexFaceAreaWeightedCentroid s p` coincides with `s.centroid` for
every exponent `p : ℕ`. -/
theorem simplexFaceAreaWeightedCentroid_eq_centroid_of_const_volume {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) {A : ℝ} (hconst : ∀ k : Fin (d + 1), (s.faceOpposite k).volume = A)
    (p : ℕ) :
    simplexFaceAreaWeightedCentroid s p = s.centroid := by
  have hA : 0 < A := hconst 0 ▸ (s.faceOpposite 0).volume_pos
  rw [simplexFaceAreaWeightedCentroid_def,
    faceAreaWeightedCentroid_of_const_area Finset.univ_nonempty hA (fun k _ ↦ hconst k),
    Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    mean_faceOppositeCentroid_eq_centroid]

/-- Every opposite-facet centroid of a `d`-simplex (`d ≥ 1`) lies in the convex hull of the simplex
vertices. -/
private lemma faceOppositeCentroid_mem_convexHull {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (k : Fin (d + 1)) :
    s.faceOppositeCentroid k ∈ convexHull ℝ (Set.range s.points) := by
  rw [Affine.Simplex.faceOppositeCentroid_eq_affineCombination]
  refine affineCombination_mem_convexHull (fun _ _ ↦ by positivity) ?_
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_inv_cancel₀ hd]

/-- Convex-hull containment: for every `d`-simplex `s` (`d ≥ 1`) and exponent `p : ℕ`,
`simplexFaceAreaWeightedCentroid s p` lies in `convexHull ℝ (Set.range s.points)`. -/
theorem simplexFaceAreaWeightedCentroid_mem_convexHull {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (p : ℕ) :
    simplexFaceAreaWeightedCentroid s p ∈ convexHull ℝ (Set.range s.points) := by
  rw [simplexFaceAreaWeightedCentroid_eq_unnormalized]
  exact (convex_convexHull ℝ (Set.range s.points)).centerMass_mem
    (fun k _ ↦ pow_nonneg (s.faceOpposite k).volume_pos.le p)
    (sum_simplex_faceOpposite_volume_pow_pos s p)
    (fun k _ ↦ faceOppositeCentroid_mem_convexHull s k)

/-- Exact closed-form inward wall-normal height of `simplexFaceAreaWeightedCentroid s p` above any
facet `i` of a `d`-simplex (`d ≥ 1`): the normal step-length equals the fraction of total `p`-th
power facet measure carried by the complementary facets `k ≠ i` multiplied by `s.height i / d`. -/
theorem normalStepLength_simplexFaceAreaWeightedCentroid {d : ℕ} [NeZero d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (p : ℕ) :
    normalStepLength (simplexFaceAreaWeightedCentroid s p) (s.faceOppositeCentroid i)
        (unitInwardNormal s i) =
      ((∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), (s.faceOpposite k).volume ^ p) /
        ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p) * (s.height i / d) := by
  set S : ℝ := ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p
  have hS : S ≠ 0 := (sum_simplex_faceOpposite_volume_pow_pos s p).ne'
  have hdiff : simplexFaceAreaWeightedCentroid s p - s.faceOppositeCentroid i =
      S⁻¹ • ∑ k : Fin (d + 1), ((s.faceOpposite k).volume ^ p) •
        (s.faceOppositeCentroid k - s.faceOppositeCentroid i) := by
    rw [simplexFaceAreaWeightedCentroid_eq_unnormalized]
    change S⁻¹ • (∑ k : Fin (d + 1), ((s.faceOpposite k).volume ^ p) • s.faceOppositeCentroid k) -
        s.faceOppositeCentroid i = _
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
    change S⁻¹ • (∑ k : Fin (d + 1), ((s.faceOpposite k).volume ^ p) • s.faceOppositeCentroid k) -
        s.faceOppositeCentroid i =
      S⁻¹ • ((∑ k : Fin (d + 1), ((s.faceOpposite k).volume ^ p) • s.faceOppositeCentroid k) -
        S • s.faceOppositeCentroid i)
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hS, one_smul]
  rw [normalStepLength_def, hdiff, inner_smul_left, RCLike.conj_to_real, sum_inner]
  have hcompl : (∑ k : Fin (d + 1),
      ⟪((s.faceOpposite k).volume ^ p) • (s.faceOppositeCentroid k - s.faceOppositeCentroid i),
        unitInwardNormal s i⟫) =
      ∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))),
        ((s.faceOpposite k).volume ^ p) * (s.height i / d) := by
    rw [← Finset.sum_compl_add_sum {i}]
    simp only [Finset.sum_singleton, sub_self, smul_zero, inner_zero_left, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hki : k ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp hk)
    have hfc : s.faceOppositeCentroid k - s.faceOppositeCentroid i =
        (d : ℝ)⁻¹ • (s.points i - s.points k) := by
      simpa [vsub_eq_sub] using s.faceOppositeCentroid_vsub_faceOppositeCentroid k i
    have hk_mem : s.points k ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) := by
      apply mem_affineSpan ℝ
      rw [Affine.Simplex.range_faceOpposite_points]
      exact Set.mem_image_of_mem s.points hki
    rw [inner_smul_left, RCLike.conj_to_real, hfc, inner_smul_left, RCLike.conj_to_real,
      inner_point_sub_mem_faceOpposite_unitInwardNormal s i hk_mem, div_eq_inv_mul]
  rw [hcompl, ← Finset.sum_mul, div_eq_mul_inv]
  ring

/-- For `d ≥ 2` (covering 2D triangles `d = 2` and 3D tetrahedra `d = 3`), the wall-normal height of
`simplexFaceAreaWeightedCentroid s p` above every facet `i` is strictly positive. -/
theorem normalStepLength_simplexFaceAreaWeightedCentroid_pos {d : ℕ} [Nat.AtLeastTwo d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (p : ℕ) :
    0 < normalStepLength (simplexFaceAreaWeightedCentroid s p) (s.faceOppositeCentroid i)
      (unitInwardNormal s i) := by
  rw [normalStepLength_simplexFaceAreaWeightedCentroid]
  have hcompl_ne : ({i}ᶜ : Finset (Fin (d + 1))).Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin, Finset.card_singleton,
      Nat.add_sub_cancel]
    exact lt_trans zero_lt_one (Nat.AtLeastTwo.one_lt (n := d))
  have hnum : 0 < ∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), (s.faceOpposite k).volume ^ p :=
    Finset.sum_pos (fun k _ ↦ pow_pos (s.faceOpposite k).volume_pos p) hcompl_ne
  have hden := sum_simplex_faceOpposite_volume_pow_pos s p
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans zero_lt_one (Nat.AtLeastTwo.one_lt (n := d)))
  exact mul_pos (div_pos hnum hden) (div_pos (s.height_pos i) hd)

theorem normalStepLength_simplexFaceAreaWeightedCentroid_ne_zero {d : ℕ} [Nat.AtLeastTwo d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (p : ℕ) :
    normalStepLength (simplexFaceAreaWeightedCentroid s p) (s.faceOppositeCentroid i)
      (unitInwardNormal s i) ≠ 0 :=
  (normalStepLength_simplexFaceAreaWeightedCentroid_pos s i p).ne'

/-- Strict upper bound `normalStepLength (simplexFaceAreaWeightedCentroid s p) ... < s.height i / d`
for `d ≥ 2`, reflecting that facet `i` carries strictly positive weight
`(s.faceOpposite i).volume ^ p > 0`. -/
theorem normalStepLength_simplexFaceAreaWeightedCentroid_lt {d : ℕ} [Nat.AtLeastTwo d]
    (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (p : ℕ) :
    normalStepLength (simplexFaceAreaWeightedCentroid s p) (s.faceOppositeCentroid i)
        (unitInwardNormal s i) < s.height i / d := by
  rw [normalStepLength_simplexFaceAreaWeightedCentroid]
  have hden := sum_simplex_faceOpposite_volume_pow_pos s p
  have hlt : ∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), (s.faceOpposite k).volume ^ p <
      ∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p := by
    rw [← Finset.sum_compl_add_sum {i}, Finset.sum_singleton]
    linarith [pow_pos (s.faceOpposite i).volume_pos p]
  have hfrac : (∑ k ∈ ({i}ᶜ : Finset (Fin (d + 1))), (s.faceOpposite k).volume ^ p) /
      (∑ k : Fin (d + 1), (s.faceOpposite k).volume ^ p) < 1 := (div_lt_one hden).mpr hlt
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (lt_trans zero_lt_one (Nat.AtLeastTwo.one_lt (n := d)))
  exact mul_lt_of_lt_one_left (div_pos (s.height_pos i) hd) hfrac

/-- Linearly extrapolated solution value `u_c + ⟪grad_c, x_fawc - x_c⟫` from the cell centroid `x_c`
to a face-area-weighted centroid `x_fawc`. -/
def fawcExtrapolatedVal (u_c : ℝ) (grad_c x_c x_fawc : E) : ℝ :=
  u_c + ⟪grad_c, x_fawc - x_c⟫

theorem fawcExtrapolatedVal_def (u_c : ℝ) (grad_c x_c x_fawc : E) :
    fawcExtrapolatedVal u_c grad_c x_c x_fawc = u_c + ⟪grad_c, x_fawc - x_c⟫ :=
  rfl

theorem fawcExtrapolatedVal_continuousAffineMap [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_c x_fawc : E) :
    fawcExtrapolatedVal (u x_c) (gradient u x_c) x_c x_fawc = u x_fawc := by
  rw [fawcExtrapolatedVal_def, inner_gradient_continuousAffineMap_sub, add_sub_cancel]

/-- Face-area-weighted-centroid finite-difference wall-normal derivative
`(fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_fawc x_j n_hat_j`,
evaluating the one-sided difference quotient from `x_fawc` using its own normal height above `x_j`.
-/
def fawcWallNormalDeriv (u_c u_b : ℝ) (grad_c x_c x_fawc x_j n_hat_j : E) : ℝ :=
  (fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_fawc x_j n_hat_j

theorem fawcWallNormalDeriv_def (u_c u_b : ℝ) (grad_c x_c x_fawc x_j n_hat_j : E) :
    fawcWallNormalDeriv u_c u_b grad_c x_c x_fawc x_j n_hat_j =
      (fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_fawc x_j n_hat_j :=
  rfl

/-- Alternative denominator variant
`(fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_c x_j n_hat_j`, retaining
the geometric-centroid normal distance in the denominator while replacing `x_{c'}` by `x_fawc` in
the numerator. -/
def fawcCellStepWallNormalDeriv (u_c u_b : ℝ) (grad_c x_c x_fawc x_j n_hat_j : E) : ℝ :=
  (fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_c x_j n_hat_j

theorem fawcCellStepWallNormalDeriv_def (u_c u_b : ℝ) (grad_c x_c x_fawc x_j n_hat_j : E) :
    fawcCellStepWallNormalDeriv u_c u_b grad_c x_c x_fawc x_j n_hat_j =
      (fawcExtrapolatedVal u_c grad_c x_c x_fawc - u_b) / normalStepLength x_c x_j n_hat_j :=
  rfl

/-- Exact scaling relation between `fawcCellStepWallNormalDeriv` (dividing by
`normalStepLength x_c x_j n_hat_j`) and `fawcWallNormalDeriv` (dividing by
`normalStepLength x_fawc x_j n_hat_j`). -/
theorem fawcCellStepWallNormalDeriv_eq_mul_fawcWallNormalDeriv (u_c u_b : ℝ)
    (grad_c x_c x_fawc x_j : E) {n_hat_j : E}
    (hfawc : normalStepLength x_fawc x_j n_hat_j ≠ 0) :
    fawcCellStepWallNormalDeriv u_c u_b grad_c x_c x_fawc x_j n_hat_j =
      (normalStepLength x_fawc x_j n_hat_j / normalStepLength x_c x_j n_hat_j) *
        fawcWallNormalDeriv u_c u_b grad_c x_c x_fawc x_j n_hat_j := by
  rw [fawcCellStepWallNormalDeriv_def, fawcWallNormalDeriv_def]
  field_simp [hfawc]

/-- On continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`, `fawcWallNormalDeriv` equals the FD-I
formula evaluated directly at `x_fawc`, so its discrepancy relative to `fderiv ℝ u x_j n_hat_j` is
governed by the tangential skewness of `x_fawc` (`wallProjectedPoint x_fawc x_j n_hat_j - x_j`). -/
theorem fawcWallNormalDeriv_continuousAffineMap_sub_fderiv [CompleteSpace E] (u : E →ᴬ[ℝ] ℝ)
    (x_c : E) {x_fawc x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1)
    (hfawc : normalStepLength x_fawc x_j n_hat_j ≠ 0) :
    fawcWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_fawc x_j n_hat_j -
        fderiv ℝ u x_j n_hat_j =
      ⟪gradient u x_j, wallProjectedPoint x_fawc x_j n_hat_j - x_j⟫ /
        normalStepLength x_fawc x_j n_hat_j := by
  rw [fawcWallNormalDeriv_def, fawcExtrapolatedVal_continuousAffineMap, ← fdOneWallNormalDeriv_def]
  exact fdOneWallNormalDeriv_continuousAffineMap_sub_fderiv u hn hfawc

/-- When `x_fawc` lies directly above `x_j` (`wallProjectedPoint x_fawc x_j n_hat_j = x_j`),
`fawcWallNormalDeriv` is exact on all continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`. -/
theorem fawcWallNormalDeriv_continuousAffineMap_of_wallProjectedPoint_eq [CompleteSpace E]
    (u : E →ᴬ[ℝ] ℝ) (x_c : E) {x_fawc x_j n_hat_j : E} (hn : ‖n_hat_j‖ = 1)
    (hproj : wallProjectedPoint x_fawc x_j n_hat_j = x_j)
    (hfawc : normalStepLength x_fawc x_j n_hat_j ≠ 0) :
    fawcWallNormalDeriv (u x_c) (u x_j) (gradient u x_c) x_c x_fawc x_j n_hat_j =
      fderiv ℝ u x_j n_hat_j := by
  have herr := fawcWallNormalDeriv_continuousAffineMap_sub_fderiv u x_c hn hfawc
  rw [hproj, sub_self, inner_zero_right, zero_div] at herr
  exact sub_eq_zero.mp herr

/-- Default `p = 2` simplex face-area-weighted-centroid wall-normal derivative on facet `i` of a
`d`-simplex `s` (`d ≥ 1`). -/
def simplexFawcWallNormalDeriv {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) (p : ℕ := 2) : ℝ :=
  fawcWallNormalDeriv u_c u_b grad_c s.centroid (simplexFaceAreaWeightedCentroid s p)
    (s.faceOppositeCentroid i) (unitInwardNormal s i)

theorem simplexFawcWallNormalDeriv_def {d : ℕ} [NeZero d] (s : Affine.Simplex ℝ E d)
    (i : Fin (d + 1)) (u_c u_b : ℝ) (grad_c : E) (p : ℕ) :
    simplexFawcWallNormalDeriv s i u_c u_b grad_c p =
      fawcWallNormalDeriv u_c u_b grad_c s.centroid (simplexFaceAreaWeightedCentroid s p)
        (s.faceOppositeCentroid i) (unitInwardNormal s i) :=
  rfl

/-- Exactness of `simplexFawcWallNormalDeriv` on continuous affine scalar fields `u : E →ᴬ[ℝ] ℝ`
when `u` is constant along the boundary facet (or evaluated against `u` at the wall projection of
`simplexFaceAreaWeightedCentroid s p`) for `d ≥ 2`. -/
theorem simplexFawcWallNormalDeriv_continuousAffineMap [CompleteSpace E] {d : ℕ}
    [Nat.AtLeastTwo d] (s : Affine.Simplex ℝ E d) (i : Fin (d + 1)) (u : E →ᴬ[ℝ] ℝ) {u_b : ℝ}
    (p : ℕ)
    (hub : u (wallProjectedPoint (simplexFaceAreaWeightedCentroid s p) (s.faceOppositeCentroid i)
      (unitInwardNormal s i)) = u_b) :
    simplexFawcWallNormalDeriv s i (u s.centroid) u_b (gradient u s.centroid) p =
      fderiv ℝ u (s.faceOppositeCentroid i) (unitInwardNormal s i) := by
  rw [simplexFawcWallNormalDeriv_def, fawcWallNormalDeriv_def,
    fawcExtrapolatedVal_continuousAffineMap, ← fdOneWallNormalDeriv_def,
    fdOneWallNormalDeriv_continuousAffineMap_at_wallProjectedPoint u hub
      (normalStepLength_simplexFaceAreaWeightedCentroid_ne_zero s i p),
    fderiv_continuousAffineMap_eq u _ (s.faceOppositeCentroid i)]

end FaceAreaWeightedCentroid

end Papers.arxiv_2101_11475
