module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving

/-!
# Algebraically Stable Runge–Kutta Tableaus and Lagrange Stage Extrapolation

Runge–Kutta consistency and Burrage–Butcher algebraic stability interfaces, concrete multi-stage
and single-stage algebraically stable Butcher tableaus (Qin–Zhang 2nd-order DIRK, Crouzeix
3rd-order DIRK, 2-stage 4th-order Gauss–Legendre, Backward Euler, and Implicit Midpoint), and
$(s + 2)$-point temporal Lagrange interpolation and stage extrapolation on real modules and
Banach spaces.

## Main declarations

- `IsConsistentTableau`, `rk_consistency_iff`, `isAlgebraicallyStable_iff_burrageButcher`,
  `sum_burrageButcherMatrix_bilinear`, `sum_burrageButcherMatrix_inner_nonneg`,
  `posSemidef_two_by_two_diag_offdiag`, `IsOrderFour`.
- `qinZhangTableau`, `crouzeixTableau`, `gaussLegendreTwoTableau_burrageButcherMatrix_eq_zero`,
  `gaussLegendreTwoTableau_isAlgebraicallyStable`, `gaussLegendreTwoTableau_isOrderFour`,
  `oneStage_ieq_tableaus_summary`.
- `interpTuple`, `interpRefNodes`, `interpPhysNodes`, `prepareStageExtrapZero`,
  `lagrangeExtrapPoly`, `lagrangeHistoryInterp`, `prepareStageExtrapSucc`,
  `gaussLegendreQuarticWitness`, `gaussLegendreQuarticWitness_one_add_nodes_pos`,
  `norm_sub_prepareStageExtrapSucc_le_pow`.

## Source correspondence

- `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):
  - Section 2 / Section 3.1 Runge–Kutta consistency: `IsConsistentTableau`, `rk_consistency_iff`.
  - Definition 3.1, Eqs. `(3.8)`–`(3.9)`: `isAlgebraicallyStable_iff_burrageButcher`,
    `sum_burrageButcherMatrix_bilinear`, `sum_burrageButcherMatrix_mul_nonneg`,
    `sum_burrageButcherMatrix_inner_nonneg`, `dotProduct_two_by_two_diag_offdiag`,
    `posSemidef_two_by_two_diag_offdiag`.
  - Remark 3.3, Eq. `(3.14)` (Qin–Zhang 2-stage 2nd-order DIRK): `qinZhangTableau`,
    `qinZhangTableau_isNodeConsistent`, `qinZhangTableau_isDiagonallyImplicit`,
    `qinZhangTableau_isOrderTwo`, `not_qinZhangTableau_isOrderThree`,
    `qinZhangTableau_burrageButcherMatrix_eq_zero`, `qinZhangTableau_isSymplecticTableau`,
    `qinZhangTableau_isAlgebraicallyStable`, `qinZhangTableau_weights_pos`,
    `isUnit_det_qinZhangTableau_matrix`.
  - Remark 3.3, Eq. `(3.15)` (Crouzeix 2-stage 3rd-order DIRK): `crouzeixTableau`,
    `crouzeixTableau_isNodeConsistent`, `crouzeixTableau_isDiagonallyImplicit`,
    `crouzeixTableau_isOrderThree`, `not_crouzeixTableau_isOrderFour`,
    `crouzeixTableau_burrageButcherMatrix`, `crouzeixTableau_isAlgebraicallyStable`,
    `not_crouzeixTableau_isSymplecticTableau`, `crouzeixTableau_weights_pos`,
    `isUnit_det_crouzeixTableau_matrix`.
  - Remark 3.3, Eq. `(3.16)` (2-stage 4th-order Gauss–Legendre): `IsOrderFour`,
    `gaussLegendreTwoTableau_burrageButcherMatrix_eq_zero`,
    `gaussLegendreTwoTableau_isAlgebraicallyStable`, `gaussLegendreTwoTableau_weights_pos`,
    `gaussLegendreTwoTableau_isOrderFour`, `det_gaussLegendreTwoTableau_matrix`,
    `isUnit_det_gaussLegendreTwoTableau_matrix`.
  - Remark 3.4 (1-stage Backward Euler and Implicit Midpoint): `backwardEulerTableau_weights_pos`,
    `implicitMidpointTableau_weights_pos`, `isUnit_det_backwardEulerTableau_matrix`,
    `isUnit_det_implicitMidpointTableau_matrix`, `oneStage_ieq_tableaus_summary`.
  - Section 3.1 / Section 3.2 $(s + 2)$-point Lagrange interpolation and stage extrapolation:
    `interpRefNodes`, `interpPhysNodes`, `prepareStageExtrapZero`, `lagrangeExtrapPoly`,
    `lagrangeHistoryInterp`, `prepareStageExtrapSucc`, `lagrangeHistoryInterp_poly_exact`,
    `prepareStageExtrapSucc_poly_exact`, `gaussLegendreQuarticWitness`,
    `prepareStageExtrapSucc_gaussLegendreQuarticWitness_eq_zero`,
    `gaussLegendreQuarticWitness_one_add_nodes_pos`, `norm_sub_prepareStageExtrapSucc_le_pow`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2101_00152

/-! ### Runge–Kutta Consistency, Fourth-Order Trees, and Algebraic Stability Interface -/

section ConsistencyAndOrder
variable {s : ℕ}
/-- A Butcher tableau is consistent if its stage abscissae equal the row sums `c_i = ∑_j a_{ij}`
and its quadrature weights sum to unity `∑_i b_i = 1`. -/
def IsConsistentTableau (T : ButcherTableau s) : Prop := T.IsNodeConsistent ∧ T.IsOrderOne
lemma isConsistentTableau_def (T : ButcherTableau s) :
    IsConsistentTableau T = (T.IsNodeConsistent ∧ T.IsOrderOne) := rfl
@[simp, grind =] lemma isConsistentTableau_iff {T : ButcherTableau s} :
    IsConsistentTableau T ↔ T.IsNodeConsistent ∧ T.IsOrderOne := Iff.rfl
/-- Equivalence between the explicit Runge–Kutta consistency equations `c_i = ∑_j a_{ij}` and
`∑_i b_i = 1` and `T.IsNodeConsistent ∧ T.IsOrderOne`. -/
theorem rk_consistency_iff (T : ButcherTableau s) :
    ((∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix i j) ∧ (∑ i : Fin s, T.weights i) = 1) ↔
      T.IsNodeConsistent ∧ T.IsOrderOne := by
  rw [ButcherTableau.isNodeConsistent_iff, ButcherTableau.isOrderOne_iff]
/-- Characterization of `IsConsistentTableau` via row sums and unit total quadrature weight. -/
theorem isConsistentTableau_iff_equations {T : ButcherTableau s} :
    IsConsistentTableau T ↔
      (∀ i : Fin s, T.nodes i = ∑ j : Fin s, T.matrix i j) ∧ (∑ i : Fin s, T.weights i) = 1 :=
  (rk_consistency_iff T).symm
/-- Classical fourth-order Butcher tree conditions on an `s`-stage Runge–Kutta tableau:
`T.IsOrderThree` together with `∑_i b_i c_i^3 = 1/4`, `∑_{i,j} b_i c_i a_{ij} c_j = 1/8`,
`∑_{i,j} b_i a_{ij} c_j^2 = 1/12`, and `∑_{i,j,k} b_i a_{ij} a_{jk} c_k = 1/24`. -/
def IsOrderFour (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24
lemma isOrderFour_def (T : ButcherTableau s) :
    IsOrderFour T = (T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24) := rfl
@[simp, grind =] lemma isOrderFour_iff {T : ButcherTableau s} :
    IsOrderFour T ↔ T.IsOrderThree ∧
      (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
      (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
      (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
        T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24 := Iff.rfl
/-- Fourth-order Butcher conditions imply third-order Butcher conditions. -/
theorem IsOrderFour.isOrderThree {T : ButcherTableau s} (h : IsOrderFour T) : T.IsOrderThree := h.1
/-- Fourth-order Butcher conditions imply second-order Butcher conditions. -/
theorem IsOrderFour.isOrderTwo {T : ButcherTableau s} (h : IsOrderFour T) : T.IsOrderTwo :=
  h.1.isOrderTwo
/-- Fourth-order Butcher conditions imply first-order Butcher consistency. -/
theorem IsOrderFour.isOrderOne {T : ButcherTableau s} (h : IsOrderFour T) : T.IsOrderOne :=
  h.1.isOrderOne
/-- Fourth-order Butcher conditions imply quadrature order `B(4)`. -/
theorem IsOrderFour.hasQuadratureOrder_four {T : ButcherTableau s} (h : IsOrderFour T) :
    T.HasQuadratureOrder 4 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  obtain ⟨h3, hcub, -, -, -⟩ := h
  obtain ⟨h2, hquad, -⟩ := ButcherTableau.isOrderThree_iff.mp h3
  obtain ⟨h1, hlin⟩ := ButcherTableau.isOrderTwo_iff.mp h2
  have h0 := ButcherTableau.isOrderOne_iff.mp h1
  intro k hk1 hk4; interval_cases k
  · simpa using h0
  · simpa [one_div] using hlin
  · simpa [one_div] using hquad
  · simpa [one_div] using hcub
end ConsistencyAndOrder

section AlgebraicStabilityInterface
/-- Direct equivalence between `ButcherTableau.IsAlgebraicallyStable` and `b_i ≥ 0` together with
positive semidefiniteness of `M_{ij} = b_i a_{ij} + b_j a_{ji} - b_i b_j`. -/
theorem isAlgebraicallyStable_iff_burrageButcher {s : ℕ} (T : ButcherTableau s) :
    T.IsAlgebraicallyStable ↔ (∀ i : Fin s, 0 ≤ T.weights i) ∧
      (Matrix.of fun i j : Fin s ↦ T.weights i * T.matrix i j + T.weights j * T.matrix j i -
        T.weights i * T.weights j).PosSemidef := by
  rw [ButcherTableau.isAlgebraicallyStable_iff, ← ButcherTableau.burrageButcherMatrix_def]
/-- For any symmetric kernel `K` (`K i j = K j i`), the Burrage–Butcher quadratic sum equals
`2 ∑_{i,j} b_i a_{ij} K_{ij} - ∑_{i,j} b_i b_j K_{ij}`. -/
theorem sum_burrageButcherMatrix_bilinear {s : ℕ} (T : ButcherTableau s)
    {K : Fin s → Fin s → ℝ} (hK : ∀ i j : Fin s, K i j = K j i) :
    (∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * K i j) =
      2 * (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * K i j) -
        ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.weights j * K i j := by
  simp_rw [ButcherTableau.burrageButcherMatrix_apply, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hswap : (∑ i : Fin s, ∑ j : Fin s, T.weights j * T.matrix j i * K i j) =
      ∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * K i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hK j i]
  rw [hswap]; ring
/-- Scalar quadratic form non-negativity `0 ≤ ∑_{i,j} M_{ij} x_i x_j` for algebraically stable
tableaus. -/
theorem sum_burrageButcherMatrix_mul_nonneg {s : ℕ} {T : ButcherTableau s}
    (hT : T.IsAlgebraicallyStable) (x : Fin s → ℝ) :
    0 ≤ ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * (x i * x j) := by
  refine ((ButcherTableau.isAlgebraicallyStable_iff.mp hT).2.sum_inner_nonneg (H := ℝ) x).trans_eq
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial]; ring
/-- Hilbert-space Gram sum non-negativity `0 ≤ ∑_{i,j} M_{ij} ⟪v_i, v_j⟫` for any algebraically
stable Butcher tableau `T` and stage tuple `v : Fin s → H` in a real inner product space `H`. -/
theorem sum_burrageButcherMatrix_inner_nonneg {s : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ButcherTableau s} (hT : T.IsAlgebraicallyStable)
    (v : Fin s → H) :
    0 ≤ ∑ i : Fin s, ∑ j : Fin s, T.burrageButcherMatrix i j * @inner ℝ H _ (v i) (v j) :=
  (ButcherTableau.isAlgebraicallyStable_iff.mp hT).2.sum_inner_nonneg v
/-- Quadratic form identity `xᵀ (c • [[1, -1], [-1, 1]]) x = c * (x_0 - x_1)^2`. -/
theorem dotProduct_two_by_two_diag_offdiag (c : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x ((c • Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1)) *ᵥ x) =
      c * (x 0 - x 1) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
/-- For `0 ≤ c`, the `2 × 2` symmetric matrix `c • [[1, -1], [-1, 1]]` is positive semidefinite. -/
theorem posSemidef_two_by_two_diag_offdiag {c : ℝ} (hc : 0 ≤ c) :
    (c • Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [star_trivial, dotProduct_two_by_two_diag_offdiag]
    exact mul_nonneg hc (sq_nonneg (x 0 - x 1))
end AlgebraicStabilityInterface

/-! ### Concrete Algebraically Stable Butcher Tableaus -/

section ConcreteTableaus
private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
private lemma sqrt_three_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! #### Qin and Zhang's 2-stage, 2nd-order DIRK tableau -/
/-- Qin and Zhang's 2-stage, 2nd-order diagonally implicit Runge–Kutta Butcher tableau with
`c = (1/4, 3/4)`, `A = [[1/4, 0], [1/2, 1/4]]`, and `b = (1/2, 1/2)`. -/
noncomputable def qinZhangTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 4 | 0, 1 => 0 | 1, 0 => 1 / 2 | _, _ => 1 / 4
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.1 with | 0 => 1 / 4 | _ => 3 / 4
lemma qinZhangTableau_def : qinZhangTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / 4 | 0, 1 => 0 | 1, 0 => 1 / 2 | _, _ => 1 / 4,
    fun _ ↦ 1 / 2, fun i ↦ match i.1 with | 0 => 1 / 4 | _ => 3 / 4⟩ := rfl
@[simp, grind =] lemma qinZhangTableau_matrix_zero_zero : qinZhangTableau.matrix 0 0 = 1 / 4 := rfl
@[simp, grind =] lemma qinZhangTableau_matrix_zero_one : qinZhangTableau.matrix 0 1 = 0 := rfl
@[simp, grind =] lemma qinZhangTableau_matrix_one_zero : qinZhangTableau.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma qinZhangTableau_matrix_one_one : qinZhangTableau.matrix 1 1 = 1 / 4 := rfl
@[simp, grind =] lemma qinZhangTableau_weights_apply (i : Fin 2) :
    qinZhangTableau.weights i = 1 / 2 := rfl
@[simp, grind =] lemma qinZhangTableau_nodes_zero : qinZhangTableau.nodes 0 = 1 / 4 := rfl
@[simp, grind =] lemma qinZhangTableau_nodes_one : qinZhangTableau.nodes 1 = 3 / 4 := rfl
/-- Qin and Zhang's 2-stage DIRK tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem qinZhangTableau_isNodeConsistent : qinZhangTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp; norm_num
/-- Qin and Zhang's 2-stage tableau is diagonally implicit (`a_{ij} = 0` for `i < j`). -/
theorem qinZhangTableau_isDiagonallyImplicit : qinZhangTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
/-- Qin and Zhang's tableau satisfies the classical order-1 Butcher condition. -/
theorem qinZhangTableau_isOrderOne : qinZhangTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; norm_num
/-- Qin and Zhang's tableau is consistent (`IsNodeConsistent` and `IsOrderOne`). -/
theorem qinZhangTableau_isConsistentTableau : IsConsistentTableau qinZhangTableau :=
  ⟨qinZhangTableau_isNodeConsistent, qinZhangTableau_isOrderOne⟩
/-- Qin and Zhang's tableau satisfies the classical order-2 Butcher conditions. -/
theorem qinZhangTableau_isOrderTwo : qinZhangTableau.IsOrderTwo :=
  ButcherTableau.isOrderTwo_iff.mpr
    ⟨qinZhangTableau_isOrderOne, by rw [Fin.sum_univ_two]; norm_num⟩
/-- Qin and Zhang's tableau satisfies quadrature order `B(2)`. -/
theorem qinZhangTableau_hasQuadratureOrder_two : qinZhangTableau.HasQuadratureOrder 2 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk2; interval_cases k <;> rw [Fin.sum_univ_two] <;> norm_num
/-- Sharpness of accuracy order: Qin and Zhang's 2-stage DIRK tableau is not of order 3. -/
theorem not_qinZhangTableau_isOrderThree : ¬ qinZhangTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  rintro ⟨-, hquad, -⟩; rw [Fin.sum_univ_two] at hquad; norm_num at hquad
/-- The Burrage–Butcher stability matrix of Qin and Zhang's DIRK tableau vanishes (`M = 0`). -/
theorem qinZhangTableau_burrageButcherMatrix_eq_zero :
    qinZhangTableau.burrageButcherMatrix = 0 := by
  ext i j; rw [ButcherTableau.burrageButcherMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num
/-- Qin and Zhang's 2-stage DIRK tableau is symplectic (`M = 0`). -/
theorem qinZhangTableau_isSymplecticTableau : qinZhangTableau.IsSymplecticTableau :=
  ButcherTableau.isSymplecticTableau_iff.mpr qinZhangTableau_burrageButcherMatrix_eq_zero
/-- Every quadrature weight of Qin and Zhang's tableau is strictly positive (`b_i = 1 / 2 > 0`). -/
theorem qinZhangTableau_weights_pos (i : Fin 2) : 0 < qinZhangTableau.weights i := by simp
/-- Qin and Zhang's 2-stage DIRK tableau is algebraically stable. -/
theorem qinZhangTableau_isAlgebraicallyStable : qinZhangTableau.IsAlgebraicallyStable :=
  qinZhangTableau_isSymplecticTableau.isAlgebraicallyStable fun i ↦
    (qinZhangTableau_weights_pos i).le
/-- The Runge–Kutta matrix of Qin and Zhang's tableau has determinant `1 / 16`. -/
theorem det_qinZhangTableau_matrix : qinZhangTableau.matrix.det = 1 / 16 := by
  rw [Matrix.det_fin_two]; norm_num
/-- The Runge–Kutta matrix of Qin and Zhang's tableau is invertible (`IsUnit det`). -/
theorem isUnit_det_qinZhangTableau_matrix : IsUnit qinZhangTableau.matrix.det := by
  rw [det_qinZhangTableau_matrix]; norm_num

/-! #### Crouzeix's 2-stage, 3rd-order DIRK tableau -/
/-- Crouzeix's 2-stage, 3rd-order diagonally implicit Runge–Kutta Butcher tableau with
`c = (1/2 + √3/6, 1/2 - √3/6)`, `A = [[1/2 + √3/6, 0], [-√3/3, 1/2 + √3/6]]`, `b = (1/2, 1/2)`. -/
noncomputable def crouzeixTableau : ButcherTableau 2 where
  matrix := Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / 2 + Real.sqrt 3 / 6 | 0, 1 => 0
    | 1, 0 => -Real.sqrt 3 / 3 | _, _ => 1 / 2 + Real.sqrt 3 / 6
  weights := fun _ ↦ 1 / 2
  nodes := fun i ↦ match i.1 with
    | 0 => 1 / 2 + Real.sqrt 3 / 6 | _ => 1 / 2 - Real.sqrt 3 / 6
lemma crouzeixTableau_def : crouzeixTableau =
    ⟨Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => 1 / 2 + Real.sqrt 3 / 6 | 0, 1 => 0
      | 1, 0 => -Real.sqrt 3 / 3 | _, _ => 1 / 2 + Real.sqrt 3 / 6,
    fun _ ↦ 1 / 2, fun i ↦ match i.1 with
      | 0 => 1 / 2 + Real.sqrt 3 / 6 | _ => 1 / 2 - Real.sqrt 3 / 6⟩ := rfl
@[simp, grind =] lemma crouzeixTableau_matrix_zero_zero :
    crouzeixTableau.matrix 0 0 = 1 / 2 + Real.sqrt 3 / 6 := rfl
@[simp, grind =] lemma crouzeixTableau_matrix_zero_one : crouzeixTableau.matrix 0 1 = 0 := rfl
@[simp, grind =] lemma crouzeixTableau_matrix_one_zero :
    crouzeixTableau.matrix 1 0 = -Real.sqrt 3 / 3 := rfl
@[simp, grind =] lemma crouzeixTableau_matrix_one_one :
    crouzeixTableau.matrix 1 1 = 1 / 2 + Real.sqrt 3 / 6 := rfl
@[simp, grind =] lemma crouzeixTableau_weights_apply (i : Fin 2) :
    crouzeixTableau.weights i = 1 / 2 := rfl
@[simp, grind =] lemma crouzeixTableau_nodes_zero :
    crouzeixTableau.nodes 0 = 1 / 2 + Real.sqrt 3 / 6 := rfl
@[simp, grind =] lemma crouzeixTableau_nodes_one :
    crouzeixTableau.nodes 1 = 1 / 2 - Real.sqrt 3 / 6 := rfl
/-- Crouzeix's 2-stage DIRK tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem crouzeixTableau_isNodeConsistent : crouzeixTableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_two]; fin_cases i <;> simp; ring
/-- Crouzeix's 2-stage tableau is diagonally implicit (`a_{ij} = 0` for `i < j`). -/
theorem crouzeixTableau_isDiagonallyImplicit : crouzeixTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
/-- Crouzeix's tableau satisfies the classical order-1 Butcher condition. -/
theorem crouzeixTableau_isOrderOne : crouzeixTableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_two]; norm_num
/-- Crouzeix's tableau is consistent (`IsNodeConsistent` and `IsOrderOne`). -/
theorem crouzeixTableau_isConsistentTableau : IsConsistentTableau crouzeixTableau :=
  ⟨crouzeixTableau_isNodeConsistent, crouzeixTableau_isOrderOne⟩
/-- Crouzeix's tableau satisfies the classical order-2 Butcher conditions. -/
theorem crouzeixTableau_isOrderTwo : crouzeixTableau.IsOrderTwo :=
  ButcherTableau.isOrderTwo_iff.mpr
    ⟨crouzeixTableau_isOrderOne, by rw [Fin.sum_univ_two]; simp; ring⟩
/-- Crouzeix's 2-stage DIRK tableau satisfies all classical order-3 Butcher conditions
(`∑ b_i = 1`, `∑ b_i c_i = 1/2`, `∑ b_i c_i^2 = 1/3`, and `∑_{i,j} b_i a_{ij} c_j = 1/6`). -/
theorem crouzeixTableau_isOrderThree : crouzeixTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨crouzeixTableau_isOrderTwo, ?_, ?_⟩
  · rw [Fin.sum_univ_two]; simp; nlinarith [sq_sqrt_three]
  · simp only [Fin.sum_univ_two, crouzeixTableau_weights_apply,
      crouzeixTableau_matrix_zero_zero, crouzeixTableau_matrix_zero_one,
      crouzeixTableau_matrix_one_zero, crouzeixTableau_matrix_one_one,
      crouzeixTableau_nodes_zero, crouzeixTableau_nodes_one]
    nlinarith [sq_sqrt_three]
/-- Crouzeix's tableau satisfies quadrature order `B(4)` on the reversed Gauss–Legendre nodes. -/
theorem crouzeixTableau_hasQuadratureOrder_four : crouzeixTableau.HasQuadratureOrder 4 := by
  rw [ButcherTableau.hasQuadratureOrder_iff]
  intro k hk1 hk4; interval_cases k
  · rw [Fin.sum_univ_two]; norm_num
  · rw [Fin.sum_univ_two]; simp; ring
  · rw [Fin.sum_univ_two]; simp; nlinarith [sq_sqrt_three]
  · rw [Fin.sum_univ_two]; simp
    have hcub : ∀ r : ℝ, (1 / 2 + r / 6) ^ 3 + (1 / 2 - r / 6) ^ 3 = 1 / 4 + r ^ 2 / 12 :=
      fun r ↦ by ring
    nlinarith [hcub (Real.sqrt 3), sq_sqrt_three]
/-- Sharpness of accuracy order: Crouzeix's 2-stage DIRK tableau is not of order 4. -/
theorem not_crouzeixTableau_isOrderFour : ¬ IsOrderFour crouzeixTableau := by
  rintro ⟨-, -, hmixed, -, -⟩
  simp only [Fin.sum_univ_two, crouzeixTableau_weights_apply,
    crouzeixTableau_matrix_zero_zero, crouzeixTableau_matrix_zero_one,
    crouzeixTableau_matrix_one_zero, crouzeixTableau_matrix_one_one,
    crouzeixTableau_nodes_zero, crouzeixTableau_nodes_one] at hmixed
  nlinarith [sq_sqrt_three, sqrt_three_pos]
/-- Explicit matrix formula `M = (1/4 + √3/6) • [[1, -1], [-1, 1]]` for Crouzeix's tableau. -/
theorem crouzeixTableau_burrageButcherMatrix :
    crouzeixTableau.burrageButcherMatrix =
      (1 / 4 + Real.sqrt 3 / 6) • Matrix.of (fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1) := by
  ext i j; rw [ButcherTableau.burrageButcherMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring
/-- Every quadrature weight of Crouzeix's tableau is strictly positive (`b_i = 1 / 2 > 0`). -/
theorem crouzeixTableau_weights_pos (i : Fin 2) : 0 < crouzeixTableau.weights i := by simp
/-- Crouzeix's 2-stage, 3rd-order DIRK tableau is algebraically stable. -/
theorem crouzeixTableau_isAlgebraicallyStable : crouzeixTableau.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff, crouzeixTableau_burrageButcherMatrix]
  exact ⟨fun i ↦ (crouzeixTableau_weights_pos i).le,
    posSemidef_two_by_two_diag_offdiag (by linarith [sqrt_three_pos])⟩
/-- Crouzeix's 2-stage, 3rd-order DIRK tableau is not symplectic (`M ≠ 0`). -/
theorem not_crouzeixTableau_isSymplecticTableau : ¬ crouzeixTableau.IsSymplecticTableau := by
  rw [ButcherTableau.isSymplecticTableau_iff]; intro h0
  have h00 : crouzeixTableau.burrageButcherMatrix 0 0 = 0 := by rw [h0]; rfl
  rw [crouzeixTableau_burrageButcherMatrix] at h00
  simp only [Matrix.smul_apply, Matrix.of_apply, ↓reduceIte, smul_eq_mul, mul_one] at h00
  linarith [sqrt_three_pos]
/-- The Runge–Kutta matrix of Crouzeix's DIRK tableau has determinant `(1 / 2 + √3 / 6)^2`. -/
theorem det_crouzeixTableau_matrix :
    crouzeixTableau.matrix.det = (1 / 2 + Real.sqrt 3 / 6) ^ 2 := by
  rw [Matrix.det_fin_two]; simp [sq]
/-- The Runge–Kutta matrix of Crouzeix's DIRK tableau is invertible (`IsUnit det`). -/
theorem isUnit_det_crouzeixTableau_matrix : IsUnit crouzeixTableau.matrix.det := by
  rw [det_crouzeixTableau_matrix, isUnit_iff_ne_zero]
  exact pow_ne_zero 2 (by linarith [sqrt_three_pos])

/-! #### Two-stage, 4th-order Gauss–Legendre tableau -/
/-- The Burrage–Butcher matrix of the 2-stage Gauss–Legendre tableau vanishes (`M = 0`). -/
theorem gaussLegendreTwoTableau_burrageButcherMatrix_eq_zero :
    gaussLegendreTwoTableau.burrageButcherMatrix = 0 :=
  ButcherTableau.isSymplecticTableau_iff.mp gaussLegendreTwoTableau_isSymplecticTableau
/-- Every quadrature weight of the 2-stage Gauss–Legendre tableau is strictly positive. -/
theorem gaussLegendreTwoTableau_weights_pos (i : Fin 2) :
    0 < gaussLegendreTwoTableau.weights i := by simp
/-- The 2-stage, 4th-order Gauss–Legendre tableau is algebraically stable. -/
theorem gaussLegendreTwoTableau_isAlgebraicallyStable :
    gaussLegendreTwoTableau.IsAlgebraicallyStable :=
  gaussLegendreTwoTableau_isSymplecticTableau.isAlgebraicallyStable fun i ↦
    (gaussLegendreTwoTableau_weights_pos i).le
/-- The 2-stage Gauss–Legendre tableau is consistent (`IsNodeConsistent` and `IsOrderOne`). -/
theorem gaussLegendreTwoTableau_isConsistentTableau :
    IsConsistentTableau gaussLegendreTwoTableau :=
  ⟨gaussLegendreTwoTableau_isNodeConsistent, gaussLegendreTwoTableau_isOrderOne⟩
/-- The 2-stage Gauss–Legendre tableau satisfies all eight fourth-order Butcher tree conditions. -/
theorem gaussLegendreTwoTableau_isOrderFour : IsOrderFour gaussLegendreTwoTableau :=
  ⟨gaussLegendreTwoTableau_isOrderThree, gaussLegendreTwoTableau_orderFour_bushy,
    gaussLegendreTwoTableau_orderFour_mixed, gaussLegendreTwoTableau_orderFour_tall,
    gaussLegendreTwoTableau_orderFour_chain⟩
/-- The Runge–Kutta matrix of the 2-stage Gauss–Legendre tableau has determinant `1 / 12`. -/
theorem det_gaussLegendreTwoTableau_matrix : gaussLegendreTwoTableau.matrix.det = 1 / 12 := by
  rw [Matrix.det_fin_two]; simp; nlinarith [sq_sqrt_three]
/-- The Runge–Kutta matrix of the 2-stage Gauss–Legendre tableau is invertible (`IsUnit det`). -/
theorem isUnit_det_gaussLegendreTwoTableau_matrix :
    IsUnit gaussLegendreTwoTableau.matrix.det := by
  rw [det_gaussLegendreTwoTableau_matrix]; norm_num
/-- The 2-stage Gauss–Legendre tableau is not diagonally implicit (`a_{01} = 1/4 - √3/6 ≠ 0`). -/
theorem not_gaussLegendreTwoTableau_isDiagonallyImplicit :
    ¬ gaussLegendreTwoTableau.IsDiagonallyImplicit := by
  rw [ButcherTableau.isDiagonallyImplicit_iff]; intro hdirk
  have h01 := hdirk 0 1 (by decide)
  rw [gaussLegendreTwoTableau_matrix_zero_one] at h01; nlinarith [sq_sqrt_three]

/-! #### Single-stage Backward Euler and Implicit Midpoint tableaus -/
/-- Backward Euler has strictly positive quadrature weight (`b_0 = 1 > 0`). -/
theorem backwardEulerTableau_weights_pos (i : Fin 1) : 0 < backwardEulerTableau.weights i := by
  simp
/-- Backward Euler's `1 × 1` Runge–Kutta matrix `(1)` has unit determinant. -/
theorem isUnit_det_backwardEulerTableau_matrix : IsUnit backwardEulerTableau.matrix.det := by
  rw [Matrix.det_unique]; simp
/-- Implicit Midpoint has strictly positive quadrature weight (`b_0 = 1 > 0`). -/
theorem implicitMidpointTableau_weights_pos (i : Fin 1) :
    0 < implicitMidpointTableau.weights i := by simp
/-- Implicit Midpoint's `1 × 1` Runge–Kutta matrix `(1/2)` has unit determinant. -/
theorem isUnit_det_implicitMidpointTableau_matrix :
    IsUnit implicitMidpointTableau.matrix.det := by
  rw [Matrix.det_unique]; norm_num
/-- Summary of the 1-stage `backwardEulerTableau` (order 1) and `implicitMidpointTableau`
(order 2): both are consistent, diagonally implicit, algebraically stable, and have positive
weights and invertible coefficient matrices. -/
theorem oneStage_ieq_tableaus_summary :
    (IsConsistentTableau backwardEulerTableau ∧ backwardEulerTableau.IsDiagonallyImplicit ∧
      backwardEulerTableau.IsAlgebraicallyStable ∧
      (∀ i : Fin 1, 0 < backwardEulerTableau.weights i) ∧
      IsUnit backwardEulerTableau.matrix.det ∧ ¬ backwardEulerTableau.IsOrderTwo) ∧
    (IsConsistentTableau implicitMidpointTableau ∧ implicitMidpointTableau.IsDiagonallyImplicit ∧
      implicitMidpointTableau.IsAlgebraicallyStable ∧
      (∀ i : Fin 1, 0 < implicitMidpointTableau.weights i) ∧
      IsUnit implicitMidpointTableau.matrix.det ∧ implicitMidpointTableau.IsOrderTwo ∧
      ¬ implicitMidpointTableau.IsOrderThree) :=
  ⟨⟨⟨backwardEulerTableau_isNodeConsistent, backwardEulerTableau_isOrderOne⟩,
    backwardEulerTableau_isDiagonallyImplicit, backwardEulerTableau_isAlgebraicallyStable,
    backwardEulerTableau_weights_pos, isUnit_det_backwardEulerTableau_matrix,
    not_backwardEulerTableau_isOrderTwo⟩,
   ⟨⟨implicitMidpointTableau_isNodeConsistent, implicitMidpointTableau_isOrderTwo.isOrderOne⟩,
    implicitMidpointTableau_isDiagonallyImplicit, implicitMidpointTableau_isAlgebraicallyStable,
    implicitMidpointTableau_weights_pos, isUnit_det_implicitMidpointTableau_matrix,
    implicitMidpointTableau_isOrderTwo, not_implicitMidpointTableau_isOrderThree⟩⟩
end ConcreteTableaus

/-! ### $(s + 2)$-Point Temporal Lagrange Interpolation and Stage Extrapolation -/

section InterpNodesAndTuples
/-- Assemble `(s + 2)` nodal values indexed by `Fin (s + 2)` from `v_prev` at `0`, `v_stage i` at
`i.castSucc.succ`, and `v_curr` at `Fin.last (s + 1)`. -/
def interpTuple {s : ℕ} {α : Type*} (v_prev : α) (v_stage : Fin s → α) (v_curr : α) :
    Fin (s + 2) → α := Fin.cons v_prev (Fin.snoc v_stage v_curr)
lemma interpTuple_def {s : ℕ} {α : Type*} (v_prev : α) (v_stage : Fin s → α) (v_curr : α) :
    interpTuple v_prev v_stage v_curr = Fin.cons v_prev (Fin.snoc v_stage v_curr) := rfl
@[simp, grind =] lemma interpTuple_zero {s : ℕ} {α : Type*} (v_prev : α) (v_stage : Fin s → α)
    (v_curr : α) : interpTuple v_prev v_stage v_curr 0 = v_prev := rfl
@[simp, grind =] lemma interpTuple_stage {s : ℕ} {α : Type*} (v_prev : α) (v_stage : Fin s → α)
    (v_curr : α) (i : Fin s) :
    interpTuple v_prev v_stage v_curr i.castSucc.succ = v_stage i := by simp [interpTuple_def]
@[simp, grind =] lemma interpTuple_last {s : ℕ} {α : Type*} (v_prev : α) (v_stage : Fin s → α)
    (v_curr : α) : interpTuple v_prev v_stage v_curr (Fin.last (s + 1)) = v_curr := by
  rw [interpTuple_def, ← Fin.succ_last s, Fin.cons_succ, Fin.snoc_last]
private lemma forall_fin_add_two {s : ℕ} {P : Fin (s + 2) → Prop}
    (h0 : P 0) (hstage : ∀ i : Fin s, P i.castSucc.succ) (hlast : P (Fin.last (s + 1))) :
    ∀ k : Fin (s + 2), P k :=
  Fin.cases h0 (fun m ↦ Fin.lastCases hlast hstage m)
/-- Reference `(s + 2)`-point interpolation nodes `0, c_0, ..., c_{s - 1}, 1` on `[0, 1]`. -/
def interpRefNodes {s : ℕ} (c : Fin s → ℝ) : Fin (s + 2) → ℝ := interpTuple 0 c 1
lemma interpRefNodes_def {s : ℕ} (c : Fin s → ℝ) : interpRefNodes c = interpTuple 0 c 1 := rfl
@[simp, grind =] lemma interpRefNodes_zero {s : ℕ} (c : Fin s → ℝ) : interpRefNodes c 0 = 0 := rfl
@[simp, grind =] lemma interpRefNodes_stage {s : ℕ} (c : Fin s → ℝ) (i : Fin s) :
    interpRefNodes c i.castSucc.succ = c i := by simp [interpRefNodes_def]
@[simp, grind =] lemma interpRefNodes_last {s : ℕ} (c : Fin s → ℝ) :
    interpRefNodes c (Fin.last (s + 1)) = 1 := by simp [interpRefNodes_def]
/-- Physical `(s + 2)`-point temporal interpolation nodes `t_prev + τ * interpRefNodes c k`. -/
def interpPhysNodes {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ) : Fin (s + 2) → ℝ :=
  fun k ↦ t_prev + τ * interpRefNodes c k
lemma interpPhysNodes_def {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ) :
    interpPhysNodes t_prev τ c = fun k ↦ t_prev + τ * interpRefNodes c k := rfl
@[simp, grind =] lemma interpPhysNodes_apply {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ)
    (k : Fin (s + 2)) : interpPhysNodes t_prev τ c k = t_prev + τ * interpRefNodes c k := rfl
@[grind =] lemma interpPhysNodes_zero {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ) :
    interpPhysNodes t_prev τ c 0 = t_prev := by simp
lemma interpPhysNodes_stage {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ) (i : Fin s) :
    interpPhysNodes t_prev τ c i.castSucc.succ = t_prev + c i * τ := by
  rw [interpPhysNodes_apply, interpRefNodes_stage, mul_comm]
@[grind =] lemma interpPhysNodes_last {s : ℕ} (t_prev τ : ℝ) (c : Fin s → ℝ) :
    interpPhysNodes t_prev τ c (Fin.last (s + 1)) = t_prev + τ := by simp
/-- Sampling `g : ℝ → α` at `t_prev`, `t_prev + c_i * τ`, and `t_prev + τ` coincides with
`g ∘ interpPhysNodes t_prev τ c`. -/
theorem interpTuple_comp_interpPhysNodes {s : ℕ} {α : Type*} (g : ℝ → α)
    (t_prev τ : ℝ) (c : Fin s → ℝ) :
    interpTuple (g t_prev) (fun i ↦ g (t_prev + c i * τ)) (g (t_prev + τ)) =
      fun k ↦ g (interpPhysNodes t_prev τ c k) := by
  funext k
  refine forall_fin_add_two (P := fun k ↦
    interpTuple (g t_prev) (fun i ↦ g (t_prev + c i * τ)) (g (t_prev + τ)) k =
      g (interpPhysNodes t_prev τ c k)) (by simp) ?_ (by simp) k
  intro i; rw [interpTuple_stage, interpPhysNodes_stage]
/-- Exact characterization of pairwise distinctness of `interpRefNodes c`: `c` is injective and
every stage abscissa avoids `0` and `1`. -/
theorem injective_interpRefNodes_iff {s : ℕ} {c : Fin s → ℝ} :
    Function.Injective (interpRefNodes c) ↔
      Function.Injective c ∧ ∀ i : Fin s, c i ≠ 0 ∧ c i ≠ 1 := by
  refine ⟨fun hinj ↦ ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩, fun ⟨hc, h01⟩ k₁ k₂ hk ↦ ?_⟩
  · have h := hinj (by simpa using hij : interpRefNodes c i.castSucc.succ =
      interpRefNodes c j.castSucc.succ)
    exact Fin.castSucc_injective s (Fin.succ_injective (s + 1) h)
  · intro h0
    exact Fin.succ_ne_zero i.castSucc
      (hinj (by simp [h0] : interpRefNodes c i.castSucc.succ = interpRefNodes c 0))
  · intro h1
    have h : i.castSucc.succ = (Fin.last s).succ := hinj (by simpa [Fin.succ_last] using h1)
    exact (Fin.castSucc_lt_last i).ne (Fin.succ_injective (s + 1) h)
  · refine forall_fin_add_two (P := fun k₁ ↦ ∀ k₂,
        interpRefNodes c k₁ = interpRefNodes c k₂ → k₁ = k₂) ?_ (fun i ↦ ?_) ?_ k₁ k₂ hk
    · refine forall_fin_add_two (fun _ ↦ rfl) (fun j hj ↦ ?_) (fun hj ↦ by norm_num at hj)
      simp only [interpRefNodes_zero, interpRefNodes_stage] at hj; exact ((h01 j).1 hj.symm).elim
    · refine forall_fin_add_two (fun hi ↦ ?_) (fun j hij ↦ ?_) (fun hi ↦ ?_)
      · simp only [interpRefNodes_stage, interpRefNodes_zero] at hi; exact ((h01 i).1 hi).elim
      · simp only [interpRefNodes_stage] at hij; rw [hc hij]
      · simp only [interpRefNodes_stage, interpRefNodes_last] at hi; exact ((h01 i).2 hi).elim
    · refine forall_fin_add_two (fun hj ↦ by norm_num at hj) (fun j hj ↦ ?_) (fun _ ↦ rfl)
      simp only [interpRefNodes_last, interpRefNodes_stage] at hj; exact ((h01 j).2 hj.symm).elim
/-- If `c` is injective and `c_i ∈ (0, 1)` for all `i`, then `interpRefNodes c` is injective. -/
theorem injective_interpRefNodes_of_mem_Ioo {s : ℕ} {c : Fin s → ℝ}
    (hc : Function.Injective c) (hIoo : ∀ i : Fin s, c i ∈ Set.Ioo (0 : ℝ) 1) :
    Function.Injective (interpRefNodes c) :=
  injective_interpRefNodes_iff.mpr ⟨hc, fun i ↦ ⟨(hIoo i).1.ne', (hIoo i).2.ne⟩⟩
/-- For `τ ≠ 0`, `interpPhysNodes t_prev τ c` is injective iff `interpRefNodes c` is injective. -/
theorem injective_interpPhysNodes_iff {s : ℕ} {t_prev τ : ℝ} (hτ : τ ≠ 0) {c : Fin s → ℝ} :
    Function.Injective (interpPhysNodes t_prev τ c) ↔ Function.Injective (interpRefNodes c) := by
  refine ⟨fun h k₁ k₂ hk ↦ h (by simp [hk]), fun h k₁ k₂ hk ↦ h ?_⟩
  simp only [interpPhysNodes_apply, add_right_inj] at hk; exact mul_left_cancel₀ hτ hk
/-- Every stage node of Qin and Zhang's 2-stage DIRK tableau lies in `(0, 1)`. -/
theorem qinZhangTableau_nodes_mem_Ioo (i : Fin 2) :
    qinZhangTableau.nodes i ∈ Set.Ioo (0 : ℝ) 1 := by fin_cases i <;> simp <;> norm_num
/-- All four reference interpolation points `0, 1/4, 3/4, 1` of Qin–Zhang are distinct. -/
theorem injective_interpRefNodes_qinZhangTableau :
    Function.Injective (interpRefNodes qinZhangTableau.nodes) := by
  refine injective_interpRefNodes_of_mem_Ioo ?_ qinZhangTableau_nodes_mem_Ioo
  intro i j hij; fin_cases i <;> fin_cases j
  · rfl
  · change (1 / 4 : ℝ) = 3 / 4 at hij; norm_num at hij
  · change (3 / 4 : ℝ) = 1 / 4 at hij; norm_num at hij
  · rfl
/-- Every stage node of Crouzeix's 2-stage DIRK tableau lies in `(0, 1)`. -/
theorem crouzeixTableau_nodes_mem_Ioo (i : Fin 2) :
    crouzeixTableau.nodes i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp <;> constructor <;> linarith [sqrt_three_pos, sqrt_three_lt_two]
/-- All four reference interpolation points `0, 1/2 + √3/6, 1/2 - √3/6, 1` of Crouzeix are
pairwise distinct. -/
theorem injective_interpRefNodes_crouzeixTableau :
    Function.Injective (interpRefNodes crouzeixTableau.nodes) := by
  refine injective_interpRefNodes_of_mem_Ioo ?_ crouzeixTableau_nodes_mem_Ioo
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> linarith [sqrt_three_pos]
/-- Every stage node of the 2-stage Gauss–Legendre tableau lies in `(0, 1)`. -/
theorem gaussLegendreTwoTableau_nodes_mem_Ioo (i : Fin 2) :
    gaussLegendreTwoTableau.nodes i ∈ Set.Ioo (0 : ℝ) 1 := by
  fin_cases i <;> simp <;> constructor <;> linarith [sqrt_three_pos, sqrt_three_lt_two]
/-- All four reference interpolation points `0, 1/2 - √3/6, 1/2 + √3/6, 1` of the 2-stage
Gauss–Legendre tableau are pairwise distinct. -/
theorem injective_interpRefNodes_gaussLegendreTwoTableau :
    Function.Injective (interpRefNodes gaussLegendreTwoTableau.nodes) := by
  refine injective_interpRefNodes_of_mem_Ioo ?_ gaussLegendreTwoTableau_nodes_mem_Ioo
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> linarith [sqrt_three_pos]
end InterpNodesAndTuples

section LagrangeStageExtrapolation

section InitialStep
variable {s : ℕ} {V : Type*}
/-- Initial-step (`n = 0`) constant stage preparation `u_{ih}^{0, *} = u_h^0`. -/
def prepareStageExtrapZero (v₀ : V) : Fin s → V := fun _ ↦ v₀
lemma prepareStageExtrapZero_def (v₀ : V) :
    prepareStageExtrapZero (s := s) v₀ = fun _ ↦ v₀ := rfl
@[simp, grind =] lemma prepareStageExtrapZero_apply (v₀ : V) (i : Fin s) :
    prepareStageExtrapZero (s := s) v₀ i = v₀ := rfl
end InitialStep

variable {s : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
/-- Reference-interval `(s + 2)`-point Lagrange interpolating polynomial on `V` reconstructed via
`Lagrange.nodalReconstruct`. -/
noncomputable def lagrangeExtrapPoly (c : Fin s → ℝ) (v_prev : V) (v_stage : Fin s → V)
    (v_curr : V) (θ : ℝ) : V :=
  Lagrange.nodalReconstruct (interpRefNodes c) (interpTuple v_prev v_stage v_curr) θ
lemma lagrangeExtrapPoly_def (c : Fin s → ℝ) (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeExtrapPoly c v_prev v_stage v_curr =
      Lagrange.nodalReconstruct (interpRefNodes c) (interpTuple v_prev v_stage v_curr) := rfl
@[simp, grind =] lemma lagrangeExtrapPoly_apply (c : Fin s → ℝ) (v_prev : V) (v_stage : Fin s → V)
    (v_curr : V) (θ : ℝ) :
    lagrangeExtrapPoly c v_prev v_stage v_curr θ =
      Lagrange.nodalReconstruct (interpRefNodes c) (interpTuple v_prev v_stage v_curr) θ := rfl
/-- Physical-time `(s + 2)`-point Lagrange history interpolant `u_h^*(t)` through
`(t_{n-1}, v_prev)`, `(t_{n-1} + c_i τ, v_stage i)`, and `(t_n, v_curr)`. -/
noncomputable def lagrangeHistoryInterp (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (t : ℝ) : V :=
  Lagrange.nodalReconstruct (interpPhysNodes t_prev τ c) (interpTuple v_prev v_stage v_curr) t
lemma lagrangeHistoryInterp_def (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr =
      Lagrange.nodalReconstruct (interpPhysNodes t_prev τ c)
        (interpTuple v_prev v_stage v_curr) := rfl
@[simp, grind =] lemma lagrangeHistoryInterp_apply (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (t : ℝ) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr t =
      Lagrange.nodalReconstruct (interpPhysNodes t_prev τ c)
        (interpTuple v_prev v_stage v_curr) t := rfl
/-- Subsequent-step (`n ≥ 1`) stage extrapolation evaluating `lagrangeHistoryInterp` at
`t_prev + τ + c_i * τ`. -/
noncomputable def prepareStageExtrapSucc (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) : Fin s → V :=
  fun i ↦ lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + τ + c i * τ)
lemma prepareStageExtrapSucc_def (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    prepareStageExtrapSucc t_prev τ c v_prev v_stage v_curr =
      fun i ↦ lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + τ + c i * τ) := rfl
@[simp, grind =] lemma prepareStageExtrapSucc_apply (t_prev τ : ℝ) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (i : Fin s) :
    prepareStageExtrapSucc t_prev τ c v_prev v_stage v_curr i =
      lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + τ + c i * τ) := rfl

/-! #### Submodule invariance -/
/-- Submodule membership of `interpTuple` when `v_prev`, `v_stage i`, and `v_curr` lie in `U`. -/
theorem interpTuple_mem {U : Submodule ℝ V} {v_prev : V} {v_stage : Fin s → V} {v_curr : V}
    (hprev : v_prev ∈ U) (hstage : ∀ i : Fin s, v_stage i ∈ U) (hcurr : v_curr ∈ U)
    (k : Fin (s + 2)) : interpTuple v_prev v_stage v_curr k ∈ U :=
  forall_fin_add_two (P := fun k ↦ interpTuple v_prev v_stage v_curr k ∈ U)
    (by simpa using hprev) (fun i ↦ by simpa using hstage i) (by simpa using hcurr) k
/-- Submodule invariance of `prepareStageExtrapZero`. -/
theorem prepareStageExtrapZero_mem {U : Submodule ℝ V} {v₀ : V} (hv₀ : v₀ ∈ U) (i : Fin s) :
    prepareStageExtrapZero (s := s) v₀ i ∈ U := hv₀
/-- Submodule invariance of `lagrangeExtrapPoly`. -/
theorem lagrangeExtrapPoly_mem {U : Submodule ℝ V} (c : Fin s → ℝ)
    {v_prev : V} {v_stage : Fin s → V} {v_curr : V}
    (hprev : v_prev ∈ U) (hstage : ∀ i : Fin s, v_stage i ∈ U) (hcurr : v_curr ∈ U) (θ : ℝ) :
    lagrangeExtrapPoly c v_prev v_stage v_curr θ ∈ U := by
  rw [lagrangeExtrapPoly_apply, Lagrange.nodalReconstruct_apply]
  exact U.sum_mem fun k _ ↦ U.smul_mem _ (interpTuple_mem hprev hstage hcurr k)
/-- Submodule invariance of `lagrangeHistoryInterp`. -/
theorem lagrangeHistoryInterp_mem {U : Submodule ℝ V} (t_prev τ : ℝ) (c : Fin s → ℝ)
    {v_prev : V} {v_stage : Fin s → V} {v_curr : V}
    (hprev : v_prev ∈ U) (hstage : ∀ i : Fin s, v_stage i ∈ U) (hcurr : v_curr ∈ U) (t : ℝ) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr t ∈ U := by
  rw [lagrangeHistoryInterp_apply, Lagrange.nodalReconstruct_apply]
  exact U.sum_mem fun k _ ↦ U.smul_mem _ (interpTuple_mem hprev hstage hcurr k)
/-- Submodule invariance of `prepareStageExtrapSucc`. -/
theorem prepareStageExtrapSucc_mem {U : Submodule ℝ V} (t_prev τ : ℝ) (c : Fin s → ℝ)
    {v_prev : V} {v_stage : Fin s → V} {v_curr : V}
    (hprev : v_prev ∈ U) (hstage : ∀ i : Fin s, v_stage i ∈ U) (hcurr : v_curr ∈ U)
    (i : Fin s) : prepareStageExtrapSucc t_prev τ c v_prev v_stage v_curr i ∈ U :=
  lagrangeHistoryInterp_mem t_prev τ c hprev hstage hcurr (t_prev + τ + c i * τ)

/-! #### Exact nodal interpolation and time-step scaling invariance -/
/-- Exact nodal interpolation of `lagrangeExtrapPoly` at reference node `0`. -/
theorem lagrangeExtrapPoly_zero {c : Fin s → ℝ} (hc : Function.Injective (interpRefNodes c))
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeExtrapPoly c v_prev v_stage v_curr 0 = v_prev := by
  rw [lagrangeExtrapPoly_apply, ← interpRefNodes_zero c]
  exact (Lagrange.nodalReconstruct_node hc (interpTuple v_prev v_stage v_curr) 0).trans
    (interpTuple_zero v_prev v_stage v_curr)
/-- Exact nodal interpolation of `lagrangeExtrapPoly` at reference stage node `c_i`. -/
theorem lagrangeExtrapPoly_stage {c : Fin s → ℝ} (hc : Function.Injective (interpRefNodes c))
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (i : Fin s) :
    lagrangeExtrapPoly c v_prev v_stage v_curr (c i) = v_stage i := by
  rw [lagrangeExtrapPoly_apply, ← interpRefNodes_stage c i]
  exact (Lagrange.nodalReconstruct_node hc (interpTuple v_prev v_stage v_curr)
    i.castSucc.succ).trans (interpTuple_stage v_prev v_stage v_curr i)
/-- Exact nodal interpolation of `lagrangeExtrapPoly` at reference node `1`. -/
theorem lagrangeExtrapPoly_one {c : Fin s → ℝ} (hc : Function.Injective (interpRefNodes c))
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeExtrapPoly c v_prev v_stage v_curr 1 = v_curr := by
  rw [lagrangeExtrapPoly_apply, ← interpRefNodes_last c]
  exact (Lagrange.nodalReconstruct_node hc (interpTuple v_prev v_stage v_curr)
    (Fin.last (s + 1))).trans (interpTuple_last v_prev v_stage v_curr)
/-- Exact nodal interpolation of `lagrangeHistoryInterp` at the left endpoint `t_prev`. -/
theorem lagrangeHistoryInterp_prev {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr t_prev = v_prev := by
  have hphys := (injective_interpPhysNodes_iff (t_prev := t_prev) hτ).mpr hc
  have hnode := Lagrange.nodalReconstruct_node hphys (interpTuple v_prev v_stage v_curr) 0
  rwa [interpPhysNodes_zero, interpTuple_zero, ← lagrangeHistoryInterp_apply] at hnode
/-- Exact nodal interpolation of `lagrangeHistoryInterp` at each stage time `t_prev + c_i * τ`. -/
theorem lagrangeHistoryInterp_stage {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (i : Fin s) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + c i * τ) = v_stage i := by
  have hphys := (injective_interpPhysNodes_iff (t_prev := t_prev) hτ).mpr hc
  rw [lagrangeHistoryInterp_apply, ← interpPhysNodes_stage t_prev τ c i]
  exact (Lagrange.nodalReconstruct_node hphys (interpTuple v_prev v_stage v_curr)
    i.castSucc.succ).trans (interpTuple_stage v_prev v_stage v_curr i)
/-- Exact nodal interpolation of `lagrangeHistoryInterp` at the right endpoint `t_prev + τ`. -/
theorem lagrangeHistoryInterp_curr {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + τ) = v_curr := by
  have hphys := (injective_interpPhysNodes_iff (t_prev := t_prev) hτ).mpr hc
  rw [lagrangeHistoryInterp_apply, ← interpPhysNodes_last t_prev τ c]
  exact (Lagrange.nodalReconstruct_node hphys (interpTuple v_prev v_stage v_curr)
    (Fin.last (s + 1))).trans (interpTuple_last v_prev v_stage v_curr)
/-- Affine scaling identity `lagrangeHistoryInterp ... (t_prev + τ * θ) = lagrangeExtrapPoly ... θ`
for `τ ≠ 0`. -/
theorem lagrangeHistoryInterp_affine {t_prev τ : ℝ} (hτ : τ ≠ 0) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (θ : ℝ) :
    lagrangeHistoryInterp t_prev τ c v_prev v_stage v_curr (t_prev + τ * θ) =
      lagrangeExtrapPoly c v_prev v_stage v_curr θ := by
  rw [lagrangeHistoryInterp_apply, lagrangeExtrapPoly_apply, interpPhysNodes_def]
  exact Lagrange.nodalReconstruct_affine hτ (interpTuple v_prev v_stage v_curr) θ
/-- Time-step scaling invariance of `prepareStageExtrapSucc` for `τ ≠ 0`. -/
theorem prepareStageExtrapSucc_eq_lagrangeExtrapPoly {t_prev τ : ℝ} (hτ : τ ≠ 0)
    (c : Fin s → ℝ) (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    prepareStageExtrapSucc t_prev τ c v_prev v_stage v_curr =
      fun i ↦ lagrangeExtrapPoly c v_prev v_stage v_curr (1 + c i) := by
  funext i
  rw [prepareStageExtrapSucc_apply, show t_prev + τ + c i * τ = t_prev + τ * (1 + c i) by ring,
    lagrangeHistoryInterp_affine hτ]
/-- Explicit `Lagrange.nodalReconstruct` representation of `prepareStageExtrapSucc` at `1 + c_i`
when `τ ≠ 0`. -/
theorem prepareStageExtrapSucc_eq_nodalReconstruct {t_prev τ : ℝ} (hτ : τ ≠ 0)
    (c : Fin s → ℝ) (v_prev : V) (v_stage : Fin s → V) (v_curr : V) (i : Fin s) :
    prepareStageExtrapSucc t_prev τ c v_prev v_stage v_curr i =
      Lagrange.nodalReconstruct (interpRefNodes c)
        (interpTuple v_prev v_stage v_curr) (1 + c i) :=
  congrFun (prepareStageExtrapSucc_eq_lagrangeExtrapPoly hτ c v_prev v_stage v_curr) i
/-- Invariance of `prepareStageExtrapSucc` under shifts of `t_prev` and nonzero step rescalings. -/
theorem prepareStageExtrapSucc_indep_time_and_step {t₁ t₂ τ₁ τ₂ : ℝ}
    (hτ₁ : τ₁ ≠ 0) (hτ₂ : τ₂ ≠ 0) (c : Fin s → ℝ)
    (v_prev : V) (v_stage : Fin s → V) (v_curr : V) :
    prepareStageExtrapSucc t₁ τ₁ c v_prev v_stage v_curr =
      prepareStageExtrapSucc t₂ τ₂ c v_prev v_stage v_curr := by
  rw [prepareStageExtrapSucc_eq_lagrangeExtrapPoly hτ₁,
    prepareStageExtrapSucc_eq_lagrangeExtrapPoly hτ₂]

/-! #### Exact reproduction of vector-valued polynomials of degree at most `s + 1` -/
/-- Exact monomial reproduction `t ↦ (t ^ m) • w` (`m ≤ s + 1`) by `lagrangeHistoryInterp`. -/
theorem lagrangeHistoryInterp_monomial_exact {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0) {m : ℕ} (hm : m ≤ s + 1)
    (w : V) (t : ℝ) :
    lagrangeHistoryInterp t_prev τ c ((t_prev ^ m) • w)
        (fun i ↦ ((t_prev + c i * τ) ^ m) • w) (((t_prev + τ) ^ m) • w) t = (t ^ m) • w := by
  let ξ := interpPhysNodes t_prev τ c
  have hξ : Function.Injective ξ := (injective_interpPhysNodes_iff hτ).mpr hc
  have hpoly := Lagrange.nodalReconstruct_eval_poly (M := s + 1) hξ
    (p := Polynomial.X ^ m) (by simpa using hm) t
  simp only [Lagrange.nodalReconstruct_apply, Polynomial.eval_pow, Polynomial.eval_X,
    smul_eq_mul] at hpoly
  rw [lagrangeHistoryInterp_apply,
    interpTuple_comp_interpPhysNodes (fun r : ℝ ↦ (r ^ m) • w) t_prev τ c,
    Lagrange.nodalReconstruct_apply]
  simp_rw [smul_smul, ← Finset.sum_smul]
  change (∑ j : Fin (s + 2), (Lagrange.basis Finset.univ ξ j).eval t * ξ j ^ m) • w = (t ^ m) • w
  rw [hpoly]
/-- Exact reproduction of vector-valued polynomials `P(t) = ∑_{m = 0}^{s + 1} t^m • w_m` of
degree at most `s + 1` by `lagrangeHistoryInterp` for all `t : ℝ`. -/
theorem lagrangeHistoryInterp_poly_exact {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    (w : Fin (s + 2) → V) (t : ℝ) :
    let P : ℝ → V := fun r ↦ ∑ m : Fin (s + 2), (r ^ (m : ℕ)) • w m
    lagrangeHistoryInterp t_prev τ c (P t_prev) (fun i ↦ P (t_prev + c i * τ))
        (P (t_prev + τ)) t = P t := by
  intro P
  let ξ := interpPhysNodes t_prev τ c
  rw [lagrangeHistoryInterp_apply, interpTuple_comp_interpPhysNodes P t_prev τ c,
    Lagrange.nodalReconstruct_apply]
  change (∑ j : Fin (s + 2), (Lagrange.basis Finset.univ ξ j).eval t •
      ∑ m : Fin (s + 2), (ξ j ^ (m : ℕ)) • w m) = ∑ m : Fin (s + 2), (t ^ (m : ℕ)) • w m
  simp_rw [Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm : (m : ℕ) ≤ s + 1 := Nat.le_of_lt_succ m.isLt
  have hmono := lagrangeHistoryInterp_monomial_exact (t_prev := t_prev) hc hτ hm (w m) t
  rwa [lagrangeHistoryInterp_apply,
    interpTuple_comp_interpPhysNodes (fun r : ℝ ↦ (r ^ (m : ℕ)) • w m) t_prev τ c,
    Lagrange.nodalReconstruct_apply] at hmono
/-- Exact stage extrapolation on vector-valued polynomials `P(t) = ∑_{m = 0}^{s + 1} t^m • w_m`
of degree at most `s + 1`. -/
theorem prepareStageExtrapSucc_poly_exact {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    (w : Fin (s + 2) → V) (i : Fin s) :
    let P : ℝ → V := fun r ↦ ∑ m : Fin (s + 2), (r ^ (m : ℕ)) • w m
    prepareStageExtrapSucc t_prev τ c (P t_prev) (fun j ↦ P (t_prev + c j * τ))
        (P (t_prev + τ)) i = P (t_prev + τ + c i * τ) :=
  lagrangeHistoryInterp_poly_exact hc hτ w (t_prev + τ + c i * τ)
/-- Scalar polynomial exactness of `lagrangeHistoryInterp` for `p.natDegree ≤ s + 1`. -/
theorem lagrangeHistoryInterp_eval_poly {t_prev τ : ℝ} {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c)) (hτ : τ ≠ 0)
    {p : ℝ[X]} (hp : p.natDegree ≤ s + 1) (t : ℝ) :
    lagrangeHistoryInterp t_prev τ c (p.eval t_prev)
        (fun i ↦ p.eval (t_prev + c i * τ)) (p.eval (t_prev + τ)) t = p.eval t := by
  have hξ : Function.Injective (interpPhysNodes t_prev τ c) :=
    (injective_interpPhysNodes_iff hτ).mpr hc
  rw [lagrangeHistoryInterp_apply, interpTuple_comp_interpPhysNodes (fun r ↦ p.eval r) t_prev τ c]
  exact Lagrange.nodalReconstruct_eval_poly (M := s + 1) hξ hp t
end LagrangeStageExtrapolation

/-! ### Accuracy Ceiling of 4-Point Stage Extrapolation for 4th-Order Gauss–Legendre -/

section GaussLegendreExtrapolationLimitation
/-- Quartic nodal polynomial `p(t) = t * (t - c_0) * (t - c_1) * (t - 1)` for the 2-stage
Gauss–Legendre abscissae `c_0, c_1`, vanishing at all four interpolation nodes on `[0, 1]`. -/
noncomputable def gaussLegendreQuarticWitness (t : ℝ) : ℝ :=
  t * (t - gaussLegendreTwoTableau.nodes 0) * (t - gaussLegendreTwoTableau.nodes 1) * (t - 1)
lemma gaussLegendreQuarticWitness_def (t : ℝ) :
    gaussLegendreQuarticWitness t =
      t * (t - gaussLegendreTwoTableau.nodes 0) *
        (t - gaussLegendreTwoTableau.nodes 1) * (t - 1) := rfl
@[simp, grind =] lemma gaussLegendreQuarticWitness_zero : gaussLegendreQuarticWitness 0 = 0 := by
  simp [gaussLegendreQuarticWitness_def]
@[simp, grind =] lemma gaussLegendreQuarticWitness_node (i : Fin 2) :
    gaussLegendreQuarticWitness (gaussLegendreTwoTableau.nodes i) = 0 := by
  fin_cases i <;> simp [gaussLegendreQuarticWitness_def]
@[simp, grind =] lemma gaussLegendreQuarticWitness_one : gaussLegendreQuarticWitness 1 = 0 := by
  simp [gaussLegendreQuarticWitness_def]
/-- All four reference nodal values of `gaussLegendreQuarticWitness` on `[0, 1]` vanish. -/
@[simp, grind =] theorem gaussLegendreQuarticWitness_interpRefNodes (k : Fin 4) :
    gaussLegendreQuarticWitness (interpRefNodes gaussLegendreTwoTableau.nodes k) = 0 := by
  refine forall_fin_add_two (P := fun k ↦
    gaussLegendreQuarticWitness (interpRefNodes gaussLegendreTwoTableau.nodes k) = 0) ?_ ?_ ?_ k
  · rw [interpRefNodes_zero]; exact gaussLegendreQuarticWitness_zero
  · intro i; rw [interpRefNodes_stage]; exact gaussLegendreQuarticWitness_node i
  · rw [interpRefNodes_last]; exact gaussLegendreQuarticWitness_one
/-- On `gaussLegendreQuarticWitness`, 4-point `prepareStageExtrapSucc` predicts `0` everywhere. -/
theorem prepareStageExtrapSucc_gaussLegendreQuarticWitness_eq_zero (i : Fin 2) :
    prepareStageExtrapSucc 0 1 gaussLegendreTwoTableau.nodes
        (gaussLegendreQuarticWitness 0)
        (fun j ↦ gaussLegendreQuarticWitness (gaussLegendreTwoTableau.nodes j))
        (gaussLegendreQuarticWitness 1) i = 0 := by
  have hzero : interpTuple (gaussLegendreQuarticWitness 0)
      (fun j ↦ gaussLegendreQuarticWitness (gaussLegendreTwoTableau.nodes j))
      (gaussLegendreQuarticWitness 1) = 0 := by
    funext k
    refine forall_fin_add_two (P := fun k ↦ interpTuple _ _ _ k = 0) ?_ ?_ ?_ k
    · rw [interpTuple_zero]; exact gaussLegendreQuarticWitness_zero
    · intro j; rw [interpTuple_stage]; exact gaussLegendreQuarticWitness_node j
    · rw [interpTuple_last]; exact gaussLegendreQuarticWitness_one
  rw [prepareStageExtrapSucc_apply, lagrangeHistoryInterp_apply, hzero,
    Lagrange.nodalReconstruct_apply]
  simp
/-- At each extrapolated stage abscissa `1 + c_i`, `gaussLegendreQuarticWitness` is strictly
positive, witnessing the degree-3 ceiling of 4-point Lagrange extrapolation against 4th-order
Gauss–Legendre Runge–Kutta accuracy. -/
theorem gaussLegendreQuarticWitness_one_add_nodes_pos (i : Fin 2) :
    0 < gaussLegendreQuarticWitness (1 + gaussLegendreTwoTableau.nodes i) := by
  have hi := gaussLegendreTwoTableau_nodes_mem_Ioo i
  have h0 := gaussLegendreTwoTableau_nodes_mem_Ioo 0
  have h1 := gaussLegendreTwoTableau_nodes_mem_Ioo 1
  rw [gaussLegendreQuarticWitness_def]
  exact mul_pos (mul_pos (mul_pos (by linarith [hi.1]) (by linarith [hi.1, h0.2]))
    (by linarith [hi.1, h1.2])) (by linarith [hi.1])
/-- Nonzero quartic extrapolation defect of 4-point extrapolation for `gaussLegendreTwoTableau`. -/
theorem prepareStageExtrapSucc_gaussLegendreQuarticWitness_ne (i : Fin 2) :
    prepareStageExtrapSucc 0 1 gaussLegendreTwoTableau.nodes
        (gaussLegendreQuarticWitness 0)
        (fun j ↦ gaussLegendreQuarticWitness (gaussLegendreTwoTableau.nodes j))
        (gaussLegendreQuarticWitness 1) i ≠
      gaussLegendreQuarticWitness (1 + gaussLegendreTwoTableau.nodes i) := by
  rw [prepareStageExtrapSucc_gaussLegendreQuarticWitness_eq_zero]
  exact (gaussLegendreQuarticWitness_one_add_nodes_pos i).ne
/-- Cauchy–Rolle `O(τ^{s + 2})` stage extrapolation error bound in any real normed space `E` for
`C^{s + 2}` trajectories on `[t_prev, t_prev + 2 * τ]` (`0 < τ`, `c_j ∈ [0, 1]`). -/
theorem norm_sub_prepareStageExtrapSucc_le_pow {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {t_prev τ B : ℝ} (hτ : 0 < τ) {c : Fin s → ℝ}
    (hc : Function.Injective (interpRefNodes c))
    (hc_mem : ∀ j : Fin s, c j ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (s + 2) f (Set.Icc t_prev (t_prev + 2 * τ)))
    (hB : ∀ r ∈ Set.Icc t_prev (t_prev + 2 * τ),
      ‖iteratedDerivWithin (s + 2) f (Set.Icc t_prev (t_prev + 2 * τ)) r‖ ≤ B)
    (i : Fin s) :
    ‖f (t_prev + τ + c i * τ) -
        prepareStageExtrapSucc t_prev τ c (f t_prev)
          (fun j ↦ f (t_prev + c j * τ)) (f (t_prev + τ)) i‖ ≤
      B / ((s + 2).factorial : ℝ) * (2 * τ) ^ (s + 2) := by
  have hab : t_prev < t_prev + 2 * τ := by linarith
  have hξ : Function.Injective (interpPhysNodes t_prev τ c) :=
    (injective_interpPhysNodes_iff hτ.ne').mpr hc
  have hξ_mem : ∀ k : Fin (s + 2),
      interpPhysNodes t_prev τ c k ∈ Set.Icc t_prev (t_prev + 2 * τ) := fun k ↦ by
    refine forall_fin_add_two (P := fun k ↦
      interpPhysNodes t_prev τ c k ∈ Set.Icc t_prev (t_prev + 2 * τ)) ?_ ?_ ?_ k
    · simp; linarith
    · intro j; rw [interpPhysNodes_stage]
      exact ⟨by nlinarith [(hc_mem j).1], by nlinarith [(hc_mem j).2]⟩
    · simp; constructor <;> linarith
  have ht : t_prev + τ + c i * τ ∈ Set.Icc t_prev (t_prev + 2 * τ) :=
    ⟨by nlinarith [(hc_mem i).1], by nlinarith [(hc_mem i).2]⟩
  rw [prepareStageExtrapSucc_apply, lagrangeHistoryInterp_apply,
    interpTuple_comp_interpPhysNodes f t_prev τ c]
  simpa [show t_prev + 2 * τ - t_prev = 2 * τ by ring] using
    Lagrange.norm_sub_nodalReconstruct_le_pow (M := s + 1) hab hξ hξ_mem hf hB ht
end GaussLegendreExtrapolationLimitation

end Papers.arxiv_2101_00152
