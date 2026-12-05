module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Filoche, Svitlana Mayboroda, Terence
   Tao, "The effective potential of an $M$-matrix", arXiv:2101.01672,
   https://arxiv.org/abs/2101.01672, DOI: https://doi.org/10.1063/5.0042629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Surface.ZariskiDecomposition
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Double Commutator Identities and Schur Test Bounds for Symmetric Z-Matrices

For a finite index type `ι`, a matrix `A : Matrix ι ι ℝ`, and diagonal or commuting symmetric
weights, the double commutator `⁅⁅A, diagonal d⁆, diagonal d⁆` has `(i, j)`-entry
`A i j * (d i - d j) ^ 2`, making its quadratic form nonpositive on constant-sign vectors whenever
`A` is a Z-matrix. Combined with the symmetric double-commutator identity for `⟪G ⁅Ψ, A⁆ u, G Ψ u⟫`,
Bernoulli's inequality `(1 + x) ^ α - 1 ≤ α * x` for `0 ≤ α ≤ 1`, and connectivity and `u`-weighted
disjoint-block Schur test bounds, these estimates supply the algebraic and analytic core of Agmon
exponential localization and spectral decoupling for symmetric Z-matrices.

## Main declarations

* Double commutator with a diagonal matrix (``, ``):
  `Papers.arxiv_2101_01672.doubleCommutator_diagonal_apply`,
  `Papers.arxiv_2101_01672.inner_doubleCommutator_diagonal_eq`,
  `Papers.arxiv_2101_01672.inner_doubleCommutator_diagonal_nonpos`,
  `Papers.arxiv_2101_01672.sum_mulVec_div_mul_sq_le_inner`.
* Symmetric double commutator identity (``):
  `Papers.arxiv_2101_01672.inner_commutator_eq_half_sub`.
* Bernoulli inequality and Schur test bounds (``, ``):
  `Papers.arxiv_2101_01672.rpow_one_add_sub_one_le`,
  `Papers.arxiv_2101_01672.sum_offDiag_abs_mul_le_of_card_le`,
  `Papers.arxiv_2101_01672.sum_cut_abs_mul_le_of_card_le`,
  `Papers.arxiv_2101_01672.sum_disjoint_offDiag_mul_sq_le`.

## Source correspondence

Anchored to `Filoche-Mayboroda-Tao-arXiv-v2.tex`:

* ``: `Papers.arxiv_2101_01672.doubleCommutator_diagonal_apply`,
  `Papers.arxiv_2101_01672.inner_doubleCommutator_diagonal_eq`.
* ``: `Papers.arxiv_2101_01672.inner_doubleCommutator_diagonal_nonpos`,
  `Papers.arxiv_2101_01672.sum_mulVec_div_mul_sq_le_inner`.
* ``: `Papers.arxiv_2101_01672.inner_commutator_eq_half_sub`.
* `` (analytic helpers):
  `Papers.arxiv_2101_01672.rpow_one_add_sub_one_le`,
  `Papers.arxiv_2101_01672.sum_offDiag_abs_mul_le_of_card_le`,
  `Papers.arxiv_2101_01672.sum_cut_abs_mul_le_of_card_le`.
* `` (weighted Schur helper):
  `Papers.arxiv_2101_01672.sum_disjoint_offDiag_mul_sq_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01672

open Matrix
open scoped Function InnerProductSpace Matrix RealInnerProductSpace

section DoubleCommutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inner_toEuclideanLin_apply (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪toEuclideanLin M x, y⟫_ℝ = ∑ i : ι, ∑ j : ι, M i j * y.ofLp i * x.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ofLp_toLpLin, toLin'_apply, mulVec, dotProduct, RCLike.inner_apply, conj_trivial,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma inner_toEuclideanLin_symm {M : Matrix ι ι ℝ} (hM : M.IsSymm)
    (x y : EuclideanSpace ℝ ι) :
    ⟪toEuclideanLin M x, y⟫_ℝ = ⟪x, toEuclideanLin M y⟫_ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr (isHermitian_iff_isSymm.mpr hM)) x y

private lemma inner_doubleCommutator_symm {A H : Matrix ι ι ℝ} (hA : A.IsSymm) (hH : H.IsSymm)
    (v : EuclideanSpace ℝ ι) :
    ⟪toEuclideanLin ⁅⁅A, H⁆, H⁆ v, v⟫_ℝ =
      2 * ⟪toEuclideanLin (H * A) v, toEuclideanLin H v⟫_ℝ -
        2 * ⟪toEuclideanLin (A * H) v, toEuclideanLin H v⟫_ℝ := by
  have hexp : (⁅⁅A, H⁆, H⁆ : Matrix ι ι ℝ) =
      A * (H * H) - H * (A * H) - H * (A * H) + H * (H * A) := by
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel
  have h1 : ⟪toEuclideanLin (A * (H * H)) v, v⟫_ℝ =
      ⟪toEuclideanLin (H * A) v, toEuclideanLin H v⟫_ℝ := by
    rw [toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_symm hA,
      toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_symm hH,
      real_inner_comm, ← LinearMap.comp_apply, ← toLpLin_mul_same]
  have h2 : ⟪toEuclideanLin (H * (A * H)) v, v⟫_ℝ =
      ⟪toEuclideanLin (A * H) v, toEuclideanLin H v⟫_ℝ := by
    rw [toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_symm hH]
  have h3 : ⟪toEuclideanLin (H * (H * A)) v, v⟫_ℝ =
      ⟪toEuclideanLin (H * A) v, toEuclideanLin H v⟫_ℝ := by
    rw [toLpLin_mul_same, LinearMap.comp_apply, inner_toEuclideanLin_symm hH]
  rw [hexp, map_add, map_sub, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, inner_add_left, inner_sub_left, inner_sub_left, h1, h2, h3]
  ring

/-- The `(i, j)`-entry of the double commutator `⁅⁅A, diagonal d⁆, diagonal d⁆` equals
`A i j * (d i - d j) ^ 2`. -/
theorem doubleCommutator_diagonal_apply (A : Matrix ι ι ℝ) (d : ι → ℝ) (i j : ι) :
    (⁅⁅A, diagonal d⁆, diagonal d⁆ : Matrix ι ι ℝ) i j = A i j * (d i - d j) ^ 2 := by
  simp only [Ring.lie_def, Matrix.sub_apply, mul_diagonal, diagonal_mul]
  ring

/-- On `EuclideanSpace ℝ ι`, the quadratic form of the double commutator
`⁅⁅A, diagonal d⁆, diagonal d⁆` expands as the off-diagonal sum of
`A i j * u i * u j * (d i - d j) ^ 2`. -/
theorem inner_doubleCommutator_diagonal_eq (A : Matrix ι ι ℝ) (d : ι → ℝ)
    (u : EuclideanSpace ℝ ι) :
    ⟪toEuclideanLin ⁅⁅A, diagonal d⁆, diagonal d⁆ u, u⟫_ℝ =
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (· ≠ i), A i j * u.ofLp i * u.ofLp j * (d i - d j) ^ 2 := by
  rw [inner_toEuclideanLin_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [doubleCommutator_diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte]
    ring

/-- If `A` is a real Z-matrix and the coordinates of `u` have constant sign, then the quadratic
form `⟪toEuclideanLin ⁅⁅A, diagonal d⁆, diagonal d⁆ u, u⟫_ℝ` is nonpositive. -/
theorem inner_doubleCommutator_diagonal_nonpos {A : Matrix ι ι ℝ} (hZ : A.IsZMatrix) (d : ι → ℝ)
    {u : EuclideanSpace ℝ ι} (hu : (∀ i, 0 ≤ u.ofLp i) ∨ (∀ i, u.ofLp i ≤ 0)) :
    ⟪toEuclideanLin ⁅⁅A, diagonal d⁆, diagonal d⁆ u, u⟫_ℝ ≤ 0 := by
  rw [inner_doubleCommutator_diagonal_eq]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  have hAij : A i j ≤ 0 := hZ.offDiag_nonpos hji.symm
  have huij : 0 ≤ u.ofLp i * u.ofLp j := by
    rcases hu with hpos | hneg
    · exact mul_nonneg (hpos i) (hpos j)
    · exact mul_nonneg_of_nonpos_of_nonpos (hneg i) (hneg j)
  have hprod : 0 ≤ u.ofLp i * u.ofLp j * (d i - d j) ^ 2 :=
    mul_nonneg huij (sq_nonneg (d i - d j))
  calc
    A i j * u.ofLp i * u.ofLp j * (d i - d j) ^ 2
      = A i j * (u.ofLp i * u.ofLp j * (d i - d j) ^ 2) := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hAij hprod

/-- For a symmetric real Z-matrix `A` and a strictly positive vector `u`, the quadratic form
`⟪toEuclideanLin A χ, χ⟫_ℝ` dominates the effective-potential weighted square sum
`∑ i, ((A *ᵥ u) i / u i) * (χ i) ^ 2`. -/
theorem sum_mulVec_div_mul_sq_le_inner {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (χ : EuclideanSpace ℝ ι) :
    ∑ i : ι, ((A *ᵥ u) i / u i) * (χ.ofLp i) ^ 2 ≤ ⟪toEuclideanLin A χ, χ⟫_ℝ := by
  let d : ι → ℝ := fun i ↦ χ.ofLp i / u i
  let uLp : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hud : ∀ i, u i * d i = χ.ofLp i := fun i ↦ mul_div_cancel₀ (χ.ofLp i) (hu i).ne'
  have hdc_nonpos : ⟪toEuclideanLin ⁅⁅A, diagonal d⁆, diagonal d⁆ uLp, uLp⟫_ℝ ≤ 0 :=
    inner_doubleCommutator_diagonal_nonpos hZ d (Or.inl fun i ↦ (hu i).le)
  have hdc_expand :
      ⟪toEuclideanLin ⁅⁅A, diagonal d⁆, diagonal d⁆ uLp, uLp⟫_ℝ =
        ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d i - d j) ^ 2 := by
    rw [inner_toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [doubleCommutator_diagonal_apply]
    simp only [uLp]
    ring
  have hterm_lhs :
      ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d i) ^ 2 =
        ∑ i : ι, ((A *ᵥ u) i / u i) * (χ.ofLp i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hui_ne : u i ≠ 0 := (hu i).ne'
    have hmul : (A *ᵥ u) i * (u i * (d i) ^ 2) = ((A *ᵥ u) i / u i) * (χ.ofLp i) ^ 2 := by
      rw [← hud i]
      field_simp [hui_ne]
    rw [← hmul, mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hterm_symm :
      ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d j) ^ 2 =
        ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hSymm.apply i j]
    ring
  have hterm_rhs :
      ∑ i : ι, ∑ j : ι, A i j * u i * u j * d i * d j = ⟪toEuclideanLin A χ, χ⟫_ℝ := by
    rw [inner_toEuclideanLin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    calc
      A i j * u i * u j * d i * d j = A i j * (u i * d i) * (u j * d j) := by ring
      _ = A i j * χ.ofLp i * χ.ofLp j := by rw [hud i, hud j]
  have hsplit :
      ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d i - d j) ^ 2 =
        ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d i) ^ 2 +
          ∑ i : ι, ∑ j : ι, A i j * u i * u j * (d j) ^ 2 -
            2 * ∑ i : ι, ∑ j : ι, A i j * u i * u j * d i * d j := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- For symmetric matrices `A, Ψ, G` with `Ψ * G = G * Ψ`, the inner product
`⟪G ⁅Ψ, A⁆ u, G Ψ u⟫` equals half the difference of the double-commutator quadratic forms of
`G * Ψ` at `u` and of `G` at `Ψ u`. -/
theorem inner_commutator_eq_half_sub {A Ψ G : Matrix ι ι ℝ} (hA : A.IsSymm) (hΨ : Ψ.IsSymm)
    (hG : G.IsSymm) (hcomm : Ψ * G = G * Ψ) (u : EuclideanSpace ℝ ι) :
    ⟪toEuclideanLin G (toEuclideanLin ⁅Ψ, A⁆ u), toEuclideanLin (G * Ψ) u⟫_ℝ =
      (1 / 2 : ℝ) * ⟪toEuclideanLin ⁅⁅A, G * Ψ⁆, G * Ψ⁆ u, u⟫_ℝ -
        (1 / 2 : ℝ) * ⟪toEuclideanLin ⁅⁅A, G⁆, G⁆ (toEuclideanLin Ψ u), toEuclideanLin Ψ u⟫_ℝ := by
  have hGΨ : (G * Ψ).IsSymm := by
    rw [IsSymm, transpose_mul, hΨ.eq, hG.eq, hcomm]
  have h1 := inner_doubleCommutator_symm hA hGΨ u
  have h2 := inner_doubleCommutator_symm hA hG (toEuclideanLin Ψ u)
  simp only [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_assoc] at h1 h2 ⊢
  have hdiff :
      toEuclideanLin (G * (Ψ * A)) u - toEuclideanLin (G * (A * Ψ)) u =
        toEuclideanLin (G * ⁅Ψ, A⁆) u := by
    rw [← LinearMap.sub_apply, ← map_sub, Ring.lie_def, mul_sub]
  have hinner :
      ⟪toEuclideanLin (G * ⁅Ψ, A⁆) u, toEuclideanLin (G * Ψ) u⟫_ℝ =
        ⟪toEuclideanLin (G * (Ψ * A)) u, toEuclideanLin (G * Ψ) u⟫_ℝ -
          ⟪toEuclideanLin (G * (A * Ψ)) u, toEuclideanLin (G * Ψ) u⟫_ℝ := by
    rw [← hdiff, inner_sub_left]
  linarith

end DoubleCommutator

section AnalyticAndSchurBounds

/-- Real-exponent Bernoulli inequality on `[0, 1]`: `(1 + x) ^ α - 1 ≤ α * x` whenever `0 ≤ x`
and `0 ≤ α ≤ 1`. -/
theorem rpow_one_add_sub_one_le {x α : ℝ} (hx : 0 ≤ x) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (1 + x) ^ α - 1 ≤ α * x := by
  have h := Real.geom_mean_le_arith_mean2_weighted hα₀ (sub_nonneg.mpr hα₁)
    (by linarith : 0 ≤ 1 + x) zero_le_one (add_sub_cancel α 1)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

section SchurBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Schur test bound on off-diagonal nonzero entries: if every row and every column of `A` has at
most `Wc` nonzero off-diagonal entries, then the sum of `|w i| * |w j|` over nonzero off-diagonal
pairs is at most `Wc * ∑ i, (w i) ^ 2`. -/
theorem sum_offDiag_abs_mul_le_of_card_le (A : Matrix ι ι ℝ) {Wc : ℕ}
    (hrow : ∀ i : ι, (Finset.univ.filter fun j ↦ j ≠ i ∧ A i j ≠ 0).card ≤ Wc)
    (hcol : ∀ j : ι, (Finset.univ.filter fun i ↦ i ≠ j ∧ A i j ≠ 0).card ≤ Wc)
    (w : ι → ℝ) :
    ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j| ≤
      (Wc : ℝ) * ∑ i : ι, (w i) ^ 2 := by
  have hyoung :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j| ≤
        (1 / 2 : ℝ) *
            (∑ i : ι, ∑ _j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), (w i) ^ 2) +
          (1 / 2 : ℝ) *
            (∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), (w j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hsq : 0 ≤ (|w i| - |w j|) ^ 2 := sq_nonneg _
    have hexp : (|w i| - |w j|) ^ 2 = (w i) ^ 2 + (w j) ^ 2 - 2 * (|w i| * |w j|) := by
      calc
        (|w i| - |w j|) ^ 2 = |w i| ^ 2 + |w j| ^ 2 - 2 * (|w i| * |w j|) := by ring
        _ = (w i) ^ 2 + (w j) ^ 2 - 2 * (|w i| * |w j|) := by rw [sq_abs, sq_abs]
    linarith
  have hrow_sum :
      ∑ i : ι, ∑ _j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), (w i) ^ 2 ≤
        (Wc : ℝ) * ∑ i : ι, (w i) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hrow i)) (sq_nonneg (w i))
  have hcol_sum :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), (w j) ^ 2 ≤
        (Wc : ℝ) * ∑ j : ι, (w j) ^ 2 := by
    have hswap :
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), (w j) ^ 2 =
          ∑ j : ι, ∑ _i ∈ Finset.univ.filter (fun i ↦ i ≠ j ∧ A i j ≠ 0), (w j) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      exact if_congr (and_congr_left fun _ ↦ ne_comm) rfl rfl
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcol j)) (sq_nonneg (w j))
  linarith

/-- Cut Schur test bound: for a symmetric matrix `A` with row/column off-diagonal degree at most
`Wc` and entries across `(S, Sᶜ)` bounded in absolute value by `M ≥ 0`, the weighted cut sum of
`|A i j| * |w i| * |w j|` is at most `Wc * M * ∑ i, (w i) ^ 2`. -/
theorem sum_cut_abs_mul_le_of_card_le {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) {Wc : ℕ}
    (hrow : ∀ i : ι, (Finset.univ.filter fun j ↦ j ≠ i ∧ A i j ≠ 0).card ≤ Wc)
    (hcol : ∀ j : ι, (Finset.univ.filter fun i ↦ i ≠ j ∧ A i j ≠ 0).card ≤ Wc)
    (S : Finset ι) {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ i ∈ S, ∀ j ∉ S, |A i j| ≤ M)
    (w : ι → ℝ) :
    ∑ i : ι, ∑ j ∈ Finset.univ.filter
        (fun j ↦ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ A i j ≠ 0),
        |A i j| * |w i| * |w j| ≤
      (Wc : ℝ) * M * ∑ i : ι, (w i) ^ 2 := by
  have hstep1 :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter
          (fun j ↦ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ A i j ≠ 0),
          |A i j| * |w i| * |w j| ≤
        ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), M * (|w i| * |w j|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hsub :
        Finset.univ.filter (fun j ↦ ((i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S)) ∧ A i j ≠ 0) ⊆
          Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨hcut, hne0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨?_, hne0⟩⟩
      rintro rfl
      rcases hcut with ⟨hi, hni⟩ | ⟨hni, hi⟩ <;> exact hni hi
    refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mul_nonneg hM_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hA_le : |A i j| ≤ M := by
      rcases (Finset.mem_filter.mp hj).2.1 with ⟨hi, hj'⟩ | ⟨hi', hj'⟩
      · exact hM i hi j hj'
      · rw [hSymm.apply j i]
        exact hM j hj' i hi'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hA_le (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hpull :
      ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), M * (|w i| * |w j|) =
        M * ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ M).symm
  have hstep2 :
      M * ∑ i : ι, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ A i j ≠ 0), |w i| * |w j| ≤
        M * ((Wc : ℝ) * ∑ i : ι, (w i) ^ 2) :=
    mul_le_mul_of_nonneg_left (sum_offDiag_abs_mul_le_of_card_le A hrow hcol w) hM_nonneg
  linarith

private lemma sq_sum_mul_le_sum_mul_sum_sq {α : Type*} (s : Finset α) (w f : α → ℝ)
    (hw : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x * f x) ^ 2 ≤ (∑ x ∈ s, w x) * ∑ x ∈ s, w x * (f x) ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x hx ↦ Finset.sum_nonneg fun y hy ↦
      mul_nonneg (mul_nonneg (hw x hx) (hw y hy)) (sq_nonneg _)
  have hexp :
      ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 =
        2 * ((∑ x ∈ s, w x) * ∑ x ∈ s, w x * (f x) ^ 2 - (∑ x ∈ s, w x * f x) ^ 2) := by
    have h1 :
        ∑ x ∈ s, ∑ y ∈ s, (w x * (f x) ^ 2) * w y =
          (∑ x ∈ s, w x * (f x) ^ 2) * ∑ y ∈ s, w y := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 :
        ∑ x ∈ s, ∑ y ∈ s, w x * (w y * (f y) ^ 2) =
          (∑ x ∈ s, w x) * ∑ y ∈ s, w y * (f y) ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    have h3 :
        ∑ x ∈ s, ∑ y ∈ s, (w x * f x) * (w y * f y) = (∑ x ∈ s, w x * f x) ^ 2 := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    have hpt :
        ∑ x ∈ s, ∑ y ∈ s, w x * w y * (f x - f y) ^ 2 =
          ∑ x ∈ s, ∑ y ∈ s, (w x * (f x) ^ 2) * w y +
            ∑ x ∈ s, ∑ y ∈ s, w x * (w y * (f y) ^ 2) -
              2 * ∑ x ∈ s, ∑ y ∈ s, (w x * f x) * (w y * f y) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hpt, h1, h2, h3]
    ring
  linarith

private lemma sum_erase_neg_mul_le_of_mulVec_pos {A : Matrix ι ι ℝ}
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) {M : ℝ} (hM : ∀ i, |A i i| ≤ M)
    {z : ι} (hz : 0 < (A *ᵥ u) z) :
    ∑ w ∈ Finset.univ.erase z, (-A z w) * u w ≤ M * u z := by
  have hsplit : (A *ᵥ u) z = A z z * u z + ∑ w ∈ Finset.univ.erase z, A z w * u w := by
    simp only [mulVec, dotProduct]
    exact (Finset.add_sum_erase Finset.univ (fun w ↦ A z w * u w) (Finset.mem_univ z)).symm
  have hneg :
      ∑ w ∈ Finset.univ.erase z, (-A z w) * u w =
        -(∑ w ∈ Finset.univ.erase z, A z w * u w) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hdiag : A z z * u z ≤ M * u z :=
    mul_le_mul_of_nonneg_right ((le_abs_self (A z z)).trans (hM z)) (hu z).le
  linarith

end SchurBounds

/-- Weighted-`u` disjoint-block Schur test bound: for a symmetric Z-matrix `A` with diagonal
bounded by `M ≥ 0`, a positive vector `u`, pairwise disjoint target sets `T ℓ` disjoint from
source sets `S ℓ`, and `(A *ᵥ u) > 0` on every `T ℓ` and `S ℓ`, the sum over `ℓ` and `x ∈ T ℓ` of
`(∑ y ∈ S ℓ, A x y * v y) ^ 2` is bounded by `M ^ 2 * ∑ y ∈ univ.biUnion S, (v y) ^ 2`. -/
theorem sum_disjoint_offDiag_mul_sq_le {ι L : Type*} [Fintype ι] [DecidableEq ι] [Fintype L]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm) (hZ : A.IsZMatrix) {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    {M : ℝ} (hM_nonneg : 0 ≤ M) (hM : ∀ i, |A i i| ≤ M) {T S : L → Finset ι}
    (hT_disj : Pairwise (Disjoint on T)) (hTS_disj : ∀ ℓ, Disjoint (T ℓ) (S ℓ))
    (hTu : ∀ ℓ, ∀ x ∈ T ℓ, 0 < (A *ᵥ u) x) (hSu : ∀ ℓ, ∀ y ∈ S ℓ, 0 < (A *ᵥ u) y)
    (v : ι → ℝ) :
    ∑ ℓ : L, ∑ x ∈ T ℓ, (∑ y ∈ S ℓ, A x y * v y) ^ 2 ≤
      M ^ 2 * ∑ y ∈ Finset.univ.biUnion S, (v y) ^ 2 := by
  have hw_nonneg : ∀ {x y : ι}, x ≠ y → 0 ≤ (-A x y) * u y := fun hxy ↦
    mul_nonneg (neg_nonneg.mpr (hZ.offDiag_nonpos hxy)) (hu _).le
  have hrow_step :
      ∀ ℓ : L, ∀ x ∈ T ℓ,
        (∑ y ∈ S ℓ, A x y * v y) ^ 2 ≤
          M * ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) := by
    intro ℓ x hx
    have hxy_ne : ∀ y ∈ S ℓ, x ≠ y :=
      fun y hy hxy ↦ Finset.disjoint_left.mp (hTS_disj ℓ) hx (hxy ▸ hy)
    have hsq_neg :
        (∑ y ∈ S ℓ, A x y * v y) ^ 2 =
          (∑ y ∈ S ℓ, ((-A x y) * u y) * (v y / u y)) ^ 2 := by
      have hsum_eq :
          ∑ y ∈ S ℓ, ((-A x y) * u y) * (v y / u y) = -(∑ y ∈ S ℓ, A x y * v y) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have huy : u y ≠ 0 := (hu y).ne'
        field_simp [huy]
      rw [hsum_eq, neg_sq]
    have hcs := sq_sum_mul_le_sum_mul_sum_sq (S ℓ) (fun y ↦ (-A x y) * u y)
      (fun y ↦ v y / u y) (fun y hy ↦ hw_nonneg (hxy_ne y hy))
    have hS_sub : S ℓ ⊆ Finset.univ.erase x := fun y hy ↦
      Finset.mem_erase.mpr ⟨(hxy_ne y hy).symm, Finset.mem_univ y⟩
    have hrow_u : ∑ y ∈ S ℓ, (-A x y) * u y ≤ M * u x :=
      (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun y hy _ ↦
        hw_nonneg (Finset.mem_erase.mp hy).1.symm).trans
          (sum_erase_neg_mul_le_of_mulVec_pos hu hM (hTu ℓ x hx))
    have hsecond_nonneg :
        0 ≤ ∑ y ∈ S ℓ, ((-A x y) * u y) * (v y / u y) ^ 2 :=
      Finset.sum_nonneg fun y hy ↦ mul_nonneg (hw_nonneg (hxy_ne y hy)) (sq_nonneg _)
    calc
      (∑ y ∈ S ℓ, A x y * v y) ^ 2
        ≤ (∑ y ∈ S ℓ, (-A x y) * u y) *
            ∑ y ∈ S ℓ, ((-A x y) * u y) * (v y / u y) ^ 2 := by
          rw [hsq_neg]; exact hcs
      _ ≤ (M * u x) * ∑ y ∈ S ℓ, ((-A x y) * u y) * (v y / u y) ^ 2 :=
          mul_le_mul_of_nonneg_right hrow_u hsecond_nonneg
      _ = M * ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) := by
          rw [mul_assoc, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have huy : u y ≠ 0 := (hu y).ne'
          rw [hSymm.apply y x]
          field_simp [huy]
  have hsum1 :
      ∑ ℓ : L, ∑ x ∈ T ℓ, (∑ y ∈ S ℓ, A x y * v y) ^ 2 ≤
        M * ∑ ℓ : L, ∑ x ∈ T ℓ, ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx ↦ hrow_step ℓ x hx
  have hswap :
      ∑ ℓ : L, ∑ x ∈ T ℓ, ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) =
        ∑ y ∈ Finset.univ.biUnion S,
          ((v y) ^ 2 / u y) * ∑ ℓ : L, ∑ x ∈ T ℓ, if y ∈ S ℓ then (-A y x) * u x else 0 := by
    have hinner :
        ∀ ℓ : L, ∀ x ∈ T ℓ,
          ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) =
            ∑ y ∈ Finset.univ.biUnion S,
              if y ∈ S ℓ then ((-A y x) * u x) * ((v y) ^ 2 / u y) else 0 := by
      intro ℓ x _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem S (Finset.mem_univ ℓ))]
    have hstepA :
        ∑ ℓ : L, ∑ x ∈ T ℓ, ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) =
          ∑ ℓ : L, ∑ y ∈ Finset.univ.biUnion S,
            ∑ x ∈ T ℓ, if y ∈ S ℓ then ((-A y x) * u x) * ((v y) ^ 2 / u y) else 0 := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.sum_congr rfl fun x hx ↦ hinner ℓ x hx, Finset.sum_comm]
    rw [hstepA, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring
  have hcol_bound :
      ∀ y ∈ Finset.univ.biUnion S,
        ∑ ℓ : L, ∑ x ∈ T ℓ, (if y ∈ S ℓ then (-A y x) * u x else 0) ≤ M * u y := by
    intro y hy
    obtain ⟨ℓ₀, -, hy₀⟩ := Finset.mem_biUnion.mp hy
    have hterm_erase :
        ∀ ℓ : L,
          ∑ x ∈ T ℓ, (if y ∈ S ℓ then (-A y x) * u x else 0) ≤
            ∑ x ∈ (T ℓ).erase y, (-A y x) * u x := by
      intro ℓ
      by_cases hyS : y ∈ S ℓ
      · have hyT : y ∉ T ℓ := Finset.disjoint_right.mp (hTS_disj ℓ) hyS
        rw [Finset.erase_eq_of_notMem hyT]
        exact Finset.sum_le_sum fun x _ ↦ by simp only [hyS, ↓reduceIte, le_rfl]
      · simp only [hyS, ↓reduceIte, Finset.sum_const_zero]
        exact Finset.sum_nonneg fun x hx ↦ hw_nonneg (Finset.mem_erase.mp hx).1.symm
    have hdisj_erase :
        ((Finset.univ : Finset L) : Set L).PairwiseDisjoint fun ℓ ↦ (T ℓ).erase y := by
      intro ℓ₁ _ ℓ₂ _ hne
      exact (hT_disj hne).mono (Finset.erase_subset y _) (Finset.erase_subset y _)
    have hbiUnion_sub :
        Finset.univ.biUnion (fun ℓ : L ↦ (T ℓ).erase y) ⊆ Finset.univ.erase y := by
      intro x hx
      obtain ⟨ℓ, -, hx'⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1, Finset.mem_univ x⟩
    calc
      ∑ ℓ : L, ∑ x ∈ T ℓ, (if y ∈ S ℓ then (-A y x) * u x else 0)
        ≤ ∑ ℓ : L, ∑ x ∈ (T ℓ).erase y, (-A y x) * u x :=
          Finset.sum_le_sum fun ℓ _ ↦ hterm_erase ℓ
      _ = ∑ x ∈ Finset.univ.biUnion (fun ℓ : L ↦ (T ℓ).erase y), (-A y x) * u x :=
          (Finset.sum_biUnion hdisj_erase).symm
      _ ≤ ∑ x ∈ Finset.univ.erase y, (-A y x) * u x :=
          Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun x hx _ ↦
            hw_nonneg (Finset.mem_erase.mp hx).1.symm
      _ ≤ M * u y := sum_erase_neg_mul_le_of_mulVec_pos hu hM (hSu ℓ₀ y hy₀)
  have hsum2 :
      ∑ y ∈ Finset.univ.biUnion S,
          ((v y) ^ 2 / u y) * ∑ ℓ : L, ∑ x ∈ T ℓ, (if y ∈ S ℓ then (-A y x) * u x else 0) ≤
        M * ∑ y ∈ Finset.univ.biUnion S, (v y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    have huy_nonneg : 0 ≤ (v y) ^ 2 / u y := div_nonneg (sq_nonneg _) (hu y).le
    have huy_ne : u y ≠ 0 := (hu y).ne'
    calc
      ((v y) ^ 2 / u y) * ∑ ℓ : L, ∑ x ∈ T ℓ, (if y ∈ S ℓ then (-A y x) * u x else 0)
        ≤ ((v y) ^ 2 / u y) * (M * u y) :=
          mul_le_mul_of_nonneg_left (hcol_bound y hy) huy_nonneg
      _ = M * (v y) ^ 2 := by field_simp [huy_ne]
  have hsum3 :
      M * ∑ ℓ : L, ∑ x ∈ T ℓ, ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) ≤
        M * (M * ∑ y ∈ Finset.univ.biUnion S, (v y) ^ 2) := by
    rw [hswap]
    exact mul_le_mul_of_nonneg_left hsum2 hM_nonneg
  calc
    ∑ ℓ : L, ∑ x ∈ T ℓ, (∑ y ∈ S ℓ, A x y * v y) ^ 2
      ≤ M * ∑ ℓ : L, ∑ x ∈ T ℓ, ∑ y ∈ S ℓ, ((-A y x) * u x) * ((v y) ^ 2 / u y) := hsum1
    _ ≤ M * (M * ∑ y ∈ Finset.univ.biUnion S, (v y) ^ 2) := hsum3
    _ = M ^ 2 * ∑ y ∈ Finset.univ.biUnion S, (v y) ^ 2 := by ring

end AnalyticAndSchurBounds

end Papers.arxiv_2101_01672
