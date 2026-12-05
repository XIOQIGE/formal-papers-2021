module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.Defs

import Mathlib.Analysis.MeanInequalities

/-!
# Landau–Lifshitz BDF2 Linear Projection Scheme: Preliminary Discrete Estimates

Preliminary discrete inequalities and identities on `[0, 1]^3` used in the convergence analysis of
the cell-centered BDF2 linear projection scheme of Cai–Chen–Wang–Xie (`arXiv:2111.07537`):

1. **3-vector and cross-product algebra**: cyclic scalar triple product `dot_cross_left`,
   orthogonality `dot_self_cross_left`/`dot_self_cross_right`, and quadratic norm bounds.
2. **Grid norms, Cauchy–Schwarz, Young, triangle, and component bridges**:
   `gridInner_cauchy_schwarz`, `gridInner_le_young`, squared and normed triangle inequalities in
   `ℓ^2`, `H_h^1` seminorm, `ℓ^∞`, and `∇_h ℓ^4`, plus `ℓ^∞` domination bounds and component bridges
   to `NumericalAnalysis`.
3. **Discrete integration by parts and BDF2 G-norm identity**: `gridInner_neg_vecLaplacian_self`,
   `gridInner_vecLaplacian_self`, `gridInner_neg_vecLaplacian_eq`,
   `abs_gridInner_vecLaplacian_le`, and `gridInner_bdf2_identity`.
4. **Inverse inequalities and discrete Sobolev inequality**: `gridLinfNorm_le_inv_l2`,
   `gridLinfNorm_le_h1_inverse`, `gridGradL4Norm_le_inv_l2`, `gridL4Norm_le_sobolev`, and
   `gridL4Norm_sq_le_young`.
5. **Discrete cross-product identities and averaging stability**: `gridInner_cross_vecLaplacian`,
   product rules `vecFwdDiffX/Y/Z_cross`, and averaging stability
   `gridLinfNorm_vecFwdAvgX/Y/Z_le`, `gridL4Pow_vecFwdAvgX/Y/Z_active_le`, and
   `gridL4Norm_vecFwdAvgX/Y/Z_le`.

## Source correspondence

* `manuscript_arXiv.tex` (`\label{preliminary}`, §2.3 & §3):
  * `\label{ccclemC1}` / `\label{inverse-1}`: `gridLinfNorm_le_h1_inverse`,
    `gridGradL4Norm_le_inv_l2`, `gridLinfNorm_le_inv_l2`
  * `\label{lem27}` (`\label{lem27_1}`, `\label{expansion-1}`–`\label{est-cross-1-2}`):
    `gridInner_cross_vecLaplacian`, `vecFwdDiffX/Y/Z_cross`, `gridLinfNorm_vecFwdAvgX/Y/Z_le`,
    `gridL4Pow_vecFwdAvgX/Y/Z_active_le`, `gridL4Norm_vecFwdAvgX/Y/Z_le`
  * `\label{lem: Sobolev-1}` / `\label{Sobolev-1}`: `gridL4Norm_le_sobolev`,
    `gridL4Norm_sq_le_young`
  * Summation by parts & BDF2 G-norm (`\label{sum1}`): `gridInner_neg_vecLaplacian_self`,
    `gridInner_vecLaplacian_self`, `gridInner_neg_vecLaplacian_eq`, `gridInner_bdf2_identity`.

## Formalization Notes

* Under homogeneous Neumann reflection at the outflow face `α = N - 1`, `vecFwdAvgX/Y/Z` satisfies
  `‖A_α f‖_4 ≤ (3/2)^{1/4} ‖f‖_4` on the full grid and `≤ ‖f‖_4` on the active forward-difference
  support `α + 1 < N`. Also `(expansion-1)` has `(A_x g) × (D_x f)` swapped relative to
  the correct order `(D_x f) × (A_x g)` in `(expansion-2)`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07537

/-! ### 1. 3-Vector and Cross-Product Algebra -/

section CrossProductAlgebra

/-- Cyclic symmetry of the scalar triple product: `(u ⨯₃ v) ⬝ᵥ w = (w ⨯₃ u) ⬝ᵥ v`. -/
theorem dot_cross_left (u v w : Fin 3 → ℝ) :
    (u ⨯₃ v) ⬝ᵥ w = (w ⨯₃ u) ⬝ᵥ v := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Orthogonality of the cross product to its left factor: `u ⬝ᵥ (u ⨯₃ v) = 0`. -/
theorem dot_self_cross_left (u v : Fin 3 → ℝ) : u ⬝ᵥ (u ⨯₃ v) = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Orthogonality of the cross product to its right factor: `v ⬝ᵥ (u ⨯₃ v) = 0`. -/
theorem dot_self_cross_right (u v : Fin 3 → ℝ) : v ⬝ᵥ (u ⨯₃ v) = 0 := by
  simp [crossProduct, dotProduct, Fin.sum_univ_three]
  ring

/-- Quadratic triangle bound on `ℝ^3`: `|u + v|^2 ≤ 2|u|^2 + 2|v|^2`. -/
theorem vecSqNorm_add_le (u v : Fin 3 → ℝ) :
    vecSqNorm (u + v) ≤ 2 * vecSqNorm u + 2 * vecSqNorm v := by
  have h1 := vecSqNorm_add u v
  have h2 := vecSqNorm_sub u v
  linarith [vecSqNorm_nonneg (u - v)]

/-- BDF2 extrapolation squared bound on `ℝ^3`: `|2u - v|^2 ≤ 6|u|^2 + 3|v|^2`. -/
theorem vecSqNorm_two_sub_le (u v : Fin 3 → ℝ) :
    vecSqNorm ((2 : ℝ) • u - v) ≤ 6 * vecSqNorm u + 3 * vecSqNorm v := by
  have hid : vecSqNorm ((2 : ℝ) • u - v) + 2 * vecSqNorm (u + v) =
      6 * vecSqNorm u + 3 * vecSqNorm v := by
    rw [vecSqNorm_sub, vecSqNorm_add, vecSqNorm_smul, smul_dotProduct, smul_eq_mul]
    ring
  linarith [vecSqNorm_nonneg (u + v)]

end CrossProductAlgebra

/-! ### 2. Grid Norms, Cauchy–Schwarz, Young, Triangle, and Component Bridges -/

section GridNormInequalities

private lemma three_term_cauchy_schwarz (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ) :
    a₁ * b₁ + a₂ * b₂ + a₃ * b₃ ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁), sq_nonneg (a₁ * b₃ - a₃ * b₁),
    sq_nonneg (a₂ * b₃ - a₃ * b₂)]

private lemma sum_scalar_mul_le {N : ℕ} {h : ℝ} (hh : 0 ≤ h)
    (a b : Fin N × Fin N × Fin N → ℝ) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p * b p ≤
      Real.sqrt (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2) *
        Real.sqrt (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, b p ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N × Fin N)) a b
  have hsq : (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p * b p) ^ 2 ≤
      (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2) *
        (h ^ 3 * ∑ p : Fin N × Fin N × Fin N, b p ^ 2) := by
    calc (h ^ 3 * ∑ p, a p * b p) ^ 2
        = (h ^ 3) ^ 2 * (∑ p, a p * b p) ^ 2 := by ring
      _ ≤ (h ^ 3) ^ 2 * ((∑ p, a p ^ 2) * ∑ p, b p ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h ^ 3 * ∑ p, a p ^ 2) * (h ^ 3 * ∑ p, b p ^ 2) := by ring
  have ha_nn : 0 ≤ h ^ 3 * ∑ p : Fin N × Fin N × Fin N, a p ^ 2 :=
    mul_nonneg (pow_nonneg hh 3) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [← Real.sqrt_mul ha_nn]
  exact Real.le_sqrt_of_sq_le hsq

private lemma sum_rpow4_add_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, (f i + g i) ^ 4) ^ (1 / 4 : ℝ) ≤
      (∑ i ∈ s, f i ^ 4) ^ (1 / 4 : ℝ) + (∑ i ∈ s, g i ^ 4) ^ (1 / 4 : ℝ) := by
  have h := Real.Lp_add_le_of_nonneg (s := s) (f := f) (g := g) (p := 4)
    (by norm_num) hf hg
  simpa only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h

/-- Discrete 3D Cauchy–Schwarz inequality: `|⟨f, g⟩| ≤ ‖f‖_2 * ‖g‖_2`. -/
theorem gridInner_cauchy_schwarz {N : ℕ} {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    |gridInner N h f g| ≤ gridL2Norm N h f * gridL2Norm N h g := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset ((Fin N × Fin N × Fin N) × Fin 3))
    (fun q ↦ f q.1 q.2) (fun q ↦ g q.1 q.2)
  have hsum_fg : ∑ q : (Fin N × Fin N × Fin N) × Fin 3, f q.1 q.2 * g q.1 q.2 =
      ∑ p : Fin N × Fin N × Fin N, f p ⬝ᵥ g p := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [dotProduct]
  have hsum_f : ∑ q : (Fin N × Fin N × Fin N) × Fin 3, f q.1 q.2 ^ 2 =
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [vecSqNorm_eq_sum, Fin.sum_univ_three]
  have hsum_g : ∑ q : (Fin N × Fin N × Fin N) × Fin 3, g q.1 q.2 ^ 2 =
      ∑ p : Fin N × Fin N × Fin N, vecSqNorm (g p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [vecSqNorm_eq_sum, Fin.sum_univ_three]
  rw [hsum_fg, hsum_f, hsum_g] at hcs
  have hsq : gridInner N h f g ^ 2 ≤ gridNormSq N h f * gridNormSq N h g := by
    rw [gridInner_apply, gridNormSq_apply, gridNormSq_apply]
    calc (h ^ 3 * ∑ p, f p ⬝ᵥ g p) ^ 2
        = (h ^ 3) ^ 2 * (∑ p, f p ⬝ᵥ g p) ^ 2 := by ring
      _ ≤ (h ^ 3) ^ 2 * ((∑ p, vecSqNorm (f p)) * ∑ p, vecSqNorm (g p)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (h ^ 3 * ∑ p, vecSqNorm (f p)) * (h ^ 3 * ∑ p, vecSqNorm (g p)) := by ring
  rw [gridL2Norm_apply, gridL2Norm_apply, ← Real.sqrt_mul (gridNormSq_nonneg N hh f),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Young's inequality for `gridInner`: `|⟨f, g⟩| ≤ (1/(2η)) ‖f‖_2^2 + (η/2) ‖g‖_2^2`. -/
theorem gridInner_le_young {N : ℕ} {h : ℝ} (hh : 0 ≤ h) {η : ℝ} (hη : 0 < η)
    (f g : GridVec N) :
    |gridInner N h f g| ≤ (1 / (2 * η)) * gridNormSq N h f + (η / 2) * gridNormSq N h g := by
  have hcs := gridInner_cauchy_schwarz hh f g
  have hsq : 2 * η * (gridL2Norm N h f * gridL2Norm N h g) ≤
      gridL2Norm N h f ^ 2 + η ^ 2 * gridL2Norm N h g ^ 2 := by
    nlinarith [sq_nonneg (gridL2Norm N h f - η * gridL2Norm N h g)]
  rw [gridL2Norm_sq N hh, gridL2Norm_sq N hh] at hsq
  have hmul : gridL2Norm N h f * gridL2Norm N h g ≤
      (1 / (2 * η)) * gridNormSq N h f + (η / 2) * gridNormSq N h g := by
    have h2η : 0 < 2 * η := by positivity
    rw [← mul_le_mul_iff_right₀ h2η]
    calc 2 * η * (gridL2Norm N h f * gridL2Norm N h g)
        ≤ gridNormSq N h f + η ^ 2 * gridNormSq N h g := hsq
      _ = 2 * η * ((1 / (2 * η)) * gridNormSq N h f + (η / 2) * gridNormSq N h g) := by
          rw [mul_add, ← mul_assoc, mul_one_div_cancel h2η.ne', one_mul]; ring
  exact hcs.trans hmul

/-- Quadratic triangle inequality: `‖f + g‖_2^2 ≤ 2‖f‖_2^2 + 2‖g‖_2^2`. -/
theorem gridNormSq_add_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridNormSq N h (f + g) ≤ 2 * gridNormSq N h f + 2 * gridNormSq N h g := by
  have h1 := gridNormSq_add N h f g
  have h2 := gridNormSq_sub N h f g
  linarith [gridNormSq_nonneg N hh (f - g)]

/-- Quadratic triangle inequality for difference: `‖f - g‖_2^2 ≤ 2‖f‖_2^2 + 2‖g‖_2^2`. -/
theorem gridNormSq_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridNormSq N h (f - g) ≤ 2 * gridNormSq N h f + 2 * gridNormSq N h g := by
  have h1 := gridNormSq_add N h f g
  have h2 := gridNormSq_sub N h f g
  linarith [gridNormSq_nonneg N hh (f + g)]

/-- Extrapolation squared bound: `‖2f - g‖_2^2 ≤ 6‖f‖_2^2 + 3‖g‖_2^2`. -/
theorem gridNormSq_two_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridNormSq N h ((2 : ℝ) • f - g) ≤ 6 * gridNormSq N h f + 3 * gridNormSq N h g := by
  have hid : gridNormSq N h ((2 : ℝ) • f - g) + 2 * gridNormSq N h (f + g) =
      6 * gridNormSq N h f + 3 * gridNormSq N h g := by
    rw [gridNormSq_sub, gridNormSq_add, gridNormSq_smul, gridInner_smul_left]
    ring
  linarith [gridNormSq_nonneg N hh (f + g)]

/-- Discrete `ℓ^2` triangle inequality: `‖f + g‖_2 ≤ ‖f‖_2 + ‖g‖_2`. -/
theorem gridL2Norm_add_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridL2Norm N h (f + g) ≤ gridL2Norm N h f + gridL2Norm N h g := by
  have hsq : gridL2Norm N h (f + g) ^ 2 ≤ (gridL2Norm N h f + gridL2Norm N h g) ^ 2 := by
    rw [gridL2Norm_sq N hh, gridNormSq_add, add_sq, gridL2Norm_sq N hh, gridL2Norm_sq N hh]
    have hcs := (le_abs_self (gridInner N h f g)).trans (gridInner_cauchy_schwarz hh f g)
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (gridL2Norm_nonneg N h f) (gridL2Norm_nonneg N h g)) hsq

/-- Discrete `ℓ^2` triangle inequality for differences: `‖f - g‖_2 ≤ ‖f‖_2 + ‖g‖_2`. -/
theorem gridL2Norm_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridL2Norm N h (f - g) ≤ gridL2Norm N h f + gridL2Norm N h g := by
  have hneg : gridL2Norm N h (-g) = gridL2Norm N h g := by
    rw [gridL2Norm_apply, gridNormSq_neg, ← gridL2Norm_apply]
  simpa only [sub_eq_add_neg, hneg] using gridL2Norm_add_le N hh f (-g)

/-- Positive homogeneity of `gridL2Norm`: `‖c • f‖_2 = |c| * ‖f‖_2`. -/
theorem gridL2Norm_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    gridL2Norm N h (c • f) = |c| * gridL2Norm N h f := by
  rw [gridL2Norm_apply, gridNormSq_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs,
    ← gridL2Norm_apply]

/-- Squared gradient seminorm of `0` vanishes: `‖∇_h 0‖_2^2 = 0`. -/
theorem gridGradNormSq_zero (N : ℕ) (h : ℝ) : gridGradNormSq N h 0 = 0 := by
  rw [gridGradNormSq_eq_sum_diff]
  have hx : vecFwdDiffX N h (0 : GridVec N) = 0 := by
    ext p a; rw [vecFwdDiffX_apply, Pi.zero_apply]; split_ifs <;> simp
  have hy : vecFwdDiffY N h (0 : GridVec N) = 0 := by
    ext p a; rw [vecFwdDiffY_apply, Pi.zero_apply]; split_ifs <;> simp
  have hz : vecFwdDiffZ N h (0 : GridVec N) = 0 := by
    ext p a; rw [vecFwdDiffZ_apply, Pi.zero_apply]; split_ifs <;> simp
  rw [hx, hy, hz, gridNormSq_zero, add_zero, add_zero]

/-- Negation invariance of `gridGradNormSq`: `‖∇_h (-f)‖_2^2 = ‖∇_h f‖_2^2`. -/
theorem gridGradNormSq_neg (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridGradNormSq N h (-f) = gridGradNormSq N h f := by
  rw [gridGradNormSq_eq_sum_diff, gridGradNormSq_eq_sum_diff]
  have hx : vecFwdDiffX N h (-f) = -vecFwdDiffX N h f := by
    ext p a; simp only [vecFwdDiffX_apply, Pi.neg_apply]; split_ifs <;> ring
  have hy : vecFwdDiffY N h (-f) = -vecFwdDiffY N h f := by
    ext p a; simp only [vecFwdDiffY_apply, Pi.neg_apply]; split_ifs <;> ring
  have hz : vecFwdDiffZ N h (-f) = -vecFwdDiffZ N h f := by
    ext p a; simp only [vecFwdDiffZ_apply, Pi.neg_apply]; split_ifs <;> ring
  rw [hx, hy, hz, gridNormSq_neg, gridNormSq_neg, gridNormSq_neg]

/-- Quadratic scaling of `gridGradNormSq`: `‖∇_h (c • f)‖_2^2 = c^2 * ‖∇_h f‖_2^2`. -/
theorem gridGradNormSq_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    gridGradNormSq N h (c • f) = c ^ 2 * gridGradNormSq N h f := by
  rw [gridGradNormSq_eq_sum_diff, gridGradNormSq_eq_sum_diff, vecFwdDiffX_smul, vecFwdDiffY_smul,
    vecFwdDiffZ_smul, gridNormSq_smul, gridNormSq_smul, gridNormSq_smul]
  ring

/-- Quadratic triangle inequality for `gridGradNormSq`:
`‖∇_h (f + g)‖_2^2 ≤ 2‖∇_h f‖_2^2 + 2‖∇_h g‖_2^2`. -/
theorem gridGradNormSq_add_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradNormSq N h (f + g) ≤ 2 * gridGradNormSq N h f + 2 * gridGradNormSq N h g := by
  simp only [gridGradNormSq_eq_sum_diff, vecFwdDiffX_add, vecFwdDiffY_add, vecFwdDiffZ_add]
  linarith [gridNormSq_add_le N hh (vecFwdDiffX N h f) (vecFwdDiffX N h g),
    gridNormSq_add_le N hh (vecFwdDiffY N h f) (vecFwdDiffY N h g),
    gridNormSq_add_le N hh (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)]

/-- Quadratic triangle inequality for differences in `gridGradNormSq`. -/
theorem gridGradNormSq_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradNormSq N h (f - g) ≤ 2 * gridGradNormSq N h f + 2 * gridGradNormSq N h g := by
  simp only [gridGradNormSq_eq_sum_diff, vecFwdDiffX_sub, vecFwdDiffY_sub, vecFwdDiffZ_sub]
  linarith [gridNormSq_sub_le N hh (vecFwdDiffX N h f) (vecFwdDiffX N h g),
    gridNormSq_sub_le N hh (vecFwdDiffY N h f) (vecFwdDiffY N h g),
    gridNormSq_sub_le N hh (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)]

/-- Extrapolation squared bound for `gridGradNormSq`:
`‖∇_h (2f - g)‖_2^2 ≤ 6‖∇_h f‖_2^2 + 3‖∇_h g‖_2^2`. -/
theorem gridGradNormSq_two_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradNormSq N h ((2 : ℝ) • f - g) ≤
      6 * gridGradNormSq N h f + 3 * gridGradNormSq N h g := by
  simp only [gridGradNormSq_eq_sum_diff, vecFwdDiffX_sub, vecFwdDiffY_sub, vecFwdDiffZ_sub,
    vecFwdDiffX_smul, vecFwdDiffY_smul, vecFwdDiffZ_smul]
  linarith [gridNormSq_two_sub_le N hh (vecFwdDiffX N h f) (vecFwdDiffX N h g),
    gridNormSq_two_sub_le N hh (vecFwdDiffY N h f) (vecFwdDiffY N h g),
    gridNormSq_two_sub_le N hh (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)]

/-- Triangle inequality for `gridGradL2Norm`: `‖∇_h (f + g)‖_2 ≤ ‖∇_h f‖_2 + ‖∇_h g‖_2`. -/
theorem gridGradL2Norm_add_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradL2Norm N h (f + g) ≤ gridGradL2Norm N h f + gridGradL2Norm N h g := by
  have hsq : gridGradL2Norm N h (f + g) ^ 2 ≤
      (gridGradL2Norm N h f + gridGradL2Norm N h g) ^ 2 := by
    rw [gridGradL2Norm_sq N hh, gridGradNormSq_eq_sum_diff, vecFwdDiffX_add, vecFwdDiffY_add,
      vecFwdDiffZ_add, gridNormSq_add, gridNormSq_add, gridNormSq_add, add_sq,
      gridGradL2Norm_sq N hh, gridGradL2Norm_sq N hh, gridGradNormSq_eq_sum_diff,
      gridGradNormSq_eq_sum_diff]
    have hx := (le_abs_self _).trans
      (gridInner_cauchy_schwarz hh (vecFwdDiffX N h f) (vecFwdDiffX N h g))
    have hy := (le_abs_self _).trans
      (gridInner_cauchy_schwarz hh (vecFwdDiffY N h f) (vecFwdDiffY N h g))
    have hz := (le_abs_self _).trans
      (gridInner_cauchy_schwarz hh (vecFwdDiffZ N h f) (vecFwdDiffZ N h g))
    have hcs3 := three_term_cauchy_schwarz
      (gridL2Norm N h (vecFwdDiffX N h f)) (gridL2Norm N h (vecFwdDiffY N h f))
      (gridL2Norm N h (vecFwdDiffZ N h f)) (gridL2Norm N h (vecFwdDiffX N h g))
      (gridL2Norm N h (vecFwdDiffY N h g)) (gridL2Norm N h (vecFwdDiffZ N h g))
    rw [gridL2Norm_sq N hh, gridL2Norm_sq N hh, gridL2Norm_sq N hh,
      gridL2Norm_sq N hh, gridL2Norm_sq N hh, gridL2Norm_sq N hh,
      ← gridGradNormSq_eq_sum_diff, ← gridGradNormSq_eq_sum_diff,
      ← gridGradL2Norm_apply, ← gridGradL2Norm_apply] at hcs3
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (gridGradL2Norm_nonneg N h f) (gridGradL2Norm_nonneg N h g)) hsq

/-- Triangle inequality for differences in `gridGradL2Norm`. -/
theorem gridGradL2Norm_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradL2Norm N h (f - g) ≤ gridGradL2Norm N h f + gridGradL2Norm N h g := by
  have hneg : gridGradL2Norm N h (-g) = gridGradL2Norm N h g := by
    rw [gridGradL2Norm_apply, gridGradNormSq_neg, ← gridGradL2Norm_apply]
  simpa only [sub_eq_add_neg, hneg] using gridGradL2Norm_add_le N hh f (-g)

/-- Positive homogeneity of `gridGradL2Norm`: `‖∇_h (c • f)‖_2 = |c| * ‖∇_h f‖_2`. -/
theorem gridGradL2Norm_smul (N : ℕ) (h c : ℝ) (f : GridVec N) :
    gridGradL2Norm N h (c • f) = |c| * gridGradL2Norm N h f := by
  rw [gridGradL2Norm_apply, gridGradNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← gridGradL2Norm_apply]

/-- Triangle inequality for `gridLinfNorm`: `‖f + g‖_∞ ≤ ‖f‖_∞ + ‖g‖_∞`. -/
theorem gridLinfNorm_add_le {N : ℕ} (f g : GridVec N) :
    gridLinfNorm (f + g) ≤ gridLinfNorm f + gridLinfNorm g := by
  rw [gridLinfNorm_le_iff (add_nonneg (gridLinfNorm_nonneg f) (gridLinfNorm_nonneg g))]
  intro p
  exact (vecNorm_add_le (f p) (g p)).trans
    (add_le_add (vecNorm_le_gridLinfNorm f p) (vecNorm_le_gridLinfNorm g p))

/-- Triangle inequality for differences in `gridLinfNorm`: `‖f - g‖_∞ ≤ ‖f‖_∞ + ‖g‖_∞`. -/
theorem gridLinfNorm_sub_le {N : ℕ} (f g : GridVec N) :
    gridLinfNorm (f - g) ≤ gridLinfNorm f + gridLinfNorm g := by
  rw [gridLinfNorm_le_iff (add_nonneg (gridLinfNorm_nonneg f) (gridLinfNorm_nonneg g))]
  intro p
  exact (vecNorm_sub_le (f p) (g p)).trans
    (add_le_add (vecNorm_le_gridLinfNorm f p) (vecNorm_le_gridLinfNorm g p))

/-- Positive homogeneity of `gridLinfNorm`: `‖c • f‖_∞ = |c| * ‖f‖_∞`. -/
theorem gridLinfNorm_smul {N : ℕ} (c : ℝ) (f : GridVec N) :
    gridLinfNorm (c • f) = |c| * gridLinfNorm f := by
  rw [gridLinfNorm_apply, gridLinfNorm_apply]
  have hfun : (fun p ↦ vecNorm ((c • f) p)) = |c| • fun p ↦ vecNorm (f p) := by
    ext p; rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, vecNorm_smul]
  rw [hfun, NumericalAnalysis.gridLinftyNorm_smul, abs_abs]

private noncomputable def cellGradFrob (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) : ℝ :=
  Real.sqrt (vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p))

private lemma cellGradFrob_nonneg (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) : 0 ≤ cellGradFrob N h f p :=
  Real.sqrt_nonneg _

private lemma cellGradFrob_pow_four (N : ℕ) (h : ℝ) (f : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    cellGradFrob N h f p ^ 4 =
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2 := by
  dsimp [cellGradFrob]
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (vecGradSq_nonneg _ _ _)]

private lemma cellGradFrob_add_le (N : ℕ) (h : ℝ) (f g : GridVec N)
    (p : Fin N × Fin N × Fin N) :
    cellGradFrob N h (f + g) p ≤ cellGradFrob N h f p + cellGradFrob N h g p := by
  have hsq : cellGradFrob N h (f + g) p ^ 2 ≤
      (cellGradFrob N h f p + cellGradFrob N h g p) ^ 2 := by
    dsimp [cellGradFrob]
    rw [Real.sq_sqrt (vecGradSq_nonneg _ _ _), add_sq, Real.sq_sqrt (vecGradSq_nonneg _ _ _),
      Real.sq_sqrt (vecGradSq_nonneg _ _ _), vecGradSq_apply, vecGradSq_apply, vecGradSq_apply,
      vecFwdDiffX_add, vecFwdDiffY_add, vecFwdDiffZ_add, Pi.add_apply, Pi.add_apply, Pi.add_apply]
    have hx := vecNorm_add_le (vecFwdDiffX N h f p) (vecFwdDiffX N h g p)
    have hy := vecNorm_add_le (vecFwdDiffY N h f p) (vecFwdDiffY N h g p)
    have hz := vecNorm_add_le (vecFwdDiffZ N h f p) (vecFwdDiffZ N h g p)
    have hxn := pow_le_pow_left₀ (vecNorm_nonneg _) hx 2
    have hyn := pow_le_pow_left₀ (vecNorm_nonneg _) hy 2
    have hzn := pow_le_pow_left₀ (vecNorm_nonneg _) hz 2
    rw [vecNorm_sq, add_sq, vecNorm_sq, vecNorm_sq] at hxn hyn hzn
    have hcs := three_term_cauchy_schwarz
      (vecNorm (vecFwdDiffX N h f p)) (vecNorm (vecFwdDiffY N h f p))
      (vecNorm (vecFwdDiffZ N h f p)) (vecNorm (vecFwdDiffX N h g p))
      (vecNorm (vecFwdDiffY N h g p)) (vecNorm (vecFwdDiffZ N h g p))
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq, vecNorm_sq] at hcs
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (add_nonneg (cellGradFrob_nonneg N h f p) (cellGradFrob_nonneg N h g p)) hsq

/-- Triangle inequality for `gridGradL4Norm`: `‖∇_h (f + g)‖_4 ≤ ‖∇_h f‖_4 + ‖∇_h g‖_4`. -/
theorem gridGradL4Norm_add_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradL4Norm N h (f + g) ≤ gridGradL4Norm N h f + gridGradL4Norm N h g := by
  have hsum : (∑ p, cellGradFrob N h (f + g) p ^ 4) ^ (1 / 4 : ℝ) ≤
      (∑ p, cellGradFrob N h f p ^ 4) ^ (1 / 4 : ℝ) +
        (∑ p, cellGradFrob N h g p ^ 4) ^ (1 / 4 : ℝ) := by
    have hpt : ∑ p : Fin N × Fin N × Fin N, cellGradFrob N h (f + g) p ^ 4 ≤
        ∑ p, (cellGradFrob N h f p + cellGradFrob N h g p) ^ 4 :=
      Finset.sum_le_sum fun p _ ↦
        pow_le_pow_left₀ (cellGradFrob_nonneg N h (f + g) p) (cellGradFrob_add_le N h f g p) 4
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hpt
      (by norm_num)).trans (sum_rpow4_add_le Finset.univ
        (fun p _ ↦ cellGradFrob_nonneg N h f p) (fun p _ ↦ cellGradFrob_nonneg N h g p))
  have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh 3
  have hh3r : 0 ≤ (h ^ 3) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh3 _
  have hterm : ∀ u : GridVec N,
      (h ^ 3) ^ (1 / 4 : ℝ) * (∑ p, cellGradFrob N h u p ^ 4) ^ (1 / 4 : ℝ) =
        gridGradL4Norm N h u := fun u ↦ by
    rw [← Real.mul_rpow hh3 (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [cellGradFrob_pow_four]
    rw [← gridGradL4Pow_apply, ← gridGradL4Norm_apply]
  have hmul := mul_le_mul_of_nonneg_left hsum hh3r
  rw [mul_add, hterm (f + g), hterm f, hterm g] at hmul
  exact hmul

/-- Triangle inequality for differences in `gridGradL4Norm`. -/
theorem gridGradL4Norm_sub_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    gridGradL4Norm N h (f - g) ≤ gridGradL4Norm N h f + gridGradL4Norm N h g := by
  have hneg : gridGradL4Norm N h (-g) = gridGradL4Norm N h g := by
    rw [gridGradL4Norm_apply, gridGradL4Pow_apply, gridGradL4Norm_apply, gridGradL4Pow_apply]
    refine congrArg (· ^ (1 / 4 : ℝ))
      (congrArg (h ^ 3 * ·) (Finset.sum_congr rfl fun p _ ↦ ?_))
    have hx : vecFwdDiffX N h (-g) p = -vecFwdDiffX N h g p := by
      ext a; simp only [vecFwdDiffX_apply, Pi.neg_apply]; split_ifs <;> ring
    have hy : vecFwdDiffY N h (-g) p = -vecFwdDiffY N h g p := by
      ext a; simp only [vecFwdDiffY_apply, Pi.neg_apply]; split_ifs <;> ring
    have hz : vecFwdDiffZ N h (-g) p = -vecFwdDiffZ N h g p := by
      ext a; simp only [vecFwdDiffZ_apply, Pi.neg_apply]; split_ifs <;> ring
    rw [hx, hy, hz, vecGradSq_apply, vecGradSq_apply, vecSqNorm_neg, vecSqNorm_neg,
      vecSqNorm_neg]
  simpa only [sub_eq_add_neg, hneg] using gridGradL4Norm_add_le N hh f (-g)

/-- Positive homogeneity of `gridGradL4Norm`: `‖∇_h (c • f)‖_4 = |c| * ‖∇_h f‖_4`. -/
theorem gridGradL4Norm_smul (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (c : ℝ) (f : GridVec N) :
    gridGradL4Norm N h (c • f) = |c| * gridGradL4Norm N h f := by
  have hpow : gridGradL4Pow N h (c • f) = c ^ 4 * gridGradL4Pow N h f := by
    rw [gridGradL4Pow_apply, gridGradL4Pow_apply]
    have hsum : (∑ p, vecGradSq (vecFwdDiffX N h (c • f) p) (vecFwdDiffY N h (c • f) p)
        (vecFwdDiffZ N h (c • f) p) ^ 2) =
        c ^ 4 * ∑ p, vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p)
          (vecFwdDiffZ N h f p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [vecFwdDiffX_smul, vecFwdDiffY_smul, vecFwdDiffZ_smul, Pi.smul_apply, Pi.smul_apply,
        Pi.smul_apply, vecGradSq_apply, vecSqNorm_smul, vecSqNorm_smul, vecSqNorm_smul,
        ← mul_add, ← mul_add, ← vecGradSq_apply, mul_pow]
      ring
    rw [hsum]; ring
  rw [gridGradL4Norm_apply, hpow, Real.mul_rpow (by positivity) (gridGradL4Pow_nonneg N hh f),
    ← gridGradL4Norm_apply]
  have hc4 : (c ^ 4) ^ (1 / 4 : ℝ) = |c| := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, ← Real.rpow_natCast (c ^ 2) 2,
      ← Real.rpow_mul (sq_nonneg c), show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  rw [hc4]

/-- Component bridge: `boxCellL2Norm3D N h (vecComp f a) ≤ gridL2Norm N h f`. -/
theorem boxCellL2Norm3D_vecComp_le_gridL2Norm (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (f : GridVec N) (a : Fin 3) :
    NumericalAnalysis.boxCellL2Norm3D N h (vecComp f a) ≤ gridL2Norm N h f := by
  rw [NumericalAnalysis.boxCellL2Norm3D_apply, gridL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  rw [gridNormSq_eq_sum_boxCellNormSq3D]
  exact Finset.single_le_sum (fun b _ ↦ NumericalAnalysis.boxCellNormSq3D_nonneg N hh _)
    (Finset.mem_univ a)

/-- Component bridge: `boxGradL2Norm3D N h (vecComp f a) ≤ gridGradL2Norm N h f`. -/
theorem boxGradL2Norm3D_vecComp_le_gridGradL2Norm (N : ℕ) {h : ℝ} (hh : 0 ≤ h)
    (f : GridVec N) (a : Fin 3) :
    NumericalAnalysis.boxGradL2Norm3D N h (vecComp f a) ≤ gridGradL2Norm N h f := by
  rw [NumericalAnalysis.boxGradL2Norm3D_apply, gridGradL2Norm_apply]
  refine Real.sqrt_le_sqrt ?_
  rw [gridGradNormSq_apply]
  exact Finset.single_le_sum (fun b _ ↦ NumericalAnalysis.boxGradNormSq3D_nonneg N hh _)
    (Finset.mem_univ a)

/-- `ℓ^2` norm bound by `ℓ^∞` norm when `Nh ≤ 1`: `‖f‖_2 ≤ ‖f‖_∞`. -/
theorem gridL2Norm_le_gridLinfNorm (N : ℕ) (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h)
    (hNh : (N : ℝ) * h ≤ 1) (f : GridVec N) :
    gridL2Norm N h f ≤ gridLinfNorm f := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_le : h ≤ 1 / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hNh
  have hsum : (∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p)) ≤
      (N : ℝ) ^ 3 * gridLinfNorm f ^ 2 := by
    calc (∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p))
        ≤ ∑ _ : Fin N × Fin N × Fin N, gridLinfNorm f ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [← vecNorm_sq]
            exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_le_gridLinfNorm f p) 2
      _ = (N : ℝ) ^ 3 * gridLinfNorm f ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hsq : gridNormSq N h f ≤ gridLinfNorm f ^ 2 := by
    rw [gridNormSq_apply]
    calc h ^ 3 * ∑ p, vecSqNorm (f p)
        ≤ (1 / (N : ℝ)) ^ 3 * ((N : ℝ) ^ 3 * gridLinfNorm f ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hh hh_le 3) hsum
            (Finset.sum_nonneg fun _ _ ↦ vecSqNorm_nonneg _) (by positivity)
      _ = gridLinfNorm f ^ 2 := by field_simp [hN_pos.ne']
  rw [gridL2Norm_apply, ← Real.sqrt_sq (gridLinfNorm_nonneg f)]
  exact Real.sqrt_le_sqrt hsq

/-- `ℓ^4` norm bound by `ℓ^∞` norm when `Nh ≤ 1`: `‖f‖_4 ≤ ‖f‖_∞`. -/
theorem gridL4Norm_le_gridLinfNorm (N : ℕ) (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h)
    (hNh : (N : ℝ) * h ≤ 1) (f : GridVec N) :
    gridL4Norm N h f ≤ gridLinfNorm f := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_le : h ≤ 1 / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hNh
  have hsum : (∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2) ≤
      (N : ℝ) ^ 3 * gridLinfNorm f ^ 4 := by
    calc (∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2)
        ≤ ∑ _ : Fin N × Fin N × Fin N, gridLinfNorm f ^ 4 :=
          Finset.sum_le_sum fun p _ ↦ by
            rw [← vecNorm_sq, ← pow_mul]
            exact pow_le_pow_left₀ (vecNorm_nonneg _) (vecNorm_le_gridLinfNorm f p) 4
      _ = (N : ℝ) ^ 3 * gridLinfNorm f ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hpow4 : gridL4Pow N h f ≤ gridLinfNorm f ^ 4 := by
    rw [gridL4Pow_apply]
    calc h ^ 3 * ∑ p, vecSqNorm (f p) ^ 2
        ≤ (1 / (N : ℝ)) ^ 3 * ((N : ℝ) ^ 3 * gridLinfNorm f ^ 4) :=
          mul_le_mul (pow_le_pow_left₀ hh hh_le 3) hsum
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = gridLinfNorm f ^ 4 := by field_simp [hN_pos.ne']
  have hrpow := Real.rpow_le_rpow (gridL4Pow_nonneg N hh f) hpow4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridL4Norm_apply, ← Real.rpow_natCast (gridLinfNorm f) 4,
    ← Real.rpow_mul (gridLinfNorm_nonneg f)] at hrpow
  simpa using hrpow

/-- Gradient `ℓ^4` norm bound by gradient `ℓ^∞` norm when `Nh ≤ 1`: `‖∇_h f‖_4 ≤ ‖∇_h f‖_∞`. -/
theorem gridGradL4Norm_le_gridGradLinfNorm (N : ℕ) (hN : 0 < N) {h : ℝ} (hh : 0 ≤ h)
    (hNh : (N : ℝ) * h ≤ 1) (f : GridVec N) :
    gridGradL4Norm N h f ≤ gridGradLinfNorm N h f := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_le : h ≤ 1 / (N : ℝ) := (le_div_iff₀' hN_pos).mpr hNh
  have hpt : ∀ p : Fin N × Fin N × Fin N,
      cellGradFrob N h f p ≤ gridGradLinfNorm N h f := fun p ↦ by
    have hle := NumericalAnalysis.abs_apply_le_gridLinftyNorm (cellGradFrob N h f) p
    rw [abs_of_nonneg (cellGradFrob_nonneg N h f p)] at hle
    rw [gridGradLinfNorm_apply]
    exact hle
  have hsum : (∑ p, cellGradFrob N h f p ^ 4) ≤ (N : ℝ) ^ 3 * gridGradLinfNorm N h f ^ 4 := by
    calc (∑ p, cellGradFrob N h f p ^ 4)
        ≤ ∑ _ : Fin N × Fin N × Fin N, gridGradLinfNorm N h f ^ 4 :=
          Finset.sum_le_sum fun p _ ↦
            pow_le_pow_left₀ (cellGradFrob_nonneg N h f p) (hpt p) 4
      _ = (N : ℝ) ^ 3 * gridGradLinfNorm N h f ^ 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have hpow4 : gridGradL4Pow N h f ≤ gridGradLinfNorm N h f ^ 4 := by
    rw [gridGradL4Pow_apply]
    simp_rw [← cellGradFrob_pow_four]
    calc h ^ 3 * ∑ p, cellGradFrob N h f p ^ 4
        ≤ (1 / (N : ℝ)) ^ 3 * ((N : ℝ) ^ 3 * gridGradLinfNorm N h f ^ 4) :=
          mul_le_mul (pow_le_pow_left₀ hh hh_le 3) hsum
            (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = gridGradLinfNorm N h f ^ 4 := by field_simp [hN_pos.ne']
  have hrpow := Real.rpow_le_rpow (gridGradL4Pow_nonneg N hh f) hpow4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridGradL4Norm_apply, ← Real.rpow_natCast (gridGradLinfNorm N h f) 4,
    ← Real.rpow_mul (gridGradLinfNorm_nonneg N h f)] at hrpow
  simpa using hrpow

end GridNormInequalities

/-! ### 3. Discrete Integration by Parts and BDF2 G-Norm Identity -/

section DiscreteIBPAndBDF2

/-- Discrete integration by parts: `⟨-Δ_h f, f⟩ = ‖∇_h f‖_2^2`. -/
theorem gridInner_neg_vecLaplacian_self (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridInner N h (-vecLaplacian N h f) f = gridGradNormSq N h f := by
  rw [gridInner_eq_sum_boxCellInner3D, gridGradNormSq_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcomp : vecComp (-vecLaplacian N h f) a =
      Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp f a := by
    ext p; rw [vecComp_apply, Pi.neg_apply, Pi.neg_apply, vecLaplacian_apply, neg_neg]
  rw [hcomp, NumericalAnalysis.boxCellInner3D_neumannLaplacian3D_self]

/-- Discrete integration by parts: `⟨Δ_h f, f⟩ = -‖∇_h f‖_2^2`. -/
theorem gridInner_vecLaplacian_self (N : ℕ) (h : ℝ) (f : GridVec N) :
    gridInner N h (vecLaplacian N h f) f = -gridGradNormSq N h f := by
  have hneg : gridInner N h (-vecLaplacian N h f) f = -gridInner N h (vecLaplacian N h f) f := by
    rw [show -vecLaplacian N h f = (-1 : ℝ) • vecLaplacian N h f by ext p a; simp,
      gridInner_smul_left]; ring
  linarith [gridInner_neg_vecLaplacian_self N h f]

/-- Bilinear discrete integration by parts for `-Δ_h`:
`⟨-Δ_h f, g⟩ = ⟨D_x f, D_x g⟩ + ⟨D_y f, D_y g⟩ + ⟨D_z f, D_z g⟩`. -/
theorem gridInner_neg_vecLaplacian_eq (N : ℕ) (h : ℝ) (f g : GridVec N) :
    gridInner N h (-vecLaplacian N h f) g =
      gridInner N h (vecFwdDiffX N h f) (vecFwdDiffX N h g) +
        gridInner N h (vecFwdDiffY N h f) (vecFwdDiffY N h g) +
        gridInner N h (vecFwdDiffZ N h f) (vecFwdDiffZ N h g) := by
  have hcomm : gridInner N h (-vecLaplacian N h f) g =
      gridInner N h (-vecLaplacian N h g) f := by
    rw [gridInner_eq_sum_boxCellInner3D, gridInner_eq_sum_boxCellInner3D]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hca : ∀ u : GridVec N, vecComp (-vecLaplacian N h u) a =
        Matrix.neumannLaplacian3D N N N h h h *ᵥ vecComp u a := fun u ↦ by
      ext p; rw [vecComp_apply, Pi.neg_apply, Pi.neg_apply, vecLaplacian_apply, neg_neg]
    rw [hca f, hca g, NumericalAnalysis.boxCellInner3D_neumannLaplacian3D_comm,
      NumericalAnalysis.boxCellInner3D_comm]
  have hadd := gridInner_neg_vecLaplacian_self N h (f + g)
  have hsub := gridInner_neg_vecLaplacian_self N h (f - g)
  have hneg_add : -vecLaplacian N h (f + g) = -vecLaplacian N h f + -vecLaplacian N h g := by
    rw [vecLaplacian_add, neg_add]
  have hneg_sub : -vecLaplacian N h (f - g) = -vecLaplacian N h f - -vecLaplacian N h g := by
    ext p a; simp only [Pi.neg_apply, Pi.sub_apply, vecLaplacian_sub]; ring
  rw [hneg_add, gridInner_add_left, gridInner_add_right, gridInner_add_right,
    gridInner_neg_vecLaplacian_self, gridInner_neg_vecLaplacian_self, hcomm] at hadd
  rw [hneg_sub, gridInner_sub_left, gridInner_sub_right, gridInner_sub_right,
    gridInner_neg_vecLaplacian_self, gridInner_neg_vecLaplacian_self, hcomm] at hsub
  have hpol_lhs : 4 * gridInner N h (-vecLaplacian N h f) g =
      gridGradNormSq N h (f + g) - gridGradNormSq N h (f - g) := by
    rw [hcomm, ← hadd, ← hsub]; ring
  have hpol_rhs : 4 * (gridInner N h (vecFwdDiffX N h f) (vecFwdDiffX N h g) +
      gridInner N h (vecFwdDiffY N h f) (vecFwdDiffY N h g) +
      gridInner N h (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)) =
      gridGradNormSq N h (f + g) - gridGradNormSq N h (f - g) := by
    simp only [gridGradNormSq_eq_sum_diff, vecFwdDiffX_add, vecFwdDiffY_add, vecFwdDiffZ_add,
      vecFwdDiffX_sub, vecFwdDiffY_sub, vecFwdDiffZ_sub, gridNormSq_add, gridNormSq_sub]
    ring
  linarith

/-- Gradient pairing bound for the discrete Laplacian:
`|⟨Δ_h f, g⟩| ≤ ‖∇_h f‖_2 * ‖∇_h g‖_2`. -/
theorem abs_gridInner_vecLaplacian_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f g : GridVec N) :
    |gridInner N h (vecLaplacian N h f) g| ≤ gridGradL2Norm N h f * gridGradL2Norm N h g := by
  have hneg : gridInner N h (-vecLaplacian N h f) g = -gridInner N h (vecLaplacian N h f) g := by
    rw [show -vecLaplacian N h f = (-1 : ℝ) • vecLaplacian N h f by ext p a; simp,
      gridInner_smul_left]; ring
  rw [← abs_neg, ← hneg, gridInner_neg_vecLaplacian_eq]
  have htri : |gridInner N h (vecFwdDiffX N h f) (vecFwdDiffX N h g) +
      gridInner N h (vecFwdDiffY N h f) (vecFwdDiffY N h g) +
      gridInner N h (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)| ≤
      |gridInner N h (vecFwdDiffX N h f) (vecFwdDiffX N h g)| +
      |gridInner N h (vecFwdDiffY N h f) (vecFwdDiffY N h g)| +
      |gridInner N h (vecFwdDiffZ N h f) (vecFwdDiffZ N h g)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcs := add_le_add (add_le_add
    (gridInner_cauchy_schwarz hh (vecFwdDiffX N h f) (vecFwdDiffX N h g))
    (gridInner_cauchy_schwarz hh (vecFwdDiffY N h f) (vecFwdDiffY N h g)))
    (gridInner_cauchy_schwarz hh (vecFwdDiffZ N h f) (vecFwdDiffZ N h g))
  have hcs3 := three_term_cauchy_schwarz
    (gridL2Norm N h (vecFwdDiffX N h f)) (gridL2Norm N h (vecFwdDiffY N h f))
    (gridL2Norm N h (vecFwdDiffZ N h f)) (gridL2Norm N h (vecFwdDiffX N h g))
    (gridL2Norm N h (vecFwdDiffY N h g)) (gridL2Norm N h (vecFwdDiffZ N h g))
  rw [gridL2Norm_sq N hh, gridL2Norm_sq N hh, gridL2Norm_sq N hh,
    gridL2Norm_sq N hh, gridL2Norm_sq N hh, gridL2Norm_sq N hh,
    ← gridGradNormSq_eq_sum_diff, ← gridGradNormSq_eq_sum_diff,
    ← gridGradL2Norm_apply, ← gridGradL2Norm_apply] at hcs3
  exact htri.trans (hcs.trans hcs3)

/-- Exact BDF2 G-norm identity in `gridInner`:
`⟨(3/(2k))a - (2/k)b + (1/(2k))c, a⟩ =`
`(1/(4k))(‖a‖_2^2 - ‖b‖_2^2 + ‖2a-b‖_2^2 - ‖2b-c‖_2^2 + ‖a-2b+c‖_2^2)`. -/
theorem gridInner_bdf2_identity (N : ℕ) (h k : ℝ) (hk : k ≠ 0) (a b c : GridVec N) :
    gridInner N h ((3 / (2 * k)) • a - (2 / k) • b + (1 / (2 * k)) • c) a =
      (1 / (4 * k)) * (gridNormSq N h a - gridNormSq N h b +
        gridNormSq N h ((2 : ℝ) • a - b) - gridNormSq N h ((2 : ℝ) • b - c) +
        gridNormSq N h (a - (2 : ℝ) • b + c)) := by
  simp only [gridNormSq_def, gridInner_add_left, gridInner_add_right, gridInner_sub_left,
    gridInner_sub_right, gridInner_smul_left, gridInner_smul_right,
    gridInner_comm N h b a, gridInner_comm N h c a, gridInner_comm N h c b]
  field_simp [hk]
  ring

end DiscreteIBPAndBDF2

/-! ### 4. Inverse Inequalities and Discrete Sobolev Inequality -/

section InverseAndSobolev

/-- Trivial 3D `ℓ^∞` inverse inequality: `‖f‖_∞ ≤ h^{-3/2} ‖f‖_2` for `0 < h`. -/
theorem gridLinfNorm_le_inv_l2 (N : ℕ) {h : ℝ} (hh : 0 < h) (f : GridVec N) :
    gridLinfNorm f ≤ h ^ (-3 / 2 : ℝ) * gridL2Norm N h f := by
  have hinv_nn : 0 ≤ h ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hh.le _
  rw [gridLinfNorm_le_iff (mul_nonneg hinv_nn (gridL2Norm_nonneg N h f))]
  intro p
  have hsingle : vecSqNorm (f p) ≤ ∑ q : Fin N × Fin N × Fin N, vecSqNorm (f q) :=
    Finset.single_le_sum (fun _ _ ↦ vecSqNorm_nonneg _) (Finset.mem_univ p)
  have hmul : h ^ 3 * vecSqNorm (f p) ≤ gridNormSq N h f := by
    rw [gridNormSq_apply]
    exact mul_le_mul_of_nonneg_left hsingle (pow_nonneg hh.le 3)
  have hdiv : vecSqNorm (f p) ≤ h ^ (-3 : ℝ) * gridNormSq N h f := by
    have hpow : h ^ (-3 : ℝ) * (h ^ 3 * vecSqNorm (f p)) = vecSqNorm (f p) := by
      rw [← Real.rpow_natCast h 3, ← mul_assoc, ← Real.rpow_add hh]; simp
    calc vecSqNorm (f p) = h ^ (-3 : ℝ) * (h ^ 3 * vecSqNorm (f p)) := hpow.symm
      _ ≤ h ^ (-3 : ℝ) * gridNormSq N h f :=
          mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hh.le _)
  have hsqrt := Real.sqrt_le_sqrt hdiv
  rw [← vecNorm_apply, Real.sqrt_mul (Real.rpow_nonneg hh.le _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul hh.le, show (-3 : ℝ) * (1 / 2 : ℝ) = -3 / 2 by norm_num,
    ← gridL2Norm_apply] at hsqrt
  exact hsqrt

/-- 3D discrete `H^1_h` inverse-Sobolev inequality `(inverse-1)` (`ccclemC1`):
`‖f‖_∞ ≤ 54 h^{-1/2} (‖f‖_2 + ‖∇_h f‖_2)` for `h = 1 / N`. -/
theorem gridLinfNorm_le_h1_inverse (N : ℕ) (hN : 0 < N) (f : GridVec N) :
    let h : ℝ := 1 / (N : ℝ)
    gridLinfNorm f ≤ 54 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hRHS_nn : 0 ≤ 54 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hh_pos.le _))
      (add_nonneg (gridL2Norm_nonneg N h f) (gridGradL2Norm_nonneg N h f))
  rw [gridLinfNorm_le_iff hRHS_nn]
  intro p
  have htri : vecNorm (f p) ≤ ∑ a : Fin 3, |vecComp f a p| := by
    rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), vecNorm_apply,
      vecSqNorm_eq_sum]
    refine Real.sqrt_le_sqrt ?_
    rw [Fin.sum_univ_three, vecComp_apply, vecComp_apply, vecComp_apply]
    nlinarith [sq_abs (f p 0), sq_abs (f p 1), sq_abs (f p 2),
      abs_nonneg (f p 0), abs_nonneg (f p 1), abs_nonneg (f p 2)]
  have hcomp : ∀ a : Fin 3, |vecComp f a p| ≤
      18 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) := fun a ↦ by
    have hinf := NumericalAnalysis.abs_apply_le_gridLinftyNorm (vecComp f a) p
    have hinv := NumericalAnalysis.gridLinftyNorm_le_box_h1_inverse N hN zero_lt_one (vecComp f a)
    dsimp only at hinv
    rw [one_div_one, one_mul] at hinv
    have hl2 := boxCellL2Norm3D_vecComp_le_gridL2Norm N hh_pos.le f a
    have hg2 := boxGradL2Norm3D_vecComp_le_gridGradL2Norm N hh_pos.le f a
    calc |vecComp f a p| ≤ NumericalAnalysis.gridLinftyNorm (vecComp f a) := hinf
      _ ≤ 18 * h ^ (-1 / 2 : ℝ) *
            (NumericalAnalysis.boxCellL2Norm3D N h (vecComp f a) +
              NumericalAnalysis.boxGradL2Norm3D N h (vecComp f a)) := hinv
      _ ≤ 18 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) :=
          mul_le_mul_of_nonneg_left (add_le_add hl2 hg2)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hh_pos.le _))
  calc vecNorm (f p) ≤ ∑ a : Fin 3, |vecComp f a p| := htri
    _ ≤ ∑ _ : Fin 3, 18 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) :=
        Finset.sum_le_sum fun a _ ↦ hcomp a
    _ = 54 * h ^ (-1 / 2 : ℝ) * (gridL2Norm N h f + gridGradL2Norm N h f) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num; ring

/-- Trivial 3D gradient `ℓ^4` inverse inequality `(inverse-1)`:
`‖∇_h f‖_4 ≤ h^{-3/4} ‖∇_h f‖_2` for `0 < h`. -/
theorem gridGradL4Norm_le_inv_l2 (N : ℕ) {h : ℝ} (hh : 0 < h) (f : GridVec N) :
    gridGradL4Norm N h f ≤ h ^ (-3 / 4 : ℝ) * gridGradL2Norm N h f := by
  have hsq_sum : (∑ p : Fin N × Fin N × Fin N,
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) ^ 2) ≤
      (∑ p : Fin N × Fin N × Fin N,
        vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun p _ ↦ vecGradSq_nonneg _ _ _
  have hgrad_sum : h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
      vecGradSq (vecFwdDiffX N h f p) (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p) =
      gridGradNormSq N h f := by
    simp only [vecGradSq_apply, Finset.sum_add_distrib, mul_add, ← gridNormSq_apply,
      ← gridGradNormSq_eq_sum_diff]
  have hl4 : gridGradL4Pow N h f ≤ h ^ (-3 : ℝ) * gridGradNormSq N h f ^ 2 := by
    rw [gridGradL4Pow_apply, ← hgrad_sum]
    have hfac : h ^ (-3 : ℝ) * (h ^ 3 * ∑ p, vecGradSq (vecFwdDiffX N h f p)
        (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) ^ 2 =
        h ^ 3 * (∑ p, vecGradSq (vecFwdDiffX N h f p)
          (vecFwdDiffY N h f p) (vecFwdDiffZ N h f p)) ^ 2 := by
      have hp : h ^ (-3 : ℝ) * (h ^ 3) ^ 2 = h ^ 3 := by
        rw [← pow_mul, ← Real.rpow_natCast h (3 * 2), ← Real.rpow_natCast h 3,
          ← Real.rpow_add hh]
        norm_num
      rw [mul_pow, ← mul_assoc, hp]
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsq_sum (pow_nonneg hh.le 3)
  have hrpow := Real.rpow_le_rpow (gridGradL4Pow_nonneg N hh.le f) hl4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridGradL4Norm_apply,
    Real.mul_rpow (Real.rpow_nonneg hh.le _) (sq_nonneg _), ← Real.rpow_mul hh.le,
    show (-3 : ℝ) * (1 / 4 : ℝ) = -3 / 4 by norm_num,
    ← Real.rpow_natCast (gridGradNormSq N h f) 2,
    ← Real.rpow_mul (gridGradNormSq_nonneg N hh.le f),
    show ((2 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← gridGradL2Norm_apply] at hrpow
  exact hrpow

/-- 3D discrete `ℓ^4` Sobolev inequality `(Sobolev-1)` (`lem: Sobolev-1`):
`‖f‖_4 ≤ 48 ‖f‖_2^{1/4} (‖f‖_2 + ‖∇_h f‖_2)^{3/4}` for `h = 1 / N`. -/
theorem gridL4Norm_le_sobolev (N : ℕ) (hN : 0 < N) (f : GridVec N) :
    let h : ℝ := 1 / (N : ℝ)
    gridL4Norm N h f ≤
      48 * gridL2Norm N h f ^ (1 / 4 : ℝ) *
        (gridL2Norm N h f + gridGradL2Norm N h f) ^ (3 / 4 : ℝ) := by
  intro h
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_pos : 0 < h := div_pos zero_lt_one hN_pos
  have hh_nn : 0 ≤ h := hh_pos.le
  have hpt : ∀ p, vecNorm (f p) ≤
      |vecComp f 0 p| + |vecComp f 1 p| + |vecComp f 2 p| := fun p ↦ by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |vecComp f 0 p| + |vecComp f 1 p| + |vecComp f 2 p|),
      vecNorm_apply, vecSqNorm_eq_sum]
    refine Real.sqrt_le_sqrt ?_
    rw [vecComp_apply, vecComp_apply, vecComp_apply]
    nlinarith [sq_abs (f p 0), sq_abs (f p 1), sq_abs (f p 2),
      abs_nonneg (f p 0), abs_nonneg (f p 1), abs_nonneg (f p 2)]
  have hpow4 : (∑ p : Fin N × Fin N × Fin N, vecSqNorm (f p) ^ 2) ≤
      ∑ p : Fin N × Fin N × Fin N,
        ((|vecComp f 0 p| + |vecComp f 1 p|) + |vecComp f 2 p|) ^ 4 := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [← vecNorm_sq, ← pow_mul]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (by simpa [add_assoc] using hpt p) 4
  have hmink1 := sum_rpow4_add_le Finset.univ
    (fun p _ ↦ add_nonneg (abs_nonneg (vecComp f 0 p)) (abs_nonneg (vecComp f 1 p)))
    (fun p _ ↦ abs_nonneg (vecComp f 2 p))
  have hmink0 := sum_rpow4_add_le Finset.univ
    (fun p _ ↦ abs_nonneg (vecComp f 0 p)) (fun p _ ↦ abs_nonneg (vecComp f 1 p))
  have hrpow := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpow4
    (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hsum4_bd : (∑ p, vecSqNorm (f p) ^ 2) ^ (1 / 4 : ℝ) ≤
      (∑ p, vecComp f 0 p ^ 4) ^ (1 / 4 : ℝ) + (∑ p, vecComp f 1 p ^ 4) ^ (1 / 4 : ℝ) +
        (∑ p, vecComp f 2 p ^ 4) ^ (1 / 4 : ℝ) := by
    have habs4 : ∀ a : Fin 3, (∑ p, |vecComp f a p| ^ 4) = ∑ p, vecComp f a p ^ 4 := fun a ↦
      Finset.sum_congr rfl fun p _ ↦ by
        rw [show |vecComp f a p| ^ 4 = (|vecComp f a p| ^ 2) ^ 2 by ring, sq_abs]; ring
    rw [habs4 0, habs4 1] at hmink0
    rw [habs4 2] at hmink1
    linarith
  have hh3 : 0 ≤ h ^ 3 := pow_nonneg hh_nn 3
  have hh3r : 0 ≤ (h ^ 3) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hh3 _
  have hl4_split : gridL4Norm N h f ≤
      NumericalAnalysis.boxCellL4Norm3D N h (vecComp f 0) +
        NumericalAnalysis.boxCellL4Norm3D N h (vecComp f 1) +
        NumericalAnalysis.boxCellL4Norm3D N h (vecComp f 2) := by
    have hcomp_eq : ∀ a : Fin 3,
        (h ^ 3) ^ (1 / 4 : ℝ) * (∑ p, vecComp f a p ^ 4) ^ (1 / 4 : ℝ) =
          NumericalAnalysis.boxCellL4Norm3D N h (vecComp f a) := fun a ↦ by
      rw [← Real.mul_rpow hh3 (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ← NumericalAnalysis.boxCellL4Pow3D_apply, ← NumericalAnalysis.boxCellL4Norm3D_apply]
    have hm := mul_le_mul_of_nonneg_left hsum4_bd hh3r
    rw [← Real.mul_rpow hh3 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← gridL4Pow_apply,
      ← gridL4Norm_apply, mul_add, mul_add, hcomp_eq 0, hcomp_eq 1, hcomp_eq 2] at hm
    exact hm
  have hcomp : ∀ a : Fin 3, NumericalAnalysis.boxCellL4Norm3D N h (vecComp f a) ≤
      16 * gridL2Norm N h f ^ (1 / 4 : ℝ) *
        (gridL2Norm N h f + gridGradL2Norm N h f) ^ (3 / 4 : ℝ) := fun a ↦ by
    have hsob := NumericalAnalysis.boxCellL4Norm3D_le_sobolev N hN zero_lt_one (vecComp f a)
    dsimp only at hsob
    rw [one_pow, one_div_one, one_mul] at hsob
    have h1 := Real.rpow_le_rpow (NumericalAnalysis.boxCellL2Norm3D_nonneg N h _)
      (boxCellL2Norm3D_vecComp_le_gridL2Norm N hh_nn f a) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    have hsum_le : NumericalAnalysis.boxCellNormSq3D N h (vecComp f a) +
        NumericalAnalysis.boxGradNormSq3D N h (vecComp f a) ≤
        (gridL2Norm N h f + gridGradL2Norm N h f) ^ 2 := by
      have hsq1 : NumericalAnalysis.boxCellNormSq3D N h (vecComp f a) ≤ gridNormSq N h f := by
        rw [gridNormSq_eq_sum_boxCellNormSq3D]
        exact Finset.single_le_sum (fun b _ ↦ NumericalAnalysis.boxCellNormSq3D_nonneg N hh_nn _)
          (Finset.mem_univ a)
      have hsq2 : NumericalAnalysis.boxGradNormSq3D N h (vecComp f a) ≤ gridGradNormSq N h f := by
        rw [gridGradNormSq_apply]
        exact Finset.single_le_sum (fun b _ ↦ NumericalAnalysis.boxGradNormSq3D_nonneg N hh_nn _)
          (Finset.mem_univ a)
      rw [add_sq, gridL2Norm_sq N hh_nn, gridGradL2Norm_sq N hh_nn]
      have hcross : 0 ≤ 2 * gridL2Norm N h f * gridGradL2Norm N h f :=
        mul_nonneg (mul_nonneg (by norm_num) (gridL2Norm_nonneg N h f))
          (gridGradL2Norm_nonneg N h f)
      linarith
    have h2 := Real.rpow_le_rpow (add_nonneg (NumericalAnalysis.boxCellNormSq3D_nonneg N hh_nn _)
      (NumericalAnalysis.boxGradNormSq3D_nonneg N hh_nn _)) hsum_le (by norm_num : (0 : ℝ) ≤ 3 / 8)
    rw [← Real.rpow_natCast (gridL2Norm N h f + gridGradL2Norm N h f) 2,
      ← Real.rpow_mul (add_nonneg (gridL2Norm_nonneg N h f) (gridGradL2Norm_nonneg N h f)),
      show ((2 : ℕ) : ℝ) * (3 / 8 : ℝ) = 3 / 4 by norm_num] at h2
    have hmul12 :
        16 * NumericalAnalysis.boxCellL2Norm3D N h (vecComp f a) ^ (1 / 4 : ℝ) *
            (NumericalAnalysis.boxCellNormSq3D N h (vecComp f a) +
              NumericalAnalysis.boxGradNormSq3D N h (vecComp f a)) ^ (3 / 8 : ℝ) ≤
          16 * gridL2Norm N h f ^ (1 / 4 : ℝ) *
            (gridL2Norm N h f + gridGradL2Norm N h f) ^ (3 / 4 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (Real.rpow_nonneg (add_nonneg (NumericalAnalysis.boxCellNormSq3D_nonneg N hh_nn _)
          (NumericalAnalysis.boxGradNormSq3D_nonneg N hh_nn _)) _)
        (mul_nonneg (by norm_num) (Real.rpow_nonneg (gridL2Norm_nonneg N h f) _))
    exact hsob.trans hmul12
  linarith [hcomp 0, hcomp 1, hcomp 2]

/-- Weighted Young form of the discrete `ℓ^4` Sobolev inequality for `‖f‖_4^2`. -/
theorem gridL4Norm_sq_le_young (N : ℕ) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (f : GridVec N) :
    let h : ℝ := 1 / (N : ℝ)
    gridL4Norm N h f ^ 2 ≤
      (2 * (48 : ℝ) ^ 2 + (48 : ℝ) ^ 8 / ε ^ 3) * gridNormSq N h f + ε * gridGradNormSq N h f := by
  intro h
  have hh_nn : 0 ≤ h := div_nonneg zero_le_one (Nat.cast_nonneg N)
  have hsob := gridL4Norm_le_sobolev N hN f
  dsimp only at hsob
  set A := gridL2Norm N h f
  set B := gridGradL2Norm N h f
  have hA_nn : 0 ≤ A := gridL2Norm_nonneg N h f
  have hB_nn : 0 ≤ B := gridGradL2Norm_nonneg N h f
  set x := Real.sqrt A
  set y := Real.sqrt B
  have hx_nn : 0 ≤ x := Real.sqrt_nonneg A
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg B
  have hx2 : x ^ 2 = A := Real.sq_sqrt hA_nn
  have hy2 : y ^ 2 = B := Real.sq_sqrt hB_nn
  have hsq_sob : gridL4Norm N h f ^ 2 ≤
      (48 : ℝ) ^ 2 * x * (A + B) ^ (3 / 2 : ℝ) := by
    have hpow := pow_le_pow_left₀ (gridL4Norm_nonneg N hh_nn f) hsob 2
    have hA12 : (A ^ (1 / 4 : ℝ)) ^ 2 = x := by
      rw [← Real.rpow_natCast (A ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hA_nn,
        show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hAB32 : ((A + B) ^ (3 / 4 : ℝ)) ^ 2 = (A + B) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast ((A + B) ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul (add_nonneg hA_nn hB_nn),
        show (3 / 4 : ℝ) * (2 : ℕ) = 3 / 2 by norm_num]
    rw [mul_pow, mul_pow, hA12, hAB32] at hpow
    exact hpow
  have hAB_le : (A + B) ^ (3 / 2 : ℝ) ≤ Real.sqrt 2 * (x ^ 3 + y ^ 3) := by
    have hpoly : (x ^ 2 + y ^ 2) ^ 3 ≤ 2 * (x ^ 3 + y ^ 3) ^ 2 := by
      have hfac : 2 * (x ^ 3 + y ^ 3) ^ 2 - (x ^ 2 + y ^ 2) ^ 3 =
          (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) := by ring
      have hnn : 0 ≤ (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) := by
        positivity
      linarith
    rw [hx2, hy2] at hpoly
    have hsqrt := Real.sqrt_le_sqrt hpoly
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
      Real.sqrt_eq_rpow, ← Real.rpow_natCast (A + B) 3, ← Real.rpow_mul (add_nonneg hA_nn hB_nn),
      show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = 3 / 2 by norm_num] at hsqrt
    exact hsqrt
  have hstep1 : gridL4Norm N h f ^ 2 ≤
      Real.sqrt 2 * (48 : ℝ) ^ 2 * x ^ 4 + Real.sqrt 2 * (48 : ℝ) ^ 2 * x * y ^ 3 := by
    calc gridL4Norm N h f ^ 2
        ≤ (48 : ℝ) ^ 2 * x * (A + B) ^ (3 / 2 : ℝ) := hsq_sob
      _ ≤ (48 : ℝ) ^ 2 * x * (Real.sqrt 2 * (x ^ 3 + y ^ 3)) :=
          mul_le_mul_of_nonneg_left hAB_le (by positivity)
      _ = Real.sqrt 2 * (48 : ℝ) ^ 2 * x ^ 4 + Real.sqrt 2 * (48 : ℝ) ^ 2 * x * y ^ 3 := by
          ring
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hterm1 : Real.sqrt 2 * (48 : ℝ) ^ 2 * x ^ 4 ≤ 2 * (48 : ℝ) ^ 2 * gridNormSq N h f := by
    have hx4 : x ^ 4 = gridNormSq N h f := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, gridL2Norm_sq N hh_nn]
    rw [hx4]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt2_le (by norm_num))
      (gridNormSq_nonneg N hh_nn f)
  set t := (ε / 3) ^ (1 / 4 : ℝ)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  have ht4 : t ^ 4 = ε / 3 := by
    rw [← Real.rpow_natCast t 4, ← Real.rpow_mul (by positivity)]; norm_num
  set s := Real.sqrt 2 * (48 : ℝ) ^ 2 / (4 * t ^ 3)
  have hamgm : 4 * (s * x) * (t * y) ^ 3 ≤ (s * x) ^ 4 + 3 * (t * y) ^ 4 := by
    have hfac : (s * x) ^ 4 + 3 * (t * y) ^ 4 - 4 * (s * x) * (t * y) ^ 3 =
        (s * x - t * y) ^ 2 * ((s * x) ^ 2 + 2 * (s * x) * (t * y) + 3 * (t * y) ^ 2) := by ring
    have hnn : 0 ≤ (s * x - t * y) ^ 2 *
        ((s * x) ^ 2 + 2 * (s * x) * (t * y) + 3 * (t * y) ^ 2) := by
      have hs_nn : 0 ≤ s := by positivity
      positivity
    linarith
  have hs4 : s ^ 4 = (27 / 64 : ℝ) * (48 : ℝ) ^ 8 / ε ^ 3 := by
    have h1 : (Real.sqrt 2) ^ 4 = 4 := by
      rw [show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
      norm_num
    have h2 : (t ^ 3) ^ 4 = (ε / 3) ^ 3 := by
      rw [← pow_mul, mul_comm 3 4, pow_mul, ht4]
    dsimp [s]
    rw [div_pow, mul_pow, h1, mul_pow, h2]
    field_simp [hε.ne']
    norm_num
  have hterm2 : Real.sqrt 2 * (48 : ℝ) ^ 2 * x * y ^ 3 ≤
      ((48 : ℝ) ^ 8 / ε ^ 3) * gridNormSq N h f + ε * gridGradNormSq N h f := by
    have hprod : Real.sqrt 2 * (48 : ℝ) ^ 2 * x * y ^ 3 = 4 * (s * x) * (t * y) ^ 3 := by
      dsimp [s]; field_simp [ht_pos.ne']
    have hx4 : x ^ 4 = gridNormSq N h f := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, gridL2Norm_sq N hh_nn]
    have hy4 : y ^ 4 = gridGradNormSq N h f := by
      rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hy2, gridGradL2Norm_sq N hh_nn]
    have hsx4 : (s * x) ^ 4 ≤ ((48 : ℝ) ^ 8 / ε ^ 3) * gridNormSq N h f := by
      rw [mul_pow, hs4, hx4]
      exact mul_le_mul_of_nonneg_right
        (by rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) (by norm_num))
        (gridNormSq_nonneg N hh_nn f)
    have hty4 : 3 * (t * y) ^ 4 = ε * gridGradNormSq N h f := by
      rw [mul_pow, ht4, hy4]; ring
    linarith
  linarith

end InverseAndSobolev

/-! ### 5. Cross-Product Gradient Estimate (`lem27`) -/

section CrossProductGradient

/-- Skew-symmetry of cross product under `gridInner` `(lem27_1)`:
`⟨f × Δ_h g, F⟩ = ⟨F × f, Δ_h g⟩`. -/
theorem gridInner_cross_vecLaplacian (N : ℕ) (h : ℝ) (f g F : GridVec N) :
    gridInner N h (fun p ↦ f p ⨯₃ vecLaplacian N h g p) F =
      gridInner N h (fun p ↦ F p ⨯₃ f p) (vecLaplacian N h g) := by
  simp only [gridInner_apply]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ dot_cross_left (f p) (vecLaplacian N h g p) (F p)

private lemma cross_fwd_product_rule (u₀ u₁ v₀ v₁ : Fin 3 → ℝ) (h : ℝ) :
    (1 / h) • (u₁ ⨯₃ v₁ - u₀ ⨯₃ v₀) =
      ((1 / 2 : ℝ) • (u₀ + u₁)) ⨯₃ ((1 / h) • (v₁ - v₀)) +
        ((1 / h) • (u₁ - u₀)) ⨯₃ ((1 / 2 : ℝ) • (v₀ + v₁)) := by
  ext a
  fin_cases a <;> simp [crossProduct, smul_eq_mul] <;> ring

/-- Discrete forward `x`-difference product rule `(expansion-2)` for cross products. -/
theorem vecFwdDiffX_cross (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffX N h (fun p ↦ f p ⨯₃ g p) =
      fun p ↦ vecFwdAvgX N f p ⨯₃ vecFwdDiffX N h g p +
        vecFwdDiffX N h f p ⨯₃ vecFwdAvgX N g p := by
  ext p a
  by_cases hi : p.1.1 + 1 < N
  · have hf : vecFwdDiffX N h f p =
        (1 / h) • (f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) - f p) := by
      ext b
      rw [vecFwdDiffX_apply, dite_eq_left hi, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hg : vecFwdDiffX N h g p =
        (1 / h) • (g (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) - g p) := by
      ext b
      rw [vecFwdDiffX_apply, dite_eq_left hi, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have haf : vecFwdAvgX N f p =
        (1 / 2 : ℝ) • (f p + f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) := by
      ext b
      rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_left hi, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hag : vecFwdAvgX N g p =
        (1 / 2 : ℝ) • (g p + g (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) := by
      ext b
      rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_left hi, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hfg : vecFwdDiffX N h (fun q ↦ f q ⨯₃ g q) p =
        (1 / h) • (f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) ⨯₃ g (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2) -
          f p ⨯₃ g p) := by
      ext b
      rw [vecFwdDiffX_apply, dite_eq_left hi, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hcongr := congrFun (cross_fwd_product_rule
      (f p) (f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2))
      (g p) (g (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) h) a
    rw [← hfg, ← hf, ← hg, ← haf, ← hag] at hcongr
    exact hcongr
  · have hzero : ∀ u : GridVec N, vecFwdDiffX N h u p = 0 := fun u ↦ by
      ext b; rw [vecFwdDiffX_apply, dite_eq_right hi, Pi.zero_apply]
    rw [hzero (fun q ↦ f q ⨯₃ g q), hzero f, hzero g]
    fin_cases a <;> simp [crossProduct]

/-- Discrete forward `y`-difference product rule for cross products. -/
theorem vecFwdDiffY_cross (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffY N h (fun p ↦ f p ⨯₃ g p) =
      fun p ↦ vecFwdAvgY N f p ⨯₃ vecFwdDiffY N h g p +
        vecFwdDiffY N h f p ⨯₃ vecFwdAvgY N g p := by
  ext p a
  by_cases hj : p.2.1.1 + 1 < N
  · have hf : vecFwdDiffY N h f p =
        (1 / h) • (f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) - f p) := by
      ext b
      rw [vecFwdDiffY_apply, dite_eq_left hj, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hg : vecFwdDiffY N h g p =
        (1 / h) • (g (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) - g p) := by
      ext b
      rw [vecFwdDiffY_apply, dite_eq_left hj, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have haf : vecFwdAvgY N f p =
        (1 / 2 : ℝ) • (f p + f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) := by
      ext b
      rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_left hj, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hag : vecFwdAvgY N g p =
        (1 / 2 : ℝ) • (g p + g (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) := by
      ext b
      rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_left hj, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hfg : vecFwdDiffY N h (fun q ↦ f q ⨯₃ g q) p =
        (1 / h) • (f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) ⨯₃ g (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2) -
          f p ⨯₃ g p) := by
      ext b
      rw [vecFwdDiffY_apply, dite_eq_left hj, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hcongr := congrFun (cross_fwd_product_rule
      (f p) (f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2))
      (g p) (g (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) h) a
    rw [← hfg, ← hf, ← hg, ← haf, ← hag] at hcongr
    exact hcongr
  · have hzero : ∀ u : GridVec N, vecFwdDiffY N h u p = 0 := fun u ↦ by
      ext b; rw [vecFwdDiffY_apply, dite_eq_right hj, Pi.zero_apply]
    rw [hzero (fun q ↦ f q ⨯₃ g q), hzero f, hzero g]
    fin_cases a <;> simp [crossProduct]

/-- Discrete forward `z`-difference product rule for cross products. -/
theorem vecFwdDiffZ_cross (N : ℕ) (h : ℝ) (f g : GridVec N) :
    vecFwdDiffZ N h (fun p ↦ f p ⨯₃ g p) =
      fun p ↦ vecFwdAvgZ N f p ⨯₃ vecFwdDiffZ N h g p +
        vecFwdDiffZ N h f p ⨯₃ vecFwdAvgZ N g p := by
  ext p a
  by_cases hk : p.2.2.1 + 1 < N
  · have hf : vecFwdDiffZ N h f p =
        (1 / h) • (f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) - f p) := by
      ext b
      rw [vecFwdDiffZ_apply, dite_eq_left hk, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hg : vecFwdDiffZ N h g p =
        (1 / h) • (g (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) - g p) := by
      ext b
      rw [vecFwdDiffZ_apply, dite_eq_left hk, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have haf : vecFwdAvgZ N f p =
        (1 / 2 : ℝ) • (f p + f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) := by
      ext b
      rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_left hk, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hag : vecFwdAvgZ N g p =
        (1 / 2 : ℝ) • (g p + g (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) := by
      ext b
      rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_left hk, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    have hfg : vecFwdDiffZ N h (fun q ↦ f q ⨯₃ g q) p =
        (1 / h) • (f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) ⨯₃ g (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩) -
          f p ⨯₃ g p) := by
      ext b
      rw [vecFwdDiffZ_apply, dite_eq_left hk, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      ring
    have hcongr := congrFun (cross_fwd_product_rule
      (f p) (f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩))
      (g p) (g (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) h) a
    rw [← hfg, ← hf, ← hg, ← haf, ← hag] at hcongr
    exact hcongr
  · have hzero : ∀ u : GridVec N, vecFwdDiffZ N h u p = 0 := fun u ↦ by
      ext b; rw [vecFwdDiffZ_apply, dite_eq_right hk, Pi.zero_apply]
    rw [hzero (fun q ↦ f q ⨯₃ g q), hzero f, hzero g]
    fin_cases a <;> simp [crossProduct]

private lemma vecNorm_avg_le_max {u v : Fin 3 → ℝ} {B : ℝ} (hu : vecNorm u ≤ B)
    (hv : vecNorm v ≤ B) : vecNorm ((1 / 2 : ℝ) • (u + v)) ≤ B := by
  rw [vecNorm_smul, abs_of_pos (by norm_num)]
  calc (1 / 2 : ℝ) * vecNorm (u + v)
      ≤ (1 / 2 : ℝ) * (vecNorm u + vecNorm v) :=
        mul_le_mul_of_nonneg_left (vecNorm_add_le u v) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (B + B) := mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num)
    _ = B := by ring

/-- `ℓ^∞` stability of forward `x`-averaging: `‖A_x f‖_∞ ≤ ‖f‖_∞`. -/
theorem gridLinfNorm_vecFwdAvgX_le (N : ℕ) (f : GridVec N) :
    gridLinfNorm (vecFwdAvgX N f) ≤ gridLinfNorm f := by
  rw [gridLinfNorm_le_iff (gridLinfNorm_nonneg f)]
  intro p
  by_cases hi : p.1.1 + 1 < N
  · have heq : vecFwdAvgX N f p = (1 / 2 : ℝ) • (f p + f (⟨p.1.1 + 1, hi⟩, p.2.1, p.2.2)) := by
      ext b
      rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_left hi, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    rw [heq]
    exact vecNorm_avg_le_max (vecNorm_le_gridLinfNorm f p) (vecNorm_le_gridLinfNorm f _)
  · have heq : vecFwdAvgX N f p = f p := by
      ext b; rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_right hi, vecComp_apply]
    rw [heq]; exact vecNorm_le_gridLinfNorm f p

/-- `ℓ^∞` stability of forward `y`-averaging: `‖A_y f‖_∞ ≤ ‖f‖_∞`. -/
theorem gridLinfNorm_vecFwdAvgY_le (N : ℕ) (f : GridVec N) :
    gridLinfNorm (vecFwdAvgY N f) ≤ gridLinfNorm f := by
  rw [gridLinfNorm_le_iff (gridLinfNorm_nonneg f)]
  intro p
  by_cases hj : p.2.1.1 + 1 < N
  · have heq : vecFwdAvgY N f p = (1 / 2 : ℝ) • (f p + f (p.1, ⟨p.2.1.1 + 1, hj⟩, p.2.2)) := by
      ext b
      rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_left hj, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    rw [heq]
    exact vecNorm_avg_le_max (vecNorm_le_gridLinfNorm f p) (vecNorm_le_gridLinfNorm f _)
  · have heq : vecFwdAvgY N f p = f p := by
      ext b; rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_right hj, vecComp_apply]
    rw [heq]; exact vecNorm_le_gridLinfNorm f p

/-- `ℓ^∞` stability of forward `z`-averaging: `‖A_z f‖_∞ ≤ ‖f‖_∞`. -/
theorem gridLinfNorm_vecFwdAvgZ_le (N : ℕ) (f : GridVec N) :
    gridLinfNorm (vecFwdAvgZ N f) ≤ gridLinfNorm f := by
  rw [gridLinfNorm_le_iff (gridLinfNorm_nonneg f)]
  intro p
  by_cases hk : p.2.2.1 + 1 < N
  · have heq : vecFwdAvgZ N f p = (1 / 2 : ℝ) • (f p + f (p.1, p.2.1, ⟨p.2.2.1 + 1, hk⟩)) := by
      ext b
      rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_left hk, vecComp_apply, vecComp_apply,
        Pi.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
    rw [heq]
    exact vecNorm_avg_le_max (vecNorm_le_gridLinfNorm f p) (vecNorm_le_gridLinfNorm f _)
  · have heq : vecFwdAvgZ N f p = f p := by
      ext b; rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_right hk, vecComp_apply]
    rw [heq]; exact vecNorm_le_gridLinfNorm f p

private lemma avg_fourth_le_half_sum (a b : ℝ) :
    ((a + b) / 2) ^ 4 ≤ (a ^ 4 + b ^ 4) / 2 := by
  have hfac : 8 * (a ^ 4 + b ^ 4) - (a + b) ^ 4 =
      (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by ring
  have hnn : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by positivity
  linarith

private lemma vecSqNorm_avg_sq_le (u v : Fin 3 → ℝ) :
    vecSqNorm ((1 / 2 : ℝ) • (u + v)) ^ 2 ≤ (vecSqNorm u ^ 2 + vecSqNorm v ^ 2) / 2 := by
  rw [← vecNorm_sq, ← vecNorm_sq, ← vecNorm_sq, ← pow_mul, ← pow_mul, ← pow_mul,
    vecNorm_smul, abs_of_pos (by norm_num)]
  have hle : (1 / 2 : ℝ) * vecNorm (u + v) ≤ (vecNorm u + vecNorm v) / 2 := by
    have htri := vecNorm_add_le u v
    linarith
  have hpow : ((1 / 2 : ℝ) * vecNorm (u + v)) ^ 4 ≤ ((vecNorm u + vecNorm v) / 2) ^ 4 :=
    pow_le_pow_left₀ (mul_nonneg (by norm_num) (vecNorm_nonneg _)) hle 4
  exact hpow.trans (avg_fourth_le_half_sum (vecNorm u) (vecNorm v))

private lemma sum_fin_fwd_avg_active_le {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin N, if hi : i.1 + 1 < N then (g i + g ⟨i.1 + 1, hi⟩) / 2 else 0) ≤
      ∑ i : Fin N, g i := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hlast : (if hi : (Fin.last n).1 + 1 < n + 1 then
        (g (Fin.last n) + g ⟨(Fin.last n).1 + 1, hi⟩) / 2 else 0) = 0 := by
      simp
    rw [hlast, add_zero]
    have hsplit : (∑ i : Fin n, if hi : (i.castSucc : Fin (n + 1)).1 + 1 < n + 1 then
        (g i.castSucc + g ⟨(i.castSucc : Fin (n + 1)).1 + 1, hi⟩) / 2 else 0) =
        (1 / 2 : ℝ) * (∑ i : Fin n, g i.castSucc) +
          (1 / 2 : ℝ) * (∑ i : Fin n, g i.succ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left (by simp [i.isLt])]
      have hsucc : (⟨(i.castSucc : Fin (n + 1)).1 + 1, by simp [i.isLt]⟩ : Fin (n + 1)) =
          i.succ := Fin.ext rfl
      rw [hsucc]; ring
    rw [hsplit]
    have h1 : ∑ i : Fin n, g i.castSucc ≤ ∑ i : Fin n, g i.castSucc + g (Fin.last n) :=
      le_add_of_nonneg_right (hg _)
    have h2 : ∑ i : Fin n, g i.succ ≤ ∑ i : Fin n, g i.castSucc + g (Fin.last n) := by
      rw [← Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (hg 0)
    linarith

private lemma sum_fin_fwd_avg_full_le {N : ℕ} {g : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) :
    (∑ i : Fin N, if hi : i.1 + 1 < N then (g i + g ⟨i.1 + 1, hi⟩) / 2 else g i) ≤
      (3 / 2 : ℝ) * ∑ i : Fin N, g i := by
  cases N with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc]
    have hlast : (if hi : (Fin.last n).1 + 1 < n + 1 then
        (g (Fin.last n) + g ⟨(Fin.last n).1 + 1, hi⟩) / 2 else g (Fin.last n)) =
        g (Fin.last n) := by simp
    rw [hlast]
    have hsplit : (∑ i : Fin n, if hi : (i.castSucc : Fin (n + 1)).1 + 1 < n + 1 then
        (g i.castSucc + g ⟨(i.castSucc : Fin (n + 1)).1 + 1, hi⟩) / 2 else g i.castSucc) =
        (1 / 2 : ℝ) * (∑ i : Fin n, g i.castSucc) +
          (1 / 2 : ℝ) * (∑ i : Fin n, g i.succ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dite_eq_left (by simp [i.isLt])]
      have hsucc : (⟨(i.castSucc : Fin (n + 1)).1 + 1, by simp [i.isLt]⟩ : Fin (n + 1)) =
          i.succ := Fin.ext rfl
      rw [hsucc]; ring
    rw [hsplit, Fin.sum_univ_castSucc]
    have hsucc_le : ∑ i : Fin n, g i.succ ≤ ∑ i : Fin n, g i.castSucc + g (Fin.last n) := by
      rw [← Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      exact le_add_of_nonneg_left (hg 0)
    have hlast_le : g (Fin.last n) ≤ ∑ i : Fin n, g i.castSucc + g (Fin.last n) :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ hg i.castSucc)
    linarith

/-- Active-support `ℓ^4` stability of forward `x`-averaging:
`‖A_x f · 1_{i+1<N}‖_4^4 ≤ ‖f‖_4^4`. -/
theorem gridL4Pow_vecFwdAvgX_active_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
        (if p.1.1 + 1 < N then vecSqNorm (vecFwdAvgX N f p) ^ 2 else 0) ≤
      gridL4Pow N h f := by
  rw [gridL4Pow_apply]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
    (Finset.sum_comm : ∑ i : Fin N, ∑ q : Fin N × Fin N, vecSqNorm (f (i, q)) ^ 2 = _)]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  calc ∑ i : Fin N, (if i.1 + 1 < N then vecSqNorm (vecFwdAvgX N f (i, q)) ^ 2 else 0)
      ≤ ∑ i : Fin N, (if hi : i.1 + 1 < N then
          (vecSqNorm (f (i, q)) ^ 2 + vecSqNorm (f (⟨i.1 + 1, hi⟩, q)) ^ 2) / 2 else 0) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hi : i.1 + 1 < N
        · rw [ite_eq_left hi, dite_eq_left hi]
          have heq : vecFwdAvgX N f (i, q) =
              (1 / 2 : ℝ) • (f (i, q) + f (⟨i.1 + 1, hi⟩, q)) := by
            ext b
            rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_left hi, vecComp_apply,
              vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
            ring
          rw [heq]; exact vecSqNorm_avg_sq_le _ _
        · rw [ite_eq_right hi, dite_eq_right hi]
    _ ≤ ∑ i : Fin N, vecSqNorm (f (i, q)) ^ 2 :=
        sum_fin_fwd_avg_active_le fun i ↦ sq_nonneg _

/-- Active-support `ℓ^4` stability of forward `y`-averaging:
`‖A_y f · 1_{j+1<N}‖_4^4 ≤ ‖f‖_4^4`. -/
theorem gridL4Pow_vecFwdAvgY_active_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
        (if p.2.1.1 + 1 < N then vecSqNorm (vecFwdAvgY N f p) ^ 2 else 0) ≤
      gridL4Pow N h f := by
  rw [gridL4Pow_apply]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.sum_comm,
    (Finset.sum_comm : ∑ j : Fin N, ∑ k : Fin N, vecSqNorm (f (i, j, k)) ^ 2 = _)]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc ∑ j : Fin N, (if j.1 + 1 < N then vecSqNorm (vecFwdAvgY N f (i, j, k)) ^ 2 else 0)
      ≤ ∑ j : Fin N, (if hj : j.1 + 1 < N then
          (vecSqNorm (f (i, j, k)) ^ 2 + vecSqNorm (f (i, ⟨j.1 + 1, hj⟩, k)) ^ 2) / 2 else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hj : j.1 + 1 < N
        · rw [ite_eq_left hj, dite_eq_left hj]
          have heq : vecFwdAvgY N f (i, j, k) =
              (1 / 2 : ℝ) • (f (i, j, k) + f (i, ⟨j.1 + 1, hj⟩, k)) := by
            ext b
            rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_left hj, vecComp_apply,
              vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
            ring
          rw [heq]; exact vecSqNorm_avg_sq_le _ _
        · rw [ite_eq_right hj, dite_eq_right hj]
    _ ≤ ∑ j : Fin N, vecSqNorm (f (i, j, k)) ^ 2 :=
        sum_fin_fwd_avg_active_le fun j ↦ sq_nonneg _

/-- Active-support `ℓ^4` stability of forward `z`-averaging:
`‖A_z f · 1_{k+1<N}‖_4^4 ≤ ‖f‖_4^4`. -/
theorem gridL4Pow_vecFwdAvgZ_active_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    h ^ 3 * ∑ p : Fin N × Fin N × Fin N,
        (if p.2.2.1 + 1 < N then vecSqNorm (vecFwdAvgZ N f p) ^ 2 else 0) ≤
      gridL4Pow N h f := by
  rw [gridL4Pow_apply]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  calc ∑ k : Fin N, (if k.1 + 1 < N then vecSqNorm (vecFwdAvgZ N f (i, j, k)) ^ 2 else 0)
      ≤ ∑ k : Fin N, (if hk : k.1 + 1 < N then
          (vecSqNorm (f (i, j, k)) ^ 2 + vecSqNorm (f (i, j, ⟨k.1 + 1, hk⟩)) ^ 2) / 2 else 0) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : k.1 + 1 < N
        · rw [ite_eq_left hk, dite_eq_left hk]
          have heq : vecFwdAvgZ N f (i, j, k) =
              (1 / 2 : ℝ) • (f (i, j, k) + f (i, j, ⟨k.1 + 1, hk⟩)) := by
            ext b
            rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_left hk, vecComp_apply,
              vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
            ring
          rw [heq]; exact vecSqNorm_avg_sq_le _ _
        · rw [ite_eq_right hk, dite_eq_right hk]
    _ ≤ ∑ k : Fin N, vecSqNorm (f (i, j, k)) ^ 2 :=
        sum_fin_fwd_avg_active_le fun k ↦ sq_nonneg _

/-- `ℓ^4` stability of forward `x`-averaging: `‖A_x f‖_4 ≤ (3/2)^{1/4} ‖f‖_4`. -/
theorem gridL4Norm_vecFwdAvgX_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridL4Norm N h (vecFwdAvgX N f) ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * gridL4Norm N h f := by
  have hpow : gridL4Pow N h (vecFwdAvgX N f) ≤ (3 / 2 : ℝ) * gridL4Pow N h f := by
    rw [gridL4Pow_apply, gridL4Pow_apply, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
      (Finset.sum_comm : ∑ i : Fin N, ∑ q : Fin N × Fin N, vecSqNorm (f (i, q)) ^ 2 = _),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    calc ∑ i : Fin N, vecSqNorm (vecFwdAvgX N f (i, q)) ^ 2
        ≤ ∑ i : Fin N, (if hi : i.1 + 1 < N then
            (vecSqNorm (f (i, q)) ^ 2 + vecSqNorm (f (⟨i.1 + 1, hi⟩, q)) ^ 2) / 2
            else vecSqNorm (f (i, q)) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hi : i.1 + 1 < N
          · rw [dite_eq_left hi]
            have heq : vecFwdAvgX N f (i, q) =
                (1 / 2 : ℝ) • (f (i, q) + f (⟨i.1 + 1, hi⟩, q)) := by
              ext b
              rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_left hi, vecComp_apply,
                vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
              ring
            rw [heq]; exact vecSqNorm_avg_sq_le _ _
          · rw [dite_eq_right hi]
            have heq : vecFwdAvgX N f (i, q) = f (i, q) := by
              ext b; rw [vecFwdAvgX_apply, scalarFwdAvgX_apply, dite_eq_right hi, vecComp_apply]
            rw [heq]
      _ ≤ (3 / 2 : ℝ) * ∑ i : Fin N, vecSqNorm (f (i, q)) ^ 2 :=
          sum_fin_fwd_avg_full_le fun i ↦ sq_nonneg _
  have hrpow := Real.rpow_le_rpow (gridL4Pow_nonneg N hh _) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridL4Norm_apply, Real.mul_rpow (by norm_num) (gridL4Pow_nonneg N hh f),
    ← gridL4Norm_apply] at hrpow
  exact hrpow

/-- `ℓ^4` stability of forward `y`-averaging: `‖A_y f‖_4 ≤ (3/2)^{1/4} ‖f‖_4`. -/
theorem gridL4Norm_vecFwdAvgY_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridL4Norm N h (vecFwdAvgY N f) ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * gridL4Norm N h f := by
  have hpow : gridL4Pow N h (vecFwdAvgY N f) ≤ (3 / 2 : ℝ) * gridL4Pow N h f := by
    rw [gridL4Pow_apply, gridL4Pow_apply, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_comm,
      (Finset.sum_comm :
        ∑ j : Fin N, ∑ k : Fin N, (3 / 2 : ℝ) * vecSqNorm (f (i, j, k)) ^ 2 = _)]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    calc ∑ j : Fin N, vecSqNorm (vecFwdAvgY N f (i, j, k)) ^ 2
        ≤ ∑ j : Fin N, (if hj : j.1 + 1 < N then
            (vecSqNorm (f (i, j, k)) ^ 2 + vecSqNorm (f (i, ⟨j.1 + 1, hj⟩, k)) ^ 2) / 2
            else vecSqNorm (f (i, j, k)) ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j.1 + 1 < N
          · rw [dite_eq_left hj]
            have heq : vecFwdAvgY N f (i, j, k) =
                (1 / 2 : ℝ) • (f (i, j, k) + f (i, ⟨j.1 + 1, hj⟩, k)) := by
              ext b
              rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_left hj, vecComp_apply,
                vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
              ring
            rw [heq]; exact vecSqNorm_avg_sq_le _ _
          · rw [dite_eq_right hj]
            have heq : vecFwdAvgY N f (i, j, k) = f (i, j, k) := by
              ext b; rw [vecFwdAvgY_apply, scalarFwdAvgY_apply, dite_eq_right hj, vecComp_apply]
            rw [heq]
      _ ≤ (3 / 2 : ℝ) * ∑ j : Fin N, vecSqNorm (f (i, j, k)) ^ 2 :=
          sum_fin_fwd_avg_full_le fun j ↦ sq_nonneg _
  have hrpow := Real.rpow_le_rpow (gridL4Pow_nonneg N hh _) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridL4Norm_apply, Real.mul_rpow (by norm_num) (gridL4Pow_nonneg N hh f),
    ← gridL4Norm_apply] at hrpow
  exact hrpow

/-- `ℓ^4` stability of forward `z`-averaging: `‖A_z f‖_4 ≤ (3/2)^{1/4} ‖f‖_4`. -/
theorem gridL4Norm_vecFwdAvgZ_le (N : ℕ) {h : ℝ} (hh : 0 ≤ h) (f : GridVec N) :
    gridL4Norm N h (vecFwdAvgZ N f) ≤ (3 / 2 : ℝ) ^ (1 / 4 : ℝ) * gridL4Norm N h f := by
  have hpow : gridL4Pow N h (vecFwdAvgZ N f) ≤ (3 / 2 : ℝ) * gridL4Pow N h f := by
    rw [gridL4Pow_apply, gridL4Pow_apply, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh 3)
    simp_rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum]
    calc ∑ k : Fin N, vecSqNorm (vecFwdAvgZ N f (i, j, k)) ^ 2
        ≤ ∑ k : Fin N, (if hk : k.1 + 1 < N then
            (vecSqNorm (f (i, j, k)) ^ 2 + vecSqNorm (f (i, j, ⟨k.1 + 1, hk⟩)) ^ 2) / 2
            else vecSqNorm (f (i, j, k)) ^ 2) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          by_cases hk : k.1 + 1 < N
          · rw [dite_eq_left hk]
            have heq : vecFwdAvgZ N f (i, j, k) =
                (1 / 2 : ℝ) • (f (i, j, k) + f (i, j, ⟨k.1 + 1, hk⟩)) := by
              ext b
              rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_left hk, vecComp_apply,
                vecComp_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
              ring
            rw [heq]; exact vecSqNorm_avg_sq_le _ _
          · rw [dite_eq_right hk]
            have heq : vecFwdAvgZ N f (i, j, k) = f (i, j, k) := by
              ext b; rw [vecFwdAvgZ_apply, scalarFwdAvgZ_apply, dite_eq_right hk, vecComp_apply]
            rw [heq]
      _ ≤ (3 / 2 : ℝ) * ∑ k : Fin N, vecSqNorm (f (i, j, k)) ^ 2 :=
          sum_fin_fwd_avg_full_le fun k ↦ sq_nonneg _
  have hrpow := Real.rpow_le_rpow (gridL4Pow_nonneg N hh _) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
  rw [← gridL4Norm_apply, Real.mul_rpow (by norm_num) (gridL4Pow_nonneg N hh f),
    ← gridL4Norm_apply] at hrpow
  exact hrpow

end CrossProductGradient

end Papers.arxiv_2111_07537
