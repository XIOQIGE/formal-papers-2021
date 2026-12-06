module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Ellipsoid Analysis and Perturbed LP Geometry

Provides the real-analytic and matrix-algebraic backbone for Khachiyan's polynomial-time
finite-precision ellipsoid method (used in `LPPolyTime.lean` to prove `LPFeasibility ∈ P`):
- Löwner monotonicity of matrix inverse (`posDef_inv_le_of_le`) and determinant
  (`posDef_det_le_of_le`) for positive definite matrices.
- Gershgorin / diagonal-dominance quadratic form bounds (`quadForm_symm_bounds`).
- Spectral bounds on the exact central-cut shape (`centralCutShape_spectral`).
- One-step finite-precision rounded ellipsoid invariants (`roundedCut_step_invariants`):
  positive definiteness, spectral sandwich, exact half-ellipsoid containment, and strict
  determinant shrinkage.
- Perturbed LP feasibility equivalence (`exists_rat_mulVec_le_of_perturbed`,
  `exists_ball_subset_perturbed`) and volume contradiction (`ellipsoid_volume_contradiction`).
-/

namespace Papers.lipics_icalp_2021_37

open Finset Matrix MeasureTheory
open scoped BigOperators MatrixOrder

public section

/-! ### Löwner order for positive definite matrices -/

/-- If `0 ≺ X ≼ Y` as quadratic forms, then `Y⁻¹ ≼ X⁻¹`. -/
theorem posDef_inv_le_of_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hle : ∀ v, v ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v))
    (v : Fin n → ℝ) : v ⬝ᵥ (Y⁻¹ *ᵥ v) ≤ v ⬝ᵥ (X⁻¹ *ᵥ v) := by
  let u := Y⁻¹ *ᵥ v
  let w := X⁻¹ *ᵥ v
  have hXinv : X * X⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det X).mp hX.isUnit)
  have hYinv : Y * Y⁻¹ = 1 := mul_nonsing_inv _ ((isUnit_iff_isUnit_det Y).mp hY.isUnit)
  have hXw : X *ᵥ w = v := by simp [w, mulVec_mulVec, hXinv]
  have hYu : Y *ᵥ u = v := by simp [u, mulVec_mulVec, hYinv]
  have hnn : 0 ≤ (w - u) ⬝ᵥ (X *ᵥ (w - u)) := by
    simpa using hX.posSemidef.dotProduct_mulVec_nonneg (w - u)
  have hsym : w ⬝ᵥ (X *ᵥ u) = u ⬝ᵥ (X *ᵥ w) := hX.isHermitian.isSymm.dotProduct_mulVec_comm
  have hexp : (w - u) ⬝ᵥ (X *ᵥ (w - u)) =
      w ⬝ᵥ (X *ᵥ w) - 2 * (u ⬝ᵥ (X *ᵥ w)) + u ⬝ᵥ (X *ᵥ u) := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
  have hwXw : w ⬝ᵥ (X *ᵥ w) = v ⬝ᵥ (X⁻¹ *ᵥ v) := by
    rw [hXw, dotProduct_comm]
  have huXw : u ⬝ᵥ (X *ᵥ w) = u ⬝ᵥ (Y *ᵥ u) := by rw [hXw, hYu]
  have huYu : u ⬝ᵥ (Y *ᵥ u) = v ⬝ᵥ (Y⁻¹ *ᵥ v) := by rw [hYu, dotProduct_comm]
  have hle_u := hle u
  linarith

/-- If `0 ≺ X ≼ Y` as quadratic forms, then `det X ≤ det Y`. -/
theorem posDef_det_le_of_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hY : Y.PosDef) (hle : ∀ v, v ⬝ᵥ (X *ᵥ v) ≤ v ⬝ᵥ (Y *ᵥ v)) :
    X.det ≤ Y.det := by
  set S := CFC.sqrt X
  have hSn : 0 ≤ S := CFC.sqrt_nonneg X
  have hSherm : S.IsHermitian := (nonneg_iff_posSemidef.mp hSn).isHermitian
  have hSS : S * S = X := CFC.sqrt_mul_sqrt_self X hX.posSemidef.nonneg
  have hSdet : S.det = √X.det := by simpa using hX.posSemidef.det_sqrt
  have hSdet_pos : 0 < S.det := by rw [hSdet]; exact Real.sqrt_pos.2 hX.det_pos
  have hSunit : IsUnit S.det := isUnit_iff_ne_zero.2 hSdet_pos.ne'
  have hST : Sᵀ = S := hSherm.isSymm.eq
  have hSinvT : (S⁻¹)ᵀ = S⁻¹ := by rw [transpose_nonsing_inv, hST]
  set M := S⁻¹ * Y * S⁻¹
  have hM_herm : M.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [M, transpose_mul, hSinvT, hY.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hM_ge : ∀ v : Fin n → ℝ, v ⬝ᵥ v ≤ v ⬝ᵥ (M *ᵥ v) := fun v => by
    let u := S⁻¹ *ᵥ v
    have h1 : v ⬝ᵥ (M *ᵥ v) = u ⬝ᵥ (Y *ᵥ u) := by
      simp only [M, u, Matrix.mul_assoc, ← mulVec_mulVec]
      rw [dotProduct_mulVec, ← mulVec_transpose, hSinvT]
    have h2 : u ⬝ᵥ (X *ᵥ u) = v ⬝ᵥ v := by
      have hSXS : S⁻¹ * X * S⁻¹ = 1 := by
        rw [← hSS, ← Matrix.mul_assoc, nonsing_inv_mul _ hSunit, Matrix.one_mul,
          mul_nonsing_inv _ hSunit]
      calc u ⬝ᵥ (X *ᵥ u) = (S⁻¹ *ᵥ v) ⬝ᵥ (X *ᵥ (S⁻¹ *ᵥ v)) := rfl
        _ = (X *ᵥ (S⁻¹ *ᵥ v)) ⬝ᵥ (S⁻¹ *ᵥ v) := dotProduct_comm _ _
        _ = ((X *ᵥ (S⁻¹ *ᵥ v)) ᵥ* S⁻¹) ⬝ᵥ v := dotProduct_mulVec _ _ _
        _ = (S⁻¹ *ᵥ (X *ᵥ (S⁻¹ *ᵥ v))) ⬝ᵥ v := by rw [← mulVec_transpose, hSinvT]
        _ = v ⬝ᵥ ((S⁻¹ * X * S⁻¹) *ᵥ v) := by
          rw [dotProduct_comm, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
        _ = v ⬝ᵥ v := by rw [hSXS, one_mulVec]
    rw [h1, ← h2]
    exact hle u
  have heig_ge1 : ∀ i : Fin n, 1 ≤ hM_herm.eigenvalues i := fun i => by
    let u := hM_herm.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hM_herm.eigenvectorBasis.orthonormal.1 i
    have hdot1 : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [dotProduct, Real.norm_eq_abs, sq_abs, sq] using hsq
    have hmul : M *ᵥ u.ofLp = hM_herm.eigenvalues i • u.ofLp :=
      hM_herm.mulVec_eigenvectorBasis i
    have hge := hM_ge u.ofLp
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot1, mul_one] at hge
    exact hge
  have hMdet_ge1 : 1 ≤ M.det := by
    rw [hM_herm.det_eq_prod_eigenvalues]
    have hprod_ge1 : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, hM_herm.eigenvalues i := fun s =>
      Finset.induction_on s (by simp) fun a s ha ih => by
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (heig_ge1 a) ih
    exact hprod_ge1 Finset.univ
  have hMdet_eq : M.det = Y.det / X.det := by
    simp only [M, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hSdet]
    have hsq : √X.det * √X.det = X.det := Real.mul_self_sqrt hX.det_pos.le
    have hne : √X.det ≠ 0 := (Real.sqrt_pos.2 hX.det_pos).ne'
    calc (√X.det)⁻¹ * Y.det * (√X.det)⁻¹ = Y.det / (√X.det * √X.det) := by field_simp [hne]
      _ = Y.det / X.det := by rw [hsq]
  rw [hMdet_eq, one_le_div hX.det_pos] at hMdet_ge1
  exact hMdet_ge1

/-- Symmetric matrix entrywise Cauchy–Schwarz: if `A.PosDef` and `∀ v, vᵀ A v ≤ C (vᵀ v)`, then
`|A i j| ≤ C` for all `i, j`. -/
theorem abs_entry_le_of_quadForm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {C : ℝ} (hC : 0 ≤ C) (hle : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ C * (v ⬝ᵥ v))
    (i j : Fin n) : |A i j| ≤ C := by
  let ei : Fin n → ℝ := Pi.single i 1
  let ej : Fin n → ℝ := Pi.single j 1
  have hei_dot : ei ⬝ᵥ ei = 1 := by simp [ei, dotProduct, Pi.single_apply]
  have hej_dot : ej ⬝ᵥ ej = 1 := by simp [ej, dotProduct, Pi.single_apply]
  have hAii : ei ⬝ᵥ (A *ᵥ ei) = A i i := by simp [ei, dotProduct, mulVec, Pi.single_apply]
  have hAjj : ej ⬝ᵥ (A *ᵥ ej) = A j j := by simp [ej, dotProduct, mulVec, Pi.single_apply]
  have hAij : ei ⬝ᵥ (A *ᵥ ej) = A i j := by simp [ei, ej, dotProduct, mulVec, Pi.single_apply]
  have hcs := hA.star_dotProduct_mulVec_mul_le ei ej
  simp only [star_trivial, hAii, hAjj, hAij] at hcs
  have h1 : A i i ≤ C := by simpa [hAii, hei_dot] using hle ei
  have h2 : A j j ≤ C := by simpa [hAjj, hej_dot] using hle ej
  have h1nn : 0 ≤ A i i := by rw [← hAii]; simpa using hA.posSemidef.dotProduct_mulVec_nonneg ei
  have h2nn : 0 ≤ A j j := by rw [← hAjj]; simpa using hA.posSemidef.dotProduct_mulVec_nonneg ej
  have hsq : A i j ^ 2 ≤ C ^ 2 := by
    calc A i j ^ 2 = A i j * A i j := sq _
      _ ≤ A i i * A j j := hcs
      _ ≤ C * C := mul_le_mul h1 h2 h2nn hC
      _ = C ^ 2 := (sq _).symm
  exact abs_le_of_sq_le_sq hsq hC

/-- Gershgorin / diagonal-dominance quadratic form sandwich for a symmetric matrix `E`. -/
theorem quadForm_symm_bounds {n : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    {δ cLo cHi : ℝ} (hδ : 0 ≤ δ)
    (hoff : ∀ i j, i ≠ j → |E i j| ≤ δ)
    (hdiag : ∀ i, cLo ≤ E i i ∧ E i i ≤ cHi)
    (v : Fin n → ℝ) :
    (cLo - (n : ℝ) * δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (E *ᵥ v) ∧
      v ⬝ᵥ (E *ᵥ v) ≤ (cHi + (n : ℝ) * δ) * (v ⬝ᵥ v) := by
  have hsplit : v ⬝ᵥ (E *ᵥ v) =
      (∑ i : Fin n, E i i * v i ^ 2) +
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then v i * (E i j * v j) else 0 := by
    simp only [dotProduct, mulVec, mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
    simp only [ne_eq, not_true_eq_false, ite_false, zero_add]
    have hdiag_t : v i * (E i i * v i) = E i i * v i ^ 2 := by ring
    rw [hdiag_t]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_left (ne_of_mem_erase hj).symm]
  have hoff_abs : |∑ i : Fin n, ∑ j : Fin n, if i ≠ j then v i * (E i j * v j) else 0| ≤
      (n : ℝ) * δ * (v ⬝ᵥ v) := by
    have hpt : ∀ i j : Fin n,
        |if i ≠ j then v i * (E i j * v j) else 0| ≤ δ * ((v i ^ 2 + v j ^ 2) / 2) := fun i j => by
      by_cases hij : i ≠ j
      · rw [ite_eq_left hij, abs_mul, abs_mul]
        have h1 : |v i| * (|E i j| * |v j|) ≤ |v i| * (δ * |v j|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hoff i j hij) (abs_nonneg _))
            (abs_nonneg _)
        have h2 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
          have : 0 ≤ (|v i| - |v j|) ^ 2 := sq_nonneg _
          have ha : |v i| ^ 2 = v i ^ 2 := sq_abs _
          have hb : |v j| ^ 2 = v j ^ 2 := sq_abs _
          nlinarith
        calc |v i| * (|E i j| * |v j|) ≤ δ * (|v i| * |v j|) := by linarith
          _ ≤ δ * ((v i ^ 2 + v j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 hδ
      · rw [ite_eq_right hij, abs_zero]
        positivity
    calc |∑ i : Fin n, ∑ j : Fin n, if i ≠ j then v i * (E i j * v j) else 0|
        ≤ ∑ i : Fin n, |∑ j : Fin n, if i ≠ j then v i * (E i j * v j) else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |if i ≠ j then v i * (E i j * v j) else 0| :=
          sum_le_sum fun i _ => abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, δ * ((v i ^ 2 + v j ^ 2) / 2) :=
          sum_le_sum fun i _ => sum_le_sum fun j _ => hpt i j
      _ = (n : ℝ) * δ * (v ⬝ᵥ v) := by
          simp_rw [← mul_sum, add_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← sum_div]
          rw [← mul_sum, ← sum_div]
          have hvv : ∑ i : Fin n, v i ^ 2 = v ⬝ᵥ v := by
            simp [dotProduct, sq]
          rw [hvv]; ring
  have hdiag_lo : cLo * (v ⬝ᵥ v) ≤ ∑ i : Fin n, E i i * v i ^ 2 := by
    have hvv : cLo * (v ⬝ᵥ v) = ∑ i : Fin n, cLo * v i ^ 2 := by
      simp [dotProduct, mul_sum, sq]
    rw [hvv]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i).1 (sq_nonneg _)
  have hdiag_hi : ∑ i : Fin n, E i i * v i ^ 2 ≤ cHi * (v ⬝ᵥ v) := by
    have hvv : cHi * (v ⬝ᵥ v) = ∑ i : Fin n, cHi * v i ^ 2 := by
      simp [dotProduct, mul_sum, sq]
    rw [hvv]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdiag i).2 (sq_nonneg _)
  have habs := abs_le.1 hoff_abs
  constructor <;> linarith

/-! ### Spectral bounds and finite-precision step invariants -/

/-- For `n ≥ 2`, the exact central-cut shape matrix satisfies
`(1 / 4) A ≼ centralCutShape A a ≼ 2 A`. -/
theorem centralCutShape_spectral {n : ℕ} (hn : 2 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {a : Fin n → ℝ} (ha : a ≠ 0) (v : Fin n → ℝ) :
    (1 / 4 : ℝ) * (v ⬝ᵥ (A *ᵥ v)) ≤ v ⬝ᵥ (centralCutShape A a *ᵥ v) ∧
      v ⬝ᵥ (centralCutShape A a *ᵥ v) ≤ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set b := centralCutDir A a
  have hQuad_b : v ⬝ᵥ (vecMulVec b b *ᵥ v) = (v ⬝ᵥ b) ^ 2 := by
    rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_smul, smul_eq_mul, dotProduct_comm b v, sq]
  have hvb_le : (v ⬝ᵥ b) ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
    have haAa : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
    have hcs := hA.star_dotProduct_mulVec_mul_le v a
    simp only [star_trivial] at hcs
    have hvb : v ⬝ᵥ b = (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (v ⬝ᵥ (A *ᵥ a)) := by
      simp [b, centralCutDir, dotProduct_smul, smul_eq_mul]
    rw [hvb, mul_pow, inv_pow, Real.sq_sqrt haAa.le, sq]
    rw [← div_eq_inv_mul, div_le_iff₀ haAa]
    simpa only [mul_comm] using hcs
  have hshape := centralCutShape_of_two_le_card A a (by simpa using hn)
  have hquad_eq : v ⬝ᵥ (centralCutShape A a *ᵥ v) =
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v) - (v ⬝ᵥ b) ^ 2) +
        ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (v ⬝ᵥ b) ^ 2 := by
    rw [hshape]
    simp only [Fintype.card_fin, smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
    rw [show A.centralCutDir a = b from rfl, hQuad_b]
    have hnn : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hn1 : (n : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hnn, hn1]; ring
  have hc1_ge : (1 / 4 : ℝ) ≤ (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) := by
    rw [div_le_div_iff₀ (by norm_num) (by nlinarith)]; nlinarith
  have hc1_le : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 2 := by
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  have hc2_ge : (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    have : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
    nlinarith
  have hc2_le : ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 ≤ 2 := by
    have : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
  rw [hquad_eq]
  have hdiff_nn : 0 ≤ v ⬝ᵥ (A *ᵥ v) - (v ⬝ᵥ b) ^ 2 := sub_nonneg.2 hvb_le
  have hsq_nn : 0 ≤ (v ⬝ᵥ b) ^ 2 := sq_nonneg _
  constructor <;> nlinarith

/-- One step of the dilated, finite-precision rounded central-cut ellipsoid update (`n ≥ 2`).
Given `A ≻ 0` with `lamLo I ≼ A ≼ lamHi I`, dilation `α = 1 + 1 / (16 n²)`, and rounded `(A', c')`
satisfying the entrywise rounding bounds with precision `δ`, proves:
1. `A'.PosDef`;
2. `(lamLo / 4) I ≼ A' ≼ (5 lamHi) I`;
3. exact half-ellipsoid containment `E(A, c) ∩ {x | a · x ≤ a · c} ⊆ E(A', c')`;
4. strict determinant shrinkage `det A' ≤ exp (-1 / (2 (n + 1))) * det A`. -/
theorem roundedCut_step_invariants {n : ℕ} (hn : 2 ≤ n)
    {A A' : Matrix (Fin n) (Fin n) ℝ} {c c' a : Fin n → ℝ}
    (hA : A.PosDef) (ha : a ≠ 0) (hA'_sym : A'ᵀ = A')
    {lamLo lamHi δ : ℝ} (hlamLo : 0 < lamLo) (hlamLo_le : lamLo ≤ lamHi) (hδ : 0 ≤ δ)
    (hA_lo : ∀ v, lamLo * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v))
    (hA_hi : ∀ v, v ⬝ᵥ (A *ᵥ v) ≤ lamHi * (v ⬝ᵥ v))
    (hA'_off : ∀ i j, i ≠ j →
      |A' i j - (1 + 1 / (16 * (n : ℝ) ^ 2)) * centralCutShape A a i j| ≤ δ)
    (hA'_diag : ∀ i,
      (2 * (n : ℝ) - 1) * δ ≤
        A' i i - (1 + 1 / (16 * (n : ℝ) ^ 2)) * centralCutShape A a i i ∧
      A' i i - (1 + 1 / (16 * (n : ℝ) ^ 2)) * centralCutShape A a i i ≤ 2 * (n : ℝ) * δ)
    (hc'_err : ∀ i, |c' i - centralCutCenter A c a i| ≤ 2 * δ)
    (hprec_mat : 3 * (n : ℝ) * δ ≤ lamLo / (64 * (n : ℝ) ^ 2))
    (hprec_ctr : 4 * (n : ℝ) * δ ^ 2 ≤
      lamLo / (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2))) :
    A'.PosDef ∧
    (∀ v, (lamLo / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A' *ᵥ v)) ∧
    (∀ v, v ⬝ᵥ (A' *ᵥ v) ≤ (5 * lamHi) * (v ⬝ᵥ v)) ∧
    (ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c') ∧
    (A'.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * A.det) := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set α : ℝ := 1 + 1 / (16 * (n : ℝ) ^ 2)
  set Aex : Matrix (Fin n) (Fin n) ℝ := centralCutShape A a
  set cex : Fin n → ℝ := centralCutCenter A c a
  have hα_gt1 : 1 < α := by
    dsimp only [α]; linarith [show (0 : ℝ) < 1 / (16 * (n : ℝ) ^ 2) by positivity]
  have hα_le2 : α ≤ 2 := by
    dsimp only [α]
    have : 1 / (16 * (n : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith
  have hAex_pd : Aex.PosDef := hA.centralCutShape ha
  -- Bound the error matrix `E = A' - α • Aex`.
  set E : Matrix (Fin n) (Fin n) ℝ := A' - α • Aex
  have hE_bounds : ∀ v : Fin n → ℝ,
      0 ≤ v ⬝ᵥ (E *ᵥ v) ∧ v ⬝ᵥ (E *ᵥ v) ≤ (3 * (n : ℝ) * δ) * (v ⬝ᵥ v) := fun v => by
    have hq := quadForm_symm_bounds (E := E) hδ
      (fun i j hij => by simpa [E, sub_apply, smul_apply, smul_eq_mul] using hA'_off i j hij)
      (fun i => by simpa [E, sub_apply, smul_apply, smul_eq_mul] using hA'_diag i) v
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg (v i)
    constructor
    · have : 0 ≤ (2 * (n : ℝ) - 1 - (n : ℝ)) * δ := mul_nonneg (by linarith) hδ
      nlinarith [hq.1]
    · nlinarith [hq.2]
  have hA'_ge_αAex : ∀ v : Fin n → ℝ, v ⬝ᵥ ((α • Aex) *ᵥ v) ≤ v ⬝ᵥ (A' *ᵥ v) := fun v => by
    have h := (hE_bounds v).1
    have hEq : v ⬝ᵥ (E *ᵥ v) = v ⬝ᵥ (A' *ᵥ v) - v ⬝ᵥ ((α • Aex) *ᵥ v) := by
      simp [E, sub_mulVec, dotProduct_sub]
    linarith
  -- Spectral lower and upper bounds for `Aex` and `A'`.
  have hAex_lo : ∀ v : Fin n → ℝ, (lamLo / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Aex *ᵥ v) := fun v => by
    have h1 := (centralCutShape_spectral hn hA ha v).1
    have h2 := hA_lo v
    nlinarith
  have hAex_hi : ∀ v : Fin n → ℝ, v ⬝ᵥ (Aex *ᵥ v) ≤ (2 * lamHi) * (v ⬝ᵥ v) := fun v => by
    have h1 := (centralCutShape_spectral hn hA ha v).2
    have h2 := hA_hi v
    nlinarith
  have hA'_lo : ∀ v : Fin n → ℝ, (lamLo / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A' *ᵥ v) := fun v => by
    have h1 := hA'_ge_αAex v
    have h2 := hAex_lo v
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h1
    have hAex_nn : 0 ≤ v ⬝ᵥ (Aex *ᵥ v) := by
      simpa using hAex_pd.posSemidef.dotProduct_mulVec_nonneg v
    nlinarith
  have hA'_hi : ∀ v : Fin n → ℝ, v ⬝ᵥ (A' *ᵥ v) ≤ (5 * lamHi) * (v ⬝ᵥ v) := fun v => by
    have hE := (hE_bounds v).2
    have hEq : v ⬝ᵥ (A' *ᵥ v) = α * (v ⬝ᵥ (Aex *ᵥ v)) + v ⬝ᵥ (E *ᵥ v) := by
      simp only [E, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg (v i)
    have hAex_nn : 0 ≤ v ⬝ᵥ (Aex *ᵥ v) := by
      simpa using hAex_pd.posSemidef.dotProduct_mulVec_nonneg v
    have h3nd_le : 3 * (n : ℝ) * δ ≤ lamHi := by
      have : lamLo / (64 * (n : ℝ) ^ 2) ≤ lamLo :=
        div_le_self hlamLo.le (by nlinarith)
      linarith
    have h1 := hAex_hi v
    nlinarith
  -- 1. Positive definiteness of `A'`.
  have hA'_pd : A'.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA'_sym,
      fun v hv => ?_⟩
    have hvv_pos : 0 < v ⬝ᵥ v := by
      by_contra h
      push Not at h
      have hvv_nn : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg (v i)
      have h0 : v ⬝ᵥ v = 0 := le_antisymm h hvv_nn
      exact hv (dotProduct_self_eq_zero.1 h0)
    have h := hA'_lo v
    simp only [star_trivial]
    nlinarith
  -- 4. Exact containment `E(A, c) ∩ {a · x ≤ a · c} ⊆ E(A', c')`.
  have hcontain : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
    intro x hx
    have hx_ex : x ∈ ellipsoid Aex cex := ellipsoid_inter_halfspace_subset hA ha c hx
    rw [mem_ellipsoid] at hx_ex ⊢
    set u := x - cex
    set dc := c' - cex
    have hdiff : x - c' = u - dc := by simp only [u, dc]; abel
    rw [hdiff]
    have hαAex_pd : (α • Aex).PosDef := hAex_pd.smul (by linarith)
    have hinv_le := posDef_inv_le_of_le hαAex_pd hA'_pd hA'_ge_αAex (u - dc)
    have hαinv : (α • Aex)⁻¹ = α⁻¹ • Aex⁻¹ := by
      refine inv_eq_left_inv ?_
      rw [smul_mul_smul_comm, inv_mul_cancel₀ (by linarith), one_smul,
        nonsing_inv_mul _ ((isUnit_iff_isUnit_det Aex).mp hAex_pd.isUnit)]
    rw [hαinv, smul_mulVec, dotProduct_smul, smul_eq_mul] at hinv_le
    -- Apply Cauchy–Schwarz in `Aex⁻¹`-norm with `t = 1 / (32 n²)`:
    -- `(u - dc)ᵀ Aex⁻¹ (u - dc) ≤ (1 + t) uᵀ Aex⁻¹ u + (1 + t⁻¹) dcᵀ Aex⁻¹ dc`.
    set t : ℝ := 1 / (32 * (n : ℝ) ^ 2)
    have ht_pos : 0 < t := by positivity
    have hcs_quad : (u - dc) ⬝ᵥ (Aex⁻¹ *ᵥ (u - dc)) ≤
        (1 + t) * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) + (1 + t⁻¹) * (dc ⬝ᵥ (Aex⁻¹ *ᵥ dc)) := by
      have hnn : 0 ≤ (t • u + dc) ⬝ᵥ (Aex⁻¹ *ᵥ (t • u + dc)) := by
        simpa using hAex_pd.inv.posSemidef.dotProduct_mulVec_nonneg (t • u + dc)
      have hsym : u ⬝ᵥ (Aex⁻¹ *ᵥ dc) = dc ⬝ᵥ (Aex⁻¹ *ᵥ u) :=
        hAex_pd.inv.isHermitian.isSymm.dotProduct_mulVec_comm
      have h1 : (t • u + dc) ⬝ᵥ (Aex⁻¹ *ᵥ (t • u + dc)) =
          t ^ 2 * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) + 2 * t * (u ⬝ᵥ (Aex⁻¹ *ᵥ dc)) +
            dc ⬝ᵥ (Aex⁻¹ *ᵥ dc) := by
        simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, hsym]; ring
      have h2 : (u - dc) ⬝ᵥ (Aex⁻¹ *ᵥ (u - dc)) =
          u ⬝ᵥ (Aex⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ (Aex⁻¹ *ᵥ dc)) + dc ⬝ᵥ (Aex⁻¹ *ᵥ dc) := by
        simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hsym]; ring
      have h3 : 0 ≤ t⁻¹ * ((t • u + dc) ⬝ᵥ (Aex⁻¹ *ᵥ (t • u + dc))) :=
        mul_nonneg (inv_nonneg.2 ht_pos.le) hnn
      rw [h1] at h3
      have hmul : t⁻¹ * (t ^ 2 * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) + 2 * t * (u ⬝ᵥ (Aex⁻¹ *ᵥ dc)) +
          dc ⬝ᵥ (Aex⁻¹ *ᵥ dc)) =
          t * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) + 2 * (u ⬝ᵥ (Aex⁻¹ *ᵥ dc)) + t⁻¹ * (dc ⬝ᵥ (Aex⁻¹ *ᵥ dc)) := by
        field_simp [ht_pos.ne']
      linarith
    -- Bound `dcᵀ Aex⁻¹ dc ≤ (4 / lamLo) (dc · dc) ≤ (4 / lamLo) (4 n δ²)`.
    have hdc_quad : dc ⬝ᵥ (Aex⁻¹ *ᵥ dc) ≤ (4 / lamLo) * (4 * (n : ℝ) * δ ^ 2) := by
      have hscale_pd : ((lamLo / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef :=
        PosDef.one.smul (by positivity)
      have hscale_le : ∀ v : Fin n → ℝ,
          v ⬝ᵥ (((lamLo / 4) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v) ≤ v ⬝ᵥ (Aex *ᵥ v) :=
        fun v => by simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hAex_lo v
      have hinv2 := posDef_inv_le_of_le hscale_pd hAex_pd hscale_le dc
      have hs_inv : ((lamLo / 4) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
          (4 / lamLo) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, Matrix.one_mul,
          show (4 / lamLo) * (lamLo / 4) = 1 by field_simp [hlamLo.ne'], one_smul]
      rw [hs_inv, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at hinv2
      have hdc_dot : dc ⬝ᵥ dc ≤ 4 * (n : ℝ) * δ ^ 2 := by
        simp only [dotProduct]
        calc ∑ i : Fin n, dc i * dc i
            ≤ ∑ _i : Fin n, (2 * δ) ^ 2 := sum_le_sum fun i _ => by
              have hi := hc'_err i
              have : |dc i| ≤ 2 * δ := by simpa [dc] using hi
              have hsq : dc i ^ 2 ≤ (2 * δ) ^ 2 := by
                rw [← sq_abs (dc i)]
                exact pow_le_pow_left₀ (abs_nonneg _) this 2
              linarith [sq (dc i)]
          _ = 4 * (n : ℝ) * δ ^ 2 := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      exact hinv2.trans (mul_le_mul_of_nonneg_left hdc_dot (by positivity))
    have htinv : 1 + t⁻¹ = 1 + 32 * (n : ℝ) ^ 2 := by
      simp only [t, one_div, inv_inv]
    have hdc_term : (1 + t⁻¹) * (dc ⬝ᵥ (Aex⁻¹ *ᵥ dc)) ≤ 1 / (64 * (n : ℝ) ^ 2) := by
      rw [htinv]
      have h1 := mul_le_mul_of_nonneg_left hdc_quad (by positivity : 0 ≤ 1 + 32 * (n : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hprec_ctr
        (by positivity : 0 ≤ (1 + 32 * (n : ℝ) ^ 2) * (4 / lamLo))
      have h3 : (1 + 32 * (n : ℝ) ^ 2) * (4 / lamLo) *
          (lamLo / (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2))) = 1 / (64 * (n : ℝ) ^ 2) := by
        field_simp [hlamLo.ne', (show (n : ℝ) ≠ 0 by linarith),
          (show 1 + 32 * (n : ℝ) ^ 2 ≠ 0 by positivity)]
        norm_num
      linarith
    have hsum_le : (u - dc) ⬝ᵥ (Aex⁻¹ *ᵥ (u - dc)) ≤ α := by
      have hu_le : (1 + t) * (u ⬝ᵥ (Aex⁻¹ *ᵥ u)) ≤ 1 + t := by
        have := mul_le_mul_of_nonneg_left hx_ex (by linarith : 0 ≤ 1 + t)
        linarith
      have hcombine : 1 + t + 1 / (64 * (n : ℝ) ^ 2) ≤ α := by
        dsimp only [t, α]
        have : 1 / (32 * (n : ℝ) ^ 2) + 1 / (64 * (n : ℝ) ^ 2) = 3 / (64 * (n : ℝ) ^ 2) := by
          field_simp; ring
        have : 3 / (64 * (n : ℝ) ^ 2) ≤ 1 / (16 * (n : ℝ) ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      linarith
    calc (u - dc) ⬝ᵥ (A'⁻¹ *ᵥ (u - dc)) ≤ α⁻¹ * ((u - dc) ⬝ᵥ (Aex⁻¹ *ᵥ (u - dc))) := hinv_le
      _ ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by linarith)
  -- 5. Determinant shrinkage `det A' ≤ exp(-1 / (2 (n + 1))) * det A`.
  have hdet_shrink : A'.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * A.det := by
    have hA'_le_α2 : ∀ v : Fin n → ℝ, v ⬝ᵥ (A' *ᵥ v) ≤ v ⬝ᵥ ((α ^ 2 • Aex) *ᵥ v) := fun v => by
      have hEq : v ⬝ᵥ (A' *ᵥ v) = α * (v ⬝ᵥ (Aex *ᵥ v)) + v ⬝ᵥ (E *ᵥ v) := by
        simp only [E, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]; ring
      have hE := (hE_bounds v).2
      have hlo := hAex_lo v
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun i _ => mul_self_nonneg (v i)
      have hE_le : 3 * (n : ℝ) * δ * (v ⬝ᵥ v) ≤ (1 / (16 * (n : ℝ) ^ 2)) * (v ⬝ᵥ (Aex *ᵥ v)) := by
        calc 3 * (n : ℝ) * δ * (v ⬝ᵥ v)
            ≤ (lamLo / (64 * (n : ℝ) ^ 2)) * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hprec_mat hvv
          _ = (1 / (16 * (n : ℝ) ^ 2)) * ((lamLo / 4) * (v ⬝ᵥ v)) := by ring
          _ ≤ (1 / (16 * (n : ℝ) ^ 2)) * (v ⬝ᵥ (Aex *ᵥ v)) :=
              mul_le_mul_of_nonneg_left hlo (by positivity)
      have hAex_nn : 0 ≤ v ⬝ᵥ (Aex *ᵥ v) := by
        simpa using hAex_pd.posSemidef.dotProduct_mulVec_nonneg v
      have hα2 : α + 1 / (16 * (n : ℝ) ^ 2) ≤ α ^ 2 := by
        dsimp only [α]
        have : 0 ≤ (1 / (16 * (n : ℝ) ^ 2)) ^ 2 := sq_nonneg _
        nlinarith
      rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      nlinarith
    have hdet1 : A'.det ≤ (α ^ 2 • Aex).det :=
      posDef_det_le_of_le hA'_pd (hAex_pd.smul (by positivity)) hA'_le_α2
    rw [det_smul, Fintype.card_fin] at hdet1
    have hα_pow : (α ^ 2) ^ n ≤ Real.exp (1 / (8 * (n : ℝ))) := by
      have hbase : α ≤ Real.exp (1 / (16 * (n : ℝ) ^ 2)) := by
        have h := Real.add_one_le_exp (1 / (16 * (n : ℝ) ^ 2))
        dsimp only [α]; linarith
      calc (α ^ 2) ^ n = α ^ (2 * n) := by rw [← pow_mul]
        _ ≤ Real.exp (1 / (16 * (n : ℝ) ^ 2)) ^ (2 * n) := pow_le_pow_left₀ (by linarith) hbase _
        _ = Real.exp ((2 * n : ℕ) * (1 / (16 * (n : ℝ) ^ 2))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (1 / (8 * (n : ℝ))) := by
            congr 1; push_cast; field_simp [(show (n : ℝ) ≠ 0 by linarith)]; ring
    -- Exact central-cut determinant bound: `det Aex ≤ exp(-1 / (n + 1)) * det A`.
    have hdet_ex : Aex.det ≤ Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) * A.det := by
      have hvol := volume_ellipsoid_centralCut_lt hA ha c
      rw [volume_ellipsoid hAex_pd, volume_ellipsoid hA, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol
      have hlt := (ENNReal.ofReal_lt_ofReal_iff
          (mul_pos (Real.exp_pos _) (Real.sqrt_pos.2 hA.det_pos))).1 <|
        (ENNReal.mul_lt_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
          volume_ellipsoid_one_zero_lt_top.ne).1 hvol
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
      rw [Real.sq_sqrt hAex_pd.det_pos.le, mul_pow, Real.sq_sqrt hA.det_pos.le,
        ← Real.exp_nat_mul] at hsq
      have hexp_eq : (2 : ℕ) * (-(1 : ℝ) / (2 * ((Fintype.card (Fin n) : ℝ) + 1))) =
          -(1 : ℝ) / ((n : ℝ) + 1) := by
        simp only [Fintype.card_fin, Nat.cast_ofNat]; field_simp
      rwa [hexp_eq] at hsq
    have hcomb_exp : Real.exp (1 / (8 * (n : ℝ))) * Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) ≤
        Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : 1 / (8 * (n : ℝ)) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h2 : -(1 : ℝ) / ((n : ℝ) + 1) + 1 / (2 * ((n : ℝ) + 1)) =
          -(1 : ℝ) / (2 * ((n : ℝ) + 1)) := by
        field_simp [(show (n : ℝ) + 1 ≠ 0 by linarith)]; ring
      linarith
    calc A'.det ≤ (α ^ 2) ^ n * Aex.det := hdet1
      _ ≤ Real.exp (1 / (8 * (n : ℝ))) * (Real.exp (-(1 : ℝ) / ((n : ℝ) + 1)) * A.det) :=
          mul_le_mul hα_pow hdet_ex hAex_pd.det_pos.le (Real.exp_pos _).le
      _ = (Real.exp (1 / (8 * (n : ℝ))) * Real.exp (-(1 : ℝ) / ((n : ℝ) + 1))) * A.det := by ring
      _ ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * A.det :=
          mul_le_mul_of_nonneg_right hcomb_exp hA.det_pos.le
  exact ⟨hA'_pd, hA'_lo, hA'_hi, hcontain, hdet_shrink⟩

/-! ### Perturbed LP feasibility equivalence and volume contradiction -/

/-- If `A *ᵥ x ≤ b + ε • 1` has a real solution where `ε * m * M < 1` and `M` bounds integer
Farkas certificates for `(A, b)`, then `A *ᵥ x ≤ b` has a rational solution. -/
theorem exists_rat_mulVec_le_of_perturbed {m n B M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hM : Nat.factorial m * ((n + 1) * (B + 1) ^ 2 + 1) ^ m ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hεM : ε * (m : ℝ) * (M : ℝ) < 1)
    {x : Fin n → ℝ} (hx : ∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (b i : ℝ) + ε) :
    ∃ xQ : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤ fun i => (b i : ℚ) := by
  by_contra hno
  obtain ⟨y, hy0, hyA, hyb, hyM⟩ := Matrix.exists_int_farkas_certificate hA hb hno
  have hyb_le : y ⬝ᵥ b ≤ -1 := by omega
  have h0 : ∑ i : Fin m, (y i : ℝ) * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i = 0 := by
    have h1 : (fun i => (y i : ℝ)) ᵥ* A.map (Int.cast : ℤ → ℝ) = 0 := by
      funext j
      have hj := congrFun hyA j
      simp only [vecMul, dotProduct, map_apply, Pi.zero_apply] at hj ⊢
      exact_mod_cast hj
    have h2 : ∑ i : Fin m, (y i : ℝ) * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i =
        ((fun i => (y i : ℝ)) ᵥ* A.map (Int.cast : ℤ → ℝ)) ⬝ᵥ x := by
      change (fun i => (y i : ℝ)) ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = _
      exact dotProduct_mulVec _ _ _
    rw [h2, h1, zero_dotProduct]
  have hle : ∑ i : Fin m, (y i : ℝ) * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
      ∑ i : Fin m, (y i : ℝ) * ((b i : ℝ) + ε) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (by exact_mod_cast hy0 i)
  have hrhs : ∑ i : Fin m, (y i : ℝ) * ((b i : ℝ) + ε) ≤ -1 + ε * (m : ℝ) * (M : ℝ) := by
    have hsplit : ∑ i : Fin m, (y i : ℝ) * ((b i : ℝ) + ε) =
        (∑ i : Fin m, (y i : ℝ) * (b i : ℝ)) + ε * ∑ i : Fin m, (y i : ℝ) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, mul_comm _ ε]
    rw [hsplit]
    have h1 : ∑ i : Fin m, (y i : ℝ) * (b i : ℝ) ≤ -1 := by
      have : (∑ i : Fin m, y i * b i : ℤ) ≤ -1 := hyb_le
      exact_mod_cast this
    have h2 : ∑ i : Fin m, (y i : ℝ) ≤ (m : ℝ) * (M : ℝ) := by
      calc ∑ i : Fin m, (y i : ℝ) ≤ ∑ _i : Fin m, (M : ℝ) := sum_le_sum fun i _ => by
            have hi := hyM i
            simp only [Fintype.card_fin] at hi
            have : y i ≤ (M : ℤ) := hi.trans (by exact_mod_cast hM)
            exact_mod_cast this
        _ = (m : ℝ) * (M : ℝ) := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : ε * ∑ i : Fin m, (y i : ℝ) ≤ ε * ((m : ℝ) * (M : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 hε.le
    linarith
  linarith

/-- If `A *ᵥ x ≤ b` has a rational solution, then the perturbed polytope
`P = {x | A *ᵥ x ≤ b + ε • 1 ∧ x · x ≤ R²}` contains a closed Euclidean ball `B(z, r)` of radius
`r > 0` whenever `n * B * r ≤ ε` and `(n + 1) * M + r ≤ R`. -/
theorem exists_ball_subset_perturbed {m n B M : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {b : Fin m → ℤ} (hA : ∀ i j, |A i j| ≤ B) (hb : ∀ i, |b i| ≤ B)
    (hM : Nat.factorial (2 * n + m) * (m * (B + 1) ^ 2 + 1) ^ (2 * n + m) ≤ M)
    {ε r R : ℝ} (hr : 0 < r) (hrε : (n : ℝ) * (B : ℝ) * r ≤ ε)
    (hMR : (n : ℝ) * (M : ℝ) + r ≤ R)
    (hfeas : ∃ xQ : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ xQ ≤ fun i => (b i : ℚ)) :
    ∃ z : Fin n → ℝ,
      ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z ⊆
        {x : Fin n → ℝ | (∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (b i : ℝ) + ε) ∧
          x ⬝ᵥ x ≤ R ^ 2} := by
  obtain ⟨xQ, hxQ⟩ := hfeas
  obtain ⟨d, p, hd, hAp, -, hpM⟩ := Matrix.exists_int_mulVec_le hA hb hxQ
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  let z : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hz_abs : ∀ j : Fin n, |z j| ≤ (M : ℝ) := fun j => by
    have hpj := hpM j
    simp only [Fintype.card_fin] at hpj
    have hle : |(p j : ℝ)| ≤ (M : ℝ) := by
      have : |p j| ≤ (M : ℤ) := hpj.trans (by exact_mod_cast hM)
      exact_mod_cast this
    rw [abs_div, abs_of_pos hd_pos]
    exact (div_le_self (abs_nonneg _) hd_ge1).trans hle
  have hAz : ∀ i : Fin m, (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ (b i : ℝ) := fun i => by
    have hi : ∑ j : Fin n, (A i j : ℝ) * (p j : ℝ) ≤ (d : ℝ) * (b i : ℝ) := by
      have h := hAp i
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      exact_mod_cast h
    simp only [mulVec, dotProduct, map_apply, z]
    have hmul : (∑ j : Fin n, (A i j : ℝ) * ((p j : ℝ) / (d : ℝ))) * (d : ℝ) =
        ∑ j : Fin n, (A i j : ℝ) * (p j : ℝ) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hd_pos.ne']
    exact le_of_mul_le_mul_right (hmul.symm ▸ hi.trans (by ring_nf; rfl)) hd_pos
  refine ⟨z, fun x hx => ?_⟩
  rw [ellipsoid_sq_smul_one hr.ne', Set.mem_ofPred_eq] at hx
  have hcoord : ∀ j : Fin n, |x j - z j| ≤ r := fun j => by
    have hsq : (x j - z j) ^ 2 ≤ r ^ 2 := by
      calc (x j - z j) ^ 2 = (x j - z j) * (x j - z j) := sq _
        _ ≤ ∑ k : Fin n, (x k - z k) * (x k - z k) :=
            single_le_sum (f := fun k => (x k - z k) * (x k - z k))
              (fun k _ => mul_self_nonneg _) (mem_univ j)
        _ ≤ r ^ 2 := hx
    exact abs_le_of_sq_le_sq hsq hr.le
  constructor
  · intro i
    have hdiff : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i =
        ∑ j : Fin n, (A i j : ℝ) * (x j - z j) := by
      simp only [mulVec, dotProduct, map_apply, ← sum_sub_distrib, mul_sub]
    have hbd : ∑ j : Fin n, (A i j : ℝ) * (x j - z j) ≤ (n : ℝ) * (B : ℝ) * r := by
      calc ∑ j : Fin n, (A i j : ℝ) * (x j - z j)
          ≤ ∑ j : Fin n, |(A i j : ℝ) * (x j - z j)| := sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin n, (B : ℝ) * r := sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul (by exact_mod_cast hA i j) (hcoord j) (abs_nonneg _)
                (Nat.cast_nonneg B)
        _ = (n : ℝ) * (B : ℝ) * r := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith [hAz i]
  · -- Bound `x · x ≤ (‖z‖₂ + ‖x - z‖₂)² ≤ (n * M + r)² ≤ R²`.
    have hz_norm : z ⬝ᵥ z ≤ ((n : ℝ) * (M : ℝ)) ^ 2 := by
      calc z ⬝ᵥ z = ∑ j : Fin n, z j ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _j : Fin n, (M : ℝ) ^ 2 := sum_le_sum fun j _ => by
              rw [← sq_abs (z j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hz_abs j) 2
        _ = (n : ℝ) * (M : ℝ) ^ 2 := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (n : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
              by_cases hn0 : n = 0
              · subst hn0; simp
              · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
                have hnsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right hnsq (sq_nonneg _)
        _ = ((n : ℝ) * (M : ℝ)) ^ 2 := by ring
    have hxz_cs : z ⬝ᵥ (x - z) ≤ ((n : ℝ) * (M : ℝ)) * r := by
      have hsq : (z ⬝ᵥ (x - z)) ^ 2 ≤ (z ⬝ᵥ z) * ((x - z) ⬝ᵥ (x - z)) := by
        rw [sq]
        simpa only [star_trivial, one_mulVec] using
          (PosDef.one (n := Fin n) (R := ℝ)).star_dotProduct_mulVec_mul_le z (x - z)
      have hprod : (z ⬝ᵥ z) * ((x - z) ⬝ᵥ (x - z)) ≤ (((n : ℝ) * (M : ℝ)) * r) ^ 2 := by
        have hzz_nn : 0 ≤ z ⬝ᵥ z := by
          simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
        have hxz_nn : 0 ≤ (x - z) ⬝ᵥ (x - z) := by
          simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
        calc (z ⬝ᵥ z) * ((x - z) ⬝ᵥ (x - z)) ≤ ((n : ℝ) * (M : ℝ)) ^ 2 * r ^ 2 :=
              mul_le_mul hz_norm hx hxz_nn (sq_nonneg _)
          _ = (((n : ℝ) * (M : ℝ)) * r) ^ 2 := by ring
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq (hsq.trans hprod) (by positivity))
    have hexp : x ⬝ᵥ x = z ⬝ᵥ z + 2 * (z ⬝ᵥ (x - z)) + (x - z) ⬝ᵥ (x - z) := by
      have : x = z + (x - z) := by abel
      conv_lhs => rw [this]
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm (x - z) z]; ring
    have hR_nn : 0 ≤ (n : ℝ) * (M : ℝ) + r := by positivity
    have hsqR : ((n : ℝ) * (M : ℝ) + r) ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ hR_nn hMR 2
    nlinarith

/-- Volume contradiction: if `B(z, r) ⊆ ellipsoid A c` with `r > 0`, `A.PosDef`, and
`A.det < r ^ (2 * n)`, contradiction! -/
theorem ellipsoid_volume_contradiction {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {c z : Fin n → ℝ} {r : ℝ} (hr : 0 < r)
    (hsub : ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) z ⊆ ellipsoid A c)
    (hdet : A.det < r ^ (2 * n)) : False := by
  have hvol := measure_mono (μ := (volume : Measure (Fin n → ℝ))) hsub
  rw [volume_ellipsoid_sq_smul_one hr, volume_ellipsoid hA, Fintype.card_fin] at hvol
  have hle : r ^ n ≤ √A.det := (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 <|
    (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
      volume_ellipsoid_one_zero_lt_top.ne).1 hvol
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [Real.sq_sqrt hA.det_pos.le, ← pow_mul, mul_comm n 2] at hsq
  linarith

end

end Papers.lipics_icalp_2021_37
