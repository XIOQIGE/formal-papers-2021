module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.HyQMOMSystem

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Vandermonde

/-!
# HyQMOM Hyperbolicity, Eigenstructure, and Characteristic Waves

Formalizes Section 3.3 (second half, `equation_intro.tex:251-370`) of Johnson, Rossmanith, and
Vaughan (`arXiv:2111.03709`): explicit eigenvalues `hyqmomEigenvaluesPrim` /
`hyqmomEigenvaluesCons`, strict hyperbolicity `strictMono_hyqmomEigenvaluesPrim`, spectral radius
formula `hyqmom_spectralRadius_eq`, characteristic polynomial factorizations
`charpoly_hyqmomPrimMatrix` and `charpoly_hyqmomFluxJac`, right eigenvectors `hyqmomRightEigvec`
with linear independence via Vandermonde determinant, linear degeneracy of the middle wave
(`hyqmom_wave_three_linearly_degenerate`), and genuine nonlinearity of the four outer waves
(`hyqmom_nonlinear_waves`).

## Main declarations

- `Papers.«arxiv-2111.03709».hyqmomEigA`, `Papers.«arxiv-2111.03709».hyqmomEigB`,
  `Papers.«arxiv-2111.03709».hyqmomEigenvaluesPrim`,
  `Papers.«arxiv-2111.03709».hyqmomEigenvaluesCons`,
  `Papers.«arxiv-2111.03709».hyqmomEigB_pos`,
  `Papers.«arxiv-2111.03709».hyqmomEigB_lt_hyqmomEigA`,
  `Papers.«arxiv-2111.03709».sqrt_eigA_add_eigB_gt`,
  `Papers.«arxiv-2111.03709».sqrt_eigA_sub_eigB_gt`,
  `Papers.«arxiv-2111.03709».strictMono_hyqmomEigenvaluesPrim`,
  `Papers.«arxiv-2111.03709».strictMono_hyqmomEigenvaluesCons`,
  `Papers.«arxiv-2111.03709».hyqmom_spectralRadius_eq`,
  `Papers.«arxiv-2111.03709».abs_hyqmomEigenvaluesPrim_le_max`,
  `Papers.«arxiv-2111.03709».abs_velocity_lt_max_hyqmomEigenvaluesPrim`,
  `Papers.«arxiv-2111.03709».charpoly_hyqmomPrimMatrix`,
  `Papers.«arxiv-2111.03709».charpoly_hyqmomFluxJac_primToCons`,
  `Papers.«arxiv-2111.03709».charpoly_hyqmomFluxJac`,
  `Papers.«arxiv-2111.03709».hyqmomRightEigvec`,
  `Papers.«arxiv-2111.03709».hyqmomFluxJac_mulVec_rightEigvec`,
  `Papers.«arxiv-2111.03709».linearIndependent_hyqmomRightEigvec`,
  `Papers.«arxiv-2111.03709».hyqmom_wave_three_linearly_degenerate`,
  `Papers.«arxiv-2111.03709».hyqmom_nonlinear_waves`.

## Source correspondence

- `equation_intro.tex`: lines 251–370
  (`eqn:HyQMOM_evals1`–`eqn:HyQMOM_evals2`, strict hyperbolicity, characteristic polynomial,
  eigenvectors, and wave structure).
-/

@[expose] public section

open Polynomial Real Matrix
open scoped Topology

namespace Papers.arxiv_2111_03709

private noncomputable def coordProj (j : Fin 5) : StrongDual ℝ (Fin 5 → ℝ) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) j

private lemma hasFDerivAt_coord {α : Fin 5 → ℝ} (j : Fin 5) :
    HasFDerivAt (fun β : Fin 5 → ℝ ↦ β j) (coordProj j) α :=
  hasFDerivAt_apply j α

private lemma hasFDerivAt_div_real {f g : (Fin 5 → ℝ) → ℝ} {f' g' : StrongDual ℝ (Fin 5 → ℝ)}
    {x : Fin 5 → ℝ} (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun y ↦ f y / g y) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun y ↦ (g y)⁻¹) (-(g x ^ 2)⁻¹ • g') x := by
    refine ((hasFDerivAt_inv hx).comp x hg).congr_fderiv ?_
    ext v; simp [mul_comm]
  convert hf.mul hinv using 1
  · ext y; simp [div_eq_mul_inv]
  · ext v; simp [sub_eq_add_neg]; ring

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide


private lemma fin_succ_eval :
    (Fin.succ (0 : Fin 4) = 1) ∧ (Fin.succ (1 : Fin 4) = 2) ∧ (Fin.succ (2 : Fin 4) = 3) ∧
      (Fin.succ (3 : Fin 4) = 4) ∧ (Fin.succAbove (1 : Fin 5) 0 = 0) ∧
      (Fin.succAbove (1 : Fin 5) 1 = 2) ∧ (Fin.succAbove (1 : Fin 5) 2 = 3) ∧
      (Fin.succAbove (1 : Fin 5) 3 = 4) ∧ (Fin.succ (0 : Fin 3) = 1) ∧
      (Fin.succ (1 : Fin 3) = 2) ∧ (Fin.succ (2 : Fin 3) = 3) ∧
      (Fin.succAbove (1 : Fin 4) 0 = 0) ∧ (Fin.succAbove (1 : Fin 4) 1 = 2) ∧
      (Fin.succAbove (1 : Fin 4) 2 = 3) := by decide

private lemma det_fin_five_row_zero_two {R : Type*} [CommRing R] (M : Matrix (Fin 5) (Fin 5) R)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue, h02, mul_zero, zero_mul, add_zero, h03, h04]
  ring

private lemma det_fin_four_row_zero_two {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ (Fin.succAbove 0)).det -
      M 0 1 * (M.submatrix Fin.succ (Fin.succAbove 1)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul,
    Fin.val_two, Fin.isValue, h02, mul_zero, zero_mul, add_zero, h03]
  ring

private lemma charpoly_five_upper_zeros (M : Matrix (Fin 5) (Fin 5) ℝ)
    (h02 : M 0 2 = 0) (h03 : M 0 3 = 0) (h04 : M 0 4 = 0)
    (h13 : M 1 3 = 0) (h14 : M 1 4 = 0) :
    let e (i j : Fin 5) : ℝ[X] := if i = j then X - C (M i j) else -C (M i j)
    let d3 (c0 c1 c2 : Fin 5) : ℝ[X] :=
      e 2 c0 * (e 3 c1 * e 4 c2 - e 3 c2 * e 4 c1) -
      e 2 c1 * (e 3 c0 * e 4 c2 - e 3 c2 * e 4 c0) +
      e 2 c2 * (e 3 c0 * e 4 c1 - e 3 c1 * e 4 c0)
    M.charpoly = e 0 0 * (e 1 1 * d3 2 3 4 - e 1 2 * d3 1 3 4) -
      e 0 1 * (e 1 0 * d3 2 3 4 - e 1 2 * d3 0 3 4) := by
  intro e d3; rw [Matrix.charpoly]
  have he : ∀ i j : Fin 5, M.charmatrix i j = e i j := fun i j ↦ by
    dsimp [e]; split_ifs with h
    · subst h; exact Matrix.charmatrix_apply_eq M i
    · exact Matrix.charmatrix_apply_ne M i j h
  obtain ⟨s40, s41, s42, s43, a50, a51, a52, a53, s30, s31, s32, a40, a41, a42⟩ := fin_succ_eval
  have h5 := det_fin_five_row_zero_two (M.charmatrix)
    (by simp [h02]) (by simp [h03]) (by simp [h04])
  have h4a := det_fin_four_row_zero_two (M.charmatrix.submatrix Fin.succ (Fin.succAbove 0))
    (by rw [Matrix.submatrix_apply, Fin.succAbove_zero, s40, s42, he]; simp [e, h13])
    (by rw [Matrix.submatrix_apply, Fin.succAbove_zero, s40, s43, he]; simp [e, h14])
  have h4b := det_fin_four_row_zero_two (M.charmatrix.submatrix Fin.succ (Fin.succAbove 1))
    (by rw [Matrix.submatrix_apply, s40, a52, he]; simp [e, h13])
    (by rw [Matrix.submatrix_apply, s40, a53, he]; simp [e, h14])
  rw [h5, h4a, h4b]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.succAbove_zero,
    s40, s41, s42, s43, a50, a51, a52, a53, s30, s31, s32, a40, a41, a42, he]
  dsimp only [d3]; ring


/-! ### 4. Hyperbolicity and Wave Structure -/

section Hyperbolicity

/-- Auxiliary eigenvalue quantity $a(\vec{\alpha}) = p/\rho + k/p + (h / (2p))^2$
(`equation_intro.tex:287`). -/
noncomputable def hyqmomEigA (α : Fin 5 → ℝ) : ℝ :=
  α 2 / α 0 + α 4 / α 2 + (α 3 / (2 * α 2)) ^ 2

lemma hyqmomEigA_def (α : Fin 5 → ℝ) :
    hyqmomEigA α = α 2 / α 0 + α 4 / α 2 + (α 3 / (2 * α 2)) ^ 2 := rfl

/-- Auxiliary eigenvalue quantity $b(\vec{\alpha}) = \sqrt{k^2 / p^2 + k / \rho}$
(`equation_intro.tex:288`). -/
noncomputable def hyqmomEigB (α : Fin 5 → ℝ) : ℝ :=
  Real.sqrt (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0)

lemma hyqmomEigB_def (α : Fin 5 → ℝ) :
    hyqmomEigB α = Real.sqrt (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0) := rfl

/-- Five eigenvalues of the HyQMOM Jacobian in primitive variables
(`equation_intro.tex:273-277`). -/
noncomputable def hyqmomEigenvaluesPrim (α : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α + hyqmomEigB α),
    α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α - hyqmomEigB α),
    α 1,
    α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α - hyqmomEigB α),
    α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α + hyqmomEigB α)]

lemma hyqmomEigenvaluesPrim_def (α : Fin 5 → ℝ) : hyqmomEigenvaluesPrim α =
    ![α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α + hyqmomEigB α),
      α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α - hyqmomEigB α),
      α 1,
      α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α - hyqmomEigB α),
      α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α + hyqmomEigB α)] := rfl

@[simp, grind =] theorem hyqmomEigenvaluesPrim_apply (α : Fin 5 → ℝ) (i : Fin 5) :
    hyqmomEigenvaluesPrim α i =
      ![α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α + hyqmomEigB α),
        α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α - hyqmomEigB α),
        α 1,
        α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α - hyqmomEigB α),
        α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α + hyqmomEigB α)] i := rfl

/-- Five eigenvalues of the HyQMOM Jacobian in conservative variables. -/
noncomputable def hyqmomEigenvaluesCons (q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  hyqmomEigenvaluesPrim (consToPrim q)

lemma hyqmomEigenvaluesCons_def (q : Fin 5 → ℝ) :
    hyqmomEigenvaluesCons q = hyqmomEigenvaluesPrim (consToPrim q) := rfl

@[simp, grind =] theorem hyqmomEigenvaluesCons_apply (q : Fin 5 → ℝ) (i : Fin 5) :
    hyqmomEigenvaluesCons q i = hyqmomEigenvaluesPrim (consToPrim q) i := rfl

@[simp, grind =] theorem hyqmomEigenvaluesCons_primToCons {α : Fin 5 → ℝ}
    (hρ : α 0 ≠ 0) (hp : α 2 ≠ 0) :
    hyqmomEigenvaluesCons (primToCons α) = hyqmomEigenvaluesPrim α := by
  rw [hyqmomEigenvaluesCons_def, consToPrim_primToCons hρ hp]

/-- Positivity $0 < b(\vec{\alpha})$ under `IsRealizablePrim α` (`equation_intro.tex:292`). -/
theorem hyqmomEigB_pos {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) : 0 < hyqmomEigB α := by
  rw [isRealizablePrim_iff] at hα; rw [hyqmomEigB_def, Real.sqrt_pos]
  exact add_pos (div_pos (sq_pos_of_pos hα.2.2) (sq_pos_of_pos hα.2.1)) (div_pos hα.2.2 hα.1)

private lemma hyqmomEigB_lt_base {α : Fin 5 → ℝ} (hρ : 0 < α 0) (hp : 0 < α 2) (hk : 0 ≤ α 4) :
    hyqmomEigB α < α 2 / α 0 + α 4 / α 2 := by
  rw [hyqmomEigB_def,
    Real.sqrt_lt' (add_pos_of_pos_of_nonneg (div_pos hp hρ) (div_nonneg hk hp.le))]
  have hdiff : (α 2 / α 0 + α 4 / α 2) ^ 2 - (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0) =
      (α 2 / α 0) ^ 2 + α 4 / α 0 := by field_simp [hρ.ne', hp.ne']; ring
  linarith [add_pos_of_pos_of_nonneg (sq_pos_of_pos (div_pos hp hρ)) (div_nonneg hk hρ.le)]

/-- Strict inequality $b(\vec{\alpha}) < a(\vec{\alpha})$ under `IsRealizablePrim α`
(`equation_intro.tex:292`). -/
theorem hyqmomEigB_lt_hyqmomEigA {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    hyqmomEigB α < hyqmomEigA α := by
  rw [isRealizablePrim_iff] at hα
  have hbase := hyqmomEigB_lt_base hα.1 hα.2.1 hα.2.2.le
  rw [hyqmomEigA_def]; linarith [sq_nonneg (α 3 / (2 * α 2))]

/-- $\sqrt{a + b} > |h| / (2p)$ under `IsRealizablePrim α` (`equation_intro.tex:292`). -/
theorem sqrt_eigA_add_eigB_gt {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    |α 3| / (2 * α 2) < Real.sqrt (hyqmomEigA α + hyqmomEigB α) := by
  have hb_pos := hyqmomEigB_pos hα; rw [isRealizablePrim_iff] at hα
  have hbase := hyqmomEigB_lt_base hα.1 hα.2.1 hα.2.2.le
  rw [← abs_of_pos (mul_pos two_pos hα.2.1), ← abs_div, Real.lt_sqrt (abs_nonneg _), sq_abs,
    hyqmomEigA_def]; linarith

/-- $\sqrt{a - b} > |h| / (2p)$ under `IsRealizablePrim α` (`equation_intro.tex:293`). -/
theorem sqrt_eigA_sub_eigB_gt {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    |α 3| / (2 * α 2) < Real.sqrt (hyqmomEigA α - hyqmomEigB α) := by
  rw [isRealizablePrim_iff] at hα
  have hbase := hyqmomEigB_lt_base hα.1 hα.2.1 hα.2.2.le
  rw [← abs_of_pos (mul_pos two_pos hα.2.1), ← abs_div, Real.lt_sqrt (abs_nonneg _), sq_abs,
    hyqmomEigA_def]; linarith

/-- Strict hyperbolicity in primitive variables: $\lambda_0 < \lambda_1 < \lambda_2 < \lambda_3 <
\lambda_4$ under `IsRealizablePrim α` (`equation_intro.tex:299-302`). -/
theorem strictMono_hyqmomEigenvaluesPrim {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    StrictMono (hyqmomEigenvaluesPrim α) := by
  have hb_pos := hyqmomEigB_pos hα; have hb_lt_a := hyqmomEigB_lt_hyqmomEigA hα
  have hsub_gt := sqrt_eigA_sub_eigB_gt hα
  have hsqrt_lt : Real.sqrt (hyqmomEigA α - hyqmomEigB α) <
      Real.sqrt (hyqmomEigA α + hyqmomEigB α) :=
    Real.sqrt_lt_sqrt (sub_nonneg.mpr hb_lt_a.le) (by linarith)
  rw [isRealizablePrim_iff] at hα
  have habs_div : |α 3 / (2 * α 2)| = |α 3| / (2 * α 2) := by
    rw [abs_div, abs_of_pos (mul_pos two_pos hα.2.1)]
  have h01 : hyqmomEigenvaluesPrim α 0 < hyqmomEigenvaluesPrim α 1 := by
    simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have h12 : hyqmomEigenvaluesPrim α 1 < hyqmomEigenvaluesPrim α 2 := by
    simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    linarith [le_abs_self (α 3 / (2 * α 2)), habs_div]
  have h23 : hyqmomEigenvaluesPrim α 2 < hyqmomEigenvaluesPrim α 3 := by
    simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [neg_le_abs (α 3 / (2 * α 2)), habs_div]
  have h34 : hyqmomEigenvaluesPrim α 3 < hyqmomEigenvaluesPrim α 4 := by
    simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]; linarith
  intro i j hij
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;> simp at hij <;> linarith

/-- Strict hyperbolicity in conservative variables under `IsRealizableCons q`. -/
theorem strictMono_hyqmomEigenvaluesCons {q : Fin 5 → ℝ} (hq : IsRealizableCons q) :
    StrictMono (hyqmomEigenvaluesCons q) :=
  strictMono_hyqmomEigenvaluesPrim (isRealizablePrim_consToPrim_of_isRealizableCons hq)

/-- Spectral radius formula $\max(|\lambda_0|, |\lambda_4|) = |u + h/(2p)| + \sqrt{a + b}$. -/
theorem hyqmom_spectralRadius_eq (α : Fin 5 → ℝ) :
    max |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4| =
      |α 1 + α 3 / (2 * α 2)| + Real.sqrt (hyqmomEigA α + hyqmomEigB α) := by
  have hR_nonneg : 0 ≤ Real.sqrt (hyqmomEigA α + hyqmomEigB α) := Real.sqrt_nonneg _
  set c := α 1 + α 3 / (2 * α 2); set R := Real.sqrt (hyqmomEigA α + hyqmomEigB α)
  simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  change max |c - R| |c + R| = |c| + R; apply le_antisymm
  · refine max_le ?_ ?_
    · exact (abs_sub c R).trans (by rw [abs_of_nonneg hR_nonneg])
    · exact (abs_add_le c R).trans (by rw [abs_of_nonneg hR_nonneg])
  · rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]; exact (le_abs_self (c + R)).trans (le_max_right _ _)
    · rw [abs_of_nonpos hc]; exact (show -c + R ≤ |c - R| from by
        calc -c + R = -(c - R) := by ring
          _ ≤ |c - R| := neg_le_abs _).trans (le_max_left _ _)

/-- Every eigenvalue is bounded in magnitude by $\max(|\lambda_0|, |\lambda_4|)$ under
`IsRealizablePrim α`. -/
theorem abs_hyqmomEigenvaluesPrim_le_max {α : Fin 5 → ℝ} (hα : IsRealizablePrim α)
    (i : Fin 5) :
    |hyqmomEigenvaluesPrim α i| ≤
      max |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4| := by
  have hmono := strictMono_hyqmomEigenvaluesPrim hα
  have h0 := hmono.monotone (Fin.zero_le i); have h4 := hmono.monotone (Fin.le_last i)
  rw [abs_le]
  exact ⟨by linarith [neg_le_abs (hyqmomEigenvaluesPrim α 0),
      le_max_left |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4|],
    h4.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- Fluid velocity magnitude is strictly smaller than the spectral radius:
$|u| < \max(|\lambda_0|, |\lambda_4|)$ under `IsRealizablePrim α`. -/
theorem abs_velocity_lt_max_hyqmomEigenvaluesPrim {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    |α 1| < max |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4| := by
  have hmono := strictMono_hyqmomEigenvaluesPrim hα
  have h02 : hyqmomEigenvaluesPrim α 0 < α 1 := by simpa using hmono (by decide : (0 : Fin 5) < 2)
  have h24 : α 1 < hyqmomEigenvaluesPrim α 4 := by simpa using hmono (by decide : (2 : Fin 5) < 4)
  rw [abs_lt]
  exact ⟨by linarith [neg_le_abs (hyqmomEigenvaluesPrim α 0),
      le_max_left |hyqmomEigenvaluesPrim α 0| |hyqmomEigenvaluesPrim α 4|],
    h24.trans_le ((le_abs_self _).trans (le_max_right _ _))⟩

private lemma poly_factor_hyqmom (Y : ℝ[X]) (c a b : ℝ) :
    Y * (((Y - C c) ^ 2 - C a) ^ 2 - C b) =
      Y ^ 5 + C (-4 * c) * Y ^ 4 + C (6 * c ^ 2 - 2 * a) * Y ^ 3 +
        C (-4 * c ^ 3 + 4 * c * a) * Y ^ 2 + C ((c ^ 2 - a) ^ 2 - b) * Y := by
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring

private lemma det_charmatrix_shape (u m01 m12 m21 m30 m31 m32 m33 m41 m42 m43 : ℝ) :
    let M : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of
      ![![u, m01, 0, 0, 0], ![0, u, m12, 0, 0], ![0, m21, u, 1, 0],
        ![m30, m31, m32, u + m33, 1], ![0, m41, m42, m43, u]]
    M.charpoly =
      (X - C u) ^ 5 + C (-m33) * (X - C u) ^ 4 +
        C (-(m32 + m43 + m12 * m21)) * (X - C u) ^ 3 +
        C (m12 * (m21 * m33 - m31) - m42) * (X - C u) ^ 2 +
        C (m12 * (m21 * m43 - m41) - m01 * m12 * m30) * (X - C u) := by
  intro M
  rw [charpoly_five_upper_zeros M (by simp [M]) (by simp [M]) (by simp [M])
    (by simp [M]) (by simp [M])]
  dsimp only; simp [M, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_four]; ring

/-- Characteristic polynomial of `hyqmomPrimMatrix α` factors into linear factors over the five
eigenvalues `hyqmomEigenvaluesPrim α` when `0 < α 0`, `0 < α 2`, and `0 ≤ α 4`
(`equation_intro.tex:273-288`). -/
theorem charpoly_hyqmomPrimMatrix {α : Fin 5 → ℝ} (hρ : 0 < α 0) (hp : 0 < α 2)
    (hk : 0 ≤ α 4) :
    (hyqmomPrimMatrix α).charpoly =
      ∏ l : Fin 5, (X - C (hyqmomEigenvaluesPrim α l)) := by
  have hb_lt_a : hyqmomEigB α < hyqmomEigA α := by
    have := hyqmomEigB_lt_base hρ hp hk; rw [hyqmomEigA_def]; linarith [sq_nonneg (α 3 / (2 * α 2))]
  have hargB_nn : 0 ≤ α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0 :=
    add_nonneg (div_nonneg (sq_nonneg _) (sq_pos_of_pos hp).le) (div_nonneg hk hρ.le)
  have hpair : ∀ r : ℝ, 0 ≤ r →
      (X - C (α 1 + α 3 / (2 * α 2) - Real.sqrt r)) *
        (X - C (α 1 + α 3 / (2 * α 2) + Real.sqrt r)) =
      (X - C (α 1) - C (α 3 / (2 * α 2))) ^ 2 - C r := fun r hr ↦ by
    have hsq : C (Real.sqrt r) ^ 2 = C r := by rw [← map_pow, Real.sq_sqrt hr]
    simp only [map_add, map_sub]; rw [← hsq]; ring
  have hrhs : (∏ l : Fin 5, (X - C (hyqmomEigenvaluesPrim α l))) =
      (X - C (α 1)) * (((X - C (α 1) - C (α 3 / (2 * α 2))) ^ 2 - C (hyqmomEigA α)) ^ 2 -
        C (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0)) := by
    rw [Fin.prod_univ_five]
    simp only [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons]
    have h04 := hpair (hyqmomEigA α + hyqmomEigB α)
      (add_nonneg ((Real.sqrt_nonneg _).trans hb_lt_a.le) (Real.sqrt_nonneg _))
    have h13 := hpair (hyqmomEigA α - hyqmomEigB α) (sub_nonneg.mpr hb_lt_a.le)
    have hsqb : C (hyqmomEigB α) ^ 2 = C (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0) := by
      rw [← map_pow, hyqmomEigB_def, Real.sq_sqrt hargB_nn]
    rw [show (X - C (α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α + hyqmomEigB α))) *
        (X - C (α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α - hyqmomEigB α))) *
        (X - C (α 1)) *
        (X - C (α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α - hyqmomEigB α))) *
        (X - C (α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α + hyqmomEigB α))) =
      (X - C (α 1)) *
        (((X - C (α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α + hyqmomEigB α))) *
          (X - C (α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α + hyqmomEigB α)))) *
         ((X - C (α 1 + α 3 / (2 * α 2) - Real.sqrt (hyqmomEigA α - hyqmomEigB α))) *
          (X - C (α 1 + α 3 / (2 * α 2) + Real.sqrt (hyqmomEigA α - hyqmomEigB α))))) by ring,
      h04, h13, map_add, map_sub]
    calc _ = (X - C (α 1)) * (((X - C (α 1) - C (α 3 / (2 * α 2))) ^ 2 -
            C (hyqmomEigA α)) ^ 2 - C (hyqmomEigB α) ^ 2) := by ring
      _ = _ := by rw [hsqb]
  have hm_eq : hyqmomPrimMatrix α = Matrix.of
      ![![α 1, α 0, 0, 0, 0], ![0, α 1, 1 / α 0, 0, 0], ![0, 3 * α 2, α 1, 1, 0],
        ![-(α 2 ^ 2 / α 0 ^ 2), 4 * α 3, -(α 3 ^ 2 / α 2 ^ 2) - α 2 / α 0,
          α 1 + 2 * α 3 / α 2, 1],
        ![0, 5 * α 4, -(2 * α 4 * α 3 / α 2 ^ 2), 2 * α 4 / α 2, α 1]] := rfl
  rw [hrhs, poly_factor_hyqmom, hm_eq, det_charmatrix_shape]
  rw [show -(2 * α 3 / α 2) = -4 * (α 3 / (2 * α 2)) by field_simp [hp.ne']; ring,
    show -(-(α 3 ^ 2 / α 2 ^ 2) - α 2 / α 0 + 2 * α 4 / α 2 + 1 / α 0 * (3 * α 2)) =
      6 * (α 3 / (2 * α 2)) ^ 2 - 2 * hyqmomEigA α by
      rw [hyqmomEigA_def]; field_simp [hρ.ne', hp.ne']; ring,
    show 1 / α 0 * (3 * α 2 * (2 * α 3 / α 2) - 4 * α 3) - -(2 * α 4 * α 3 / α 2 ^ 2) =
      -4 * (α 3 / (2 * α 2)) ^ 3 + 4 * (α 3 / (2 * α 2)) * hyqmomEigA α by
      rw [hyqmomEigA_def]; field_simp [hρ.ne', hp.ne']; ring,
    show 1 / α 0 * (3 * α 2 * (2 * α 4 / α 2) - 5 * α 4) -
        α 0 * (1 / α 0) * -(α 2 ^ 2 / α 0 ^ 2) =
      ((α 3 / (2 * α 2)) ^ 2 - hyqmomEigA α) ^ 2 - (α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0) by
      rw [hyqmomEigA_def]; field_simp [hρ.ne', hp.ne']; ring]

/-- Characteristic polynomial of `hyqmomFluxJac (primToCons α)` agrees with
`hyqmomPrimMatrix α` by similarity when `0 < α 0`, `0 < α 2`, and `0 ≤ α 4`. -/
theorem charpoly_hyqmomFluxJac_primToCons {α : Fin 5 → ℝ} (hρ : 0 < α 0) (hp : 0 < α 2)
    (hk : 0 ≤ α 4) :
    (hyqmomFluxJac (primToCons α)).charpoly =
      ∏ l : Fin 5, (X - C (hyqmomEigenvaluesPrim α l)) := by
  let u := (isUnit_hyqmomPrimToConsJac hρ.ne').unit
  have hsim : hyqmomFluxJac (primToCons α) = u.val * hyqmomPrimMatrix α * u.val⁻¹ := by
    have hmul := hyqmomFluxJac_mul_primToConsJac hρ.ne' hp.ne'
    calc hyqmomFluxJac (primToCons α)
        = (hyqmomFluxJac (primToCons α) * u.val) * u.val⁻¹ := by simp [Matrix.mul_assoc]
      _ = (u.val * hyqmomPrimMatrix α) * u.val⁻¹ := by simpa [u] using congrArg (· * u.val⁻¹) hmul
  rw [hsim, Matrix.charpoly_units_conj, charpoly_hyqmomPrimMatrix hρ hp hk]

/-- Characteristic polynomial of `hyqmomFluxJac q` factors over `hyqmomEigenvaluesCons q`
whenever `0 < q 0`, `0 < pressureOfCons q`, and `0 ≤ kurtosisOfCons q`. -/
theorem charpoly_hyqmomFluxJac {q : Fin 5 → ℝ} (hρ : 0 < q 0) (hp : 0 < pressureOfCons q)
    (hk : 0 ≤ kurtosisOfCons q) :
    (hyqmomFluxJac q).charpoly =
      ∏ l : Fin 5, (X - C (hyqmomEigenvaluesCons q l)) := by
  have hq_eq := primToCons_consToPrim (by simpa [densityOfCons_apply] using hρ.ne') hp.ne'
  have hc0 : 0 < consToPrim q 0 := by simpa [consToPrim_apply] using hρ
  have hc2 : 0 < consToPrim q 2 := by simpa [consToPrim_apply, pressureOfCons_apply] using hp
  have hc4 : 0 ≤ consToPrim q 4 := by simpa [consToPrim_apply, kurtosisOfCons_apply] using hk
  conv_lhs => rw [← hq_eq]
  rw [charpoly_hyqmomFluxJac_primToCons hc0 hc2 hc4, hyqmomEigenvaluesCons_def]

/-- Right eigenvector $\vec{\mathcal{R}}(\lambda) = [1, \lambda, \lambda^2, \lambda^3,
\lambda^4]^T$ of the conservative flux Jacobian (`equation_intro.tex:307`). -/
noncomputable def hyqmomRightEigvec (lam : ℝ) : Fin 5 → ℝ := ![1, lam, lam ^ 2, lam ^ 3, lam ^ 4]

lemma hyqmomRightEigvec_def (lam : ℝ) :
    hyqmomRightEigvec lam = ![1, lam, lam ^ 2, lam ^ 3, lam ^ 4] := rfl

@[simp, grind =] theorem hyqmomRightEigvec_apply (lam : ℝ) (i : Fin 5) :
    hyqmomRightEigvec lam i = ![1, lam, lam ^ 2, lam ^ 3, lam ^ 4] i := rfl

theorem hyqmomRightEigvec_eq_pow (lam : ℝ) (i : Fin 5) :
    hyqmomRightEigvec lam i = lam ^ (i : ℕ) := by
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;> simp [hyqmomRightEigvec_apply]

private lemma companion5_charpoly (M : Matrix (Fin 5) (Fin 5) ℝ)
    (h0 : M 0 = ![0, 1, 0, 0, 0]) (h1 : M 1 = ![0, 0, 1, 0, 0])
    (h2 : M 2 = ![0, 0, 0, 1, 0]) (h3 : M 3 = ![0, 0, 0, 0, 1]) :
    M.charpoly =
      X ^ 5 - C (M 4 4) * X ^ 4 - C (M 4 3) * X ^ 3 - C (M 4 2) * X ^ 2 -
        C (M 4 1) * X - C (M 4 0) := by
  rw [charpoly_five_upper_zeros M (by simp [h0]) (by simp [h0]) (by simp [h0])
    (by simp [h1]) (by simp [h1])]
  dsimp only
  simp [h0, h1, h2, h3, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_four]
  ring

/-- Right eigenvector relation $\mat{A}(\vec{q}) \vec{\mathcal{R}}(\lambda_\ell) =
\lambda_\ell \vec{\mathcal{R}}(\lambda_\ell)$ whenever `0 < q 0`, `0 < pressureOfCons q`, and
`0 ≤ kurtosisOfCons q` (`equation_intro.tex:307`). -/
theorem hyqmomFluxJac_mulVec_rightEigvec {q : Fin 5 → ℝ} (hρ : 0 < q 0)
    (hp : 0 < pressureOfCons q) (hk : 0 ≤ kurtosisOfCons q) (l : Fin 5) :
    hyqmomFluxJac q *ᵥ hyqmomRightEigvec (hyqmomEigenvaluesCons q l) =
      hyqmomEigenvaluesCons q l • hyqmomRightEigvec (hyqmomEigenvaluesCons q l) := by
  set lam := hyqmomEigenvaluesCons q l
  have hcp := companion5_charpoly (hyqmomFluxJac q)
    (by ext j; fin_cases j <;> simp [hyqmomFluxJac_apply])
    (by ext j; fin_cases j <;> simp [hyqmomFluxJac_apply])
    (by ext j; fin_cases j <;> simp [hyqmomFluxJac_apply])
    (by ext j; fin_cases j <;> simp [hyqmomFluxJac_apply])
  have heval0 : (hyqmomFluxJac q).charpoly.eval lam = 0 := by
    rw [charpoly_hyqmomFluxJac hρ hp hk, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [lam])
  rw [hcp] at heval0
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, hyqmomFluxJac_apply,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at heval0
  ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simp [mulVec, dotProduct, Fin.sum_univ_five, hyqmomFluxJac_apply]
  · simp [mulVec, dotProduct, Fin.sum_univ_five, hyqmomFluxJac_apply]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_five, hyqmomFluxJac_apply]; ring
  · simp [mulVec, dotProduct, Fin.sum_univ_five, hyqmomFluxJac_apply]; ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_five, hyqmomFluxJac_apply,
      hyqmomRightEigvec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul]; linarith

/-- Linear independence of the five right eigenvectors under `IsRealizablePrim α`
(`equation_intro.tex:307`). -/
theorem linearIndependent_hyqmomRightEigvec {α : Fin 5 → ℝ} (hα : IsRealizablePrim α) :
    LinearIndependent ℝ (fun l : Fin 5 ↦ hyqmomRightEigvec (hyqmomEigenvaluesPrim α l)) := by
  have hdet : (Matrix.vandermonde (hyqmomEigenvaluesPrim α)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (strictMono_hyqmomEigenvaluesPrim hα).injective
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  have hrow : (fun l : Fin 5 ↦ hyqmomRightEigvec (hyqmomEigenvaluesPrim α l)) =
      (Matrix.vandermonde (hyqmomEigenvaluesPrim α)).row := by
    ext l j
    rw [hyqmomRightEigvec_eq_pow, Matrix.row_apply, Matrix.vandermonde_apply]
  rwa [hrow]

/-- Linear independence of the five right eigenvectors in conservative variables under
`IsRealizableCons q`. -/
theorem linearIndependent_hyqmomRightEigvec_cons {q : Fin 5 → ℝ} (hq : IsRealizableCons q) :
    LinearIndependent ℝ (fun l : Fin 5 ↦ hyqmomRightEigvec (hyqmomEigenvaluesCons q l)) := by
  rw [hyqmomEigenvaluesCons_def]
  exact linearIndependent_hyqmomRightEigvec (isRealizablePrim_consToPrim_of_isRealizableCons hq)

/-- Wave 3 (`l = 2`, $\lambda_2 = u$) is linearly degenerate everywhere on $\{q : q_0 > 0\}$:
$\nabla_{\vec{q}} \lambda_2 \cdot \vec{\mathcal{R}}(\lambda_2) = 0$
(`equation_intro.tex:365`). -/
theorem hyqmom_wave_three_linearly_degenerate (q : Fin 5 → ℝ) (hρ : 0 < q 0) :
    fderiv ℝ (fun y ↦ hyqmomEigenvaluesCons y 2) q
      (hyqmomRightEigvec (hyqmomEigenvaluesCons q 2)) = 0 := by
  have heq : (fun y : Fin 5 → ℝ ↦ hyqmomEigenvaluesCons y 2) = fun y ↦ y 1 / y 0 := by
    ext y; simp only [hyqmomEigenvaluesCons_apply, hyqmomEigenvaluesPrim_apply, consToPrim_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have hf : HasFDerivAt (fun y : Fin 5 → ℝ ↦ y 1 / y 0)
      ((1 / q 0) • coordProj 1 - (q 1 / q 0 ^ 2) • coordProj 0) q :=
    hasFDerivAt_div_real (hasFDerivAt_coord 1) (hasFDerivAt_coord 0) hρ.ne'
  rw [heq, hf.fderiv]
  simp only [sub_apply, smul_apply, coordProj, ContinuousLinearMap.proj_apply, smul_eq_mul,
    hyqmomRightEigvec_apply, hyqmomEigenvaluesCons_apply, hyqmomEigenvaluesPrim_apply,
    consToPrim_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hρ.ne']; ring

private noncomputable def eigAuxWitnessDeriv (s₁ s₂ : ℝ) : StrongDual ℝ (Fin 5 → ℝ) :=
  coordProj 1 + (1 / 2 : ℝ) • coordProj 3 +
    (s₁ / (2 * Real.sqrt (3 + s₂ * Real.sqrt 6))) •
      ((-coordProj 0 - coordProj 2 + coordProj 4) + s₂ • ((1 / (2 * Real.sqrt 6)) •
        ((-2 : ℝ) • coordProj 0 + (-8 : ℝ) • coordProj 2 + (5 : ℝ) • coordProj 4)))

private lemma hasFDerivAt_eigAux_witness (s₁ s₂ : ℝ) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    HasFDerivAt (fun α ↦ α 1 + α 3 / (2 * α 2) +
        s₁ * Real.sqrt (hyqmomEigA α + s₂ * hyqmomEigB α))
      (eigAuxWitnessDeriv s₁ s₂) ![1, 0, 1, 0, 2] := by
  let α₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 2]
  have hα0 : α₀ 0 = 1 := rfl; have hα2 : α₀ 2 = 1 := rfl
  have hα3 : α₀ 3 = 0 := rfl; have hα4 : α₀ 4 = 2 := rfl
  have d0 := hasFDerivAt_coord (α := α₀) 0; have d1 := hasFDerivAt_coord (α := α₀) 1
  have d2 := hasFDerivAt_coord (α := α₀) 2; have d3 := hasFDerivAt_coord (α := α₀) 3
  have d4 := hasFDerivAt_coord (α := α₀) 4
  have hd20 : HasFDerivAt (fun α ↦ α 2 / α 0) (coordProj 2 - coordProj 0) α₀ := by
    convert hasFDerivAt_div_real d2 d0 (by simp [hα0]) using 1
    ext v; simp [coordProj, hα0, hα2]
  have hd42 : HasFDerivAt (fun α ↦ α 4 / α 2) (coordProj 4 - 2 • coordProj 2) α₀ := by
    convert hasFDerivAt_div_real d4 d2 (by simp [hα2]) using 1
    ext v; simp [coordProj, hα2, hα4]
  have hd32 : HasFDerivAt (fun α ↦ α 3 / (2 * α 2)) ((1 / 2 : ℝ) • coordProj 3) α₀ := by
    convert hasFDerivAt_div_real d3 (d2.const_mul 2) (by simp [hα2]) using 1
    ext v; simp [coordProj, hα2, hα3]
  have hA : HasFDerivAt hyqmomEigA (-coordProj 0 - coordProj 2 + coordProj 4) α₀ := by
    convert (hd20.add hd42).add (hd32.pow 2) using 1
    · ext α; simp [hyqmomEigA_def]
    · ext v; simp [coordProj, hα2, hα3]; ring
  have hd42sq : HasFDerivAt (fun α ↦ α 4 ^ 2 / α 2 ^ 2)
      ((4 : ℝ) • coordProj 4 - (8 : ℝ) • coordProj 2) α₀ := by
    convert hasFDerivAt_div_real (d4.pow 2) (d2.pow 2) (by simp [hα2]) using 1
    ext v; simp [coordProj, hα2, hα4]; ring
  have hd40 : HasFDerivAt (fun α ↦ α 4 / α 0) (coordProj 4 - 2 • coordProj 0) α₀ := by
    convert hasFDerivAt_div_real d4 d0 (by simp [hα0]) using 1
    ext v; simp [coordProj, hα0, hα4]
  have hg_val : α₀ 4 ^ 2 / α₀ 2 ^ 2 + α₀ 4 / α₀ 0 = 6 := by simp [hα0, hα2, hα4]; norm_num
  have hg : HasFDerivAt (fun α ↦ α 4 ^ 2 / α 2 ^ 2 + α 4 / α 0)
      ((-2 : ℝ) • coordProj 0 + (-8 : ℝ) • coordProj 2 + (5 : ℝ) • coordProj 4) α₀ := by
    convert hd42sq.add hd40 using 1; ext v; simp [coordProj]; ring
  have hB : HasFDerivAt hyqmomEigB ((1 / (2 * Real.sqrt 6)) •
      ((-2 : ℝ) • coordProj 0 + (-8 : ℝ) • coordProj 2 + (5 : ℝ) • coordProj 4)) α₀ := by
    convert hg.sqrt (by rw [hg_val]; norm_num) using 1
    · ext α; simp [hyqmomEigB_def]
    · rw [hg_val]
  have hrad_val : hyqmomEigA α₀ + s₂ * hyqmomEigB α₀ = 3 + s₂ * Real.sqrt 6 := by
    simp [hyqmomEigA_def, hyqmomEigB_def, hα0, hα2, hα3, hα4]; norm_num
  have hrad_ne : hyqmomEigA α₀ + s₂ * hyqmomEigB α₀ ≠ 0 := by
    rw [hrad_val]; have hlt6 : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rcases hs₂ with rfl | rfl <;> linarith [Real.sqrt_nonneg 6]
  have hrad := (hA.add (hB.const_mul s₂)).sqrt hrad_ne
  dsimp only [Pi.add_apply] at hrad; rw [hrad_val] at hrad
  convert (d1.add hd32).add (hrad.const_mul s₁) using 1
  ext v; simp [eigAuxWitnessDeriv, smul_smul]; ring

private lemma eigAuxWitnessDeriv_ne_zero (s₁ s₂ : ℝ) (hs₁ : s₁ = 1 ∨ s₁ = -1)
    (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    let lam := s₁ * Real.sqrt (3 + s₂ * Real.sqrt 6)
    eigAuxWitnessDeriv s₁ s₂ ![1, lam, lam ^ 2, lam ^ 3 - 3 * lam, lam ^ 4 - 2 * lam ^ 2 + 1] ≠
      0 := by
  intro lam
  have hlt6 : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hrad_pos : 0 < 3 + s₂ * Real.sqrt 6 := by
    rcases hs₂ with rfl | rfl <;> linarith [Real.sqrt_nonneg 6]
  have hlam_ne : lam ≠ 0 := by
    have hs := (Real.sqrt_pos.mpr hrad_pos).ne'; rcases hs₁ with rfl | rfl <;> simp [lam, hs]
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hlam2 : lam ^ 2 = 3 + s₂ * Real.sqrt 6 := by
    rw [show lam = s₁ * Real.sqrt (3 + s₂ * Real.sqrt 6) from rfl, mul_pow,
      Real.sq_sqrt hrad_pos.le]; rcases hs₁ with rfl | rfl <;> ring
  have hs1_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hsqrt_rad : s₁ / (2 * Real.sqrt (3 + s₂ * Real.sqrt 6)) = 1 / (2 * lam) := by
    have hs1_ne : s₁ ≠ 0 := by rcases hs₁ with rfl | rfl <;> norm_num
    calc s₁ / (2 * Real.sqrt (3 + s₂ * Real.sqrt 6))
        = s₁ ^ 2 / (2 * (s₁ * Real.sqrt (3 + s₂ * Real.sqrt 6))) := by field_simp [hs1_ne]
      _ = 1 / (2 * lam) := by rw [hs1_sq]
  have hval : 2 * lam * Real.sqrt 6 *
      eigAuxWitnessDeriv s₁ s₂ ![1, lam, lam ^ 2, lam ^ 3 - 3 * lam, lam ^ 4 - 2 * lam ^ 2 + 1] =
      2 * Real.sqrt 6 * (12 + 5 * s₂ * Real.sqrt 6) := by
    simp only [eigAuxWitnessDeriv, add_apply, sub_apply, neg_apply, smul_apply, coordProj,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, hsqrt_rad]
    field_simp [hlam_ne, h6_ne]; rw [hlam2]
    rcases hs₂ with rfl | rfl <;> nlinarith [h6]
  intro hzero; rw [hzero, mul_zero] at hval
  have hfac : 12 + 5 * s₂ * Real.sqrt 6 = 0 :=
    eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero h6_ne) hval.symm
  rcases hs₂ with rfl | rfl <;> nlinarith [h6]

/-- Waves 1, 2, 4, and 5 (`l ∈ {0, 1, 3, 4}`) are genuinely nonlinear at the Maxwellian
state `primToCons ![1, 0, 1, 0, 2]` (`equation_intro.tex:367`). -/
theorem hyqmom_nonlinear_waves :
    ∀ l ∈ ({0, 1, 3, 4} : Finset (Fin 5)),
      ∃ q : Fin 5 → ℝ, IsRealizableCons q ∧
        DifferentiableAt ℝ (fun y ↦ hyqmomEigenvaluesCons y l) q ∧
        fderiv ℝ (fun y ↦ hyqmomEigenvaluesCons y l) q
          (hyqmomRightEigvec (hyqmomEigenvaluesCons q l)) ≠ 0 := by
  let α₀ : Fin 5 → ℝ := ![1, 0, 1, 0, 2]; let q₀ : Fin 5 → ℝ := primToCons α₀
  have hα₀ : IsRealizablePrim α₀ := by rw [isRealizablePrim_iff]; norm_num [α₀]
  have hq₀ : IsRealizableCons q₀ := (isRealizableCons_primToCons_iff α₀).mpr hα₀
  have hρ0 : α₀ 0 ≠ 0 := by norm_num [α₀]
  have hp0 : α₀ 2 ≠ 0 := by norm_num [α₀]
  have hq0_ne : q₀ 0 ≠ 0 := by simpa [q₀, primToCons_apply] using hρ0
  have hqp_ne : pressureOfCons q₀ ≠ 0 := by
    have h2 := congrFun (consToPrim_primToCons hρ0 hp0) 2
    have h2' : pressureOfCons q₀ = α₀ 2 := by simpa [q₀, consToPrim_def] using h2
    rw [h2']; exact hp0
  have hcons_diff := differentiableAt_consToPrim hq0_ne hqp_ne
  have hinv_deriv : (fderiv ℝ consToPrim q₀).comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (hyqmomPrimToConsJac α₀))) =
      ContinuousLinearMap.id ℝ (Fin 5 → ℝ) := by
    have hcomp := hcons_diff.hasFDerivAt.comp α₀ (hasFDerivAt_primToCons hρ0 hp0)
    have hopen : IsOpen {β : Fin 5 → ℝ | β 0 ≠ 0 ∧ β 2 ≠ 0} :=
      (isOpen_ne.preimage (continuous_apply 0)).inter (isOpen_ne.preimage (continuous_apply 2))
    have hev : (fun β ↦ consToPrim (primToCons β)) =ᶠ[𝓝 α₀] id := by
      filter_upwards [hopen.mem_nhds ⟨hρ0, hp0⟩] with β hβ; exact consToPrim_primToCons hβ.1 hβ.2
    exact (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id α₀)
  have hw_map : ∀ lam : ℝ,
      (fderiv ℝ consToPrim q₀) (hyqmomRightEigvec lam) =
        ![1, lam, lam ^ 2, lam ^ 3 - 3 * lam, lam ^ 4 - 2 * lam ^ 2 + 1] := fun lam ↦ by
    set w : Fin 5 → ℝ := ![1, lam, lam ^ 2, lam ^ 3 - 3 * lam, lam ^ 4 - 2 * lam ^ 2 + 1]
    have hmul : hyqmomPrimToConsJac α₀ *ᵥ w = hyqmomRightEigvec lam := by
      ext i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
      · simp only [mulVec, dotProduct, Fin.sum_univ_five, hyqmomPrimToConsJac_apply,
          hyqmomRightEigvec_apply, α₀, w, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          Matrix.head_cons, Matrix.tail_cons]; ring
    simpa [ContinuousLinearMap.comp_apply, hmul] using DFunLike.congr_fun hinv_deriv w
  have haux : ∀ (l : Fin 5) (s₁ s₂ : ℝ), (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) →
      (∀ α, hyqmomEigenvaluesPrim α l = α 1 + α 3 / (2 * α 2) +
        s₁ * Real.sqrt (hyqmomEigA α + s₂ * hyqmomEigB α)) →
      DifferentiableAt ℝ (fun y ↦ hyqmomEigenvaluesCons y l) q₀ ∧
      fderiv ℝ (fun y ↦ hyqmomEigenvaluesCons y l) q₀
        (hyqmomRightEigvec (hyqmomEigenvaluesCons q₀ l)) ≠ 0 := by
    intro l s₁ s₂ hs₁ hs₂ hφ; let lam : ℝ := s₁ * Real.sqrt (3 + s₂ * Real.sqrt 6)
    have heigA0 : hyqmomEigA α₀ = 3 := by simp [hyqmomEigA_def, α₀]; norm_num
    have heigB0 : hyqmomEigB α₀ = Real.sqrt 6 := by simp [hyqmomEigB_def, α₀]; norm_num
    have hq_lam : hyqmomEigenvaluesCons q₀ l = lam := by
      rw [hyqmomEigenvaluesCons_primToCons hρ0 hp0, hφ α₀]; simp [α₀, heigA0, heigB0, lam]
    have hfderiv_φ : HasFDerivAt (fun α ↦ hyqmomEigenvaluesPrim α l)
        (eigAuxWitnessDeriv s₁ s₂) α₀ := (funext hφ) ▸ hasFDerivAt_eigAux_witness s₁ s₂ hs₂
    rw [show α₀ = consToPrim q₀ from (consToPrim_primToCons hρ0 hp0).symm] at hfderiv_φ
    have hcomp := hfderiv_φ.comp q₀ hcons_diff.hasFDerivAt
    rw [hq_lam]; refine ⟨hcomp.differentiableAt, ?_⟩
    rw [show (fun y ↦ hyqmomEigenvaluesCons y l) =
        (fun α ↦ hyqmomEigenvaluesPrim α l) ∘ consToPrim from rfl,
      hcomp.fderiv, ContinuousLinearMap.comp_apply, hw_map lam]
    exact eigAuxWitnessDeriv_ne_zero s₁ s₂ hs₁ hs₂
  intro l hl; refine ⟨q₀, hq₀, ?_⟩; fin_cases hl
  · exact haux 0 (-1) 1 (Or.inr rfl) (Or.inl rfl)
      (fun α ↦ by simp [hyqmomEigenvaluesPrim_apply]; ring)
  · exact haux 1 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
      (fun α ↦ by simp [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_one, sub_eq_add_neg])
  · exact haux 3 1 (-1) (Or.inl rfl) (Or.inr rfl)
      (fun α ↦ by simp [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_three, sub_eq_add_neg])
  · exact haux 4 1 1 (Or.inl rfl) (Or.inl rfl)
      (fun α ↦ by simp [hyqmomEigenvaluesPrim_apply, Matrix.cons_val_four])

end Hyperbolicity

end Papers.arxiv_2111_03709
