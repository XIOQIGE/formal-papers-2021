module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, Yimin Wei, "T product
   Tensors Part I: Inequalities", arXiv:2107.06285 (arXiv:2107.06285v2),
   https://arxiv.org/abs/2107.06285. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06285.CourantFischer
public import Papers.arxiv_2107_06285.OperatorFunctions
public import Papers.arxiv_2107_06285.TraceAnalysis

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Counterexamples for T-Product Tensor Inequalities

This module provides explicit, genuine-carrier counterexamples for each mathematical discrepancy
documented in `README.md#formalization-notes` for Shih Yu Chang and Yimin Wei, *T-product
Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_06285.counterexample_frontalSumTrace_lt_lambdaMax_exp`,
  `Papers.arxiv_2107_06285.counterexample_frontalSumTrace_not_strictConvex`:
  refute the eigenvalue Laplace transform trace bound (Lemma 12), Theorem 1.1 strict
  convexity, and Theorem 1.4 equality characterization under the literal frontal-sum trace
  (Section 2.1).
- `Papers.arxiv_2107_06285.counterexample_transpose_quadForm_neg`:
  shows the literal non-conjugate transpose quadratic form (Section 2.3) evaluates to `-1`
  over `ℂ`.
- `Papers.arxiv_2107_06285.counterexample_cor12_inv_convex_not_monotone`:
  refutes item (4) of Chansangiam's equivalence lemma (Lemma 7, Section 2.4).
- `Papers.arxiv_2107_06285.counterexample_perspective_scalar_convex_fails`:
  shows scalar convexity of `f(x) = x ^ 4` fails to imply perspective convexity (Lemma 10,
  Section 3.3), even for commuting TPD tensors.
- `Papers.arxiv_2107_06285.counterexample_eigentuple_laplace_spatial_neg_denom`,
  `Papers.arxiv_2107_06285.counterexample_footnote3_tpd_lambdaMax_exp_gt_one`,
  `Papers.arxiv_2107_06285.counterexample_vecExpOdot_not_monotone_elementwise`:
  refute the literal spatial eigentuple Laplace transform bound (Lemma 14), Footnote 3, and
  spatial monotonicity of `vecExpOdot`.
- `Papers.arxiv_2107_06285.counterexample_courant_fischer_arbitrary_subspace`:
  shows an arbitrary `k * p`-dimensional `ℂ`-subspace violates Theorem 1.8 (Sections 1.2 and 5).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### 0. Shared Private Matrix & Tensor Helpers -/

private lemma isHermitian_real_combo_mat {ι : Type*} {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a b : ℝ) : (a • A + b • B).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, hA.eq, hB.eq]

private lemma isTHermitian_real_combo {m p : ℕ} {C D : TTensor m m p}
    (hC : C.IsTHermitian) (hD : D.IsTHermitian) (a b : ℝ) : (a • C + b • D).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_add, bcirc_smul_real, bcirc_smul_real]
  exact isHermitian_real_combo_mat ((TTensor.isTHermitian_iff_bcirc C).mp hC)
    ((TTensor.isTHermitian_iff_bcirc D).mp hD) a b

private lemma isHermitian_diagonal_real {n : ℕ} (d : Fin n → ℝ) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]; congr 1; ext i; simp

private lemma posDef_diagonal_real {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal (fun i ↦ (d i : ℂ))).PosDef :=
  Matrix.posDef_diagonal_iff.mpr fun i ↦ by exact_mod_cast hd i

private lemma diag1_maxEigenvalue_eq (c : ℝ)
    (hH : (Matrix.diagonal (fun _ : Fin 1 ↦ (c : ℂ))).IsHermitian) : hH.maxEigenvalue = c := by
  have htr1 := hH.trace_eq_sum_eigenvalues
  simp only [Matrix.trace_diagonal, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton] at htr1
  have he0 : hH.eigenvalues 0 = c := Complex.ofReal_injective htr1.symm
  rw [hH.maxEigenvalue_eq_sSup_range]
  have hrange : Set.range hH.eigenvalues = {c} := by
    ext x; simp only [Set.mem_range, Fin.exists_fin_one, Set.mem_singleton_iff]; rw [he0, eq_comm]
  rw [hrange, csSup_singleton]

private lemma maxEigenvalue_congr {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by subst h; rfl

private lemma complex_norm_sq_nonneg_part (z : ℂ) : 0 ≤ (star z * z).re := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma complex_norm_sq_pos_of_ne_zero {z : ℂ} (hz : z ≠ 0) : 0 < (star z * z).re := by
  have hne : z.re ≠ 0 ∨ z.im ≠ 0 := by
    by_contra hall; push Not at hall; exact hz (Complex.ext hall.1 hall.2)
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rcases hne with hre | him
  · nlinarith [sq_pos_of_ne_zero hre, sq_nonneg z.im]
  · nlinarith [sq_nonneg z.re, sq_pos_of_ne_zero him]

/-! ### 1. Frontal-Sum Trace Discrepancies (Section 2.1 vs. Theorem 1.1, Theorem 1.4) -/

private lemma frontalSumTrace_eq_trace_fourierSlice_zero {m p : ℕ} [NeZero p]
    (C : TTensor m m p) : C.frontalSumTrace = (fourierSlice C 0).trace := by
  rw [TTensor.frontalSumTrace_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ∑ k : Fin p, C i i k = fourierSlice C 0 i i
  rw [fourierSlice_apply, vecDFT_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- **Counterexample 1a (frontal-sum trace vs. Lemma 12)**: There exists a TPD tensor
`X : TTensor 1 1 2` for which the literal frontal-sum trace `X.exp.frontalSumTrace.re` is strictly
less than `X.exp.lambdaMax`, refuting `λ_max(e^{t X}) ≤ Tr(e^{t X})` under `frontalSumTrace`. -/
theorem counterexample_frontalSumTrace_lt_lambdaMax_exp :
    ∃ (X : TTensor 1 1 2) (hX : X.IsTPD),
      X.exp.frontalSumTrace.re < X.exp.lambdaMax hX.isTHermitian.isTPD_exp.isTHermitian := by
  let M : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ :=
    ![Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ)), Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ))]
  let X : TTensor 1 1 2 := ofFourierSlice M
  have hX : X.IsTPD := (isTPD_iff_fourierSlice_posDef X).mpr fun k ↦ by
    fin_cases k
    · simp only [Fin.zero_eta, X, fourierSlice_ofFourierSlice, M, Matrix.cons_val_zero]
      exact posDef_diagonal_real (d := fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ by norm_num)
    · simp only [Fin.mk_one, X, fourierSlice_ofFourierSlice, M, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact posDef_diagonal_real (d := fun _ : Fin 1 ↦ (3 : ℝ)) (fun _ ↦ by norm_num)
  refine ⟨X, hX, ?_⟩
  have hExpH : X.exp.IsTHermitian := hX.isTHermitian.isTPD_exp.isTHermitian
  have hslice0 : fourierSlice X.exp 0 = Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp 1 : ℂ)) := by
    rw [fourierSlice_exp, fourierSlice_ofFourierSlice]
    change NormedSpace.exp (Matrix.diagonal (fun _ : Fin 1 ↦ (1 : ℂ))) = _
    rw [Matrix.exp_diagonal]; congr 1; ext; simp [← Complex.exp_eq_exp_ℂ]
  have hslice1 : fourierSlice X.exp 1 = Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp 3 : ℂ)) := by
    rw [fourierSlice_exp, fourierSlice_ofFourierSlice]
    change NormedSpace.exp (Matrix.diagonal (fun _ : Fin 1 ↦ (3 : ℂ))) = _
    rw [Matrix.exp_diagonal]; congr 1; ext; simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have htr : X.exp.frontalSumTrace.re = Real.exp 1 := by
    rw [frontalSumTrace_eq_trace_fourierSlice_zero, hslice0, Matrix.trace_diagonal]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_re]
  have hlam : Real.exp 3 ≤ X.exp.lambdaMax hExpH := by
    rw [TTensor.lambdaMax_eq_iSup_fourierSlice]
    refine le_trans ?_ (le_ciSup
      (f := fun k : Fin 2 ↦ ((isTHermitian_iff_fourierSlice X.exp).mp hExpH k).maxEigenvalue)
      (Set.Finite.bddAbove (Set.finite_range _)) (1 : Fin 2))
    rw [maxEigenvalue_congr hslice1 _ (isHermitian_diagonal_real (fun _ : Fin 1 ↦ Real.exp 3)),
      diag1_maxEigenvalue_eq]
  linarith [Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 3)]

/-- **Counterexample 1b (frontal-sum trace vs. Theorem 1.1 & Theorem 1.4)**: For the strictly
convex function `f(x) = x ^ 2`, there exist distinct Hermitian tensors `C ≠ D` in `TTensor 1 1 2`
attaining midpoint equality for `frontalSumTrace`, refuting strict convexity of
`C ↦ frontalSumTrace (f C)`. -/
theorem counterexample_frontalSumTrace_not_strictConvex :
    StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) ∧
    (∃ C D : TTensor 1 1 2, C.IsTHermitian ∧ D.IsTHermitian ∧ C ≠ D ∧
      (((1 / 2 : ℝ) • C + (1 / 2 : ℝ) • D).cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re =
        (1 / 2 : ℝ) * (C.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re +
        (1 / 2 : ℝ) * (D.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re) ∧
    ¬ StrictConvexOn ℝ {C : TTensor 1 1 2 | C.IsTHermitian}
        (fun C ↦ (C.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re) := by
  have hsc : StrictConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hdiff : 0 < a * b * (x - y) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have hid : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      rw [show b = 1 - a by linarith]; ring
    simp only [smul_eq_mul]; linarith
  let C : TTensor 1 1 2 := 0
  let D : TTensor 1 1 2 := ofFourierSlice ![0, Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ))]
  have hC : C.IsTHermitian := (isTHermitian_iff_fourierSlice C).mpr fun _ ↦ by
    simp [C, Matrix.isHermitian_zero]
  have hD : D.IsTHermitian := (isTHermitian_iff_fourierSlice D).mpr fun k ↦ by
    fin_cases k
    · simp [D, Matrix.isHermitian_zero]
    · simp only [Fin.mk_one, D, fourierSlice_ofFourierSlice, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact isHermitian_diagonal_real (fun _ : Fin 1 ↦ (2 : ℝ))
  have hCD : C ≠ D := fun h ↦ by
    have h1 := congrFun (congrFun (congrArg (fun T ↦ fourierSlice T 1) h) 0) 0
    rw [show fourierSlice C 1 = 0 from fourierSlice_zero 1 1 2 1,
      show fourierSlice D 1 = Matrix.diagonal (fun _ : Fin 1 ↦ (2 : ℂ)) by simp [D]] at h1
    simp at h1
  have hzero_tr : ∀ T : TTensor 1 1 2, T.IsTHermitian → fourierSlice T 0 = 0 →
      (T.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re = 0 := fun T hT hT0 ↦ by
    rw [frontalSumTrace_eq_trace_fourierSlice_zero, fourierSlice_cfcTensor _ hT 0, hT0]
    have hsq : cfc (fun x : ℝ ↦ x ^ 2) (0 : Matrix (Fin 1) (Fin 1) ℂ) =
        (0 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2 :=
      cfc_pow_id (R := ℝ) (a := (0 : Matrix (Fin 1) (Fin 1) ℂ)) 2
        (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_zero)
    rw [hsq, zero_pow two_ne_zero, Matrix.trace_zero, Complex.zero_re]
  have hM : ((1 / 2 : ℝ) • C + (1 / 2 : ℝ) • D).IsTHermitian :=
    isTHermitian_real_combo hC hD (1 / 2) (1 / 2)
  have hC0 : fourierSlice C 0 = 0 := fourierSlice_zero 1 1 2 0
  have hD0 : fourierSlice D 0 = 0 := by simp [D]
  have hM0 : fourierSlice ((1 / 2 : ℝ) • C + (1 / 2 : ℝ) • D) 0 = 0 := by
    rw [fourierSlice_add, fourierSlice_smul_real, fourierSlice_smul_real, hC0, hD0]; simp
  have heq : (((1 / 2 : ℝ) • C + (1 / 2 : ℝ) • D).cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re =
      (1 / 2 : ℝ) * (C.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re +
      (1 / 2 : ℝ) * (D.cfcTensor (fun x ↦ x ^ 2)).frontalSumTrace.re := by
    rw [hzero_tr _ hM hM0, hzero_tr _ hC hC0, hzero_tr _ hD hD0]; norm_num
  refine ⟨hsc, ⟨C, D, hC, hD, hCD, heq⟩, fun hstrict ↦ ?_⟩
  have hlt := hstrict.2 hC hD hCD (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt; linarith

/-! ### 2. Non-Conjugate Transpose vs. Conjugate Transpose in Quadratic Form (Section 2.3) -/

/-- **Counterexample 2 (quadratic form in Section 2.3)**: For the complex TPD identity tensor
`C = idTensor 1 1` and nonzero matrix `X = !![Complex.I]`, the literal transpose quadratic form
`Xᵀ ⋆ C ⋆ X` evaluates to `-1`, refuting positivity `F_C(X) > 0` over `ℂ`. -/
theorem counterexample_transpose_quadForm_neg :
    let C : TTensor 1 1 1 := idTensor 1 1
    let X : Matrix (Fin 1) (Fin 1) ℂ := !![Complex.I]
    C.IsTPD ∧ X ≠ 0 ∧
      tubeToVec (tprod (tprod (matToTensor X).transpose C) (matToTensor X)) 0 = -1 ∧
      ¬ fourierLT 0 (tubeToVec (tprod (tprod (matToTensor X).transpose C) (matToTensor X))) := by
  intro C X
  have hTPD : C.IsTPD := by
    rw [TTensor.isTPD_iff_bcirc]
    simpa [C] using Matrix.PosDef.one (n := Fin 1 × Fin 1) (R := ℂ)
  have hX0 : X ≠ 0 := fun h ↦ by have h00 := congrFun (congrFun h 0) 0; simp [X] at h00
  have hval : tubeToVec (tprod (tprod (matToTensor X).transpose C) (matToTensor X)) 0 = -1 := by
    rw [tubeToVec_apply, tprod_idTensor, tprod_apply]; simp [X]
  refine ⟨hTPD, hX0, hval, fun hlt ↦ ?_⟩
  have hre := ((fourierLT_iff _ _).mp hlt).2 0
  rw [vecDFT_zero, Pi.zero_apply, Complex.zero_re, vecDFT_apply] at hre
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hval] at hre
  norm_num at hre

/-! ### 3. Chansangiam's Equivalence Lemma (Lemma 7, Item (4)) -/

private lemma cfcTensor_const_mul_id1 (c : ℝ) (f : ℝ → ℝ) :
    ((c : ℝ) • idTensor 1 1).cfcTensor f = (f c : ℝ) • idTensor 1 1 := by
  have hH : ((c : ℝ) • idTensor 1 1).IsTHermitian := by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_smul_real, bcirc_idTensor]
    simpa using isHermitian_real_combo_mat Matrix.isHermitian_one Matrix.isHermitian_zero c 0
  apply bcirc_injective
  rw [bcirc_cfcTensor f hH, bcirc_smul_real, bcirc_smul_real, bcirc_idTensor]
  have hA : (c • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)).IsHermitian := by
    simpa using isHermitian_real_combo_mat Matrix.isHermitian_one Matrix.isHermitian_zero c 0
  have heig : ∀ i : Fin 1 × Fin 1, hA.eigenvalues i = c := fun i ↦ by
    have htr := hA.trace_eq_sum_eigenvalues
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_prod, Fintype.card_fin, mul_one,
      Nat.cast_one, Complex.real_smul, Fintype.sum_prod_type, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at htr
    have hi : i = (0, 0) := Prod.ext (Fin.eq_zero i.1) (Fin.eq_zero i.2)
    rw [hi]; exact Complex.ofReal_injective htr.symm
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hdiag : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ f ∘ hA.eigenvalues) =
      (f c) • (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [heig i, Complex.real_smul]
    · simp [hij]
  have hU' : (hA.eigenvectorUnitary : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) *
      star (hA.eigenvectorUnitary : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU']

private lemma spectrum_smul_idTensor_subset_Ioi {c : ℝ} (hc : 0 < c) :
    spectrum ℝ (bcirc ((c : ℝ) • idTensor 1 1)) ⊆ Set.Ioi 0 := by
  have hpd : (bcirc ((c : ℝ) • idTensor 1 1)).PosDef := by
    rw [bcirc_smul_real, bcirc_idTensor]; exact Matrix.PosDef.one.smul hc
  rw [hpd.isHermitian.spectrum_real_eq_range_eigenvalues, Set.range_subset_iff]
  exact hpd.isHermitian.posDef_iff_eigenvalues_pos.mp hpd

private lemma smul_idTensor_le_iff (a b : ℝ) :
    (a : ℝ) • idTensor 1 1 ≤ (b : ℝ) • idTensor 1 1 ↔ a ≤ b := by
  rw [le_iff_bcirc_le, bcirc_smul_real, bcirc_smul_real, bcirc_idTensor, Matrix.le_iff,
    ← sub_smul]
  refine ⟨fun h ↦ ?_, fun hab ↦ Matrix.PosSemidef.one.smul (sub_nonneg.mpr hab)⟩
  have hq := (Complex.nonneg_iff.mp
    (h.dotProduct_mulVec_nonneg (fun _ : Fin 1 × Fin 1 ↦ (1 : ℂ)))).1
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type,
    Pi.star_apply, Pi.smul_apply, Complex.real_smul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, star_one, one_mul, mul_one, Complex.ofReal_re] at hq
  linarith

/-- **Counterexample 3 (Lemma 7, Item (4))**: For `f(x) = x⁻¹` on
`(0, ∞)`, `f` is positive and `x ↦ (f x)⁻¹ = x` is T-product tensor convex, yet `f` is neither
T-product tensor monotone nor T-product tensor concave. -/
theorem counterexample_cor12_inv_convex_not_monotone :
    let f : ℝ → ℝ := fun x ↦ x⁻¹
    (∀ x > 0, 0 < f x) ∧
    IsTTensorConvexOn (Set.Ioi 0) (fun x ↦ (f x)⁻¹) ∧
    ¬ IsTTensorMonotoneOn (Set.Ioi 0) f ∧
    ¬ IsTTensorConcaveOn (Set.Ioi 0) f := by
  intro f
  have hsmulH : ∀ c : ℝ, ((c : ℝ) • idTensor 1 1).IsTHermitian := fun c ↦ by
    rw [TTensor.isTHermitian_iff_bcirc, bcirc_smul_real, bcirc_idTensor]
    simpa using isHermitian_real_combo_mat Matrix.isHermitian_one Matrix.isHermitian_zero c 0
  refine ⟨fun _ hx ↦ inv_pos.mpr hx, ?_, ?_, ?_⟩
  · rw [isTTensorConvexOn_def]
    intro m p _ C D hC hD _ _ t _ _
    have hid_fun : (fun x : ℝ ↦ (f x)⁻¹) = id := funext inv_inv
    have hcfc_id : ∀ {T : TTensor m m p}, T.IsTHermitian → T.cfcTensor id = T := fun {T} hT ↦
      bcirc_injective <| by
        rw [bcirc_cfcTensor id hT]
        exact cfc_id ℝ (bcirc T)
          (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp ((TTensor.isTHermitian_iff_bcirc T).mp hT))
    rw [hid_fun, hcfc_id (isTHermitian_real_combo hC hD t (1 - t)), hcfc_id hC, hcfc_id hD]
  · intro hmono
    rw [isTTensorMonotoneOn_def] at hmono
    have hle := hmono 1 1 ((1 : ℝ) • idTensor 1 1) ((2 : ℝ) • idTensor 1 1)
      (hsmulH 1) (hsmulH 2) (spectrum_smul_idTensor_subset_Ioi (by norm_num))
      (spectrum_smul_idTensor_subset_Ioi (by norm_num))
      ((smul_idTensor_le_iff 1 2).mpr (by norm_num))
    rw [cfcTensor_const_mul_id1, cfcTensor_const_mul_id1, smul_idTensor_le_iff] at hle
    norm_num [f] at hle
  · intro hconc
    rw [isTTensorConcaveOn_iff] at hconc
    have hle := hconc 1 1 ((1 : ℝ) • idTensor 1 1) ((3 : ℝ) • idTensor 1 1)
      (hsmulH 1) (hsmulH 3) (spectrum_smul_idTensor_subset_Ioi (by norm_num))
      (spectrum_smul_idTensor_subset_Ioi (by norm_num)) (1 / 2 : ℝ) (by norm_num) (by norm_num)
    have hmid : (1 / 2 : ℝ) • ((1 : ℝ) • idTensor 1 1) +
        (1 - 1 / 2 : ℝ) • ((3 : ℝ) • idTensor 1 1) = (2 : ℝ) • idTensor 1 1 := by
      rw [smul_smul, smul_smul, ← add_smul]; norm_num
    rw [hmid, cfcTensor_const_mul_id1, cfcTensor_const_mul_id1, cfcTensor_const_mul_id1,
      smul_smul, smul_smul, ← add_smul, smul_idTensor_le_iff] at hle
    norm_num [f] at hle

/-! ### 4. Perspective Function Lemma (Lemma 10, Scalar vs. Operator Convexity) -/

private lemma convexOn_pow_four : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x ^ 4) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have h1 : (a * x + b * y) ^ 2 ≤ a * x ^ 2 + b * y ^ 2 := by
    have : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by rw [hb']; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  have h2 : (a * x ^ 2 + b * y ^ 2) ^ 2 ≤ a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 := by
    have : a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 - (a * x ^ 2 + b * y ^ 2) ^ 2 =
        a * b * (x ^ 2 - y ^ 2) ^ 2 := by rw [hb']; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x ^ 2 - y ^ 2))]
  calc (a * x + b * y) ^ 4 = ((a * x + b * y) ^ 2) ^ 2 := by ring
    _ ≤ (a * x ^ 2 + b * y ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ ≤ a * (x ^ 2) ^ 2 + b * (y ^ 2) ^ 2 := h2
    _ = a * x ^ 4 + b * y ^ 4 := by ring

private lemma mat2_pow_four (M : Matrix (Fin 2) (Fin 2) ℂ) : M ^ 4 = (M * M) * (M * M) := by
  rw [pow_succ, pow_succ, pow_succ, pow_one, Matrix.mul_assoc]

/-- **Counterexample 4 (Lemma 10)**: Scalar convexity of `f(x) = x ^ 4` on `ℝ` does
not imply T-product perspective convexity, even for commuting TPD tensors in `TTensor 2 2 1` with
`Y₁ = Y₂ = idTensor 2 1`. -/
theorem counterexample_perspective_scalar_convex_fails :
    let f : ℝ → ℝ := fun x ↦ x ^ 4
    ConvexOn ℝ Set.univ f ∧
    ∃ (X₁ X₂ Y₁ Y₂ : TTensor 2 2 1) (t : ℝ),
      X₁.IsTPD ∧ X₂.IsTPD ∧ Y₁.IsTPD ∧ Y₂.IsTPD ∧
      0 < t ∧ t < 1 ∧
      let X := t • X₁ + (1 - t) • X₂
      let Y := t • Y₁ + (1 - t) • Y₂
      tprod X₁ Y₁ = tprod Y₁ X₁ ∧ tprod X₂ Y₂ = tprod Y₂ X₂ ∧ tprod X Y = tprod Y X ∧
      Y₁ = idTensor 2 1 ∧ Y₂ = idTensor 2 1 ∧ Y = idTensor 2 1 ∧
      ¬ (X.cfcTensor f ≤ t • X₁.cfcTensor f + (1 - t) • X₂.cfcTensor f) := by
  intro f
  refine ⟨convexOn_pow_four, ?_⟩
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ := !![4, 2; 2, 4]
  let X₁ : TTensor 2 2 1 := ofFourierSlice ![A₁]
  let X₂ : TTensor 2 2 1 := ofFourierSlice ![A₂]
  have hA₁_pd : A₁.PosDef := by
    have hdiag : A₁ = Matrix.diagonal (fun i : Fin 2 ↦ ((![1, 3] i : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁]
    rw [hdiag]; exact posDef_diagonal_real (d := ![1, 3]) (fun i ↦ by fin_cases i <;> norm_num)
  have hA₂_pd : A₂.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂], fun v hv ↦ ?_⟩
    have hq : star v ⬝ᵥ A₂ *ᵥ v = 2 * (star (v 0 + v 1) * (v 0 + v 1)) +
        2 * (star (v 0) * v 0) + 2 * (star (v 1) * v 1) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A₂]; ring
    rw [hq, Complex.pos_iff]
    refine ⟨?_, by simp [Complex.mul_im]; ring⟩
    have h2re : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z ↦ by rw [Complex.mul_re]; simp
    rw [Complex.add_re, Complex.add_re, h2re, h2re, h2re]
    have hs := complex_norm_sq_nonneg_part (v 0 + v 1)
    have h0 := complex_norm_sq_nonneg_part (v 0)
    have h1 := complex_norm_sq_nonneg_part (v 1)
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1' ↦ hv (by ext i; fin_cases i <;> assumption)
      linarith [complex_norm_sq_pos_of_ne_zero hv1]
    · linarith [complex_norm_sq_pos_of_ne_zero hv0]
  have hX₁ : X₁.IsTPD := (isTPD_iff_fourierSlice_posDef X₁).mpr fun k ↦ by
    fin_cases k; simpa [X₁] using hA₁_pd
  have hX₂ : X₂.IsTPD := (isTPD_iff_fourierSlice_posDef X₂).mpr fun k ↦ by
    fin_cases k; simpa [X₂] using hA₂_pd
  have hY : (idTensor 2 1).IsTPD := by
    rw [TTensor.isTPD_iff_bcirc, bcirc_idTensor]; exact Matrix.PosDef.one
  have hYmid : (1 / 2 : ℝ) • idTensor 2 1 + (1 - 1 / 2 : ℝ) • idTensor 2 1 = idTensor 2 1 := by
    rw [← add_smul]; norm_num
  refine ⟨X₁, X₂, idTensor 2 1, idTensor 2 1, 1 / 2, hX₁, hX₂, hY, hY, by norm_num, by norm_num,
    by simp, by simp, by rw [hYmid]; simp, rfl, rfl, hYmid, fun hle ↦ ?_⟩
  have hXH : ((1 / 2 : ℝ) • X₁ + (1 - 1 / 2 : ℝ) • X₂).IsTHermitian :=
    isTHermitian_real_combo hX₁.isTHermitian hX₂.isTHermitian (1 / 2) (1 - 1 / 2)
  have hslice_le := le_iff_fourierSlice_le.mp hle 0
  rw [fourierSlice_add, fourierSlice_smul_real, fourierSlice_smul_real,
    fourierSlice_cfcTensor f hXH 0, fourierSlice_cfcTensor f hX₁.isTHermitian 0,
    fourierSlice_cfcTensor f hX₂.isTHermitian 0, fourierSlice_add, fourierSlice_smul_real,
    fourierSlice_smul_real, show fourierSlice X₁ 0 = A₁ by simp [X₁],
    show fourierSlice X₂ 0 = A₂ by simp [X₂]] at hslice_le
  let A : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℝ) • A₁ + (1 - 1 / 2 : ℝ) • A₂
  have hAh : A.IsHermitian :=
    isHermitian_real_combo_mat hA₁_pd.isHermitian hA₂_pd.isHermitian (1 / 2) (1 - 1 / 2)
  have hcfc_pow : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ}, M.IsHermitian → cfc f M = M ^ 4 :=
    fun {M} hM ↦ cfc_pow_id (R := ℝ) (a := M) 4 (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hM)
  rw [hcfc_pow hAh, hcfc_pow hA₁_pd.isHermitian, hcfc_pow hA₂_pd.isHermitian, Matrix.le_iff]
    at hslice_le
  have hA_eq : A = !![5 / 2, 1; 1, 7 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, A₁, A₂, Complex.real_smul] <;> norm_num
  have hA1_4 : A₁ ^ 4 = !![1, 0; 0, 81] := by
    rw [mat2_pow_four, show A₁ * A₁ = !![1, 0; 0, 9] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, Matrix.mul_apply, Fin.sum_univ_two];
        norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hA2_4 : A₂ ^ 4 = !![656, 640; 640, 656] := by
    rw [mat2_pow_four, show A₂ * A₂ = !![20, 16; 16, 20] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₂, Matrix.mul_apply, Fin.sum_univ_two] <;>
        norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hA_4 : A ^ 4 = !![1417 / 16, 123; 123, 3385 / 16] := by
    rw [hA_eq, mat2_pow_four,
      show (!![(5 / 2 : ℂ), 1; 1, 7 / 2]) * !![5 / 2, 1; 1, 7 / 2] = !![29 / 4, 6; 6, 53 / 4] by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          norm_num]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  let v : Fin 2 → ℂ := ![-4, 5]
  have hq := (Complex.nonneg_iff.mp (hslice_le.dotProduct_mulVec_nonneg v)).1
  have hval : (star v ⬝ᵥ (((1 / 2 : ℝ) • A₁ ^ 4 + (1 - 1 / 2 : ℝ) • A₂ ^ 4 - A ^ 4) *ᵥ v)).re =
      -1881 / 16 := by
    rw [hA1_4, hA2_4, hA_4]
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.real_smul]; norm_num
  linarith

/-! ### 5. Eigentuple Laplace Transform Discrepancies, Footnote 3, and `vecExpOdot` -/

private lemma vecDFT_fin2_apply (u : Fin 2 → ℂ) :
    vecDFT u 0 = u 0 + u 1 ∧ vecDFT u 1 = u 0 - u 1 := by
  constructor
  · rw [vecDFT_apply, Fin.sum_univ_two]; simp
  · rw [vecDFT_apply, Fin.sum_univ_two]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      Fin.val_one, Nat.cast_one]
    have harg : -2 * (Real.pi : ℂ) * Complex.I / (2 : ℕ) = -(Real.pi * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

private lemma vecExpOdot_fin2_zero_real (c : ℝ) :
    vecExpOdot (![0, (c : ℂ)] : Fin 2 → ℂ) 0 = (Real.cosh c : ℂ) ∧
    vecExpOdot (![0, (c : ℂ)] : Fin 2 → ℂ) 1 = (Real.sinh c : ℂ) := by
  let u : Fin 2 → ℂ := ![0, (c : ℂ)]
  have hu := vecDFT_fin2_apply u
  have he := vecDFT_fin2_apply (vecExpOdot u)
  have he0 : vecExpOdot u 0 + vecExpOdot u 1 = Complex.exp (c : ℂ) := by
    rw [← he.1, vecDFT_vecExpOdot, show vecDFT u 0 = c by simpa [u] using hu.1]
  have he1 : vecExpOdot u 0 - vecExpOdot u 1 = Complex.exp (-(c : ℂ)) := by
    rw [← he.2, vecDFT_vecExpOdot, show vecDFT u 1 = -c by simpa [u] using hu.2]
  have h0 : vecExpOdot u 0 = (Complex.exp (c : ℂ) + Complex.exp (-(c : ℂ))) / 2 := by
    linear_combination (1 / 2 : ℂ) * he0 + (1 / 2 : ℂ) * he1
  have h1 : vecExpOdot u 1 = (Complex.exp (c : ℂ) - Complex.exp (-(c : ℂ))) / 2 := by
    linear_combination (1 / 2 : ℂ) * he0 - (1 / 2 : ℂ) * he1
  rw [h0, h1, Real.cosh_eq, Real.sinh_eq]; push_cast; simp

/-- **Counterexample 5a (Lemma 14, eigentuple Laplace transform)**: For the
deterministic TPD tensor `X = (1/10) • idTensor 1 2`, `t = 1` satisfies
the Lemma 14 trace hypothesis (Section 4.1) and `b = ![0, -1]` satisfies
`elementwiseLE b (X.dMax hX.isTHermitian)`, yet the spatial denominator
`(vecExpOdot ((1 : ℝ) • b) 1).re = -Real.sinh 1 < 0`, making the literal spatial ratio negative
and strictly less than `1`. -/
theorem counterexample_eigentuple_laplace_spatial_neg_denom :
    ∃ (X : TTensor 1 1 2) (hX : X.IsTPD) (b : Fin 2 → ℂ) (t : ℝ),
      0 < t ∧
      (∀ (htH : (t • X).exp.IsTHermitian),
        (1 / 2 : ℝ) * ((t • X).exp.lambdaMax htH) ^ 2 + 1 - 1 / 2 ≤ (t • X).exp.trace.re) ∧
      elementwiseLE b (X.dMax hX.isTHermitian) ∧
      (vecExpOdot (t • b) 1).re = -Real.sinh 1 ∧
      (vecExpOdot (t • b) 1).re < 0 ∧
      (t • X).exp.trace.re / (vecExpOdot (t • b) 1).re < 0 := by
  let X : TTensor 1 1 2 := (1 / 10 : ℝ) • idTensor 1 2
  have hX : X.IsTPD := by
    rw [TTensor.isTPD_iff_bcirc, bcirc_smul_real, bcirc_idTensor]
    exact Matrix.PosDef.one.smul (by norm_num)
  let b : Fin 2 → ℂ := ![0, -1]
  have hslice_exp : ∀ k : Fin 2,
      fourierSlice X.exp k = Matrix.diagonal (fun _ : Fin 1 ↦ (Real.exp (1 / 10) : ℂ)) := fun k ↦ by
    rw [fourierSlice_exp, fourierSlice_smul_real, fourierSlice_idTensor,
      show (1 / 10 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
        Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 10 : ℝ) : ℂ)) by
          ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Complex.real_smul],
      Matrix.exp_diagonal]
    congr 1; ext; simp [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have htr : X.exp.trace.re = 2 * Real.exp (1 / 10) := by
    rw [trace_eq_sum_trace_fourierSlice, Fin.sum_univ_two, hslice_exp 0, hslice_exp 1,
      Matrix.trace_diagonal]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.add_re,
      Complex.ofReal_re]; ring
  have h1b : (1 : ℝ) • b = ![0, ((-1 : ℝ) : ℂ)] := by ext k; fin_cases k <;> simp [b]
  have hden_eq : (vecExpOdot ((1 : ℝ) • b) 1).re = -Real.sinh 1 := by
    rw [h1b, (vecExpOdot_fin2_zero_real (-1)).2, Real.sinh_neg, Complex.ofReal_re]
  have hsinh_pos : 0 < Real.sinh 1 := by
    rw [Real.sinh_eq, Real.exp_neg]
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [(inv_lt_one₀ (Real.exp_pos 1)).mpr he1]
  have hden_neg : (vecExpOdot ((1 : ℝ) • b) 1).re < 0 := by rw [hden_eq]; linarith
  refine ⟨X, hX, b, 1, by norm_num, ?_, ?_, hden_eq, hden_neg,
    div_neg_of_pos_of_neg (by rw [one_smul, htr]; linarith [Real.exp_pos (1 / 10)]) hden_neg⟩
  · rw [one_smul]
    intro htH
    have hlam : X.exp.lambdaMax htH = Real.exp (1 / 10) := by
      rw [TTensor.lambdaMax_eq_iSup_fourierSlice]
      simp_rw [show ∀ k : Fin 2,
        ((isTHermitian_iff_fourierSlice X.exp).mp htH k).maxEigenvalue = Real.exp (1 / 10) from
        fun k ↦ by
          rw [maxEigenvalue_congr (hslice_exp k) _
            (isHermitian_diagonal_real (fun _ : Fin 1 ↦ Real.exp (1 / 10))),
            diag1_maxEigenvalue_eq]]
      exact ciSup_const
    rw [htr, hlam]
    have hu1 : (1 : ℝ) ≤ Real.exp (1 / 10) := Real.one_le_exp (by norm_num)
    have hneg := Real.add_one_le_exp (-(1 / 10 : ℝ))
    rw [Real.exp_neg] at hneg
    have hmul := mul_le_mul_of_nonneg_right hneg (Real.exp_pos (1 / 10)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 10)).ne'] at hmul
    nlinarith
  · have hdmax : X.dMax hX.isTHermitian = ((1 / 10 : ℝ) : ℂ) • vecUnit 2 := by
      apply vecDFT_injective 2; ext k
      rw [vecDFT_dMax, vecDFT_smul, Pi.smul_apply, smul_eq_mul, vecDFT_vecUnit, Pi.one_apply,
        mul_one]
      congr 1
      have hfs : fourierSlice X k = Matrix.diagonal (fun _ : Fin 1 ↦ ((1 / 10 : ℝ) : ℂ)) := by
        rw [fourierSlice_smul_real, fourierSlice_idTensor]
        ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [Complex.real_smul]
      rw [maxEigenvalue_congr hfs _ (isHermitian_diagonal_real (fun _ : Fin 1 ↦ (1 / 10 : ℝ))),
        diag1_maxEigenvalue_eq]
    rw [hdmax, elementwiseLE_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> simp [b, vecUnit_apply]

/-- **Counterexample 5b (Footnote 3)**: For every `[NeZero m] [NeZero p]`, every TPD tensor
`X : TTensor m m p`, and every `t > 0`, `1 < (t • X).exp.lambdaMax`, refuting the claim that a
TPD tensor can be scaled so that `λ_max(e^{t X}) = 1`. -/
theorem counterexample_footnote3_tpd_lambdaMax_exp_gt_one {m p : ℕ} [NeZero m] [NeZero p]
    {X : TTensor m m p} (hX : X.IsTPD) {t : ℝ} (ht : 0 < t) :
    1 < (t • X).exp.lambdaMax
      (((TTensor.isTPD_iff_bcirc (t • X)).mpr
        (by rw [bcirc_smul_real]; exact ((TTensor.isTPD_iff_bcirc X).mp hX).smul ht)).isTHermitian
          |>.isTPD_exp.isTHermitian) := by
  have htX_pd : (t • X).IsTPD := (TTensor.isTPD_iff_bcirc (t • X)).mpr
    (by rw [bcirc_smul_real]; exact ((TTensor.isTPD_iff_bcirc X).mp hX).smul ht)
  have hExpH : (t • X).exp.IsTHermitian := htX_pd.isTHermitian.isTPD_exp.isTHermitian
  have hpsd_diff : (bcirc (t • X).exp - bcirc (idTensor m p + t • X)).PosSemidef :=
    Matrix.le_iff.mp (le_iff_bcirc_le.mp (idTensor_add_le_exp htX_pd.isTHermitian))
  let e : EuclideanSpace ℂ (Fin p × Fin m) := EuclideanSpace.single (0, 0) (1 : ℂ)
  have he1 : ‖e‖ = 1 := by simp [e]
  have he0 : e.ofLp ≠ 0 := fun h ↦ by have h0 := congrFun h (0, 0); simp [e] at h0
  have hpos_tX : 0 < (star e.ofLp ⬝ᵥ bcirc (t • X) *ᵥ e.ofLp).re :=
    (Complex.pos_iff.mp (((TTensor.isTPD_iff_bcirc _).mp htX_pd).dotProduct_mulVec_pos he0)).1
  have hnn_diff : 0 ≤ (star e.ofLp ⬝ᵥ
      (bcirc (t • X).exp - bcirc (idTensor m p + t • X)) *ᵥ e.ofLp).re :=
    (Complex.nonneg_iff.mp (hpsd_diff.dotProduct_mulVec_nonneg e.ofLp)).1
  have hsplit : (star e.ofLp ⬝ᵥ
      (bcirc (t • X).exp - bcirc (idTensor m p + t • X)) *ᵥ e.ofLp).re =
      (star e.ofLp ⬝ᵥ bcirc (t • X).exp *ᵥ e.ofLp).re -
      (1 + (star e.ofLp ⬝ᵥ bcirc (t • X) *ᵥ e.ofLp).re) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, bcirc_add, bcirc_idTensor,
      Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
    have hnorm : star e.ofLp ⬝ᵥ e.ofLp = 1 := by
      have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) e
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, he1] at h; simpa using h
    rw [hnorm, Complex.one_re]
  have hmax :=
    ((TTensor.isTHermitian_iff_bcirc (t • X).exp).mp hExpH).re_inner_le_maxEigenvalue_mul_norm_sq e
  have hre : RCLike.re ⟪e, (bcirc (t • X).exp).toEuclideanLin e⟫_ℂ =
      (star e.ofLp ⬝ᵥ bcirc (t • X).exp *ᵥ e.ofLp).re := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  rw [hre, he1, one_pow, mul_one] at hmax
  rw [TTensor.lambdaMax_def]; linarith

/-- **Counterexample 5c (non-monotonicity of `vecExpOdot`)**: For `p = 2`, `u = ![0, -2]` and
`v = ![0, -1]` satisfy `elementwiseLE u v`, yet `(vecExpOdot u 0).re = Real.cosh 2 > Real.cosh 1 =
(vecExpOdot v 0).re`, so `¬ elementwiseLE (vecExpOdot u) (vecExpOdot v)`. -/
theorem counterexample_vecExpOdot_not_monotone_elementwise :
    ∃ u v : Fin 2 → ℂ, elementwiseLE u v ∧ ¬ elementwiseLE (vecExpOdot u) (vecExpOdot v) := by
  let u : Fin 2 → ℂ := ![0, ((-2 : ℝ) : ℂ)]
  let v : Fin 2 → ℂ := ![0, ((-1 : ℝ) : ℂ)]
  refine ⟨u, v, ?_, fun hle ↦ ?_⟩
  · rw [elementwiseLE_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> simp [u, v]
  · have h0 := ((elementwiseLE_iff _ _).mp hle).2 0
    rw [(vecExpOdot_fin2_zero_real (-2)).1, (vecExpOdot_fin2_zero_real (-1)).1,
      Complex.ofReal_re, Complex.ofReal_re, Real.cosh_neg, Real.cosh_neg] at h0
    rw [Real.cosh_eq, Real.cosh_eq] at h0
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hneg1 : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    have hneg2 : Real.exp (-2) = (Real.exp 1)⁻¹ * (Real.exp 1)⁻¹ := by
      rw [← mul_inv, ← h2, Real.exp_neg]
    rw [h2, hneg1, hneg2] at h0
    have hinv : (Real.exp 1)⁻¹ < 1 := (inv_lt_one₀ hpos).mpr he1
    have hinv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr hpos
    have hmul_inv : Real.exp 1 * (Real.exp 1)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    nlinarith

/-! ### 6. Courant–Fischer Theorem 1.8 over Arbitrary `k * p`-Dimensional Subspaces -/

private def coordZeroSubmodule (j : Fin 3) : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {v : Fin 3 → ℂ | v j = 0}
  add_mem' := fun {a b} ha hb ↦ show a j + b j = 0 by
    rw [show a j = 0 from ha, show b j = 0 from hb, add_zero]
  zero_mem' := rfl
  smul_mem' := fun c {a} ha ↦ show c * a j = 0 by rw [show a j = 0 from ha, mul_zero]

private lemma finrank_coordZeroSubmodule (j₀ j₁ j₂ : Fin 3)
    (heq : ∀ i : Fin 3, i = j₀ ∨ i = j₁ ∨ i = j₂)
    (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂) :
    Module.finrank ℂ (coordZeroSubmodule j₂) = 2 := by
  let e : coordZeroSubmodule j₂ ≃ₗ[ℂ] (Fin 2 → ℂ) :=
    { toFun := fun v ↦ ![v.1 j₀, v.1 j₁]
      invFun := fun w ↦ ⟨fun i ↦ if i = j₀ then w 0 else if i = j₁ then w 1 else 0, by
        change (if j₂ = j₀ then w 0 else if j₂ = j₁ then w 1 else 0) = 0
        simp [h02.symm, h12.symm]⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        rcases heq i with rfl | rfl | rfl
        · simp
        · simp [h01.symm]
        · simp only [h02.symm, ↓reduceIte, h12.symm]; exact v.2.symm
      right_inv := fun w ↦ funext fun k ↦ by fin_cases k <;> simp [h01.symm]
      map_add' := fun _ _ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun _ _ ↦ by ext k; fin_cases k <;> simp }
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

private def axisZeroSubmodule : Submodule ℂ (Fin 3 → ℂ) where
  carrier := {v : Fin 3 → ℂ | v 1 = 0 ∧ v 2 = 0}
  add_mem' := fun {a b} ⟨h1, h2⟩ ⟨h3, h4⟩ ↦
    ⟨show a 1 + b 1 = 0 by rw [h1, h3, add_zero], show a 2 + b 2 = 0 by rw [h2, h4, add_zero]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c {a} ⟨h1, h2⟩ ↦
    ⟨show c * a 1 = 0 by rw [h1, mul_zero], show c * a 2 = 0 by rw [h2, mul_zero]⟩

private lemma finrank_axisZeroSubmodule : Module.finrank ℂ axisZeroSubmodule = 1 := by
  let e : axisZeroSubmodule ≃ₗ[ℂ] ℂ :=
    { toFun := fun v ↦ v.1 0
      invFun := fun c ↦ ⟨![c, 0, 0], ⟨rfl, rfl⟩⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        fin_cases i
        · rfl
        · exact v.2.1.symm
        · exact v.2.2.symm
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearEquiv.finrank_eq e, Module.finrank_self]

private lemma fin3_dotProduct_self (v : Fin 3 → ℂ) :
    star v ⬝ᵥ v =
      (((star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three, Complex.mul_im]; ring

private lemma fin3_dotProduct_diag1051 (v : Fin 3 → ℂ) :
    star v ⬝ᵥ Matrix.diagonal (fun i : Fin 3 ↦ ((![10, 5, 1] i : ℝ) : ℂ)) *ᵥ v =
      (((10 * (star (v 0) * v 0).re + 5 * (star (v 1) * v 1).re +
        (star (v 2) * v 2).re : ℝ)) : ℂ) := by
  apply Complex.ext
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
  · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Complex.mul_im]; ring

private lemma fin3_norm_sq_pos {v : Fin 3 → ℂ} (hv : v ≠ 0) :
    0 < (star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re := by
  have h0 := complex_norm_sq_nonneg_part (v 0)
  have h1 := complex_norm_sq_nonneg_part (v 1)
  have h2 := complex_norm_sq_nonneg_part (v 2)
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · have hv2 : v 2 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i <;> assumption)
      linarith [complex_norm_sq_pos_of_ne_zero hv2]
    · linarith [complex_norm_sq_pos_of_ne_zero hv1]
  · linarith [complex_norm_sq_pos_of_ne_zero hv0]

/-- **Counterexample 6 (Theorem 1.8, Section 5)**: For `m = 3, p = 2, k = 1` (so `(k + 1) * p = 4`),
the TPD tensor `A` with both Fourier slices `diag(10, 5, 1)` has second eigentuple identically `5`
in Fourier space, yet the `4`-dimensional `ℂ`-subspace `S` with `l = 0` Fourier column in
`span {e_0}` and `l = 1` Fourier column arbitrary contains invertible matrices and forces
`(vecDFT (A.rayleighQuotient X) 0).re = 10 > 5` for every invertible `X ∈ S`. -/
theorem counterexample_courant_fischer_arbitrary_subspace :
    ∃ (A : TTensor 3 3 2) (hA : A.IsTPD) (S : Submodule ℂ (Matrix (Fin 3) (Fin 2) ℂ)),
      Module.finrank ℂ S = 4 ∧
      (∀ l : Fin 2, vecDFT (A.eigentuple hA.isTHermitian ⟨1, by decide⟩) l = 5) ∧
      (∃ X ∈ S, IsVecInvertible (quadForm (idTensor 3 2) X)) ∧
      (∀ X ∈ S, IsVecInvertible (quadForm (idTensor 3 2) X) →
        (vecDFT (A.rayleighQuotient X) 0).re = 10 ∧
        (vecDFT (A.eigentuple hA.isTHermitian ⟨1, by decide⟩) 0).re = 5 ∧
        ¬ fourierLE (A.rayleighQuotient X) (A.eigentuple hA.isTHermitian ⟨1, by decide⟩)) := by
  let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal (fun i : Fin 3 ↦ ((![10, 5, 1] i : ℝ) : ℂ))
  let A : TTensor 3 3 2 := ofFourierSlice fun _ : Fin 2 ↦ D
  have hA : A.IsTPD := (isTPD_iff_fourierSlice_posDef A).mpr fun l ↦ by
    rw [fourierSlice_ofFourierSlice]
    exact posDef_diagonal_real (d := ![10, 5, 1]) (fun i ↦ by fin_cases i <;> norm_num)
  have hAH : A.IsTHermitian := hA.isTHermitian
  let Sslices : Fin 2 → Submodule ℂ (Fin 3 → ℂ) := fun l ↦ if l = 0 then axisZeroSubmodule else ⊤
  let S : Submodule ℂ (Matrix (Fin 3) (Fin 2) ℂ) := fourierSliceSubspace Sslices
  have hSdim : Module.finrank ℂ S = 4 := by
    rw [finrank_fourierSliceSubspace, Fin.sum_univ_two,
      show Module.finrank ℂ (Sslices 0) = 1 by simpa [Sslices] using finrank_axisZeroSubmodule,
      show Module.finrank ℂ (Sslices 1) = 3 by simp [Sslices, show (1 : Fin 2) ≠ 0 by decide]]
  have heig5 : ∀ l : Fin 2, vecDFT (A.eigentuple hAH ⟨1, by decide⟩) l = 5 := by
    obtain ⟨X₁, hX₁S, hX₁inv, hX₁le⟩ :=
      (courant_fischer_upper_bound_forall_subspace A hAH ⟨1, by decide⟩
        (fun _ ↦ coordZeroSubmodule 2) fun _ ↦ finrank_coordZeroSubmodule 0 1 2
          (fun i ↦ by fin_cases i <;> simp) (by decide) (by decide) (by decide)).1
    obtain ⟨X₂, hX₂T, hX₂inv, hX₂ge⟩ :=
      (courant_fischer_min_max_lower_bound_forall_subspace A hAH ⟨1, by decide⟩
        (fun _ ↦ coordZeroSubmodule 0) fun _ ↦ finrank_coordZeroSubmodule 1 2 0
          (fun i ↦ by fin_cases i <;> simp) (by decide) (by decide) (by decide)).1
    intro l
    have hre_ge : 5 ≤ (vecDFT (A.eigentuple hAH ⟨1, by decide⟩) l).re := by
      have h1 := ((fourierLE_iff _ _).mp hX₁le).2 l
      rw [vecDFT_rayleighQuotient A hX₁inv l, fourierSlice_ofFourierSlice, fin3_dotProduct_diag1051,
        fin3_dotProduct_self, ← Complex.ofReal_div, Complex.ofReal_re] at h1
      set v := fourierCol X₁ l
      have hv2 : v 2 = 0 := (mem_fourierSliceSubspace_iff _ _).mp hX₁S l
      have hpos : 0 < (star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re :=
        fin3_norm_sq_pos ((isVecInvertible_quadForm_idTensor_iff X₁).mp hX₁inv l)
      have h5 : 5 ≤ (10 * (star (v 0) * v 0).re + 5 * (star (v 1) * v 1).re +
          (star (v 2) * v 2).re) /
          ((star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re) := by
        rw [le_div_iff₀ hpos, hv2]
        simp only [star_zero, mul_zero, Complex.zero_re, add_zero]
        linarith [complex_norm_sq_nonneg_part (v 0)]
      exact h5.trans h1
    have hre_le : (vecDFT (A.eigentuple hAH ⟨1, by decide⟩) l).re ≤ 5 := by
      have h2 := ((fourierLE_iff _ _).mp hX₂ge).2 l
      rw [vecDFT_rayleighQuotient A hX₂inv l, fourierSlice_ofFourierSlice, fin3_dotProduct_diag1051,
        fin3_dotProduct_self, ← Complex.ofReal_div, Complex.ofReal_re] at h2
      set v := fourierCol X₂ l
      have hv0 : v 0 = 0 := (mem_fourierSliceSubspace_iff _ _).mp hX₂T l
      have hpos : 0 < (star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re :=
        fin3_norm_sq_pos ((isVecInvertible_quadForm_idTensor_iff X₂).mp hX₂inv l)
      have h5 : (10 * (star (v 0) * v 0).re + 5 * (star (v 1) * v 1).re + (star (v 2) * v 2).re) /
          ((star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re) ≤ 5 := by
        rw [div_le_iff₀ hpos, hv0]
        simp only [star_zero, mul_zero, Complex.zero_re, zero_add]
        linarith [complex_norm_sq_nonneg_part (v 2)]
      exact h2.trans h5
    exact Complex.ext (by simpa using le_antisymm hre_le hre_ge) (by simp [vecDFT_eigentuple])
  refine ⟨A, hA, S, hSdim, heig5, ?_, ?_⟩
  · let X₀ : Matrix (Fin 3) (Fin 2) ℂ := ofFourierCol fun _ ↦ ![1, 0, 0]
    refine ⟨X₀, (mem_fourierSliceSubspace_iff Sslices X₀).mpr fun l ↦ ?_,
      (isVecInvertible_quadForm_idTensor_iff X₀).mpr fun l h0 ↦ by
        have := congrFun h0 0; simp [X₀] at this⟩
    fin_cases l
    · simp only [Fin.zero_eta, Sslices, ↓reduceIte, X₀, fourierCol_ofFourierCol]; exact ⟨rfl, rfl⟩
    · simp [Sslices]
  · intro X hXS hXinv
    set v := fourierCol X 0
    have hv : v 1 = 0 ∧ v 2 = 0 := by
      simpa [Sslices, axisZeroSubmodule, v] using (mem_fourierSliceSubspace_iff Sslices X).mp hXS 0
    have hv0_ne : v 0 ≠ 0 := fun h0 ↦
      (isVecInvertible_quadForm_idTensor_iff X).mp hXinv 0 <| funext fun i ↦ by
        fin_cases i
        · exact h0
        · exact hv.1
        · exact hv.2
    have hnorm_ne : ((star (v 0) * v 0).re : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (complex_norm_sq_pos_of_ne_zero hv0_ne).ne'
    have hrq0 : vecDFT (A.rayleighQuotient X) 0 = 10 := by
      rw [vecDFT_rayleighQuotient A hXinv 0, fourierSlice_ofFourierSlice, fin3_dotProduct_diag1051,
        fin3_dotProduct_self]
      change ((((10 * (star (v 0) * v 0).re + 5 * (star (v 1) * v 1).re +
        (star (v 2) * v 2).re : ℝ)) : ℂ)) /
        (((star (v 0) * v 0).re + (star (v 1) * v 1).re + (star (v 2) * v 2).re : ℝ) : ℂ) = 10
      rw [hv.1, hv.2]
      simp only [star_zero, mul_zero, Complex.zero_re, add_zero, Complex.ofReal_mul,
        Complex.ofReal_ofNat]
      exact mul_div_cancel_right₀ _ hnorm_ne
    refine ⟨by rw [hrq0]; norm_num, by rw [heig5 0]; norm_num, fun hle ↦ ?_⟩
    have h0 := ((fourierLE_iff _ _).mp hle).2 0
    rw [hrq0, heig5 0] at h0; norm_num at h0

end Papers.arxiv_2107_06285
