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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2107_06285.Eigenanalysis
public import Papers.arxiv_2107_06285.OperatorFunctions

import PaperLib.Analysis.Matrix.GoldenThompson
import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Exponential.Log

/-!
# T-Product Tensor Trace Analysis, Peierls Inequality, and Golden–Thompson Inequality

This module formalizes Section 2.4 of Shih Yu Chang and Yimin Wei,
*T-product Tensors—Part I: Inequalities* (`arXiv:2107.06285v2`,
`T-Product_I_Inequalities_0810.tex`), under standard Lean axioms,
re-exporting the operator monotonicity/concavity and logarithm results from
`Papers.arxiv_2107_06285.OperatorFunctions`.

## Main declarations

- Monotonicity of trace functions: `Papers.arxiv_2107_06285.re_trace_cfcTensor_le_of_le`,
  `Papers.arxiv_2107_06285.monotoneOn_re_trace_cfcTensor`.
- Peierls inequality: `Papers.arxiv_2107_06285.peierls_inequality`,
  `Papers.arxiv_2107_06285.peierls_inequality_mat`,
  `Papers.arxiv_2107_06285.peierls_inequality_eq_of_eigenvector`,
  `Papers.arxiv_2107_06285.peierls_inequality_eq_iff_of_strictConvexOn`.
- Convexity and strict convexity of trace functions:
  `Papers.arxiv_2107_06285.convexOn_re_trace_cfcTensor`,
  `Papers.arxiv_2107_06285.strictConvexOn_re_trace_cfcTensor`.
- Transfer rule and exponential/cosh bounds:
  `Papers.arxiv_2107_06285.cfcTensor_le_cfcTensor_of_le_on`,
  `Papers.arxiv_2107_06285.idTensor_add_le_exp`, `Papers.arxiv_2107_06285.TTensor.cosh`,
  `Papers.arxiv_2107_06285.cosh_le_exp_half_sq`,
  `Papers.arxiv_2107_06285.re_trace_exp_le_of_le`.
- Expectation order and quadratic Jensen inequality:
  `Papers.arxiv_2107_06285.integral_le_integral_of_ae_le`,
  `Papers.arxiv_2107_06285.isTPD_integral_sub_of_ae_isTPD`,
  `Papers.arxiv_2107_06285.sq_integral_le_integral_sq`.
- Spectral pinching map and Golden–Thompson inequality:
  `Papers.arxiv_2107_06285.spectralProjector`,
  `Papers.arxiv_2107_06285.spectrumFinset`, `Papers.arxiv_2107_06285.pinchingMap`,
  `Papers.arxiv_2107_06285.commute_pinchingMap`,
  `Papers.arxiv_2107_06285.trace_pinchingMap_mul`,
  `Papers.arxiv_2107_06285.inv_card_smul_le_pinchingMap`,
  `Papers.arxiv_2107_06285.golden_thompson_ttensor`,
  `Papers.arxiv_2107_06285.golden_thompson_ttensor_complex`.

## Source correspondence

- Lemma 3 (monotonicity of trace functions, Section 2.4):
  `re_trace_cfcTensor_le_of_le`, `monotoneOn_re_trace_cfcTensor`.
- Lemma 4 (Peierls inequality, Section 2.4):
  `peierls_inequality`, `peierls_inequality_mat`, `peierls_inequality_eq_of_eigenvector`,
  `peierls_inequality_eq_iff_of_strictConvexOn`.
- Theorem 1.1 (monotonicity and convexity of T-product trace functions, Sections 1.2 and 2.4):
  `convexOn_re_trace_cfcTensor`, `strictConvexOn_re_trace_cfcTensor`.
- Transfer rule and exponential/cosh bounds (Section 2.4):
  `cfcTensor_le_cfcTensor_of_le_on`, `idTensor_add_le_exp`, `TTensor.cosh`,
  `cosh_le_exp_half_sq`, `re_trace_exp_le_of_le`.
- Expectation order and quadratic Jensen inequality (Sections 2.4 and 3.4):
  `integral_le_integral_of_ae_le`, `isTPD_integral_sub_of_ae_isTPD`,
  `sq_integral_le_integral_sq`.
- Spectral pinching map and Theorem 1.2 (Golden–Thompson inequality, Sections 1.2 and 2.4):
  `spectralProjector`, `spectrumFinset`, `pinchingMap`, `commute_pinchingMap`,
  `trace_pinchingMap_mul`, `inv_card_smul_le_pinchingMap`, `golden_thompson_ttensor`,
  `golden_thompson_ttensor_complex`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
  MatrixOrder Topology

namespace Papers.arxiv_2107_06285

/-! ### 1. Monotonicity of Trace Functions -/

private lemma eigenvalues₀_le_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : A ≤ B)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hsub : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hpos : 0 < Fintype.card ι := k.pos
  let j : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hle := hA.le_eigenvalues₀_add hsub.isHermitian (i := k) (j := j) (k := k) (by
    change (k : ℕ) + Fintype.card ι ≤ (k : ℕ) + (Fintype.card ι - 1) + 1
    omega)
  have hnonneg : 0 ≤ hsub.isHermitian.eigenvalues₀ j := hsub.eigenvalues₀_nonneg j
  have hBeq : (hA.add hsub.isHermitian).eigenvalues₀ k = hB.eigenvalues₀ k := by
    have hsum : A + (B - A) = B := add_sub_cancel A B
    have hcongr : ∀ {X Y : Matrix ι ι ℂ} (h : X = Y) (hX : X.IsHermitian) (hY : Y.IsHermitian),
        hX.eigenvalues₀ k = hY.eigenvalues₀ k := fun h _ _ ↦ by subst h; rfl
    exact hcongr hsum (hA.add hsub.isHermitian) hB
  linarith

private lemma re_trace_cfc_eq_sum_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace.re = ∑ k : Fin (Fintype.card ι), f (hA.eigenvalues₀ k) := by
  rw [hA.trace_cfc f, Complex.re_sum]
  rw [← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [hA.eigenvalues_apply_equivOfCardEq]

/-- Monotonicity of trace functions for Hermitian T-product tensors. -/
theorem re_trace_cfcTensor_le_of_le {m p : ℕ} [NeZero p] {f : ℝ → ℝ} (hf : Monotone f)
    {C D : TTensor m m p} (hC : C.IsTHermitian) (hD : D.IsTHermitian) (hDC : D ≤ C) :
    (D.cfcTensor f).trace.re ≤ (C.cfcTensor f).trace.re := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hbD := (TTensor.isTHermitian_iff_bcirc D).mp hD
  rw [TTensor.trace_def, TTensor.trace_def, bcirc_cfcTensor f hD, bcirc_cfcTensor f hC,
    re_trace_cfc_eq_sum_eigenvalues₀ hbD, re_trace_cfc_eq_sum_eigenvalues₀ hbC]
  exact Finset.sum_le_sum fun k _ ↦ hf (eigenvalues₀_le_of_le hbD hbC (le_iff_bcirc_le.mp hDC) k)

/-- Monotonicity of `C ↦ (C.cfcTensor f).trace.re` on Hermitian T-product tensors. -/
theorem monotoneOn_re_trace_cfcTensor {m p : ℕ} [NeZero p] {f : ℝ → ℝ} (hf : Monotone f) :
    MonotoneOn (fun C : TTensor m m p ↦ (C.cfcTensor f).trace.re) {C | C.IsTHermitian} :=
  fun _ hD _ hC hDC ↦ re_trace_cfcTensor_le_of_le hf hC hD hDC

/-! ### 2. Peierls Inequality -/

private lemma toEuclideanLin_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (j : ι) :
    A.toEuclideanLin (hA.eigenvectorBasis j) = (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
  ext r
  have h := congrFun (hA.mulVec_eigenvectorBasis j) r
  simpa [Matrix.toEuclideanLin] using h

private lemma re_inner_toEuclideanLin_eq_sum_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : EuclideanSpace ℂ ι) :
    RCLike.re ⟪v, A.toEuclideanLin v⟫_ℂ =
      ∑ j : ι, ‖⟪hA.eigenvectorBasis j, v⟫_ℂ‖ ^ 2 * hA.eigenvalues j := by
  let u := hA.eigenvectorBasis
  have hv : v = ∑ j : ι, ⟪u j, v⟫_ℂ • u j := (u.sum_repr' v).symm
  have hAv : A.toEuclideanLin v =
      ∑ j : ι, (⟪u j, v⟫_ℂ * (hA.eigenvalues j : ℂ)) • u j := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hA j, smul_smul]
  rw [hAv, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right]
  have hconj : ⟪v, u j⟫_ℂ = star ⟪u j, v⟫_ℂ := (inner_conj_symm v (u j)).symm
  rw [hconj]
  have hsq : star ⟪u j, v⟫_ℂ * ⟪u j, v⟫_ℂ = ((‖⟪u j, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, RCLike.mul_conj]; simp
  calc
    RCLike.re (⟪u j, v⟫_ℂ * (hA.eigenvalues j : ℂ) * star ⟪u j, v⟫_ℂ)
      = RCLike.re ((star ⟪u j, v⟫_ℂ * ⟪u j, v⟫_ℂ) * (hA.eigenvalues j : ℂ)) := by ring_nf
    _ = RCLike.re ((((‖⟪u j, v⟫_ℂ‖ ^ 2 * hA.eigenvalues j : ℝ)) : ℂ)) := by
          rw [hsq, Complex.ofReal_mul]
    _ = ‖⟪u j, v⟫_ℂ‖ ^ 2 * hA.eigenvalues j := Complex.ofReal_re _

private lemma sum_sq_norm_inner_basis {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : OrthonormalBasis ι ℂ (EuclideanSpace ℂ κ)) (v : EuclideanSpace ℂ κ) :
    ∑ j : ι, ‖⟪u j, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa using (u.sum_sq_norm_inner_right v)

private lemma strictConvexOn_sum_eq_imp_const {ι : Type*} [Fintype ι]
    {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {w x : ι → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (heq : f (∑ j, w j * x j) = ∑ j, w j * f (x j)) :
    ∀ j, 0 < w j → x j = ∑ k, w k * x k := by
  classical
  intro j₀ hj₀
  set μ := ∑ k, w k * x k
  by_contra hne
  have hj₀_lt : w j₀ < 1 := by
    have hle : w j₀ ≤ 1 := by
      rw [← hw1]
      exact Finset.single_le_sum (fun k _ ↦ hw k) (Finset.mem_univ j₀)
    rcases hle.lt_or_eq with hlt | heq1
    · exact hlt
    · exfalso
      have hzero : ∀ k ∈ Finset.univ.erase j₀, w k = 0 := by
        have hsum0 : ∑ k ∈ Finset.univ.erase j₀, w k = 0 := by
          have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)
          linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hw k).mp hsum0
      have hμ : μ = x j₀ := by
        dsimp only [μ]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have hs : ∑ k ∈ Finset.univ.erase j₀, w k * x k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul]
        rw [hs, add_zero, heq1, one_mul]
      exact hne hμ.symm
  set r := 1 - w j₀
  have hr : 0 < r := sub_pos.mpr hj₀_lt
  have hsum_er : ∑ k ∈ Finset.univ.erase j₀, w k = r := by
    have := Finset.add_sum_erase Finset.univ w (Finset.mem_univ j₀)
    linarith
  set y := r⁻¹ * ∑ k ∈ Finset.univ.erase j₀, w k * x k
  have hμ_comb : w j₀ * x j₀ + r * y = μ := by
    dsimp only [μ, y]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hxy : x j₀ ≠ y := by
    intro h
    apply hne
    calc
      x j₀ = (w j₀ + r) * x j₀ := by simp [r]
      _ = w j₀ * x j₀ + r * y := by rw [← h]; ring
      _ = μ := hμ_comb
  have hlt : f μ < w j₀ * f (x j₀) + r * f y := by
    rw [← hμ_comb]
    simpa [smul_eq_mul] using hf.2 (Set.mem_univ (x j₀)) (Set.mem_univ y) hxy hj₀ hr (by ring)
  have hfy : f y ≤ ∑ k ∈ Finset.univ.erase j₀, (r⁻¹ * w k) * f (x k) := by
    have hsum1 : ∑ k ∈ Finset.univ.erase j₀, r⁻¹ * w k = 1 := by
      rw [← Finset.mul_sum, hsum_er, inv_mul_cancel₀ hr.ne']
    have hy_eq : y = ∑ k ∈ Finset.univ.erase j₀, (r⁻¹ * w k) • x k := by
      simp only [y, Finset.mul_sum, smul_eq_mul, mul_assoc]
    rw [hy_eq]
    simpa [smul_eq_mul] using hf.convexOn.map_sum_le
      (fun k _ ↦ mul_nonneg (inv_nonneg.mpr hr.le) (hw k)) hsum1 (fun _ _ ↦ Set.mem_univ _)
  have hrfy : r * f y ≤ ∑ k ∈ Finset.univ.erase j₀, w k * f (x k) := by
    calc
      r * f y ≤ r * ∑ k ∈ Finset.univ.erase j₀, (r⁻¹ * w k) * f (x k) :=
        mul_le_mul_of_nonneg_left hfy hr.le
      _ = ∑ k ∈ Finset.univ.erase j₀, (r * r⁻¹) * (w k * f (x k)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      _ = ∑ k ∈ Finset.univ.erase j₀, w k * f (x k) := by
        simp [mul_inv_cancel₀ hr.ne']
  have hstrict : f μ < ∑ k, w k * f (x k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    linarith
  exact hstrict.ne heq

private lemma peierls_weights_row_sum {m p : ℕ} {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ}
    (hA : A.IsHermitian)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)))
    (idx : Fin m × Fin p) :
    ∑ j : Fin p × Fin m, ‖⟪hA.eigenvectorBasis j, V idx⟫_ℂ‖ ^ 2 = 1 := by
  simpa [V.norm_eq_one idx] using sum_sq_norm_inner_basis hA.eigenvectorBasis (V idx)

private lemma peierls_weights_col_sum {m p : ℕ} {A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ}
    (hA : A.IsHermitian)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)))
    (j : Fin p × Fin m) :
    ∑ idx : Fin m × Fin p, ‖⟪hA.eigenvectorBasis j, V idx⟫_ℂ‖ ^ 2 = 1 := by
  have h : ∑ idx : Fin m × Fin p, ‖⟪V idx, hA.eigenvectorBasis j⟫_ℂ‖ ^ 2 = 1 := by
    simpa [hA.eigenvectorBasis.norm_eq_one j] using
      sum_sq_norm_inner_basis V (hA.eigenvectorBasis j)
  simpa [norm_inner_symm] using h

private lemma re_trace_cfcTensor_eq_double_sum {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (f : ℝ → ℝ)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m))) :
    (C.cfcTensor f).trace.re =
      ∑ idx : Fin m × Fin p, ∑ j : Fin p × Fin m,
        ‖⟪((TTensor.isTHermitian_iff_bcirc C).mp hC).eigenvectorBasis j, V idx⟫_ℂ‖ ^ 2 *
          f (((TTensor.isTHermitian_iff_bcirc C).mp hC).eigenvalues j) := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, peierls_weights_col_sum hbC V, one_mul]
  rw [TTensor.trace_def, bcirc_cfcTensor f hC, hbC.trace_cfc f, Complex.re_sum]
  simp

/-- **Peierls inequality** for a Hermitian T-product tensor `C`, convex `f : ℝ → ℝ`, and an
orthonormal basis `V` of `EuclideanSpace ℂ (Fin p × Fin m)`. -/
theorem peierls_inequality {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m))) :
    ∑ idx : Fin m × Fin p, f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) ≤
      (C.cfcTensor f).trace.re := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  rw [re_trace_cfcTensor_eq_double_sum hC f V]
  refine Finset.sum_le_sum fun idx _ ↦ ?_
  rw [re_inner_toEuclideanLin_eq_sum_weights hbC (V idx)]
  simpa [smul_eq_mul] using hf.map_sum_le (fun j _ ↦ sq_nonneg _)
    (peierls_weights_row_sum hbC V idx) (fun _ _ ↦ Set.mem_univ _)

/-- Equality holds in Peierls inequality when every basis vector `V idx` is an eigenvector of
`(bcirc C).toEuclideanLin`. -/
theorem peierls_inequality_eq_of_eigenvector {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (f : ℝ → ℝ)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)))
    (heig : ∀ idx, ∃ μ : ℝ, (bcirc C).toEuclideanLin (V idx) = (μ : ℂ) • V idx) :
    ∑ idx : Fin m × Fin p, f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) =
      (C.cfcTensor f).trace.re := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  let u := hbC.eigenvectorBasis
  rw [re_trace_cfcTensor_eq_double_sum hC f V]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rcases heig idx with ⟨μ, hμ⟩
  have hre : RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ = μ := by
    rw [hμ, inner_smul_right, inner_self_eq_norm_sq_to_K, V.norm_eq_one idx]
    simp
  have hsupp : ∀ j : Fin p × Fin m,
      ‖⟪u j, V idx⟫_ℂ‖ ^ 2 ≠ 0 → hbC.eigenvalues j = μ := fun j hwj ↦ by
    have hne : ⟪u j, V idx⟫_ℂ ≠ 0 := fun h0 ↦ hwj (by simp [h0])
    have hsym : (bcirc C).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hbC
    have h1 : ⟪(bcirc C).toEuclideanLin (u j), V idx⟫_ℂ =
        ⟪u j, (bcirc C).toEuclideanLin (V idx)⟫_ℂ := hsym (u j) (V idx)
    rw [toEuclideanLin_eigenvectorBasis hbC j, hμ, inner_smul_left, inner_smul_right] at h1
    simp only [Complex.conj_ofReal] at h1
    have hsub : ((hbC.eigenvalues j - μ : ℝ) : ℂ) * ⟪u j, V idx⟫_ℂ = 0 := by
      push_cast; linear_combination h1
    have hdiff : ((hbC.eigenvalues j - μ : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hsub).resolve_right hne
    exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp hdiff)
  rw [hre]
  calc
    f μ = (∑ j : Fin p × Fin m, ‖⟪u j, V idx⟫_ℂ‖ ^ 2) * f μ := by
      rw [peierls_weights_row_sum hbC V idx, one_mul]
    _ = ∑ j : Fin p × Fin m, ‖⟪u j, V idx⟫_ℂ‖ ^ 2 * f μ := Finset.sum_mul _ _ _
    _ = ∑ j : Fin p × Fin m, ‖⟪u j, V idx⟫_ℂ‖ ^ 2 * f (hbC.eigenvalues j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hwj : ‖⟪u j, V idx⟫_ℂ‖ ^ 2 = 0
        · simp [hwj]
        · rw [hsupp j hwj]

/-- Equality characterization in Peierls inequality for strictly convex `f`: equality holds if
and only if every `V idx` is a real eigenvector of `(bcirc C).toEuclideanLin`. -/
theorem peierls_inequality_eq_iff_of_strictConvexOn {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) {f : ℝ → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m))) :
    ∑ idx : Fin m × Fin p, f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) =
        (C.cfcTensor f).trace.re ↔
      ∀ idx, ∃ μ : ℝ, (bcirc C).toEuclideanLin (V idx) = (μ : ℂ) • V idx := by
  refine ⟨fun heq ↦ ?_, peierls_inequality_eq_of_eigenvector hC f V⟩
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  let u := hbC.eigenvectorBasis
  let w : (Fin m × Fin p) → (Fin p × Fin m) → ℝ := fun idx j ↦ ‖⟪u j, V idx⟫_ℂ‖ ^ 2
  have hw_nonneg : ∀ idx j, 0 ≤ w idx j := fun _ _ ↦ sq_nonneg _
  have hw_row : ∀ idx, ∑ j : Fin p × Fin m, w idx j = 1 := peierls_weights_row_sum hbC V
  have htr : (C.cfcTensor f).trace.re =
      ∑ idx : Fin m × Fin p, ∑ j : Fin p × Fin m, w idx j * f (hbC.eigenvalues j) :=
    re_trace_cfcTensor_eq_double_sum hC f V
  have hstep : ∀ idx : Fin m × Fin p,
      f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) ≤
        ∑ j : Fin p × Fin m, w idx j * f (hbC.eigenvalues j) := fun idx ↦ by
    rw [re_inner_toEuclideanLin_eq_sum_weights hbC (V idx)]
    simpa [w, smul_eq_mul] using hf.convexOn.map_sum_le (fun j _ ↦ hw_nonneg idx j) (hw_row idx)
      (fun _ _ ↦ Set.mem_univ _)
  rw [htr] at heq
  have hterm_eq : ∀ idx : Fin m × Fin p,
      f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) =
        ∑ j : Fin p × Fin m, w idx j * f (hbC.eigenvalues j) :=
    fun idx ↦ (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hstep i)).mp heq idx (Finset.mem_univ idx)
  intro idx
  let μ := ∑ j : Fin p × Fin m, w idx j * hbC.eigenvalues j
  refine ⟨μ, ?_⟩
  have heq_idx : f (∑ j : Fin p × Fin m, w idx j * hbC.eigenvalues j) =
      ∑ j : Fin p × Fin m, w idx j * f (hbC.eigenvalues j) := by
    rw [← re_inner_toEuclideanLin_eq_sum_weights hbC (V idx)]
    exact hterm_eq idx
  have hconst := strictConvexOn_sum_eq_imp_const hf (hw_nonneg idx) (hw_row idx) heq_idx
  have hv : V idx = ∑ j : Fin p × Fin m, ⟪u j, V idx⟫_ℂ • u j := (u.sum_repr' (V idx)).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, toEuclideanLin_eigenvectorBasis hbC j, smul_smul, smul_smul]
  by_cases h0 : ⟪u j, V idx⟫_ℂ = 0
  · simp [h0]
  · have hwpos : 0 < w idx j := by
      dsimp only [w]
      exact pow_pos (norm_pos_iff.mpr h0) 2
    rw [hconst j hwpos, mul_comm]

/-- Matrix-form **Peierls inequality** matching Eq. (28): for orthonormal matrices
`V : Fin m × Fin p → Matrix (Fin m) (Fin p) ℂ` under the Frobenius inner product,
`∑ idx, f (Re ⟨V idx, C ⋆ V idx⟩_F) ≤ Re Tr(f(C))`. -/
theorem peierls_inequality_mat {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (V : Fin m × Fin p → Matrix (Fin m) (Fin p) ℂ)
    (horth : ∀ a b, ((V a)ᴴ * V b).trace = if a = b then 1 else 0) :
    ∑ idx : Fin m × Fin p, f (((V idx)ᴴ * tprodMat C (V idx)).trace.re) ≤
      (C.cfcTensor f).trace.re := by
  let v : Fin m × Fin p → EuclideanSpace ℂ (Fin p × Fin m) :=
    fun idx ↦ WithLp.toLp 2 (cunfold (V idx))
  have hfrob : ∀ X Y : Matrix (Fin m) (Fin p) ℂ,
      ⟪WithLp.toLp 2 (cunfold X), WithLp.toLp 2 (cunfold Y)⟫_ℂ = (Xᴴ * Y).trace := fun X Y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, Pi.star_apply, cunfold_apply]
  have horth_vec : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro a b
    rw [hfrob, horth a b]
  have hspan : (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin p × Fin m))) ≤
      Submodule.span ℂ (Set.range v) := by
    have hcard : Fintype.card (Fin m × Fin p) =
        Module.finrank ℂ (EuclideanSpace ℂ (Fin p × Fin m)) := by
      rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, mul_comm]
    have hli : LinearIndependent ℂ v := horth_vec.linearIndependent
    have hfin := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli, hcard])
    exact hfin.ge
  let bV : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)) :=
    OrthonormalBasis.mk horth_vec hspan
  have hle := peierls_inequality hC hf bV
  refine le_trans (le_of_eq ?_) hle
  refine Finset.sum_congr rfl fun idx _ ↦ congrArg f ?_
  have hbV : bV idx = v idx := OrthonormalBasis.coe_mk horth_vec hspan ▸ rfl
  have hact : (bcirc C).toEuclideanLin (bV idx) = WithLp.toLp 2 (cunfold (tprodMat C (V idx))) := by
    rw [hbV]
    ext ⟨k, i⟩
    simp [v, Matrix.toEuclideanLin, tprodMat_def]
  rw [hact, hbV, hfrob]
  rfl

/-! ### 3. Theorem 1: Convexity and Strict Convexity of Trace Functions -/

private lemma isHermitian_smul_real_mat {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (r : ℝ) : (r • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

private lemma convex_isTHermitian (m p : ℕ) :
    Convex ℝ {C : TTensor m m p | C.IsTHermitian} := by
  intro C hC D hD a b _ _ _
  rw [Set.mem_ofPred_eq, TTensor.isTHermitian_iff_bcirc, bcirc_add, bcirc_smul_real,
    bcirc_smul_real]
  exact (isHermitian_smul_real_mat ((TTensor.isTHermitian_iff_bcirc C).mp hC) a).add
    (isHermitian_smul_real_mat ((TTensor.isTHermitian_iff_bcirc D).mp hD) b)

private lemma re_inner_toEuclideanLin_combo {m p : ℕ} (a b : ℝ) (C D : TTensor m m p)
    (v : EuclideanSpace ℂ (Fin p × Fin m)) :
    RCLike.re ⟪v, (bcirc (a • C + b • D)).toEuclideanLin v⟫_ℂ =
      a * RCLike.re ⟪v, (bcirc C).toEuclideanLin v⟫_ℂ +
        b * RCLike.re ⟪v, (bcirc D).toEuclideanLin v⟫_ℂ := by
  have hlin : (bcirc (a • C + b • D)).toEuclideanLin v =
      (a : ℂ) • (bcirc C).toEuclideanLin v + (b : ℂ) • (bcirc D).toEuclideanLin v := by
    ext ri
    simp [Matrix.toEuclideanLin, bcirc_add, bcirc_smul_real, Matrix.smul_mulVec, Complex.real_smul]
  rw [hlin, inner_add_right, inner_smul_right, inner_smul_right, map_add]
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- **Theorem 1.1 (convexity part)**: if `f : ℝ → ℝ` is convex, then
`C ↦ Re Tr(f(C))` is convex on Hermitian T-product tensors. -/
theorem convexOn_re_trace_cfcTensor {m p : ℕ} [NeZero p] {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    ConvexOn ℝ {C : TTensor m m p | C.IsTHermitian} (fun C ↦ (C.cfcTensor f).trace.re) := by
  refine ⟨convex_isTHermitian m p, ?_⟩
  intro C hC D hD a b ha hb hab
  have hE : (a • C + b • D).IsTHermitian := convex_isTHermitian m p hC hD ha hb hab
  have hbE := (TTensor.isTHermitian_iff_bcirc (a • C + b • D)).mp hE
  let V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)) :=
    hbE.eigenvectorBasis.reindex (Equiv.prodComm (Fin p) (Fin m))
  have heig : ∀ idx, ∃ μ : ℝ, (bcirc (a • C + b • D)).toEuclideanLin (V idx) = (μ : ℂ) • V idx :=
    fun ⟨i, k⟩ ↦ ⟨hbE.eigenvalues (k, i), by
      simpa [V] using toEuclideanLin_eigenvectorBasis hbE (k, i)⟩
  calc
    ((a • C + b • D).cfcTensor f).trace.re
      = ∑ idx : Fin m × Fin p,
          f (RCLike.re ⟪V idx, (bcirc (a • C + b • D)).toEuclideanLin (V idx)⟫_ℂ) :=
        (peierls_inequality_eq_of_eigenvector hE f V heig).symm
    _ = ∑ idx : Fin m × Fin p,
          f (a * RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ +
            b * RCLike.re ⟪V idx, (bcirc D).toEuclideanLin (V idx)⟫_ℂ) :=
        Finset.sum_congr rfl fun idx _ ↦ congrArg f (re_inner_toEuclideanLin_combo a b C D (V idx))
    _ ≤ ∑ idx : Fin m × Fin p,
          (a * f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) +
            b * f (RCLike.re ⟪V idx, (bcirc D).toEuclideanLin (V idx)⟫_ℂ)) :=
        Finset.sum_le_sum fun idx _ ↦ by
          simpa [smul_eq_mul] using hf.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
    _ = a * ∑ idx : Fin m × Fin p, f (RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ) +
          b * ∑ idx : Fin m × Fin p, f (RCLike.re ⟪V idx, (bcirc D).toEuclideanLin (V idx)⟫_ℂ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * (C.cfcTensor f).trace.re + b * (D.cfcTensor f).trace.re :=
        add_le_add (mul_le_mul_of_nonneg_left (peierls_inequality hC hf V) ha)
          (mul_le_mul_of_nonneg_left (peierls_inequality hD hf V) hb)

/-- **Theorem 1.1 (strict convexity part)**: if `f : ℝ → ℝ` is strictly convex, then
`C ↦ Re Tr(f(C))` is strictly convex on Hermitian T-product tensors. -/
theorem strictConvexOn_re_trace_cfcTensor {m p : ℕ} [NeZero p] {f : ℝ → ℝ}
    (hf : StrictConvexOn ℝ Set.univ f) :
    StrictConvexOn ℝ {C : TTensor m m p | C.IsTHermitian} (fun C ↦ (C.cfcTensor f).trace.re) := by
  refine ⟨convex_isTHermitian m p, ?_⟩
  intro C hC D hD hCD a b ha hb hab
  have hE : (a • C + b • D).IsTHermitian := convex_isTHermitian m p hC hD ha.le hb.le hab
  have hbE := (TTensor.isTHermitian_iff_bcirc (a • C + b • D)).mp hE
  let V : OrthonormalBasis (Fin m × Fin p) ℂ (EuclideanSpace ℂ (Fin p × Fin m)) :=
    hbE.eigenvectorBasis.reindex (Equiv.prodComm (Fin p) (Fin m))
  have heig : ∀ idx, ∃ μ : ℝ, (bcirc (a • C + b • D)).toEuclideanLin (V idx) = (μ : ℂ) • V idx :=
    fun ⟨i, k⟩ ↦ ⟨hbE.eigenvalues (k, i), by
      simpa [V] using toEuclideanLin_eigenvectorBasis hbE (k, i)⟩
  let x : Fin m × Fin p → ℝ := fun idx ↦ RCLike.re ⟪V idx, (bcirc C).toEuclideanLin (V idx)⟫_ℂ
  let y : Fin m × Fin p → ℝ := fun idx ↦ RCLike.re ⟪V idx, (bcirc D).toEuclideanLin (V idx)⟫_ℂ
  have hle1 : ∑ idx, f (a * x idx + b * y idx) ≤ ∑ idx, (a * f (x idx) + b * f (y idx)) :=
    Finset.sum_le_sum fun idx _ ↦ by
      simpa [smul_eq_mul] using hf.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab
  have hP_C : ∑ idx, f (x idx) ≤ (C.cfcTensor f).trace.re := peierls_inequality hC hf.convexOn V
  have hP_D : ∑ idx, f (y idx) ≤ (D.cfcTensor f).trace.re := peierls_inequality hD hf.convexOn V
  have hle_tot : ((a • C + b • D).cfcTensor f).trace.re ≤
      a * (C.cfcTensor f).trace.re + b * (D.cfcTensor f).trace.re := by
    simpa [smul_eq_mul] using (convexOn_re_trace_cfcTensor hf.convexOn).2 hC hD ha.le hb.le hab
  refine lt_of_le_of_ne hle_tot fun heq ↦ hCD ?_
  dsimp only at heq
  simp only [smul_eq_mul] at heq
  have hE_eq : ((a • C + b • D).cfcTensor f).trace.re = ∑ idx, f (a * x idx + b * y idx) := by
    rw [← peierls_inequality_eq_of_eigenvector hE f V heig]
    exact Finset.sum_congr rfl fun idx _ ↦
      congrArg f (re_inner_toEuclideanLin_combo a b C D (V idx))
  have hsum_split : ∑ idx, (a * f (x idx) + b * f (y idx)) =
      a * ∑ idx, f (x idx) + b * ∑ idx, f (y idx) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hle2 : a * ∑ idx, f (x idx) + b * ∑ idx, f (y idx) ≤
      a * (C.cfcTensor f).trace.re + b * (D.cfcTensor f).trace.re :=
    add_le_add (mul_le_mul_of_nonneg_left hP_C ha.le) (mul_le_mul_of_nonneg_left hP_D hb.le)
  have heq1 : ∑ idx, f (a * x idx + b * y idx) = ∑ idx, (a * f (x idx) + b * f (y idx)) := by
    linarith
  have heq_C : ∑ idx, f (x idx) = (C.cfcTensor f).trace.re := by nlinarith
  have heq_D : ∑ idx, f (y idx) = (D.cfcTensor f).trace.re := by nlinarith
  have hxy : ∀ idx, x idx = y idx := fun idx ↦ by
    have hidx : f (a * x idx + b * y idx) = a * f (x idx) + b * f (y idx) :=
      (Finset.sum_eq_sum_iff_of_le fun i _ ↦ by
        simpa [smul_eq_mul] using
          hf.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha.le hb.le hab).mp
        heq1 idx (Finset.mem_univ idx)
    by_contra hne
    have hlt := hf.2 (Set.mem_univ (x idx)) (Set.mem_univ (y idx)) hne ha hb hab
    simp only [smul_eq_mul] at hlt
    exact hlt.ne hidx
  have heigC := (peierls_inequality_eq_iff_of_strictConvexOn hC hf V).mp heq_C
  have heigD := (peierls_inequality_eq_iff_of_strictConvexOn hD hf V).mp heq_D
  have hlin_eq : (bcirc C).toEuclideanLin = (bcirc D).toEuclideanLin := by
    refine V.toBasis.ext fun idx ↦ ?_
    rcases heigC idx with ⟨μC, hμC⟩
    rcases heigD idx with ⟨μD, hμD⟩
    have hμC_eq : μC = x idx := by
      dsimp only [x]; rw [hμC, inner_smul_right, inner_self_eq_norm_sq_to_K, V.norm_eq_one idx]
      simp
    have hμD_eq : μD = y idx := by
      dsimp only [y]; rw [hμD, inner_smul_right, inner_self_eq_norm_sq_to_K, V.norm_eq_one idx]
      simp
    simp only [OrthonormalBasis.coe_toBasis]
    rw [hμC, hμD, hμC_eq, hμD_eq, hxy idx]
  exact bcirc_injective (Matrix.toEuclideanLin.injective hlin_eq)

/-! ### 4. Transfer Rule and Exponential / Hyperbolic Cosine Bounds -/

/-- **Transfer rule (Eq. (32))**: if `f ≤ g` on a set `s` containing `spectrum ℝ (bcirc C)`,
then `C.cfcTensor f ≤ C.cfcTensor g`. -/
theorem cfcTensor_le_cfcTensor_of_le_on {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) {s : Set ℝ} {f g : ℝ → ℝ}
    (hspec : spectrum ℝ (bcirc C) ⊆ s) (hfg : ∀ x ∈ s, f x ≤ g x) :
    C.cfcTensor f ≤ C.cfcTensor g := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  rw [le_iff_bcirc_le, bcirc_cfcTensor f hC, bcirc_cfcTensor g hC, Matrix.le_iff,
    hbC.cfc_eq g, hbC.cfc_eq f, Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
  have hsub :
      U * Matrix.diagonal (RCLike.ofReal ∘ g ∘ hbC.eigenvalues) * star U -
        U * Matrix.diagonal (RCLike.ofReal ∘ f ∘ hbC.eigenvalues) * star U =
      (Uᴴ)ᴴ * Matrix.diagonal (fun i ↦ ((g (hbC.eigenvalues i) - f (hbC.eigenvalues i) : ℝ) : ℂ)) *
        Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hsub]
  have hdiag : (Matrix.diagonal
      (fun i ↦ ((g (hbC.eigenvalues i) - f (hbC.eigenvalues i) : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    have hmem : hbC.eigenvalues i ∈ s :=
      hspec (hbC.spectrum_real_eq_range_eigenvalues.symm ▸ Set.mem_range_self i)
    exact_mod_cast sub_nonneg.mpr (hfg _ hmem)
  exact hdiag.conjTranspose_mul_mul_same Uᴴ

/-- **Exponential linear lower bound (Eq. (33))**: `idTensor m p + C ≤ C.exp` for Hermitian `C`. -/
theorem idTensor_add_le_exp {m p : ℕ} {C : TTensor m m p} (hC : C.IsTHermitian) :
    idTensor m p + C ≤ C.exp := by
  rw [le_iff_bcirc_le, bcirc_add, bcirc_idTensor, bcirc_exp]
  exact Matrix.one_add_le_exp_of_isHermitian ((TTensor.isTHermitian_iff_bcirc C).mp hC)

private lemma exp_cfc_eq_cfc_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    NormedSpace.exp (cfc f A) = cfc (fun x ↦ Real.exp (f x)) A := by
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, Uᴴ, hUU', hUU⟩, rfl⟩
  have hinv : Uᴴ = U⁻¹ := (Matrix.inv_eq_right_inv hUU').symm
  rw [hA.cfc_eq f, hA.cfc_eq (fun x ↦ Real.exp (f x)), Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  change NormedSpace.exp (U * Matrix.diagonal _ * Uᴴ) = _
  rw [hinv, Matrix.exp_conj _ _ hU_unit, Matrix.exp_diagonal, ← hinv]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, Pi.exp_def]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.exp_eq_exp_ℂ,
      Complex.ofReal_exp]
  · simp [hij]

/-- Hyperbolic cosine of a T-product tensor via continuous functional calculus. -/
noncomputable def TTensor.cosh {m p : ℕ} (C : TTensor m m p) : TTensor m m p :=
  C.cfcTensor Real.cosh

/-- Definitional unfolding of `TTensor.cosh`. -/
theorem TTensor.cosh_def {m p : ℕ} (C : TTensor m m p) :
    C.cosh = C.cfcTensor Real.cosh := by rfl

/-- `C.cosh = (1 / 2 : ℝ) • (C.exp + (-C).exp)` for Hermitian `C`. -/
theorem TTensor.cosh_eq_half_exp_add_exp_neg {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) :
    C.cosh = (1 / 2 : ℝ) • (C.exp + (-C).exp) := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  apply bcirc_injective
  rw [TTensor.cosh_def, bcirc_cfcTensor Real.cosh hC, bcirc_smul_real, bcirc_add, bcirc_exp,
    bcirc_exp, bcirc_neg]
  have hid : bcirc C = cfc id (bcirc C) :=
    (cfc_id ℝ (bcirc C) (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hbC)).symm
  have hneg : -bcirc C = cfc (fun x : ℝ ↦ -x) (bcirc C) := by
    rw [hbC.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hspec := hbC.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    conv_lhs => rw [hspec]
    rw [← Matrix.neg_mul, ← Matrix.mul_neg]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  have hexp1 : NormedSpace.exp (bcirc C) = cfc Real.exp (bcirc C) := by
    conv_lhs => rw [hid]
    exact exp_cfc_eq_cfc_exp hbC id
  have hexp2 : NormedSpace.exp (-bcirc C) = cfc (fun x : ℝ ↦ Real.exp (-x)) (bcirc C) := by
    rw [hneg]; exact exp_cfc_eq_cfc_exp hbC (fun x : ℝ ↦ -x)
  rw [hexp1, hexp2, hbC.cfc_eq Real.cosh, hbC.cfc_eq Real.exp,
    hbC.cfc_eq (fun x : ℝ ↦ Real.exp (-x)), Matrix.IsHermitian.cfc, Matrix.IsHermitian.cfc,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply, ← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.smul_mul,
    ← Matrix.mul_smul]
  congr 2; ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.add_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Complex.real_smul, Real.cosh_eq]
    push_cast; ring
  · simp [hij]

private lemma real_cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 x with hx | hx
    · exact hnonneg x hx
    · simpa [Real.cosh_neg, neg_sq] using hnonneg (-x) (neg_nonneg.mpr hx)
  intro t ht
  have hsinh : ∀ s : ℝ, 0 ≤ s → Real.sinh s ≤ s * Real.cosh s := fun s hs ↦ by
    let φ : ℝ → ℝ := fun u ↦ u * Real.cosh u - Real.sinh u
    have hφ_deriv : ∀ u, HasDerivAt φ (u * Real.sinh u) u := fun u ↦ by
      have h1 : HasDerivAt (fun u ↦ u * Real.cosh u)
          (1 * Real.cosh u + u * Real.sinh u) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
      convert h1.sub (Real.hasDerivAt_sinh u) using 1
      ring
    have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
        (fun u _ ↦ (hφ_deriv u).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [(hφ_deriv u).deriv]
          have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
          exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0))
    have h0 : φ 0 ≤ φ s := hmono Set.self_mem_Ici hs hs
    simp only [φ, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let g : ℝ → ℝ := fun u ↦ Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hg_deriv : ∀ u, HasDerivAt g (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u))
      u := fun u ↦ by
    have harg : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 2)) (-u) u := by
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      convert (hsq.div_const 2).neg using 1; ring
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-(u ^ 2 / 2)))
        (Real.exp (-(u ^ 2 / 2)) * (-u)) u := harg.exp
    convert hexp.mul (Real.hasDerivAt_cosh u) using 1
    ring
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun u _ ↦ (hg_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hg_deriv u).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hg_deriv u).deriv]
        have hu0 : 0 ≤ u := le_of_lt (by simpa [interior_Ici] using hu)
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hsinh u hu0)))
  have hle : g t ≤ g 0 := hanti Set.self_mem_Ici ht ht
  simp only [g, zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
    mul_one] at hle
  have hpos := Real.exp_pos (t ^ 2 / 2)
  calc
    Real.cosh t = Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * Real.cosh t) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hle hpos.le
    _ = Real.exp (t ^ 2 / 2) := mul_one _

/-- **Hyperbolic cosine bound (Eq. (34))**: `C.cosh ≤ ((1 / 2 : ℝ) • (C * C)).exp`
for Hermitian `C`. -/
theorem cosh_le_exp_half_sq {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian) :
    C.cosh ≤ ((1 / 2 : ℝ) • (C * C)).exp := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hexp_eq : ((1 / 2 : ℝ) • (C * C)).exp = C.cfcTensor (fun x ↦ Real.exp (x ^ 2 / 2)) := by
    apply bcirc_injective
    rw [bcirc_exp, bcirc_smul_real, bcirc_mul, bcirc_cfcTensor _ hC]
    have hsq : (1 / 2 : ℝ) • (bcirc C * bcirc C) = cfc (fun x : ℝ ↦ x ^ 2 / 2) (bcirc C) := by
      let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
      have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hbC.eigenvectorUnitary
      have hspec : bcirc C = U * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          hbC.spectral_theorem
      rw [hbC.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
      conv_lhs => rw [hspec]
      calc
        (1 / 2 : ℝ) • ((U * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * Uᴴ) *
            (U * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * Uᴴ))
          = (1 / 2 : ℝ) • (U * (Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) *
              (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues)) * Uᴴ) := by
            simp only [Matrix.mul_assoc]
        _ = U * ((1 / 2 : ℝ) • (Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) *
              Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues))) * Uᴴ := by
            rw [hUU, Matrix.mul_one, ← Matrix.smul_mul, ← Matrix.mul_smul]
        _ = _ := by
            congr 2; ext i j; by_cases hij : i = j
            · subst hij
              simp only [Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply_eq,
                Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.real_smul]
              push_cast; ring
            · simp [hij]
    rw [hsq]
    exact exp_cfc_eq_cfc_exp hbC (fun x : ℝ ↦ x ^ 2 / 2)
  rw [TTensor.cosh_def, hexp_eq]
  exact cfcTensor_le_cfcTensor_of_le_on hC (Set.subset_univ _) fun x _ ↦ real_cosh_le_exp_half_sq x

/-- **Monotonicity of trace exponential (Eq. (35))**:
`C ≤ D → C.exp.trace.re ≤ D.exp.trace.re` for Hermitian `C, D`. -/
theorem re_trace_exp_le_of_le {m p : ℕ} [NeZero p] {C D : TTensor m m p}
    (hC : C.IsTHermitian) (hD : D.IsTHermitian) (hCD : C ≤ D) :
    C.exp.trace.re ≤ D.exp.trace.re := by
  have hexp : ∀ X : TTensor m m p, X.IsTHermitian → X.exp = X.cfcTensor Real.exp := fun X hX ↦ by
    have hbX := (TTensor.isTHermitian_iff_bcirc X).mp hX
    apply bcirc_injective
    rw [bcirc_exp, bcirc_cfcTensor _ hX]
    have hid : cfc (id : ℝ → ℝ) (bcirc X) = bcirc X := by
      have hspec := hbX.spectral_theorem
      rw [hbX.cfc_eq, Matrix.IsHermitian.cfc]
      simpa using hspec.symm
    have h := exp_cfc_eq_cfc_exp hbX id
    rw [hid] at h
    exact h
  rw [hexp C hC, hexp D hD]
  exact re_trace_cfcTensor_le_of_le Real.exp_monotone hD hC hCD

/-! ### 5. Expectation Order Preservation and Quadratic Jensen Inequality -/

private lemma im_quadForm_eq_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (v : ι → ℂ) : (star v ⬝ᵥ A *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v := by
    calc
      star (star v ⬝ᵥ A *ᵥ v) = ∑ i, star (star (v i) * (A *ᵥ v) i) := by simp [dotProduct]
      _ = ∑ i, star (A *ᵥ v) i * v i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [star_mul, star_star]; rfl
      _ = star (A *ᵥ v) ⬝ᵥ v := rfl
      _ = (star v ᵥ* Aᴴ) ⬝ᵥ v := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ A *ᵥ v := by rw [hA.eq, Matrix.dotProduct_mulVec]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

private lemma isTHermitian_integral_of_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m p : ℕ} {X : Ω → TTensor m m p}
    (hX : MeasureTheory.Integrable X μ) (hH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) :
    (∫ ω, X ω ∂μ).IsTHermitian := by
  let L : TTensor m m p →L[ℝ] TTensor m m p :=
    LinearMap.toContinuousLinearMap
      { toFun := TTensor.conjTranspose
        map_add' := fun A B ↦ bcirc_injective (by simp)
        map_smul' := fun r C ↦ bcirc_injective (by simp) }
  rw [TTensor.isTHermitian_def]
  change L (∫ ω, X ω ∂μ) = ∫ ω, X ω ∂μ
  rw [← L.integral_comp_comm hX]
  exact MeasureTheory.integral_congr_ae (hH.mono fun ω hω ↦ (TTensor.isTHermitian_def (X ω)).mp hω)

private noncomputable def quadFormReCLM {m p : ℕ} (v : Fin p × Fin m → ℂ) :
    TTensor m m p →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun C ↦ (star v ⬝ᵥ bcirc C *ᵥ v).re
      map_add' := fun C D ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r C ↦ by
        simp [bcirc_smul_real, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul] }

/-- **Expectation preserves TPSD order (Eq. (40))**:
`X ≤ Y` a.e. implies `∫ X ≤ ∫ Y`. -/
theorem integral_le_integral_of_ae_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {m p : ℕ} {X Y : Ω → TTensor m m p}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ)
    (hle : ∀ᵐ ω ∂μ, X ω ≤ Y ω) :
    (∫ ω, X ω ∂μ) ≤ ∫ ω, Y ω ∂μ := by
  rw [le_iff_sub_isTPSD, ← MeasureTheory.integral_sub hY hX, TTensor.isTPSD_iff_bcirc,
    Matrix.posSemidef_iff_dotProduct_mulVec]
  have hZ : MeasureTheory.Integrable (fun ω ↦ Y ω - X ω) μ := hY.sub hX
  have hZH : (∫ ω, (Y ω - X ω) ∂μ).IsTHermitian :=
    isTHermitian_integral_of_ae hZ (hle.mono fun ω hω ↦ (le_iff_sub_isTPSD.mp hω).isTHermitian)
  have hbH : (bcirc (∫ ω, (Y ω - X ω) ∂μ)).IsHermitian :=
    (TTensor.isTHermitian_iff_bcirc _).mp hZH
  refine ⟨hbH, fun v ↦ ?_⟩
  have hre : 0 ≤ (star v ⬝ᵥ bcirc (∫ ω, (Y ω - X ω) ∂μ) *ᵥ v).re := by
    change 0 ≤ quadFormReCLM v (∫ ω, (Y ω - X ω) ∂μ)
    rw [← (quadFormReCLM v).integral_comp_comm hZ]
    refine MeasureTheory.integral_nonneg_of_ae (hle.mono fun ω hω ↦ ?_)
    have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp
      ((TTensor.isTPSD_iff_bcirc _).mp (le_iff_sub_isTPSD.mp hω))
    exact (Complex.le_def.mp (hpsd.2 v)).1
  rw [Complex.le_def]
  exact ⟨hre, by simp [im_quadForm_eq_zero hbH v]⟩

/-- Strict expectation order preservation: if `X - Y` is TPD a.e. on a probability space, then
`(∫ X) - (∫ Y)` is TPD. -/
theorem isTPD_integral_sub_of_ae_isTPD {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X Y : Ω → TTensor m m p}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ)
    (hpd : ∀ᵐ ω ∂μ, (X ω - Y ω).IsTPD) :
    ((∫ ω, X ω ∂μ) - ∫ ω, Y ω ∂μ).IsTPD := by
  rw [← MeasureTheory.integral_sub hX hY, TTensor.isTPD_iff_bcirc,
    Matrix.posDef_iff_dotProduct_mulVec]
  have hZ : MeasureTheory.Integrable (fun ω ↦ X ω - Y ω) μ := hX.sub hY
  have hZH : (∫ ω, (X ω - Y ω) ∂μ).IsTHermitian :=
    isTHermitian_integral_of_ae hZ (hpd.mono fun ω hω ↦ hω.isTHermitian)
  have hbH : (bcirc (∫ ω, (X ω - Y ω) ∂μ)).IsHermitian :=
    (TTensor.isTHermitian_iff_bcirc _).mp hZH
  refine ⟨hbH, fun v hv ↦ ?_⟩
  have hre : 0 < (star v ⬝ᵥ bcirc (∫ ω, (X ω - Y ω) ∂μ) *ᵥ v).re := by
    change 0 < quadFormReCLM v (∫ ω, (X ω - Y ω) ∂μ)
    rw [← (quadFormReCLM v).integral_comp_comm hZ]
    have hf_int : MeasureTheory.Integrable (fun ω ↦ quadFormReCLM v (X ω - Y ω)) μ :=
      (quadFormReCLM v).integrable_comp hZ
    have hf_pos : ∀ᵐ ω ∂μ, 0 < quadFormReCLM v (X ω - Y ω) := hpd.mono fun ω hω ↦ by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp ((TTensor.isTPD_iff_bcirc _).mp hω)).2 hv
      exact (Complex.lt_def.mp hpos).1
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (hf_pos.mono fun _ h ↦ h.le) hf_int]
    have hae : ∀ᵐ ω ∂μ, ω ∈ Function.support (fun ω ↦ quadFormReCLM v (X ω - Y ω)) :=
      hf_pos.mono fun ω hω ↦ ne_of_gt hω
    have hsupp : μ (Function.support (fun ω ↦ quadFormReCLM v (X ω - Y ω))) = 1 := by
      have heq : (Function.support (fun ω ↦ quadFormReCLM v (X ω - Y ω)) : Set Ω) =ᵐ[μ]
          Set.univ := by
        filter_upwards [hae] with ω hω
        exact ⟨fun _ ↦ trivial, fun _ ↦ hω⟩
      rw [MeasureTheory.measure_congr heq]
      exact MeasureTheory.measure_univ
    rw [hsupp]; exact zero_lt_one
  rw [Complex.lt_def]
  exact ⟨hre, by simp [im_quadForm_eq_zero hbH v]⟩

/-- **Quadratic Jensen inequality (Eq. (41))**: for a.e. Hermitian integrable `X` with
integrable `X * X` on a probability space, `(∫ X) * (∫ X) ≤ ∫ (X * X)`. -/
theorem sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p}
    (hX : MeasureTheory.Integrable X μ)
    (hX2 : MeasureTheory.Integrable (fun ω ↦ X ω * X ω) μ)
    (hH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) :
    (∫ ω, X ω ∂μ) * (∫ ω, X ω ∂μ) ≤ ∫ ω, X ω * X ω ∂μ := by
  let M : TTensor m m p := ∫ ω, X ω ∂μ
  have hM : M.IsTHermitian := isTHermitian_integral_of_ae hX hH
  let mulR : TTensor m m p →L[ℝ] TTensor m m p :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ Z * M
        map_add' := fun A B ↦ add_mul A B M
        map_smul' := fun r A ↦ smul_mul_assoc r A M }
  let mulL : TTensor m m p →L[ℝ] TTensor m m p :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Z ↦ M * Z
        map_add' := fun A B ↦ mul_add M A B
        map_smul' := fun r A ↦ mul_smul_comm r M A }
  have hXM : MeasureTheory.Integrable (fun ω ↦ X ω * M) μ := mulR.integrable_comp hX
  have hMX : MeasureTheory.Integrable (fun ω ↦ M * X ω) μ := mulL.integrable_comp hX
  have hMM : MeasureTheory.Integrable (fun _ : Ω ↦ M * M) μ := MeasureTheory.integrable_const _
  have hsq_eq : (fun ω ↦ (X ω - M) * (X ω - M)) =
      fun ω ↦ X ω * X ω - X ω * M - M * X ω + M * M := by
    ext ω; noncomm_ring
  have hsq_int : MeasureTheory.Integrable (fun ω ↦ (X ω - M) * (X ω - M)) μ := by
    rw [hsq_eq]; exact ((hX2.sub hXM).sub hMX).add hMM
  have hnonneg : ∀ᵐ ω ∂μ, (0 : TTensor m m p) ≤ (X ω - M) * (X ω - M) :=
    hH.mono fun ω hω ↦ by
      rw [nonneg_iff_isTPSD, TTensor.isTPSD_iff_bcirc, bcirc_mul]
      have hsubH : (bcirc (X ω - M)).IsHermitian := by
        rw [bcirc_sub]
        exact ((TTensor.isTHermitian_iff_bcirc _).mp hω).sub
          ((TTensor.isTHermitian_iff_bcirc _).mp hM)
      have hmul : bcirc (X ω - M) * bcirc (X ω - M) =
          (bcirc (X ω - M))ᴴ * bcirc (X ω - M) := by rw [hsubH.eq]
      rw [hmul]
      exact Matrix.posSemidef_conjTranspose_mul_self _
  have hint_nonneg : (0 : TTensor m m p) ≤ ∫ ω, (X ω - M) * (X ω - M) ∂μ := by
    simpa [MeasureTheory.integral_zero] using
      integral_le_integral_of_ae_le (MeasureTheory.integrable_zero _ _ _) hsq_int hnonneg
  have hexpand : ∫ ω, (X ω - M) * (X ω - M) ∂μ = (∫ ω, X ω * X ω ∂μ) - M * M := by
    have hstep1 : ∫ ω, ((X ω * X ω - X ω * M - M * X ω) + M * M) ∂μ =
        (∫ ω, (X ω * X ω - X ω * M - M * X ω) ∂μ) + ∫ _ : Ω, M * M ∂μ :=
      MeasureTheory.integral_add ((hX2.sub hXM).sub hMX) hMM
    have hstep2 : ∫ ω, ((X ω * X ω - X ω * M) - M * X ω) ∂μ =
        (∫ ω, (X ω * X ω - X ω * M) ∂μ) - ∫ ω, M * X ω ∂μ :=
      MeasureTheory.integral_sub (hX2.sub hXM) hMX
    have hstep3 : ∫ ω, (X ω * X ω - X ω * M) ∂μ =
        (∫ ω, X ω * X ω ∂μ) - ∫ ω, X ω * M ∂μ :=
      MeasureTheory.integral_sub hX2 hXM
    have h1 : ∫ ω, X ω * M ∂μ = M * M := mulR.integral_comp_comm hX
    have h2 : ∫ ω, M * X ω ∂μ = M * M := mulL.integral_comp_comm hX
    rw [hsq_eq, hstep1, hstep2, hstep3, h1, h2, MeasureTheory.integral_const,
      MeasureTheory.probReal_univ, one_smul]
    abel
  rw [hexpand] at hint_nonneg
  exact le_iff_sub_isTPSD.mpr (nonneg_iff_isTPSD.mp hint_nonneg)

/-! ### 6. Spectral Pinching Map and Golden–Thompson Inequality -/

/-- Spectral projector `P_λ(C) := cfcTensor (1_{= λ}) C` for a Hermitian T-product tensor `C`. -/
noncomputable def spectralProjector {m p : ℕ} (C : TTensor m m p) (lam : ℝ) : TTensor m m p :=
  C.cfcTensor (fun x ↦ if x = lam then 1 else 0)

/-- Definitional unfolding of `spectralProjector`. -/
theorem spectralProjector_def {m p : ℕ} (C : TTensor m m p) (lam : ℝ) :
    spectralProjector C lam = C.cfcTensor (fun x ↦ if x = lam then 1 else 0) := by rfl

/-- Finite set of distinct real eigenvalues of `bcirc C` when `C` is Hermitian (and `∅`
otherwise). -/
noncomputable def spectrumFinset {m p : ℕ} (C : TTensor m m p) : Finset ℝ := by
  classical
  exact if hC : C.IsTHermitian then
    Finset.univ.image ((TTensor.isTHermitian_iff_bcirc C).mp hC).eigenvalues
  else ∅

/-- Definitional unfolding of `spectrumFinset` for Hermitian `C`. -/
theorem spectrumFinset_eq_image {m p : ℕ} {C : TTensor m m p} (hC : C.IsTHermitian) :
    spectrumFinset C =
      Finset.univ.image ((TTensor.isTHermitian_iff_bcirc C).mp hC).eigenvalues := by
  classical
  simp [spectrumFinset, (TTensor.isTHermitian_iff_bcirc C).mp hC]

/-- Spectral pinching map `P_C(X) := ∑_{λ ∈ sp(C)} P_λ(C) ⋆ X ⋆ P_λ(C)` (Eq. (42)). -/
noncomputable def pinchingMap {m p : ℕ} (C X : TTensor m m p) : TTensor m m p :=
  ∑ lam ∈ spectrumFinset C, spectralProjector C lam * X * spectralProjector C lam

/-- Definitional unfolding of `pinchingMap`. -/
theorem pinchingMap_def {m p : ℕ} (C X : TTensor m m p) :
    pinchingMap C X =
      ∑ lam ∈ spectrumFinset C, spectralProjector C lam * X * spectralProjector C lam := by rfl

private lemma eig_conj_bcirc_eq_diagonal {m p : ℕ} {C : TTensor m m p} (hC : C.IsTHermitian) :
    let hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
    let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
    Uᴴ * bcirc C * U = Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) := by
  intro hbC U
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hbC.eigenvectorUnitary
  have hspec : bcirc C = U * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * Uᴴ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hbC.spectral_theorem
  conv_lhs => rw [hspec]
  calc
    Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * Uᴴ) * U
      = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) := by
        rw [hUU, Matrix.one_mul, Matrix.mul_one]

private lemma eig_conj_bcirc_pinchingMap {m p : ℕ} [NeZero p] {C : TTensor m m p}
    (hC : C.IsTHermitian) (X : TTensor m m p) :
    let hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
    let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
    let κ := {lam : ℝ // lam ∈ spectrumFinset C}
    let f : Fin p × Fin m → κ := fun i ↦
      ⟨hbC.eigenvalues i, by
        rw [spectrumFinset_eq_image hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    Uᴴ * bcirc (pinchingMap C X) * U = Matrix.blockPinch f (Uᴴ * bcirc X * U) := by
  classical
  intro hbC U κ f
  have hUU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hbC.eigenvectorUnitary
  have hP : ∀ lam : ℝ,
      Uᴴ * bcirc (spectralProjector C lam) * U =
        Matrix.diagonal (fun i ↦ if hbC.eigenvalues i = lam then (1 : ℂ) else 0) := fun lam ↦ by
    rw [spectralProjector_def, bcirc_cfcTensor _ hC, hbC.cfc_eq, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply]
    let d : Fin p × Fin m → ℂ :=
      RCLike.ofReal ∘ (fun x : ℝ ↦ if x = lam then (1 : ℝ) else 0) ∘ hbC.eigenvalues
    change Uᴴ * (U * Matrix.diagonal d * Uᴴ) * U = _
    calc
      Uᴴ * (U * Matrix.diagonal d * Uᴴ) * U
        = (Uᴴ * U) * Matrix.diagonal d * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases hl : hbC.eigenvalues i = lam <;> simp [d, hl]
        · simp [hij]
  rw [pinchingMap_def, bcirc_sum, Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ lam ∈ spectrumFinset C,
      Uᴴ * bcirc (spectralProjector C lam * X * spectralProjector C lam) * U =
        Matrix.diagonal (fun i ↦ if hbC.eigenvalues i = lam then (1 : ℂ) else 0) *
          (Uᴴ * bcirc X * U) *
          Matrix.diagonal (fun i ↦ if hbC.eigenvalues i = lam then (1 : ℂ) else 0) :=
      fun lam _ ↦ by
    rw [bcirc_mul, bcirc_mul, ← hP lam]
    have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hbC.eigenvectorUnitary
    calc
      Uᴴ * (bcirc (spectralProjector C lam) * bcirc X * bcirc (spectralProjector C lam)) * U
        = Uᴴ * bcirc (spectralProjector C lam) * (U * Uᴴ) * bcirc X * (U * Uᴴ) *
            bcirc (spectralProjector C lam) * U := by
          rw [hUU']; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [Finset.sum_congr rfl hterm]
  ext i j
  rw [Matrix.sum_apply, Matrix.blockPinch_apply]
  have hi_mem : hbC.eigenvalues i ∈ spectrumFinset C := by
    rw [spectrumFinset_eq_image hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hsum : (∑ lam ∈ spectrumFinset C,
      (Matrix.diagonal (fun r ↦ if hbC.eigenvalues r = lam then (1 : ℂ) else 0) *
        (Uᴴ * bcirc X * U) *
        Matrix.diagonal (fun r ↦ if hbC.eigenvalues r = lam then (1 : ℂ) else 0)) i j) =
      if hbC.eigenvalues i = hbC.eigenvalues j then (Uᴴ * bcirc X * U) i j else 0 := by
    rw [Finset.sum_eq_single (hbC.eigenvalues i)]
    · simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, ↓reduceIte, one_mul]
      by_cases hij : hbC.eigenvalues i = hbC.eigenvalues j
      · simp [hij]
      · simp [hij, Ne.symm hij]
    · intro lam _ hne
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Ne.symm hne]
    · intro h; exact absurd hi_mem h
  rw [hsum]
  have hf_iff : f i = f j ↔ hbC.eigenvalues i = hbC.eigenvalues j :=
    ⟨congrArg Subtype.val, fun h ↦ Subtype.ext h⟩
  simp [hf_iff]

/-- Pinching property (1): `pinchingMap C X` commutes with `C`. -/
theorem commute_pinchingMap {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian)
    (X : TTensor m m p) :
    Commute (pinchingMap C X) C := by
  classical
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hbC.eigenvectorUnitary
  have hCdiag : Uᴴ * bcirc C * U = Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) :=
    eig_conj_bcirc_eq_diagonal hC
  let κ := {lam : ℝ // lam ∈ spectrumFinset C}
  let f : Fin p × Fin m → κ := fun i ↦
    ⟨hbC.eigenvalues i, by
      rw [spectrumFinset_eq_image hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hcomm_diag : Commute (Uᴴ * bcirc (pinchingMap C X) * U) (Uᴴ * bcirc C * U) := by
    rw [eig_conj_bcirc_pinchingMap hC X, hCdiag]
    exact Matrix.commute_blockPinch_diagonal f (Uᴴ * bcirc X * U) fun i j hij ↦ by
      have : hbC.eigenvalues i = hbC.eigenvalues j := congrArg Subtype.val hij
      simp [this]
  change pinchingMap C X * C = C * pinchingMap C X
  apply bcirc_injective
  rw [bcirc_mul, bcirc_mul]
  have h1 := congrArg (fun M ↦ U * M * Uᴴ) hcomm_diag.eq
  have hL : U * ((Uᴴ * bcirc (pinchingMap C X) * U) * (Uᴴ * bcirc C * U)) * Uᴴ =
      bcirc (pinchingMap C X) * bcirc C := by
    calc
      _ = (U * Uᴴ) * bcirc (pinchingMap C X) * (U * Uᴴ) * bcirc C * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = bcirc (pinchingMap C X) * bcirc C := by rw [hUU']; simp
  have hR : U * ((Uᴴ * bcirc C * U) * (Uᴴ * bcirc (pinchingMap C X) * U)) * Uᴴ =
      bcirc C * bcirc (pinchingMap C X) := by
    calc
      _ = (U * Uᴴ) * bcirc C * (U * Uᴴ) * bcirc (pinchingMap C X) * (U * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = bcirc C * bcirc (pinchingMap C X) := by rw [hUU']; simp
  rw [hL, hR] at h1
  exact h1

/-- Pinching property (2): `(pinchingMap C X * C).trace = (X * C).trace`. -/
theorem trace_pinchingMap_mul {m p : ℕ} [NeZero p] {C : TTensor m m p} (hC : C.IsTHermitian)
    (X : TTensor m m p) :
    (pinchingMap C X * C).trace = (X * C).trace := by
  classical
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hbC.eigenvectorUnitary
  have hCdiag : Uᴴ * bcirc C * U = Matrix.diagonal (RCLike.ofReal ∘ hbC.eigenvalues) :=
    eig_conj_bcirc_eq_diagonal hC
  let κ := {lam : ℝ // lam ∈ spectrumFinset C}
  let f : Fin p × Fin m → κ := fun i ↦
    ⟨hbC.eigenvalues i, by
      rw [spectrumFinset_eq_image hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have htr_conj : ∀ A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ,
      (A * bcirc C).trace = (Uᴴ * A * U * (Uᴴ * bcirc C * U)).trace := fun A ↦ by
    symm
    calc
      (Uᴴ * A * U * (Uᴴ * bcirc C * U)).trace
        = (U * (Uᴴ * A * U * (Uᴴ * bcirc C))).trace := by
          rw [← Matrix.mul_assoc _ _ U, Matrix.trace_mul_comm]
      _ = ((U * Uᴴ) * A * (U * Uᴴ) * bcirc C).trace := by
          congr 1; simp only [Matrix.mul_assoc]
      _ = (A * bcirc C).trace := by rw [hUU']; simp
  rw [TTensor.trace_def, TTensor.trace_def, bcirc_mul, bcirc_mul,
    htr_conj (bcirc (pinchingMap C X)), htr_conj (bcirc X),
    eig_conj_bcirc_pinchingMap hC X, hCdiag]
  exact Matrix.trace_blockPinch_mul_diagonal f (Uᴴ * bcirc X * U) _

/-- Pinching property (3): for TPSD `X`, `((spectrumFinset C).card : ℝ)⁻¹ • X ≤ pinchingMap C X`. -/
theorem inv_card_smul_le_pinchingMap {m p : ℕ} [NeZero p] {C X : TTensor m m p}
    (hC : C.IsTHermitian) (hX : X.IsTPSD) :
    ((spectrumFinset C).card : ℝ)⁻¹ • X ≤ pinchingMap C X := by
  classical
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  let U : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ := hbC.eigenvectorUnitary
  have hUU' : U * Uᴴ = 1 := Unitary.coe_mul_star_self hbC.eigenvectorUnitary
  let κ := {lam : ℝ // lam ∈ spectrumFinset C}
  let f : Fin p × Fin m → κ := fun i ↦
    ⟨hbC.eigenvalues i, by
      rw [spectrumFinset_eq_image hC]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hUXU : (Uᴴ * bcirc X * U).PosSemidef :=
    ((TTensor.isTPSD_iff_bcirc X).mp hX).conjTranspose_mul_mul_same U
  have hle := Matrix.smul_le_blockPinch_complex f hUXU
  rw [Fintype.card_coe, ← eig_conj_bcirc_pinchingMap hC X] at hle
  have hsub := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same Uᴴ
  rw [Matrix.conjTranspose_conjTranspose] at hsub
  have heq : U * (Uᴴ * bcirc (pinchingMap C X) * U -
      ((spectrumFinset C).card : ℝ)⁻¹ • (Uᴴ * bcirc X * U)) * Uᴴ =
      bcirc (pinchingMap C X) - ((spectrumFinset C).card : ℝ)⁻¹ • bcirc X := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have h1 : ∀ A : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ,
        U * (Uᴴ * A * U) * Uᴴ = A := fun A ↦ by
      calc
        U * (Uᴴ * A * U) * Uᴴ = (U * Uᴴ) * A * (U * Uᴴ) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hUU', Matrix.one_mul, Matrix.mul_one]
    rw [h1, h1]
  rw [heq] at hsub
  rw [le_iff_bcirc_le, bcirc_smul_real, Matrix.le_iff]
  exact hsub

/-- **Theorem 1.2 (Golden–Thompson inequality for T-product tensors, real-part form)**:
`Re Tr(exp(C + D)) ≤ Re Tr(exp(C) ⋆ exp(D))` for Hermitian `C, D`. -/
theorem golden_thompson_ttensor {m p : ℕ} {C D : TTensor m m p}
    (hC : C.IsTHermitian) (hD : D.IsTHermitian) :
    (C + D).exp.trace.re ≤ (tprod C.exp D.exp).trace.re := by
  rw [TTensor.trace_def, TTensor.trace_def, bcirc_exp, bcirc_add, bcirc_tprod, bcirc_exp,
    bcirc_exp]
  exact Matrix.re_trace_exp_add_le_re_trace_exp_mul_exp
    ((TTensor.isTHermitian_iff_bcirc C).mp hC) ((TTensor.isTHermitian_iff_bcirc D).mp hD)

/-- **Theorem 1.2 (Golden–Thompson inequality for T-product tensors, `ComplexOrder` form)**:
`Tr(exp(C + D)) ≤ Tr(exp(C) ⋆ exp(D))` for Hermitian `C, D`. -/
theorem golden_thompson_ttensor_complex {m p : ℕ} {C D : TTensor m m p}
    (hC : C.IsTHermitian) (hD : D.IsTHermitian) :
    (C + D).exp.trace ≤ (tprod C.exp D.exp).trace := by
  have hbC := (TTensor.isTHermitian_iff_bcirc C).mp hC
  have hbD := (TTensor.isTHermitian_iff_bcirc D).mp hD
  rw [Complex.le_def]
  refine ⟨golden_thompson_ttensor hC hD, ?_⟩
  have h1 : (C + D).exp.trace.im = 0 := by
    rw [TTensor.trace_def, bcirc_exp, bcirc_add]
    have hH : (NormedSpace.exp (bcirc C + bcirc D)).IsHermitian :=
      (hbC.add hbD).posDef_exp.isHermitian
    have hconj : star (NormedSpace.exp (bcirc C + bcirc D)).trace =
        (NormedSpace.exp (bcirc C + bcirc D)).trace := by
      rw [← Matrix.trace_conjTranspose, hH.eq]
    exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)
  have h2 : (tprod C.exp D.exp).trace.im = 0 := by
    rw [TTensor.trace_def, bcirc_tprod, bcirc_exp, bcirc_exp]
    exact Matrix.im_trace_exp_mul_exp_eq_zero hbC hbD
  rw [h1, h2]

end Papers.arxiv_2107_06285
