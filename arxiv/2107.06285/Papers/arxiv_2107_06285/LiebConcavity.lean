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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2107_06285.JensenKlein
public import Papers.arxiv_2107_06285.TraceAnalysis

import PaperLib.Analysis.Matrix.LiebConcavity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Relative Entropy, Perspective Functions, Lieb's Concavity Theorem, and Tensor Cumulants

Formalizes Sections 3.3 and 3.4 of Shih Yu Chang and Yimin Wei, *T-product Tensors—Part I:
Inequalities* (`arXiv:2107.06285v2`, `T-Product_I_Inequalities_0810.tex`), under standard Lean
axioms.

## Source correspondence

- Definition 3 (relative entropy for tensors, Section 3.3):
  `TTensor.relativeEntropyC`, `TTensor.relativeEntropy`, `im_relativeEntropyC_eq_zero`,
  `ofReal_relativeEntropy_eq`, `relativeEntropy_eq_sum_fourierSlice`.
- Lemma 10 (perspective functions, Section 3.3): `perspectiveFunc`,
  `effrosPerspective`, `effrosPerspective_eq_perspectiveFunc`, `effrosPerspective_jointly_convex`,
  `perspectiveFunc_jointly_convex`.
- Lemma 11 (joint convexity of relative entropy, Section 3.3):
  `joint_convexity_relativeEntropy`, `convexOn_relativeEntropy`.
- Variational formula & Theorem 1.5 (Lieb's concavity theorem, Sections 1.2 and 3.3):
  `re_trace_ge_of_klein_mul_log`, `re_trace_exp_add_log_ge`,
  `re_trace_exp_add_log_eq_at_exp`, `re_trace_exp_add_log_eq_sSup`,
  `lieb_concavity_ttensor_apply`, `lieb_concavity_ttensor`.
- Corollary 2 (Section 3.3): `TTensor.exp_mem_Icc_of_norm_le`,
  `integrable_exp_of_ae_norm_le`, `isTPD_integral_exp_of_ae_norm_le`,
  `integrable_re_trace_exp_add_of_ae_norm_le`, `cor_lieb_concavity_expectation`,
  `cor_lieb_concavity_finset`.
- Section 3.4 (tensor MGF, CGF, and cumulants): `TTensor.mgf`, `TTensor.cgf`,
  `TTensor.cumulant₁`, `TTensor.cumulant₂`, `hasSum_mgf`, `mgf_eq_tsum`, `hasDerivAt_mgf_zero`,
  `hasDerivAt_cgf_zero`, `hasDerivAt_deriv_cgf_zero`, `iteratedDeriv_two_cgf_zero`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2107_06285

/-! ### Internal Algebraic and Analytic Helpers -/

private lemma isTHermitian_smul_real {m p : ℕ} {A : TTensor m m p} (hA : A.IsTHermitian) (r : ℝ) :
    (r • A).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_smul_real, Matrix.IsHermitian,
    Matrix.conjTranspose_smul, star_trivial, ((TTensor.isTHermitian_iff_bcirc A).mp hA).eq]

private lemma isTHermitian_add {m p : ℕ} {A B : TTensor m m p} (hA : A.IsTHermitian)
    (hB : B.IsTHermitian) : (A + B).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_add]
  exact ((TTensor.isTHermitian_iff_bcirc A).mp hA).add ((TTensor.isTHermitian_iff_bcirc B).mp hB)

private lemma isTHermitian_sub {m p : ℕ} {A B : TTensor m m p} (hA : A.IsTHermitian)
    (hB : B.IsTHermitian) : (A - B).IsTHermitian := by
  rw [TTensor.isTHermitian_iff_bcirc, bcirc_sub]
  exact ((TTensor.isTHermitian_iff_bcirc A).mp hA).sub ((TTensor.isTHermitian_iff_bcirc B).mp hB)

private lemma isTHermitian_log {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTHermitian) :
    A.log.IsTHermitian := TTensor.log_eq_cfcTensor A ▸ isTHermitian_cfcTensor Real.log hA

private lemma isTPD_convex_combo {m p : ℕ} {A B : TTensor m m p} (hA : A.IsTPD) (hB : B.IsTPD)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : (a • A + b • B).IsTPD := by
  rw [TTensor.isTPD_iff_bcirc, bcirc_add, bcirc_smul_real, bcirc_smul_real]
  have hbA := (TTensor.isTPD_iff_bcirc A).mp hA; have hbB := (TTensor.isTPD_iff_bcirc B).mp hB
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hbB
  · rcases hb.eq_or_lt with rfl | hb'
    · obtain rfl : a = 1 := by linarith
      simpa using hbA
    · exact (hbA.smul ha').add (hbB.smul hb')

private lemma convex_isTPD (m p : ℕ) : Convex ℝ {A : TTensor m m p | A.IsTPD} :=
  fun _ hA _ hB _ _ ha hb hab ↦ isTPD_convex_combo hA hB ha hb hab

private lemma im_trace_tprod_eq_zero {m p : ℕ} {A B : TTensor m m p}
    (hA : A.IsTHermitian) (hB : B.IsTHermitian) : (tprod A B).trace.im = 0 := by
  have hconj : star (tprod A B).trace = (tprod A B).trace := by
    rw [← trace_conjTranspose, TTensor.conjTranspose_tprod,
      (TTensor.isTHermitian_def A).mp hA, (TTensor.isTHermitian_def B).mp hB, trace_tprod_comm]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hconj)

private lemma trace_smul_real {m p : ℕ} (r : ℝ) (C : TTensor m m p) :
    (r • C).trace = (r : ℂ) * C.trace := by
  rw [show r • C = (r : ℂ) • C from TTensor.ext_apply fun _ _ _ ↦ by simp, trace_smul]

private lemma smul_real_tprod {m n k p : ℕ} (r : ℝ) (A : TTensor m n p) (B : TTensor n k p) :
    tprod (r • A) B = r • tprod A B := bcirc_injective (by simp)

private lemma tprod_smul_real {m n k p : ℕ} (r : ℝ) (A : TTensor m n p) (B : TTensor n k p) :
    tprod A (r • B) = r • tprod A B := bcirc_injective (by simp)

private lemma cfcTensor_mul {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTHermitian)
    (f g : ℝ → ℝ) : tprod (A.cfcTensor f) (A.cfcTensor g) = A.cfcTensor (fun x ↦ f x * g x) :=
  bcirc_injective <| by
    rw [bcirc_tprod, bcirc_cfcTensor f hA, bcirc_cfcTensor g hA, bcirc_cfcTensor _ hA,
      ← cfc_mul f g (bcirc A) ((bcirc A).finite_real_spectrum.continuousOn _)
        ((bcirc A).finite_real_spectrum.continuousOn _)]

private lemma cfcTensor_congr_pos {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTPD)
    {f g : ℝ → ℝ} (hfg : ∀ x > 0, f x = g x) : A.cfcTensor f = A.cfcTensor g := by
  have hbA := (TTensor.isTPD_iff_bcirc A).mp hA
  apply bcirc_injective; rw [bcirc_cfcTensor f hA.isTHermitian, bcirc_cfcTensor g hA.isTHermitian]
  refine cfc_congr fun x hx ↦ ?_
  rcases hbA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx with ⟨i, rfl⟩
  exact hfg _ (hbA.eigenvalues_pos i)

private lemma cfcTensor_id {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTHermitian) :
    A.cfcTensor id = A := bcirc_injective <| by
  rw [bcirc_cfcTensor id hA]
  exact cfc_id ℝ (bcirc A)
    (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp ((TTensor.isTHermitian_iff_bcirc A).mp hA))

private lemma cfcTensor_const_one {m p : ℕ} [NeZero p] {A : TTensor m m p} (hA : A.IsTHermitian) :
    A.cfcTensor (fun _ ↦ 1) = idTensor m p := bcirc_injective <| by
  rw [bcirc_cfcTensor _ hA, bcirc_idTensor]
  exact cfc_const_one ℝ (bcirc A)
    (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp ((TTensor.isTHermitian_iff_bcirc A).mp hA))

private lemma cfcTensor_mul_congr_pos {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTPD)
    {f g h : ℝ → ℝ} (hfg : ∀ x > 0, f x * g x = h x) :
    tprod (Y.cfcTensor f) (Y.cfcTensor g) = Y.cfcTensor h :=
  (cfcTensor_mul hY.isTHermitian f g).trans (cfcTensor_congr_pos hY hfg)

private lemma cfcTensor_sqrt_mul_sqrt {m p : ℕ} [NeZero p] {Y : TTensor m m p} (hY : Y.IsTPD) :
    tprod (Y.cfcTensor Real.sqrt) (Y.cfcTensor Real.sqrt) = Y :=
  (cfcTensor_mul_congr_pos hY fun _ hx ↦ Real.mul_self_sqrt hx.le).trans
    (cfcTensor_id hY.isTHermitian)

private lemma cfcTensor_inv_sqrt_mul_inv_sqrt {m p : ℕ} [NeZero p] {Y : TTensor m m p}
    (hY : Y.IsTPD) :
    tprod (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) =
      Y.cfcTensor (fun x ↦ x⁻¹) :=
  cfcTensor_mul_congr_pos hY fun _ hx ↦ by rw [← mul_inv, Real.mul_self_sqrt hx.le]

private lemma cfcTensor_sqrt_mul_inv_sqrt {m p : ℕ} [NeZero p] {Y : TTensor m m p}
    (hY : Y.IsTPD) :
    tprod (Y.cfcTensor Real.sqrt) (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) = idTensor m p :=
  (cfcTensor_mul_congr_pos hY fun _ hx ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne').trans
    (cfcTensor_const_one hY.isTHermitian)

private lemma cfcTensor_inv_sqrt_mul_sqrt {m p : ℕ} [NeZero p] {Y : TTensor m m p}
    (hY : Y.IsTPD) :
    tprod (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) (Y.cfcTensor Real.sqrt) = idTensor m p :=
  (cfcTensor_mul_congr_pos hY fun _ hx ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne').trans
    (cfcTensor_const_one hY.isTHermitian)

private lemma cfcTensor_comm_of_comm {m p : ℕ} [NeZero p] {X Y : TTensor m m p}
    (hY : Y.IsTHermitian) (hcomm : tprod X Y = tprod Y X) (g : ℝ → ℝ) :
    tprod (Y.cfcTensor g) X = tprod X (Y.cfcTensor g) := by
  have hbY := (TTensor.isTHermitian_iff_bcirc Y).mp hY
  apply bcirc_injective; rw [bcirc_tprod, bcirc_tprod, bcirc_cfcTensor g hY]
  exact hbY.cfc_mul_eq_mul_cfc hbY (by rw [← bcirc_tprod, ← bcirc_tprod, hcomm]) g

private lemma tprod_conj_le_tprod_conj {m p : ℕ} {A B : TTensor m m p}
    (hAB : A ≤ B) (C : TTensor m m p) :
    tprod (tprod C.conjTranspose A) C ≤ tprod (tprod C.conjTranspose B) C := by
  rw [le_iff_bcirc_le, Matrix.le_iff] at hAB ⊢
  rw [bcirc_tprod, bcirc_tprod, bcirc_tprod, bcirc_tprod, bcirc_conjTranspose,
    show (bcirc C)ᴴ * bcirc B * bcirc C - (bcirc C)ᴴ * bcirc A * bcirc C =
      (bcirc C)ᴴ * (bcirc B - bcirc A) * bcirc C by rw [← Matrix.sub_mul, ← Matrix.mul_sub]]
  exact hAB.conjTranspose_mul_mul_same (bcirc C)

/-! ### 1. Definition 3: Quantum Relative Entropy for T-Product Tensors -/

/-- Complex-valued relative entropy `D(A ∥ B) = Tr(A ⋆ (log A - log B))`
(Definition 3, Eq. (52)). -/
noncomputable def TTensor.relativeEntropyC {m p : ℕ} (A B : TTensor m m p) : ℂ :=
  (tprod A (A.log - B.log)).trace

/-- Definitional unfolding of `TTensor.relativeEntropyC`. -/
theorem TTensor.relativeEntropyC_def {m p : ℕ} (A B : TTensor m m p) :
    TTensor.relativeEntropyC A B = (tprod A (A.log - B.log)).trace := by rfl

/-- Real-valued relative entropy `Re Tr(A ⋆ (log A - log B))` for T-product tensors. -/
noncomputable def TTensor.relativeEntropy {m p : ℕ} (A B : TTensor m m p) : ℝ :=
  (TTensor.relativeEntropyC A B).re

/-- Definitional unfolding of `TTensor.relativeEntropy`. -/
theorem TTensor.relativeEntropy_def {m p : ℕ} (A B : TTensor m m p) :
    TTensor.relativeEntropy A B = (TTensor.relativeEntropyC A B).re := by rfl

/-- The imaginary part of `TTensor.relativeEntropyC A B` vanishes for TPD `A, B`. -/
theorem im_relativeEntropyC_eq_zero {m p : ℕ} {A B : TTensor m m p}
    (hA : A.IsTPD) (hB : B.IsTPD) : (TTensor.relativeEntropyC A B).im = 0 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h0 : tprod A (A.log - B.log) = 0 := TTensor.ext_apply fun _ _ k ↦ Fin.elim0 k
    simp [TTensor.relativeEntropyC_def, h0]
  · have : NeZero p := ⟨Nat.ne_of_gt hp⟩
    rw [TTensor.relativeEntropyC_def]
    exact im_trace_tprod_eq_zero hA.isTHermitian
      (isTHermitian_sub (isTHermitian_log hA.isTHermitian) (isTHermitian_log hB.isTHermitian))

/-- For TPD `A, B`, `TTensor.relativeEntropyC A B` equals the coercion of
`TTensor.relativeEntropy A B`. -/
theorem ofReal_relativeEntropy_eq {m p : ℕ} {A B : TTensor m m p}
    (hA : A.IsTPD) (hB : B.IsTPD) :
    ((TTensor.relativeEntropy A B : ℝ) : ℂ) = TTensor.relativeEntropyC A B :=
  Complex.ext (by simp [TTensor.relativeEntropy_def]) (by simp [im_relativeEntropyC_eq_zero hA hB])

/-- Fourier-slice decomposition of `TTensor.relativeEntropy`. -/
theorem relativeEntropy_eq_sum_fourierSlice {m p : ℕ} [NeZero p] {A B : TTensor m m p}
    (hA : A.IsTHermitian) (hB : B.IsTHermitian) :
    TTensor.relativeEntropy A B =
      ∑ k : Fin p,
        ((fourierSlice A k) *
          (cfc Real.log (fourierSlice A k) - cfc Real.log (fourierSlice B k))).trace.re := by
  rw [TTensor.relativeEntropy_def, TTensor.relativeEntropyC_def,
    trace_eq_sum_trace_fourierSlice, Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [fourierSlice_tprod, fourierSlice_sub, fourierSlice_log hA, fourierSlice_log hB]

/-! ### 2. Perspective Functions and Joint Convexity (`lma:perspective func`) -/

/-- Commuting perspective function `h(X, Y) = f(X ⋆ Y⁻¹) ⋆ Y` (Eq. (53)). -/
noncomputable def perspectiveFunc {m p : ℕ} (f : ℝ → ℝ) (X Y : TTensor m m p) : TTensor m m p :=
  tprod ((tprod X (Y.cfcTensor (fun x ↦ x⁻¹))).cfcTensor f) Y

/-- Definitional unfolding of `perspectiveFunc`. -/
theorem perspectiveFunc_def {m p : ℕ} (f : ℝ → ℝ) (X Y : TTensor m m p) :
    perspectiveFunc f X Y = tprod ((tprod X (Y.cfcTensor (fun x ↦ x⁻¹))).cfcTensor f) Y := by rfl

/-- Symmetric (Effros) perspective function `Y^{1/2} ⋆ f(Y^{-1/2} ⋆ X ⋆ Y^{-1/2}) ⋆ Y^{1/2}`. -/
noncomputable def effrosPerspective {m p : ℕ} (f : ℝ → ℝ) (X Y : TTensor m m p) :
    TTensor m m p :=
  tprod (tprod (Y.cfcTensor Real.sqrt)
    ((tprod (tprod (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) X)
      (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹))).cfcTensor f))
    (Y.cfcTensor Real.sqrt)

/-- Definitional unfolding of `effrosPerspective`. -/
theorem effrosPerspective_def {m p : ℕ} (f : ℝ → ℝ) (X Y : TTensor m m p) :
    effrosPerspective f X Y =
      tprod (tprod (Y.cfcTensor Real.sqrt)
        ((tprod (tprod (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) X)
          (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹))).cfcTensor f))
        (Y.cfcTensor Real.sqrt) := by rfl

private lemma tprod_inv_sqrt_conj_eq_of_comm {m p : ℕ} [NeZero p] {X Y : TTensor m m p}
    (hY : Y.IsTPD) (hcomm : tprod X Y = tprod Y X) :
    tprod (tprod (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) X)
        (Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) =
      tprod X (Y.cfcTensor (fun x ↦ x⁻¹)) := by
  rw [cfcTensor_comm_of_comm hY.isTHermitian hcomm (fun x ↦ (Real.sqrt x)⁻¹),
    tprod_assoc, cfcTensor_inv_sqrt_mul_inv_sqrt hY]

/-- For Hermitian `X` and TPD `Y` that commute (`X ⋆ Y = Y ⋆ X`), `effrosPerspective` coincides
with `perspectiveFunc`. -/
theorem effrosPerspective_eq_perspectiveFunc {m p : ℕ} [NeZero p] (f : ℝ → ℝ)
    {X Y : TTensor m m p} (hX : X.IsTHermitian) (hY : Y.IsTPD)
    (hcomm : tprod X Y = tprod Y X) :
    effrosPerspective f X Y = perspectiveFunc f X Y := by
  set S := Y.cfcTensor Real.sqrt; set Yinv := Y.cfcTensor (fun x ↦ x⁻¹)
  have hcomm_Yinv : tprod Yinv X = tprod X Yinv :=
    cfcTensor_comm_of_comm hY.isTHermitian hcomm (fun x ↦ x⁻¹)
  have hcomm_S : tprod S X = tprod X S :=
    cfcTensor_comm_of_comm hY.isTHermitian hcomm Real.sqrt
  have hXYinv_H : (tprod X Yinv).IsTHermitian := by
    rw [TTensor.isTHermitian_def, TTensor.conjTranspose_tprod,
      (TTensor.isTHermitian_def _).mp (isTHermitian_cfcTensor _ hY.isTHermitian),
      (TTensor.isTHermitian_def X).mp hX, hcomm_Yinv]
  have hS_comm_Yinv : tprod S Yinv = tprod Yinv S := by
    simp only [S, Yinv, cfcTensor_mul hY.isTHermitian]; congr 1; funext x; ring
  have hS_comm_XYinv : tprod S (tprod X Yinv) = tprod (tprod X Yinv) S := by
    rw [← tprod_assoc, hcomm_S, tprod_assoc, hS_comm_Yinv, ← tprod_assoc]
  have hcomm_f := cfcTensor_comm_of_comm hXYinv_H hS_comm_XYinv f
  rw [effrosPerspective_def, perspectiveFunc_def, tprod_inv_sqrt_conj_eq_of_comm hY hcomm]
  change tprod (tprod S ((tprod X Yinv).cfcTensor f)) S = tprod ((tprod X Yinv).cfcTensor f) Y
  rw [← hcomm_f, tprod_assoc, cfcTensor_sqrt_mul_sqrt hY]

private lemma effros_branch_identities {m p : ℕ} [NeZero p]
    {X₁ Y₁ Y : TTensor m m p} (hY₁ : Y₁.IsTPD) (hY : Y.IsTPD) {c : ℝ} (hc : 0 ≤ c) (f : ℝ → ℝ) :
    let S := Y.cfcTensor Real.sqrt; let Sinv := Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)
    let S₁ := Y₁.cfcTensor Real.sqrt; let S₁inv := Y₁.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)
    let C := Real.sqrt c • tprod S₁ Sinv; let Z := tprod (tprod S₁inv X₁) S₁inv
    tprod C.conjTranspose C = c • tprod (tprod Sinv Y₁) Sinv ∧
    tprod (tprod C.conjTranspose Z) C = c • tprod (tprod Sinv X₁) Sinv ∧
    tprod (tprod S (tprod (tprod C.conjTranspose (Z.cfcTensor f)) C)) S =
      c • effrosPerspective f X₁ Y₁ := by
  intro S Sinv S₁ S₁inv C Z
  have hCadj : C.conjTranspose = Real.sqrt c • tprod Sinv S₁ := by
    dsimp only [C]
    rw [← star_eq_conjTranspose, star_smul, star_trivial, star_eq_conjTranspose,
      TTensor.conjTranspose_tprod,
      (TTensor.isTHermitian_def Sinv).mp (isTHermitian_cfcTensor _ hY.isTHermitian),
      (TTensor.isTHermitian_def S₁).mp (isTHermitian_cfcTensor Real.sqrt hY₁.isTHermitian)]
  have hS₁sq : bcirc S₁ * bcirc S₁ = bcirc Y₁ := by rw [← bcirc_tprod, cfcTensor_sqrt_mul_sqrt hY₁]
  have h1L : bcirc S₁ * bcirc S₁inv = 1 := by
    rw [← bcirc_tprod, cfcTensor_sqrt_mul_inv_sqrt hY₁, bcirc_idTensor]
  have h1R : bcirc S₁inv * bcirc S₁ = 1 := by
    rw [← bcirc_tprod, cfcTensor_inv_sqrt_mul_sqrt hY₁, bcirc_idTensor]
  have hYL : bcirc S * bcirc Sinv = 1 := by
    rw [← bcirc_tprod, cfcTensor_sqrt_mul_inv_sqrt hY, bcirc_idTensor]
  have hYR : bcirc Sinv * bcirc S = 1 := by
    rw [← bcirc_tprod, cfcTensor_inv_sqrt_mul_sqrt hY, bcirc_idTensor]
  refine ⟨?_, ?_, ?_⟩
  · rw [hCadj]; dsimp only [C]
    rw [smul_real_tprod, tprod_smul_real, smul_smul, Real.mul_self_sqrt hc]
    exact congrArg (c • ·) <| bcirc_injective <| by
      simp only [bcirc_tprod, Matrix.mul_assoc, ← Matrix.mul_assoc (bcirc S₁) (bcirc S₁), hS₁sq]
  · rw [hCadj]; dsimp only [C, Z]
    simp only [smul_real_tprod, tprod_smul_real, smul_smul, Real.mul_self_sqrt hc]
    exact congrArg (c • ·) <| bcirc_injective <| by
      simp only [bcirc_tprod, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bcirc S₁) (bcirc S₁inv), h1L, Matrix.one_mul,
        ← Matrix.mul_assoc (bcirc S₁inv) (bcirc S₁), h1R, Matrix.one_mul]
  · rw [hCadj]; dsimp only [C]
    simp only [smul_real_tprod, tprod_smul_real, smul_smul, Real.mul_self_sqrt hc,
      effrosPerspective_def]
    exact congrArg (c • ·) <| bcirc_injective <| by
      simp only [bcirc_tprod, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (bcirc S) (bcirc Sinv), hYL, Matrix.one_mul, hYR, Matrix.mul_one]

/-- Joint convexity of the symmetric (Effros) perspective function via Jensen's T-product
operator inequality. -/
theorem effrosPerspective_jointly_convex {m p : ℕ} [NeZero p]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : IsTTensorConvexOn I f)
    {X₁ X₂ Y₁ Y₂ : TTensor m m p}
    (hX₁ : X₁.IsTHermitian) (hX₂ : X₂.IsTHermitian) (hY₁ : Y₁.IsTPD) (hY₂ : Y₂.IsTPD)
    (hI₁ : spectrum ℝ (bcirc (tprod (tprod (Y₁.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) X₁)
      (Y₁.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)))) ⊆ I)
    (hI₂ : spectrum ℝ (bcirc (tprod (tprod (Y₂.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)) X₂)
      (Y₂.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)))) ⊆ I)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    effrosPerspective f (t • X₁ + (1 - t) • X₂) (t • Y₁ + (1 - t) • Y₂) ≤
      t • effrosPerspective f X₁ Y₁ + (1 - t) • effrosPerspective f X₂ Y₂ := by
  set X := t • X₁ + (1 - t) • X₂; set Y := t • Y₁ + (1 - t) • Y₂
  have hY : Y.IsTPD := isTPD_convex_combo hY₁ hY₂ ht0 (sub_nonneg.mpr ht1) (by ring)
  set S := Y.cfcTensor Real.sqrt; set Sinv := Y.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)
  set S₁ := Y₁.cfcTensor Real.sqrt; set S₁inv := Y₁.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)
  set S₂ := Y₂.cfcTensor Real.sqrt; set S₂inv := Y₂.cfcTensor (fun x ↦ (Real.sqrt x)⁻¹)
  obtain ⟨hC0, hZ0, hR0⟩ := effros_branch_identities (X₁ := X₁) hY₁ hY ht0 f
  obtain ⟨hC1, hZ1, hR1⟩ := effros_branch_identities (X₁ := X₂) hY₂ hY (sub_nonneg.mpr ht1) f
  let Z : Fin 2 → TTensor m m p :=
    ![tprod (tprod S₁inv X₁) S₁inv, tprod (tprod S₂inv X₂) S₂inv]
  let C : Fin 2 → TTensor m m p :=
    ![Real.sqrt t • tprod S₁ Sinv, Real.sqrt (1 - t) • tprod S₂ Sinv]
  have hconjH : ∀ {U V : TTensor m m p}, U.IsTHermitian → V.IsTHermitian →
      (tprod (tprod V U) V).IsTHermitian := fun hU hV ↦ by
    rw [TTensor.isTHermitian_def, TTensor.conjTranspose_tprod, TTensor.conjTranspose_tprod,
      (TTensor.isTHermitian_def _).mp hV, (TTensor.isTHermitian_def _).mp hU, tprod_assoc]
  have hZ_H : ∀ i : Fin 2, (Z i).IsTHermitian := fun i ↦ by
    fin_cases i
    · exact hconjH hX₁ (isTHermitian_cfcTensor _ hY₁.isTHermitian)
    · exact hconjH hX₂ (isTHermitian_cfcTensor _ hY₂.isTHermitian)
  have hC_sum : ∑ i : Fin 2, tprod (C i).conjTranspose (C i) = idTensor m p := by
    rw [Fin.sum_univ_two]; dsimp only [C, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hC0, hC1, ← smul_real_tprod, ← tprod_smul_real, ← smul_real_tprod, ← tprod_smul_real,
      ← add_tprod, ← tprod_add]
    apply bcirc_injective; simp only [bcirc_tprod, bcirc_idTensor]
    change bcirc Sinv * bcirc Y * bcirc Sinv = 1
    rw [show bcirc Y = bcirc S * bcirc S by rw [← bcirc_tprod, cfcTensor_sqrt_mul_sqrt hY],
      ← Matrix.mul_assoc (bcirc Sinv) (bcirc S), Matrix.mul_assoc (bcirc Sinv * bcirc S),
      show bcirc Sinv * bcirc S = 1 by
        rw [← bcirc_tprod, cfcTensor_inv_sqrt_mul_sqrt hY, bcirc_idTensor],
      Matrix.one_mul,
      show bcirc S * bcirc Sinv = 1 by
        rw [← bcirc_tprod, cfcTensor_sqrt_mul_inv_sqrt hY, bcirc_idTensor]]
  have harg : ∑ i : Fin 2, tprod (tprod (C i).conjTranspose (Z i)) (C i) =
      tprod (tprod Sinv X) Sinv := by
    rw [Fin.sum_univ_two]; dsimp only [C, Z, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hZ0, hZ1, ← smul_real_tprod, ← tprod_smul_real, ← smul_real_tprod, ← tprod_smul_real,
      ← add_tprod, ← tprod_add]
  have hjensen := jensen_ttensor_inequality hI hf Z C hZ_H (fun i ↦ by fin_cases i <;> assumption)
    hC_sum
  rw [harg] at hjensen
  have hconj := tprod_conj_le_tprod_conj hjensen S
  rw [(TTensor.isTHermitian_def S).mp (isTHermitian_cfcTensor Real.sqrt hY.isTHermitian)] at hconj
  refine hconj.trans_eq ?_
  rw [Fin.sum_univ_two, tprod_add, add_tprod]; exact congrArg₂ (· + ·) hR0 hR1

/-- **Lemma `lma:perspective func` (repaired)**: joint convexity of `perspectiveFunc f X Y` for
T-product tensor convex `f`, Hermitian `X₁, X₂`, TPD `Y₁, Y₂`, and commuting pairs `(X₁, Y₁)`,
`(X₂, Y₂)`, and `(t X₁ + (1 - t) X₂, t Y₁ + (1 - t) Y₂)`. -/
theorem perspectiveFunc_jointly_convex {m p : ℕ} [NeZero p]
    {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} (hf : IsTTensorConvexOn I f)
    {X₁ X₂ Y₁ Y₂ : TTensor m m p}
    (hX₁ : X₁.IsTHermitian) (hX₂ : X₂.IsTHermitian) (hY₁ : Y₁.IsTPD) (hY₂ : Y₂.IsTPD)
    (hcomm₁ : tprod X₁ Y₁ = tprod Y₁ X₁) (hcomm₂ : tprod X₂ Y₂ = tprod Y₂ X₂)
    (hI₁ : spectrum ℝ (bcirc (tprod X₁ (Y₁.cfcTensor (fun x ↦ x⁻¹)))) ⊆ I)
    (hI₂ : spectrum ℝ (bcirc (tprod X₂ (Y₂.cfcTensor (fun x ↦ x⁻¹)))) ⊆ I)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcomm : tprod (t • X₁ + (1 - t) • X₂) (t • Y₁ + (1 - t) • Y₂) =
      tprod (t • Y₁ + (1 - t) • Y₂) (t • X₁ + (1 - t) • X₂)) :
    perspectiveFunc f (t • X₁ + (1 - t) • X₂) (t • Y₁ + (1 - t) • Y₂) ≤
      t • perspectiveFunc f X₁ Y₁ + (1 - t) • perspectiveFunc f X₂ Y₂ := by
  have hX : (t • X₁ + (1 - t) • X₂).IsTHermitian :=
    isTHermitian_add (isTHermitian_smul_real hX₁ t) (isTHermitian_smul_real hX₂ (1 - t))
  have hY : (t • Y₁ + (1 - t) • Y₂).IsTPD :=
    isTPD_convex_combo hY₁ hY₂ ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [← effrosPerspective_eq_perspectiveFunc f hX hY hcomm,
    ← effrosPerspective_eq_perspectiveFunc f hX₁ hY₁ hcomm₁,
    ← effrosPerspective_eq_perspectiveFunc f hX₂ hY₂ hcomm₂]
  exact effrosPerspective_jointly_convex hI hf hX₁ hX₂ hY₁ hY₂
    (tprod_inv_sqrt_conj_eq_of_comm hY₁ hcomm₁ ▸ hI₁)
    (tprod_inv_sqrt_conj_eq_of_comm hY₂ hcomm₂ ▸ hI₂) ht0 ht1

/-! ### 3. Joint Convexity of Relative Entropy (`lma:joint conv of rela entropy`) -/

/-- **Lemma `lma:joint conv of rela entropy`**: joint convexity of `TTensor.relativeEntropy`
on TPD tensor pairs. -/
theorem joint_convexity_relativeEntropy {m p : ℕ} [NeZero p]
    {A₁ B₁ A₂ B₂ : TTensor m m p}
    (hA₁ : A₁.IsTPD) (hB₁ : B₁.IsTPD) (hA₂ : A₂.IsTPD) (hB₂ : B₂.IsTPD)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    TTensor.relativeEntropy (t • A₁ + (1 - t) • A₂) (t • B₁ + (1 - t) • B₂) ≤
      t * TTensor.relativeEntropy A₁ B₁ + (1 - t) * TTensor.relativeEntropy A₂ B₂ := by
  have hA : (t • A₁ + (1 - t) • A₂).IsTPD :=
    isTPD_convex_combo hA₁ hA₂ ht0 (sub_nonneg.mpr ht1) (by ring)
  have hB : (t • B₁ + (1 - t) • B₂).IsTPD :=
    isTPD_convex_combo hB₁ hB₂ ht0 (sub_nonneg.mpr ht1) (by ring)
  rw [relativeEntropy_eq_sum_fourierSlice hA.isTHermitian hB.isTHermitian,
    relativeEntropy_eq_sum_fourierSlice hA₁.isTHermitian hB₁.isTHermitian,
    relativeEntropy_eq_sum_fourierSlice hA₂.isTHermitian hB₂.isTHermitian,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [fourierSlice_add, fourierSlice_smul_real]
  exact Matrix.jointConvex_re_relativeEntropy_posDef
    ((isTPD_iff_fourierSlice_posDef A₁).mp hA₁ k)
    ((isTPD_iff_fourierSlice_posDef A₂).mp hA₂ k)
    ((isTPD_iff_fourierSlice_posDef B₁).mp hB₁ k)
    ((isTPD_iff_fourierSlice_posDef B₂).mp hB₂ k)
    ht0 (sub_nonneg.mpr ht1) (by ring)

/-- `ConvexOn` form of joint convexity of `TTensor.relativeEntropy` on TPD pairs. -/
theorem convexOn_relativeEntropy (m p : ℕ) [NeZero p] :
    ConvexOn ℝ ({A : TTensor m m p | A.IsTPD} ×ˢ {B : TTensor m m p | B.IsTPD})
      (fun P ↦ TTensor.relativeEntropy P.1 P.2) := by
  refine ⟨(convex_isTPD m p).prod (convex_isTPD m p), ?_⟩
  rintro ⟨A₁, B₁⟩ ⟨hA₁, hB₁⟩ ⟨A₂, B₂⟩ ⟨hA₂, hB₂⟩ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  simpa [smul_eq_mul] using joint_convexity_relativeEntropy hA₁ hB₁ hA₂ hB₂ ha (by linarith)

/-! ### 4. Variational Formula (Eq. `eq:var formula`) and Theorem 5 (Lieb's Concavity Theorem) -/

private lemma hasDerivAt_mul_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x := by
  convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx.ne') using 1
  rw [one_mul, mul_inv_cancel₀ hx.ne']

/-- Klein-inequality trace bound for `x ↦ x * log x` (Eq. (58)):
`Re Tr(X) - Re Tr(X ⋆ log X) + Re Tr(X ⋆ log Y) ≤ Re Tr(Y)` for TPD `X, Y`. -/
theorem re_trace_ge_of_klein_mul_log {m p : ℕ} [NeZero p] {X Y : TTensor m m p}
    (hX : X.IsTPD) (hY : Y.IsTPD) :
    X.trace.re - (tprod X X.log).trace.re + (tprod X Y.log).trace.re ≤ Y.trace.re := by
  have hklein := klein_ttensor_inequality_tpd
    (Real.convexOn_mul_log.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    (fun _ hx ↦ hasDerivAt_mul_log hx) hX hY
  have hmul_log : ∀ {Z : TTensor m m p}, Z.IsTHermitian →
      Z.cfcTensor (fun x ↦ x * Real.log x) = tprod Z Z.log := fun {Z} hZ ↦ by
    have h1 := cfcTensor_mul hZ id Real.log
    rw [cfcTensor_id hZ, ← TTensor.log_eq_cfcTensor] at h1; exact h1.symm
  have hYf' : Y.cfcTensor (fun x ↦ Real.log x + 1) = Y.log + idTensor m p := by
    apply bcirc_injective
    have hbY := (TTensor.isTHermitian_iff_bcirc Y).mp hY.isTHermitian
    rw [bcirc_cfcTensor _ hY.isTHermitian, bcirc_add, bcirc_log hY.isTHermitian, bcirc_idTensor,
      cfc_add (bcirc Y) Real.log (fun _ : ℝ ↦ (1 : ℝ))
        ((bcirc Y).finite_real_spectrum.continuousOn _)
        ((bcirc Y).finite_real_spectrum.continuousOn _),
      cfc_const_one ℝ (bcirc Y) (ha := Matrix.isHermitian_iff_isSelfAdjoint.mp hbY)]
  have hexpand : X.cfcTensor (fun x ↦ x * Real.log x) - Y.cfcTensor (fun x ↦ x * Real.log x) -
      tprod (X - Y) (Y.cfcTensor (fun x ↦ Real.log x + 1)) =
      tprod X X.log - tprod X Y.log - X + Y := by
    rw [hmul_log hX.isTHermitian, hmul_log hY.isTHermitian, hYf']
    apply bcirc_injective
    simp only [bcirc_sub, bcirc_add, bcirc_tprod, bcirc_idTensor]; noncomm_ring
  rw [hexpand, trace_add, trace_sub, trace_sub] at hklein
  simp only [Complex.add_re, Complex.sub_re] at hklein; linarith

/-- Variational upper bound (one direction of Eq. `eq:var formula`): for Hermitian `H` and
TPD `A, X`, `Re Tr(X ⋆ H) - D(X ∥ A) + Re Tr(X) ≤ Re Tr(exp(H + log A))`. -/
theorem re_trace_exp_add_log_ge {m p : ℕ} [NeZero p] {H A X : TTensor m m p}
    (hH : H.IsTHermitian) (hA : A.IsTPD) (hX : X.IsTPD) :
    (tprod X H).trace.re - TTensor.relativeEntropy X A + X.trace.re ≤
      (H + A.log).exp.trace.re := by
  have hHL_H : (H + A.log).IsTHermitian := isTHermitian_add hH (isTHermitian_log hA.isTHermitian)
  have hle := re_trace_ge_of_klein_mul_log hX hHL_H.isTPD_exp
  rw [hHL_H.log_exp, tprod_add, trace_add, Complex.add_re] at hle
  rw [TTensor.relativeEntropy_def, TTensor.relativeEntropyC_def,
    show tprod X (X.log - A.log) = tprod X X.log - tprod X A.log from
      bcirc_injective (by simp [Matrix.mul_sub]), trace_sub, Complex.sub_re]
  linarith

/-- Variational attainment at `X = exp(H + log A)`. -/
theorem re_trace_exp_add_log_eq_at_exp {m p : ℕ} [NeZero p] {H A : TTensor m m p}
    (hH : H.IsTHermitian) (hA : A.IsTPD) :
    let X := (H + A.log).exp
    (tprod X H).trace.re - TTensor.relativeEntropy X A + X.trace.re =
      (H + A.log).exp.trace.re := by
  intro X
  have hHL_H : (H + A.log).IsTHermitian := isTHermitian_add hH (isTHermitian_log hA.isTHermitian)
  rw [show TTensor.relativeEntropy X A = (tprod X H).trace.re by
    rw [TTensor.relativeEntropy_def, TTensor.relativeEntropyC_def]
    simp only [X, hHL_H.log_exp, add_sub_cancel_right], sub_self, zero_add]

/-- **Variational formula (Eq. `eq:var formula`)**:
`Re Tr(exp(H + log A)) = sup_{X ≻ 0} (Re Tr(X ⋆ H) - D(X ∥ A) + Re Tr(X))`. -/
theorem re_trace_exp_add_log_eq_sSup {m p : ℕ} [NeZero p] {H A : TTensor m m p}
    (hH : H.IsTHermitian) (hA : A.IsTPD) :
    (H + A.log).exp.trace.re =
      sSup {r : ℝ | ∃ X : TTensor m m p, X.IsTPD ∧
        r = (tprod X H).trace.re - TTensor.relativeEntropy X A + X.trace.re} := by
  set S : Set ℝ := {r | ∃ X : TTensor m m p, X.IsTPD ∧
    r = (tprod X H).trace.re - TTensor.relativeEntropy X A + X.trace.re}
  have hmem : (H + A.log).exp.trace.re ∈ S :=
    ⟨(H + A.log).exp, (isTHermitian_add hH (isTHermitian_log hA.isTHermitian)).isTPD_exp,
      (re_trace_exp_add_log_eq_at_exp hH hA).symm⟩
  have hle : ∀ r ∈ S, r ≤ (H + A.log).exp.trace.re := by
    rintro _ ⟨X, hX, rfl⟩; exact re_trace_exp_add_log_ge hH hA hX
  exact le_antisymm (le_csSup ⟨_, hle⟩ hmem) (csSup_le ⟨_, hmem⟩ hle)

/-- **Theorem 5 (`thm:Lieb concavity thm`, two-point form)**: for Hermitian `H`, TPD `A₁, A₂`,
and `t ∈ [0, 1]`, `t * Re Tr(exp(H + log A₁)) + (1 - t) * Re Tr(exp(H + log A₂)) ≤
Re Tr(exp(H + log(t A₁ + (1 - t) A₂)))`. -/
theorem lieb_concavity_ttensor_apply {m p : ℕ} [NeZero p] {H A₁ A₂ : TTensor m m p}
    (hH : H.IsTHermitian) (hA₁ : A₁.IsTPD) (hA₂ : A₂.IsTPD) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (H + A₁.log).exp.trace.re + (1 - t) * (H + A₂.log).exp.trace.re ≤
      (H + (t • A₁ + (1 - t) • A₂).log).exp.trace.re := by
  set X₁ := (H + A₁.log).exp; set X₂ := (H + A₂.log).exp
  have hX₁ : X₁.IsTPD := (isTHermitian_add hH (isTHermitian_log hA₁.isTHermitian)).isTPD_exp
  have hX₂ : X₂.IsTPD := (isTHermitian_add hH (isTHermitian_log hA₂.isTHermitian)).isTPD_exp
  set X := t • X₁ + (1 - t) • X₂; set A := t • A₁ + (1 - t) • A₂
  have hvar := re_trace_exp_add_log_ge hH
    (isTPD_convex_combo hA₁ hA₂ ht0 (sub_nonneg.mpr ht1) (by ring))
    (isTPD_convex_combo hX₁ hX₂ ht0 (sub_nonneg.mpr ht1) (by ring))
  have hjc := joint_convexity_relativeEntropy hX₁ hA₁ hX₂ hA₂ ht0 ht1
  have hXH : (tprod X H).trace.re =
      t * (tprod X₁ H).trace.re + (1 - t) * (tprod X₂ H).trace.re := by
    simp only [X, add_tprod, smul_real_tprod, trace_add, trace_smul_real, Complex.add_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hXtr : X.trace.re = t * X₁.trace.re + (1 - t) * X₂.trace.re := by
    simp only [X, trace_add, trace_smul_real, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have heq₁ := re_trace_exp_add_log_eq_at_exp hH hA₁
  have heq₂ := re_trace_exp_add_log_eq_at_exp hH hA₂
  have h1 : t * ((tprod X₁ H).trace.re - TTensor.relativeEntropy X₁ A₁ + X₁.trace.re) +
      (1 - t) * ((tprod X₂ H).trace.re - TTensor.relativeEntropy X₂ A₂ + X₂.trace.re) =
      t * X₁.trace.re + (1 - t) * X₂.trace.re := by rw [heq₁, heq₂]
  linarith

/-- **Theorem 5 (`thm:Lieb concavity thm`)**: for Hermitian `H`, the map
`A ↦ Re Tr(exp(H + log A))` is concave on the positive-definite cone `{A | A.IsTPD}`. -/
theorem lieb_concavity_ttensor {m p : ℕ} [NeZero p] {H : TTensor m m p} (hH : H.IsTHermitian) :
    ConcaveOn ℝ {A : TTensor m m p | A.IsTPD} (fun A ↦ (H + A.log).exp.trace.re) := by
  refine ⟨convex_isTPD m p, fun A₁ hA₁ A₂ hA₂ a b ha hb hab ↦ ?_⟩
  obtain rfl : b = 1 - a := by linarith
  simpa [smul_eq_mul] using lieb_concavity_ttensor_apply hH hA₁ hA₂ ha (by linarith)

/-! ### 5. Corollary `cor:3.3`: Probabilistic and Finite-Sum Lieb Concavity -/

private lemma norm_one_ttensor_le (m p : ℕ) : ‖(1 : TTensor m m p)‖ ≤ 1 := by
  change ‖bcirc (1 : TTensor m m p)‖ ≤ 1; rw [bcirc_one]; exact Matrix.l2_opNorm_one_le

private lemma norm_exp_le_of_norm_le {m p : ℕ} {X : TTensor m m p} {b : ℝ} (hXb : ‖X‖ ≤ b) :
    ‖X.exp‖ ≤ Real.exp b := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  rw [TTensor.exp_def]
  exact (TauCeti.norm_exp_le_exp_norm (norm_one_ttensor_le m p) X).trans (Real.exp_le_exp.mpr hXb)

private lemma continuous_ttensor_exp (m p : ℕ) :
    Continuous (TTensor.exp : TTensor m m p → TTensor m m p) := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  rw [show (TTensor.exp : TTensor m m p → TTensor m m p) = NormedSpace.exp from
    funext TTensor.exp_def]
  exact NormedSpace.exp_continuous

private lemma continuous_re_trace_ttensor (m p : ℕ) :
    Continuous (fun C : TTensor m m p ↦ C.trace.re) := by
  rw [show (fun C : TTensor m m p ↦ C.trace.re) = fun C ↦ ∑ i : Fin p × Fin m, (bcirc C i i).re by
    ext C; rw [TTensor.trace_def, Matrix.trace, Complex.re_sum]; rfl]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    Complex.continuous_re.comp ((continuous_apply_apply i i).comp (continuous_bcirc m m p))

/-- Exponential Loewner interval bound: if `H` is Hermitian with `‖H‖ ≤ b`, then
`exp(-b) • I ≤ exp(H) ≤ exp(b) • I`. -/
theorem TTensor.exp_mem_Icc_of_norm_le {m p : ℕ} {H : TTensor m m p} (hH : H.IsTHermitian)
    {b : ℝ} (hHb : ‖H‖ ≤ b) :
    Real.exp (-b) • idTensor m p ≤ H.exp ∧ H.exp ≤ Real.exp b • idTensor m p := by
  have hbH := (TTensor.isTHermitian_iff_bcirc H).mp hH
  have hfin := (bcirc H).finite_real_spectrum
  let _ : NormedAlgebra ℝ (Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) :=
    Matrix.l2OpNormedAlgebraReal
  have hconst : ∀ c : ℝ, c • (1 : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ) =
      cfc (fun _ : ℝ ↦ c) (bcirc H) := fun c ↦ by
    rw [cfc_const c (bcirc H) hbH.isSelfAdjoint, Algebra.algebraMap_eq_smul_one]
  have hspec_le : ∀ x ∈ spectrum ℝ (bcirc H), |x| ≤ b := fun x hx ↦ by
    rcases hbH.spectrum_real_eq_range_eigenvalues ▸ hx with ⟨i, rfl⟩
    exact ((norm_le_pi_norm hbH.eigenvalues i).trans_eq
      hbH.l2_opNorm_eq_norm_eigenvalues.symm).trans hHb
  rw [le_iff_bcirc_le, le_iff_bcirc_le, bcirc_smul_real, bcirc_smul_real, bcirc_idTensor,
    bcirc_exp, ← CFC.real_exp_eq_normedSpace_exp hbH.isSelfAdjoint]
  exact ⟨hconst (Real.exp (-b)) ▸ cfc_mono
      (fun _ hx ↦ Real.exp_le_exp.mpr (abs_le.mp (hspec_le _ hx)).1)
      (hfin.continuousOn _) (hfin.continuousOn _),
    hconst (Real.exp b) ▸ cfc_mono
      (fun _ hx ↦ Real.exp_le_exp.mpr (abs_le.mp (hspec_le _ hx)).2)
      (hfin.continuousOn _) (hfin.continuousOn _)⟩

/-- Bochner integrability of `ω ↦ (X ω).exp` for a.e. norm-bounded `X`. -/
theorem integrable_exp_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    MeasureTheory.Integrable (fun ω ↦ (X ω).exp) μ :=
  MeasureTheory.Integrable.of_bound
    ((continuous_ttensor_exp m p).measurable.comp_aemeasurable hXm).aestronglyMeasurable
    (Real.exp b) (hXb.mono fun _ hb ↦ norm_exp_le_of_norm_le hb)

private lemma isTPD_of_pos_smul_id_le {m p : ℕ} {c : ℝ} {Y : TTensor m m p}
    (hc : 0 < c) (h : c • idTensor m p ≤ Y) : Y.IsTPD := by
  rw [TTensor.isTPD_iff_bcirc]
  have h2 : (bcirc Y - c • 1).PosSemidef := by
    rw [← bcirc_idTensor, ← bcirc_smul_real, ← Matrix.le_iff]; exact le_iff_bcirc_le.mp h
  simpa only [add_sub_cancel] using (Matrix.PosDef.one.smul hc).add_posSemidef h2

/-- The expectation `∫ ω, (X ω).exp ∂μ` is TPD for a.e. Hermitian norm-bounded `X`. -/
theorem isTPD_integral_exp_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    (∫ ω, (X ω).exp ∂μ).IsTPD := by
  refine isTPD_of_pos_smul_id_le (Real.exp_pos (-b)) ?_
  rw [show Real.exp (-b) • idTensor m p = ∫ _ : Ω, Real.exp (-b) • idTensor m p ∂μ by
    rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]]
  exact integral_le_integral_of_ae_le (MeasureTheory.integrable_const _)
    (integrable_exp_of_ae_norm_le hXm hXb)
    (by filter_upwards [hXH, hXb] with ω hH hb; exact (TTensor.exp_mem_Icc_of_norm_le hH hb).1)

/-- Integrability of `ω ↦ Re Tr(exp(A + X ω))` for a.e. norm-bounded `X`. -/
theorem integrable_re_trace_exp_add_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    (A : TTensor m m p) {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    MeasureTheory.Integrable (fun ω ↦ ((A + X ω).exp.trace).re) μ := by
  have hcont : Continuous (fun C : TTensor m m p ↦ ((A + C).exp.trace).re) :=
    (continuous_re_trace_ttensor m p).comp
      ((continuous_ttensor_exp m p).comp (continuous_const.add continuous_id))
  refine MeasureTheory.Integrable.of_bound
    (hcont.measurable.comp_aemeasurable hXm).aestronglyMeasurable
    ((Fintype.card (Fin p × Fin m) : ℝ) * Real.exp (‖A‖ + b)) ?_
  filter_upwards [hXb] with ω hb
  have hre : ‖((A + X ω).exp.trace).re‖ ≤ ‖(bcirc (A + X ω).exp).trace‖ := by
    rw [TTensor.trace_def, Real.norm_eq_abs]; exact Complex.abs_re_le_norm _
  have htr_le : ‖(bcirc (A + X ω).exp).trace‖ ≤
      (Fintype.card (Fin p × Fin m) : ℝ) * ‖(A + X ω).exp‖ := by
    simpa only [norm_bcirc] using Matrix.norm_trace_le_card_mul_l2_opNorm (bcirc (A + X ω).exp)
  exact hre.trans (htr_le.trans (mul_le_mul_of_nonneg_left
    (norm_exp_le_of_norm_le ((norm_add_le A (X ω)).trans (by linarith))) (Nat.cast_nonneg _)))

private lemma convex_Icc_ttensor {m p : ℕ} (A B : TTensor m m p) : Convex ℝ (Set.Icc A B) := by
  intro X hX Y hY a c ha hc hac
  have hcomb : ∀ U V : TTensor m m p, U.IsTPSD → V.IsTPSD → (a • U + c • V).IsTPSD :=
    fun U V hU hV ↦ by
      rw [TTensor.isTPSD_iff_bcirc, bcirc_add, bcirc_smul_real, bcirc_smul_real]
      exact (((TTensor.isTPSD_iff_bcirc U).mp hU).smul ha).add
        (((TTensor.isTPSD_iff_bcirc V).mp hV).smul hc)
  refine ⟨le_iff_sub_isTPSD.mpr ?_, le_iff_sub_isTPSD.mpr ?_⟩
  · rw [show a • X + c • Y - A = a • (X - A) + c • (Y - A) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]]
    exact hcomb _ _ (le_iff_sub_isTPSD.mp hX.1) (le_iff_sub_isTPSD.mp hY.1)
  · rw [show B - (a • X + c • Y) = a • (B - X) + c • (B - Y) by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hac, one_smul]]
    exact hcomb _ _ (le_iff_sub_isTPSD.mp hX.2) (le_iff_sub_isTPSD.mp hY.2)

/-- **Corollary `cor:3.3` (probabilistic Lieb concavity)**:
for Hermitian `A` and a.e. Hermitian norm-bounded `X` on a probability space,
`∫ ω, Re Tr(exp(A + X ω)) ∂μ ≤ Re Tr(exp(A + log (∫ ω, exp(X ω) ∂μ)))`. -/
theorem cor_lieb_concavity_expectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    {A : TTensor m m p} (hA : A.IsTHermitian) {X : Ω → TTensor m m p}
    (hXm : AEMeasurable X μ) (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    ∫ ω, ((A + X ω).exp.trace).re ∂μ ≤
      ((A + (∫ ω, (X ω).exp ∂μ).log).exp.trace).re := by
  set S : Set (TTensor m m p) :=
    Set.Icc (Real.exp (-b) • idTensor m p) (Real.exp b • idTensor m p)
  have hS_sub : S ⊆ {Y : TTensor m m p | Y.IsTPD} :=
    fun _ hY ↦ isTPD_of_pos_smul_id_le (Real.exp_pos (-b)) hY.1
  set g : TTensor m m p → ℝ := fun Y ↦ ((A + Y.log).exp.trace).re
  have hlog_cont : ContinuousOn (TTensor.log : TTensor m m p → TTensor m m p) S := by
    rw [show (TTensor.log : TTensor m m p → TTensor m m p) =
      bcircInv ∘ fun Y ↦ cfc Real.log (bcirc Y) from funext TTensor.log_def]
    exact (continuous_bcircInv m m p).comp_continuousOn <|
      (Matrix.contDiffOn_cfc_log (𝕜 := ℂ) (k := 0)).continuousOn.comp
        (continuous_bcirc m m p).continuousOn fun Y hY ↦ (TTensor.isTPD_iff_bcirc Y).mp (hS_sub hY)
  have hg_cont : ContinuousOn g S := (continuous_re_trace_ttensor m p).comp_continuousOn <|
    (continuous_ttensor_exp m p).comp_continuousOn (continuousOn_const.add hlog_cont)
  have hgf : (fun ω ↦ ((A + X ω).exp.trace).re) =ᵐ[μ] (g ∘ fun ω ↦ (X ω).exp) :=
    hXH.mono fun ω hH ↦ by simp only [g, Function.comp_apply, hH.log_exp]
  rw [MeasureTheory.integral_congr_ae hgf]
  exact ((lieb_concavity_ttensor hA).subset hS_sub (convex_Icc_ttensor _ _)).le_map_integral
    hg_cont isClosed_Icc
    (by filter_upwards [hXH, hXb] with ω hH hb; exact TTensor.exp_mem_Icc_of_norm_le hH hb)
    (integrable_exp_of_ae_norm_le hXm hXb)
    ((integrable_re_trace_exp_add_of_ae_norm_le A hXm hXb).congr hgf)

/-- Finite weighted-sum form of Corollary `cor:3.3` (no norm bound needed). -/
theorem cor_lieb_concavity_finset {ι : Type*} (s : Finset ι) {m p : ℕ} [NeZero p]
    {A : TTensor m m p} (hA : A.IsTHermitian) {w : ι → ℝ} {X : ι → TTensor m m p}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (hX : ∀ i ∈ s, (X i).IsTHermitian) :
    ∑ i ∈ s, w i * ((A + X i).exp.trace).re ≤
      ((A + (∑ i ∈ s, w i • (X i).exp).log).exp.trace).re :=
  (le_of_eq (Finset.sum_congr rfl fun i hi ↦ by simp only [(hX i hi).log_exp, smul_eq_mul])).trans
    ((lieb_concavity_ttensor hA).le_map_sum hw hw1
      (p := fun i ↦ (X i).exp) (fun i hi ↦ (hX i hi).isTPD_exp))

/-! ### 6. Section 3.4: Tensor MGF, CGF, Series Expansion, and First Two Cumulants -/

/-- Tensor moment-generating function `M_X(t) = E[exp(t X)]` (Eq. `eq:def mgf and cgf`). -/
noncomputable def TTensor.mgf {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) (t : ℝ) : TTensor m m p :=
  ∫ ω, (t • X ω).exp ∂μ

/-- Definitional unfolding of `TTensor.mgf`. -/
theorem TTensor.mgf_def {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) (t : ℝ) :
    TTensor.mgf μ X t = ∫ ω, (t • X ω).exp ∂μ := by rfl

/-- Tensor cumulant-generating function `K_X(t) = log E[exp(t X)]` (Eq. `eq:def mgf and cgf`). -/
noncomputable def TTensor.cgf {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) (t : ℝ) : TTensor m m p :=
  (TTensor.mgf μ X t).log

/-- Definitional unfolding of `TTensor.cgf`. -/
theorem TTensor.cgf_def {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) (t : ℝ) :
    TTensor.cgf μ X t = (TTensor.mgf μ X t).log := by rfl

/-- First tensor cumulant (mean) `ψ₁ = E[X]` (Eq. `eq:cumulant mean and var`). -/
noncomputable def TTensor.cumulant₁ {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) : TTensor m m p :=
  ∫ ω, X ω ∂μ

/-- Definitional unfolding of `TTensor.cumulant₁`. -/
theorem TTensor.cumulant₁_def {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) :
    TTensor.cumulant₁ μ X = ∫ ω, X ω ∂μ := by rfl

/-- Second tensor cumulant (variance) `ψ₂ = E[X²] - (E[X])²` (Eq. `eq:cumulant mean and var`). -/
noncomputable def TTensor.cumulant₂ {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) : TTensor m m p :=
  (∫ ω, X ω * X ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, X ω ∂μ)

/-- Definitional unfolding of `TTensor.cumulant₂`. -/
theorem TTensor.cumulant₂_def {Ω : Type*} [MeasurableSpace Ω] {m p : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Ω → TTensor m m p) :
    TTensor.cumulant₂ μ X = (∫ ω, X ω * X ω ∂μ) - (∫ ω, X ω ∂μ) * (∫ ω, X ω ∂μ) := by rfl

private lemma norm_pow_ttensor_le {m p : ℕ} (X : TTensor m m p) {b : ℝ}
    (hXb : ‖X‖ ≤ b) (n : ℕ) : ‖X ^ n‖ ≤ b ^ n := by
  cases n with
  | zero => simpa using norm_one_ttensor_le m p
  | succ k => exact (norm_pow_le' X (Nat.succ_pos k)).trans (pow_le_pow_left₀ (norm_nonneg X) hXb _)

private lemma nonneg_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) : 0 ≤ b := by
  obtain ⟨ω, hω⟩ := hXb.exists; exact (norm_nonneg (X ω)).trans hω

private lemma integrable_pow_of_ae_norm_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (n : ℕ) :
    MeasureTheory.Integrable (fun ω ↦ (X ω) ^ n) μ :=
  MeasureTheory.Integrable.of_bound
    ((continuous_pow n).measurable.comp_aemeasurable hXm).aestronglyMeasurable
    (b ^ n) (hXb.mono fun ω hω ↦ norm_pow_ttensor_le (X ω) hω n)

/-- Power-series `HasSum` expansion of `TTensor.mgf μ X t` starting at `n = 0`. -/
theorem hasSum_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) • ∫ ω, (X ω) ^ n ∂μ)
      (TTensor.mgf μ X t) := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  have hb0 : 0 ≤ b := nonneg_of_ae_norm_le hXb
  let F : ℕ → Ω → TTensor m m p := fun n ω ↦ (t ^ n / (n.factorial : ℝ)) • (X ω) ^ n
  have hF_int : ∀ n : ℕ, MeasureTheory.Integrable (F n) μ := fun n ↦
    (integrable_pow_of_ae_norm_le hXm hXb n).smul (t ^ n / (n.factorial : ℝ))
  have hterm_le : ∀ {ω : Ω}, ‖X ω‖ ≤ b → ∀ n : ℕ,
      ‖F n ω‖ ≤ (|t| * b) ^ n / (n.factorial : ℝ) := fun {ω} hω n ↦ by
    simp only [F, norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
    rw [mul_pow, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (norm_pow_ttensor_le (X ω) hω n) (by positivity)
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖(t ^ n / (n.factorial : ℝ)) • ∫ ω, (X ω) ^ n ∂μ‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (Real.summable_pow_div_factorial (|t| * b))
    rw [← MeasureTheory.integral_smul]
    calc ‖∫ ω, F n ω ∂μ‖ ≤ ∫ ω, ‖F n ω‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Ω, (|t| * b) ^ n / (n.factorial : ℝ) ∂μ :=
          MeasureTheory.integral_mono_ae (hF_int n).norm (MeasureTheory.integrable_const _)
            (hXb.mono fun _ hω ↦ hterm_le hω n)
      _ = (|t| * b) ^ n / (n.factorial : ℝ) := by
          rw [MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm_norm]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (t ^ n / (n.factorial : ℝ)) • ∫ ω, (X ω) ^ n ∂μ =
      ∫ ω, (∑ n ∈ Finset.range N, F n ω) ∂μ := fun N ↦ by
    rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ hF_int n]
    exact Finset.sum_congr rfl fun n _ ↦ (MeasureTheory.integral_smul _ _).symm
  simp_rw [hpart, TTensor.mgf_def]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (|t| * b))
    (fun N ↦ (MeasureTheory.integrable_finsetSum _ fun n _ ↦ hF_int n).aestronglyMeasurable)
    (MeasureTheory.integrable_const _)
    (fun N ↦ hXb.mono fun ω hω ↦ (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum fun n _ ↦ hterm_le hω n).trans
        (Real.sum_le_exp_of_nonneg (by positivity) N))
    (Filter.Eventually.of_forall fun ω ↦ HasSum.tendsto_sum_nat ?_)
  rw [TTensor.exp_def]
  exact (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • X ω)).congr_fun fun n ↦ by
    simp only [F, smul_pow, smul_smul, div_eq_mul_inv, mul_comm]

/-- Power-series expansion of `TTensor.mgf μ X t` (Eq. `eq:mgf and cgf expans`). -/
theorem mgf_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : ℝ) :
    TTensor.mgf μ X t = idTensor m p +
      ∑' n : ℕ, (t ^ (n + 1) / ((n + 1).factorial : ℝ)) • ∫ ω, (X ω) ^ (n + 1) ∂μ := by
  have h := hasSum_mgf hXm hXb t
  rw [← h.tsum_eq, h.summable.tsum_eq_zero_add]
  simp [MeasureTheory.integral_const, MeasureTheory.probReal_univ]

private lemma hasDerivAt_const_mul_ring {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] (C : E)
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ C * f s) (C * f') t := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  rw [show (fun s ↦ C * f s - C * f t - (s - t) • (C * f')) =
      fun s ↦ C * (f s - f t - (s - t) • f') from funext fun _ ↦ by
    rw [mul_sub, mul_sub, mul_smul_comm]]
  exact (Asymptotics.IsBigO.of_bound ‖C‖
    (Filter.Eventually.of_forall fun _ ↦ norm_mul_le C _)).trans_isLittleO hf

private lemma hasDerivAt_mul_const_ring {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) (C : E) :
    HasDerivAt (fun s ↦ f s * C) (f' * C) t := by
  rw [hasDerivAt_iff_isLittleO] at hf ⊢
  rw [show (fun s ↦ f s * C - f t * C - (s - t) • (f' * C)) =
      fun s ↦ (f s - f t - (s - t) • f') * C from funext fun _ ↦ by
    rw [sub_mul, sub_mul, smul_mul_assoc]]
  exact (Asymptotics.IsBigO.of_bound ‖C‖ (Filter.Eventually.of_forall fun _ ↦
    (norm_mul_le _ C).trans_eq (mul_comm _ _))).trans_isLittleO hf

private lemma hasFDerivAt_exp_zero (m p : ℕ) :
    HasFDerivAt (TTensor.exp : TTensor m m p → TTensor m m p)
      (ContinuousLinearMap.id ℝ (TTensor m m p)) 0 := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  rw [hasFDerivAt_iff_isLittleO]
  have ho1 : (fun x : TTensor m m p ↦
      NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2)) =o[𝓝 (0 : TTensor m m p)] fun x ↦ x := by
    refine (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := TTensor m m p)).trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hcont : Tendsto (fun x : TTensor m m p ↦ ‖x‖ ^ 2) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : TTensor m m p ↦ ‖x‖ ^ 2) by fun_prop).tendsto 0
    filter_upwards [hcont.eventually (gt_mem_nhds hc)] with x hx
    rw [Real.norm_of_nonneg (by positivity), show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ by ring]
    exact mul_le_mul_of_nonneg_right hx.le (norm_nonneg _)
  have ho2 : (fun x : TTensor m m p ↦ (2⁻¹ : ℝ) • x ^ 2) =o[𝓝 (0 : TTensor m m p)] fun x ↦ x := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have hcont : Tendsto (fun x : TTensor m m p ↦ (2⁻¹ : ℝ) * ‖x‖) (𝓝 0) (𝓝 0) := by
      simpa using (show Continuous (fun x : TTensor m m p ↦ (2⁻¹ : ℝ) * ‖x‖) by fun_prop).tendsto 0
    filter_upwards [hcont.eventually (gt_mem_nhds hc)] with x hx
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact ((mul_le_mul_of_nonneg_left (norm_pow_le' x (by norm_num)) (by norm_num)).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right hx.le (norm_nonneg _))
  simpa only [sub_zero, ContinuousLinearMap.id_apply,
    show ∀ x : TTensor m m p, x.exp - (0 : TTensor m m p).exp - x =
      (NormedSpace.exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2)) + (2⁻¹ : ℝ) • x ^ 2 from
      fun x ↦ by rw [TTensor.exp_def, TTensor.exp_zero]; abel] using ho1.add ho2

private lemma hasDerivAt_exp_smul_real {m p : ℕ} (A : TTensor m m p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s • A).exp) (A * (t • A).exp) t := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) • A) A t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).sub_const t).smul_const A
  have h0 : HasFDerivAt (TTensor.exp : TTensor m m p → TTensor m m p)
      (ContinuousLinearMap.id ℝ (TTensor m m p)) ((t - t) • A) := by
    rw [sub_self, zero_smul]; exact hasFDerivAt_exp_zero m p
  have hcomp : HasDerivAt (fun s : ℝ ↦ ((s - t) • A).exp) A t := by
    simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using h0.comp_hasDerivAt t hlin
  have hmul := hasDerivAt_mul_const_ring hcomp (t • A).exp
  rwa [show (fun s : ℝ ↦ ((s - t) • A).exp * (t • A).exp) = fun s ↦ (s • A).exp from
    funext fun s ↦ by
      rw [TTensor.exp_def, TTensor.exp_def, TTensor.exp_def,
        ← NormedSpace.exp_add_smul (𝕂 := ℝ) A (s - t) t, sub_add_cancel]] at hmul

private lemma continuous_smul_exp (m p : ℕ) (t : ℝ) :
    Continuous (fun Z : TTensor m m p ↦ (t • Z).exp) :=
  (continuous_ttensor_exp m p).comp (continuous_const_smul t)

private lemma norm_exp_smul_ball_le {m p : ℕ} {Z : TTensor m m p} {b t₀ t : ℝ}
    (hb : ‖Z‖ ≤ b) (ht : t ∈ Metric.ball t₀ 1) :
    ‖(t • Z).exp‖ ≤ Real.exp ((|t₀| + 1) * b) := by
  have ht_le : |t| ≤ |t₀| + 1 := by
    have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp ht
    linarith [abs_sub_abs_le_abs_sub t t₀]
  refine norm_exp_le_of_norm_le ?_
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul ht_le hb (norm_nonneg _) (by positivity)

private lemma norm_sq_mul_exp_smul_ball_le {m p : ℕ} {Z : TTensor m m p} {b t₀ t : ℝ}
    (hb : ‖Z‖ ≤ b) (ht : t ∈ Metric.ball t₀ 1) :
    ‖Z * Z * (t • Z).exp‖ ≤ b ^ 2 * Real.exp ((|t₀| + 1) * b) := by
  have hb0 : 0 ≤ b := (norm_nonneg Z).trans hb
  calc ‖Z * Z * (t • Z).exp‖ ≤ ‖Z * Z‖ * ‖(t • Z).exp‖ := norm_mul_le _ _
    _ ≤ (b * b) * Real.exp ((|t₀| + 1) * b) :=
        mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hb hb (norm_nonneg _) hb0))
          (norm_exp_smul_ball_le hb ht) (norm_nonneg _) (by positivity)
    _ = b ^ 2 * Real.exp ((|t₀| + 1) * b) := by ring

private lemma hasDerivAt_mgf_all {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t₀ : ℝ) :
    HasDerivAt (TTensor.mgf μ X) (∫ ω, X ω * (t₀ • X ω).exp ∂μ) t₀ :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      ((continuous_smul_exp m p t).measurable.comp_aemeasurable hXm).aestronglyMeasurable)
    (integrable_exp_of_ae_norm_le (hXm.const_smul t₀) (hXb.mono fun _ hω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _)))
    (((continuous_id.mul (continuous_smul_exp m p t₀)).measurable.comp_aemeasurable
      hXm).aestronglyMeasurable)
    (hXb.mono fun _ hω _ ht ↦ (norm_mul_le _ _).trans <|
      mul_le_mul hω (norm_exp_smul_ball_le hω ht) (norm_nonneg _) (nonneg_of_ae_norm_le hXb))
    (MeasureTheory.integrable_const (b * Real.exp ((|t₀| + 1) * b)))
    (Filter.Eventually.of_forall fun ω t _ ↦ hasDerivAt_exp_smul_real (X ω) t)).2

private lemma hasDerivAt_deriv_mgf_all {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ ω, X ω * (t • X ω).exp ∂μ)
      (∫ ω, X ω * X ω * (t₀ • X ω).exp ∂μ) t₀ := by
  have h1 : ∀ t, Continuous (fun Z : TTensor m m p ↦ Z * (t • Z).exp) :=
    fun t ↦ continuous_id.mul (continuous_smul_exp m p t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ω ↦ X ω * (t • X ω).exp) (F' := fun t ω ↦ X ω * X ω * (t • X ω).exp)
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      ((h1 t).measurable.comp_aemeasurable hXm).aestronglyMeasurable)
    (MeasureTheory.Integrable.of_bound
      ((h1 t₀).measurable.comp_aemeasurable hXm).aestronglyMeasurable (b * Real.exp (|t₀| * b))
      (hXb.mono fun _ hω ↦ (norm_mul_le _ _).trans <| mul_le_mul hω (norm_exp_le_of_norm_le <| by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))
        (norm_nonneg _) (nonneg_of_ae_norm_le hXb)))
    ((((continuous_id.mul continuous_id).mul
      (continuous_smul_exp m p t₀)).measurable.comp_aemeasurable hXm).aestronglyMeasurable)
    (hXb.mono fun _ hω _ ht ↦ norm_sq_mul_exp_smul_ball_le hω ht)
    (MeasureTheory.integrable_const (b ^ 2 * Real.exp ((|t₀| + 1) * b)))
    (Filter.Eventually.of_forall fun ω t _ ↦ by
      simpa only [mul_assoc] using
        hasDerivAt_const_mul_ring (X ω) (hasDerivAt_exp_smul_real (X ω) t))).2

private lemma contDiff_two_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    ContDiff ℝ (2 : ℕ) (TTensor.mgf μ X) := by
  rw [show ((2 : ℕ) : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_mgf_all hXm hXb t).differentiableAt, by simp, ?_⟩
  rw [show deriv (TTensor.mgf μ X) = fun t ↦ ∫ ω, X ω * (t • X ω).exp ∂μ from
    funext fun t ↦ (hasDerivAt_mgf_all hXm hXb t).deriv,
    show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_mgf_all hXm hXb t).differentiableAt, by simp, ?_⟩
  rw [show deriv (fun t ↦ ∫ ω, X ω * (t • X ω).exp ∂μ) =
      fun t ↦ ∫ ω, X ω * X ω * (t • X ω).exp ∂μ from
    funext fun t ↦ (hasDerivAt_deriv_mgf_all hXm hXb t).deriv,
    show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero, continuous_iff_continuousAt]
  intro t₀
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun _ ↦ b ^ 2 * Real.exp ((|t₀| + 1) * b))
    (Filter.Eventually.of_forall fun t ↦ (((continuous_id.mul continuous_id).mul
      (continuous_smul_exp m p t)).measurable.comp_aemeasurable hXm).aestronglyMeasurable)
    (by filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
        exact hXb.mono fun _ hω ↦ norm_sq_mul_exp_smul_ball_le hω ht)
    (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun _ ↦
      (continuous_const.mul ((continuous_ttensor_exp m p).comp
        (continuous_id.smul continuous_const))).continuousAt)

/-- First derivative of `TTensor.mgf μ X` at `0` equals `TTensor.cumulant₁ μ X = ∫ X`. -/
theorem hasDerivAt_mgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    HasDerivAt (TTensor.mgf μ X) (TTensor.cumulant₁ μ X) 0 := by
  have h := hasDerivAt_mgf_all hXm hXb 0
  rwa [show (fun ω ↦ X ω * ((0 : ℝ) • X ω).exp) = X from
    funext fun ω ↦ by rw [zero_smul, TTensor.exp_zero, mul_one], ← TTensor.cumulant₁_def] at h

private lemma isTPD_mgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ}
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) (t : ℝ) :
    (TTensor.mgf μ X t).IsTPD :=
  isTPD_integral_exp_of_ae_norm_le (hXm.const_smul t)
    (hXH.mono fun _ hH ↦ isTHermitian_smul_real hH t)
    (hXb.mono fun _ hω ↦ by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))

private lemma contDiff_two_cgf {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    ContDiff ℝ (2 : ℕ) (TTensor.cgf μ X) := by
  let bcircCLM : TTensor m m p →L[ℝ] Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := bcirc, map_add' := bcirc_add, map_smul' := bcirc_smul_real }
  let bcircInvCLM : Matrix (Fin p × Fin m) (Fin p × Fin m) ℂ →L[ℝ] TTensor m m p :=
    LinearMap.toContinuousLinearMap
      { toFun := bcircInv
        map_add' := fun _ _ ↦ TTensor.ext_apply fun _ _ _ ↦ by simp [bcircInv_def]
        map_smul' := fun _ _ ↦ TTensor.ext_apply fun _ _ _ ↦ by simp [bcircInv_def] }
  rw [show TTensor.cgf μ X = bcircInvCLM ∘ fun t ↦ cfc Real.log (bcirc (TTensor.mgf μ X t)) from
    funext fun t ↦ by rw [TTensor.cgf_def, TTensor.log_def]; rfl]
  exact bcircInvCLM.contDiff.comp <| contDiffOn_univ.mp <|
    ((Matrix.contDiffOn_cfc_log (𝕜 := ℂ) (k := (2 : ℕ))).restrict_scalars ℝ).comp
      (bcircCLM.contDiff.comp (contDiff_two_mgf hXm hXb)).contDiffOn
      (fun t _ ↦ (TTensor.isTPD_iff_bcirc _).mp (isTPD_mgf hXm hXH hXb t))

private lemma cgf_zero_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    (X : Ω → TTensor m m p) : TTensor.cgf μ X 0 = 0 := by
  rw [TTensor.cgf_def, show TTensor.mgf μ X 0 = (0 : TTensor m m p).exp by
    simp [TTensor.mgf_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ]]
  exact (show (0 : TTensor m m p).IsTHermitian by
    simp [TTensor.isTHermitian_iff_bcirc, Matrix.isHermitian_zero]).log_exp

/-- First derivative of `TTensor.cgf μ X` at `0` equals `TTensor.cumulant₁ μ X = ∫ X`
(Eq. `eq:cumulant mean and var`, first cumulant). -/
theorem hasDerivAt_cgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    HasDerivAt (TTensor.cgf μ X) (TTensor.cumulant₁ μ X) 0 := by
  have hKderiv := ((contDiff_two_cgf hXm hXH hXb).differentiable (by norm_num) 0).hasDerivAt
  have h0 : HasFDerivAt (TTensor.exp : TTensor m m p → TTensor m m p)
      (ContinuousLinearMap.id ℝ (TTensor m m p)) (TTensor.cgf μ X 0) :=
    (cgf_zero_eq (μ := μ) X).symm ▸ hasFDerivAt_exp_zero m p
  have hcomp : HasDerivAt (TTensor.exp ∘ TTensor.cgf μ X) (deriv (TTensor.cgf μ X) 0) 0 := by
    simpa only [ContinuousLinearMap.id_apply] using h0.comp_hasDerivAt 0 hKderiv
  rw [show TTensor.exp ∘ TTensor.cgf μ X = TTensor.mgf μ X from
    funext fun t ↦ (isTPD_mgf hXm hXH hXb t).exp_log] at hcomp
  rwa [← hcomp.unique (hasDerivAt_mgf_zero hXm hXb)]

private lemma isLittleO_sub_taylor2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ (2 : ℕ) f) :
    (fun t : ℝ ↦ f t - f 0 - t • deriv f 0 - (t ^ 2 / 2) • deriv (deriv f) 0) =o[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
  let g : ℝ → E := fun t ↦ f t - f 0 - t • deriv f 0 - (t ^ 2 / 2) • deriv (deriv f) 0
  have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    (((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hf).2.2.differentiable (by norm_num) 0).hasDerivAt
  have hgd : ∀ t : ℝ, HasDerivAt g (deriv f t - deriv f 0 - t • deriv (deriv f) 0) t := fun t ↦ by
    have ht2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) • deriv (deriv f) 0)
        (t • deriv (deriv f) 0) t :=
      (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring :
        HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).smul_const _
    convert ((((hf.differentiable (by norm_num) t).hasDerivAt.sub_const (f 0)).sub
      ((hasDerivAt_id' t).smul_const (deriv f 0))).sub ht2) using 1; simp only [one_smul]
  have hgd_o : (fun t : ℝ ↦ deriv f t - deriv f 0 - t • deriv (deriv f) 0) =o[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t := by simpa only [sub_zero] using hasDerivAt_iff_isLittleO.mp hfd2
  rw [Asymptotics.isLittleO_iff] at hgd_o ⊢; intro c hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hgd_o hc)
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hbound : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      ‖deriv f s - deriv f 0 - s • deriv (deriv f) 0‖ ≤ c * |t| := fun s hs ↦ by
    have hs_le : |s| ≤ |t| := by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have hs_dist : dist s 0 < δ := by
      simpa [Real.dist_eq] using hs_le.trans_lt (by simpa [Real.dist_eq] using ht)
    exact (hball hs_dist).trans (mul_le_mul_of_nonneg_left hs_le hc.le)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hgd s).hasDerivWithinAt) hbound (convex_uIcc 0 t)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show g 0 = 0 by simp [g], sub_zero, Real.norm_eq_abs, sub_zero] at hmvt
  exact hmvt.trans_eq (by rw [Real.norm_eq_abs, abs_pow, sq]; ring)

/-- Second derivative of `TTensor.cgf μ X` at `0` equals `TTensor.cumulant₂ μ X = ∫ X² - (∫ X)²`
(Eq. `eq:cumulant mean and var`, second cumulant). -/
theorem hasDerivAt_deriv_cgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    HasDerivAt (deriv (TTensor.cgf μ X)) (TTensor.cumulant₂ μ X) 0 := by
  let _ : NormedAlgebra ℚ (TTensor m m p) := .restrictScalars ℚ ℂ (TTensor m m p)
  set K := TTensor.cgf μ X; set M := TTensor.mgf μ X
  have hK_C2 : ContDiff ℝ (2 : ℕ) K := contDiff_two_cgf hXm hXH hXb
  have hM_C2 : ContDiff ℝ (2 : ℕ) M := contDiff_two_mgf hXm hXb
  have hKd2_at : HasDerivAt (deriv K) (deriv (deriv K) 0) 0 :=
    (((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hK_C2).2.2.differentiable
      (by norm_num) 0).hasDerivAt
  set v := TTensor.cumulant₁ μ X; set M₂ := ∫ ω, X ω * X ω ∂μ; set w := deriv (deriv K) 0
  have hK0 : K 0 = 0 := cgf_zero_eq X
  have hM0 : M 0 = 1 := by
    simp [M, TTensor.mgf_def, MeasureTheory.integral_const, MeasureTheory.probReal_univ]
  have hM2 : deriv (deriv M) 0 = M₂ := by
    rw [show deriv M = fun t ↦ ∫ ω, X ω * (t • X ω).exp ∂μ from
      funext fun t ↦ (hasDerivAt_mgf_all hXm hXb t).deriv]
    have h2 := (hasDerivAt_deriv_mgf_all hXm hXb 0).deriv
    rwa [show (fun ω ↦ X ω * X ω * ((0 : ℝ) • X ω).exp) = fun ω ↦ X ω * X ω from
      funext fun ω ↦ by rw [zero_smul, TTensor.exp_zero, mul_one]] at h2
  have hK_tay := isLittleO_sub_taylor2 hK_C2
  rw [hK0, (hasDerivAt_cgf_zero hXm hXH hXb).deriv] at hK_tay; simp only [sub_zero] at hK_tay
  have hM_tay := isLittleO_sub_taylor2 hM_C2
  rw [hM0, (hasDerivAt_mgf_zero hXm hXb).deriv, hM2] at hM_tay
  have hK_tend : Tendsto (fun t : ℝ ↦ t⁻¹ • K t) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
    simpa [K, v, slope, hK0] using (hasDerivAt_cgf_zero hXm hXH hXb).tendsto_slope_zero
  have hexp_o : (fun t : ℝ ↦
      NormedSpace.exp (K t) - (1 + K t + (2⁻¹ : ℝ) • (K t) ^ 2)) =o[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ t ^ 2 := by
    have hK_bigO : K =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) := by
      simpa only [K, hK0, sub_zero] using (hasDerivAt_cgf_zero hXm hXH hXb).isBigO_sub
    have hbig := (NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := TTensor m m p)).comp_tendsto
      (by rw [← hK0]; exact hK_C2.continuous.tendsto 0)
    have hpow : (fun t : ℝ ↦ ‖K t‖ ^ 3) =O[𝓝 (0 : ℝ)] fun t : ℝ ↦ |t| ^ 3 := by
      simpa only [Real.norm_eq_abs] using hK_bigO.norm_norm.pow 3
    refine (hbig.trans hpow).trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with t ht
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg t),
      show |t| ^ 3 = |t| * t ^ 2 by rw [pow_succ, sq_abs]; ring]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.dist_eq] using ht : |t| < c).le (sq_nonneg t)
  have to_tendsto : ∀ {f : ℝ → TTensor m m p}, f =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) →
      Tendsto (fun t : ℝ ↦ (t ^ 2)⁻¹ • f t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := fun {f} hf ↦ by
    rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [nhdsWithin_le_nhds (Asymptotics.isLittleO_iff.mp hf (half_pos hε)),
      self_mem_nhdsWithin] with t ht ht0
    have htne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero htne
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht2.le)]
    rw [Real.norm_of_nonneg ht2.le] at ht
    exact ((mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ht2.le)).trans_eq
      (by field_simp [htne])).trans_lt (half_lt_self hε)
  have hcomb := ((((to_tendsto hM_tay).const_smul (2 : ℝ)).sub
    ((to_tendsto hexp_o).const_smul (2 : ℝ))).sub ((to_tendsto hK_tay).const_smul (2 : ℝ))).sub
    (by simpa only [sub_self] using (hK_tend.mul hK_tend).sub (tendsto_const_nhds (x := v * v)))
  simp only [smul_zero, sub_self] at hcomb
  have hconst : (fun t : ℝ ↦ (2 : ℝ) • ((t ^ 2)⁻¹ • (M t - 1 - t • v - (t ^ 2 / 2) • M₂)) -
      (2 : ℝ) • ((t ^ 2)⁻¹ • (NormedSpace.exp (K t) - (1 + K t + (2⁻¹ : ℝ) • (K t) ^ 2))) -
      (2 : ℝ) • ((t ^ 2)⁻¹ • (K t - t • v - (t ^ 2 / 2) • w)) -
      ((t⁻¹ • K t) * (t⁻¹ • K t) - v * v)) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ : ℝ ↦ w + v * v - M₂ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    have hEM : NormedSpace.exp (K t) = M t := by
      rw [← TTensor.exp_def]; exact (isTPD_mgf hXm hXH hXb t).exp_log
    rw [hEM, sq (K t), smul_mul_assoc, mul_smul_comm]; simp only [smul_sub, smul_add, smul_smul]
    rw [show (2 : ℝ) * ((t ^ 2)⁻¹ * (t ^ 2 / 2)) = 1 by field_simp [ht0],
      show (2 : ℝ) * ((t ^ 2)⁻¹ * (2⁻¹ : ℝ)) = (t ^ 2)⁻¹ by field_simp [ht0],
      show (t⁻¹ * t⁻¹ : ℝ) = (t ^ 2)⁻¹ by field_simp [ht0]]
    simp only [one_smul]; abel
  have hzero := tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hcomb
  rwa [show w = TTensor.cumulant₂ μ X by
    rw [TTensor.cumulant₂_def]; exact eq_sub_of_add_eq (sub_eq_zero.mp hzero)] at hKd2_at

/-- Second iterated derivative `iteratedDeriv 2 (TTensor.cgf μ X) 0 = TTensor.cumulant₂ μ X`
(Eq. `eq:cumulant mean and var`). -/
theorem iteratedDeriv_two_cgf_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ] {m p : ℕ} [NeZero p]
    {X : Ω → TTensor m m p} (hXm : AEMeasurable X μ)
    (hXH : ∀ᵐ ω ∂μ, (X ω).IsTHermitian) {b : ℝ} (hXb : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ b) :
    iteratedDeriv 2 (TTensor.cgf μ X) 0 = TTensor.cumulant₂ μ X := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_cgf_zero hXm hXH hXb).deriv

end Papers.arxiv_2107_06285
