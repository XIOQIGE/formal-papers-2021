module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan Stipanović, "DN-ADMM: Distributed
Newton ADMM for Multi-agent Optimization", arXiv:2109.14243v1, https://arxiv.org/abs/2109.14243.
Original paper copyright (c) 2021 Yichuan Li, Nikolaos M. Freris, Petros Voulgaris, and Dušan
Stipanović, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2109_14243.HessianSplitting

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Spectral Contraction and Truncated Inverse Approximations for DN-ADMM

This module establishes the spectral contraction bound for the normalized splitting matrix
$S_t = D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}$, the Neumann series factorization of $H_t^{-1}$,
and the Loewner and operator-norm error bounds for the $K$-th order truncated Hessian inverse
approximations $\widehat{H}_t^{-1}(K)$ and $\widehat{H}_t(K)$ in Distributed Newton ADMM
(`DNADMM`).

## Main declarations

* **Normalized splitting & contraction**: `DNADMM.invSqrtD`, `DNADMM.invSqrtD_def`,
  `DNADMM.posDef_invSqrtD`, `DNADMM.invSqrtD_mul_self`, `DNADMM.cfcSqrt_diagSplitD_mul_invSqrtD`,
  `DNADMM.invSqrtD_mul_cfcSqrt_diagSplitD`, `DNADMM.normSplitS`, `DNADMM.normSplitS_def`,
  `DNADMM.posSemidef_normSplitS`, `DNADMM.splittingContractionBound`,
  `DNADMM.splittingContractionBound_def`, `DNADMM.splittingContractionBound_nonneg`,
  `DNADMM.splittingContractionBound_lt_one`, `DNADMM.block_inv_diagSplitD_mul_degreeDiag_le`,
  `DNADMM.spectrum_real_offDiagSplitN_mul_inv_degree_subset`,
  `DNADMM.offDiagSplitN_le_splittingContractionBound_smul_diagSplitD`,
  `DNADMM.normSplitS_le_splittingContractionBound`, `DNADMM.spectrum_real_normSplitS_subset`,
  `DNADMM.l2_opNorm_normSplitS_le`, `DNADMM.l2_opNorm_normSplitS_lt_one`,
  `DNADMM.spectralRadius_normSplitS_lt_one`, `DNADMM.hasSum_pow_normSplitS`,
  `DNADMM.inv_hessianH_eq_invSqrtD_mul_inv_one_sub_normSplitS`.
* **Truncated inverse approximations & error bounds**: `DNADMM.approxInvHessian`,
  `DNADMM.approxInvHessian_def`, `DNADMM.approxHessian`, `DNADMM.approxHessian_def`,
  `DNADMM.inv_diagSplitD_le_approxInvHessian`, `DNADMM.posDef_approxInvHessian`,
  `DNADMM.isUnit_approxInvHessian`, `DNADMM.posDef_approxHessian`,
  `DNADMM.approxHessian_le_diagSplitD`, `DNADMM.one_sub_hessianH_mul_approxInvHessian`,
  `DNADMM.l2_opNorm_approxHessian_le`, `DNADMM.approxHessian_sub_hessianH_bounds`,
  `DNADMM.l2_opNorm_approxHessian_sub_hessianH_le_mul`,
  `DNADMM.norm_toEuclideanLin_approxHessian_sub_hessianH_le`.

## Source correspondence

Corresponds to `work.tex` (`arXiv:2109.14243v1`):
* Section III-A, `\label{lemma1}` (lines 190–233):
  `DNADMM.invSqrtD`, `DNADMM.normSplitS`, `DNADMM.splittingContractionBound`,
  `DNADMM.block_inv_diagSplitD_mul_degreeDiag_le`,
  `DNADMM.spectrum_real_offDiagSplitN_mul_inv_degree_subset`,
  `DNADMM.l2_opNorm_normSplitS_le`, `DNADMM.spectrum_real_normSplitS_subset`,
  `DNADMM.spectralRadius_normSplitS_lt_one`, `DNADMM.hasSum_pow_normSplitS`,
  `DNADMM.inv_hessianH_eq_invSqrtD_mul_inv_one_sub_normSplitS`.
* Section III-B, `\label{25}` (lines 235–238): `DNADMM.approxInvHessian`, `DNADMM.approxHessian`.
* Appendix D, `\label{matrix1}`–`\label{66}` (lines 645–690):
  `DNADMM.one_sub_hessianH_mul_approxInvHessian`, `DNADMM.l2_opNorm_approxHessian_le`,
  `DNADMM.approxHessian_sub_hessianH_bounds`,
  `DNADMM.l2_opNorm_approxHessian_sub_hessianH_le_mul`,
  `DNADMM.norm_toEuclideanLin_approxHessian_sub_hessianH_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2109_14243

/-! ### 1. Normalized Splitting $D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}$ and Lemma 1 -/

section NormalizedSplitting

/-- The inverse square root $D_t^{-\frac{1}{2}} = (\mathrm{CFC.sqrt}(D_t))^{-1}$ of the
block-diagonal splitting preconditioner. -/
noncomputable def invSqrtD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (CFC.sqrt (diagSplitD G l μ ε f x))⁻¹

/-- Definitional formula for `DNADMM.invSqrtD`. -/
lemma invSqrtD_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    invSqrtD G l μ ε f x = (CFC.sqrt (diagSplitD G l μ ε f x))⁻¹ := rfl

private lemma posDef_cfcSqrt_of_posDef {n d : ℕ}
    {A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).PosDef := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hpsd : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  refine hpsd.posDef_iff_isUnit.mpr ?_
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (CFC.sqrt A).det * (CFC.sqrt A).det = A.det := by
    rw [← Matrix.det_mul, hsq]
  have hne : (CFC.sqrt A).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact hA.det_pos.ne' hdet.symm
  exact isUnit_iff_ne_zero.mpr hne

/-- Positive definiteness of `invSqrtD` under bounded Hessians, $0 < \mu$, and
$0 \le \varepsilon$. -/
theorem posDef_invSqrtD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (invSqrtD G l μ ε f x).PosDef :=
  (posDef_cfcSqrt_of_posDef (posDef_diagSplitD G l hμ hε hf x)).inv

/-- Squaring `invSqrtD` recovers $D_t^{-1}$. -/
theorem invSqrtD_mul_self {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    invSqrtD G l μ ε f x * invSqrtD G l μ ε f x = (diagSplitD G l μ ε f x)⁻¹ := by
  have hD := posDef_diagSplitD G l hμ hε hf x
  have hsq : CFC.sqrt (diagSplitD G l μ ε f x) * CFC.sqrt (diagSplitD G l μ ε f x) =
      diagSplitD G l μ ε f x := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  have hu : IsUnit (CFC.sqrt (diagSplitD G l μ ε f x)) := (posDef_cfcSqrt_of_posDef hD).isUnit
  have hu_det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [invSqrtD_def]
  have hright : diagSplitD G l μ ε f x * ((CFC.sqrt (diagSplitD G l μ ε f x))⁻¹ *
      (CFC.sqrt (diagSplitD G l μ ε f x))⁻¹) = 1 := by
    set S := CFC.sqrt (diagSplitD G l μ ε f x)
    have hmul : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hu_det
    calc
      diagSplitD G l μ ε f x * (S⁻¹ * S⁻¹)
          = (S * S) * (S⁻¹ * S⁻¹) := by rw [← hsq]
      _ = S * ((S * S⁻¹) * S⁻¹) := by simp only [mul_assoc]
      _ = S * (1 * S⁻¹) := by rw [hmul]
      _ = S * S⁻¹ := by rw [one_mul]
      _ = 1 := hmul
  exact (Matrix.inv_eq_right_inv hright).symm

/-- Product cancellation $D_t^{\frac{1}{2}} D_t^{-\frac{1}{2}} = I$. -/
theorem cfcSqrt_diagSplitD_mul_invSqrtD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    CFC.sqrt (diagSplitD G l μ ε f x) * invSqrtD G l μ ε f x = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_cfcSqrt_of_posDef (posDef_diagSplitD G l hμ hε hf x)).isUnit
  exact Matrix.mul_nonsing_inv _ hu

/-- Product cancellation $D_t^{-\frac{1}{2}} D_t^{\frac{1}{2}} = I$. -/
theorem invSqrtD_mul_cfcSqrt_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    invSqrtD G l μ ε f x * CFC.sqrt (diagSplitD G l μ ε f x) = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp
    (posDef_cfcSqrt_of_posDef (posDef_diagSplitD G l hμ hε hf x)).isUnit
  exact Matrix.nonsing_inv_mul _ hu

/-- The normalized symmetric splitting matrix
$S_t = D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}$. -/
noncomputable def normSplitS {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  invSqrtD G l μ ε f x * offDiagSplitN G d μ * invSqrtD G l μ ε f x

/-- Definitional formula for `DNADMM.normSplitS`. -/
lemma normSplitS_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    normSplitS G l μ ε f x =
      invSqrtD G l μ ε f x * offDiagSplitN G d μ * invSqrtD G l μ ε f x := rfl

/-- Positive semidefiniteness of `normSplitS` under bounded Hessians, $0 < \mu$, and
$0 \le \varepsilon$. -/
theorem posSemidef_normSplitS {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (normSplitS G l μ ε f x).PosSemidef := by
  have hinv_sym := (posDef_invSqrtD G l hμ hε hf x).isHermitian.eq
  have hN := posSemidef_offDiagSplitN G d hμ
  rw [normSplitS_def]
  have heq : invSqrtD G l μ ε f x * offDiagSplitN G d μ * invSqrtD G l μ ε f x =
      invSqrtD G l μ ε f x * offDiagSplitN G d μ * (invSqrtD G l μ ε f x)ᴴ := by
    rw [hinv_sym]
  rw [heq]
  exact hN.mul_mul_conjTranspose_same (invSqrtD G l μ ε f x)

/-- Contraction factor $\rho = \frac{2(n - 1)}{\mu(m_f + \varepsilon) + 2(n - 1)}$ governing the
spectral radius of $D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}$. -/
noncomputable def splittingContractionBound (n : ℕ) (μ m_f ε : ℝ) : ℝ :=
  2 * ((n : ℝ) - 1) / (μ * (m_f + ε) + 2 * ((n : ℝ) - 1))

/-- Definitional formula for `DNADMM.splittingContractionBound`. -/
lemma splittingContractionBound_def (n : ℕ) (μ m_f ε : ℝ) :
    splittingContractionBound n μ m_f ε =
      2 * ((n : ℝ) - 1) / (μ * (m_f + ε) + 2 * ((n : ℝ) - 1)) := rfl

/-- Nonnegativity of `splittingContractionBound` for $1 \le n$, $0 < \mu$, $0 < m_f$, and
$0 \le \varepsilon$. -/
theorem splittingContractionBound_nonneg {n : ℕ} (hn : 1 ≤ n) {μ m_f ε : ℝ}
    (hμ : 0 < μ) (hm : 0 < m_f) (hε : 0 ≤ ε) :
    0 ≤ splittingContractionBound n μ m_f ε := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hden : 0 < μ * (m_f + ε) + 2 * ((n : ℝ) - 1) := by positivity
  rw [splittingContractionBound_def]
  exact div_nonneg (by positivity) hden.le

/-- Strict contraction `splittingContractionBound n μ m_f ε < 1` for $1 \le n$, $0 < \mu$,
$0 < m_f$, and $0 \le \varepsilon$. -/
theorem splittingContractionBound_lt_one {n : ℕ} (hn : 1 ≤ n) {μ m_f ε : ℝ}
    (hμ : 0 < μ) (hm : 0 < m_f) (hε : 0 ≤ ε) :
    splittingContractionBound n μ m_f ε < 1 := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hpos : 0 < μ * (m_f + ε) := mul_pos hμ (add_pos_of_pos_of_nonneg hm hε)
  have hden : 0 < μ * (m_f + ε) + 2 * ((n : ℝ) - 1) := by linarith
  rw [splittingContractionBound_def, div_lt_one hden]
  linarith

private lemma two_smul_lapDiag_sub_lapOffDiag_eq_lapMatrix {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (2 : ℝ) • lapDiag G - (lapDiag G - lapOffDiag G) = G.lapMatrix ℝ := by
  rw [lapMatrix_eq_lapDiag_add_lapOffDiag, two_smul]
  abel

private lemma sub_kronecker_one {n m d : ℕ} (A B : Matrix (Fin n) (Fin m) ℝ) :
    (A - B) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) =
      A ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) - B ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ) := by
  rw [sub_eq_add_neg, Matrix.add_kronecker, show -B = (-1 : ℝ) • B by simp, Matrix.smul_kronecker,
    neg_smul, one_smul, ← sub_eq_add_neg]

private lemma offDiagSplitN_le_two_div_mu_lapDiag {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (d : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    offDiagSplitN G d μ ≤
      (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [offDiagSplitN_def, Matrix.le_iff]
  have hdiff : (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) -
      μ⁻¹ • ((lapDiag G - lapOffDiag G) ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
      μ⁻¹ • (G.lapMatrix ℝ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [div_eq_mul_inv, mul_comm (2 : ℝ) μ⁻¹, mul_smul, ← smul_sub]
    congr 1
    rw [← Matrix.smul_kronecker, ← sub_kronecker_one,
      two_smul_lapDiag_sub_lapOffDiag_eq_lapMatrix]
  rw [hdiff]
  exact ((G.posSemidef_lapMatrix ℝ).kronecker Matrix.PosSemidef.one).smul (inv_nonneg.mpr hμ.le)

/-- L2 operator norm monotonicity on positive semidefinite matrices: if $0 \preceq A \preceq B$,
then $\|A\| \le \|B\|$. -/
private lemma l2_opNorm_le_of_le_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hAB : A ≤ B) :
    open scoped Matrix.Norms.L2Operator in ‖A‖ ≤ ‖B‖ := by
  open scoped Matrix.Norms.L2Operator in
  have hB : B.PosSemidef := by
    rw [show B = A + (B - A) by abel]
    exact hA.add (Matrix.le_iff.mp hAB)
  have hvecA : ∀ v : EuclideanSpace ℝ ι, ‖Matrix.toEuclideanLin A v‖ ≤ ‖B‖ * ‖v‖ := by
    intro v
    have hA_herm := hA.isHermitian
    have hbound : ∀ w : EuclideanSpace ℝ ι, ⟪Matrix.toEuclideanLin A w, w⟫_ℝ ≤
        ‖B‖ * ‖w‖ ^ 2 := fun w ↦ by
      have hdiff := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg w.ofLp
      have hABw : ⟪Matrix.toEuclideanLin A w, w⟫_ℝ ≤
          ⟪Matrix.toEuclideanLin B w, w⟫_ℝ := by
        simpa only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg,
          EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm] using
          hdiff
      have hBw : ⟪Matrix.toEuclideanLin B w, w⟫_ℝ ≤ ‖B‖ * ‖w‖ ^ 2 := by
        calc
          ⟪Matrix.toEuclideanLin B w, w⟫_ℝ
              ≤ |⟪Matrix.toEuclideanLin B w, w⟫_ℝ| := le_abs_self _
          _ ≤ ‖Matrix.toEuclideanLin B w‖ * ‖w‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖B‖ * ‖w‖) * ‖w‖ := by
                gcongr
                exact Matrix.l2_opNorm_mulVec B w
          _ = ‖B‖ * ‖w‖ ^ 2 := by ring
      exact hABw.trans hBw
    let b := hA_herm.eigenvectorBasis
    let lam := hA_herm.eigenvalues
    have hlam : ∀ k : ι, 0 ≤ lam k ∧ lam k ≤ ‖B‖ := fun k ↦ by
      refine ⟨hA.eigenvalues_nonneg k, ?_⟩
      have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
      have hbk_eig : Matrix.toEuclideanLin A (b k) = lam k • b k := by
        ext j; exact congrFun (hA_herm.mulVec_eigenvectorBasis k) j
      have hk := hbound (b k)
      rw [hbk_eig, inner_smul_left, real_inner_self_eq_norm_sq, hbk_norm, one_pow, mul_one,
        mul_one] at hk
      exact hk
    have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 := by
      have hv_rep : v = ∑ k : ι, ⟪b k, v⟫_ℝ • b k := (b.sum_repr' v).symm
      have hAv : Matrix.toEuclideanLin A v = ∑ k : ι, (lam k * ⟪b k, v⟫_ℝ) • b k := by
        conv_lhs => rw [hv_rep]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul]
        have hbk_eig : Matrix.toEuclideanLin A (b k) = lam k • b k := by
          ext j; exact congrFun (hA_herm.mulVec_eigenvectorBasis k) j
        rw [hbk_eig, smul_smul, mul_comm]
      have hnorm_v : ‖v‖ ^ 2 = ∑ k : ι, ⟪b k, v⟫_ℝ ^ 2 := by
        have hsum := b.sum_inner_mul_inner v v
        rw [← real_inner_self_eq_norm_sq, ← hsum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [real_inner_comm (b k) v, sq]
      have hnorm_Av : ‖Matrix.toEuclideanLin A v‖ ^ 2 =
          ∑ k : ι, (lam k * ⟪b k, v⟫_ℝ) ^ 2 := by
        rw [hAv, ← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_smul_left, inner_sum]
        have horth : ∑ j : ι, ⟪b k, (lam j * ⟪b j, v⟫_ℝ) • b j⟫_ℝ = lam k * ⟪b k, v⟫_ℝ := by
          rw [Finset.sum_eq_single k]
          · have hkk : ⟪b k, b k⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
            rw [inner_smul_right, hkk, mul_one]
          · intro j _ hjk
            rw [inner_smul_right, b.orthonormal.2 hjk.symm, mul_zero]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [horth, starRingEnd_apply, star_trivial, sq]
      rw [hnorm_Av, mul_pow, hnorm_v, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hlam k).1 (hlam k).2 2) (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) hvecA

/-- Intermediate Loewner bound on the $i$-th block of $D_t^{-\frac{1}{2}} C^{\frac{1}{2}}$ for
$C = \frac{2}{\mu} L_{\mathrm{dia}} \otimes I_d$ on a simple graph of order $n \ge 2$:
$C^{\frac{1}{2}}_{ii} (D_t^{ii})^{-1} C^{\frac{1}{2}}_{ii} \preceq \rho I_d$. -/
theorem block_inv_diagSplitD_mul_degreeDiag_le {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 2 ≤ n) (l : Fin n)
    {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : Fin n) :
    (2 / μ * (G.degree i : ℝ)) • (localDiagBlock G l μ ε f x i)⁻¹ ≤
      splittingContractionBound n μ m_f ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  set deg_i : ℝ := (G.degree i : ℝ)
  have hdeg_le : deg_i ≤ (n : ℝ) - 1 := by
    have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
      Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hcard
    have hn1 : 1 ≤ n := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
    exact (Nat.cast_le.mpr hcard).trans_eq hcast
  have hdeg_nonneg : 0 ≤ deg_i := Nat.cast_nonneg _
  have h1 : (m_f + ε + 2 * μ⁻¹ * deg_i) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      localDiagBlock G l μ ε f x i := by
    obtain ⟨hlo, _⟩ := (hf.apply i).2.2.2.2 (agentBlock x i)
    rw [localDiagBlock_def]
    have h1' : (m_f + ε + 2 * μ⁻¹ * deg_i) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        m_f • (1 : Matrix (Fin d) (Fin d) ℝ) +
          (2 * μ⁻¹ * deg_i + ε) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      rw [← add_smul]
      congr 1
      ring
    rw [h1']
    refine add_le_add hlo ?_
    rw [Matrix.le_iff, ← sub_smul]
    refine Matrix.PosSemidef.one.smul ?_
    have hif : (0 : ℝ) ≤ if i = l then μ⁻¹ else 0 := by split_ifs <;> positivity
    linarith
  have hc_pos : 0 < m_f + ε + 2 * μ⁻¹ * deg_i := by
    have : 0 < m_f + ε := add_pos_of_pos_of_nonneg hf.1 hε
    positivity
  have hinv_le : (localDiagBlock G l μ ε f x i)⁻¹ ≤
      (m_f + ε + 2 * μ⁻¹ * deg_i)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hA_pd : ((m_f + ε + 2 * μ⁻¹ * deg_i) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
      Matrix.PosDef.one.smul hc_pos
    have hinv_eq : ((m_f + ε + 2 * μ⁻¹ * deg_i) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ =
        (m_f + ε + 2 * μ⁻¹ * deg_i)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul]
    exact hinv_eq ▸ hA_pd.inv_le_inv h1
  have hmul := (Matrix.le_iff.mp hinv_le).smul (show (0 : ℝ) ≤ 2 / μ * deg_i by positivity)
  rw [smul_sub, smul_smul, ← Matrix.le_iff] at hmul
  have hscalar : 2 / μ * deg_i * (m_f + ε + 2 * μ⁻¹ * deg_i)⁻¹ ≤
      splittingContractionBound n μ m_f ε := by
    have hmε : 0 < m_f + ε := add_pos_of_pos_of_nonneg hf.1 hε
    have hn1 : 0 < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith
    have hden : 0 < μ * (m_f + ε) + 2 * ((n : ℝ) - 1) := by positivity
    rw [splittingContractionBound_def]
    have h1' : 2 / μ * deg_i * (m_f + ε + 2 * μ⁻¹ * deg_i)⁻¹ =
        2 * deg_i / (μ * (m_f + ε) + 2 * deg_i) := by
      field_simp [hμ.ne', hc_pos.ne']
    rw [h1', div_le_div_iff₀ (by positivity) hden]
    nlinarith [mul_pos hμ hmε]
  have hstep : (2 / μ * deg_i * (m_f + ε + 2 * μ⁻¹ * deg_i)⁻¹) •
      (1 : Matrix (Fin d) (Fin d) ℝ) ≤
      splittingContractionBound n μ m_f ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [Matrix.le_iff, ← sub_smul]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hscalar)
  exact hmul.trans hstep

/-- On a connected graph with $n \ge 2$, the degree diagonal matrix
$C = \frac{2}{\mu}(L_{\mathrm{dia}} \otimes I_d)$ is positive definite and every real eigenvalue of
$N C^{-1}$ lies in $[0, 1]$. -/
theorem spectrum_real_offDiagSplitN_mul_inv_degree_subset {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hconn : G.Connected)
    {μ : ℝ} (hμ : 0 < μ) :
    let C := (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
    C.PosDef ∧ spectrum ℝ (offDiagSplitN G d μ * C⁻¹) ⊆ Set.Icc 0 1 := by
  dsimp only
  set C := (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))
  have hdeg_pos : ∀ i : Fin n, 0 < G.degree i := fun i ↦ by
    have hcard : 1 < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    obtain ⟨w⟩ := hconn i j
    cases w with
    | nil => exact False.elim (hj rfl)
    | @cons _ k _ hadj _ =>
      exact Finset.card_pos.mpr ⟨k, (G.mem_neighborFinset i k).mpr hadj⟩
  have hL_pd : (lapDiag G).PosDef := by
    rw [lapDiag_def, SimpleGraph.degMatrix, Matrix.posDef_diagonal_iff]
    intro i
    exact Nat.cast_pos.mpr (hdeg_pos i)
  have hC_pd : C.PosDef := (hL_pd.kronecker Matrix.PosDef.one).smul (by positivity)
  refine ⟨hC_pd, fun lam hlam ↦ ?_⟩
  have hC_sqrt_pd : (CFC.sqrt C).PosDef := posDef_cfcSqrt_of_posDef hC_pd
  have hC_sqrt_unit := hC_sqrt_pd.isUnit
  have hC_sqrt_det := (Matrix.isUnit_iff_isUnit_det _).mp hC_sqrt_unit
  have hC_sq : CFC.sqrt C * CFC.sqrt C = C := CFC.sqrt_mul_sqrt_self C hC_pd.posSemidef.nonneg
  set M := (CFC.sqrt C)⁻¹ * offDiagSplitN G d μ * (CFC.sqrt C)⁻¹
  have hsim : (CFC.sqrt C)⁻¹ * (offDiagSplitN G d μ * C⁻¹) * CFC.sqrt C = M := by
    have hCinv : C⁻¹ = (CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹ := by
      conv_lhs => rw [← hC_sq, Matrix.mul_inv_rev]
    rw [hCinv]
    calc
      (CFC.sqrt C)⁻¹ * (offDiagSplitN G d μ * ((CFC.sqrt C)⁻¹ * (CFC.sqrt C)⁻¹)) * CFC.sqrt C
          = (CFC.sqrt C)⁻¹ * offDiagSplitN G d μ * (CFC.sqrt C)⁻¹ *
              ((CFC.sqrt C)⁻¹ * CFC.sqrt C) := by simp only [mul_assoc]
      _ = M := by rw [Matrix.nonsing_inv_mul _ hC_sqrt_det, mul_one]
  have hlam_M : lam ∈ spectrum ℝ M := by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly] at hlam ⊢
    rw [← hsim]
    have hchar : ((CFC.sqrt C)⁻¹ * (offDiagSplitN G d μ * C⁻¹) * CFC.sqrt C).charpoly =
        (offDiagSplitN G d μ * C⁻¹).charpoly := by
      rw [mul_assoc, Matrix.charpoly_mul_comm, mul_assoc,
        Matrix.mul_nonsing_inv _ hC_sqrt_det, mul_one]
    simpa only [hchar] using hlam
  have hM_psd : M.PosSemidef := by
    have hN := posSemidef_offDiagSplitN G d hμ
    have hsym := hC_sqrt_pd.inv.isHermitian.eq
    have heq : M = (CFC.sqrt C)⁻¹ * offDiagSplitN G d μ * ((CFC.sqrt C)⁻¹)ᴴ := by
      dsimp only [M]
      rw [hsym]
    rw [heq]
    exact hN.mul_mul_conjTranspose_same (CFC.sqrt C)⁻¹
  have hM_le_one : M ≤ 1 := by
    have hNC := Matrix.le_iff.mp (offDiagSplitN_le_two_div_mu_lapDiag G d hμ)
    have hconj := hNC.mul_mul_conjTranspose_same (CFC.sqrt C)⁻¹
    have hsym := hC_sqrt_pd.inv.isHermitian.eq
    rw [hsym, Matrix.mul_sub, Matrix.sub_mul] at hconj
    have hC_conj : (CFC.sqrt C)⁻¹ * C * (CFC.sqrt C)⁻¹ = 1 := by
      conv_lhs => enter [1, 2]; rw [← hC_sq]
      calc
        (CFC.sqrt C)⁻¹ * (CFC.sqrt C * CFC.sqrt C) * (CFC.sqrt C)⁻¹
            = ((CFC.sqrt C)⁻¹ * CFC.sqrt C) * (CFC.sqrt C * (CFC.sqrt C)⁻¹) := by
              simp only [mul_assoc]
        _ = 1 * 1 := by
              rw [Matrix.nonsing_inv_mul _ hC_sqrt_det, Matrix.mul_nonsing_inv _ hC_sqrt_det]
        _ = 1 := one_mul 1
    rw [hC_conj] at hconj
    exact Matrix.le_iff.mpr hconj
  have hM_herm := hM_psd.isHermitian
  rw [hM_herm.spectrum_real_eq_range_eigenvalues] at hlam_M
  obtain ⟨k, rfl⟩ := hlam_M
  refine ⟨hM_psd.eigenvalues_nonneg k, ?_⟩
  have h1M := Matrix.le_iff.mp hM_le_one
  have heig : 0 ≤ 1 - hM_herm.eigenvalues k := by
    have hv := h1M.dotProduct_mulVec_nonneg (hM_herm.eigenvectorBasis k).ofLp
    have hmv : M *ᵥ (hM_herm.eigenvectorBasis k).ofLp =
        hM_herm.eigenvalues k • (hM_herm.eigenvectorBasis k).ofLp :=
      hM_herm.mulVec_eigenvectorBasis k
    have hnorm : (hM_herm.eigenvectorBasis k).ofLp ⬝ᵥ
        (hM_herm.eigenvectorBasis k).ofLp = 1 := by
      have hn' := hM_herm.eigenvectorBasis.orthonormal.1 k
      rw [← one_pow 2, ← hn', ← real_inner_self_eq_norm_sq]
      rfl
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hmv,
      dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hv
    exact hv
  linarith

private lemma two_div_mu_lapDiag_le_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ diagSplitD G l μ ε f x := by
  have hF_lo : m_f • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianMatrix (stackedSmoothCost f) x :=
    (hf.hasBoundedHessianSingle_stacked.2.2.2.2 x).1
  have hE_psd : (μ⁻¹ • (Matrix.vecMulVec (Pi.single l (1 : ℝ)) (Pi.single l 1) ⊗ₖ
      (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef := by
    have hv := Matrix.posSemidef_vecMulVec_self_star (Pi.single l (1 : ℝ))
    simp only [star_trivial] at hv
    exact (hv.kronecker Matrix.PosSemidef.one).smul (inv_nonneg.mpr hμ.le)
  rw [diagSplitD_def, add_smul, show (2 / μ) = 2 * μ⁻¹ by ring]
  have hstep : m_f • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) +
      ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      hessianMatrix (stackedSmoothCost f) x +
        (μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
          (1 : Matrix (Fin d) (Fin d) ℝ)) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) :=
    add_le_add hF_lo (le_add_of_nonneg_left hE_psd.nonneg)
  have hstep2 : (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (m_f • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) +
        ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) ≤
      (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (hessianMatrix (stackedSmoothCost f) x +
          (μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ))) :=
    add_le_add_right hstep ((2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) |>.trans_eq
      (by abel) |>.trans_eq' (by abel)
  refine hstep2.trans_eq ?_
  calc
    (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (hessianMatrix (stackedSmoothCost f) x +
          (μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
            (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)))
        = (hessianMatrix (stackedSmoothCost f) x +
            μ⁻¹ • (Matrix.vecMulVec (Pi.single l 1) (Pi.single l 1) ⊗ₖ
              (1 : Matrix (Fin d) (Fin d) ℝ)) +
            (2 * μ⁻¹) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) +
          ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by abel
    _ = diagSplitD G l μ ε f x := (diagSplitD_def G l μ ε f x).symm

/-- Loewner bound $N \preceq \rho D_t$ for $\rho = \mathrm{splittingContractionBound}\, n\, \mu\,
m_f\, \varepsilon$, valid for all $n \ge 1$ under bounded Hessians, $0 < \mu$, and
$0 \le \varepsilon$. -/
theorem offDiagSplitN_le_splittingContractionBound_smul_diagSplitD {n d : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ}
    (hμ : 0 < μ) (hε : 0 ≤ ε) {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsTwiceDiffBoundedHessian m_f M_f f) (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    offDiagSplitN G d μ ≤
      splittingContractionBound n μ m_f ε • diagSplitD G l μ ε f x := by
  set ρ := splittingContractionBound n μ m_f ε
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt l.pos
  have hρ_nonneg : 0 ≤ ρ := splittingContractionBound_nonneg hn1 hμ hf.1 hε
  have hρ_lt : ρ < 1 := splittingContractionBound_lt_one hn1 hμ hf.1 hε
  have h1_sub_ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hN_le_C : offDiagSplitN G d μ ≤
      (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    offDiagSplitN_le_two_div_mu_lapDiag G d hμ
  have hC_le_D : (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      (2 * ((n : ℝ) - 1) / μ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
    have hdiff : (((n : ℝ) - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - lapDiag G).PosSemidef := by
      rw [lapDiag_def, SimpleGraph.degMatrix, ← Matrix.diagonal_one, ← Matrix.diagonal_smul]
      change (Matrix.diagonal (fun _ : Fin n ↦ ((n : ℝ) - 1) * 1) -
        Matrix.diagonal (fun i : Fin n ↦ (G.degree i : ℝ))).PosSemidef
      have hsub_diag : (Matrix.diagonal (fun _ : Fin n ↦ ((n : ℝ) - 1) * 1) -
          Matrix.diagonal (fun i : Fin n ↦ (G.degree i : ℝ))) =
          Matrix.diagonal (fun i : Fin n ↦ ((n : ℝ) - 1) * 1 - (G.degree i : ℝ)) := by
        rw [← Matrix.diagonal_sub]
      rw [hsub_diag, Matrix.posSemidef_diagonal_iff]
      intro i
      have hsub : G.neighborFinset i ⊆ Finset.univ.erase i := fun j hj ↦
        Finset.mem_erase.mpr ⟨((G.mem_neighborFinset i j).mp hj).ne.symm, Finset.mem_univ j⟩
      have hcard := Finset.card_le_card hsub
      rw [SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hcard
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
      have hdeg : (G.degree i : ℝ) ≤ (n : ℝ) - 1 := (Nat.cast_le.mpr hcard).trans_eq hcast
      change 0 ≤ ((n : ℝ) - 1) * 1 - (G.degree i : ℝ)
      linarith
    have hkron : (2 * μ⁻¹) • ((((n : ℝ) - 1) • (1 : Matrix (Fin n) (Fin n) ℝ) - lapDiag G) ⊗ₖ
        (1 : Matrix (Fin d) (Fin d) ℝ)) =
        (2 * ((n : ℝ) - 1) / μ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) -
          (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [sub_kronecker_one, Matrix.smul_kronecker, Matrix.one_kronecker_one, smul_sub, smul_smul,
        show 2 * μ⁻¹ * ((n : ℝ) - 1) = 2 * ((n : ℝ) - 1) / μ by ring,
        show (2 : ℝ) / μ = 2 * μ⁻¹ by ring]
    rw [Matrix.le_iff, ← hkron]
    exact (hdiff.kronecker Matrix.PosSemidef.one).smul (by positivity)
  have hC_add_lo : (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ diagSplitD G l μ ε f x :=
    two_div_mu_lapDiag_le_diagSplitD G l hμ hf x
  have hkey : (1 - ρ) • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
      ρ • ((m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) := by
    have hid : (1 - ρ) * (2 * ((n : ℝ) - 1) / μ) = ρ * (m_f + ε) := by
      have hmε : 0 < m_f + ε := add_pos_of_pos_of_nonneg hf.1 hε
      have hn0 : 0 ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
        linarith
      have hden : μ * (m_f + ε) + 2 * ((n : ℝ) - 1) ≠ 0 := by positivity
      dsimp only [ρ]
      rw [splittingContractionBound_def]
      field_simp [hμ.ne', hden]
      ring
    have h1 : (1 - ρ) • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) ≤
        (1 - ρ) • ((2 * ((n : ℝ) - 1) / μ) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) := by
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hC_le_D).smul h1_sub_ρ.le
    refine h1.trans_eq ?_
    rw [smul_smul, smul_smul, hid]
  have h2 : (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      ρ • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
        (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) := by
    rw [smul_add, Matrix.le_iff]
    have hdiff : ρ • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) +
        ρ • ((m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) -
        (2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) =
        ρ • ((m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) -
          (1 - ρ) • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))) := by
      rw [sub_smul, one_smul]
      abel
    rw [hdiff]
    exact Matrix.le_iff.mp hkey
  have h3 : ρ • ((2 / μ) • (lapDiag G ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (m_f + ε) • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)) ≤
      ρ • diagSplitD G l μ ε f x := by
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hC_add_lo).smul hρ_nonneg
  exact hN_le_C.trans (h2.trans h3)

/-- Loewner upper bound $S_t \preceq \rho I$ on the normalized splitting matrix
$S_t = D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}$. -/
theorem normSplitS_le_splittingContractionBound {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    normSplitS G l μ ε f x ≤
      splittingContractionBound n μ m_f ε • (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) := by
  have hND := offDiagSplitN_le_splittingContractionBound_smul_diagSplitD G l hμ hε hf x
  have hconj := (Matrix.le_iff.mp hND).mul_mul_conjTranspose_same (invSqrtD G l μ ε f x)
  have hinv_sym := (posDef_invSqrtD G l hμ hε hf x).isHermitian.eq
  have hD := posDef_diagSplitD G l hμ hε hf x
  have hsq : CFC.sqrt (diagSplitD G l μ ε f x) * CFC.sqrt (diagSplitD G l μ ε f x) =
      diagSplitD G l μ ε f x := CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_cfcSqrt_of_posDef hD).isUnit
  have hD_conj : invSqrtD G l μ ε f x * diagSplitD G l μ ε f x * invSqrtD G l μ ε f x = 1 := by
    calc
      invSqrtD G l μ ε f x * diagSplitD G l μ ε f x * invSqrtD G l μ ε f x
          = invSqrtD G l μ ε f x *
              (CFC.sqrt (diagSplitD G l μ ε f x) * CFC.sqrt (diagSplitD G l μ ε f x)) *
              invSqrtD G l μ ε f x := by rw [hsq]
      _ = (invSqrtD G l μ ε f x * CFC.sqrt (diagSplitD G l μ ε f x)) *
            (CFC.sqrt (diagSplitD G l μ ε f x) * invSqrtD G l μ ε f x) := by
          simp only [mul_assoc]
      _ = 1 * 1 := by
          rw [invSqrtD_def, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet]
      _ = 1 := one_mul 1
  rw [hinv_sym, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hD_conj,
    ← normSplitS_def] at hconj
  exact Matrix.le_iff.mpr hconj

/-- **Lemma 1 (spectral enclosure)**: every real eigenvalue of `normSplitS` lies in
$[0, \mathrm{splittingContractionBound}\, n\, \mu\, m_f\, \varepsilon]$. -/
theorem spectrum_real_normSplitS_subset {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    spectrum ℝ (normSplitS G l μ ε f x) ⊆
      Set.Icc 0 (splittingContractionBound n μ m_f ε) := by
  set S := normSplitS G l μ ε f x
  have hS_psd : S.PosSemidef := posSemidef_normSplitS G l hμ hε hf x
  have hS_herm := hS_psd.isHermitian
  have hS_le : (splittingContractionBound n μ m_f ε •
      (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) - S).PosSemidef :=
    Matrix.le_iff.mp (normSplitS_le_splittingContractionBound G l hμ hε hf x)
  intro lam hlam
  rw [hS_herm.spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨k, rfl⟩ := hlam
  refine ⟨hS_psd.eigenvalues_nonneg k, ?_⟩
  have hv := hS_le.dotProduct_mulVec_nonneg (hS_herm.eigenvectorBasis k).ofLp
  have hmv : S *ᵥ (hS_herm.eigenvectorBasis k).ofLp =
      hS_herm.eigenvalues k • (hS_herm.eigenvectorBasis k).ofLp :=
    hS_herm.mulVec_eigenvectorBasis k
  have hnorm : (hS_herm.eigenvectorBasis k).ofLp ⬝ᵥ
      (hS_herm.eigenvectorBasis k).ofLp = 1 := by
    have hn := hS_herm.eigenvectorBasis.orthonormal.1 k
    rw [← one_pow 2, ← hn, ← real_inner_self_eq_norm_sq]
    rfl
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hmv, hnorm, mul_one, sub_nonneg] at hv
  exact hv

/-- **Lemma 1 (L2 operator-norm bound)**: $\|D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}\| \le
\frac{2(n - 1)}{\mu(m_f + \varepsilon) + 2(n - 1)}$. -/
theorem l2_opNorm_normSplitS_le {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    open scoped Matrix.Norms.L2Operator in
      ‖normSplitS G l μ ε f x‖ ≤ splittingContractionBound n μ m_f ε := by
  open scoped Matrix.Norms.L2Operator in
  set S := normSplitS G l μ ε f x
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt l.pos
  have hρ : 0 ≤ splittingContractionBound n μ m_f ε :=
    splittingContractionBound_nonneg hn1 hμ hf.1 hε
  have hS_psd := posSemidef_normSplitS G l hμ hε hf x
  have hS_le : S ≤ splittingContractionBound n μ m_f ε •
      (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :=
    normSplitS_le_splittingContractionBound G l hμ hε hf x
  have hnorm_le := l2_opNorm_le_of_le_of_posSemidef hS_psd hS_le
  have hsmul_le : ‖splittingContractionBound n μ m_f ε •
      (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)‖ ≤
      splittingContractionBound n μ m_f ε := by
    rw [norm_smul, Real.norm_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ Matrix.l2_opNorm_one_le
  exact hnorm_le.trans hsmul_le

/-- **Lemma 1 (strict L2 operator-norm contraction)**:
$\|D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}\| < 1$. -/
theorem l2_opNorm_normSplitS_lt_one {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    open scoped Matrix.Norms.L2Operator in
      ‖normSplitS G l μ ε f x‖ < 1 :=
  (l2_opNorm_normSplitS_le G l hμ hε hf x).trans_lt
    (splittingContractionBound_lt_one (Nat.succ_le_of_lt l.pos) hμ hf.1 hε)

/-- **Lemma 1 (spectral radius)**: $\rho(D_t^{-\frac{1}{2}} N D_t^{-\frac{1}{2}}) < 1$ in
$\mathbb{C}^{nd \times nd}$. -/
theorem spectralRadius_normSplitS_lt_one {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    spectralRadius ℂ ((normSplitS G l μ ε f x).map Complex.ofReal) < 1 := by
  rw [Matrix.spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]
  intro lam v hv hTv
  set S := normSplitS G l μ ε f x
  have hS_herm : S.IsHermitian := (posSemidef_normSplitS G l hμ hε hf x).isHermitian
  have hlam_mem : lam ∈ spectrum ℂ (S.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv, hTv⟩
  have hSC_herm : (S.map Complex.ofReal).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun hS_herm.isSymm.eq p) q)
  rw [hSC_herm.spectrum_eq_image_range] at hlam_mem
  obtain ⟨lamR, hlamR_range, rfl⟩ := hlam_mem
  have hlamR_mem : lamR ∈ spectrum ℝ S := by
    rw [hS_herm.spectrum_real_eq_range_eigenvalues]
    obtain ⟨k, hk⟩ := hlamR_range
    rw [← hk]
    have hchar : (S.map (Complex.ofRealHom : ℝ →+* ℂ)).charpoly =
        S.charpoly.map Complex.ofRealHom := by
      rw [Matrix.charpoly_map]
    have heig_mem : Complex.ofReal (hSC_herm.eigenvalues k) ∈
        spectrum ℂ (S.map Complex.ofReal) := by
      rw [hSC_herm.spectrum_eq_image_range]
      exact ⟨hSC_herm.eigenvalues k, ⟨k, rfl⟩, rfl⟩
    have heig_mem' : Complex.ofRealHom (hSC_herm.eigenvalues k) ∈
        spectrum ℂ (S.map (Complex.ofRealHom : ℝ →+* ℂ)) := heig_mem
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hchar, Polynomial.IsRoot.def,
      Polynomial.eval_map, Complex.ofRealHom_eq_coe] at heig_mem'
    have heval : Polynomial.eval (hSC_herm.eigenvalues k) S.charpoly = 0 := by
      have h1 : Complex.ofReal (Polynomial.eval (hSC_herm.eigenvalues k) S.charpoly) = 0 := by
        simpa [Polynomial.eval₂_at_apply, ← Complex.ofRealHom_eq_coe] using heig_mem'
      exact Complex.ofReal_eq_zero.mp h1
    have hmemS : hSC_herm.eigenvalues k ∈ spectrum ℝ S :=
      Matrix.mem_spectrum_iff_isRoot_charpoly.mpr heval
    rwa [hS_herm.spectrum_real_eq_range_eigenvalues] at hmemS
  have hIcc := spectrum_real_normSplitS_subset G l hμ hε hf x hlamR_mem
  have hnorm_eq : ‖Complex.ofReal lamR‖ = lamR := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hIcc.1]
  change ‖Complex.ofReal lamR‖ < 1
  rw [hnorm_eq]
  exact hIcc.2.trans_lt (splittingContractionBound_lt_one (Nat.succ_le_of_lt l.pos) hμ hf.1 hε)

/-- Convergent Neumann series $\sum_{i=0}^\infty S_t^i = (I - S_t)^{-1}$. -/
theorem hasSum_pow_normSplitS {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    open scoped Matrix.Norms.L2Operator in
      HasSum (fun i : ℕ ↦ normSplitS G l μ ε f x ^ i)
        (1 - normSplitS G l μ ε f x)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  set S := normSplitS G l μ ε f x
  have hnorm : ‖S‖ < 1 := l2_opNorm_normSplitS_lt_one G l hμ hε hf x
  have hsum := hasSum_geom_series_inverse S hnorm
  have hunit : IsUnit (1 - S) := isUnit_one_sub_of_norm_lt_one hnorm
  have hinv_eq : Ring.inverse (1 - S) = (1 - S)⁻¹ := by
    rw [Ring.inverse_of_isUnit hunit]
    refine (Matrix.inv_eq_right_inv ?_).symm
    exact hunit.unit.mul_inv
  rwa [hinv_eq] at hsum

/-- Exact Neumann factorization of the Hessian inverse:
$H_t^{-1} = D_t^{-\frac{1}{2}} (I - S_t)^{-1} D_t^{-\frac{1}{2}}$. -/
theorem inv_hessianH_eq_invSqrtD_mul_inv_one_sub_normSplitS {n m d : ℕ}
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {src tgt : Fin m → Fin n}
    (h : G.IsGraphOrientation src tgt) (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) :
    (hessianH src tgt l μ ε f x)⁻¹ =
      invSqrtD G l μ ε f x * (1 - normSplitS G l μ ε f x)⁻¹ * invSqrtD G l μ ε f x := by
  open scoped Matrix.Norms.L2Operator in
  set H := hessianH src tgt l μ ε f x
  set S := normSplitS G l μ ε f x
  set Dhs := invSqrtD G l μ ε f x
  set Ds := CFC.sqrt (diagSplitD G l μ ε f x)
  have hDs_rhs : Ds * Dhs = 1 := cfcSqrt_diagSplitD_mul_invSqrtD G l hμ hε hf x
  have hDhs_lhs : Dhs * Ds = 1 := invSqrtD_mul_cfcSqrt_diagSplitD G l hμ hε hf x
  have hDs_sq : Ds * Ds = diagSplitD G l μ ε f x :=
    CFC.sqrt_mul_sqrt_self _ (posDef_diagSplitD G l hμ hε hf x).posSemidef.nonneg
  have hH_split : H = Ds * (1 - S) * Ds := by
    calc
      H = diagSplitD G l μ ε f x - offDiagSplitN G d μ :=
            hessianH_eq_diagSplitD_sub_offDiagSplitN h l μ ε f x
      _ = Ds * Ds - (Ds * Dhs) * offDiagSplitN G d μ * (Dhs * Ds) := by
            rw [hDs_sq, hDs_rhs, hDhs_lhs, one_mul, mul_one]
      _ = Ds * (1 - S) * Ds := by
            dsimp only [S]
            rw [normSplitS_def, mul_sub, sub_mul, mul_one]
            simp only [Dhs, mul_assoc]
  have hunit_one_sub : IsUnit (1 - S) :=
    isUnit_one_sub_of_norm_lt_one (l2_opNorm_normSplitS_lt_one G l hμ hε hf x)
  have hdet_one_sub := (Matrix.isUnit_iff_isUnit_det _).mp hunit_one_sub
  refine (Matrix.inv_eq_right_inv (?_ : H * (Dhs * (1 - S)⁻¹ * Dhs) = 1)).symm |>.symm
  calc
    H * (Dhs * (1 - S)⁻¹ * Dhs)
        = (Ds * (1 - S) * Ds) * (Dhs * (1 - S)⁻¹ * Dhs) := by rw [hH_split]
    _ = Ds * (1 - S) * (Ds * Dhs) * (1 - S)⁻¹ * Dhs := by simp only [mul_assoc]
    _ = Ds * ((1 - S) * (1 - S)⁻¹) * Dhs := by rw [hDs_rhs, mul_one]; simp only [mul_assoc]
    _ = Ds * Dhs := by rw [Matrix.mul_nonsing_inv _ hdet_one_sub, mul_one]
    _ = 1 := hDs_rhs

end NormalizedSplitting

/-! ### 2. Truncated $K$-th Order Approximations and Error Bounds -/

section TruncatedApproximation

/-- The $K$-th order truncated Hessian inverse approximation
$\widehat{H}_t^{-1}(K) = D_t^{-\frac{1}{2}} \left(\sum_{i=0}^K S_t^i\right) D_t^{-\frac{1}{2}}$.
-/
noncomputable def approxInvHessian {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  invSqrtD G l μ ε f x * (∑ i ∈ Finset.range (K + 1), normSplitS G l μ ε f x ^ i) *
    invSqrtD G l μ ε f x

/-- Definitional formula for `DNADMM.approxInvHessian`. -/
lemma approxInvHessian_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    approxInvHessian G l μ ε f x K =
      invSqrtD G l μ ε f x * (∑ i ∈ Finset.range (K + 1), normSplitS G l μ ε f x ^ i) *
        invSqrtD G l μ ε f x := rfl

/-- The $K$-th order approximate Hessian $\widehat{H}_t(K) = (\widehat{H}_t^{-1}(K))^{-1}$. -/
noncomputable def approxHessian {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ :=
  (approxInvHessian G l μ ε f x K)⁻¹

/-- Definitional formula for `DNADMM.approxHessian`. -/
lemma approxHessian_def {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : Fin n) (μ ε : ℝ) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    approxHessian G l μ ε f x K = (approxInvHessian G l μ ε f x K)⁻¹ := rfl

/-- Loewner lower bound $D_t^{-1} \preceq \widehat{H}_t^{-1}(K)$. -/
theorem inv_diagSplitD_le_approxInvHessian {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    (diagSplitD G l μ ε f x)⁻¹ ≤ approxInvHessian G l μ ε f x K := by
  have hsum_ge_one : (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
      ∑ i ∈ Finset.range (K + 1), normSplitS G l μ ε f x ^ i := by
    rw [Finset.sum_range_succ', pow_zero, add_comm]
    have hpsd : (∑ i ∈ Finset.range K, normSplitS G l μ ε f x ^ (i + 1)).PosSemidef :=
      Matrix.posSemidef_sum (Finset.range K) fun i _ ↦
        (posSemidef_normSplitS G l hμ hε hf x).pow (i + 1)
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact hpsd
  have hconj := (Matrix.le_iff.mp hsum_ge_one).mul_mul_conjTranspose_same (invSqrtD G l μ ε f x)
  have hsym := (posDef_invSqrtD G l hμ hε hf x).isHermitian.eq
  rw [hsym, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    invSqrtD_mul_self G l hμ hε hf x, ← approxInvHessian_def] at hconj
  exact Matrix.le_iff.mpr hconj

/-- Strictly positive definiteness of $\widehat{H}_t^{-1}(K)$. -/
theorem posDef_approxInvHessian {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    (approxInvHessian G l μ ε f x K).PosDef := by
  have hDinv_pd : (diagSplitD G l μ ε f x)⁻¹.PosDef :=
    (posDef_diagSplitD G l hμ hε hf x).inv
  have hsub : (approxInvHessian G l μ ε f x K - (diagSplitD G l μ ε f x)⁻¹).PosSemidef :=
    Matrix.le_iff.mp (inv_diagSplitD_le_approxInvHessian G l hμ hε hf x K)
  rw [show approxInvHessian G l μ ε f x K =
      (diagSplitD G l μ ε f x)⁻¹ +
        (approxInvHessian G l μ ε f x K - (diagSplitD G l μ ε f x)⁻¹) by abel]
  exact hDinv_pd.add_posSemidef hsub

/-- Invertibility (`IsUnit`) of $\widehat{H}_t^{-1}(K)$. -/
theorem isUnit_approxInvHessian {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    IsUnit (approxInvHessian G l μ ε f x K) :=
  (posDef_approxInvHessian G l hμ hε hf x K).isUnit

/-- Strictly positive definiteness of $\widehat{H}_t(K)$. -/
theorem posDef_approxHessian {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    (approxHessian G l μ ε f x K).PosDef :=
  (posDef_approxInvHessian G l hμ hε hf x K).inv

/-- Loewner upper bound $\widehat{H}_t(K) \preceq D_t$. -/
theorem approxHessian_le_diagSplitD {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    approxHessian G l μ ε f x K ≤ diagSplitD G l μ ε f x := by
  have hD_pd := posDef_diagSplitD G l hμ hε hf x
  have hDinv_pd := hD_pd.inv
  have hle := hDinv_pd.inv_le_inv (inv_diagSplitD_le_approxInvHessian G l hμ hε hf x K)
  have hD_det := (Matrix.isUnit_iff_isUnit_det _).mp hD_pd.isUnit
  have hDinv_inv : ((diagSplitD G l μ ε f x)⁻¹)⁻¹ = diagSplitD G l μ ε f x :=
    Matrix.nonsing_inv_nonsing_inv _ hD_det
  rwa [hDinv_inv, ← approxHessian_def] at hle

private lemma normSplitS_pow_mul_invSqrtD {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (i : ℕ) :
    invSqrtD G l μ ε f x * normSplitS G l μ ε f x ^ i * invSqrtD G l μ ε f x =
      (diagSplitD G l μ ε f x)⁻¹ *
        (offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹) ^ i := by
  induction i with
  | zero => simp [invSqrtD_mul_self G l hμ hε hf x]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    calc
      invSqrtD G l μ ε f x * (normSplitS G l μ ε f x ^ i * normSplitS G l μ ε f x) *
          invSqrtD G l μ ε f x
          = (invSqrtD G l μ ε f x * normSplitS G l μ ε f x ^ i * invSqrtD G l μ ε f x) *
              offDiagSplitN G d μ *
              (invSqrtD G l μ ε f x * invSqrtD G l μ ε f x) := by
            simp only [normSplitS_def, mul_assoc]
      _ = (diagSplitD G l μ ε f x)⁻¹ *
            (offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹) ^ i *
            offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹ := by
          rw [ih, invSqrtD_mul_self G l hμ hε hf x]
      _ = (diagSplitD G l μ ε f x)⁻¹ *
            ((offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹) ^ i *
              (offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹)) := by
          simp only [mul_assoc]

/-- **Telescoping identity**: under `h : G.IsGraphOrientation src tgt`,
$I - H_t \widehat{H}_t^{-1}(K) = (N D_t^{-1})^{K+1}$. -/
theorem one_sub_hessianH_mul_approxInvHessian {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    1 - hessianH src tgt l μ ε f x * approxInvHessian G l μ ε f x K =
      (offDiagSplitN G d μ * (diagSplitD G l μ ε f x)⁻¹) ^ (K + 1) := by
  set D := diagSplitD G l μ ε f x
  set N := offDiagSplitN G d μ
  set Q := N * D⁻¹
  have hD_det := (Matrix.isUnit_iff_isUnit_det _).mp (posDef_diagSplitD G l hμ hε hf x).isUnit
  have happrox : approxInvHessian G l μ ε f x K =
      ∑ i ∈ Finset.range (K + 1), D⁻¹ * Q ^ i := by
    rw [approxInvHessian_def, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact normSplitS_pow_mul_invSqrtD G l hμ hε hf x i
  have hH_mul : hessianH src tgt l μ ε f x * approxInvHessian G l μ ε f x K =
      (∑ i ∈ Finset.range (K + 1), Q ^ i) - ∑ i ∈ Finset.range (K + 1), Q ^ (i + 1) := by
    rw [hessianH_eq_diagSplitD_sub_offDiagSplitN h l μ ε f x, happrox, Matrix.sub_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_assoc, Matrix.mul_nonsing_inv D hD_det, one_mul]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', ← mul_assoc]
  rw [hH_mul, ← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun i ↦ Q ^ i) (K + 1), pow_zero]
  simp only [sub_sub_cancel]

/-- L2 operator-norm bound on the $K$-th order approximate Hessian:
$\|\widehat{H}_t(K)\| \le M_f + \varepsilon + \frac{1 + 2(n - 1)}{\mu}$. -/
theorem l2_opNorm_approxHessian_le {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    open scoped Matrix.Norms.L2Operator in
      ‖approxHessian G l μ ε f x K‖ ≤ M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by
  open scoped Matrix.Norms.L2Operator in
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt l.pos
  have hn0 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    linarith
  have hM_nonneg : 0 ≤ M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by
    have := hf.2.1
    positivity
  have hH_psd := (posDef_approxHessian G l hμ hε hf x K).posSemidef
  have hle_M : approxHessian G l μ ε f x K ≤
      (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) •
        (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) :=
    (approxHessian_le_diagSplitD G l hμ hε hf x K).trans
      (diagSplitD_bounds G l hμ hf x).2
  have hnorm_le := l2_opNorm_le_of_le_of_posSemidef hH_psd hle_M
  have hsmul_le : ‖(M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) •
      (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)‖ ≤
      M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ := by
    rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
    exact mul_le_of_le_one_right hM_nonneg Matrix.l2_opNorm_one_le
  exact hnorm_le.trans hsmul_le

private lemma real_one_sub_inv_geom_bound {s ρ : ℝ} (hs0 : 0 ≤ s) (hsρ : s ≤ ρ)
    (K : ℕ) :
    let p := ∑ i ∈ Finset.range (K + 1), s ^ i
    0 < p ∧ 0 ≤ p⁻¹ - (1 - s) ∧ p⁻¹ - (1 - s) ≤ ρ ^ (K + 1) * p⁻¹ := by
  intro p
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [Finset.sum_range_succ', pow_zero]
    have hsum : 0 ≤ ∑ i ∈ Finset.range K, s ^ (i + 1) :=
      Finset.sum_nonneg fun i _ ↦ pow_nonneg hs0 (i + 1)
    linarith
  have hgeom : (1 - s) * p = 1 - s ^ (K + 1) := by
    dsimp only [p]
    have hg := mul_geom_sum s (K + 1)
    have : (1 - s) * ∑ i ∈ Finset.range (K + 1), s ^ i =
        -((s - 1) * ∑ i ∈ Finset.range (K + 1), s ^ i) := by ring
    rw [this, hg]
    ring
  have hdiff : p⁻¹ - (1 - s) = s ^ (K + 1) * p⁻¹ := by
    have h1 := congrArg (· * p⁻¹) hgeom
    rw [mul_assoc, mul_inv_cancel₀ hp_pos.ne', mul_one] at h1
    linarith [show (1 - s ^ (K + 1)) * p⁻¹ = p⁻¹ - s ^ (K + 1) * p⁻¹ by ring]
  have hs_pow_nonneg : 0 ≤ s ^ (K + 1) := pow_nonneg hs0 (K + 1)
  have hs_pow_le : s ^ (K + 1) ≤ ρ ^ (K + 1) := pow_le_pow_left₀ hs0 hsρ (K + 1)
  refine ⟨hp_pos, ?_, ?_⟩
  · rw [hdiff]
    exact mul_nonneg hs_pow_nonneg (inv_nonneg.mpr hp_pos.le)
  · rw [hdiff]
    exact mul_le_mul_of_nonneg_right hs_pow_le (inv_nonneg.mpr hp_pos.le)

private lemma inv_sum_pow_normSplitS_sub_le {n d : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    let P := ∑ i ∈ Finset.range (K + 1), normSplitS G l μ ε f x ^ i
    let ρ := splittingContractionBound n μ m_f ε
    (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ P⁻¹ - (1 - normSplitS G l μ ε f x) ∧
      P⁻¹ - (1 - normSplitS G l μ ε f x) ≤ ρ ^ (K + 1) • P⁻¹ := by
  dsimp only
  set S := normSplitS G l μ ε f x
  set P := ∑ i ∈ Finset.range (K + 1), S ^ i
  set ρ := splittingContractionBound n μ m_f ε
  have hS_psd := posSemidef_normSplitS G l hμ hε hf x
  have hS_herm := hS_psd.isHermitian
  have hspec := spectrum_real_normSplitS_subset G l hμ hε hf x
  let b := hS_herm.eigenvectorBasis
  let lam := hS_herm.eigenvalues
  have hlam_Icc : ∀ k : Fin n × Fin d, lam k ∈ Set.Icc 0 ρ := fun k ↦
    hspec (hS_herm.eigenvalues_mem_spectrum_real k)
  let poly : ℝ → ℝ := fun s ↦ ∑ i ∈ Finset.range (K + 1), s ^ i
  have hP_pos : ∀ k : Fin n × Fin d, 0 < poly (lam k) := fun k ↦
    (real_one_sub_inv_geom_bound (hlam_Icc k).1 (hlam_Icc k).2 K).1
  have hP_eig : ∀ k : Fin n × Fin d,
      P *ᵥ (b k).ofLp = poly (lam k) • (b k).ofLp := fun k ↦ by
    have hpow : ∀ i : ℕ, (S ^ i) *ᵥ (b k).ofLp = (lam k ^ i) • (b k).ofLp := fun i ↦ by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hS_herm.mulVec_eigenvectorBasis k,
          Matrix.mulVec_smul, ih, smul_smul, mul_comm, pow_succ]
    simp only [P, Matrix.sum_mulVec]
    rw [Finset.sum_congr rfl fun i _ ↦ hpow i, ← Finset.sum_smul]
  have hP_pd : P.PosDef := by
    have h1 : (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ P := by
      have hP_eq : P = 1 + ∑ i ∈ Finset.range K, S ^ (i + 1) := by
        dsimp only [P]
        rw [Finset.sum_range_succ', pow_zero, add_comm]
      rw [hP_eq, Matrix.le_iff, add_sub_cancel_left]
      exact Matrix.posSemidef_sum (Finset.range K) fun i _ ↦ hS_psd.pow (i + 1)
    rw [show P = 1 + (P - 1) by abel]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp h1)
  have hP_det := (Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit
  have hP_inv_eig : ∀ k : Fin n × Fin d,
      P⁻¹ *ᵥ (b k).ofLp = (poly (lam k))⁻¹ • (b k).ofLp := fun k ↦ by
    have hmul := congrArg (P⁻¹ *ᵥ ·) (hP_eig k)
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP_det, Matrix.one_mulVec,
      Matrix.mulVec_smul] at hmul
    have hinv := congrArg ((poly (lam k))⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ (hP_pos k).ne', one_smul] at hinv
    exact hinv.symm
  have hdiff_herm : (P⁻¹ - (1 - S)).IsHermitian :=
    hP_pd.inv.isHermitian.sub (Matrix.isHermitian_one.sub hS_herm)
  have hup_herm : (ρ ^ (K + 1) • P⁻¹ - (P⁻¹ - (1 - S))).IsHermitian :=
    (hP_pd.inv.isHermitian.smul (isSelfAdjoint_iff.mpr (by simp))).sub hdiff_herm
  have hbasis : ∀ v : EuclideanSpace ℝ (Fin n × Fin d),
      v = ∑ k : Fin n × Fin d, ⟪b k, v⟫_ℝ • b k := fun v ↦ (b.sum_repr' v).symm
  have hdot_expand : ∀ (M : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ)
      (mu : Fin n × Fin d → ℝ)
      (hMeig : ∀ k : Fin n × Fin d, M *ᵥ (b k).ofLp = mu k • (b k).ofLp)
      (v : Fin n × Fin d → ℝ),
      v ⬝ᵥ (M *ᵥ v) = ∑ k : Fin n × Fin d, mu k * ⟪b k, WithLp.toLp 2 v⟫_ℝ ^ 2 := by
    intro M mu hMeig v
    let w := WithLp.toLp 2 v
    have hw_rep : w = ∑ k : Fin n × Fin d, ⟪b k, w⟫_ℝ • b k := hbasis w
    have hMw : Matrix.toEuclideanLin M w =
        ∑ k : Fin n × Fin d, (mu k * ⟪b k, w⟫_ℝ) • b k := by
      conv_lhs => rw [hw_rep]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]
      have hlin : Matrix.toEuclideanLin M (b k) = mu k • b k := by
        ext j
        exact congrFun (hMeig k) j
      rw [hlin, smul_smul, mul_comm]
    calc
      v ⬝ᵥ (M *ᵥ v) = ⟪Matrix.toEuclideanLin M w, w⟫_ℝ := by
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
              Matrix.toLpLin_apply, w]
      _ = ⟪∑ k : Fin n × Fin d, (mu k * ⟪b k, w⟫_ℝ) • b k, w⟫_ℝ := by rw [hMw]
      _ = ∑ k : Fin n × Fin d, mu k * ⟪b k, w⟫_ℝ ^ 2 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [inner_smul_left]
            simp [sq, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, sub_zero]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hdiff_herm fun v ↦ ?_
    rw [star_trivial]
    have heig : ∀ k : Fin n × Fin d,
        (P⁻¹ - (1 - S)) *ᵥ (b k).ofLp =
          ((poly (lam k))⁻¹ - (1 - lam k)) • (b k).ofLp := fun k ↦ by
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hP_inv_eig k,
        hS_herm.mulVec_eigenvectorBasis k]
      change (poly (lam k))⁻¹ • (b k).ofLp - ((b k).ofLp - lam k • (b k).ofLp) =
        ((poly (lam k))⁻¹ - (1 - lam k)) • (b k).ofLp
      module
    rw [hdot_expand _ _ heig v]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact (real_one_sub_inv_geom_bound (hlam_Icc k).1 (hlam_Icc k).2 K).2.1
  · rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hup_herm fun v ↦ ?_
    rw [star_trivial]
    have heig : ∀ k : Fin n × Fin d,
        (ρ ^ (K + 1) • P⁻¹ - (P⁻¹ - (1 - S))) *ᵥ (b k).ofLp =
          (ρ ^ (K + 1) * (poly (lam k))⁻¹ - ((poly (lam k))⁻¹ - (1 - lam k))) •
            (b k).ofLp := fun k ↦ by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, hP_inv_eig k, hS_herm.mulVec_eigenvectorBasis k]
      change ρ ^ (K + 1) • ((poly (lam k))⁻¹ • (b k).ofLp) -
          ((poly (lam k))⁻¹ • (b k).ofLp - ((b k).ofLp - lam k • (b k).ofLp)) =
        (ρ ^ (K + 1) * (poly (lam k))⁻¹ - ((poly (lam k))⁻¹ - (1 - lam k))) •
          (b k).ofLp
      module
    rw [hdot_expand _ _ heig v]
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (sq_nonneg _)
    exact sub_nonneg.mpr
      (real_one_sub_inv_geom_bound (hlam_Icc k).1 (hlam_Icc k).2 K).2.2

/-- Two-sided Loewner error bound for $\widehat{H}_t(K) - H_t$: under
`h : G.IsGraphOrientation src tgt`, bounded Hessians, $0 < \mu$, and $0 \le \varepsilon$,
$0 \preceq \widehat{H}_t(K) - H_t \preceq \rho^{K+1} \widehat{H}_t(K)$. -/
theorem approxHessian_sub_hessianH_bounds {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    (0 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤
        approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x ∧
      approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x ≤
        splittingContractionBound n μ m_f ε ^ (K + 1) • approxHessian G l μ ε f x K := by
  set Ds := CFC.sqrt (diagSplitD G l μ ε f x)
  set Dhs := invSqrtD G l μ ε f x
  set S := normSplitS G l μ ε f x
  set P := ∑ i ∈ Finset.range (K + 1), S ^ i
  have hD := posDef_diagSplitD G l hμ hε hf x
  have hDs_pd : Ds.PosDef := posDef_cfcSqrt_of_posDef hD
  have hDs_sym := hDs_pd.isHermitian.eq
  have hDs_sq : Ds * Ds = diagSplitD G l μ ε f x :=
    CFC.sqrt_mul_sqrt_self _ hD.posSemidef.nonneg
  have hD_det := (Matrix.isUnit_iff_isUnit_det _).mp hD.isUnit
  have hDs_det := (Matrix.isUnit_iff_isUnit_det _).mp hDs_pd.isUnit
  have hDs_rhs : Ds * Dhs = 1 := cfcSqrt_diagSplitD_mul_invSqrtD G l hμ hε hf x
  have hDhs_lhs : Dhs * Ds = 1 := invSqrtD_mul_cfcSqrt_diagSplitD G l hμ hε hf x
  have hP_pd : P.PosDef := by
    have h1 : (1 : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ) ≤ P := by
      have hP_eq : P = 1 + ∑ i ∈ Finset.range K, S ^ (i + 1) := by
        dsimp only [P]
        rw [Finset.sum_range_succ', pow_zero, add_comm]
      rw [hP_eq, Matrix.le_iff, add_sub_cancel_left]
      exact Matrix.posSemidef_sum (Finset.range K) fun i _ ↦
        (posSemidef_normSplitS G l hμ hε hf x).pow (i + 1)
    rw [show P = 1 + (P - 1) by abel]
    exact Matrix.PosDef.one.add_posSemidef (Matrix.le_iff.mp h1)
  have hP_det := (Matrix.isUnit_iff_isUnit_det _).mp hP_pd.isUnit
  have hhat_eq : approxHessian G l μ ε f x K = Ds * P⁻¹ * Ds := by
    rw [approxHessian_def, approxInvHessian_def]
    have hmul : (Dhs * P * Dhs) * (Ds * P⁻¹ * Ds) = 1 := by
      calc
        (Dhs * P * Dhs) * (Ds * P⁻¹ * Ds)
            = Dhs * P * (Dhs * Ds) * P⁻¹ * Ds := by simp only [mul_assoc]
        _ = Dhs * (P * P⁻¹) * Ds := by rw [hDhs_lhs, mul_one]; simp only [mul_assoc]
        _ = Dhs * Ds := by rw [Matrix.mul_nonsing_inv P hP_det, mul_one]
        _ = 1 := hDhs_lhs
    exact Matrix.inv_eq_right_inv hmul
  have hH_eq : hessianH src tgt l μ ε f x = Ds * (1 - S) * Ds := by
    calc
      hessianH src tgt l μ ε f x
          = diagSplitD G l μ ε f x - offDiagSplitN G d μ :=
            hessianH_eq_diagSplitD_sub_offDiagSplitN h l μ ε f x
      _ = Ds * Ds - (Ds * Dhs) * offDiagSplitN G d μ * (Dhs * Ds) := by
            rw [hDs_sq, hDs_rhs, hDhs_lhs, one_mul, mul_one]
      _ = Ds * (1 - S) * Ds := by
            dsimp only [S]
            rw [normSplitS_def, mul_sub, sub_mul, mul_one]
            simp only [Dhs, mul_assoc]
  have hdiff_eq : approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x =
      Ds * (P⁻¹ - (1 - S)) * Ds := by
    rw [hhat_eq, hH_eq]
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨hlo, hup⟩ := inv_sum_pow_normSplitS_sub_le G l hμ hε hf x K
  refine ⟨?_, ?_⟩
  · rw [Matrix.le_iff, sub_zero, hdiff_eq]
    have hconj := (Matrix.le_iff.mp hlo).mul_mul_conjTranspose_same Ds
    rw [sub_zero, hDs_sym] at hconj
    exact hconj
  · rw [Matrix.le_iff, hdiff_eq, hhat_eq]
    have hconj := (Matrix.le_iff.mp hup).mul_mul_conjTranspose_same Ds
    rw [hDs_sym, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul] at hconj
    exact hconj

/-- Operator-norm error bound (`\label{matrix1}`–`\label{63}`):
$\|\widehat{H}_t(K) - H_t\| \le
\left(\frac{2(n - 1)}{\mu(m_f + \varepsilon) + 2(n - 1)}\right)^{K+1}
\|\widehat{H}_t(K)\|$. -/
theorem l2_opNorm_approxHessian_sub_hessianH_le_mul {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    open scoped Matrix.Norms.L2Operator in
      ‖approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x‖ ≤
        splittingContractionBound n μ m_f ε ^ (K + 1) *
          ‖approxHessian G l μ ε f x K‖ := by
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨h0, hle⟩ := approxHessian_sub_hessianH_bounds h l hμ hε hf x K
  have h0_psd : (approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x).PosSemidef := by
    simpa only [Matrix.le_iff, sub_zero] using h0
  have hnorm := l2_opNorm_le_of_le_of_posSemidef h0_psd hle
  have hρ : 0 ≤ splittingContractionBound n μ m_f ε ^ (K + 1) :=
    pow_nonneg (splittingContractionBound_nonneg (Nat.succ_le_of_lt l.pos) hμ hf.1 hε) (K + 1)
  rwa [norm_smul, Real.norm_of_nonneg hρ] at hnorm

/-- Euclidean vector-norm error bound: for every
$w \in \mathbb{R}^{nd}$,
$\|(\widehat{H}_t(K) - H_t) w\| \le \left(M_f + \varepsilon + \frac{1 + 2(n - 1)}{\mu}\right)
\left(\frac{2(n - 1)}{\mu(m_f + \varepsilon) + 2(n - 1)}\right)^{K+1} \|w\|$. -/
theorem norm_toEuclideanLin_approxHessian_sub_hessianH_le {n m d : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {src tgt : Fin m → Fin n} (h : G.IsGraphOrientation src tgt)
    (l : Fin n) {μ ε m_f M_f : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsTwiceDiffBoundedHessian m_f M_f f)
    (x w : EuclideanSpace ℝ (Fin n × Fin d)) (K : ℕ) :
    ‖Matrix.toEuclideanLin (approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x) w‖ ≤
      (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
        splittingContractionBound n μ m_f ε ^ (K + 1) * ‖w‖ := by
  open scoped Matrix.Norms.L2Operator in
  set E := approxHessian G l μ ε f x K - hessianH src tgt l μ ε f x
  have hvec : ‖Matrix.toEuclideanLin E w‖ ≤ ‖E‖ * ‖w‖ :=
    Matrix.l2_opNorm_mulVec E w
  have h1 : ‖E‖ ≤ splittingContractionBound n μ m_f ε ^ (K + 1) *
      ‖approxHessian G l μ ε f x K‖ :=
    l2_opNorm_approxHessian_sub_hessianH_le_mul h l hμ hε hf x K
  have h2 : ‖approxHessian G l μ ε f x K‖ ≤ M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ :=
    l2_opNorm_approxHessian_le G l hμ hε hf x K
  have hρ : 0 ≤ splittingContractionBound n μ m_f ε ^ (K + 1) :=
    pow_nonneg (splittingContractionBound_nonneg (Nat.succ_le_of_lt l.pos) hμ hf.1 hε) (K + 1)
  have hE_le : ‖E‖ ≤
      (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
        splittingContractionBound n μ m_f ε ^ (K + 1) := by
    calc
      ‖E‖ ≤ splittingContractionBound n μ m_f ε ^ (K + 1) *
              ‖approxHessian G l μ ε f x K‖ := h1
      _ ≤ splittingContractionBound n μ m_f ε ^ (K + 1) *
            (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) :=
          mul_le_mul_of_nonneg_left h2 hρ
      _ = (M_f + ε + (1 + 2 * ((n : ℝ) - 1)) / μ) *
            splittingContractionBound n μ m_f ε ^ (K + 1) := by ring
  exact hvec.trans (mul_le_mul_of_nonneg_right hE_le (norm_nonneg w))

end TruncatedApproximation

end Papers.arxiv_2109_14243
