module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.NumericalAnalysis.OptimalRecovery.InformationRadius
public import Papers.arxiv_2101_03658.DaiSampling
public import Papers.arxiv_2101_03658.MZExistence
public import Papers.arxiv_2101_03658.SobolevLowerBound
public import Papers.arxiv_2101_03658.SphereSobolevPaper
public import Papers.arxiv_2101_03658.WLSFrameQuad

import Mathlib.Analysis.PSeries

/-!
# Optimal Weighted Least Squares Sobolev Approximation and Quadrature on $\mathbb{S}^d$

Formalizes the matrix stability estimate `(3.1)`, main Sobolev approximation and quadrature theorem
(Theorem 1.2, `(1.4)` and `(1.5)`), and optimal-recovery / quadrature asymptotics (Remark 1.3,
`(1.6)`) of Wanting Lu and Heping Wang, `arXiv:2101.03658`.

## Main declarations

* `Papers.arxiv_2101_03658.samplingMatrix`,
  `Papers.arxiv_2101_03658.samplingMatrix_transpose_mul_self_eq_massMatrix`,
  `Papers.arxiv_2101_03658.IsMZLayer.massMatrix_eigenvalues₀_bounds`,
  `Papers.arxiv_2101_03658.IsMZLayer.samplingMatrix_norm_le`,
  `Papers.arxiv_2101_03658.IsMZLayer.massMatrix_inv_norm_le`,
  `Papers.arxiv_2101_03658.IsMZLayer.sphereL2NormSq_proj_sub_wlsPoly_le`.
* `Papers.arxiv_2101_03658.theorem_1_2`, `Papers.arxiv_2101_03658.theorem_1_2_nonempty`.
* `Papers.arxiv_2101_03658.sobolevUnitBall`, `Papers.arxiv_2101_03658.samplingNumber`,
  `Papers.arxiv_2101_03658.optQuadError`, `Papers.arxiv_2101_03658.worstCaseWlsError`,
  `Papers.arxiv_2101_03658.worstCaseLsQuadError`,
  `Papers.arxiv_2101_03658.samplingNumber_bounds`,
  `Papers.arxiv_2101_03658.optQuadError_bounds`,
  `Papers.arxiv_2101_03658.wls_asymptotically_optimal`,
  `Papers.arxiv_2101_03658.wls_asymptotically_optimal_nonempty`.

## Source correspondence

* `main.tex:820-865, 896` (`(3.1)`, Remark 3.2): Section 1.
* `main.tex:380-391, 866-894` (Theorem 1.2, `(1.4)`–`(1.5)`):
  `theorem_1_2`, `theorem_1_2_nonempty`.
* `main.tex:403-440` (Remark 1.3, `(1.6)`):
  `sobolevUnitBall`, `samplingNumber`, `optQuadError`, `worstCaseWlsError`,
  `worstCaseLsQuadError`, `samplingNumber_bounds`, `optQuadError_bounds`,
  `wls_asymptotically_optimal`, `wls_asymptotically_optimal_nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set
open scoped ENNReal Matrix RealInnerProductSpace Topology

private def baseSpherePt (d : ℕ) : Sphere d := ⟨EuclideanSpace.single 0 1, by simp⟩

/-! ### 1. Matrix Stability Bound `(3.1)` (`main.tex:820-865`, Remark 3.2) -/

/-- Weighted sampling matrix `U_n` with entries `(U_n)_{k,j} = √(τ_k) * φ_j(x_k)`. -/
def samplingMatrix (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    Matrix (Fin l) (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) ℝ :=
  Matrix.of fun k j ↦ Real.sqrt (τ k) * sphereONBCont d n j (x k)

theorem samplingMatrix_def (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    samplingMatrix d n l x τ =
      Matrix.of fun k j ↦ Real.sqrt (τ k) * sphereONBCont d n j (x k) := (rfl)

@[simp]
theorem samplingMatrix_apply (d n l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ)
    (k : Fin l) (j : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :
    samplingMatrix d n l x τ k j = Real.sqrt (τ k) * sphereONBCont d n j (x k) := (rfl)

/-- Gram identity `U_nᵀ * U_n = R_n = massMatrix τ x (sphereONBFun d n)`. -/
theorem samplingMatrix_transpose_mul_self_eq_massMatrix {d n l : ℕ}
    (x : Fin l → Sphere d) {τ : Fin l → ℝ} (hτ : ∀ k : Fin l, 0 ≤ τ k) :
    (samplingMatrix d n l x τ)ᵀ * samplingMatrix d n l x τ =
      Quadrature.massMatrix τ x (sphereONBFun d n) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, samplingMatrix_apply,
    Quadrature.massMatrix_apply, Quadrature.quadInner_apply, sphereONBFun_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc Real.sqrt (τ k) * sphereONBCont d n i (x k) *
        (Real.sqrt (τ k) * sphereONBCont d n j (x k))
      = (Real.sqrt (τ k) * Real.sqrt (τ k)) *
          sphereONBCont d n j (x k) * sphereONBCont d n i (x k) := by ring
    _ = τ k * sphereONBCont d n j (x k) * sphereONBCont d n i (x k) := by
        rw [Real.mul_self_sqrt (hτ k)]

private lemma nonempty_fin_spherePolyLp (d n : ℕ) :
    Nonempty (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :=
  ⟨⟨0, (spherePolyEquivLp d n).finrank_eq ▸ finrank_spherePolySubmodule_pos d n⟩⟩

/-- Spectral containment `Spec(R_n) ⊆ [A, B]` under `IsMZLayer`. -/
theorem IsMZLayer.massMatrix_eigenvalues₀_bounds {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B)
    (i : Fin (Fintype.card (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))))) :
    A ≤ (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀ i ∧
      (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀ i ≤ B := by
  have hne := nonempty_fin_spherePolyLp d n
  obtain ⟨hA, hB⟩ :=
    (Quadrature.hasWeakMZBounds_span_iff (isL2Orthonormal_sphereONBFun d n)).mp
      h.hasWeakMZBounds_span
  have hmin :
      Quadrature.mzLowerConst τ x (sphereONBFun d n) ≤
        (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀ i := by
    rw [Quadrature.mzLowerConst_def]
    exact (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀_antitone
      (by rw [Fin.le_def]; dsimp; have := i.isLt; omega)
  have hmax :
      (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀ i ≤
        Quadrature.mzUpperConst τ x (sphereONBFun d n) := by
    rw [Quadrature.mzUpperConst_def]
    exact (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n)).eigenvalues₀_antitone
      (Fin.zero_le i)
  exact ⟨hA.trans hmin, hmax.trans hB⟩

private lemma matrix_transpose_toEuclideanLin_norm_le {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (U : Matrix κ ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hU : ∀ c : EuclideanSpace ℝ ι, ‖U.toEuclideanLin c‖ ≤ C * ‖c‖)
    (v : EuclideanSpace ℝ κ) : ‖Uᵀ.toEuclideanLin v‖ ≤ C * ‖v‖ := by
  set w : EuclideanSpace ℝ ι := Uᵀ.toEuclideanLin v
  have hadj : ⟪w, w⟫ = ⟪U.toEuclideanLin w, v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, Matrix.toEuclideanLin, Matrix.toLpLin_apply, w]
    change (Uᵀ *ᵥ v.ofLp) ⬝ᵥ (Uᵀ *ᵥ v.ofLp) = v.ofLp ⬝ᵥ (U *ᵥ (Uᵀ *ᵥ v.ofLp))
    rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hnorm_sq : ‖w‖ ^ 2 ≤ (C * ‖w‖) * ‖v‖ := by
    rw [← real_inner_self_eq_norm_sq, hadj]
    exact (real_inner_le_norm (U.toEuclideanLin w) v).trans
      (mul_le_mul_of_nonneg_right (hU w) (norm_nonneg v))
  rcases eq_or_lt_of_le (norm_nonneg w) with hw0 | hw_pos
  · rw [← hw0]; exact mul_nonneg hC (norm_nonneg v)
  · have hmul : ‖w‖ * ‖w‖ ≤ (C * ‖v‖) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq ‖w‖).symm
        _ ≤ (C * ‖w‖) * ‖v‖ := hnorm_sq
        _ = (C * ‖v‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hmul hw_pos

private lemma matrix_inv_toEuclideanLin_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {R : Matrix ι ι ℝ} (hR : R.PosDef) {A : ℝ} (hA : 0 < A)
    (heig : A ≤ hR.posSemidef.isHermitian.eigenvalues₀
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩)
    (c : EuclideanSpace ℝ ι) : ‖R⁻¹.toEuclideanLin c‖ ≤ A⁻¹ * ‖c‖ := by
  have hunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR.det_pos.ne'
  set u := R⁻¹.toEuclideanLin c
  have hRu : R.toEuclideanLin u = c := by
    ext j
    change (R *ᵥ (R⁻¹ *ᵥ c.ofLp)) j = c.ofLp j
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv R hunit, Matrix.one_mulVec]
  have hlow := Matrix.PosSemidef.eigenvalues₀_last_mul_norm_le_norm_toEuclideanLin hR.posSemidef u
  have hAu : A * ‖u‖ ≤ ‖c‖ := by
    calc A * ‖u‖ ≤ hR.posSemidef.isHermitian.eigenvalues₀
          ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ * ‖u‖ :=
          mul_le_mul_of_nonneg_right heig (norm_nonneg u)
      _ ≤ ‖R.toEuclideanLin u‖ := hlow
      _ = ‖c‖ := by rw [hRu]
  calc ‖u‖ = A⁻¹ * (A * ‖u‖) := by field_simp [hA.ne']
    _ ≤ A⁻¹ * ‖c‖ := mul_le_mul_of_nonneg_left hAu (inv_nonneg.mpr hA.le)

private lemma eigenvalues₀_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {M R : Matrix ι ι ℝ}
    (hEq : M = R) (hM : M.IsHermitian) (hR : R.IsHermitian) (i : Fin (Fintype.card ι)) :
    hM.eigenvalues₀ i = hR.eigenvalues₀ i := by
  subst hEq; rfl

private lemma matrix_gram_norm_bounds {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] [Nonempty ι] (U : Matrix κ ι ℝ) {R : Matrix ι ι ℝ}
    (hGram : Uᵀ * U = R) (hR : R.IsHermitian) {B : ℝ}
    (heig : hR.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ B) :
    (∀ c : EuclideanSpace ℝ ι, ‖U.toEuclideanLin c‖ ≤ Real.sqrt B * ‖c‖) ∧
    (∀ v : EuclideanSpace ℝ κ, ‖Uᵀ.toEuclideanLin v‖ ≤ Real.sqrt B * ‖v‖) := by
  have hUtU : (Uᵀ * U).PosSemidef := Matrix.posSemidef_transpose_mul_self U
  have h_top : hUtU.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤ B := by
    rw [eigenvalues₀_congr hGram hUtU.isHermitian hR]; exact heig
  have hU_bd : ∀ c : EuclideanSpace ℝ ι, ‖U.toEuclideanLin c‖ ≤ Real.sqrt B * ‖c‖ := fun c ↦ by
    have hray := Matrix.norm_toEuclideanLin_le_sqrt_eigenvalues₀_zero_mul_norm hUtU c
    exact hray.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h_top) (norm_nonneg c))
  exact ⟨hU_bd, matrix_transpose_toEuclideanLin_norm_le U (Real.sqrt_nonneg B) hU_bd⟩

/-- Operator-norm bounds `‖U_n c‖ ≤ √B ‖c‖` and `‖U_nᵀ v‖ ≤ √B ‖v‖` (`main.tex:844-847`). -/
theorem IsMZLayer.samplingMatrix_norm_le {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) :
    (∀ c : EuclideanSpace ℝ (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))),
      ‖(samplingMatrix d n l x τ).toEuclideanLin c‖ ≤ Real.sqrt B * ‖c‖) ∧
    (∀ v : EuclideanSpace ℝ (Fin l),
      ‖(samplingMatrix d n l x τ)ᵀ.toEuclideanLin v‖ ≤ Real.sqrt B * ‖v‖) := by
  have hne := nonempty_fin_spherePolyLp d n
  exact matrix_gram_norm_bounds (samplingMatrix d n l x τ)
    (samplingMatrix_transpose_mul_self_eq_massMatrix x h.weights_nonneg)
    (Quadrature.massMatrix_isHermitian τ x (sphereONBFun d n))
    (h.massMatrix_eigenvalues₀_bounds ⟨0, Fintype.card_pos⟩).2

/-- Inverse Gram operator bound `‖R_n⁻¹ c‖ ≤ A⁻¹ ‖c‖` (`main.tex:847-849`). -/
theorem IsMZLayer.massMatrix_inv_norm_le {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B)
    (c : EuclideanSpace ℝ (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n)))) :
    ‖(Quadrature.massMatrix τ x (sphereONBFun d n))⁻¹.toEuclideanLin c‖ ≤ A⁻¹ * ‖c‖ := by
  have hne := nonempty_fin_spherePolyLp d n
  exact matrix_inv_toEuclideanLin_norm_le h.massMatrix_posDef h.lower_pos
    (h.massMatrix_eigenvalues₀_bounds _).1 c

private lemma sphereL2NormSq_neg (d : ℕ) (f : Sphere d → ℝ) :
    sphereL2NormSq d (-f) = sphereL2NormSq d f := by
  simp only [sphereL2NormSq_def, Pi.neg_apply, neg_sq]

private lemma sphereL2NormSq_coe_sum_sphereONBCont {d n : ℕ}
    (c : Fin (Module.finrank ℝ (spherePolyLpSubmodule d n)) → ℝ) :
    sphereL2NormSq d ((∑ j, c j • sphereONBCont d n j : C(Sphere d, ℝ)) : Sphere d → ℝ) =
      ∑ j, c j ^ 2 := by
  rw [sphereL2NormSq_cont_eq_norm_sq_toLp]
  let b := stdOrthonormalBasis ℝ (spherePolyLpSubmodule d n)
  let xSub : spherePolyLpSubmodule d n := ∑ j, c j • b j
  have htoLp : ContinuousMap.toLp 2 (sphereMeasure d) ℝ (∑ j, c j • sphereONBCont d n j) =
      (xSub : Lp ℝ 2 (sphereMeasure d)) := by
    rw [map_sum]
    simp only [map_smul, sphereONBCont_def, ← coe_spherePolyEquivLp_apply,
      LinearEquiv.apply_symm_apply, xSub, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rfl
  rw [htoLp, Submodule.norm_coe, ← real_inner_self_eq_norm_sq]
  simp only [xSub, sum_inner, inner_sum, inner_smul_left, inner_smul_right, starRingEnd_apply,
    star_trivial, orthonormal_iff_ite.mp b.orthonormal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_ite, sq]

/-- Equation `(3.1)` (`main.tex:849-856`, Remark 3.2 `main.tex:896`):
`‖S_n f - L_n f‖₂² ≤ A⁻¹² * B * ‖f - S_n f‖_{(n)}²`. -/
theorem IsMZLayer.sphereL2NormSq_proj_sub_wlsPoly_le {d n l : ℕ} {x : Fin l → Sphere d}
    {τ : Fin l → ℝ} {A B : ℝ} (h : IsMZLayer d n l x τ A B) (f : C(Sphere d, ℝ)) :
    sphereL2NormSq d (sphereProjCont d n f - wlsPoly d n l x τ f) ≤
      A⁻¹ ^ 2 * B * discreteNormSq x τ (f - sphereProjCont d n f) := by
  let g : C(Sphere d, ℝ) := f - sphereProjCont d n f
  have hsub_eq : sphereProjCont d n f - wlsPoly d n l x τ f = -wlsPoly d n l x τ g := by
    have h1 := map_sub (wlsOp d n l x τ h) f (sphereProjCont d n f)
    simp only [wlsOp_apply] at h1
    rw [wlsPoly_eq_self_of_mem h (sphereProjCont_mem d n f)] at h1
    change sphereProjCont d n f - wlsPoly d n l x τ f =
      -wlsPoly d n l x τ (f - sphereProjCont d n f)
    rw [h1]; abel
  rw [← ContinuousMap.coe_sub, ← ContinuousMap.coe_sub, hsub_eq, ContinuousMap.coe_neg,
    sphereL2NormSq_neg]
  let v : EuclideanSpace ℝ (Fin l) := WithLp.toLp 2 fun k ↦ Real.sqrt (τ k) * g (x k)
  let U := samplingMatrix d n l x τ
  let R := Quadrature.massMatrix τ x (sphereONBFun d n)
  let c : EuclideanSpace ℝ (Fin (Module.finrank ℝ (spherePolyLpSubmodule d n))) :=
    R⁻¹.toEuclideanLin (Uᵀ.toEuclideanLin v)
  have hv_sq : ‖v‖ ^ 2 = discreteNormSq x τ (g : Sphere d → ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, discreteNormSq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |Real.sqrt (τ k) * g (x k)| ^ 2 = τ k * g (x k) * g (x k)
    rw [sq_abs, mul_pow, Real.sq_sqrt (h.weights_nonneg k)]; ring
  have hc_eq : wlsPoly d n l x τ g = ∑ j, c.ofLp j • sphereONBCont d n j := by
    rw [wlsPoly_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    change _ = (R⁻¹ *ᵥ (Uᵀ *ᵥ v.ofLp)) j
    congr 1
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, U, samplingMatrix_apply,
      discreteInner_apply, sphereONBFun_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [v]
    calc τ k * g (x k) * sphereONBCont d n i (x k)
        = (Real.sqrt (τ k) * Real.sqrt (τ k)) * g (x k) * sphereONBCont d n i (x k) := by
          rw [Real.mul_self_sqrt (h.weights_nonneg k)]
      _ = Real.sqrt (τ k) * sphereONBCont d n i (x k) * (Real.sqrt (τ k) * g (x k)) := by ring
  have hc_norm : ‖c‖ ≤ A⁻¹ * (Real.sqrt B * ‖v‖) := by
    calc ‖c‖ ≤ A⁻¹ * ‖Uᵀ.toEuclideanLin v‖ := h.massMatrix_inv_norm_le _
      _ ≤ A⁻¹ * (Real.sqrt B * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((h.samplingMatrix_norm_le).2 v) (inv_nonneg.mpr h.lower_pos.le)
  have hc_sq : ‖c‖ ^ 2 ≤ A⁻¹ ^ 2 * B * ‖v‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg c) hc_norm 2
    rw [mul_pow, mul_pow, Real.sq_sqrt h.upper_pos.le] at hsq
    exact hsq.trans_eq (by ring)
  rw [hc_eq, sphereL2NormSq_coe_sum_sphereONBCont, ← hv_sq]
  simpa [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] using hc_sq

/-! ### 2. Theorem 1.2: Convergence of `L_n f` and `I_n f` in `H^σ(𝕊^d)` (`main.tex:380-391`) -/

private def weightedEvalVec (d l : ℕ) (x : Fin l → Sphere d) (τ : Fin l → ℝ) :
    C(Sphere d, ℝ) →L[ℝ] EuclideanSpace ℝ (Fin l) :=
  let lm : C(Sphere d, ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) :=
    { toFun := fun g ↦ WithLp.toLp 2 fun k ↦ Real.sqrt (τ k) * g (x k)
      map_add' := fun g₁ g₂ ↦ by ext k; simp [mul_add]
      map_smul' := fun c g ↦ by ext k; simp; ring }
  lm.mkContinuous (Real.sqrt (∑ k : Fin l, (Real.sqrt (τ k)) ^ 2)) fun g ↦ by
    have hsq : ‖lm g‖ ^ 2 ≤ (∑ k : Fin l, (Real.sqrt (τ k)) ^ 2) * ‖g‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ k : Fin l, ‖(lm g).ofLp k‖ ^ 2
          = ∑ k : Fin l, (Real.sqrt (τ k)) ^ 2 * (g (x k)) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            change |Real.sqrt (τ k) * g (x k)| ^ 2 = _
            rw [sq_abs, mul_pow]
        _ ≤ ∑ k : Fin l, (Real.sqrt (τ k)) ^ 2 * ‖g‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [← sq_abs (g (x k))]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (x k)) 2
        _ = (∑ k : Fin l, (Real.sqrt (τ k)) ^ 2) * ‖g‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    have hsq2 : ‖lm g‖ ^ 2 ≤
        (Real.sqrt (∑ k : Fin l, (Real.sqrt (τ k)) ^ 2) * ‖g‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact hsq
    exact (Real.le_sqrt_of_sq_le hsq2).trans_eq
      (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg g)))

private lemma norm_weightedEvalVec_eq {d l : ℕ} (x : Fin l → Sphere d) {τ : Fin l → ℝ}
    (hτ : ∀ k : Fin l, 0 ≤ τ k) (g : C(Sphere d, ℝ)) :
    ‖weightedEvalVec d l x τ g‖ = discreteNorm x τ (g : Sphere d → ℝ) := by
  rw [discreteNorm_def]
  have hsq : ‖weightedEvalVec d l x τ g‖ ^ 2 = discreteNormSq x τ (g : Sphere d → ℝ) := by
    rw [weightedEvalVec, LinearMap.mkContinuous_apply]
    rw [EuclideanSpace.norm_sq_eq, discreteNormSq_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change |Real.sqrt (τ k) * g (x k)| ^ 2 = τ k * g (x k) * g (x k)
    rw [sq_abs, mul_pow, Real.sq_sqrt (hτ k)]; ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma dyadicPieceCont_zero_eq_sphereProjCont {d n : ℕ} (hd : 2 ≤ d)
    {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ f) :
    dyadicPieceCont d n f 0 = sphereProjCont d n (sobolevToCont d σ f) := by
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
  rw [toLp_dyadicPieceCont_zero, toLp_sphereProjCont_eq_sphereProjLp,
    toLp_sobolevToCont_eq hd hσ hf]

/-- **Theorem 1.2** (`main.tex:380-391`, `(1.4)`–`(1.5)`): for `d ≥ 2`, `σ > d/2`, any MZ family
`F`, any `n ≥ 1`, and any `f ∈ H^σ(𝕊^d)`, both the `L²` approximation error of `L_n f` and the
quadrature error of `I_n f` satisfy `O(√(1 + κ²) * n^{-σ} * ‖f‖_{H^σ})`. -/
theorem theorem_1_2 {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ C > 0, ∀ (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n)
      {f : Lp ℝ 2 (sphereMeasure d)}, HasSobolev d σ f →
        ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
            (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖ ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f ∧
        |(∫ u : Sphere d, f u ∂sphereMeasure d) -
            lsQuadrature d n (F.l n) (F.pts n) (F.weights n)
              (F.isLayer hn) (sobolevToCont d σ f)| ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
  obtain ⟨C_dai, hCdai_pos, h_dai⟩ :=
    dai_sampling_ineq_fin hd (p₀ := 2) (q := 2) zero_lt_two zero_lt_two
  have hd1 : 1 ≤ d := by omega
  have hσ_pos : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  let r : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2 - σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C₀ : ℝ := Real.sqrt C_dai * (1 + (2 : ℝ) ^ σ) * (r / (1 - r))
  have hC₀_pos : 0 < C₀ := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    positivity
  let C : ℝ := max 1 C₀
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₀)
  refine ⟨C, hC_pos, fun F {n} hn {f} hf ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsn : 0 ≤ sobolevNorm d σ f := sobolevNorm_nonneg d σ f
  have hcn : 0 ≤ F.condNumber := F.condNumber_pos.le
  have hrp : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg hn_pos.le (-σ)
  let x := F.pts n
  let τ := F.weights n
  let l := F.l n
  have hL : IsMZLayer d n l x τ F.lower F.upper := F.isLayer hn
  let fC : C(Sphere d, ℝ) := sobolevToCont d σ f
  have hfC_toLp : ContinuousMap.toLp 2 (sphereMeasure d) ℝ fC = f :=
    toLp_sobolevToCont_eq hd hσ hf
  have hsamp_n : ∀ p ∈ spherePolySubmodule d n,
      ∑ k : Fin l, τ k * |p (x k)| ^ (2 : ℝ) ≤
        F.upper * ∫ y : Sphere d, |p y| ^ (2 : ℝ) ∂sphereMeasure d := fun p hp ↦ by
    have h1 : discreteNormSq x τ p ≤ F.upper * sphereL2NormSq d p :=
      ((isMZLayer_iff.mp hL).2.2 p hp).2
    have h_lhs : ∑ k : Fin l, τ k * |p (x k)| ^ (2 : ℝ) = discreteNormSq x τ p := by
      rw [discreteNormSq_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.rpow_two, sq_abs]; ring
    have h_rhs : ∫ y : Sphere d, |p y| ^ (2 : ℝ) ∂sphereMeasure d = sphereL2NormSq d p := by
      rw [sphereL2NormSq_def]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs]
    rw [h_lhs, h_rhs]; exact h1
  let T := weightedEvalVec d l x τ
  have h_dyadic := (hasSum_dyadicPieceCont_sub hd hσ hf hn).map T T.continuous
  rw [dyadicPieceCont_zero_eq_sphereProjCont hd hσ hf] at h_dyadic
  have h_term_bd (k : ℕ) :
      ‖T (dyadicPieceCont d n f (k + 1))‖ ≤
        Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) * r ^ (k + 1) *
          (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
    let g := dyadicPieceCont d n f (k + 1)
    have hg_mem : g ∈ spherePolySubmodule d (2 ^ (k + 1) * n) :=
      dyadicPieceCont_mem d n f (k + 1)
    have h_deg : n ≤ 2 ^ (k + 1) * n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos (k + 1))
    have h_dai_g := h_dai x τ hL.weights_pos n (2 ^ (k + 1) * n) hn h_deg F.upper hsamp_n g hg_mem
    have h_lhs : ∑ j : Fin l, τ j * |g (x j)| ^ (2 : ℝ) =
        discreteNormSq x τ (g : Sphere d → ℝ) := by
      rw [discreteNormSq_eq_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.rpow_two, sq_abs]; ring
    have h_rhs : ∫ y : Sphere d, |g y| ^ (2 : ℝ) ∂sphereMeasure d =
        ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ ^ 2 := by
      rw [← sphereL2NormSq_cont_eq_norm_sq_toLp, sphereL2NormSq_def]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [Real.rpow_two, sq_abs]
    have h_ratio : (((2 ^ (k + 1) * n : ℕ) : ℝ) / (n : ℝ)) ^ d = ((2 : ℝ) ^ (k + 1)) ^ d := by
      push_cast; rw [mul_div_cancel_right₀ _ hn_pos.ne']
    rw [h_lhs, h_rhs, h_ratio] at h_dai_g
    have h_sqrt : discreteNorm x τ (g : Sphere d → ℝ) ≤
        Real.sqrt (C_dai * F.upper) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) *
          ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ := by
      rw [discreteNorm_def]
      have hpow_d : ((2 : ℝ) ^ (k + 1)) ^ d = (((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1)) ^ 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (k + 1)) d,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) (k + 1),
          ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2 * ((k + 1 : ℕ) : ℝ))) 2,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (2 : ℝ) (k + 1),
          ← Real.rpow_mul two_pos.le]
        congr 1; ring
      have hsq : C_dai * F.upper * ((2 : ℝ) ^ (k + 1)) ^ d *
            ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ ^ 2 =
          (Real.sqrt (C_dai * F.upper) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) *
            ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hCdai_pos.le hL.upper_pos.le), hpow_d]
      rw [hsq] at h_dai_g
      exact (Real.sqrt_le_sqrt h_dai_g).trans_eq (Real.sqrt_sq (by positivity))
    have h_dyad := norm_toLp_dyadicPieceCont_le hd1 hσ_pos.le hf hn
      (Nat.succ_pos k : 1 ≤ k + 1)
    have h_rpow : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (-σ) =
        r ^ (k + 1) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) (k + 1),
        ← Real.rpow_natCast (2 : ℝ) (k + 1),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
        ← Real.rpow_natCast r (k + 1)]
      dsimp only [r]
      rw [← Real.rpow_mul two_pos.le]
      congr 1; ring
    rw [norm_weightedEvalVec_eq x hL.weights_nonneg g]
    calc discreteNorm x τ (g : Sphere d → ℝ)
        ≤ Real.sqrt (C_dai * F.upper) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) *
            ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ := h_sqrt
      _ ≤ Real.sqrt (C_dai * F.upper) * ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) *
            ((1 + (2 : ℝ) ^ σ) * ((2 : ℝ) ^ (k + 1)) ^ (-σ) *
              (n : ℝ) ^ (-σ) * sobolevNorm d σ f) :=
          mul_le_mul_of_nonneg_left h_dyad (by positivity)
      _ = Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) *
            (((2 : ℝ) ^ ((d : ℝ) / 2)) ^ (k + 1) * ((2 : ℝ) ^ (k + 1)) ^ (-σ)) *
            (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by ring
      _ = Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) * r ^ (k + 1) *
            (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by rw [h_rpow]
  have h_geom : Summable fun k : ℕ ↦ r ^ (k + 1) := by
    have hs := (summable_geometric_of_lt_one hr_pos.le hr_lt).mul_left r
    simpa [pow_succ'] using hs
  have h_maj_summ : Summable fun k : ℕ ↦
      Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) * r ^ (k + 1) *
        (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
    have h1 := ((h_geom.mul_left (Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ))).mul_right
      ((n : ℝ) ^ (-σ))).mul_right (sobolevNorm d σ f)
    exact h1.congr fun k ↦ by ring
  have h_norm_summ : Summable fun k : ℕ ↦ ‖T (dyadicPieceCont d n f (k + 1))‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) h_term_bd h_maj_summ
  have h_disc_le : discreteNorm x τ (fC - sphereProjCont d n fC : Sphere d → ℝ) ≤
      C₀ * Real.sqrt F.upper * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
    rw [← ContinuousMap.coe_sub, ← norm_weightedEvalVec_eq x hL.weights_nonneg]
    rw [← h_dyadic.tsum_eq]
    have h_tsum_geom : (∑' k : ℕ, r ^ (k + 1)) = r / (1 - r) := by
      have h1 : (fun k : ℕ ↦ r ^ (k + 1)) = fun k : ℕ ↦ r * r ^ k := funext fun k ↦ by ring
      rw [h1, tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt, div_eq_mul_inv]
    calc ‖∑' k : ℕ, T (dyadicPieceCont d n f (k + 1))‖
        ≤ ∑' k : ℕ, ‖T (dyadicPieceCont d n f (k + 1))‖ := norm_tsum_le_tsum_norm h_norm_summ
      _ ≤ ∑' k : ℕ, Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) * r ^ (k + 1) *
            (n : ℝ) ^ (-σ) * sobolevNorm d σ f :=
          h_norm_summ.tsum_le_tsum h_term_bd h_maj_summ
      _ = Real.sqrt (C_dai * F.upper) * (1 + (2 : ℝ) ^ σ) * (∑' k : ℕ, r ^ (k + 1)) *
            (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
          simp_rw [mul_assoc, tsum_mul_left, tsum_mul_right]
      _ = C₀ * Real.sqrt F.upper * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
          rw [h_tsum_geom, Real.sqrt_mul hCdai_pos.le]
          dsimp only [C₀]; ring
  have h_wls_err_sq :
      ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ (wlsPoly d n l x τ fC)‖ ^ 2 ≤
        (C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
    let errLp := f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ (wlsPoly d n l x τ fC)
    have h_orth := norm_sq_eq_norm_sub_sphereProjLp_sq_add d n errLp
    have h_proj : sphereProjLp d n errLp = ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (sphereProjCont d n fC - wlsPoly d n l x τ fC) := by
      dsimp only [errLp]
      rw [map_sub, map_sub, sphereProjLp_eq_self_of_mem (wlsPoly_mem d n l x τ fC),
        ← hfC_toLp, toLp_sphereProjCont_eq_sphereProjLp, hfC_toLp]
    have h_rem : errLp - sphereProjLp d n errLp = f - sphereProjLp d n f := by
      dsimp only [errLp]
      rw [map_sub, sphereProjLp_eq_self_of_mem (wlsPoly_mem d n l x τ fC)]
      abel
    have h_term1 : ‖f - sphereProjLp d n f‖ ^ 2 ≤ ((n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
      have hb := norm_sub_sphereProjLp_le_sobolevNorm hd1 hσ_pos.le hf hn
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    have h_term2 : ‖sphereProjLp d n errLp‖ ^ 2 ≤
        (C₀ * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
      rw [h_proj, ← sphereL2NormSq_cont_eq_norm_sq_toLp]
      have h31 := hL.sphereL2NormSq_proj_sub_wlsPoly_le fC
      have h_disc_sq : discreteNormSq x τ (fC - sphereProjCont d n fC : Sphere d → ℝ) ≤
          (C₀ * Real.sqrt F.upper * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
        rw [← discreteNorm_sq x hL.weights_nonneg]
        exact pow_le_pow_left₀ (discreteNorm_nonneg _ _ _) h_disc_le 2
      have h_scale : F.lower⁻¹ ^ 2 * F.upper *
            (C₀ * Real.sqrt F.upper * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 =
          (C₀ * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
        rw [MZFamily.condNumber_def]
        have hup : (Real.sqrt F.upper) ^ 2 = F.upper := Real.sq_sqrt hL.upper_pos.le
        calc F.lower⁻¹ ^ 2 * F.upper *
              (C₀ * Real.sqrt F.upper * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2
            = F.lower⁻¹ ^ 2 * F.upper * (Real.sqrt F.upper) ^ 2 *
                (C₀ * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by ring
          _ = (F.upper / F.lower) ^ 2 * (C₀ * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
              rw [hup]; ring
          _ = _ := by ring
      exact h31.trans
        ((mul_le_mul_of_nonneg_left h_disc_sq (mul_nonneg (sq_nonneg _) hL.upper_pos.le)).trans_eq
          h_scale)
    rw [h_orth, h_rem]
    have hC1 : (1 : ℝ) ≤ C := le_max_left 1 C₀
    have hC₀ : C₀ ≤ C := le_max_right 1 C₀
    calc ‖f - sphereProjLp d n f‖ ^ 2 + ‖sphereProjLp d n errLp‖ ^ 2
        ≤ ((n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 +
            (C₀ * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 :=
          add_le_add h_term1 h_term2
      _ ≤ (C * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 +
            (C * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
          have h1 : (n : ℝ) ^ (-σ) * sobolevNorm d σ f ≤
              C * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
            simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC1 (mul_nonneg hrp hsn)
          have h2 : C₀ * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f ≤
              C * F.condNumber * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
            have h2a := mul_le_mul_of_nonneg_right hC₀ (mul_nonneg hcn (mul_nonneg hrp hsn))
            simpa [mul_assoc] using h2a
          exact add_le_add
            (pow_le_pow_left₀ (mul_nonneg hrp hsn) h1 2)
            (pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg hC₀_pos.le hcn) hrp) hsn) h2 2)
      _ = C ^ 2 * (1 + F.condNumber ^ 2) * ((n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by ring
      _ = (C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f) ^ 2 := by
          simp only [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + F.condNumber ^ 2)]
          ring
  have h_wls_err :
      ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ (wlsPoly d n l x τ fC)‖ ≤
        C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f :=
    (Real.le_sqrt_of_sq_le h_wls_err_sq).trans_eq
      (Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) hrp) hsn))
  refine ⟨h_wls_err, ?_⟩
  have h_int_eq : ∫ u : Sphere d, f u ∂sphereMeasure d = ∫ u : Sphere d, fC u ∂sphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [fC.coeFn_toAEEqFun (sphereMeasure d)] with u hu
    have hf_ae := congrFun (congrArg (fun g : Lp ℝ 2 (sphereMeasure d) ↦ (g : Sphere d → ℝ))
      hfC_toLp.symm) u
    rw [hf_ae]; simp [hu]
  have h_quad := abs_integral_sub_lsQuadrature_le hL fC
  have h_lp_eq : ContinuousMap.toLp 2 (sphereMeasure d) ℝ (fC - wlsPoly d n l x τ fC) =
      f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ (wlsPoly d n l x τ fC) := by
    rw [map_sub, hfC_toLp]
  rw [h_int_eq]
  exact (h_quad.1.trans h_quad.2).trans (by rw [h_lp_eq]; exact h_wls_err)

/-- Non-vacuity witness for `theorem_1_2` on an unconditionally existing MZ family from
`exists_mzFamily_card_asymptotic` and a nonzero `H^σ(𝕊^d)` function. -/
theorem theorem_1_2_nonempty {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ C > 0, ∃ F : MZFamily d, ∃ f : Lp ℝ 2 (sphereMeasure d),
      HasSobolev d σ f ∧ f ≠ 0 ∧ 0 < sobolevNorm d σ f ∧
      ∀ {n : ℕ} (hn : 1 ≤ n),
        ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
            (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖ ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f ∧
        |(∫ u : Sphere d, f u ∂sphereMeasure d) -
            lsQuadrature d n (F.l n) (F.pts n) (F.weights n)
              (F.isLayer hn) (sobolevToCont d σ f)| ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) * sobolevNorm d σ f := by
  obtain ⟨C, hC_pos, h12⟩ := theorem_1_2 hd hσ
  obtain ⟨F, _⟩ := exists_mzFamily_card_asymptotic hd
  obtain ⟨c, hc_pos, hwit⟩ := exists_missed_sobolev_witness hd hσ
  obtain ⟨f, hf_sob, _, _, _, hf_norm⟩ := hwit (N := 1) le_rfl (fun _ ↦ baseSpherePt d)
  have hf_l2_pos : 0 < ‖f‖ := lt_of_lt_of_le (by simpa using hc_pos) hf_norm
  have hf_ne : f ≠ 0 := norm_pos_iff.mp hf_l2_pos
  have hσ0 : 0 ≤ σ := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hf_sob_pos : 0 < sobolevNorm d σ f :=
    hf_l2_pos.trans_le (norm_le_sobolevNorm (by omega) hσ0 hf_sob)
  exact ⟨C, hC_pos, F, f, hf_sob, hf_ne, hf_sob_pos, fun {n} hn ↦ h12 F hn hf_sob⟩

/-! ### 3. Remark 1.3 (`(1.6)`): Sampling Numbers, Optimal Quadrature, and Optimality -/

/-- Closed unit ball `BH^σ(𝕊^d) = {f ∈ H^σ(𝕊^d) | ‖f‖_{H^σ} ≤ 1}`. -/
def sobolevUnitBall (d : ℕ) (σ : ℝ) : Set (Lp ℝ 2 (sphereMeasure d)) :=
  {f | HasSobolev d σ f ∧ sobolevNorm d σ f ≤ 1}

theorem sobolevUnitBall_def (d : ℕ) (σ : ℝ) :
    sobolevUnitBall d σ = {f | HasSobolev d σ f ∧ sobolevNorm d σ f ≤ 1} := (rfl)

@[simp]
theorem mem_sobolevUnitBall_iff {d : ℕ} {σ : ℝ} {f : Lp ℝ 2 (sphereMeasure d)} :
    f ∈ sobolevUnitBall d σ ↔ HasSobolev d σ f ∧ sobolevNorm d σ f ≤ 1 := Iff.rfl

theorem sobolevUnitBall_nonempty (d : ℕ) (σ : ℝ) : (sobolevUnitBall d σ).Nonempty := by
  refine ⟨0, HasSobolev.zero d σ, ?_⟩
  rw [sobolevNorm_def, sobolevNormSq_def]
  simp

theorem sobolevUnitBall_neg_mem {d : ℕ} {σ : ℝ} {f : Lp ℝ 2 (sphereMeasure d)}
    (hf : f ∈ sobolevUnitBall d σ) : -f ∈ sobolevUnitBall d σ := by
  refine ⟨hf.1.neg, ?_⟩
  rw [← neg_one_smul ℝ f, sobolevNorm_smul]
  simpa using hf.2

theorem sobolevUnitBall_convex {d : ℕ} (hd : 1 ≤ d) (σ : ℝ) :
    Convex ℝ (sobolevUnitBall d σ) := by
  intro x hx y hy a b ha hb hab
  refine ⟨(hx.1.smul a).add hd (hy.1.smul b), ?_⟩
  calc sobolevNorm d σ (a • x + b • y)
      ≤ sobolevNorm d σ (a • x) + sobolevNorm d σ (b • y) :=
        sobolevNorm_add_le hd (hx.1.smul a) (hy.1.smul b)
    _ = a * sobolevNorm d σ x + b * sobolevNorm d σ y := by
        rw [sobolevNorm_smul, sobolevNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by linarith

/-- Sampling number `g_N(BH^σ(𝕊^d), L₂(𝕊^d))` via optimal recovery (`main.tex:405-410`). -/
def samplingNumber (d N : ℕ) (σ : ℝ) : ℝ :=
  (⨅ ξ : Fin N → Sphere d,
    NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
      (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ j))
      (sobolevUnitBall d σ)).toReal

theorem samplingNumber_def (d N : ℕ) (σ : ℝ) :
    samplingNumber d N σ = (⨅ ξ : Fin N → Sphere d,
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
        (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ j))
        (sobolevUnitBall d σ)).toReal := (rfl)

theorem samplingNumber_nonneg (d N : ℕ) (σ : ℝ) : 0 ≤ samplingNumber d N σ :=
  ENNReal.toReal_nonneg

/-- Optimal quadrature error `e_N(Int; BH^σ(𝕊^d))` (`main.tex:410-417`). -/
def optQuadError (d N : ℕ) (σ : ℝ) : ℝ :=
  (⨅ (lam : Fin N → ℝ) (ξ : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
    ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
      ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)|).toReal

theorem optQuadError_def (d N : ℕ) (σ : ℝ) :
    optQuadError d N σ =
      (⨅ (lam : Fin N → ℝ) (ξ : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
        ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
          ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)|).toReal := (rfl)

theorem optQuadError_nonneg (d N : ℕ) (σ : ℝ) : 0 ≤ optQuadError d N σ :=
  ENNReal.toReal_nonneg

/-- Worst-case `L²` approximation error `sup_{f ∈ BH^σ} ‖f - L_n f‖₂` (`main.tex:432`). -/
def worstCaseWlsError (d : ℕ) (σ : ℝ) (F : MZFamily d) (n : ℕ) : ℝ :=
  (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
    ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
      (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖).toReal

theorem worstCaseWlsError_def (d : ℕ) (σ : ℝ) (F : MZFamily d) (n : ℕ) :
    worstCaseWlsError d σ F n =
      (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
        ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖).toReal :=
  (rfl)

theorem worstCaseWlsError_nonneg (d : ℕ) (σ : ℝ) (F : MZFamily d) (n : ℕ) :
    0 ≤ worstCaseWlsError d σ F n :=
  ENNReal.toReal_nonneg

/-- Worst-case quadrature error `sup_{f ∈ BH^σ} |∫ f dσ - I_n f|` (`main.tex:436`). -/
def worstCaseLsQuadError (d : ℕ) (σ : ℝ) (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n) : ℝ :=
  (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
    |(∫ u : Sphere d, f u ∂sphereMeasure d) -
      lsQuadrature d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)
        (sobolevToCont d σ f)|).toReal

theorem worstCaseLsQuadError_def (d : ℕ) (σ : ℝ) (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n) :
    worstCaseLsQuadError d σ F hn =
      (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
        |(∫ u : Sphere d, f u ∂sphereMeasure d) -
          lsQuadrature d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)
            (sobolevToCont d σ f)|).toReal := (rfl)

theorem worstCaseLsQuadError_nonneg (d : ℕ) (σ : ℝ) (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ worstCaseLsQuadError d σ F hn :=
  ENNReal.toReal_nonneg

private lemma abs_integral_le_norm_sphereLp {d : ℕ} (f : Lp ℝ 2 (sphereMeasure d)) :
    |∫ u : Sphere d, f u ∂sphereMeasure d| ≤ ‖f‖ := by
  have hin : ∫ u : Sphere d, f u ∂sphereMeasure d =
      ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ)), f⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(1 : C(Sphere d, ℝ)).coeFn_toAEEqFun (sphereMeasure d)] with u hu
    simp [hu]
  have h1_norm : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ = 1 := by
    have hsq : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ ^ 2 = 1 := by
      rw [← sphereL2NormSq_cont_eq_norm_sq_toLp, sphereL2NormSq_def]
      simp [probReal_univ]
    have hnn := norm_nonneg (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ)))
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_one]
  rw [hin]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [h1_norm, one_mul])

private lemma sum_fin_dite_lt {m N : ℕ} (hm : m ≤ N) (g : Fin m → ℝ) :
    (∑ j : Fin N, if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0) = ∑ k : Fin m, g k := by
  have hite : (∑ j : Fin N, if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < m),
        if hj : (j : ℕ) < m then g ⟨j, hj⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> rfl
  rw [hite]
  refine (Finset.sum_bij (fun k _ ↦ Fin.castLE hm k)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun k _ ↦ by
      split_ifs with hk
      · rfl
      · exact absurd k.2 hk)).symm

private lemma samplingNumber_ennreal_le_one {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) :
    (⨅ ξ : Fin N → Sphere d,
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
        (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ j))
        (sobolevUnitBall d σ)) ≤ 1 := by
  let ξ₀ : Fin N → Sphere d := fun _ ↦ baseSpherePt d
  let φ₀ : (Fin N → ℝ) → Lp ℝ 2 (sphereMeasure d) := fun _ ↦ 0
  refine iInf_le_of_le ξ₀ ?_
  refine (NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_le_recoveryError
    id (fun f j ↦ sobolevToCont d σ f (ξ₀ j)) (sobolevUnitBall d σ) φ₀).trans ?_
  rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hfn : ‖f‖ ≤ 1 := (norm_le_sobolevNorm hd hσ hf.1).trans hf.2
  simpa [φ₀, edist_zero_right] using ENNReal.ofReal_le_ofReal hfn

private lemma optQuadError_ennreal_le_one {d : ℕ} (hd : 1 ≤ d) {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) :
    (⨅ (lam : Fin N → ℝ) (ξ : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
      ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)|) ≤ 1 := by
  let lam₀ : Fin N → ℝ := fun _ ↦ 0
  let ξ₀ : Fin N → Sphere d := fun _ ↦ baseSpherePt d
  refine iInf₂_le_of_le lam₀ ξ₀ ?_
  refine iSup₂_le fun f hf ↦ ?_
  have hfn : |∫ u : Sphere d, f u ∂sphereMeasure d| ≤ 1 :=
    (abs_integral_le_norm_sphereLp f).trans ((norm_le_sobolevNorm hd hσ hf.1).trans hf.2)
  simpa [lam₀] using ENNReal.ofReal_le_ofReal hfn

private lemma samplingNumber_le_worstCaseWlsError {d N : ℕ} {σ : ℝ} {F : MZFamily d} {n : ℕ}
    (hlN : F.l n ≤ N) {M : ℝ}
    (hM : ∀ f ∈ sobolevUnitBall d σ,
      ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖ ≤ M) :
    samplingNumber d N σ ≤ worstCaseWlsError d σ F n := by
  rw [samplingNumber_def, worstCaseWlsError_def]
  let ξ : Fin N → Sphere d := fun j ↦
    if hj : (j : ℕ) < F.l n then F.pts n ⟨j, hj⟩ else baseSpherePt d
  let Rinv := (Quadrature.massMatrix (F.weights n) (F.pts n) (sphereONBFun d n))⁻¹
  let ψ : (Fin N → ℝ) → C(Sphere d, ℝ) := fun y ↦
    ∑ i, (Rinv *ᵥ fun k ↦ ∑ r : Fin (F.l n),
      F.weights n r * y ⟨r.1, lt_of_lt_of_le r.2 hlN⟩ *
        sphereONBCont d n k (F.pts n r)) i • sphereONBCont d n i
  let φ : (Fin N → ℝ) → Lp ℝ 2 (sphereMeasure d) := fun y ↦
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (ψ y)
  have hψ_eq (f : Lp ℝ 2 (sphereMeasure d)) :
      ψ (fun j ↦ sobolevToCont d σ f (ξ j)) =
        wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f) := by
    rw [wlsPoly_def]
    dsimp only [ψ, Rinv]
    have hvec :
        (fun k ↦ ∑ r : Fin (F.l n), F.weights n r *
          sobolevToCont d σ f (ξ ⟨r.1, lt_of_lt_of_le r.2 hlN⟩) *
            sphereONBCont d n k (F.pts n r)) =
        fun k ↦ discreteInner (F.pts n) (F.weights n) (sobolevToCont d σ f)
          (sphereONBFun d n k) := by
      ext k
      simp only [discreteInner_apply, sphereONBFun_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hξr : ξ ⟨r.1, lt_of_lt_of_le r.2 hlN⟩ = F.pts n r := by
        dsimp only [ξ]
        split_ifs with hr
        · rfl
        · exact absurd r.2 hr
      rw [hξr]
    rw [hvec]
  have hφ_eq (f : Lp ℝ 2 (sphereMeasure d)) :
      φ (fun j ↦ sobolevToCont d σ f (ξ j)) = ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f)) :=
    congrArg (ContinuousMap.toLp 2 (sphereMeasure d) ℝ) (hψ_eq f)
  have hle : (⨅ ξ' : Fin N → Sphere d,
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
        (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ' j))
        (sobolevUnitBall d σ)) ≤
      ⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
        ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
          (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖ := by
    refine iInf_le_of_le ξ ?_
    refine (NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError_le_recoveryError
      id (fun f j ↦ sobolevToCont d σ f (ξ j)) (sobolevUnitBall d σ) φ).trans ?_
    rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
    refine iSup₂_le fun f hf ↦ ?_
    rw [hφ_eq f, edist_dist, dist_eq_norm]
    exact le_iSup₂ (f := fun f _ ↦ ENNReal.ofReal
      ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖)
      f hf
  have hne_top : (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
      ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖) ≠ ⊤ :=
    ((iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (hM f hf)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ENNReal.toReal_mono hne_top hle

private lemma optQuadError_le_worstCaseLsQuadError {d N : ℕ} {σ : ℝ} {F : MZFamily d} {n : ℕ}
    (hn : 1 ≤ n) (hlN : F.l n ≤ N) {M : ℝ}
    (hM : ∀ f ∈ sobolevUnitBall d σ,
      |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        lsQuadrature d n (F.l n) (F.pts n) (F.weights n) (F.isLayer hn)
          (sobolevToCont d σ f)| ≤ M) :
    optQuadError d N σ ≤ worstCaseLsQuadError d σ F hn := by
  rw [optQuadError_def, worstCaseLsQuadError_def]
  let m := F.l n
  let x := F.pts n
  let τ := F.weights n
  let hL := F.isLayer hn
  let ξ : Fin N → Sphere d := fun j ↦ if hj : (j : ℕ) < m then x ⟨j, hj⟩ else baseSpherePt d
  let lam : Fin N → ℝ :=
    fun j ↦ if hj : (j : ℕ) < m then lsQuadWeight d n m x τ hL ⟨j, hj⟩ else 0
  have hquad_eq (f : Lp ℝ 2 (sphereMeasure d)) :
      (∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)) =
        lsQuadrature d n m x τ hL (sobolevToCont d σ f) := by
    rw [lsQuadrature_def]
    have hterm : (fun j : Fin N ↦ lam j * sobolevToCont d σ f (ξ j)) =
        fun j : Fin N ↦ if hj : (j : ℕ) < m then
          lsQuadWeight d n m x τ hL ⟨j, hj⟩ * sobolevToCont d σ f (x ⟨j, hj⟩) else 0 := by
      ext j
      dsimp only [lam, ξ]
      split_ifs with hj
      · rfl
      · ring
    rw [hterm]
    exact sum_fin_dite_lt hlN fun k ↦ lsQuadWeight d n m x τ hL k * sobolevToCont d σ f (x k)
  have hle : (⨅ (lam' : Fin N → ℝ) (ξ' : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
      ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        ∑ j : Fin N, lam' j * sobolevToCont d σ f (ξ' j)|) ≤
      ⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
        |(∫ u : Sphere d, f u ∂sphereMeasure d) -
          lsQuadrature d n m x τ hL (sobolevToCont d σ f)| := by
    refine iInf₂_le_of_le lam ξ ?_
    refine iSup₂_le fun f hf ↦ ?_
    rw [hquad_eq f]
    exact le_iSup₂ (f := fun f _ ↦ ENNReal.ofReal
      |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        lsQuadrature d n m x τ hL (sobolevToCont d σ f)|) f hf
  have hne_top : (⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
      |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        lsQuadrature d n m x τ hL (sobolevToCont d σ f)|) ≠ ⊤ :=
    ((iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal (hM f hf)).trans_lt
      ENNReal.ofReal_lt_top).ne
  exact ENNReal.toReal_mono hne_top hle

private lemma theorem_1_2_unitBall {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ C > 0, ∀ (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n)
      {f : Lp ℝ 2 (sphereMeasure d)}, f ∈ sobolevUnitBall d σ →
        ‖f - ContinuousMap.toLp 2 (sphereMeasure d) ℝ
            (wlsPoly d n (F.l n) (F.pts n) (F.weights n) (sobolevToCont d σ f))‖ ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) ∧
        |(∫ u : Sphere d, f u ∂sphereMeasure d) -
            lsQuadrature d n (F.l n) (F.pts n) (F.weights n)
              (F.isLayer hn) (sobolevToCont d σ f)| ≤
          C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) := by
  obtain ⟨C, hC_pos, h12⟩ := theorem_1_2 hd hσ
  refine ⟨C, hC_pos, fun F {n} hn {f} hf ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_nn : 0 ≤ C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hn_pos.le (-σ))
  have hmul := mul_le_mul_of_nonneg_left hf.2 hM_nn
  rw [mul_one] at hmul
  exact ⟨(h12 F hn hf.1).1.trans hmul, (h12 F hn hf.1).2.trans hmul⟩

private lemma worstCase_errors_le_of_theorem_1_2 {d : ℕ} (hd : 2 ≤ d) {σ : ℝ}
    (hσ : (d : ℝ) / 2 < σ) :
    ∃ C > 0, ∀ (F : MZFamily d) {n : ℕ} (hn : 1 ≤ n),
      worstCaseWlsError d σ F n ≤ C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) ∧
      worstCaseLsQuadError d σ F hn ≤ C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) := by
  obtain ⟨C, hC_pos, h12u⟩ := theorem_1_2_unitBall hd hσ
  refine ⟨C, hC_pos, fun F {n} hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hM_nn : 0 ≤ C * Real.sqrt (1 + F.condNumber ^ 2) * (n : ℝ) ^ (-σ) :=
    mul_nonneg (mul_nonneg hC_pos.le (Real.sqrt_nonneg _)) (Real.rpow_nonneg hn_pos.le (-σ))
  constructor
  · rw [worstCaseWlsError_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_nn
      (iSup₂_le fun _ hf ↦ ENNReal.ofReal_le_ofReal (h12u F hn hf).1)
  · rw [worstCaseLsQuadError_def]
    exact ENNReal.toReal_le_of_le_ofReal hM_nn
      (iSup₂_le fun _ hf ↦ ENNReal.ofReal_le_ofReal (h12u F hn hf).2)

private lemma samplingNumber_and_optQuadError_upper {d : ℕ} (hd : 2 ≤ d)
    {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ c₂ > 0, ∀ {N : ℕ}, 1 ≤ N →
      samplingNumber d N σ ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) ∧
      optQuadError d N σ ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) := by
  obtain ⟨F, _, _, c_hi, hc_hi_pos, _, _, hcard⟩ := exists_mzFamily_card_asymptotic hd
  obtain ⟨C, hC_pos, h_err⟩ := worstCase_errors_le_of_theorem_1_2 hd hσ
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have hσ0 : 0 ≤ σ := hσ_pos.le
  let M : ℝ := C * Real.sqrt (1 + F.condNumber ^ 2)
  have hM_pos : 0 < M := by positivity
  let c₂ : ℝ := max (c_hi ^ (σ / (d : ℝ))) (M * (2 * c_hi ^ (1 / (d : ℝ))) ^ σ)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le (Real.rpow_pos_of_pos hc_hi_pos _) (le_max_left _ _)
  refine ⟨c₂, hc₂_pos, fun {N} hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hN_lt : (N : ℝ) < c_hi
  · have h1_le : (1 : ℝ) ≤ c_hi ^ (σ / (d : ℝ)) * (N : ℝ) ^ (-σ / (d : ℝ)) := by
      have hpow : (N : ℝ) ^ (σ / (d : ℝ)) ≤ c_hi ^ (σ / (d : ℝ)) :=
        Real.rpow_le_rpow hN_pos.le hN_lt.le (div_nonneg hσ0 hd_pos.le)
      have hcancel : (N : ℝ) ^ (σ / (d : ℝ)) * (N : ℝ) ^ (-σ / (d : ℝ)) = 1 := by
        rw [← Real.rpow_add hN_pos, ← add_div, add_neg_cancel, zero_div, Real.rpow_zero]
      calc (1 : ℝ) = (N : ℝ) ^ (σ / (d : ℝ)) * (N : ℝ) ^ (-σ / (d : ℝ)) := hcancel.symm
        _ ≤ c_hi ^ (σ / (d : ℝ)) * (N : ℝ) ^ (-σ / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hN_pos.le _)
    have hbd1 : (1 : ℝ) ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) :=
      h1_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _))
    have hs1 : samplingNumber d N σ ≤ 1 := by
      rw [samplingNumber_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using samplingNumber_ennreal_le_one hd1 hσ0 N)
    have ho1 : optQuadError d N σ ≤ 1 := by
      rw [optQuadError_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using optQuadError_ennreal_le_one hd1 hσ0 N)
    exact ⟨hs1.trans hbd1, ho1.trans hbd1⟩
  · push Not at hN_lt
    have hdiv_ge : 1 ≤ (N : ℝ) / c_hi := (one_le_div hc_hi_pos).mpr hN_lt
    let target : ℝ := ((N : ℝ) / c_hi) ^ (1 / (d : ℝ))
    have htarget_ge : 1 ≤ target := Real.one_le_rpow hdiv_ge (by positivity)
    let n : ℕ := Nat.floor target
    have hn : 1 ≤ n := Nat.le_floor ((Nat.cast_one (R := ℝ)).symm ▸ htarget_ge)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_pow_d : (n : ℝ) ^ d ≤ (N : ℝ) / c_hi := by
      have hle : (n : ℝ) ≤ target := Nat.floor_le (by positivity)
      calc (n : ℝ) ^ d ≤ target ^ d := pow_le_pow_left₀ hn_pos.le hle d
        _ = (N : ℝ) / c_hi := by
            dsimp only [target]
            rw [← Real.rpow_natCast (((N : ℝ) / c_hi) ^ (1 / (d : ℝ))) d,
              ← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hlN : F.l n ≤ N := by
      have hcard_hi : (F.l n : ℝ) ≤ c_hi * (n : ℝ) ^ d := (hcard hn).2.2
      have hR : (F.l n : ℝ) ≤ (N : ℝ) := by
        calc (F.l n : ℝ) ≤ c_hi * (n : ℝ) ^ d := hcard_hi
          _ ≤ c_hi * ((N : ℝ) / c_hi) := mul_le_mul_of_nonneg_left hn_pow_d hc_hi_pos.le
          _ = (N : ℝ) := mul_div_cancel₀ (N : ℝ) hc_hi_pos.ne'
      exact Nat.cast_le.mp hR
    have htarget_lt : target < 2 * (n : ℝ) := by
      have h1 : target < (n : ℝ) + 1 := Nat.lt_floor_add_one target
      have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hN_pow_le : (N : ℝ) ^ (1 / (d : ℝ)) ≤ 2 * c_hi ^ (1 / (d : ℝ)) * (n : ℝ) := by
      have hsplit : (N : ℝ) ^ (1 / (d : ℝ)) = c_hi ^ (1 / (d : ℝ)) * target := by
        dsimp only [target]
        rw [← Real.mul_rpow hc_hi_pos.le (div_nonneg hN_pos.le hc_hi_pos.le),
          mul_div_cancel₀ _ hc_hi_pos.ne']
      rw [hsplit]
      calc c_hi ^ (1 / (d : ℝ)) * target
          ≤ c_hi ^ (1 / (d : ℝ)) * (2 * (n : ℝ)) :=
            mul_le_mul_of_nonneg_left htarget_lt.le (Real.rpow_nonneg hc_hi_pos.le _)
        _ = 2 * c_hi ^ (1 / (d : ℝ)) * (n : ℝ) := by ring
    have hK_pos : 0 < 2 * c_hi ^ (1 / (d : ℝ)) := by positivity
    have hn_neg_σ : (n : ℝ) ^ (-σ) ≤ (2 * c_hi ^ (1 / (d : ℝ))) ^ σ * (N : ℝ) ^ (-σ / (d : ℝ)) := by
      have hbase_le : (2 * c_hi ^ (1 / (d : ℝ)))⁻¹ * (N : ℝ) ^ (1 / (d : ℝ)) ≤ (n : ℝ) := by
        calc (2 * c_hi ^ (1 / (d : ℝ)))⁻¹ * (N : ℝ) ^ (1 / (d : ℝ))
            ≤ (2 * c_hi ^ (1 / (d : ℝ)))⁻¹ * (2 * c_hi ^ (1 / (d : ℝ)) * (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hN_pow_le (inv_nonneg.mpr hK_pos.le)
          _ = (n : ℝ) := by field_simp [hK_pos.ne']
      have hbase_pos : 0 < (2 * c_hi ^ (1 / (d : ℝ)))⁻¹ * (N : ℝ) ^ (1 / (d : ℝ)) := by positivity
      have hrpow := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le (neg_nonpos.mpr hσ0)
      refine hrpow.trans_eq ?_
      rw [Real.mul_rpow (inv_nonneg.mpr hK_pos.le) (Real.rpow_nonneg hN_pos.le _),
        Real.inv_rpow hK_pos.le, Real.rpow_neg hK_pos.le, inv_inv,
        ← Real.rpow_mul hN_pos.le]
      congr 2; ring
    have h_err_n := h_err F hn
    have h_M_bd : M * (n : ℝ) ^ (-σ) ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) := by
      calc M * (n : ℝ) ^ (-σ)
          ≤ M * ((2 * c_hi ^ (1 / (d : ℝ))) ^ σ * (N : ℝ) ^ (-σ / (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hn_neg_σ hM_pos.le
        _ = (M * (2 * c_hi ^ (1 / (d : ℝ))) ^ σ) * (N : ℝ) ^ (-σ / (d : ℝ)) := by ring
        _ ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
    have hwls_le : worstCaseWlsError d σ F n ≤ M * (n : ℝ) ^ (-σ) := h_err_n.1
    have hquad_le : worstCaseLsQuadError d σ F hn ≤ M * (n : ℝ) ^ (-σ) := h_err_n.2
    obtain ⟨_, _, h12u⟩ := theorem_1_2_unitBall hd hσ
    have hs_le : samplingNumber d N σ ≤ worstCaseWlsError d σ F n :=
      samplingNumber_le_worstCaseWlsError hlN fun _ hf ↦ (h12u F hn hf).1
    have ho_le : optQuadError d N σ ≤ worstCaseLsQuadError d σ F hn :=
      optQuadError_le_worstCaseLsQuadError hn hlN fun _ hf ↦ (h12u F hn hf).2
    exact ⟨hs_le.trans (hwls_le.trans h_M_bd), ho_le.trans (hquad_le.trans h_M_bd)⟩

/-- Remark 1.3 (`(1.6)` part 1, `main.tex:420-423`): `g_N(BH^σ(𝕊^d), L₂(𝕊^d)) ≍ N^{-σ/d}`
for `d ≥ 2` and `σ > d/2`. -/
theorem samplingNumber_bounds {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {N : ℕ}, 1 ≤ N →
      c₁ * (N : ℝ) ^ (-σ / (d : ℝ)) ≤ samplingNumber d N σ ∧
      samplingNumber d N σ ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) := by
  obtain ⟨c_wit, hc_wit_pos, hwit⟩ := exists_missed_sobolev_witness hd hσ
  obtain ⟨c₂, hc₂_pos, hup⟩ := samplingNumber_and_optQuadError_upper hd hσ
  have hd1 : 1 ≤ d := by omega
  have hσ0 : 0 ≤ σ := lt_of_le_of_lt (by positivity) hσ |>.le
  refine ⟨c_wit, hc_wit_pos, c₂, hc₂_pos, fun {N} hN ↦ ⟨?_, (hup hN).1⟩⟩
  have h_enn : ENNReal.ofReal (c_wit * (N : ℝ) ^ (-σ / (d : ℝ))) ≤
      ⨅ ξ : Fin N → Sphere d,
        NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
          (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ j))
          (sobolevUnitBall d σ) := by
    refine le_iInf fun ξ ↦ le_iInf fun φ ↦ ?_
    obtain ⟨G, hG_sob, hG_norm, hG_van, _, hG_l2⟩ := hwit hN ξ
    have hG_mem : G ∈ sobolevUnitBall d σ := ⟨hG_sob, hG_norm⟩
    have hnegG_mem : -G ∈ sobolevUnitBall d σ := sobolevUnitBall_neg_mem hG_mem
    have hI_G : (fun j : Fin N ↦ sobolevToCont d σ G (ξ j)) = 0 := funext hG_van
    have hI_negG : (fun j : Fin N ↦ sobolevToCont d σ (-G) (ξ j)) = 0 := by
      ext j
      rw [show -G = (-1 : ℝ) • G by simp, sobolevToCont_smul hd hσ (-1) hG_sob]
      simp [hG_van j]
    have htri : 2 * ‖G‖ ≤ ‖G - φ 0‖ + ‖(-G) - φ 0‖ := by
      have h2G : (2 : ℝ) * ‖G‖ = ‖G - (-G)‖ := by
        rw [sub_neg_eq_add, ← two_smul ℝ G, norm_smul, Real.norm_of_nonneg zero_le_two]
      have hsplit : G - (-G) = (G - φ 0) - ((-G) - φ 0) := by abel
      rw [h2G, hsplit]
      exact norm_sub_le _ _
    have hmax : c_wit * (N : ℝ) ^ (-σ / (d : ℝ)) ≤ max ‖G - φ 0‖ ‖(-G) - φ 0‖ := by
      have h_le : ‖G‖ ≤ max ‖G - φ 0‖ ‖(-G) - φ 0‖ := by
        linarith [htri, le_max_left ‖G - φ 0‖ ‖(-G) - φ 0‖,
          le_max_right ‖G - φ 0‖ ‖(-G) - φ 0‖]
      exact hG_l2.trans h_le
    rcases le_max_iff.mp hmax with h1 | h2
    · calc ENNReal.ofReal (c_wit * (N : ℝ) ^ (-σ / (d : ℝ)))
          ≤ ENNReal.ofReal ‖G - φ 0‖ := ENNReal.ofReal_le_ofReal h1
        _ = edist G (φ (fun j ↦ sobolevToCont d σ G (ξ j))) := by
            rw [hI_G, edist_dist, dist_eq_norm]
        _ ≤ NumericalAnalysis.OptimalRecovery.recoveryError id
              (fun f j ↦ sobolevToCont d σ f (ξ j)) (sobolevUnitBall d σ) φ := by
            rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
            exact le_iSup₂ (f := fun f _ ↦ edist f (φ (fun j ↦ sobolevToCont d σ f (ξ j))))
              G hG_mem
    · calc ENNReal.ofReal (c_wit * (N : ℝ) ^ (-σ / (d : ℝ)))
          ≤ ENNReal.ofReal ‖(-G) - φ 0‖ := ENNReal.ofReal_le_ofReal h2
        _ = edist (-G) (φ (fun j ↦ sobolevToCont d σ (-G) (ξ j))) := by
            rw [hI_negG, edist_dist, dist_eq_norm]
        _ ≤ NumericalAnalysis.OptimalRecovery.recoveryError id
              (fun f j ↦ sobolevToCont d σ f (ξ j)) (sobolevUnitBall d σ) φ := by
            rw [NumericalAnalysis.OptimalRecovery.recoveryError_def]
            exact le_iSup₂ (f := fun f _ ↦ edist f (φ (fun j ↦ sobolevToCont d σ f (ξ j))))
              (-G) hnegG_mem
  have hlt_top : (⨅ ξ : Fin N → Sphere d,
      NumericalAnalysis.OptimalRecovery.intrinsicRecoveryError id
        (fun (f : Lp ℝ 2 (sphereMeasure d)) (j : Fin N) ↦ sobolevToCont d σ f (ξ j))
        (sobolevUnitBall d σ)) ≠ ⊤ :=
    ((samplingNumber_ennreal_le_one hd1 hσ0 N).trans_lt ENNReal.one_lt_top).ne
  rw [samplingNumber_def]
  have hle := ENNReal.toReal_mono hlt_top h_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg hc_wit_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
    at hle
  exact hle

/-- Remark 1.3 (`(1.6)` part 2, `main.tex:420-423`): `e_N(Int; BH^σ(𝕊^d)) ≍ N^{-σ/d}`
for `d ≥ 2` and `σ > d/2`. -/
theorem optQuadError_bounds {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {N : ℕ}, 1 ≤ N →
      c₁ * (N : ℝ) ^ (-σ / (d : ℝ)) ≤ optQuadError d N σ ∧
      optQuadError d N σ ≤ c₂ * (N : ℝ) ^ (-σ / (d : ℝ)) := by
  obtain ⟨c_wit, hc_wit_pos, hwit⟩ := exists_missed_sobolev_witness hd hσ
  obtain ⟨c₂, hc₂_pos, hup⟩ := samplingNumber_and_optQuadError_upper hd hσ
  have hd1 : 1 ≤ d := by omega
  have hσ0 : 0 ≤ σ := lt_of_le_of_lt (by positivity) hσ |>.le
  refine ⟨c_wit, hc_wit_pos, c₂, hc₂_pos, fun {N} hN ↦ ⟨?_, (hup hN).2⟩⟩
  have h_enn : ENNReal.ofReal (c_wit * (N : ℝ) ^ (-σ / (d : ℝ))) ≤
      ⨅ (lam : Fin N → ℝ) (ξ : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
        ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
          ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)| := by
    refine le_iInf fun lam ↦ le_iInf fun ξ ↦ ?_
    obtain ⟨G, hG_sob, hG_norm, hG_van, hG_int, _⟩ := hwit hN ξ
    have hG_mem : G ∈ sobolevUnitBall d σ := ⟨hG_sob, hG_norm⟩
    have hsum0 : ∑ j : Fin N, lam j * sobolevToCont d σ G (ξ j) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hG_van j, mul_zero]
    have h_abs : c_wit * (N : ℝ) ^ (-σ / (d : ℝ)) ≤
        |(∫ u : Sphere d, G u ∂sphereMeasure d) -
          ∑ j : Fin N, lam j * sobolevToCont d σ G (ξ j)| := by
      rw [hsum0, sub_zero]
      exact hG_int.trans (le_abs_self _)
    calc ENNReal.ofReal (c_wit * (N : ℝ) ^ (-σ / (d : ℝ)))
        ≤ ENNReal.ofReal |(∫ u : Sphere d, G u ∂sphereMeasure d) -
            ∑ j : Fin N, lam j * sobolevToCont d σ G (ξ j)| := ENNReal.ofReal_le_ofReal h_abs
      _ ≤ ⨆ f ∈ sobolevUnitBall d σ, ENNReal.ofReal
            |(∫ u : Sphere d, f u ∂sphereMeasure d) -
              ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)| :=
          le_iSup₂ (f := fun f _ ↦ ENNReal.ofReal
            |(∫ u : Sphere d, f u ∂sphereMeasure d) -
              ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)|) G hG_mem
  have hlt_top : (⨅ (lam : Fin N → ℝ) (ξ : Fin N → Sphere d), ⨆ f ∈ sobolevUnitBall d σ,
      ENNReal.ofReal |(∫ u : Sphere d, f u ∂sphereMeasure d) -
        ∑ j : Fin N, lam j * sobolevToCont d σ f (ξ j)|) ≠ ⊤ :=
    ((optQuadError_ennreal_le_one hd1 hσ0 N).trans_lt ENNReal.one_lt_top).ne
  rw [optQuadError_def]
  have hle := ENNReal.toReal_mono hlt_top h_enn
  rw [ENNReal.toReal_ofReal (mul_nonneg hc_wit_pos.le (Real.rpow_nonneg (Nat.cast_nonneg N) _))]
    at hle
  exact hle

/-- Asymptotic optimality of weighted least squares operators `L_n` and least squares quadrature
rules `I_n` (`main.tex:430-439`) for any MZ family `F` with `l_n ≍ n^d`. -/
theorem wls_asymptotically_optimal {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ)
    (F : MZFamily d) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcard : ∀ {n : ℕ}, 1 ≤ n →
      1 ≤ F.l n ∧ c₁ * (n : ℝ) ^ d ≤ (F.l n : ℝ) ∧ (F.l n : ℝ) ≤ c₂ * (n : ℝ) ^ d) :
    ∃ a₁ > 0, ∃ a₂ > 0, ∃ a₃ > 0, ∃ b₁ > 0, ∃ b₂ > 0,
      ∀ {n : ℕ} (hn : 1 ≤ n),
        a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseWlsError d σ F n ∧
        worstCaseWlsError d σ F n ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseLsQuadError d σ F hn ∧
        worstCaseLsQuadError d σ F hn ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        samplingNumber d (F.l n) σ ≤ worstCaseWlsError d σ F n ∧
        worstCaseWlsError d σ F n ≤ a₃ * samplingNumber d (F.l n) σ ∧
        optQuadError d (F.l n) σ ≤ worstCaseLsQuadError d σ F hn ∧
        worstCaseLsQuadError d σ F hn ≤ a₃ * optQuadError d (F.l n) σ ∧
        b₁ * (n : ℝ) ^ (-σ) ≤ (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ b₂ * (n : ℝ) ^ (-σ) := by
  obtain ⟨C, hC_pos, h_err⟩ := worstCase_errors_le_of_theorem_1_2 hd hσ
  obtain ⟨_, _, h12u⟩ := theorem_1_2_unitBall hd hσ
  obtain ⟨g_lo, hg_lo_pos, _, _, hg_bds⟩ := samplingNumber_bounds hd hσ
  obtain ⟨e_lo, he_lo_pos, _, _, he_bds⟩ := optQuadError_bounds hd hσ
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := lt_of_le_of_lt (by positivity) hσ
  have hσ0 : 0 ≤ σ := hσ_pos.le
  let M : ℝ := C * Real.sqrt (1 + F.condNumber ^ 2)
  have hM_pos : 0 < M := by positivity
  let a₁ : ℝ := min g_lo e_lo
  let a₂ : ℝ := M * c₂ ^ (σ / (d : ℝ))
  let a₃ : ℝ := max (a₂ / g_lo) (a₂ / e_lo)
  let b₁ : ℝ := c₂ ^ (-σ / (d : ℝ))
  let b₂ : ℝ := c₁ ^ (-σ / (d : ℝ))
  have ha₁_pos : 0 < a₁ := lt_min hg_lo_pos he_lo_pos
  have ha₂_pos : 0 < a₂ := mul_pos hM_pos (Real.rpow_pos_of_pos hc₂ _)
  have ha₃_pos : 0 < a₃ := lt_of_lt_of_le (div_pos ha₂_pos hg_lo_pos) (le_max_left _ _)
  have hb₁_pos : 0 < b₁ := Real.rpow_pos_of_pos hc₂ _
  have hb₂_pos : 0 < b₂ := Real.rpow_pos_of_pos hc₁ _
  refine ⟨a₁, ha₁_pos, a₂, ha₂_pos, a₃, ha₃_pos, b₁, hb₁_pos, b₂, hb₂_pos, fun {n} hn ↦ ?_⟩
  obtain ⟨hl1, h_lo_card, h_hi_card⟩ := hcard hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl_pos : (0 : ℝ) < F.l n := Nat.cast_pos.mpr (by omega)
  have h_err_n := h_err F hn
  have hwls_samp : samplingNumber d (F.l n) σ ≤ worstCaseWlsError d σ F n :=
    samplingNumber_le_worstCaseWlsError le_rfl fun _ hf ↦ (h12u F hn hf).1
  have hquad_opt : optQuadError d (F.l n) σ ≤ worstCaseLsQuadError d σ F hn :=
    optQuadError_le_worstCaseLsQuadError hn le_rfl fun _ hf ↦ (h12u F hn hf).2
  have hg_lo := (hg_bds hl1).1
  have he_lo := (he_bds hl1).1
  have hwls_lo : a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseWlsError d σ F n :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hl_pos.le _)).trans
      (hg_lo.trans hwls_samp)
  have hquad_lo : a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseLsQuadError d σ F hn :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hl_pos.le _)).trans
      (he_lo.trans hquad_opt)
  have hneg_exp : -σ / (d : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ0) hd_pos.le
  have hn_d_pow : (n : ℝ) ^ (-σ) ≤ c₂ ^ (σ / (d : ℝ)) * (F.l n : ℝ) ^ (-σ / (d : ℝ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos hl_pos h_hi_card hneg_exp
    have h_rhs_pow : (c₂ * (n : ℝ) ^ d) ^ (-σ / (d : ℝ)) =
        c₂ ^ (-σ / (d : ℝ)) * (n : ℝ) ^ (-σ) := by
      rw [Real.mul_rpow hc₂.le (pow_nonneg hn_pos.le d),
        ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le]
      congr 2
      field_simp [hd_pos.ne']
    rw [h_rhs_pow] at hr
    have h_inv_c₂ : (c₂ ^ (-σ / (d : ℝ)))⁻¹ = c₂ ^ (σ / (d : ℝ)) := by
      rw [neg_div, Real.rpow_neg hc₂.le, inv_inv]
    calc (n : ℝ) ^ (-σ)
        = (c₂ ^ (-σ / (d : ℝ)))⁻¹ * (c₂ ^ (-σ / (d : ℝ)) * (n : ℝ) ^ (-σ)) := by
          field_simp [(Real.rpow_pos_of_pos hc₂ _).ne']
      _ ≤ (c₂ ^ (-σ / (d : ℝ)))⁻¹ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (Real.rpow_nonneg hc₂.le _))
      _ = c₂ ^ (σ / (d : ℝ)) * (F.l n : ℝ) ^ (-σ / (d : ℝ)) := by rw [h_inv_c₂]
  have hwls_hi : worstCaseWlsError d σ F n ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) :=
    h_err_n.1.trans ((mul_le_mul_of_nonneg_left hn_d_pow hM_pos.le).trans_eq (by
      dsimp only [a₂]; ring))
  have hquad_hi : worstCaseLsQuadError d σ F hn ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) :=
    h_err_n.2.trans ((mul_le_mul_of_nonneg_left hn_d_pow hM_pos.le).trans_eq (by
      dsimp only [a₂]; ring))
  have hwls_opt : worstCaseWlsError d σ F n ≤ a₃ * samplingNumber d (F.l n) σ := by
    calc worstCaseWlsError d σ F n
        ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) := hwls_hi
      _ = (a₂ / g_lo) * (g_lo * (F.l n : ℝ) ^ (-σ / (d : ℝ))) := by
          field_simp [hg_lo_pos.ne']
      _ ≤ (a₂ / g_lo) * samplingNumber d (F.l n) σ :=
          mul_le_mul_of_nonneg_left hg_lo (div_nonneg ha₂_pos.le hg_lo_pos.le)
      _ ≤ a₃ * samplingNumber d (F.l n) σ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (samplingNumber_nonneg _ _ _)
  have hquad_opt_hi : worstCaseLsQuadError d σ F hn ≤ a₃ * optQuadError d (F.l n) σ := by
    calc worstCaseLsQuadError d σ F hn
        ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) := hquad_hi
      _ = (a₂ / e_lo) * (e_lo * (F.l n : ℝ) ^ (-σ / (d : ℝ))) := by
          field_simp [he_lo_pos.ne']
      _ ≤ (a₂ / e_lo) * optQuadError d (F.l n) σ :=
          mul_le_mul_of_nonneg_left he_lo (div_nonneg ha₂_pos.le he_lo_pos.le)
      _ ≤ a₃ * optQuadError d (F.l n) σ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (optQuadError_nonneg _ _ _)
  have h_l_lo : b₁ * (n : ℝ) ^ (-σ) ≤ (F.l n : ℝ) ^ (-σ / (d : ℝ)) := by
    have hr := Real.rpow_le_rpow_of_nonpos hl_pos h_hi_card hneg_exp
    refine le_trans (le_of_eq ?_) hr
    rw [Real.mul_rpow hc₂.le (pow_nonneg hn_pos.le d),
      ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le]
    dsimp only [b₁]; congr 2; field_simp [hd_pos.ne']
  have h_l_hi : (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ b₂ * (n : ℝ) ^ (-σ) := by
    have h_pos_c1n : 0 < c₁ * (n : ℝ) ^ d := mul_pos hc₁ (pow_pos hn_pos d)
    have hr := Real.rpow_le_rpow_of_nonpos h_pos_c1n h_lo_card hneg_exp
    refine hr.trans_eq ?_
    rw [Real.mul_rpow hc₁.le (pow_nonneg hn_pos.le d),
      ← Real.rpow_natCast (n : ℝ) d, ← Real.rpow_mul hn_pos.le]
    dsimp only [b₂]; congr 2; field_simp [hd_pos.ne']
  exact ⟨hwls_lo, hwls_hi, hquad_lo, hquad_hi, hwls_samp, hwls_opt, hquad_opt, hquad_opt_hi,
    h_l_lo, h_l_hi⟩

/-- Non-vacuity witness for `wls_asymptotically_optimal` instantiated on the unconditional
MZ family from `exists_mzFamily_card_asymptotic`. -/
theorem wls_asymptotically_optimal_nonempty {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ F : MZFamily d, ∃ a₁ > 0, ∃ a₂ > 0, ∃ a₃ > 0, ∃ b₁ > 0, ∃ b₂ > 0,
      ∀ {n : ℕ} (hn : 1 ≤ n),
        a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseWlsError d σ F n ∧
        worstCaseWlsError d σ F n ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        a₁ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ worstCaseLsQuadError d σ F hn ∧
        worstCaseLsQuadError d σ F hn ≤ a₂ * (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        samplingNumber d (F.l n) σ ≤ worstCaseWlsError d σ F n ∧
        worstCaseWlsError d σ F n ≤ a₃ * samplingNumber d (F.l n) σ ∧
        optQuadError d (F.l n) σ ≤ worstCaseLsQuadError d σ F hn ∧
        worstCaseLsQuadError d σ F hn ≤ a₃ * optQuadError d (F.l n) σ ∧
        b₁ * (n : ℝ) ^ (-σ) ≤ (F.l n : ℝ) ^ (-σ / (d : ℝ)) ∧
        (F.l n : ℝ) ^ (-σ / (d : ℝ)) ≤ b₂ * (n : ℝ) ^ (-σ) := by
  obtain ⟨F, c₁, hc₁, c₂, hc₂, _, _, hcard⟩ := exists_mzFamily_card_asymptotic hd
  exact ⟨F, wls_asymptotically_optimal hd hσ F hc₁ hc₂ hcard⟩

end Papers.arxiv_2101_03658
