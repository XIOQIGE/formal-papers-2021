module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard Bercu, Jérémie Bigot, Sébastien
   Gadat, Emilia Siviero, "A stochastic Gauss-Newton algorithm for regularized semi-discrete
   optimal transport", arXiv:2107.05291, https://arxiv.org/abs/2107.05291. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05291.AlmostSureRates

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spectral Asymptotic Covariance, Lyapunov Stability, and Contraction Decay

Spectral and deterministic product-decay infrastructure for Theorem `theo:anVn`, Lyapunov equation
`\eqref{eq:Lyap}`, and stability condition `\eqref{eq:stabcond}` in
*A stochastic Gauss-Newton algorithm for regularized semi-discrete optimal transport*
(`arXiv:2107.05291`):

1. **Asymptotic covariance `sgnAsympCov` (`Σ_ε(v*)`), Lyapunov equation `\eqref{eq:Lyap}`, and
   stability `\eqref{eq:stabcond}`**: explicit CFC diagonalization of `P_J` and `(2 Γ - P_J)⁻` in
   the eigenbasis of `Γ = gammaMatrix G H`, proof of the algebraic Lyapunov identity
   `(1/2 P_J - G⁻ H) Σ + Σ (1/2 P_J - G⁻ H)ᵀ = -(G⁻ G G⁻)`, Loewner stability
   `1/2 • P_J ≤ Γ`, and eigenvalue lower bound `1 ≤ μ` for `G⁻ H` on `vJOrth J`.
2. **Product contraction matrix `pMat Γ k n` (`P_k^n`) and `\eqref{eq:ubnormPn0}`**: exact
   functional-calculus expression for `∏_{i=k+1}^n (P_J - i⁻¹ Γ)` and spectral-radius decay
   `‖(pMat Γ k n).toEuclideanLin v‖ ≤ κ ((k + 1) / (n + 1)) ^ ρ ‖v‖`.
3. **Asymptotic variance sum (`\eqref{eq:prclt4}`) and Cesàro weight lemma**: scalar recurrence
   `v_{n+1} - c_* = a_n (v_n - c_*) + O(n⁻²)`, convergence
   `∑_{k=1}^n (n / k²) ‖P_k^n u‖² → ⟪u, (2 Γ - P_J)⁻ u⟫`, and weighted Cesàro decay for
   `o(1)` sequences.

## Source correspondence

* Section 3.3 (`\eqref{eq:anVn}`, `\eqref{eq:Lyap}`, `\eqref{eq:stabcond}`) and Section 6.3
  (`subsec:an-conv-proof`) of `arXiv:2107.05291`.
-/

@[expose] public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_05291

/-! ### 1. Spectral Calculus, Lyapunov Equation (`\eqref{eq:Lyap}`), and Stability -/

section LyapunovAndSpectral

/-- Asymptotic covariance matrix `Σ_ε(v*) = G_*^{-1/2} (2 Γ_* - P_J)^- G_*^{-1/2}`
appearing in `\eqref{eq:anVn}`. -/
noncomputable def sgnAsympCov {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) :
    Matrix (Fin J) (Fin J) ℝ :=
  CFC.sqrt G.covariancePseudoInverse *
    (2 • gammaMatrix G H - projJ J).covariancePseudoInverse *
    CFC.sqrt G.covariancePseudoInverse

theorem sgnAsympCov_def {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) :
    sgnAsympCov G H =
      CFC.sqrt G.covariancePseudoInverse *
        (2 • gammaMatrix G H - projJ J).covariancePseudoInverse *
        CFC.sqrt G.covariancePseudoInverse := rfl

theorem sgnAsympCov_isHermitian {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) :
    (sgnAsympCov G H).IsHermitian :=
  isHermitian_sqrt_mul_mul_sqrt G.covariancePseudoInverse
    (posSemidef_covariancePseudoInverse _).isHermitian

theorem sgnAsympCov_posSemidef {J : ℕ} (G H : Matrix (Fin J) (Fin J) ℝ) :
    (sgnAsympCov G H).PosSemidef := by
  have hS : (CFC.sqrt G.covariancePseudoInverse).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [sgnAsympCov_def]
  simpa only [hS.eq] using
    (posSemidef_covariancePseudoInverse _).conjTranspose_mul_mul_same
      (CFC.sqrt G.covariancePseudoInverse)

theorem sgnAsympCov_mulVec_vJ {J : ℕ} {G : Matrix (Fin J) (Fin J) ℝ} (H : Matrix (Fin J) (Fin J) ℝ)
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) :
    (sgnAsympCov G H).mulVec (vJ J).ofLp = 0 := by
  rw [sgnAsympCov_def, ← Matrix.mulVec_mulVec,
    cfc_sqrt_covariancePseudoInverse_mulVec_vJ hG hGv, Matrix.mulVec_zero]

private lemma toEuclideanLin_eigenvectorBasis_apply {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.IsHermitian) (i : Fin J) :
    Γ.toEuclideanLin (hΓ.eigenvectorBasis i) = (hΓ.eigenvalues i) • hΓ.eigenvectorBasis i := by
  ext k
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrFun (hΓ.mulVec_eigenvectorBasis i) k

private lemma cfc_isHermitian_real {J : ℕ} (A : Matrix (Fin J) (Fin J) ℝ) (f : ℝ → ℝ) :
    (cfc f A).IsHermitian :=
  IsSelfAdjoint.isHermitian IsSelfAdjoint.cfc

private lemma toEuclideanLin_cfc_eigenvectorBasis {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.IsHermitian) (f : ℝ → ℝ) (i : Fin J) :
    (cfc f Γ).toEuclideanLin (hΓ.eigenvectorBasis i) =
      (f (hΓ.eigenvalues i)) • hΓ.eigenvectorBasis i :=
  hΓ.toEuclideanLin_cfc_apply_of_apply_eq_smul f (toEuclideanLin_eigenvectorBasis_apply hΓ i)

private lemma matrix_eq_of_eigenvectorBasis {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.IsHermitian) {A B : Matrix (Fin J) (Fin J) ℝ}
    (h : ∀ i : Fin J,
      A.toEuclideanLin (hΓ.eigenvectorBasis i) = B.toEuclideanLin (hΓ.eigenvectorBasis i)) :
    A = B := by
  apply Matrix.toEuclideanLin.injective
  exact hΓ.eigenvectorBasis.toBasis.ext h

lemma eigenbasis_orth_or_eq_zero {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) (i : Fin J) :
    (hΓ.eigenvalues i = 0 ∧ (projJ J).toEuclideanLin (hΓ.eigenvectorBasis i) = 0) ∨
      (orthLambdaMin Γ ≤ hΓ.eigenvalues i ∧
        (projJ J).toEuclideanLin (hΓ.eigenvectorBasis i) = hΓ.eigenvectorBasis i) := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hΓpos
  have hJ : 0 < J := by omega
  set e := hΓ.eigenvectorBasis i
  set μ := hΓ.eigenvalues i
  have he_eig : Γ.toEuclideanLin e = μ • e := toEuclideanLin_eigenvectorBasis_apply hΓ i
  by_cases hμ0 : μ = 0
  · left
    refine ⟨hμ0, ?_⟩
    set w := (projJ J).toEuclideanLin e
    have hw_orth : w ∈ vJOrth J := projJ_mem_vJOrth hJ e
    have hw_eig : Γ.toEuclideanLin w = 0 := by
      calc Γ.toEuclideanLin ((projJ J).toEuclideanLin e)
          = (Γ * projJ J).toEuclideanLin e := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = Γ.toEuclideanLin e := by rw [mul_projJ_eq_self_of_mulVec_vJ hΓv]
        _ = 0 := by rw [he_eig, hμ0, zero_smul]
    have hray := orthLambdaMin_mul_norm_sq_le Γ hw_orth
    rw [hw_eig, inner_zero_right] at hray
    have hw0 : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hw0 (sq_nonneg _)))
  · right
    have hvJ0 : Γ.toEuclideanLin (vJ J) = 0 :=
      (mulVec_vJ_eq_zero_iff_toEuclideanLin Γ).mp hΓv
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓ
    have hinner0 : ⟪vJ J, e⟫_ℝ = 0 := by
      have h1 : μ * ⟪vJ J, e⟫_ℝ = 0 := by
        calc μ * ⟪vJ J, e⟫_ℝ = ⟪vJ J, μ • e⟫_ℝ := by rw [inner_smul_right]
          _ = ⟪vJ J, Γ.toEuclideanLin e⟫_ℝ := by rw [he_eig]
          _ = ⟪Γ.toEuclideanLin (vJ J), e⟫_ℝ := (hsym (vJ J) e).symm
          _ = 0 := by rw [hvJ0, inner_zero_left]
      exact (mul_eq_zero.mp h1).resolve_left hμ0
    have he_orth : e ∈ vJOrth J := (mem_vJOrth_iff_inner e).mpr hinner0
    have he1 : ‖e‖ = 1 := hΓ.eigenvectorBasis.orthonormal.1 i
    have hproj_e : (projJ J).toEuclideanLin e = e := (projJ_mulVec_eq_self_iff hJ e).mpr he_orth
    have hray := orthLambdaMin_mul_norm_sq_le Γ he_orth
    rw [he_eig, he1, one_pow, mul_one, inner_smul_right, real_inner_self_eq_norm_sq, he1, one_pow,
      mul_one] at hray
    exact ⟨hray, hproj_e⟩

lemma projJ_eq_cfc_indicator {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) :
    projJ J = cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else 1) Γ := by
  refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
  rw [toEuclideanLin_cfc_eigenvectorBasis hΓ]
  rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos i with ⟨h0, hp0⟩ | ⟨hge, hp1⟩
  · simp [h0, hp0]
  · have hne : hΓ.eigenvalues i ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
    simp [hne, hp1]

lemma two_smul_gamma_sub_projJ_eq_cfc {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) :
    2 • Γ - projJ J = cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else 2 * lam - 1) Γ := by
  refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
  rw [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_eigenvectorBasis_apply hΓ, toEuclideanLin_cfc_eigenvectorBasis hΓ]
  rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos i with ⟨h0, hp0⟩ | ⟨hge, hp1⟩
  · simp [h0, hp0]
  · have hne : hΓ.eigenvalues i ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
    simp only [hp1, hne, ite_false]
    rw [← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    nth_rw 2 [← one_smul ℝ (hΓ.eigenvectorBasis i)]
    rw [← sub_smul]
    norm_num

theorem two_smul_gamma_sub_projJ_posSemidef {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ}
    (hΓ : Γ.IsHermitian) (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓ_ge : 1 / 2 ≤ orthLambdaMin Γ) :
    (2 • Γ - projJ J).PosSemidef := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos (lt_of_lt_of_le (by norm_num) hΓ_ge)
  have hJ : 0 < J := by omega
  have hloew : (1 / 2 : ℝ) • projJ J ≤ Γ := by
    have h1 := orthLambdaMin_smul_projJ_le hΓ hΓv
    have h2 : (1 / 2 : ℝ) • projJ J ≤ orthLambdaMin Γ • projJ J := by
      rw [Matrix.le_iff, ← sub_smul]
      exact (posSemidef_projJ hJ).smul (sub_nonneg.mpr hΓ_ge)
    exact h2.trans h1
  rw [Matrix.le_iff] at hloew
  have heq : 2 • Γ - projJ J = (2 : ℝ) • (Γ - (1 / 2 : ℝ) • projJ J) := by
    rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  rw [heq]
  exact hloew.smul zero_le_two

theorem two_smul_gamma_sub_projJ_covariancePseudoInverse_eq_cfc {J : ℕ}
    {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian) (hΓv : Γ.mulVec (vJ J).ofLp = 0)
    (hΓ_gt : 1 / 2 < orthLambdaMin Γ) :
    (2 • Γ - projJ J).covariancePseudoInverse =
      cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else (2 * lam - 1)⁻¹) Γ := by
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  set A := 2 • Γ - projJ J
  set D := cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else (2 * lam - 1)⁻¹) Γ
  have hA_psd : A.PosSemidef := two_smul_gamma_sub_projJ_posSemidef hΓ hΓv hΓ_gt.le
  have hA_cfc : A = cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else 2 * lam - 1) Γ :=
    two_smul_gamma_sub_projJ_eq_cfc hΓ hΓv hΓpos
  have hAD : A * D = projJ J := by
    refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
    have he1 : (A * D).toEuclideanLin (hΓ.eigenvectorBasis i) =
        A.toEuclideanLin (D.toEuclideanLin (hΓ.eigenvectorBasis i)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [he1, projJ_eq_cfc_indicator hΓ hΓv hΓpos, hA_cfc]
    simp only [D]
    rw [toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
      toEuclideanLin_cfc_eigenvectorBasis hΓ, smul_smul]
    rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos i with ⟨h0, _⟩ | ⟨hge, _⟩
    · simp [h0]
    · have hne : hΓ.eigenvalues i ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
      have hpos : 0 < 2 * hΓ.eigenvalues i - 1 := by linarith
      simp [hne, inv_mul_cancel₀ hpos.ne']
  have hDA : D * A = projJ J := by
    refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
    have he1 : (D * A).toEuclideanLin (hΓ.eigenvectorBasis i) =
        D.toEuclideanLin (A.toEuclideanLin (hΓ.eigenvectorBasis i)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [he1, projJ_eq_cfc_indicator hΓ hΓv hΓpos, hA_cfc]
    simp only [D]
    rw [toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
      toEuclideanLin_cfc_eigenvectorBasis hΓ, smul_smul]
    rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos i with ⟨h0, _⟩ | ⟨hge, _⟩
    · simp [h0]
    · have hne : hΓ.eigenvalues i ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
      have hpos : 0 < 2 * hΓ.eigenvalues i - 1 := by linarith
      simp [hne, mul_inv_cancel₀ hpos.ne']
  have hPA : projJ J * A = A := by
    refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
    have he1 : (projJ J * A).toEuclideanLin (hΓ.eigenvectorBasis i) =
        (projJ J).toEuclideanLin (A.toEuclideanLin (hΓ.eigenvectorBasis i)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [he1, hA_cfc, projJ_eq_cfc_indicator hΓ hΓv hΓpos]
    rw [toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
      smul_smul]
    by_cases h0 : hΓ.eigenvalues i = 0 <;> simp [h0]
  have hPD : projJ J * D = D := by
    refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
    have he1 : (projJ J * D).toEuclideanLin (hΓ.eigenvectorBasis i) =
        (projJ J).toEuclideanLin (D.toEuclideanLin (hΓ.eigenvectorBasis i)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [he1, projJ_eq_cfc_indicator hΓ hΓv hΓpos]
    simp only [D]
    rw [toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
      smul_smul]
    by_cases h0 : hΓ.eigenvalues i = 0 <;> simp [h0]
  refine (eq_covariancePseudoInverse_of_penrose hA_psd ?_ ?_ ?_ ?_).symm
  · rw [hAD, hPA]
  · rw [hDA, hPD]
  · rw [hAD]; exact isHermitian_projJ
  · rw [hDA]; exact isHermitian_projJ

/-- **Lyapunov equation (`\eqref{eq:Lyap}`)**: with `A = G⁻` and `Σ = sgnAsympCov G H`,
`(1/2 P_J - A H) Σ + Σ (1/2 P_J - A H)ᵀ = -(A G A)`. -/
theorem lyapunov_sgnAsympCov {J : ℕ} {G H : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGpos : 0 < orthLambdaMin G)
    (hH : H.IsHermitian) (hΓ_gt : 1 / 2 < orthLambdaMin (gammaMatrix G H)) :
    let A := G.covariancePseudoInverse
    let Sig := sgnAsympCov G H
    ((1 / 2 : ℝ) • projJ J - A * H) * Sig + Sig * ((1 / 2 : ℝ) • projJ J - A * H)ᵀ =
      -(A * G * A) := by
  dsimp only
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hGpos
  set A := G.covariancePseudoInverse
  set Γ := gammaMatrix G H
  set S := CFC.sqrt A
  set M := (2 • Γ - projJ J).covariancePseudoInverse
  set Sig := sgnAsympCov G H
  have hΓ_herm : Γ.IsHermitian := gammaMatrix_isHermitian G hH
  have hΓv : Γ.mulVec (vJ J).ofLp = 0 := gammaMatrix_mulVec_vJ H hG.isHermitian hGv
  have hA_psd : A.PosSemidef := posSemidef_covariancePseudoInverse G
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA_psd.nonneg
  have hSP : S * projJ J = S := cfc_sqrt_covariancePseudoInverse_mul_projJ hG.isHermitian hGv
  have hPS : projJ J * S = S := projJ_mul_cfc_sqrt_covariancePseudoInverse hG.isHermitian hGv
  have hM_eq : (2 • Γ - projJ J) * M = projJ J := by
    have hM_cfc := two_smul_gamma_sub_projJ_covariancePseudoInverse_eq_cfc hΓ_herm hΓv hΓ_gt
    have hA_cfc := two_smul_gamma_sub_projJ_eq_cfc hΓ_herm hΓv (lt_trans (by norm_num) hΓ_gt)
    refine matrix_eq_of_eigenvectorBasis hΓ_herm fun i ↦ ?_
    have he1 : ((2 • Γ - projJ J) * M).toEuclideanLin (hΓ_herm.eigenvectorBasis i) =
        (2 • Γ - projJ J).toEuclideanLin (M.toEuclideanLin (hΓ_herm.eigenvectorBasis i)) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    rw [he1, hA_cfc, projJ_eq_cfc_indicator hΓ_herm hΓv (lt_trans (by norm_num) hΓ_gt)]
    simp only [M]
    rw [hM_cfc, toEuclideanLin_cfc_eigenvectorBasis hΓ_herm, map_smul,
      toEuclideanLin_cfc_eigenvectorBasis hΓ_herm, toEuclideanLin_cfc_eigenvectorBasis hΓ_herm,
      smul_smul]
    rcases eigenbasis_orth_or_eq_zero hΓ_herm hΓv (lt_trans (by norm_num) hΓ_gt) i with
      ⟨h0, _⟩ | ⟨hge, _⟩
    · simp [h0]
    · have hne : hΓ_herm.eigenvalues i ≠ 0 := (lt_of_lt_of_le (by linarith) hge).ne'
      have hpos : 0 < 2 * hΓ_herm.eigenvalues i - 1 := by linarith
      simp [hne, inv_mul_cancel₀ hpos.ne']
  have hSGS : S * G * S = projJ J := by
    have hScomm : S * G = G * S := by
      have hsqrt : S = cfc Real.sqrt A := by
        simp only [S]
        rw [CFC.sqrt_eq_real_sqrt (a := A) (ha := hA_psd.nonneg), cfcₙ_eq_cfc]
      rw [hsqrt]
      exact hA_psd.isHermitian.cfc_mul_eq_mul_cfc hA_psd.isHermitian
        (commute_covariancePseudoInverse G).symm.eq Real.sqrt
    calc S * G * S = G * S * S := by rw [hScomm]
      _ = G * (S * S) := Matrix.mul_assoc G S S
      _ = G * A := by rw [hSS]
      _ = projJ J := mul_covariancePseudoInverse_eq_projJ_of_pos hJ2 hG hGv hGpos
  have hAGA : A * G * A = A := by
    calc A * G * A = (S * S) * G * (S * S) := by rw [hSS]
      _ = S * (S * G * S) * S := by simp only [Matrix.mul_assoc]
      _ = S * projJ J * S := by rw [hSGS]
      _ = S * S := by rw [hSP]
      _ = A := hSS
  have hLeft : ((1 / 2 : ℝ) • projJ J - A * H) * Sig = (-(1 / 2 : ℝ)) • A := by
    have hstep1 : ((1 / 2 : ℝ) • projJ J - A * H) * S = S * ((1 / 2 : ℝ) • projJ J - Γ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hPS, hSP, ← hSS]
      simp only [Matrix.mul_assoc, Γ, gammaMatrix_def, S, A]
    have hstep2 : (1 / 2 : ℝ) • projJ J - Γ = (-(1 / 2 : ℝ)) • (2 • Γ - projJ J) := by
      rw [smul_sub, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
      norm_num
      abel
    have hSig_eq : Sig = S * (M * S) := by
      dsimp only [Sig, sgnAsympCov_def]
      rw [Matrix.mul_assoc]
    calc ((1 / 2 : ℝ) • projJ J - A * H) * Sig
        = (((1 / 2 : ℝ) • projJ J - A * H) * S) * M * S := by
          rw [hSig_eq]; simp only [Matrix.mul_assoc]
      _ = (S * ((1 / 2 : ℝ) • projJ J - Γ)) * M * S := by rw [hstep1]
      _ = (-(1 / 2 : ℝ)) • (S * ((2 • Γ - projJ J) * M) * S) := by
          rw [hstep2, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc S _ M]
      _ = (-(1 / 2 : ℝ)) • (S * projJ J * S) := by rw [hM_eq]
      _ = (-(1 / 2 : ℝ)) • A := by rw [hSP, hSS]
  have hRight : Sig * ((1 / 2 : ℝ) • projJ J - A * H)ᵀ = (-(1 / 2 : ℝ)) • A := by
    have hSigtr : Sigᵀ = Sig := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, (sgnAsympCov_isHermitian G H).eq]
    have hAtr : Aᵀ = A := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hA_psd.isHermitian.eq]
    calc Sig * ((1 / 2 : ℝ) • projJ J - A * H)ᵀ
        = (((1 / 2 : ℝ) • projJ J - A * H) * Sig)ᵀ := by rw [Matrix.transpose_mul, hSigtr]
      _ = ((-(1 / 2 : ℝ)) • A)ᵀ := by rw [hLeft]
      _ = (-(1 / 2 : ℝ)) • A := by rw [Matrix.transpose_smul, hAtr]
  rw [hLeft, hRight, hAGA, ← add_smul]
  norm_num

/-- Symmetrized stability condition (`\eqref{eq:stabcond}`): `1/2 • P_J ≤ Γ` when
`1/2 ≤ orthLambdaMin Γ`. -/
theorem half_projJ_le_gammaMatrix {J : ℕ} {G H : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.IsHermitian) (hGv : G.mulVec (vJ J).ofLp = 0) (hH : H.IsHermitian)
    (hΓ_ge : 1 / 2 ≤ orthLambdaMin (gammaMatrix G H)) :
    (1 / 2 : ℝ) • projJ J ≤ gammaMatrix G H := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos (lt_of_lt_of_le (by norm_num) hΓ_ge)
  have hJ : 0 < J := by omega
  have hΓ_herm := gammaMatrix_isHermitian G hH
  have hΓv := gammaMatrix_mulVec_vJ H hG hGv
  have hloew := orthLambdaMin_smul_projJ_le hΓ_herm hΓv
  have hsmul : (1 / 2 : ℝ) • projJ J ≤ orthLambdaMin (gammaMatrix G H) • projJ J := by
    rw [Matrix.le_iff, ← sub_smul]
    exact (posSemidef_projJ hJ).smul (sub_nonneg.mpr hΓ_ge)
  exact hsmul.trans hloew

/-- Deterministic scalar stability condition (`\eqref{eq:stabcond}` for `A = s⁻¹ • 1`): when
`s / 2 ≤ orthLambdaMin H` (and `H` is Hermitian killing `v_J`), `1/2 • P_J ≤ (s⁻¹ • 1) * H`. -/
theorem inv_smul_hess_stability {J : ℕ} {H : Matrix (Fin J) (Fin J) ℝ} (hH : H.IsHermitian)
    (hHv : H.mulVec (vJ J).ofLp = 0) {s : ℝ} (hs : 0 < s) (hs_le : s / 2 ≤ orthLambdaMin H) :
    (1 / 2 : ℝ) • projJ J ≤ (s⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)) * H := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos (lt_of_lt_of_le (by positivity) hs_le)
  have hJ : 0 < J := by omega
  have hloew := orthLambdaMin_smul_projJ_le hH hHv
  have h1 : (1 / 2 : ℝ) ≤ s⁻¹ * orthLambdaMin H := by
    rw [← div_eq_inv_mul, le_div_iff₀ hs]; linarith
  have h2 : (1 / 2 : ℝ) • projJ J ≤ (s⁻¹ * orthLambdaMin H) • projJ J := by
    rw [Matrix.le_iff, ← sub_smul]
    exact (posSemidef_projJ hJ).smul (sub_nonneg.mpr h1)
  have h3 : (s⁻¹ * orthLambdaMin H) • projJ J ≤ (s⁻¹ • (1 : Matrix (Fin J) (Fin J) ℝ)) * H := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    rw [Matrix.le_iff] at hloew ⊢
    have heq : s⁻¹ • H - (s⁻¹ * orthLambdaMin H) • projJ J =
        s⁻¹ • (H - orthLambdaMin H • projJ J) := by
      rw [smul_sub, smul_smul]
    rw [heq]; exact hloew.smul (inv_pos.mpr hs).le
  exact h2.trans h3

/-- Eigenvalue stability property of `G⁻ * H` (`\eqref{eq:stabcond}`): if `G ≤ H` (`0 <
orthLambdaMin G`), every eigenvector `v ∈ vJOrth J` of `G⁻ * H` has eigenvalue `≥ 1 > 1/2`. -/
theorem eigenvalue_pinv_G_mul_H_ge_one {J : ℕ} (hJ : 2 ≤ J) {G H : Matrix (Fin J) (Fin J) ℝ}
    (hG : G.PosSemidef) (hGv : G.mulVec (vJ J).ofLp = 0) (hGH : G ≤ H)
    (hGpos : 0 < orthLambdaMin G) {v : EuclideanSpace ℝ (Fin J)} (hv : v ∈ vJOrth J)
    (hv0 : v ≠ 0) {μ : ℝ} (heig : (G.covariancePseudoInverse * H).toEuclideanLin v = μ • v) :
    1 ≤ μ := by
  have hJpos : 0 < J := by omega
  set S1 := CFC.sqrt G
  set S2 := CFC.sqrt G.covariancePseudoInverse
  set w := S1.toEuclideanLin v
  have hw_orth : w ∈ vJOrth J := by
    refine (projJ_mulVec_eq_self_iff hJpos _).mp ?_
    calc (projJ J).toEuclideanLin (S1.toEuclideanLin v)
        = (projJ J * S1).toEuclideanLin v := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = S1.toEuclideanLin v := by rw [projJ_mul_cfc_sqrt hG hGv]
  have hw_nz : w ≠ 0 := by
    intro h0
    have hv' : (projJ J).toEuclideanLin v = 0 := by
      calc (projJ J).toEuclideanLin v
          = (S2 * S1).toEuclideanLin v := by
            rw [cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG hGv hGpos]
        _ = S2.toEuclideanLin (S1.toEuclideanLin v) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
        _ = 0 := by rw [show S1.toEuclideanLin v = w from rfl, h0, map_zero]
    rw [(projJ_mulVec_eq_self_iff hJpos v).mpr hv] at hv'
    exact hv0 hv'
  have hΓ_eig : (gammaMatrix G H).toEuclideanLin w = μ • w := by
    have hmul : gammaMatrix G H * S1 = S2 * H * projJ J := by
      calc gammaMatrix G H * S1
          = (S2 * H * S2) * S1 := by rw [gammaMatrix_def]
        _ = S2 * H * (S2 * S1) := by simp only [Matrix.mul_assoc]
        _ = S2 * H * projJ J := by
            rw [cfc_sqrt_covariancePseudoInverse_mul_cfc_sqrt hG hGv hGpos]
    have hPv : (projJ J).toEuclideanLin v = v := (projJ_mulVec_eq_self_iff hJpos v).mpr hv
    have hmul2 : S2 * H = S1 * (G.covariancePseudoInverse * H) := by
      rw [← Matrix.mul_assoc, cfc_sqrt_mul_covariancePseudoInverse hG hGv hGpos]
    calc (gammaMatrix G H).toEuclideanLin w
        = (gammaMatrix G H * S1).toEuclideanLin v := by
          simp [w, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (S2 * H * projJ J).toEuclideanLin v := by rw [hmul]
      _ = (S2 * H).toEuclideanLin ((projJ J).toEuclideanLin v) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = (S1 * (G.covariancePseudoInverse * H)).toEuclideanLin v := by rw [hPv, hmul2]
      _ = S1.toEuclideanLin ((G.covariancePseudoInverse * H).toEuclideanLin v) := by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      _ = S1.toEuclideanLin (μ • v) := by rw [heig]
      _ = μ • w := map_smul _ _ _
  have hΓ_ge1 := one_le_orthLambdaMin_gammaMatrix hJ hG hGv hGH hGpos
  have hray := orthLambdaMin_mul_norm_sq_le (gammaMatrix G H) hw_orth
  rw [hΓ_eig, inner_smul_right, real_inner_self_eq_norm_sq] at hray
  have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_nz)
  have hle : orthLambdaMin (gammaMatrix G H) ≤ μ := by nlinarith
  exact hΓ_ge1.trans hle

end LyapunovAndSpectral

/-! ### 2. Linearization Contraction Product `pMat` (`P_k^n`) and `\eqref{eq:ubnormPn0}` -/

section ProductDecay

/-- One-step linearization matrix `P_J - n⁻¹ Γ` (`\eqref{eq:decVhatn3}`). -/
noncomputable def fMat {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ) (n : ℕ) :
    Matrix (Fin J) (Fin J) ℝ :=
  projJ J - (n : ℝ)⁻¹ • Γ

/-- Product linearization matrix `P_k^n = ∏_{i=k+1}^n (P_J - i⁻¹ Γ)` (`\eqref{eq:defPkn}`),
represented directly in the functional calculus of `Γ`. -/
noncomputable def pMat {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ) (k n : ℕ) :
    Matrix (Fin J) (Fin J) ℝ :=
  cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else ∏ i ∈ Finset.Ioc k n, (1 - lam / (i : ℝ))) Γ

theorem fMat_def {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ) (n : ℕ) :
    fMat Γ n = projJ J - (n : ℝ)⁻¹ • Γ := rfl

theorem pMat_def {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ) (k n : ℕ) :
    pMat Γ k n =
      cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else ∏ i ∈ Finset.Ioc k n, (1 - lam / (i : ℝ)))
        Γ :=
  rfl

theorem pMat_isHermitian {J : ℕ} (Γ : Matrix (Fin J) (Fin J) ℝ) (k n : ℕ) :
    (pMat Γ k n).IsHermitian :=
  cfc_isHermitian_real Γ _

theorem pMat_self {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) (n : ℕ) :
    pMat Γ n n = projJ J := by
  rw [pMat_def, projJ_eq_cfc_indicator hΓ hΓv hΓpos]
  simp only [Finset.Ioc_self, Finset.prod_empty]

theorem fMat_eq_cfc {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) (n : ℕ) :
    fMat Γ n = cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else 1 - lam / (n : ℝ)) Γ := by
  refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
  rw [fMat_def, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    projJ_eq_cfc_indicator hΓ hΓv hΓpos, toEuclideanLin_cfc_eigenvectorBasis hΓ,
    toEuclideanLin_eigenvectorBasis_apply hΓ, toEuclideanLin_cfc_eigenvectorBasis hΓ]
  by_cases h0 : hΓ.eigenvalues i = 0
  · simp [h0]
  · simp only [h0, ite_false, one_smul]
    rw [sub_smul, div_eq_inv_mul, mul_comm, smul_smul]
    simp [one_smul, mul_comm]

theorem fMat_mul_pMat {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) {k n : ℕ} (hkn : k ≤ n) :
    fMat Γ (n + 1) * pMat Γ k n = pMat Γ k (n + 1) := by
  refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
  have he1 : (fMat Γ (n + 1) * pMat Γ k n).toEuclideanLin (hΓ.eigenvectorBasis i) =
      (fMat Γ (n + 1)).toEuclideanLin ((pMat Γ k n).toEuclideanLin (hΓ.eigenvectorBasis i)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [he1, fMat_eq_cfc hΓ hΓv hΓpos (n + 1), pMat_def, pMat_def,
    toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
    toEuclideanLin_cfc_eigenvectorBasis hΓ, smul_smul]
  by_cases h0 : hΓ.eigenvalues i = 0
  · simp [h0]
  · simp only [h0, ite_false]
    have hIoc : Finset.Ioc k (n + 1) = insert (n + 1) (Finset.Ioc k n) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    have hmem : n + 1 ∉ Finset.Ioc k n := by simp
    rw [hIoc, Finset.prod_insert hmem]
    push_cast
    rw [mul_comm]

theorem projJ_mul_pMat {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) (k n : ℕ) :
    projJ J * pMat Γ k n = pMat Γ k n := by
  refine matrix_eq_of_eigenvectorBasis hΓ fun i ↦ ?_
  have he1 : (projJ J * pMat Γ k n).toEuclideanLin (hΓ.eigenvectorBasis i) =
      (projJ J).toEuclideanLin ((pMat Γ k n).toEuclideanLin (hΓ.eigenvectorBasis i)) := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  rw [he1, projJ_eq_cfc_indicator hΓ hΓv hΓpos, pMat_def,
    toEuclideanLin_cfc_eigenvectorBasis hΓ, map_smul, toEuclideanLin_cfc_eigenvectorBasis hΓ,
    smul_smul]
  by_cases h0 : hΓ.eigenvalues i = 0 <;> simp [h0]

theorem pMat_mul_projJ {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓpos : 0 < orthLambdaMin Γ) (k n : ℕ) :
    pMat Γ k n * projJ J = pMat Γ k n := by
  have ht := congrArg Matrix.transpose (projJ_mul_pMat hΓ hΓv hΓpos k n)
  rw [Matrix.transpose_mul, projJ_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
    (pMat_isHermitian Γ k n).eq] at ht
  exact ht

private lemma one_sub_mul_le_ratio_rpow {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    1 - ρ * t ≤ (1 + t) ^ (-ρ) := by
  let g : ℝ → ℝ := fun s ↦ (1 + s) ^ (-ρ) - (1 - ρ * s)
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) fun s hs ↦ ?_
    · have hs1 : 1 + s ≠ 0 := by linarith [Set.mem_Ici.mp hs]
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-ρ)) ((-ρ) * (1 + s) ^ (-ρ - 1)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).rpow_const (p := -ρ) (Or.inl hs1)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - ρ * x) (-ρ) s := by
        simpa using ((hasDerivAt_id s).const_mul ρ).const_sub 1
      exact (h1.sub h2).continuousAt.continuousWithinAt
    · have hs1 : 1 + s ≠ 0 := by linarith [interior_subset hs |>.out]
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-ρ)) ((-ρ) * (1 + s) ^ (-ρ - 1)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).rpow_const (p := -ρ) (Or.inl hs1)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - ρ * x) (-ρ) s := by
        simpa using ((hasDerivAt_id s).const_mul ρ).const_sub 1
      exact (h1.sub h2).differentiableAt.differentiableWithinAt
    · have hs0 : 0 ≤ s := (interior_subset hs : s ∈ Set.Ici 0)
      have hs1 : 1 + s ≠ 0 := by linarith
      have h1 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-ρ)) ((-ρ) * (1 + s) ^ (-ρ - 1)) s := by
        simpa using ((hasDerivAt_id s).const_add 1).rpow_const (p := -ρ) (Or.inl hs1)
      have h2 : HasDerivAt (fun x : ℝ ↦ 1 - ρ * x) (-ρ) s := by
        simpa using ((hasDerivAt_id s).const_mul ρ).const_sub 1
      have hg_d : HasDerivAt g ((-ρ) * (1 + s) ^ (-ρ - 1) - (-ρ)) s := h1.sub h2
      rw [hg_d.deriv]
      have hpow_le : (1 + s) ^ (-ρ - 1) ≤ 1 := by
        calc (1 + s) ^ (-ρ - 1) ≤ (1 : ℝ) ^ (-ρ - 1) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith) (by linarith)
          _ = 1 := Real.one_rpow _
      nlinarith
  have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hg0 : g 0 = 0 := by simp [g]
  linarith [hg0]

private lemma one_sub_div_le_div_succ_rpow {ρ : ℝ} (hρ : 0 < ρ) {i : ℕ} (hi : 1 ≤ i) :
    1 - ρ / (i : ℝ) ≤ ((i : ℝ) / ((i : ℝ) + 1)) ^ ρ := by
  have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  have h1 := one_sub_mul_le_ratio_rpow hρ (inv_nonneg.mpr hi_pos.le)
  rw [← div_eq_mul_inv] at h1
  refine h1.trans_eq ?_
  have heq : 1 + (i : ℝ)⁻¹ = ((i : ℝ) / ((i : ℝ) + 1))⁻¹ := by
    field_simp [hi_pos.ne']
  rw [heq, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]

private lemma prod_Ioc_div_succ_rpow {a b : ℕ} (hab : a ≤ b) (ρ : ℝ) :
    ∏ i ∈ Finset.Ioc a b, ((i : ℝ) / ((i : ℝ) + 1)) ^ ρ =
      (((a : ℝ) + 1) / ((b : ℝ) + 1)) ^ ρ := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Ioc_self, Finset.prod_empty]
    rw [div_self (by positivity), Real.one_rpow]
  | succ k hak ih =>
    have hIoc : Finset.Ioc a (k + 1) = insert (k + 1) (Finset.Ioc a k) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
    have hmem : k + 1 ∉ Finset.Ioc a k := by simp
    rw [hIoc, Finset.prod_insert hmem, ih, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0), (by positivity : (k : ℝ) + 1 + 1 ≠ 0)]

private lemma abs_prod_one_sub_div_le {ρ M_eig : ℝ} (hρ : 0 < ρ) (hM0 : 0 ≤ M_eig) :
    ∃ κ > 0, ∀ μ : ℝ, ρ ≤ μ → μ ≤ M_eig → ∀ k n : ℕ, k ≤ n →
      |∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))| ≤
        κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by
  let K₀ : ℕ := Nat.ceil M_eig + 1
  have hM_lt_K0 : M_eig < (K₀ : ℝ) := by
    calc M_eig ≤ Nat.ceil M_eig := Nat.le_ceil M_eig
      _ < (Nat.ceil M_eig : ℝ) + 1 := lt_add_one _
      _ = (K₀ : ℝ) := by push_cast [K₀]; rfl
  let κ : ℝ := ((K₀ : ℝ) + 1) ^ ρ * (1 + M_eig) ^ K₀
  have hκ_pos : 0 < κ := by positivity
  have hκ_ge1 : 1 ≤ κ := by
    have h1 : (1 : ℝ) ≤ ((K₀ : ℝ) + 1) ^ ρ := Real.one_le_rpow (by linarith) hρ.le
    have h2 : (1 : ℝ) ≤ (1 + M_eig) ^ K₀ := one_le_pow₀ (by linarith)
    nlinarith
  refine ⟨κ, hκ_pos, fun μ hρμ hμM k n hkn ↦ ?_⟩
  have hsmall_bd : ∀ a b : ℕ, b ≤ K₀ →
      |∏ i ∈ Finset.Ioc a b, (1 - μ / (i : ℝ))| ≤ (1 + M_eig) ^ K₀ := fun a b hb ↦ by
    rw [Finset.abs_prod]
    calc ∏ i ∈ Finset.Ioc a b, |1 - μ / (i : ℝ)|
        ≤ ∏ _i ∈ Finset.Ioc a b, (1 + M_eig) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i hi ↦ ?_
          have hi1 : (1 : ℝ) ≤ i := by
            have hi0 : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le a) (Finset.mem_Ioc.mp hi).1
            exact_mod_cast Nat.succ_le_of_lt hi0
          have hμ_nn : 0 ≤ μ := hρ.le.trans hρμ
          have hdiv_le : μ / (i : ℝ) ≤ M_eig := (div_le_self hμ_nn hi1).trans hμM
          calc |1 - μ / (i : ℝ)| ≤ |1| + |μ / (i : ℝ)| := abs_sub _ _
            _ = 1 + μ / (i : ℝ) := by
                rw [abs_one, abs_of_nonneg (div_nonneg hμ_nn (by linarith))]
            _ ≤ 1 + M_eig := by linarith
      _ = (1 + M_eig) ^ (Finset.Ioc a b).card := Finset.prod_const _
      _ ≤ (1 + M_eig) ^ K₀ := by
          refine pow_le_pow_right₀ (by linarith) ?_
          calc (Finset.Ioc a b).card ≤ (Finset.Ioc 0 b).card :=
                Finset.card_le_card (fun i hi ↦ by
                  simp only [Finset.mem_Ioc] at hi ⊢
                  exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le a) hi.1, hi.2⟩)
            _ = b := by simp
            _ ≤ K₀ := hb
  have htail_bd : ∀ a b : ℕ, K₀ ≤ a → a ≤ b →
      |∏ i ∈ Finset.Ioc a b, (1 - μ / (i : ℝ))| ≤
        (((a : ℝ) + 1) / ((b : ℝ) + 1)) ^ ρ := fun a b hKa hab ↦ by
    have hnn : ∀ i ∈ Finset.Ioc a b, 0 ≤ 1 - μ / (i : ℝ) := fun i hi ↦ by
      have hi_gt : K₀ < i := lt_of_le_of_lt hKa (Finset.mem_Ioc.mp hi).1
      have hi_r : M_eig < (i : ℝ) := hM_lt_K0.trans (Nat.cast_lt.mpr hi_gt)
      have hi_pos : (0 : ℝ) < i := lt_of_le_of_lt hM0 hi_r
      exact sub_nonneg.mpr ((div_le_one hi_pos).mpr (hμM.trans hi_r.le))
    rw [abs_of_nonneg (Finset.prod_nonneg hnn)]
    calc ∏ i ∈ Finset.Ioc a b, (1 - μ / (i : ℝ))
        ≤ ∏ i ∈ Finset.Ioc a b, ((i : ℝ) / ((i : ℝ) + 1)) ^ ρ := by
          refine Finset.prod_le_prod₀ hnn fun i hi ↦ ?_
          have hi1 : 1 ≤ i :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) (Finset.mem_Ioc.mp hi).1)
          have hi_pos : (0 : ℝ) < i := Nat.cast_pos.mpr hi1
          have h1 : 1 - μ / (i : ℝ) ≤ 1 - ρ / (i : ℝ) := by
            have := div_le_div_of_nonneg_right hρμ hi_pos.le
            linarith
          exact h1.trans (one_sub_div_le_div_succ_rpow hρ hi1)
      _ = (((a : ℝ) + 1) / ((b : ℝ) + 1)) ^ ρ := prod_Ioc_div_succ_rpow hab ρ
  by_cases hnK : n ≤ K₀
  · have h1 := hsmall_bd k n hnK
    have hratio : (((K₀ : ℝ) + 1)⁻¹ : ℝ) ^ ρ ≤ (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by
      refine Real.rpow_le_rpow (by positivity) ?_ hρ.le
      rw [inv_eq_one_div]
      refine div_le_div₀ (by positivity) (by linarith) (by positivity)
        (by exact_mod_cast (by omega : n + 1 ≤ K₀ + 1))
    have hmul : 1 ≤ ((K₀ : ℝ) + 1) ^ ρ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by
      have hpos : (0 : ℝ) < ((K₀ : ℝ) + 1) ^ ρ := by positivity
      calc 1 = ((K₀ : ℝ) + 1) ^ ρ * (((K₀ : ℝ) + 1)⁻¹) ^ ρ := by
            rw [← Real.mul_rpow (by positivity) (by positivity),
              mul_inv_cancel₀ (by positivity), Real.one_rpow]
        _ ≤ ((K₀ : ℝ) + 1) ^ ρ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ :=
            mul_le_mul_of_nonneg_left hratio hpos.le
    calc |∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))|
        ≤ (1 + M_eig) ^ K₀ := h1
      _ ≤ ((K₀ : ℝ) + 1) ^ ρ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * (1 + M_eig) ^ K₀ := by
          calc (1 + M_eig) ^ K₀ = 1 * (1 + M_eig) ^ K₀ := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by dsimp only [κ]; ring
  · have hnK_gt : K₀ < n := lt_of_not_ge hnK
    by_cases hkK : K₀ ≤ k
    · calc |∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))|
          ≤ (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := htail_bd k n hkK hkn
        _ ≤ κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ :=
            le_mul_of_one_le_left (by positivity) hκ_ge1
    · have hkK_le : k ≤ K₀ := (lt_of_not_ge hkK).le
      have hsplit : Finset.Ioc k n = Finset.Ioc k K₀ ∪ Finset.Ioc K₀ n := by
        ext i; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Ioc k K₀) (Finset.Ioc K₀ n) :=
        Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
          simp only [Finset.mem_Ioc] at hi1 hi2; omega
      rw [hsplit, Finset.prod_union hdisj, abs_mul]
      have hratio : (((K₀ : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ ≤
          ((K₀ : ℝ) + 1) ^ ρ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hρ.le
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        calc ((K₀ : ℝ) + 1) / ((n : ℝ) + 1)
            = ((K₀ : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by ring
          _ ≤ ((K₀ : ℝ) + 1) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by gcongr
      calc |∏ i ∈ Finset.Ioc k K₀, (1 - μ / (i : ℝ))| *
              |∏ i ∈ Finset.Ioc K₀ n, (1 - μ / (i : ℝ))|
          ≤ (1 + M_eig) ^ K₀ * (((K₀ : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ :=
            mul_le_mul (hsmall_bd k K₀ le_rfl) (htail_bd K₀ n le_rfl hnK_gt.le)
              (abs_nonneg _) (by positivity)
        _ ≤ (1 + M_eig) ^ K₀ *
              (((K₀ : ℝ) + 1) ^ ρ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ := by dsimp only [κ]; ring

/-- **Operator decay `\eqref{eq:ubnormPn0}`**: for any `0 < ρ ≤ orthLambdaMin Γ`, there exists
`κ > 0` such that `‖(pMat Γ k n).toEuclideanLin v‖ ≤ κ ((k + 1) / (n + 1)) ^ ρ ‖v‖` for all
`k ≤ n` and `v`. -/
theorem norm_pMat_toEuclideanLin_le {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓ_psd : Γ.PosSemidef) (hΓpos : 0 < orthLambdaMin Γ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_le : ρ ≤ orthLambdaMin Γ) :
    ∃ κ > 0, ∀ k n : ℕ, k ≤ n → ∀ v : EuclideanSpace ℝ (Fin J),
      ‖(pMat Γ k n).toEuclideanLin v‖ ≤ κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * ‖v‖ := by
  have hJ2 : 2 ≤ J := two_le_of_orthLambdaMin_pos hΓpos
  have hJ : 0 < J := by omega
  have heig_nn : 0 ≤ eigMax Γ := eigMax_nonneg_of_posSemidef hJ hΓ_psd
  obtain ⟨κ, hκ0, hκ⟩ := abs_prod_one_sub_div_le (M_eig := eigMax Γ) hρ0 heig_nn
  refine ⟨κ, hκ0, fun k n hkn v ↦ ?_⟩
  set b := hΓ.eigenvectorBasis
  have heig_le_max : ∀ j : Fin J, hΓ.eigenvalues j ≤ eigMax Γ := fun j ↦ by
    have hj1 : ‖b j‖ = 1 := b.orthonormal.1 j
    have hray := rayleigh_le_eigMax Γ (b j)
    rw [toEuclideanLin_eigenvectorBasis_apply hΓ j, hj1, one_pow, mul_one, inner_smul_right,
      real_inner_self_eq_norm_sq, hj1, one_pow, mul_one] at hray
    exact hray
  let f : ℝ → ℝ := fun lam ↦
    if lam = 0 then (0 : ℝ) else ∏ i ∈ Finset.Ioc k n, (1 - lam / (i : ℝ))
  have hf_bd : ∀ j : Fin J, |f (hΓ.eigenvalues j)| ≤ κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ :=
    fun j ↦ by
      dsimp only [f]
      rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos j with ⟨h0, _⟩ | ⟨hge, _⟩
      · simp only [h0, ↓reduceIte, abs_zero]; positivity
      · have hne : hΓ.eigenvalues j ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
        simp only [hne, ite_false]
        exact hκ (hΓ.eigenvalues j) (hρ_le.trans hge) (heig_le_max j) k n hkn
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pMat_isHermitian Γ k n)
  have hcoeff : ∀ j : Fin J,
      ⟪b j, (pMat Γ k n).toEuclideanLin v⟫_ℝ = f (hΓ.eigenvalues j) * ⟪b j, v⟫_ℝ := fun j ↦ by
    rw [(hsym (b j) v).symm, pMat_def, toEuclideanLin_cfc_eigenvectorBasis hΓ _ j,
      inner_smul_left]
    dsimp only [f]
    split_ifs <;> simp [b]
  have hnorm_w : ‖(pMat Γ k n).toEuclideanLin v‖ ^ 2 =
      ∑ j : Fin J, (f (hΓ.eigenvalues j)) ^ 2 * ⟪b j, v⟫_ℝ ^ 2 := by
    rw [← b.repr.norm_map ((pMat Γ k n).toEuclideanLin v), EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply, hcoeff j, Real.norm_eq_abs, sq_abs, mul_pow]
  have hnorm_v : ‖v‖ ^ 2 = ∑ j : Fin J, ⟪b j, v⟫_ℝ ^ 2 := by
    rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hsq_le : ‖(pMat Γ k n).toEuclideanLin v‖ ^ 2 ≤
      (κ * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ ρ * ‖v‖) ^ 2 := by
    rw [mul_pow, hnorm_v, hnorm_w, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (f (hΓ.eigenvalues j))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf_bd j) 2
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

end ProductDecay

/-! ### 3. Asymptotic Variance Limit (`\eqref{eq:prclt4}`) and Cesàro Weight Lemma -/

section VarianceAndCesaro

/-- Exact 1D asymptotic variance recurrence: for every `μ > 1/2`,
`∑_{k=1}^n (n / k²) (∏_{i=k+1}^n (1 - μ/i))² → (2μ - 1)⁻¹`. -/
theorem scalar_prod_sq_sum_tendsto {μ : ℝ} (hμ : 1 / 2 < μ) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * (∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))) ^ 2)
      atTop (𝓝 ((2 * μ - 1)⁻¹)) := by
  let v : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n,
    ((n : ℝ) / (k : ℝ) ^ 2) * (∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))) ^ 2
  let cStar : ℝ := (2 * μ - 1)⁻¹
  have hden_pos : 0 < 2 * μ - 1 := by linarith
  have hcStar_nn : 0 ≤ cStar := (inv_pos.mpr hden_pos).le
  have hcStar_eq : (2 * μ - 1) * cStar = 1 := mul_inv_cancel₀ hden_pos.ne'
  let a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1 - μ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1))
  let r : ℕ → ℝ := fun n ↦ cStar * (1 - μ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1))
  have hv_rec : ∀ n : ℕ, 1 ≤ n → v (n + 1) = 1 / ((n : ℝ) + 1) + a n * v n := fun n hn1 ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem : n + 1 ∉ Finset.Icc 1 n := by simp
    dsimp only [v]
    rw [hIcc, Finset.sum_insert hmem]
    have htop : (((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) *
        (∏ i ∈ Finset.Ioc (n + 1) (n + 1), (1 - μ / (i : ℝ))) ^ 2 = 1 / ((n : ℝ) + 1) := by
      rw [Finset.Ioc_self, Finset.prod_empty, one_pow, mul_one]
      push_cast; field_simp [hnp1_pos.ne']
    have hbody : ∑ k ∈ Finset.Icc 1 n, (((n + 1 : ℕ) : ℝ) / (k : ℝ) ^ 2) *
          (∏ i ∈ Finset.Ioc k (n + 1), (1 - μ / (i : ℝ))) ^ 2 =
        a n * ∑ k ∈ Finset.Icc 1 n,
          ((n : ℝ) / (k : ℝ) ^ 2) * (∏ i ∈ Finset.Ioc k n, (1 - μ / (i : ℝ))) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hIoc : Finset.Ioc k (n + 1) = insert (n + 1) (Finset.Ioc k n) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Ioc]; omega
      have hmem_k : n + 1 ∉ Finset.Ioc k n := by simp
      rw [hIoc, Finset.prod_insert hmem_k, mul_pow]
      dsimp only [a]
      push_cast
      field_simp [hn_pos.ne', hnp1_pos.ne', hk_pos.ne']
    rw [htop, hbody]
  have hdiff_rec : ∀ n : ℕ, 1 ≤ n → v (n + 1) - cStar = a n * (v n - cStar) + r n :=
    fun n hn1 ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hv_rec n hn1]
      have hid : 1 / ((n : ℝ) + 1) + a n * cStar - cStar = r n := by
        dsimp only [a, r]
        have h1 : 1 - (2 * μ - 1) * cStar = 0 := by linarith [hcStar_eq]
        field_simp [hn_pos.ne', hnp1_pos.ne']
        linear_combination (n : ℝ) * h1
      linarith [hid]
  let u : ℕ → ℝ := fun n ↦ |v n - cStar|
  let α : ℕ → ℝ := fun n ↦ (2 * μ - 1) / (2 * ((n : ℝ) + 1))
  let γ : ℕ → ℝ := fun n ↦ if n = 0 then 0 else r n
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ abs_nonneg _
  have hα_nn : ∀ n, 0 ≤ α n := fun n ↦ by dsimp only [α]; positivity
  have hγ_nn : ∀ n, 0 ≤ γ n := fun n ↦ by
    dsimp only [γ]; split_ifs with h0
    · exact le_rfl
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      dsimp only [r]; positivity
  have hα_eq : α = polyStepSize ((2 * μ - 1) / 2) 1 1 := by
    ext n
    have hnp1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [α]
    rw [polyStepSize_apply, Real.rpow_one]
    field_simp [hnp1]
  have hα_ns : ¬ Summable α := by
    rw [hα_eq]
    exact (isRobbinsMonroStepSize_polyStepSize_one (half_pos hden_pos) one_pos).not_summable
  have hα_le : ∀ᶠ n in atTop, α n ≤ 1 := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((2 * μ - 1) / 2)
    refine eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩
    dsimp only [α]
    rw [div_le_one (by positivity)]
    have hlt : (2 * μ - 1) / 2 < (n : ℝ) + 1 :=
      hN₁.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    linarith
  have hγ_sum : Summable γ := by
    refine (summable_nat_add_iff 1).mp ?_
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr one_lt_two).congr fun n ↦ by norm_cast
    have h2_shift : Summable (fun n : ℕ ↦ ((↑(n + 1) : ℝ) ^ 2)⁻¹) :=
      (summable_nat_add_iff 1).mpr h2
    have hmaj := Summable.mul_left (cStar * (1 - μ) ^ 2) h2_shift
    refine Summable.of_nonneg_of_le (fun n ↦ hγ_nn (n + 1)) (fun n ↦ ?_) hmaj
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    dsimp only [γ, r]
    rw [ite_eq_right (Nat.succ_ne_zero n), ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    push_cast; nlinarith
  have hrec_ev : ∀ᶠ n in atTop, u (n + 1) ≤ (1 - α n) * u n + α n * 0 + γ n := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((1 - μ) ^ 2 / ((2 * μ - 1) / 2))
    refine eventually_atTop.mpr ⟨max N₁ 1, fun n hn ↦ ?_⟩
    have hnN : N₁ ≤ n := (le_max_left N₁ 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have han_nn : 0 ≤ a n := by dsimp only [a]; positivity
    have hγn_eq : γ n = r n := ite_eq_right (Nat.ne_of_gt hn1)
    have hr_nn : 0 ≤ r n := by dsimp only [r]; positivity
    have htri : u (n + 1) ≤ a n * u n + γ n := by
      dsimp only [u]
      rw [hdiff_rec n hn1, hγn_eq]
      calc |a n * (v n - cStar) + r n| ≤ |a n * (v n - cStar)| + |r n| := abs_add_le _ _
        _ = a n * |v n - cStar| + r n := by
            rw [abs_mul, abs_of_nonneg han_nn, abs_of_nonneg hr_nn]
    have ha_le : a n ≤ 1 - α n := by
      have h1 : (1 - μ) ^ 2 / (n : ℝ) ≤ (2 * μ - 1) / 2 := by
        have hlt : (1 - μ) ^ 2 / ((2 * μ - 1) / 2) < (n : ℝ) :=
          hN₁.trans_le (Nat.cast_le.mpr hnN)
        have hmul := (div_lt_iff₀ (half_pos hden_pos)).mp hlt
        exact (div_le_iff₀ hn_pos).mpr (by nlinarith)
      have h2 : (1 - μ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) ≤ α n := by
        calc (1 - μ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1))
            = ((1 - μ) ^ 2 / (n : ℝ)) / ((n : ℝ) + 1) := by field_simp [hn_pos.ne', hnp1_pos.ne']
          _ ≤ ((2 * μ - 1) / 2) / ((n : ℝ) + 1) :=
              div_le_div_of_nonneg_right h1 hnp1_pos.le
          _ = α n := by dsimp only [α]; field_simp [hnp1_pos.ne']
      have ha_split : a n = 1 - (2 * μ - 1) / ((n : ℝ) + 1) +
          (1 - μ) ^ 2 / ((n : ℝ) * ((n : ℝ) + 1)) := by
        dsimp only [a]; field_simp [hn_pos.ne', hnp1_pos.ne']; ring
      have hα2 : 2 * α n = (2 * μ - 1) / ((n : ℝ) + 1) := by
        dsimp only [α]; field_simp [hnp1_pos.ne']
      linarith [ha_split, h2, hα2]
    calc u (n + 1) ≤ a n * u n + γ n := htri
      _ ≤ (1 - α n) * u n + α n * 0 + γ n := by
          rw [mul_zero, add_zero]
          exact add_le_add (mul_le_mul_of_nonneg_right ha_le (hu_nn n)) le_rfl
  have hu_lim := tendsto_zero_of_contraction_perturbation hu_nn hα_nn hγ_nn hα_ns hα_le
    tendsto_const_nhds hγ_sum hrec_ev
  rw [Metric.tendsto_atTop] at hu_lim ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hu_lim δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  simpa only [u, Real.dist_eq, sub_zero, abs_abs] using hN n hn

/-- **Asymptotic variance sum (`\eqref{eq:prclt4}`)**: for any `u`,
`∑_{k=1}^n (n / k²) ‖(pMat Γ k n).toEuclideanLin u‖² → ⟪u, (2 Γ - P_J)⁻ u⟫`. -/
theorem sum_Icc_pMat_norm_sq_tendsto {J : ℕ} {Γ : Matrix (Fin J) (Fin J) ℝ} (hΓ : Γ.IsHermitian)
    (hΓv : Γ.mulVec (vJ J).ofLp = 0) (hΓ_gt : 1 / 2 < orthLambdaMin Γ)
    (u : EuclideanSpace ℝ (Fin J)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * ‖(pMat Γ k n).toEuclideanLin u‖ ^ 2)
      atTop (𝓝 ⟪u, (2 • Γ - projJ J).covariancePseudoInverse.toEuclideanLin u⟫_ℝ) := by
  have hΓpos : 0 < orthLambdaMin Γ := lt_trans (by norm_num) hΓ_gt
  set b := hΓ.eigenvectorBasis
  set D := (2 • Γ - projJ J).covariancePseudoInverse
  have hD_cfc : D = cfc (fun lam : ℝ ↦ if lam = 0 then (0 : ℝ) else (2 * lam - 1)⁻¹) Γ :=
    two_smul_gamma_sub_projJ_covariancePseudoInverse_eq_cfc hΓ hΓv hΓ_gt
  have hquad_u : ⟪u, D.toEuclideanLin u⟫_ℝ = ∑ j : Fin J,
      (if hΓ.eigenvalues j = 0 then (0 : ℝ) else (2 * hΓ.eigenvalues j - 1)⁻¹) *
        ⟪b j, u⟫_ℝ ^ 2 := by
    rw [← b.repr.inner_map_map u (D.toEuclideanLin u), PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hD_sym := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (posSemidef_covariancePseudoInverse (2 • Γ - projJ J)).isHermitian
    rw [(hD_sym (b j) u).symm, show (2 • Γ - projJ J).covariancePseudoInverse = D from rfl,
      hD_cfc, toEuclideanLin_cfc_eigenvectorBasis hΓ _ j, inner_smul_left]
    dsimp only [b]
    simp only [starRingEnd_apply, star_trivial]
    split_ifs <;> ring
  have hterm_eq : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n,
      ((n : ℝ) / (k : ℝ) ^ 2) * ‖(pMat Γ k n).toEuclideanLin u‖ ^ 2 =
      ∑ j : Fin J, (∑ k ∈ Finset.Icc 1 n, ((n : ℝ) / (k : ℝ) ^ 2) *
        (if hΓ.eigenvalues j = 0 then (0 : ℝ)
         else ∏ i ∈ Finset.Ioc k n, (1 - hΓ.eigenvalues j / (i : ℝ))) ^ 2) *
        ⟪b j, u⟫_ℝ ^ 2 := fun n ↦ by
    have hkn : ∀ k : ℕ, ‖(pMat Γ k n).toEuclideanLin u‖ ^ 2 = ∑ j : Fin J,
        (if hΓ.eigenvalues j = 0 then (0 : ℝ)
         else ∏ i ∈ Finset.Ioc k n, (1 - hΓ.eigenvalues j / (i : ℝ))) ^ 2 * ⟪b j, u⟫_ℝ ^ 2 :=
      fun k ↦ by
        rw [← b.repr.norm_map ((pMat Γ k n).toEuclideanLin u), EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (pMat_isHermitian Γ k n)
        rw [b.repr_apply_apply, (hsym (b j) u).symm, pMat_def,
          toEuclideanLin_cfc_eigenvectorBasis hΓ, inner_smul_left]
        simp only [Real.norm_eq_abs, sq_abs, mul_pow]
        split_ifs <;> simp [b]
    simp_rw [hkn, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad_u]
  simp_rw [hterm_eq]
  refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  refine Tendsto.mul_const (⟪b j, u⟫_ℝ ^ 2) ?_
  rcases eigenbasis_orth_or_eq_zero hΓ hΓv hΓpos j with ⟨h0, _⟩ | ⟨hge, _⟩
  · simp [h0]
  · have hne : hΓ.eigenvalues j ≠ 0 := (lt_of_lt_of_le hΓpos hge).ne'
    have hμ_gt : 1 / 2 < hΓ.eigenvalues j := lt_of_lt_of_le hΓ_gt hge
    simp only [hne, ite_false]
    exact scalar_prod_sq_sum_tendsto hμ_gt

private lemma sum_Icc_weight_rpow_bdd {ρ : ℝ} (hρ0 : 1 / 2 < ρ) (hρ1 : ρ < 1) :
    ∃ B > 0, ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) ≤ B := by
  let q : ℝ := 2 * ρ - 1
  have hq0 : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hpow_sum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * ρ - 2) ≤
      q⁻¹ * (n : ℝ) ^ q := fun n ↦ by
    have hmvt : ∀ k : ℕ, 1 ≤ k →
        q * (k : ℝ) ^ (q - 1) ≤ (k : ℝ) ^ q - ((k : ℝ) - 1) ^ q := fun k hk1 ↦ by
      have hk_r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ q) (Set.Icc ((k : ℝ) - 1) k) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hq0.le).continuousOn
      have hdiff : ∀ x ∈ Set.Ioo ((k : ℝ) - 1) k,
          HasDerivAt (fun t : ℝ ↦ t ^ q) (q * x ^ (q - 1)) x := fun x hx ↦ by
        have hx0 : x ≠ 0 := by linarith [hx.1]
        exact Real.hasDerivAt_rpow_const (Or.inl hx0)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ q)
        (fun x ↦ q * x ^ (q - 1)) (by linarith) hcont hdiff
      have hξ_pos : 0 < ξ := by linarith [hξ.1]
      have hξ_le : ξ ≤ (k : ℝ) := hξ.2.le
      have hle_pow : (k : ℝ) ^ (q - 1) ≤ ξ ^ (q - 1) :=
        Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le (by linarith [hq1])
      have hmul : q * (k : ℝ) ^ (q - 1) ≤ q * ξ ^ (q - 1) :=
        mul_le_mul_of_nonneg_left hle_pow hq0.le
      have heq_sub : ((k : ℝ) - ((k : ℝ) - 1)) = 1 := by ring
      rw [heq_sub, div_one] at hslope
      linarith [hmul, hslope]
    have htele : ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ q - ((k : ℝ) - 1) ^ q) = (n : ℝ) ^ q := by
      induction n with
      | zero => simp [Real.zero_rpow hq0.ne']
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), ih]
        push_cast
        rw [add_sub_cancel_right]
        ring
    have hsum_le : q * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * ρ - 2) ≤ (n : ℝ) ^ q := by
      rw [Finset.mul_sum, ← htele]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      simpa only [show q - 1 = 2 * ρ - 2 by dsimp only [q]; ring] using hmvt k hk1
    exact (le_inv_mul_iff₀ hq0).mpr hsum_le
  let B : ℝ := 2 ^ (2 * ρ) * q⁻¹
  refine ⟨B, by positivity, fun n hn1 ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc ∑ k ∈ Finset.Icc 1 n,
          ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ)
      ≤ ∑ k ∈ Finset.Icc 1 n,
          ((2 ^ (2 * ρ) * (n : ℝ)) / ((n : ℝ) + 1) ^ (2 * ρ)) * (k : ℝ) ^ (2 * ρ - 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hk_r1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hk_2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by linarith
        have hpow_le : ((k : ℝ) + 1) ^ (2 * ρ) ≤ (2 * (k : ℝ)) ^ (2 * ρ) :=
          Real.rpow_le_rpow (by positivity) hk_2 (by linarith)
        rw [Real.mul_rpow (by norm_num) hk_pos.le] at hpow_le
        rw [Real.div_rpow (by positivity) hnp1_pos.le]
        have hpow_eq : (k : ℝ) ^ (2 * ρ) / (k : ℝ) ^ 2 = (k : ℝ) ^ (2 * ρ - 2) := by
          rw [Real.rpow_sub hk_pos, Real.rpow_two]
        calc ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) ^ (2 * ρ) / ((n : ℝ) + 1) ^ (2 * ρ))
            ≤ ((n : ℝ) / (k : ℝ) ^ 2) * ((2 ^ (2 * ρ) * (k : ℝ) ^ (2 * ρ)) /
                ((n : ℝ) + 1) ^ (2 * ρ)) := by gcongr
          _ = ((2 ^ (2 * ρ) * (n : ℝ)) / ((n : ℝ) + 1) ^ (2 * ρ)) *
                ((k : ℝ) ^ (2 * ρ) / (k : ℝ) ^ 2) := by ring
          _ = _ := by rw [hpow_eq]
    _ = ((2 ^ (2 * ρ) * (n : ℝ)) / ((n : ℝ) + 1) ^ (2 * ρ)) *
          ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (2 * ρ - 2) := by rw [← Finset.mul_sum]
    _ ≤ ((2 ^ (2 * ρ) * (n : ℝ)) / ((n : ℝ) + 1) ^ (2 * ρ)) * (q⁻¹ * (n : ℝ) ^ q) :=
        mul_le_mul_of_nonneg_left (hpow_sum n) (by positivity)
    _ ≤ ((2 ^ (2 * ρ) * ((n : ℝ) + 1)) / ((n : ℝ) + 1) ^ (2 * ρ)) *
          (q⁻¹ * ((n : ℝ) + 1) ^ q) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · gcongr; linarith
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn_pos.le (by linarith) hq0.le)
            (inv_nonneg.mpr hq0.le)
    _ = B := by
        have h1 : ((n : ℝ) + 1) ^ (2 * ρ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ q := by
          have hexp : 2 * ρ = 1 + q := by dsimp only [q]; ring
          rw [hexp, Real.rpow_add hnp1_pos, Real.rpow_one]
        rw [h1]
        dsimp only [B]
        field_simp [hnp1_pos.ne', (Real.rpow_pos_of_pos hnp1_pos q).ne']

/-- Weighted Cesàro decay: if `1/2 < ρ < 1`, `0 ≤ d k`, and `d k → 0`, then
`∑_{k=1}^n (n / k²) ((k + 1) / (n + 1))^(2ρ) d k → 0`. -/
theorem tendsto_sum_Icc_weight_mul_zero {ρ : ℝ} (hρ0 : 1 / 2 < ρ) (hρ1 : ρ < 1)
    {d : ℕ → ℝ} (hd_nn : ∀ k, 0 ≤ d k) (hd_lim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k)
      atTop (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := sum_Icc_weight_rpow_bdd hρ0 hρ1
  rw [Metric.tendsto_atTop]
  intro η hη
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (hd_lim.eventually (gt_mem_nhds (by positivity : 0 < η / (2 * B))))
  let D_pre : ℝ := ((Finset.range (K + 1)).image d).max'
    (Finset.Nonempty.image ⟨0, Finset.mem_range.mpr (Nat.succ_pos K)⟩ d)
  have hD_nn : 0 ≤ D_pre :=
    (hd_nn 0).trans (Finset.le_max' _ (d 0) (Finset.mem_image_of_mem d
      (Finset.mem_range.mpr (Nat.succ_pos K))))
  have hpow_zero : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - 2 * ρ)) atTop (𝓝 0) := by
    have hneg : 0 < -(1 - 2 * ρ) := by linarith
    have ht := (tendsto_rpow_neg_atTop hneg).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [Function.comp_def, neg_neg] using ht
  let C_pre : ℝ := (K : ℝ) * (((K : ℝ) + 1) ^ (2 * ρ) * D_pre)
  have hC_zero : Tendsto (fun n : ℕ ↦ C_pre * ((n : ℝ) + 1) ^ (1 - 2 * ρ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hpow_zero.const_mul C_pre
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hC_zero.eventually (gt_mem_nhds (half_pos hη)))
  refine ⟨max (max K 1) N₁, fun n hn ↦ ?_⟩
  have hnK : K ≤ n := (le_max_left K 1).trans ((le_max_left _ N₁).trans hn)
  have hn1 : 1 ≤ n := (le_max_right K 1).trans ((le_max_left _ N₁).trans hn)
  have hnN1 : N₁ ≤ n := (le_max_right _ N₁).trans hn
  have hnp1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Icc 1 n,
      ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k :=
    Finset.sum_nonneg fun k _ ↦ by positivity [hd_nn k]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]
  have hsplit : ∑ k ∈ Finset.Icc 1 n,
      ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k =
      (∑ k ∈ Finset.Icc 1 n with k < K,
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k) +
      (∑ k ∈ Finset.Icc 1 n with ¬ k < K,
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (· < K) _).symm
  have hhead : ∑ k ∈ Finset.Icc 1 n with k < K,
      ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k < η / 2 := by
    have hsub : (Finset.Icc 1 n).filter (· < K) ⊆ Finset.range K := fun k hk ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    have hterm : ∀ k ∈ (Finset.Icc 1 n).filter (· < K),
        ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ≤
          (((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * ((n : ℝ) + 1) ^ (1 - 2 * ρ) := fun k hk ↦ by
      have hk_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      have hk1 : 1 ≤ k := hk_mem.1
      have hklt : k < K := (Finset.mem_filter.mp hk).2
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_r1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast (by nlinarith : 1 ≤ k ^ 2)
      have hdk : d k ≤ D_pre := Finset.le_max' _ (d k)
        (Finset.mem_image_of_mem d (Finset.mem_range.mpr (by omega)))
      have hk_pow : ((k : ℝ) + 1) ^ (2 * ρ) ≤ ((K : ℝ) + 1) ^ (2 * ρ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ K + 1))
          (by linarith)
      have hn_le : (n : ℝ) / (k : ℝ) ^ 2 ≤ (n : ℝ) + 1 := by
        calc (n : ℝ) / (k : ℝ) ^ 2 ≤ (n : ℝ) / 1 := by gcongr
          _ = n := div_one _
          _ ≤ (n : ℝ) + 1 := by linarith
      have hrp : ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (2 * ρ))⁻¹ = ((n : ℝ) + 1) ^ (1 - 2 * ρ) := by
        rw [Real.rpow_sub hnp1_pos, Real.rpow_one, div_eq_mul_inv]
      calc ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k
          = ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) ^ (2 * ρ) * (((n : ℝ) + 1) ^ (2 * ρ))⁻¹) *
              d k := by rw [Real.div_rpow (by positivity) hnp1_pos.le]; simp_rw [div_eq_mul_inv]
        _ ≤ ((n : ℝ) + 1) * (((K : ℝ) + 1) ^ (2 * ρ) * (((n : ℝ) + 1) ^ (2 * ρ))⁻¹) * D_pre :=
            mul_le_mul (mul_le_mul hn_le (mul_le_mul_of_nonneg_right hk_pow (by positivity))
              (by positivity) (by positivity)) hdk (hd_nn k) (by positivity)
        _ = (((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * (((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (2 * ρ))⁻¹) := by
            ring
        _ = (((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * ((n : ℝ) + 1) ^ (1 - 2 * ρ) := by rw [hrp]
    calc ∑ k ∈ (Finset.Icc 1 n).filter (· < K),
            ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k
        ≤ ∑ _k ∈ (Finset.Icc 1 n).filter (· < K),
            ((((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * ((n : ℝ) + 1) ^ (1 - 2 * ρ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc 1 n).filter (· < K)).card •
            ((((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * ((n : ℝ) + 1) ^ (1 - 2 * ρ)) := Finset.sum_const _
      _ ≤ (K : ℝ) * ((((K : ℝ) + 1) ^ (2 * ρ) * D_pre) * ((n : ℝ) + 1) ^ (1 - 2 * ρ)) := by
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range K)
      _ = C_pre * ((n : ℝ) + 1) ^ (1 - 2 * ρ) := by dsimp only [C_pre]; ring
      _ < η / 2 := hN₁ n hnN1
  have htail : ∑ k ∈ Finset.Icc 1 n with ¬ k < K,
      ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k ≤ η / 2 := by
    calc ∑ k ∈ Finset.Icc 1 n with ¬ k < K,
            ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * d k
        ≤ ∑ k ∈ Finset.Icc 1 n with ¬ k < K,
            ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) *
              (η / (2 * B)) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK : K ≤ k := Nat.le_of_not_lt (Finset.mem_filter.mp hk).2
          exact mul_le_mul_of_nonneg_left (hK k hkK).le (by positivity)
      _ ≤ ∑ k ∈ Finset.Icc 1 n,
            ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ) * (η / (2 * B)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = (∑ k ∈ Finset.Icc 1 n,
            ((n : ℝ) / (k : ℝ) ^ 2) * (((k : ℝ) + 1) / ((n : ℝ) + 1)) ^ (2 * ρ)) *
            (η / (2 * B)) := by rw [← Finset.sum_mul]
      _ ≤ B * (η / (2 * B)) := mul_le_mul_of_nonneg_right (hB n hn1) (by positivity)
      _ = η / 2 := by field_simp [hB0.ne']
  linarith [hsplit, hhead, htail]

end VarianceAndCesaro

end Papers.arxiv_2107_05291
