module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.VCycleDefs
public import Mathlib.Analysis.Matrix.Spectrum

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Napov–Notay V-Cycle Convergence Bound and Finest-Level Numerator Counterexample

Formalization of Napov–Notay Corollary 3.1 (`\label{eq:bound_notay_pi}`) and the 3-level
counterexample to the finest-level numerator typo in `file.tex` line 235 from Section 2.2 (lines
230–246) of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean
axioms.

## Main declarations

* `hermitianOpNorm_mgmIterMatrix_le`: Napov–Notay Corollary 3.1 operator-norm bound
  $\| \mathrm{MGM}_0 \|_{A_0} \le 1 - \delta$ and $1 - \delta < 1$.
* `spectralRadius_mgmIterMatrix_le`: Napov–Notay Corollary 3.1 spectral-radius bound
  $\rho(\mathrm{MGM}_0) \le 1 - \delta < 1$ over $\mathbb{C}$.
* `vCycleCounterexampleGrid`, `exists_counterexample_vcycle_finest_numerator`: 3-level
  `Fin 3 → Fin 2 → Fin 1` counterexample to the finest-level numerator typo at `file.tex` line 235.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 2.2 (lines 230–246):
* `\label{eq:bound_notay_pi}` (lines 231–246): `hermitianOpNorm_mgmIterMatrix_le`,
  `spectralRadius_mgmIterMatrix_le`, `exists_counterexample_vcycle_finest_numerator`.

## Formalization notes

* Line 235 (`\label{sect:two_grid}`): the numerator inside $\min_\ell$ writes
  $\rho(\mathrm{TGM}(A_{n_0}, V_{n_0}^\nu, V_{n_0}^\nu, P_{n_0,k_0}))$ at the fixed finest level
  $0$ instead of $\rho(\mathrm{TGM}(A_{n_\ell}, V_{n_\ell}^\nu, V_{n_\ell}^\nu, P_{n_\ell,k_\ell}))$
  at level $\ell$; disproved on a 3-level hierarchy
  (`exists_counterexample_vcycle_finest_numerator`).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder
  Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Napov–Notay Corollary 3.1 Inductive Loewner and Norm Bounds -/

section NapovNotayTheory
variable {𝕜 : Type*} [RCLike 𝕜]

private lemma loewner_conj_le {I J : Type*} [Fintype I] [Finite J]
    {A B : Matrix I I 𝕜} (hab : A ≤ B) (C : Matrix I J 𝕜) :
    Cᴴ * A * C ≤ Cᴴ * B * C := by
  have := Fintype.ofFinite J
  rw [Matrix.le_iff] at hab ⊢
  have hdiff : Cᴴ * B * C - Cᴴ * A * C = Cᴴ * (B - A) * C := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact hab.conjTranspose_mul_mul_same C

private lemma loewner_smul_le_smul_self {I : Type*} {A : Matrix I I 𝕜} (hA : 0 ≤ A) {a b : ℝ}
    (hab : a ≤ b) : ((a : ℝ) : 𝕜) • A ≤ ((b : ℝ) : 𝕜) • A := by
  rw [Matrix.le_iff, ← sub_smul]
  have hsub : ((b : ℝ) : 𝕜) - ((a : ℝ) : 𝕜) = ((b - a : ℝ) : 𝕜) := by push_cast; ring
  rw [hsub, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  exact (Matrix.nonneg_iff_posSemidef.mp hA).smul (sub_nonneg.mpr hab)

private lemma napov_notay_aux_loewner {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜)
    {σ τ : ℕ → ℝ} {δ : ℝ} (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hA_pd : ∀ ℓ < L, (A ℓ).PosDef) (hP_inj : ∀ ℓ < L, Function.Injective (P ℓ).mulVec)
    (hP_ne : ∀ ℓ < L, P ℓ ≠ 0) (hSA : ∀ ℓ < L, A ℓ * V ℓ = (V ℓ)ᴴ * A ℓ)
    (hV_lt : ∀ ℓ < L, hermitianOpNorm (A ℓ) (V ℓ ^ ν) < 1)
    (hTGM : ∀ ℓ < L, hermitianOpNorm (A ℓ) (tgmIterMatrix (A ℓ) (V ℓ) ν (V ℓ) ν (P ℓ)) ≤ σ ℓ)
    (hσ_lt : ∀ ℓ < L, σ ℓ < 1)
    (hPi : ∀ ℓ < L, hermitianOpNorm (A ℓ * (1 - V ℓ ^ (2 * ν))⁻¹)
      (galerkinProjector (A ℓ) (P ℓ)) ^ 2 ≤ τ ℓ)
    (hτ_pos : ∀ ℓ < L, 0 < τ ℓ) (hδ_pos : 0 < δ) (hδ_le : ∀ ℓ < L, δ ≤ (1 - σ ℓ) / τ ℓ) :
    ∀ rem ℓ : ℕ, rem + ℓ ≤ L → ℓ < L →
      0 ≤ CFC.sqrt (A ℓ) * mgmIterMatrixAux A V ν P rem ℓ * (CFC.sqrt (A ℓ))⁻¹ ∧
      CFC.sqrt (A ℓ) * mgmIterMatrixAux A V ν P rem ℓ * (CFC.sqrt (A ℓ))⁻¹ ≤
        ((1 - δ : ℝ) : 𝕜) • (1 : Matrix (n ℓ) (n ℓ) 𝕜)
  | 0, ℓ, _, hℓL => by
      simp only [mgmIterMatrixAux, Matrix.mul_zero, Matrix.zero_mul]
      have h1_nn : (0 : Matrix (n ℓ) (n ℓ) 𝕜) ≤ 1 := by
        rw [Matrix.le_iff, sub_zero]; exact Matrix.PosSemidef.one
      have hσ0 : 0 ≤ σ ℓ := (hermitianOpNorm_nonneg (A ℓ) _).trans (hTGM ℓ hℓL)
      have hδ1 : δ ≤ 1 := by
        have hPi1 : 1 ≤ τ ℓ := by
          have hH_pd := posDef_one_sub_sq_of_isHermitian
            (isHermitian_sqrt_conj_of_posDef (hA_pd ℓ hℓL)
              (isHermitian_pow_of_mul_eq_conjTranspose_mul (hSA ℓ hℓL) ν))
            (by simpa only [hermitianOpNorm_def] using hV_lt ℓ hℓL)
          have hQ_idem := sqrt_mul_galerkinProjector_mul_inv_mul_self (hA_pd ℓ hℓL) (hP_inj ℓ hℓL)
          have hQ_ne : CFC.sqrt (A ℓ) * galerkinProjector (A ℓ) (P ℓ) * (CFC.sqrt (A ℓ))⁻¹ ≠ 0 := by
            intro h0
            have h1 := hermitianOpNorm_galerkinProjector_eq_one (hA_pd ℓ hℓL) (hP_inj ℓ hℓL)
              (hP_ne ℓ hℓL)
            rw [hermitianOpNorm_def, h0, norm_zero] at h1; norm_num at h1
          let SH := CFC.sqrt (1 - (CFC.sqrt (A ℓ) * V ℓ ^ ν * (CFC.sqrt (A ℓ))⁻¹) ^ 2)
          let Q := CFC.sqrt (A ℓ) * galerkinProjector (A ℓ) (P ℓ) * (CFC.sqrt (A ℓ))⁻¹
          have hSH_det : IsUnit SH.det :=
            SH.isUnit_iff_isUnit_det.mp hH_pd.isStrictlyPositive.isUnit_cfcSqrt
          let R := SH⁻¹ * Q * SH
          have hR_idem : R * R = R := by
            calc (SH⁻¹ * Q * SH) * (SH⁻¹ * Q * SH)
                = SH⁻¹ * Q * (SH * SH⁻¹) * Q * SH := by simp only [Matrix.mul_assoc]
              _ = SH⁻¹ * (Q * Q) * SH := by
                    rw [mul_nonsing_inv SH hSH_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
              _ = SH⁻¹ * Q * SH := by rw [hQ_idem]
          have hR_ne : R ≠ 0 := fun hR0 ↦ hQ_ne <| by
            calc Q = (SH * SH⁻¹) * Q * (SH * SH⁻¹) := by
                      rw [mul_nonsing_inv SH hSH_det, Matrix.one_mul, Matrix.mul_one]
              _ = SH * R * SH⁻¹ := by dsimp only [R]; simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hR0, Matrix.mul_zero, Matrix.zero_mul]
          have hle1 := one_le_l2_opNorm_of_idempotent hR_idem hR_ne
          rw [← hermitianOpNorm_smootherEnergy_eq (hA_pd ℓ hℓL) (hSA ℓ hℓL) (hV_lt ℓ hℓL)] at hle1
          exact (one_le_pow₀ hle1 (n := 2)).trans (hPi ℓ hℓL)
        exact (hδ_le ℓ hℓL).trans ((div_le_one (hτ_pos ℓ hℓL)).mpr (by linarith))
      refine ⟨le_rfl, ?_⟩
      simpa only [RCLike.ofReal_zero, zero_smul] using loewner_smul_le_smul_self h1_nn
        (sub_nonneg.mpr hδ1)
  | rem + 1, ℓ, hle, hℓL => by
      have hA_pd_ℓ := hA_pd ℓ hℓL
      set S := CFC.sqrt (A ℓ)
      have hS_herm : S.IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A ℓ))).isHermitian
      have hS_det : IsUnit S.det :=
        S.isUnit_iff_isUnit_det.mp hA_pd_ℓ.isStrictlyPositive.isUnit_cfcSqrt
      have hS_sq : S * S = A ℓ := CFC.sqrt_mul_sqrt_self (A ℓ) hA_pd_ℓ.posSemidef.nonneg
      set W : Matrix (n ℓ) (n ℓ) 𝕜 := S * V ℓ ^ ν * S⁻¹
      set Q : Matrix (n ℓ) (n ℓ) 𝕜 := S * galerkinProjector (A ℓ) (P ℓ) * S⁻¹
      have hW_herm : W.IsHermitian :=
        isHermitian_sqrt_conj_of_posDef hA_pd_ℓ (isHermitian_pow_of_mul_eq_conjTranspose_mul
          (hSA ℓ hℓL) ν)
      have hQ_herm : Q.IsHermitian := isHermitian_sqrt_mul_galerkinProjector_mul_inv hA_pd_ℓ (P ℓ)
      have hQ_idem : Q * Q = Q := sqrt_mul_galerkinProjector_mul_inv_mul_self hA_pd_ℓ (hP_inj ℓ hℓL)
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by
        have h1 := hermitianOpNorm_galerkinProjector_eq_one hA_pd_ℓ (hP_inj ℓ hℓL) (hP_ne ℓ hℓL)
        rw [hermitianOpNorm_def, show S * galerkinProjector (A ℓ) (P ℓ) * S⁻¹ = Q from rfl, h0,
          norm_zero] at h1
        norm_num at h1
      have hW_lt : ‖W‖ < 1 := by simpa only [hermitianOpNorm_def] using hV_lt ℓ hℓL
      have hT_eq : S * tgmIterMatrix (A ℓ) (V ℓ) ν (V ℓ) ν (P ℓ) * S⁻¹ = W * (1 - Q) * W := by
        rw [tgmIterMatrix_def, ← one_sub_galerkinProjector]
        have h1 : S * (V ℓ ^ ν * (1 - galerkinProjector (A ℓ) (P ℓ)) * V ℓ ^ ν) * S⁻¹ =
            W * (S * (1 - galerkinProjector (A ℓ) (P ℓ)) * S⁻¹) * W := by
          simp only [W, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, Matrix.one_mul,
            ← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, Matrix.one_mul]
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv S hS_det]
      have hT_le : ‖W * (1 - Q) * W‖ ≤ σ ℓ := by
        rw [← hT_eq, ← hermitianOpNorm_def]; exact hTGM ℓ hℓL
      have hB_le : ‖(CFC.sqrt (1 - W ^ 2))⁻¹ * Q * CFC.sqrt (1 - W ^ 2)‖ ^ 2 ≤ τ ℓ := by
        rw [← hermitianOpNorm_smootherEnergy_eq hA_pd_ℓ (hSA ℓ hℓL) (hV_lt ℓ hℓL)]; exact hPi ℓ hℓL
      have hSchur := napov_notay_block_loewner_step hW_herm hQ_herm hQ_idem hQ_ne hW_lt hT_le
        (hσ_lt ℓ hℓL) hB_le (hτ_pos ℓ hℓL) hδ_pos (hδ_le ℓ hℓL)
      have hM_eq : S * mgmIterMatrixAux A V ν P (rem + 1) ℓ * S⁻¹ =
          W * (1 - S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
            (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹) * W := by
        rw [mgmIterMatrixAux_succ]
        have h1 : S * (V ℓ ^ ν * (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
            (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * V ℓ ^ ν) * S⁻¹ =
            W * (S * (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
              (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * S⁻¹) * W := by
          simp only [W, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, Matrix.one_mul,
            ← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det, Matrix.one_mul]
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv S hS_det]
        simp only [Matrix.mul_assoc]
      have hM_bound :
          ((δ : ℝ) : 𝕜) • Q ≤ S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
            (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹ ∧
          S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
            (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹ ≤ Q := by
        rcases eq_or_lt_of_le (show ℓ + 1 ≤ L by omega) with hbase | hℓ1L
        · have hrem0 : rem = 0 := by omega
          rw [hrem0]; simp only [mgmIterMatrixAux_zero, sub_zero, Matrix.mul_one]
          have hQ_eq : Q = S * P ℓ * (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ *
              S⁻¹ := by
            simp only [Q, galerkinProjector_def, amgCoarseCorrection_def, Matrix.mul_assoc]
          rw [← hQ_eq]
          refine ⟨?_, le_rfl⟩
          have hQ_nn : 0 ≤ Q := by
            rw [Matrix.le_iff, sub_zero, ← hQ_idem, show Q * Q = Qᴴ * Q by rw [hQ_herm.eq]]
            exact posSemidef_conjTranspose_mul_self Q
          have hδ_le_one : δ ≤ 1 := by
            have h1R_ge : 1 ≤ ‖(CFC.sqrt (1 - W ^ 2))⁻¹ * Q * CFC.sqrt (1 - W ^ 2)‖ := by
              have hH_pd := posDef_one_sub_sq_of_isHermitian hW_herm hW_lt
              let SH := CFC.sqrt (1 - W ^ 2)
              have hSH_det := SH.isUnit_iff_isUnit_det.mp hH_pd.isStrictlyPositive.isUnit_cfcSqrt
              let R := SH⁻¹ * Q * SH
              refine one_le_l2_opNorm_of_idempotent ?_ ?_
              · calc (SH⁻¹ * Q * SH) * (SH⁻¹ * Q * SH)
                    = SH⁻¹ * Q * (SH * SH⁻¹) * Q * SH := by simp only [Matrix.mul_assoc]
                  _ = SH⁻¹ * (Q * Q) * SH := by
                        rw [mul_nonsing_inv SH hSH_det, Matrix.mul_one]
                        simp only [Matrix.mul_assoc]
                  _ = SH⁻¹ * Q * SH := by rw [hQ_idem]
              · intro hR0; apply hQ_ne
                calc Q = (SH * SH⁻¹) * Q * (SH * SH⁻¹) := by
                          rw [mul_nonsing_inv SH hSH_det, Matrix.one_mul, Matrix.mul_one]
                  _ = SH * (SH⁻¹ * Q * SH) * SH⁻¹ := by simp only [Matrix.mul_assoc]
                  _ = 0 := by rw [hR0, Matrix.mul_zero, Matrix.zero_mul]
            have hτ_ge : 1 ≤ τ ℓ := (one_le_pow₀ h1R_ge (n := 2)).trans hB_le
            have h0 : 0 ≤ σ ℓ := (norm_nonneg _).trans hT_le
            exact (hδ_le ℓ hℓL).trans ((div_le_one (hτ_pos ℓ hℓL)).mpr (by linarith))
          simpa only [RCLike.ofReal_one, one_smul] using loewner_smul_le_smul_self hQ_nn hδ_le_one
        · have ih := napov_notay_aux_loewner L A V ν P hGal hA_pd hP_inj hP_ne hSA hV_lt hTGM hσ_lt
            hPi hτ_pos hδ_pos hδ_le rem (ℓ + 1) (by omega) hℓ1L
          have hAc_pd : (A (ℓ + 1)).PosDef := by
            rw [hGal ℓ hℓL]; exact posDef_amgCoarseMatrix hA_pd_ℓ (hP_inj ℓ hℓL)
          set S1 := CFC.sqrt (A (ℓ + 1))
          have hS1_herm : S1.IsHermitian :=
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A (ℓ + 1)))).isHermitian
          have hS1_det : IsUnit S1.det :=
            S1.isUnit_iff_isUnit_det.mp hAc_pd.isStrictlyPositive.isUnit_cfcSqrt
          set M1 := S1 * mgmIterMatrixAux A V ν P rem (ℓ + 1) * S1⁻¹
          have h1M_lo : ((δ : ℝ) : 𝕜) • (1 : Matrix (n (ℓ + 1)) (n (ℓ + 1)) 𝕜) ≤ 1 - M1 := by
            rw [Matrix.le_iff] at ih ⊢
            have heq : (1 - M1) - ((δ : ℝ) : 𝕜) • (1 : Matrix (n (ℓ + 1)) (n (ℓ + 1)) 𝕜) =
                ((1 - δ : ℝ) : 𝕜) • 1 - M1 := by
              rw [RCLike.ofReal_sub, sub_smul, RCLike.ofReal_one, one_smul]; abel
            rw [heq]; exact ih.2
          have h1M_hi : 1 - M1 ≤ (1 : Matrix (n (ℓ + 1)) (n (ℓ + 1)) 𝕜) := by
            rw [Matrix.le_iff] at ih ⊢
            have heq : (1 : Matrix (n (ℓ + 1)) (n (ℓ + 1)) 𝕜) - (1 - M1) = M1 := by abel
            rw [heq]; simpa only [sub_zero] using ih.1
          set C : Matrix (n (ℓ + 1)) (n ℓ) 𝕜 := S1⁻¹ * (P ℓ)ᴴ * S
          have hC_conj_one : Cᴴ * (1 : Matrix (n (ℓ + 1)) (n (ℓ + 1)) 𝕜) * C = Q := by
            have hAc_inv : (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ = S1⁻¹ * S1⁻¹ := by
              rw [← hGal ℓ hℓL]; exact inv_eq_inv_sqrt_mul_inv_sqrt hAc_pd
            have hS1_inv_herm : (S1⁻¹).IsHermitian := by
              rw [IsHermitian, conjTranspose_nonsing_inv, hS1_herm.eq]
            rw [Matrix.mul_one]
            calc Cᴴ * C
                = S * P ℓ * (S1⁻¹ * S1⁻¹) * (P ℓ)ᴴ * (S * S) * S⁻¹ := by
                    simp only [C, conjTranspose_mul, conjTranspose_conjTranspose,
                      hS1_inv_herm.eq, hS_herm.eq, Matrix.mul_assoc,
                      mul_nonsing_inv S hS_det, Matrix.mul_one]
              _ = Q := by
                    rw [← hAc_inv, hS_sq]
                    simp only [Q, galerkinProjector_def, amgCoarseCorrection_def, Matrix.mul_assoc]
          have hC_conj_M : Cᴴ * (1 - M1) * C =
              S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
                (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹ := by
            have hS1_inv_herm : (S1⁻¹).IsHermitian := by
              rw [IsHermitian, conjTranspose_nonsing_inv, hS1_herm.eq]
            have hAc_inv_S1 : (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ = S1⁻¹ * S1⁻¹ := by
              rw [← hGal ℓ hℓL]; exact inv_eq_inv_sqrt_mul_inv_sqrt hAc_pd
            have hM1_sub : Cᴴ * (1 - M1) * C =
                S * P ℓ * (S1⁻¹ * S1⁻¹) * (P ℓ)ᴴ * (S * S) * S⁻¹ -
                S * P ℓ * mgmIterMatrixAux A V ν P rem (ℓ + 1) * (S1⁻¹ * S1⁻¹) * (P ℓ)ᴴ *
                  (S * S) * S⁻¹ := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
              congr 1
              · simp only [C, conjTranspose_mul, conjTranspose_conjTranspose, hS1_inv_herm.eq,
                  hS_herm.eq, Matrix.mul_assoc, mul_nonsing_inv S hS_det, Matrix.mul_one]
              · simp only [C, M1, conjTranspose_mul, conjTranspose_conjTranspose, hS1_inv_herm.eq,
                  hS_herm.eq, Matrix.mul_assoc, mul_nonsing_inv S hS_det, Matrix.mul_one]
                rw [← Matrix.mul_assoc S1⁻¹ S1, nonsing_inv_mul S1 hS1_det, Matrix.one_mul]
            rw [hM1_sub, ← hAc_inv_S1, hS_sq]
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
          have hlo := loewner_conj_le h1M_lo C
          have hhi := loewner_conj_le h1M_hi C
          rw [Matrix.mul_smul, Matrix.smul_mul, hC_conj_one] at hlo
          rw [hC_conj_one] at hhi; rw [hC_conj_M] at hlo hhi
          exact ⟨hlo, hhi⟩
      have hM_lo_mid : W * (1 - Q) * W ≤ S * mgmIterMatrixAux A V ν P (rem + 1) ℓ * S⁻¹ := by
        rw [hM_eq]
        have hstep := loewner_conj_le (show 1 - Q ≤ 1 - S * P ℓ *
          (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) * (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ *
          (P ℓ)ᴴ * A ℓ * S⁻¹ by
          rw [Matrix.le_iff]
          have : (1 - S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
              (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹) - (1 - Q) =
              Q - S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
                (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹ := by abel
          rw [this, ← Matrix.le_iff]; exact hM_bound.2) W
        simpa only [hW_herm.eq] using hstep
      have hM_hi_mid : S * mgmIterMatrixAux A V ν P (rem + 1) ℓ * S⁻¹ ≤
          W * (1 - ((δ : ℝ) : 𝕜) • Q) * W := by
        rw [hM_eq]
        have hstep := loewner_conj_le (show 1 - S * P ℓ *
          (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) * (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ *
          (P ℓ)ᴴ * A ℓ * S⁻¹ ≤ 1 - ((δ : ℝ) : 𝕜) • Q by
          rw [Matrix.le_iff]
          have : (1 - ((δ : ℝ) : 𝕜) • Q) - (1 - S * P ℓ *
              (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
              (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹) =
              S * P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
                (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ * S⁻¹ -
                ((δ : ℝ) : 𝕜) • Q := by abel
          rw [this, ← Matrix.le_iff]; exact hM_bound.1) W
        simpa only [hW_herm.eq] using hstep
      have hWQW_nn : 0 ≤ W * (1 - Q) * W := by
        rw [Matrix.le_iff, sub_zero]
        have h1Q_psd : (1 - Q).PosSemidef := by
          have hE_herm : (1 - Q).IsHermitian := by
            rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hQ_herm.eq]
          have hE_idem : (1 - Q) * (1 - Q) = 1 - Q := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ_idem, sub_self,
              sub_zero]
          rw [← hE_idem, show (1 - Q) * (1 - Q) = (1 - Q)ᴴ * (1 - Q) by rw [hE_herm.eq]]
          exact posSemidef_conjTranspose_mul_self (1 - Q)
        have : W * (1 - Q) * W = Wᴴ * (1 - Q) * W := by rw [hW_herm.eq]
        rw [this]; exact h1Q_psd.conjTranspose_mul_mul_same W
      have hUpper : W * (1 - ((δ : ℝ) : 𝕜) • Q) * W ≤
          ((1 - δ : ℝ) : 𝕜) • (1 : Matrix (n ℓ) (n ℓ) 𝕜) := by
        have hdecomp : W * (1 - ((δ : ℝ) : 𝕜) • Q) * W =
            ((1 - δ : ℝ) : 𝕜) • (W ^ 2) + ((δ : ℝ) : 𝕜) • (W * (1 - Q) * W) := by
          rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, sq,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, smul_sub]
          abel
        rw [hdecomp]
        have h1 : ((1 - δ : ℝ) : 𝕜) • (W ^ 2) + ((δ : ℝ) : 𝕜) • (W * (1 - Q) * W) ≤
            ((1 - δ : ℝ) : 𝕜) • (W ^ 2) + ((1 - δ : ℝ) : 𝕜) • (1 - W ^ 2) :=
          add_le_add_right hSchur _
        have hsum : ((1 - δ : ℝ) : 𝕜) • (W ^ 2) + ((1 - δ : ℝ) : 𝕜) • (1 - W ^ 2) =
            ((1 - δ : ℝ) : 𝕜) • (1 : Matrix (n ℓ) (n ℓ) 𝕜) := by
          rw [← smul_add, add_sub_cancel]
        exact h1.trans_eq hsum
      exact ⟨hWQW_nn.trans hM_lo_mid, hM_hi_mid.trans hUpper⟩

/-- **Napov–Notay Corollary 3.1 (operator-norm form, `\label{eq:bound_notay_pi}`)**: for `0 < L`
and a Galerkin hierarchy where each level satisfies `A ℓ` positive definite, `P ℓ` injective and
nonzero, `A ℓ`-self-adjoint smoother `V ℓ` with `‖V ℓ ^ ν‖_{A_ℓ} < 1`, two-grid contraction `σ ℓ`,
and smoother-energy projector bound `‖π_{A_ℓ}‖²_{B_ℓ} ≤ τ ℓ`, every `δ > 0` with
`δ ≤ (1 - σ ℓ) / τ ℓ` yields `‖MGM_0‖_{A_0} ≤ 1 - δ` and `1 - δ < 1`. -/
theorem hermitianOpNorm_mgmIterMatrix_le {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] {L : ℕ} (hL : 0 < L) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜)
    {σ τ : ℕ → ℝ} {δ : ℝ} (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hA_pd : ∀ ℓ < L, (A ℓ).PosDef) (hP_inj : ∀ ℓ < L, Function.Injective (P ℓ).mulVec)
    (hP_ne : ∀ ℓ < L, P ℓ ≠ 0) (hSA : ∀ ℓ < L, A ℓ * V ℓ = (V ℓ)ᴴ * A ℓ)
    (hV_lt : ∀ ℓ < L, hermitianOpNorm (A ℓ) (V ℓ ^ ν) < 1)
    (hTGM : ∀ ℓ < L, hermitianOpNorm (A ℓ) (tgmIterMatrix (A ℓ) (V ℓ) ν (V ℓ) ν (P ℓ)) ≤ σ ℓ)
    (hσ_lt : ∀ ℓ < L, σ ℓ < 1)
    (hPi : ∀ ℓ < L, hermitianOpNorm (A ℓ * (1 - V ℓ ^ (2 * ν))⁻¹)
      (galerkinProjector (A ℓ) (P ℓ)) ^ 2 ≤ τ ℓ)
    (hτ_pos : ∀ ℓ < L, 0 < τ ℓ) (hδ_pos : 0 < δ) (hδ_le : ∀ ℓ < L, δ ≤ (1 - σ ℓ) / τ ℓ) :
    hermitianOpNorm (A 0) (mgmIterMatrix L A V ν P 0) ≤ 1 - δ ∧ 1 - δ < 1 := by
  have hlo := napov_notay_aux_loewner L A V ν P hGal hA_pd hP_inj hP_ne hSA hV_lt hTGM hσ_lt hPi
    hτ_pos hδ_pos hδ_le L 0 (by omega) hL
  have hM0_eq : mgmIterMatrix L A V ν P 0 = mgmIterMatrixAux A V ν P L 0 := by
    rw [mgmIterMatrix_def, Nat.sub_zero]
  rw [← hM0_eq] at hlo
  set Z := CFC.sqrt (A 0) * mgmIterMatrix L A V ν P 0 * (CFC.sqrt (A 0))⁻¹
  have hZ_psd : Z.PosSemidef := by
    simpa only [Matrix.le_iff, sub_zero] using hlo.1
  have hZ_le : Z ≤ ((1 - δ : ℝ) : 𝕜) • (1 : Matrix (n 0) (n 0) 𝕜) := hlo.2
  have hunit_dot : ∀ j : n 0, RCLike.re (star (hZ_psd.isHermitian.eigenvectorBasis j).ofLp ⬝ᵥ
      (hZ_psd.isHermitian.eigenvectorBasis j).ofLp) = 1 := fun j ↦ by
    have h1 := hermitianNormSq_one (I := n 0) (𝕜 := 𝕜) (hZ_psd.isHermitian.eigenvectorBasis j).ofLp
    rw [hermitianNormSq_def, one_mulVec, WithLp.toLp_ofLp,
      hZ_psd.isHermitian.eigenvectorBasis.orthonormal.1 j, one_pow] at h1
    exact h1
  have h1δ_nn : 0 ≤ 1 - δ := by
    by_cases hne : Nonempty (n 0)
    · have h0 := hZ_psd.eigenvalues_nonneg hne.some
      have hle_diag : ((((1 - δ : ℝ) : 𝕜) • (1 : Matrix (n 0) (n 0) 𝕜)) - Z).PosSemidef :=
        Matrix.le_iff.mp hZ_le
      have hvec := hle_diag.re_dotProduct_nonneg (hZ_psd.isHermitian.eigenvectorBasis
        hne.some).ofLp
      rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
        ← RCLike.real_smul_eq_coe_smul (K := 𝕜), map_sub, RCLike.smul_re,
        hunit_dot hne.some, mul_one, ← hZ_psd.isHermitian.eigenvalues_eq hne.some] at hvec
      linarith
    · exfalso; apply hP_ne 0 hL; ext i _; exact (hne ⟨i⟩).elim
  refine ⟨?_, by linarith⟩
  rw [hermitianOpNorm_def]
  change ‖Z‖ ≤ 1 - δ
  rw [hZ_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg h1δ_nn).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (hZ_psd.eigenvalues_nonneg i)]
  have hle_diag := (Matrix.le_iff.mp hZ_le).re_dotProduct_nonneg
    (hZ_psd.isHermitian.eigenvectorBasis i).ofLp
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜), map_sub, RCLike.smul_re,
    hunit_dot i, mul_one, ← hZ_psd.isHermitian.eigenvalues_eq i] at hle_diag
  linarith

/-- **Napov–Notay Corollary 3.1 (spectral-radius form over `ℂ`, `\label{eq:bound_notay_pi}`)**:
since `CFC.sqrt (A 0) * MGM_0 * (CFC.sqrt (A 0))⁻¹` is Hermitian, its spectral radius is bounded
by `hermitianOpNorm (A 0) (MGM_0)`, giving `(spectralRadius ℂ MGM_0).toReal ≤ 1 - δ < 1`. -/
theorem spectralRadius_mgmIterMatrix_le {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] {L : ℕ} (hL : 0 < L) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℂ)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) ℂ) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) ℂ)
    {σ τ : ℕ → ℝ} {δ : ℝ} (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hA_pd : ∀ ℓ < L, (A ℓ).PosDef) (hP_inj : ∀ ℓ < L, Function.Injective (P ℓ).mulVec)
    (hP_ne : ∀ ℓ < L, P ℓ ≠ 0) (hSA : ∀ ℓ < L, A ℓ * V ℓ = (V ℓ)ᴴ * A ℓ)
    (hV_lt : ∀ ℓ < L, hermitianOpNorm (A ℓ) (V ℓ ^ ν) < 1)
    (hTGM : ∀ ℓ < L, hermitianOpNorm (A ℓ) (tgmIterMatrix (A ℓ) (V ℓ) ν (V ℓ) ν (P ℓ)) ≤ σ ℓ)
    (hσ_lt : ∀ ℓ < L, σ ℓ < 1)
    (hPi : ∀ ℓ < L, hermitianOpNorm (A ℓ * (1 - V ℓ ^ (2 * ν))⁻¹)
      (galerkinProjector (A ℓ) (P ℓ)) ^ 2 ≤ τ ℓ)
    (hτ_pos : ∀ ℓ < L, 0 < τ ℓ) (hδ_pos : 0 < δ) (hδ_le : ∀ ℓ < L, δ ≤ (1 - σ ℓ) / τ ℓ) :
    (spectralRadius ℂ (mgmIterMatrix L A V ν P 0)).toReal ≤ 1 - δ ∧
      (spectralRadius ℂ (mgmIterMatrix L A V ν P 0)).toReal < 1 := by
  have hbd := hermitianOpNorm_mgmIterMatrix_le hL A V ν P hGal hA_pd hP_inj hP_ne hSA hV_lt hTGM
    hσ_lt hPi hτ_pos hδ_pos hδ_le
  set M := mgmIterMatrix L A V ν P 0
  set S := CFC.sqrt (A 0)
  set Z := S * M * S⁻¹
  have hS_unit : IsUnit S := (hA_pd 0 hL).isStrictlyPositive.isUnit_cfcSqrt
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  let e : Matrix (n 0) (n 0) ℂ ≃ₐ[ℂ] Matrix (n 0) (n 0) ℂ :=
    { toFun := fun X ↦ S * X * S⁻¹
      invFun := fun Y ↦ S⁻¹ * Y * S
      left_inv := fun X ↦ by
        calc S⁻¹ * (S * X * S⁻¹) * S
            = (S⁻¹ * S) * X * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [nonsing_inv_mul S hS_det, Matrix.one_mul, Matrix.mul_one]
      right_inv := fun Y ↦ by
        calc S * (S⁻¹ * Y * S) * S⁻¹
            = (S * S⁻¹) * Y * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [mul_nonsing_inv S hS_det, Matrix.one_mul, Matrix.mul_one]
      map_mul' := fun X Y ↦ by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S⁻¹ S, nonsing_inv_mul S hS_det,
          Matrix.one_mul]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun c ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          mul_nonsing_inv S hS_det] }
  have hspec : spectrum ℂ M = spectrum ℂ Z := (AlgEquiv.spectrum_eq e M).symm
  have hrad : spectralRadius ℂ M = spectralRadius ℂ Z := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]
  have hle_Z : (spectralRadius ℂ Z).toReal ≤ ‖Z‖ := by
    have h1 : spectralRadius ℂ Z ≤ (‖Z‖₊ : ENNReal) := spectralRadius_le_nnNorm Z
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top h1).trans_eq
      (ENNReal.coe_toReal ‖Z‖₊ |>.trans (coe_nnNorm Z))
  have hle : (spectralRadius ℂ M).toReal ≤ 1 - δ := by
    rw [hrad]; exact hle_Z.trans (by simpa only [hermitianOpNorm_def, Z, S, M] using hbd.1)
  exact ⟨hle, hle.trans_lt hbd.2⟩

end NapovNotayTheory

/-! ### 2. Source Counterexample for Line 235 (Finest-Level Numerator Typo) -/

section VCycleFinestNumeratorCounterexample

/-- Grid index hierarchy `Fin 3 → Fin 2 → Fin 1` for the 3-level V-cycle counterexample witness. -/
abbrev vCycleCounterexampleGrid : ℕ → Type
  | 0 => Fin 3
  | 1 => Fin 2
  | _ + 2 => Fin 1

/-- `Fintype` instance at each level of `vCycleCounterexampleGrid`. -/
abbrev instFintypeVCycleCounterexampleGrid : ∀ ℓ, Fintype (vCycleCounterexampleGrid ℓ)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | 1 => inferInstanceAs (Fintype (Fin 2))
  | _ + 2 => inferInstanceAs (Fintype (Fin 1))
attribute [local instance] instFintypeVCycleCounterexampleGrid

/-- `DecidableEq` instance at each level of `vCycleCounterexampleGrid`. -/
abbrev instDecidableEqVCycleCounterexampleGrid : ∀ ℓ, DecidableEq (vCycleCounterexampleGrid ℓ)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq (Fin 2))
  | _ + 2 => inferInstanceAs (DecidableEq (Fin 1))
attribute [local instance] instDecidableEqVCycleCounterexampleGrid

/-- Prolongation hierarchy `Fin 3 → Fin 2 → Fin 1` for the 3-level V-cycle witness. -/
abbrev vCycleCounterexampleProlong :
    ∀ ℓ, Matrix (vCycleCounterexampleGrid ℓ) (vCycleCounterexampleGrid (ℓ + 1)) ℂ
  | 0 => of fun i j ↦ if i.val = j.val then 1 else 0
  | 1 => of fun i j ↦ if i.val = j.val then 1 else 0
  | _ + 2 => 1

private lemma diag_conj_comm {m : ℕ} {B : Matrix (Fin m) (Fin m) ℂ} (hB_pd : B.PosDef)
    {b : Fin m → ℝ} (hB : B = diagonal fun i ↦ (b i : ℂ)) (hb : ∀ i, 0 < b i)
    (d : Fin m → ℂ) :
    CFC.sqrt B * diagonal d * (CFC.sqrt B)⁻¹ = diagonal d := by
  have hS_diag : CFC.sqrt B = diagonal (fun i ↦ (Real.sqrt (b i) : ℂ)) := by
    refine (CFC.sqrt_eq_iff B _ hB_pd.posSemidef.nonneg ?_).mpr ?_
    · rw [Matrix.nonneg_iff_posSemidef]
      exact PosSemidef.diagonal fun i ↦ by simp [Real.sqrt_nonneg]
    · ext i j; by_cases hij : i = j
      · subst hij; simp [hB, ← Complex.ofReal_mul, Real.mul_self_sqrt (hb i).le]
      · simp [hB, hij]
  have hne : ∀ i, (Real.sqrt (b i) : ℂ) ≠ 0 := fun i ↦
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hb i))
  have hS_inv : (diagonal (fun i ↦ (Real.sqrt (b i) : ℂ)))⁻¹ =
      diagonal (fun i ↦ (Real.sqrt (b i) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hne i)]
    · simp [hij]
  rw [hS_diag, hS_inv, diagonal_mul_diagonal, diagonal_mul_diagonal]
  ext i j; by_cases hij : i = j
  · subst hij; simp [mul_comm, mul_assoc, mul_inv_cancel₀ (hne i)]
  · simp [hij]

/-- **3-level (`L = 2`) counterexample to the finest-level numerator typo in `file.tex` line 235**:
on `Fin 3 → Fin 2 → Fin 1`, `A 0 = diagonal ![1/10, 1/10, 1]`, and Richardson `V ℓ = 1 - A ℓ`,
level 0 has exact TGM (`tgmIterMatrix` at `ℓ = 0` is `0`, `‖π_{A_0}‖²_{B_0} = 1`) and level 1 has
`‖π_{A_1}‖²_{B_1} = 1`, so `1 - min_ℓ ((1 - ρ(TGM_0)) / ‖π_{A_ℓ}‖²_{B_ℓ}) = 0`, whereas
`mgmIterMatrix` at `ℓ = 0` has `A 0`-norm `6561 / 10000 > 0` (while `6561 / 10000 ≤ 81 / 100`,
the true bound from level 1). -/
theorem exists_counterexample_vcycle_finest_numerator :
    let P := vCycleCounterexampleProlong
    let A := vCycleCoarseMatrix (n := vCycleCounterexampleGrid)
      (diagonal ![(1 / 10 : ℂ), 1 / 10, 1]) P
    let V : ∀ ℓ, Matrix (vCycleCounterexampleGrid ℓ) (vCycleCounterexampleGrid ℓ) ℂ :=
      fun ℓ ↦ 1 - A ℓ
    let MGM₀ := mgmIterMatrix 2 A V 1 P 0
    (∀ ℓ < 2, (A ℓ).PosDef ∧ Function.Injective (P ℓ).mulVec ∧ P ℓ ≠ 0 ∧
      A ℓ * V ℓ = (V ℓ)ᴴ * A ℓ ∧ hermitianOpNorm (A ℓ) (V ℓ ^ 1) < 1) ∧
    tgmIterMatrix (A 0) (V 0) 1 (V 0) 1 (P 0) = 0 ∧
    hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ^ 2 ≤ 1 ∧
    hermitianOpNorm (A 1 * (1 - V 1 ^ 2)⁻¹) (galerkinProjector (A 1) (P 1)) ^ 2 ≤ 1 ∧
    0 < hermitianOpNorm (A 0) MGM₀ ∧ hermitianOpNorm (A 0) MGM₀ ≤ 81 / 100 := by
  dsimp only
  let P := vCycleCounterexampleProlong
  let A := vCycleCoarseMatrix (n := vCycleCounterexampleGrid)
    (diagonal ![(1 / 10 : ℂ), 1 / 10, 1]) P
  let V : ∀ ℓ, Matrix (vCycleCounterexampleGrid ℓ) (vCycleCounterexampleGrid ℓ) ℂ :=
    fun ℓ ↦ 1 - A ℓ
  have hA0 : A 0 = diagonal ![(1 / 10 : ℂ), 1 / 10, 1] := rfl
  have hA0_real : A 0 = diagonal (fun i : Fin 3 ↦ ((![1 / 10, 1 / 10, 1] : Fin 3 → ℝ) i : ℂ)) := by
    rw [hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA0_pd : (A 0).PosDef := by
    rw [hA0]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have hP0_inj : Function.Injective (P 0).mulVec := fun x y h ↦ by
    ext j; fin_cases j
    · simpa [P, vCycleCounterexampleProlong, mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun h 0
    · simpa [P, vCycleCounterexampleProlong, mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun h 1
  have hP0_ne : P 0 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 0; simp [P] at this
  have hA1 : A 1 = diagonal ![(1 / 10 : ℂ), 1 / 10] := by
    change amgCoarseMatrix (P 0)ᴴ (A 0) (P 0) = _
    rw [amgCoarseMatrix_def, hA0]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, vCycleCounterexampleProlong, Matrix.mul_apply, Fin.sum_univ_three]
  have hA1_real : A 1 = diagonal (fun i : Fin 2 ↦ ((![1 / 10, 1 / 10] : Fin 2 → ℝ) i : ℂ)) := by
    rw [hA1]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA1_pd : (A 1).PosDef := by
    rw [hA1]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> norm_num
  have hP1_inj : Function.Injective (P 1).mulVec := fun x y h ↦ by
    ext j; fin_cases j
    simpa [P, vCycleCounterexampleProlong, mulVec, dotProduct] using congr_fun h 0
  have hP1_ne : P 1 ≠ 0 := fun h0 ↦ by
    have := congr_fun (congr_fun h0 0) 0; simp [P] at this
  have hV0_sa : A 0 * V 0 = (V 0)ᴴ * A 0 := by
    rw [show V 0 = 1 - A 0 from rfl, conjTranspose_sub, conjTranspose_one, hA0_pd.isHermitian.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have hV1_sa : A 1 * V 1 = (V 1)ᴴ * A 1 := by
    rw [show V 1 = 1 - A 1 from rfl, conjTranspose_sub, conjTranspose_one, hA1_pd.isHermitian.eq,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]
  have hV0_eq : V 0 = diagonal ![(9 / 10 : ℂ), 9 / 10, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, hA0] <;> norm_num
  have hV1_eq : V 1 = diagonal ![(9 / 10 : ℂ), 9 / 10] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, hA1] <;> norm_num
  have hV0_norm : hermitianOpNorm (A 0) (V 0 ^ 1) < 1 := by
    rw [pow_one, hermitianOpNorm_def, hV0_eq,
      diag_conj_comm hA0_pd hA0_real (fun i ↦ by fin_cases i <;> norm_num), l2_opNorm_diagonal]
    have h9 : ‖(fun i : Fin 3 ↦ (![(9 / 10 : ℂ), 9 / 10, 0] i))‖ ≤ 9 / 10 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num
    linarith
  have hV1_norm : hermitianOpNorm (A 1) (V 1 ^ 1) < 1 := by
    rw [pow_one, hermitianOpNorm_def, hV1_eq,
      diag_conj_comm hA1_pd hA1_real (fun i ↦ by fin_cases i <;> norm_num), l2_opNorm_diagonal]
    have h9 : ‖(fun i : Fin 2 ↦ (![(9 / 10 : ℂ), 9 / 10] i))‖ ≤ 9 / 10 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num
    linarith
  have hA1_inv : (A 1)⁻¹ = diagonal ![(10 : ℂ), 10] := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [hA1]
  have hPi0_diag : galerkinProjector (A 0) (P 0) = diagonal ![(1 : ℂ), 1, 0] := by
    rw [galerkinProjector_def, amgCoarseCorrection_def,
      show amgCoarseMatrix (P 0)ᴴ (A 0) (P 0) = A 1 from rfl, hA1_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, vCycleCounterexampleProlong, hA0, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_three]
  have hTGM0 : tgmIterMatrix (A 0) (V 0) 1 (V 0) 1 (P 0) = 0 := by
    rw [tgmIterMatrix_one_one, ← one_sub_galerkinProjector, hPi0_diag, hV0_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hA0_B0_pi :
      hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ^ 2 ≤ 1 := by
    have h1V0 : (1 - V 0 ^ 2)⁻¹ = diagonal ![(100 / 19 : ℂ), 100 / 19, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hV0_eq, diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hB0_real : A 0 * (1 - V 0 ^ 2)⁻¹ =
        diagonal (fun i : Fin 3 ↦ ((![10 / 19, 10 / 19, 1] : Fin 3 → ℝ) i : ℂ)) := by
      rw [h1V0, hA0]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hB0_pd : (A 0 * (1 - V 0 ^ 2)⁻¹).PosDef := by
      rw [hB0_real]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp
    have hle1 : hermitianOpNorm (A 0 * (1 - V 0 ^ 2)⁻¹) (galerkinProjector (A 0) (P 0)) ≤ 1 := by
      rw [hermitianOpNorm_def, hPi0_diag,
        diag_conj_comm hB0_pd hB0_real (fun i ↦ by fin_cases i <;> norm_num), l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    exact pow_le_one₀ (hermitianOpNorm_nonneg _ _) hle1
  have hA2_inv : (amgCoarseMatrix (P 1)ᴴ (A 1) (P 1))⁻¹ = diagonal ![(10 : ℂ)] := by
    rw [amgCoarseMatrix_def]; refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j
    simp [hA1, P, vCycleCounterexampleProlong, Matrix.mul_apply]
  have hPi1_diag : galerkinProjector (A 1) (P 1) = diagonal ![(1 : ℂ), 0] := by
    rw [galerkinProjector_def, amgCoarseCorrection_def, hA2_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, vCycleCounterexampleProlong, hA1, Matrix.mul_apply]
  have hA1_B1_pi :
      hermitianOpNorm (A 1 * (1 - V 1 ^ 2)⁻¹) (galerkinProjector (A 1) (P 1)) ^ 2 ≤ 1 := by
    have h1V1 : (1 - V 1 ^ 2)⁻¹ = diagonal ![(100 / 19 : ℂ), 100 / 19] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [hV1_eq, diagonal_pow]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hB1_real : A 1 * (1 - V 1 ^ 2)⁻¹ =
        diagonal (fun i : Fin 2 ↦ ((![10 / 19, 10 / 19] : Fin 2 → ℝ) i : ℂ)) := by
      rw [h1V1, hA1]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    have hB1_pd : (A 1 * (1 - V 1 ^ 2)⁻¹).PosDef := by
      rw [hB1_real]; refine PosDef.diagonal fun i ↦ ?_; fin_cases i <;> simp
    have hle1 : hermitianOpNorm (A 1 * (1 - V 1 ^ 2)⁻¹) (galerkinProjector (A 1) (P 1)) ≤ 1 := by
      rw [hermitianOpNorm_def, hPi1_diag,
        diag_conj_comm hB1_pd hB1_real (fun i ↦ by fin_cases i <;> norm_num), l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
    exact pow_le_one₀ (hermitianOpNorm_nonneg _ _) hle1
  have hMGM_eq : mgmIterMatrix 2 A V 1 P 0 = diagonal ![(0 : ℂ), 6561 / 10000, 0] := by
    have hM1 : mgmIterMatrix 2 A V 1 P 1 = diagonal ![(0 : ℂ), 81 / 100] := by
      rw [mgmIterMatrix_step (show 1 < 2 by decide), mgmIterMatrix_base, sub_zero, Matrix.mul_one,
        pow_one, show P 1 * (amgCoarseMatrix (P 1)ᴴ (A 1) (P 1))⁻¹ * (P 1)ᴴ * A 1 =
          galerkinProjector (A 1) (P 1) by simp [galerkinProjector_def, amgCoarseCorrection_def],
        hPi1_diag, hV1_eq, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal,
        diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]
    have hP0_mid : P 0 * (1 - mgmIterMatrix 2 A V 1 P 1) * (A 1)⁻¹ * (P 0)ᴴ * A 0 =
        diagonal ![(1 : ℂ), 19 / 100, 0] := by
      rw [hM1, hA1_inv, hA0, ← diagonal_one, diagonal_sub, Matrix.mul_assoc (P 0),
        diagonal_mul_diagonal]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [P, vCycleCounterexampleProlong, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, diagonal_apply]
    rw [mgmIterMatrix_step (show 0 < 2 by decide),
      show amgCoarseMatrix (P 0)ᴴ (A 0) (P 0) = A 1 from rfl, pow_one,
      show P 0 * (1 - mgmIterMatrix 2 A V 1 P 1) * (A 1)⁻¹ * (P 0)ᴴ * A 0 =
        diagonal ![(1 : ℂ), 19 / 100, 0] from hP0_mid,
      hV0_eq, ← diagonal_one, diagonal_sub, diagonal_mul_diagonal, diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]
  have hMGM_norm : hermitianOpNorm (A 0) (mgmIterMatrix 2 A V 1 P 0) = 6561 / 10000 := by
    rw [hermitianOpNorm_def, hMGM_eq,
      diag_conj_comm hA0_pd hA0_real (fun i ↦ by fin_cases i <;> norm_num), l2_opNorm_diagonal]
    have hle : ‖(fun i : Fin 3 ↦ (![(0 : ℂ), 6561 / 10000, 0] i))‖ ≤ 6561 / 10000 :=
      (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by fin_cases i <;> norm_num
    have hge : (6561 / 10000 : ℝ) ≤ ‖(fun i : Fin 3 ↦ (![(0 : ℂ), 6561 / 10000, 0] i))‖ := by
      simpa using norm_le_pi_norm (fun i : Fin 3 ↦ (![(0 : ℂ), 6561 / 10000, 0] i)) 1
    exact le_antisymm hle hge
  refine ⟨fun ℓ hℓ ↦ ?_, hTGM0, hA0_B0_pi, hA1_B1_pi, ?_, ?_⟩
  · interval_cases ℓ
    · exact ⟨hA0_pd, hP0_inj, hP0_ne, hV0_sa, hV0_norm⟩
    · exact ⟨hA1_pd, hP1_inj, hP1_ne, hV1_sa, hV1_norm⟩
  · rw [hMGM_norm]; norm_num
  · rw [hMGM_norm]; norm_num

end VCycleFinestNumeratorCounterexample

end Papers.arxiv_2101_06434
