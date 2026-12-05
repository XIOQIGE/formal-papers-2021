module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11893.Algorithm
public import PaperLib.Analysis.Matrix.GershgorinOpNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Threshold Parameter and Section 3.3 Correlation Bounds for TGP

This module formalizes the noise-to-signal threshold factor, parameter bridge inequalities, and
six intermediate correlation and projection norm estimates from Section 3.3 of Hai Le and Alexei
Novikov, "Thresholding Greedy Pursuit for Sparse
Recovery Problems" (`arXiv:2103.11893v1`).

## Main Definitions and Results

* `Papers.arxiv_2103_11893.noiseThresholdFactor`: the noise-to-signal threshold factor
  `f(M, τ) = F / G` from eqs. (20)–(21).
* `Papers.arxiv_2103_11893.tau_le_inv_sqrt_six_mul`: under
  `M ≤ min {1 / (4 μ), √N / (4 c₀ √log N)}` and
  `τ = √((4/3)(μ/4 + c₀² log N / N))`, `τ ≤ 1 / √(6 M)`.
* `Papers.arxiv_2103_11893.three_hundredths_sqrt_lt_noiseThresholdFactor`: for `1 ≤ M` and
  `0 < τ ≤ 1 / √(6 M)`, `0.03 √M < f(M, τ)`.
* Six intermediate correlation and norm estimates from Section 3.3
  (`norm_inner_col_sum_sdiff_erase_le`, `norm_inner_col_starProjection_sum_sdiff_le`,
  `norm_inner_col_orthCompProj_noise_le`, `norm_sum_sdiff_erase_le`,
  `norm_starProjection_sum_sdiff_le`, `norm_orthCompProj_le`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open scoped InnerProductSpace NNReal Matrix Matrix.Norms.L2Operator

noncomputable section

/-! ### Noise-to-Signal Threshold Factor and Parameter Bounds -/

/-- The noise-to-signal threshold factor `f(M, τ) = F / G` from eqs. (20)–(21). -/
@[expose] def noiseThresholdFactor (M : ℕ) (τ : ℝ) : ℝ :=
  ((2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) -
      (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
        (1 / Real.sqrt 12) * Real.sqrt M)) /
    ((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1)

theorem noiseThresholdFactor_def (M : ℕ) (τ : ℝ) :
    noiseThresholdFactor M τ =
      ((2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) -
          (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
            (1 / Real.sqrt 12) * Real.sqrt M)) /
        ((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1) :=
  rfl

/-- Bridge inequality `c₀ √(log N) / √N ≤ τ` from the definition of `τ`. -/
theorem c₀_mul_sqrt_log_div_sqrt_le_tau {N K : ℕ} {A : Matrix (Fin N) (Fin K) ℂ} {c₀ τ : ℝ}
    (hN : 1 ≤ N)
    (hτ : τ = Real.sqrt ((4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N))) :
    c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  have hμ : 0 ≤ mutualCoherence A := mutualCoherence_nonneg A
  have hsq : (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) ^ 2 ≤
      (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) := by
    conv_lhs => rw [mul_pow, div_pow, Real.sq_sqrt hlog, Real.sq_sqrt hN_pos.le]
    conv_rhs => rw [mul_div_assoc]
    have hnonneg : 0 ≤ c₀ ^ 2 * (Real.log N / N) := by positivity
    linarith
  rw [hτ]
  exact Real.le_sqrt_of_sq_le hsq

/-- Bridge inequality `M c₀ √(log N) / √N ≤ 1/4` from `\label{mutualcondition}`. -/
theorem mul_noise_rate_le_quarter {N M : ℕ} {c₀ : ℝ} (hN : 1 ≤ N)
    (hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N) :
    (M : ℝ) * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) ≤ 1 / 4 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hsqrtN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  calc
    (M : ℝ) * (c₀ * (Real.sqrt (Real.log N) / Real.sqrt N)) * 4
        = ((M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N))) / Real.sqrt N := by ring
    _ ≤ Real.sqrt N / Real.sqrt N := div_le_div_of_nonneg_right hM_N hsqrtN_pos.le
    _ = 1 := div_self hsqrtN_pos.ne'

/-- Under `\label{mutualcondition}` and `\label{threspara}`, `τ ≤ 1 / √(6 M)`. -/
theorem tau_le_inv_sqrt_six_mul {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ} {c₀ τ : ℝ}
    (hN : 1 ≤ N) (hM : 1 ≤ M) (hc₀ : 0 ≤ c₀)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hM_N : (M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N)
    (hτ : τ = Real.sqrt ((4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N))) :
    τ ≤ 1 / Real.sqrt (6 * M) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hμ_le : mutualCoherence A / 4 ≤ 1 / (16 * (M : ℝ)) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hsq_MN : ((M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N))) ^ 2 ≤ (Real.sqrt N) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hM_N 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hlog, Real.sq_sqrt hN_pos.le] at hsq_MN
  have hnoise_le : c₀ ^ 2 * Real.log N / N ≤ 1 / (16 * (M : ℝ)) := by
    have h1 : c₀ ^ 2 * Real.log N / N ≤ 1 / (16 * (M : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ hN_pos (by positivity)]
      nlinarith
    have h2 : 1 / (16 * (M : ℝ) ^ 2) ≤ 1 / (16 * (M : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    exact h1.trans h2
  have hrad_le : (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N) ≤
      1 / (6 * (M : ℝ)) := by
    have hsum : mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N ≤ 1 / (8 * (M : ℝ)) := by
      calc
        mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N
            ≤ 1 / (16 * (M : ℝ)) + 1 / (16 * (M : ℝ)) := add_le_add hμ_le hnoise_le
        _ = 1 / (8 * (M : ℝ)) := by ring
    calc
      (4 / 3 : ℝ) * (mutualCoherence A / 4 + c₀ ^ 2 * Real.log N / N)
          ≤ (4 / 3 : ℝ) * (1 / (8 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 1 / (6 * (M : ℝ)) := by ring
  have hsqrt := Real.sqrt_le_sqrt hrad_le
  rw [← hτ, one_div, Real.sqrt_inv] at hsqrt
  rwa [← one_div] at hsqrt

/-- For `1 ≤ M` and `0 < τ ≤ 1 / √(6 M)`, `0.03 √M < f(M, τ)`. -/
theorem three_hundredths_sqrt_lt_noiseThresholdFactor {M : ℕ} {τ : ℝ}
    (hM : 1 ≤ M) (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1 / Real.sqrt (6 * M)) :
    (3 / 100 : ℝ) * Real.sqrt M < noiseThresholdFactor M τ := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hsqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hM_pos
  have hτ_sq_le : τ ^ 2 ≤ 1 / (6 * (M : ℝ)) := by
    calc
      τ ^ 2 ≤ (1 / Real.sqrt (6 * (M : ℝ))) ^ 2 := pow_le_pow_left₀ hτ_pos.le hτ_le 2
      _ = 1 / (6 * (M : ℝ)) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hτ_sq_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
  have h16 : 1 / (6 * (M : ℝ)) ≤ 1 / 6 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hτ_sq_lt_one : τ ^ 2 < 1 := by linarith
  have hratio_ge : 5 * (M : ℝ) ≤ (1 - τ ^ 2) / τ ^ 2 := by
    rw [le_div_iff₀ hτ_sq_pos]
    have hmul : τ ^ 2 * (6 * (M : ℝ)) ≤ 1 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 6 * (M : ℝ))).mp hτ_sq_le
      linarith
    nlinarith
  have hsqrt_ratio : Real.sqrt 5 * Real.sqrt M ≤ Real.sqrt ((1 - τ ^ 2) / τ ^ 2) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hratio_ge
  have hsqrt_first : Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) ≤
      (Real.sqrt 5 / 2) * Real.sqrt M := by
    have hinner : (5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ)) ≤ (5 / 4 : ℝ) * M := by
      have hhalf : 1 / (2 * (M : ℝ)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc
      Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ)))
          ≤ Real.sqrt ((5 / 4 : ℝ) * M) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (5 / 4 : ℝ) * Real.sqrt M := Real.sqrt_mul (by norm_num) _
      _ = (Real.sqrt 5 / 2) * Real.sqrt M := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hsqrt5_gt : (2236 / 1000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsqrt12_gt : (3464 / 1000 : ℝ) < Real.sqrt 12 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv12_lt : 1 / Real.sqrt 12 < 1000 / 3464 := by
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
    linarith
  have hF_ge : (83 / 1000 : ℝ) * Real.sqrt M ≤
      (2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) -
        (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
          (1 / Real.sqrt 12) * Real.sqrt M) := by
    have hc : (83 / 1000 : ℝ) ≤ Real.sqrt 5 / 6 - 1 / Real.sqrt 12 := by linarith
    calc
      (83 / 1000 : ℝ) * Real.sqrt M
          ≤ (Real.sqrt 5 / 6 - 1 / Real.sqrt 12) * Real.sqrt M :=
        mul_le_mul_of_nonneg_right hc hsqrtM_pos.le
      _ = (2 / 3 : ℝ) * (Real.sqrt 5 * Real.sqrt M) -
            ((Real.sqrt 5 / 2) * Real.sqrt M + (1 / Real.sqrt 12) * Real.sqrt M) := by ring
      _ ≤ (2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) -
            (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
              (1 / Real.sqrt 12) * Real.sqrt M) := by
        linarith
  have hG_pos : 0 < (4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1 := by
    have := Real.sqrt_nonneg (1 - τ ^ 2)
    linarith
  have hG_le : (4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1 ≤ 7 / 3 := by
    have hle1 : Real.sqrt (1 - τ ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    linarith
  rw [noiseThresholdFactor_def, lt_div_iff₀ hG_pos]
  calc
    (3 / 100 : ℝ) * Real.sqrt M * ((4 / 3 : ℝ) * Real.sqrt (1 - τ ^ 2) + 1)
        ≤ (3 / 100 : ℝ) * Real.sqrt M * (7 / 3) :=
      mul_le_mul_of_nonneg_left hG_le (by positivity)
    _ = (7 / 100 : ℝ) * Real.sqrt M := by ring
    _ < (83 / 1000 : ℝ) * Real.sqrt M := by linarith
    _ ≤ (2 / 3 : ℝ) * Real.sqrt ((1 - τ ^ 2) / τ ^ 2) -
          (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) +
            (1 / Real.sqrt 12) * Real.sqrt M) := hF_ge

/-! ### Gram Inverse Operator Norm and Orthogonal Projection Helpers -/

private def subGram {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    Matrix S S ℂ :=
  (submatrix A S)ᴴ * submatrix A S

private lemma subGram_isHermitian {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (S : Finset (Fin K)) :
    (subGram A S).IsHermitian := by
  ext i j
  simp only [subGram, Matrix.conjTranspose_apply, Matrix.mul_apply, submatrix_apply,
    star_sum, star_mul, star_star]

private lemma subGram_isUnit_and_inv_norm_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    (hA : HasUnitColumns A) {S : Finset (Fin K)} (hS : S.card ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) :
    IsUnit (subGram A S) ∧ ‖(subGram A S)⁻¹‖ ≤ 4 / 3 := by
  have hH : (subGram A S - 1).IsHermitian := (subGram_isHermitian A S).sub Matrix.isHermitian_one
  have hrow : ∀ i : S, ‖(subGram A S - 1) i i‖ + (subGram A S - 1).offDiagRowSum i ≤ 1 / 4 := by
    intro i
    have hdiag : (subGram A S - 1) i i = 0 := by
      have hi : ⟪col A i.1, col A i.1⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hA i.1]
        norm_num
      simp only [subGram, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        submatrix_apply, Matrix.one_apply, ↓reduceIte, PiLp.inner_apply, RCLike.inner_apply,
        col_apply, RCLike.star_def] at hi ⊢
      have hi' : ∑ j : Fin N, starRingEnd ℂ (A j i.1) * A j i.1 = 1 := by
        simpa [mul_comm] using hi
      rw [hi', sub_self]
    rw [hdiag, norm_zero, zero_add, Matrix.offDiagRowSum_def]
    have hterm : ∀ j ∈ Finset.univ.erase i, ‖(subGram A S - 1) i j‖ ≤ mutualCoherence A := by
      intro j hj
      have hij : i.1 ≠ j.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h.symm)
      have hentry : (subGram A S - 1) i j = ⟪col A i.1, col A j.1⟫_ℂ := by
        simp only [subGram, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          submatrix_apply, Matrix.one_apply, Subtype.ext_iff, hij, ↓reduceIte, sub_zero,
          PiLp.inner_apply, RCLike.inner_apply, col_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ring
      rw [hentry]
      exact norm_inner_col_le_mutualCoherence A hij
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ M := by
      have hle : (Finset.univ.erase i).card ≤ M := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_coe]
        exact (Nat.sub_le _ _).trans hS
      exact Nat.cast_le.mpr hle
    calc
      ∑ j ∈ Finset.univ.erase i, ‖(subGram A S - 1) i j‖
          ≤ ∑ _j ∈ Finset.univ.erase i, mutualCoherence A := Finset.sum_le_sum hterm
      _ = ((Finset.univ.erase i).card : ℝ) * mutualCoherence A := by simp
      _ ≤ (M : ℝ) * mutualCoherence A :=
        mul_le_mul_of_nonneg_right hcard (mutualCoherence_nonneg A)
      _ ≤ 1 / 4 := hM_coh
  obtain ⟨hu, hinv⟩ :=
    hH.isUnit_and_l2_opNorm_inv_le_of_sub_one_opNorm_lt_one (by norm_num) (by norm_num) hrow
  exact ⟨hu, hinv.trans_eq (by norm_num)⟩

private lemma inner_toLp_mulVec {N : ℕ} {ι : Type*} [Fintype ι] (B : Matrix (Fin N) ι ℂ)
    (y : EuclideanSpace ℂ (Fin N)) (v : EuclideanSpace ℂ ι) :
    ⟪y, WithLp.toLp 2 (B *ᵥ v.ofLp)⟫_ℂ = ⟪WithLp.toLp 2 (Bᴴ *ᵥ y.ofLp), v⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul, map_sum, map_mul,
    RCLike.star_def, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  ring

private lemma starProjection_inner_eq_gram_inv {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    (hA : HasUnitColumns A) {S : Finset (Fin K)} (hS : S.card ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (y z : EuclideanSpace ℂ (Fin N)) :
    ⟪y, (colSpan A S).starProjection z⟫_ℂ =
      ⟪WithLp.toLp 2 ((submatrix A S)ᴴ *ᵥ y.ofLp),
        Matrix.toEuclideanCLM (n := S) (𝕜 := ℂ) (subGram A S)⁻¹
          (WithLp.toLp 2 ((submatrix A S)ᴴ *ᵥ z.ofLp))⟫_ℂ := by
  have hgram := (subGram_isUnit_and_inv_norm_le hA hS hM_coh).1
  have hz_lp : WithLp.toLp 2 z.ofLp = z := WithLp.toLp_ofLp (p := 2) z
  have hmv : submatrixProj A S *ᵥ z.ofLp =
      submatrix A S *ᵥ ((subGram A S)⁻¹ *ᵥ ((submatrix A S)ᴴ *ᵥ z.ofLp)) := by
    ext r
    simp only [submatrixProj_def, subGram, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul, mul_assoc]
    let f : Fin N → S → S → ℂ := fun x x_1 x_2 ↦
      submatrix A S r x_2 *
        (((submatrix A S)ᴴ * submatrix A S)⁻¹ x_2 x_1 * ((submatrix A S)ᴴ x_1 x * z.ofLp x))
    calc
      ∑ x : Fin N, ∑ x_1 : S, ∑ x_2 : S, f x x_1 x_2
          = ∑ x_1 : S, ∑ x : Fin N, ∑ x_2 : S, f x x_1 x_2 := Finset.sum_comm
      _ = ∑ x_1 : S, ∑ x_2 : S, ∑ x : Fin N, f x x_1 x_2 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x_2 : S, ∑ x_1 : S, ∑ x : Fin N, f x x_1 x_2 := Finset.sum_comm
  rw [← toEuclideanCLM_submatrixProj_eq_starProjection A S hgram, ← hz_lp,
    Matrix.toEuclideanCLM_toLp, hmv]
  exact inner_toLp_mulVec (submatrix A S) y
    (WithLp.toLp 2 ((subGram A S)⁻¹ *ᵥ ((submatrix A S)ᴴ *ᵥ z.ofLp)))

private lemma starProjection_self_adjoint {N : ℕ} (L : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (y z : EuclideanSpace ℂ (Fin N)) :
    ⟪y, L.starProjection z⟫_ℂ = ⟪L.starProjection y, z⟫_ℂ := by
  have hy : y - L.starProjection y ∈ Lᗮ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := L) y
    have heq : y - L.starProjection y = Lᗮ.starProjection y := sub_eq_of_eq_add' hsum.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem Lᗮ y
  have hz : z - L.starProjection z ∈ Lᗮ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := L) z
    have heq : z - L.starProjection z = Lᗮ.starProjection z := sub_eq_of_eq_add' hsum.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem Lᗮ z
  rw [Submodule.mem_orthogonal] at hy hz
  have h1 : ⟪L.starProjection y, z - L.starProjection z⟫_ℂ = 0 :=
    hz (L.starProjection y) (Submodule.starProjection_apply_mem L y)
  have h2 : ⟪L.starProjection z, y - L.starProjection y⟫_ℂ = 0 :=
    hy (L.starProjection z) (Submodule.starProjection_apply_mem L z)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_right, sub_eq_zero] at h2
  have h2' : ⟪y, L.starProjection z⟫_ℂ = ⟪L.starProjection y, L.starProjection z⟫_ℂ := by
    rw [← inner_conj_symm, h2, inner_conj_symm]
  exact h2'.trans h1.symm

private lemma norm_conjTranspose_submatrix_sdiff_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hx : (support x).card ≤ M) {Ω : Finset (Fin K)} (hΩ : Ω.card ≤ M)
    {i₁ : Fin K} (hmax : ∀ i ∈ support x \ Ω, ‖x i‖ ≤ ‖x i₁‖) :
    ‖WithLp.toLp 2 ((submatrix A Ω)ᴴ *ᵥ (∑ i ∈ support x \ Ω, x i • col A i).ofLp)‖ ≤
      (Real.sqrt M / 4) * ‖x i₁‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_le : mutualCoherence A ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set w : EuclideanSpace ℂ Ω :=
    WithLp.toLp 2 ((submatrix A Ω)ᴴ *ᵥ (∑ i ∈ support x \ Ω, x i • col A i).ofLp)
  have hcomp : ∀ j : Ω, ‖w.ofLp j‖ ≤ ‖x i₁‖ / 4 := fun j ↦ by
    have hinner : w.ofLp j = ⟪col A j.1, ∑ i ∈ support x \ Ω, x i • col A i⟫_ℂ := by
      simp only [w, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, submatrix_apply,
        PiLp.inner_apply, RCLike.inner_apply, col_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have heq : w.ofLp j = ∑ i ∈ support x \ Ω, x i * ⟪col A j.1, col A i⟫_ℂ := by
      rw [hinner, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, mul_comm]
    rw [heq]
    have hcard : ((support x \ Ω).card : ℝ) ≤ M :=
      Nat.cast_le.mpr
        ((Finset.card_le_card (Finset.sdiff_subset (s := support x) (t := Ω))).trans hx)
    calc
      ‖∑ i ∈ support x \ Ω, x i * ⟪col A j.1, col A i⟫_ℂ‖
          ≤ ∑ i ∈ support x \ Ω, ‖x i‖ * ‖⟪col A j.1, col A i⟫_ℂ‖ := by
            simpa [norm_mul] using norm_sum_le (support x \ Ω) fun i ↦ x i * ⟪col A j.1, col A i⟫_ℂ
      _ ≤ ∑ _i ∈ support x \ Ω, ‖x i₁‖ * (1 / (4 * (M : ℝ))) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hji : j.1 ≠ i := fun h ↦ (Finset.mem_sdiff.mp hi).2 (h ▸ j.2)
            exact mul_le_mul (hmax i hi) ((norm_inner_col_le_mutualCoherence A hji).trans hμ_le)
              (norm_nonneg _) (norm_nonneg _)
      _ = ((support x \ Ω).card : ℝ) * (‖x i₁‖ * (1 / (4 * (M : ℝ)))) := by simp
      _ ≤ (M : ℝ) * (‖x i₁‖ * (1 / (4 * (M : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ‖x i₁‖ / 4 := by field_simp [hM_pos.ne']
  have hsq : ‖w‖ ^ 2 ≤ ((Real.sqrt M / 4) * ‖x i₁‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ j : Ω, ‖w.ofLp j‖ ^ 2 ≤ ∑ _j : Ω, (‖x i₁‖ / 4) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
      _ = (Ω.card : ℝ) * (‖x i₁‖ / 4) ^ 2 := by simp
      _ ≤ (M : ℝ) * (‖x i₁‖ / 4) ^ 2 :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hΩ) (sq_nonneg _)
      _ = (Real.sqrt M ^ 2 / 16) * ‖x i₁‖ ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg M)]
        ring
      _ = ((Real.sqrt M / 4) * ‖x i₁‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-! ### Six Intermediate Bounds from Section 3.3 -/

/-- **Section 3.3 Bound 1**:
`|⟪a_{i₁}, ∑_{i ∈ Ω^c \ {i₁}} x_i a_i⟫| ≤ ((M - 1) / (4 M)) ‖x_{i₁}‖`. -/
theorem norm_inner_col_sum_sdiff_erase_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} (hM : 1 ≤ M) (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4)
    (hx : (support x).card ≤ M) {Ω : Finset (Fin K)} {i₁ : Fin K} (hi₁ : i₁ ∈ support x \ Ω)
    (hmax : ∀ i ∈ support x \ Ω, ‖x i‖ ≤ ‖x i₁‖) :
    ‖⟪col A i₁, ∑ i ∈ (support x \ Ω).erase i₁, x i • col A i⟫_ℂ‖ ≤
      ((M - 1 : ℝ) / (4 * M)) * ‖x i₁‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_le : mutualCoherence A ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  set ΩcRest := (support x \ Ω).erase i₁
  have hcard : (ΩcRest.card : ℝ) ≤ (M : ℝ) - 1 := by
    have hle : ΩcRest.card ≤ M - 1 := by
      dsimp only [ΩcRest]
      rw [Finset.card_erase_of_mem hi₁]
      exact Nat.sub_le_sub_right
        ((Finset.card_le_card (Finset.sdiff_subset (s := support x) (t := Ω))).trans hx) 1
    have hcast : (ΩcRest.card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub hM, Nat.cast_one] at hcast
  rw [inner_sum]
  calc
    ‖∑ i ∈ ΩcRest, ⟪col A i₁, x i • col A i⟫_ℂ‖
        ≤ ∑ i ∈ ΩcRest, ‖x i‖ * ‖⟪col A i₁, col A i⟫_ℂ‖ := by
          simpa [inner_smul_right, norm_mul] using
            norm_sum_le ΩcRest fun i ↦ ⟪col A i₁, x i • col A i⟫_ℂ
    _ ≤ ∑ _i ∈ ΩcRest, ‖x i₁‖ * (1 / (4 * (M : ℝ))) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : i₁ ≠ i := (Finset.ne_of_mem_erase hi).symm
          exact mul_le_mul (hmax i (Finset.mem_of_mem_erase hi))
            ((norm_inner_col_le_mutualCoherence A hne).trans hμ_le) (norm_nonneg _) (norm_nonneg _)
    _ = (ΩcRest.card : ℝ) * (‖x i₁‖ * (1 / (4 * (M : ℝ)))) := by simp
    _ ≤ ((M : ℝ) - 1) * (‖x i₁‖ * (1 / (4 * (M : ℝ)))) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = ((M - 1 : ℝ) / (4 * M)) * ‖x i₁‖ := by ring

/-- **Section 3.3 Bound 2**:
`|⟪a_{i₁}, P_Ω (∑_{i ∈ Ω^c} x_i a_i)⟫| ≤ ‖x_{i₁}‖ / 12`. -/
theorem norm_inner_col_starProjection_sum_sdiff_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) (hx : (support x).card ≤ M)
    {Ω : Finset (Fin K)} (hΩ : Ω.card ≤ M) {i₁ : Fin K} (hi₁_not_Ω : i₁ ∉ Ω)
    (hmax : ∀ i ∈ support x \ Ω, ‖x i‖ ≤ ‖x i₁‖) :
    ‖⟪col A i₁, (colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i)⟫_ℂ‖ ≤
      ‖x i₁‖ / 12 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_le : mutualCoherence A ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [starProjection_inner_eq_gram_inv hA hΩ hM_coh]
  set u : EuclideanSpace ℂ Ω := WithLp.toLp 2 ((submatrix A Ω)ᴴ *ᵥ (col A i₁).ofLp)
  set w : EuclideanSpace ℂ Ω :=
    WithLp.toLp 2 ((submatrix A Ω)ᴴ *ᵥ (∑ i ∈ support x \ Ω, x i • col A i).ofLp)
  have hu_le : ‖u‖ ≤ 1 / (4 * Real.sqrt M) := by
    have hsq : ‖u‖ ^ 2 ≤ (1 / (4 * Real.sqrt M)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcomp : ∀ j : Ω, ‖u.ofLp j‖ ≤ 1 / (4 * (M : ℝ)) := fun j ↦ by
        have heq : u.ofLp j = ⟪col A j.1, col A i₁⟫_ℂ := by
          simp only [u, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, submatrix_apply,
            PiLp.inner_apply, RCLike.inner_apply, col_apply, RCLike.star_def]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        rw [heq]
        have hji : j.1 ≠ i₁ := fun h ↦ hi₁_not_Ω (h ▸ j.2)
        exact (norm_inner_col_le_mutualCoherence A hji).trans hμ_le
      calc
        ∑ j : Ω, ‖u.ofLp j‖ ^ 2 ≤ ∑ _j : Ω, (1 / (4 * (M : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
        _ = (Ω.card : ℝ) * (1 / (4 * (M : ℝ))) ^ 2 := by simp
        _ ≤ (M : ℝ) * (1 / (4 * (M : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hΩ) (sq_nonneg _)
        _ = 1 / (16 * (M : ℝ)) := by field_simp [hM_pos.ne']; ring
        _ = 1 / (16 * Real.sqrt M ^ 2) := by rw [Real.sq_sqrt (Nat.cast_nonneg M)]
        _ = (1 / (4 * Real.sqrt M)) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hinv_le : ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹‖ ≤ 4 / 3 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (subGram_isUnit_and_inv_norm_le hA hΩ hM_coh).2
  have hw_le : ‖w‖ ≤ (Real.sqrt M / 4) * ‖x i₁‖ :=
    norm_conjTranspose_submatrix_sdiff_le hM hM_coh hx hΩ hmax
  have hsqrtM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
  calc
    ‖⟪u, Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹ w⟫_ℂ‖
        ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹ w‖ :=
          norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹‖ * ‖w‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
    _ ≤ (1 / (4 * Real.sqrt M)) * ((4 / 3) * ((Real.sqrt M / 4) * ‖x i₁‖)) := by
          refine mul_le_mul hu_le ?_ (by positivity) (by positivity)
          exact mul_le_mul hinv_le hw_le (norm_nonneg w) (by norm_num)
    _ = ‖x i₁‖ / 12 := by
          field_simp [hsqrtM_ne]
          ring

/-- **Section 3.3 Bound 3**:
`|⟪a_{i₁}, (I - P_Ω) e⟫| ≤ (4 / 3) τ ‖e‖`, proved via `P_Ω a_{i₁} = ∑_{j ∈ Ω} ξ_j a_j`
with `‖ξ‖_∞ ≤ 1 / (3 M)` and `‖ξ‖_1 ≤ 1 / 3`. -/
theorem norm_inner_col_orthCompProj_noise_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {e : EuclideanSpace ℂ (Fin N)} {τ : ℝ} (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) {Ω : Finset (Fin K)} (hΩ : Ω.card ≤ M)
    {i₁ : Fin K} (hi₁_not_Ω : i₁ ∉ Ω) (hnoise : ∀ i : Fin K, ‖⟪col A i, e⟫_ℂ‖ ≤ τ * ‖e‖) :
    ‖⟪col A i₁, orthCompProj A Ω e⟫_ℂ‖ ≤ (4 / 3 : ℝ) * τ * ‖e‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  have hμ_le : mutualCoherence A ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hτe_nonneg : 0 ≤ τ * ‖e‖ := (norm_nonneg _).trans (hnoise i₁)
  rw [orthCompProj_apply, inner_sub_right, starProjection_self_adjoint, ← inner_sub_left]
  by_cases hΩ_empty : Ω = ∅
  · subst hΩ_empty
    simp only [colSpan_empty, Submodule.starProjection_bot, zero_apply, sub_zero]
    exact (hnoise i₁).trans (by linarith)
  · have hΩ_nonempty : Ω.Nonempty := Finset.nonempty_iff_ne_empty.mpr hΩ_empty
    have : Nonempty Ω := hΩ_nonempty.to_subtype
    have hgram := (subGram_isUnit_and_inv_norm_le hA hΩ hM_coh).1
    set ξ : Ω → ℂ := (subGram A Ω)⁻¹ *ᵥ ((submatrix A Ω)ᴴ *ᵥ (col A i₁).ofLp)
    have hproj_eq : (colSpan A Ω).starProjection (col A i₁) = ∑ j : Ω, ξ j • col A j.1 := by
      have hcol_lp : WithLp.toLp 2 (col A i₁).ofLp = col A i₁ :=
        WithLp.toLp_ofLp (p := 2) (col A i₁)
      have hmv : submatrixProj A Ω *ᵥ (col A i₁).ofLp = submatrix A Ω *ᵥ ξ := by
        rw [submatrixProj_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        rfl
      rw [← toEuclideanCLM_submatrixProj_eq_starProjection A Ω hgram, ← hcol_lp,
        Matrix.toEuclideanCLM_toLp, hmv]
      ext r
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have horth : ∀ k : Ω, ⟪∑ j : Ω, ξ j • col A j.1, col A k.1⟫_ℂ = ⟪col A i₁, col A k.1⟫_ℂ := by
      intro k
      rw [← hproj_eq]
      have hdiff : col A i₁ - (colSpan A Ω).starProjection (col A i₁) ∈ (colSpan A Ω)ᗮ := by
        have hsum := Submodule.starProjection_add_starProjection_orthogonal
          (K := colSpan A Ω) (col A i₁)
        have heq : col A i₁ - (colSpan A Ω).starProjection (col A i₁) =
            (colSpan A Ω)ᗮ.starProjection (col A i₁) := sub_eq_of_eq_add' hsum.symm
        rw [heq]
        exact Submodule.starProjection_apply_mem (colSpan A Ω)ᗮ (col A i₁)
      rw [Submodule.mem_orthogonal] at hdiff
      have h0 := hdiff (col A k.1) (col_mem_colSpan A k.2)
      rw [inner_sub_right, sub_eq_zero] at h0
      have h0' := congrArg (starRingEnd ℂ) h0.symm
      simpa [inner_conj_symm] using h0'
    obtain ⟨jStar, _, hjStar_max⟩ :=
      Finset.exists_max_image (Finset.univ : Finset Ω) (fun j : Ω ↦ ‖ξ j‖) Finset.univ_nonempty
    set ξMax := ‖ξ jStar‖
    have hξMax_nonneg : 0 ≤ ξMax := norm_nonneg _
    have hsplit_inner : ⟪∑ j : Ω, ξ j • col A j.1, col A jStar.1⟫_ℂ =
        starRingEnd ℂ (ξ jStar) +
          ∑ j ∈ Finset.univ.erase jStar, starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ := by
      rw [sum_inner, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ jStar)]
      congr 1
      · rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hA jStar.1]
        norm_num
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [inner_smul_left]
    have hoff_le : ‖∑ j ∈ Finset.univ.erase jStar,
        starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ‖ ≤ (1 / 4 : ℝ) * ξMax := by
      have hcard : ((Finset.univ.erase jStar).card : ℝ) ≤ M := by
        have hle : (Finset.univ.erase jStar).card ≤ M := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ, Fintype.card_coe]
          exact (Nat.sub_le _ _).trans hΩ
        exact Nat.cast_le.mpr hle
      calc
        ‖∑ j ∈ Finset.univ.erase jStar, starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ‖
            ≤ ∑ j ∈ Finset.univ.erase jStar, ‖ξ j‖ * ‖⟪col A j.1, col A jStar.1⟫_ℂ‖ := by
              simpa [norm_mul] using norm_sum_le (Finset.univ.erase jStar) fun j ↦
                starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ
        _ ≤ ∑ _j ∈ Finset.univ.erase jStar, ξMax * (1 / (4 * (M : ℝ))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hne : j.1 ≠ jStar.1 := fun h ↦ (Finset.ne_of_mem_erase hj) (Subtype.ext h)
              exact mul_le_mul (hjStar_max j (Finset.mem_univ j))
                ((norm_inner_col_le_mutualCoherence A hne).trans hμ_le) (norm_nonneg _)
                hξMax_nonneg
        _ = ((Finset.univ.erase jStar).card : ℝ) * (ξMax * (1 / (4 * (M : ℝ)))) := by simp
        _ ≤ (M : ℝ) * (ξMax * (1 / (4 * (M : ℝ)))) :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = (1 / 4 : ℝ) * ξMax := by field_simp [hM_pos.ne']
    have hdiag_le : ξMax ≤ 1 / (4 * (M : ℝ)) + (1 / 4 : ℝ) * ξMax := by
      have htri := norm_add_le
        (⟪∑ j : Ω, ξ j • col A j.1, col A jStar.1⟫_ℂ)
        (-(∑ j ∈ Finset.univ.erase jStar, starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ))
      have hdiff_eq : ⟪∑ j : Ω, ξ j • col A j.1, col A jStar.1⟫_ℂ -
          ∑ j ∈ Finset.univ.erase jStar, starRingEnd ℂ (ξ j) * ⟪col A j.1, col A jStar.1⟫_ℂ =
          starRingEnd ℂ (ξ jStar) := by
        rw [hsplit_inner, add_sub_cancel_right]
      rw [← sub_eq_add_neg, hdiff_eq, RCLike.norm_conj, norm_neg] at htri
      change ξMax ≤ _ at htri
      have hi1_ne : i₁ ≠ jStar.1 := fun h ↦ hi₁_not_Ω (h ▸ jStar.2)
      have hleft_le : ‖⟪∑ j : Ω, ξ j • col A j.1, col A jStar.1⟫_ℂ‖ ≤ 1 / (4 * (M : ℝ)) := by
        rw [horth jStar]
        exact (norm_inner_col_le_mutualCoherence A hi1_ne).trans hμ_le
      linarith
    have hξ_inf : ξMax ≤ 1 / (3 * (M : ℝ)) := by
      have : (3 / 4 : ℝ) * ξMax ≤ 1 / (4 * (M : ℝ)) := by linarith
      rw [le_div_iff₀ (by positivity)] at this ⊢
      linarith
    have hξ_l1 : ∑ j : Ω, ‖ξ j‖ ≤ 1 / 3 := by
      calc
        ∑ j : Ω, ‖ξ j‖ ≤ ∑ _j : Ω, ξMax :=
          Finset.sum_le_sum fun j _ ↦ hjStar_max j (Finset.mem_univ j)
        _ = (Ω.card : ℝ) * ξMax := by simp
        _ ≤ (M : ℝ) * (1 / (3 * (M : ℝ))) :=
          mul_le_mul (Nat.cast_le.mpr hΩ) hξ_inf hξMax_nonneg (Nat.cast_nonneg M)
        _ = 1 / 3 := by field_simp [hM_pos.ne']
    rw [hproj_eq, inner_sub_left, sum_inner]
    calc
      ‖⟪col A i₁, e⟫_ℂ - ∑ j : Ω, ⟪ξ j • col A j.1, e⟫_ℂ‖
          ≤ ‖⟪col A i₁, e⟫_ℂ‖ + ‖∑ j : Ω, ⟪ξ j • col A j.1, e⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ τ * ‖e‖ + ∑ j : Ω, ‖ξ j‖ * ‖⟪col A j.1, e⟫_ℂ‖ := by
            refine add_le_add (hnoise i₁) ?_
            simpa [inner_smul_left, norm_mul] using
              norm_sum_le (Finset.univ : Finset Ω) fun j ↦ ⟪ξ j • col A j.1, e⟫_ℂ
      _ ≤ τ * ‖e‖ + ∑ j : Ω, ‖ξ j‖ * (τ * ‖e‖) := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
            exact mul_le_mul_of_nonneg_left (hnoise j.1) (norm_nonneg _)
      _ = τ * ‖e‖ + (∑ j : Ω, ‖ξ j‖) * (τ * ‖e‖) := by rw [Finset.sum_mul]
      _ ≤ τ * ‖e‖ + (1 / 3 : ℝ) * (τ * ‖e‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hξ_l1 hτe_nonneg)
      _ = (4 / 3 : ℝ) * τ * ‖e‖ := by ring

/-- **Section 3.3 Bound 4**:
`‖∑_{i ∈ Ω^c \ {i₁}} x_i a_i‖₂ ≤ √((5/4) M - 7/4 + 1/(2 M)) ‖x_{i₁}‖`. -/
theorem norm_sum_sdiff_erase_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) (hx : (support x).card ≤ M)
    {Ω : Finset (Fin K)} {i₁ : Fin K} (hi₁ : i₁ ∈ support x \ Ω)
    (hmax : ∀ i ∈ support x \ Ω, ‖x i‖ ≤ ‖x i₁‖) :
    ‖∑ i ∈ (support x \ Ω).erase i₁, x i • col A i‖ ≤
      Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hμ_le : mutualCoherence A ≤ 1 / (4 * (M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcoeff_nonneg : 0 ≤ (5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ)) := by
    rw [show (5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ)) =
        (5 * (M : ℝ) - 2) * ((M : ℝ) - 1) / (4 * (M : ℝ)) by field_simp [hM_pos.ne']; ring]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
  set ΩcRest := (support x \ Ω).erase i₁
  set Svec := ∑ i ∈ ΩcRest, x i • col A i
  have hnorm_sq : ‖Svec‖ ^ 2 ≤ ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ ^ 2 := by
    have hre : ‖Svec‖ ^ 2 ≤ ‖⟪Svec, Svec⟫_ℂ‖ := by
      have hr : ‖Svec‖ ^ 2 = RCLike.re ⟪Svec, Svec⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      rw [hr]
      exact RCLike.re_le_norm _
    have hsum : ‖⟪Svec, Svec⟫_ℂ‖ ≤
        ∑ _i ∈ ΩcRest,
          (‖x i₁‖ ^ 2 + ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2) := by
      have hexp : ⟪Svec, Svec⟫_ℂ =
          ∑ i ∈ ΩcRest, ∑ j ∈ ΩcRest, starRingEnd ℂ (x i) * x j * ⟪col A i, col A j⟫_ℂ := by
        simp only [Svec, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hexp]
      refine (norm_sum_le ΩcRest _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      rw [← Finset.add_sum_erase ΩcRest _ hi]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, RCLike.norm_conj, inner_self_eq_norm_sq_to_K, hA i]
        norm_num
        rw [← sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (hmax i (Finset.mem_of_mem_erase hi)) 2
      · calc
          ‖∑ j ∈ ΩcRest.erase i, starRingEnd ℂ (x i) * x j * ⟪col A i, col A j⟫_ℂ‖
              ≤ ∑ j ∈ ΩcRest.erase i, ‖x i‖ * ‖x j‖ * ‖⟪col A i, col A j⟫_ℂ‖ := by
                simpa [norm_mul] using norm_sum_le (ΩcRest.erase i) fun j ↦
                  starRingEnd ℂ (x i) * x j * ⟪col A i, col A j⟫_ℂ
          _ ≤ ∑ _j ∈ ΩcRest.erase i, ‖x i₁‖ * ‖x i₁‖ * (1 / (4 * (M : ℝ))) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
                refine mul_le_mul
                  (mul_le_mul (hmax i (Finset.mem_of_mem_erase hi))
                    (hmax j (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)))
                    (norm_nonneg _) (norm_nonneg _))
                  ((norm_inner_col_le_mutualCoherence A hne).trans hμ_le) (norm_nonneg _)
                  (by positivity)
          _ = ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2 := by
                rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
                ring
    have hcard_le : ΩcRest.card ≤ M - 1 := by
      dsimp only [ΩcRest]
      rw [Finset.card_erase_of_mem hi₁]
      exact Nat.sub_le_sub_right
        ((Finset.card_le_card (Finset.sdiff_subset (s := support x) (t := Ω))).trans hx) 1
    have hcomb : (ΩcRest.card : ℝ) *
        (‖x i₁‖ ^ 2 + ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2) ≤
        ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ ^ 2 := by
      by_cases hc0 : ΩcRest.card = 0
      · simp only [hc0, Nat.cast_zero, zero_mul]
        exact mul_nonneg hcoeff_nonneg (sq_nonneg _)
      · have hc1 : 1 ≤ ΩcRest.card := Nat.one_le_iff_ne_zero.mpr hc0
        have hM2 : 2 ≤ M := by omega
        have hc_cast : (ΩcRest.card : ℝ) ≤ (M : ℝ) - 1 := by
          have : (ΩcRest.card : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hcard_le
          rwa [Nat.cast_sub hM, Nat.cast_one] at this
        have hc1_cast : ((ΩcRest.card - 1 : ℕ) : ℝ) ≤ (M : ℝ) - 2 := by
          have hsub2 : ΩcRest.card - 1 ≤ M - 2 := by omega
          have : ((ΩcRest.card - 1 : ℕ) : ℝ) ≤ ((M - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hsub2
          rwa [Nat.cast_sub hM2, Nat.cast_ofNat] at this
        have hquad : (ΩcRest.card : ℝ) +
            (ΩcRest.card : ℝ) * ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) ≤
            ((M : ℝ) - 1) + ((M : ℝ) - 1) * ((M : ℝ) - 2) * (1 / (4 * (M : ℝ))) := by
          have hmul1 : (ΩcRest.card : ℝ) * ((ΩcRest.card - 1 : ℕ) : ℝ) ≤
              ((M : ℝ) - 1) * ((M : ℝ) - 2) :=
            mul_le_mul hc_cast hc1_cast (Nat.cast_nonneg _) (by linarith)
          have hmul2 :=
            mul_le_mul_of_nonneg_right hmul1 (by positivity : (0 : ℝ) ≤ 1 / (4 * (M : ℝ)))
          linarith
        have hident : ((M : ℝ) - 1) + ((M : ℝ) - 1) * ((M : ℝ) - 2) * (1 / (4 * (M : ℝ))) =
            (5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ)) := by
          field_simp [hM_pos.ne']
          ring
        calc
          (ΩcRest.card : ℝ) *
              (‖x i₁‖ ^ 2 + ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2)
              = ((ΩcRest.card : ℝ) +
                  (ΩcRest.card : ℝ) * ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ)))) *
                  ‖x i₁‖ ^ 2 := by ring
          _ ≤ ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (hquad.trans_eq hident) (sq_nonneg _)
    calc
      ‖Svec‖ ^ 2 ≤ ‖⟪Svec, Svec⟫_ℂ‖ := hre
      _ ≤ ∑ _i ∈ ΩcRest,
            (‖x i₁‖ ^ 2 + ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2) := hsum
      _ = (ΩcRest.card : ℝ) *
            (‖x i₁‖ ^ 2 + ((ΩcRest.card - 1 : ℕ) : ℝ) * (1 / (4 * (M : ℝ))) * ‖x i₁‖ ^ 2) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ ^ 2 := hcomb
  have hsq_rhs : ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖ ^ 2 =
      (Real.sqrt ((5 / 4 : ℝ) * M - 7 / 4 + 1 / (2 * (M : ℝ))) * ‖x i₁‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hcoeff_nonneg]
  rw [hsq_rhs] at hnorm_sq
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

/-- **Section 3.3 Bound 5**:
`‖P_Ω (∑_{i ∈ Ω^c} x_i a_i)‖₂ ≤ (1 / √12) √M ‖x_{i₁}‖`. -/
theorem norm_starProjection_sum_sdiff_le {N K M : ℕ} {A : Matrix (Fin N) (Fin K) ℂ}
    {x : Fin K → ℂ} (hA : HasUnitColumns A) (hM : 1 ≤ M)
    (hM_coh : (M : ℝ) * mutualCoherence A ≤ 1 / 4) (hx : (support x).card ≤ M)
    {Ω : Finset (Fin K)} (hΩ : Ω.card ≤ M) {i₁ : Fin K}
    (hmax : ∀ i ∈ support x \ Ω, ‖x i‖ ≤ ‖x i₁‖) :
    ‖(colSpan A Ω).starProjection (∑ i ∈ support x \ Ω, x i • col A i)‖ ≤
      (1 / Real.sqrt 12) * Real.sqrt M * ‖x i₁‖ := by
  set y := ∑ i ∈ support x \ Ω, x i • col A i
  set p := (colSpan A Ω).starProjection y
  have horth_mem : y - p ∈ (colSpan A Ω)ᗮ := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := colSpan A Ω) y
    have heq : y - p = (colSpan A Ω)ᗮ.starProjection y := sub_eq_of_eq_add' hsum.symm
    rw [heq]
    exact Submodule.starProjection_apply_mem (colSpan A Ω)ᗮ y
  rw [Submodule.mem_orthogonal] at horth_mem
  have hpp_eq_yp : ⟪p, p⟫_ℂ = ⟪y, p⟫_ℂ := by
    have h0 : ⟪p, y - p⟫_ℂ = 0 := horth_mem p (Submodule.starProjection_apply_mem (colSpan A Ω) y)
    rw [inner_sub_right, sub_eq_zero] at h0
    exact h0.symm.trans (starProjection_self_adjoint (colSpan A Ω) y y).symm
  set w : EuclideanSpace ℂ Ω := WithLp.toLp 2 ((submatrix A Ω)ᴴ *ᵥ y.ofLp)
  have hw_le : ‖w‖ ≤ (Real.sqrt M / 4) * ‖x i₁‖ :=
    norm_conjTranspose_submatrix_sdiff_le hM hM_coh hx hΩ hmax
  have hinv_le : ‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹‖ ≤ 4 / 3 := by
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (subGram_isUnit_and_inv_norm_le hA hΩ hM_coh).2
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) M)
  have hsq12 : Real.sqrt 12 ^ 2 = 12 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)
  have hnorm_sq : ‖p‖ ^ 2 ≤ ((1 / Real.sqrt 12) * Real.sqrt M * ‖x i₁‖) ^ 2 := by
    have hre : ‖p‖ ^ 2 = RCLike.re ⟪y, p⟫_ℂ := by
      rw [← hpp_eq_yp, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
    rw [hre, starProjection_inner_eq_gram_inv hA hΩ hM_coh]
    calc
      RCLike.re ⟪w, Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹ w⟫_ℂ
          ≤ ‖⟪w, Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹ w⟫_ℂ‖ :=
            RCLike.re_le_norm _
      _ ≤ ‖w‖ * (‖Matrix.toEuclideanCLM (n := Ω) (𝕜 := ℂ) (subGram A Ω)⁻¹‖ * ‖w‖) :=
            (norm_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg w))
      _ ≤ ((Real.sqrt M / 4) * ‖x i₁‖) * ((4 / 3) * ((Real.sqrt M / 4) * ‖x i₁‖)) := by
            refine mul_le_mul hw_le ?_ (by positivity) (by positivity)
            exact mul_le_mul hinv_le hw_le (norm_nonneg w) (by norm_num)
      _ = (1 / 12 : ℝ) * (M : ℝ) * ‖x i₁‖ ^ 2 := by
            conv_rhs => rw [← hsqM]
            ring
      _ = (1 / Real.sqrt 12 ^ 2) * Real.sqrt M ^ 2 * ‖x i₁‖ ^ 2 := by rw [hsq12, hsqM]
      _ = ((1 / Real.sqrt 12) * Real.sqrt M * ‖x i₁‖) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hnorm_sq (by positivity)).2

/-- **Section 3.3 Bound 6**: `‖(I - P_Ω) e‖₂ ≤ ‖e‖₂`. -/
theorem norm_orthCompProj_le {N K : ℕ} (A : Matrix (Fin N) (Fin K) ℂ) (Ω : Finset (Fin K))
    (e : EuclideanSpace ℂ (Fin N)) :
    ‖orthCompProj A Ω e‖ ≤ ‖e‖ := by
  rw [orthCompProj_eq_orthogonal_starProjection]
  exact Submodule.norm_starProjection_apply_le _ e

end

end Papers.arxiv_2103_11893
