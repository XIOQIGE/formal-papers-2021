module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08871.SystemModel.Channel

/-!
# Path-Loss Scaling Factor and Effective LoS RIS Coupling

This module defines `deltaFactor` and `effectiveLoSCoeff` (`arXiv:2103.08871v2`, Section III).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open scoped Matrix

/-- Path-loss and Rician scaling factor `δ_c = ε β_c / ((K_G + 1)(K_c + 1))`. -/
@[expose]
def deltaFactor (ε β_k K_G K_k : ℝ) : ℝ :=
  ε * β_k / ((K_G + 1) * (K_k + 1))

/-- Defining equation for `deltaFactor`. -/
theorem deltaFactor_def (ε β_k K_G K_k : ℝ) :
    deltaFactor ε β_k K_G K_k = ε * β_k / ((K_G + 1) * (K_k + 1)) :=
  rfl

/-- Nonnegativity of `deltaFactor` under nonnegative path losses and Rician factors. -/
theorem deltaFactor_nonneg {ε β_k K_G K_k : ℝ} (hε : 0 ≤ ε) (hβ : 0 ≤ β_k)
    (hKG : 0 ≤ K_G) (hKk : 0 ≤ K_k) :
    0 ≤ deltaFactor ε β_k K_G K_k := by
  rw [deltaFactor_def]; positivity

/-- Effective LoS RIS coupling coefficient `ψ_c(Φ) = a_N(φ_r)^H Φ^H a_N(φ_c)`. -/
@[expose]
def effectiveLoSCoeff (N : ℕ) (spacingRatio φ_r φ_c : ℝ) (θ : Fin N → ℝ) : ℂ :=
  star (ulaSteeringVec N spacingRatio φ_r) ⬝ᵥ
    ((risPhaseMatrix θ)ᴴ *ᵥ ulaSteeringVec N spacingRatio φ_c)

/-- Defining equation for `effectiveLoSCoeff`. -/
theorem effectiveLoSCoeff_def (N : ℕ) (spacingRatio φ_r φ_c : ℝ) (θ : Fin N → ℝ) :
    effectiveLoSCoeff N spacingRatio φ_r φ_c θ =
      star (ulaSteeringVec N spacingRatio φ_r) ⬝ᵥ
        ((risPhaseMatrix θ)ᴴ *ᵥ ulaSteeringVec N spacingRatio φ_c) :=
  rfl

/-- Explicit exponential sum representation of `effectiveLoSCoeff`. -/
theorem effectiveLoSCoeff_eq_sum (N : ℕ) (spacingRatio φ_r φ_c : ℝ) (θ : Fin N → ℝ) :
    effectiveLoSCoeff N spacingRatio φ_r φ_c θ =
      ∑ n : Fin N, Complex.exp
        (2 * Real.pi * spacingRatio * (n : ℕ) * (Real.sin φ_c - Real.sin φ_r) * Complex.I -
          (θ n : ℂ) * Complex.I) := by
  rw [effectiveLoSCoeff_def, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single n]
  · simp only [Matrix.conjTranspose_apply, risPhaseMatrix_apply, ↓reduceIte,
      ulaSteeringVec_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
      Complex.conj_I, mul_neg]
    push_cast; ring
  · intro m _ hmn; simp [Matrix.conjTranspose_apply, risPhaseMatrix_apply, hmn]
  · intro hn; exact absurd (Finset.mem_univ n) hn

/-- Triangle-inequality modulus bound `‖ψ_c(Φ)‖ ≤ N` on the effective LoS RIS coupling. -/
theorem norm_effectiveLoSCoeff_le (N : ℕ) (spacingRatio φ_r φ_c : ℝ) (θ : Fin N → ℝ) :
    ‖effectiveLoSCoeff N spacingRatio φ_r φ_c θ‖ ≤ N := by
  rw [effectiveLoSCoeff_eq_sum]
  calc
    ‖∑ n : Fin N, Complex.exp
        (2 * Real.pi * spacingRatio * (n : ℕ) * (Real.sin φ_c - Real.sin φ_r) * Complex.I -
          (θ n : ℂ) * Complex.I)‖
      ≤ ∑ n : Fin N, ‖Complex.exp
          (2 * Real.pi * spacingRatio * (n : ℕ) * (Real.sin φ_c - Real.sin φ_r) * Complex.I -
            (θ n : ℂ) * Complex.I)‖ := norm_sum_le _ _
    _ = ∑ _ : Fin N, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have harg :
              2 * Real.pi * spacingRatio * (n : ℕ) * (Real.sin φ_c - Real.sin φ_r) * Complex.I -
                (θ n : ℂ) * Complex.I =
              ((2 * Real.pi * spacingRatio * ((n : ℕ) : ℝ) * (Real.sin φ_c - Real.sin φ_r) -
                θ n : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
    _ = N := by simp [Finset.sum_const, Finset.card_univ]

end Papers.arxiv_2103_08871
