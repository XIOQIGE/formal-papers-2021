module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_12454.MatrixCompletion

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Equivalence of Original and Reduced Lower-Level SDO Problems and Extensions

Formalization of Section 4.2 (`\label{sec:equiv}`, lines 607–750) of Ken Kobayashi, Yuichi Takano,
and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

## Main declarations

- **Equivalence theorem (Theorem 5)**: `completedOmega` (`\eqref{eq:def_bar_omega}`),
  `completedLam` (`\eqref{eq:def_bar_lambda}`), `restrict_isLowerDualFeasible`,
  `exists_completed_isLowerDualFeasible`, `reducedLowerDualVal_eq_lowerDualVal`,
  `exists_completed_isLowerDualOptimal`.
- **Remarks 6, 7, 8 & Revised Step 2**: `completedOmega_abs_le`,
  `completedOmega_dotProduct_self_le`, `zeroMeanMomentUncertaintySet`,
  `mem_momentUncertaintySet_zero_iff_zeroMean`, `reducedLowerDualVal_eq_lowerDualVal_zero_kappa1`,
  `reduced_step2_recovers_value_and_subgradient`, `constrainedPortfolioSimplex`,
  `constrainedReducedLowerDualVal_eq_constrainedLowerDualVal`.

## Source correspondence

- `main.tex` Section 4.2 (`\label{sec:equiv}`, lines 607–750):
  Eqs. `\eqref{eq:def_bar_omega}`, `\eqref{eq:def_bar_lambda}`; Theorem 5; Remarks 6–8; and
  Revised Step 2 of Algorithm 1.

## Formalization Notes

None in Section 4.2.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_12454

/-! ### Equivalence of Original and Reduced Lower-Level Problems (Theorem 5) -/

section EquivalenceReduction

/-- Completed multiplier vector $\bar{\omega}$ (`\eqref{eq:def_bar_omega}`, lines 610–616):
$\bar{\omega}_z = \omega_z$ and
$\bar{\omega}_{1-z} = [\sum_{\ell \in [L]} a^{(\ell)} \bar{\beta}^{(\ell)}_{1-z} +
\pi \mathbf{1}]_+$. -/
noncomputable def completedOmega {N L : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (a : Fin L → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ) : Fin N → ℝ :=
  reassembleVec hz ω₁ fun j ↦
    max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) j.1 + π)

lemma completedOmega_def {N L : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (a : Fin L → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ) :
    completedOmega hz μhat sigmaHat a ω₁ β₁ η π =
      reassembleVec hz ω₁ fun j ↦
        max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) j.1 + π) := by rfl

@[simp, grind =] lemma subvecActive_completedOmega {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin L → ℝ) (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ)
    (η : Fin L → ℝ) (π : ℝ) :
    subvecActive z (completedOmega hz μhat sigmaHat a ω₁ β₁ η π) = ω₁ := by
  rw [completedOmega_def, subvecActive_reassembleVec]

@[simp, grind =] lemma subvecInactive_completedOmega {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin L → ℝ) (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ)
    (η : Fin L → ℝ) (π : ℝ) :
    subvecInactive z (completedOmega hz μhat sigmaHat a ω₁ β₁ η π) = fun j ↦
      max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) j.1 + π) := by
  rw [completedOmega_def, subvecInactive_reassembleVec]

/-- Completed multiplier vector $\bar{\lambda}$ (`\eqref{eq:def_bar_lambda}`, lines 617–623):
$\bar{\lambda}_z = \lambda_z$ and
$\bar{\lambda}_{1-z} = \hat{\Sigma}_{1-z,z} (\hat{\Sigma}_{z,z})^{-1} \lambda_z$. -/
noncomputable def completedLam {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (lam₁ : ActiveIdx z → ℝ) : Fin N → ℝ :=
  reassembleVec hz lam₁
    (submatInactiveActive z sigmaHat *ᵥ ((submatActiveActive z sigmaHat)⁻¹ *ᵥ lam₁))

lemma completedLam_def {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (lam₁ : ActiveIdx z → ℝ) :
    completedLam hz sigmaHat lam₁ =
      reassembleVec hz lam₁
        (submatInactiveActive z sigmaHat *ᵥ ((submatActiveActive z sigmaHat)⁻¹ *ᵥ lam₁)) := by rfl

@[simp, grind =] lemma subvecActive_completedLam {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (lam₁ : ActiveIdx z → ℝ) :
    subvecActive z (completedLam hz sigmaHat lam₁) = lam₁ := by
  rw [completedLam_def, subvecActive_reassembleVec]

@[simp, grind =] lemma subvecInactive_completedLam {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (lam₁ : ActiveIdx z → ℝ) :
    subvecInactive z (completedLam hz sigmaHat lam₁) =
      submatInactiveActive z sigmaHat *ᵥ ((submatActiveActive z sigmaHat)⁻¹ *ᵥ lam₁) := by
  rw [completedLam_def, subvecInactive_reassembleVec]

private lemma arrow_submatrix_posSemidef {N : ℕ} {z : Fin N → ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {v : Fin N → ℝ} {c : ℝ}
    (hPSD : (Matrix.fromBlocks M (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef) :
    (Matrix.fromBlocks (submatActiveActive z M) (Matrix.replicateCol Unit (subvecActive z v))
      (Matrix.replicateRow Unit (subvecActive z v))
      (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef := by
  let f : ActiveIdx z ⊕ Unit → Fin N ⊕ Unit := Sum.map Subtype.val id
  have hsub :
      Matrix.fromBlocks (submatActiveActive z M) (Matrix.replicateCol Unit (subvecActive z v))
        (Matrix.replicateRow Unit (subvecActive z v)) (Matrix.of fun (_ _ : Unit) ↦ c) =
      (Matrix.fromBlocks M (Matrix.replicateCol Unit v)
        (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).submatrix f f := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [f]
  rw [hsub]; exact hPSD.submatrix f

private lemma dotProduct_reassembleVec_local {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (u₁ : ActiveIdx z → ℝ) (u₂ : InactiveIdx z → ℝ)
    (v : Fin N → ℝ) :
    reassembleVec hz u₁ u₂ ⬝ᵥ v = u₁ ⬝ᵥ subvecActive z v + u₂ ⬝ᵥ subvecInactive z v := by
  simp only [dotProduct]; rw [← Equiv.sum_comp (blockPartitionEquiv hz)]
  simp [Fintype.sum_sum_type, reassembleVec_def, subvecActive_apply, subvecInactive_apply]

/-- **Restriction Direction (Theorem 5, lines 649–651)**: any feasible solution to the full
lower-level dual `\eqref{prob:lower_dual}` restricts to a feasible solution to the reduced dual
`\eqref{prob:lower_dual_reduced}` with identical objective value. -/
theorem restrict_isLowerDualFeasible {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a : Fin L → ℝ}
    {z : Fin N → ℝ} {ω : Fin N → ℝ} {B : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {β : Fin L → Fin N → ℝ} {η : Fin L → ℝ} {lam : Fin N → ℝ} {π : ℝ}
    (hfeas : IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π) :
    IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z (subvecActive z ω)
      (fun ℓ ↦ submatActiveActive z (B ℓ)) (fun ℓ ↦ subvecActive z (β ℓ)) η
      (subvecActive z lam) π := by
  rw [isLowerDualFeasible_iff] at hfeas
  rcases hfeas with ⟨hBsymm, hω, hBeq, hβeq, hηeq, hLMI_B, hLMI_Sig⟩
  rw [isReducedLowerDualFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, hηeq, ?_, ?_⟩
  · intro ℓ; ext i j; simp [(hBsymm ℓ).apply i.1 j.1]
  · intro i; simpa [Finset.sum_apply] using hω i.1
  · ext i j; simpa [Matrix.sum_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Finset.sum_apply] using congrFun (congrFun hBeq i.1) j.1
  · ext i; simpa [Finset.sum_apply] using congrFun hβeq i.1
  · intro ℓ; exact arrow_submatrix_posSemidef (hLMI_B ℓ)
  · exact arrow_submatrix_posSemidef hLMI_Sig

/-- **Completion / Lifting Direction (Theorem 5, lines 654–720)**: for any binary `z`,
`sigmaHat.PosDef`, `0 ≤ κ₂`, any feasible solution to `\eqref{prob:lower_dual_reduced}` lifts via
`completedOmega`, `exists_completedB`, `completedBeta`, and `completedLam` to a feasible solution
to `\eqref{prob:lower_dual}` with identical objective value. -/
theorem exists_completed_isLowerDualFeasible {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {a : Fin L → ℝ}
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π) :
    ∃ BBar : Fin L → Matrix (Fin N) (Fin N) ℝ,
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a
        (completedOmega hz μhat sigmaHat a ω₁ β₁ η π) BBar
        (completedBeta hz μhat sigmaHat β₁ η) η (completedLam hz sigmaHat lam₁) π := by
  obtain ⟨BBar, hBsymm, hBeq, hLMI_B⟩ := exists_completedB hz μhat hSigma hκ₂ hfeas
  rcases isReducedLowerDualFeasible_iff.mp hfeas with ⟨_, hω₁, _, hβ₁eq, hηeq, _, hLMI_Sig₁⟩
  refine ⟨BBar, ?_⟩; rw [isLowerDualFeasible_iff]
  refine ⟨hBsymm, ?_, hBeq, ?_, hηeq, hLMI_B, ?_⟩
  · intro n; rcases hz n with h0 | h1
    · have hωj := congrFun (subvecInactive_completedOmega hz μhat sigmaHat a ω₁ β₁ η π) ⟨n, h0⟩
      simp only [subvecInactive_apply] at hωj; rw [hωj]; exact le_max_right 0 _
    · have hωi := congrFun (subvecActive_completedOmega hz μhat sigmaHat a ω₁ β₁ η π) ⟨n, h1⟩
      simp only [subvecActive_apply] at hωi; rw [hωi]
      have hsum : (∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) n =
          (∑ ℓ : Fin L, a ℓ • β₁ ℓ) ⟨n, h1⟩ := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hbi := congrFun (subvecActive_completedBeta hz μhat sigmaHat β₁ η ℓ) ⟨n, h1⟩
        simp only [subvecActive_apply] at hbi; rw [hbi]
      rw [hsum]; exact hω₁ ⟨n, h1⟩
  · have hη_sum : ∑ ℓ : Fin L, η ℓ = 1 := by linarith
    ext n; rcases hz n with h0 | h1
    · have hval : (∑ ℓ : Fin L, completedBeta hz μhat sigmaHat β₁ η ℓ) n =
          ∑ ℓ : Fin L, ((submatInactiveActive z sigmaHat *ᵥ
              ((submatActiveActive z sigmaHat)⁻¹ *ᵥ (β₁ ℓ - η ℓ • subvecActive z μhat))) ⟨n, h0⟩ +
              (η ℓ • subvecInactive z μhat) ⟨n, h0⟩) := by
        simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simpa using congrFun (subvecInactive_completedBeta hz μhat sigmaHat β₁ η ℓ) ⟨n, h0⟩
      have hlin : (∑ ℓ : Fin L, ((submatInactiveActive z sigmaHat *ᵥ
            ((submatActiveActive z sigmaHat)⁻¹ *ᵥ (β₁ ℓ - η ℓ • subvecActive z μhat))) ⟨n, h0⟩ +
            (η ℓ • subvecInactive z μhat) ⟨n, h0⟩)) =
          (submatInactiveActive z sigmaHat *ᵥ ((submatActiveActive z sigmaHat)⁻¹ *ᵥ
              ((∑ ℓ : Fin L, β₁ ℓ) - (∑ ℓ : Fin L, η ℓ) • subvecActive z μhat))) ⟨n, h0⟩ +
            ((∑ ℓ : Fin L, η ℓ) • subvecInactive z μhat) ⟨n, h0⟩ := by
        simp only [Finset.sum_add_distrib, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_mul]
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      have hlamj := congrFun (subvecInactive_completedLam hz sigmaHat lam₁) ⟨n, h0⟩
      simp only [subvecInactive_apply] at hlamj
      rw [hval, hlin, hβ₁eq, hη_sum, one_smul, add_sub_cancel_right, one_smul]
      simp only [Pi.add_apply, hlamj, subvecInactive_apply]
    · have hβi : (∑ ℓ : Fin L, completedBeta hz μhat sigmaHat β₁ η ℓ) n =
          (∑ ℓ : Fin L, β₁ ℓ) ⟨n, h1⟩ := by
        simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        simpa using congrFun (subvecActive_completedBeta hz μhat sigmaHat β₁ η ℓ) ⟨n, h1⟩
      have hlami := congrFun (subvecActive_completedLam hz sigmaHat lam₁) ⟨n, h1⟩
      simp only [subvecActive_apply] at hlami
      simp only [Pi.add_apply, hβi, hlami]
      simpa [subvecActive_apply] using congrFun hβ₁eq ⟨n, h1⟩
  · let S₁₁ := submatActiveActive z sigmaHat
    have hS₁₁ : S₁₁.PosDef := posDef_submatActiveActive_of_posDef z hSigma
    let _ : Invertible S₁₁ := hS₁₁.isUnit.invertible
    have hschur_lam : 0 ≤ κ₁ - lam₁ ⬝ᵥ (S₁₁⁻¹ *ᵥ lam₁) := by
      have hq := (hS₁₁.posSemidef_fromBlocks_iff_quadOverLin_le
        (Matrix.replicateCol Unit lam₁) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).mp ?_
      · have h00 := (Matrix.le_iff.mp hq).dotProduct_mulVec_nonneg (fun _ : Unit ↦ (1 : ℝ))
        simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.of_apply,
          Matrix.quadOverLin_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.replicateCol_apply, Fintype.sum_unique, one_mul, mul_one] at h00
        have hquad_lam : (∑ j : ActiveIdx z, (∑ x : ActiveIdx z, lam₁ x * S₁₁⁻¹ x j) * lam₁ j) =
              lam₁ ⬝ᵥ (S₁₁⁻¹ *ᵥ lam₁) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        linarith
      · convert hLMI_Sig₁ using 1; ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [S₁₁]
    let lamBar := completedLam hz sigmaHat lam₁
    let vShift : Fin N → ℝ := reassembleVec hz (S₁₁⁻¹ *ᵥ lam₁) 0
    have hSigma_vShift : sigmaHat *ᵥ vShift = lamBar := by
      ext n
      have hrow : (sigmaHat *ᵥ vShift) n = (S₁₁⁻¹ *ᵥ lam₁) ⬝ᵥ subvecActive z (sigmaHat n) := by
        have hd := dotProduct_reassembleVec_local hz (S₁₁⁻¹ *ᵥ lam₁) 0 (sigmaHat n)
        rw [zero_dotProduct, add_zero] at hd
        simpa [Matrix.mulVec, vShift, dotProduct_comm] using hd
      rcases hz n with h0 | h1
      · have hlamj := congrFun (subvecInactive_completedLam hz sigmaHat lam₁) ⟨n, h0⟩
        simp only [subvecInactive_apply, Matrix.mulVec, dotProduct] at hlamj
        change (sigmaHat *ᵥ vShift) n = completedLam hz sigmaHat lam₁ n; rw [hrow, hlamj]
        simp only [dotProduct, subvecActive_apply, submatInactiveActive_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · have hcancel :
            submatActiveActive z sigmaHat *ᵥ ((submatActiveActive z sigmaHat)⁻¹ *ᵥ lam₁) =
              lam₁ := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible (submatActiveActive z sigmaHat),
            Matrix.one_mulVec]
        have hlami := congrFun (subvecActive_completedLam hz sigmaHat lam₁) ⟨n, h1⟩
        simp only [subvecActive_apply] at hlami
        change (sigmaHat *ᵥ vShift) n = completedLam hz sigmaHat lam₁ n
        rw [hrow, hlami]; conv_rhs => rw [← hcancel]
        simp only [Matrix.mulVec, dotProduct, subvecActive_apply, submatActiveActive_apply]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hvShift_lamBar : vShift ⬝ᵥ lamBar = lam₁ ⬝ᵥ (S₁₁⁻¹ *ᵥ lam₁) := by
      have hd := dotProduct_reassembleVec_local hz (S₁₁⁻¹ *ᵥ lam₁) 0 lamBar
      rw [subvecActive_completedLam, zero_dotProduct, add_zero] at hd
      rw [hd]; simp only [dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hHerm : (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lamBar)
        (Matrix.replicateRow Unit lamBar) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext (i | ⟨⟩) (j | ⟨⟩)
      · exact hSigma.isHermitian.apply i j
      · simp
      · simp
      · rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun w ↦ ?_
    rw [arrow_quad_form]
    let x : Fin N → ℝ := fun n ↦ w (Sum.inl n); let t : ℝ := w (Sum.inr ())
    let x' : Fin N → ℝ := x + t • vShift
    have hSigma_symm : sigmaHat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian
    have hcomm_x : vShift ⬝ᵥ (sigmaHat *ᵥ x) = x ⬝ᵥ (sigmaHat *ᵥ vShift) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hSigma_symm.apply i j]; ring
    have hexpand : x' ⬝ᵥ (sigmaHat *ᵥ x') =
        x ⬝ᵥ (sigmaHat *ᵥ x) + 2 * t * (lamBar ⬝ᵥ x) + t ^ 2 * (lam₁ ⬝ᵥ (S₁₁⁻¹ *ᵥ lam₁)) := by
      have hmul_add : sigmaHat *ᵥ x' = sigmaHat *ᵥ x + t • (sigmaHat *ᵥ vShift) := by
        ext n; simp [x', Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum, mul_left_comm]
      rw [hmul_add]
      have hdot1 : x' ⬝ᵥ (sigmaHat *ᵥ x + t • (sigmaHat *ᵥ vShift)) =
          x ⬝ᵥ (sigmaHat *ᵥ x) + t * (vShift ⬝ᵥ (sigmaHat *ᵥ x)) +
            t * (x ⬝ᵥ (sigmaHat *ᵥ vShift)) + t ^ 2 * (vShift ⬝ᵥ (sigmaHat *ᵥ vShift)) := by
        simp only [x', dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc ∑ n : Fin N, (x n + t * vShift n) * ((sigmaHat *ᵥ x) n + t * (sigmaHat *ᵥ vShift) n)
            = ∑ n : Fin N, (x n * (sigmaHat *ᵥ x) n + t * (vShift n * (sigmaHat *ᵥ x) n) +
                t * (x n * (sigmaHat *ᵥ vShift) n) + t ^ 2 * (vShift n * (sigmaHat *ᵥ vShift) n)) :=
              Finset.sum_congr rfl fun n _ ↦ by ring
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdot1, hcomm_x, hSigma_vShift, hvShift_lamBar]
      have hsym_dot : x ⬝ᵥ lamBar = lamBar ⬝ᵥ x := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      rw [hsym_dot]; ring
    have hpsd_x' : 0 ≤ x' ⬝ᵥ (sigmaHat *ᵥ x') := by
      simpa using hSigma.posSemidef.dotProduct_mulVec_nonneg x'
    have hsq_t : 0 ≤ (κ₁ - lam₁ ⬝ᵥ (S₁₁⁻¹ *ᵥ lam₁)) * t ^ 2 := mul_nonneg hschur_lam (sq_nonneg t)
    change 0 ≤ x ⬝ᵥ (sigmaHat *ᵥ x) + 2 * t * (lamBar ⬝ᵥ x) + κ₁ * t ^ 2; linarith

/-- **Theorem 5 (Optimal Value Equality $f'(z) = f(z)$, line 626)**: for every binary `z`,
`sigmaHat.PosDef`, `0 ≤ κ₂`, `reducedLowerDualVal` equals `lowerDualVal`. -/
theorem reducedLowerDualVal_eq_lowerDualVal {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ γ : ℝ} (hκ₂ : 0 ≤ κ₂) (a b : Fin L → ℝ) :
    reducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z =
      lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  rw [reducedLowerDualVal_def, lowerDualVal_def]; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω₁, B₁₁, β₁, η, lam₁, π, hfeas, rfl⟩
    obtain ⟨BBar, hfull⟩ := exists_completed_isLowerDualFeasible hz hSigma hκ₂ hfeas
    refine ⟨completedOmega hz μhat sigmaHat a ω₁ β₁ η π, BBar,
      completedBeta hz μhat sigmaHat β₁ η, η, completedLam hz sigmaHat lam₁, π, hfull, ?_⟩
    rw [lowerDualObj_eq_reducedLowerDualObj γ b hz, subvecActive_completedOmega]
  · rintro ⟨ω, B, β, η, lam, π, hfeas, rfl⟩
    refine ⟨subvecActive z ω, fun ℓ ↦ submatActiveActive z (B ℓ), fun ℓ ↦ subvecActive z (β ℓ), η,
      subvecActive z lam, π, restrict_isLowerDualFeasible hfeas, ?_⟩
    rw [lowerDualObj_eq_reducedLowerDualObj γ b hz]

/-- **Theorem 5 (Optimal Solution Recovery, line 625)**: an optimal solution to the reduced dual
`\eqref{prob:lower_dual_reduced}` lifts to an optimal solution to `\eqref{prob:lower_dual}`. -/
theorem exists_completed_isLowerDualOptimal {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ γ : ℝ} (hκ₂ : 0 ≤ κ₂) (a b : Fin L → ℝ)
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z ω₁ B₁₁ β₁ η lam₁ π)
    (hopt : reducedLowerDualObj γ b z ω₁ η π = reducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z) :
    ∃ BBar : Fin L → Matrix (Fin N) (Fin N) ℝ,
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a
        (completedOmega hz μhat sigmaHat a ω₁ β₁ η π) BBar
        (completedBeta hz μhat sigmaHat β₁ η) η (completedLam hz sigmaHat lam₁) π ∧
      lowerDualObj γ b z (completedOmega hz μhat sigmaHat a ω₁ β₁ η π) η π =
        lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z := by
  obtain ⟨BBar, hfull⟩ := exists_completed_isLowerDualFeasible hz hSigma hκ₂ hfeas
  refine ⟨BBar, hfull, ?_⟩
  rw [lowerDualObj_eq_reducedLowerDualObj γ b hz, subvecActive_completedOmega, hopt,
    reducedLowerDualVal_eq_lowerDualVal hz μhat hSigma hκ₂ a b]

end EquivalenceReduction

/-! ### Remarks 6, 7, 8 and Revised Step 2 -/

section RemarksAndExtensions

/-- **Remark 6 (Componentwise Minimum Magnitude of $\bar{\omega}$, lines 725–728)**: for any
`ω'` satisfying `\eqref{dual_const_ineq:1}` with `(completedBeta, π)` and matching `ω₁` on
`ActiveIdx z`, `|(completedOmega ...) n| ≤ |ω' n|` for every `n : Fin N`. -/
theorem completedOmega_abs_le {N L : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (a : Fin L → ℝ)
    (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ)
    {ω' : Fin N → ℝ} (hω'_act : subvecActive z ω' = ω₁)
    (hω'_ineq : ∀ n : Fin N,
      (∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) n + π ≤ ω' n)
    (n : Fin N) : |completedOmega hz μhat sigmaHat a ω₁ β₁ η π n| ≤ |ω' n| := by
  rcases hz n with h0 | h1
  · have hωj := congrFun (subvecInactive_completedOmega hz μhat sigmaHat a ω₁ β₁ η π) ⟨n, h0⟩
    simp only [subvecInactive_apply] at hωj; rw [hωj]
    set r := (∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) n + π
    rcases le_or_gt r 0 with hr0 | hrpos
    · rw [max_eq_left hr0, abs_zero]; exact abs_nonneg (ω' n)
    · rw [max_eq_right hrpos.le, abs_of_pos hrpos]; exact le_trans (hω'_ineq n) (le_abs_self _)
  · have hωi := congrFun (subvecActive_completedOmega hz μhat sigmaHat a ω₁ β₁ η π) ⟨n, h1⟩
    have hω'i := congrFun hω'_act ⟨n, h1⟩
    simp only [subvecActive_apply] at hωi hω'i; rw [hωi, hω'i]

/-- **Remark 6 (Minimum Euclidean Squared Norm of $\bar{\omega}$, lines 725–728)**: among all
vectors `ω'` satisfying `\eqref{dual_const_ineq:1}` with `(completedBeta, π)` and matching `ω₁` on
active coordinates, `completedOmega` minimizes the squared $\ell_2$ norm $\omega'^\top \omega'$. -/
theorem completedOmega_dotProduct_self_le {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (a : Fin L → ℝ) (ω₁ : ActiveIdx z → ℝ) (β₁ : Fin L → ActiveIdx z → ℝ) (η : Fin L → ℝ)
    (π : ℝ) {ω' : Fin N → ℝ} (hω'_act : subvecActive z ω' = ω₁)
    (hω'_ineq : ∀ n : Fin N,
      (∑ ℓ : Fin L, a ℓ • completedBeta hz μhat sigmaHat β₁ η ℓ) n + π ≤ ω' n) :
    completedOmega hz μhat sigmaHat a ω₁ β₁ η π ⬝ᵥ
      completedOmega hz μhat sigmaHat a ω₁ β₁ η π ≤ ω' ⬝ᵥ ω' := by
  simp only [dotProduct]; refine Finset.sum_le_sum fun n _ ↦ ?_
  have habs := completedOmega_abs_le hz μhat sigmaHat a ω₁ β₁ η π hω'_act hω'_ineq n
  have hsq : |completedOmega hz μhat sigmaHat a ω₁ β₁ η π n| ^ 2 ≤ |ω' n| ^ 2 :=
    sq_le_sq.mpr (by simpa using habs)
  simpa [sq, sq_abs] using hsq

/-- **Remark 7 (Zero-Mean Uncertainty Set for $\kappa_1 = 0$, lines 730–733)**:
for $\kappa_1 = 0$, the moment uncertainty set `\eqref{eq:uncertain_set}` requires
$\mathbb{E}_F[\tilde{\xi}] = \hat{\mu}$ and
$\mathbb{E}_F[(\tilde{\xi} - \hat{\mu})(\tilde{\xi} - \hat{\mu})^\top] \preceq
\kappa_2 \hat{\Sigma}$. -/
def zeroMeanMomentUncertaintySet {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₂ : ℝ) : Set (Measure Ω) :=
  {F | IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧ (∫ ω, ξRV ω ∂F) = μhat ∧
    secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat}

@[simp, grind =] lemma mem_zeroMeanMomentUncertaintySet_iff {Ω : Type*} [MeasurableSpace Ω]
    {N : ℕ} {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    {κ₂ : ℝ} {F : Measure Ω} :
    F ∈ zeroMeanMomentUncertaintySet ξRV μhat sigmaHat κ₂ ↔
      IsProbabilityMeasure F ∧ MemLp ξRV 2 F ∧ (∫ ω, ξRV ω ∂F) = μhat ∧
        secondCentralMoment F ξRV μhat ≤ κ₂ • sigmaHat := by rfl

/-- **Remark 7 (Equivalence of Uncertainty Sets at $\kappa_1 = 0$, line 731)**: when
`sigmaHat.PosDef`, `momentUncertaintySet ξRV μhat sigmaHat 0 κ₂` coincides with
`zeroMeanMomentUncertaintySet ξRV μhat sigmaHat κ₂`. -/
theorem mem_momentUncertaintySet_zero_iff_zeroMean {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₂ : ℝ} {F : Measure Ω} :
    F ∈ momentUncertaintySet ξRV μhat sigmaHat 0 κ₂ ↔
      F ∈ zeroMeanMomentUncertaintySet ξRV μhat sigmaHat κ₂ := by
  let _ : Invertible sigmaHat := hSigma.isUnit.invertible
  rw [mem_momentUncertaintySet_iff, mem_zeroMeanMomentUncertaintySet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro hquad
    have hHerm : sigmaHat⁻¹.IsHermitian := hSigma.isHermitian.inv
    have hpos_inv : sigmaHat⁻¹.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
      let u := sigmaHat⁻¹ *ᵥ v
      have h1 : sigmaHat *ᵥ u = v := by
        dsimp [u]
        rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible sigmaHat, Matrix.one_mulVec]
      have hu : u ≠ 0 := fun hu0 ↦ hv (by rw [← h1, hu0, Matrix.mulVec_zero])
      have hcomm : v ⬝ᵥ (sigmaHat⁻¹ *ᵥ v) = u ⬝ᵥ (sigmaHat *ᵥ u) := by
        rw [h1]; simp only [dotProduct]; exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
      simp only [star_trivial]; rw [hcomm]; simpa using hSigma.dotProduct_mulVec_pos hu
    by_contra hne
    have hstrict := hpos_inv.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
    simp only [star_trivial] at hstrict; linarith
  · intro heq; simp [heq]

/-- **Remark 7**: when $\kappa_1 = 0$, every reduced dual feasible solution has $\lambda_z = 0$. -/
theorem lam_eq_zero_of_kappa1_eq_zero_reducedLowerDual {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₂ : ℝ} {a : Fin L → ℝ} {z : Fin N → ℝ}
    {ω₁ : ActiveIdx z → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ}
    {β₁ : Fin L → ActiveIdx z → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat 0 κ₂ a z ω₁ B₁₁ β₁ η lam₁ π) : lam₁ = 0 :=
  eq_zero_of_arrow_posSemidef_zero (isReducedLowerDualFeasible_iff.mp hfeas).2.2.2.2.2.2

/-- **Remark 7**: when $\lambda_z = 0$, `completedLam hz sigmaHat 0 = 0`. -/
@[simp] theorem completedLam_zero {N : ℕ} {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) : completedLam hz sigmaHat 0 = 0 := by
  ext n; rcases hz n with h0 | h1
  · have h := congrFun (subvecInactive_completedLam hz sigmaHat 0) ⟨n, h0⟩
    simp only [subvecInactive_apply, Matrix.mulVec_zero, Pi.zero_apply] at h; exact h
  · have h := congrFun (subvecActive_completedLam hz sigmaHat 0) ⟨n, h1⟩
    simp only [subvecActive_apply, Pi.zero_apply] at h; exact h

/-- **Remark 7 (Theorem 5 at $\kappa_1 = 0$, line 732)**: when $\kappa_1 = 0$, the reduced and
full lower-level dual optimal values still coincide ($f'(z) = f(z)$). -/
theorem reducedLowerDualVal_eq_lowerDualVal_zero_kappa1 {N L : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₂ γ : ℝ} (hκ₂ : 0 ≤ κ₂) (a b : Fin L → ℝ) :
    reducedLowerDualVal μhat sigmaHat 0 κ₂ γ a b z = lowerDualVal μhat sigmaHat 0 κ₂ γ a b z :=
  reducedLowerDualVal_eq_lowerDualVal hz μhat hSigma hκ₂ a b

/-- **Revised Step 2 of Algorithm 1 (lines 735–742)**: from an optimal solution to the reduced
dual `\eqref{prob:lower_dual_reduced}` at binary $z_t$, setting $\omega^\star(z_t) = \bar{\omega}$
via `completedOmega` yields an optimal full dual solution attaining `lowerDualVal` ($= f'(z_t)$)
and expresses the cutting-plane subgradient
$-\frac{\gamma}{2}\omega^\star(z_t)\circ\omega^\star(z_t)$ (`\eqref{eq:subgradient}`). -/
theorem reduced_step2_recovers_value_and_subgradient {N L : ℕ} {z_t : Fin N → ℝ}
    (hz_t : Optimization.IsBinaryVec z_t) (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ γ : ℝ} (hκ₂ : 0 ≤ κ₂) (a b : Fin L → ℝ)
    {ω₁ : ActiveIdx z_t → ℝ} {B₁₁ : Fin L → Matrix (ActiveIdx z_t) (ActiveIdx z_t) ℝ}
    {β₁ : Fin L → ActiveIdx z_t → ℝ} {η : Fin L → ℝ} {lam₁ : ActiveIdx z_t → ℝ} {π : ℝ}
    (hfeas : IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z_t ω₁ B₁₁ β₁ η lam₁ π)
    (hopt : reducedLowerDualObj γ b z_t ω₁ η π =
      reducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z_t) :
    let ωStar := completedOmega hz_t μhat sigmaHat a ω₁ β₁ η π
    ∃ BBar : Fin L → Matrix (Fin N) (Fin N) ℝ,
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ωStar BBar
        (completedBeta hz_t μhat sigmaHat β₁ η) η (completedLam hz_t sigmaHat lam₁) π ∧
      lowerDualObj γ b z_t ωStar η π = lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z_t ∧
      (-(γ / 2) • (ωStar * ωStar)) =
        -(γ / 2) • (reassembleVec hz_t (ω₁ * ω₁)
          ((fun j : InactiveIdx z_t ↦
            max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz_t μhat sigmaHat β₁ η ℓ) j.1 + π)) ^
            2)) := by
  obtain ⟨BBar, hfull, hopt_dual⟩ :=
    exists_completed_isLowerDualOptimal hz_t μhat hSigma hκ₂ a b hfeas hopt
  refine ⟨BBar, hfull, hopt_dual, ?_⟩
  congr 1; ext n; rcases hz_t n with h0 | h1
  · have ha := congrFun (subvecInactive_completedOmega hz_t μhat sigmaHat a ω₁ β₁ η π) ⟨n, h0⟩
    have hb := congrFun (subvecInactive_reassembleVec hz_t (ω₁ * ω₁)
      ((fun j : InactiveIdx z_t ↦
        max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz_t μhat sigmaHat β₁ η ℓ) j.1 + π)) ^ 2)) ⟨n, h0⟩
    simp only [subvecInactive_apply, Pi.mul_apply, Pi.pow_apply, sq] at ha hb ⊢; rw [ha, hb]
  · have ha := congrFun (subvecActive_completedOmega hz_t μhat sigmaHat a ω₁ β₁ η π) ⟨n, h1⟩
    have hb := congrFun (subvecActive_reassembleVec hz_t (ω₁ * ω₁)
      ((fun j : InactiveIdx z_t ↦
        max 0 ((∑ ℓ : Fin L, a ℓ • completedBeta hz_t μhat sigmaHat β₁ η ℓ) j.1 + π)) ^ 2)) ⟨n, h1⟩
    simp only [subvecActive_apply, Pi.mul_apply] at ha hb ⊢; rw [ha, hb]

/-- **Remark 8 (Linearly Constrained Portfolio Simplex $\mathcal{X}'$, lines 744–750)**:
$\mathcal{X}' = \{x \in \mathbb{R}^N \mid \sum_{n \in [N]} x_n = 1,\, x \ge 0,\, C x \le d\}$. -/
def constrainedPortfolioSimplex {N J : ℕ} (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) :
    Set (Fin N → ℝ) := {x | x ∈ portfolioSimplex N ∧ ∀ j : Fin J, (C *ᵥ x) j ≤ d j}

@[simp, grind =] lemma mem_constrainedPortfolioSimplex_iff {N J : ℕ}
    {C : Matrix (Fin J) (Fin N) ℝ} {d : Fin J → ℝ} {x : Fin N → ℝ} :
    x ∈ constrainedPortfolioSimplex C d ↔
      x ∈ portfolioSimplex N ∧ ∀ j : Fin J, (C *ᵥ x) j ≤ d j := by rfl

theorem constrainedPortfolioSimplex_subset_portfolioSimplex {N J : ℕ}
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) :
    constrainedPortfolioSimplex C d ⊆ portfolioSimplex N := fun _ hx ↦ hx.1

theorem convex_constrainedPortfolioSimplex {N J : ℕ} (C : Matrix (Fin J) (Fin N) ℝ)
    (d : Fin J → ℝ) : Convex ℝ (constrainedPortfolioSimplex C d) := by
  rintro x ⟨hxSimp, hxC⟩ y ⟨hySimp, hyC⟩ a b ha hb hab
  refine ⟨convex_portfolioSimplex N hxSimp hySimp ha hb hab, fun j ↦ ?_⟩
  have hlin : (C *ᵥ (a • x + b • y)) j = a * (C *ᵥ x) j + b * (C *ᵥ y) j := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_add, Finset.sum_add_distrib]
    have hs1 : ∑ n : Fin N, C j n * (a * x n) = a * ∑ n : Fin N, C j n * x n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    have hs2 : ∑ n : Fin N, C j n * (b * y n) = b * ∑ n : Fin N, C j n * y n := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hs1, hs2]
  have h1 := mul_le_mul_of_nonneg_left (hxC j) ha
  have h2 := mul_le_mul_of_nonneg_left (hyC j) hb
  rw [hlin]
  calc a * (C *ᵥ x) j + b * (C *ᵥ y) j ≤ a * d j + b * d j := add_le_add h1 h2
    _ = (a + b) * d j := by ring
    _ = d j := by rw [hab, one_mul]

theorem isClosed_constrainedPortfolioSimplex {N J : ℕ} (C : Matrix (Fin J) (Fin N) ℝ)
    (d : Fin J → ℝ) : IsClosed (constrainedPortfolioSimplex C d) := by
  have hEq : constrainedPortfolioSimplex C d =
      portfolioSimplex N ∩ ⋂ j : Fin J, {x : Fin N → ℝ | (C *ᵥ x) j ≤ d j} := by
    ext x; simp [mem_constrainedPortfolioSimplex_iff]
  rw [hEq]
  refine IsClosed.inter (isClosed_portfolioSimplex N) (isClosed_iInter fun j ↦ ?_)
  refine isClosed_le ?_ continuous_const
  simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun n _ ↦ continuous_const.mul (continuous_apply n)

theorem isCompact_constrainedPortfolioSimplex {N J : ℕ} (C : Matrix (Fin J) (Fin N) ℝ)
    (d : Fin J → ℝ) : IsCompact (constrainedPortfolioSimplex C d) :=
  (isCompact_portfolioSimplex N).of_isClosed_subset
    (isClosed_constrainedPortfolioSimplex C d)
    (constrainedPortfolioSimplex_subset_portfolioSimplex C d)

/-- **Remark 8**: lower-level primal feasibility on $\mathcal{X}'$. -/
def IsConstrainedLowerPrimalFeasible {N L J : ℕ} (μhat : Fin N → ℝ) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) (z x : Fin N → ℝ)
    (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ) : Prop :=
  IsInnerDualFeasible μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
    (diagSupportMatrix z *ᵥ x) ∈ constrainedPortfolioSimplex C d

@[simp, grind =] lemma isConstrainedLowerPrimalFeasible_iff {N L J : ℕ} {μhat : Fin N → ℝ}
    {a b : Fin L → ℝ} {C : Matrix (Fin J) (Fin N) ℝ} {d : Fin J → ℝ} {z x : Fin N → ℝ}
    {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ} :
    IsConstrainedLowerPrimalFeasible μhat a b C d z x P Q p q r s ↔
      IsInnerDualFeasible μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
        (diagSupportMatrix z *ᵥ x) ∈ constrainedPortfolioSimplex C d := by rfl

/-- **Remark 8**: full lower-level dual feasibility over $\mathcal{X}'$ with nonnegative
Lagrange multipliers $\nu \in \mathbb{R}_+^J$ for $C (Z x) \le d$. -/
def IsConstrainedLowerDualFeasible {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ : ℝ) (a : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ) (ν : Fin J → ℝ) : Prop :=
  (∀ j : Fin J, 0 ≤ ν j) ∧
    IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a (ω + Cᵀ *ᵥ ν) B β η lam π

@[simp, grind =] lemma isConstrainedLowerDualFeasible_iff {N L J : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a : Fin L → ℝ}
    {C : Matrix (Fin J) (Fin N) ℝ} {ω : Fin N → ℝ} {B : Fin L → Matrix (Fin N) (Fin N) ℝ}
    {β : Fin L → Fin N → ℝ} {η : Fin L → ℝ} {lam : Fin N → ℝ} {π : ℝ} {ν : Fin J → ℝ} :
    IsConstrainedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C ω B β η lam π ν ↔
      (∀ j : Fin J, 0 ≤ ν j) ∧
        IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a (ω + Cᵀ *ᵥ ν) B β η lam π := by rfl

/-- **Remark 8**: lower-level dual objective over $\mathcal{X}'$. -/
noncomputable def constrainedLowerDualObj {N L J : ℕ} (γ : ℝ) (b : Fin L → ℝ) (d : Fin J → ℝ)
    (z ω : Fin N → ℝ) (η : Fin L → ℝ) (π : ℝ) (ν : Fin J → ℝ) : ℝ :=
  lowerDualObj γ b z ω η π - ν ⬝ᵥ d

lemma constrainedLowerDualObj_def {N L J : ℕ} (γ : ℝ) (b : Fin L → ℝ) (d : Fin J → ℝ)
    (z ω : Fin N → ℝ) (η : Fin L → ℝ) (π : ℝ) (ν : Fin J → ℝ) :
    constrainedLowerDualObj γ b d z ω η π ν = lowerDualObj γ b z ω η π - ν ⬝ᵥ d := by rfl

/-- **Remark 8**: full lower-level dual optimal value over $\mathcal{X}'$. -/
noncomputable def constrainedLowerDualVal {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) (z : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ) (ν : Fin J → ℝ),
    IsConstrainedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C ω B β η lam π ν ∧
      v = constrainedLowerDualObj γ b d z ω η π ν}

lemma constrainedLowerDualVal_def {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) (z : Fin N → ℝ) :
    constrainedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b C d z =
      sSup {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
        (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ) (ν : Fin J → ℝ),
        IsConstrainedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C ω B β η lam π ν ∧
          v = constrainedLowerDualObj γ b d z ω η π ν} := by rfl

/-- **Remark 8**: reduced lower-level dual feasibility over $\mathcal{X}'$. -/
def IsConstrainedReducedLowerDualFeasible {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ : ℝ) (a : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (z : Fin N → ℝ) (ω₁ : ActiveIdx z → ℝ)
    (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ) (β₁ : Fin L → ActiveIdx z → ℝ)
    (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ) (ν : Fin J → ℝ) : Prop :=
  (∀ j : Fin J, 0 ≤ ν j) ∧
    IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z
      (ω₁ + subvecActive z (Cᵀ *ᵥ ν)) B₁₁ β₁ η lam₁ π

@[simp, grind =] lemma isConstrainedReducedLowerDualFeasible_iff {N L J : ℕ}
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a : Fin L → ℝ}
    {C : Matrix (Fin J) (Fin N) ℝ} {z : Fin N → ℝ} {ω₁ : ActiveIdx z → ℝ}
    {B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ} {β₁ : Fin L → ActiveIdx z → ℝ}
    {η : Fin L → ℝ} {lam₁ : ActiveIdx z → ℝ} {π : ℝ} {ν : Fin J → ℝ} :
    IsConstrainedReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C z ω₁ B₁₁ β₁ η lam₁ π ν ↔
      (∀ j : Fin J, 0 ≤ ν j) ∧
        IsReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a z
          (ω₁ + subvecActive z (Cᵀ *ᵥ ν)) B₁₁ β₁ η lam₁ π := by rfl

/-- **Remark 8**: reduced lower-level dual objective over $\mathcal{X}'$. -/
noncomputable def constrainedReducedLowerDualObj {N L J : ℕ} (γ : ℝ) (b : Fin L → ℝ)
    (d : Fin J → ℝ) (z : Fin N → ℝ) (ω₁ : ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ)
    (ν : Fin J → ℝ) : ℝ := reducedLowerDualObj γ b z ω₁ η π - ν ⬝ᵥ d

lemma constrainedReducedLowerDualObj_def {N L J : ℕ} (γ : ℝ) (b : Fin L → ℝ) (d : Fin J → ℝ)
    (z : Fin N → ℝ) (ω₁ : ActiveIdx z → ℝ) (η : Fin L → ℝ) (π : ℝ) (ν : Fin J → ℝ) :
    constrainedReducedLowerDualObj γ b d z ω₁ η π ν =
      reducedLowerDualObj γ b z ω₁ η π - ν ⬝ᵥ d := by rfl

/-- **Remark 8**: reduced lower-level dual optimal value over $\mathcal{X}'$. -/
noncomputable def constrainedReducedLowerDualVal {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) (z : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (ω₁ : ActiveIdx z → ℝ)
    (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ) (β₁ : Fin L → ActiveIdx z → ℝ)
    (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ) (ν : Fin J → ℝ),
    IsConstrainedReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C z ω₁ B₁₁ β₁ η lam₁ π ν ∧
      v = constrainedReducedLowerDualObj γ b d z ω₁ η π ν}

lemma constrainedReducedLowerDualVal_def {N L J : ℕ} (μhat : Fin N → ℝ)
    (sigmaHat : Matrix (Fin N) (Fin N) ℝ) (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) (z : Fin N → ℝ) :
    constrainedReducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b C d z =
      sSup {v : ℝ | ∃ (ω₁ : ActiveIdx z → ℝ)
        (B₁₁ : Fin L → Matrix (ActiveIdx z) (ActiveIdx z) ℝ) (β₁ : Fin L → ActiveIdx z → ℝ)
        (η : Fin L → ℝ) (lam₁ : ActiveIdx z → ℝ) (π : ℝ) (ν : Fin J → ℝ),
        IsConstrainedReducedLowerDualFeasible μhat sigmaHat κ₁ κ₂ a C z ω₁ B₁₁ β₁ η lam₁ π ν ∧
          v = constrainedReducedLowerDualObj γ b d z ω₁ η π ν} := by rfl

/-- **Remark 8 (Matrix Completion Reduction over $\mathcal{X}'$, lines 744–750)**: the reduced
lower-level dual optimal value `constrainedReducedLowerDualVal` over $\mathcal{X}'$ equals the
full lower-level dual optimal value `constrainedLowerDualVal`. -/
theorem constrainedReducedLowerDualVal_eq_constrainedLowerDualVal {N L J : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    (hSigma : sigmaHat.PosDef) {κ₁ κ₂ γ : ℝ} (hκ₂ : 0 ≤ κ₂) (a b : Fin L → ℝ)
    (C : Matrix (Fin J) (Fin N) ℝ) (d : Fin J → ℝ) :
    constrainedReducedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b C d z =
      constrainedLowerDualVal μhat sigmaHat κ₁ κ₂ γ a b C d z := by
  rw [constrainedReducedLowerDualVal_def, constrainedLowerDualVal_def]
  congr 1; ext v; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ω₁, B₁₁, β₁, η, lam₁, π, ν, hfeas, rfl⟩
    rw [isConstrainedReducedLowerDualFeasible_iff] at hfeas
    obtain ⟨BBar, hfull0⟩ := exists_completed_isLowerDualFeasible hz hSigma hκ₂ hfeas.2
    let ωBar : Fin N → ℝ :=
      completedOmega hz μhat sigmaHat a (ω₁ + subvecActive z (Cᵀ *ᵥ ν)) β₁ η π - Cᵀ *ᵥ ν
    have hshift : ωBar + Cᵀ *ᵥ ν =
        completedOmega hz μhat sigmaHat a (ω₁ + subvecActive z (Cᵀ *ᵥ ν)) β₁ η π :=
      sub_add_cancel _ _
    refine ⟨ωBar, BBar, completedBeta hz μhat sigmaHat β₁ η, η,
      completedLam hz sigmaHat lam₁, π, ν, ?_, ?_⟩
    · rw [isConstrainedLowerDualFeasible_iff, hshift]; exact ⟨hfeas.1, hfull0⟩
    · rw [constrainedLowerDualObj_def, constrainedReducedLowerDualObj_def,
        lowerDualObj_eq_reducedLowerDualObj γ b hz]
      have hact : subvecActive z ωBar = ω₁ := by
        ext i
        have h := congrFun (subvecActive_completedOmega hz μhat sigmaHat a
          (ω₁ + subvecActive z (Cᵀ *ᵥ ν)) β₁ η π) i
        simp only [ωBar, subvecActive_apply, Pi.sub_apply, Pi.add_apply] at h ⊢; linarith
      rw [hact]
  · rintro ⟨ω, B, β, η, lam, π, ν, hfeas, rfl⟩
    rw [isConstrainedLowerDualFeasible_iff] at hfeas
    have hred0 := restrict_isLowerDualFeasible (z := z) hfeas.2
    have hact_eq : subvecActive z (ω + Cᵀ *ᵥ ν) = subvecActive z ω + subvecActive z (Cᵀ *ᵥ ν) := by
      ext i; simp only [subvecActive_apply, Pi.add_apply]
    rw [hact_eq] at hred0
    refine ⟨subvecActive z ω, fun ℓ ↦ submatActiveActive z (B ℓ),
      fun ℓ ↦ subvecActive z (β ℓ), η, subvecActive z lam, π, ν, ?_, ?_⟩
    · rw [isConstrainedReducedLowerDualFeasible_iff]; exact ⟨hfeas.1, hred0⟩
    · rw [constrainedLowerDualObj_def, constrainedReducedLowerDualObj_def,
        lowerDualObj_eq_reducedLowerDualObj γ b hz]

end RemarksAndExtensions

end Papers.arxiv_2112_12454
