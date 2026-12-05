module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_12516.Robustness

/-!
# Kernel-Based Uncertainty Set and EIV Identification Formulations

This module formalizes the uncertainty sets, errors-in-variables (EIV) disturbance decomposition,
and eight identification formulations from Sections 5 and 6
(`sec_05_KernelBasedUncertaintySet_and_EIV.tex` and
`sec_06_Discussion.tex`) of Khosravi and Smith, *On Robustness of
Kernel-Based Regularized System Identification* (`arXiv:2105.12516`).

Remark 2 convexity and attainment, evaluation metrics, Butterworth filter stability, and `Fin 2`
witnesses live in `Papers.arxiv_2105_12516.ConvexityAndMetrics`.

## Main declarations

- **Kernel, Frobenius, and structured Toeplitz uncertainty sets**:
  `Papers.arxiv_2105_12516.kernelUncertaintySet`,
  `Papers.arxiv_2105_12516.kernelUncertaintySet_def`,
  `Papers.arxiv_2105_12516.mem_kernelUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.mem_kernelUncertaintySet_iff_kernelMatNorm_le`,
  `Papers.arxiv_2105_12516.kernelUncertaintySet_eq_frobBall`,
  `Papers.arxiv_2105_12516.zero_mem_kernelUncertaintySet`,
  `Papers.arxiv_2105_12516.neg_mem_kernelUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.convex_kernelUncertaintySet`,
  `Papers.arxiv_2105_12516.isClosed_kernelUncertaintySet`,
  `Papers.arxiv_2105_12516.isCompact_kernelUncertaintySet`,
  `Papers.arxiv_2105_12516.frobeniusUncertaintySet`,
  `Papers.arxiv_2105_12516.frobeniusUncertaintySet_def`,
  `Papers.arxiv_2105_12516.mem_frobeniusUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.frobeniusUncertaintySet_eq_frobBall_one`,
  `Papers.arxiv_2105_12516.frobeniusUncertaintySet_eq_kernelUncertaintySet_one`,
  `Papers.arxiv_2105_12516.zero_mem_frobeniusUncertaintySet`,
  `Papers.arxiv_2105_12516.neg_mem_frobeniusUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.convex_frobeniusUncertaintySet`,
  `Papers.arxiv_2105_12516.isCompact_frobeniusUncertaintySet`,
  `Papers.arxiv_2105_12516.isClosed_frobeniusUncertaintySet`,
  `Papers.arxiv_2105_12516.toeplitzBasis`,
  `Papers.arxiv_2105_12516.toeplitzBasis_def`,
  `Papers.arxiv_2105_12516.toeplitzBasis_apply`,
  `Papers.arxiv_2105_12516.toeplitzIndexSet`,
  `Papers.arxiv_2105_12516.toeplitzIndexSet_def`,
  `Papers.arxiv_2105_12516.mem_toeplitzIndexSet_iff`,
  `Papers.arxiv_2105_12516.sub_mem_toeplitzIndexSet`,
  `Papers.arxiv_2105_12516.toeplitzBasis_sum_apply`,
  `Papers.arxiv_2105_12516.structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.structuredUncertaintySet_def`,
  `Papers.arxiv_2105_12516.mem_structuredUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.zero_mem_structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.neg_mem_structuredUncertaintySet_iff`,
  `Papers.arxiv_2105_12516.convex_structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.isCompact_structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.isClosed_structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.isBounded_structuredUncertaintySet`.
- **EIV decomposition & 8 identification formulations**:
  `Papers.arxiv_2105_12516.toeplitzDesign_add`,
  `Papers.arxiv_2105_12516.toeplitzDesign_mem_structuredUncertaintySet`,
  `Papers.arxiv_2105_12516.toeplitzDesign_add_disturbance`,
  `Papers.arxiv_2105_12516.eiv_output_identities`,
  `Papers.arxiv_2105_12516.continuous_norm_sub_toEuclideanLin_sq`,
  `Papers.arxiv_2105_12516.setRobustObjective`,
  `Papers.arxiv_2105_12516.setRobustObjective_def`,
  `Papers.arxiv_2105_12516.setRobustObjective_nonneg`,
  `Papers.arxiv_2105_12516.bddAbove_norm_sq_image_of_isCompact`,
  `Papers.arxiv_2105_12516.bddAbove_norm_sq_image_of_isBounded`,
  `Papers.arxiv_2105_12516.lsObjective_le_setRobustObjective`,
  `Papers.arxiv_2105_12516.setRobustObjective_mono`,
  `Papers.arxiv_2105_12516.setRobustRegObjective`,
  `Papers.arxiv_2105_12516.setRobustRegObjective_def`,
  `Papers.arxiv_2105_12516.setRobustRegObjective_eq_add_of_bddAbove`,
  `Papers.arxiv_2105_12516.setRobustRegObjective_eq_add_of_isCompact`,
  `Papers.arxiv_2105_12516.setRobustRegObjective_eq_add`,
  `Papers.arxiv_2105_12516.rlsObjective`,
  `Papers.arxiv_2105_12516.rlsObjective_def`,
  `Papers.arxiv_2105_12516.rlsObjective_nonneg`,
  `Papers.arxiv_2105_12516.srlsObjective`,
  `Papers.arxiv_2105_12516.srlsObjective_def`,
  `Papers.arxiv_2105_12516.srlsObjective_nonneg`,
  `Papers.arxiv_2105_12516.krlsObjective`,
  `Papers.arxiv_2105_12516.krlsObjective_def`,
  `Papers.arxiv_2105_12516.krlsObjective_nonneg`,
  `Papers.arxiv_2105_12516.rregObjective`,
  `Papers.arxiv_2105_12516.rregObjective_def`,
  `Papers.arxiv_2105_12516.rregObjective_eq_add`,
  `Papers.arxiv_2105_12516.rregObjective_nonneg`,
  `Papers.arxiv_2105_12516.srregObjective`,
  `Papers.arxiv_2105_12516.srregObjective_def`,
  `Papers.arxiv_2105_12516.srregObjective_eq_add`,
  `Papers.arxiv_2105_12516.srregObjective_nonneg`,
  `Papers.arxiv_2105_12516.krregObjective`,
  `Papers.arxiv_2105_12516.krregObjective_def`,
  `Papers.arxiv_2105_12516.krregObjective_eq_add`,
  `Papers.arxiv_2105_12516.krregObjective_nonneg`,
  `Papers.arxiv_2105_12516.krlsObjective_eq_kernelRobustObjective_sq`,
  `Papers.arxiv_2105_12516.krlsObjective_eq_sq`,
  `Papers.arxiv_2105_12516.rlsObjective_eq_sq`,
  `Papers.arxiv_2105_12516.exists_pos_isMinOn_krlsObjective_gReg`.

## Source correspondence

- `sec_05_KernelBasedUncertaintySet_and_EIV.tex`:
  - Kernel-based uncertainty set `\eqref{eqn:Urho}` (lines 4–11):
    `Papers.arxiv_2105_12516.kernelUncertaintySet`,
    `Papers.arxiv_2105_12516.mem_kernelUncertaintySet_iff_kernelMatNorm_le`,
    `Papers.arxiv_2105_12516.kernelUncertaintySet_eq_frobBall`,
    `Papers.arxiv_2105_12516.convex_kernelUncertaintySet`,
    `Papers.arxiv_2105_12516.isCompact_kernelUncertaintySet`.
  - EIV disturbance decomposition `\eqref{eqn:yPsiDeltag}`, `\eqref{eqn:yPhigDeltag}`
    (lines 20–29): `Papers.arxiv_2105_12516.toeplitzDesign_add_disturbance`,
    `Papers.arxiv_2105_12516.eiv_output_identities`.
  - Eight identification formulations `\eqref{eqn:LS_Psi}`–`\eqref{eqn:KRRegLS_Psi}` and
    structured uncertainty set `\eqref{eqn:Srho}` (lines 32–107; `LS` and `RegLS` already in
    `SystemIdentification.lean`): `Papers.arxiv_2105_12516.frobeniusUncertaintySet`,
    `Papers.arxiv_2105_12516.toeplitzBasis`, `Papers.arxiv_2105_12516.toeplitzIndexSet`,
    `Papers.arxiv_2105_12516.structuredUncertaintySet`, `Papers.arxiv_2105_12516.rlsObjective`,
    `Papers.arxiv_2105_12516.srlsObjective`, `Papers.arxiv_2105_12516.krlsObjective`,
    `Papers.arxiv_2105_12516.rregObjective`, `Papers.arxiv_2105_12516.srregObjective`,
    `Papers.arxiv_2105_12516.krregObjective`, `Papers.arxiv_2105_12516.rlsObjective_eq_sq`,
    `Papers.arxiv_2105_12516.krlsObjective_eq_sq`.
  - Remark 2 convexity and attainment, Butterworth test filter stability, performance metrics,
    and `Fin 2` witnesses are formalized in `Papers.arxiv_2105_12516.ConvexityAndMetrics`.
- `sec_06_Discussion.tex`:
  - Structural comparison of worst-case robust formulations via uncertainty-set geometry and
    RegLS–KRLS optimality correspondence (lines 6–22):
    `Papers.arxiv_2105_12516.exists_pos_isMinOn_krlsObjective_gReg`,
    `Papers.arxiv_2105_12516.setRobustObjective_mono`,
    `Papers.arxiv_2105_12516.lsObjective_le_setRobustObjective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

/-! ### Kernel-Based, Frobenius, and Structured Toeplitz Uncertainty Sets -/

section UncertaintySets

/-- The kernel-based uncertainty set `𝒰_ρ := {Δ ∈ ℝ^{nd × ng} | trace(Δ K Δᵀ) ≤ ρ^2}`
(`\eqref{eqn:Urho}`). -/
def kernelUncertaintySet {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ) :
    Set (Matrix (Fin nd) (Fin ng) ℝ) :=
  {Δ | (Δ * K * Δᵀ).trace ≤ ρ ^ 2}

/-- Unfolded definition of `Papers.arxiv_2105_12516.kernelUncertaintySet`. -/
theorem kernelUncertaintySet_def {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ) :
    kernelUncertaintySet K nd ρ = {Δ | (Δ * K * Δᵀ).trace ≤ ρ ^ 2} := rfl

@[simp, grind =]
theorem mem_kernelUncertaintySet_iff {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    Δ ∈ kernelUncertaintySet K nd ρ ↔ (Δ * K * Δᵀ).trace ≤ ρ ^ 2 := Iff.rfl

/-- Characterization of `kernelUncertaintySet` via `kernelMatNorm` when `K.PosSemidef` and
`0 ≤ ρ`. -/
theorem mem_kernelUncertaintySet_iff_kernelMatNorm_le {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosSemidef) (nd : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    Δ ∈ kernelUncertaintySet K nd ρ ↔ kernelMatNorm K Δ ≤ ρ := by
  rw [mem_kernelUncertaintySet_iff, ← kernelMatInner_def, ← kernelMatNorm_sq_of_posSemidef hK,
    sq_le_sq₀ (kernelMatNorm_nonneg K Δ) hρ]

/-- Identification of `kernelUncertaintySet K nd ρ` with `frobBall R ρ` under any factorization
`R * Rᵀ = K` and `0 ≤ ρ`. -/
theorem kernelUncertaintySet_eq_frobBall {ng : ℕ} {K R : Matrix (Fin ng) (Fin ng) ℝ}
    (hKR : R * Rᵀ = K) (nd : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    kernelUncertaintySet K nd ρ = frobBall R ρ := by
  ext Δ
  rw [mem_kernelUncertaintySet_iff, mem_frobBall_iff]
  have hsq : ‖Δ * R‖ ^ 2 = (Δ * K * Δᵀ).trace := by
    rw [frobeniusNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc R, hKR, Matrix.mul_assoc]
  rw [← hsq, sq_le_sq₀ (norm_nonneg (Δ * R)) hρ]

/-- The zero matrix always belongs to `kernelUncertaintySet K nd ρ`. -/
theorem zero_mem_kernelUncertaintySet {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ)
    (ρ : ℝ) : (0 : Matrix (Fin nd) (Fin ng) ℝ) ∈ kernelUncertaintySet K nd ρ := by
  simp [mem_kernelUncertaintySet_iff, sq_nonneg]

theorem neg_mem_kernelUncertaintySet_iff {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ)
    (ρ : ℝ) (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    -Δ ∈ kernelUncertaintySet K nd ρ ↔ Δ ∈ kernelUncertaintySet K nd ρ := by
  simp [mem_kernelUncertaintySet_iff]

/-- Convexity of `kernelUncertaintySet K nd ρ` for every positive-semidefinite kernel `K`. -/
theorem convex_kernelUncertaintySet {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosSemidef) (nd : ℕ) (ρ : ℝ) :
    Convex ℝ (kernelUncertaintySet K nd ρ) := by
  have hmem : ∀ Δ : Matrix (Fin nd) (Fin ng) ℝ,
      Δ ∈ kernelUncertaintySet K nd ρ ↔ kernelMatNorm K Δ ≤ |ρ| := fun Δ ↦ by
    rw [mem_kernelUncertaintySet_iff, ← kernelMatInner_def, ← kernelMatNorm_sq_of_posSemidef hK,
      ← sq_abs ρ, sq_le_sq₀ (kernelMatNorm_nonneg K Δ) (abs_nonneg ρ)]
  intro Δ₁ h₁ Δ₂ h₂ a b ha hb hab
  rw [hmem] at h₁ h₂ ⊢
  calc kernelMatNorm K (a • Δ₁ + b • Δ₂)
      ≤ kernelMatNorm K (a • Δ₁) + kernelMatNorm K (b • Δ₂) :=
        kernelMatNorm_add_le_of_posSemidef hK _ _
    _ = |a| * kernelMatNorm K Δ₁ + |b| * kernelMatNorm K Δ₂ := by
        rw [kernelMatNorm_smul, kernelMatNorm_smul]
    _ = a * kernelMatNorm K Δ₁ + b * kernelMatNorm K Δ₂ := by
        rw [abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * |ρ| + b * |ρ| := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hb)
    _ = |ρ| := by linear_combination hab * |ρ|

/-- Closedness of `kernelUncertaintySet K nd ρ`. -/
theorem isClosed_kernelUncertaintySet {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) (nd : ℕ)
    (ρ : ℝ) : IsClosed (kernelUncertaintySet K nd ρ) := by
  have hentry : ∀ (i : Fin nd) (j : Fin ng),
      Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ Δ i j) := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  have hcont : Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ (Δ * K * Δᵀ).trace) := by
    have hform : (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ (Δ * K * Δᵀ).trace) =
        fun Δ ↦ ∑ i : Fin nd, ∑ l : Fin ng, (∑ j : Fin ng, Δ i j * K j l) * Δ i l := by
      ext Δ
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [hform]
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun l _ ↦ ?_
    refine Continuous.mul (continuous_finsetSum _ fun j _ ↦ ?_) (hentry i l)
    exact (hentry i j).mul continuous_const
  exact isClosed_Iic.preimage hcont

/-- Compactness of `kernelUncertaintySet K nd ρ` for positive-definite `K`. -/
theorem isCompact_kernelUncertaintySet {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosDef) (nd : ℕ) (ρ : ℝ) :
    IsCompact (kernelUncertaintySet K nd ρ) := by
  obtain ⟨R, _, _, hR, hKR⟩ := exists_isLowerTriangular_isUnit_mul_transpose_eq hK
  have hdet : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR
  let M : ℝ := |ρ| * ‖R⁻¹‖
  have hsub : kernelUncertaintySet K nd ρ ⊆
      Set.pi Set.univ fun _ : Fin nd ↦
        Set.pi Set.univ fun _ : Fin ng ↦ Set.Icc (-M) M := by
    intro Δ hΔ i _ j _
    have hΔR : ‖Δ * R‖ ≤ |ρ| := by
      have hsq : ‖Δ * R‖ ^ 2 = (Δ * K * Δᵀ).trace := by
        rw [frobeniusNorm_sq_eq_trace, Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc R, hKR, Matrix.mul_assoc]
      rw [mem_kernelUncertaintySet_iff, ← hsq, ← sq_abs ρ] at hΔ
      exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg ρ)).mp hΔ
    have hΔ_frob : ‖Δ‖ ≤ M := by
      have hdecomp : Δ = (Δ * R) * R⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv R hdet, Matrix.mul_one]
      have hmul := Matrix.frobenius_norm_mul (Δ * R) R⁻¹
      rw [← hdecomp] at hmul
      exact hmul.trans (mul_le_mul_of_nonneg_right hΔR (norm_nonneg _))
    have habs : |Δ i j| ≤ ‖Δ‖ := by
      have hi : |Δ i j| ^ 2 ≤ ∑ j' : Fin ng, Δ i j' ^ 2 := by
        rw [sq_abs]
        exact Finset.single_le_sum (fun j' _ ↦ sq_nonneg (Δ i j')) (Finset.mem_univ j)
      have hall := Finset.single_le_sum (f := fun i' : Fin nd ↦ ∑ j' : Fin ng, Δ i' j' ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [← frobeniusNorm_sq_eq_sum_sq] at hall
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp (hi.trans hall)
    exact abs_le.mp (habs.trans hΔ_frob)
  exact (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_kernelUncertaintySet K nd ρ) hsub

/-- The Frobenius-norm uncertainty set `{Δ ∈ ℝ^{nd × ng} | ‖Δ‖_F ≤ ρ}`
(`\eqref{eqn:RLS_Psi}`, `\eqref{eqn:RRegLS_Psi}`). -/
def frobeniusUncertaintySet (nd ng : ℕ) (ρ : ℝ) : Set (Matrix (Fin nd) (Fin ng) ℝ) :=
  {Δ | ‖Δ‖ ≤ ρ}

/-- Unfolded definition of `Papers.arxiv_2105_12516.frobeniusUncertaintySet`. -/
theorem frobeniusUncertaintySet_def (nd ng : ℕ) (ρ : ℝ) :
    frobeniusUncertaintySet nd ng ρ = {Δ | ‖Δ‖ ≤ ρ} := rfl

@[simp, grind =]
theorem mem_frobeniusUncertaintySet_iff (nd ng : ℕ) (ρ : ℝ) (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    Δ ∈ frobeniusUncertaintySet nd ng ρ ↔ ‖Δ‖ ≤ ρ := Iff.rfl

/-- Identification of `frobeniusUncertaintySet nd ng ρ` with `frobBall 1 ρ`. -/
theorem frobeniusUncertaintySet_eq_frobBall_one (nd ng : ℕ) (ρ : ℝ) :
    frobeniusUncertaintySet nd ng ρ = frobBall (1 : Matrix (Fin ng) (Fin ng) ℝ) ρ := by
  ext Δ
  rw [mem_frobeniusUncertaintySet_iff, mem_frobBall_iff, Matrix.mul_one]

/-- When `0 ≤ ρ`, `frobeniusUncertaintySet nd ng ρ` equals `kernelUncertaintySet 1 nd ρ`. -/
theorem frobeniusUncertaintySet_eq_kernelUncertaintySet_one (nd ng : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    frobeniusUncertaintySet nd ng ρ =
      kernelUncertaintySet (1 : Matrix (Fin ng) (Fin ng) ℝ) nd ρ := by
  rw [frobeniusUncertaintySet_eq_frobBall_one,
    ← kernelUncertaintySet_eq_frobBall (K := 1) (R := 1) (by simp) nd hρ]

/-- `0 ∈ frobeniusUncertaintySet nd ng ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_frobeniusUncertaintySet (nd ng : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix (Fin nd) (Fin ng) ℝ) ∈ frobeniusUncertaintySet nd ng ρ := by
  simpa [mem_frobeniusUncertaintySet_iff] using hρ

theorem neg_mem_frobeniusUncertaintySet_iff (nd ng : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    -Δ ∈ frobeniusUncertaintySet nd ng ρ ↔ Δ ∈ frobeniusUncertaintySet nd ng ρ := by
  simp [mem_frobeniusUncertaintySet_iff]

/-- Convexity of `frobeniusUncertaintySet nd ng ρ`. -/
theorem convex_frobeniusUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    Convex ℝ (frobeniusUncertaintySet nd ng ρ) := by
  by_cases hρ : 0 ≤ ρ
  · rw [frobeniusUncertaintySet_eq_kernelUncertaintySet_one nd ng hρ]
    exact convex_kernelUncertaintySet Matrix.PosSemidef.one nd ρ
  · have hempty : frobeniusUncertaintySet nd ng ρ = ∅ := Set.eq_empty_of_forall_notMem fun Δ hΔ ↦
      (lt_of_lt_of_le (lt_of_not_ge hρ) (norm_nonneg Δ)).not_ge hΔ
    rw [hempty]; exact convex_empty

/-- Compactness of `frobeniusUncertaintySet nd ng ρ`. -/
theorem isCompact_frobeniusUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    IsCompact (frobeniusUncertaintySet nd ng ρ) := by
  by_cases hρ : 0 ≤ ρ
  · rw [frobeniusUncertaintySet_eq_kernelUncertaintySet_one nd ng hρ]
    exact isCompact_kernelUncertaintySet Matrix.PosDef.one nd ρ
  · have hempty : frobeniusUncertaintySet nd ng ρ = ∅ := Set.eq_empty_of_forall_notMem fun Δ hΔ ↦
      (lt_of_lt_of_le (lt_of_not_ge hρ) (norm_nonneg Δ)).not_ge hΔ
    rw [hempty]; exact isCompact_empty

/-- Closedness of `frobeniusUncertaintySet nd ng ρ`. -/
theorem isClosed_frobeniusUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    IsClosed (frobeniusUncertaintySet nd ng ρ) :=
  (isCompact_frobeniusUncertaintySet nd ng ρ).isClosed

/-- Elementary `0–1` Toeplitz basis matrix `E^{(k)} ∈ ℝ^{nd × ng}` with `E^{(k)}_{i,j} = 1`
when `(i : ℤ) - (j : ℤ) = k` and `0` otherwise (`sec_05:57-62`). -/
def toeplitzBasis (nd ng : ℕ) (k : ℤ) : Matrix (Fin nd) (Fin ng) ℝ :=
  Matrix.of fun (i : Fin nd) (j : Fin ng) ↦ if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = k then 1 else 0

/-- Unfolded definition of `Papers.arxiv_2105_12516.toeplitzBasis`. -/
theorem toeplitzBasis_def (nd ng : ℕ) (k : ℤ) :
    toeplitzBasis nd ng k =
      Matrix.of fun (i : Fin nd) (j : Fin ng) ↦
        if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = k then 1 else 0 := rfl

@[simp, grind =]
theorem toeplitzBasis_apply (nd ng : ℕ) (k : ℤ) (i : Fin nd) (j : Fin ng) :
    toeplitzBasis nd ng k i j = if ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) = k then 1 else 0 := rfl

/-- Toeplitz diagonal index set `{-ng + 1, ..., nd - 1}` for `nd × ng` matrices
(`\eqref{eqn:Srho}`). -/
def toeplitzIndexSet (nd ng : ℕ) : Finset ℤ :=
  Finset.Icc (-(ng : ℤ) + 1) ((nd : ℤ) - 1)

/-- Unfolded definition of `Papers.arxiv_2105_12516.toeplitzIndexSet`. -/
theorem toeplitzIndexSet_def (nd ng : ℕ) :
    toeplitzIndexSet nd ng = Finset.Icc (-(ng : ℤ) + 1) ((nd : ℤ) - 1) := rfl

@[simp, grind =]
theorem mem_toeplitzIndexSet_iff (nd ng : ℕ) (k : ℤ) :
    k ∈ toeplitzIndexSet nd ng ↔ -(ng : ℤ) + 1 ≤ k ∧ k ≤ (nd : ℤ) - 1 := Finset.mem_Icc

/-- Every index difference `(i : ℤ) - (j : ℤ)` for `i : Fin nd`, `j : Fin ng` lies in
`toeplitzIndexSet nd ng`. -/
theorem sub_mem_toeplitzIndexSet {nd ng : ℕ} (i : Fin nd) (j : Fin ng) :
    ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ∈ toeplitzIndexSet nd ng := by
  rw [mem_toeplitzIndexSet_iff]; omega

/-- Entrywise evaluation of a Toeplitz linear combination over `toeplitzIndexSet nd ng`. -/
theorem toeplitzBasis_sum_apply (nd ng : ℕ) (δ : ℤ → ℝ) (i : Fin nd) (j : Fin ng) :
    (∑ k ∈ toeplitzIndexSet nd ng, δ k • toeplitzBasis nd ng k) i j =
      δ (((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)) := by
  rw [Matrix.sum_apply]
  have hterm : ∀ k ∈ toeplitzIndexSet nd ng, (δ k • toeplitzBasis nd ng k) i j =
      if k = ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) then δ k else 0 := fun k _ ↦ by
    rw [Matrix.smul_apply, toeplitzBasis_apply, smul_eq_mul]
    by_cases hk : k = ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) <;> simp [hk, Ne.symm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [sub_mem_toeplitzIndexSet i j]

/-- The structured Toeplitz uncertainty set `𝒮_ρ` (`\eqref{eqn:Srho}`). -/
def structuredUncertaintySet (nd ng : ℕ) (ρ : ℝ) : Set (Matrix (Fin nd) (Fin ng) ℝ) :=
  {Δ | ∃ δ : ℤ → ℝ,
    (∑ k ∈ toeplitzIndexSet nd ng, δ k ^ 2 ≤ ρ) ∧
      Δ = ∑ k ∈ toeplitzIndexSet nd ng, δ k • toeplitzBasis nd ng k}

/-- Unfolded definition of `Papers.arxiv_2105_12516.structuredUncertaintySet`. -/
theorem structuredUncertaintySet_def (nd ng : ℕ) (ρ : ℝ) :
    structuredUncertaintySet nd ng ρ =
      {Δ | ∃ δ : ℤ → ℝ,
        (∑ k ∈ toeplitzIndexSet nd ng, δ k ^ 2 ≤ ρ) ∧
          Δ = ∑ k ∈ toeplitzIndexSet nd ng, δ k • toeplitzBasis nd ng k} := rfl

@[simp, grind =]
theorem mem_structuredUncertaintySet_iff (nd ng : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    Δ ∈ structuredUncertaintySet nd ng ρ ↔
      ∃ δ : ℤ → ℝ,
        (∑ k ∈ toeplitzIndexSet nd ng, δ k ^ 2 ≤ ρ) ∧
          Δ = ∑ k ∈ toeplitzIndexSet nd ng, δ k • toeplitzBasis nd ng k := Iff.rfl

/-- `0 ∈ structuredUncertaintySet nd ng ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_structuredUncertaintySet (nd ng : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (0 : Matrix (Fin nd) (Fin ng) ℝ) ∈ structuredUncertaintySet nd ng ρ :=
  ⟨fun _ ↦ 0, by simpa using hρ, by simp⟩

theorem neg_mem_structuredUncertaintySet_iff (nd ng : ℕ) (ρ : ℝ)
    (Δ : Matrix (Fin nd) (Fin ng) ℝ) :
    -Δ ∈ structuredUncertaintySet nd ng ρ ↔ Δ ∈ structuredUncertaintySet nd ng ρ := by
  have hneg : ∀ M : Matrix (Fin nd) (Fin ng) ℝ,
      M ∈ structuredUncertaintySet nd ng ρ → -M ∈ structuredUncertaintySet nd ng ρ := by
    rintro M ⟨δ, hsum, rfl⟩
    exact ⟨fun k ↦ -δ k, by simpa only [neg_sq] using hsum, by
      simp only [neg_smul, Finset.sum_neg_distrib]⟩
  exact ⟨fun h ↦ neg_neg Δ ▸ hneg (-Δ) h, hneg Δ⟩

private noncomputable def toeplitzLift (nd ng : ℕ) :
    EuclideanSpace ℝ (toeplitzIndexSet nd ng) →ₗ[ℝ] Matrix (Fin nd) (Fin ng) ℝ where
  toFun δ := ∑ k : toeplitzIndexSet nd ng, δ k • toeplitzBasis nd ng k.1
  map_add' δ₁ δ₂ := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c δ := by
    simp only [PiLp.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma continuous_toeplitzLift (nd ng : ℕ) : Continuous (toeplitzLift nd ng) :=
  continuous_finsetSum (Finset.univ : Finset (toeplitzIndexSet nd ng))
    (f := fun k (δ : EuclideanSpace ℝ (toeplitzIndexSet nd ng)) ↦ δ k • toeplitzBasis nd ng k.1)
    fun k _ ↦ (PiLp.continuous_apply 2 (fun _ : toeplitzIndexSet nd ng ↦ ℝ) k).smul continuous_const

private lemma structuredUncertaintySet_eq_image (nd ng : ℕ) (ρ : ℝ) :
    structuredUncertaintySet nd ng ρ =
      toeplitzLift nd ng '' {δ : EuclideanSpace ℝ (toeplitzIndexSet nd ng) | ‖δ‖ ^ 2 ≤ ρ} := by
  ext Δ; constructor
  · rintro ⟨δ, hsum, rfl⟩
    refine ⟨WithLp.toLp 2 fun k ↦ δ k.1, ?_,
      Finset.sum_coe_sort (toeplitzIndexSet nd ng) (fun k ↦ δ k • toeplitzBasis nd ng k)⟩
    rw [Set.mem_ofPred_eq, EuclideanSpace.real_norm_sq_eq]
    change ∑ k : toeplitzIndexSet nd ng, δ k.1 ^ 2 ≤ ρ
    rwa [Finset.sum_coe_sort (toeplitzIndexSet nd ng) (fun k ↦ δ k ^ 2)]
  · rintro ⟨δ', hnorm, rfl⟩
    refine ⟨fun k ↦ if hk : k ∈ toeplitzIndexSet nd ng then δ' ⟨k, hk⟩ else 0, ?_, ?_⟩
    · rw [Set.mem_ofPred_eq, EuclideanSpace.real_norm_sq_eq] at hnorm
      rw [← Finset.sum_coe_sort (toeplitzIndexSet nd ng)]
      exact le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ by simp [k.2])) hnorm
    · change ∑ k : toeplitzIndexSet nd ng, δ' k • toeplitzBasis nd ng k.1 = _
      rw [← Finset.sum_coe_sort (toeplitzIndexSet nd ng)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]

private lemma ball_sq_eq_closedBall_or_empty {α : Type*} [Fintype α] (ρ : ℝ) :
    {δ : EuclideanSpace ℝ α | ‖δ‖ ^ 2 ≤ ρ} =
      if 0 ≤ ρ then Metric.closedBall 0 (Real.sqrt ρ) else ∅ := by
  split_ifs with hρ
  · ext δ; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    rw [← Real.sq_sqrt hρ, sq_le_sq₀ (norm_nonneg δ) (Real.sqrt_nonneg ρ), Real.sq_sqrt hρ]
  · ext δ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge hρ) (sq_nonneg ‖δ‖))

/-- Convexity of `structuredUncertaintySet nd ng ρ`. -/
theorem convex_structuredUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    Convex ℝ (structuredUncertaintySet nd ng ρ) := by
  rw [structuredUncertaintySet_eq_image, ball_sq_eq_closedBall_or_empty]
  split_ifs
  · exact (convex_closedBall (0 : EuclideanSpace ℝ (toeplitzIndexSet nd ng))
      (Real.sqrt ρ)).linear_image (toeplitzLift nd ng)
  · rw [Set.image_empty]; exact convex_empty

/-- Compactness of `structuredUncertaintySet nd ng ρ`. -/
theorem isCompact_structuredUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    IsCompact (structuredUncertaintySet nd ng ρ) := by
  rw [structuredUncertaintySet_eq_image, ball_sq_eq_closedBall_or_empty]
  split_ifs
  · exact (isCompact_closedBall (0 : EuclideanSpace ℝ (toeplitzIndexSet nd ng))
      (Real.sqrt ρ)).image (continuous_toeplitzLift nd ng)
  · rw [Set.image_empty]; exact isCompact_empty

/-- Closedness of `structuredUncertaintySet nd ng ρ`. -/
theorem isClosed_structuredUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    IsClosed (structuredUncertaintySet nd ng ρ) :=
  (isCompact_structuredUncertaintySet nd ng ρ).isClosed

/-- Boundedness of `structuredUncertaintySet nd ng ρ` in the Frobenius norm. -/
theorem isBounded_structuredUncertaintySet (nd ng : ℕ) (ρ : ℝ) :
    Bornology.IsBounded (structuredUncertaintySet nd ng ρ) :=
  (isCompact_structuredUncertaintySet nd ng ρ).isBounded

end UncertaintySets

/-! ### Errors-in-Variables (EIV) Input-Disturbance Decomposition -/

section EIVDecomposition

/-- Additive decomposition of `toeplitzDesign` under additive input disturbances `u + d`. -/
theorem toeplitzDesign_add (u d : ℤ → ℝ) (nd ng : ℕ) :
    toeplitzDesign (fun t ↦ u t + d t) nd ng =
      toeplitzDesign u nd ng + toeplitzDesign d nd ng := by
  ext i j
  simp [toeplitzDesign_apply]

/-- Every disturbance Toeplitz matrix `toeplitzDesign d nd ng` lies in `structuredUncertaintySet`
with squared-entry radius `∑ k ∈ toeplitzIndexSet nd ng, d k ^ 2`. -/
theorem toeplitzDesign_mem_structuredUncertaintySet (d : ℤ → ℝ) (nd ng : ℕ) :
    toeplitzDesign d nd ng ∈
      structuredUncertaintySet nd ng (∑ k ∈ toeplitzIndexSet nd ng, d k ^ 2) := by
  refine ⟨d, le_rfl, ?_⟩
  ext i j
  rw [toeplitzDesign_apply, toeplitzBasis_sum_apply]

/-- EIV Toeplitz decomposition (`sec_05:20-29`): `toeplitzDesign (u + d) nd ng` splits as
`toeplitzDesign u nd ng + toeplitzDesign d nd ng`, with disturbance matrix in
`structuredUncertaintySet`. -/
theorem toeplitzDesign_add_disturbance (u d : ℤ → ℝ) (nd ng : ℕ) :
    toeplitzDesign (fun t ↦ u t + d t) nd ng =
        toeplitzDesign u nd ng + toeplitzDesign d nd ng ∧
      toeplitzDesign d nd ng ∈
        structuredUncertaintySet nd ng (∑ k ∈ toeplitzIndexSet nd ng, d k ^ 2) :=
  ⟨toeplitzDesign_add u d nd ng, toeplitzDesign_mem_structuredUncertaintySet d nd ng⟩

/-- Equivalent EIV output identities (`\eqref{eqn:yPsiDeltag}`, `\eqref{eqn:yPhigDeltag}`):
when `Ψ = Φ + Δ` and `y.ofLp = Φ *ᵥ g.ofLp`, we have `y.ofLp = (Ψ - Δ) *ᵥ g.ofLp` and
`y.ofLp = Ψ *ᵥ g.ofLp + (-Δ *ᵥ g.ofLp)`. -/
theorem eiv_output_identities {nd ng : ℕ} {Ψ Φ Δ : Matrix (Fin nd) (Fin ng) ℝ}
    {y : EuclideanSpace ℝ (Fin nd)} {g : EuclideanSpace ℝ (Fin ng)}
    (hΨ : Ψ = Φ + Δ) (hy : y.ofLp = Φ *ᵥ g.ofLp) :
    y.ofLp = (Ψ - Δ) *ᵥ g.ofLp ∧ y.ofLp = Ψ *ᵥ g.ofLp + (-Δ *ᵥ g.ofLp) := by
  have hΦ : Φ = Ψ - Δ := eq_sub_of_add_eq hΨ.symm
  have h1 : y.ofLp = (Ψ - Δ) *ᵥ g.ofLp := by rw [hy, hΦ]
  refine ⟨h1, ?_⟩
  rw [h1, Matrix.sub_mulVec, Matrix.neg_mulVec, sub_eq_add_neg]

end EIVDecomposition

/-! ### Eight Identification Formulations and Inner Supremum Evaluations -/

section RobustIdentification

/-- Continuity of the squared-residual map `Δ ↦ ‖y - (Ψ - Δ) g‖ ^ 2`. -/
theorem continuous_norm_sub_toEuclideanLin_sq {nd ng : ℕ}
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) :
    Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) := by
  have hentry : ∀ (i : Fin nd) (j : Fin ng),
      Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ Δ i j) := fun i j ↦
    (continuous_apply j).comp (continuous_apply i)
  have hlin : Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ Δ.toEuclideanLin g) := by
    have hform : (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ Δ.toEuclideanLin g) =
        fun Δ ↦ WithLp.toLp 2 fun i : Fin nd ↦ ∑ j : Fin ng, Δ i j * g j := by
      ext Δ i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [hform]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin nd ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    exact continuous_finsetSum _ fun j _ ↦ (hentry i j).mul continuous_const
  have hsub : Continuous (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ y - (Ψ - Δ).toEuclideanLin g) := by
    have hform : (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ y - (Ψ - Δ).toEuclideanLin g) =
        fun Δ ↦ Δ.toEuclideanLin g + (y - Ψ.toEuclideanLin g) := by
      funext Δ; rw [map_sub, LinearMap.sub_apply]; abel
    rw [hform]; exact hlin.add continuous_const
  exact hsub.norm.pow 2

/-- Generic set-robust least-squares objective `sup_{Δ ∈ U} ‖y - (Ψ - Δ) g‖^2`. -/
def setRobustObjective {nd ng : ℕ} (U : Set (Matrix (Fin nd) (Fin ng) ℝ))
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  sSup ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U)

theorem setRobustObjective_def {nd ng : ℕ} (U : Set (Matrix (Fin nd) (Fin ng) ℝ))
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) :
    setRobustObjective U Ψ y g =
      sSup ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U) := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.setRobustObjective`. -/
theorem setRobustObjective_nonneg {nd ng : ℕ} (U : Set (Matrix (Fin nd) (Fin ng) ℝ))
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) : 0 ≤ setRobustObjective U Ψ y g := by
  rw [setRobustObjective_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ sq_nonneg _

/-- Boundedness above of the squared-residual image over any compact set `U`. -/
theorem bddAbove_norm_sq_image_of_isCompact {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hUc : IsCompact U) (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) :
    BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U) :=
  (hUc.image (continuous_norm_sub_toEuclideanLin_sq Ψ y g)).bddAbove

/-- Boundedness above of the squared-residual image over any Frobenius-bounded set `U`. -/
theorem bddAbove_norm_sq_image_of_isBounded {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hUb : Bornology.IsBounded U) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng)) :
    BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U) := by
  obtain ⟨R, hR⟩ := hUb.subset_closedBall (0 : Matrix (Fin nd) (Fin ng) ℝ)
  refine ⟨(‖y - Ψ.toEuclideanLin g‖ + max R 0 * ‖g‖) ^ 2, fun _ ⟨Δ, hΔ, h⟩ ↦ h ▸ ?_⟩
  have hΔR : ‖Δ‖ ≤ max R 0 := by
    have hdist : ‖Δ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hΔ
    exact hdist.trans (le_max_left R 0)
  have hsub : y - (Ψ - Δ).toEuclideanLin g = (y - Ψ.toEuclideanLin g) + Δ.toEuclideanLin g := by
    rw [map_sub, LinearMap.sub_apply]; abel
  have hΔg : ‖Δ.toEuclideanLin g‖ ≤ ‖Δ‖ * ‖g‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Δ) (norm_nonneg g)),
      mul_pow]
    exact norm_toEuclideanLin_sq_le_norm_sq_mul_norm_sq Δ g
  have hnorm : ‖y - (Ψ - Δ).toEuclideanLin g‖ ≤ ‖y - Ψ.toEuclideanLin g‖ + max R 0 * ‖g‖ := by
    rw [hsub]
    exact (norm_add_le _ _).trans (add_le_add_right (hΔg.trans (mul_le_mul_of_nonneg_right hΔR
      (norm_nonneg g))) _)
  exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2

/-- Whenever `0 ∈ U` and the squared-residual image is bounded above, `lsObjective Ψ y g` is
bounded above by `setRobustObjective U Ψ y g`. -/
theorem lsObjective_le_setRobustObjective {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (h0 : (0 : Matrix (Fin nd) (Fin ng) ℝ) ∈ U) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng))
    (hbdd : BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U)) :
    lsObjective Ψ y g ≤ setRobustObjective U Ψ y g := by
  rw [lsObjective_def, setRobustObjective_def]
  exact le_csSup hbdd ⟨0, h0, by simp⟩

/-- Monotonicity of `setRobustObjective` in the uncertainty set `U₁ ⊆ U₂`. -/
theorem setRobustObjective_mono {nd ng : ℕ} {U₁ U₂ : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hsub : U₁ ⊆ U₂) (hUne : U₁.Nonempty) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (g : EuclideanSpace ℝ (Fin ng))
    (hbdd : BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U₂)) :
    setRobustObjective U₁ Ψ y g ≤ setRobustObjective U₂ Ψ y g := by
  rw [setRobustObjective_def, setRobustObjective_def]
  exact csSup_le_csSup hbdd (hUne.image _) (Set.image_mono hsub)

/-- Generic set-robust regularized least-squares objective
`sup_{Δ ∈ U} (‖y - (Ψ - Δ) g‖^2 + λ gᵀ K⁻¹ g)`
(`\eqref{eqn:RRegLS_Psi}`..`\eqref{eqn:KRRegLS_Psi}`). -/
def setRobustRegObjective {nd ng : ℕ} (U : Set (Matrix (Fin nd) (Fin ng) ℝ))
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  sSup ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2 + lam * regPenalty K g) '' U)

theorem setRobustRegObjective_def {nd ng : ℕ} (U : Set (Matrix (Fin nd) (Fin ng) ℝ))
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    setRobustRegObjective U Ψ y K lam g =
      sSup ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2 + lam * regPenalty K g) '' U) := rfl

/-- Pulling the `Δ`-independent regularization penalty outside `sSup` when `U.Nonempty` and the
squared-residual image is bounded above. -/
theorem setRobustRegObjective_eq_add_of_bddAbove {nd ng : ℕ}
    {U : Set (Matrix (Fin nd) (Fin ng) ℝ)} (hUne : U.Nonempty)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) (g : EuclideanSpace ℝ (Fin ng))
    (hbdd : BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U)) :
    setRobustRegObjective U Ψ y K lam g =
      setRobustObjective U Ψ y g + lam * regPenalty K g := by
  rw [setRobustRegObjective_def, setRobustObjective_def]
  set c := lam * regPenalty K g
  refine le_antisymm (csSup_le (hUne.image _) fun _ ⟨Δ, hΔ, h⟩ ↦
      h ▸ by linarith [le_csSup hbdd ⟨Δ, hΔ, rfl⟩]) ?_
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_add : BddAbove ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2 + c) '' U) :=
    ⟨M + c, fun _ ⟨Δ, hΔ, h⟩ ↦ h ▸ by linarith [hM ⟨Δ, hΔ, rfl⟩]⟩
  exact add_le_of_le_sub_right (csSup_le (hUne.image _) fun _ ⟨Δ, hΔ, h⟩ ↦
    h ▸ le_sub_iff_add_le.mpr (le_csSup hbdd_add ⟨Δ, hΔ, rfl⟩))

/-- Pulling the `Δ`-independent regularization penalty outside `sSup` over nonempty compact `U`. -/
theorem setRobustRegObjective_eq_add_of_isCompact {nd ng : ℕ}
    {U : Set (Matrix (Fin nd) (Fin ng) ℝ)} (hUne : U.Nonempty) (hUc : IsCompact U)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    setRobustRegObjective U Ψ y K lam g =
      setRobustObjective U Ψ y g + lam * regPenalty K g :=
  setRobustRegObjective_eq_add_of_bddAbove hUne Ψ y K lam g
    (bddAbove_norm_sq_image_of_isCompact hUc Ψ y g)

/-- Pulling the `Δ`-independent regularization penalty outside `sSup` over nonempty bounded `U`. -/
theorem setRobustRegObjective_eq_add {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hUne : U.Nonempty) (hUb : Bornology.IsBounded U)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    setRobustRegObjective U Ψ y K lam g =
      setRobustObjective U Ψ y g + lam * regPenalty K g :=
  setRobustRegObjective_eq_add_of_bddAbove hUne Ψ y K lam g
    (bddAbove_norm_sq_image_of_isBounded hUb Ψ y g)

/-- Formulation 3 (`\eqref{eqn:RLS_Psi}`): Robust Least-Squares objective `rlsObjective`. -/
def rlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustObjective (frobeniusUncertaintySet nd ng ρ) Ψ y g

theorem rlsObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    rlsObjective Ψ y ρ g = setRobustObjective (frobeniusUncertaintySet nd ng ρ) Ψ y g := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.rlsObjective`. -/
theorem rlsObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ rlsObjective Ψ y ρ g := setRobustObjective_nonneg _ Ψ y g

/-- Formulation 4 (`\eqref{eqn:SRLS_Psi}`): Structured Robust Least-Squares objective. -/
def srlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustObjective (structuredUncertaintySet nd ng ρ) Ψ y g

theorem srlsObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    srlsObjective Ψ y ρ g = setRobustObjective (structuredUncertaintySet nd ng ρ) Ψ y g := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.srlsObjective`. -/
theorem srlsObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ srlsObjective Ψ y ρ g := setRobustObjective_nonneg _ Ψ y g

/-- Formulation 5 (`\eqref{eqn:KRLS_Psi}`): Kernel-based Robust Least-Squares objective. -/
def krlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustObjective (kernelUncertaintySet K nd ρ) Ψ y g

theorem krlsObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    krlsObjective Ψ y K ρ g = setRobustObjective (kernelUncertaintySet K nd ρ) Ψ y g := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.krlsObjective`. -/
theorem krlsObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ krlsObjective Ψ y K ρ g := setRobustObjective_nonneg _ Ψ y g

/-- Formulation 6 (`\eqref{eqn:RRegLS_Psi}`): Robust Regularized Least-Squares objective. -/
def rregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustRegObjective (frobeniusUncertaintySet nd ng ρ) Ψ y K lam g

theorem rregObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    rregObjective Ψ y K lam ρ g =
      setRobustRegObjective (frobeniusUncertaintySet nd ng ρ) Ψ y K lam g := rfl

/-- Splitting `rregObjective` into `rlsObjective + lam * regPenalty` when `0 ≤ ρ`. -/
theorem rregObjective_eq_add {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    rregObjective Ψ y K lam ρ g = rlsObjective Ψ y ρ g + lam * regPenalty K g :=
  setRobustRegObjective_eq_add_of_isCompact ⟨0, zero_mem_frobeniusUncertaintySet nd ng hρ⟩
    (isCompact_frobeniusUncertaintySet nd ng ρ) Ψ y K lam g

/-- Nonnegativity of `Papers.arxiv_2105_12516.rregObjective` when `0 ≤ ρ`, `0 ≤ lam`, and
`K.PosDef`. -/
theorem rregObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ rregObjective Ψ y K lam ρ g := by
  rw [rregObjective_eq_add Ψ y K lam hρ g]
  exact add_nonneg (rlsObjective_nonneg Ψ y ρ g) (mul_nonneg hlam (regPenalty_nonneg hK g))

/-- Formulation 7 (`\eqref{eqn:SRRegLS_Psi}`): Structured Robust Regularized Least-Squares. -/
def srregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustRegObjective (structuredUncertaintySet nd ng ρ) Ψ y K lam g

theorem srregObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    srregObjective Ψ y K lam ρ g =
      setRobustRegObjective (structuredUncertaintySet nd ng ρ) Ψ y K lam g := rfl

/-- Splitting `srregObjective` into `srlsObjective + lam * regPenalty` when `0 ≤ ρ`. -/
theorem srregObjective_eq_add {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam : ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    srregObjective Ψ y K lam ρ g = srlsObjective Ψ y ρ g + lam * regPenalty K g :=
  setRobustRegObjective_eq_add_of_isCompact ⟨0, zero_mem_structuredUncertaintySet nd ng hρ⟩
    (isCompact_structuredUncertaintySet nd ng ρ) Ψ y K lam g

/-- Nonnegativity of `Papers.arxiv_2105_12516.srregObjective` when `0 ≤ ρ`, `0 ≤ lam`, and
`K.PosDef`. -/
theorem srregObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ srregObjective Ψ y K lam ρ g := by
  rw [srregObjective_eq_add Ψ y K lam hρ g]
  exact add_nonneg (srlsObjective_nonneg Ψ y ρ g) (mul_nonneg hlam (regPenalty_nonneg hK g))

/-- Formulation 8 (`\eqref{eqn:KRRegLS_Psi}`): Kernel-based Robust Regularized Least-Squares. -/
def krregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  setRobustRegObjective (kernelUncertaintySet K nd ρ) Ψ y K lam g

theorem krregObjective_def {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) (K : Matrix (Fin ng) (Fin ng) ℝ) (lam ρ : ℝ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    krregObjective Ψ y K lam ρ g =
      setRobustRegObjective (kernelUncertaintySet K nd ρ) Ψ y K lam g := rfl

/-- Splitting `krregObjective` into `krlsObjective + lam * regPenalty` when `K.PosDef`. -/
theorem krregObjective_eq_add {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    (lam ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    krregObjective Ψ y K lam ρ g = krlsObjective Ψ y K ρ g + lam * regPenalty K g :=
  setRobustRegObjective_eq_add_of_isCompact ⟨0, zero_mem_kernelUncertaintySet K nd ρ⟩
    (isCompact_kernelUncertaintySet hK nd ρ) Ψ y K lam g

/-- Nonnegativity of `Papers.arxiv_2105_12516.krregObjective` when `0 ≤ lam` and `K.PosDef`. -/
theorem krregObjective_nonneg {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ) (g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ krregObjective Ψ y K lam ρ g := by
  rw [krregObjective_eq_add Ψ y hK lam ρ g]
  exact add_nonneg (krlsObjective_nonneg Ψ y K ρ g) (mul_nonneg hlam (regPenalty_nonneg hK g))

/-- Agreement of `krlsObjective` and `kernelRobustObjective ^ 2` for `0 < nd`, `0 < ρ`, `K.PosDef`.
-/
theorem krlsObjective_eq_kernelRobustObjective_sq {nd ng : ℕ} (hnd : 0 < nd)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {ρ : ℝ} (hρ : 0 < ρ)
    (g : EuclideanSpace ℝ (Fin ng)) :
    krlsObjective Ψ y K ρ g = kernelRobustObjective Ψ y K ρ g ^ 2 := by
  have hset : kernelUncertaintySet K nd ρ = kernelBall K nd ρ := by
    ext Δ
    rw [mem_kernelUncertaintySet_iff_kernelMatNorm_le hK.posSemidef nd hρ.le, mem_kernelBall_iff]
  rw [krlsObjective_def, setRobustObjective_def, hset]
  exact kernelRobustObjective_sq_eq hnd hρ hK Ψ y g

/-- Closed-form inner evaluation for KRLS: when `0 < nd`, `0 < ρ`, and `K.PosDef`,
`krlsObjective Ψ y K ρ g = (‖y - Ψ.toEuclideanLin g‖ + ρ * kernelVecNorm K⁻¹ g) ^ 2`. -/
theorem krlsObjective_eq_sq {nd ng : ℕ} (hnd : 0 < nd) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    krlsObjective Ψ y K ρ g = (‖y - Ψ.toEuclideanLin g‖ + ρ * kernelVecNorm K⁻¹ g) ^ 2 := by
  rw [krlsObjective_eq_kernelRobustObjective_sq hnd Ψ y hK hρ g,
    kernelRobustObjective_eq hnd hρ hK Ψ y g, norm_sub_rev]

/-- Closed-form inner evaluation for RLS (`K = 1`): when `0 < nd` and `0 < ρ`,
`rlsObjective Ψ y ρ g = (‖y - Ψ.toEuclideanLin g‖ + ρ * ‖g‖) ^ 2`. -/
theorem rlsObjective_eq_sq {nd ng : ℕ} (hnd : 0 < nd) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {ρ : ℝ} (hρ : 0 < ρ) (g : EuclideanSpace ℝ (Fin ng)) :
    rlsObjective Ψ y ρ g = (‖y - Ψ.toEuclideanLin g‖ + ρ * ‖g‖) ^ 2 := by
  have h1 : rlsObjective Ψ y ρ g = krlsObjective Ψ y 1 ρ g := by
    rw [rlsObjective_def, krlsObjective_def,
      frobeniusUncertaintySet_eq_kernelUncertaintySet_one nd ng hρ.le]
  rw [h1, krlsObjective_eq_sq hnd Ψ y Matrix.PosDef.one hρ g, inv_one, kernelVecNorm_one]

/-- RegLS–KRLS optimality correspondence: `gReg Ψ y K lam` minimizes `krlsObjective` for
some `ρ > 0`. -/
theorem exists_pos_isMinOn_krlsObjective_gReg {nd ng : ℕ} (hnd : 0 < nd)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∃ ρ > 0, IsMinOn (krlsObjective Ψ y K ρ) Set.univ (gReg Ψ y K lam) := by
  obtain ⟨ρ, hρ, hmin⟩ := thm_RegLS_is_KRLS_sq hnd Ψ y hK hlam
  exact ⟨ρ, hρ, fun g _ ↦ by
    simpa only [krlsObjective_eq_kernelRobustObjective_sq hnd Ψ y hK hρ] using
      hmin (Set.mem_univ g)⟩

end RobustIdentification

end

end Papers.arxiv_2105_12516

end
