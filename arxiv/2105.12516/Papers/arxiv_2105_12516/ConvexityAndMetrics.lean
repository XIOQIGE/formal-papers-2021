module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohammad Khosravi and Roy S. Smith, "On Robustness of Kernel-Based Regularized System
Identification", arXiv:2105.12516, https://arxiv.org/abs/2105.12516. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2105_12516.UncertaintySet

/-!
# Convexity, Attainment, Evaluation Metrics, and Butterworth Filter Stability

This module completes the formalization of Sections 5 and 6
(`sec_05_KernelBasedUncertaintySet_and_EIV.tex` and
`sec_06_Discussion.tex`) of Khosravi and Smith, *On Robustness of
Kernel-Based Regularized System Identification* (`arXiv:2105.12516`), building on the uncertainty
sets and identification objectives in `Papers.arxiv_2105_12516.UncertaintySet`.

## Main declarations

- **Remark 3 (convexity, strict convexity, continuity, and attainment)**:
  `Papers.arxiv_2105_12516.convexOn_setRobustObjective`,
  `Papers.arxiv_2105_12516.convexOn_rlsObjective`,
  `Papers.arxiv_2105_12516.convexOn_srlsObjective`,
  `Papers.arxiv_2105_12516.convexOn_krlsObjective`,
  `Papers.arxiv_2105_12516.convexOn_regPenalty`,
  `Papers.arxiv_2105_12516.strictConvexOn_regPenalty`,
  `Papers.arxiv_2105_12516.convexOn_rregObjective`,
  `Papers.arxiv_2105_12516.convexOn_srregObjective`,
  `Papers.arxiv_2105_12516.convexOn_krregObjective`,
  `Papers.arxiv_2105_12516.strictConvexOn_rregObjective`,
  `Papers.arxiv_2105_12516.strictConvexOn_srregObjective`,
  `Papers.arxiv_2105_12516.strictConvexOn_krregObjective`,
  `Papers.arxiv_2105_12516.isGreatest_setRobustObjective_of_isCompact`,
  `Papers.arxiv_2105_12516.continuous_setRobustObjective`,
  `Papers.arxiv_2105_12516.continuous_regPenalty`,
  `Papers.arxiv_2105_12516.exists_isMinOn_setRobustRegObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_rlsObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_srlsObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_krlsObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_rregObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_srregObjective`,
  `Papers.arxiv_2105_12516.exists_isMinOn_krregObjective`.
- **Evaluation metrics and Butterworth test filter stability**:
  `Papers.arxiv_2105_12516.normalizedRMSE`,
  `Papers.arxiv_2105_12516.normalizedRMSE_def`,
  `Papers.arxiv_2105_12516.normalizedRMSE_nonneg`,
  `Papers.arxiv_2105_12516.normalizedRMSE_self`,
  `Papers.arxiv_2105_12516.meanEntryVec`,
  `Papers.arxiv_2105_12516.meanEntryVec_def`,
  `Papers.arxiv_2105_12516.meanEntryVec_apply`,
  `Papers.arxiv_2105_12516.rSquaredMetric`,
  `Papers.arxiv_2105_12516.rSquaredMetric_def`,
  `Papers.arxiv_2105_12516.rSquaredMetric_self`,
  `Papers.arxiv_2105_12516.rSquaredMetric_le_hundred`,
  `Papers.arxiv_2105_12516.butterworthDenom`,
  `Papers.arxiv_2105_12516.butterworthDenom_def`,
  `Papers.arxiv_2105_12516.butterworthDenom_root_norm_sq`,
  `Papers.arxiv_2105_12516.butterworthDenom_root_norm_gt_one`,
  `Papers.arxiv_2105_12516.butterworthDenom_inv_root_norm_lt_one`.
- **Non-vacuity and set-separation witnesses on `Fin 2`**:
  `Papers.arxiv_2105_12516.uncertaintySet_separation_fin_two`,
  `Papers.arxiv_2105_12516.all_eight_objectives_attained_fin_two`.

## Source correspondence

- `sec_05_KernelBasedUncertaintySet_and_EIV.tex`:
  - Remark 3 convexity and attainment of all eight optimization problems (lines 108–111):
    `Papers.arxiv_2105_12516.convexOn_setRobustObjective`,
    `Papers.arxiv_2105_12516.convexOn_rlsObjective`,
    `Papers.arxiv_2105_12516.convexOn_srlsObjective`,
    `Papers.arxiv_2105_12516.convexOn_krlsObjective`,
    `Papers.arxiv_2105_12516.convexOn_rregObjective`,
    `Papers.arxiv_2105_12516.convexOn_srregObjective`,
    `Papers.arxiv_2105_12516.convexOn_krregObjective`,
    `Papers.arxiv_2105_12516.strictConvexOn_rregObjective`,
    `Papers.arxiv_2105_12516.strictConvexOn_srregObjective`,
    `Papers.arxiv_2105_12516.strictConvexOn_krregObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_rlsObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_srlsObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_krlsObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_rregObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_srregObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_krregObjective`
    (complementing `Papers.arxiv_2105_12516.convexOn_lsObjective`,
    `Papers.arxiv_2105_12516.strictConvexOn_regObjective`,
    `Papers.arxiv_2105_12516.exists_isMinOn_lsObjective`, and
    `Papers.arxiv_2105_12516.isMinOn_regObjective_gReg`).
  - Butterworth test filter (line 125) and performance metrics (lines 133–138):
    `Papers.arxiv_2105_12516.butterworthDenom`,
    `Papers.arxiv_2105_12516.butterworthDenom_root_norm_gt_one`,
    `Papers.arxiv_2105_12516.butterworthDenom_inv_root_norm_lt_one`,
    `Papers.arxiv_2105_12516.normalizedRMSE`,
    `Papers.arxiv_2105_12516.meanEntryVec`,
    `Papers.arxiv_2105_12516.rSquaredMetric`.
- `sec_06_Discussion.tex`:
  - Concrete `Fin 2` set-separation and eight-formulation attainment witnesses (lines 6–22):
    `Papers.arxiv_2105_12516.uncertaintySet_separation_fin_two`,
    `Papers.arxiv_2105_12516.all_eight_objectives_attained_fin_two`.

## Formalization notes

None. (Remark 3 holds directly as proved below; the numerical Monte Carlo simulations and
empirical statistics in Table 1 and Figures 1–2 are outside deductive scope.)
-/

@[expose] public section

namespace Papers.arxiv_2105_12516

open scoped Matrix InnerProductSpace RealInnerProductSpace Matrix.Norms.Frobenius

noncomputable section

/-! ### Remark 3: Convexity, Strict Convexity, Continuity, and Attainment -/

section ConvexityAndAttainment

/-- **Remark 3 (generic robust convexity)**: for any nonempty compact uncertainty set `U`,
`setRobustObjective U Ψ y` is convex on `Set.univ`. -/
theorem convexOn_setRobustObjective {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hUne : U.Nonempty) (hUc : IsCompact U) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) :
    ConvexOn ℝ Set.univ (setRobustObjective U Ψ y) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  rw [setRobustObjective_def, setRobustObjective_def, setRobustObjective_def]
  refine csSup_le (hUne.image _) ?_
  rintro _ ⟨Δ, hΔ, rfl⟩
  have hconv := (convexOn_lsObjective (Ψ - Δ) y).2 (Set.mem_univ g₁) (Set.mem_univ g₂) ha hb hab
  simp only [lsObjective_def, smul_eq_mul] at hconv ⊢
  calc ‖y - (Ψ - Δ).toEuclideanLin (a • g₁ + b • g₂)‖ ^ 2
      ≤ a * ‖y - (Ψ - Δ).toEuclideanLin g₁‖ ^ 2 + b * ‖y - (Ψ - Δ).toEuclideanLin g₂‖ ^ 2 :=
        hconv
    _ ≤ a * sSup ((fun Δ' ↦ ‖y - (Ψ - Δ').toEuclideanLin g₁‖ ^ 2) '' U) +
          b * sSup ((fun Δ' ↦ ‖y - (Ψ - Δ').toEuclideanLin g₂‖ ^ 2) '' U) := by
        gcongr
        · exact le_csSup (bddAbove_norm_sq_image_of_isCompact hUc Ψ y g₁) ⟨Δ, hΔ, rfl⟩
        · exact le_csSup (bddAbove_norm_sq_image_of_isCompact hUc Ψ y g₂) ⟨Δ, hΔ, rfl⟩

/-- Convexity of the RLS objective (`\eqref{eqn:RLS_Psi}`) on `Set.univ` for `0 ≤ ρ`. -/
theorem convexOn_rlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (rlsObjective Ψ y ρ) := by
  change ConvexOn ℝ Set.univ (setRobustObjective (frobeniusUncertaintySet nd ng ρ) Ψ y)
  exact convexOn_setRobustObjective ⟨0, zero_mem_frobeniusUncertaintySet nd ng hρ⟩
    (isCompact_frobeniusUncertaintySet nd ng ρ) Ψ y

/-- Convexity of the SRLS objective (`\eqref{eqn:SRLS_Psi}`) on `Set.univ` for `0 ≤ ρ`. -/
theorem convexOn_srlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (srlsObjective Ψ y ρ) := by
  change ConvexOn ℝ Set.univ (setRobustObjective (structuredUncertaintySet nd ng ρ) Ψ y)
  exact convexOn_setRobustObjective ⟨0, zero_mem_structuredUncertaintySet nd ng hρ⟩
    (isCompact_structuredUncertaintySet nd ng ρ) Ψ y

/-- Convexity of the KRLS objective (`\eqref{eqn:KRLS_Psi}`) on `Set.univ` for `K.PosDef`. -/
theorem convexOn_krlsObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) (ρ : ℝ) :
    ConvexOn ℝ Set.univ (krlsObjective Ψ y K ρ) := by
  change ConvexOn ℝ Set.univ (setRobustObjective (kernelUncertaintySet K nd ρ) Ψ y)
  exact convexOn_setRobustObjective ⟨0, zero_mem_kernelUncertaintySet K nd ρ⟩
    (isCompact_kernelUncertaintySet hK nd ρ) Ψ y

private lemma posSemidef_inv_of_posSemidef {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosSemidef) : K⁻¹.PosSemidef := by
  by_cases hdet : K.det = 0
  · rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    exact Matrix.PosSemidef.zero
  · have hU : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hdet)
    exact (hK.posDef_iff_isUnit.mpr hU).inv.posSemidef

private lemma regPenalty_convex_identity {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosSemidef) (g₁ g₂ : EuclideanSpace ℝ (Fin ng)) {a b : ℝ} (hab : a + b = 1) :
    a * regPenalty K g₁ + b * regPenalty K g₂ - regPenalty K (a • g₁ + b • g₂) =
      a * b * kernelVecInner K⁻¹ (g₁ - g₂) (g₁ - g₂) := by
  have hsymK : K⁻¹.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (posSemidef_inv_of_posSemidef hK).isHermitian
  have ha_id : a - a ^ 2 = a * b := by rw [show b = 1 - a by linarith]; ring
  have hb_id : b - b ^ 2 = a * b := by rw [show a = 1 - b by linarith]; ring
  simp only [regPenalty_def, kernelVecInner_add_left, kernelVecInner_add_right,
    kernelVecInner_smul_left, kernelVecInner_smul_right, kernelVecInner_sub_left,
    kernelVecInner_sub_right, kernelVecInner_comm_of_isSymm hsymK g₂ g₁]
  calc a * kernelVecInner K⁻¹ g₁ g₁ + b * kernelVecInner K⁻¹ g₂ g₂ -
        (a * (a * kernelVecInner K⁻¹ g₁ g₁ + b * kernelVecInner K⁻¹ g₁ g₂) +
          b * (a * kernelVecInner K⁻¹ g₁ g₂ + b * kernelVecInner K⁻¹ g₂ g₂))
      = (a - a ^ 2) * kernelVecInner K⁻¹ g₁ g₁ + (b - b ^ 2) * kernelVecInner K⁻¹ g₂ g₂ -
          2 * (a * b) * kernelVecInner K⁻¹ g₁ g₂ := by ring
    _ = a * b * (kernelVecInner K⁻¹ g₁ g₁ - 2 * kernelVecInner K⁻¹ g₁ g₂ +
          kernelVecInner K⁻¹ g₂ g₂) := by rw [ha_id, hb_id]; ring
    _ = a * b * ((kernelVecInner K⁻¹ g₁ g₁ - kernelVecInner K⁻¹ g₁ g₂) -
          (kernelVecInner K⁻¹ g₁ g₂ - kernelVecInner K⁻¹ g₂ g₂)) := by ring

/-- Convexity of `regPenalty K` on `Set.univ` whenever `K.PosSemidef`. -/
theorem convexOn_regPenalty {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosSemidef) :
    ConvexOn ℝ Set.univ (regPenalty K) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ a b ha hb hab ↦ ?_⟩
  have hid := regPenalty_convex_identity hK g₁ g₂ hab
  have hnn : 0 ≤ a * b * kernelVecInner K⁻¹ (g₁ - g₂) (g₁ - g₂) :=
    mul_nonneg (mul_nonneg ha hb) (kernelVecInner_self_nonneg (posSemidef_inv_of_posSemidef hK) _)
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `regPenalty K` on `Set.univ` whenever `K.PosDef`. -/
theorem strictConvexOn_regPenalty {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) :
    StrictConvexOn ℝ Set.univ (regPenalty K) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ hne a b ha hb hab ↦ ?_⟩
  have hid := regPenalty_convex_identity hK.posSemidef g₁ g₂ hab
  have hpos : 0 < a * b * kernelVecInner K⁻¹ (g₁ - g₂) (g₁ - g₂) :=
    mul_pos (mul_pos ha hb) (kernelVecInner_self_pos hK.inv (sub_ne_zero.mpr hne))
  simp only [smul_eq_mul]
  linarith

/-- Convexity of RRegLS on `Set.univ` when `0 ≤ ρ`, `0 ≤ lam`, and `K.PosSemidef`. -/
theorem convexOn_rregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosSemidef)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (rregObjective Ψ y K lam ρ) := by
  have heq : rregObjective Ψ y K lam ρ = rlsObjective Ψ y ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ rregObjective_eq_add Ψ y K lam hρ g
  rw [heq]
  exact (convexOn_rlsObjective Ψ y hρ).add ((convexOn_regPenalty hK).smul hlam)

/-- Convexity of SRRegLS on `Set.univ` when `0 ≤ ρ`, `0 ≤ lam`, and `K.PosSemidef`. -/
theorem convexOn_srregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosSemidef)
    {lam ρ : ℝ} (hlam : 0 ≤ lam) (hρ : 0 ≤ ρ) :
    ConvexOn ℝ Set.univ (srregObjective Ψ y K lam ρ) := by
  have heq : srregObjective Ψ y K lam ρ = srlsObjective Ψ y ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ srregObjective_eq_add Ψ y K lam hρ g
  rw [heq]
  exact (convexOn_srlsObjective Ψ y hρ).add ((convexOn_regPenalty hK).smul hlam)

/-- Convexity of KRRegLS on `Set.univ` when `0 ≤ lam` and `K.PosDef`. -/
theorem convexOn_krregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 ≤ lam) (ρ : ℝ) :
    ConvexOn ℝ Set.univ (krregObjective Ψ y K lam ρ) := by
  have heq : krregObjective Ψ y K lam ρ = krlsObjective Ψ y K ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ krregObjective_eq_add Ψ y hK lam ρ g
  rw [heq]
  exact (convexOn_krlsObjective Ψ y hK ρ).add ((convexOn_regPenalty hK.posSemidef).smul hlam)

private lemma strictConvexOn_const_mul_regPenalty {ng : ℕ} {K : Matrix (Fin ng) (Fin ng) ℝ}
    (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    StrictConvexOn ℝ Set.univ (fun g : EuclideanSpace ℝ (Fin ng) ↦ lam * regPenalty K g) := by
  refine ⟨convex_univ, fun g₁ _ g₂ _ hne a b ha hb hab ↦ ?_⟩
  have hlt := (strictConvexOn_regPenalty hK).2 (Set.mem_univ g₁) (Set.mem_univ g₂) hne ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  linarith [mul_lt_mul_of_pos_left hlt hlam]

/-- Strict convexity of RRegLS on `Set.univ` when `K.PosDef`, `0 < lam`, and `0 ≤ ρ`. -/
theorem strictConvexOn_rregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ) :
    StrictConvexOn ℝ Set.univ (rregObjective Ψ y K lam ρ) := by
  have heq : rregObjective Ψ y K lam ρ = rlsObjective Ψ y ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ rregObjective_eq_add Ψ y K lam hρ g
  rw [heq]
  exact (convexOn_rlsObjective Ψ y hρ).add_strictConvexOn
    (strictConvexOn_const_mul_regPenalty hK hlam)

/-- Strict convexity of SRRegLS on `Set.univ` when `K.PosDef`, `0 < lam`, and `0 ≤ ρ`. -/
theorem strictConvexOn_srregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ) :
    StrictConvexOn ℝ Set.univ (srregObjective Ψ y K lam ρ) := by
  have heq : srregObjective Ψ y K lam ρ = srlsObjective Ψ y ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ srregObjective_eq_add Ψ y K lam hρ g
  rw [heq]
  exact (convexOn_srlsObjective Ψ y hρ).add_strictConvexOn
    (strictConvexOn_const_mul_regPenalty hK hlam)

/-- Strict convexity of KRRegLS on `Set.univ` when `K.PosDef` and `0 < lam`. -/
theorem strictConvexOn_krregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (ρ : ℝ) :
    StrictConvexOn ℝ Set.univ (krregObjective Ψ y K lam ρ) := by
  have heq : krregObjective Ψ y K lam ρ = krlsObjective Ψ y K ρ + fun g ↦ lam * regPenalty K g :=
    funext fun g ↦ krregObjective_eq_add Ψ y hK lam ρ g
  rw [heq]
  exact (convexOn_krlsObjective Ψ y hK ρ).add_strictConvexOn
    (strictConvexOn_const_mul_regPenalty hK hlam)

/-- Attainment of the inner supremum in `setRobustObjective U Ψ y g` for any nonempty compact
uncertainty set `U`. -/
theorem isGreatest_setRobustObjective_of_isCompact {nd ng : ℕ}
    {U : Set (Matrix (Fin nd) (Fin ng) ℝ)} (hUne : U.Nonempty) (hUc : IsCompact U)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    (g : EuclideanSpace ℝ (Fin ng)) :
    IsGreatest ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U)
      (setRobustObjective U Ψ y g) := by
  obtain ⟨Δ₀, hΔ₀, hmax⟩ := hUc.exists_isMaxOn hUne
    (continuous_norm_sub_toEuclideanLin_sq Ψ y g).continuousOn
  have hgt : IsGreatest ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) '' U)
      (‖y - (Ψ - Δ₀).toEuclideanLin g‖ ^ 2) :=
    ⟨⟨Δ₀, hΔ₀, rfl⟩, fun _ ⟨_, hΔ, h⟩ ↦ h ▸ hmax hΔ⟩
  rw [setRobustObjective_def, hgt.csSup_eq]
  exact hgt

private lemma norm_sub_toEuclideanLin_le_of_frob {nd ng : ℕ}
    {Ψ Δ : Matrix (Fin nd) (Fin ng) ℝ} {M : ℝ} (hΔ : ‖Δ‖ ≤ M)
    (v : EuclideanSpace ℝ (Fin ng)) :
    ‖(Ψ - Δ).toEuclideanLin v‖ ≤ (‖Ψ‖ + M) * ‖v‖ := by
  rw [map_sub, LinearMap.sub_apply]
  have h1 : ‖Ψ.toEuclideanLin v‖ ≤ ‖Ψ‖ * ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Ψ) (norm_nonneg v)), mul_pow]
    exact norm_toEuclideanLin_sq_le_norm_sq_mul_norm_sq Ψ v
  have h2 : ‖Δ.toEuclideanLin v‖ ≤ ‖Δ‖ * ‖v‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg Δ) (norm_nonneg v)), mul_pow]
    exact norm_toEuclideanLin_sq_le_norm_sq_mul_norm_sq Δ v
  calc ‖Ψ.toEuclideanLin v - Δ.toEuclideanLin v‖
      ≤ ‖Ψ.toEuclideanLin v‖ + ‖Δ.toEuclideanLin v‖ := norm_sub_le _ _
    _ ≤ ‖Ψ‖ * ‖v‖ + M * ‖v‖ :=
        add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg v)))
    _ = (‖Ψ‖ + M) * ‖v‖ := by ring

/-- Continuity of `setRobustObjective U Ψ y` for any nonempty compact uncertainty set `U`. -/
theorem continuous_setRobustObjective {nd ng : ℕ} {U : Set (Matrix (Fin nd) (Fin ng) ℝ)}
    (hUne : U.Nonempty) (hUc : IsCompact U) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) :
    Continuous (setRobustObjective U Ψ y) := by
  obtain ⟨R, hR⟩ := hUc.isBounded.subset_closedBall (0 : Matrix (Fin nd) (Fin ng) ℝ)
  let M : ℝ := max R 0
  have hM : ∀ Δ ∈ U, ‖Δ‖ ≤ M := fun Δ hΔ ↦ by
    have hdist : ‖Δ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hΔ
    exact hdist.trans (le_max_left R 0)
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  let B : ℝ := ‖Ψ‖ + M
  let C : ℝ := 2 * (‖y‖ + B * (‖g₀‖ + 1))
  let L : ℝ := B * C
  have hB : 0 ≤ B := add_nonneg (norm_nonneg Ψ) (le_max_right R 0)
  have hC : 0 ≤ C := by positivity
  have hL : 0 ≤ L := mul_nonneg hB hC
  refine ⟨min 1 (ε / (L + 1)), lt_min one_pos (div_pos hε (by linarith)), fun g hg ↦ ?_⟩
  have hgnorm : ‖g‖ ≤ ‖g₀‖ + 1 := by
    have hg1 : ‖g - g₀‖ < 1 := by rw [← dist_eq_norm]; exact lt_of_lt_of_le hg (min_le_left _ _)
    calc ‖g‖ = ‖g₀ + (g - g₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖g₀‖ + ‖g - g₀‖ := norm_add_le _ _
      _ ≤ ‖g₀‖ + 1 := add_le_add_right hg1.le _
  have hstep : ∀ (g₁ g₂ : EuclideanSpace ℝ (Fin ng)),
      ‖g₁‖ ≤ ‖g₀‖ + 1 → ‖g₂‖ ≤ ‖g₀‖ + 1 →
      setRobustObjective U Ψ y g₁ - setRobustObjective U Ψ y g₂ ≤ L * dist g₁ g₂ := by
    intro g₁ g₂ hg₁ hg₂
    rw [setRobustObjective_def, setRobustObjective_def, sub_le_iff_le_add]
    refine csSup_le (hUne.image _) ?_
    rintro _ ⟨Δ, hΔ, rfl⟩
    have hPsiΔ := norm_sub_toEuclideanLin_le_of_frob (Ψ := Ψ) (hM Δ hΔ)
    have ha : ‖y - (Ψ - Δ).toEuclideanLin g₁‖ ≤ ‖y‖ + B * (‖g₀‖ + 1) :=
      (norm_sub_le _ _).trans (add_le_add_right
        ((hPsiΔ g₁).trans (mul_le_mul_of_nonneg_left hg₁ hB)) _)
    have hb : ‖y - (Ψ - Δ).toEuclideanLin g₂‖ ≤ ‖y‖ + B * (‖g₀‖ + 1) :=
      (norm_sub_le _ _).trans (add_le_add_right
        ((hPsiΔ g₂).trans (mul_le_mul_of_nonneg_left hg₂ hB)) _)
    have hdiff :
        ‖y - (Ψ - Δ).toEuclideanLin g₁‖ - ‖y - (Ψ - Δ).toEuclideanLin g₂‖ ≤ B * dist g₁ g₂ := by
      have hlin : (y - (Ψ - Δ).toEuclideanLin g₁) - (y - (Ψ - Δ).toEuclideanLin g₂) =
          (Ψ - Δ).toEuclideanLin (g₂ - g₁) := by
        rw [map_sub (Ψ - Δ).toEuclideanLin g₂ g₁]; abel
      calc ‖y - (Ψ - Δ).toEuclideanLin g₁‖ - ‖y - (Ψ - Δ).toEuclideanLin g₂‖
          ≤ ‖(y - (Ψ - Δ).toEuclideanLin g₁) - (y - (Ψ - Δ).toEuclideanLin g₂)‖ :=
            norm_sub_norm_le _ _
        _ ≤ B * dist g₁ g₂ := by rw [hlin, dist_eq_norm, norm_sub_rev]; exact hPsiΔ (g₂ - g₁)
    have hsum_le : ‖y - (Ψ - Δ).toEuclideanLin g₁‖ + ‖y - (Ψ - Δ).toEuclideanLin g₂‖ ≤ C := by
      dsimp [C]; linarith
    have hsq_diff :
        ‖y - (Ψ - Δ).toEuclideanLin g₁‖ ^ 2 - ‖y - (Ψ - Δ).toEuclideanLin g₂‖ ^ 2 ≤
          L * dist g₁ g₂ := by
      rw [sq_sub_sq, mul_comm (‖y - (Ψ - Δ).toEuclideanLin g₁‖ + _)]
      by_cases hnn : 0 ≤ ‖y - (Ψ - Δ).toEuclideanLin g₁‖ - ‖y - (Ψ - Δ).toEuclideanLin g₂‖
      · exact (mul_le_mul hdiff hsum_le (by positivity) (mul_nonneg hB dist_nonneg)).trans_eq
          (by dsimp [L]; ring)
      · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnn) (by positivity)).trans
          (mul_nonneg hL dist_nonneg)
    linarith [le_csSup (bddAbove_norm_sq_image_of_isCompact hUc Ψ y g₂) ⟨Δ, hΔ, rfl⟩]
  have hg₀_le : ‖g₀‖ ≤ ‖g₀‖ + 1 := le_add_of_nonneg_right zero_le_one
  have h1 := hstep g g₀ hgnorm hg₀_le
  have h2 := hstep g₀ g hg₀_le hgnorm
  rw [dist_comm g₀ g] at h2
  have hgL : dist g g₀ < ε / (L + 1) := lt_of_lt_of_le hg (min_le_right _ _)
  have hLd : L * dist g g₀ < ε := by
    calc L * dist g g₀ ≤ (L + 1) * dist g g₀ := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hgL (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Continuity of `regPenalty K` on `EuclideanSpace ℝ (Fin ng)`. -/
theorem continuous_regPenalty {ng : ℕ} (K : Matrix (Fin ng) (Fin ng) ℝ) :
    Continuous (regPenalty K) := by
  have hform : regPenalty K = fun g ↦ ⟪g, K⁻¹.toEuclideanLin g⟫_ℝ := by
    ext g; rw [regPenalty_def, kernelVecInner_eq_inner_toEuclideanLin]
  rw [hform]; exact continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) K⁻¹).continuous

private lemma exists_isMinOn_of_weightedClosedBall {ng : ℕ}
    {f : EuclideanSpace ℝ (Fin ng) → ℝ} (hf : Continuous f) {M : Matrix (Fin ng) (Fin ng) ℝ}
    (hM : M.PosDef) {r : ℝ} (hr : 0 ≤ r)
    (hcoer : ∀ g : EuclideanSpace ℝ (Fin ng), r < kernelVecNorm M g → f 0 ≤ f g) :
    ∃ g₀ : EuclideanSpace ℝ (Fin ng), IsMinOn f Set.univ g₀ := by
  obtain ⟨g₀, _, hg₀⟩ := (Matrix.isCompact_weightedClosedBall_of_posDef hM 0 r).exists_isMinOn
    ⟨0, Matrix.mem_weightedClosedBall_self hr⟩ hf.continuousOn
  refine ⟨g₀, fun g _ ↦ ?_⟩
  by_cases hgB : g ∈ Matrix.weightedClosedBall M 0 r
  · exact hg₀ hgB
  · have hgt : r < Matrix.weightedDist M 0 g := by
      simpa only [Matrix.mem_weightedClosedBall_iff, not_le] using hgB
    have hnorm : r < kernelVecNorm M g := by
      simpa only [Matrix.weightedDist_def, zero_sub, kernelVecNorm_def,
        Matrix.weightedNorm_neg] using hgt
    exact (hg₀ (Matrix.mem_weightedClosedBall_self hr)).trans (hcoer g hnorm)

/-- Existence of a global minimizer for `setRobustRegObjective U Ψ y K lam` whenever `U` is
nonempty and compact, `K.PosDef`, and `0 < lam`. -/
theorem exists_isMinOn_setRobustRegObjective {nd ng : ℕ}
    {U : Set (Matrix (Fin nd) (Fin ng) ℝ)} (hUne : U.Nonempty) (hUc : IsCompact U)
    (Ψ : Matrix (Fin nd) (Fin ng) ℝ) (y : EuclideanSpace ℝ (Fin nd))
    {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    ∃ g : EuclideanSpace ℝ (Fin ng),
      IsMinOn (setRobustRegObjective U Ψ y K lam) Set.univ g := by
  have heq : setRobustRegObjective U Ψ y K lam =
      fun g ↦ setRobustObjective U Ψ y g + lam * regPenalty K g :=
    funext fun g ↦ setRobustRegObjective_eq_add_of_isCompact hUne hUc Ψ y K lam g
  have hcont : Continuous (setRobustRegObjective U Ψ y K lam) := by
    rw [heq]; exact (continuous_setRobustObjective hUne hUc Ψ y).add
      (continuous_const.mul (continuous_regPenalty K))
  let C₀ : ℝ := setRobustRegObjective U Ψ y K lam 0
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]; rw [heq]
    exact add_nonneg (setRobustObjective_nonneg U Ψ y 0)
      (mul_nonneg hlam.le (regPenalty_nonneg hK 0))
  refine exists_isMinOn_of_weightedClosedBall hcont hK.inv (Real.sqrt_nonneg (C₀ / lam))
    fun g hnorm ↦ ?_
  have hsq : C₀ / lam < kernelVecNorm K⁻¹ g ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg hC₀ hlam.le)]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (kernelVecNorm_nonneg K⁻¹ g)).mpr hnorm
  have hpen : C₀ < lam * regPenalty K g := by
    rw [regPenalty_eq_kernelVecNorm_sq hK]
    calc C₀ = lam * (C₀ / lam) := (mul_div_cancel₀ C₀ hlam.ne').symm
      _ < lam * kernelVecNorm K⁻¹ g ^ 2 := mul_lt_mul_of_pos_left hsq hlam
  change C₀ ≤ setRobustRegObjective U Ψ y K lam g
  rw [heq]; linarith [setRobustObjective_nonneg U Ψ y g]

/-- Existence of a global minimizer for `rlsObjective Ψ y ρ` when `0 < nd` and `0 < ρ`. -/
theorem exists_isMinOn_rlsObjective {nd ng : ℕ} (hnd : 0 < nd) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (rlsObjective Ψ y ρ) Set.univ g := by
  have heq : rlsObjective Ψ y ρ = fun g ↦ (‖y - Ψ.toEuclideanLin g‖ + ρ * ‖g‖) ^ 2 :=
    funext fun g ↦ rlsObjective_eq_sq hnd Ψ y hρ g
  have hcont : Continuous (rlsObjective Ψ y ρ) := by
    rw [heq]
    exact ((continuous_const.sub Ψ.toEuclideanLin.continuous_of_finiteDimensional).norm.add
      (continuous_const.mul continuous_norm)).pow 2
  refine exists_isMinOn_of_weightedClosedBall hcont Matrix.PosDef.one
    (div_nonneg (norm_nonneg y) hρ.le) fun g hnorm ↦ ?_
  rw [kernelVecNorm_one] at hnorm
  have hlt : ‖y‖ < ‖y - Ψ.toEuclideanLin g‖ + ρ * ‖g‖ := by
    calc ‖y‖ = ρ * (‖y‖ / ρ) := (mul_div_cancel₀ ‖y‖ hρ.ne').symm
      _ < ρ * ‖g‖ := mul_lt_mul_of_pos_left hnorm hρ
      _ ≤ ‖y - Ψ.toEuclideanLin g‖ + ρ * ‖g‖ := le_add_of_nonneg_left (norm_nonneg _)
  rw [heq]; simp only [map_zero, sub_zero, norm_zero, mul_zero, add_zero]
  exact pow_le_pow_left₀ (norm_nonneg y) hlt.le 2

/-- Existence of a global minimizer for `srlsObjective Ψ y ρ` when `0 < nd` and `0 < ρ`. -/
theorem exists_isMinOn_srlsObjective {nd ng : ℕ} (hnd : 0 < nd) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (srlsObjective Ψ y ρ) Set.univ g := by
  have hcont : Continuous (srlsObjective Ψ y ρ) :=
    continuous_setRobustObjective ⟨0, zero_mem_structuredUncertaintySet nd ng hρ.le⟩
      (isCompact_structuredUncertaintySet nd ng ρ) Ψ y
  have hsrls0 : srlsObjective Ψ y ρ 0 = ‖y‖ ^ 2 := by
    have hconst : (fun Δ : Matrix (Fin nd) (Fin ng) ℝ ↦ ‖y - (Ψ - Δ).toEuclideanLin 0‖ ^ 2) ''
        structuredUncertaintySet nd ng ρ = {‖y‖ ^ 2} := by
      ext x; simp only [map_zero, sub_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm,
        fun hx ↦ ⟨0, zero_mem_structuredUncertaintySet nd ng hρ.le, hx.symm⟩⟩
    rw [srlsObjective_def, setRobustObjective_def, hconst, csSup_singleton]
  have hcoer_lb : ∀ g : EuclideanSpace ℝ (Fin ng),
      ρ * ‖g‖ ^ 2 ≤ (ng : ℝ) * srlsObjective Ψ y ρ g := by
    intro g
    have hbdd := bddAbove_norm_sq_image_of_isCompact (isCompact_structuredUncertaintySet nd ng ρ)
      Ψ y g
    have hcoord : ∀ j₀ : Fin ng, ρ * g j₀ ^ 2 ≤ srlsObjective Ψ y ρ g := by
      intro j₀
      let k : ℤ := -((j₀ : ℕ) : ℤ)
      have hk : k ∈ toeplitzIndexSet nd ng := by
        rw [mem_toeplitzIndexSet_iff]; dsimp [k]; omega
      let Δ : Matrix (Fin nd) (Fin ng) ℝ := Real.sqrt ρ • toeplitzBasis nd ng k
      have hΔ_mem : Δ ∈ structuredUncertaintySet nd ng ρ := by
        refine ⟨fun m ↦ if m = k then Real.sqrt ρ else 0, ?_, ?_⟩
        · have hterm : ∀ m ∈ toeplitzIndexSet nd ng,
              (if m = k then Real.sqrt ρ else 0) ^ 2 = if m = k then ρ else 0 := fun m _ ↦ by
            split_ifs
            · exact Real.sq_sqrt hρ.le
            · norm_num
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp [hk]
        · ext i j
          rw [toeplitzBasis_sum_apply]
          simp only [Δ, Matrix.smul_apply, toeplitzBasis_apply, smul_eq_mul]
          split_ifs <;> ring
      have hnegΔ_mem : -Δ ∈ structuredUncertaintySet nd ng ρ :=
        (neg_mem_structuredUncertaintySet_iff nd ng ρ Δ).mpr hΔ_mem
      have hle₁ : ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2 ≤ srlsObjective Ψ y ρ g :=
        le_csSup hbdd ⟨Δ, hΔ_mem, rfl⟩
      have hle₂ : ‖y - (Ψ - (-Δ)).toEuclideanLin g‖ ^ 2 ≤ srlsObjective Ψ y ρ g :=
        le_csSup hbdd ⟨-Δ, hnegΔ_mem, rfl⟩
      have hdiff : (2 : ℝ) • Δ.toEuclideanLin g =
          (y - (Ψ - Δ).toEuclideanLin g) - (y - (Ψ - (-Δ)).toEuclideanLin g) := by
        simp only [map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply, two_smul]
        abel
      have htri : 2 * ‖Δ.toEuclideanLin g‖ ≤
          ‖y - (Ψ - Δ).toEuclideanLin g‖ + ‖y - (Ψ - (-Δ)).toEuclideanLin g‖ := by
        have h2 : ‖(2 : ℝ) • Δ.toEuclideanLin g‖ = 2 * ‖Δ.toEuclideanLin g‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        rw [← h2, hdiff]
        exact norm_sub_le _ _
      have hΔg_sq : ‖Δ.toEuclideanLin g‖ ^ 2 ≤ srlsObjective Ψ y ρ g := by
        nlinarith [sq_nonneg (‖y - (Ψ - Δ).toEuclideanLin g‖ - ‖y - (Ψ - (-Δ)).toEuclideanLin g‖),
          norm_nonneg (Δ.toEuclideanLin g), norm_nonneg (y - (Ψ - Δ).toEuclideanLin g),
          norm_nonneg (y - (Ψ - (-Δ)).toEuclideanLin g)]
      let i₀ : Fin nd := ⟨0, hnd⟩
      have heval : Δ.toEuclideanLin g i₀ = Real.sqrt ρ * g j₀ := by
        change (Δ *ᵥ g.ofLp) i₀ = Real.sqrt ρ * g j₀
        rw [Matrix.mulVec, dotProduct]
        have hterm : ∀ j : Fin ng, Δ i₀ j * g.ofLp j =
            if j = j₀ then Real.sqrt ρ * g j₀ else 0 := fun j ↦ by
          simp only [Δ, Matrix.smul_apply, toeplitzBasis_apply, smul_eq_mul, i₀, k]
          have hiff : ((0 : ℕ) : ℤ) - ((j : ℕ) : ℤ) = -((j₀ : ℕ) : ℤ) ↔ j = j₀ := by
            constructor
            · intro h; exact Fin.ext (by omega)
            · intro h; subst h; omega
          split_ifs with h1 h2 h2
          · subst h2; ring
          · exact absurd (hiff.mp h1) h2
          · exact absurd (hiff.mpr h2) h1
          · ring
        rw [Finset.sum_congr rfl (fun j _ ↦ hterm j), Finset.sum_ite_eq']
        simp
      have hrow_le : ρ * g j₀ ^ 2 ≤ ‖Δ.toEuclideanLin g‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        have hsingle := Finset.single_le_sum (f := fun i : Fin nd ↦ (Δ.toEuclideanLin g i) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        rw [heval, mul_pow, Real.sq_sqrt hρ.le] at hsingle
        exact hsingle
      exact hrow_le.trans hΔg_sq
    calc ρ * ‖g‖ ^ 2 = ρ * ∑ j₀ : Fin ng, g j₀ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
      _ = ∑ j₀ : Fin ng, ρ * g j₀ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ _ : Fin ng, srlsObjective Ψ y ρ g := Finset.sum_le_sum fun j₀ _ ↦ hcoord j₀
      _ = (ng : ℝ) * srlsObjective Ψ y ρ g := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine exists_isMinOn_of_weightedClosedBall hcont Matrix.PosDef.one
    (r := Real.sqrt ((ng : ℝ) * ‖y‖ ^ 2 / ρ)) (Real.sqrt_nonneg _) fun g hnorm ↦ ?_
  rw [kernelVecNorm_one] at hnorm
  have hng_pos : 0 < (ng : ℝ) := by
    by_contra hng0
    have hng_eq : ng = 0 := by
      have : (ng : ℝ) = 0 := le_antisymm (not_lt.mp hng0) (Nat.cast_nonneg ng)
      exact_mod_cast this
    subst hng_eq
    have hg0 : g = 0 := Subsingleton.elim g 0
    rw [hg0, norm_zero] at hnorm
    exact (Real.sqrt_nonneg _).not_gt hnorm
  have hsq : (ng : ℝ) * ‖y‖ ^ 2 / ρ < ‖g‖ ^ 2 := by
    rw [← Real.sq_sqrt (div_nonneg (mul_nonneg hng_pos.le (sq_nonneg ‖y‖)) hρ.le)]
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg g)).mpr hnorm
  have hmul : (ng : ℝ) * ‖y‖ ^ 2 < ρ * ‖g‖ ^ 2 := by
    have h := (div_lt_iff₀ hρ).mp hsq
    linarith
  have hle : (ng : ℝ) * ‖y‖ ^ 2 ≤ (ng : ℝ) * srlsObjective Ψ y ρ g := hmul.le.trans (hcoer_lb g)
  rw [hsrls0]
  exact le_of_mul_le_mul_left hle hng_pos

/-- Existence of a global minimizer for `krlsObjective Ψ y K ρ` when `0 < nd`, `0 < ρ`, and
`K.PosDef`. -/
theorem exists_isMinOn_krlsObjective {nd ng : ℕ} (hnd : 0 < nd) (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (krlsObjective Ψ y K ρ) Set.univ g := by
  have heq : krlsObjective Ψ y K ρ =
      fun g ↦ (‖y - Ψ.toEuclideanLin g‖ + ρ * kernelVecNorm K⁻¹ g) ^ 2 :=
    funext fun g ↦ krlsObjective_eq_sq hnd Ψ y hK hρ g
  have hkn : Continuous (kernelVecNorm K⁻¹) := by
    have hform : kernelVecNorm K⁻¹ = fun g ↦ Real.sqrt (regPenalty K g) := by
      ext g; rw [kernelVecNorm_eq_sqrt_kernelVecInner, regPenalty_def]
    rw [hform]; exact (continuous_regPenalty K).sqrt
  have hcont : Continuous (krlsObjective Ψ y K ρ) := by
    rw [heq]
    exact ((continuous_const.sub Ψ.toEuclideanLin.continuous_of_finiteDimensional).norm.add
      (continuous_const.mul hkn)).pow 2
  refine exists_isMinOn_of_weightedClosedBall hcont hK.inv (div_nonneg (norm_nonneg y) hρ.le)
    fun g hnorm ↦ ?_
  have hlt : ‖y‖ < ‖y - Ψ.toEuclideanLin g‖ + ρ * kernelVecNorm K⁻¹ g := by
    calc ‖y‖ = ρ * (‖y‖ / ρ) := (mul_div_cancel₀ ‖y‖ hρ.ne').symm
      _ < ρ * kernelVecNorm K⁻¹ g := mul_lt_mul_of_pos_left hnorm hρ
      _ ≤ ‖y - Ψ.toEuclideanLin g‖ + ρ * kernelVecNorm K⁻¹ g :=
          le_add_of_nonneg_left (norm_nonneg _)
  rw [heq]; simp only [map_zero, sub_zero, kernelVecNorm_zero, mul_zero, add_zero]
  exact pow_le_pow_left₀ (norm_nonneg y) hlt.le 2

/-- Existence of a global minimizer for `rregObjective Ψ y K lam ρ` (`0 ≤ ρ`, `0 < lam`). -/
theorem exists_isMinOn_rregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (rregObjective Ψ y K lam ρ) Set.univ g :=
  exists_isMinOn_setRobustRegObjective ⟨0, zero_mem_frobeniusUncertaintySet nd ng hρ⟩
    (isCompact_frobeniusUncertaintySet nd ng ρ) Ψ y hK hlam

/-- Existence of a global minimizer for `srregObjective Ψ y K lam ρ` (`0 ≤ ρ`, `0 < lam`). -/
theorem exists_isMinOn_srregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam ρ : ℝ} (hlam : 0 < lam) (hρ : 0 ≤ ρ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (srregObjective Ψ y K lam ρ) Set.univ g :=
  exists_isMinOn_setRobustRegObjective ⟨0, zero_mem_structuredUncertaintySet nd ng hρ⟩
    (isCompact_structuredUncertaintySet nd ng ρ) Ψ y hK hlam

/-- Existence of a global minimizer for `krregObjective Ψ y K lam ρ` (`0 < lam`, `K.PosDef`). -/
theorem exists_isMinOn_krregObjective {nd ng : ℕ} (Ψ : Matrix (Fin nd) (Fin ng) ℝ)
    (y : EuclideanSpace ℝ (Fin nd)) {K : Matrix (Fin ng) (Fin ng) ℝ} (hK : K.PosDef)
    {lam : ℝ} (hlam : 0 < lam) (ρ : ℝ) :
    ∃ g : EuclideanSpace ℝ (Fin ng), IsMinOn (krregObjective Ψ y K lam ρ) Set.univ g :=
  exists_isMinOn_setRobustRegObjective ⟨0, zero_mem_kernelUncertaintySet K nd ρ⟩
    (isCompact_kernelUncertaintySet hK nd ρ) Ψ y hK hlam

end ConvexityAndAttainment

/-! ### Evaluation Metrics and Butterworth Test Filter Stability -/

section MetricsAndFilter

/-- Normalized root mean squared error `‖ghat - g‖ / ‖g‖` (`sec_05:133`). -/
def normalizedRMSE {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) : ℝ := ‖ghat - g‖ / ‖g‖

theorem normalizedRMSE_def {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) :
    normalizedRMSE ghat g = ‖ghat - g‖ / ‖g‖ := rfl

/-- Nonnegativity of `Papers.arxiv_2105_12516.normalizedRMSE`. -/
theorem normalizedRMSE_nonneg {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) :
    0 ≤ normalizedRMSE ghat g := div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Exact recovery yields `normalizedRMSE g g = 0` for `g ≠ 0`. -/
theorem normalizedRMSE_self {ng : ℕ} {g : EuclideanSpace ℝ (Fin ng)} (hg : g ≠ 0) :
    normalizedRMSE g g = 0 := by
  rw [normalizedRMSE_def, div_eq_iff (norm_ne_zero_iff.mpr hg), sub_self, norm_zero, zero_mul]

/-- Constant vector `ḡ` whose entries all equal `(ng : ℝ)⁻¹ * ∑ k, g k` (`sec_05:138`). -/
def meanEntryVec {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) : EuclideanSpace ℝ (Fin ng) :=
  WithLp.toLp 2 fun _ : Fin ng ↦ (ng : ℝ)⁻¹ * ∑ k : Fin ng, g k

theorem meanEntryVec_def {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) :
    meanEntryVec g = WithLp.toLp 2 fun _ : Fin ng ↦ (ng : ℝ)⁻¹ * ∑ k : Fin ng, g k := rfl

@[simp, grind =]
theorem meanEntryVec_apply {ng : ℕ} (g : EuclideanSpace ℝ (Fin ng)) (i : Fin ng) :
    meanEntryVec g i = (ng : ℝ)⁻¹ * ∑ k : Fin ng, g k := rfl

/-- Percentage R-squared metric `100 * (1 - ‖ghat - g‖ / ‖g - meanEntryVec g‖)` (`sec_05:136`). -/
def rSquaredMetric {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) : ℝ :=
  100 * (1 - ‖ghat - g‖ / ‖g - meanEntryVec g‖)

theorem rSquaredMetric_def {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) :
    rSquaredMetric ghat g = 100 * (1 - ‖ghat - g‖ / ‖g - meanEntryVec g‖) := rfl

/-- Exact recovery yields `rSquaredMetric g g = 100` when `g - meanEntryVec g ≠ 0`. -/
theorem rSquaredMetric_self {ng : ℕ} {g : EuclideanSpace ℝ (Fin ng)}
    (hg : g - meanEntryVec g ≠ 0) : rSquaredMetric g g = 100 := by
  have hfrac : ‖g - g‖ / ‖g - meanEntryVec g‖ = 0 := by
    rw [div_eq_iff (norm_ne_zero_iff.mpr hg), sub_self, norm_zero, zero_mul]
  rw [rSquaredMetric_def, hfrac, sub_zero, mul_one]

/-- Upper bound `rSquaredMetric ghat g ≤ 100`. -/
theorem rSquaredMetric_le_hundred {ng : ℕ} (ghat g : EuclideanSpace ℝ (Fin ng)) :
    rSquaredMetric ghat g ≤ 100 := by
  rw [rSquaredMetric_def]
  linarith [div_nonneg (norm_nonneg (ghat - g)) (norm_nonneg (g - meanEntryVec g))]

/-- Denominator polynomial `1 - 1.561 X + 0.6414 X^2` of the 2nd-order Butterworth test filter
in `sec_05:125`. -/
def butterworthDenom : Polynomial ℝ :=
  Polynomial.C 1 - Polynomial.C 1.561 * Polynomial.X + Polynomial.C 0.6414 * Polynomial.X ^ 2

/-- Unfolded definition of `Papers.arxiv_2105_12516.butterworthDenom`. -/
theorem butterworthDenom_def :
    butterworthDenom =
      Polynomial.C 1 - Polynomial.C 1.561 * Polynomial.X + Polynomial.C 0.6414 * Polynomial.X ^ 2 :=
  rfl

/-- Exact squared modulus of every complex root of `butterworthDenom`: `‖z‖ ^ 2 = 1 / 0.6414`. -/
theorem butterworthDenom_root_norm_sq {z : ℂ} (hz : Polynomial.aeval z butterworthDenom = 0) :
    ‖z‖ ^ 2 = 1 / 0.6414 := by
  have hpoly : (1 : ℂ) - (1.561 : ℂ) * z + (0.6414 : ℂ) * z ^ 2 = 0 := by
    simpa [butterworthDenom_def] using hz
  have hre : 1 - 1.561 * z.re + 0.6414 * (z.re ^ 2 - z.im ^ 2) = 0 := by
    have hr := congrArg Complex.re hpoly
    simpa [pow_two] using hr
  have him : (-1.561 + 0.6414 * (2 * z.re)) * z.im = 0 := by
    have hi0 := congrArg Complex.im hpoly
    simp only [Complex.sub_im, Complex.one_im, Complex.add_im, Complex.mul_im,
      Complex.zero_im] at hi0
    rw [show (1.561 : ℂ).im = 0 by rfl, show (1.561 : ℂ).re = 1.561 by rfl,
      show (0.6414 : ℂ).im = 0 by rfl, show (0.6414 : ℂ).re = 0.6414 by rfl,
      show (z ^ 2).im = 2 * z.re * z.im by rw [sq, Complex.mul_im]; ring] at hi0
    linarith
  have him_ne : z.im ≠ 0 := fun him0 ↦ by
    rw [him0] at hre
    linarith [sq_nonneg (0.6414 * z.re - 1.561 / 2)]
  have hre_val : 2 * 0.6414 * z.re = 1.561 := by
    rcases mul_eq_zero.mp him with hlin | him0
    · linarith
    · exact absurd him0 him_ne
  have hnormSq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by simp [Complex.normSq_apply, sq]
  rw [Complex.sq_norm, hnormSq]
  have hmul : 0.6414 * (z.re ^ 2 + z.im ^ 2) = 1 := by nlinarith
  linarith

/-- Every complex root `z` of `butterworthDenom` lies strictly outside the closed unit disk:
`1 < ‖z‖`. -/
theorem butterworthDenom_root_norm_gt_one {z : ℂ}
    (hz : Polynomial.aeval z butterworthDenom = 0) : 1 < ‖z‖ := by
  have hsq : 1 < ‖z‖ ^ 2 := by
    rw [butterworthDenom_root_norm_sq hz]
    norm_num
  nlinarith [norm_nonneg z]

/-- Every inverse pole `z⁻¹` of the Butterworth test filter lies strictly inside the open unit
disk: `‖z⁻¹‖ < 1`, ensuring BIBO stability. -/
theorem butterworthDenom_inv_root_norm_lt_one {z : ℂ}
    (hz : Polynomial.aeval z butterworthDenom = 0) : ‖z⁻¹‖ < 1 := by
  have hgt := butterworthDenom_root_norm_gt_one hz
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ hgt

end MetricsAndFilter

/-! ### Non-Vacuity and Set Separation Witnesses on `Fin 2` -/

section Witnesses

/-- Non-vacuity and strict separation witness on `Fin 2`: with `K = witnessKernelFinTwo` and
`ρ = 2`, `toeplitzBasis 2 2 0 ∈ structuredUncertaintySet 2 2 2`, `0 ∈ kernelUncertaintySet K 2 2`,
and `frobeniusUncertaintySet 2 2 2`, `kernelUncertaintySet K 2 2`, and
`structuredUncertaintySet 2 2 2` are pairwise distinct (neither `kernelUncertaintySet` nor
`structuredUncertaintySet` contains the other). -/
theorem uncertaintySet_separation_fin_two :
    let K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
    let ρ : ℝ := 2
    toeplitzBasis 2 2 0 ∈ structuredUncertaintySet 2 2 ρ ∧
      (0 : Matrix (Fin 2) (Fin 2) ℝ) ∈ kernelUncertaintySet K 2 ρ ∧
      frobeniusUncertaintySet 2 2 ρ ≠ kernelUncertaintySet K 2 ρ ∧
      frobeniusUncertaintySet 2 2 ρ ≠ structuredUncertaintySet 2 2 ρ ∧
      kernelUncertaintySet K 2 ρ ≠ structuredUncertaintySet 2 2 ρ := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
  set ρ : ℝ := 2
  have hbasis_mem : toeplitzBasis 2 2 0 ∈ structuredUncertaintySet 2 2 ρ := by
    refine ⟨fun k ↦ if k = 0 then 1 else 0, ?_,
      by ext i j; rw [toeplitzBasis_sum_apply, toeplitzBasis_apply]⟩
    have hset : toeplitzIndexSet 2 2 = ({-1, 0, 1} : Finset ℤ) := by decide
    rw [hset]; norm_num
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let D : Matrix (Fin 2) (Fin 2) ℝ := toeplitzBasis 2 2 0 + toeplitzBasis 2 2 1
  have hA_frob : A ∈ frobeniusUncertaintySet 2 2 ρ := by
    rw [mem_frobeniusUncertaintySet_iff]
    have hsq : ‖A‖ ^ 2 = 1 := by
      rw [frobeniusNorm_sq_eq_sum_sq, Fin.sum_univ_two]; norm_num [A, Fin.sum_univ_two]
    have hnorm : ‖A‖ = 1 := by nlinarith [norm_nonneg A]
    rw [hnorm]; norm_num [ρ]
  have hA_not_struct : A ∉ structuredUncertaintySet 2 2 ρ := by
    rintro ⟨δ, _, hΔ⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hΔ
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hΔ
    rw [toeplitzBasis_sum_apply] at h00 h11; simp [A] at h00 h11; linarith
  have hB_frob : B ∈ frobeniusUncertaintySet 2 2 ρ := by
    rw [mem_frobeniusUncertaintySet_iff]
    have hsq : ‖B‖ ^ 2 = 4 := by
      rw [frobeniusNorm_sq_eq_sum_sq, Fin.sum_univ_two]; norm_num [B, Fin.sum_univ_two]
    have hnorm : ‖B‖ = 2 := by nlinarith [norm_nonneg B]
    rw [hnorm]
  have hB_not_ker : B ∉ kernelUncertaintySet K 2 ρ := by
    rw [mem_kernelUncertaintySet_iff]
    have htr : (B * K * Bᵀ).trace = 12 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, B, K, Fin.sum_univ_two]; norm_num
    rw [htr]; norm_num [ρ]
  have hD_struct : D ∈ structuredUncertaintySet 2 2 ρ := by
    refine ⟨fun k ↦ if k = 0 ∨ k = 1 then 1 else 0, ?_, ?_⟩
    · have hset : toeplitzIndexSet 2 2 = ({-1, 0, 1} : Finset ℤ) := by decide
      have hcard : ({x ∈ ({-1, 0, 1} : Finset ℤ) | x = 0 ∨ x = 1}).card = 2 := by decide
      rw [hset]
      simp only [ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_boole, hcard, Nat.cast_ofNat]
      norm_num [ρ]
    · ext i j; rw [toeplitzBasis_sum_apply]; dsimp [D]; fin_cases i <;> fin_cases j <;> simp
  have hD_not_ker : D ∉ kernelUncertaintySet K 2 ρ := by
    rw [mem_kernelUncertaintySet_iff]
    have htr : (D * K * Dᵀ).trace = 8 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, K, toeplitzBasis_apply,
        Fin.sum_univ_two]
      norm_num
    rw [htr]; norm_num [ρ]
  refine ⟨hbasis_mem, zero_mem_kernelUncertaintySet K 2 ρ, ?_, ?_, ?_⟩
  · intro heq; exact hB_not_ker (heq ▸ hB_frob)
  · intro heq; exact hA_not_struct (heq ▸ hA_frob)
  · intro heq; exact hD_not_ker (heq ▸ hD_struct)

/-- Non-vacuity witness on `Fin 2`: for `Ψ = 1`, `y = ![1, 2]`, `K = witnessKernelFinTwo`,
`lam = 1`, `ρ = 2`, every one of the 8 identification formulations (`LS`, `RegLS`, `RLS`, `SRLS`,
`KRLS`, `RRegLS`, `SRRegLS`, `KRRegLS`) attains a finite global minimum on
`EuclideanSpace ℝ (Fin 2)` and every robust inner supremum is attained. -/
theorem all_eight_objectives_attained_fin_two :
    let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
    let lam : ℝ := 1
    let ρ : ℝ := 2
    (∃ g, IsMinOn (lsObjective Ψ y) Set.univ g) ∧
      (∃ g, IsMinOn (regObjective Ψ y K lam) Set.univ g) ∧
      (∃ g, IsMinOn (rlsObjective Ψ y ρ) Set.univ g) ∧
      (∃ g, IsMinOn (srlsObjective Ψ y ρ) Set.univ g) ∧
      (∃ g, IsMinOn (krlsObjective Ψ y K ρ) Set.univ g) ∧
      (∃ g, IsMinOn (rregObjective Ψ y K lam ρ) Set.univ g) ∧
      (∃ g, IsMinOn (srregObjective Ψ y K lam ρ) Set.univ g) ∧
      (∃ g, IsMinOn (krregObjective Ψ y K lam ρ) Set.univ g) ∧
      (∀ g, IsGreatest ((fun Δ ↦ ‖y - (Ψ - Δ).toEuclideanLin g‖ ^ 2) ''
        kernelUncertaintySet K 2 ρ) (krlsObjective Ψ y K ρ g)) := by
  dsimp only
  set Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  set K : Matrix (Fin 2) (Fin 2) ℝ := witnessKernelFinTwo
  set lam : ℝ := 1
  set ρ : ℝ := 2
  have hK : K.PosDef := witnessKernelFinTwo_posDef
  have hlam : (0 : ℝ) < lam := zero_lt_one
  have hρ : (0 : ℝ) < ρ := zero_lt_two
  refine ⟨exists_isMinOn_lsObjective Ψ y, ⟨gReg Ψ y K lam, isMinOn_regObjective_gReg Ψ y hK hlam⟩,
    exists_isMinOn_rlsObjective (by norm_num) Ψ y hρ,
    exists_isMinOn_srlsObjective (by norm_num) Ψ y hρ,
    exists_isMinOn_krlsObjective (by norm_num) Ψ y hK hρ,
    exists_isMinOn_rregObjective Ψ y hK hlam hρ.le,
    exists_isMinOn_srregObjective Ψ y hK hlam hρ.le,
    exists_isMinOn_krregObjective Ψ y hK hlam ρ, fun g ↦ ?_⟩
  change IsGreatest _ (setRobustObjective (kernelUncertaintySet K 2 ρ) Ψ y g)
  exact isGreatest_setRobustObjective_of_isCompact ⟨0, zero_mem_kernelUncertaintySet K 2 ρ⟩
    (isCompact_kernelUncertaintySet hK 2 ρ) Ψ y g

end Witnesses

end

end Papers.arxiv_2105_12516

end
