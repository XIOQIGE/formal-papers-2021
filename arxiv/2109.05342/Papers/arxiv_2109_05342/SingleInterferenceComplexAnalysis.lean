module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takehiro Kono, Masahiro Yukawa, Tomasz
   Piotrowski, "Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference",
   arXiv:2109.05342 (v1), https://arxiv.org/abs/2109.05342. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_05342.SingleInterferenceComplex
public import Papers.arxiv_2109_05342.SignalRealization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Strict Superiority and Remarks for Single-Interference Complex Beamformers

Strict superiority characterizations of RZF over MVDR and ZF (Theorem 4), optimality/ratio/boundary
identities (Remark 4), phase-alignment analysis of the zero-th coordinate (Remark 5), and
compiling counterexamples for the two Theorem 4 discrepancies in Kono, Yukawa, and Piotrowski,
*Relaxed Zero-Forcing Beamformer under Temporally-Correlated Interference* (`arXiv:2109.05342v1`),
Sections 4.3 and 4.4.4.

## Main declarations

- **Theorem 4 (Strict Superiority & Non-Necessity)**: `rzf_strict_superiority_iff`,
  `rzf_strict_superiority_of_sin_cos_neg`, `rzf_strict_superiority_not_only_if`.
- **Remark 4 Identities, Ratios, and Boundary Cases**: `remark_complex_mse_eq_mmseDr_iff`,
  `remark_mmseDr_div_zf_eq`, `remark_mmseDr_div_mvdr_eq`, `remark_mmseDr_div_mvdr_mem_Ioc`,
  `remark_mvdr_strictMono_c₁NormSq`, `remark_rzf_boundary_cases`.
- **Remark 5 Phase Alignment**: `complexTwoDimRzf_coordZero_phase_uncorr`.
- **Theorem 4 Errata Counterexamples**: `rzf_superiority_missing_sigmaN_counterexample`,
  `rzf_not_equal_mmseDr_counterexample`.

## Source correspondence

Anchored to `yukawa_correctionSept11.tex`:
- Section 4.3, Theorem 4: `rzf_strict_superiority_iff`, `rzf_strict_superiority_of_sin_cos_neg`,
  `rzf_strict_superiority_not_only_if`.
- Section 4.3, Remark 4: `remark_complex_mse_eq_mmseDr_iff`, `remark_mmseDr_div_zf_eq`,
  `remark_mmseDr_div_mvdr_eq`, `remark_mmseDr_div_mvdr_mem_Ioc`, `remark_mvdr_strictMono_c₁NormSq`,
  `remark_rzf_boundary_cases`.
- Section 4.4.4, Remark 5 (eqs. (35)--(36)): `complexTwoDimRzf_coordZero_phase_uncorr`.

## Formalization Notes

- Theorem 4 (`theorem:rzf_superiority`, line 1067) states `0 < δ₁ tan τ < |δ₂|²` as the necessary
  and sufficient condition for strict superiority of RZF over MVDR and ZF, omitting the noise-power
  factor `σₙ²` proved in line 1634 (`0 < δ₁ σₙ² tan τ < |δ₂|²`). Formalized in
  `rzf_strict_superiority_iff` and `rzf_superiority_missing_sigmaN_counterexample`; see
  `README.md#formalization-notes`.
- Theorem 4 (`theorem:rzf_superiority`, lines 1065--1067) states in parentheses that RZF with
  optimal `λ_ε` achieves the minimum distortionless MSE (`MSE_MMSE-DR`) whenever
  `0 < δ₁ σₙ² tan τ < |δ₂|²`. By Theorem 5 (eq. (31)) and Remark 4.1 (lines 1128--1132), for
  complex correlations with `sin(φ_c + φ_z) ≠ 0`, `0 < δ₁ σₙ² tan τ < |δ₂|²` yields
  `MSE_MMSE-DR < MSE_RZF < min(MSE_MVDR, MSE_ZF)`. Formalized in
  `rzf_not_equal_mmseDr_counterexample` and `remark_complex_mse_eq_mmseDr_iff`; see
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Matrix ComplexOrder Topology

namespace Papers.arxiv_2109_05342

section ComplexSuperiorityAndRemarks

private lemma cos_pos_of_mem_Ico_pi_half {τ : ℝ} (hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos τ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hτ.1, Real.pi_pos], hτ.2⟩

/-- Theorem 4 (`theorem:rzf_superiority`, necessary and sufficient condition, repaired): in the
complex single-interference case, the optimal RZF beamformer achieves strictly smaller MSE than
both MVDR and ZF if and only if `0 < δ₁ σₙ² tan τ < |δ₂|²` (repairing the omitted `σₙ²` factor in
line 1067 of `yukawa_correctionSept11.tex`; cf. line 1634). -/
theorem rzf_strict_superiority_iff {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    let δ₁ := complexDeltaOne σnSq τ c₁Abs ϕc ϕz
    let δ₂ := complexDeltaTwo σnSq τ c₁Abs ϕc ϕz
    let lamOpt := complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz
    (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lamOpt <
        singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2) ∧
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lamOpt <
        singleInterfZfMse σnSq τ) ↔
      (0 < δ₁ * σnSq * Real.tan τ ∧
        δ₁ * σnSq * Real.tan τ < Complex.normSq δ₂) := by
  intro δ₁ δ₂ lamOpt
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  obtain ⟨hcase1, hcase2a, hcase2b, hcase2c⟩ :=
    complexRzfMseFormula_isMinOn (σ₁Sq := σ₁Sq) hτ hσ₁ hσn
  constructor
  · rintro ⟨hlt_mvdr, hlt_zf⟩
    by_cases hδ₂0 : δ₂ = 0
    · exfalso
      have heq := hcase1 hδ₂0 lamOpt
      linarith
    · have hnsq_pos : 0 < Complex.normSq δ₂ := Complex.normSq_pos.mpr hδ₂0
      let γ := complexGamma σnSq τ c₁Abs ϕc ϕz
      have hγ_pos : 0 < γ := by
        by_contra hle
        have hlam0 : lamOpt = 0 := by
          have hnot : ¬ (complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1) :=
            fun h => hle h.1
          simp [lamOpt, complexOptimalLambda_def, hnot]
        have := (hcase2a hδ₂0 (not_lt.mp hle)).2 lamOpt (by rw [hlam0]; exact le_rfl)
        linarith
      have hγ_lt1 : γ < 1 := by
        by_contra hge
        have h0 := (hcase2b hδ₂0 (not_lt.mp hge)).2.1
        have hmvdr : complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lamOpt =
            singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2) := by
          dsimp [lamOpt]; rw [h0]; exact complexRzfMseFormula_zero hcos.ne' hden0.ne'
        linarith
      have h1 : 0 < δ₁ * σnSq * Real.tan τ := by
        by_contra hle
        have : γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hnsq_pos.le
        linarith
      have h2 : δ₁ * σnSq * Real.tan τ < Complex.normSq δ₂ := (div_lt_one hnsq_pos).mp hγ_lt1
      exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have hnsq_pos : 0 < Complex.normSq δ₂ := lt_trans h1 h2
    have hδ₂ne : δ₂ ≠ 0 := Complex.normSq_pos.mp hnsq_pos
    have hγIoo : complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1 :=
      ⟨div_pos h1 hnsq_pos, (div_lt_one hnsq_pos).mpr h2⟩
    obtain ⟨hlam_pos, _, hstrict⟩ := hcase2c hδ₂ne hγIoo
    refine ⟨?_, ?_⟩
    · rw [← complexRzfMseFormula_zero hcos.ne' hden0.ne']
      exact hstrict 0 le_rfl hlam_pos.ne
    · have hthm5 := (achieved_mse_complex_eq (σ₁Sq := σ₁Sq) hτ hσ₁ hσn).2.1 hδ₂ne hγIoo
      rw [hthm5, singleInterfMmseDrMse_eq_zf_sub hcos.ne' hden0.ne']
      have htan_nonneg : 0 ≤ Real.tan τ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg
          (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩) hcos.le
      have hδ₁σn_pos : 0 < δ₁ * σnSq := pos_of_mul_pos_left h1 htan_nonneg
      have hδ₁_pos : 0 < δ₁ := pos_of_mul_pos_left hδ₁σn_pos hσn.le
      have htan_pos : 0 < Real.tan τ := pos_of_mul_pos_right h1 hδ₁σn_pos.le
      have hsub_pos : 0 < (δ₁ ^ 2 / Complex.normSq δ₂) *
          (σnSq ^ 2 * Real.tan τ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq)) :=
        mul_pos (div_pos (sq_pos_of_pos hδ₁_pos) hnsq_pos)
          (div_pos (mul_pos (sq_pos_of_pos hσn) (sq_pos_of_pos htan_pos)) hden0)
      linarith

/-- Theorem 4 (`theorem:rzf_superiority`, sufficient condition): if `c₁ ≠ 0` and
`sin τ cos(φ_c + φ_z) < 0`, then `0 < δ₁ σₙ² tan τ < |δ₂|²`, so RZF with optimal `λ_ε` achieves
strictly smaller MSE than both MVDR and ZF. -/
theorem rzf_strict_superiority_of_sin_cos_neg {σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2))
    (hc₁ : 0 < c₁Abs) (hσn : 0 < σnSq)
    (hsc : Real.sin τ * Real.cos (ϕc + ϕz) < 0) :
    0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ ∧
      complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ <
        Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hsin_nonneg : 0 ≤ Real.sin τ :=
    Real.sin_nonneg_of_mem_Icc ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩
  have hsin_pos : 0 < Real.sin τ := by
    rcases eq_or_lt_of_le hsin_nonneg with h0 | hpos
    · rw [← h0, zero_mul] at hsc; exact absurd hsc (lt_irrefl 0)
    · exact hpos
  have hcos_phase_neg : Real.cos (ϕc + ϕz) < 0 := by
    by_contra hge
    have hnonneg : 0 ≤ Real.sin τ * Real.cos (ϕc + ϕz) :=
      mul_nonneg hsin_pos.le (not_lt.mp hge)
    linarith
  have htan_pos : 0 < Real.tan τ := by
    rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos
  have hterm_neg : c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc₁ hcos) hcos_phase_neg
  have hδ₁_pos : 0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz := by
    rw [complexDeltaOne_def]
    have : 0 < σnSq * Real.tan τ := mul_pos hσn htan_pos
    linarith
  have h1 : 0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ :=
    mul_pos (mul_pos hδ₁_pos hσn) htan_pos
  have h2 : complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ <
      Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) := by
    rw [normSq_complexDeltaTwo_eq]
    have hσn_tan : σnSq * Real.tan τ =
        complexDeltaOne σnSq τ c₁Abs ϕc ϕz + c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz) := by
      rw [complexDeltaOne_def]; ring
    have hprod : complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ =
        (complexDeltaOne σnSq τ c₁Abs ϕc ϕz) ^ 2 +
          complexDeltaOne σnSq τ c₁Abs ϕc ϕz * (c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz)) := by
      calc
        complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ
          = complexDeltaOne σnSq τ c₁Abs ϕc ϕz * (σnSq * Real.tan τ) := by ring
        _ = complexDeltaOne σnSq τ c₁Abs ϕc ϕz *
              (complexDeltaOne σnSq τ c₁Abs ϕc ϕz + c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz)) := by
            rw [hσn_tan]
        _ = (complexDeltaOne σnSq τ c₁Abs ϕc ϕz) ^ 2 +
              complexDeltaOne σnSq τ c₁Abs ϕc ϕz * (c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz)) := by
            ring
    have hcross_neg :
        complexDeltaOne σnSq τ c₁Abs ϕc ϕz * (c₁Abs * Real.cos τ * Real.cos (ϕc + ϕz)) < 0 :=
      mul_neg_of_pos_of_neg hδ₁_pos hterm_neg
    nlinarith [sq_nonneg (c₁Abs * Real.cos τ * Real.sin (ϕc + ϕz))]
  exact ⟨h1, h2⟩

/-- Theorem 4 (`theorem:rzf_superiority`, `"if (but not only if)"`): when `τ = π / 4`, `σ₁² = 1`,
`σₙ² = 1`, `|c₁| = 1`, `φ_c = π / 2`, and `φ_z = 0`, we have `c₁ ≠ 0` and
`0 < δ₁ σₙ² tan τ < |δ₂|²` (so RZF strictly outperforms MVDR and ZF), even though
`sin τ cos(φ_c + φ_z) = 0`. -/
theorem rzf_strict_superiority_not_only_if :
    let σ₁Sq : ℝ := 1
    let σnSq : ℝ := 1
    let τ : ℝ := Real.pi / 4
    let c₁Abs : ℝ := 1
    let ϕc : ℝ := Real.pi / 2
    let ϕz : ℝ := 0
    (c₁Abs : ℂ) * Complex.exp (Complex.I * (ϕc : ℂ)) ≠ 0 ∧
      ¬ (Real.sin τ * Real.cos (ϕc + ϕz) < 0) ∧
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) <
        singleInterfMvdrMse σ₁Sq σnSq τ (c₁Abs ^ 2) ∧
      complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) <
        singleInterfZfMse σnSq τ := by
  intro σ₁Sq σnSq τ c₁Abs ϕc ϕz
  have hτ : τ ∈ Set.Ico 0 (Real.pi / 2) := by
    dsimp [τ]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos_phase : Real.cos (ϕc + ϕz) = 0 := by simp [ϕc, ϕz]
  have hsin_phase : Real.sin (ϕc + ϕz) = 1 := by simp [ϕc, ϕz]
  have htan : Real.tan τ = 1 := Real.tan_pi_div_four
  have hcos_sq : Real.cos τ ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hδ₁ : complexDeltaOne σnSq τ c₁Abs ϕc ϕz = 1 := by
    simp [complexDeltaOne_def, σnSq, c₁Abs, htan, hcos_phase]
  have hnsq : Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) = 3 / 2 := by
    rw [normSq_complexDeltaTwo_eq, hδ₁, hsin_phase]
    dsimp [c₁Abs]
    nlinarith [hcos_sq]
  have hsup := (rzf_strict_superiority_iff (σ₁Sq := σ₁Sq) (σnSq := σnSq)
    (c₁Abs := c₁Abs) (ϕc := ϕc) (ϕz := ϕz) hτ one_pos one_pos).2
    (by rw [hδ₁, htan, hnsq]; dsimp [σnSq]; constructor <;> norm_num)
  refine ⟨?_, ?_, hsup.1, hsup.2⟩
  · simp [c₁Abs, Complex.exp_ne_zero]
  · simp [hcos_phase]

/-- Remark 4.1 (`remark:theorem_complex_mse`): for `δ₁ ≠ 0`, `τ ∈ (0, π / 2)`, `σ₁² > 0`,
`σₙ² > 0`, `|c₁| > 0`, and `γ ∈ (0, 1)`, the optimal complex RZF beamformer achieves
`singleInterfMmseDrMse` if and only if `cos(φ_c + φ_z) = -1` (equivalently `δ₂ = (δ₁ : ℂ)`). -/
theorem remark_complex_mse_eq_mmseDr_iff {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ioo 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) (hc₁ : 0 < c₁Abs)
    (hδ₁ : complexDeltaOne σnSq τ c₁Abs ϕc ϕz ≠ 0)
    (hγ : complexGamma σnSq τ c₁Abs ϕc ϕz ∈ Set.Ioo 0 1) :
    complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz
        (complexOptimalLambda σ₁Sq σnSq τ c₁Abs ϕc ϕz) =
      singleInterfMmseDrMse σ₁Sq σnSq τ ↔
      Real.cos (ϕc + ϕz) = -1 := by
  have hτ' : τ ∈ Set.Ico 0 (Real.pi / 2) := ⟨hτ.1.le, hτ.2⟩
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ'
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_mem_Ioo ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩
  have htan : 0 < Real.tan τ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have hδ₂ne : complexDeltaTwo σnSq τ c₁Abs ϕc ϕz ≠ 0 := fun h0 =>
    hδ₁ (complexDeltaOne_eq_zero_of_deltaTwo_eq_zero h0)
  have hnsq_pos : 0 < Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) :=
    Complex.normSq_pos.mpr hδ₂ne
  have hthm5 := (achieved_mse_complex_eq (σ₁Sq := σ₁Sq) hτ' hσ₁ hσn).2.1 hδ₂ne hγ
  rw [hthm5, add_eq_left, mul_eq_zero]
  have hfac_ne : σnSq ^ 2 * Real.tan τ ^ 2 / (σ₁Sq * Real.cos τ ^ 2 + σnSq) ≠ 0 :=
    div_ne_zero (mul_ne_zero (pow_ne_zero 2 hσn.ne') (pow_ne_zero 2 htan.ne')) hden0.ne'
  rw [or_iff_left hfac_ne, sub_eq_zero, eq_comm, div_eq_one_iff_eq hnsq_pos.ne',
    normSq_complexDeltaTwo_eq, eq_comm, add_eq_left, sq_eq_zero_iff, mul_eq_zero, mul_eq_zero,
    or_iff_right hc₁.ne', or_iff_right hcos.ne']
  constructor
  · intro hsin0
    have hsc : Real.sin (ϕc + ϕz) ^ 2 + Real.cos (ϕc + ϕz) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (ϕc + ϕz)
    rw [hsin0, zero_pow two_ne_zero, zero_add] at hsc
    rcases sq_eq_one_iff.mp hsc with h1 | hm1
    · exfalso
      have hγ_pos : 0 < complexGamma σnSq τ c₁Abs ϕc ϕz := hγ.1
      have hγ_lt1 : complexGamma σnSq τ c₁Abs ϕc ϕz < 1 := hγ.2
      have h1' : 0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ := by
        by_contra hle
        have : complexGamma σnSq τ c₁Abs ϕc ϕz ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hnsq_pos.le
        linarith
      have h2' : complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq * Real.tan τ <
          Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) :=
        (div_lt_one hnsq_pos).mp hγ_lt1
      have hδ₁σn_pos : 0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz * σnSq :=
        pos_of_mul_pos_left h1' htan.le
      have hδ₁_pos : 0 < complexDeltaOne σnSq τ c₁Abs ϕc ϕz :=
        pos_of_mul_pos_left hδ₁σn_pos hσn.le
      rw [normSq_complexDeltaTwo_eq, hsin0, mul_zero, zero_pow two_ne_zero, add_zero] at h2'
      have hδ₁_def : complexDeltaOne σnSq τ c₁Abs ϕc ϕz =
          σnSq * Real.tan τ - c₁Abs * Real.cos τ := by
        simp [complexDeltaOne_def, h1]
      have hsub_pos : 0 < c₁Abs * Real.cos τ := mul_pos hc₁ hcos
      nlinarith
    · exact hm1
  · intro hm1
    have hsc : Real.sin (ϕc + ϕz) ^ 2 + Real.cos (ϕc + ϕz) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq (ϕc + ϕz)
    rw [hm1] at hsc
    nlinarith

/-- Remark 4.2 (`remark:theorem_complex_mse`): ratio `MSE_MMSE-DR / MSE_ZF` in the
single-interference case. -/
theorem remark_mmseDr_div_zf_eq {σ₁Sq σnSq τ : ℝ}
    (hτ : τ ∈ Set.Ioo 0 (Real.pi / 2))
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    singleInterfMmseDrMse σ₁Sq σnSq τ / singleInterfZfMse σnSq τ =
      1 - 1 / ((1 + (σ₁Sq / σnSq) * Real.cos τ ^ 2) * (1 + (Real.tan τ)⁻¹ ^ 2)) := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half ⟨hτ.1.le, hτ.2⟩
  have hsin : 0 < Real.sin τ := Real.sin_pos_of_mem_Ioo ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩
  have htan : 0 < Real.tan τ := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have hzf_ne : singleInterfZfMse σnSq τ ≠ 0 := by
    rw [singleInterfZfMse_def]
    exact mul_ne_zero hσn.ne' (by positivity)
  have hf1 : 1 + (σ₁Sq / σnSq) * Real.cos τ ^ 2 ≠ 0 := by positivity
  have hf2 : 1 + (Real.tan τ)⁻¹ ^ 2 ≠ 0 := by positivity
  rw [singleInterfMmseDrMse_def, singleInterfZfMse_def, Real.tan_eq_sin_div_cos]
  have hsc : Real.sin τ ^ 2 + Real.cos τ ^ 2 = 1 := Real.sin_sq_add_cos_sq τ
  field_simp [hcos.ne', hsin.ne', hσn.ne', hden0.ne', hf1, hf2]
  ring_nf
  have hsc2 : Real.sin τ ^ 2 = 1 - Real.cos τ ^ 2 := by linarith
  rw [hsc2]
  ring

/-- Remark 4.3 (`remark:theorem_complex_mse`): exact formula and `(σₙ² / (σₙ² + 1), 1]` bounds for
the ratio `MSE_MMSE-DR / MSE_MVDR` when `|c₁|² ≤ σ₁²` (i.e. `σ₀² = 1`). -/
theorem remark_mmseDr_div_mvdr_eq {σ₁Sq σnSq τ c₁AbsSq : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) (hc₁ : 0 ≤ c₁AbsSq) :
    singleInterfMmseDrMse σ₁Sq σnSq τ / singleInterfMvdrMse σ₁Sq σnSq τ c₁AbsSq =
      1 / (1 + c₁AbsSq * Real.cos τ ^ 2 / (σnSq * (σ₁Sq + σnSq))) := by
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  have h1 : 0 < σnSq * (σ₁Sq + σnSq) := mul_pos hσn (by linarith)
  have h2 : 0 < 1 + c₁AbsSq * Real.cos τ ^ 2 / (σnSq * (σ₁Sq + σnSq)) := by positivity
  rw [singleInterfMmseDrMse_def, singleInterfMvdrMse_def]
  field_simp [hden0.ne', h1.ne', h2.ne']

/-- Remark 4.3 (`remark:theorem_complex_mse`): interval membership
`MSE_MMSE-DR / MSE_MVDR ∈ (σₙ² / (σₙ² + 1), 1]` for `0 ≤ |c₁|² ≤ σ₁²` and `σ₁² > 0`, `σₙ² > 0`. -/
theorem remark_mmseDr_div_mvdr_mem_Ioc {σ₁Sq σnSq τ c₁AbsSq : ℝ}
    (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) (hc₁0 : 0 ≤ c₁AbsSq) (hc₁1 : c₁AbsSq ≤ σ₁Sq) :
    singleInterfMmseDrMse σ₁Sq σnSq τ / singleInterfMvdrMse σ₁Sq σnSq τ c₁AbsSq ∈
      Set.Ioc (σnSq / (σnSq + 1)) 1 := by
  rw [remark_mmseDr_div_mvdr_eq hσ₁ hσn hc₁0]
  have hcos_le : Real.cos τ ^ 2 ≤ 1 := Real.cos_sq_le_one τ
  have hnum_le : c₁AbsSq * Real.cos τ ^ 2 ≤ σ₁Sq := by
    nlinarith [sq_nonneg (Real.cos τ)]
  have hden_pos : 0 < σnSq * (σ₁Sq + σnSq) := mul_pos hσn (by linarith)
  have hratio_lt : c₁AbsSq * Real.cos τ ^ 2 / (σnSq * (σ₁Sq + σnSq)) < 1 / σnSq := by
    rw [div_lt_div_iff₀ hden_pos hσn]
    nlinarith
  have hratio_nonneg : 0 ≤ c₁AbsSq * Real.cos τ ^ 2 / (σnSq * (σ₁Sq + σnSq)) := by positivity
  refine ⟨?_, ?_⟩
  · have hstep : 1 / (1 + 1 / σnSq) <
        1 / (1 + c₁AbsSq * Real.cos τ ^ 2 / (σnSq * (σ₁Sq + σnSq))) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have heq : σnSq / (σnSq + 1) = 1 / (1 + 1 / σnSq) := by
      field_simp [hσn.ne']
    linarith
  · exact div_le_one_of_le₀ (by linarith) (by linarith)

/-- Remark 4.4 (`remark:theorem_complex_mse`): `singleInterfMvdrMse` is strictly increasing in
`|c₁|²` whenever `Real.cos τ ≠ 0`, `0 < σ₁Sq`, and `0 < σnSq`. -/
theorem remark_mvdr_strictMono_c₁NormSq {σ₁Sq σnSq τ : ℝ}
    (hcos : Real.cos τ ≠ 0) (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    StrictMono (singleInterfMvdrMse σ₁Sq σnSq τ) := by
  intro a b hab
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  rw [singleInterfMvdrMse_def, singleInterfMvdrMse_def]
  exact div_lt_div_of_pos_right (by nlinarith [sq_pos_of_ne_zero hcos]) hden0

/-- Remark 4.5 (`remark:theorem_complex_mse`): boundary identities `MSE_RZF = MSE_MVDR` when
`c₁ = 0` and `inf_{λ ≥ 0} MSE_RZF(λ) = MSE_ZF` when `τ = 0` (`sin τ = 0`). -/
theorem remark_rzf_boundary_cases {σ₁Sq σnSq τ c₁Abs ϕc ϕz : ℝ}
    (hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) (hσ₁ : 0 < σ₁Sq) (hσn : 0 < σnSq) :
    (c₁Abs = 0 →
      complexRzfMseFormula σ₁Sq σnSq τ 0 ϕc ϕz (complexOptimalLambda σ₁Sq σnSq τ 0 ϕc ϕz) =
        singleInterfMvdrMse σ₁Sq σnSq τ 0) ∧
    (Real.sin τ = 0 →
      sInf (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz '' Set.Ici (0 : ℝ)) =
        singleInterfZfMse σnSq τ) := by
  have hcos : 0 < Real.cos τ := cos_pos_of_mem_Ico_pi_half hτ
  have hden0 : 0 < σ₁Sq * Real.cos τ ^ 2 + σnSq := by
    have : 0 ≤ σ₁Sq * Real.cos τ ^ 2 := mul_nonneg hσ₁.le (sq_nonneg _)
    linarith
  refine ⟨?_, ?_⟩
  · intro _hc0
    have hδ₁0 : complexDeltaOne σnSq τ 0 ϕc ϕz = σnSq * Real.tan τ := by
      simp [complexDeltaOne_def]
    have hδ₂_nsq : Complex.normSq (complexDeltaTwo σnSq τ 0 ϕc ϕz) =
        (σnSq * Real.tan τ) ^ 2 := by
      simp [normSq_complexDeltaTwo_eq, complexDeltaOne_def]
    have hγ_not_Ioo : ¬ (complexGamma σnSq τ 0 ϕc ϕz ∈ Set.Ioo 0 1) := by
      rw [complexGamma_def, hδ₁0, hδ₂_nsq]
      have htan_nonneg : 0 ≤ Real.tan τ := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_nonneg
          (Real.sin_nonneg_of_mem_Icc ⟨hτ.1, by linarith [hτ.2, Real.pi_pos]⟩) hcos.le
      rcases eq_or_lt_of_le htan_nonneg with htan0 | htan_pos
      · rw [← htan0]
        simp
      · have hne : σnSq * Real.tan τ ≠ 0 := mul_ne_zero hσn.ne' htan_pos.ne'
        have hdiv : σnSq * Real.tan τ * σnSq * Real.tan τ / (σnSq * Real.tan τ) ^ 2 = 1 := by
          field_simp [hne]
        rw [hdiv]
        exact fun h => lt_irrefl 1 h.2
    have hlam0 : complexOptimalLambda σ₁Sq σnSq τ 0 ϕc ϕz = 0 := by
      simp [complexOptimalLambda_def, hγ_not_Ioo]
    rw [hlam0, complexRzfMseFormula_zero hcos.ne' hden0.ne']
    simp
  · intro hsin0
    have htan0 : Real.tan τ = 0 := by rw [Real.tan_eq_sin_div_cos, hsin0, zero_div]
    have hlb : ∀ lam ∈ Set.Ici (0 : ℝ),
        singleInterfZfMse σnSq τ ≤ complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz lam := by
      intro lam hlam
      have hden_pos : 0 < singleInterfDenom σ₁Sq σnSq τ lam :=
        singleInterfDenom_pos hσ₁.le hσn hlam
      rw [complexRzfMseFormula_def, singleInterfZfMse_def, htan0, mul_zero, zero_div, sub_zero]
      have hnonneg : 0 ≤ Complex.normSq (complexDeltaTwo σnSq τ c₁Abs ϕc ϕz) *
          (σ₁Sq * Real.cos τ ^ 2 + σnSq) / (singleInterfDenom σ₁Sq σnSq τ lam) ^ 2 :=
        div_nonneg (mul_nonneg (Complex.normSq_nonneg _) hden0.le) (sq_nonneg _)
      linarith
    have hne : (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz '' Set.Ici (0 : ℝ)).Nonempty :=
      ⟨complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz 0, 0, le_rfl, rfl⟩
    have hbdd : BddBelow (complexRzfMseFormula σ₁Sq σnSq τ c₁Abs ϕc ϕz '' Set.Ici (0 : ℝ)) :=
      ⟨singleInterfZfMse σnSq τ, by rintro y ⟨lam, hlam, rfl⟩; exact hlb lam hlam⟩
    refine le_antisymm ?_ (le_csInf hne (by rintro y ⟨lam, hlam, rfl⟩; exact hlb lam hlam))
    have htend := tendsto_complexRzfMseFormula_atTop (σ₁Sq := σ₁Sq) (σnSq := σnSq)
      (c₁Abs := c₁Abs) (ϕc := ϕc) (ϕz := ϕz) hcos.ne'
    exact ge_of_tendsto htend (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with lam hlam
      exact csInf_le hbdd ⟨lam, hlam, rfl⟩)

/-- Remark 5 (`remark:noiseamp_complex`): when `c₁ = 0`, the first coordinates of the 2D complex
RZF (`lam ≥ 0`), MVDR, MMSE-DR, and ZF beamformers are all positive real multiples of
`-cos τ * z*`. -/
theorem complexTwoDimRzf_coordZero_phase_uncorr {σ₁Sq σnSq τ ϕz lam : ℝ}
    (_hτ : τ ∈ Set.Ico 0 (Real.pi / 2)) (_hσ₁ : 0 < σ₁Sq) (_hσn : 0 < σnSq) (_hlam : 0 ≤ lam) :
    let z : ℂ := (Real.sin τ : ℂ) * Complex.exp (Complex.I * (ϕz : ℂ))
    let dir : ℂ := -(Real.cos τ : ℂ) * star z
    (complexTwoDimRzf σ₁Sq σnSq τ ϕz 0 0 lam).ofLp 0 =
      (((σ₁Sq + lam) / ((σ₁Sq + lam) * Real.cos τ ^ 2 + σnSq) : ℝ) : ℂ) * dir ∧
    (complexTwoDimMvdr σ₁Sq σnSq τ ϕz 0 0).ofLp 0 =
      ((σ₁Sq / (σ₁Sq * Real.cos τ ^ 2 + σnSq) : ℝ) : ℂ) * dir ∧
    (complexTwoDimMmseDr σ₁Sq σnSq τ ϕz).ofLp 0 =
      ((σ₁Sq / (σ₁Sq * Real.cos τ ^ 2 + σnSq) : ℝ) : ℂ) * dir := by
  intro z dir
  simp only [complexTwoDimRzf_def, complexTwoDimMvdr_def, complexTwoDimMmseDr_def,
    PiLp.toLp_apply, Matrix.cons_val_zero, Complex.ofReal_zero, zero_mul, add_zero, z, dir]
  push_cast
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Source Erratum 1 counterexample (`theorem:rzf_superiority`, line 1067 of
`yukawa_correctionSept11.tex`): exhibits two genuine single-interference `CorrelatedSignalModel`
instances over `ℂ` satisfying every standing hypothesis of the paper (`‖h₀‖ = ‖h₁‖ = 1`,
`σ₀² > 0`, `σ₁² > 0`, `σₙ² > 0`, `c₁ ≠ 0`, `|c₁|² ≤ σ₀² σ₁²`):
(1) for `σₙ² = 1 / 10` (`c₁ = -1`), `0 < δ₁ tan τ < |δ₂|²` fails, yet RZF at optimal `λ_ε`
strictly outperforms both MVDR and ZF;
(2) for `σₙ² = 10` (`c₁ = 1`), `0 < δ₁ tan τ < |δ₂|²` holds, yet RZF at optimal `λ_ε` equals MVDR
and fails to strictly outperform MVDR. -/
theorem rzf_superiority_missing_sigmaN_counterexample :
    let Ω := Fin 6 → Bool
    let instMS : MeasureSpace Ω := boolMeasureSpace 6
    let h₀ : EuclideanSpace ℂ (Fin 2) := canonicalTwoDir₀ ℂ
    let h₁ : EuclideanSpace ℂ (Fin 2) := canonicalTwoDir₁Complex (Real.pi / 4) 0
    (∃ m : @CorrelatedSignalModel ℂ _ Ω instMS 2 1,
      @IsProbabilityMeasure Ω instMS.toMeasurableSpace instMS.volume ∧
      m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.HasNonzeroCorr ∧
      ¬ (0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * Real.tan (Real.pi / 4) ∧
          complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * Real.tan (Real.pi / 4) <
            Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 Real.pi 0)) ∧
      beamformerMSE m.σnSq m.hI m.C_I
        (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 Real.pi 0)) <
        beamformerMSE m.σnSq m.hI m.C_I (mvdrBeamformer (signalCovMatrix m) m.h₀) ∧
      beamformerMSE m.σnSq m.hI m.C_I
        (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 Real.pi 0)) <
        beamformerMSE m.σnSq m.hI m.C_I
          (zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI))) ∧
    (∃ m : @CorrelatedSignalModel ℂ _ Ω instMS 2 1,
      @IsProbabilityMeasure Ω instMS.toMeasurableSpace instMS.volume ∧
      m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.HasNonzeroCorr ∧
      (0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 0 0 * Real.tan (Real.pi / 4) ∧
        complexDeltaOne m.σnSq (Real.pi / 4) 1 0 0 * Real.tan (Real.pi / 4) <
          Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 0 0)) ∧
      beamformerMSE m.σnSq m.hI m.C_I
        (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 0 0)) =
        beamformerMSE m.σnSq m.hI m.C_I (mvdrBeamformer (signalCovMatrix m) m.h₀)) := by
  intro Ω instMS h₀ h₁
  have hh₀ : ‖h₀‖ = 1 := norm_canonicalTwoDir₀ ℂ
  have hh₁ : ‖h₁‖ = 1 := norm_canonicalTwoDir₁Complex (Real.pi / 4) 0
  have hτ : (Real.pi / 4 : ℝ) ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have htan : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by
    nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 2 by norm_num)]
  let c₁ : ℂ := (1 : ℂ) * Complex.exp (Complex.I * (Real.pi : ℂ))
  have hc₁_val : c₁ = -1 := by
    dsimp [c₁]
    rw [one_mul, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    simp
  have hc₁_bound : ‖c₁‖ ^ 2 ≤ 2 * 1 := by rw [hc₁_val]; norm_num
  have hz_inner :
      ⟪h₀, h₁⟫_ℂ = (Real.sin (Real.pi / 4) : ℂ) * Complex.exp (Complex.I * (0 : ℂ)) :=
    inner_canonicalTwoDir₀_dir₁Complex (Real.pi / 4) 0
  constructor
  · obtain ⟨m, hprob, hm₀, hmI, _, hσn_eq, hmc, hmC⟩ :=
      exists_correlatedSignalModel_two ℂ h₀ h₁ hh₀ hh₁
        (show (0 : ℝ) < 2 by norm_num) one_pos (show (0 : ℝ) < 1 / 10 by norm_num) c₁ hc₁_bound
    have hcorr : m.HasNonzeroCorr := fun j => by
      fin_cases j; change m.c 0 ≠ 0; rw [hmc, hc₁_val]; norm_num
    have hδ₁ : complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 = 1 / 10 + Real.sqrt 2 / 2 := by
      simp [complexDeltaOne_def, hσn_eq, htan, hcos]
    have hnsq : Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 Real.pi 0) =
        (1 / 10 + Real.sqrt 2 / 2) ^ 2 := by
      rw [normSq_complexDeltaTwo_eq, hδ₁]
      simp
    have hfail : ¬ (0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * Real.tan (Real.pi / 4) ∧
        complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * Real.tan (Real.pi / 4) <
          Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 Real.pi 0)) := by
      rw [hδ₁, htan, hnsq]
      rintro ⟨_, hlt⟩
      nlinarith
    have h1 : 0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * m.σnSq *
        Real.tan (Real.pi / 4) := by
      rw [hδ₁, hσn_eq, htan]; positivity
    have h2 : complexDeltaOne m.σnSq (Real.pi / 4) 1 Real.pi 0 * m.σnSq *
        Real.tan (Real.pi / 4) <
        Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 Real.pi 0) := by
      rw [hδ₁, hnsq, hσn_eq, htan]; nlinarith
    have hγIoo : complexGamma m.σnSq (Real.pi / 4) 1 Real.pi 0 ∈ Set.Ioo 0 1 :=
      ⟨div_pos h1 (by rw [hnsq]; positivity), (div_lt_one (by rw [hnsq]; positivity)).mpr h2⟩
    have hsup := (rzf_strict_superiority_iff (σ₁Sq := 1) (σnSq := m.σnSq)
      (c₁Abs := 1) (ϕc := Real.pi) (ϕz := 0) hτ one_pos m.σnSq_pos).2 ⟨h1, h2⟩
    have hδ₂ne : complexDeltaTwo m.σnSq (Real.pi / 4) 1 Real.pi 0 ≠ 0 := by
      intro h0; rw [h0, Complex.normSq_zero] at hnsq; exact absurd hnsq.symm (by positivity)
    have hlam_nonneg : 0 ≤ complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 Real.pi 0 :=
      ((complexRzfMseFormula_isMinOn (σ₁Sq := 1) hτ one_pos m.σnSq_pos).2.2.2 hδ₂ne hγIoo).1.le
    have hmse_rzf : beamformerMSE m.σnSq m.hI m.C_I
        (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 Real.pi 0)) =
        complexRzfMseFormula 1 m.σnSq (Real.pi / 4) 1 Real.pi 0
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 Real.pi 0) :=
      beamformerMSE_rzf_complex_eq (σ₁Sq := 1) m hτ zero_le_one hmC
        (by rw [hm₀, hmI]; exact hz_inner) hmc hlam_nonneg
    have hmse_mvdr : beamformerMSE m.σnSq m.hI m.C_I
        (mvdrBeamformer (signalCovMatrix m) m.h₀) =
        singleInterfMvdrMse 1 m.σnSq (Real.pi / 4) (1 ^ 2) := by
      have h0 := beamformerMSE_rzf_complex_eq (σ₁Sq := 1) m hτ zero_le_one hmC
        (by rw [hm₀, hmI]; exact hz_inner) hmc le_rfl
      rw [rzfBeamformerOfLambda_zero] at h0
      rw [h0, complexRzfMseFormula_zero (by rw [hcos]; positivity) (by nlinarith [m.σnSq_pos])]
    have hmse_zf : beamformerMSE m.σnSq m.hI m.C_I
        (zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)) =
        singleInterfZfMse m.σnSq (Real.pi / 4) := by
      have hsub : m.hI = fun _ : Fin 1 => h₁ := funext fun j => by fin_cases j; exact hmI
      have hzf_eq : zfBeamformer (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI) =
          WithLp.toLp 2 ![-(Real.tan (Real.pi / 4) : ℂ), 1] := by
        have hH_inj : Function.Injective
            (augChannelMatrix m.h₀ (interferenceMatrix m.hI)).mulVec := by
          rw [augChannelMatrix_interferenceMatrix, hsub, hm₀]
          refine injective_channelMatrix_two hh₀ hh₁ hz_inner ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by rw [Real.sin_pi_div_four]; positivity),
            mul_zero, Complex.exp_zero, norm_one, mul_one,
            Real.sin_pi_div_four]
          nlinarith
        let wCand : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![-(Real.tan (Real.pi / 4) : ℂ), 1]
        have hw_mem : wCand ∈ {w ∈ DistortionlessSet m.h₀ |
            ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0} := by
          refine ⟨?_, ?_⟩
          · simp [DistortionlessSet_def, hm₀, h₀, canonicalTwoDir₀_def, wCand, PiLp.inner_apply]
          · rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsub, h₁,
              canonicalTwoDir₁Complex_def, wCand, htan, hcos, Real.sin_pi_div_four]
        have horth : ∀ w ∈ {w ∈ DistortionlessSet m.h₀ |
            ‖WithLp.toLp 2 ((interferenceMatrix m.hI)ᴴ *ᵥ w.ofLp)‖ ^ 2 ≤ 0},
            ⟪w - wCand, (signalCovMatrix m).toEuclideanLin wCand⟫_ℂ = 0 := by
          intro w hw
          have hw1 : w.ofLp 1 = 1 := by
            have h1 : (starRingEnd ℂ) (w.ofLp 1) = 1 := by
              have := (mem_distortionlessSet_iff m.h₀ w).mp hw.1
              simpa [hm₀, h₀, canonicalTwoDir₀_def, PiLp.inner_apply] using this
            simpa using congrArg (starRingEnd ℂ) h1
          have hw0 : w.ofLp 0 = -(Real.tan (Real.pi / 4) : ℂ) := by
            have hleak := hw.2
            rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at hleak
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
              interferenceMatrix_apply, hsub, h₁, canonicalTwoDir₁Complex_def,
              Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
              Complex.exp_zero, mul_one, ← starRingEnd_apply, Complex.conj_ofReal, hw1,
              hcos, Real.sin_pi_div_four] at hleak
            have hnorm0 :
                ‖((Real.sqrt 2 / 2 : ℝ) : ℂ) * w.ofLp 0 + ((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ = 0 := by
              nlinarith [norm_nonneg
                (((Real.sqrt 2 / 2 : ℝ) : ℂ) * w.ofLp 0 + ((Real.sqrt 2 / 2 : ℝ) : ℂ))]
            have hsum0 := norm_eq_zero.mp hnorm0
            have hsq2_ne : ((Real.sqrt 2 / 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (show Real.sqrt 2 / 2 ≠ 0 by positivity)
            have hw0' : w.ofLp 0 = -1 := by
              apply mul_left_cancel₀ hsq2_ne
              linear_combination hsum0
            rw [hw0', htan]; norm_num
          have hw_eq : w = wCand := by ext i; fin_cases i <;> simp [wCand, hw0, hw1]
          rw [hw_eq, sub_self, inner_zero_left]
        obtain ⟨_, hmin₁, _⟩ := zfBeamformer_isUniqueMinOn (signalCovMatrix_posDef m) hH_inj
        obtain ⟨_, huniq₂⟩ := posDef_quad_isUniqueMinOn (signalCovMatrix_posDef m) hw_mem horth
        exact huniq₂ _ (zfBeamformer_isUniqueMinOn (signalCovMatrix_posDef m) hH_inj).1
          (hmin₁ hw_mem)
      rw [hzf_eq]
      simp [beamformerMSE_def, singleInterfZfMse_def, hsub, hmC, h₁, canonicalTwoDir₁Complex_def,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, PiLp.inner_apply, htan, hcos, Real.sin_pi_div_four]
    refine ⟨m, hprob, hm₀, hmI, hcorr, hfail, ?_, ?_⟩
    · rw [hmse_rzf, hmse_mvdr]; exact hsup.1
    · rw [hmse_rzf, hmse_zf]; exact hsup.2
  · obtain ⟨m, hprob, hm₀, hmI, _, hσn_eq, hmc, hmC⟩ :=
      exists_correlatedSignalModel_two ℂ h₀ h₁ hh₀ hh₁
        (show (0 : ℝ) < 2 by norm_num) one_pos (show (0 : ℝ) < 10 by norm_num) 1
        (by norm_num)
    have hcorr : m.HasNonzeroCorr := fun j => by
      fin_cases j; change m.c 0 ≠ 0; rw [hmc]; norm_num
    have hδ₁ : complexDeltaOne m.σnSq (Real.pi / 4) 1 0 0 = 10 - Real.sqrt 2 / 2 := by
      simp [complexDeltaOne_def, hσn_eq, htan, hcos]
    have hnsq : Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 0 0) =
        (10 - Real.sqrt 2 / 2) ^ 2 := by
      rw [normSq_complexDeltaTwo_eq, hδ₁]
      simp
    have hhold : 0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 0 0 * Real.tan (Real.pi / 4) ∧
        complexDeltaOne m.σnSq (Real.pi / 4) 1 0 0 * Real.tan (Real.pi / 4) <
          Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 0 0) := by
      rw [hδ₁, htan, hnsq]
      constructor
      · linarith [hsqrt2_lt2]
      · nlinarith [hsqrt2_gt1, hsqrt2_lt2]
    have hγ_ge1 : 1 ≤ complexGamma m.σnSq (Real.pi / 4) 1 0 0 := by
      have hpos : 0 < Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 0 0) := by
        rw [hnsq]; exact sq_pos_of_pos (by linarith [hsqrt2_lt2])
      rw [complexGamma_def, one_le_div hpos, hnsq, hδ₁, hσn_eq, htan]
      nlinarith [hsqrt2_gt1, hsqrt2_lt2]
    have hlam0 : complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 0 0 = 0 := by
      simp [complexOptimalLambda_def,
        show ¬ (complexGamma m.σnSq (Real.pi / 4) 1 0 0 ∈ Set.Ioo 0 1) from
          fun h => not_lt_of_ge hγ_ge1 h.2]
    refine ⟨m, hprob, hm₀, hmI, hcorr, hhold, ?_⟩
    rw [hlam0, rzfBeamformerOfLambda_zero]

/-- Source Erratum 2 counterexample (`theorem:rzf_superiority`, lines 1065--1067 of
`yukawa_correctionSept11.tex`): exhibits a genuine single-interference `CorrelatedSignalModel`
instance over `ℂ` (`σ₀² = 2`, `σ₁² = 1`, `σₙ² = 1`, `τ = π / 4`, `c₁ = i`, `φ_z = 0`) satisfying
every standing hypothesis of the paper and `0 < δ₁ σₙ² tan τ < |δ₂|²` (as well as
`0 < δ₁ tan τ < |δ₂|²`), for which RZF with optimal `λ_ε` strictly exceeds the minimum
distortionless MSE achieved by `mmseDrBeamformer`. -/
theorem rzf_not_equal_mmseDr_counterexample :
    let Ω := Fin 6 → Bool
    let instMS : MeasureSpace Ω := boolMeasureSpace 6
    let h₀ : EuclideanSpace ℂ (Fin 2) := canonicalTwoDir₀ ℂ
    let h₁ : EuclideanSpace ℂ (Fin 2) := canonicalTwoDir₁Complex (Real.pi / 4) 0
    ∃ m : @CorrelatedSignalModel ℂ _ Ω instMS 2 1,
      @IsProbabilityMeasure Ω instMS.toMeasurableSpace instMS.volume ∧
      m.h₀ = h₀ ∧ m.hI 0 = h₁ ∧ m.HasNonzeroCorr ∧
      (0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 * m.σnSq *
          Real.tan (Real.pi / 4) ∧
        complexDeltaOne m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 * m.σnSq *
          Real.tan (Real.pi / 4) <
          Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0)) ∧
      beamformerMSE m.σnSq m.hI m.C_I
        (mmseDrBeamformer (distortionlessMseMatrix m.σnSq m.hI m.C_I) m.h₀) <
      beamformerMSE m.σnSq m.hI m.C_I
        (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
          (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0)) := by
  intro Ω instMS h₀ h₁
  have hh₀ : ‖h₀‖ = 1 := norm_canonicalTwoDir₀ ℂ
  have hh₁ : ‖h₁‖ = 1 := norm_canonicalTwoDir₁Complex (Real.pi / 4) 0
  have hτ : (Real.pi / 4 : ℝ) ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  let c₁ : ℂ := (1 : ℂ) * Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
  have hc₁_val : c₁ = Complex.I := by
    dsimp [c₁]
    rw [one_mul, mul_comm Complex.I _, Complex.exp_ofReal_mul_I]
    simp
  have hc₁_bound : ‖c₁‖ ^ 2 ≤ 2 * 1 := by rw [hc₁_val]; norm_num
  obtain ⟨m, hprob, hm₀, hmI, _, hσn_eq, hmc, hmC⟩ :=
    exists_correlatedSignalModel_two ℂ h₀ h₁ hh₀ hh₁
      (show (0 : ℝ) < 2 by norm_num) one_pos one_pos c₁ hc₁_bound
  have hcorr : m.HasNonzeroCorr := fun j => by
    fin_cases j; change m.c 0 ≠ 0; rw [hmc, hc₁_val]; exact Complex.I_ne_zero
  have htan : Real.tan (Real.pi / 4) = 1 := Real.tan_pi_div_four
  have hcos_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hδ₁ : complexDeltaOne m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 = 1 := by
    simp [complexDeltaOne_def, hσn_eq, htan]
  have hnsq : Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0) = 3 / 2 := by
    rw [normSq_complexDeltaTwo_eq, hδ₁]
    simp only [add_zero, Real.sin_pi_div_two, mul_one, one_mul, one_pow]
    linarith [hcos_sq]
  have hδ₂ne : complexDeltaTwo m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 ≠ 0 := by
    intro h0; rw [h0, Complex.normSq_zero] at hnsq; norm_num at hnsq
  have hcond : 0 < complexDeltaOne m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 * m.σnSq *
      Real.tan (Real.pi / 4) ∧
      complexDeltaOne m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 * m.σnSq *
        Real.tan (Real.pi / 4) <
        Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0) := by
    rw [hδ₁, hnsq, hσn_eq, htan]; constructor <;> norm_num
  have hγIoo : complexGamma m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 ∈ Set.Ioo 0 1 := by
    have hnsq_pos :
        0 < Complex.normSq (complexDeltaTwo m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0) := by
      rw [hnsq]; norm_num
    exact ⟨div_pos hcond.1 hnsq_pos, (div_lt_one hnsq_pos).mpr hcond.2⟩
  have hlam_nonneg : 0 ≤ complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0 :=
    ((complexRzfMseFormula_isMinOn (σ₁Sq := 1) hτ one_pos m.σnSq_pos).2.2.2 hδ₂ne hγIoo).1.le
  have hz_inner : ⟪m.h₀, m.hI 0⟫_ℂ =
      (Real.sin (Real.pi / 4) : ℂ) * Complex.exp (Complex.I * (0 : ℂ)) := by
    rw [hm₀, hmI]; exact inner_canonicalTwoDir₀_dir₁Complex (Real.pi / 4) 0
  have hmse_rzf : beamformerMSE m.σnSq m.hI m.C_I
      (rzfBeamformerOfLambda (signalCovMatrix m) m.h₀ (interferenceMatrix m.hI)
        (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0)) =
      complexRzfMseFormula 1 m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0
        (complexOptimalLambda 1 m.σnSq (Real.pi / 4) 1 (Real.pi / 2) 0) :=
    beamformerMSE_rzf_complex_eq (σ₁Sq := 1) m hτ zero_le_one hmC hz_inner hmc hlam_nonneg
  have hthm5 := (achieved_mse_complex_eq (σ₁Sq := 1) hτ one_pos m.σnSq_pos).2.1 hδ₂ne hγIoo
  have hsub : m.hI = fun _ : Fin 1 => h₁ := funext fun j => by fin_cases j; exact hmI
  have hmse_mmse : beamformerMSE m.σnSq m.hI m.C_I
      (mmseDrBeamformer (distortionlessMseMatrix m.σnSq m.hI m.C_I) m.h₀) =
      singleInterfMmseDrMse 1 m.σnSq (Real.pi / 4) := by
    rw [hm₀, hsub, hmC]
    change beamformerMSE m.σnSq (fun _ : Fin 1 => h₁) (Matrix.of ![![((1 : ℝ) : ℂ)]])
        (mmseDrBeamformer
          (twoDimDistortionlessMseMatrix m.σnSq h₁ (Matrix.of ![![((1 : ℝ) : ℂ)]])) h₀) =
      singleInterfMmseDrMse 1 m.σnSq (Real.pi / 4)
    rw [complexTwoDimMmseDr_eq_mmseDrBeamformer hτ one_pos m.σnSq_pos]
    have h0 := beamformerMSE_complexTwoDimRzf_eq (σ₁Sq := 1) (σnSq := m.σnSq)
      (τ := Real.pi / 4) (ϕz := 0) (c₁Abs := 0) (ϕc := 0) (lam := 0)
      (by rw [Real.cos_pi_div_four]; positivity)
      (singleInterfDenom_pos zero_le_one m.σnSq_pos le_rfl).ne'
    have hvec : complexTwoDimRzf 1 m.σnSq (Real.pi / 4) 0 0 0 0 =
        complexTwoDimMmseDr 1 m.σnSq (Real.pi / 4) 0 := by
      simp [complexTwoDimRzf_def, complexTwoDimMmseDr_def]
    rw [← hvec, h0, complexRzfMseFormula_zero (by rw [Real.cos_pi_div_four]; positivity)
      (by nlinarith [m.σnSq_pos])]
    simp [singleInterfMvdrMse_def, singleInterfMmseDrMse_def]
  refine ⟨m, hprob, hm₀, hmI, hcorr, hcond, ?_⟩
  rw [hmse_mmse, hmse_rzf, hthm5, hδ₁, hnsq, hσn_eq, htan, hcos_sq]
  norm_num


end ComplexSuperiorityAndRemarks

end Papers.arxiv_2109_05342
