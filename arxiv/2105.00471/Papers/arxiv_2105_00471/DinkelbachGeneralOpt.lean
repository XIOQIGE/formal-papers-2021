module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Wang, Vincent K. N. Lau, "Multi-Level
   Over-the-Air Aggregation of Mobile Edge Computing over D2D Wireless Networks",
   arXiv:2105.00471 (v1), https://arxiv.org/abs/2105.00471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00471.CommonCoeffOpt
public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# General Transceiver Optimization via Dinkelbach's Algorithm and SDP Relaxation

This module formalizes Section VI, Section VII-1, and Appendices B–C of Feng Wang and
Vincent K. N. Lau, "Multi-Level Over-the-Air Aggregation of Mobile Edge Computing over D2D
Wireless Networks" (`arXiv:2105.00471v1`):

1. **Optimal receive filter for general complex transmit coefficients (`optGammaVec`,
   `optGammaVec_isMinOn`, `mseObj_optGammaVec_eq_phase`)**: Section VI-A primal decomposition
   for general `\eta : \iota \to \mathbb{C}` via completing the square in `t = 1/\gamma`.
2. **Radial power monotonicity (`radialRayMSE`, `radialRayMSE_antitoneOn`,
   `radialRayMSE_strictAntiOn`)**: Lemma 4 and Appendix B, proving
   that concentrated MSE decreases monotonically in `\|\eta\|^2` along any fixed direction.
3. **Real extended quadratic fractional program `({\cal P}3)` (`realExtVec`, `quadRatioExt`,
   `powerBallExt`, `convex_powerBallExt`)**: Section VI-A transformation from `\mathbb{C}^\iota`
   to `\mathbb{R}^{\iota \oplus \iota}` over the convex per-device power ball.
4. **Dinkelbach parametric equivalence and convergence (`dinkelbachF`,
   `isMinOn_quadRatioExt_iff_isMinOn_dinkelbachF`, `dinkelbachSeq_antitone_and_tendsto`)**:
   Proposition 3 (Appendix C) and monotone descent of `\xi[t]`.
5. **Semidefinite relaxation, rank-1 recovery, and Gaussian randomization scaling
   (`dinkelbachMatrix`, `sdpRelaxFeasible`, `rankOneRecovery_isMinOn`,
   `radialScale_mem_powerBallExt`, `reconstructSolution_feasible_and_mse`)**: Section VI-B.1
   and Algorithm 1.
6. **Rayleigh quotient baseline (`rayleighNumeratorMatrix`, `rayleighDenominatorMatrix`,
   `rayleighQuotientExt_eq_quadRatioExt`)**: Section VII-1 generalized Rayleigh quotient
   reformulation at fixed norm squared.

## Main declarations

* `optGammaVec`, `optGammaVec_pos`, `mseObj_eq_quadratic_inv_vec`, `mseObj_complete_square_vec`,
  `optGammaVec_isMinOn`, `not_isMinOn_mseObj_of_re_nonpos`, `mseObj_optGammaVec_eq`,
  `unitPhaseConj`, `mseObj_optGammaVec_eq_phase`
* `radialRayMSE`, `radialRayMSE_eq_mseObj`, `radialRayMSE_antitoneOn`, `radialRayMSE_strictAntiOn`
* `realExtVec`, `complexOfRealExtVec`, `realExtVecA1`, `realExtVecA2`, `realExtVecA3`,
  `dotProduct_realExtVecA1`, `dotProduct_realExtVecA2`, `dotProduct_realExtVecA3`,
  `quadRatioExt`, `mseObj_optGammaVec_eq_quadRatio`, `powerBallExt`, `convex_powerBallExt`,
  `isCompact_powerBallExt`, `continuous_quadRatioExt`, `exists_isMinOn_quadRatioExt`
* `dinkelbachF`, `dinkelbachF_self_eq_zero`, `isMinOn_quadRatioExt_iff_isMinOn_dinkelbachF`,
  `dinkelbachRatio_le_of_dinkelbachF_le`, `quadRatioExt_nonneg`, `quadRatioExt_le_one`,
  `dinkelbachSeq_antitone_and_tendsto`, `dinkelbachSeq_tendsto_globalOpt`
* `dinkelbachMatrix`, `dinkelbachMatrix_isSymm`, `quadForm_dinkelbachMatrix_eq`,
  `sdpPowerConstraintMatrix`, `sdpRelaxFeasible`, `sdpRelaxObj`,
  `rankOneLift_mem_sdpRelaxFeasible`, `sdpRelaxObj_rankOneLift`, `rankOneRecovery_isMinOn`,
  `radialScale_mem_powerBallExt`, `gaussianRandomizationScale`,
  `gaussianRandomizationScale_isMinOn_of_quadForm_nonpos`,
  `gaussianRandomization_best_mem_powerBallExt`, `reconstructSolution_feasible_and_mse`,
  `reconstructSolution_exists_sign_aligned`
* `rayleighNumeratorMatrix`, `rayleighDenominatorMatrix`, `rayleighQuotientExt_eq_quadRatioExt`

## Source correspondence

Compiled source `main-single-column.tex` (`arXiv:2105.00471v1`):
* Sec. VI-A Eq. (35)–Eq. (36) (L549–563): `optGammaVec`,
  `optGammaVec_isMinOn`, `not_isMinOn_mseObj_of_re_nonpos`, `mseObj_optGammaVec_eq`,
  `unitPhaseConj`, `mseObj_optGammaVec_eq_phase`.
* Lemma 4 & Appendix B Eq. (50)–Eq. (51)
  (L564–572, L775–784): `radialRayMSE`, `radialRayMSE_eq_mseObj`, `radialRayMSE_antitoneOn`,
  `radialRayMSE_strictAntiOn`.
* Sec. VI-A Eq. (37)–Eq. (39) (L573–592): `realExtVec`,
  `complexOfRealExtVec`, `realExtVecA1`, `realExtVecA2`, `realExtVecA3`, `quadRatioExt`,
  `mseObj_optGammaVec_eq_quadRatio`, `powerBallExt`, `convex_powerBallExt`,
  `isCompact_powerBallExt`, `exists_isMinOn_quadRatioExt`.
* Eq. (40), Proposition 3, & Appendix C (L593–612, L787–797):
  `dinkelbachF`, `dinkelbachF_self_eq_zero`, `isMinOn_quadRatioExt_iff_isMinOn_dinkelbachF`.
* Sec. VI-B Eq. (42)–Eq. (44) (L617–634):
  `dinkelbachRatio_le_of_dinkelbachF_le`, `dinkelbachSeq_antitone_and_tendsto`,
  `dinkelbachSeq_tendsto_globalOpt`.
* Sec. VI-B.1, Algorithm 1, & Sec. VI-C Eq. (45)–Eq. (47)
  (L635–695): `dinkelbachMatrix`, `quadForm_dinkelbachMatrix_eq`, `sdpPowerConstraintMatrix`,
  `sdpRelaxFeasible`, `sdpRelaxObj`, `rankOneLift_mem_sdpRelaxFeasible`, `sdpRelaxObj_rankOneLift`,
  `rankOneRecovery_isMinOn`, `radialScale_mem_powerBallExt`,
  `gaussianRandomizationScale_isMinOn_of_quadForm_nonpos`,
  `gaussianRandomization_best_mem_powerBallExt`, `reconstructSolution_feasible_and_mse`,
  `reconstructSolution_exists_sign_aligned`.
* Sec. VII-1 (L701–707): `rayleighNumeratorMatrix`, `rayleighDenominatorMatrix`,
  `rayleighQuotientExt_eq_quadRatioExt`.

## Formalization Notes

* Eqs. `(35)`, `(36)`, and L573 / Eq. `(37)` (L551–573) omit the complex conjugate on
  `\mathbf{1}^T_{K-1} \mathbf{a}` in
  `{\rm Re}(\boldsymbol{\eta}^T \mathbf{a} \mathbf{1}^T_{K-1} \mathbf{a})` and
  `e^{j\theta} = \mathbf{1}^T_{K-1}\mathbf{a} / |\mathbf{1}^T_{K-1}\mathbf{a}|`; the conjugate
  `star (\sum_i a_i)` and `e^{-j\theta} = (\mathbf{1}^T_{K-1}\mathbf{a})^* /
  |\mathbf{1}^T_{K-1}\mathbf{a}|` are required for `\|t \boldsymbol{\eta}^T \mathbf{a} -
  \mathbf{1}^T \mathbf{a}\|^2` and `{\rm Re}(e^{-j\theta}\boldsymbol{\eta}^T\mathbf{a})`.
* Eq. (44) (L631) contains a typographical
  `\boldsymbol{\eta}_{\mathrm{ext}}^T[t]` in the numerator of `\xi[t+1]` instead of
  `\boldsymbol{\eta}_{\mathrm{ext}}^T[t+1]`.
* Appendix B Eqs. (50)–(51) (L778–782) use
  `e^{j\theta}` in Eq. (50) and omit the phase factor `e^{-j\theta}` in
  Eq. (51).
* Algorithm 1 (L649) prints `else {rank(X[t+1])=1}` instead of `else {rank(X[t+1])>1}`, and
  Sec. VII-1 (L706) writes `\beta = \min_i \bar{P}_i / \tilde{\boldsymbol{\eta}}` without
  modulus-squared and channel-gain normalization.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2105_00471

/-! ### Section VI-A: Optimal Receive Filter for General Complex Transmit Coefficients -/

section GeneralInnerOpt

variable {ι : Type*} [Fintype ι]

/-- Optimal receive filtering factor `\gamma^{\mathrm{opt}}(\boldsymbol{\eta}) =
(\|\boldsymbol{\eta}^T \mathbf{a}\|^2 + \sigma^2) / {\rm Re}((\boldsymbol{\eta}^T \mathbf{a})
(\mathbf{1}^T \mathbf{a})^*)` for a general complex transmit vector `\boldsymbol{\eta}`
(Eq. (35)). -/
noncomputable def optGammaVec (a : ι → ℂ) (σ_sq : ℝ) (η : ι → ℂ) : ℝ :=
  (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) /
    Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))

theorem optGammaVec_def (a : ι → ℂ) (σ_sq : ℝ) (η : ι → ℂ) :
    optGammaVec a σ_sq η =
      (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) /
        Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) := by
  unfold optGammaVec; rfl

private lemma sum_mul_ne_zero_of_re_pos {S A : ℂ} (hre : 0 < Complex.re (S * star A)) :
    S ≠ 0 := by
  intro hS
  simp [hS] at hre

/-- Positivity of `\gamma^{\mathrm{opt}}(\boldsymbol{\eta})` when `\sigma^2 \ge 0` and
`{\rm Re}((\boldsymbol{\eta}^T \mathbf{a})(\mathbf{1}^T \mathbf{a})^*) > 0`. -/
theorem optGammaVec_pos {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) :
    0 < optGammaVec a σ_sq η := by
  have hS : ∑ i : ι, η i * a i ≠ 0 := sum_mul_ne_zero_of_re_pos hre
  rw [optGammaVec_def]
  exact div_pos (by positivity) hre

private lemma norm_smul_sub_sq_complex (t : ℝ) (S A : ℂ) :
    ‖(t : ℂ) * S - A‖ ^ 2 =
      ‖S‖ ^ 2 * t ^ 2 - 2 * Complex.re (S * star A) * t + ‖A‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
  have h1 : Complex.normSq ((t : ℂ) * S) = ‖S‖ ^ 2 * t ^ 2 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.sq_norm]
    ring
  have h2 : Complex.re ((t : ℂ) * S * (starRingEnd ℂ) A) = t * Complex.re (S * star A) := by
    rw [mul_assoc, Complex.re_ofReal_mul]
    rfl
  rw [h1, h2, Complex.sq_norm]
  ring

/-- Quadratic expansion of `{\rm MSE}(\boldsymbol{\eta}, \gamma)` in `t = 1/\gamma` for a
general complex transmit coefficient vector `\boldsymbol{\eta}`. -/
theorem mseObj_eq_quadratic_inv_vec (a : ι → ℂ) (σ_sq : ℝ) (η : ι → ℂ) (γ : ℝ) :
    mseObj a σ_sq η γ =
      (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) * (1 / γ) ^ 2 -
        2 * Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) * (1 / γ) +
        ‖∑ i : ι, a i‖ ^ 2 := by
  rw [mseObj_def]
  have hcast : ((γ : ℂ))⁻¹ = (((1 / γ : ℝ) : ℂ)) := by simp
  rw [hcast, norm_smul_sub_sq_complex]
  ring

/-- Completing-the-square identity for `{\rm MSE}(\boldsymbol{\eta}, \gamma)` in `t = 1/\gamma`
under general complex transmit coefficients `\boldsymbol{\eta}`. -/
theorem mseObj_complete_square_vec {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) (γ : ℝ) :
    mseObj a σ_sq η γ =
      (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) * (1 / γ - 1 / optGammaVec a σ_sq η) ^ 2 +
        (‖∑ i : ι, a i‖ ^ 2 -
          (Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) ^ 2 /
            (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq)) := by
  have hS : ∑ i : ι, η i * a i ≠ 0 := sum_mul_ne_zero_of_re_pos hre
  have hden : 0 < ‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq := by positivity
  rw [mseObj_eq_quadratic_inv_vec, optGammaVec_def]
  set N := ‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq
  set R := Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))
  set A2 := ‖∑ i : ι, a i‖ ^ 2
  set t := 1 / γ
  have hinv : 1 / (N / R) = R / N := one_div_div N R
  rw [hinv]
  field_simp [hden.ne', hre.ne']
  ring

/-- Global optimality of `\gamma^{\mathrm{opt}}(\boldsymbol{\eta})` over `\gamma > 0` for any
complex transmit vector `\boldsymbol{\eta}` with
`{\rm Re}((\boldsymbol{\eta}^T \mathbf{a})(\mathbf{1}^T \mathbf{a})^*) > 0`
(Eq. (35)). -/
theorem optGammaVec_isMinOn {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) :
    IsMinOn (mseObj a σ_sq η) (Set.Ioi 0) (optGammaVec a σ_sq η) := by
  intro γ _
  simp only [Set.mem_ofPred_eq]
  rw [mseObj_complete_square_vec hσ hre γ,
    mseObj_complete_square_vec hσ hre (optGammaVec a σ_sq η)]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add,
    le_add_iff_nonneg_left]
  have hden : 0 ≤ ‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq := by positivity
  exact mul_nonneg hden (sq_nonneg _)

/-- Converse half-space guard for Eq. (35): when
`0 < \|\boldsymbol{\eta}^T \mathbf{a}\|^2 + \sigma^2` and
`{\rm Re}((\boldsymbol{\eta}^T \mathbf{a})(\mathbf{1}^T \mathbf{a})^*) \le 0`, `mseObj` has no
minimizer on `\gamma > 0` (since `\gamma \mapsto {\rm MSE}(\boldsymbol{\eta}, \gamma)` is
strictly decreasing on `(0, \infty)`). -/
theorem not_isMinOn_mseObj_of_re_nonpos {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ}
    (hpos : 0 < ‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq)
    (hre : Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) ≤ 0) :
    ¬ ∃ γ ∈ Set.Ioi (0 : ℝ), IsMinOn (mseObj a σ_sq η) (Set.Ioi 0) γ := by
  rintro ⟨γ, hγ, hmin⟩
  have hγ_pos : 0 < γ := hγ
  have h2γ_mem : 2 * γ ∈ Set.Ioi (0 : ℝ) := mul_pos two_pos hγ_pos
  have hle : mseObj a σ_sq η γ ≤ mseObj a σ_sq η (2 * γ) := hmin h2γ_mem
  rw [mseObj_eq_quadratic_inv_vec, mseObj_eq_quadratic_inv_vec] at hle
  have hinv_lt : (1 / (2 * γ)) ^ 2 < (1 / γ) ^ 2 := by
    have h1 : 1 / (2 * γ) < 1 / γ := by
      rw [one_div, one_div]
      exact inv_strictAnti₀ hγ_pos (by linarith)
    nlinarith [div_pos (one_pos : (0 : ℝ) < 1) (by positivity : (0 : ℝ) < 2 * γ)]
  have hlin_le : -2 * Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) * (1 / (2 * γ)) ≤
      -2 * Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) * (1 / γ) := by
    have hnonneg : 0 ≤ -2 * Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i)) := by linarith
    have h1 : 1 / (2 * γ) ≤ 1 / γ := by
      rw [one_div, one_div]
      exact inv_anti₀ hγ_pos (by linarith)
    exact mul_le_mul_of_nonneg_left h1 hnonneg
  have hquad_lt : (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) * (1 / (2 * γ)) ^ 2 <
      (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) * (1 / γ) ^ 2 :=
    mul_lt_mul_of_pos_left hinv_lt hpos
  linarith

/-- Concentrated MSE `{\rm MSE}(\boldsymbol{\eta}, \gamma^{\mathrm{opt}}(\boldsymbol{\eta}))`
in real-part form (Eq. (36), first equality). -/
theorem mseObj_optGammaVec_eq {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) :
    mseObj a σ_sq η (optGammaVec a σ_sq η) =
      ‖∑ i : ι, a i‖ ^ 2 -
        (Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) ^ 2 /
          (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq) := by
  rw [mseObj_complete_square_vec hσ hre (optGammaVec a σ_sq η)]
  simp

/-- Conjugate unit phase factor `e^{-j\theta} = (\mathbf{1}^T \mathbf{a})^* /
|\mathbf{1}^T \mathbf{a}|` aligning `\mathbf{1}^T \mathbf{a}` to the positive real axis. -/
noncomputable def unitPhaseConj (a : ι → ℂ) : ℂ :=
  star (∑ i : ι, a i) / (‖∑ i : ι, a i‖ : ℂ)

theorem unitPhaseConj_def (a : ι → ℂ) :
    unitPhaseConj a = star (∑ i : ι, a i) / (‖∑ i : ι, a i‖ : ℂ) := by
  unfold unitPhaseConj; rfl

private lemma re_unitPhaseConj_mul (a : ι → ℂ) (S : ℂ) :
    Complex.re (unitPhaseConj a * S) =
      Complex.re (S * star (∑ i : ι, a i)) / ‖∑ i : ι, a i‖ := by
  rw [unitPhaseConj_def, div_mul_eq_mul_div, Complex.div_ofReal_re, mul_comm]

private lemma norm_unitPhaseConj_mul {a : ι → ℂ} (ha : ∑ i : ι, a i ≠ 0) (S : ℂ) :
    ‖unitPhaseConj a * S‖ = ‖S‖ := by
  rw [unitPhaseConj_def, norm_mul, norm_div, norm_star, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ha), one_mul]

/-- Concentrated MSE `{\rm MSE}(\boldsymbol{\eta}, \gamma^{\mathrm{opt}}(\boldsymbol{\eta}))`
in imaginary-part phase-rotated form (Eq. (36), second equality). -/
theorem mseObj_optGammaVec_eq_phase {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (ha : ∑ i : ι, a i ≠ 0)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) :
    mseObj a σ_sq η (optGammaVec a σ_sq η) =
      ‖∑ i : ι, a i‖ ^ 2 *
        ((σ_sq + (Complex.im (unitPhaseConj a * ∑ i : ι, η i * a i)) ^ 2) /
          (‖∑ i : ι, η i * a i‖ ^ 2 + σ_sq)) := by
  have hS_ne : ∑ i : ι, η i * a i ≠ 0 := sum_mul_ne_zero_of_re_pos hre
  rw [mseObj_optGammaVec_eq hσ hre]
  set A := ∑ i : ι, a i
  set S := ∑ i : ι, η i * a i
  set w := unitPhaseConj a * S
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr ha
  have hden_pos : 0 < ‖S‖ ^ 2 + σ_sq := by positivity
  have hre_w : Complex.re w = Complex.re (S * star A) / ‖A‖ := re_unitPhaseConj_mul a S
  have hnorm_w : ‖w‖ ^ 2 = ‖S‖ ^ 2 := by rw [norm_unitPhaseConj_mul ha S]
  have hpyth : (Complex.re w) ^ 2 + (Complex.im w) ^ 2 = ‖S‖ ^ 2 := by
    rw [← hnorm_w, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hR_eq : Complex.re (S * star A) = ‖A‖ * Complex.re w := by
    rw [hre_w, mul_div_cancel₀ _ hA_pos.ne']
  rw [hR_eq]
  field_simp [hden_pos.ne']
  linarith

end GeneralInnerOpt

/-! ### Lemma 4 and Appendix B: Monotonicity of Concentrated MSE in `\|\boldsymbol{\eta}\|^2` -/

section RadialMonotonicity

variable {ι : Type*} [Fintype ι]

/-- Concentrated MSE along the ray `\boldsymbol{\eta} = \sqrt{\Delta} \tilde{\boldsymbol{\eta}}`
parameterized by `\Delta = \|\boldsymbol{\eta}\|^2 > 0` (Eq. (50)). -/
noncomputable def radialRayMSE (a : ι → ℂ) (σ_sq : ℝ) (η_dir : ι → ℂ) (Δ : ℝ) : ℝ :=
  ‖∑ i : ι, a i‖ ^ 2 *
    ((Δ * (Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 + σ_sq) /
      (Δ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq))

theorem radialRayMSE_def (a : ι → ℂ) (σ_sq : ℝ) (η_dir : ι → ℂ) (Δ : ℝ) :
    radialRayMSE a σ_sq η_dir Δ =
      ‖∑ i : ι, a i‖ ^ 2 *
        ((Δ * (Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 + σ_sq) /
          (Δ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq)) := by
  unfold radialRayMSE; rfl

/-- Evaluating `radialRayMSE` at `\Delta > 0` equals the concentrated MSE at
`\boldsymbol{\eta} = \sqrt{\Delta}\tilde{\boldsymbol{\eta}}` (Eq. (50)). -/
theorem radialRayMSE_eq_mseObj {a : ι → ℂ} {σ_sq : ℝ} {η_dir : ι → ℂ} (hσ : 0 ≤ σ_sq)
    (ha : ∑ i : ι, a i ≠ 0)
    (hre : 0 < Complex.re ((∑ i : ι, η_dir i * a i) * star (∑ i : ι, a i)))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    radialRayMSE a σ_sq η_dir Δ =
      mseObj a σ_sq ((Real.sqrt Δ : ℂ) • η_dir)
        (optGammaVec a σ_sq ((Real.sqrt Δ : ℂ) • η_dir)) := by
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsum : (∑ i : ι, ((Real.sqrt Δ : ℂ) • η_dir) i * a i) =
      (Real.sqrt Δ : ℂ) * ∑ i : ι, η_dir i * a i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hre_scaled :
      0 < Complex.re ((∑ i : ι, ((Real.sqrt Δ : ℂ) • η_dir) i * a i) * star (∑ i : ι, a i)) := by
    rw [hsum, mul_assoc, Complex.re_ofReal_mul]
    exact mul_pos hsqrt_pos hre
  rw [mseObj_optGammaVec_eq_phase hσ ha hre_scaled, radialRayMSE_def, hsum]
  have him :
      (Complex.im (unitPhaseConj a * ((Real.sqrt Δ : ℂ) * ∑ i : ι, η_dir i * a i))) ^ 2 =
        Δ * (Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 := by
    have hcomm : unitPhaseConj a * ((Real.sqrt Δ : ℂ) * ∑ i : ι, η_dir i * a i) =
        (Real.sqrt Δ : ℂ) * (unitPhaseConj a * ∑ i : ι, η_dir i * a i) := by ring
    rw [hcomm, Complex.im_ofReal_mul, mul_pow, Real.sq_sqrt hΔ.le]
  have hnorm :
      ‖(Real.sqrt Δ : ℂ) * ∑ i : ι, η_dir i * a i‖ ^ 2 =
        Δ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, mul_pow,
      Real.sq_sqrt hΔ.le]
  rw [him, hnorm]
  ring

private lemma im_unitPhaseConj_mul_sq_le (a : ι → ℂ) (S : ℂ) :
    (Complex.im (unitPhaseConj a * S)) ^ 2 ≤ ‖S‖ ^ 2 := by
  by_cases ha : ∑ i : ι, a i = 0
  · simp [unitPhaseConj_def, ha]
  · rw [← norm_unitPhaseConj_mul ha S, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (Complex.re (unitPhaseConj a * S))]

private lemma radialRayMSE_sub_eq (a : ι → ℂ) (σ_sq : ℝ) (η_dir : ι → ℂ) {Δ₁ Δ₂ : ℝ}
    (hd₁ : Δ₁ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq ≠ 0)
    (hd₂ : Δ₂ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq ≠ 0) :
    radialRayMSE a σ_sq η_dir Δ₂ - radialRayMSE a σ_sq η_dir Δ₁ =
      ‖∑ i : ι, a i‖ ^ 2 *
        (((Δ₂ - Δ₁) *
          ((Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 -
            ‖∑ i : ι, η_dir i * a i‖ ^ 2) * σ_sq) /
          ((Δ₂ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq) *
            (Δ₁ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq))) := by
  rw [radialRayMSE_def, radialRayMSE_def]
  set A2 := ‖∑ i : ι, a i‖ ^ 2
  set I2 := (Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2
  set M := ‖∑ i : ι, η_dir i * a i‖ ^ 2
  have h1 : A2 * ((Δ₂ * I2 + σ_sq) / (Δ₂ * M + σ_sq)) -
      A2 * ((Δ₁ * I2 + σ_sq) / (Δ₁ * M + σ_sq)) =
      A2 * (((Δ₂ * I2 + σ_sq) * (Δ₁ * M + σ_sq) - (Δ₁ * I2 + σ_sq) * (Δ₂ * M + σ_sq)) /
        ((Δ₂ * M + σ_sq) * (Δ₁ * M + σ_sq))) := by
    rw [← mul_sub, div_sub_div _ _ hd₂ hd₁]
    congr 2
    ring
  rw [h1]
  congr 2
  ring

/-- Lemma 4: along any fixed direction `\tilde{\boldsymbol{\eta}}`,
concentrated MSE is monotonically decreasing (`AntitoneOn`) in
`\Delta = \|\boldsymbol{\eta}\|^2 > 0` whenever `\sigma^2 \ge 0`. -/
theorem radialRayMSE_antitoneOn (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (η_dir : ι → ℂ) :
    AntitoneOn (radialRayMSE a σ_sq η_dir) (Set.Ioi 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hle
  simp only [Set.mem_Ioi] at hΔ₁ hΔ₂
  by_cases hσ0 : σ_sq = 0
  · subst hσ0
    rw [radialRayMSE_def, radialRayMSE_def]
    simp only [add_zero]
    by_cases hM : ‖∑ i : ι, η_dir i * a i‖ ^ 2 = 0
    · simp [hM]
    · rw [mul_div_mul_left _ _ hΔ₂.ne', mul_div_mul_left _ _ hΔ₁.ne']
  · have hσ_pos : 0 < σ_sq := lt_of_le_of_ne hσ (Ne.symm hσ0)
    have hd₁ : 0 < Δ₁ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq := by positivity
    have hd₂ : 0 < Δ₂ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq := by positivity
    rw [← sub_nonpos, radialRayMSE_sub_eq a σ_sq η_dir hd₁.ne' hd₂.ne']
    have him_le := im_unitPhaseConj_mul_sq_le a (∑ i : ι, η_dir i * a i)
    have h1 : 0 ≤ Δ₂ - Δ₁ := sub_nonneg.mpr hle
    have h2 : (Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 -
        ‖∑ i : ι, η_dir i * a i‖ ^ 2 ≤ 0 := sub_nonpos.mpr him_le
    have hnum_nonpos :
        (Δ₂ - Δ₁) *
          ((Complex.im (unitPhaseConj a * ∑ i : ι, η_dir i * a i)) ^ 2 -
            ‖∑ i : ι, η_dir i * a i‖ ^ 2) * σ_sq ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) hσ_pos.le
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (div_nonpos_of_nonpos_of_nonneg hnum_nonpos (mul_pos hd₂ hd₁).le)

/-- Strict monotonicity variant of Lemma 4: when `\sigma^2 > 0`,
`\sum_i a_i \neq 0`, and `{\rm Re}(e^{-j\theta} \tilde{\boldsymbol{\eta}}^T \mathbf{a}) \neq 0`,
concentrated MSE is strictly antitone in `\Delta = \|\boldsymbol{\eta}\|^2 > 0`. -/
theorem radialRayMSE_strictAntiOn {a : ι → ℂ} {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (ha : ∑ i : ι, a i ≠ 0) {η_dir : ι → ℂ}
    (hre : Complex.re (unitPhaseConj a * ∑ i : ι, η_dir i * a i) ≠ 0) :
    StrictAntiOn (radialRayMSE a σ_sq η_dir) (Set.Ioi 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  simp only [Set.mem_Ioi] at hΔ₁ hΔ₂
  have hd₁ : 0 < Δ₁ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq := by positivity
  have hd₂ : 0 < Δ₂ * ‖∑ i : ι, η_dir i * a i‖ ^ 2 + σ_sq := by positivity
  rw [← sub_neg, radialRayMSE_sub_eq a σ_sq η_dir hd₁.ne' hd₂.ne']
  set w := unitPhaseConj a * ∑ i : ι, η_dir i * a i
  have hpyth : (Complex.re w) ^ 2 + (Complex.im w) ^ 2 = ‖∑ i : ι, η_dir i * a i‖ ^ 2 := by
    rw [← norm_unitPhaseConj_mul ha (∑ i : ι, η_dir i * a i), Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hdiff_neg : (Complex.im w) ^ 2 - ‖∑ i : ι, η_dir i * a i‖ ^ 2 < 0 := by
    have hre_pos : 0 < (Complex.re w) ^ 2 := sq_pos_of_ne_zero hre
    linarith
  have h1 : 0 < Δ₂ - Δ₁ := sub_pos.mpr hlt
  have hnum_neg :
      (Δ₂ - Δ₁) * ((Complex.im w) ^ 2 - ‖∑ i : ι, η_dir i * a i‖ ^ 2) * σ_sq < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 hdiff_neg) hσ
  have hA_pos : 0 < ‖∑ i : ι, a i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ha)
  exact mul_neg_of_pos_of_neg hA_pos
    (div_neg_of_neg_of_pos hnum_neg (mul_pos hd₂ hd₁))

end RadialMonotonicity

/-! ### Section VI-A: Real Extended Quadratic Fractional Program `({\cal P}3)` -/

section RealExtension

variable {ι : Type*}

/-- Real extended vector `\boldsymbol{\eta}_{\mathrm{ext}} = [{\rm Re}(\boldsymbol{\eta})^T,
{\rm Im}(\boldsymbol{\eta})^T]^T \in \mathbb{R}^{\iota \oplus \iota}`. -/
def realExtVec (η : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (η i).re) (fun i ↦ (η i).im)

theorem realExtVec_def (η : ι → ℂ) :
    realExtVec η = Sum.elim (fun i ↦ (η i).re) (fun i ↦ (η i).im) := by
  unfold realExtVec; rfl

/-- Complex reconstruction `\bar{\boldsymbol{\eta}}_i = [\mathbf{x}]_{\mathrm{inl}\,i} +
j [\mathbf{x}]_{\mathrm{inr}\,i}` from `\mathbf{x} \in \mathbb{R}^{\iota \oplus \iota}`
(Eq. (47)). -/
def complexOfRealExtVec (x : ι ⊕ ι → ℝ) : ι → ℂ :=
  fun i ↦ ⟨x (Sum.inl i), x (Sum.inr i)⟩

theorem complexOfRealExtVec_def (x : ι ⊕ ι → ℝ) :
    complexOfRealExtVec x = fun i ↦ ⟨x (Sum.inl i), x (Sum.inr i)⟩ := by
  unfold complexOfRealExtVec; rfl

@[simp]
theorem realExtVec_complexOfRealExtVec (x : ι ⊕ ι → ℝ) :
    realExtVec (complexOfRealExtVec x) = x := by
  ext k
  cases k <;> rfl

@[simp]
theorem complexOfRealExtVec_realExtVec (η : ι → ℂ) :
    complexOfRealExtVec (realExtVec η) = η := by
  ext i
  rfl

/-- Real extended vector `\mathbf{a}_1 = [{\rm Re}(\mathbf{a})^T, -{\rm Im}(\mathbf{a})^T]^T`. -/
def realExtVecA1 (a : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (a i).re) (fun i ↦ -(a i).im)

theorem realExtVecA1_def (a : ι → ℂ) :
    realExtVecA1 a = Sum.elim (fun i ↦ (a i).re) (fun i ↦ -(a i).im) := by
  unfold realExtVecA1; rfl

/-- Real extended vector `\mathbf{a}_2 = [{\rm Im}(\mathbf{a})^T, {\rm Re}(\mathbf{a})^T]^T`. -/
def realExtVecA2 (a : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (a i).im) (fun i ↦ (a i).re)

theorem realExtVecA2_def (a : ι → ℂ) :
    realExtVecA2 a = Sum.elim (fun i ↦ (a i).im) (fun i ↦ (a i).re) := by
  unfold realExtVecA2; rfl

/-- Real extended vector `\mathbf{a}_3 = [{\rm Im}(e^{-j\theta}\mathbf{a})^T,
{\rm Re}(e^{-j\theta}\mathbf{a})^T]^T` with `e^{-j\theta} = (\mathbf{1}^T\mathbf{a})^* /
|\mathbf{1}^T\mathbf{a}|`. -/
noncomputable def realExtVecA3 [Fintype ι] (a : ι → ℂ) : ι ⊕ ι → ℝ :=
  Sum.elim (fun i ↦ (unitPhaseConj a * a i).im) (fun i ↦ (unitPhaseConj a * a i).re)

theorem realExtVecA3_def [Fintype ι] (a : ι → ℂ) :
    realExtVecA3 a =
      Sum.elim (fun i ↦ (unitPhaseConj a * a i).im) (fun i ↦ (unitPhaseConj a * a i).re) := by
  unfold realExtVecA3; rfl

/-- Inner-product identity `\mathbf{a}_1^T \boldsymbol{\eta}_{\mathrm{ext}} =
{\rm Re}(\boldsymbol{\eta}^T \mathbf{a})`. -/
theorem dotProduct_realExtVecA1 [Fintype ι] (a η : ι → ℂ) :
    dotProduct (realExtVecA1 a) (realExtVec η) = Complex.re (∑ i : ι, η i * a i) := by
  rw [dotProduct, Fintype.sum_sum_type, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [realExtVecA1_def, realExtVec_def, Sum.elim_inl, Sum.elim_inr, Complex.mul_re]
  ring

/-- Inner-product identity `\mathbf{a}_2^T \boldsymbol{\eta}_{\mathrm{ext}} =
{\rm Im}(\boldsymbol{\eta}^T \mathbf{a})`. -/
theorem dotProduct_realExtVecA2 [Fintype ι] (a η : ι → ℂ) :
    dotProduct (realExtVecA2 a) (realExtVec η) = Complex.im (∑ i : ι, η i * a i) := by
  rw [dotProduct, Fintype.sum_sum_type, Complex.im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [realExtVecA2_def, realExtVec_def, Sum.elim_inl, Sum.elim_inr, Complex.mul_im]
  ring

/-- Inner-product identity `\mathbf{a}_3^T \boldsymbol{\eta}_{\mathrm{ext}} =
{\rm Im}(e^{-j\theta}\boldsymbol{\eta}^T \mathbf{a})`. -/
theorem dotProduct_realExtVecA3 [Fintype ι] (a η : ι → ℂ) :
    dotProduct (realExtVecA3 a) (realExtVec η) =
      Complex.im (unitPhaseConj a * ∑ i : ι, η i * a i) := by
  rw [dotProduct, Fintype.sum_sum_type, Finset.mul_sum, Complex.im_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hassoc : unitPhaseConj a * (η i * a i) = η i * (unitPhaseConj a * a i) := by ring
  rw [hassoc]
  simp only [realExtVecA3_def, realExtVec_def, Sum.elim_inl, Sum.elim_inr, Complex.mul_im]
  ring

/-- Objective ratio of problem `({\cal P}3)` (Eq. (39)):
`((\mathbf{a}_3^T \mathbf{x})^2 + \sigma^2) /
((\mathbf{a}_1^T \mathbf{x})^2 + (\mathbf{a}_2^T \mathbf{x})^2 + \sigma^2)`. -/
noncomputable def quadRatioExt [Fintype ι] (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ) : ℝ :=
  ((dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) /
    ((dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq)

theorem quadRatioExt_def [Fintype ι] (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ) :
    quadRatioExt a σ_sq x =
      ((dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) /
        ((dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq) := by
  unfold quadRatioExt; rfl

/-- Equivalence Eq. (37) between `{\rm MSE}(\boldsymbol{\eta},
\gamma^{\mathrm{opt}}(\boldsymbol{\eta}))` and `|\mathbf{1}^T \mathbf{a}|^2 \cdot
\mathrm{quadRatioExt}(\boldsymbol{\eta}_{\mathrm{ext}})`. -/
theorem mseObj_optGammaVec_eq_quadRatio [Fintype ι] {a : ι → ℂ} {σ_sq : ℝ} {η : ι → ℂ}
    (hσ : 0 ≤ σ_sq) (ha : ∑ i : ι, a i ≠ 0)
    (hre : 0 < Complex.re ((∑ i : ι, η i * a i) * star (∑ i : ι, a i))) :
    mseObj a σ_sq η (optGammaVec a σ_sq η) =
      ‖∑ i : ι, a i‖ ^ 2 * quadRatioExt a σ_sq (realExtVec η) := by
  rw [mseObj_optGammaVec_eq_phase hσ ha hre, quadRatioExt_def,
    dotProduct_realExtVecA1, dotProduct_realExtVecA2, dotProduct_realExtVecA3]
  have hnorm :
      (Complex.re (∑ i : ι, η i * a i)) ^ 2 + (Complex.im (∑ i : ι, η i * a i)) ^ 2 =
        ‖∑ i : ι, η i * a i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm, add_comm σ_sq]

/-- Real extended per-device transmit power constraint set `\mathcal{B}` (Eq. (38)):
`x_{\mathrm{inl}\,i}^2 + x_{\mathrm{inr}\,i}^2 \le B_i` for all `i`. -/
def powerBallExt (B : ι → ℝ) : Set (ι ⊕ ι → ℝ) :=
  {x : ι ⊕ ι → ℝ | ∀ i : ι, x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 ≤ B i}

theorem powerBallExt_def (B : ι → ℝ) :
    powerBallExt B = {x : ι ⊕ ι → ℝ | ∀ i : ι, x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 ≤ B i} := by
  unfold powerBallExt; rfl

@[simp]
theorem mem_powerBallExt_iff {B : ι → ℝ} {x : ι ⊕ ι → ℝ} :
    x ∈ powerBallExt B ↔ ∀ i : ι, x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 ≤ B i := Iff.rfl

/-- `realExtVec η ∈ powerBallExt B` if and only if `‖η i‖ ^ 2 ≤ B i` for every `i`. -/
theorem mem_powerBallExt_realExtVec_iff (B : ι → ℝ) (η : ι → ℂ) :
    realExtVec η ∈ powerBallExt B ↔ ∀ i : ι, ‖η i‖ ^ 2 ≤ B i := by
  simp only [mem_powerBallExt_iff, realExtVec_def, Sum.elim_inl, Sum.elim_inr, Complex.sq_norm,
    Complex.normSq_apply]
  ring_nf

/-- Convexity of the real extended power constraint set `\mathcal{B}` (Eq. (39)). -/
theorem convex_powerBallExt (B : ι → ℝ) : Convex ℝ (powerBallExt B) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_powerBallExt_iff, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  have h1 : (a * x (Sum.inl i) + b * y (Sum.inl i)) ^ 2 +
      (a * x (Sum.inr i) + b * y (Sum.inr i)) ^ 2 ≤
      a * (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) +
        b * (y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2) := by
    have hid :
        (a + b) * (a * (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) +
          b * (y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2)) -
          ((a * x (Sum.inl i) + b * y (Sum.inl i)) ^ 2 +
            (a * x (Sum.inr i) + b * y (Sum.inr i)) ^ 2) =
          a * b * ((x (Sum.inl i) - y (Sum.inl i)) ^ 2 +
            (x (Sum.inr i) - y (Sum.inr i)) ^ 2) := by ring
    have hnonneg :
        0 ≤ a * b * ((x (Sum.inl i) - y (Sum.inl i)) ^ 2 +
          (x (Sum.inr i) - y (Sum.inr i)) ^ 2) :=
      mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [hab, one_mul] at hid
    linarith
  have h2 : a * (x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) +
      b * (y (Sum.inl i) ^ 2 + y (Sum.inr i) ^ 2) ≤ a * B i + b * B i :=
    add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
  have h3 : a * B i + b * B i = B i := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Compactness of the real extended power constraint set `\mathcal{B}` (Eq. (39)). -/
theorem isCompact_powerBallExt [Finite ι] (B : ι → ℝ) : IsCompact (powerBallExt B) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hclosed : IsClosed (powerBallExt B) := by
    have heq : powerBallExt B =
        ⋂ i : ι, (fun x : ι ⊕ ι → ℝ ↦ x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) ⁻¹' Set.Iic (B i) := by
      ext x
      simp [mem_powerBallExt_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ IsClosed.preimage ?_ isClosed_Iic
    exact ((continuous_apply (Sum.inl i)).pow 2).add ((continuous_apply (Sum.inr i)).pow 2)
  let R : ℝ := 1 + ∑ i : ι, max (B i) 0
  have hR_pos : 0 < R := by
    have hsum : 0 ≤ ∑ i : ι, max (B i) 0 := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
    linarith
  have hsub : powerBallExt B ⊆
      Set.pi Set.univ (fun _ : ι ⊕ ι ↦ Set.Icc (-Real.sqrt R) (Real.sqrt R)) := by
    intro x hx p _
    have hsq_le : x p ^ 2 ≤ R := by
      rcases p with i | i
      · have h1 : x (Sum.inl i) ^ 2 ≤ x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        have h2 : B i ≤ R := by
          have hle : max (B i) 0 ≤ ∑ j : ι, max (B j) 0 :=
            Finset.single_le_sum (fun j _ ↦ le_max_right (B j) 0) (Finset.mem_univ i)
          linarith [le_max_left (B i) 0]
        exact le_trans (le_trans h1 (hx i)) h2
      · have h1 : x (Sum.inr i) ^ 2 ≤ x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
        have h2 : B i ≤ R := by
          have hle : max (B i) 0 ≤ ∑ j : ι, max (B j) 0 :=
            Finset.single_le_sum (fun j _ ↦ le_max_right (B j) 0) (Finset.mem_univ i)
          linarith [le_max_left (B i) 0]
        exact le_trans (le_trans h1 (hx i)) h2
    have habs : |x p| ≤ Real.sqrt R := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_le
    exact abs_le.mp habs
  exact IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ ↦ isCompact_Icc) hclosed hsub

/-- Continuity of `quadRatioExt a σ_sq` when `\sigma^2 > 0`. -/
theorem continuous_quadRatioExt [Fintype ι] (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    Continuous (quadRatioExt a σ_sq) := by
  have hdot : ∀ u : ι ⊕ ι → ℝ, Continuous (fun x : ι ⊕ ι → ℝ ↦ dotProduct u x) := fun u ↦ by
    unfold dotProduct
    fun_prop
  have hnum : Continuous
      (fun x : ι ⊕ ι → ℝ ↦ (dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) :=
    ((hdot _).pow 2).add continuous_const
  have hden : Continuous
      (fun x : ι ⊕ ι → ℝ ↦ (dotProduct (realExtVecA1 a) x) ^ 2 +
        (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq) :=
    (((hdot _).pow 2).add ((hdot _).pow 2)).add continuous_const
  have hden_ne : ∀ x : ι ⊕ ι → ℝ,
      (dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq ≠ 0 :=
    fun x ↦ by positivity
  have hfun : quadRatioExt a σ_sq =
      (fun x ↦ (dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) /
        (fun x ↦ (dotProduct (realExtVecA1 a) x) ^ 2 +
          (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq) := by
    ext x
    exact quadRatioExt_def a σ_sq x
  rw [hfun]
  exact hnum.div hden hden_ne

/-- Existence of a global minimizer `\mathbf{x}^\star \in \mathcal{B}` for `({\cal P}3)`
whenever `\sigma^2 > 0` and `\mathcal{B}` is nonempty. -/
theorem exists_isMinOn_quadRatioExt [Fintype ι] (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {B : ι → ℝ} (hne : (powerBallExt B).Nonempty) :
    ∃ xstar ∈ powerBallExt B, IsMinOn (quadRatioExt a σ_sq) (powerBallExt B) xstar :=
  (isCompact_powerBallExt B).exists_isMinOn hne (continuous_quadRatioExt a hσ).continuousOn

end RealExtension

/-! ### Proposition 3, Appendix C, and Dinkelbach Sequence Convergence -/

section DinkelbachIteration

variable {ι : Type*} [Fintype ι]

/-- Dinkelbach parametric objective `F(\mathbf{x}, \xi)` (Eq. (40)). -/
noncomputable def dinkelbachF (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ) (ξ : ℝ) : ℝ :=
  ((dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) -
    ξ * ((dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq)

theorem dinkelbachF_def (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ) (ξ : ℝ) :
    dinkelbachF a σ_sq x ξ =
      ((dotProduct (realExtVecA3 a) x) ^ 2 + σ_sq) -
        ξ * ((dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq) := by
  unfold dinkelbachF; rfl

/-- Evaluating `F(\mathbf{x}, \xi)` at `\xi = \mathrm{quadRatioExt}(\mathbf{x})` yields `0`. -/
theorem dinkelbachF_self_eq_zero (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ)
    (hden : (dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq ≠ 0) :
    dinkelbachF a σ_sq x (quadRatioExt a σ_sq x) = 0 := by
  rw [dinkelbachF_def, quadRatioExt_def, div_mul_cancel₀ _ hden, sub_self]

/-- Proposition 3 (Appendix C): for `\sigma^2 > 0`, `\mathbf{x}^\star`
minimizes `quadRatioExt` over `S` if and only if `\mathbf{x}^\star` minimizes
`x \mapsto F(x, \mathrm{quadRatioExt}(\mathbf{x}^\star))` over `S`. -/
theorem isMinOn_quadRatioExt_iff_isMinOn_dinkelbachF (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {S : Set (ι ⊕ ι → ℝ)} {xstar : ι ⊕ ι → ℝ} :
    IsMinOn (quadRatioExt a σ_sq) S xstar ↔
      IsMinOn (fun x ↦ dinkelbachF a σ_sq x (quadRatioExt a σ_sq xstar)) S xstar := by
  have hden_pos : ∀ x : ι ⊕ ι → ℝ,
      0 < (dotProduct (realExtVecA1 a) x) ^ 2 + (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq := by
    intro x; positivity
  have hself : dinkelbachF a σ_sq xstar (quadRatioExt a σ_sq xstar) = 0 :=
    dinkelbachF_self_eq_zero a σ_sq xstar (hden_pos xstar).ne'
  constructor
  · intro hmin x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [hself, dinkelbachF_def, sub_nonneg, ← le_div_iff₀ (hden_pos x), ← quadRatioExt_def]
    exact hmin hx
  · intro hmin x hx
    have hle : dinkelbachF a σ_sq xstar (quadRatioExt a σ_sq xstar) ≤
        dinkelbachF a σ_sq x (quadRatioExt a σ_sq xstar) := hmin hx
    rw [hself, dinkelbachF_def, sub_nonneg, ← le_div_iff₀ (hden_pos x), ← quadRatioExt_def] at hle
    exact hle

/-- Single-step Dinkelbach descent: if `F(\mathbf{x}_{\mathrm{next}}, \xi_{\mathrm{curr}}) \le
F(\mathbf{x}_{\mathrm{curr}}, \xi_{\mathrm{curr}})`, then `\xi_{\mathrm{next}} \le
\xi_{\mathrm{curr}}` (Eq. (44)). -/
theorem dinkelbachRatio_le_of_dinkelbachF_le (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {x_curr x_next : ι ⊕ ι → ℝ}
    (hle : dinkelbachF a σ_sq x_next (quadRatioExt a σ_sq x_curr) ≤
      dinkelbachF a σ_sq x_curr (quadRatioExt a σ_sq x_curr)) :
    quadRatioExt a σ_sq x_next ≤ quadRatioExt a σ_sq x_curr := by
  have hden_curr : 0 < (dotProduct (realExtVecA1 a) x_curr) ^ 2 +
      (dotProduct (realExtVecA2 a) x_curr) ^ 2 + σ_sq := by positivity
  have hden_next : 0 < (dotProduct (realExtVecA1 a) x_next) ^ 2 +
      (dotProduct (realExtVecA2 a) x_next) ^ 2 + σ_sq := by positivity
  rw [dinkelbachF_self_eq_zero a σ_sq x_curr hden_curr.ne', dinkelbachF_def, sub_nonpos,
    ← div_le_iff₀ hden_next, ← quadRatioExt_def] at hle
  exact hle

/-- Nonnegativity of `quadRatioExt` when `\sigma^2 \ge 0`. -/
theorem quadRatioExt_nonneg (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (x : ι ⊕ ι → ℝ) :
    0 ≤ quadRatioExt a σ_sq x := by
  rw [quadRatioExt_def]
  exact div_nonneg (by positivity) (by positivity)

/-- Upper bound `quadRatioExt a σ_sq x ≤ 1` when `\sigma^2 \ge 0`, since
`(\mathbf{a}_3^T \mathbf{x})^2 \le (\mathbf{a}_1^T \mathbf{x})^2 +
(\mathbf{a}_2^T \mathbf{x})^2`. -/
theorem quadRatioExt_le_one (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (x : ι ⊕ ι → ℝ) :
    quadRatioExt a σ_sq x ≤ 1 := by
  rw [quadRatioExt_def]
  have hden : 0 ≤ (dotProduct (realExtVecA1 a) x) ^ 2 +
      (dotProduct (realExtVecA2 a) x) ^ 2 + σ_sq := by positivity
  refine div_le_one_of_le₀ ?_ hden
  set η := complexOfRealExtVec x
  have hx : realExtVec η = x := realExtVec_complexOfRealExtVec x
  rw [← hx, dotProduct_realExtVecA1, dotProduct_realExtVecA2, dotProduct_realExtVecA3]
  have h12 : (Complex.re (∑ i : ι, η i * a i)) ^ 2 + (Complex.im (∑ i : ι, η i * a i)) ^ 2 =
      ‖∑ i : ι, η i * a i‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have h3 : (Complex.im (unitPhaseConj a * ∑ i : ι, η i * a i)) ^ 2 ≤
      ‖∑ i : ι, η i * a i‖ ^ 2 := im_unitPhaseConj_mul_sq_le a (∑ i : ι, η i * a i)
  linarith

/-- Monotone descent and convergence of the Dinkelbach ratio sequence `\xi[t]`
(Eq. (44)): any sequence `\mathbf{x}[t]` satisfying
`F(\mathbf{x}[t+1], \xi[t]) \le 0` produces a non-increasing, bounded sequence `\xi[t] \to
\inf_t \xi[t]` with `\xi[t] - \xi[t+1] \to 0`. -/
theorem dinkelbachSeq_antitone_and_tendsto (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {x : ℕ → (ι ⊕ ι → ℝ)}
    (hstep : ∀ t : ℕ, dinkelbachF a σ_sq (x (t + 1)) (quadRatioExt a σ_sq (x t)) ≤ 0) :
    let ξ : ℕ → ℝ := fun t ↦ quadRatioExt a σ_sq (x t)
    Antitone ξ ∧ BddBelow (Set.range ξ) ∧
      Filter.Tendsto ξ Filter.atTop (nhds (⨅ t, ξ t)) ∧
      Filter.Tendsto (fun t ↦ ξ t - ξ (t + 1)) Filter.atTop (nhds 0) := by
  intro ξ
  have hanti : Antitone ξ := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hden : 0 < (dotProduct (realExtVecA1 a) (x t)) ^ 2 +
        (dotProduct (realExtVecA2 a) (x t)) ^ 2 + σ_sq := by positivity
    refine dinkelbachRatio_le_of_dinkelbachF_le a hσ ?_
    rw [dinkelbachF_self_eq_zero a σ_sq (x t) hden.ne']
    exact hstep t
  have hbdd : BddBelow (Set.range ξ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact quadRatioExt_nonneg a hσ.le (x t)
  have htend : Filter.Tendsto ξ Filter.atTop (nhds (⨅ t, ξ t)) :=
    tendsto_atTop_ciInf hanti hbdd
  have htend_succ : Filter.Tendsto (fun t ↦ ξ (t + 1)) Filter.atTop (nhds (⨅ t, ξ t)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).mpr htend
  have hdiff : Filter.Tendsto (fun t ↦ ξ t - ξ (t + 1)) Filter.atTop (nhds 0) := by
    simpa only [sub_self] using htend.sub htend_succ
  exact ⟨hanti, hbdd, htend, hdiff⟩

/-- Global optimality convergence of Dinkelbach's algorithm (Section VI-B,
Eq. (42)–Eq. (44), L617–633): when `\sigma^2 > 0`, every
iterate `\mathbf{x}[t]` lies in `\mathcal{B}`, and `\mathbf{x}[t+1]` minimizes
`F(\cdot, \xi[t])` over `\mathcal{B}`, there exists a global minimizer
`\mathbf{x}^\star \in \mathcal{B}` of `({\cal P}3)` and
`\xi[t] \to \mathrm{quadRatioExt}(\mathbf{x}^\star)`. -/
theorem dinkelbachSeq_tendsto_globalOpt (a : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    {B : ι → ℝ} {x : ℕ → (ι ⊕ ι → ℝ)} (hx_mem : ∀ t : ℕ, x t ∈ powerBallExt B)
    (hmin : ∀ t : ℕ,
      IsMinOn (fun y ↦ dinkelbachF a σ_sq y (quadRatioExt a σ_sq (x t)))
        (powerBallExt B) (x (t + 1))) :
    ∃ xstar ∈ powerBallExt B,
      IsMinOn (quadRatioExt a σ_sq) (powerBallExt B) xstar ∧
      Filter.Tendsto (fun t ↦ quadRatioExt a σ_sq (x t)) Filter.atTop
        (nhds (quadRatioExt a σ_sq xstar)) ∧
      (⨅ t, quadRatioExt a σ_sq (x t)) = quadRatioExt a σ_sq xstar := by
  let ξ : ℕ → ℝ := fun t ↦ quadRatioExt a σ_sq (x t)
  obtain ⟨xstar, hxstar_mem, hxstar_min⟩ :=
    exists_isMinOn_quadRatioExt a hσ ⟨x 0, hx_mem 0⟩
  have hden_pos : ∀ y : ι ⊕ ι → ℝ,
      0 < (dotProduct (realExtVecA1 a) y) ^ 2 + (dotProduct (realExtVecA2 a) y) ^ 2 + σ_sq :=
    fun y ↦ by positivity
  have hstep : ∀ t : ℕ, dinkelbachF a σ_sq (x (t + 1)) (ξ t) ≤ 0 := by
    intro t
    have hle : dinkelbachF a σ_sq (x (t + 1)) (ξ t) ≤ dinkelbachF a σ_sq (x t) (ξ t) :=
      hmin t (hx_mem t)
    rwa [dinkelbachF_self_eq_zero a σ_sq (x t) (hden_pos (x t)).ne'] at hle
  obtain ⟨hanti, hbdd, htend, hdiff⟩ := dinkelbachSeq_antitone_and_tendsto a hσ hstep
  let den : (ι ⊕ ι → ℝ) → ℝ := fun y ↦
    (dotProduct (realExtVecA1 a) y) ^ 2 + (dotProduct (realExtVecA2 a) y) ^ 2 + σ_sq
  have hden_cont : Continuous den := by
    have hdot : ∀ u : ι ⊕ ι → ℝ, Continuous (fun y : ι ⊕ ι → ℝ ↦ dotProduct u y) := fun u ↦ by
      unfold dotProduct
      fun_prop
    exact (((hdot _).pow 2).add ((hdot _).pow 2)).add continuous_const
  obtain ⟨M, hM⟩ := (isCompact_powerBallExt B).bddAbove_image hden_cont.continuousOn
  have hbound : ∀ t : ℕ, (ξ (t + 1) - ξ t) * M ≤ dinkelbachF a σ_sq xstar (ξ t) := by
    intro t
    have hF_eq : dinkelbachF a σ_sq (x (t + 1)) (ξ t) = (ξ (t + 1) - ξ t) * den (x (t + 1)) := by
      rw [dinkelbachF_def]
      have hnum : (dotProduct (realExtVecA3 a) (x (t + 1))) ^ 2 + σ_sq =
          ξ (t + 1) * den (x (t + 1)) := by
        simp only [ξ, quadRatioExt_def, den]
        exact (div_mul_cancel₀ _ (hden_pos (x (t + 1))).ne').symm
      rw [hnum]
      ring
    have hnonpos : ξ (t + 1) - ξ t ≤ 0 := sub_nonpos.mpr (hanti (Nat.le_succ t))
    have hden_le : den (x (t + 1)) ≤ M := hM ⟨x (t + 1), hx_mem (t + 1), rfl⟩
    have h1 : (ξ (t + 1) - ξ t) * M ≤ (ξ (t + 1) - ξ t) * den (x (t + 1)) :=
      mul_le_mul_of_nonpos_left hden_le hnonpos
    have h2 : dinkelbachF a σ_sq (x (t + 1)) (ξ t) ≤ dinkelbachF a σ_sq xstar (ξ t) :=
      hmin t hxstar_mem
    linarith
  have hlhs_tend : Filter.Tendsto (fun t ↦ (ξ (t + 1) - ξ t) * M) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun t ↦ -(ξ t - ξ (t + 1)) * M) Filter.atTop (nhds (-0 * M)) :=
      (hdiff.neg).mul_const M
    simpa [neg_sub, neg_zero, zero_mul] using hneg
  have hrhs_tend : Filter.Tendsto (fun t ↦ dinkelbachF a σ_sq xstar (ξ t)) Filter.atTop
      (nhds (dinkelbachF a σ_sq xstar (⨅ t, ξ t))) := by
    have hconst : Filter.Tendsto
        (fun _ : ℕ ↦ (dotProduct (realExtVecA3 a) xstar) ^ 2 + σ_sq) Filter.atTop
        (nhds ((dotProduct (realExtVecA3 a) xstar) ^ 2 + σ_sq)) := tendsto_const_nhds
    simpa [dinkelbachF_def, den] using hconst.sub (htend.mul_const (den xstar))
  have hlim_nonneg : 0 ≤ dinkelbachF a σ_sq xstar (⨅ t, ξ t) :=
    le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hbound
  have hinf_le : (⨅ t, ξ t) ≤ quadRatioExt a σ_sq xstar := by
    rw [dinkelbachF_def, sub_nonneg, ← le_div_iff₀ (hden_pos xstar), ← quadRatioExt_def]
      at hlim_nonneg
    exact hlim_nonneg
  have hle_inf : quadRatioExt a σ_sq xstar ≤ ⨅ t, ξ t :=
    le_ciInf fun t ↦ hxstar_min (hx_mem t)
  have heq : (⨅ t, ξ t) = quadRatioExt a σ_sq xstar := le_antisymm hinf_le hle_inf
  refine ⟨xstar, hxstar_mem, hxstar_min, ?_, heq⟩
  exact heq ▸ htend

end DinkelbachIteration

/-! ### Section VI-B.1 & Algorithm 1: SDP Relaxation, Rank-1 Recovery, and Randomization Scaling -/

section SDPRelaxation

variable {ι : Type*}

/-- Symmetric matrix `\mathbf{B}(\xi) = \mathbf{a}_3 \mathbf{a}_3^T - \xi (\mathbf{a}_1
\mathbf{a}_1^T + \mathbf{a}_2 \mathbf{a}_2^T)` in the Dinkelbach quadratic subproblem
(Eq. (45)). -/
noncomputable def dinkelbachMatrix [Fintype ι] (a : ι → ℂ) (ξ : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.vecMulVec (realExtVecA3 a) (realExtVecA3 a) -
    ξ • (Matrix.vecMulVec (realExtVecA1 a) (realExtVecA1 a) +
      Matrix.vecMulVec (realExtVecA2 a) (realExtVecA2 a))

theorem dinkelbachMatrix_def [Fintype ι] (a : ι → ℂ) (ξ : ℝ) :
    dinkelbachMatrix a ξ =
      Matrix.vecMulVec (realExtVecA3 a) (realExtVecA3 a) -
        ξ • (Matrix.vecMulVec (realExtVecA1 a) (realExtVecA1 a) +
          Matrix.vecMulVec (realExtVecA2 a) (realExtVecA2 a)) := by
  unfold dinkelbachMatrix; rfl

private lemma isSymm_vecMulVec_self (u : ι ⊕ ι → ℝ) :
    (Matrix.vecMulVec u u).IsSymm := by
  ext p q
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Symmetry of `\mathbf{B}(\xi)`. -/
theorem dinkelbachMatrix_isSymm [Fintype ι] (a : ι → ℂ) (ξ : ℝ) :
    (dinkelbachMatrix a ξ).IsSymm := by
  rw [dinkelbachMatrix_def]
  exact (isSymm_vecMulVec_self _).sub
    (((isSymm_vecMulVec_self _).add (isSymm_vecMulVec_self _)).smul ξ)

private lemma star_dotProduct_vecMulVec_mulVec [Fintype ι] (u x : ι ⊕ ι → ℝ) :
    star x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ x) = (dotProduct u x) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq]
  calc
    ∑ p, x p * ∑ q, u p * u q * x q
      = ∑ p, ∑ q, (u p * x p) * (u q * x q) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ by ring
    _ = (∑ p, u p * x p) * (∑ q, u q * x q) := (Finset.sum_mul_sum _ _ _ _).symm

/-- Quadratic form identity `\mathbf{x}^T \mathbf{B}(\xi) \mathbf{x} + (1 - \xi)\sigma^2 =
F(\mathbf{x}, \xi)` (Eq. (45)). -/
theorem quadForm_dinkelbachMatrix_eq [Fintype ι] (a : ι → ℂ) (σ_sq : ℝ) (x : ι ⊕ ι → ℝ)
    (ξ : ℝ) :
    star x ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ x) + (1 - ξ) * σ_sq = dinkelbachF a σ_sq x ξ := by
  rw [dinkelbachMatrix_def, dinkelbachF_def, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.add_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_add,
    star_dotProduct_vecMulVec_mulVec, star_dotProduct_vecMulVec_mulVec,
    star_dotProduct_vecMulVec_mulVec, smul_eq_mul]
  ring

/-- Per-device SDP trace-constraint matrix `E_{\mathrm{inl}\,i, \mathrm{inl}\,i} +
E_{\mathrm{inr}\,i, \mathrm{inr}\,i}` (Eq. (46)). -/
def sdpPowerConstraintMatrix [DecidableEq ι] (i : ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.single (Sum.inl i) (Sum.inl i) 1 + Matrix.single (Sum.inr i) (Sum.inr i) 1

theorem sdpPowerConstraintMatrix_def [DecidableEq ι] (i : ι) :
    sdpPowerConstraintMatrix i =
      Matrix.single (Sum.inl i) (Sum.inl i) 1 + Matrix.single (Sum.inr i) (Sum.inr i) 1 := by
  unfold sdpPowerConstraintMatrix; rfl

private lemma trace_single_one_mul [Fintype ι] [DecidableEq ι] (p : ι ⊕ ι)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (Matrix.single p p (1 : ℝ) * X).trace = X p p := by
  rw [Matrix.trace, Finset.sum_eq_single p]
  · simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · intro q _ hq
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Ne.symm hq]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Trace identity `{\rm tr}(A_i \mathbf{X}) = [\mathbf{X}]_{\mathrm{inl}\,i, \mathrm{inl}\,i} +
[\mathbf{X}]_{\mathrm{inr}\,i, \mathrm{inr}\,i}`. -/
theorem trace_sdpPowerConstraintMatrix_mul [Fintype ι] [DecidableEq ι] (i : ι)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (sdpPowerConstraintMatrix i * X).trace =
      X (Sum.inl i) (Sum.inl i) + X (Sum.inr i) (Sum.inr i) := by
  rw [sdpPowerConstraintMatrix_def, Matrix.add_mul, Matrix.trace_add,
    trace_single_one_mul, trace_single_one_mul]

/-- Feasible set of the semidefinite relaxation Eq. (46):
`\{\mathbf{X} \succeq 0 : \forall i,\, {\rm tr}(A_i \mathbf{X}) \le B_i\}`. -/
def sdpRelaxFeasible [Fintype ι] [DecidableEq ι] (B : ι → ℝ) :
    Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :=
  {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ |
    X.PosSemidef ∧ ∀ i : ι, (sdpPowerConstraintMatrix i * X).trace ≤ B i}

theorem sdpRelaxFeasible_def [Fintype ι] [DecidableEq ι] (B : ι → ℝ) :
    sdpRelaxFeasible B =
      {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ |
        X.PosSemidef ∧ ∀ i : ι, (sdpPowerConstraintMatrix i * X).trace ≤ B i} := by
  unfold sdpRelaxFeasible; rfl

@[simp]
theorem mem_sdpRelaxFeasible_iff [Fintype ι] [DecidableEq ι] {B : ι → ℝ}
    {X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} :
    X ∈ sdpRelaxFeasible B ↔
      X.PosSemidef ∧ ∀ i : ι, (sdpPowerConstraintMatrix i * X).trace ≤ B i := Iff.rfl

/-- Objective `{\rm tr}(\mathbf{B}(\xi) \mathbf{X})` of the SDP relaxation
(Eq. (46)). -/
noncomputable def sdpRelaxObj [Fintype ι] (a : ι → ℂ) (ξ : ℝ)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : ℝ :=
  (dinkelbachMatrix a ξ * X).trace

theorem sdpRelaxObj_def [Fintype ι] (a : ι → ℂ) (ξ : ℝ) (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    sdpRelaxObj a ξ X = (dinkelbachMatrix a ξ * X).trace := by
  unfold sdpRelaxObj; rfl

/-- Connection to `Optimization.sdpObj` in `PaperLib.Optimization.BurerMonteiro.FactorizedSDP`.
-/
theorem sdpRelaxObj_eq_horizon_sdpObj [Fintype ι] (a : ι → ℂ) (ξ : ℝ)
    (X : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    sdpRelaxObj a ξ X = Optimization.sdpObj (dinkelbachMatrix a ξ) X := by
  rw [sdpRelaxObj_def, Optimization.sdpObj_of_isSymm (dinkelbachMatrix_isSymm a ξ)]

private lemma posSemidef_vecMulVec_self [Finite ι] (x : ι ⊕ ι → ℝ) :
    (Matrix.vecMulVec x x).PosSemidef := by
  have := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · ext p q
    simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [star_dotProduct_vecMulVec_mulVec]
    exact sq_nonneg _

/-- Rank-1 lifting equivalence: `\mathbf{x} \in \mathcal{B}` if and only if
`\mathbf{x}\mathbf{x}^T` is feasible for the SDP relaxation Eq. (46). -/
theorem rankOneLift_mem_sdpRelaxFeasible [Fintype ι] [DecidableEq ι] (B : ι → ℝ)
    (x : ι ⊕ ι → ℝ) :
    x ∈ powerBallExt B ↔ Matrix.vecMulVec x x ∈ sdpRelaxFeasible B := by
  simp only [mem_powerBallExt_iff, mem_sdpRelaxFeasible_iff, posSemidef_vecMulVec_self, true_and,
    trace_sdpPowerConstraintMatrix_mul, Matrix.vecMulVec_apply, sq]

/-- Trace identity `{\rm tr}(\mathbf{B}(\xi) (\mathbf{x}\mathbf{x}^T)) =
\mathbf{x}^T \mathbf{B}(\xi) \mathbf{x}`. -/
theorem sdpRelaxObj_rankOneLift [Fintype ι] (a : ι → ℂ) (ξ : ℝ) (x : ι ⊕ ι → ℝ) :
    sdpRelaxObj a ξ (Matrix.vecMulVec x x) = star x ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ x) := by
  rw [sdpRelaxObj_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, star_trivial, dotProduct, Matrix.mulVec,
    Matrix.vecMulVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hsymm : dinkelbachMatrix a ξ q p = dinkelbachMatrix a ξ p q :=
    (dinkelbachMatrix_isSymm a ξ).apply p q
  rw [hsymm]
  ring

/-- Exact rank-1 recovery (`Algorithm 1`, L681): if `\mathbf{X}^\star = \mathbf{x}^\star
(\mathbf{x}^\star)^T` is a rank-1 global minimizer of the SDP relaxation Eq. (46),
then `\mathbf{x}^\star \in \mathcal{B}` globally minimizes `F(\mathbf{x}, \xi)` over
`\mathcal{B}`. -/
theorem rankOneRecovery_isMinOn [Fintype ι] [DecidableEq ι] (a : ι → ℂ) (σ_sq : ℝ) {B : ι → ℝ}
    (ξ : ℝ) {Xstar : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} {xstar : ι ⊕ ι → ℝ}
    (hX_mem : Xstar ∈ sdpRelaxFeasible B)
    (hX_min : IsMinOn (sdpRelaxObj a ξ) (sdpRelaxFeasible B) Xstar)
    (hrank1 : Xstar = Matrix.vecMulVec xstar xstar) :
    xstar ∈ powerBallExt B ∧
      IsMinOn (fun x ↦ dinkelbachF a σ_sq x ξ) (powerBallExt B) xstar := by
  have hxstar_mem : xstar ∈ powerBallExt B :=
    (rankOneLift_mem_sdpRelaxFeasible B xstar).mpr (hrank1 ▸ hX_mem)
  refine ⟨hxstar_mem, fun x hx ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  have hX_lift : Matrix.vecMulVec x x ∈ sdpRelaxFeasible B :=
    (rankOneLift_mem_sdpRelaxFeasible B x).mp hx
  have hobj_le : sdpRelaxObj a ξ Xstar ≤ sdpRelaxObj a ξ (Matrix.vecMulVec x x) := hX_min hX_lift
  rw [hrank1, sdpRelaxObj_rankOneLift, sdpRelaxObj_rankOneLift] at hobj_le
  rw [← quadForm_dinkelbachMatrix_eq, ← quadForm_dinkelbachMatrix_eq]
  linarith

/-- Radial scaling feasibility for Gaussian randomization (`Algorithm 1`, L682): any scalar
multiple `d \mathbf{x}_m` satisfying `d^2 (x_{m,\mathrm{inl}\,i}^2 + x_{m,\mathrm{inr}\,i}^2)
\le B_i` for all `i` belongs to `\mathcal{B}`. -/
theorem radialScale_mem_powerBallExt {B : ι → ℝ} {xm : ι ⊕ ι → ℝ} {d : ℝ}
    (hd : ∀ i : ι, d ^ 2 * (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) ≤ B i) :
    d • xm ∈ powerBallExt B := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  calc
    (d * xm (Sum.inl i)) ^ 2 + (d * xm (Sum.inr i)) ^ 2
      = d ^ 2 * (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) := by ring
    _ ≤ B i := hd i

/-- Canonical maximum radial scaling factor `d_m` projecting a Gaussian randomization vector
`\mathbf{x}_m` onto the boundary of `\mathcal{B}` (`Algorithm 1`, L682). -/
noncomputable def gaussianRandomizationScale [Fintype ι] (B : ι → ℝ) (xm : ι ⊕ ι → ℝ) : ℝ :=
  let S := Finset.univ.filter (fun i : ι ↦ 0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)
  if hS : S.Nonempty then
    Real.sqrt (S.inf' hS (fun i ↦ B i / (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)))
  else 0

theorem gaussianRandomizationScale_def [Fintype ι] (B : ι → ℝ) (xm : ι ⊕ ι → ℝ) :
    gaussianRandomizationScale B xm =
      let S := Finset.univ.filter (fun i : ι ↦ 0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)
      if hS : S.Nonempty then
        Real.sqrt (S.inf' hS (fun i ↦ B i / (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)))
      else 0 := by
  unfold gaussianRandomizationScale; rfl

/-- The canonical radial scaling `gaussianRandomizationScale B xm • xm` is always feasible
in `\mathcal{B}` whenever `0 \le B_i` for all `i`. -/
theorem gaussianRandomizationScale_mem_powerBallExt [Fintype ι] {B : ι → ℝ}
    (hB : ∀ i : ι, 0 ≤ B i) (xm : ι ⊕ ι → ℝ) :
    gaussianRandomizationScale B xm • xm ∈ powerBallExt B := by
  refine radialScale_mem_powerBallExt fun i ↦ ?_
  rw [gaussianRandomizationScale_def]
  dsimp only
  set S := Finset.univ.filter (fun j : ι ↦ 0 < xm (Sum.inl j) ^ 2 + xm (Sum.inr j) ^ 2)
  split_ifs with hS
  · have hinf_nonneg :
        0 ≤ S.inf' hS (fun j ↦ B j / (xm (Sum.inl j) ^ 2 + xm (Sum.inr j) ^ 2)) := by
      rw [Finset.le_inf'_iff]
      intro j hj
      have hj_pos : 0 < xm (Sum.inl j) ^ 2 + xm (Sum.inr j) ^ 2 :=
        (Finset.mem_filter.mp hj).2
      exact div_nonneg (hB j) hj_pos.le
    rw [Real.sq_sqrt hinf_nonneg]
    by_cases hi : i ∈ S
    · have hi_pos : 0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2 :=
        (Finset.mem_filter.mp hi).2
      have hle : S.inf' hS (fun j ↦ B j / (xm (Sum.inl j) ^ 2 + xm (Sum.inr j) ^ 2)) ≤
          B i / (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) :=
        Finset.inf'_le _ hi
      exact (le_div_iff₀ hi_pos).mp hle
    · have hi_not_pos : ¬ (0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) := by
        intro hpos
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
      have hi_zero : xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hi_not_pos) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      rw [hi_zero, mul_zero]
      exact hB i
  · simp [hB i]

/-- Radial 1D optimality of `gaussianRandomizationScale B xm` (`Algorithm 1`, L682): when
`0 \le B_i` for all `i` and `\mathbf{x}_m^T \mathbf{B}(\xi) \mathbf{x}_m \le 0`, the boundary
scale `d = gaussianRandomizationScale B xm` minimizes both `d \mapsto (d \mathbf{x}_m)^T
\mathbf{B}(\xi)(d \mathbf{x}_m)` and `d \mapsto F(d \mathbf{x}_m, \xi)` over all feasible
scales `{d : ℝ | d • xm ∈ powerBallExt B}`. -/
theorem gaussianRandomizationScale_isMinOn_of_quadForm_nonpos [Fintype ι] (a : ι → ℂ)
    (σ_sq : ℝ) {B : ι → ℝ} (hB : ∀ i : ι, 0 ≤ B i) (ξ : ℝ) (xm : ι ⊕ ι → ℝ)
    (hqf : star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm) ≤ 0) :
    IsMinOn (fun t : ℝ ↦ dinkelbachF a σ_sq (t • xm) ξ)
      {t : ℝ | t • xm ∈ powerBallExt B} (gaussianRandomizationScale B xm) := by
  intro t ht
  change t • xm ∈ powerBallExt B at ht
  change dinkelbachF a σ_sq (gaussianRandomizationScale B xm • xm) ξ ≤
    dinkelbachF a σ_sq (t • xm) ξ
  have hscale_sq : ∀ r : ℝ,
      dinkelbachF a σ_sq (r • xm) ξ =
        r ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) + (1 - ξ) * σ_sq := by
    intro r
    rw [← quadForm_dinkelbachMatrix_eq]
    have hquad : star (r • xm) ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ (r • xm)) =
        r ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) := by
      simp only [star_trivial, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      ring
    rw [hquad]
  rw [hscale_sq (gaussianRandomizationScale B xm), hscale_sq t]
  set S := Finset.univ.filter (fun i : ι ↦ 0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)
  by_cases hS : S.Nonempty
  · have ht_le_d : t ^ 2 ≤ (gaussianRandomizationScale B xm) ^ 2 := by
      rw [gaussianRandomizationScale_def]
      dsimp only
      split_ifs with hS'
      · have hinf_nonneg :
            0 ≤ S.inf' hS' (fun i ↦ B i / (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2)) := by
          rw [Finset.le_inf'_iff]
          intro i hi
          exact div_nonneg (hB i) (Finset.mem_filter.mp hi).2.le
        rw [Real.sq_sqrt hinf_nonneg, Finset.le_inf'_iff]
        intro i hi
        have hi_pos : 0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2 :=
          (Finset.mem_filter.mp hi).2
        have hti : t ^ 2 * (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) ≤ B i := by
          have hmem := ht i
          simp only [Pi.smul_apply, smul_eq_mul] at hmem
          linarith [show (t * xm (Sum.inl i)) ^ 2 + (t * xm (Sum.inr i)) ^ 2 =
              t ^ 2 * (xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) by ring]
        exact (le_div_iff₀ hi_pos).mpr hti
      · exact absurd hS hS'
    have hmul : (gaussianRandomizationScale B xm) ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) ≤
        t ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) := by
      have hdiff : t ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) -
          (gaussianRandomizationScale B xm) ^ 2 * (star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm)) =
          ((gaussianRandomizationScale B xm) ^ 2 - t ^ 2) *
            (-(star xm ⬝ᵥ (dinkelbachMatrix a ξ *ᵥ xm))) := by ring
      linarith [mul_nonneg (sub_nonneg.mpr ht_le_d) (neg_nonneg.mpr hqf)]
    linarith
  · have hzero : ∀ i : ι, xm (Sum.inl i) = 0 ∧ xm (Sum.inr i) = 0 := by
      intro i
      have hnot : ¬ (0 < xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2) := fun hpos ↦
        hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩⟩
      have hsq : xm (Sum.inl i) ^ 2 + xm (Sum.inr i) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hnot) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact ⟨sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (xm (Sum.inr i))])
          (sq_nonneg _)),
        sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (xm (Sum.inl i))])
          (sq_nonneg _))⟩
    have hxm0 : xm = 0 := by
      ext p
      rcases p with i | i
      · exact (hzero i).1
      · exact (hzero i).2
    simp [hxm0]

/-- Finite-round selection for Algorithm 1 (L682): given `M > 0` sample vectors
`xm : Fin M → (ι ⊕ ι → ℝ)` and feasible scales `d : Fin M → ℝ`, choosing the round `m^\star`
minimizing `F(d_m \mathbf{x}_m, \xi)` yields a feasible iterate in `\mathcal{B}` achieving the
best objective among all `M` rounds. -/
theorem gaussianRandomization_best_mem_powerBallExt [Fintype ι] {M : ℕ} (hM : 0 < M)
    (a : ι → ℂ) (σ_sq : ℝ) {B : ι → ℝ} (ξ : ℝ) (xm : Fin M → (ι ⊕ ι → ℝ)) (d : Fin M → ℝ)
    (hfeas : ∀ m : Fin M, d m • xm m ∈ powerBallExt B) :
    ∃ mstar : Fin M, d mstar • xm mstar ∈ powerBallExt B ∧
      ∀ m : Fin M, dinkelbachF a σ_sq (d mstar • xm mstar) ξ ≤
        dinkelbachF a σ_sq (d m • xm m) ξ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨mstar, _, hmstar⟩ :=
    Finset.exists_min_image Finset.univ (fun m : Fin M ↦ dinkelbachF a σ_sq (d m • xm m) ξ)
      Finset.univ_nonempty
  exact ⟨mstar, hfeas mstar, fun m ↦ hmstar m (Finset.mem_univ m)⟩

/-- Complex solution reconstruction (Eq. (47), Section VI-C, L687–695): mapping any
`\mathbf{x}^\star \in \mathcal{B}` to `\bar{\boldsymbol{\eta}} =
\mathrm{complexOfRealExtVec}(\mathbf{x}^\star)` satisfies all individual power constraints
`\|\bar{\eta}_i\|^2 \le B_i` and achieves concentrated MSE
`|\mathbf{1}^T \mathbf{a}|^2 \cdot \mathrm{quadRatioExt}(\mathbf{x}^\star)`. -/
theorem reconstructSolution_feasible_and_mse [Fintype ι] {a : ι → ℂ} {σ_sq : ℝ} {B : ι → ℝ}
    {xstar : ι ⊕ ι → ℝ} (hσ : 0 ≤ σ_sq) (ha : ∑ i : ι, a i ≠ 0)
    (hxstar : xstar ∈ powerBallExt B)
    (hre : 0 < Complex.re
      ((∑ i : ι, complexOfRealExtVec xstar i * a i) * star (∑ i : ι, a i))) :
    let ηbar := complexOfRealExtVec xstar
    (∀ i : ι, ‖ηbar i‖ ^ 2 ≤ B i) ∧
      mseObj a σ_sq ηbar (optGammaVec a σ_sq ηbar) =
        ‖∑ i : ι, a i‖ ^ 2 * quadRatioExt a σ_sq xstar := by
  intro ηbar
  refine ⟨?_, ?_⟩
  · rw [← mem_powerBallExt_realExtVec_iff B ηbar]
    simpa [ηbar] using hxstar
  · have hmse := mseObj_optGammaVec_eq_quadRatio (η := ηbar) hσ ha hre
    simpa [ηbar] using hmse

/-- Sign-aligned complex solution reconstruction: for any `\mathbf{x}^\star \in \mathcal{B}`
with nonzero `{\rm Re}((\bar{\boldsymbol{\eta}}^T \mathbf{a})(\mathbf{1}^T \mathbf{a})^*)`,
either `\mathbf{x}^\star` or `-\mathbf{x}^\star` belongs to `\mathcal{B}`, satisfies the
half-space positivity guard for `\gamma^{\mathrm{opt}} > 0`, preserves `quadRatioExt`, and
achieves concentrated MSE `|\mathbf{1}^T \mathbf{a}|^2 \cdot \mathrm{quadRatioExt}`. -/
theorem reconstructSolution_exists_sign_aligned [Fintype ι] {a : ι → ℂ} {σ_sq : ℝ}
    {B : ι → ℝ} {xstar : ι ⊕ ι → ℝ} (hσ : 0 ≤ σ_sq) (ha : ∑ i : ι, a i ≠ 0)
    (hxstar : xstar ∈ powerBallExt B)
    (hne : Complex.re
      ((∑ i : ι, complexOfRealExtVec xstar i * a i) * star (∑ i : ι, a i)) ≠ 0) :
    ∃ x' ∈ ({xstar, -xstar} : Set (ι ⊕ ι → ℝ)),
      x' ∈ powerBallExt B ∧
      0 < Complex.re ((∑ i : ι, complexOfRealExtVec x' i * a i) * star (∑ i : ι, a i)) ∧
      quadRatioExt a σ_sq x' = quadRatioExt a σ_sq xstar ∧
      (∀ i : ι, ‖complexOfRealExtVec x' i‖ ^ 2 ≤ B i) ∧
      mseObj a σ_sq (complexOfRealExtVec x') (optGammaVec a σ_sq (complexOfRealExtVec x')) =
        ‖∑ i : ι, a i‖ ^ 2 * quadRatioExt a σ_sq xstar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hxneg_mem : -xstar ∈ powerBallExt B := by
      intro i
      simpa using hxstar i
    have hneg_re : 0 < Complex.re
        ((∑ i : ι, complexOfRealExtVec (-xstar) i * a i) * star (∑ i : ι, a i)) := by
      have hvec : ∀ i : ι, complexOfRealExtVec (-xstar) i = -complexOfRealExtVec xstar i := by
        intro i
        apply Complex.ext <;> simp [complexOfRealExtVec_def]
      simp_rw [hvec, neg_mul, Finset.sum_neg_distrib, neg_mul, Complex.neg_re]
      linarith
    have hratio : quadRatioExt a σ_sq (-xstar) = quadRatioExt a σ_sq xstar := by
      simp only [quadRatioExt_def, dotProduct_neg, neg_sq]
    obtain ⟨hfeas, hmse⟩ := reconstructSolution_feasible_and_mse hσ ha hxneg_mem hneg_re
    exact ⟨-xstar, by simp, hxneg_mem, hneg_re, hratio, hfeas, by rw [hmse, hratio]⟩
  · obtain ⟨hfeas, hmse⟩ := reconstructSolution_feasible_and_mse hσ ha hxstar hgt
    exact ⟨xstar, by simp, hxstar, hgt, rfl, hfeas, hmse⟩

end SDPRelaxation

/-! ### Section VII-1: Generalized Rayleigh Quotient Baseline -/

section RayleighBaseline

variable {ι : Type*}

/-- Numerator matrix `\mathbf{a}_3 \mathbf{a}_3^T + (\sigma^2 / \|\mathbf{x}\|_2^2)
\mathbf{I}` of the Section VII-1 Rayleigh quotient baseline (L704). -/
noncomputable def rayleighNumeratorMatrix [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (σ_sq normSq : ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.vecMulVec (realExtVecA3 a) (realExtVecA3 a) +
    (σ_sq / normSq) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)

theorem rayleighNumeratorMatrix_def [Fintype ι] [DecidableEq ι] (a : ι → ℂ)
    (σ_sq normSq : ℝ) :
    rayleighNumeratorMatrix a σ_sq normSq =
      Matrix.vecMulVec (realExtVecA3 a) (realExtVecA3 a) +
        (σ_sq / normSq) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  unfold rayleighNumeratorMatrix; rfl

/-- Denominator matrix `\mathbf{a}_1 \mathbf{a}_1^T + \mathbf{a}_2 \mathbf{a}_2^T +
(\sigma^2 / \|\mathbf{x}\|_2^2) \mathbf{I}` of the Section VII-1 Rayleigh quotient baseline
(L704). -/
noncomputable def rayleighDenominatorMatrix [DecidableEq ι] (a : ι → ℂ) (σ_sq normSq : ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.vecMulVec (realExtVecA1 a) (realExtVecA1 a) +
    Matrix.vecMulVec (realExtVecA2 a) (realExtVecA2 a) +
    (σ_sq / normSq) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)

theorem rayleighDenominatorMatrix_def [DecidableEq ι] (a : ι → ℂ) (σ_sq normSq : ℝ) :
    rayleighDenominatorMatrix a σ_sq normSq =
      Matrix.vecMulVec (realExtVecA1 a) (realExtVecA1 a) +
        Matrix.vecMulVec (realExtVecA2 a) (realExtVecA2 a) +
        (σ_sq / normSq) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
  unfold rayleighDenominatorMatrix; rfl

/-- Equivalence between the Section VII-1 generalized Rayleigh quotient (L704) and
`quadRatioExt` for any real extended vector `\mathbf{x}` with Euclidean squared norm
`\mathbf{x}^T \mathbf{x} = \mathrm{normSq} \neq 0`. -/
theorem rayleighQuotientExt_eq_quadRatioExt [Fintype ι] [DecidableEq ι] (a : ι → ℂ) (σ_sq : ℝ)
    {normSq : ℝ} (hnorm : normSq ≠ 0) {x : ι ⊕ ι → ℝ} (hx : dotProduct x x = normSq) :
    (star x ⬝ᵥ (rayleighNumeratorMatrix a σ_sq normSq *ᵥ x)) /
        (star x ⬝ᵥ (rayleighDenominatorMatrix a σ_sq normSq *ᵥ x)) =
      quadRatioExt a σ_sq x := by
  rw [rayleighNumeratorMatrix_def, rayleighDenominatorMatrix_def, quadRatioExt_def,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_add, dotProduct_add, dotProduct_smul,
    star_dotProduct_vecMulVec_mulVec, star_dotProduct_vecMulVec_mulVec,
    star_dotProduct_vecMulVec_mulVec, star_trivial, hx, smul_eq_mul,
    div_mul_cancel₀ _ hnorm]

end RayleighBaseline

end Papers.arxiv_2105_00471
