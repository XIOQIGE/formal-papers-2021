module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Papers.arxiv_2105_03636.GaussianPerturbation.Correlation
public import Papers.arxiv_2105_03636.SystemModel

/-!
# Array Correlation Bridge, Expected SNR Factorization, and MRT Reduction

This module formalizes under standard Lean axioms the differential array-response correlation
bridge, expected received signal-to-noise ratio (SNR) factorization over Gaussian UAV orientation
perturbations, maximum ratio transmission (MRT) precoder optimality, and canonical carrier bridges
to `PaperLib.Probability.RayleighFading.Beamforming` for `arXiv:2105.03636v1`.

## Main declarations

- `Papers.arxiv_2105_03636.phiT_sub_phiR_eq_tildePhi`,
  `Papers.arxiv_2105_03636.star_aT_mul_aR_eq_tildeA`,
  `Papers.arxiv_2105_03636.dotProduct_star_aT_diagonal_mulVec_aR`: exact algebraic bridge
  identifying the elementwise conjugate product $a_{T, i}^* a_{R, i}$ of the RIS array responses
  with the differential response $\tilde{a}_i = e^{j \tilde{\phi}_i}$.
- `Papers.arxiv_2105_03636.bsBeamformingGain`, `Papers.arxiv_2105_03636.expectedSNR`,
  `Papers.arxiv_2105_03636.integrable_snr`,
  `Papers.arxiv_2105_03636.expectedSNR_diagonal_eq_quadratic`,
  `Papers.arxiv_2105_03636.expectedSNR_diagonal_eq_const_mul_reducedObj`: base-station array gain,
  expected received SNR under Gaussian orientation perturbations, integrability, closed-form
  quadratic-form factorization via $\widetilde{\boldsymbol{A}}$, and positive path-loss/noise
  scaling.
- `Papers.arxiv_2105_03636.IsFeasiblePrecoder`, `Papers.arxiv_2105_03636.mrtPrecoder`,
  `Papers.arxiv_2105_03636.sum_norm_mrtPrecoder_sq`,
  `Papers.arxiv_2105_03636.norm_bsBeamformingGain_mrtPrecoder_sq`,
  `Papers.arxiv_2105_03636.norm_bsBeamformingGain_sq_le`,
  `Papers.arxiv_2105_03636.expectedSNR_le_mrtPrecoder`,
  `Papers.arxiv_2105_03636.worstCaseExpectedSNR_le_mrtPrecoder`: transmit power constraint,
  maximum ratio transmission (MRT) precoder, and Cauchy–Schwarz optimality uniformly across all
  target points and RIS configurations.
- `Papers.arxiv_2105_03636.sum_norm_sq_eq_card_of_norm_eq_one`,
  `Papers.arxiv_2105_03636.mrtPrecoder_eq_smul_mrtBeamformer`,
  `Papers.arxiv_2105_03636.norm_bsBeamformingGain_sq_eq_mul_mrtProjectedGain`: canonical bridges
  connecting unit-norm departure vectors, `mrtPrecoder`, and `bsBeamformingGain` to
  `ProbabilityTheory.mrtBeamformer` and `ProbabilityTheory.mrtProjectedGain`.

## Source correspondence

- Section IV.A (``, lines 380–398, `\eqref{eq:snr_2}` and Problem `P_1`
  ``): expected SNR objective and BS transmit power budget (`expectedSNR`,
  `IsFeasiblePrecoder`, `worstCaseExpectedSNR`).
- Section IV.B (``, lines 402–455, `\eqref{eq:espectation_final}`,
  `\eqref{eq:MRT}`, and Problem `P_FD` ``): BS array gain
  $\overline{a}_{BS}(\boldsymbol{v})$, expectation factorization through
  $\widetilde{\boldsymbol{A}}$, MRT optimality, and canonical beamforming bridges
  (`bsBeamformingGain`, `expectedSNR_diagonal_eq_quadratic`, `mrtPrecoder`,
  `worstCaseExpectedSNR_le_mrtPrecoder`, `mrtPrecoder_eq_smul_mrtBeamformer`,
  `norm_bsBeamformingGain_sq_eq_mul_mrtProjectedGain`).

## Formalization Notes

None in Section IV.
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Real NNReal ComplexConjugate ComplexOrder

/-! ### 1. Array response correlation bridge and expected SNR factorization -/

section ExpectedSNR

/-- The difference $\phi_i^T - \phi_i^R$ between the reflected and incoming spatial-frequency phase
shifts coincides identically with the differential phase `tildePhi`. -/
theorem phiT_sub_phiR_eq_tildePhi (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ) (cBar : Fin 2 → ℝ) :
    phiT lam θT φT r cBar - phiR lam θR φR r cBar = tildePhi lam θR φR θT φT r cBar := by
  rw [phiT_eq_add, phiR_eq_add, vT_apply_zero, vT_apply_one, vR_apply_zero, vR_apply_one,
    tildePhi_eq_phase_diff]

/-- Elementwise bridge identity $a_{T, i}^* a_{R, i} = \tilde{a}_i$ linking the RIS reflecting and
receiving array response vectors to the unit-modulus differential array response `tildeA`. -/
theorem star_aT_mul_aR_eq_tildeA {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    star (aT lam θT φT r cBar i) * aR lam θR φR r cBar i =
      tildeA lam θR φR θT φT r cBar i := by
  rw [star_aT_mul_aR_apply, phiT_sub_phiR_eq_tildePhi, tildeA_apply]

/-- For a diagonal RIS configuration $\boldsymbol{\Theta} = \mathrm{diag}(\boldsymbol{\theta})$,
the RIS array gain $\boldsymbol{a}_T^{\mathrm{H}} \mathrm{diag}(\boldsymbol{\theta})
\boldsymbol{a}_R$ equals $\boldsymbol{\theta}^{\mathrm{T}} \tilde{\boldsymbol{a}}$. -/
theorem dotProduct_star_aT_diagonal_mulVec_aR {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (θ : Fin N → ℂ) :
    dotProduct (star (aT lam θT φT r cBar)) (Matrix.diagonal θ *ᵥ aR lam θR φR r cBar) =
      dotProduct θ (tildeA lam θR φR θT φT r cBar) := by
  rw [dotProduct_star_diagonal_mulVec_eq_dotProduct]
  congr 1; ext i
  exact star_aT_mul_aR_eq_tildeA lam θR φR θT φT r cBar i

/-- Base-station scalar beamforming gain
$\overline{a}_{BS}(\boldsymbol{v}) = \boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}$ along the
BS-to-RIS departure array response $\boldsymbol{a}_{BS}$. -/
def bsBeamformingGain {M : ℕ} (aBS v : Fin M → ℂ) : ℂ :=
  dotProduct (star aBS) v

/-- Unfolding identity for `bsBeamformingGain`. -/
theorem bsBeamformingGain_def {M : ℕ} (aBS v : Fin M → ℂ) :
    bsBeamformingGain aBS v = dotProduct (star aBS) v := by rfl

@[simp]
theorem bsBeamformingGain_zero_right {M : ℕ} (aBS : Fin M → ℂ) :
    bsBeamformingGain aBS 0 = 0 := by simp [bsBeamformingGain]

theorem bsBeamformingGain_smul_right {M : ℕ} (aBS : Fin M → ℂ) (c : ℂ) (v : Fin M → ℂ) :
    bsBeamformingGain aBS (c • v) = c * bsBeamformingGain aBS v := by
  simp [bsBeamformingGain, dotProduct_smul]

theorem bsBeamformingGain_self {M : ℕ} (aBS : Fin M → ℂ) :
    bsBeamformingGain aBS aBS = ∑ m : Fin M, ((‖aBS m‖ ^ 2 : ℝ) : ℂ) := by
  rw [bsBeamformingGain_def, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]

/-- Expected received SNR $\mathbb{E}_{\boldsymbol{r}}[\mathrm{SNR}(\boldsymbol{q}, \boldsymbol{w},
\boldsymbol{r}, \boldsymbol{\Theta}, \boldsymbol{v})]$ averaged over the three-axis Gaussian UAV
orientation perturbation measure `perturbationMeasure σSq`. -/
def expectedSNR {N M : ℕ} (β₀ lam θR φR θT φT σnSq : ℝ)
    (q w : EuclideanSpace ℝ (Fin 3)) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : ℝ :=
  ∫ r, snr (channelRISTarget β₀ q w (aT lam θT φT r cBar)) Θ
      (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq
    ∂(perturbationMeasure σSq)

/-- Unfolding identity for `expectedSNR`. -/
theorem expectedSNR_def {N M : ℕ} (β₀ lam θR φR θT φT σnSq : ℝ)
    (q w : EuclideanSpace ℝ (Fin 3)) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v =
      ∫ r, snr (channelRISTarget β₀ q w (aT lam θT φT r cBar)) Θ
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq
        ∂(perturbationMeasure σSq) := by rfl

private lemma continuous_aR_entry {N : ℕ} (lam θR φR : ℝ) (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    Continuous (fun r : Fin 3 → ℝ ↦ aR lam θR φR r cBar i) := by
  simp_rw [aR_apply, phiR_eq_add, vR_apply_zero, vR_apply_one]; fun_prop

private lemma continuous_aT_entry {N : ℕ} (lam θT φT : ℝ) (cBar : Fin N → Fin 2 → ℝ) (i : Fin N) :
    Continuous (fun r : Fin 3 → ℝ ↦ aT lam θT φT r cBar i) := by
  simp_rw [aT_apply, phiT_eq_add, vT_apply_zero, vT_apply_one]; fun_prop

private lemma norm_dotProduct_aT_mulVec_aR_le {N : ℕ} (lam θR φR θT φT : ℝ) (r : Fin 3 → ℝ)
    (cBar : Fin N → Fin 2 → ℝ) (Θ : Matrix (Fin N) (Fin N) ℂ) :
    ‖dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar)‖ ≤
      ∑ i : Fin N, ∑ j : Fin N, ‖Θ i j‖ := by
  have hexp : dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar) =
      ∑ i : Fin N, ∑ j : Fin N, star (aT lam θT φT r cBar i) * (Θ i j * aR lam θR φR r cBar j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hexp]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_star, norm_aT_apply, norm_aR_apply, one_mul, mul_one]

/-- Integrability of the instantaneous cascaded SNR over the Gaussian orientation perturbation
distribution `perturbationMeasure σSq` for all channel, RIS, and precoder parameters. -/
theorem integrable_snr {N M : ℕ} (β₀ lam θR φR θT φT σnSq : ℝ)
    (q w : EuclideanSpace ℝ (Fin 3)) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    Integrable
      (fun r ↦ snr (channelRISTarget β₀ q w (aT lam θT φT r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq)
      (perturbationMeasure σSq) := by
  have haT := continuous_aT_entry lam θT φT cBar
  have haR := continuous_aR_entry lam θR φR cBar
  have hcont_inner : Continuous (fun r : Fin 3 → ℝ ↦
      dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar)) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]; fun_prop
  have hcont : Continuous (fun r : Fin 3 → ℝ ↦
      snr (channelRISTarget β₀ q w (aT lam θT φT r cBar)) Θ
        (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) := by
    simp_rw [snr_def, effectiveChannel_channelBSRIS_channelRISTarget]
    exact ((continuous_const.mul (hcont_inner.mul continuous_const)).norm.pow 2).div_const σnSq
  let B : ℝ :=
    (‖(Real.sqrt (beta2 β₀ q w) : ℂ) * (Real.sqrt (beta1 β₀ q) : ℂ)‖ *
      ((∑ i : Fin N, ∑ j : Fin N, ‖Θ i j‖) * ‖dotProduct (star aBS) v‖)) ^ 2 / |σnSq|
  refine Integrable.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [snr_def, effectiveChannel_channelBSRIS_channelRISTarget, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (sq_nonneg _)]
  refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (abs_nonneg σnSq)
  rw [norm_mul, norm_mul (dotProduct _ _) (dotProduct _ _)]
  gcongr
  exact norm_dotProduct_aT_mulVec_aR_le lam θR φR θT φT r cBar Θ

/-- Nonnegativity of `expectedSNR` whenever the noise variance satisfies $\sigma_n^2 \ge 0$. -/
theorem expectedSNR_nonneg {N M : ℕ} (β₀ lam θR φR θT φT : ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q w : EuclideanSpace ℝ (Fin 3)) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    0 ≤ expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v := by
  rw [expectedSNR_def]; exact integral_nonneg fun _ ↦ snr_nonneg _ _ _ _ hσ

/-- Expectation identity for the numerator array gain with a diagonal RIS matrix
$\boldsymbol{\Theta} = \mathrm{diag}(\boldsymbol{\theta})$:
$\mathbb{E}[|\boldsymbol{a}_T^{\mathrm{H}} \mathrm{diag}(\boldsymbol{\theta}) \boldsymbol{a}_R
\boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}|^2] =
|\overline{a}_{BS}(\boldsymbol{v})|^2 \mathrm{Re}(\boldsymbol{\theta}^{\mathrm{T}}
\widetilde{\boldsymbol{A}} \boldsymbol{\theta}^*)$. -/
theorem expectation_ris_beamforming_gain_diagonal {N M : ℕ} (lam θR φR θT φT : ℝ)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ) (θ : Fin N → ℂ)
    (v : Fin M → ℂ) :
    ∫ r, ‖dotProduct (star (aT lam θT φT r cBar))
          (Matrix.diagonal θ *ᵥ aR lam θR φR r cBar) * dotProduct (star aBS) v‖ ^ 2
        ∂(perturbationMeasure σSq) =
      ‖bsBeamformingGain aBS v‖ ^ 2 *
        (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).re := by
  have hcongr :
      (fun r ↦ ‖dotProduct (star (aT lam θT φT r cBar))
          (Matrix.diagonal θ *ᵥ aR lam θR φR r cBar) * dotProduct (star aBS) v‖ ^ 2) =
        fun r ↦ ‖bsBeamformingGain aBS v‖ ^ 2 *
          ‖dotProduct θ (tildeA lam θR φR θT φT r cBar)‖ ^ 2 := by
    ext r
    rw [norm_mul, mul_pow, dotProduct_star_aT_diagonal_mulVec_aR, ← bsBeamformingGain_def,
      mul_comm]
  rw [hcongr, integral_const_mul, expectation_norm_sq_dotProduct_tildeA]

/-- Exact quadratic-form representation of `expectedSNR` for a diagonal RIS matrix
$\boldsymbol{\Theta} = \mathrm{diag}(\boldsymbol{\theta})$ in terms of the BS beamforming gain and
the RIS spatial correlation matrix `tildeAMatrix`. -/
theorem expectedSNR_diagonal_eq_quadratic {N M : ℕ} {β₀ σnSq : ℝ}
    {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (θ : Fin N → ℂ) (v : Fin M → ℂ) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS (Matrix.diagonal θ) v =
      (β₀ ^ 2 / (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq)) *
        (‖bsBeamformingGain aBS v‖ ^ 2 *
          (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).re) := by
  rw [expectedSNR_def]
  have hcongr :
      (fun r ↦ snr (channelRISTarget β₀ q w (aT lam θT φT r cBar)) (Matrix.diagonal θ)
          (channelBSRIS β₀ q (aR lam θR φR r cBar) aBS) v σnSq) =
        fun r ↦ ‖dotProduct (star (aT lam θT φT r cBar))
            (Matrix.diagonal θ *ᵥ aR lam θR φR r cBar) * dotProduct (star aBS) v‖ ^ 2 /
          (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq / β₀ ^ 2) :=
    funext fun _ ↦ snr_eq_factored hβ₀ hq hqw hσ _ _ _ _ _
  rw [hcongr, integral_div, expectation_ris_beamforming_gain_diagonal]
  rcases eq_or_lt_of_le hβ₀ with rfl | hβ₀_pos
  · simp
  · have hβ_ne : β₀ ^ 2 ≠ 0 := pow_ne_zero 2 hβ₀_pos.ne'
    have hD_ne : ‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hqw)))) hσ.ne'
    field_simp [hβ_ne, hD_ne]

/-- Quadratic-form representation of `expectedSNR` for any diagonal RIS matrix `Θ` (`Θ.IsDiag`),
expressed through its diagonal vector `Matrix.diag Θ`. -/
theorem expectedSNR_isDiag_eq_quadratic {N M : ℕ} {β₀ σnSq : ℝ}
    {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : Θ.IsDiag) (v : Fin M → ℂ) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v =
      (β₀ ^ 2 / (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq)) *
        (‖bsBeamformingGain aBS v‖ ^ 2 *
          (dotProduct (Matrix.diag Θ)
            (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star (Matrix.diag Θ))).re) := by
  conv_lhs => rw [← Matrix.IsDiag.diagonal_diag hΘ]
  exact expectedSNR_diagonal_eq_quadratic hβ₀ hq hqw hσ lam θR φR θT φT σSq cBar aBS
    (Matrix.diag Θ) v

/-- Every passive RIS matrix `Θ` admits a passive diagonal vector `θ` realizing `Θ = diagonal θ`
and reducing `expectedSNR` to the quadratic form in `tildeAMatrix`. -/
theorem IsPassiveRISMatrix.exists_expectedSNR_eq_quadratic {N M : ℕ} {β₀ σnSq : ℝ}
    {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : IsPassiveRISMatrix Θ)
    (v : Fin M → ℂ) :
    ∃ θ : Fin N → ℂ, IsPassiveRISVec θ ∧ Θ = Matrix.diagonal θ ∧
      expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v =
        (β₀ ^ 2 / (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq)) *
          (‖bsBeamformingGain aBS v‖ ^ 2 *
            (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).re) := by
  rcases hΘ.exists_eq_diagonal with ⟨θ, hθ, rfl⟩
  exact ⟨θ, hθ, rfl,
    expectedSNR_diagonal_eq_quadratic hβ₀ hq hqw hσ lam θR φR θT φT σSq cBar aBS θ v⟩

/-- Direct quadratic-form formula for `expectedSNR` on any passive RIS matrix `Θ`. -/
theorem expectedSNR_passive_eq_quadratic {N M : ℕ} {β₀ σnSq : ℝ}
    {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) {Θ : Matrix (Fin N) (Fin N) ℂ} (hΘ : IsPassiveRISMatrix Θ)
    (v : Fin M → ℂ) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v =
      (β₀ ^ 2 / (‖q‖ ^ 2 * ‖q - w‖ ^ 2 * σnSq)) *
        (‖bsBeamformingGain aBS v‖ ^ 2 *
          (dotProduct (Matrix.diag Θ)
            (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star (Matrix.diag Θ))).re) :=
  expectedSNR_isDiag_eq_quadratic hβ₀ hq hqw hσ lam θR φR θT φT σSq cBar aBS
    ((isPassiveRISMatrix_iff Θ).mp hΘ).1 v

/-- Positive scaling decomposition separating the target-independent BS-to-RIS path-loss and noise
factor $\beta_0^2 / (\|\boldsymbol{q}\|^2 \sigma_n^2)$ from the target-dependent reduced joint
objective $|\overline{a}_{BS}(\boldsymbol{v})|^2 \mathrm{Re}(\boldsymbol{\theta}^{\mathrm{T}}
\widetilde{\boldsymbol{A}} \boldsymbol{\theta}^*) / \|\boldsymbol{q} - \boldsymbol{w}\|^2$. -/
theorem expectedSNR_diagonal_eq_const_mul_reducedObj {N M : ℕ} {β₀ σnSq : ℝ}
    {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 ≤ β₀) (hq : q ≠ 0) (hqw : q ≠ w) (hσ : 0 < σnSq)
    (lam θR φR θT φT : ℝ) (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ)
    (aBS : Fin M → ℂ) (θ : Fin N → ℂ) (v : Fin M → ℂ) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS (Matrix.diagonal θ) v =
      (β₀ ^ 2 / (‖q‖ ^ 2 * σnSq)) *
        ((‖bsBeamformingGain aBS v‖ ^ 2 *
          (dotProduct θ (tildeAMatrix lam θR φR θT φT σSq cBar *ᵥ star θ)).re) /
          ‖q - w‖ ^ 2) := by
  rw [expectedSNR_diagonal_eq_quadratic hβ₀ hq hqw hσ]; ring

/-- Strict positivity of the target-independent scaling constant
$\beta_0^2 / (\|\boldsymbol{q}\|^2 \sigma_n^2)$ for $\beta_0 > 0$, $\boldsymbol{q} \neq 0$, and
$\sigma_n^2 > 0$. -/
theorem pathLossNoiseScale_pos {β₀ σnSq : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (hβ₀ : 0 < β₀) (hq : q ≠ 0) (hσ : 0 < σnSq) :
    0 < β₀ ^ 2 / (‖q‖ ^ 2 * σnSq) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  positivity

end ExpectedSNR

/-! ### 2. BS power constraint, MRT precoding optimality, and RIS-only reduction -/

section MRTOptimality

/-- Base-station transmit power budget constraint $\|\boldsymbol{v}\|_2^2 =
\sum_{m=1}^M |v_m|^2 \le P$. -/
def IsFeasiblePrecoder {M : ℕ} (P : ℝ) (v : Fin M → ℂ) : Prop :=
  ∑ m : Fin M, ‖v m‖ ^ 2 ≤ P

/-- Unfolding equivalence for `IsFeasiblePrecoder`. -/
theorem isFeasiblePrecoder_iff {M : ℕ} (P : ℝ) (v : Fin M → ℂ) :
    IsFeasiblePrecoder P v ↔ ∑ m : Fin M, ‖v m‖ ^ 2 ≤ P := by rfl

/-- Equivalence between `IsFeasiblePrecoder P v` and the squared norm bound on
`EuclideanSpace ℂ (Fin M)`. -/
theorem isFeasiblePrecoder_iff_toLp_norm_sq_le {M : ℕ} (P : ℝ) (v : Fin M → ℂ) :
    IsFeasiblePrecoder P v ↔ ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin M))‖ ^ 2 ≤ P := by
  rw [isFeasiblePrecoder_iff, EuclideanSpace.norm_sq_eq]

theorem isFeasiblePrecoder_zero {M : ℕ} {P : ℝ} (hP : 0 ≤ P) :
    IsFeasiblePrecoder P (0 : Fin M → ℂ) := by simpa [IsFeasiblePrecoder] using hP

/-- Maximum ratio transmission (MRT) precoder
$\boldsymbol{v}_{\mathrm{MRT}} = \sqrt{P / M} \, \boldsymbol{a}_{BS}(\boldsymbol{q})$ aligning the
BS transmit beam with the BS-to-RIS departure vector. -/
def mrtPrecoder {M : ℕ} (P : ℝ) (aBS : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ (Real.sqrt (P / (M : ℝ)) : ℂ) * aBS m

/-- Unfolding identity for `mrtPrecoder`. -/
theorem mrtPrecoder_def {M : ℕ} (P : ℝ) (aBS : Fin M → ℂ) :
    mrtPrecoder P aBS = fun m ↦ (Real.sqrt (P / (M : ℝ)) : ℂ) * aBS m := by rfl

@[simp]
theorem mrtPrecoder_apply {M : ℕ} (P : ℝ) (aBS : Fin M → ℂ) (m : Fin M) :
    mrtPrecoder P aBS m = (Real.sqrt (P / (M : ℝ)) : ℂ) * aBS m := by rfl

/-- Exact transmit power saturation $\sum_{m=1}^M |[\boldsymbol{v}_{\mathrm{MRT}}]_m|^2 = P$ when
$P \ge 0$, $M > 0$, and $\|\boldsymbol{a}_{BS}\|_2^2 = M$. -/
theorem sum_norm_mrtPrecoder_sq {M : ℕ} {P : ℝ} {aBS : Fin M → ℂ}
    (hP : 0 ≤ P) (hM : 0 < M) (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ)) :
    ∑ m : Fin M, ‖mrtPrecoder P aBS m‖ ^ 2 = P := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hterm : ∀ m : Fin M, ‖mrtPrecoder P aBS m‖ ^ 2 = (P / (M : ℝ)) * ‖aBS m‖ ^ 2 := fun m ↦ by
    rw [mrtPrecoder_apply, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (div_nonneg hP hM_pos.le)]
  simp_rw [hterm, ← Finset.mul_sum, haBS]; exact div_mul_cancel₀ P hM_pos.ne'

/-- Feasibility of `mrtPrecoder P aBS` under the BS transmit power budget $P$. -/
theorem isFeasiblePrecoder_mrtPrecoder {M : ℕ} {P : ℝ} {aBS : Fin M → ℂ}
    (hP : 0 ≤ P) (hM : 0 < M) (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ)) :
    IsFeasiblePrecoder P (mrtPrecoder P aBS) := by
  rw [isFeasiblePrecoder_iff, sum_norm_mrtPrecoder_sq hP hM haBS]

/-- Scalar beamforming gain $\overline{a}_{BS}(\boldsymbol{v}_{\mathrm{MRT}}) =
\sqrt{P / M} \, M$ achieved by MRT precoding. -/
theorem bsBeamformingGain_mrtPrecoder {M : ℕ} {P : ℝ} {aBS : Fin M → ℂ}
    (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ)) :
    bsBeamformingGain aBS (mrtPrecoder P aBS) =
      (Real.sqrt (P / (M : ℝ)) : ℂ) * (M : ℂ) := by
  have hmrt : mrtPrecoder P aBS = (Real.sqrt (P / (M : ℝ)) : ℂ) • aBS := funext fun _ ↦ rfl
  rw [hmrt, bsBeamformingGain_smul_right, bsBeamformingGain_self, ← Complex.ofReal_sum, haBS,
    Complex.ofReal_natCast]

/-- Squared BS beamforming gain $|\overline{a}_{BS}(\boldsymbol{v}_{\mathrm{MRT}})|^2 = P M$
achieved by MRT precoding for $P \ge 0$, $M > 0$, and $\|\boldsymbol{a}_{BS}\|_2^2 = M$. -/
theorem norm_bsBeamformingGain_mrtPrecoder_sq {M : ℕ} {P : ℝ} {aBS : Fin M → ℂ}
    (hP : 0 ≤ P) (hM : 0 < M) (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ)) :
    ‖bsBeamformingGain aBS (mrtPrecoder P aBS)‖ ^ 2 = P * (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [bsBeamformingGain_mrtPrecoder haBS, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_natCast, mul_pow,
    Real.sq_sqrt (div_nonneg hP hM_pos.le)]
  field_simp [hM_pos.ne']

/-- Cauchy–Schwarz inequality for the BS beamforming gain:
$|\boldsymbol{a}_{BS}^{\mathrm{H}} \boldsymbol{v}|^2 \le
(\sum_m |a_{BS, m}|^2) (\sum_m |v_m|^2)$ for all vectors $\boldsymbol{a}_{BS}, \boldsymbol{v}
\in \mathbb{C}^M$. -/
theorem norm_bsBeamformingGain_sq_le {M : ℕ} (aBS v : Fin M → ℂ) :
    ‖bsBeamformingGain aBS v‖ ^ 2 ≤
      (∑ m : Fin M, ‖aBS m‖ ^ 2) * (∑ m : Fin M, ‖v m‖ ^ 2) := by
  let u : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 aBS
  let w : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 v
  have hinner : @inner ℂ (EuclideanSpace ℂ (Fin M)) _ u w = bsBeamformingGain aBS v := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, bsBeamformingGain_def]
  have hcs : ‖bsBeamformingGain aBS v‖ ≤ ‖u‖ * ‖w‖ := hinner ▸ norm_inner_le_norm u w
  refine (pow_le_pow_left₀ (norm_nonneg _) hcs 2).trans_eq ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

/-- Every feasible precoder $\boldsymbol{v}$ satisfying $\sum_m |v_m|^2 \le P$ has squared BS
beamforming gain at most $P M$ whenever $\|\boldsymbol{a}_{BS}\|_2^2 = M$. -/
theorem norm_bsBeamformingGain_sq_le_of_isFeasiblePrecoder {M : ℕ} {P : ℝ}
    {aBS v : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (hv : IsFeasiblePrecoder P v) :
    ‖bsBeamformingGain aBS v‖ ^ 2 ≤ P * (M : ℝ) := by
  refine (norm_bsBeamformingGain_sq_le aBS v).trans ?_
  rw [haBS, mul_comm P]
  exact mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg M)

/-- Optimality of `mrtPrecoder` for the BS array gain over all power-feasible precoders. -/
theorem norm_bsBeamformingGain_sq_le_mrtPrecoder {M : ℕ} {P : ℝ} {aBS v : Fin M → ℂ}
    (hP : 0 ≤ P) (hM : 0 < M) (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (hv : IsFeasiblePrecoder P v) :
    ‖bsBeamformingGain aBS v‖ ^ 2 ≤ ‖bsBeamformingGain aBS (mrtPrecoder P aBS)‖ ^ 2 := by
  rw [norm_bsBeamformingGain_mrtPrecoder_sq hP hM haBS]
  exact norm_bsBeamformingGain_sq_le_of_isFeasiblePrecoder haBS hv

/-- Pointwise expected SNR optimality of MRT precoding: for any RIS matrix $\boldsymbol{\Theta}$,
any target location $\boldsymbol{w}$, and any power-feasible precoder $\boldsymbol{v}$,
`mrtPrecoder P aBS` maximizes `expectedSNR`. -/
theorem expectedSNR_le_mrtPrecoder {N M : ℕ} {P σnSq : ℝ} (hP : 0 ≤ P) (hM : 0 < M)
    (hσ : 0 ≤ σnSq) {aBS : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (β₀ lam θR φR θT φT : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) (σSq : Fin 3 → ℝ≥0)
    (cBar : Fin N → Fin 2 → ℝ) (Θ : Matrix (Fin N) (Fin N) ℂ) {v : Fin M → ℂ}
    (hv : IsFeasiblePrecoder P v) :
    expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v ≤
      expectedSNR β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ (mrtPrecoder P aBS) := by
  rw [expectedSNR_def, expectedSNR_def]
  refine integral_mono
    (integrable_snr β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ v)
    (integrable_snr β₀ lam θR φR θT φT σnSq q w σSq cBar aBS Θ (mrtPrecoder P aBS)) fun r ↦ ?_
  rw [snr_def, snr_def, effectiveChannel_channelBSRIS_channelRISTarget,
    effectiveChannel_channelBSRIS_channelRISTarget]
  refine div_le_div_of_nonneg_right ?_ hσ
  let g : ℂ := (Real.sqrt (beta2 β₀ q w) : ℂ) * (Real.sqrt (beta1 β₀ q) : ℂ) *
    dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar)
  have hfac : ∀ u : Fin M → ℂ,
      ‖(Real.sqrt (beta2 β₀ q w) : ℂ) * (Real.sqrt (beta1 β₀ q) : ℂ) *
        (dotProduct (star (aT lam θT φT r cBar)) (Θ *ᵥ aR lam θR φR r cBar) *
          dotProduct (star aBS) u)‖ ^ 2 = ‖g‖ ^ 2 * ‖bsBeamformingGain aBS u‖ ^ 2 := fun u ↦ by
    rw [← mul_assoc, norm_mul, mul_pow, bsBeamformingGain_def]
  rw [hfac v, hfac (mrtPrecoder P aBS)]
  exact mul_le_mul_of_nonneg_left (norm_bsBeamformingGain_sq_le_mrtPrecoder hP hM haBS hv)
    (sq_nonneg _)

/-- Worst-case expected SNR $\inf_{\boldsymbol{w} \in \mathcal{A}} \mathbb{E}[\mathrm{SNR}]$ across
a target coverage region $\mathcal{A} \subseteq \mathbb{R}^3$ with target elevation and azimuth
parameter maps $\theta_T(\boldsymbol{w}), \phi_T(\boldsymbol{w})$. -/
def worstCaseExpectedSNR {N M : ℕ} (β₀ lam θR φR : ℝ)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (σnSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) : ℝ :=
  sInf ((fun w ↦ expectedSNR β₀ lam θR φR (θT w) (φT w) σnSq q w σSq cBar aBS Θ v) '' A)

/-- Unfolding identity for `worstCaseExpectedSNR`. -/
theorem worstCaseExpectedSNR_def {N M : ℕ} (β₀ lam θR φR : ℝ)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) (σnSq : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS Θ v =
      sInf ((fun w ↦ expectedSNR β₀ lam θR φR (θT w) (φT w) σnSq q w σSq cBar aBS Θ v) '' A) :=
  by rfl

/-- When $\sigma_n^2 \ge 0$, the family of expected SNR values across any target region `A` is
bounded below by $0$. -/
theorem bddBelow_expectedSNR_image {N M : ℕ} (β₀ lam θR φR : ℝ)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    BddBelow ((fun w ↦ expectedSNR β₀ lam θR φR (θT w) (φT w) σnSq q w σSq cBar aBS Θ v) '' A) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨w, -, rfl⟩
  exact expectedSNR_nonneg β₀ lam θR φR (θT w) (φT w) hσ q w σSq cBar aBS Θ v

/-- Nonnegativity of `worstCaseExpectedSNR` whenever $\sigma_n^2 \ge 0$. -/
theorem worstCaseExpectedSNR_nonneg {N M : ℕ} (β₀ lam θR φR : ℝ)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    0 ≤ worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS Θ v := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [worstCaseExpectedSNR]
  · refine le_csInf (hA.image _) ?_
    rintro _ ⟨w, -, rfl⟩
    exact expectedSNR_nonneg β₀ lam θR φR (θT w) (φT w) hσ q w σSq cBar aBS Θ v

/-- At every target point $\boldsymbol{w} \in \mathcal{A}$, `expectedSNR` dominates
`worstCaseExpectedSNR` when $\sigma_n^2 \ge 0$. -/
theorem worstCaseExpectedSNR_le_expectedSNR {N M : ℕ} (β₀ lam θR φR : ℝ)
    (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ) {σnSq : ℝ} (hσ : 0 ≤ σnSq)
    (q : EuclideanSpace ℝ (Fin 3)) {A : Set (EuclideanSpace ℝ (Fin 3))}
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w ∈ A)
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (aBS : Fin M → ℂ)
    (Θ : Matrix (Fin N) (Fin N) ℂ) (v : Fin M → ℂ) :
    worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS Θ v ≤
      expectedSNR β₀ lam θR φR (θT w) (φT w) σnSq q w σSq cBar aBS Θ v :=
  csInf_le (bddBelow_expectedSNR_image β₀ lam θR φR θT φT hσ q A σSq cBar aBS Θ v) ⟨w, hw, rfl⟩

/-- Worst-case expected SNR optimality of MRT precoding: for any target parameter maps
$\theta_T, \phi_T$, any target region $\mathcal{A}$, any RIS matrix $\boldsymbol{\Theta}$, and any
power-feasible precoder $\boldsymbol{v}$, `mrtPrecoder P aBS` maximizes `worstCaseExpectedSNR`. -/
theorem worstCaseExpectedSNR_le_mrtPrecoder {N M : ℕ} {P σnSq : ℝ} (hP : 0 ≤ P) (hM : 0 < M)
    (hσ : 0 ≤ σnSq) {aBS : Fin M → ℂ} (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ))
    (β₀ lam θR φR : ℝ) (θT φT : EuclideanSpace ℝ (Fin 3) → ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) (A : Set (EuclideanSpace ℝ (Fin 3)))
    (σSq : Fin 3 → ℝ≥0) (cBar : Fin N → Fin 2 → ℝ) (Θ : Matrix (Fin N) (Fin N) ℂ)
    {v : Fin M → ℂ} (hv : IsFeasiblePrecoder P v) :
    worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS Θ v ≤
      worstCaseExpectedSNR β₀ lam θR φR θT φT σnSq q A σSq cBar aBS Θ (mrtPrecoder P aBS) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [worstCaseExpectedSNR]
  · refine le_csInf (hA.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (worstCaseExpectedSNR_le_expectedSNR β₀ lam θR φR θT φT hσ q hw σSq cBar aBS Θ v).trans
      (expectedSNR_le_mrtPrecoder hP hM hσ haBS β₀ lam θR φR (θT w) (φT w) q w σSq cBar Θ hv)

end MRTOptimality

/-! ### Canonical Rayleigh-fading beamforming bridges -/

section CanonicalBridges

open PaperLib

/-- Squared Euclidean norm identity $\sum_{m=1}^M |a_{BS, m}|^2 = M$ for any unit-modulus
BS-to-RIS array response vector. -/
theorem sum_norm_sq_eq_card_of_norm_eq_one {M : ℕ} {aBS : Fin M → ℂ}
    (h : ∀ m : Fin M, ‖aBS m‖ = 1) :
    ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ) := by
  simp only [h, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]

/-- Canonical bridge identifying `WithLp.toLp 2 (mrtPrecoder P aBS)` on `EuclideanSpace ℂ (Fin M)`
with `(Real.sqrt P : ℂ) • ProbabilityTheory.mrtBeamformer (WithLp.toLp 2 aBS)`. -/
theorem mrtPrecoder_eq_smul_mrtBeamformer {M : ℕ} {P : ℝ} {aBS : Fin M → ℂ}
    (hP : 0 ≤ P) (hM : 0 < M) (haBS : ∑ m : Fin M, ‖aBS m‖ ^ 2 = (M : ℝ)) :
    WithLp.toLp 2 (mrtPrecoder P aBS) =
      (Real.sqrt P : ℂ) • ProbabilityTheory.mrtBeamformer (WithLp.toLp 2 aBS) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hnorm_sq : ‖(WithLp.toLp 2 aBS : EuclideanSpace ℂ (Fin M))‖ ^ 2 = (M : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq, haBS]
  have hnorm : ‖(WithLp.toLp 2 aBS : EuclideanSpace ℂ (Fin M))‖ = Real.sqrt (M : ℝ) := by
    rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt : Real.sqrt (P / (M : ℝ)) = Real.sqrt P * (Real.sqrt (M : ℝ))⁻¹ := by
    refine (Real.sqrt_eq_iff_eq_sq (div_nonneg hP hM_pos.le)
      (mul_nonneg (Real.sqrt_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _)))).mpr ?_
    rw [mul_pow, Real.sq_sqrt hP, inv_pow, Real.sq_sqrt hM_pos.le, div_eq_mul_inv]
  rw [ProbabilityTheory.mrtBeamformer_def, smul_smul, hnorm, ← Complex.ofReal_mul, ← hsqrt]
  ext m
  rfl

/-- Canonical bridge expressing the squared BS beamforming gain `‖bsBeamformingGain aBS v‖ ^ 2`
as the squared precoder norm times `ProbabilityTheory.mrtProjectedGain`. -/
theorem norm_bsBeamformingGain_sq_eq_mul_mrtProjectedGain {M : ℕ} (aBS v : Fin M → ℂ) :
    ‖bsBeamformingGain aBS v‖ ^ 2 =
      ‖WithLp.toLp 2 v‖ ^ 2 *
        ProbabilityTheory.mrtProjectedGain (WithLp.toLp 2 aBS) (WithLp.toLp 2 v) := by
  by_cases hv : (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin M)) = 0
  · have hv0 : v = 0 := by
      ext m
      have hm := congrArg (fun x : EuclideanSpace ℂ (Fin M) ↦ x m) hv
      simpa using hm
    simp [hv0]
  · have hv_sq : ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin M))‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hinner :
        ‖@inner ℂ (EuclideanSpace ℂ (Fin M)) _ (WithLp.toLp 2 v) (WithLp.toLp 2 aBS)‖ =
          ‖bsBeamformingGain aBS v‖ := by
      have h1 : @inner ℂ (EuclideanSpace ℂ (Fin M)) _ (WithLp.toLp 2 aBS) (WithLp.toLp 2 v) =
          bsBeamformingGain aBS v := by
        rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm, bsBeamformingGain_def]
      rw [← h1, norm_inner_symm]
    rw [ProbabilityTheory.mrtProjectedGain_def, hinner, mul_div_cancel₀ _ hv_sq]

end CanonicalBridges

end

end Papers.arxiv_2105_03636
