module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nan Chen, Quanling Deng, and Samuel N. Stechmann, "Superfloe Parameterization with Physics
Constraints for Uncertainty Quantification of Sea Ice Floes", arXiv:2105.13569 (2021),
https://arxiv.org/abs/2105.13569. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
algorithms, identities, and errata analyses formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.Filtering.EnsembleFilter
public import PaperLib.Probability.Filtering.KalmanRecursion
public import PaperLib.Statistics.Estimation.IntervalRegression.BandLoss
public import Papers.arxiv_2105_13569.NoiseInflation

/-!
# Anderson (2001) EAKF Analysis, Kalman Bridge, and DA Skill Scores

Formalizes the exact Anderson (2001) Ensemble Adjustment Kalman Filter (EAKF) scalar-observation
analysis equations, posterior mean and covariance optimality, exact matrix equivalence with
`ProbabilityTheory.kalmanMeasUpdateCov`, zero-spread filter collapse vs. cross-covariance ocean
recovery, Kalman observation-weight monotonicity under multiplicative ensemble inflation, and
RMSE / Pattern Correlation Coefficient (PCC) skill scores (`\eqref{rmsepcc}`) from Section 5 of
Chen, Deng, and Stechmann, *Superfloe Parameterization with Physics Constraints for Uncertainty
Quantification of Sea Ice Floes* (`arXiv:2105.13569`), building on
`Papers.arxiv_2105_13569.NoiseInflation`.

## Main declarations

* `Papers.arxiv_2105_13569.eakfObsFactor`, `Papers.arxiv_2105_13569.besselEnsembleVar`,
  `Papers.arxiv_2105_13569.besselEnsembleVar_eq_sum`,
  `Papers.arxiv_2105_13569.besselEnsembleVar_eq_ensembleCovarianceMatrix`,
  `Papers.arxiv_2105_13569.eakfObsEnsembleUpdate`, `Papers.arxiv_2105_13569.eakfStateUpdate`,
  `Papers.arxiv_2105_13569.ensembleMean_eakfObsEnsembleUpdate`,
  `Papers.arxiv_2105_13569.eakfObsEnsembleUpdate_var_eq`,
  `Papers.arxiv_2105_13569.ensembleMean_eakfStateUpdate`,
  `Papers.arxiv_2105_13569.ensembleCovarianceMatrix_eakfStateUpdate`,
  `Papers.arxiv_2105_13569.ensembleCovarianceMatrix_eakfStateUpdate_eq_kalmanMeasUpdateCov`,
  `Papers.arxiv_2105_13569.dotProduct_hObs_eakfStateUpdate_eq_eakfObsEnsembleUpdate`,
  `Papers.arxiv_2105_13569.eakfStateUpdate_obs_var_eq`,
  `Papers.arxiv_2105_13569.eakfStateUpdate_collapse_of_const_obs`,
  `Papers.arxiv_2105_13569.exists_eakf_ocean_recovery_witness`,
  `Papers.arxiv_2105_13569.exists_dem_eakf_ocean_recovery_witness`,
  `Papers.arxiv_2105_13569.kalmanGainWeight`,
  `Papers.arxiv_2105_13569.kalmanGainWeight_nonneg`,
  `Papers.arxiv_2105_13569.kalmanGainWeight_lt_one`,
  `Papers.arxiv_2105_13569.kalmanGainWeight_lt_of_lt`,
  `Papers.arxiv_2105_13569.dotProduct_hObs_ensembleCovarianceMatrix_inflateEnsemble`,
  `Papers.arxiv_2105_13569.eakfStateUpdate_inflateEnsemble_obsVar`: exact Anderson (2001) EAKF
  ensemble update theorems proving exact Kalman posterior mean $\bar{s}^a$, exact Bessel-corrected
  Kalman covariance update $P^a = P^f - \frac{(P^f h)(P^f h)^\top}{h^\top P^f h + r_o}$ and full
  matrix equality with `ProbabilityTheory.kalmanMeasUpdateCov`, scalar observation-space EAKF
  projection and strict observation variance contraction, zero-spread filter collapse,
  unobserved ocean-mode recovery both in minimal coordinates
  (`exists_eakf_ocean_recovery_witness`) and on physical
  `Papers.arxiv_2105_13569.DEMSystemState 1 1` ensembles, and Kalman observation-weight
  monotonicity under `ProbabilityTheory.inflateEnsemble`.
* `Papers.arxiv_2105_13569.daRMSE`, `Papers.arxiv_2105_13569.daPCC`,
  `Papers.arxiv_2105_13569.daRMSE_def`, `Papers.arxiv_2105_13569.daPCC_def`,
  `Papers.arxiv_2105_13569.daPCC_eq_formula`, `Papers.arxiv_2105_13569.abs_daPCC_le_one`,
  `Papers.arxiv_2105_13569.daSkill_self`, `Papers.arxiv_2105_13569.daRMSE_sq_eq_of_eq_mean`,
  `Papers.arxiv_2105_13569.section5_experiment_dims`: RMSE and PCC skill scores
  (`\eqref{rmsepcc}`, lines 666–671) bridged to `ProbabilityTheory.sampleRMSE` and
  `ProbabilityTheory.empiricalCorrelation`, plus Section 5.2 parameter sweeps.

## Source correspondence

In `superfloe_arXiv.tex`:
* Section 5 preamble & 5.1 (lines 612, 657): Anderson (2001) EAKF update (`eakfObsEnsembleUpdate`,
  `eakfStateUpdate`, `ensembleMean_eakfStateUpdate`, `ensembleCovarianceMatrix_eakfStateUpdate`,
  `ensembleCovarianceMatrix_eakfStateUpdate_eq_kalmanMeasUpdateCov`,
  `exists_dem_eakf_ocean_recovery_witness`).
* Section 5.2 (`\eqref{rmsepcc}`, lines 664–790): `daRMSE`, `daPCC`, `daPCC_eq_formula`,
  `section5_experiment_dims`.

## Formalization notes

* Line 669 (`\eqref{rmsepcc}`) switches symbol from $\tilde{\xi}_j$ (line 665 & RMSE on line 668)
  to $\hat{\xi}_j$ in the PCC formula and writes $\overline{\hat{\xi}}_j, \overline{\xi}_j$ with a
  subscript $j$ on the sample means (`daPCC` uses the sample means over $j$).
-/

@[expose] public section

namespace Papers.arxiv_2105_13569

open ProbabilityTheory Real
open scoped BigOperators Matrix

/-! ### 1. Anderson (2001) Ensemble Adjustment Kalman Filter (EAKF) Exact Analysis -/

section AndersonEAKF

/-- Anderson (2001) scalar-observation EAKF spread contraction factor
$\alpha = \sqrt{\frac{r_o}{\sigma_y^2 + r_o}} \in [0, 1]$ for prior observation variance
$\sigma_y^2$ and observation error variance $r_o > 0$. -/
noncomputable def eakfObsFactor (priorObsVar obsErrVar : ℝ) : ℝ :=
  Real.sqrt (obsErrVar / (priorObsVar + obsErrVar))

theorem eakfObsFactor_def (priorObsVar obsErrVar : ℝ) :
    eakfObsFactor priorObsVar obsErrVar =
      Real.sqrt (obsErrVar / (priorObsVar + obsErrVar)) := rfl

theorem eakfObsFactor_nonneg (priorObsVar obsErrVar : ℝ) :
    0 ≤ eakfObsFactor priorObsVar obsErrVar := Real.sqrt_nonneg _

/-- Squared spread-contraction identity $\alpha^2 = r_o / (\sigma_y^2 + r_o)$ for
`0 ≤ priorObsVar` and `0 < obsErrVar`. -/
theorem eakfObsFactor_sq {priorObsVar obsErrVar : ℝ} (hp : 0 ≤ priorObsVar)
    (hr : 0 < obsErrVar) :
    eakfObsFactor priorObsVar obsErrVar ^ 2 = obsErrVar / (priorObsVar + obsErrVar) := by
  rw [eakfObsFactor_def]
  exact Real.sq_sqrt (div_nonneg hr.le (by linarith))

/-- Strict contraction `eakfObsFactor priorObsVar obsErrVar < 1` whenever both prior observation
variance and observation error variance are strictly positive. -/
theorem eakfObsFactor_lt_one {priorObsVar obsErrVar : ℝ} (hp : 0 < priorObsVar)
    (hr : 0 < obsErrVar) :
    eakfObsFactor priorObsVar obsErrVar < 1 := by
  rw [eakfObsFactor_def, ← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (div_nonneg hr.le (by linarith))
    ((div_lt_one (by linarith)).mpr (by linarith))

/-- Non-expansion bound `eakfObsFactor priorObsVar obsErrVar ≤ 1` for `0 ≤ priorObsVar` and
`0 < obsErrVar`. -/
theorem eakfObsFactor_le_one {priorObsVar obsErrVar : ℝ} (hp : 0 ≤ priorObsVar)
    (hr : 0 < obsErrVar) :
    eakfObsFactor priorObsVar obsErrVar ≤ 1 := by
  rw [eakfObsFactor_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((div_le_one (by linarith)).mpr (by linarith))

/-- Bessel-corrected scalar ensemble variance $\frac{1}{N - 1} \sum_i (y_i - \bar{y})^2$,
defined via canonical `ProbabilityTheory.unbiasedSampleVariance`. -/
noncomputable def besselEnsembleVar {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  unbiasedSampleVariance y

theorem besselEnsembleVar_def {N : ℕ} (y : Fin N → ℝ) :
    besselEnsembleVar y = unbiasedSampleVariance y := rfl

/-- Sum-of-squares expansion of `besselEnsembleVar`. -/
theorem besselEnsembleVar_eq_sum {N : ℕ} (y : Fin N → ℝ) :
    besselEnsembleVar y =
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (y i - (N : ℝ)⁻¹ * ∑ j : Fin N, y j) ^ 2 := by
  rw [besselEnsembleVar_def, unbiasedSampleVariance_def, sampleMean_apply, Fintype.card_fin]
  simp_rw [div_eq_inv_mul]

theorem besselEnsembleVar_nonneg {N : ℕ} (y : Fin N → ℝ) :
    0 ≤ besselEnsembleVar y :=
  unbiasedSampleVariance_nonneg y

/-- Exact bridge identifying `besselEnsembleVar y` with the `((), ())` entry of
`ProbabilityTheory.ensembleCovarianceMatrix` for a 1-dimensional (`Unit`-indexed) ensemble. -/
theorem besselEnsembleVar_eq_ensembleCovarianceMatrix {N : ℕ} (y : Fin N → ℝ) :
    besselEnsembleVar y = ensembleCovarianceMatrix (fun i (_ : Unit) ↦ y i) () () := by
  rw [besselEnsembleVar_eq_sum, ensembleCovarianceMatrix_apply]
  simp only [ensembleMean_apply, sq]

/-- Anderson (2001) EAKF scalar-observation prior-space ensemble update: shifts the ensemble mean
to the Bayesian posterior mean $\frac{r_o \bar{y}^f + \sigma_y^2 y^o}{\sigma_y^2 + r_o}$ and
contracts anomalies by `eakfObsFactor`. -/
noncomputable def eakfObsEnsembleUpdate {N : ℕ} (yf : Fin N → ℝ) (yObs obsErrVar : ℝ)
    (i : Fin N) : ℝ :=
  let yBar := (N : ℝ)⁻¹ * ∑ j : Fin N, yf j
  let varY := besselEnsembleVar yf
  (obsErrVar * yBar + varY * yObs) / (varY + obsErrVar) +
    eakfObsFactor varY obsErrVar * (yf i - yBar)

theorem eakfObsEnsembleUpdate_def {N : ℕ} (yf : Fin N → ℝ) (yObs obsErrVar : ℝ) (i : Fin N) :
    eakfObsEnsembleUpdate yf yObs obsErrVar i =
      let yBar := (N : ℝ)⁻¹ * ∑ j : Fin N, yf j
      let varY := besselEnsembleVar yf
      (obsErrVar * yBar + varY * yObs) / (varY + obsErrVar) +
        eakfObsFactor varY obsErrVar * (yf i - yBar) := rfl

/-- Exact posterior mean of `eakfObsEnsembleUpdate` for `2 ≤ N` and `0 < obsErrVar`, with strictly
positive innovation denominator `besselEnsembleVar yf + obsErrVar`. -/
theorem ensembleMean_eakfObsEnsembleUpdate {N : ℕ} (hN : 2 ≤ N) (yf : Fin N → ℝ)
    (yObs : ℝ) {obsErrVar : ℝ} (hr : 0 < obsErrVar) :
    0 < besselEnsembleVar yf + obsErrVar ∧
      (N : ℝ)⁻¹ * (∑ i : Fin N, eakfObsEnsembleUpdate yf yObs obsErrVar i) =
        (obsErrVar * ((N : ℝ)⁻¹ * ∑ j : Fin N, yf j) + besselEnsembleVar yf * yObs) /
          (besselEnsembleVar yf + obsErrVar) := by
  have hden : 0 < besselEnsembleVar yf + obsErrVar :=
    add_pos_of_nonneg_of_pos (besselEnsembleVar_nonneg yf) hr
  have hNpos : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hzero : ∑ i : Fin N, (yf i - (N : ℝ)⁻¹ * ∑ j : Fin N, yf j) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul, sub_self]
  refine ⟨hden, ?_⟩
  dsimp only [eakfObsEnsembleUpdate]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_zero, add_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNne]

/-- Exact posterior variance of `eakfObsEnsembleUpdate` (`2 ≤ N`, `0 < obsErrVar`):
$\sigma_{y,a}^2 = \frac{r_o\,\sigma_{y,f}^2}{\sigma_{y,f}^2 + r_o} \le \sigma_{y,f}^2$, with strict
contraction whenever $\sigma_{y,f}^2 > 0$. -/
theorem eakfObsEnsembleUpdate_var_eq {N : ℕ} (hN : 2 ≤ N) (yf : Fin N → ℝ) (yObs : ℝ)
    {obsErrVar : ℝ} (hr : 0 < obsErrVar) :
    besselEnsembleVar (eakfObsEnsembleUpdate yf yObs obsErrVar) =
      (obsErrVar * besselEnsembleVar yf) / (besselEnsembleVar yf + obsErrVar) := by
  have hp : 0 ≤ besselEnsembleVar yf := besselEnsembleVar_nonneg yf
  have hmean := (ensembleMean_eakfObsEnsembleUpdate hN yf yObs hr).2
  rw [besselEnsembleVar_eq_sum] at hmean ⊢
  rw [hmean]
  set yBar := (N : ℝ)⁻¹ * ∑ j : Fin N, yf j
  set varY := ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (yf i - yBar) ^ 2
  have hvarY_eq : varY = besselEnsembleVar yf := (besselEnsembleVar_eq_sum yf).symm
  have hp_varY : 0 ≤ varY := hvarY_eq ▸ hp
  have hanom : ∀ i : Fin N,
      (eakfObsEnsembleUpdate yf yObs obsErrVar i -
        (obsErrVar * yBar + varY * yObs) / (varY + obsErrVar)) ^ 2 =
      eakfObsFactor varY obsErrVar ^ 2 * (yf i - yBar) ^ 2 := fun i ↦ by
    dsimp only [eakfObsEnsembleUpdate]
    rw [besselEnsembleVar_eq_sum]
    ring
  simp_rw [hanom, ← Finset.mul_sum]
  have hcomm : ((N : ℝ) - 1)⁻¹ * (eakfObsFactor varY obsErrVar ^ 2 *
      ∑ i : Fin N, (yf i - yBar) ^ 2) =
      eakfObsFactor varY obsErrVar ^ 2 * varY := by
    dsimp only [varY]; ring
  rw [hcomm, eakfObsFactor_sq hp_varY hr, div_mul_eq_mul_div, hvarY_eq]

/-- **Anderson (2001) EAKF multivariate state-ensemble update** for a linear scalar observation
$y = \langle h, s \rangle$ with observation value `yObs` and error variance `obsErrVar`: shifts the
ensemble mean by the exact Kalman gain times innovation and adjusts anomalies along the forecast
cross-covariance vector $P^f h$ with contraction factor
$1 - \alpha = 1 - \sqrt{\frac{r_o}{h^\top P^f h + r_o}}$, avoiding division by zero when
$h^\top P^f h = 0$. -/
noncomputable def eakfStateUpdate {N : ℕ} {ι : Type*} [Fintype ι]
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs obsErrVar : ℝ) (i : Fin N) (x : ι) : ℝ :=
  let Pf := ensembleCovarianceMatrix zf
  let crossCov : ι → ℝ := Pf.mulVec hObs
  let varY : ℝ := dotProduct hObs crossCov
  let yBar : ℝ := dotProduct hObs (ensembleMean zf)
  let kalmanGain : ℝ := crossCov x / (varY + obsErrVar)
  let α : ℝ := eakfObsFactor varY obsErrVar
  let anomalyGain : ℝ :=
    if varY = 0 then 0 else ((1 - α) / varY) * crossCov x
  let yf_i : ℝ := dotProduct hObs (zf i)
  ensembleMean zf x + kalmanGain * (yObs - yBar) +
    ((zf i x - ensembleMean zf x) - anomalyGain * (yf_i - yBar))

theorem eakfStateUpdate_def {N : ℕ} {ι : Type*} [Fintype ι]
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs obsErrVar : ℝ) (i : Fin N) (x : ι) :
    eakfStateUpdate zf hObs yObs obsErrVar i x =
      let Pf := ensembleCovarianceMatrix zf
      let crossCov : ι → ℝ := Pf.mulVec hObs
      let varY : ℝ := dotProduct hObs crossCov
      let yBar : ℝ := dotProduct hObs (ensembleMean zf)
      let kalmanGain : ℝ := crossCov x / (varY + obsErrVar)
      let α : ℝ := eakfObsFactor varY obsErrVar
      let anomalyGain : ℝ :=
        if varY = 0 then 0 else ((1 - α) / varY) * crossCov x
      let yf_i : ℝ := dotProduct hObs (zf i)
      ensembleMean zf x + kalmanGain * (yObs - yBar) +
        ((zf i x - ensembleMean zf x) - anomalyGain * (yf_i - yBar)) := rfl

/-- **Exact EAKF posterior ensemble mean theorem** (`2 ≤ N`, `0 < obsErrVar`): the innovation
variance denominator `hᵀ P^f h + r_o` is strictly positive, and the analysis ensemble mean
`ensembleMean (eakfStateUpdate zf hObs yObs obsErrVar)` equals the exact Kalman posterior mean
$\bar{z}^f + \frac{P^f h}{h^\top P^f h + r_o} (y^o - h^\top \bar{z}^f)$. -/
theorem ensembleMean_eakfStateUpdate {N : ℕ} {ι : Type*} [Fintype ι] (hN : 2 ≤ N)
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs : ℝ) {obsErrVar : ℝ} (hr : 0 < obsErrVar)
    (x : ι) :
    0 < dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) + obsErrVar ∧
      ensembleMean (eakfStateUpdate zf hObs yObs obsErrVar) x =
        ensembleMean zf x +
          ((ensembleCovarianceMatrix zf).mulVec hObs x /
            (dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) + obsErrVar)) *
            (yObs - dotProduct hObs (ensembleMean zf)) := by
  have hden : 0 < dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) + obsErrVar :=
    add_pos_of_nonneg_of_pos (dotProduct_ensembleCovarianceMatrix_nonneg hN zf hObs) hr
  have hNpos : 0 < N := by omega
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hsum_anom_x : ∑ i : Fin N, (zf i x - ensembleMean zf x) = 0 :=
    sum_ensembleAnomalyMatrix_eq_zero hNpos zf x
  have hsum_anom_y :
      ∑ i : Fin N, (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) = 0 := by
    have hpt : ∀ i : Fin N, dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf) =
        ∑ u : ι, hObs u * ensembleAnomalyMatrix zf u i := fun i ↦ by
      simp only [dotProduct, ← Finset.sum_sub_distrib, ensembleAnomalyMatrix_apply, mul_sub]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [← Finset.mul_sum, sum_ensembleAnomalyMatrix_eq_zero hNpos zf u, mul_zero]
  refine ⟨hden, ?_⟩
  rw [ensembleMean_apply]
  dsimp only [eakfStateUpdate]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum_anom_x, hsum_anom_y, mul_zero, sub_zero, add_zero,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  field_simp [hNne]

private lemma ensembleCovarianceMatrix_mulVec_eq {N : ℕ} {ι : Type*} [Fintype ι]
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (x : ι) :
    (ensembleCovarianceMatrix zf).mulVec hObs x =
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N, (zf i x - ensembleMean zf x) *
        (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) := by
  have hyd : ∀ i : Fin N,
      dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf) =
        ∑ v : ι, hObs v * (zf i v - ensembleMean zf v) := fun i ↦ by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  have hsum_swap : ∑ i : Fin N, (zf i x - ensembleMean zf x) *
      (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) =
      ∑ v : ι, (∑ i : Fin N, (zf i x - ensembleMean zf x) * (zf i v - ensembleMean zf v)) *
        hObs v := by
    simp_rw [hyd, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_swap, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun v _ ↦ by rw [ensembleCovarianceMatrix_apply, mul_assoc]

private lemma dotProduct_ensembleCovarianceMatrix_mulVec_eq {N : ℕ} {ι : Type*} [Fintype ι]
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) :
    dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) =
      ((N : ℝ) - 1)⁻¹ * ∑ i : Fin N,
        (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) ^ 2 := by
  have hyd : ∀ i : Fin N,
      dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf) =
        ∑ u : ι, hObs u * (zf i u - ensembleMean zf u) := fun i ↦ by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  have hsum_swap :
      ∑ i : Fin N, (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) ^ 2 =
        ∑ u : ι, hObs u * ∑ i : Fin N, (zf i u - ensembleMean zf u) *
          (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) := by
    have hsq : ∀ i : Fin N,
        (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)) ^ 2 =
          ∑ u : ι, hObs u * ((zf i u - ensembleMean zf u) *
            (dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf))) := fun i ↦ by
      rw [sq, hyd i, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    simp_rw [hsq]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum_swap, Finset.mul_sum, dotProduct]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← mul_assoc, mul_comm (((N : ℝ) - 1)⁻¹), mul_assoc, ← ensembleCovarianceMatrix_mulVec_eq]

/-- **Exact EAKF posterior ensemble covariance theorem** (Anderson 2001; `2 ≤ N`, `0 < obsErrVar`):
the Bessel-corrected sample covariance matrix of `eakfStateUpdate zf hObs yObs obsErrVar` satisfies
the exact Kalman covariance update
$P^a_{x, w} = P^f_{x, w} - \frac{(P^f h)_x (P^f h)_w}{h^\top P^f h + r_o}$ for all state
coordinates $x, w \in \iota$ (including when $h^\top P^f h = 0$). -/
theorem ensembleCovarianceMatrix_eakfStateUpdate {N : ℕ} {ι : Type*} [Fintype ι] (hN : 2 ≤ N)
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs : ℝ) {obsErrVar : ℝ} (hr : 0 < obsErrVar)
    (x w : ι) :
    ensembleCovarianceMatrix (eakfStateUpdate zf hObs yObs obsErrVar) x w =
      ensembleCovarianceMatrix zf x w -
        ((ensembleCovarianceMatrix zf).mulVec hObs x *
          (ensembleCovarianceMatrix zf).mulVec hObs w) /
          (dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) + obsErrVar) := by
  set Pf := ensembleCovarianceMatrix zf
  set cVec := Pf.mulVec hObs
  set varY := dotProduct hObs cVec
  have hvarY_nn : 0 ≤ varY := dotProduct_ensembleCovarianceMatrix_nonneg hN zf hObs
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  set α := eakfObsFactor varY obsErrVar
  set g : ι → ℝ := fun u ↦ if varY = 0 then 0 else ((1 - α) / varY) * cVec u
  set yd : Fin N → ℝ := fun i ↦ dotProduct hObs (zf i) - dotProduct hObs (ensembleMean zf)
  have hanom : ∀ (u : ι) (i : Fin N),
      eakfStateUpdate zf hObs yObs obsErrVar i u -
        ensembleMean (eakfStateUpdate zf hObs yObs obsErrVar) u =
      ensembleAnomalyMatrix zf u i - g u * yd i := fun u i ↦ by
    rw [(ensembleMean_eakfStateUpdate hN zf hObs yObs hr u).2]
    dsimp only [eakfStateUpdate, Pf, cVec, varY, α, g, yd]
    rw [ensembleAnomalyMatrix_apply]; ring
  have hcross : ∀ u : ι, ((N : ℝ) - 1)⁻¹ *
      (∑ i : Fin N, (zf i u - ensembleMean zf u) * yd i) = cVec u :=
    fun u ↦ (ensembleCovarianceMatrix_mulVec_eq zf hObs u).symm
  have hvar_yd : ((N : ℝ) - 1)⁻¹ * (∑ i : Fin N, yd i ^ 2) = varY :=
    (dotProduct_ensembleCovarianceMatrix_mulVec_eq zf hObs).symm
  rw [ensembleCovarianceMatrix_apply]
  simp_rw [hanom x, hanom w, ensembleAnomalyMatrix_apply]
  have hexp : ∀ i : Fin N,
      ((zf i x - ensembleMean zf x) - g x * yd i) *
        ((zf i w - ensembleMean zf w) - g w * yd i) =
      (zf i x - ensembleMean zf x) * (zf i w - ensembleMean zf w) -
        g w * ((zf i x - ensembleMean zf x) * yd i) -
        g x * ((zf i w - ensembleMean zf w) * yd i) +
        (g x * g w) * yd i ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hpf_xw : ((N : ℝ) - 1)⁻¹ *
      (∑ i : Fin N, (zf i x - ensembleMean zf x) * (zf i w - ensembleMean zf w)) = Pf x w := by
    dsimp only [Pf]; rw [ensembleCovarianceMatrix_apply]
  have hc1 : ((N : ℝ) - 1)⁻¹ * (g w * ∑ i : Fin N, (zf i x - ensembleMean zf x) * yd i) =
      g w * cVec x := by rw [← mul_assoc, mul_comm (((N : ℝ) - 1)⁻¹), mul_assoc, hcross x]
  have hc2 : ((N : ℝ) - 1)⁻¹ * (g x * ∑ i : Fin N, (zf i w - ensembleMean zf w) * yd i) =
      g x * cVec w := by rw [← mul_assoc, mul_comm (((N : ℝ) - 1)⁻¹), mul_assoc, hcross w]
  have hc3 : ((N : ℝ) - 1)⁻¹ * (g x * g w * ∑ i : Fin N, yd i ^ 2) =
      g x * g w * varY := by rw [← mul_assoc, mul_comm (((N : ℝ) - 1)⁻¹), mul_assoc, hvar_yd]
  rw [mul_add, mul_sub, mul_sub, hpf_xw, hc1, hc2, hc3]
  by_cases hv0 : varY = 0
  · have hsum0 : ∑ i : Fin N, yd i ^ 2 = 0 :=
      (mul_eq_zero.mp (hv0 ▸ hvar_yd)).resolve_left (inv_ne_zero hN1_ne)
    have hyd0 : ∀ i : Fin N, yd i = 0 := fun i ↦
      sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i
        (Finset.mem_univ i))
    have hcs_x : cVec x = 0 := by rw [← hcross x]; simp [hyd0]
    simp [g, hv0, hcs_x]
  · have hα2 : α ^ 2 = obsErrVar / (varY + obsErrVar) := eakfObsFactor_sq hvarY_nn hr
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0, ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
    have hden_ne : varY + obsErrVar ≠ 0 := by linarith
    have h2 : 2 * (1 - α) - (1 - α) ^ 2 = 1 - α ^ 2 := by ring
    calc Pf x w - (1 - α) / varY * cVec w * cVec x -
            (1 - α) / varY * cVec x * cVec w +
            (1 - α) / varY * cVec x * ((1 - α) / varY * cVec w) * varY
        = Pf x w - ((1 - α ^ 2) / varY) * (cVec x * cVec w) := by
            rw [← h2]; field_simp [hv0]; ring
      _ = Pf x w - cVec x * cVec w / (varY + obsErrVar) := by
            rw [hα2]; congr 1; field_simp [hv0, hden_ne]; ring

/-- **Exact matrix-level Kalman covariance bridge**: for `2 ≤ N` and `0 < obsErrVar`, the sample
covariance matrix of `eakfStateUpdate zf hObs yObs obsErrVar` equals
`ProbabilityTheory.kalmanMeasUpdateCov` applied to the row observation matrix
$H = [h^\top]$ (`Unit × ι`), observation variance $R = [r_o]$ (`Unit × Unit`), and prior
ensemble covariance $P^f$. -/
theorem ensembleCovarianceMatrix_eakfStateUpdate_eq_kalmanMeasUpdateCov
    {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (hN : 2 ≤ N)
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs : ℝ) {obsErrVar : ℝ} (hr : 0 < obsErrVar) :
    ensembleCovarianceMatrix (eakfStateUpdate zf hObs yObs obsErrVar) =
      kalmanMeasUpdateCov (Matrix.of fun (_ : Unit) x ↦ hObs x)
        (Matrix.of fun _ _ ↦ obsErrVar) (ensembleCovarianceMatrix zf) := by
  set Pf := ensembleCovarianceMatrix zf
  set H : Matrix Unit ι ℝ := Matrix.of fun (_ : Unit) x ↦ hObs x
  set R : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ obsErrVar
  set S : Matrix Unit Unit ℝ := kalmanInnovCov H R Pf
  set cVec := Pf.mulVec hObs
  set varY := dotProduct hObs cVec
  have hPf_symm : Pf.IsSymm := isSymm_ensembleCovarianceMatrix zf
  have hPf_psd : Pf.PosSemidef := posSemidef_ensembleCovarianceMatrix hN zf
  have hR_pd : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext a b; rfl) fun v hv ↦ ?_
    have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun () ↦ h)
    simp only [R, star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply, Fintype.sum_unique]
    rw [show v () * (obsErrVar * v ()) = obsErrVar * (v () * v ()) by ring]
    exact mul_pos hr (mul_self_pos.mpr hv0)
  have hS_unit : IsUnit S := isUnit_kalmanInnovCov H hPf_psd hR_pd
  have hPfH : ∀ x : ι, (Pf * Hᵀ) x () = cVec x := fun x ↦ by
    simp [Pf, H, cVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hHPf : ∀ w : ι, (H * Pf) () w = cVec w := fun w ↦ by
    simp only [H, Matrix.mul_apply, Matrix.of_apply, cVec, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [hPf_symm.apply w u, mul_comm]
  have hS_entry : S () () = varY + obsErrVar := by
    simp only [S, kalmanInnovCov_def, Matrix.add_apply, R, Matrix.of_apply, Matrix.mul_apply,
      hHPf, H, Matrix.transpose_apply, varY, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  have hS_inv_entry : S⁻¹ () () = (varY + obsErrVar)⁻¹ := by
    have hmul1 : (S⁻¹ * S) () () = 1 := by
      rw [Matrix.nonsing_inv_mul S (S.isUnit_iff_isUnit_det.mp hS_unit), Matrix.one_apply_eq]
    rw [Matrix.mul_apply, Fintype.sum_unique, hS_entry] at hmul1
    exact eq_inv_of_mul_eq_one_left hmul1
  ext x w
  rw [ensembleCovarianceMatrix_eakfStateUpdate hN zf hObs yObs hr x w,
    kalmanMeasUpdateCov_eq_sub, kalmanFilterGain_def]
  change Pf x w - cVec x * cVec w / (varY + obsErrVar) =
    (Pf - Pf * Hᵀ * (H * Pf * Hᵀ + R)⁻¹ * H * Pf) x w
  rw [Matrix.sub_apply, sub_right_inj]
  have hS_eq : H * Pf * Hᵀ + R = S := rfl
  rw [hS_eq, Matrix.mul_assoc (Pf * Hᵀ * S⁻¹) H Pf, Matrix.mul_apply, Fintype.sum_unique,
    Matrix.mul_apply, Fintype.sum_unique, hPfH x, hS_inv_entry, hHPf w]
  ring

/-- **Scalar observation-space EAKF projection identity**: for `2 ≤ N` and `0 < obsErrVar`,
projecting the multivariate state-space EAKF update `eakfStateUpdate` along `hObs` recovers the
exact scalar Anderson (2001) EAKF observation-space update `eakfObsEnsembleUpdate` memberwise. -/
theorem dotProduct_hObs_eakfStateUpdate_eq_eakfObsEnsembleUpdate {N : ℕ} {ι : Type*} [Fintype ι]
    (hN : 2 ≤ N) (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs : ℝ) {obsErrVar : ℝ}
    (hr : 0 < obsErrVar) (i : Fin N) :
    dotProduct hObs (eakfStateUpdate zf hObs yObs obsErrVar i) =
      eakfObsEnsembleUpdate (fun j ↦ dotProduct hObs (zf j)) yObs obsErrVar i := by
  have hyBar : dotProduct hObs (ensembleMean zf) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, dotProduct hObs (zf j) := by
    simp only [dotProduct, ensembleMean_apply]; rw [Finset.mul_sum]
    have h1 : ∑ u : ι, hObs u * ((N : ℝ)⁻¹ * ∑ j : Fin N, zf j u) =
        ∑ u : ι, ∑ j : Fin N, (N : ℝ)⁻¹ * (hObs u * zf j u) :=
      Finset.sum_congr rfl fun u _ ↦ by simp_rw [Finset.mul_sum]; ring_nf
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hvarY : dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) =
      besselEnsembleVar (fun j ↦ dotProduct hObs (zf j)) := by
    rw [dotProduct_ensembleCovarianceMatrix_mulVec_eq, besselEnsembleVar_eq_sum, hyBar]
  set cVec := (ensembleCovarianceMatrix zf).mulVec hObs
  set varY := dotProduct hObs cVec
  set yBar := dotProduct hObs (ensembleMean zf)
  set α := eakfObsFactor varY obsErrVar
  have hdot_lin : ∀ c : ℝ,
      dotProduct hObs (fun x ↦ ensembleMean zf x + (cVec x / (varY + obsErrVar)) * (yObs - yBar) +
        ((zf i x - ensembleMean zf x) - c * cVec x * (dotProduct hObs (zf i) - yBar))) =
      yBar + ((yObs - yBar) / (varY + obsErrVar)) * varY + (dotProduct hObs (zf i) - yBar) -
        (c * (dotProduct hObs (zf i) - yBar)) * varY := fun c ↦ by
    have hpt : ∀ x : ι,
        hObs x * (ensembleMean zf x + (cVec x / (varY + obsErrVar)) * (yObs - yBar) +
          ((zf i x - ensembleMean zf x) - c * cVec x * (dotProduct hObs (zf i) - yBar))) =
        hObs x * ensembleMean zf x + ((yObs - yBar) / (varY + obsErrVar)) * (hObs x * cVec x) +
          (hObs x * zf i x - hObs x * ensembleMean zf x) -
          (c * (dotProduct hObs (zf i) - yBar)) * (hObs x * cVec x) := fun _ ↦ by ring
    rw [dotProduct, Finset.sum_congr rfl fun x _ ↦ hpt x]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [eakfObsEnsembleUpdate_def, ← hyBar, ← hvarY]
  dsimp only
  by_cases hv0 : varY = 0
  · have hfn : eakfStateUpdate zf hObs yObs obsErrVar i =
        fun x ↦ ensembleMean zf x + (cVec x / (varY + obsErrVar)) * (yObs - yBar) +
          ((zf i x - ensembleMean zf x) - 0 * cVec x * (dotProduct hObs (zf i) - yBar)) := by
      ext x; dsimp only [eakfStateUpdate]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hv0 h]; ring
    have hα1 : eakfObsFactor varY obsErrVar = 1 := by
      rw [hv0, eakfObsFactor_def, zero_add, div_self hr.ne', Real.sqrt_one]
    have hr_ne : obsErrVar ≠ 0 := hr.ne'
    rw [hfn, hdot_lin 0, hα1, hv0]; field_simp; ring
  · have hfn : eakfStateUpdate zf hObs yObs obsErrVar i =
        fun x ↦ ensembleMean zf x + (cVec x / (varY + obsErrVar)) * (yObs - yBar) +
          ((zf i x - ensembleMean zf x) -
            ((1 - α) / varY) * cVec x * (dotProduct hObs (zf i) - yBar)) := by
      ext x; dsimp only [eakfStateUpdate]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv0]
    have hden_ne : varY + obsErrVar ≠ 0 :=
      (add_pos_of_nonneg_of_pos (dotProduct_ensembleCovarianceMatrix_nonneg hN zf hObs) hr).ne'
    rw [hfn, hdot_lin ((1 - α) / varY)]; dsimp only [α]; field_simp; ring

/-- **Exact scalar observation-space posterior variance of `eakfStateUpdate`**: for `2 ≤ N` and
`0 < obsErrVar`, the Bessel-corrected ensemble variance of the projected observations
`i ↦ dotProduct hObs (eakfStateUpdate zf hObs yObs obsErrVar i)` equals
$\frac{r_o\,\sigma_{y,f}^2}{\sigma_{y,f}^2 + r_o}$. -/
theorem eakfStateUpdate_obs_var_eq {N : ℕ} {ι : Type*} [Fintype ι] (hN : 2 ≤ N)
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (yObs : ℝ) {obsErrVar : ℝ} (hr : 0 < obsErrVar) :
    besselEnsembleVar (fun i ↦ dotProduct hObs (eakfStateUpdate zf hObs yObs obsErrVar i)) =
      (obsErrVar * besselEnsembleVar (fun j ↦ dotProduct hObs (zf j))) /
        (besselEnsembleVar (fun j ↦ dotProduct hObs (zf j)) + obsErrVar) := by
  have hproj : (fun i ↦ dotProduct hObs (eakfStateUpdate zf hObs yObs obsErrVar i)) =
      eakfObsEnsembleUpdate (fun j ↦ dotProduct hObs (zf j)) yObs obsErrVar :=
    funext fun i ↦ dotProduct_hObs_eakfStateUpdate_eq_eakfObsEnsembleUpdate hN zf hObs yObs hr i
  rw [hproj, eakfObsEnsembleUpdate_var_eq hN _ yObs hr]

/-- **Zero-spread EAKF filter collapse**: if the observed coordinate `dotProduct hObs (zf i)` has
zero ensemble spread across `i`, then `eakfStateUpdate` leaves every state component—observed and
unobserved alike—completely unchanged (`eakfStateUpdate = zf`), ignoring the observation `yObs`
regardless of innovation size. -/
theorem eakfStateUpdate_collapse_of_const_obs {N : ℕ} {ι : Type*} [Fintype ι]
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) (c : ℝ)
    (hconst : ∀ i : Fin N, dotProduct hObs (zf i) = c) (yObs obsErrVar : ℝ) :
    eakfStateUpdate zf hObs yObs obsErrVar = zf := by
  by_cases hN0 : N = 0
  · subst hN0; ext i; exact Fin.elim0 i
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  have hyBar : dotProduct hObs (ensembleMean zf) = c := by
    have hsum : ∑ i : Fin N, dotProduct hObs (zf i) = (N : ℝ) * c := by simp [hconst]
    have hlin : dotProduct hObs (ensembleMean zf) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, dotProduct hObs (zf i) := by
      simp only [dotProduct, ensembleMean_apply]; rw [Finset.mul_sum]
      have h1 : ∑ u : ι, hObs u * ((N : ℝ)⁻¹ * ∑ i : Fin N, zf i u) =
          ∑ u : ι, ∑ i : Fin N, (N : ℝ)⁻¹ * (hObs u * zf i u) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← mul_assoc, mul_comm (hObs u), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hlin, hsum, inv_mul_cancel_left₀ hNne]
  have hcVec : ∀ x : ι, (ensembleCovarianceMatrix zf).mulVec hObs x = 0 := fun x ↦ by
    rw [ensembleCovarianceMatrix_mulVec_eq]; simp [hconst, hyBar]
  ext i x
  dsimp only [eakfStateUpdate]
  have hvar0 : dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) = 0 := by
    simp [dotProduct, hcVec]
  simp [hcVec, hvar0, hconst, hyBar]

/-- **Non-degenerate EAKF unobserved ocean-mode recovery witness**: on a 2-component state
`(floePos, oceanMode)` (`ι = Fin 2`) where only `floePos` (`hObs = ![1, 0]`) is observed, positive
forecast cross-covariance induced by ocean drag (`zf 0 = ![0, 0]`, `zf 1 = ![2, 1]`) enables EAKF
to shift the unobserved ocean mode (`x = 1`) strictly toward the truth and strictly reduce its
posterior uncertainty (`Pa 1 1 < Pf 1 1`). -/
theorem exists_eakf_ocean_recovery_witness :
    ∃ (zf : Fin 2 → Fin 2 → ℝ) (hObs : Fin 2 → ℝ),
      hObs 1 = 0 ∧
      ensembleMean (eakfStateUpdate zf hObs 3 1) 1 > ensembleMean zf 1 ∧
      ensembleCovarianceMatrix (eakfStateUpdate zf hObs 3 1) 1 1 <
        ensembleCovarianceMatrix zf 1 1 := by
  let zf : Fin 2 → Fin 2 → ℝ := fun i x ↦
    if i.1 = 0 then 0 else if x.1 = 0 then 2 else 1
  let hObs : Fin 2 → ℝ := fun x ↦ if x.1 = 0 then 1 else 0
  have hmean0 : ensembleMean zf 0 = 1 := by
    rw [ensembleMean_apply, Fin.sum_univ_two]; norm_num [zf]
  have hmean1 : ensembleMean zf 1 = 1 / 2 := by
    rw [ensembleMean_apply, Fin.sum_univ_two]; norm_num [zf]
  have hPf00 : ensembleCovarianceMatrix zf 0 0 = 2 := by
    rw [ensembleCovarianceMatrix_apply, hmean0, Fin.sum_univ_two]; norm_num [zf]
  have hPf10 : ensembleCovarianceMatrix zf 1 0 = 1 := by
    rw [ensembleCovarianceMatrix_apply, hmean1, hmean0, Fin.sum_univ_two]; norm_num [zf]
  have hmul0 : (ensembleCovarianceMatrix zf).mulVec hObs 0 = 2 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPf00]; norm_num [hObs]
  have hmul1 : (ensembleCovarianceMatrix zf).mulVec hObs 1 = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hPf10]; norm_num [hObs]
  have hvarY : dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) = 2 := by
    rw [dotProduct, Fin.sum_univ_two, hmul0]; norm_num [hObs]
  have hyBar : dotProduct hObs (ensembleMean zf) = 1 := by
    rw [dotProduct, Fin.sum_univ_two, hmean0]; norm_num [hObs]
  refine ⟨zf, hObs, rfl, ?_, ?_⟩
  · rw [(ensembleMean_eakfStateUpdate (by omega) zf hObs 3 one_pos 1).2, hmul1, hvarY, hyBar,
      hmean1]; norm_num
  · rw [ensembleCovarianceMatrix_eakfStateUpdate (by omega) zf hObs 3 one_pos 1 1, hmul1, hvarY]
    linarith

/-- **Coupled `DEMSystemState` EAKF ocean-recovery witness**: on a two-member coupled floe–ocean
ensemble `ens : Fin 2 → DEMSystemState 1 1` (dimension `demStateDim 1 2 = 8`) observed solely
through `partialObsPosXVec` (floe $x$-position, matching `(partialFloeObsOp le_rfl (ens i)).pos 0 0`
at `table2ObsPosNoiseStd ^ 2` error variance), positive floe–ocean forecast cross-covariance shifts
the unobserved ocean Fourier mode real part (coordinate `6`) strictly upward and strictly contracts
its posterior ensemble variance. -/
theorem exists_dem_eakf_ocean_recovery_witness :
    ∃ ens : Fin 2 → DEMSystemState 1 1,
      let zf : Fin 2 → Fin (demStateDim 1 (2 * 1)) → ℝ := fun i ↦ flattenDEMState 1 1 (ens i)
      let hObs := partialObsPosXVec 1 1 (0 : Fin 1)
      let rObs := table2ObsPosNoiseStd ^ 2
      let oceanIdx : Fin (demStateDim 1 (2 * 1)) := ⟨6, by simp [demStateDim_def]⟩
      (∀ i, dotProduct hObs (zf i) = (partialFloeObsOp le_rfl (ens i)).pos 0 0) ∧
      hObs oceanIdx = 0 ∧
      ensembleMean (eakfStateUpdate zf hObs 300 rObs) oceanIdx > ensembleMean zf oceanIdx ∧
      ensembleCovarianceMatrix (eakfStateUpdate zf hObs 300 rObs) oceanIdx oceanIdx <
        ensembleCovarianceMatrix zf oceanIdx oceanIdx := by
  let s₀ : DEMSystemState 1 1 :=
    { floes := fun _ ↦ ⟨!₂[0, 0], 0, !₂[0, 0], 0⟩, oceanModes := fun _ ↦ 0 }
  let s₁ : DEMSystemState 1 1 :=
    { floes := fun _ ↦ ⟨!₂[200, 0], 0, !₂[1 / 10, 0], 0⟩, oceanModes := fun _ ↦ (1 : ℂ) }
  let ens : Fin 2 → DEMSystemState 1 1 := fun i ↦ if i.1 = 0 then s₀ else s₁
  refine ⟨ens, ?_⟩
  intro zf hObs rObs oceanIdx
  have hbridge : ∀ i : Fin 2, dotProduct hObs (zf i) = (partialFloeObsOp le_rfl (ens i)).pos 0 0 :=
    fun i ↦ dotProduct_partialObsPosXVec_flattenDEMState le_rfl 0 (ens i)
  have hunobs : hObs oceanIdx = 0 := by simp [hObs, partialObsPosXVec_def, oceanIdx]
  let posIdx : Fin (demStateDim 1 (2 * 1)) := ⟨0, by simp [demStateDim_def]⟩
  have hz0_0 : zf 0 posIdx = 0 := by simp [zf, ens, s₀, posIdx, flattenDEMState_def]
  have hz1_0 : zf 1 posIdx = 200 := by simp [zf, ens, s₁, posIdx, flattenDEMState_def]
  have hz0_6 : zf 0 oceanIdx = 0 := by simp [zf, ens, s₀, oceanIdx, flattenDEMState_def]
  have hz1_6 : zf 1 oceanIdx = 1 := by simp [zf, ens, s₁, oceanIdx, flattenDEMState_def]
  have hmean0 : ensembleMean zf posIdx = 100 := by
    rw [ensembleMean_apply, Fin.sum_univ_two, hz0_0, hz1_0]; norm_num
  have hmean6 : ensembleMean zf oceanIdx = 1 / 2 := by
    rw [ensembleMean_apply, Fin.sum_univ_two, hz0_6, hz1_6]; norm_num
  have hPf00 : ensembleCovarianceMatrix zf posIdx posIdx = 20000 := by
    rw [ensembleCovarianceMatrix_apply, hmean0, Fin.sum_univ_two, hz0_0, hz1_0]; norm_num
  have hPf60 : ensembleCovarianceMatrix zf oceanIdx posIdx = 100 := by
    rw [ensembleCovarianceMatrix_apply, hmean6, hmean0, Fin.sum_univ_two,
      hz0_6, hz0_0, hz1_6, hz1_0]; norm_num
  have hsum_single : ∀ f : Fin (demStateDim 1 (2 * 1)) → ℝ,
      (∑ u, f u * hObs u) = f posIdx := fun f ↦ by
    rw [Finset.sum_eq_single posIdx]
    · simp [hObs, partialObsPosXVec_def, posIdx]
    · intro u _ hne
      have hu : u.1 ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
      simp [hObs, partialObsPosXVec_def, hu]
    · intro hnot; exact absurd (Finset.mem_univ posIdx) hnot
  have hsum_single_left : ∀ f : Fin (demStateDim 1 (2 * 1)) → ℝ,
      (∑ u, hObs u * f u) = f posIdx := fun f ↦ by
    simp_rw [mul_comm (hObs _)]; exact hsum_single f
  have hmul0 : (ensembleCovarianceMatrix zf).mulVec hObs posIdx = 20000 := by
    rw [Matrix.mulVec, dotProduct, hsum_single, hPf00]
  have hmul6 : (ensembleCovarianceMatrix zf).mulVec hObs oceanIdx = 100 := by
    rw [Matrix.mulVec, dotProduct, hsum_single, hPf60]
  have hvarY : dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) = 20000 := by
    rw [dotProduct, hsum_single_left, hmul0]
  have hyBar : dotProduct hObs (ensembleMean zf) = 100 := by
    rw [dotProduct, hsum_single_left, hmean0]
  have hrObs_eq : rObs = 6400 := by dsimp only [rObs]; rw [table2ObsPosNoiseStd_def]; norm_num
  have hrObs_pos : 0 < rObs := by rw [hrObs_eq]; norm_num
  refine ⟨hbridge, hunobs, ?_, ?_⟩
  · rw [(ensembleMean_eakfStateUpdate (by omega) zf hObs 300 hrObs_pos oceanIdx).2, hmul6, hvarY,
      hyBar, hmean6, hrObs_eq]; norm_num
  · rw [ensembleCovarianceMatrix_eakfStateUpdate (by omega) zf hObs 300 hrObs_pos oceanIdx oceanIdx,
      hmul6, hvarY, hrObs_eq]; linarith

/-- Scalar Kalman observation weight
$w(\sigma_y^2, r_o) = \frac{\sigma_y^2}{\sigma_y^2 + r_o} \in [0, 1)$, measuring the fraction of
the observation innovation $y^o - h^\top \bar{z}^f$ assimilated into the EAKF posterior mean. -/
noncomputable def kalmanGainWeight (varY obsErrVar : ℝ) : ℝ :=
  varY / (varY + obsErrVar)

theorem kalmanGainWeight_def (varY obsErrVar : ℝ) :
    kalmanGainWeight varY obsErrVar = varY / (varY + obsErrVar) := rfl

theorem kalmanGainWeight_nonneg {varY obsErrVar : ℝ} (hv : 0 ≤ varY) (hr : 0 < obsErrVar) :
    0 ≤ kalmanGainWeight varY obsErrVar :=
  div_nonneg hv (by linarith)

theorem kalmanGainWeight_lt_one {varY obsErrVar : ℝ} (hv : 0 ≤ varY) (hr : 0 < obsErrVar) :
    kalmanGainWeight varY obsErrVar < 1 := by
  rw [kalmanGainWeight_def, div_lt_one (by linarith)]
  linarith

/-- Strict monotonicity of `kalmanGainWeight` in the prior observation variance `varY`:
under-dispersed ensembles (`v₁ < v₂`) strictly under-weight observations relative to inflated
ensembles. -/
theorem kalmanGainWeight_lt_of_lt {v₁ v₂ r : ℝ} (hv₁ : 0 ≤ v₁) (hlt : v₁ < v₂) (hr : 0 < r) :
    kalmanGainWeight v₁ r < kalmanGainWeight v₂ r := by
  have hd₁ : 0 < v₁ + r := by linarith
  have hd₂ : 0 < v₂ + r := by linarith
  rw [kalmanGainWeight_def, kalmanGainWeight_def, div_lt_div_iff₀ hd₁ hd₂]
  nlinarith

/-- Exact quadratic scaling of the projected prior observation variance under multiplicative
ensemble inflation `ProbabilityTheory.inflateEnsemble γ zf`. -/
theorem dotProduct_hObs_ensembleCovarianceMatrix_inflateEnsemble {N : ℕ} {ι : Type*} [Fintype ι]
    (hN : 0 < N) (γ : ℝ) (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) :
    dotProduct hObs ((ensembleCovarianceMatrix (inflateEnsemble γ zf)).mulVec hObs) =
      γ ^ 2 * dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) := by
  rw [ensembleCovarianceMatrix_inflateEnsemble hN γ zf, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]

/-- **EAKF inflation spread-restoration and Kalman weight monotonicity bridge**: inflating a prior
ensemble `zf` by `γ > 1` (`ProbabilityTheory.inflateEnsemble γ zf`) scales the projected
observation variance by `γ ^ 2` and strictly increases `kalmanGainWeight` whenever the prior
observation variance is strictly positive, counteracting bare-truncation under-dispersion. -/
theorem eakfStateUpdate_inflateEnsemble_obsVar {N : ℕ} {ι : Type*} [Fintype ι] (hN : 2 ≤ N)
    (zf : Fin N → ι → ℝ) (hObs : ι → ℝ) {γ obsErrVar : ℝ} (hγ : 1 < γ) (hr : 0 < obsErrVar)
    (hpos : 0 < dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs)) :
    dotProduct hObs ((ensembleCovarianceMatrix (inflateEnsemble γ zf)).mulVec hObs) =
      γ ^ 2 * dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs) ∧
    kalmanGainWeight (dotProduct hObs ((ensembleCovarianceMatrix zf).mulVec hObs)) obsErrVar <
      kalmanGainWeight
        (dotProduct hObs ((ensembleCovarianceMatrix (inflateEnsemble γ zf)).mulVec hObs))
        obsErrVar := by
  have hNpos : 0 < N := by omega
  refine ⟨dotProduct_hObs_ensembleCovarianceMatrix_inflateEnsemble hNpos γ zf hObs, ?_⟩
  exact kalmanGainWeight_lt_of_lt hpos.le
    (lt_dotProduct_ensembleCovarianceMatrix_inflateEnsemble hNpos hγ zf hpos) hr

end AndersonEAKF

/-! ### 2. DA Skill Scores: RMSE and Pattern Correlation Coefficient (`\eqref{rmsepcc}`) -/

section SkillScores

open PaperLib.Statistics

variable {κ : Type*} [Fintype κ]

/-- Root-mean-square error $\mathrm{RMSE}(\tilde{\xi}, \xi) =
\sqrt{\frac{1}{n} \sum_{j=1}^n (\tilde{\xi}_j - \xi_j)^2}$. -/
noncomputable def daRMSE (assim truth : κ → ℝ) : ℝ :=
  sampleRMSE Finset.univ (fun j ↦ assim j - truth j)

theorem daRMSE_def (assim truth : κ → ℝ) :
    daRMSE assim truth = sampleRMSE Finset.univ (fun j ↦ assim j - truth j) := rfl

theorem daRMSE_nonneg (assim truth : κ → ℝ) : 0 ≤ daRMSE assim truth :=
  sampleRMSE_nonneg _ _

theorem daRMSE_comm (assim truth : κ → ℝ) : daRMSE assim truth = daRMSE truth assim := by
  rw [daRMSE_def, daRMSE_def, sampleRMSE_def]
  dsimp only
  congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring

@[simp]
theorem daRMSE_self (truth : κ → ℝ) : daRMSE truth truth = 0 := by
  rw [daRMSE_def, sampleRMSE_def]; simp

/-- Exact vanishing characterization of `daRMSE` on nonempty evaluation grids. -/
theorem daRMSE_eq_zero_iff [Nonempty κ] (assim truth : κ → ℝ) :
    daRMSE assim truth = 0 ↔ assim = truth := by
  rw [daRMSE_def, sampleRMSE_zero_iff Finset.univ_nonempty]
  simp [funext_iff, sub_eq_zero]

/-- Pattern correlation coefficient $\mathrm{PCC}(\tilde{\xi}, \xi)$ defined via
`ProbabilityTheory.empiricalCorrelation`. -/
noncomputable def daPCC (assim truth : κ → ℝ) : ℝ :=
  empiricalCorrelation assim truth

theorem daPCC_def (assim truth : κ → ℝ) :
    daPCC assim truth = empiricalCorrelation assim truth := rfl

/-- Exact algebraic equivalence between `daPCC` and the centered sum formula for non-constant
signals (`0 < sampleVariance assim`, `0 < sampleVariance truth`), with strictly positive
denominator. -/
theorem daPCC_eq_formula {assim truth : κ → ℝ} (ha : 0 < sampleVariance assim)
    (ht : 0 < sampleVariance truth) :
    0 < Real.sqrt (∑ j : κ, (assim j - sampleMean assim) ^ 2) *
        Real.sqrt (∑ j : κ, (truth j - sampleMean truth) ^ 2) ∧
      daPCC assim truth =
        (∑ j : κ, (assim j - sampleMean assim) * (truth j - sampleMean truth)) /
          (Real.sqrt (∑ j : κ, (assim j - sampleMean assim) ^ 2) *
            Real.sqrt (∑ j : κ, (truth j - sampleMean truth) ^ 2)) := by
  have : Nonempty κ := nonempty_of_sampleVariance_pos ha
  have hn_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha_sum : 0 < ∑ j : κ, (assim j - sampleMean assim) ^ 2 :=
    (div_pos_iff_of_pos_right hn_pos).mp
      (by simpa [sampleVariance_def, sampleCentralMoment_def] using ha)
  have ht_sum : 0 < ∑ j : κ, (truth j - sampleMean truth) ^ 2 :=
    (div_pos_iff_of_pos_right hn_pos).mp
      (by simpa [sampleVariance_def, sampleCentralMoment_def] using ht)
  refine ⟨mul_pos (Real.sqrt_pos.mpr ha_sum) (Real.sqrt_pos.mpr ht_sum), ?_⟩
  rw [daPCC_def, empiricalCorrelation_def, sampleCovariance_def, sampleStdDev_def, sampleStdDev_def,
    sampleVariance_def, sampleCentralMoment_def, sampleVariance_def, sampleCentralMoment_def,
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    div_mul_div_comm, ← sq (Real.sqrt (Fintype.card κ : ℝ)), Real.sq_sqrt hn_pos.le,
    div_div_div_cancel_right₀ hn_pos.ne']

/-- Unconditional Cauchy–Schwarz bound $|\mathrm{PCC}| \le 1$. -/
theorem abs_daPCC_le_one (assim truth : κ → ℝ) : |daPCC assim truth| ≤ 1 :=
  abs_empiricalCorrelation_le_one assim truth

/-- Perfect assimilation (`assim = truth`) with positive signal variance achieves `daRMSE = 0` and
`daPCC = 1`. -/
theorem daSkill_self {truth : κ → ℝ} (hvar : 0 < sampleVariance truth) :
    daRMSE truth truth = 0 ∧ daPCC truth truth = 1 :=
  ⟨daRMSE_self truth, empiricalCorrelation_self hvar⟩

/-- Exact link between centered RMSE (anomaly error) and PCC: when `assim` and `truth` have zero
mean bias (`sampleMean assim = sampleMean truth`) and positive variances,
$\mathrm{RMSE}^2 = \sigma(\tilde{\xi})^2 + \sigma(\xi)^2 -
2\,\mathrm{PCC}\,\sigma(\tilde{\xi})\,\sigma(\xi)$. -/
theorem daRMSE_sq_eq_of_eq_mean {assim truth : κ → ℝ}
    (hmean : sampleMean assim = sampleMean truth)
    (ha : 0 < sampleVariance assim) (ht : 0 < sampleVariance truth) :
    daRMSE assim truth ^ 2 =
      sampleStdDev assim ^ 2 + sampleStdDev truth ^ 2 -
        2 * daPCC assim truth * sampleStdDev assim * sampleStdDev truth := by
  have hdiff_mean : sampleMean (fun j ↦ assim j - truth j) = 0 := by
    rw [sampleMean_apply, Finset.sum_sub_distrib, sub_div, ← sampleMean_apply, ← sampleMean_apply,
      hmean, sub_self]
  have hrmse_var : daRMSE assim truth ^ 2 = sampleVariance (fun j ↦ assim j - truth j) := by
    rw [daRMSE_def, sampleRMSE_sq, Finset.card_univ, sampleVariance_def, sampleCentralMoment_def,
      hdiff_mean]
    simp only [sub_zero]
  rw [hrmse_var, sampleVariance_sub_eq_correlation ha ht, daPCC_def]

end SkillScores

/-! ### 3. Numerical Experiment Configurations & Dimension Reduction -/

/-- Exact state-space dimensions and floe counts for benchmark Lagrangian DA configurations:
`L = 18` with `8` GB ocean modes (`D^o = 16`, sweeps `L₀ ≤ 18` and `L ∈ {6, 12, 36}`) and
`L = 72` with `242` truth modes (`D^o = 484`) vs. `L₀ = 24` with `80` GB forecast modes
(`D^o = 160`). -/
theorem section5_experiment_dims :
    demStateDim 18 16 = 124 ∧ demStateDim 6 16 = 52 ∧ demStateDim 36 16 = 232 ∧
      demStateDim 12 16 = 88 ∧ demStateDim 72 484 = 916 ∧ demStateDim 24 160 = 304 ∧
      (∀ L₀ : ℕ, L₀ ≤ 18 → demStateDim L₀ 16 ≤ demStateDim 18 16) := by
  simp only [demStateDim_def]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun L₀ hle ↦ by omega⟩

end Papers.arxiv_2105_13569

end
