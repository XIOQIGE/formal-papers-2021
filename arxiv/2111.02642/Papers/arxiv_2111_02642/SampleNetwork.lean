module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02642.Problems
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# Non-Degenerate Two-Antenna, Two-Element Network Instantiation

Concrete $M = 2, N = 2$ non-degenerate STAR-RIS assisted uplink NOMA network instantiation
witnessing joint feasibility and strictly positive secrecy capacity for the full-CSI problem, and
joint feasibility with circularly symmetric complex Gaussian eavesdropper statistics
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$ for the statistical-CSI problem.

## Main declarations

- `Papers.arxiv_2111_02642.sampleSurface`, `Papers.arxiv_2111_02642.sampleChannel`,
  `Papers.arxiv_2111_02642.sampleBeamformer`: concrete $2$-element STAR-RIS surface, invertible
  $2 \times 2$ complex channel, and unit-norm $2$-antenna receive beamformer.
- `Papers.arxiv_2111_02642.sampleFullProblem`, `Papers.arxiv_2111_02642.sampleCandidate`,
  `Papers.arxiv_2111_02642.sampleStatProblem`: concrete full-CSI and statistical-CSI instances.
- `Papers.arxiv_2111_02642.sampleCandidate_isFullCsiFeasible`,
  `Papers.arxiv_2111_02642.sampleCandidate_minSecrecyCapacity_pos`,
  `Papers.arxiv_2111_02642.sampleCandidate_isStatCsiFeasible`,
  `Papers.arxiv_2111_02642.sampleStatProblem_sop_bounds`: joint-satisfiability and non-vacuity
  theorems on the intended domain.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section II-A, Section II-B, and Section IV-A (`STAR_NOMA_PLS_arxiv.tex:166-205, 543-548`):
  non-degenerate multi-antenna, multi-element instantiation of `(8)` and `(10)` under
  $\tilde{\mathbf{h}}_{\mathrm{E},\mathrm{S}} \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_N)$.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-- Concrete $2$-element energy-splitting STAR-RIS configuration with unequal positive splitting
ratios and distinct transmission/reflection phase shifts. -/
def sampleSurface : StarRisSurface 2 where
  betaT := ![1 / 4, 1 / 4]
  betaR := ![9 / 16, 1 / 4]
  thetaT := ![0, Real.pi / 2]
  thetaR := ![Real.pi, Real.pi / 2]
  betaT_nonneg := fun n ↦ by fin_cases n <;> norm_num
  betaR_nonneg := fun n ↦ by fin_cases n <;> norm_num
  energy_conservation := fun n ↦ by fin_cases n <;> norm_num
  thetaT_nonneg := fun n ↦ by
    fin_cases n
    · simp
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      positivity
  thetaT_le_two_pi := fun n ↦ by
    fin_cases n
    · simp [Real.two_pi_pos.le]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [Real.pi_pos]
  thetaR_nonneg := fun n ↦ by
    fin_cases n <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
      positivity
  thetaR_le_two_pi := fun n ↦ by
    fin_cases n
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      linarith [Real.pi_pos]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linarith [Real.pi_pos]

@[simp] theorem sampleSurface_betaT : sampleSurface.betaT = ![1 / 4, 1 / 4] := by rfl
@[simp] theorem sampleSurface_betaR : sampleSurface.betaR = ![9 / 16, 1 / 4] := by rfl
@[simp] theorem sampleSurface_thetaT : sampleSurface.thetaT = ![0, Real.pi / 2] := by rfl
@[simp] theorem sampleSurface_thetaR : sampleSurface.thetaR = ![Real.pi, Real.pi / 2] := by rfl

/-- First transmission coefficient of `sampleSurface` equals $1/2$. -/
theorem sampleSurface_vecT_zero : sampleSurface.vecT 0 = (1 / 2 : ℂ) := by
  rw [StarRisSurface.vecT_apply]
  simp only [sampleSurface_betaT, sampleSurface_thetaT, Matrix.cons_val_zero,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Second transmission coefficient of `sampleSurface` equals $j / 2$. -/
theorem sampleSurface_vecT_one : sampleSurface.vecT 1 = (1 / 2 : ℂ) * Complex.I := by
  rw [StarRisSurface.vecT_apply]
  simp only [sampleSurface_betaT, sampleSurface_thetaT, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_comm Complex.I]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Complex.exp_pi_div_two_mul_I]
  norm_num

/-- First reflection coefficient of `sampleSurface` equals $-3/4$. -/
theorem sampleSurface_vecR_zero : sampleSurface.vecR 0 = (-3 / 4 : ℂ) := by
  rw [StarRisSurface.vecR_apply]
  simp only [sampleSurface_betaR, sampleSurface_thetaR, Matrix.cons_val_zero]
  rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
    mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num

/-- Second reflection coefficient of `sampleSurface` equals $j / 2$. -/
theorem sampleSurface_vecR_one : sampleSurface.vecR 1 = (1 / 2 : ℂ) * Complex.I := by
  rw [StarRisSurface.vecR_apply]
  simp only [sampleSurface_betaR, sampleSurface_thetaR, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num), mul_comm Complex.I]
  simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [Complex.exp_pi_div_two_mul_I]
  norm_num

/-- Concrete $2 \times 2$ STAR-RIS uplink NOMA channel realization with invertible complex BS–RIS
matrix, linearly independent legitimate user channels, and weaker eavesdropper channel. -/
def sampleChannel : StarRisChannel 2 2 where
  G := Matrix.of ![![4, -3 * Complex.I], ![1, -2 * Complex.I]]
  hI := ![2, -2 * Complex.I]
  hO := ![-4 / 3, 2 * Complex.I]
  hE := ![1 / 2, 1 / 4]
  noiseVar := 1
  noiseVar_pos := one_pos

@[simp] theorem sampleChannel_G :
    sampleChannel.G = Matrix.of ![![4, -3 * Complex.I], ![1, -2 * Complex.I]] := by rfl
@[simp] theorem sampleChannel_hI : sampleChannel.hI = ![2, -2 * Complex.I] := by rfl
@[simp] theorem sampleChannel_hO : sampleChannel.hO = ![-4 / 3, 2 * Complex.I] := by rfl
@[simp] theorem sampleChannel_hE : sampleChannel.hE = ![1 / 2, 1 / 4] := by rfl
@[simp] theorem sampleChannel_noiseVar : sampleChannel.noiseVar = 1 := by rfl

/-- Concrete unit-norm $2$-antenna base-station receive beamformer $\mathbf{w} = [3/5, 4j/5]^T$. -/
def sampleBeamformer : ReceiveBeamformer 2 where
  vec := ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I]
  normSq_eq_one := by rw [Fin.sum_univ_two]; norm_num [Complex.normSq_apply]

@[simp] theorem sampleBeamformer_vec :
    sampleBeamformer.vec = ![(3 / 5 : ℂ), (4 / 5 : ℂ) * Complex.I] := by rfl

/-- Exact indoor legitimate channel gain on `sampleChannel`, `sampleSurface`, `sampleBeamformer`. -/
theorem sample_legGainI : legGainI sampleChannel sampleSurface sampleBeamformer = 49 := by
  rw [legGainI_def, effChannelI_def]
  have hinner : star sampleBeamformer.vec ⬝ᵥ
      (sampleChannel.Gᴴ *ᵥ (sampleSurface.matT *ᵥ sampleChannel.hI)) = (7 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      StarRisSurface.matT_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sampleSurface_vecT_zero, sampleSurface_vecT_one, sampleChannel_G, sampleChannel_hI,
      sampleBeamformer_vec]
    norm_num; ring_nf; simp [Complex.I_sq]; norm_num
  rw [hinner]; norm_num

/-- Exact outdoor legitimate channel gain on `sampleChannel`, `sampleSurface`,
`sampleBeamformer`. -/
theorem sample_legGainO :
    legGainO sampleChannel sampleSurface sampleBeamformer = 169 / 25 := by
  rw [legGainO_def, effChannelO_def]
  have hinner : star sampleBeamformer.vec ⬝ᵥ
      (sampleChannel.Gᴴ *ᵥ (sampleSurface.matR *ᵥ sampleChannel.hO)) = (13 / 5 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      StarRisSurface.matR_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sampleSurface_vecR_zero, sampleSurface_vecR_one, sampleChannel_G, sampleChannel_hO,
      sampleBeamformer_vec]
    norm_num; ring_nf; simp [Complex.I_sq]; norm_num
  rw [hinner]; norm_num

/-- Exact indoor wiretap channel gain on `sampleChannel`, `sampleSurface`. -/
theorem sample_eveGainI : eveGainI sampleChannel sampleSurface = 9 / 16 := by
  rw [eveGainI_def, eveChannelI_def]
  have hinner :
      star sampleChannel.hE ⬝ᵥ (sampleSurface.matT *ᵥ sampleChannel.hI) = (3 / 4 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, StarRisSurface.matT_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sampleSurface_vecT_zero, sampleSurface_vecT_one, sampleChannel_hE, sampleChannel_hI]
    norm_num; ring_nf; simp [Complex.I_sq]; norm_num
  rw [hinner]; norm_num

/-- Exact outdoor wiretap channel gain on `sampleChannel`, `sampleSurface`. -/
theorem sample_eveGainO : eveGainO sampleChannel sampleSurface = 1 / 16 := by
  rw [eveGainO_def, eveChannelO_def]
  have hinner :
      star sampleChannel.hE ⬝ᵥ (sampleSurface.matR *ᵥ sampleChannel.hO) = (1 / 4 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, StarRisSurface.matR_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      sampleSurface_vecR_zero, sampleSurface_vecR_one, sampleChannel_hE, sampleChannel_hO]
    norm_num; ring_nf; simp [Complex.I_sq]; norm_num
  rw [hinner]; norm_num

/-- Concrete full-CSI secrecy capacity maximization problem on `sampleChannel`. -/
def sampleFullProblem : FullCsiProblem 2 2 where
  channel := sampleChannel
  pIMax := 2
  pOMax := 2
  pIMax_pos := by norm_num
  pOMax_pos := by norm_num

@[simp] theorem sampleFullProblem_channel : sampleFullProblem.channel = sampleChannel := by rfl
@[simp] theorem sampleFullProblem_pIMax : sampleFullProblem.pIMax = 2 := by rfl
@[simp] theorem sampleFullProblem_pOMax : sampleFullProblem.pOMax = 2 := by rfl

/-- Concrete candidate solution with $P_{\mathrm{I}} = 1, P_{\mathrm{O}} = 1$, `sampleSurface`, and
`sampleBeamformer`. -/
def sampleCandidate : FullCsiCandidate 2 2 where
  pI := 1
  pO := 1
  surface := sampleSurface
  beamformer := sampleBeamformer

@[simp] theorem sampleCandidate_pI : sampleCandidate.pI = 1 := by rfl
@[simp] theorem sampleCandidate_pO : sampleCandidate.pO = 1 := by rfl
@[simp] theorem sampleCandidate_surface : sampleCandidate.surface = sampleSurface := by rfl
@[simp] theorem sampleCandidate_beamformer : sampleCandidate.beamformer = sampleBeamformer := by rfl

/-- Concrete statistical-CSI SOP minimization problem with standard circularly symmetric complex
Gaussian eavesdropper channel distribution $\mathcal{CN}(\mathbf{0}, \mathbf{I}_2)$. -/
def sampleStatProblem : StatCsiProblem 2 2 where
  G := sampleChannel.G
  hTildeI := sampleChannel.hI
  hTildeO := sampleChannel.hO
  pathLossE := 1
  pathLossI := 1
  pathLossO := 1
  noiseVar := 1
  pIMax := 2
  pOMax := 2
  rcI := 2
  rcO := 2
  rsI := 1
  rsO := 1
  eveMeasure := TauCeti.Probability.properComplexGaussianMeasure 0 1
  pathLossE_pos := one_pos
  pathLossI_pos := one_pos
  pathLossO_pos := one_pos
  noiseVar_pos := one_pos
  pIMax_pos := by norm_num
  pOMax_pos := by norm_num
  rsI_nonneg := zero_le_one
  rsI_lt_rcI := one_lt_two
  rsO_nonneg := zero_le_one
  rsO_lt_rcO := one_lt_two
  isProb := TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure 0 1

@[simp] theorem sampleStatProblem_G : sampleStatProblem.G = sampleChannel.G := by rfl
@[simp] theorem sampleStatProblem_hTildeI : sampleStatProblem.hTildeI = sampleChannel.hI := by rfl
@[simp] theorem sampleStatProblem_hTildeO : sampleStatProblem.hTildeO = sampleChannel.hO := by rfl
@[simp] theorem sampleStatProblem_pathLossE : sampleStatProblem.pathLossE = 1 := by rfl
@[simp] theorem sampleStatProblem_pathLossI : sampleStatProblem.pathLossI = 1 := by rfl
@[simp] theorem sampleStatProblem_pathLossO : sampleStatProblem.pathLossO = 1 := by rfl
@[simp] theorem sampleStatProblem_noiseVar : sampleStatProblem.noiseVar = 1 := by rfl
@[simp] theorem sampleStatProblem_pIMax : sampleStatProblem.pIMax = 2 := by rfl
@[simp] theorem sampleStatProblem_pOMax : sampleStatProblem.pOMax = 2 := by rfl
@[simp] theorem sampleStatProblem_rcI : sampleStatProblem.rcI = 2 := by rfl
@[simp] theorem sampleStatProblem_rcO : sampleStatProblem.rcO = 2 := by rfl
@[simp] theorem sampleStatProblem_rsI : sampleStatProblem.rsI = 1 := by rfl
@[simp] theorem sampleStatProblem_rsO : sampleStatProblem.rsO = 1 := by rfl
@[simp] theorem sampleStatProblem_eveMeasure :
    sampleStatProblem.eveMeasure = TauCeti.Probability.properComplexGaussianMeasure 0 1 := by rfl

private lemma sampleStatProblem_legChannel_zero : sampleStatProblem.legChannel 0 =
    ⟨sampleChannel.G, sampleChannel.hI, sampleChannel.hO, 0, 1, one_pos⟩ := by
  ext <;> simp [StatCsiProblem.legChannel_def]

/-- Exact indoor legitimate channel gain on `sampleStatProblem.legChannel 0`. -/
theorem sampleStatProblem_legGainI :
    legGainI (sampleStatProblem.legChannel 0) sampleSurface sampleBeamformer = 49 := by
  simpa [legGainI_def, effChannelI_def, sampleStatProblem_legChannel_zero] using sample_legGainI

/-- Exact outdoor legitimate channel gain on `sampleStatProblem.legChannel 0`. -/
theorem sampleStatProblem_legGainO :
    legGainO (sampleStatProblem.legChannel 0) sampleSurface sampleBeamformer = 169 / 25 := by
  simpa [legGainO_def, effChannelO_def, sampleStatProblem_legChannel_zero] using sample_legGainO

private lemma two_le_channelCapacity_of_three_le {γ : ℝ} (hγ : 3 ≤ γ) :
    2 ≤ channelCapacity γ := by
  rw [channelCapacity_def]
  have hle : Real.logb 2 ((2 : ℝ) ^ (2 : ℝ)) ≤ Real.logb 2 (1 + γ) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hle

/-- Joint feasibility of `sampleCandidate` for the full-CSI problem under the indoor-first SIC
decoding order. -/
theorem sampleCandidate_isFullCsiFeasible :
    IsFullCsiFeasible sampleFullProblem .indoorFirst sampleCandidate := by
  rw [isFullCsiFeasible_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [isSicFeasible_indoorFirst]
  simp only [sampleCandidate_pI, sampleCandidate_pO, sampleCandidate_surface,
    sampleCandidate_beamformer, sampleFullProblem_channel, sample_legGainI, sample_legGainO]
  norm_num

/-- Strict positivity of the minimum secrecy capacity achieved by `sampleCandidate` on
`sampleChannel`. -/
theorem sampleCandidate_minSecrecyCapacity_pos :
    0 < minSecrecyCapacity sampleChannel sampleSurface sampleBeamformer .indoorFirst
      sampleCandidate.pI sampleCandidate.pO := by
  rw [minSecrecyCapacity_def, secrecyCapacityI_def, secrecyCapacityO_def, lt_min_iff]
  have hsinrI : sinrI sampleChannel sampleSurface sampleBeamformer .indoorFirst
      sampleCandidate.pI sampleCandidate.pO = 1225 / 194 := by
    rw [sinrI_indoorFirst, sample_legGainI, sample_legGainO]
    norm_num
  have heveI : eveSnrI sampleChannel sampleSurface sampleCandidate.pI = 9 / 16 := by
    rw [eveSnrI_def, sample_eveGainI]; norm_num
  have hsinrO : sinrO sampleChannel sampleSurface sampleBeamformer .indoorFirst
      sampleCandidate.pI sampleCandidate.pO = 169 / 25 := by
    rw [sinrO_indoorFirst, sample_legGainO]; norm_num
  have heveO : eveSnrO sampleChannel sampleSurface sampleCandidate.pO = 1 / 16 := by
    rw [eveSnrO_def, sample_eveGainO]; norm_num
  exact ⟨hsinrI ▸ heveI ▸ secrecyCapacity_pos_of_lt (by norm_num) (by norm_num),
    hsinrO ▸ heveO ▸ secrecyCapacity_pos_of_lt (by norm_num) (by norm_num)⟩

/-- Joint feasibility of `sampleCandidate` for the statistical-CSI SOP minimization problem
`sampleStatProblem` under the indoor-first SIC decoding order. -/
theorem sampleCandidate_isStatCsiFeasible :
    IsStatCsiFeasible sampleStatProblem .indoorFirst sampleCandidate := by
  rw [isStatCsiFeasible_def]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [sampleCandidate_surface, sampleCandidate_beamformer, isSicFeasible_indoorFirst,
      sampleStatProblem_legGainI, sampleStatProblem_legGainO]
    norm_num
  · rw [sampleCandidate_surface, sampleCandidate_beamformer, sinrI_indoorFirst,
      sampleStatProblem_legGainI, sampleStatProblem_legGainO, StatCsiProblem.legChannel_noiseVar,
      sampleStatProblem_noiseVar, sampleStatProblem_rcI]
    exact two_le_channelCapacity_of_three_le (by norm_num)
  · rw [sampleCandidate_surface, sampleCandidate_beamformer, sinrO_indoorFirst,
      sampleStatProblem_legGainO, StatCsiProblem.legChannel_noiseVar, sampleStatProblem_noiseVar,
      sampleStatProblem_rcO]
    exact two_le_channelCapacity_of_three_le (by norm_num)

/-- Unit-interval probability bounds $0 \le P_{\mathrm{SOP},\mathrm{I}} \le 1$ and
$0 \le P_{\mathrm{SOP},\mathrm{O}} \le 1$ on the concrete statistical-CSI instance
`sampleStatProblem`. -/
theorem sampleStatProblem_sop_bounds :
    (0 ≤ sampleStatProblem.sopI sampleSurface sampleCandidate.pI ∧
      sampleStatProblem.sopI sampleSurface sampleCandidate.pI ≤ 1) ∧
    (0 ≤ sampleStatProblem.sopO sampleSurface sampleCandidate.pO ∧
      sampleStatProblem.sopO sampleSurface sampleCandidate.pO ≤ 1) :=
  ⟨sampleStatProblem.sopI_mem_Icc sampleSurface sampleCandidate.pI,
   sampleStatProblem.sopO_mem_Icc sampleSurface sampleCandidate.pO⟩

end Papers.arxiv_2111_02642

end
